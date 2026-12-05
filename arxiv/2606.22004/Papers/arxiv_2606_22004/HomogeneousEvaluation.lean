module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004 (v2),
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Residue.Basic
public import Papers.arxiv_2606_22004.Orthogonality

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Asymmetric Five-Vertex Model: Homogeneous Limit Evaluation

Formalizes Subsection 3.1 ("Explicit evaluation") and the homogeneous diagonal / `r → 1`
reduction of `arXiv:2606.22004v2`: the homogeneous integrand factors `homA` and `homLambda`,
contour matrix entries `homB` and `homBMatrix`, the inverted residue formula
`homB_eq_residue_div_sq`, generalized binomial coefficients `genBinom` and Chu-Vandermonde
(`genBinom_add`), vanishing of `homB` when `x_i < y_j` and of `det (homBMatrix ...)` when
some `x_p < y_p`, the general residue evaluation `homB_eq_sum_genBinom`, the diagonal
path-counting sum `homB_diag_eq_sum_choose`, and the `r → 1` non-intersecting lattice path
limit `tendsto_homB_one`.

## Source correspondence

* `main.tex` (lines 305-325): Corollary 1.2 (`cor:homo`),
  diagonal formula, and `r → 1` binomial reduction.
* `main.tex` (lines 712-776): Section 3 (`se:homlim`),
  homogeneous factors `A(w)`, `λ(w)`, matrix `B_{i,j}`, invalid-boundary vanishing lemma,
  diagonal evaluation, and general off-diagonal residue formula.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators Topology
open Complex Filter Metric TauCeti.Contour

section HomogeneousDefinitions

/-- Homogeneous change-of-variable factor `A(w) = (w + r^2 - 1) / w`. -/
noncomputable def homA (r w : ℂ) : ℂ :=
  (w + (r ^ 2 - 1)) / w

theorem homA_def (r : ℂ) : homA r = fun w ↦ (w + (r ^ 2 - 1)) / w := by rfl

@[simp] theorem homA_apply (r w : ℂ) : homA r w = (w + (r ^ 2 - 1)) / w := by rfl

/-- Homogeneous transfer factor `λ(w) = (w + r^2 - 1) / (w - 1)`. -/
noncomputable def homLambda (r w : ℂ) : ℂ :=
  (w + (r ^ 2 - 1)) / (w - 1)

theorem homLambda_def (r : ℂ) : homLambda r = fun w ↦ (w + (r ^ 2 - 1)) / (w - 1) := by rfl

@[simp] theorem homLambda_apply (r w : ℂ) : homLambda r w = (w + (r ^ 2 - 1)) / (w - 1) := by rfl

/-- Homogeneous contour integrand `w⁻¹ λ(w)^M w^{x_i - y_j} A(w)^{i - j}`. -/
noncomputable def homBIntegrand (r : ℂ) (M : ℕ) (xi yj i j : ℕ) (w : ℂ) : ℂ :=
  w⁻¹ * homLambda r w ^ M * w ^ ((xi : ℤ) - (yj : ℤ)) * homA r w ^ ((i : ℤ) - (j : ℤ))

theorem homBIntegrand_def (r : ℂ) (M : ℕ) (xi yj i j : ℕ) :
    homBIntegrand r M xi yj i j = fun w ↦
      w⁻¹ * homLambda r w ^ M * w ^ ((xi : ℤ) - (yj : ℤ)) * homA r w ^ ((i : ℤ) - (j : ℤ)) := by
  rfl

@[simp] theorem homBIntegrand_apply (r : ℂ) (M : ℕ) (xi yj i j : ℕ) (w : ℂ) :
    homBIntegrand r M xi yj i j w =
      w⁻¹ * homLambda r w ^ M * w ^ ((xi : ℤ) - (yj : ℤ)) * homA r w ^ ((i : ℤ) - (j : ℤ)) := by
  rfl

/-- Homogeneous contour-integral entry `B_{i,j}` on the circle `|w| = c`. -/
noncomputable def homB (r : ℂ) (c : ℝ) (M : ℕ) (xi yj i j : ℕ) : ℂ :=
  normIntegral (circleCycle 0 c) (homBIntegrand r M xi yj i j)

theorem homB_def (r : ℂ) (c : ℝ) (M : ℕ) (xi yj i : ℕ) :
    homB r c M xi yj i = fun j ↦
      normIntegral (circleCycle 0 c) (homBIntegrand r M xi yj i j) := by rfl

@[simp] theorem homB_apply (r : ℂ) (c : ℝ) (M : ℕ) (xi yj i j : ℕ) :
    homB r c M xi yj i j =
      normIntegral (circleCycle 0 c) (homBIntegrand r M xi yj i j) := by rfl

/-- Homogeneous `k × k` contour-integral matrix `(B_{i,j})_{1 ≤ i, j ≤ k}`. -/
noncomputable def homBMatrix (r : ℂ) (c : ℝ) (M : ℕ) {k : ℕ} (x y : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ homB r c M (x i) (y j) i.1 j.1

theorem homBMatrix_def (r : ℂ) (c : ℝ) (M : ℕ) {k : ℕ} (x y : Fin k → ℕ) :
    homBMatrix r c M x y = Matrix.of fun i j ↦ homB r c M (x i) (y j) i.1 j.1 := by rfl

@[simp] theorem homBMatrix_apply (r : ℂ) (c : ℝ) (M : ℕ) {k : ℕ} (x y : Fin k → ℕ)
    (i j : Fin k) :
    homBMatrix r c M x y i j = homB r c M (x i) (y j) i.1 j.1 := by rfl

end HomogeneousDefinitions

section GeneralizedBinomial

/-- Generalized binomial coefficient `binom(a, n) = ∏_{p=0}^{n-1} (a - p) / n!` in `ℂ`. -/
noncomputable def genBinom (a : ℤ) (n : ℕ) : ℂ :=
  (∏ p ∈ Finset.range n, ((a : ℂ) - p)) / (n.factorial : ℂ)

theorem genBinom_def (a : ℤ) :
    genBinom a = fun n ↦ (∏ p ∈ Finset.range n, ((a : ℂ) - p)) / (n.factorial : ℂ) := by rfl

@[simp] theorem genBinom_apply (a : ℤ) (n : ℕ) :
    genBinom a n = (∏ p ∈ Finset.range n, ((a : ℂ) - p)) / (n.factorial : ℂ) := by rfl

theorem genBinom_zero (a : ℤ) : genBinom a 0 = 1 := by
  simp [genBinom_apply]

theorem genBinom_natCast (m n : ℕ) : genBinom (m : ℤ) n = (m.choose n : ℂ) := by
  rw [genBinom_apply]
  by_cases hnm : n ≤ m
  · have hprod : (∏ p ∈ Finset.range n, (((m : ℤ) : ℂ) - (p : ℂ))) =
        ((m.descFactorial n : ℕ) : ℂ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpm : p ≤ m := (Finset.mem_range.mp hp).le.trans hnm
      simp [Nat.cast_sub hpm]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  · have hlt : m < n := Nat.lt_of_not_ge hnm
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp), zero_div]

theorem genBinom_neg_one (n : ℕ) : genBinom (-1 : ℤ) n = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genBinom_apply, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hprev : (∏ p ∈ Finset.range n, (((-1 : ℤ) : ℂ) - (p : ℂ))) =
        (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
      rw [← ih, genBinom_apply, div_mul_cancel₀ _ hfac]
    rw [hprev]
    have hneg : (((-1 : ℤ) : ℂ) - (n : ℂ)) = -((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hneg, pow_succ]
    field_simp [hn1, hfac]

private lemma analyticAt_one_add_mul_zpow (a : ℂ) (m : ℤ) :
    AnalyticAt ℂ (fun u : ℂ ↦ (1 + a * u) ^ m) 0 := by
  have hlin : AnalyticAt ℂ (fun u : ℂ ↦ 1 + a * u) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hne : (1 : ℂ) + a * 0 ≠ 0 := by simp
  exact hlin.zpow hne

/-- The `l`-th derivative of `(1 + a u)^m` at `u = 0` is `a^l l! binom(m, l)`. -/
theorem iteratedDeriv_one_add_mul_zpow (a : ℂ) (m : ℤ) (l : ℕ) :
    iteratedDeriv l (fun u : ℂ ↦ (1 + a * u) ^ m) 0 =
      a ^ l * (l.factorial : ℂ) * genBinom m l := by
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ']
    have hne : ∀ᶠ u : ℂ in 𝓝 0, 1 + a * u ≠ 0 :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
        (by simp)
    have hderiv : deriv (fun u : ℂ ↦ (1 + a * u) ^ m) =ᶠ[𝓝 0]
        fun u : ℂ ↦ (a * (m : ℂ)) * (1 + a * u) ^ (m - 1) := by
      refine hne.mono fun u hu ↦ ?_
      have hd1 : HasDerivAt (fun x : ℂ ↦ 1 + a * x) a u := by
        simpa using (hasDerivAt_const u (1 : ℂ)).fun_add ((hasDerivAt_id u).const_mul a)
      have hd2 : HasDerivAt (fun x : ℂ ↦ (1 + a * x) ^ m)
          ((m : ℂ) * (1 + a * u) ^ (m - 1) * a) u := by
        simpa [Function.comp_def] using
          (hasDerivAt_zpow m (1 + a * u) (Or.inl hu)).comp u hd1
      rw [hd2.deriv]; ring
    rw [hderiv.iteratedDeriv_eq l, iteratedDeriv_const_mul_field, ih (m - 1)]
    have hfac_l : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hfac_s : ((l + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + 1))
    rw [genBinom_apply, genBinom_apply, mul_assoc (a ^ l), mul_div_cancel₀ _ hfac_l,
      mul_assoc (a ^ (l + 1)), mul_div_cancel₀ _ hfac_s, Finset.prod_range_succ']
    have hshift : (∏ p ∈ Finset.range l, ((m : ℂ) - ((p + 1 : ℕ) : ℂ))) =
        ∏ p ∈ Finset.range l, (((m - 1 : ℤ) : ℂ) - (p : ℂ)) :=
      Finset.prod_congr rfl fun p _ ↦ by push_cast; ring
    rw [hshift, pow_succ]
    simp only [Nat.cast_zero, sub_zero]
    ring

/-- Chu-Vandermonde identity for generalized binomial coefficients. -/
theorem genBinom_add (a b : ℤ) (d : ℕ) :
    genBinom (a + b) d = ∑ l ∈ Finset.range (d + 1), genBinom a l * genBinom b (d - l) := by
  have hne : ∀ᶠ u : ℂ in 𝓝 0, 1 + 1 * u ≠ 0 :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
      (by simp)
  have heq : (fun u : ℂ ↦ (1 + 1 * u) ^ (a + b)) =ᶠ[𝓝 0]
      (fun u : ℂ ↦ (1 + 1 * u) ^ a) * (fun u : ℂ ↦ (1 + 1 * u) ^ b) :=
    hne.mono fun u hu ↦ zpow_add₀ hu a b
  have hcd_a : ContDiffAt ℂ d (fun u : ℂ ↦ (1 + 1 * u) ^ a) 0 :=
    (analyticAt_one_add_mul_zpow 1 a).contDiffAt.of_le le_top
  have hcd_b : ContDiffAt ℂ d (fun u : ℂ ↦ (1 + 1 * u) ^ b) 0 :=
    (analyticAt_one_add_mul_zpow 1 b).contDiffAt.of_le le_top
  have hder := heq.iteratedDeriv_eq d
  rw [iteratedDeriv_one_add_mul_zpow, iteratedDeriv_mul hcd_a hcd_b] at hder
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  apply mul_left_cancel₀ hfac
  calc
    (d.factorial : ℂ) * genBinom (a + b) d
      = (1 : ℂ) ^ d * (d.factorial : ℂ) * genBinom (a + b) d := by simp
    _ = ∑ l ∈ Finset.range (d + 1),
          (d.choose l : ℂ) * iteratedDeriv l (fun u : ℂ ↦ (1 + 1 * u) ^ a) 0 *
            iteratedDeriv (d - l) (fun u : ℂ ↦ (1 + 1 * u) ^ b) 0 := hder
    _ = ∑ l ∈ Finset.range (d + 1),
          (d.factorial : ℂ) * (genBinom a l * genBinom b (d - l)) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [iteratedDeriv_one_add_mul_zpow, iteratedDeriv_one_add_mul_zpow, one_pow, one_pow,
          one_mul, one_mul]
        have hch : (d.choose l : ℂ) * (l.factorial : ℂ) * ((d - l).factorial : ℂ) =
            (d.factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hld
        linear_combination (genBinom a l * genBinom b (d - l)) * hch
    _ = (d.factorial : ℂ) * ∑ l ∈ Finset.range (d + 1), genBinom a l * genBinom b (d - l) := by
        rw [Finset.mul_sum]

end GeneralizedBinomial

section AnalyticityAndVanishing

private lemma homBIntegrand_poles_ne {r w : ℂ} (hw : max 1 ‖r ^ 2 - 1‖ < ‖w‖) :
    w ≠ 0 ∧ w - 1 ≠ 0 ∧ w + (r ^ 2 - 1) ≠ 0 := by
  have h1 : (1 : ℝ) < ‖w‖ := (le_max_left _ _).trans_lt hw
  have ha : ‖r ^ 2 - 1‖ < ‖w‖ := (le_max_right _ _).trans_lt hw
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h] at h1; linarith
  · intro h
    have hw1 : w = 1 := sub_eq_zero.mp h
    rw [hw1, norm_one] at h1; linarith
  · intro h
    have hwa : w = -(r ^ 2 - 1) := eq_neg_of_add_eq_zero_left h
    rw [hwa, norm_neg] at ha; linarith

private lemma homBIntegrand_differentiableOn_compl (r : ℂ) (M xi yj i j : ℕ) :
    DifferentiableOn ℂ (homBIntegrand r M xi yj i j)
      ((↑({(0 : ℂ), 1, 1 - r ^ 2} : Finset ℂ) : Set ℂ)ᶜ) := by
  intro w hw
  simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hw
  obtain ⟨hw0, hw1, hwa⟩ := hw
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hwa' : w + (r ^ 2 - 1) ≠ 0 := fun h ↦ hwa (by linear_combination h)
  have hA0 : homA r w ≠ 0 := by rw [homA_apply]; exact div_ne_zero hwa' hw0
  have hd_inv : DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) w := differentiableAt_id.inv hw0
  have hd_lam : DifferentiableAt ℂ (fun z : ℂ ↦ homLambda r z ^ M) w := by
    have : DifferentiableAt ℂ (homLambda r) w :=
      (differentiableAt_id.add (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _)) hw1'
    exact this.pow M
  have hd_zpow : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ ((xi : ℤ) - (yj : ℤ))) w :=
    differentiableAt_id.zpow (Or.inl hw0)
  have hd_A : DifferentiableAt ℂ (fun z : ℂ ↦ homA r z ^ ((i : ℤ) - (j : ℤ))) w := by
    have : DifferentiableAt ℂ (homA r) w :=
      (differentiableAt_id.add (differentiableAt_const _)).div differentiableAt_id hw0
    exact this.zpow (Or.inl hA0)
  exact (((hd_inv.mul hd_lam).mul hd_zpow).mul hd_A).differentiableWithinAt

private lemma homBIntegrand_differentiableOn_exterior (r : ℂ) (M xi yj i j : ℕ) :
    DifferentiableOn ℂ (homBIntegrand r M xi yj i j) {w : ℂ | max 1 ‖r ^ 2 - 1‖ < ‖w‖} := by
  refine (homBIntegrand_differentiableOn_compl r M xi yj i j).mono fun w hw hm ↦ ?_
  obtain ⟨hw0, hw1, hwa⟩ := homBIntegrand_poles_ne hw
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact hw0 rfl
  · exact hw1 (sub_self 1)
  · exact hwa (by ring)

private lemma homBIntegrand_meromorphicAt (r : ℂ) (M xi yj i j : ℕ) (z : ℂ) :
    MeromorphicAt (homBIntegrand r M xi yj i j) z := by
  have hm_id : MeromorphicAt (fun w : ℂ ↦ w) z := MeromorphicAt.id z
  have hm_num : MeromorphicAt (fun w : ℂ ↦ w + (r ^ 2 - 1)) z :=
    hm_id.fun_add (MeromorphicAt.const _ z)
  have hm_lam : MeromorphicAt (homLambda r) z :=
    hm_num.fun_div (hm_id.fun_sub (MeromorphicAt.const _ z))
  have hm_A : MeromorphicAt (homA r) z := hm_num.fun_div hm_id
  exact (((hm_id.fun_inv.fun_mul (hm_lam.fun_pow M)).fun_mul
    (hm_id.fun_zpow ((xi : ℤ) - (yj : ℤ)))).fun_mul (hm_A.fun_zpow ((i : ℤ) - (j : ℤ))))

private lemma circleIntegral_eq_inv_subst {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0, R), f z) = ∮ w in C(0, R⁻¹), f w⁻¹ / w ^ 2 := by
  rw [circleIntegral, circleIntegral]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦
      deriv (circleMap 0 R⁻¹) θ • (f (circleMap 0 R⁻¹ θ)⁻¹ / (circleMap 0 R⁻¹ θ) ^ 2))
    (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp : Complex.exp ((↑(2 * Real.pi - θ)) * I) = (Complex.exp (↑θ * I))⁻¹ := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    simp only [Complex.exp_two_pi_mul_I, one_div]
  have hcm_inv : circleMap 0 R⁻¹ (2 * Real.pi - θ) = (circleMap 0 R θ)⁻¹ := by
    simp only [circleMap, zero_add, Complex.ofReal_inv, hexp, mul_inv_rev]
    rw [mul_comm]
  have hz_ne : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR.ne'
  rw [deriv_circleMap, deriv_circleMap, hcm_inv, inv_inv, smul_eq_mul, smul_eq_mul, inv_pow]
  field_simp [hz_ne]

private lemma normIntegral_circleCycle_eq_residue_inv {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | R < ‖w‖})
    (hf_mero : MeromorphicAt (fun u : ℂ ↦ f u⁻¹ / u ^ 2) 0) :
    ∀ {R' : ℝ}, R < R' →
      normIntegral (circleCycle 0 R') f = residue (fun u : ℂ ↦ f u⁻¹ / u ^ 2) 0 := by
  intro R' hR'
  have hR'_pos : 0 < R' := hR.trans hR'
  have hR'inv_pos : 0 < R'⁻¹ := inv_pos.mpr hR'_pos
  have hfa : ∀ u ∈ closedBall (0 : ℂ) R'⁻¹, u ≠ 0 →
      AnalyticAt ℂ (fun v : ℂ ↦ f v⁻¹ / v ^ 2) u := by
    intro u hu_cb hu_ne
    have hu_le : ‖u‖ ≤ R'⁻¹ := by
      rw [mem_closedBall, dist_zero_right] at hu_cb
      exact hu_cb
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have huinv_gt : R < ‖u⁻¹‖ := by
      rw [norm_inv]
      exact hR'.trans_le ((le_inv_comm₀ hu_pos hR'_pos).mp hu_le)
    have hf_an : AnalyticAt ℂ f u⁻¹ :=
      hf_diff.analyticAt ((isOpen_lt continuous_const continuous_norm).mem_nhds huinv_gt)
    have hcomp : AnalyticAt ℂ (fun v : ℂ ↦ f v⁻¹) u := hf_an.comp (analyticAt_inv hu_ne)
    exact hcomp.div (analyticAt_id.pow 2) (pow_ne_zero 2 hu_ne)
  have hres := circleIntegral_eq_residue (mem_ball_self (x := (0 : ℂ)) hR'inv_pos) hf_mero hfa
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [normIntegral_apply, Cycle.integral_circleCycle, circleIntegral_eq_inv_subst hR'_pos, hres,
    ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

/-- Meromorphicity at `u = 0` of the inverted differential coefficient
`u ↦ homBIntegrand r M xi yj i j u⁻¹ / u ^ 2`. -/
theorem homBIntegrand_inv_sq_meromorphicAt (r : ℂ) (M xi yj i j : ℕ) :
    MeromorphicAt (fun u : ℂ ↦ homBIntegrand r M xi yj i j u⁻¹ / u ^ 2) 0 := by
  have hlam_an : AnalyticAt ℂ (fun u : ℂ ↦ ((1 + (r ^ 2 - 1) * u) / (1 - u)) ^ M) 0 :=
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) (by simp)).pow M
  have hA_an : AnalyticAt ℂ (fun u : ℂ ↦ (1 + (r ^ 2 - 1) * u) ^ ((i : ℤ) - (j : ℤ))) 0 :=
    analyticAt_one_add_mul_zpow (r ^ 2 - 1) _
  have hm : MeromorphicAt (fun u : ℂ ↦
      u ^ ((yj : ℤ) - (xi : ℤ) - 1) * ((1 + (r ^ 2 - 1) * u) / (1 - u)) ^ M *
        (1 + (r ^ 2 - 1) * u) ^ ((i : ℤ) - (j : ℤ))) 0 :=
    (((MeromorphicAt.id 0).fun_zpow _).fun_mul hlam_an.meromorphicAt).fun_mul
      hA_an.meromorphicAt
  refine hm.congr ?_
  have h1u : ∀ᶠ u : ℂ in 𝓝[≠] 0, 1 - u ≠ 0 :=
    nhdsWithin_le_nhds ((continuous_const.sub continuous_id).continuousAt.eventually_ne (by simp))
  filter_upwards [self_mem_nhdsWithin, h1u] with u (hu : u ≠ 0) h1u'
  have hlam : homLambda r u⁻¹ = (1 + (r ^ 2 - 1) * u) / (1 - u) := by
    rw [homLambda_apply]; field_simp [hu, h1u']
  have hA : homA r u⁻¹ = 1 + (r ^ 2 - 1) * u := by
    rw [homA_apply]; field_simp [hu]
  simp only [homBIntegrand_apply, hlam, hA, inv_inv, inv_zpow]
  have hu_pow : u ^ ((yj : ℤ) - (xi : ℤ) - 1) =
      (u * (u ^ ((xi : ℤ) - (yj : ℤ)))⁻¹) / u ^ 2 := by
    rw [← zpow_neg, div_eq_mul_inv, ← zpow_natCast u 2, ← zpow_neg]
    conv_rhs => arg 1; arg 1; rw [← zpow_one u]
    rw [← zpow_add₀ hu, ← zpow_add₀ hu]
    congr 1; push_cast; omega
  rw [hu_pow]
  ring

/-- Residue formula at `u = 0` for `homB` under the inversion `w = u⁻¹`: for
`c > max 1 ‖r^2 - 1‖`, `homB r c M xi yj i j` equals the residue at `0` of
`u ↦ homBIntegrand r M xi yj i j u⁻¹ / u^2`. -/
theorem homB_eq_residue_div_sq {r : ℂ} {c : ℝ} (hc : max 1 ‖r ^ 2 - 1‖ < c)
    (M xi yj i j : ℕ) :
    homB r c M xi yj i j =
      residue (fun u : ℂ ↦ homBIntegrand r M xi yj i j u⁻¹ / u ^ 2) 0 := by
  have hR_pos : (0 : ℝ) < max 1 ‖r ^ 2 - 1‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [homB_apply]
  exact normIntegral_circleCycle_eq_residue_inv hR_pos
    (homBIntegrand_differentiableOn_exterior r M xi yj i j)
    (homBIntegrand_inv_sq_meromorphicAt r M xi yj i j) hc

/-- Independence of `homB` on the contour radius `c > max 1 ‖r^2 - 1‖`. -/
theorem homB_eq_of_gt {r : ℂ} {c₁ c₂ : ℝ} (hc₁ : max 1 ‖r ^ 2 - 1‖ < c₁)
    (hc₂ : max 1 ‖r ^ 2 - 1‖ < c₂) (M xi yj i j : ℕ) :
    homB r c₁ M xi yj i j = homB r c₂ M xi yj i j := by
  rw [homB_eq_residue_div_sq hc₁, homB_eq_residue_div_sq hc₂]

/-- Vanishing of `homB` when `x_i < y_j` (`main.tex:744, 767`). -/
theorem homB_eq_zero_of_lt {r : ℂ} {c : ℝ} (hc : max 1 ‖r ^ 2 - 1‖ < c)
    (M xi yj i j : ℕ) (hlt : xi < yj) :
    homB r c M xi yj i j = 0 := by
  rw [homB_eq_residue_div_sq hc]
  let G (u : ℂ) : ℂ :=
    u ^ (yj - xi - 1) * ((1 + (r ^ 2 - 1) * u) / (1 - u)) ^ M *
      (1 + (r ^ 2 - 1) * u) ^ ((i : ℤ) - (j : ℤ))
  have hG : AnalyticAt ℂ G 0 := by
    have h1 : AnalyticAt ℂ (fun u : ℂ ↦ u ^ (yj - xi - 1)) 0 := analyticAt_id.pow _
    have h2 : AnalyticAt ℂ (fun u : ℂ ↦ ((1 + (r ^ 2 - 1) * u) / (1 - u)) ^ M) 0 :=
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
        (analyticAt_const.sub analyticAt_id) (by simp)).pow M
    have h3 : AnalyticAt ℂ (fun u : ℂ ↦ (1 + (r ^ 2 - 1) * u) ^ ((i : ℤ) - (j : ℤ))) 0 :=
      analyticAt_one_add_mul_zpow (r ^ 2 - 1) _
    exact (h1.mul h2).mul h3
  have hG_eq : (fun u : ℂ ↦ homBIntegrand r M xi yj i j u⁻¹ / u ^ 2) =ᶠ[𝓝[≠] 0] G := by
    have h1u : ∀ᶠ u : ℂ in 𝓝[≠] 0, 1 - u ≠ 0 :=
      nhdsWithin_le_nhds ((continuous_const.sub continuous_id).continuousAt.eventually_ne (by simp))
    filter_upwards [self_mem_nhdsWithin, h1u] with u (hu : u ≠ 0) h1u'
    have hlam : homLambda r u⁻¹ = (1 + (r ^ 2 - 1) * u) / (1 - u) := by
      rw [homLambda_apply]; field_simp [hu, h1u']
    have hA : homA r u⁻¹ = 1 + (r ^ 2 - 1) * u := by
      rw [homA_apply]; field_simp [hu]
    simp only [homBIntegrand_apply, hlam, hA, inv_inv, inv_zpow, G]
    have hu_pow : (u * (u ^ ((xi : ℤ) - (yj : ℤ)))⁻¹) / u ^ 2 = u ^ (yj - xi - 1) := by
      rw [← zpow_neg, div_eq_mul_inv, ← zpow_natCast u 2, ← zpow_neg]
      conv_lhs => arg 1; arg 1; rw [← zpow_one u]
      rw [← zpow_add₀ hu, ← zpow_add₀ hu,
        show (1 : ℤ) + -((xi : ℤ) - (yj : ℤ)) + -((2 : ℕ) : ℤ) =
          ((yj - xi - 1 : ℕ) : ℤ) by push_cast; omega,
        zpow_natCast]
    rw [← hu_pow]
    ring
  rw [residue_congr_nhdsNE hG_eq, residue_eq_zero_of_analyticAt hG]

/-- **Invalid boundary vanishing lemma** (`main.tex:739-745`): if `x_p < y_p` for some
`p`, then `det (homBMatrix r c M x y) = 0`. -/
theorem det_homBMatrix_eq_zero_of_exists_lt {r : ℂ} {c : ℝ} (hc : max 1 ‖r ^ 2 - 1‖ < c)
    (M : ℕ) {k : ℕ} {x y : Fin k → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    (hbad : ∃ p : Fin k, x p < y p) :
    (homBMatrix r c M x y).det = 0 := by
  classical
  obtain ⟨p, hp⟩ := hbad
  let b : Fin k → ℕ := fun a ↦ if a ≤ p then 1 else 0
  have htri : (homBMatrix r c M x y).BlockTriangular b := by
    intro i j hij
    have hi : i ≤ p := by
      by_contra h
      simp [b, h] at hij
    have hj : p < j := by
      by_contra h
      have hjp : j ≤ p := not_lt.mp h
      simp [b, hi, hjp] at hij
    rw [homBMatrix_apply]
    exact homB_eq_zero_of_lt hc M (x i) (y j) i.1 j.1
      ((hx.monotone hi).trans_lt (hp.trans (hy hj)))
  rw [htri.det]
  have hmem1 : (1 : ℕ) ∈ Finset.image b Finset.univ :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ p, by simp [b]⟩
  refine Finset.prod_eq_zero hmem1 ?_
  refine Matrix.det_eq_zero_of_column_eq_zero (⟨p, by simp [b]⟩ : {a : Fin k // b a = 1}) fun i ↦ ?_
  have hi : i.1 ≤ p := by
    by_contra h
    have hbi := i.2
    simp [b, h] at hbi
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply, homBMatrix_apply]
  exact homB_eq_zero_of_lt hc M (x i.1) (y p) i.1.1 p.1 ((hx.monotone hi).trans_lt hp)

end AnalyticityAndVanishing

section GeneralEvaluation

private lemma circleIntegral_shift_one (f : ℂ → ℂ) (R : ℝ) :
    (∮ w in C((1 : ℂ), R), f w) = ∮ t in C((0 : ℂ), R), f (t + 1) := by
  simp only [circleIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmap : circleMap (1 : ℂ) R θ = circleMap (0 : ℂ) R θ + 1 := by
    simp [circleMap]; ring
  have hderiv : deriv (circleMap (1 : ℂ) R) θ = deriv (circleMap (0 : ℂ) R) θ := by
    simp [deriv_circleMap]
  rw [hmap, hderiv]

private lemma normIntegral_homBIntegrand_shift (r : ℂ) (M xi yj i j : ℕ) :
    let R : ℝ := max 1 ‖r ^ 2 - 1‖ + 1
    normIntegral (circleCycle 0 R) (homBIntegrand r M xi yj i j) =
      normIntegral (circleCycle 0 (R + 1)) (fun t ↦ homBIntegrand r M xi yj i j (t + 1)) := by
  intro R
  let S : Finset ℂ := {0, 1, 1 - r ^ 2}
  let g := homBIntegrand r M xi yj i j
  have hR_pos : 0 < R := by
    have : (1 : ℝ) ≤ max 1 ‖r ^ 2 - 1‖ := le_max_left _ _
    linarith
  have hR1_pos : 0 < R + 1 := by linarith
  have hdist0 : ∀ s ∈ S, dist s 0 < R := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simpa [R] using hR_pos
    · have : (1 : ℝ) ≤ max 1 ‖r ^ 2 - 1‖ := le_max_left _ _
      simp only [dist_zero_right, norm_one, R]; linarith
    · have : ‖r ^ 2 - 1‖ ≤ max 1 ‖r ^ 2 - 1‖ := le_max_right _ _
      rw [dist_zero_right, show (1 : ℂ) - r ^ 2 = -(r ^ 2 - 1) by ring, norm_neg]
      dsimp [R]; linarith
  have hdist1 : ∀ s ∈ S, dist s 1 < R + 1 := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · have : (1 : ℝ) ≤ max 1 ‖r ^ 2 - 1‖ := le_max_left _ _
      simp only [dist_zero_left, norm_one, R]; linarith
    · simpa [R] using hR1_pos
    · have htri : ‖r ^ 2‖ ≤ ‖r ^ 2 - 1‖ + 1 := by
        have h := norm_add_le (r ^ 2 - 1) (1 : ℂ)
        rw [sub_add_cancel, norm_one] at h
        exact h
      have : ‖r ^ 2 - 1‖ ≤ max 1 ‖r ^ 2 - 1‖ := le_max_right _ _
      rw [dist_eq_norm, show (1 : ℂ) - r ^ 2 - 1 = -(r ^ 2) by ring, norm_neg]
      dsimp [R]; linarith
  have hoff0 : ∀ s ∈ S, s ∉ Cycle.trace (circleCycle 0 R) := fun s hs hmem ↦ by
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, ← dist_eq_norm, abs_of_pos hR_pos] at hmem
    linarith [hdist0 s hs]
  have hoff1 : ∀ s ∈ S, s ∉ Cycle.trace (circleCycle 1 (R + 1)) := fun s hs hmem ↦ by
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, ← dist_eq_norm, abs_of_pos hR1_pos] at hmem
    linarith [hdist1 s hs]
  have hdiff : DifferentiableOn ℂ g (Set.univ \ (↑S : Set ℂ)) :=
    (homBIntegrand_differentiableOn_compl r M xi yj i j).mono fun w hw ↦ hw.2
  have hmero : ∀ s ∈ S, s ∈ (Set.univ : Set ℂ) → MeromorphicAt g s :=
    fun s _ _ ↦ homBIntegrand_meromorphicAt r M xi yj i j s
  have hI0 := Cycle.classicalResidueTheorem_nullHomologous isOpen_univ hdiff hmero
    (Cycle.isIn_iff.mpr (Set.subset_univ _)) hoff0 (Cycle.isNullHomologous_univ _)
  have hI1 := Cycle.classicalResidueTheorem_nullHomologous isOpen_univ hdiff hmero
    (Cycle.isIn_iff.mpr (Set.subset_univ _)) hoff1 (Cycle.isNullHomologous_univ _)
  have hsum_eq :
      (∑ s ∈ S, Cycle.windingNumber s (circleCycle 0 R) * residue g s) =
        ∑ s ∈ S, Cycle.windingNumber s (circleCycle 1 (R + 1)) * residue g s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (hdist0 s hs),
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (hdist1 s hs)]
  have hcyc : Cycle.integral g (circleCycle 0 R) = Cycle.integral g (circleCycle 1 (R + 1)) := by
    rw [hI0, hI1, hsum_eq]
  rw [normIntegral_apply, normIntegral_apply, hcyc, Cycle.integral_circleCycle,
    Cycle.integral_circleCycle, circleIntegral_shift_one]

/-- **General `B_{i,j}` evaluation** (`main.tex:765-775`): for `y_j ≤ x_i`,
`B_{i,j} = ∑_{l=0}^{d} binom(M + i - j, l) binom(d - 1 - (i - j), d - l) r^{2l}` where
`d = x_i - y_j`. -/
theorem homB_eq_sum_genBinom {r : ℂ} {c : ℝ} (hc : max 1 ‖r ^ 2 - 1‖ < c)
    (M xi yj i j : ℕ) (hle : yj ≤ xi) :
    let d : ℕ := xi - yj
    let cIdx : ℤ := (i : ℤ) - (j : ℤ)
    homB r c M xi yj i j =
      ∑ l ∈ Finset.range (d + 1),
        genBinom ((M : ℤ) + cIdx) l * genBinom ((d : ℤ) - 1 - cIdx) (d - l) * (r ^ 2) ^ l := by
  intro d cIdx
  let R : ℝ := max 1 ‖r ^ 2 - 1‖ + 1
  have hR_gt : max 1 ‖r ^ 2 - 1‖ < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := by
    have : (1 : ℝ) ≤ max 1 ‖r ^ 2 - 1‖ := le_max_left _ _
    dsimp [R]; linarith
  have hR_lt : R < R + 1 := by linarith
  let g := homBIntegrand r M xi yj i j
  let gShift (t : ℂ) : ℂ := g (t + 1)
  let G (u : ℂ) : ℂ :=
    (1 + r ^ 2 * u) ^ ((M : ℤ) + cIdx) * (1 + 1 * u) ^ ((d : ℤ) - 1 - cIdx)
  have hG_an : AnalyticAt ℂ G 0 :=
    (analyticAt_one_add_mul_zpow (r ^ 2) _).mul (analyticAt_one_add_mul_zpow 1 _)
  have hgerm : (fun u : ℂ ↦ gShift u⁻¹ / u ^ 2) =ᶠ[𝓝[≠] 0]
      fun u : ℂ ↦ G u / (u - 0) ^ (d + 1) := by
    have h1u : ∀ᶠ u : ℂ in 𝓝[≠] 0, 1 + u ≠ 0 :=
      nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.eventually_ne (by simp))
    have h1ru : ∀ᶠ u : ℂ in 𝓝[≠] 0, 1 + r ^ 2 * u ≠ 0 :=
      nhdsWithin_le_nhds
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
          (by simp))
    filter_upwards [self_mem_nhdsWithin, h1u, h1ru] with u (hu : u ≠ 0) h1u' h1ru'
    have hw_eq : u⁻¹ + 1 = (1 + u) / u := by field_simp [hu]
    have hw_ne : u⁻¹ + 1 ≠ 0 := by rw [hw_eq]; exact div_ne_zero h1u' hu
    have hlam : homLambda r (u⁻¹ + 1) = 1 + r ^ 2 * u := by
      rw [homLambda_apply, add_sub_cancel_right]; field_simp [hu]; ring
    have hA : homA r (u⁻¹ + 1) = (1 + r ^ 2 * u) / (1 + u) := by
      rw [homA_apply]; field_simp [hu, h1u']; ring
    have hd_int : (xi : ℤ) - (yj : ℤ) = (d : ℤ) := by omega
    have hpow_w : (u⁻¹ + 1)⁻¹ * (u⁻¹ + 1) ^ ((xi : ℤ) - (yj : ℤ)) =
        (1 + u) ^ ((d : ℤ) - 1) / u ^ ((d : ℤ) - 1) := by
      rw [hd_int, ← zpow_neg_one, ← zpow_add₀ hw_ne, hw_eq, div_zpow,
        show (-1 : ℤ) + (d : ℤ) = (d : ℤ) - 1 by ring]
    have hpow_A : ((1 + r ^ 2 * u) / (1 + u)) ^ cIdx =
        (1 + r ^ 2 * u) ^ cIdx / (1 + u) ^ cIdx := div_zpow _ _ _
    have hM_mul : (1 + r ^ 2 * u) ^ M * (1 + r ^ 2 * u) ^ cIdx =
        (1 + r ^ 2 * u) ^ ((M : ℤ) + cIdx) := by
      rw [← zpow_natCast (1 + r ^ 2 * u) M, ← zpow_add₀ h1ru']
    have h1u_div : (1 + u) ^ ((d : ℤ) - 1) / (1 + u) ^ cIdx =
        (1 + u) ^ ((d : ℤ) - 1 - cIdx) := by
      rw [← zpow_sub₀ h1u']
    have hu_den : u ^ ((d : ℤ) - 1) * u ^ 2 = u ^ (d + 1) := by
      rw [← zpow_natCast u 2, ← zpow_add₀ hu,
        show (d : ℤ) - 1 + (2 : ℕ) = ((d + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hu_den_ne : u ^ ((d : ℤ) - 1) ≠ 0 := zpow_ne_zero _ hu
    have h1uc_ne : (1 + u) ^ cIdx ≠ 0 := zpow_ne_zero _ h1u'
    simp only [gShift, g, homBIntegrand_apply, hlam, hA, sub_zero, G, one_mul]
    rw [mul_right_comm ((u⁻¹ + 1)⁻¹), hpow_w, hpow_A, ← hM_mul, ← h1u_div, ← hu_den]
    field_simp [hu, hu_den_ne, h1uc_ne]
  have hgShift_diff : DifferentiableOn ℂ gShift {t : ℂ | R < ‖t‖} := by
    intro t ht
    have ht1 : max 1 ‖r ^ 2 - 1‖ < ‖t + 1‖ := by
      have hrev : ‖t‖ - ‖(-1 : ℂ)‖ ≤ ‖t - (-1 : ℂ)‖ := norm_sub_norm_le t (-1)
      simp only [norm_neg, norm_one, sub_neg_eq_add] at hrev
      have ht' : max 1 ‖r ^ 2 - 1‖ + 1 < ‖t‖ := ht
      linarith
    have hd_at : DifferentiableAt ℂ g (t + 1) :=
      (homBIntegrand_differentiableOn_exterior r M xi yj i j).differentiableAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds ht1)
    exact (hd_at.comp t (differentiableAt_id.add (differentiableAt_const 1))).differentiableWithinAt
  have hgShift_mero : MeromorphicAt (fun u : ℂ ↦ gShift u⁻¹ / u ^ 2) 0 := by
    have hm : MeromorphicAt (fun u : ℂ ↦ G u / (u - 0) ^ (d + 1)) 0 :=
      hG_an.meromorphicAt.fun_div
        (((MeromorphicAt.id 0).fun_sub (MeromorphicAt.const 0 0)).pow (d + 1))
    exact hm.congr hgerm.symm
  have hB_res : homB r c M xi yj i j = iteratedDeriv d G 0 / (d.factorial : ℂ) := by
    rw [homB_eq_of_gt hc hR_gt, homB_apply, normIntegral_homBIntegrand_shift,
      normIntegral_circleCycle_eq_residue_inv hR_pos hgShift_diff hgShift_mero hR_lt,
      residue_congr_nhdsNE hgerm, residue_div_sub_pow_of_analyticAt hG_an d]
  rw [hB_res]
  have hcd1 : ContDiffAt ℂ d (fun u : ℂ ↦ (1 + r ^ 2 * u) ^ ((M : ℤ) + cIdx)) 0 :=
    (analyticAt_one_add_mul_zpow (r ^ 2) _).contDiffAt.of_le le_top
  have hcd2 : ContDiffAt ℂ d (fun u : ℂ ↦ (1 + 1 * u) ^ ((d : ℤ) - 1 - cIdx)) 0 :=
    (analyticAt_one_add_mul_zpow 1 _).contDiffAt.of_le le_top
  have hG_eq : G = (fun u : ℂ ↦ (1 + r ^ 2 * u) ^ ((M : ℤ) + cIdx)) *
      (fun u : ℂ ↦ (1 + 1 * u) ^ ((d : ℤ) - 1 - cIdx)) := rfl
  rw [hG_eq, iteratedDeriv_mul hcd1 hcd2, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hfac : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hch : (d.choose l : ℂ) * (l.factorial : ℂ) * ((d - l).factorial : ℂ) =
      (d.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hld
  rw [iteratedDeriv_one_add_mul_zpow, iteratedDeriv_one_add_mul_zpow, one_pow, one_mul]
  rw [div_eq_iff hfac]
  linear_combination (genBinom ((M : ℤ) + cIdx) l * genBinom ((d : ℤ) - 1 - cIdx) (d - l) *
    (r ^ 2) ^ l) * hch

end GeneralEvaluation

section DiagonalAndLimit

/-- Diagonal identity `B_{i,i} = 1` when `x_i = y_i` (`main.tex:751`). -/
theorem homB_diag_eq_one_of_eq {r : ℂ} {c : ℝ} (hc : max 1 ‖r ^ 2 - 1‖ < c)
    (M x i : ℕ) :
    homB r c M x x i i = 1 := by
  rw [homB_eq_sum_genBinom hc M x x i i le_rfl]
  simp

/-- **Diagonal path-counting sum** (`eq:homogeneous-limit-diagonal-element`,
`main.tex:322-324, 756`): for `y < x`,
`B_{i,i} = ∑_{l=0}^{x-y-1} binom(M, l+1) binom(x-y-1, l) r^{2l+2}`. -/
theorem homB_diag_eq_sum_choose {r : ℂ} {c : ℝ} (hc : max 1 ‖r ^ 2 - 1‖ < c)
    (M x y i : ℕ) (hlt : y < x) :
    homB r c M x y i i =
      ∑ l ∈ Finset.range (x - y),
        (M.choose (l + 1) : ℂ) * ((x - y - 1).choose l : ℂ) * r ^ (2 * l + 2) := by
  rw [homB_eq_sum_genBinom hc M x y i i (le_of_lt hlt)]
  set d : ℕ := x - y
  have hd : 1 ≤ d := Nat.sub_pos_of_lt hlt
  have hd_int : ((d : ℤ) - 1 - ((i : ℤ) - (i : ℤ))) = ((d - 1 : ℕ) : ℤ) := by omega
  have hM_int : ((M : ℤ) + ((i : ℤ) - (i : ℤ))) = (M : ℤ) := by omega
  simp_rw [hd_int, hM_int, genBinom_natCast]
  rw [Finset.sum_range_succ']
  have h0 : ((d - 1).choose d : ℂ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by omega : d - 1 < d), Nat.cast_zero]
  simp only [Nat.sub_zero, h0, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hld : l ≤ d - 1 := by
    have := Finset.mem_range.mp hl
    omega
  rw [show d - (l + 1) = (d - 1) - l by omega, Nat.choose_symm hld, ← pow_mul,
    show 2 * (l + 1) = 2 * l + 2 by ring]

/-- Evaluation at `r = 1`: `B_{i,j}` reduces to a binomial coefficient independent of `i, j`. -/
theorem homB_one_eq {c : ℝ} (hc : 1 < c) (M xi yj i j : ℕ) :
    homB 1 c M xi yj i j =
      if yj ≤ xi then
        if M = 0 then (if xi = yj then 1 else 0)
        else ((M + (xi - yj) - 1).choose (xi - yj) : ℂ)
      else 0 := by
  have hc1 : max 1 ‖(1 : ℂ) ^ 2 - 1‖ < c := by simpa using hc
  by_cases hle : yj ≤ xi
  · rw [ite_eq_left hle, homB_eq_sum_genBinom hc1 M xi yj i j hle]
    set d : ℕ := xi - yj
    have hsum :
        (∑ l ∈ Finset.range (d + 1),
          genBinom ((M : ℤ) + ((i : ℤ) - (j : ℤ))) l *
            genBinom ((d : ℤ) - 1 - ((i : ℤ) - (j : ℤ))) (d - l) * ((1 : ℂ) ^ 2) ^ l) =
          genBinom ((M : ℤ) + (d : ℤ) - 1) d := by
      simp only [one_pow, mul_one]
      rw [← genBinom_add]
      congr 1; ring
    rw [hsum]
    split_ifs with hM hxy
    · have hd0 : d = 0 := by omega
      simp [hd0]
    · have hd_pos : 1 ≤ d := by omega
      have hcast : ((M : ℤ) + (d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) := by omega
      rw [hcast, genBinom_natCast, Nat.choose_eq_zero_of_lt (by omega : d - 1 < d), Nat.cast_zero]
    · have hcast : ((M : ℤ) + (d : ℤ) - 1) = ((M + d - 1 : ℕ) : ℤ) := by omega
      rw [hcast, genBinom_natCast]
  · rw [ite_eq_right hle]
    exact homB_eq_zero_of_lt hc1 M xi yj i j (Nat.lt_of_not_ge hle)

/-- **Limit `r → 1`** (`main.tex:325`): as `r → 1`, `B_{i,j}` converges to the binomial
coefficient of non-intersecting lattice paths. -/
theorem tendsto_homB_one {c : ℝ} (hc : 1 < c) (M xi yj i j : ℕ) :
    Filter.Tendsto (fun r : ℂ ↦ homB r c M xi yj i j) (nhds 1)
      (nhds (if yj ≤ xi then
        if M = 0 then (if xi = yj then 1 else 0)
        else ((M + (xi - yj) - 1).choose (xi - yj) : ℂ)
      else 0)) := by
  have hcont_rad : Continuous (fun r : ℂ ↦ max (1 : ℝ) ‖r ^ 2 - 1‖) :=
    continuous_const.max ((continuous_pow 2).sub continuous_const).norm
  have hnear : ∀ᶠ r : ℂ in 𝓝 1, max 1 ‖r ^ 2 - 1‖ < c :=
    hcont_rad.continuousAt.eventually (Iio_mem_nhds (by simpa using hc))
  by_cases hle : yj ≤ xi
  · let P (r : ℂ) : ℂ :=
      ∑ l ∈ Finset.range (xi - yj + 1),
        genBinom ((M : ℤ) + ((i : ℤ) - (j : ℤ))) l *
          genBinom (((xi - yj : ℕ) : ℤ) - 1 - ((i : ℤ) - (j : ℤ))) (xi - yj - l) * (r ^ 2) ^ l
    have hP_cont : Continuous P :=
      continuous_finsetSum _ fun l _ ↦
        continuous_const.mul ((continuous_pow 2).pow l)
    have hP_one : P 1 =
        (if yj ≤ xi then
          if M = 0 then (if xi = yj then 1 else 0)
          else ((M + (xi - yj) - 1).choose (xi - yj) : ℂ)
        else 0) := by
      rw [← homB_one_eq hc M xi yj i j]
      exact (homB_eq_sum_genBinom (by simpa using hc) M xi yj i j hle).symm
    rw [← hP_one]
    refine hP_cont.continuousAt.tendsto.congr' ?_
    exact hnear.mono fun r hr ↦ (homB_eq_sum_genBinom hr M xi yj i j hle).symm
  · rw [ite_eq_right hle]
    refine tendsto_const_nhds.congr' ?_
    exact hnear.mono fun r hr ↦ (homB_eq_zero_of_lt hr M xi yj i j (Nat.lt_of_not_ge hle)).symm

end DiagonalAndLimit

end Papers.arxiv_2606_22004
