module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.BiasedInvariance
public import Papers.arxiv_2604_22742.CarberyWright1D
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gaussian Carbery–Wright Inequality, Biased Invariance, and Hypercube Anti-Concentration

This module proves:

1. **Gaussian Carbery–Wright anti-concentration** (`carbery_wright_gaussian`): for any degree-`k`
   (`1 ≤ k`) multilinear polynomial `Q` on `ℝ^n` with `E[Q(G)^2] > 0` and any `α > 0`,
   `Pr[|Q(G)| ≤ α] ≤ cwGaussConst k * (α / √E[Q(G)^2])^(1 / k)`.
   The proof combines Bonami hypercontractivity (`L¹ ≥ (3 · 3^k)⁻¹ L²`), finite-step
   2D-projection Grünbaum localization (`CarberyWright1D.concave_half_integral_ge`), and
   Prékopa–Leindler log-concavity of Gaussian 1D marginals (`TauCeti`), feeding into
   `CarberyWright1D.carbery_wright_1d_logConcave`.
2. **Biased Invariance Principle** (`biased_invariance_principle`): combining
   `biased_regular_cdf_bounds` (`BiasedInvariance.lean`) with `carbery_wright_gaussian` yields
   `|Pr_{x ~ μ_p}[Q(x) ≤ u] - Pr_{G ~ N(0, I)}[Q(G) ≤ u]| ≤ C(λ, k) * ε^(1 / (3k + 1))`.
3. **Corollary B.2** (`hypercube_anticoncentration`, `s.ptfs-low-degree-concentration.tex:59-67`):
   for `ε`-regular degree-`k` multilinear `Q` with `Var(Q) = 1`, `p ∈ [λ, 1 - λ]`, `α > 0`,
   `Pr_{x ~ μ_p}[|Q(x) - u| ≤ α] ≤ C(λ, k) * (α^(1 / k) + ε^(1 / (3k + 1)))`.
-/

public section

open scoped BigOperators ENNReal Topology RealInnerProductSpace
open MeasureTheory ProbabilityTheory Cslib.BitString Set Filter

namespace Papers.arxiv_2604_22742

/-! ### Stage 4A: Gaussian `L¹` lower bound and multilinear Lipschitz / 1D-restriction helpers -/

/-- Elementary `L¹`-from-`L²` and `L⁴` bound for multilinear polynomials on standard Gaussian
space: `∫ |Q| dγ_n ≥ (1 / (3 * 3^k)) * √(∑ S, c S ^ 2)`. -/
theorem integral_abs_multilinearEval_ge_of_sq {n k : ℕ} (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), k < S.card → c S = 0) :
    (1 / (3 * (3 : ℝ) ^ k)) * √(∑ S : Finset (Fin n), c S ^ 2) ≤
      ∫ x, |multilinearEval c x| ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  set S₂ : ℝ := ∑ S : Finset (Fin n), c S ^ 2
  have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hS2_nn with hS20 | hS2_pos
  · rw [← hS20, Real.sqrt_zero, mul_zero]
    exact integral_nonneg fun _ => abs_nonneg _
  have hmem : ∀ _ : Fin n, HasInvarianceMoments (gaussianReal 0 1) := fun _ =>
    hasInvarianceMoments_gaussianReal
  have hm4 : ∀ _ : Fin n, MemLp id 4 (gaussianReal 0 1) := fun _ =>
    hasInvarianceMoments_gaussianReal.memLp_four
  have hint1 : Integrable (fun x => |multilinearEval c x|) γ := by
    simpa only [pow_one] using
      integrable_abs_multilinearEval_pow (fun _ : Fin n => gaussianReal 0 1) hm4 c (j := 1)
        (by norm_num)
  have hint2 : Integrable (fun x => multilinearEval c x ^ 2) γ :=
    integrable_multilinearEval_pow (fun _ : Fin n => gaussianReal 0 1) hm4 c (j := 2) (by norm_num)
  have hint4 : Integrable (fun x => multilinearEval c x ^ 4) γ :=
    integrable_multilinearEval_pow (fun _ : Fin n => gaussianReal 0 1) hm4 c (j := 4) le_rfl
  have hsq : ∫ x, multilinearEval c x ^ 2 ∂γ = S₂ :=
    integral_multilinearEval_sq_of_hasInvarianceMoments (fun _ : Fin n => gaussianReal 0 1) hmem c
  have h4le : ∫ x, multilinearEval c x ^ 4 ∂γ ≤ (9 : ℝ) ^ k * S₂ ^ 2 :=
    integral_multilinearEval_pow_four_le (fun _ : Fin n => gaussianReal 0 1) hmem hdeg
  let t : ℝ := √(2 * (9 : ℝ) ^ k * S₂)
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht_sq : t ^ 2 = 2 * (9 : ℝ) ^ k * S₂ := Real.sq_sqrt (by positivity)
  have hpt (x : Fin n → ℝ) :
      multilinearEval c x ^ 2 ≤
        t * |multilinearEval c x| + multilinearEval c x ^ 4 / t ^ 2 := by
    set y : ℝ := |multilinearEval c x|
    have hy0 : 0 ≤ y := abs_nonneg _
    have hsqy : multilinearEval c x ^ 2 = y ^ 2 := (sq_abs _).symm
    have h4y : multilinearEval c x ^ 4 = y ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [hsqy, h4y]
    by_cases hyt : y ≤ t
    · have h1 : y ^ 2 ≤ t * y := by nlinarith
      have h2 : 0 ≤ y ^ 4 / t ^ 2 := by positivity
      linarith
    · push Not at hyt
      have h1 : y ^ 2 ≤ y ^ 4 / t ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos ht_pos)]
        have : t ^ 2 ≤ y ^ 2 := by nlinarith
        nlinarith [sq_nonneg y]
      linarith [mul_nonneg ht_pos.le hy0]
  have hint_le : S₂ ≤ t * (∫ x, |multilinearEval c x| ∂γ) +
      (∫ x, multilinearEval c x ^ 4 ∂γ) / t ^ 2 := by
    rw [← hsq, ← integral_const_mul, ← integral_div,
      ← integral_add (hint1.const_mul t) (hint4.div_const (t ^ 2))]
    exact integral_mono hint2 ((hint1.const_mul t).add (hint4.div_const (t ^ 2))) hpt
  have h4div : (∫ x, multilinearEval c x ^ 4 ∂γ) / t ^ 2 ≤ S₂ / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos ht_pos), ht_sq]
    linarith
  have hhalf : S₂ / 2 ≤ t * ∫ x, |multilinearEval c x| ∂γ := by linarith
  have ht_le : t ≤ (3 / 2 : ℝ) * (3 : ℝ) ^ k * √S₂ := by
    have h9 : (9 : ℝ) ^ k = ((3 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have ht_eq : t = √2 * (3 : ℝ) ^ k * √S₂ := by
      dsimp only [t]
      rw [h9, mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), mul_assoc]
    have hs2 : √2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [ht_eq]
    have hnonneg : 0 ≤ (3 : ℝ) ^ k * √S₂ := by positivity
    nlinarith
  have hI_nn : 0 ≤ ∫ x, |multilinearEval c x| ∂γ := integral_nonneg fun _ => abs_nonneg _
  have hchain : S₂ / 2 ≤ ((3 / 2 : ℝ) * (3 : ℝ) ^ k * √S₂) * ∫ x, |multilinearEval c x| ∂γ :=
    hhalf.trans (mul_le_mul_of_nonneg_right ht_le hI_nn)
  have hsqrt_pos : 0 < √S₂ := Real.sqrt_pos.2 hS2_pos
  have hS2_eq : S₂ = √S₂ * √S₂ := (Real.mul_self_sqrt hS2_pos.le).symm
  rw [hS2_eq] at hchain
  have hcancel : √S₂ / 2 ≤ ((3 / 2 : ℝ) * (3 : ℝ) ^ k) * ∫ x, |multilinearEval c x| ∂γ := by
    nlinarith
  have h3k_pos : (0 : ℝ) < 3 * (3 : ℝ) ^ k := by positivity
  rw [one_div, inv_mul_eq_div, div_le_iff₀ h3k_pos]
  linarith

/-- Multilinear polynomial restriction along an affine line `t ↦ u + t • v` is a 1D polynomial
of `natDegree ≤ k`. -/
theorem exists_poly_multilinear_line {n k : ℕ} (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), k < S.card → c S = 0) (u v : Fin n → ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧
      ∀ t : ℝ, p.eval t = multilinearEval c (fun i => u i + t * v i) := by
  let p : Polynomial ℝ := ∑ S : Finset (Fin n),
    Polynomial.C (c S) * ∏ i ∈ S, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X)
  refine ⟨p, ?_, fun t => ?_⟩
  · refine (Polynomial.natDegree_sum_le Finset.univ (fun S : Finset (Fin n) =>
        Polynomial.C (c S) *
          ∏ i ∈ S, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X))).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun S _ => ?_⟩
    by_cases hS : S.card ≤ k
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i ∈ S, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X).natDegree
          ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum
            (f := fun i => (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X).natDegree)
            fun i _ => by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · simp
            · exact (Polynomial.natDegree_mul_le).trans (by simp)
        _ = S.card := by simp
        _ ≤ k := hS
    · push Not at hS
      have hc0 : c S = 0 := hdeg S hS
      simp only [Function.comp_apply, hc0, map_zero, zero_mul, Polynomial.natDegree_zero]
      exact Nat.zero_le k
  · rw [multilinearEval_def]
    dsimp only [p]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_mul, map_prod]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring

/-- Explicit Lipschitz bound for a multilinear polynomial on a box `[-R, R]^n`. -/
theorem multilinearEval_lipschitz_on_box {n : ℕ} (c : Finset (Fin n) → ℝ) {R : ℝ}
    (hR : 1 ≤ R) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : Fin n → ℝ,
      (∀ i, |x i| ≤ R) → (∀ i, |y i| ≤ R) →
      |multilinearEval c x - multilinearEval c y| ≤
        L * √(∑ i : Fin n, (x i - y i) ^ 2) := by
  let M : ℝ := ∑ S : Finset (Fin n), |c S| * R ^ n
  let L : ℝ := max 1 (M * √(n : ℝ))
  refine ⟨L, le_max_left _ _, fun x y hx hy => ?_⟩
  have hprod_diff (S : Finset (Fin n)) :
      |∏ i ∈ S, x i - ∏ i ∈ S, y i| ≤ R ^ n * ∑ i : Fin n, |x i - y i| := by
    have haux : ∀ T : Finset (Fin n),
        |∏ i ∈ T, x i - ∏ i ∈ T, y i| ≤ R ^ T.card * ∑ i ∈ T, |x i - y i| := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
          Finset.card_insert_of_notMem ha, pow_succ']
        have hsplit : x a * ∏ i ∈ T, x i - y a * ∏ i ∈ T, y i =
            (x a - y a) * ∏ i ∈ T, x i + y a * (∏ i ∈ T, x i - ∏ i ∈ T, y i) := by ring
        rw [hsplit]
        have hpx : |∏ i ∈ T, x i| ≤ R ^ T.card := by
          rw [Finset.abs_prod]
          calc ∏ i ∈ T, |x i| ≤ ∏ _i ∈ T, R := by gcongr with i _; exact hx i
            _ = R ^ T.card := by simp
        calc |(x a - y a) * ∏ i ∈ T, x i + y a * (∏ i ∈ T, x i - ∏ i ∈ T, y i)|
            ≤ |(x a - y a) * ∏ i ∈ T, x i| + |y a * (∏ i ∈ T, x i - ∏ i ∈ T, y i)| :=
              abs_add_le _ _
          _ = |x a - y a| * |∏ i ∈ T, x i| + |y a| * |∏ i ∈ T, x i - ∏ i ∈ T, y i| := by
              rw [abs_mul, abs_mul]
          _ ≤ |x a - y a| * R ^ T.card + R * (R ^ T.card * ∑ i ∈ T, |x i - y i|) := by
              gcongr
              exact hy a
          _ ≤ R * R ^ T.card * |x a - y a| + R * R ^ T.card * ∑ i ∈ T, |x i - y i| := by
              have h1 : R ^ T.card ≤ R * R ^ T.card := by
                have : 0 ≤ R ^ T.card := by positivity
                nlinarith
              nlinarith [abs_nonneg (x a - y a)]
          _ = R * R ^ T.card * (|x a - y a| + ∑ i ∈ T, |x i - y i|) := by ring
    calc |∏ i ∈ S, x i - ∏ i ∈ S, y i|
        ≤ R ^ S.card * ∑ i ∈ S, |x i - y i| := haux S
      _ ≤ R ^ n * ∑ i : Fin n, |x i - y i| := by
          refine mul_le_mul (pow_le_pow_right₀ hR (by simpa using Finset.card_le_univ S))
            (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hl1_le_l2 : ∑ i : Fin n, |x i - y i| ≤ √(n : ℝ) * √(∑ i : Fin n, (x i - y i) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => |x i - y i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsq := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg n)] at hsq
    exact hsq
  calc |multilinearEval c x - multilinearEval c y|
      = |∑ S : Finset (Fin n), c S * (∏ i ∈ S, x i - ∏ i ∈ S, y i)| := by
        rw [multilinearEval_def, multilinearEval_def, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ∑ S : Finset (Fin n), |c S * (∏ i ∈ S, x i - ∏ i ∈ S, y i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S : Finset (Fin n), |c S| * (R ^ n * ∑ i : Fin n, |x i - y i|) := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hprod_diff S) (abs_nonneg _)
    _ = M * ∑ i : Fin n, |x i - y i| := by
        simp only [M, Finset.sum_mul, mul_assoc]
    _ ≤ M * (√(n : ℝ) * √(∑ i : Fin n, (x i - y i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hl1_le_l2 (Finset.sum_nonneg fun _ _ => by positivity)
    _ = (M * √(n : ℝ)) * √(∑ i : Fin n, (x i - y i) ^ 2) := by ring
    _ ≤ L * √(∑ i : Fin n, (x i - y i) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-! ### Stage 4B: 2D Area, Triangle Determinant, and 2D Grünbaum Centroid Bisection -/

private theorem volume_prod_isAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The unit triangle `{(s, t) | 0 ≤ s, 0 ≤ t, s + t ≤ 1}` in `ℝ × ℝ` has Lebesgue measure `1/2`. -/
private theorem volume_unitTriangle :
    volume {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} = ENNReal.ofReal (1 / 2) := by
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}
  have hTm : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
  have hslice (x : ℝ) :
      volume (Prod.mk x ⁻¹' T) =
        (Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (1 - t)) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have heq : Prod.mk x ⁻¹' T = Icc 0 (1 - x) := by
        ext y; simp only [mem_preimage, T, mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ => ⟨hx.1, h1, by linarith⟩⟩
      rw [heq, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hemp : Prod.mk x ⁻¹' T = ∅ := by
        ext y; simp only [mem_preimage, T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩; exact hx ⟨h1, by linarith⟩
      rw [hemp, measure_empty]
  simp_rw [hslice]
  have heq_ind : (fun x => (Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (1 - t)) x) =
      fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator (fun t => 1 - t) x) := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  rw [heq_ind]
  have hint_eq : ∫⁻ x, ENNReal.ofReal (Set.indicator (Icc (0 : ℝ) 1) (fun t => 1 - t) x) =
      ENNReal.ofReal (∫ x in Icc (0 : ℝ) 1, (1 - x)) := by
    rw [← integral_indicator measurableSet_Icc]
    refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
    · exact ((continuous_const.sub continuous_id).integrableOn_Icc).integrable_indicator
        measurableSet_Icc
    · exact Filter.Eventually.of_forall fun x => by
        simp only [Pi.zero_apply]
        by_cases hx : x ∈ Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx]; linarith [hx.2]
        · rw [Set.indicator_of_notMem hx]
  rw [hint_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
    have h1 := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

/-- Determinant of a 2x2 matrix linear map on `ℝ × ℝ` via `Basis.finTwoProd`. -/
private theorem det_toLin_finTwoProd (a b c d : ℝ) :
    LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      !![a, b; c, d]) = a * d - b * c := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), LinearMap.toMatrix_toLin,
    Matrix.det_fin_two_of]

/-- For any bounded convex set `P ⊆ ℝ × ℝ` (with `volume P ≠ ⊤`) and any three points
`p, q, r ∈ P`, the triangle area `|(q - p) × (r - p)| / 2` is at most `volume.real P`. -/
theorem triangle_area_le_of_convex {P : Set (ℝ × ℝ)} (hPconv : Convex ℝ P)
    (hPfin : volume P ≠ ⊤) {p q r : ℝ × ℝ} (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) :
    |(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)| / 2 ≤ volume.real P := by
  let M : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      !![q.1 - p.1, r.1 - p.1; q.2 - p.2, r.2 - p.2]
  let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
  have himg : (fun z => p + M z) '' T ⊆ P := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have hcomb : (1 - s - t) • p + s • q + t • r ∈ P := by
      have h1 : (1 - s - t) + s + t = 1 := by ring
      by_cases hst0 : s + t = 0
      · have hs0 : s = 0 := by linarith
        have ht0 : t = 0 := by linarith
        simpa [hs0, ht0] using hp
      · have hst_pos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm hst0)
        have hqr : (s / (s + t)) • q + (t / (s + t)) • r ∈ P :=
          hPconv hq hr (div_nonneg hs hst_pos.le) (div_nonneg ht hst_pos.le)
            (by field_simp [hst_pos.ne'])
        have htot := hPconv hp hqr (by linarith : 0 ≤ 1 - s - t) hst_pos.le (by ring)
        have heq : (1 - s - t) • p + (s + t) • ((s / (s + t)) • q + (t / (s + t)) • r) =
            (1 - s - t) • p + s • q + t • r := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst_pos.ne',
            mul_div_cancel₀ _ hst_pos.ne', add_assoc]
        rwa [heq] at htot
    have heq2 : p + M (s, t) = (1 - s - t) • p + s • q + t • r := by
      ext <;> simp [M, Matrix.toLin_finTwoProd_apply] <;> ring
    change p + M (s, t) ∈ P
    rwa [heq2]
  have := volume_prod_isAddHaarMeasure
  have hvol_eq : volume ((fun z => p + M z) '' T) =
      ENNReal.ofReal (|(q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)| / 2) := by
    have himg_eq : (fun z => p + M z) '' T = (fun z => (-p) + z) ⁻¹' (M '' T) := by
      ext x; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by abel⟩
      · rintro ⟨z, hz, hxz⟩; exact ⟨z, hz, by rw [hxz]; abel⟩
    rw [himg_eq, measure_preimage_add, Measure.addHaar_image_linearMap, det_toLin_finTwoProd,
      volume_unitTriangle, ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]
  have hle_enn : ENNReal.ofReal (|(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)| / 2) ≤
      volume P := by
    have hcomm : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) =
        (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2) := by ring
    rw [hcomm, ← hvol_eq]
    exact measure_mono himg
  have hto := ENNReal.toReal_mono hPfin hle_enn
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Rotation linear map on `ℝ × ℝ` by angle `θ`. -/
private noncomputable def rotLin (θ : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

private theorem rotLin_apply (θ : ℝ) (q : ℝ × ℝ) :
    rotLin θ q = (Real.cos θ * q.1 + Real.sin θ * q.2, -Real.sin θ * q.1 + Real.cos θ * q.2) :=
  Matrix.toLin_finTwoProd_apply _ _ _ _ q

private theorem rotLin_comp_neg (θ : ℝ) (q : ℝ × ℝ) : rotLin (-θ) (rotLin θ q) = q := by
  ext <;> simp only [rotLin_apply, Real.cos_neg, Real.sin_neg]
  · linear_combination q.1 * Real.sin_sq_add_cos_sq θ
  · linear_combination q.2 * Real.sin_sq_add_cos_sq θ

private theorem rotLin_det (θ : ℝ) : LinearMap.det (rotLin θ) = 1 := by
  rw [rotLin, det_toLin_finTwoProd]
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith

private theorem rotLin_continuous (θ : ℝ) : Continuous (rotLin θ) := by
  have h : (rotLin θ : ℝ × ℝ → ℝ × ℝ) =
      fun q => (Real.cos θ * q.1 + Real.sin θ * q.2, -Real.sin θ * q.1 + Real.cos θ * q.2) :=
    funext (rotLin_apply θ)
  rw [h]; fun_prop

private theorem rotLin_measurePreserving (θ : ℝ) :
    MeasurePreserving (rotLin θ) (volume : Measure (ℝ × ℝ)) volume := by
  have := volume_prod_isAddHaarMeasure
  refine ⟨(rotLin_continuous θ).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (rotLin_continuous θ).measurable hs]
  have hpre : rotLin θ ⁻¹' s = rotLin (-θ) '' s := by
    ext q; simp only [mem_preimage, mem_image]
    exact ⟨fun hq => ⟨rotLin θ q, hq, rotLin_comp_neg θ q⟩,
      fun ⟨r, hr, hreq⟩ => by
        rw [← hreq]
        have := rotLin_comp_neg (-θ) r
        simp only [neg_neg] at this
        rwa [this]⟩
  rw [hpre, Measure.addHaar_image_linearMap, rotLin_det, abs_one, ENNReal.ofReal_one, one_mul]

/-- **2D Grünbaum half-space area bound**: for any compact convex set `P ⊆ ℝ × ℝ` with
`volume.real P > 0`, centroid `p₀ = (volume.real P)⁻¹ • ∫ p in P, p`, and any angle `θ`, the
half-space `{q | 0 ≤ (q.1 - p₀.1) * cos θ + (q.2 - p₀.2) * sin θ}` captures at most
`(12 / 13) * volume.real P`. -/
private theorem grunbaum_2d_halfspace {P : Set (ℝ × ℝ)} (hPcomp : IsCompact P)
    (hPconv : Convex ℝ P) (hPpos : 0 < volume.real P) (θ : ℝ) :
    let p₀ : ℝ × ℝ := ((volume.real P)⁻¹ * ∫ q in P, q.1, (volume.real P)⁻¹ * ∫ q in P, q.2)
    volume.real (P ∩ {q : ℝ × ℝ |
        0 ≤ (q.1 - p₀.1) * Real.cos θ + (q.2 - p₀.2) * Real.sin θ}) ≤
      (12 / 13 : ℝ) * volume.real P := by
  have := volume_prod_isAddHaarMeasure
  intro p₀
  have hPmeas : MeasurableSet P := hPcomp.measurableSet
  have hPfin : volume P ≠ ⊤ := hPcomp.measure_lt_top.ne
  -- Translate by `-p₀` and rotate by `θ` via `T(q) = rotLin θ (q - p₀)`.
  let T : ℝ × ℝ → ℝ × ℝ := fun q => rotLin θ (q - p₀)
  have hT_cont : Continuous T := (rotLin_continuous θ).comp (continuous_id.sub continuous_const)
  have hT_mp : MeasurePreserving T (volume : Measure (ℝ × ℝ)) volume := by
    have htr : MeasurePreserving (fun q : ℝ × ℝ => q - p₀) (volume : Measure (ℝ × ℝ)) volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (-p₀)
    exact (rotLin_measurePreserving θ).comp htr
  have hT_inj : Function.Injective T := fun q₁ q₂ h => by
    have h1 := congrArg (rotLin (-θ)) h
    simp only [T, rotLin_comp_neg] at h1
    exact sub_left_inj.1 h1
  let Q : Set (ℝ × ℝ) := T '' P
  have hQcomp : IsCompact Q := hPcomp.image hT_cont
  have hQmeas : MeasurableSet Q := hQcomp.measurableSet
  have hQfin : volume Q ≠ ⊤ := hQcomp.measure_lt_top.ne
  have hQconv : Convex ℝ Q := by
    rintro _ ⟨q₁, hq1, rfl⟩ _ ⟨q₂, hq2, rfl⟩ u v hu hv huv
    refine ⟨u • q₁ + v • q₂, hPconv hq1 hq2 hu hv huv, ?_⟩
    have hsub : u • q₁ + v • q₂ - p₀ = u • (q₁ - p₀) + v • (q₂ - p₀) := by
      ext
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination p₀.1 * huv
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination p₀.2 * huv
    simp only [T, hsub, map_add, map_smul]
  have hT_pre (s : Set (ℝ × ℝ)) : T ⁻¹' (T '' s) = s := Set.preimage_image_eq s hT_inj
  have hvol_Q : volume.real Q = volume.real P := by
    rw [Measure.real, Measure.real, ← hT_mp.measure_preimage hQmeas.nullMeasurableSet, hT_pre]
  have hQpos : 0 < volume.real Q := by rwa [hvol_Q]
  -- First coordinate has zero integral on `Q`.
  let T_homeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := T
      invFun := fun z => rotLin (-θ) z + p₀
      left_inv := fun q => by simp only [T, rotLin_comp_neg, sub_add_cancel]
      right_inv := fun z => by
        simp only [T, add_sub_cancel_right]
        have := rotLin_comp_neg (-θ) z; simpa using this
      continuous_toFun := hT_cont
      continuous_invFun := (rotLin_continuous (-θ)).add continuous_const }
  have hT_emb : MeasurableEmbedding T := T_homeo.toMeasurableEquiv.measurableEmbedding
  have hint_Q_fst : ∫ z in Q, z.1 = 0 := by
    have hchange : ∫ z in Q, z.1 = ∫ q in P, (T q).1 := by
      have h1 := hT_mp.setIntegral_preimage_emb hT_emb (fun z : ℝ × ℝ => z.1) Q
      rw [hT_pre] at h1
      exact h1.symm
    rw [hchange]
    have h_int1 : IntegrableOn (fun q : ℝ × ℝ => q.1) P volume :=
      continuous_fst.continuousOn.integrableOn_compact hPcomp
    have h_int2 : IntegrableOn (fun q : ℝ × ℝ => q.2) P volume :=
      continuous_snd.continuousOn.integrableOn_compact hPcomp
    have h_intc1 : IntegrableOn (fun _ : ℝ × ℝ => p₀.1) P volume :=
      integrableOn_const (hs := hPfin)
    have h_intc2 : IntegrableOn (fun _ : ℝ × ℝ => p₀.2) P volume :=
      integrableOn_const (hs := hPfin)
    have h_sub1 : IntegrableOn (fun q : ℝ × ℝ => q.1 - p₀.1) P volume := h_int1.sub h_intc1
    have h_sub2 : IntegrableOn (fun q : ℝ × ℝ => q.2 - p₀.2) P volume := h_int2.sub h_intc2
    have h_mul1 : IntegrableOn (fun q : ℝ × ℝ => Real.cos θ * (q.1 - p₀.1)) P volume :=
      h_sub1.const_mul (Real.cos θ)
    have h_mul2 : IntegrableOn (fun q : ℝ × ℝ => Real.sin θ * (q.2 - p₀.2)) P volume :=
      h_sub2.const_mul (Real.sin θ)
    have hform : (fun q : ℝ × ℝ => (T q).1) = fun q =>
        Real.cos θ * (q.1 - p₀.1) + Real.sin θ * (q.2 - p₀.2) := by
      ext q; simp [T, rotLin_apply]
    rw [hform, integral_add h_mul1 h_mul2, integral_const_mul, integral_const_mul,
      integral_sub h_int1 h_intc1, integral_sub h_int2 h_intc2,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    dsimp only [p₀]
    field_simp [hPpos.ne']
    ring
  -- Slice length `ℓ x := volume.real (Prod.mk x ⁻¹' Q)` on `S = Prod.fst '' Q = Icc a b`.
  let S : Set ℝ := Prod.fst '' Q
  have hScomp : IsCompact S := hQcomp.image continuous_fst
  have hSconv : Convex ℝ S := hQconv.linear_image (LinearMap.fst ℝ ℝ ℝ)
  have hQne : Q.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hQpos
  have hSne : S.Nonempty := hQne.image Prod.fst
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have ha_mem : a ∈ S := hScomp.isClosed.csInf_mem hSne hScomp.bddBelow
  have hb_mem : b ∈ S := hScomp.isClosed.csSup_mem hSne hScomp.bddAbove
  have hS_eq : S = Icc a b := by
    refine Subset.antisymm (fun x hx => ⟨csInf_le hScomp.bddBelow hx, le_csSup hScomp.bddAbove hx⟩)
      (fun x hx => hSconv.ordConnected.out ha_mem hb_mem hx)
  let ℓ : ℝ → ℝ := fun x => volume.real (Prod.mk x ⁻¹' Q)
  have hℓ_nn (x : ℝ) : 0 ≤ ℓ x := measureReal_nonneg
  have hℓ_zero_of_notMem (x : ℝ) (hx : x ∉ S) : ℓ x = 0 := by
    have hemp : Prod.mk x ⁻¹' Q = ∅ := by
      ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hxy; exact hx ⟨(x, y), hxy, rfl⟩
    simp [ℓ, hemp]
  have hℓ_conc : ConcaveOn ℝ (Icc a b) ℓ := by
    refine ⟨convex_Icc a b, fun x₁ hx₁ x₂ hx₂ u v hu hv huv => ?_⟩
    rw [← hS_eq] at hx₁ hx₂
    let I₁ : Set ℝ := Prod.mk x₁ ⁻¹' Q
    let I₂ : Set ℝ := Prod.mk x₂ ⁻¹' Q
    have hI1_ne : I₁.Nonempty := by obtain ⟨⟨_, y⟩, hyQ, rfl⟩ := hx₁; exact ⟨y, hyQ⟩
    have hI2_ne : I₂.Nonempty := by obtain ⟨⟨_, y⟩, hyQ, rfl⟩ := hx₂; exact ⟨y, hyQ⟩
    have hI1_comp : IsCompact I₁ := by
      have hcl : IsClosed I₁ := hQcomp.isClosed.preimage (continuous_const.prodMk continuous_id)
      have hbdd : Bornology.IsBounded I₁ :=
        (hQcomp.image continuous_snd).isBounded.subset fun y hy => ⟨(x₁, y), hy, rfl⟩
      exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
    have hI2_comp : IsCompact I₂ := by
      have hcl : IsClosed I₂ := hQcomp.isClosed.preimage (continuous_const.prodMk continuous_id)
      have hbdd : Bornology.IsBounded I₂ :=
        (hQcomp.image continuous_snd).isBounded.subset fun y hy => ⟨(x₂, y), hy, rfl⟩
      exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
    have hI1_conv : Convex ℝ I₁ := fun y₁ hy₁ y₂ hy₂ s t hs ht hst => by
      have h := hQconv hy₁ hy₂ hs ht hst
      simpa only [I₁, mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← add_mul, hst,
        one_mul] using h
    have hI2_conv : Convex ℝ I₂ := fun y₁ hy₁ y₂ hy₂ s t hs ht hst => by
      have h := hQconv hy₁ hy₂ hs ht hst
      simpa only [I₂, mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← add_mul, hst,
        one_mul] using h
    let c₁ := sInf I₁; let d₁ := sSup I₁
    let c₂ := sInf I₂; let d₂ := sSup I₂
    have hc1 : c₁ ∈ I₁ := hI1_comp.isClosed.csInf_mem hI1_ne hI1_comp.bddBelow
    have hd1 : d₁ ∈ I₁ := hI1_comp.isClosed.csSup_mem hI1_ne hI1_comp.bddAbove
    have hc2 : c₂ ∈ I₂ := hI2_comp.isClosed.csInf_mem hI2_ne hI2_comp.bddBelow
    have hd2 : d₂ ∈ I₂ := hI2_comp.isClosed.csSup_mem hI2_ne hI2_comp.bddAbove
    have hI1_eq : I₁ = Icc c₁ d₁ :=
      Subset.antisymm (fun y hy => ⟨csInf_le hI1_comp.bddBelow hy, le_csSup hI1_comp.bddAbove hy⟩)
        (fun y hy => hI1_conv.ordConnected.out hc1 hd1 hy)
    have hI2_eq : I₂ = Icc c₂ d₂ :=
      Subset.antisymm (fun y hy => ⟨csInf_le hI2_comp.bddBelow hy, le_csSup hI2_comp.bddAbove hy⟩)
        (fun y hy => hI2_conv.ordConnected.out hc2 hd2 hy)
    have hsub : Icc (u * c₁ + v * c₂) (u * d₁ + v * d₂) ⊆ Prod.mk (u • x₁ + v • x₂) ⁻¹' Q := by
      have hcl_mem : (u • x₁ + v • x₂, u * c₁ + v * c₂) ∈ Q := by
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hQconv hc1 hc2 hu hv huv
      have hcr_mem : (u • x₁ + v • x₂, u * d₁ + v * d₂) ∈ Q := by
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hQconv hd1 hd2 hu hv huv
      have hconv_mid : Convex ℝ (Prod.mk (u • x₁ + v • x₂) ⁻¹' Q) :=
        fun y₁ hy₁ y₂ hy₂ s t hs ht hst => by
          have h := hQconv hy₁ hy₂ hs ht hst
          simpa only [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← add_mul, hst,
            one_mul] using h
      exact fun y hy => hconv_mid.ordConnected.out hcl_mem hcr_mem hy
    have hfin_mid : volume (Prod.mk (u • x₁ + v • x₂) ⁻¹' Q) ≠ ⊤ := by
      have hsub2 : Prod.mk (u • x₁ + v • x₂) ⁻¹' Q ⊆ Prod.snd '' Q :=
        fun y hy => ⟨(u • x₁ + v • x₂, y), hy, rfl⟩
      exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub2)
        (hQcomp.image continuous_snd).measure_lt_top)
    have hcd1 : c₁ ≤ d₁ := csInf_le hI1_comp.bddBelow hd1
    have hcd2 : c₂ ≤ d₂ := csInf_le hI2_comp.bddBelow hd2
    have hℓ1 : ℓ x₁ = d₁ - c₁ := by
      change volume.real I₁ = _
      rw [hI1_eq, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hcd1)]
    have hℓ2 : ℓ x₂ = d₂ - c₂ := by
      change volume.real I₂ = _
      rw [hI2_eq, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hcd2)]
    have hle := measureReal_mono hsub hfin_mid
    rw [Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by nlinarith : 0 ≤ (u * d₁ + v * d₂) - (u * c₁ + v * c₂))] at hle
    change u * ℓ x₁ + v * ℓ x₂ ≤ volume.real (Prod.mk (u • x₁ + v • x₂) ⁻¹' Q)
    rw [hℓ1, hℓ2]
    linarith
  -- Fubini formulas linking integrals of `ℓ` and `x * ℓ x` to `volume.real Q` and `∫ z in Q, z.1`.
  have hQ_ind_int : Integrable (Q.indicator fun _ : ℝ × ℝ => (1 : ℝ)) volume :=
    (integrableOn_const (hs := hQfin)).integrable_indicator hQmeas
  have hQ_fst_int : Integrable (Q.indicator fun z : ℝ × ℝ => z.1) volume :=
    (continuous_fst.continuousOn.integrableOn_compact hQcomp).integrable_indicator hQmeas
  have hℓ_eq_int (x : ℝ) : ℓ x = ∫ y : ℝ, Q.indicator (fun _ => (1 : ℝ)) (x, y) := by
    have h1 (y : ℝ) : Q.indicator (fun _ => (1 : ℝ)) (x, y) =
        (Prod.mk x ⁻¹' Q).indicator (fun _ => (1 : ℝ)) y := by
      by_cases hy : (x, y) ∈ Q <;> simp [hy]
    simp_rw [h1]
    rw [integral_indicator (hQmeas.preimage measurable_prodMk_left),
      setIntegral_const, smul_eq_mul, mul_one]
  have hxℓ_eq_int (x : ℝ) : x * ℓ x = ∫ y : ℝ, Q.indicator (fun z : ℝ × ℝ => z.1) (x, y) := by
    have h1 (y : ℝ) : Q.indicator (fun z : ℝ × ℝ => z.1) (x, y) =
        (Prod.mk x ⁻¹' Q).indicator (fun _ => x) y := by
      by_cases hy : (x, y) ∈ Q <;> simp [hy]
    simp_rw [h1]
    rw [integral_indicator (hQmeas.preimage measurable_prodMk_left),
      setIntegral_const, smul_eq_mul, mul_comm]
  have hℓ_int : Integrable ℓ volume := by
    rw [Measure.volume_eq_prod] at hQ_ind_int
    have h' := hQ_ind_int.integral_prod_left
    convert h' using 1; ext x; exact hℓ_eq_int x
  have hxℓ_int : Integrable (fun x => x * ℓ x) volume := by
    rw [Measure.volume_eq_prod] at hQ_fst_int
    have h' := hQ_fst_int.integral_prod_left
    convert h' using 1; ext x; exact hxℓ_eq_int x
  have hvol_eq_int (E : Set ℝ) (hEm : MeasurableSet E) :
      volume.real (Q ∩ (E ×ˢ Set.univ)) = ∫ x in E, ℓ x := by
    have hEQm : MeasurableSet (Q ∩ (E ×ˢ Set.univ)) :=
      hQmeas.inter (hEm.prod MeasurableSet.univ)
    have hEQ_int : Integrable ((Q ∩ (E ×ˢ Set.univ)).indicator fun _ : ℝ × ℝ => (1 : ℝ))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrableOn_const (hs := ne_of_lt (lt_of_le_of_lt
        (measure_mono inter_subset_left) hQcomp.measure_lt_top))).integrable_indicator hEQm
    have h1 : volume.real (Q ∩ (E ×ˢ Set.univ)) =
        ∫ z, (Q ∩ (E ×ˢ Set.univ)).indicator (fun _ => (1 : ℝ)) z ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod, integral_indicator hEQm, setIntegral_const, smul_eq_mul,
        mul_one]
    rw [h1, integral_prod _ hEQ_int, ← integral_indicator hEm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, hℓ_eq_int x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : (x, y) ∈ Q <;> simp [hx, hy]
    · rw [Set.indicator_of_notMem hx]
      have h0 (y : ℝ) : (Q ∩ (E ×ˢ Set.univ)).indicator (fun _ => (1 : ℝ)) (x, y) = 0 := by
        simp [hx]
      dsimp only; simp_rw [h0]; exact integral_zero _ _
  have htot_ℓ : ∫ x in Icc a b, ℓ x = volume.real Q := by
    rw [← hvol_eq_int (Icc a b) measurableSet_Icc]
    have hsub : Q ⊆ Icc a b ×ˢ Set.univ := fun z hz => by
      rw [← hS_eq]; exact ⟨⟨z, hz, rfl⟩, mem_univ _⟩
    rw [inter_eq_left.2 hsub]
  have htot_xℓ : ∫ x in Icc a b, x * ℓ x = 0 := by
    have h1 : ∫ x, x * ℓ x = ∫ z in Q, z.1 := by
      rw [← integral_indicator hQmeas, Measure.volume_eq_prod, integral_prod _ (by
        rwa [← Measure.volume_eq_prod])]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hxℓ_eq_int x))
    rw [← integral_indicator measurableSet_Icc]
    have heq : (Icc a b).indicator (fun x => x * ℓ x) = fun x => x * ℓ x := by
      ext x; by_cases hx : x ∈ Icc a b
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hℓ_zero_of_notMem x (by rwa [hS_eq]), mul_zero]
    rw [heq, h1, hint_Q_fst]
  -- Deduce `a < 0 < b` and `0 < ℓ 0`.
  have hab : a < b := by
    by_contra hge
    have heq : a = b := le_antisymm (csInf_le hScomp.bddBelow hb_mem) (le_of_not_gt hge)
    rw [heq] at htot_ℓ
    have h0 : ∫ x in Icc b b, ℓ x = 0 := by
      rw [Icc_self, setIntegral_measure_zero ℓ (by simp)]
    linarith
  have ha_neg : a < 0 := by
    by_contra hge; push Not at hge
    have hpos_int : 0 < ∫ x in Icc a b, x * ℓ x := by
      -- Since `0 ≤ a < b`, for `x ∈ Icc ( (a+b)/2 ) b` we have `x ≥ (a+b)/2 > 0`, and actually
      -- `∫_{Icc a b} x * ℓ x = 0` with `x * ℓ x ≥ 0` on `Icc a b` forces `x * ℓ x = 0` a.e. on
      -- `Icc a b`, hence `ℓ x = 0` a.e. on `Icc a b` (since `{0}` has measure 0), so `∫ ℓ = 0`!
      have hae0 : (fun x => x * ℓ x) =ᵐ[volume.restrict (Icc a b)] 0 := by
        exact (integral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx =>
            mul_nonneg (hge.trans hx.1) (hℓ_nn x)))
          hxℓ_int.integrableOn).1 htot_xℓ
      have hℓae0 : ℓ =ᵐ[volume.restrict (Icc a b)] 0 := by
        filter_upwards [hae0, ae_restrict_of_ae (show ∀ᵐ x ∂volume, x ≠ (0 : ℝ) from by
          rw [ae_iff]; simp)] with x hx hx0
        exact (mul_eq_zero.1 hx).resolve_left hx0
      have h0 : ∫ x in Icc a b, ℓ x = 0 := by rw [integral_congr_ae hℓae0]; simp
      linarith
    linarith
  have hb_pos : 0 < b := by
    by_contra hle; push Not at hle
    have hae0 : (fun x => -(x * ℓ x)) =ᵐ[volume.restrict (Icc a b)] 0 := by
      have hneg0 : ∫ x in Icc a b, -(x * ℓ x) = 0 := by rw [integral_neg, htot_xℓ, neg_zero]
      exact (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx =>
          neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (hx.2.trans hle) (hℓ_nn x))))
        hxℓ_int.integrableOn.neg).1 hneg0
    have hℓae0 : ℓ =ᵐ[volume.restrict (Icc a b)] 0 := by
      filter_upwards [hae0, ae_restrict_of_ae (show ∀ᵐ x ∂volume, x ≠ (0 : ℝ) from by
        rw [ae_iff]; simp)] with x hx hx0
      have h1 : x * ℓ x = 0 := neg_eq_zero.1 hx
      exact (mul_eq_zero.1 h1).resolve_left hx0
    have h0 : ∫ x in Icc a b, ℓ x = 0 := by rw [integral_congr_ae hℓae0]; simp
    linarith
  have hℓ0_pos : 0 < ℓ 0 := by
    rcases eq_or_lt_of_le (hℓ_nn 0) with h0 | hpos
    · exfalso
      have hzero_oo (x : ℝ) (hx : x ∈ Ioo a b) : ℓ x = 0 := by
        by_cases hx0 : x = 0
        · rw [hx0, ← h0]
        · rcases lt_or_gt_of_ne hx0 with hxn | hxp
          · -- `0` is a strict convex combination of `x` and `b`.
            let t : ℝ := b / (b - x)
            have ht0 : 0 < t := div_pos hb_pos (by linarith)
            have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
            have hcomb : t • x + (1 - t) • b = 0 := by
              simp only [smul_eq_mul, t]; field_simp [(by linarith : b - x ≠ 0)]; ring
            have hcv := hℓ_conc.2 ⟨hx.1.le, hx.2.le⟩ ⟨ha_neg.le.trans hb_pos.le, le_rfl⟩
              ht0.le (sub_nonneg.2 ht1.le) (by ring)
            rw [hcomb, ← h0] at hcv
            simp only [smul_eq_mul] at hcv
            have : t * ℓ x ≤ 0 := by nlinarith [hℓ_nn b]
            have : ℓ x ≤ 0 := nonpos_of_mul_nonpos_right this ht0
            exact le_antisymm this (hℓ_nn x)
          · let t : ℝ := (-a) / (x - a)
            have ht0 : 0 < t := div_pos (by linarith) (by linarith)
            have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
            have hcomb : t • x + (1 - t) • a = 0 := by
              simp only [smul_eq_mul, t]; field_simp [(by linarith : x - a ≠ 0)]; ring
            have hcv := hℓ_conc.2 ⟨hx.1.le, hx.2.le⟩ ⟨le_rfl, ha_neg.le.trans hb_pos.le⟩
              ht0.le (sub_nonneg.2 ht1.le) (by ring)
            rw [hcomb, ← h0] at hcv
            simp only [smul_eq_mul] at hcv
            have : t * ℓ x ≤ 0 := by nlinarith [hℓ_nn a]
            have : ℓ x ≤ 0 := nonpos_of_mul_nonpos_right this ht0
            exact le_antisymm this (hℓ_nn x)
      have h0int : ∫ x in Icc a b, ℓ x = 0 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
        exact setIntegral_eq_zero_of_forall_eq_zero hzero_oo
      linarith
    · exact hpos
  -- Apply `concave_half_integral_ge` from `CarberyWright1D.lean`!
  have hsplit_int (g : ℝ → ℝ) (hg : Integrable g volume) :
      ∫ x in Icc a b, g x = (∫ x in a..0, g x) + (∫ x in (0 : ℝ)..b, g x) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable) (hg.intervalIntegrable)]
  have hres := concave_half_integral_ge ha_neg hb_pos hℓ_conc (fun x _ => hℓ_nn x) hℓ0_pos
    hℓ_int.intervalIntegrable hℓ_int.intervalIntegrable
    hxℓ_int.intervalIntegrable hxℓ_int.intervalIntegrable (by rw [← hsplit_int _ hxℓ_int, htot_xℓ])
  -- Connect `volume.real (P ∩ H^+)` to `∫ x in (0 : ℝ)..b, ℓ x`.
  have hH_eq : P ∩ {q : ℝ × ℝ |
      0 ≤ (q.1 - p₀.1) * Real.cos θ + (q.2 - p₀.2) * Real.sin θ} =
      T ⁻¹' (Q ∩ (Icc 0 b ×ˢ Set.univ)) := by
    ext q; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, and_true,
      Set.mem_Icc]
    constructor
    · rintro ⟨hqP, hpos⟩
      have hTqQ : T q ∈ Q := ⟨q, hqP, rfl⟩
      have hTqS : (T q).1 ∈ Icc a b := by rw [← hS_eq]; exact ⟨T q, hTqQ, rfl⟩
      refine ⟨hTqQ, ?_, hTqS.2⟩
      simp only [T, rotLin_apply, Prod.fst_sub, Prod.snd_sub]
      nlinarith
    · rintro ⟨hTqQ, h0, _⟩
      have hqP : q ∈ P := by rwa [← hT_pre P]
      refine ⟨hqP, ?_⟩
      simp only [T, rotLin_apply, Prod.fst_sub, Prod.snd_sub] at h0
      nlinarith
  rw [hH_eq, Measure.real, hT_mp.measure_preimage
    ((hQmeas.inter (measurableSet_Icc.prod MeasurableSet.univ)).nullMeasurableSet),
    ← Measure.real, hvol_eq_int (Icc 0 b) measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb_pos.le,
    ← hvol_Q, ← htot_ℓ, hsplit_int ℓ hℓ_int]
  linarith [hres.1]

/-! ### Stage 4C: 2D-Projection Bisection and Localization under Gaussian Measure -/

/-- Any affine hyperplane involving two distinct coordinates `i ≠ j` with direction
`(cos θ, sin θ)` has standard Gaussian measure `0`. -/
private theorem gaussian_hyperplane_null {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ c : ℝ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {x : Fin n → ℝ | x i * Real.cos θ + x j * Real.sin θ = c} = 0 := by
  let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let a : Fin n → ℝ := fun r => if r = i then Real.cos θ else if r = j then Real.sin θ else 0
  have ha_dot : a ⬝ᵥ a = 1 := by
    simp only [dotProduct, a]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
        (if r = i then Real.cos θ else if r = j then Real.sin θ else 0) *
        (if r = i then Real.cos θ else if r = j then Real.sin θ else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have h1 : r ≠ j := Finset.ne_of_mem_erase hr
      have h2 : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      simp [h1, h2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hij.symm]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hfx (x : Fin n → ℝ) : a ⬝ᵥ x = x i * Real.cos θ + x j * Real.sin θ := by
    simp only [dotProduct, a]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
        (if r = i then Real.cos θ else if r = j then Real.sin θ else 0) * x r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have h1 : r ≠ j := Finset.ne_of_mem_erase hr
      have h2 : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      simp [h1, h2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hij.symm]; ring
  have hmap := pi_gaussianReal_map_dotProduct a
  have hnorm : ‖WithLp.toLp 2 a‖₊ ^ 2 = (1 : NNReal) := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_one, coe_nnNorm]
    rw [← sqrt_dotProduct_self_eq_norm, ha_dot, Real.sqrt_one, one_pow]
  rw [hnorm] at hmap
  have hmeas : Measurable (fun x : Fin n → ℝ => a ⬝ᵥ x) := by
    simp_rw [hfx]; fun_prop
  have hset : {x : Fin n → ℝ | x i * Real.cos θ + x j * Real.sin θ = c} =
      (fun x => a ⬝ᵥ x) ⁻¹' {c} := by
    ext x; simp [hfx]
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton c), hmap,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton c)]
  simp

/-- One 2D-projection Grünbaum bisection step preserving strict positivity of two Gaussian
integrals while shrinking the `(i, j)`-projection area by `≤ 12 / 13`. -/
private theorem gaussian_bisect_pair {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg1 : Integrable g₁ (Measure.pi fun _ : Fin n => gaussianReal 0 1))
    (hg2 : Integrable g₂ (Measure.pi fun _ : Fin n => gaussianReal 0 1))
    {K : Set (Fin n → ℝ)} (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hJ1 : 0 < ∫ x in K, g₁ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1))
    (hJ2 : 0 < ∫ x in K, g₂ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1))
    {i j : Fin n} (hij : i ≠ j) :
    ∃ K' : Set (Fin n → ℝ), K' ⊆ K ∧ IsCompact K' ∧ Convex ℝ K' ∧
      0 < ∫ x in K', g₁ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
      0 < ∫ x in K', g₂ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
      volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' K') ≤
        (12 / 13 : ℝ) * volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' K) := by
  let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let π : (Fin n → ℝ) → ℝ × ℝ := fun x => (x i, x j)
  have hπ_cont : Continuous π := (continuous_apply i).prodMk (continuous_apply j)
  let P : Set (ℝ × ℝ) := π '' K
  have hPcomp : IsCompact P := hKcomp.image hπ_cont
  have hPconv : Convex ℝ P :=
    hKconv.linear_image ((LinearMap.proj i).prod (LinearMap.proj j))
  by_cases hP0 : volume.real P = 0
  · refine ⟨K, Subset.rfl, hKcomp, hKconv, hJ1, hJ2, ?_⟩
    rw [hP0]; norm_num
  have hPpos : 0 < volume.real P := lt_of_le_of_ne measureReal_nonneg (Ne.symm hP0)
  let p₀ : ℝ × ℝ := ((volume.real P)⁻¹ * ∫ q in P, q.1, (volume.real P)⁻¹ * ∫ q in P, q.2)
  let H (θ : ℝ) : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | 0 ≤ (x i - p₀.1) * Real.cos θ + (x j - p₀.2) * Real.sin θ}
  have hH_closed (θ : ℝ) : IsClosed (H θ) :=
    isClosed_le continuous_const
      ((((continuous_apply i).sub continuous_const).mul continuous_const).add
        (((continuous_apply j).sub continuous_const).mul continuous_const))
  have hH_conv (θ : ℝ) : Convex ℝ (H θ) := fun x hx y hy u v hu hv huv => by
    simp only [H, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have h1 : (u * x i + v * y i - p₀.1) * Real.cos θ + (u * x j + v * y j - p₀.2) * Real.sin θ =
        u * ((x i - p₀.1) * Real.cos θ + (x j - p₀.2) * Real.sin θ) +
        v * ((y i - p₀.1) * Real.cos θ + (y j - p₀.2) * Real.sin θ) := by
      linear_combination (p₀.1 * Real.cos θ + p₀.2 * Real.sin θ) * huv
    rw [h1]
    exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
  have hL_null (θ : ℝ) :
      γ {x : Fin n → ℝ | (x i - p₀.1) * Real.cos θ + (x j - p₀.2) * Real.sin θ = 0} = 0 := by
    have heq : {x : Fin n → ℝ | (x i - p₀.1) * Real.cos θ + (x j - p₀.2) * Real.sin θ = 0} =
        {x : Fin n → ℝ | x i * Real.cos θ + x j * Real.sin θ =
          p₀.1 * Real.cos θ + p₀.2 * Real.sin θ} := by
      ext x; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [heq]; exact gaussian_hyperplane_null hij θ _
  -- Continuity of `θ ↦ ∫ x in K ∩ H θ, g x ∂γ` by dominated convergence.
  have hI_cont (g : (Fin n → ℝ) → ℝ) (hg : Integrable g γ) :
      Continuous (fun θ : ℝ => ∫ x in K ∩ H θ, g x ∂γ) := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    have heq (θ : ℝ) : ∫ x in K ∩ H θ, g x ∂γ = ∫ x, (K ∩ H θ).indicator g x ∂γ :=
      (integral_indicator (hKcomp.measurableSet.inter (hH_closed θ).measurableSet)).symm
    simp_rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (Filter.Eventually.of_forall fun θ =>
        (hg.indicator
          (hKcomp.measurableSet.inter (hH_closed θ).measurableSet)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ => Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ K ∩ H θ <;> simp [hx])
      hg.norm ?_
    have hae : ∀ᵐ x ∂γ, (x i - p₀.1) * Real.cos θ₀ + (x j - p₀.2) * Real.sin θ₀ ≠ 0 := by
      rw [ae_iff]; simpa using hL_null θ₀
    filter_upwards [hae] with x hx
    let φ : ℝ → ℝ := fun θ => (x i - p₀.1) * Real.cos θ + (x j - p₀.2) * Real.sin θ
    have hφ_cont : Continuous φ :=
      (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hev : ∀ᶠ θ in 𝓝 θ₀, φ θ < 0 := hφ_cont.continuousAt.eventually (Iio_mem_nhds hneg)
      have hconst : ∀ᶠ θ in 𝓝 θ₀, (K ∩ H θ).indicator g x = 0 := by
        filter_upwards [hev] with θ hθ
        exact Set.indicator_of_notMem (fun (h : x ∈ K ∩ H θ) => not_lt_of_ge h.2 hθ) g
      have h0 : (K ∩ H θ₀).indicator g x = 0 :=
        Set.indicator_of_notMem (fun (h : x ∈ K ∩ H θ₀) => not_lt_of_ge h.2 hneg) g
      rw [h0]
      exact tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)
    · have hev : ∀ᶠ θ in 𝓝 θ₀, 0 < φ θ := hφ_cont.continuousAt.eventually (Ioi_mem_nhds hpos)
      have hconst : ∀ᶠ θ in 𝓝 θ₀, (K ∩ H θ).indicator g x = (K ∩ H θ₀).indicator g x := by
        filter_upwards [hev] with θ hθ
        by_cases hxK : x ∈ K
        · simp [H, hxK, hθ.le, hpos.le, φ]
        · simp [hxK]
      exact tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)
  -- Complementary half-spaces sum to the full integral over `K`.
  have hI_add_pi (g : (Fin n → ℝ) → ℝ) (hg : Integrable g γ) (θ : ℝ) :
      (∫ x in K ∩ H θ, g x ∂γ) + (∫ x in K ∩ H (θ + Real.pi), g x ∂γ) = ∫ x in K, g x ∂γ := by
    have hunion : (K ∩ H θ) ∪ (K ∩ H (θ + Real.pi)) = K := by
      ext x
      simp only [mem_union, mem_inter_iff, H, mem_ofPred_eq, Real.cos_add_pi, Real.sin_add_pi]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hxK
        rcases le_total 0 ((x i - p₀.1) * Real.cos θ + (x j - p₀.2) * Real.sin θ) with h | h
        · exact Or.inl ⟨hxK, h⟩
        · exact Or.inr ⟨hxK, by linarith⟩
    have hinter_null : γ ((K ∩ H θ) ∩ (K ∩ H (θ + Real.pi))) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (hL_null θ)
      have h1 := hx.1.2; have h2 := hx.2.2
      simp only [H, mem_ofPred_eq, Real.cos_add_pi, Real.sin_add_pi] at h1 h2
      simp only [mem_ofPred_eq]; linarith
    have hK2m : MeasurableSet ((K ∩ H (θ + Real.pi)) \ (K ∩ H θ)) :=
      (hKcomp.measurableSet.inter (hH_closed _).measurableSet).diff
        (hKcomp.measurableSet.inter (hH_closed θ).measurableSet)
    have hdiff_ae : ((K ∩ H (θ + Real.pi)) \ (K ∩ H θ) : Set (Fin n → ℝ)) =ᵐ[γ]
        K ∩ H (θ + Real.pi) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx => hx.2 hx.1.1) measure_empty,
        measure_mono_null (fun x hx => ?_) hinter_null⟩
      have hx2 : x ∈ K ∩ H θ := by by_contra h; exact hx.2 ⟨hx.1, h⟩
      exact ⟨hx2, hx.1⟩
    rw [← setIntegral_congr_set hdiff_ae,
      ← setIntegral_union disjoint_sdiff_self_right hK2m hg.integrableOn hg.integrableOn,
      union_sdiff_self, hunion]
  let J₁ : ℝ := ∫ x in K, g₁ x ∂γ
  let J₂ : ℝ := ∫ x in K, g₂ x ∂γ
  let I₁ : ℝ → ℝ := fun θ => ∫ x in K ∩ H θ, g₁ x ∂γ
  let I₂ : ℝ → ℝ := fun θ => ∫ x in K ∩ H θ, g₂ x ∂γ
  let Φ : ℝ → ℝ := fun θ => I₁ θ * J₂ - I₂ θ * J₁
  have hΦ_cont : Continuous Φ :=
    ((hI_cont g₁ hg1).mul continuous_const).sub ((hI_cont g₂ hg2).mul continuous_const)
  have hΦ_pi : Φ Real.pi = -Φ 0 := by
    have h1 := hI_add_pi g₁ hg1 0
    have h2 := hI_add_pi g₂ hg2 0
    simp only [zero_add] at h1 h2
    dsimp only [Φ, I₁, I₂, J₁, J₂] at *
    nlinarith
  have hexists_zero : ∃ θ ∈ Icc (0 : ℝ) Real.pi, Φ θ = 0 := by
    rcases le_total (Φ 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hΦ_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hΦ_cont.continuousOn ⟨by linarith, hge⟩
  obtain ⟨θ, _, hΦ0⟩ := hexists_zero
  have hsum1 := hI_add_pi g₁ hg1 θ
  have hsum2 := hI_add_pi g₂ hg2 θ
  -- Pick whichever of `θ` or `θ + π` has `I₁ > 0` (then `I₂ > 0` automatically from `Φ θ = 0`).
  have hchoose : ∃ ψ : ℝ, 0 < I₁ ψ ∧ 0 < I₂ ψ := by
    by_cases hpos : 0 < I₁ θ
    · refine ⟨θ, hpos, ?_⟩
      have heq : I₁ θ * J₂ = I₂ θ * J₁ := sub_eq_zero.1 hΦ0
      nlinarith
    · refine ⟨θ + Real.pi, ?_, ?_⟩
      · dsimp only [I₁, J₁] at hpos hsum1 hJ1 ⊢; linarith
      · have heq : I₁ θ * J₂ = I₂ θ * J₁ := sub_eq_zero.1 hΦ0
        have hpos' : 0 < I₁ (θ + Real.pi) := by dsimp only [I₁, J₁] at hpos hsum1 hJ1 ⊢; linarith
        have heq' : I₁ (θ + Real.pi) * J₂ = I₂ (θ + Real.pi) * J₁ := by
          dsimp only [I₁, I₂, J₁, J₂] at heq hsum1 hsum2 ⊢; nlinarith
        nlinarith
  obtain ⟨ψ, hI1_pos, hI2_pos⟩ := hchoose
  refine ⟨K ∩ H ψ, inter_subset_left, hKcomp.inter_right (hH_closed ψ),
    hKconv.inter (hH_conv ψ), hI1_pos, hI2_pos, ?_⟩
  have hsub : π '' (K ∩ H ψ) ⊆
      P ∩ {q : ℝ × ℝ | 0 ≤ (q.1 - p₀.1) * Real.cos ψ + (q.2 - p₀.2) * Real.sin ψ} := by
    rintro _ ⟨x, ⟨hxK, hxH⟩, rfl⟩
    exact ⟨⟨x, hxK, rfl⟩, hxH⟩
  have hfin : volume (P ∩ {q : ℝ × ℝ |
      0 ≤ (q.1 - p₀.1) * Real.cos ψ + (q.2 - p₀.2) * Real.sin ψ}) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) hPcomp.measure_lt_top)
  exact (measureReal_mono hsub hfin).trans (grunbaum_2d_halfspace hPcomp hPconv hPpos ψ)

/-- Iterating 2D Grünbaum bisection over all pairs `(i, j)` shrinks every 2D projection area
below any prescribed `η > 0`. -/
theorem gaussian_localize_small_projections {n : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg1 : Integrable g₁ (Measure.pi fun _ : Fin n => gaussianReal 0 1))
    (hg2 : Integrable g₂ (Measure.pi fun _ : Fin n => gaussianReal 0 1))
    {K₀ : Set (Fin n → ℝ)} (hK0comp : IsCompact K₀) (hK0conv : Convex ℝ K₀)
    (hJ1 : 0 < ∫ x in K₀, g₁ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1))
    (hJ2 : 0 < ∫ x in K₀, g₂ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set (Fin n → ℝ), K ⊆ K₀ ∧ IsCompact K ∧ Convex ℝ K ∧
      0 < ∫ x in K, g₁ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
      0 < ∫ x in K, g₂ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
      ∀ i j : Fin n, i ≠ j →
        volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' K) ≤ η := by
  let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  -- Shrink a single pair `(i, j)` by iterating `gaussian_bisect_pair` `N` times.
  have hshrink_pair (K : Set (Fin n → ℝ)) (hKc : IsCompact K) (hKcv : Convex ℝ K)
      (h1 : 0 < ∫ x in K, g₁ x ∂γ) (h2 : 0 < ∫ x in K, g₂ x ∂γ)
      (i j : Fin n) (hij : i ≠ j) :
      ∃ K' : Set (Fin n → ℝ), K' ⊆ K ∧ IsCompact K' ∧ Convex ℝ K' ∧
        0 < ∫ x in K', g₁ x ∂γ ∧ 0 < ∫ x in K', g₂ x ∂γ ∧
        volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' K') ≤ η := by
    have hiter : ∀ m : ℕ, ∃ Km : Set (Fin n → ℝ), Km ⊆ K ∧ IsCompact Km ∧ Convex ℝ Km ∧
        0 < ∫ x in Km, g₁ x ∂γ ∧ 0 < ∫ x in Km, g₂ x ∂γ ∧
        volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' Km) ≤
          (12 / 13 : ℝ) ^ m * volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' K) := by
      intro m
      induction m with
      | zero => exact ⟨K, Subset.rfl, hKc, hKcv, h1, h2, by simp⟩
      | succ m ih =>
        obtain ⟨Km, hsub, hmc, hmcv, hm1, hm2, hmarea⟩ := ih
        obtain ⟨Km', hsub', hm'c, hm'cv, hm'1, hm'2, hm'area⟩ :=
          gaussian_bisect_pair hg1 hg2 hmc hmcv hm1 hm2 hij
        refine ⟨Km', hsub'.trans hsub, hm'c, hm'cv, hm'1, hm'2, ?_⟩
        calc volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' Km')
            ≤ (12 / 13 : ℝ) * volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' Km) := hm'area
          _ ≤ (12 / 13 : ℝ) * ((12 / 13 : ℝ) ^ m *
                volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' K)) :=
              mul_le_mul_of_nonneg_left hmarea (by norm_num)
          _ = (12 / 13 : ℝ) ^ (m + 1) *
                volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' K) := by rw [pow_succ']; ring
    set A₀ : ℝ := volume.real ((fun x : Fin n → ℝ => (x i, x j)) '' K)
    have htend : Tendsto (fun m : ℕ => (12 / 13 : ℝ) ^ m * A₀) atTop (𝓝 (0 * A₀)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const A₀
    rw [zero_mul] at htend
    obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds hη)).exists
    obtain ⟨Km, hsub, hmc, hmcv, hm1, hm2, harea⟩ := hiter m
    exact ⟨Km, hsub, hmc, hmcv, hm1, hm2, harea.trans hm.le⟩
  -- Fold over the finite list of all off-diagonal pairs `(i, j)`.
  have hfold : ∀ L : List (Fin n × Fin n), (∀ p ∈ L, p.1 ≠ p.2) →
      ∃ K : Set (Fin n → ℝ), K ⊆ K₀ ∧ IsCompact K ∧ Convex ℝ K ∧
        0 < ∫ x in K, g₁ x ∂γ ∧ 0 < ∫ x in K, g₂ x ∂γ ∧
        ∀ p ∈ L, volume.real ((fun x : Fin n → ℝ => (x p.1, x p.2)) '' K) ≤ η := by
    intro L
    induction L with
    | nil => intro _; exact ⟨K₀, Subset.rfl, hK0comp, hK0conv, hJ1, hJ2, by simp⟩
    | cons hd tl ih =>
      intro hne
      obtain ⟨K₁, hsub1, h1c, h1cv, h1J1, h1J2, htl⟩ :=
        ih fun p hp => hne p (List.mem_cons_of_mem hd hp)
      obtain ⟨K₂, hsub2, h2c, h2cv, h2J1, h2J2, hhd⟩ :=
        hshrink_pair K₁ h1c h1cv h1J1 h1J2 hd.1 hd.2 (hne hd List.mem_cons_self)
      refine ⟨K₂, hsub2.trans hsub1, h2c, h2cv, h2J1, h2J2, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hptl
      · exact hhd
      · have hfin : volume ((fun x : Fin n → ℝ => (x p.1, x p.2)) '' K₁) ≠ ⊤ :=
          (h1c.image ((continuous_apply p.1).prodMk (continuous_apply p.2))).measure_lt_top.ne
        exact (measureReal_mono (Set.image_mono hsub2) hfin).trans (htl p hptl)
  let pairs : List (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).toList
  obtain ⟨K, hsub, hKc, hKcv, h1, h2, hall⟩ := hfold pairs (fun p hp => by
    rw [Finset.mem_toList, Finset.mem_filter] at hp; exact hp.2)
  refine ⟨K, hsub, hKc, hKcv, h1, h2, fun i j hij => hall (i, j) ?_⟩
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hij⟩


end Papers.arxiv_2604_22742
