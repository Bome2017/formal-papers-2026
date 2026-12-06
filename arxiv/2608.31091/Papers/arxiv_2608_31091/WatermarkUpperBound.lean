module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Minimax
   bounds for watermarked and masked recursive discrete distribution estimation",
   arXiv:2608.31091 (v1), https://arxiv.org/abs/2608.31091v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_31091.WatermarkEstimator

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Watermarked Minimax Upper Bound (Theorem 2)

Formalizes the exact Laplace expectation inequality `integral_inv_add_three_mul_le`, the
sample-size weight comparison `watermarkStageWeight_ge_eight_log_two_mul_sup`, and the
minimax upper bound of Theorem 2.

## Main declarations

* `Papers.arxiv_2608_31091.supportSimplex_nonempty`: nonemptiness of the positive support of
  any `Simplex kW`.
* `Papers.arxiv_2608_31091.integral_inv_add_three_mul_le`: exact Laplace expectation bound
  $\mathbb{E}[(D + 3 \sum_r a(W_r))^{-1}] \le (D + d)^{-1}$ under $8 (\log 2) M \le d$.
* `Papers.arxiv_2608_31091.watermarkStageWeight_ge_eight_log_two_mul_sup`: implication from the
  left-hand sample-size condition in Eq. (8) to the Laplace bound condition.
* `Papers.arxiv_2608_31091.watermark_minimaxRisk_upper_bound_of_lower`,
  `Papers.arxiv_2608_31091.watermark_minimaxRisk_upper_bound`: sharp and full-hypothesis
  Theorem 2 watermarked minimax $\ell_2^2$ risk upper bounds.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Theorem 2 (Eqs. (7)–(8), lines 216–228) and Appendix B.2 (lines 411–445).

## Formalization Notes

See `Papers/arxiv_2608_31091/WatermarkErrata.lean` and `README.md#formalization-notes` for
explicit Lean counterexamples to the unprojected fallback estimator in the source proof of Eq. (8)
(lines 435–439 and 444–445).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Papers.arxiv_2608_31091

/-! ### Exact Laplace expectation lemma -/

section LaplaceExpectation

/-- Support of any simplex distribution is nonempty. -/
lemma supportSimplex_nonempty {kW : ℕ} (q : Simplex kW) :
    (Finset.univ.filter fun w : Fin kW ↦ 0 < q.1 w).Nonempty := by
  obtain ⟨w, hw⟩ := q.2.exists_pos
  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩

private lemma exp_neg_le_one_sub_five_eighths {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - (5 / 8 : ℝ) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg_one, Real.exp_zero, mul_one] at hconv
  have hexp_inv : Real.exp (-1 : ℝ) < 3 / 8 := by
    rw [Real.exp_neg]
    have hgt : (8 / 3 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    exact (inv_strictAnti₀ (by norm_num) hgt).trans_eq (by norm_num)
  have hmul : (5 / 8 : ℝ) * x ≤ (1 - Real.exp (-1)) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx0
  linarith

private lemma sum_mul_exp_neg_pow_le {m kW : ℕ} (hm : 0 < m) (qbar : Simplex kW)
    (a : Fin kW → ℝ) (ha_nn : ∀ w, 0 ≤ a w) (ha_le : ∀ w, a w ≤ 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∑ v : Fin kW, qbar.1 v * Real.exp (-c * a v)) ^ m ≤
      Real.exp (-(5 / 8 : ℝ) * c * ((m : ℝ) * ∑ v : Fin kW, qbar.1 v * a v)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set d : ℝ := (m : ℝ) * ∑ v : Fin kW, qbar.1 v * a v
  have hterm : ∀ v : Fin kW,
      qbar.1 v * Real.exp (-c * a v) ≤ qbar.1 v - ((5 / 8 : ℝ) * c) * (qbar.1 v * a v) :=
    fun v ↦ by
      have hexp := exp_neg_le_one_sub_five_eighths (mul_nonneg hc0 (ha_nn v))
        (by nlinarith [ha_nn v, ha_le v])
      have hexp' : Real.exp (-c * a v) ≤ 1 - (5 / 8 : ℝ) * (c * a v) := by
        simpa only [neg_mul] using hexp
      have h1 := mul_le_mul_of_nonneg_left hexp' (qbar.2.nonneg v)
      linarith
  have hfac : ∑ v : Fin kW, qbar.1 v * Real.exp (-c * a v) ≤ 1 - (5 / 8 : ℝ) * c * (d / m) := by
    calc
      ∑ v : Fin kW, qbar.1 v * Real.exp (-c * a v)
        ≤ ∑ v : Fin kW, (qbar.1 v - ((5 / 8 : ℝ) * c) * (qbar.1 v * a v)) :=
          Finset.sum_le_sum fun v _ ↦ hterm v
      _ = 1 - (5 / 8 : ℝ) * c * (d / m) := by
          rw [Finset.sum_sub_distrib, qbar.2.sum_eq_one, ← Finset.mul_sum]
          dsimp [d]; field_simp [hm_pos.ne']
  calc
    (∑ v : Fin kW, qbar.1 v * Real.exp (-c * a v)) ^ m
      ≤ (Real.exp (-(5 / 8 : ℝ) * c * (d / m))) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun v _ ↦ mul_nonneg (qbar.2.nonneg v)
          (Real.exp_pos _).le)
          (hfac.trans (by linarith [Real.add_one_le_exp (-(5 / 8 : ℝ) * c * (d / m))])) m
    _ = Real.exp ((m : ℝ) * (-(5 / 8 : ℝ) * c * (d / m))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp (-(5 / 8 : ℝ) * c * d) := by congr 1; field_simp [hm_pos.ne']

private lemma laplace_piecewise_algebraic_bound {D d : ℝ} (hD : 1 ≤ D)
    (hd : 8 * Real.log 2 ≤ d) :
    1 / (D + (15 / 8 : ℝ) * d) + Real.exp (-D / 3 - (5 / 8 : ℝ) * d) / D ≤ 1 / (D + d) := by
  set u : ℝ := D - 1; set L : ℝ := 8 * Real.log 2; set δ : ℝ := d - L
  have hu : 0 ≤ u := sub_nonneg.mpr hD
  have hδ : 0 ≤ δ := sub_nonneg.mpr hd
  have hL_gt : (5.545 : ℝ) < L := by have := Real.log_two_gt_d9; dsimp [L]; linarith
  have hL_lt : L < (5.546 : ℝ) := by have := Real.log_two_lt_d9; dsimp [L]; linarith
  have hD_pos : 0 < D := by linarith
  have hd_pos : 0 < d := by linarith
  have h15_pos : 0 < D + (15 / 8 : ℝ) * d := by positivity
  have hDd_pos : 0 < D + d := by positivity
  have hexpd : 32 + 20 * δ ≤ Real.exp ((5 / 8 : ℝ) * d) := by
    have h5log : Real.exp (5 * Real.log 2) = 32 := by
      rw [show (5 : ℝ) * Real.log 2 = ((5 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [show (5 / 8 : ℝ) * d = 5 * Real.log 2 + (5 / 8 : ℝ) * δ by dsimp [δ, L]; ring,
      Real.exp_add, h5log]
    linarith [Real.add_one_le_exp ((5 / 8 : ℝ) * δ)]
  have hprod_exp : (1 + D / 3) * (32 + 20 * δ) ≤ Real.exp (D / 3 + (5 / 8 : ℝ) * d) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (D / 3)]) hexpd (by positivity)
      (by positivity)
  have hcore : (D + d) * (D + (15 / 8 : ℝ) * d) ≤
      (7 / 8 : ℝ) * D * d * ((1 + D / 3) * (32 + 20 * δ)) := by
    let P : ℝ := 4 * (32 * L + (32 + 20 * L) * δ + 20 * δ ^ 2) +
      5 * u * (32 * L + 32 * δ) + u ^ 2 * (32 * L)
    have hL0 : 0 ≤ L := by linarith
    have hP_nonneg : 0 ≤ 5 * u * (20 * L * δ + 20 * δ ^ 2) +
        u ^ 2 * ((32 + 20 * L) * δ + 20 * δ ^ 2) := by positivity
    have hP1 : P ≤ (4 + 5 * u + u ^ 2) * (32 * L + (32 + 20 * L) * δ + 20 * δ ^ 2) := by
      have : (4 + 5 * u + u ^ 2) * (32 * L + (32 + 20 * L) * δ + 20 * δ ^ 2) - P =
          5 * u * (20 * L * δ + 20 * δ ^ 2) + u ^ 2 * ((32 + 20 * L) * δ + 20 * δ ^ 2) := by
        dsimp [P]; ring
      linarith
    have hP2 : (D + d) * (D + (15 / 8 : ℝ) * d) ≤ (7 / 24 : ℝ) * P := by
      rw [show D = 1 + u by dsimp [u]; ring, show d = L + δ by dsimp [δ]; ring]
      dsimp [P]; nlinarith [sq_nonneg u, sq_nonneg δ, mul_nonneg hu hδ]
    have hP3 : (7 / 24 : ℝ) * ((4 + 5 * u + u ^ 2) *
        (32 * L + (32 + 20 * L) * δ + 20 * δ ^ 2)) =
        (7 / 8 : ℝ) * D * d * ((1 + D / 3) * (32 + 20 * δ)) := by
      rw [show D = 1 + u by dsimp [u]; ring, show d = L + δ by dsimp [δ]; ring]; ring
    linarith
  have hmain : Real.exp (-D / 3 - (5 / 8 : ℝ) * d) * ((D + d) * (D + (15 / 8 : ℝ) * d)) ≤
      (7 / 8 : ℝ) * D * d := by
    have h1 := hcore.trans (mul_le_mul_of_nonneg_left hprod_exp (by positivity))
    rw [show -D / 3 - (5 / 8 : ℝ) * d = -(D / 3 + (5 / 8 : ℝ) * d) by ring, Real.exp_neg]
    calc
      (Real.exp (D / 3 + (5 / 8 : ℝ) * d))⁻¹ * ((D + d) * (D + (15 / 8 : ℝ) * d))
        ≤ (Real.exp (D / 3 + (5 / 8 : ℝ) * d))⁻¹ *
            ((7 / 8 : ℝ) * D * d * Real.exp (D / 3 + (5 / 8 : ℝ) * d)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = (7 / 8 : ℝ) * D * d := by
          have hexp_ne : Real.exp (D / 3 + (5 / 8 : ℝ) * d) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp_ne]
  have hdiff : 1 / (D + d) - 1 / (D + (15 / 8 : ℝ) * d) =
      ((7 / 8 : ℝ) * d) / ((D + d) * (D + (15 / 8 : ℝ) * d)) := by
    field_simp [hDd_pos.ne', h15_pos.ne']; ring
  have hexp_div : Real.exp (-D / 3 - (5 / 8 : ℝ) * d) / D ≤
      ((7 / 8 : ℝ) * d) / ((D + d) * (D + (15 / 8 : ℝ) * d)) := by
    rw [div_le_div_iff₀ hD_pos (mul_pos hDd_pos h15_pos)]; linarith
  linarith

private lemma integral_inv_add_three_mul_normalized {D : ℝ} (hD : 1 ≤ D) {m kW : ℕ}
    (hm : 0 < m) (qbar : Simplex kW) (a : Fin kW → ℝ)
    (ha_nn : ∀ w, 0 ≤ a w) (ha_le : ∀ w, a w ≤ 1)
    (hd : 8 * Real.log 2 ≤ (m : ℝ) * ∑ w : Fin kW, qbar.1 w * a w) :
    ∫ w : Fin m → Fin kW, 1 / (D + 3 * ∑ r : Fin m, a (w r))
        ∂(Measure.pi fun _ : Fin m ↦ qbar.toMeasure) ≤
      1 / (D + (m : ℝ) * ∑ w : Fin kW, qbar.1 w * a w) := by
  let μ := Measure.pi fun _ : Fin m ↦ qbar.toMeasure
  let d : ℝ := (m : ℝ) * ∑ w : Fin kW, qbar.1 w * a w
  let c : (Fin m → Fin kW) → ℝ := fun w ↦ D + 3 * ∑ r : Fin m, a (w r)
  have hc_pos : ∀ w, 0 < c w := fun w ↦ by
    have : 0 ≤ ∑ r : Fin m, a (w r) := Finset.sum_nonneg fun r _ ↦ ha_nn (w r)
    dsimp [c]; linarith
  let Φ : ℝ → ℝ := fun s ↦
    Real.exp (-D * s) * (∑ v : Fin kW, qbar.1 v * Real.exp (-3 * s * a v)) ^ m
  have hΦ_eq : ∀ s : ℝ,
      (∑ w : Fin m → Fin kW, μ.real {w} * Real.exp (-c w * s)) = Φ s := fun s ↦ by
    have hexp_w : ∀ w : Fin m → Fin kW,
        μ.real {w} * Real.exp (-c w * s) =
          Real.exp (-D * s) * ∏ r : Fin m, (qbar.1 (w r) * Real.exp (-3 * s * a (w r))) :=
      fun w ↦ by
        rw [measureReal_pi_singleton]
        have harg : -c w * s = -D * s + ∑ r : Fin m, (-3 * s * a (w r)) := by
          dsimp [c]; simp only [← Finset.mul_sum]; ring
        rw [harg, Real.exp_add, Real.exp_sum]
        simp only [Simplex.toMeasure_real_singleton]; rw [Finset.prod_mul_distrib]; ring
    simp_rw [hexp_w, ← Finset.mul_sum]; dsimp [Φ]; congr 1
    rw [← Fintype.prod_sum (fun (_ : Fin m) (v : Fin kW) ↦ qbar.1 v * Real.exp (-3 * s * a v))]
    simp
  have hterm_int : ∀ w : Fin m → Fin kW,
      IntegrableOn (fun s ↦ μ.real {w} * Real.exp (-c w * s)) (Set.Ioi (0 : ℝ)) := fun w ↦
    (integrableOn_exp_mul_Ioi (by linarith [hc_pos w]) 0).const_mul (μ.real {w})
  have hΦ_int : IntegrableOn Φ (Set.Ioi (0 : ℝ)) := by
    rw [show Φ = fun s ↦ ∑ w : Fin m → Fin kW, μ.real {w} * Real.exp (-c w * s) from
      funext fun s ↦ (hΦ_eq s).symm]
    exact integrable_finsetSum Finset.univ fun w _ ↦ hterm_int w
  have hlap_eq : ∫ w : Fin m → Fin kW, 1 / c w ∂μ = ∫ s in Set.Ioi (0 : ℝ), Φ s := by
    rw [integral_fintype Integrable.of_finite]
    have hinv : ∀ w : Fin m → Fin kW,
        μ.real {w} • (1 / c w) =
          ∫ s in Set.Ioi (0 : ℝ), μ.real {w} * Real.exp (-c w * s) := fun w ↦ by
      rw [smul_eq_mul, integral_const_mul, integral_exp_mul_Ioi (by linarith [hc_pos w]) 0,
        mul_zero, Real.exp_zero]
      field_simp [(hc_pos w).ne']
    simp_rw [hinv]; rw [← integral_finsetSum Finset.univ fun w _ ↦ hterm_int w]; simp_rw [hΦ_eq]
  have hsplit : ∫ s in Set.Ioi (0 : ℝ), Φ s =
      (∫ s in Set.Ioc (0 : ℝ) (1 / 3), Φ s) + ∫ s in Set.Ioi (1 / 3 : ℝ), Φ s := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 3),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hΦ_int.mono_set Set.Ioc_subset_Ioi_self)
        (hΦ_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
  have hpiece1 : ∫ s in Set.Ioc (0 : ℝ) (1 / 3), Φ s ≤ 1 / (D + (15 / 8 : ℝ) * d) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hrate_pos : 0 < D + (15 / 8 : ℝ) * d := by
      have : 0 ≤ d := mul_nonneg hm_pos.le
        (Finset.sum_nonneg fun v _ ↦ mul_nonneg (qbar.2.nonneg v) (ha_nn v))
      linarith
    let g : ℝ → ℝ := fun s ↦ Real.exp (-(D + (15 / 8 : ℝ) * d) * s)
    have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_exp_mul_Ioi (by linarith) 0
    have hle : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 3), Φ s ≤ g s := fun s hs ↦ by
      have hpow := sum_mul_exp_neg_pow_le hm qbar a ha_nn ha_le (c := 3 * s)
        (by linarith [hs.1]) (by linarith [hs.2])
      have harg_eq : -(5 / 8 : ℝ) * (3 * s) * ((m : ℝ) * ∑ v : Fin kW, qbar.1 v * a v) =
          -(15 / 8 : ℝ) * s * d := by dsimp [d]; ring
      have hpow' : (∑ v : Fin kW, qbar.1 v * Real.exp (-3 * s * a v)) ^ m ≤
          Real.exp (-(15 / 8 : ℝ) * s * d) := by
        simpa only [show ∀ v, -(3 * s) * a v = -3 * s * a v by intro; ring, harg_eq] using hpow
      calc
        Φ s ≤ Real.exp (-D * s) * Real.exp (-(15 / 8 : ℝ) * s * d) :=
            mul_le_mul_of_nonneg_left hpow' (Real.exp_pos _).le
        _ = g s := by rw [← Real.exp_add]; congr 1; ring
    calc
      ∫ s in Set.Ioc (0 : ℝ) (1 / 3), Φ s
        ≤ ∫ s in Set.Ioc (0 : ℝ) (1 / 3), g s :=
          setIntegral_mono_on (hΦ_int.mono_set Set.Ioc_subset_Ioi_self)
            (hg_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hle
      _ ≤ ∫ s in Set.Ioi (0 : ℝ), g s :=
          setIntegral_mono_set hg_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            Set.Ioc_subset_Ioi_self.eventuallySubset
      _ = 1 / (D + (15 / 8 : ℝ) * d) := by
          dsimp [g]; rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
          field_simp [hrate_pos.ne']
  have hpiece2 : ∫ s in Set.Ioi (1 / 3 : ℝ), Φ s ≤ Real.exp (-D / 3 - (5 / 8 : ℝ) * d) / D := by
    have hD_pos : 0 < D := by linarith
    let h : ℝ → ℝ := fun s ↦ Real.exp (-D * s) * Real.exp (-(5 / 8 : ℝ) * d)
    have hle : ∀ s ∈ Set.Ioi (1 / 3 : ℝ), Φ s ≤ h s := fun s hs ↦ by
      have hs13 : 1 / 3 < s := Set.mem_Ioi.mp hs
      have hsum_le : ∑ v : Fin kW, qbar.1 v * Real.exp (-3 * s * a v) ≤
          ∑ v : Fin kW, qbar.1 v * Real.exp (-1 * a v) :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [ha_nn v])) (qbar.2.nonneg v)
      have hpow1 := sum_mul_exp_neg_pow_le hm qbar a ha_nn ha_le (c := 1) zero_le_one le_rfl
      have hpow : (∑ v : Fin kW, qbar.1 v * Real.exp (-3 * s * a v)) ^ m ≤
          Real.exp (-(5 / 8 : ℝ) * d) :=
        (pow_le_pow_left₀ (Finset.sum_nonneg fun v _ ↦ mul_nonneg (qbar.2.nonneg v)
          (Real.exp_pos _).le) hsum_le m).trans (by simpa only [mul_one] using hpow1)
      exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    calc
      ∫ s in Set.Ioi (1 / 3 : ℝ), Φ s
        ≤ ∫ s in Set.Ioi (1 / 3 : ℝ), h s :=
          setIntegral_mono_on (hΦ_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
            ((integrableOn_exp_mul_Ioi (by linarith) (1 / 3)).mul_const _) measurableSet_Ioi hle
      _ = (∫ s in Set.Ioi (1 / 3 : ℝ), Real.exp (-D * s)) * Real.exp (-(5 / 8 : ℝ) * d) :=
          integral_mul_const _ _
      _ = Real.exp (-D / 3 - (5 / 8 : ℝ) * d) / D := by
          rw [integral_exp_mul_Ioi (by linarith) (1 / 3)]
          have hexp_eq : Real.exp (-D * (1 / 3)) * Real.exp (-(5 / 8 : ℝ) * d) =
              Real.exp (-D / 3 - (5 / 8 : ℝ) * d) := by rw [← Real.exp_add]; congr 1; ring
          calc
            (-Real.exp (-D * (1 / 3)) / -D) * Real.exp (-(5 / 8 : ℝ) * d)
              = (Real.exp (-D * (1 / 3)) * Real.exp (-(5 / 8 : ℝ) * d)) / D := by
                field_simp [hD_pos.ne']
            _ = Real.exp (-D / 3 - (5 / 8 : ℝ) * d) / D := by rw [hexp_eq]
  rw [hlap_eq, hsplit]
  exact (add_le_add hpiece1 hpiece2).trans (laplace_piecewise_algebraic_bound hD hd)

/-- Exact Laplace expectation bound: for `1 ≤ D`, `qbar : Simplex kW`, and nonnegative weights
`a : Fin kW → ℝ` bounded by `1` on the support of `qbar`, with mean
`d := (m : ℝ) * ∑ w : Fin kW, qbar.1 w * a w` and support maximum `M`, if `kW = 1` or
`8 * Real.log 2 * M ≤ d`, then
`∫ w, 1 / (D + 3 * ∑ r, a (w r)) ∂(Measure.pi fun _ ↦ qbar.toMeasure) ≤ 1 / (D + d)`. -/
lemma integral_inv_add_three_mul_le {D : ℝ} (hD : 1 ≤ D) {m kW : ℕ} [NeZero kW]
    (qbar : Simplex kW) (a : Fin kW → ℝ) (ha_nn : ∀ w, 0 ≤ a w)
    (ha_le : ∀ w, 0 < qbar.1 w → a w ≤ 1)
    (hcond : kW = 1 ∨
      8 * Real.log 2 * ((Finset.univ.filter fun w : Fin kW ↦ 0 < qbar.1 w).sup'
        (supportSimplex_nonempty qbar) a) ≤ (m : ℝ) * ∑ w : Fin kW, qbar.1 w * a w) :
    ∫ w : Fin m → Fin kW, 1 / (D + 3 * ∑ r : Fin m, a (w r))
        ∂(Measure.pi fun _ : Fin m ↦ qbar.toMeasure) ≤
      1 / (D + (m : ℝ) * ∑ w : Fin kW, qbar.1 w * a w) := by
  let μ := Measure.pi fun _ : Fin m ↦ qbar.toMeasure
  let d : ℝ := (m : ℝ) * ∑ w : Fin kW, qbar.1 w * a w
  have hd_nn : 0 ≤ d :=
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun w _ ↦ mul_nonneg (qbar.2.nonneg w) (ha_nn w))
  by_cases hd0 : d = 0
  · have hpt : ∀ w : Fin m → Fin kW, 1 / (D + 3 * ∑ r : Fin m, a (w r)) ≤ 1 / (D + d) := fun w ↦ by
      rw [hd0, add_zero]
      have : 0 ≤ ∑ r : Fin m, a (w r) := Finset.sum_nonneg fun r _ ↦ ha_nn (w r)
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    calc
      ∫ w : Fin m → Fin kW, 1 / (D + 3 * ∑ r : Fin m, a (w r)) ∂μ
        ≤ ∫ _w : Fin m → Fin kW, 1 / (D + d) ∂μ :=
          integral_mono Integrable.of_finite (integrable_const _) hpt
      _ = 1 / (D + d) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    rcases hcond with hkW1 | hbig
    · subst hkW1
      have hq0 : qbar.1 0 = 1 := by simpa [Fin.sum_univ_one] using qbar.2.sum_eq_one
      have hd_eq : d = (m : ℝ) * a 0 := by dsimp [d]; rw [Fin.sum_univ_one, hq0, one_mul]
      have hpt : ∀ w : Fin m → Fin 1,
          1 / (D + 3 * ∑ r : Fin m, a (w r)) ≤ 1 / (D + d) := fun w ↦ by
        have hw : ∀ r : Fin m, w r = 0 := fun r ↦ Subsingleton.elim _ _
        simp_rw [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hd_eq]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      calc
        ∫ w : Fin m → Fin 1, 1 / (D + 3 * ∑ r : Fin m, a (w r)) ∂μ
          ≤ ∫ _w : Fin m → Fin 1, 1 / (D + d) ∂μ :=
            integral_mono Integrable.of_finite (integrable_const _) hpt
        _ = 1 / (D + d) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    · have hm_pos : 0 < m := by
        by_contra hm0; simp [d, Nat.eq_zero_of_not_pos hm0] at hd_pos
      have hsum_pos : 0 < ∑ w : Fin kW, qbar.1 w * a w :=
        (mul_pos_iff_of_pos_left (by exact_mod_cast hm_pos)).mp hd_pos
      obtain ⟨w₀, _, hw₀_pos⟩ : ∃ w₀ ∈ (Finset.univ : Finset (Fin kW)),
          0 < qbar.1 w₀ * a w₀ := by
        by_contra! hle; linarith [Finset.sum_nonpos fun w hw ↦ hle w hw]
      have hq₀_pos : 0 < qbar.1 w₀ := by
        by_contra hq0; simp [le_antisymm (not_lt.mp hq0) (qbar.2.nonneg w₀)] at hw₀_pos
      have ha₀_pos : 0 < a w₀ := by
        by_contra ha0; simp [le_antisymm (not_lt.mp ha0) (ha_nn w₀)] at hw₀_pos
      let S_pos := Finset.univ.filter fun w : Fin kW ↦ 0 < qbar.1 w
      let M : ℝ := S_pos.sup' (supportSimplex_nonempty qbar) a
      have hM_pos : 0 < M := lt_of_lt_of_le ha₀_pos
        (Finset.le_sup' a (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hq₀_pos⟩))
      have hM_le : M ≤ 1 := Finset.sup'_le _ _ fun w hw ↦ ha_le w (Finset.mem_filter.mp hw).2
      let a' : Fin kW → ℝ := fun w ↦ if 0 < qbar.1 w then a w / M else 0
      let D' : ℝ := D / M
      let d' : ℝ := d / M
      have hD' : 1 ≤ D' := (one_le_div hM_pos).mpr (hM_le.trans hD)
      have ha'_nn : ∀ w, 0 ≤ a' w := fun w ↦ by
        dsimp [a']; split_ifs; exacts [div_nonneg (ha_nn w) hM_pos.le, le_rfl]
      have ha'_le : ∀ w, a' w ≤ 1 := fun w ↦ by
        dsimp [a']; split_ifs with hw
        · exact (div_le_one hM_pos).mpr
            (Finset.le_sup' a (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩))
        · exact zero_le_one
      have hd'_eq : d' = (m : ℝ) * ∑ w : Fin kW, qbar.1 w * a' w := by
        dsimp [d', d]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        dsimp [a']; split_ifs with hw
        · ring
        · simp [le_antisymm (not_lt.mp hw) (qbar.2.nonneg w)]
      have hnorm := integral_inv_add_three_mul_normalized hD' hm_pos qbar a' ha'_nn ha'_le
        (by rw [← hd'_eq]; exact (le_div_iff₀ hM_pos).mpr hbig)
      have hlhs_eq : ∫ w : Fin m → Fin kW, 1 / (D + 3 * ∑ r : Fin m, a (w r)) ∂μ =
          (1 / M) * ∫ w : Fin m → Fin kW, 1 / (D' + 3 * ∑ r : Fin m, a' (w r)) ∂μ := by
        rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [measureReal_pi_singleton, smul_eq_mul, smul_eq_mul]
        by_cases hall : ∀ r : Fin m, 0 < qbar.1 (w r)
        · have ha_eq : ∀ r : Fin m, a (w r) = M * a' (w r) := fun r ↦ by
            dsimp [a']; simp only [hall r, ↓reduceIte]; field_simp [hM_pos.ne']
          simp_rw [ha_eq]
          have hden : D + 3 * ∑ r : Fin m, M * a' (w r) =
              M * (D' + 3 * ∑ r : Fin m, a' (w r)) := by
            dsimp [D']; rw [← Finset.mul_sum]; field_simp [hM_pos.ne']
          rw [one_div, one_div, hden, mul_inv]; ring
        · push Not at hall; obtain ⟨r₀, hr₀⟩ := hall
          have hq0 : qbar.1 (w r₀) = 0 := le_antisymm hr₀ (qbar.2.nonneg _)
          have hprod0 : (∏ r : Fin m, (qbar.toMeasure).real {w r}) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hq0])
          rw [hprod0, zero_mul, zero_mul, mul_zero]
      rw [hlhs_eq]
      calc
        (1 / M) * ∫ w : Fin m → Fin kW, 1 / (D' + 3 * ∑ r : Fin m, a' (w r)) ∂μ
          ≤ (1 / M) * (1 / (D' + (m : ℝ) * ∑ w : Fin kW, qbar.1 w * a' w)) :=
            mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hM_pos).le
        _ = 1 / (D + d) := by rw [← hd'_eq]; dsimp [D', d']; field_simp [hM_pos.ne']

end LaplaceExpectation

/-! ### Stage-weight lower bound and Theorem 2 minimax upper bound -/

section Theorem2

/-- From the left-hand sample-size condition at stage `i` (with `0 < α i`), `watermarkStageWeight`
controls `8 * log 2 * max_w tildeAlpha_w^2` whenever `2 ≤ kW` (and unconditionally gives the
disjunction `kW = 1 ∨ ...` for `integral_inv_add_three_mul_le`). -/
lemma watermarkStageWeight_ge_eight_log_two_mul_sup {kW : ℕ} [NeZero kW]
    (n : ℕ) (α : unitInterval) (hα : 0 < (α : ℝ)) (Q₀ Q₁ : Simplex kW)
    (hqbar : ∀ w : Fin kW, 0 < (watermarkMarginal α Q₀ Q₁).1 w)
    (hlhs : 8 * Real.log ((kW : ℝ) * (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal)) /
      (Finset.univ.inf' Finset.univ_nonempty fun w ↦ (watermarkMarginal α Q₀ Q₁).1 w) ≤
      (n : ℝ)) :
    kW = 1 ∨
      8 * Real.log 2 * ((Finset.univ.filter fun w : Fin kW ↦
          0 < (watermarkMarginal α Q₀ Q₁).1 w).sup'
        (supportSimplex_nonempty (watermarkMarginal α Q₀ Q₁))
        (fun w ↦ tildeAlpha α Q₀ Q₁ w ^ 2)) ≤
        (n : ℝ) * (α : ℝ) ^ 2 *
          (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal) := by
  rcases eq_or_ne kW 1 with rfl | hkW1
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hkW2 : 2 ≤ kW := by have := NeZero.pos kW; omega
    let qbar := watermarkMarginal α Q₀ Q₁
    let qmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w ↦ qbar.1 w
    have hqmin_pos : 0 < qmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hqbar w
    have hac : Q₁.toMeasure ≪ qbar.toMeasure := by
      rw [simplex_toMeasure_ac_iff]; intro w hw; linarith [hqbar w]
    have hchi_eq := one_add_toReal_chiSqSimplex_eq hac
    let C := (α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ qbar).toReal)
    have hC_nn : 0 ≤ C := mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one ENNReal.toReal_nonneg)
    have hsup_le : (Finset.univ.filter fun w : Fin kW ↦ 0 < qbar.1 w).sup'
        (supportSimplex_nonempty qbar) (fun w ↦ tildeAlpha α Q₀ Q₁ w ^ 2) ≤ C / qmin := by
      refine Finset.sup'_le _ _ fun w hw ↦ ?_
      have hw_pos : 0 < qbar.1 w := (Finset.mem_filter.mp hw).2
      have hterm_le : Q₁.1 w ^ 2 / qbar.1 w ≤ 1 + (chiSqSimplex Q₁ qbar).toReal := by
        rw [hchi_eq]
        exact Finset.single_le_sum
          (fun v _ ↦ div_nonneg (sq_nonneg _) (qbar.2.nonneg v)) (Finset.mem_univ w)
      have hsq_eq : tildeAlpha α Q₀ Q₁ w ^ 2 =
          ((α : ℝ) ^ 2 * (Q₁.1 w ^ 2 / qbar.1 w)) / qbar.1 w := by
        rw [tildeAlpha_def]; dsimp [qbar]; field_simp [hw_pos.ne']
      rw [hsq_eq]
      calc
        ((α : ℝ) ^ 2 * (Q₁.1 w ^ 2 / qbar.1 w)) / qbar.1 w
          ≤ C / qbar.1 w :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hterm_le (sq_nonneg _)) hw_pos.le
        _ ≤ C / qmin :=
            div_le_div_of_nonneg_left hC_nn hqmin_pos (Finset.inf'_le _ (Finset.mem_univ w))
    have hlog_le : Real.log 2 ≤
        Real.log ((kW : ℝ) * (1 + (chiSqSimplex Q₁ qbar).toReal)) := by
      refine Real.log_le_log (by norm_num) ?_
      calc
        (2 : ℝ) ≤ (kW : ℝ) := by exact_mod_cast hkW2
        _ = (kW : ℝ) * 1 := (mul_one _).symm
        _ ≤ (kW : ℝ) * (1 + (chiSqSimplex Q₁ qbar).toReal) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg) (by positivity)
    have hlog8_le : 8 * Real.log 2 ≤ (n : ℝ) * qmin := (div_le_iff₀ hqmin_pos).mp
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
        hqmin_pos.le).trans hlhs)
    have h8log_nn : 0 ≤ 8 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    calc
      8 * Real.log 2 * ((Finset.univ.filter fun w : Fin kW ↦ 0 < qbar.1 w).sup'
          (supportSimplex_nonempty qbar) (fun w ↦ tildeAlpha α Q₀ Q₁ w ^ 2))
        ≤ (8 * Real.log 2) * (C / qmin) := mul_le_mul_of_nonneg_left hsup_le h8log_nn
      _ = (8 * Real.log 2) / qmin * C := by ring
      _ ≤ (n : ℝ) * C :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hqmin_pos).mpr hlog8_le) hC_nn
      _ = (n : ℝ) * (α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ qbar).toReal) := by ring

private lemma watermarkDetEst_dataKernel_mse_le {k kW : ℕ} [NeZero k] [NeZero kW]
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (n : ℕ → ℕ) (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW)
    (hn0 : 0 < n 0) (hα0 : (α 0 : ℝ) = 1) (t : ℕ)
    (hlhs : ∀ i ∈ Finset.Icc 1 t, 0 < (α i : ℝ) →
      (∀ w : Fin kW, 0 < (watermarkMarginal (α i) Q₀ Q₁).1 w) ∧
        8 * Real.log ((kW : ℝ) *
          (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) /
          (Finset.univ.inf' Finset.univ_nonempty fun w ↦ (watermarkMarginal (α i) Q₀ Q₁).1 w) ≤
          (n i : ℝ)) :
    let est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k :=
      fun i _ h ↦ watermarkDetEst n α Q₀ Q₁ hn0 i h
    let hest : ∀ i h, Measurable (fun u ↦ est i u h) := fun _ _ ↦ measurable_const
    ∀ (u : (j : Fin (t + 1)) → U j.1) (p : Simplex k),
      ∫ h, l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 t h).1 p.1
          ∂(watermarkDataKernel (U := U) n α Q₀ Q₁ est hest t (p, u)) ≤
        3 / watermarkCumWeight n α Q₀ Q₁ t := by
  intro est hest
  induction t with
  | zero =>
      intro u p
      rw [watermarkDataKernel_zero, integral_map (wHistZeroEquiv n k kW).measurable.aemeasurable
        Integrable.of_finite.aestronglyMeasurable, watermarkStage0Measure_def,
        integral_prod _ Integrable.of_finite]
      simp_rw [integral_dirac, watermarkDetEst_zero]
      have h0 : ∫ x, l2Sq (empiricalDist hn0 x).1 p.1
          ∂(Measure.pi fun _ : Fin (n 0) ↦ p.toMeasure) ≤ 1 / (n 0 : ℝ) :=
        (integral_l2Sq_empiricalDist_le hn0 p).trans (div_le_div_of_nonneg_right
          (by linarith [div_nonneg zero_le_one (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
          (Nat.cast_nonneg (n 0)))
      rw [watermarkCumWeight_zero, watermarkStageWeight_zero_of_alpha_one n α Q₀ Q₁ hα0]
      exact h0.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg (n 0)))
  | succ t ih =>
      intro u p
      have ih_t := ih (fun i hi ↦ hlhs i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ t)⟩))
        (fun j ↦ u j.castSucc) p
      let νt := watermarkDataKernel (U := U) n α Q₀ Q₁ est hest t
        (p, fun j : Fin (t + 1) ↦ u j.castSucc)
      let μW := Measure.pi fun _ : Fin (n (t + 1)) ↦
        (watermarkMarginal (α (t + 1)) Q₀ Q₁).toMeasure
      let D_t := watermarkCumWeight n α Q₀ Q₁ t
      have hD_ge1 : 1 ≤ D_t := one_le_watermarkCumWeight n α Q₀ Q₁ hn0 hα0 t
      have hD_pos : 0 < D_t := by linarith
      let S_N : (Fin (n (t + 1)) → Fin kW) → ℝ := fun w ↦
        ∑ r : Fin (n (t + 1)), tildeAlpha (α (t + 1)) Q₀ Q₁ (w r) ^ 2
      let κStep : Kernel (WDataHist n k kW t) ((Fin (n (t + 1)) → Fin k) ×
          (Fin (n (t + 1)) → Fin kW)) :=
        Kernel.mk (fun h ↦ watermarkBatchMeasure (n (t + 1)) p (α (t + 1)) Q₀ Q₁
          (est t (fun j ↦ u j.castSucc) h)) (measurable_of_countable _)
      have hκStep : IsMarkovKernel κStep :=
        ⟨fun _ ↦ by simp only [κStep, Kernel.coe_mk]; infer_instance⟩
      have hstep1 : ∫ h', l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (t + 1) h').1 p.1
          ∂(watermarkDataKernel (U := U) n α Q₀ Q₁ est hest (t + 1) (p, u)) =
          ∫ w, (∫ h_prev, (∫ x,
            l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (t + 1) (h_prev, (x, w))).1 p.1
              ∂(Measure.pi fun r ↦ (watermarkPosteriorX p (α (t + 1)) Q₀ Q₁
                (watermarkDetEst n α Q₀ Q₁ hn0 t h_prev) (w r)).toMeasure)) ∂νt) ∂μW := by
        rw [watermarkDataKernel_succ]
        change ∫ h', l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (t + 1) h').1 p.1
            ∂((νt ⊗ₘ κStep).map (wHistSuccEquiv n k kW t)) = _
        rw [integral_map (wHistSuccEquiv n k kW t).measurable.aemeasurable
          Integrable.of_finite.aestronglyMeasurable, Measure.integral_compProd Integrable.of_finite]
        have hdis : ∀ h_prev : WDataHist n k kW t,
            ∫ xw, l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (t + 1)
                (wHistSuccEquiv n k kW t (h_prev, xw))).1 p.1 ∂(κStep h_prev) =
              ∫ w, (∫ x, l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (t + 1) (h_prev, (x, w))).1 p.1
                ∂(Measure.pi fun r ↦ (watermarkPosteriorX p (α (t + 1)) Q₀ Q₁
                  (watermarkDetEst n α Q₀ Q₁ hn0 t h_prev) (w r)).toMeasure)) ∂μW :=
          fun h_prev ↦ by
            simp only [κStep, Kernel.coe_mk]
            change ∫ xw, l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (t + 1) (h_prev, xw)).1 p.1
                ∂(watermarkBatchMeasure (n (t + 1)) p (α (t + 1)) Q₀ Q₁
                  (watermarkDetEst n α Q₀ Q₁ hn0 t h_prev)) = _
            exact integral_watermarkBatchMeasure_eq_pi (n (t + 1)) p (α (t + 1)) Q₀ Q₁
              (watermarkDetEst n α Q₀ Q₁ hn0 t h_prev)
              (fun x w ↦ l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (t + 1) (h_prev, (x, w))).1 p.1)
        simp_rw [hdis]
        exact integral_fubini_finite νt μW _
      have hinner_w : ∀ w : Fin (n (t + 1)) → Fin kW,
          ∫ h_prev, (∫ x, l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (t + 1) (h_prev, (x, w))).1 p.1
            ∂(Measure.pi fun r ↦ (watermarkPosteriorX p (α (t + 1)) Q₀ Q₁
              (watermarkDetEst n α Q₀ Q₁ hn0 t h_prev) (w r)).toMeasure)) ∂νt ≤
            3 / (D_t + 3 * S_N w) := fun w ↦ by
        let wt := (D_t / 3) / (D_t / 3 + S_N w)
        have hmono := integral_mono (μ := νt) Integrable.of_finite Integrable.of_finite
          fun h_prev ↦ watermarkDetEst_succ_cond_mse_le n α Q₀ Q₁ hn0 t hD_pos h_prev w p
        have heq_int : ∫ h_prev, (wt ^ 2 * l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 t h_prev).1 p.1 +
              (1 - wt) ^ 2 * (if S_N w = 0 then 0 else 1 / S_N w)) ∂νt =
            wt ^ 2 * (∫ h_prev, l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 t h_prev).1 p.1 ∂νt) +
              (1 - wt) ^ 2 * (if S_N w = 0 then 0 else 1 / S_N w) := by
          rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
        have hcomb : wt ^ 2 * (3 / D_t) +
            (1 - wt) ^ 2 * (if S_N w = 0 then 0 else 1 / S_N w) = 3 / (D_t + 3 * S_N w) := by
          by_cases hSw : S_N w = 0
          · have hwt1 : wt = 1 := by
              dsimp [wt]; rw [hSw, add_zero]; exact div_self (by linarith)
            simp only [hSw, ↓reduceIte, hwt1]; ring
          · have hSpos : 0 < S_N w :=
              lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hSw)
            have hden : D_t / 3 + S_N w ≠ 0 := by linarith
            have hden3 : D_t + 3 * S_N w ≠ 0 := by linarith
            simp only [hSw, ↓reduceIte]; dsimp [wt]
            field_simp [hD_pos.ne', hSpos.ne', hden, hden3]; ring
        calc
          _ ≤ wt ^ 2 * (∫ h_prev, l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 t h_prev).1 p.1 ∂νt) +
                (1 - wt) ^ 2 * (if S_N w = 0 then 0 else 1 / S_N w) := hmono.trans_eq heq_int
          _ ≤ wt ^ 2 * (3 / D_t) + (1 - wt) ^ 2 * (if S_N w = 0 then 0 else 1 / S_N w) :=
              add_le_add (mul_le_mul_of_nonneg_left ih_t (sq_nonneg _)) le_rfl
          _ = 3 / (D_t + 3 * S_N w) := hcomb
      have hstep2 : ∫ w, 3 / (D_t + 3 * S_N w) ∂μW ≤
          3 / watermarkCumWeight n α Q₀ Q₁ (t + 1) := by
        have h3mul : ∫ w, 3 / (D_t + 3 * S_N w) ∂μW = 3 * ∫ w, 1 / (D_t + 3 * S_N w) ∂μW := by
          simp_rw [div_eq_mul_one_div (3 : ℝ), integral_const_mul]
        rw [h3mul, watermarkCumWeight_succ]
        rcases (unitInterval.nonneg (α (t + 1))).eq_or_lt with hα0' | hαpos
        · have hw0 := watermarkStageWeight_eq_zero_of_alpha_zero n α Q₀ Q₁ hα0'.symm
          have hS0 : ∀ w, S_N w = 0 := fun w ↦ Finset.sum_eq_zero fun r _ ↦ by
            rw [tildeAlpha_def, ← hα0', zero_mul, zero_div, sq_eq_zero_iff]
          simp_rw [hS0, mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul,
            hw0, add_zero]
          dsimp [D_t]; rw [mul_one_div]
        · obtain ⟨hqbar, hlhs_succ⟩ := hlhs (t + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hαpos
          have hcond := watermarkStageWeight_ge_eight_log_two_mul_sup (n (t + 1)) (α (t + 1))
            hαpos Q₀ Q₁ hqbar hlhs_succ
          have hd_eq : (n (t + 1) : ℝ) * ∑ v : Fin kW,
              (watermarkMarginal (α (t + 1)) Q₀ Q₁).1 v * tildeAlpha (α (t + 1)) Q₀ Q₁ v ^ 2 =
              watermarkStageWeight n α Q₀ Q₁ (t + 1) := by
            rw [sum_watermarkMarginal_mul_tildeAlpha_sq hαpos Q₀ Q₁, watermarkStageWeight_def]; ring
          have hcond' : kW = 1 ∨
              8 * Real.log 2 * ((Finset.univ.filter fun w : Fin kW ↦
                  0 < (watermarkMarginal (α (t + 1)) Q₀ Q₁).1 w).sup'
                (supportSimplex_nonempty _) (fun w ↦ tildeAlpha (α (t + 1)) Q₀ Q₁ w ^ 2)) ≤
                (n (t + 1) : ℝ) * ∑ v : Fin kW,
                  (watermarkMarginal (α (t + 1)) Q₀ Q₁).1 v *
                    tildeAlpha (α (t + 1)) Q₀ Q₁ v ^ 2 := by
              rw [hd_eq, watermarkStageWeight_def]; exact hcond
          have hlap := integral_inv_add_three_mul_le hD_ge1 (watermarkMarginal (α (t + 1)) Q₀ Q₁)
            (fun v ↦ tildeAlpha (α (t + 1)) Q₀ Q₁ v ^ 2) (fun _ ↦ sq_nonneg _)
            (fun v _ ↦ by
              have h0 := tildeAlpha_nonneg (α (t + 1)) Q₀ Q₁ v
              have h1 := tildeAlpha_le_one (α (t + 1)) Q₀ Q₁ v
              nlinarith)
            hcond'
          rw [hd_eq] at hlap
          calc
            3 * ∫ w, 1 / (D_t + 3 * S_N w) ∂μW
              ≤ 3 * (1 / (D_t + watermarkStageWeight n α Q₀ Q₁ (t + 1))) :=
                mul_le_mul_of_nonneg_left hlap (by norm_num)
            _ = 3 / (D_t + watermarkStageWeight n α Q₀ Q₁ (t + 1)) := by ring
      calc
        ∫ h', l2Sq (watermarkDetEst n α Q₀ Q₁ hn0 (t + 1) h').1 p.1
            ∂(watermarkDataKernel (U := U) n α Q₀ Q₁ est hest (t + 1) (p, u))
          = _ := hstep1
        _ ≤ ∫ w, 3 / (D_t + 3 * S_N w) ∂μW :=
            integral_mono Integrable.of_finite Integrable.of_finite hinner_w
        _ ≤ 3 / watermarkCumWeight n α Q₀ Q₁ (t + 1) := hstep2

/-- Polymorphic version of `watermark_minimaxRisk_upper_bound_of_lower` over any probability
space `(∀ i, U i, μU)` for the deterministic estimator `watermarkDetEst`. -/
lemma watermarkDetEst_minimaxRisk_le_of_prob {k kW : ℕ} [NeZero k] [NeZero kW]
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    [IsProbabilityMeasure μU] (n : ℕ → ℕ) (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW)
    (hn0 : 0 < n 0) (hα0 : (α 0 : ℝ) = 1) (t : ℕ)
    (hlhs : ∀ i ∈ Finset.Icc 1 t, 0 < (α i : ℝ) →
      (∀ w : Fin kW, 0 < (watermarkMarginal (α i) Q₀ Q₁).1 w) ∧
        8 * Real.log ((kW : ℝ) *
          (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) /
          (Finset.univ.inf' Finset.univ_nonempty fun w ↦ (watermarkMarginal (α i) Q₀ Q₁).1 w) ≤
          (n i : ℝ)) :
    (∀ p : Simplex k,
      ∫ uh, l2Sq (watermarkDetEst (k := k) n α Q₀ Q₁ hn0 t uh.2).1 p.1
          ∂(watermarkKernel n α Q₀ Q₁ μU
            (fun i _ h ↦ watermarkDetEst (k := k) n α Q₀ Q₁ hn0 i h)
            (fun _ _ ↦ measurable_const) t p) ≤
        3 / watermarkCumWeight n α Q₀ Q₁ t) ∧
      watermarkMinimaxRisk n α Q₀ Q₁ μU
          (fun i _ h ↦ watermarkDetEst (k := k) n α Q₀ Q₁ hn0 i h)
          (fun _ _ ↦ measurable_const) t ≤
        ENNReal.ofReal (3 / watermarkCumWeight n α Q₀ Q₁ t) := by
  let est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k :=
    fun i _ h ↦ watermarkDetEst n α Q₀ Q₁ hn0 i h
  let hest : ∀ i h, Measurable (fun u ↦ est i u h) := fun _ _ ↦ measurable_const
  have hworst : ∀ p : Simplex k,
      ∫ uh, l2Sq (est t uh.1 uh.2).1 p.1 ∂(watermarkKernel n α Q₀ Q₁ μU est hest t p) ≤
        3 / watermarkCumWeight n α Q₀ Q₁ t := by
    intro p
    let κdata := (watermarkDataKernel (U := U) n α Q₀ Q₁ est hest t).comap
      (Prod.mk p) measurable_prodMk_left
    have hκ : IsMarkovKernel κdata := by dsimp [κdata]; infer_instance
    have hker_eq : watermarkKernel n α Q₀ Q₁ μU est hest t p =
        (μU.map (auxPrefix t)) ⊗ₘ κdata := by
      rw [watermarkKernel_def]; ext s hs
      rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
      simp only [Kernel.const_apply, Kernel.comap_apply, κdata]
    have hmeas : Measurable (fun uh : ((j : Fin (t + 1)) → U j.1) × WDataHist n k kW t ↦
        l2Sq (est t uh.1 uh.2).1 p.1) :=
      measurable_l2Sq.comp ((measurable_subtype_coe.comp
        (measurable_from_prod_countable_left (hest t))).prodMk measurable_const)
    have hf_int : Integrable (fun uh : ((j : Fin (t + 1)) → U j.1) × WDataHist n k kW t ↦
        l2Sq (est t uh.1 uh.2).1 p.1) ((μU.map (auxPrefix t)) ⊗ₘ κdata) :=
      Integrable.of_bound hmeas.aestronglyMeasurable 2 (ae_of_all _ fun uh ↦ by
        rw [Real.norm_of_nonneg (l2Sq_nonneg _ _)]; exact l2Sq_le_two (est t uh.1 uh.2) p)
    rw [hker_eq, Measure.integral_compProd hf_int]
    calc
      ∫ u, (∫ h, l2Sq (est t u h).1 p.1 ∂(κdata u)) ∂(μU.map (auxPrefix t))
        ≤ ∫ _u, 3 / watermarkCumWeight n α Q₀ Q₁ t ∂(μU.map (auxPrefix t)) :=
          integral_mono hf_int.integral_compProd (integrable_const _) fun u ↦ by
            simp only [κdata, Kernel.comap_apply, est]
            exact watermarkDetEst_dataKernel_mse_le n α Q₀ Q₁ hn0 hα0 t hlhs u p
      _ = 3 / watermarkCumWeight n α Q₀ Q₁ t := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hworst, ?_⟩
  have hmeas_est : Measurable (fun uh : ((j : Fin (t + 1)) → U j.1) × WDataHist n k kW t ↦
      est t uh.1 uh.2) := measurable_from_prod_countable_left (hest t)
  rw [watermarkMinimaxRisk_def]
  refine (minimaxRisk_le_iSup_estimatorRisk (l2Loss (k := k))
    (watermarkKernel n α Q₀ Q₁ μU est hest t)
    (Kernel.deterministic (fun uh ↦ est t uh.1 uh.2) hmeas_est)).trans (iSup_le fun p ↦ ?_)
  rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hmeas_est,
    lintegral_map (measurable_l2Loss_left p) hmeas_est]
  have hloss_eq : (fun uh : ((j : Fin (t + 1)) → U j.1) × WDataHist n k kW t ↦
      l2Loss p (est t uh.1 uh.2)) =
      fun uh ↦ ENNReal.ofReal (l2Sq (est t uh.1 uh.2).1 p.1) := by
    ext uh; rw [l2Loss_def, l2Sq_comm]
  have hf_int : Integrable (fun uh : ((j : Fin (t + 1)) → U j.1) × WDataHist n k kW t ↦
      l2Sq (est t uh.1 uh.2).1 p.1) (watermarkKernel n α Q₀ Q₁ μU est hest t p) :=
    Integrable.of_bound (measurable_l2Sq.comp ((measurable_subtype_coe.comp
      hmeas_est).prodMk measurable_const)).aestronglyMeasurable 2 (ae_of_all _ fun uh ↦ by
        rw [Real.norm_of_nonneg (l2Sq_nonneg _ _)]; exact l2Sq_le_two (est t uh.1 uh.2) p)
  rw [hloss_eq, ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ l2Sq_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (hworst p)

/-- Sharp minimax upper bound: under `0 < n 0`, `(α 0 : ℝ) = 1`, and only the left-hand
sample-size inequalities for stages `1 ≤ i ≤ t` with `0 < α i`, the deterministic estimator
`watermarkDetEst` achieves worst-case expected $\ell_2^2$ risk at most `3 / watermarkCumWeight`,
and the watermarked minimax risk satisfies the same bound. -/
theorem watermark_minimaxRisk_upper_bound_of_lower {k kW : ℕ} [NeZero k] [NeZero kW]
    (n : ℕ → ℕ) (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW)
    (hn0 : 0 < n 0) (hα0 : (α 0 : ℝ) = 1) (t : ℕ)
    (hlhs : ∀ i ∈ Finset.Icc 1 t, 0 < (α i : ℝ) →
      (∀ w : Fin kW, 0 < (watermarkMarginal (α i) Q₀ Q₁).1 w) ∧
        8 * Real.log ((kW : ℝ) *
          (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) /
          (Finset.univ.inf' Finset.univ_nonempty fun w ↦ (watermarkMarginal (α i) Q₀ Q₁).1 w) ≤
          (n i : ℝ)) :
    let μU : Measure (∀ _ : ℕ, Unit) := Measure.dirac (fun _ ↦ ())
    let est : ∀ i, ((j : Fin (i + 1)) → Unit) → WDataHist n k kW i → Simplex k :=
      fun i _ h ↦ watermarkDetEst n α Q₀ Q₁ hn0 i h
    let hest : ∀ i h, Measurable (fun u ↦ est i u h) := fun _ _ ↦ measurable_const
    (∀ p : Simplex k,
      ∫ uh, l2Sq (est t uh.1 uh.2).1 p.1
          ∂(watermarkKernel n α Q₀ Q₁ μU est hest t p) ≤
        3 / watermarkCumWeight n α Q₀ Q₁ t) ∧
      watermarkMinimaxRisk n α Q₀ Q₁ μU est hest t ≤
        ENNReal.ofReal (3 / watermarkCumWeight n α Q₀ Q₁ t) :=
  let _ : IsProbabilityMeasure (Measure.dirac (fun _ : ℕ ↦ ())) := inferInstance
  watermarkDetEst_minimaxRisk_le_of_prob (Measure.dirac (fun _ : ℕ ↦ ())) n α Q₀ Q₁ hn0 hα0 t
    hlhs

/-- Watermarked minimax upper bound under the full two-sided sample-size conditions
(`1 ≤ i ≤ t`). -/
theorem watermark_minimaxRisk_upper_bound {k kW : ℕ} [NeZero k] [NeZero kW]
    (n : ℕ → ℕ) (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW)
    (hn0 : 0 < n 0) (hα0 : (α 0 : ℝ) = 1) (t : ℕ)
    (hcond : ∀ i ∈ Finset.Icc 1 t, 0 < (α i : ℝ) →
      (∀ w : Fin kW, 0 < (watermarkMarginal (α i) Q₀ Q₁).1 w) ∧
        8 * Real.log ((kW : ℝ) *
          (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) /
          (Finset.univ.inf' Finset.univ_nonempty fun w ↦ (watermarkMarginal (α i) Q₀ Q₁).1 w) ≤
          (n i : ℝ) ∧
        (n i : ℝ) ≤
          (1 / (α i : ℝ)) * ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * (α j : ℝ) ^ 2) :
    let μU : Measure (∀ _ : ℕ, Unit) := Measure.dirac (fun _ ↦ ())
    let est : ∀ i, ((j : Fin (i + 1)) → Unit) → WDataHist n k kW i → Simplex k :=
      fun i _ h ↦ watermarkDetEst n α Q₀ Q₁ hn0 i h
    let hest : ∀ i h, Measurable (fun u ↦ est i u h) := fun _ _ ↦ measurable_const
    (∀ p : Simplex k,
      ∫ uh, l2Sq (est t uh.1 uh.2).1 p.1
          ∂(watermarkKernel n α Q₀ Q₁ μU est hest t p) ≤
        3 / watermarkCumWeight n α Q₀ Q₁ t) ∧
      watermarkMinimaxRisk n α Q₀ Q₁ μU est hest t ≤
        ENNReal.ofReal (3 / watermarkCumWeight n α Q₀ Q₁ t) :=
  watermark_minimaxRisk_upper_bound_of_lower n α Q₀ Q₁ hn0 hα0 t
    fun i hi hαi ↦ ⟨(hcond i hi hαi).1, (hcond i hi hαi).2.1⟩

end Theorem2

end Papers.arxiv_2608_31091
