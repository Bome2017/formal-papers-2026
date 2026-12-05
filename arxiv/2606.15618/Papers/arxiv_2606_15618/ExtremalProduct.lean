module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chang, Hong Liu, Miao Liu, "A sharp
   $p$-biased product bound for $r$-cross-intersecting families", arXiv:2606.15618 (v1),
   https://arxiv.org/abs/2606.15618v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.BiasedFKN
public import PaperLib.Combinatorics.SetFamily.CrossIntersectingTuple
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Sharp $p$-Biased Product Bound for $r$-Cross-Intersecting Set Families

This module formalizes the extremal $p$-biased product theory and stability form of the AM–GM
inequality from `arXiv:2606.15618v1`:

1. **Critical bias and AM–GM stability**: the critical bias $p_* = (r - 1) / r$ (`criticalBias`),
   the Cartwright–Field quadratic AM–GM stability inequality (`am_gm_stability_cartwright_field`),
   and its sub-sum extension (`agm_stability_sub_sum`).
2. **Critical-sum and log-measure comparison lemmas**: the critical-bias sum bound
   $\sum_{i=1}^r \mu_{p_*}(\mathcal{F}_i) \le r - 1$ (`critical_sum_le`) and the log-measure
   comparison bound $\mu_p(\mathcal{F}) \le \mu_q(\mathcal{F})^{\log p / \log q}$ for increasing
   families with subcube equality (`comparison_lemma`, `comparison_lemma_subcube_eq`).
3. **Sharp $p$-biased product theorem**: for $r \ge 2$ and $0 \le p \le (r - 1) / r$, every
   $r$-cross-intersecting tuple satisfies $\prod_{i=1}^r \mu_p(\mathcal{F}_i) \le p^r$
   (`prod_pBiasedMeasure_le_pow`), resolving the equal-bias case of the Frankl–Tokushige
   conjecture (`frankl_tokushige_equal_bias`), confirming Tokushige's $r = 3$ conjecture
   (`tokushige_three_cross_intersecting_product`), and attaining equality on a common $1$-star
   (`prod_pBiasedMeasure_principalStar_eq_pow`).
4. **Binomial variance, Chebyshev concentration, and supercritical sharpness**: exact first and
   second moments of $|A|$ under $\mu_p$ (`pBiasedExpect_card`, `pBiasedExpect_sq_card_sub_eq`),
   Chebyshev lower-tail inequalities (`pBiasedMeasure_card_le_le`, `pBiasedMeasure_card_lt_le`),
   and supercritical Hamming families (`supercriticalHammingFamily`) showing the bias threshold
   $(r - 1) / r$ is best possible (`isCrossIntersectingTuple_supercriticalHammingFamily`,
   `tendsto_pBiasedMeasure_supercriticalHammingFamily_one`,
   `eventually_supercritical_prod_gt_pow`, `exists_supercritical_prod_gt_pow`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_15618.criticalBias`
- `Papers.arxiv_2606_15618.am_gm_stability_cartwright_field`
- `Papers.arxiv_2606_15618.agm_stability_sub_sum`
- `Papers.arxiv_2606_15618.critical_sum_le`
- `Papers.arxiv_2606_15618.comparison_lemma`
- `Papers.arxiv_2606_15618.comparison_lemma_subcube_eq`
- `Papers.arxiv_2606_15618.prod_pBiasedMeasure_le_pow`
- `Papers.arxiv_2606_15618.frankl_tokushige_equal_bias`
- `Papers.arxiv_2606_15618.tokushige_three_cross_intersecting_product`
- `Papers.arxiv_2606_15618.prod_pBiasedMeasure_principalStar_eq_pow`
- `Papers.arxiv_2606_15618.pBiasedExpect_sq_card_sub_eq`
- `Papers.arxiv_2606_15618.pBiasedMeasure_card_lt_le`
- `Papers.arxiv_2606_15618.supercriticalHammingFamily`
- `Papers.arxiv_2606_15618.tendsto_pBiasedMeasure_supercriticalHammingFamily_one`
- `Papers.arxiv_2606_15618.eventually_supercritical_prod_gt_pow`

## Source correspondence

`cross-int-Jun12.tex` (`arXiv:2606.15618v1`):

- Introduction, lines 68–85 (common $1$-star attainment, Conjecture A equal-bias case, and
  Tokushige's $r = 3$ conjecture): `isCrossIntersectingTuple_const_principalStar`,
  `prod_pBiasedMeasure_principalStar_eq_pow`, `frankl_tokushige_equal_bias`,
  `tokushige_three_cross_intersecting_product`.
- Theorem 1.1 (`\label{thm:main}`, lines 87–93 & proof lines 468–479):
  `prod_pBiasedMeasure_le_pow`.
- Supercritical sharpness, lines 95–102: `supercriticalHammingFamily`,
  `isCrossIntersectingTuple_supercriticalHammingFamily`,
  `tendsto_pBiasedMeasure_supercriticalHammingFamily_one`,
  `eventually_supercritical_prod_gt_pow`, `exists_supercritical_prod_gt_pow`.
- Theorem 2.2 (`\label{thm:stability-AM-GM}`, lines 330–332):
  `am_gm_stability_cartwright_field`.
- Lemma 2.3 (`\label{lem:agm-stability-r}`, lines 336–361): `agm_stability_sub_sum`.
- Lemma 3.1 (`\label{lem:critical-sum}`, lines 369–394): `critical_sum_le`.
- Lemma 3.2 (`\label{lem:comparison}`, lines 400–463): `comparison_lemma`,
  `comparison_lemma_subcube_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_15618

open BooleanFunction GlobalHypercontractivity

/-! ### 1. Critical bias -/

/-- The critical bias $p_* = (r - 1) / r$ for $r$-cross-intersecting set families. -/
def criticalBias (r : ℕ) : ℝ := ((r : ℝ) - 1) / (r : ℝ)

/-- Definitional unfolding of `criticalBias`. -/
theorem criticalBias_def (r : ℕ) : criticalBias r = ((r : ℝ) - 1) / (r : ℝ) := by rfl

/-- Evaluation of `criticalBias` at `r`. -/
@[simp, grind =]
theorem criticalBias_apply (r : ℕ) : criticalBias r = ((r : ℝ) - 1) / (r : ℝ) := by rfl

/-- For $2 \le r$, the critical bias $(r - 1) / r$ is strictly positive. -/
theorem criticalBias_pos {r : ℕ} (hr : 2 ≤ r) : 0 < criticalBias r := by
  rw [criticalBias_apply]
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact div_pos (by linarith) (by linarith)

/-- For $1 \le r$, the critical bias $(r - 1) / r$ is nonnegative. -/
theorem criticalBias_nonneg {r : ℕ} (hr : 1 ≤ r) : 0 ≤ criticalBias r := by
  rw [criticalBias_apply]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact div_nonneg (by linarith) (by linarith)

/-- For $1 \le r$, the critical bias $(r - 1) / r$ is strictly less than $1$. -/
theorem criticalBias_lt_one {r : ℕ} (hr : 1 ≤ r) : criticalBias r < 1 := by
  rw [criticalBias_apply]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- For $1 \le r$, $1 - p_* = 1 / r$. -/
theorem one_sub_criticalBias {r : ℕ} (hr : 1 ≤ r) :
    1 - criticalBias r = 1 / (r : ℝ) := by
  rw [criticalBias_apply]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hr0]
  ring

/-- For $1 \le r$, $r \cdot p_* = r - 1$. -/
theorem mul_criticalBias {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) * criticalBias r = (r : ℝ) - 1 := by
  rw [criticalBias_apply]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_cancel₀ _ hr0

/-! ### 2. Stability forms of the AM–GM inequality -/

private lemma sq_sub_le_sub_log {G b t : ℝ} (hG0 : 0 < G) (hGb : G ≤ b)
    (ht0 : 0 < t) (htb : t ≤ b) :
    (t - G) ^ 2 / (2 * b) ≤ t - G - G * Real.log (t / G) := by
  have hb0 : 0 < b := hG0.trans_le hGb
  let f : ℝ → ℝ := fun x ↦ x - G - G * (Real.log x - Real.log G) - (x - G) ^ 2 / (2 * b)
  have hDeriv : ∀ x : ℝ, 0 < x →
      HasDerivAt f ((x - G) * (b - x) / (x * b)) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun w : ℝ ↦ w - G) 1 x := (hasDerivAt_id x).sub_const G
    have hd2 : HasDerivAt (fun w : ℝ ↦ G * (Real.log w - Real.log G)) (G * x⁻¹) x :=
      ((Real.hasDerivAt_log hx.ne').sub_const (Real.log G)).const_mul G
    have hd3 : HasDerivAt (fun w : ℝ ↦ (w - G) ^ 2 / (2 * b))
        (((2 : ℕ) * (x - G) ^ (2 - 1) * 1) / (2 * b)) x :=
      (hd1.pow 2).div_const (2 * b)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    norm_num
    field_simp [hx.ne', hb0.ne']
  have hfG : f G = 0 := by
    dsimp [f]
    ring
  have hfNonneg : 0 ≤ f t := by
    rcases le_total t G with htG | hGt
    · have hAnti : AntitoneOn f (Set.Ioc 0 G) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 G)
          (fun x hx ↦ (hDeriv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hDeriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rcases interior_subset hx with ⟨hx0, hxG⟩
        rw [(hDeriv x hx0).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          (mul_nonneg hx0.le hb0.le)
      rw [← hfG]
      exact hAnti ⟨ht0, htG⟩ ⟨hG0, le_rfl⟩ htG
    · have hMono : MonotoneOn f (Set.Icc G b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc G b)
          (fun x hx ↦ (hDeriv x (hG0.trans_le hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hDeriv x
            (hG0.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rcases interior_subset hx with ⟨hxG, hxb⟩
        have hx0 : 0 < x := hG0.trans_le hxG
        rw [(hDeriv x hx0).deriv]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hx0.le hb0.le)
      rw [← hfG]
      exact hMono ⟨le_rfl, hGb⟩ ⟨hGt, htb⟩ hGt
  dsimp [f] at hfNonneg
  rw [← Real.log_div ht0.ne' hG0.ne'] at hfNonneg
  linarith

private lemma sum_sq_sub_eq_add_mul_sq {r : ℕ} (y : Fin r → ℝ) (m c : ℝ)
    (hsum : ∑ i : Fin r, y i = (r : ℝ) * m) :
    ∑ i : Fin r, (y i - c) ^ 2 =
      (∑ i : Fin r, (y i - m) ^ 2) + (r : ℝ) * (m - c) ^ 2 := by
  have hpoint : ∀ i : Fin r,
      (y i - c) ^ 2 = (y i - m) ^ 2 + 2 * (m - c) * (y i - m) + (m - c) ^ 2 :=
    fun i ↦ by ring
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
  ring

/-- **Cartwright–Field quadratic AM–GM stability inequality**: for $r \ge 2$,
$p_* = (r - 1) / r$, and $y_1, \dots, y_r \in [0, r - 1]$ satisfying $\sum_{i=1}^r y_i = r - 1$,
$$\frac{1}{2 r (r - 1)} \sum_{i=1}^r (y_i - p_*)^2 \le p_* - \prod_{i=1}^r y_i^{1/r}.$$ -/
theorem am_gm_stability_cartwright_field {r : ℕ} (hr : 2 ≤ r) {y : Fin r → ℝ}
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ (r : ℝ) - 1)
    (hsum : ∑ i : Fin r, y i = (r : ℝ) - 1) :
    (1 / (2 * (r : ℝ) * ((r : ℝ) - 1))) * ∑ i : Fin r, (y i - criticalBias r) ^ 2 ≤
      criticalBias r - ∏ i : Fin r, (y i) ^ (1 / (r : ℝ)) := by
  set b : ℝ := (r : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hbPos : 0 < b := by dsimp [b]; linarith
  have hrm : ∑ i : Fin r, y i = (r : ℝ) * criticalBias r := by
    rw [hsum, mul_criticalBias (by omega)]
  by_cases hZero : ∃ i : Fin r, y i = 0
  · obtain ⟨i₀, hi₀⟩ := hZero
    have hProd0 : (∏ i : Fin r, (y i) ^ (1 / (r : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [hi₀, Real.zero_rpow (one_div_ne_zero hrPos.ne')])
    have hVar0 := sum_sq_sub_eq_add_mul_sq y (criticalBias r) 0 hrm
    simp only [sub_zero] at hVar0
    have hY2 : ∑ i : Fin r, (y i) ^ 2 ≤ b ^ 2 := by
      calc
        ∑ i : Fin r, (y i) ^ 2 ≤ ∑ i : Fin r, b * y i :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [hy0 i, hy1 i]
        _ = b * ∑ i : Fin r, y i := (Finset.mul_sum Finset.univ y b).symm
        _ = b ^ 2 := by rw [hsum]; ring
    have hSqBound :
        ∑ i : Fin r, (y i - criticalBias r) ^ 2 ≤ b ^ 2 - (r : ℝ) * criticalBias r ^ 2 := by
      linarith
    rw [hProd0, sub_zero, le_iff_lt_or_eq]
    left
    have hDenPos : 0 < 2 * (r : ℝ) * b := by positivity
    calc
      (1 / (2 * (r : ℝ) * b)) * ∑ i : Fin r, (y i - criticalBias r) ^ 2
          ≤ (1 / (2 * (r : ℝ) * b)) * (b ^ 2 - (r : ℝ) * criticalBias r ^ 2) :=
            mul_le_mul_of_nonneg_left hSqBound (by positivity)
      _ = criticalBias r * (b / (2 * (r : ℝ))) := by
            rw [criticalBias_apply]
            field_simp [hrPos.ne', hbPos.ne']
            ring
      _ < criticalBias r * 1 := by
            refine mul_lt_mul_of_pos_left ?_ (criticalBias_pos hr)
            rw [div_lt_one (by positivity)]
            dsimp [b]
            linarith
      _ = criticalBias r := mul_one _
  · push Not at hZero
    have hyPos : ∀ i : Fin r, 0 < y i := fun i ↦ (hy0 i).lt_of_ne' (hZero i)
    set G : ℝ := ∏ i : Fin r, (y i) ^ (1 / (r : ℝ))
    have hG0 : 0 < G := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hyPos i) _
    have hGb : G ≤ b := by
      calc
        G ≤ ∏ _i : Fin r, b ^ (1 / (r : ℝ)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (Real.rpow_pos_of_pos (hyPos i) _).le) fun i _ ↦
            Real.rpow_le_rpow (hy0 i) (hy1 i) (by positivity)
        _ = (b ^ (1 / (r : ℝ))) ^ r := by simp
        _ = b := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbPos.le,
            one_div_mul_cancel hrPos.ne', Real.rpow_one]
    have hLogG : (r : ℝ) * Real.log G = ∑ i : Fin r, Real.log (y i) := by
      have h1 : Real.log G = ∑ i : Fin r, (1 / (r : ℝ)) * Real.log (y i) := by
        rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hyPos i) _).ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.log_rpow (hyPos i)]
      rw [h1, ← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel hrPos.ne', one_mul]
    have hSumLog : ∑ i : Fin r, Real.log (y i / G) = 0 := by
      have hdiv : ∀ i : Fin r, Real.log (y i / G) = Real.log (y i) - Real.log G :=
        fun i ↦ Real.log_div (hyPos i).ne' hG0.ne'
      simp only [hdiv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hLogG, sub_self]
    have hSumIneq : (∑ i : Fin r, (y i - G) ^ 2) / (2 * b) ≤
        (r : ℝ) * (criticalBias r - G) := by
      calc
        (∑ i : Fin r, (y i - G) ^ 2) / (2 * b)
            = ∑ i : Fin r, (y i - G) ^ 2 / (2 * b) := by
              simp only [div_eq_mul_inv, Finset.sum_mul]
        _ ≤ ∑ i : Fin r, (y i - G - G * Real.log (y i / G)) :=
            Finset.sum_le_sum fun i _ ↦ sq_sub_le_sub_log hG0 hGb (hyPos i) (hy1 i)
        _ = (∑ i : Fin r, y i) - (r : ℝ) * G - G * ∑ i : Fin r, Real.log (y i / G) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (r : ℝ) * (criticalBias r - G) := by
            rw [hrm, hSumLog, mul_zero, sub_zero, mul_sub]
    have hVarG := sum_sq_sub_eq_add_mul_sq y (criticalBias r) G hrm
    have hSqLe : ∑ i : Fin r, (y i - criticalBias r) ^ 2 ≤ ∑ i : Fin r, (y i - G) ^ 2 := by
      rw [hVarG]
      nlinarith [sq_nonneg (criticalBias r - G)]
    have hDiv : (1 / (2 * (r : ℝ) * b)) * ∑ i : Fin r, (y i - G) ^ 2 ≤ criticalBias r - G := by
      have hMul : ∑ i : Fin r, (y i - G) ^ 2 ≤ (criticalBias r - G) * (2 * (r : ℝ) * b) := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * b)).mp hSumIneq
        linarith
      rwa [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * (r : ℝ) * b)]
    exact (mul_le_mul_of_nonneg_left hSqLe (by positivity)).trans hDiv

private lemma prod_le_mean_pow {r : ℕ} (hr : 1 ≤ r) {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∏ i : Fin r, x i ≤ ((∑ i : Fin r, x i) / (r : ℝ)) ^ r := by
  set m : ℝ := (∑ i : Fin r, x i) / (r : ℝ)
  have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun i _ ↦ hx i) hrPos.le
  rcases hm0.eq_or_lt with hmEq | hmPos
  · have hsum0 : ∑ i : Fin r, x i = 0 := by
      dsimp [m] at hmEq
      exact (div_eq_zero_iff.mp hmEq.symm).resolve_right hrPos.ne'
    have hx0 : ∀ i ∈ (Finset.univ : Finset (Fin r)), x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx i).mp hsum0
    rw [← hmEq, zero_pow (by omega), Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩)
      (hx0 _ (Finset.mem_univ _))]
  · have hdiv : (∏ i : Fin r, x i / m) ≤ 1 := by
      calc
        (∏ i : Fin r, x i / m) ≤ ∏ i : Fin r, Real.exp (x i / m - 1) :=
          Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (hx i) hmPos.le) fun i _ ↦ by
            linarith [Real.add_one_le_exp (x i / m - 1)]
        _ = Real.exp (∑ i : Fin r, (x i / m - 1)) := (Real.exp_sum Finset.univ _).symm
        _ = 1 := by
          have hSumPos : 0 < ∑ i : Fin r, x i := by
            dsimp [m] at hmPos
            exact (div_pos_iff_of_pos_right hrPos).mp hmPos
          have hsumDiv : ∑ i : Fin r, x i / m = (r : ℝ) := by
            have h1 : (∑ i : Fin r, x i / m) = (∑ i : Fin r, x i) / m := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
            rw [h1]
            dsimp [m]
            field_simp [hrPos.ne', hSumPos.ne']
          simp [Finset.sum_sub_distrib, hsumDiv, Real.exp_zero]
    rwa [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_le_one (pow_pos hmPos r)] at hdiv

/-- **Sub-sum AM–GM stability lemma**: for $r \ge 2$, $p_* = (r - 1) / r$, and
$x_1, \dots, x_r \ge 0$ satisfying $\sum_{i=1}^r x_i \le r - 1$,
$$\frac{p_*^{r - 1}}{4 r (r - 1)} \sum_{i=1}^r (x_i - p_*)^2 \le p_*^r - \prod_{i=1}^r x_i.$$ -/
theorem agm_stability_sub_sum {r : ℕ} (hr : 2 ≤ r) {x : Fin r → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i : Fin r, x i ≤ (r : ℝ) - 1) :
    (criticalBias r ^ (r - 1) / (4 * (r : ℝ) * ((r : ℝ) - 1))) *
      ∑ i : Fin r, (x i - criticalBias r) ^ 2 ≤
      criticalBias r ^ r - ∏ i : Fin r, x i := by
  set b : ℝ := (r : ℝ) - 1
  set pStar : ℝ := criticalBias r
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hbPos : 0 < b := by dsimp [b]; linarith
  have hpPos : 0 < pStar := criticalBias_pos hr
  set s : ℝ := b - ∑ i : Fin r, x i
  have hs0 : 0 ≤ s := sub_nonneg.mpr hsum
  have hsLe : s ≤ b := by
    dsimp [s]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hx i]
  let y : Fin r → ℝ := fun i ↦ x i + s / (r : ℝ)
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ add_nonneg (hx i) (div_nonneg hs0 hrPos.le)
  have hxy : ∀ i, x i ≤ y i := fun i ↦ le_add_of_nonneg_right (div_nonneg hs0 hrPos.le)
  have hySum : ∑ i : Fin r, y i = b := by
    dsimp [y]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hrPos.ne']
    dsimp [s]
    ring
  have hy1 : ∀ i, y i ≤ b := fun i ↦ by
    rw [← hySum]
    exact Finset.single_le_sum (fun j _ ↦ hy0 j) (Finset.mem_univ i)
  have hProdXY : ∏ i : Fin r, x i ≤ ∏ i : Fin r, y i :=
    Finset.prod_le_prod₀ (fun i _ ↦ hx i) fun i _ ↦ hxy i
  set z : ℝ := ∏ i : Fin r, (y i) ^ (1 / (r : ℝ))
  have hz0 : 0 ≤ z := Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hy0 i) _
  have hzPow : z ^ r = ∏ i : Fin r, y i := by
    dsimp [z]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hy0 i), one_div_mul_cancel hrPos.ne', Real.rpow_one]
  have hCF := am_gm_stability_cartwright_field hr hy0 hy1 hySum
  have hzLe : z ≤ pStar := by
    have hNonneg : 0 ≤ (1 / (2 * (r : ℝ) * b)) * ∑ i : Fin r, (y i - pStar) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hPowSub : pStar ^ (r - 1) * (pStar - z) ≤ pStar ^ r - z ^ r := by
    have hEq : pStar ^ r - z ^ r =
        pStar ^ (r - 1) * (pStar - z) + (pStar ^ (r - 1) - z ^ (r - 1)) * z := by
      have hrEq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hrEq, pow_succ, pow_succ]
      ring
    rw [hEq]
    nlinarith [pow_le_pow_left₀ hz0 hzLe (r - 1)]
  have hTangent : (pStar ^ (r - 1) / (2 * (r : ℝ) * b)) * ∑ i : Fin r, (y i - pStar) ^ 2 ≤
      pStar ^ r - ∏ i : Fin r, x i := by
    calc
      (pStar ^ (r - 1) / (2 * (r : ℝ) * b)) * ∑ i : Fin r, (y i - pStar) ^ 2
          = pStar ^ (r - 1) * ((1 / (2 * (r : ℝ) * b)) * ∑ i : Fin r, (y i - pStar) ^ 2) := by ring
      _ ≤ pStar ^ (r - 1) * (pStar - z) :=
          mul_le_mul_of_nonneg_left hCF (pow_nonneg hpPos.le _)
      _ ≤ pStar ^ r - z ^ r := hPowSub
      _ = pStar ^ r - ∏ i : Fin r, y i := by rw [hzPow]
      _ ≤ pStar ^ r - ∏ i : Fin r, x i := by linarith
  have hDispl : ∑ i : Fin r, (x i - pStar) ^ 2 =
      (∑ i : Fin r, (y i - pStar) ^ 2) + s ^ 2 / (r : ℝ) := by
    have hstep : ∀ i : Fin r, (x i - pStar) ^ 2 =
        (y i - pStar) ^ 2 - 2 * (s / (r : ℝ)) * (y i - pStar) + (s / (r : ℝ)) ^ 2 :=
      fun i ↦ by dsimp [y]; ring
    have hyMean : ∑ i : Fin r, (y i - pStar) = 0 := by
      rw [Finset.sum_sub_distrib, hySum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_criticalBias (by omega), sub_self]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hyMean, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hrPos.ne']
  set u : ℝ := s / b
  have hu0 : 0 ≤ u := div_nonneg hs0 hbPos.le
  have hu1 : u ≤ 1 := (div_le_one hbPos).mpr hsLe
  have hMeanX : (∑ i : Fin r, x i) / (r : ℝ) = pStar * (1 - u) := by
    have hsumX : ∑ i : Fin r, x i = b - s := by dsimp [s]; ring
    rw [hsumX]
    dsimp [pStar, u]
    rw [criticalBias_apply]
    dsimp [b]
    have hr1Ne : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hrPos.ne', hr1Ne]
  have h1uPow : u ^ 2 ≤ 1 - (1 - u) ^ r := by
    have hle2 : (1 - u) ^ r ≤ (1 - u) ^ 2 :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hr
    nlinarith
  have hNormal : (pStar ^ (r - 1) / (2 * (r : ℝ) * b)) * (s ^ 2 / (r : ℝ)) ≤
      pStar ^ r - ∏ i : Fin r, x i := by
    have hProdMean := prod_le_mean_pow (by omega) hx
    rw [hMeanX, mul_pow] at hProdMean
    have hStep1 : pStar ^ r * u ^ 2 ≤ pStar ^ r - ∏ i : Fin r, x i := by
      calc
        pStar ^ r * u ^ 2 ≤ pStar ^ r * (1 - (1 - u) ^ r) :=
          mul_le_mul_of_nonneg_left h1uPow (pow_nonneg hpPos.le r)
        _ = pStar ^ r - pStar ^ r * (1 - u) ^ r := by ring
        _ ≤ pStar ^ r - ∏ i : Fin r, x i := by linarith
    have hStep2 : (pStar ^ (r - 1) / (2 * (r : ℝ) * b)) * (s ^ 2 / (r : ℝ)) ≤
        pStar ^ r * u ^ 2 := by
      have hpEq : pStar ^ r = pStar ^ (r - 1) * (b / (r : ℝ)) := by
        have hrEq : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hrEq, pow_succ]
        dsimp [pStar, b]
        rw [criticalBias_apply]
      rw [hpEq]
      dsimp [u]
      have hCoef : (1 / (2 * (r : ℝ) * b)) * (s ^ 2 / (r : ℝ)) ≤
          (b / (r : ℝ)) * (s / b) ^ 2 := by
        have hL : (1 / (2 * (r : ℝ) * b)) * (s ^ 2 / (r : ℝ)) =
            s ^ 2 / (2 * (r : ℝ) ^ 2 * b) := by
          field_simp [hrPos.ne', hbPos.ne']
        have hR : (b / (r : ℝ)) * (s / b) ^ 2 = s ^ 2 / ((r : ℝ) * b) := by
          field_simp [hrPos.ne', hbPos.ne']
        rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
        have hDen : (r : ℝ) * b ≤ 2 * (r : ℝ) ^ 2 * b := by nlinarith
        exact mul_le_mul_of_nonneg_left hDen (sq_nonneg s)
      calc
        (pStar ^ (r - 1) / (2 * (r : ℝ) * b)) * (s ^ 2 / (r : ℝ))
            = pStar ^ (r - 1) * ((1 / (2 * (r : ℝ) * b)) * (s ^ 2 / (r : ℝ))) := by ring
        _ ≤ pStar ^ (r - 1) * ((b / (r : ℝ)) * (s / b) ^ 2) :=
            mul_le_mul_of_nonneg_left hCoef (pow_nonneg hpPos.le _)
        _ = pStar ^ (r - 1) * (b / (r : ℝ)) * (s / b) ^ 2 := by ring
    exact hStep2.trans hStep1
  have hHalf : pStar ^ (r - 1) / (4 * (r : ℝ) * b) =
      (1 / 2 : ℝ) * (pStar ^ (r - 1) / (2 * (r : ℝ) * b)) := by ring_nf
  rw [hDispl, hHalf]
  linarith

/-! ### 3. Critical-sum lemma and comparison lemma -/

/-- **Critical-sum inequality**: for $r \ge 2$ and any $r$-cross-intersecting tuple
$\mathcal{F} : \mathrm{Fin}\, r \to \mathcal{P}(\mathcal{P}(X))$,
$$\sum_{i=1}^r \mu_{(r - 1)/r}(\mathcal{F}_i) \le r - 1.$$ -/
theorem critical_sum_le {X : Type*} [Fintype X] {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Fin r → Set (Finset X)} (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    ∑ i : Fin r, pBiasedMeasure (criticalBias r) (ℱ i) ≤ (r : ℝ) - 1 := by
  rw [criticalBias_apply]
  exact sum_pBiasedMeasure_critical_le_of_isCrossIntersectingTuple hr hℱ

/-- **Log-measure comparison inequality**: for $0 < p \le q < 1$ and any upward-closed family
$\mathcal{F} \subseteq \mathcal{P}(X)$,
$$\mu_p(\mathcal{F}) \le \mu_q(\mathcal{F})^{\log p / \log q}.$$ -/
theorem comparison_lemma {X : Type*} [Fintype X] {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    pBiasedMeasure p ℱ ≤ (pBiasedMeasure q ℱ) ^ (Real.log p / Real.log q) :=
  pBiasedMeasure_le_rpow_div_log_of_isUpperSet hp hpq hq hℱ

/-- Every increasing subcube $\mathcal{U}_S = \{A \subseteq X \mid S \subseteq A\}$ attains
equality in `comparison_lemma` for $p > 0$ and $0 < q < 1$. -/
theorem comparison_lemma_subcube_eq {X : Type*} [Fintype X] {p q : ℝ}
    (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1) (S : Finset X) :
    pBiasedMeasure p (principalUpper S) =
      (pBiasedMeasure q (principalUpper S)) ^ (Real.log p / Real.log q) :=
  pBiasedMeasure_principalUpper_eq_rpow_div_log hp hq0 hq1 S

/-! ### 4. Sharp $p$-biased product theorem -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (α : ℝ) :
    (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Sharp $p$-biased product bound**: for $r \ge 2$, $0 \le p \le (r - 1) / r$, and any
$r$-cross-intersecting tuple $\mathcal{F} : \mathrm{Fin}\, r \to \mathcal{P}(\mathcal{P}(X))$,
$$\prod_{i=1}^r \mu_p(\mathcal{F}_i) \le p^r.$$ -/
theorem prod_pBiasedMeasure_le_pow {X : Type*} [Fintype X] {r : ℕ} (hr : 2 ≤ r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ criticalBias r)
    {ℱ : Fin r → Set (Finset X)} (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    ∏ i : Fin r, pBiasedMeasure p (ℱ i) ≤ p ^ r := by
  rcases hp0.eq_or_lt with rfl | hpPos
  · have h0 := (prod_pBiasedMeasure_eq_zero_of_isCrossIntersectingTuple_of_eq_zero
      (p := fun _ : Fin r ↦ (0 : ℝ)) (i₀ := ⟨0, by omega⟩) rfl hℱ).1
    rw [h0, zero_pow (by omega)]
  · set q : ℝ := criticalBias r
    set α : ℝ := Real.log p / Real.log q
    have hq0 : 0 < q := criticalBias_pos hr
    have hq1 : q < 1 := criticalBias_lt_one (by omega)
    have hqIcc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0.le, hq1.le⟩
    have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hpPos.le, hp1.trans hq1.le⟩
    have hα0 : 0 ≤ α := div_nonneg_of_nonpos (Real.log_nonpos hpPos.le hpIcc.2)
      (Real.log_neg hq0 hq1).le
    have hqα : q ^ α = p := by
      rw [Real.rpow_def_of_pos hq0, mul_div_cancel₀ _ (Real.log_neg hq0 hq1).ne, Real.exp_log hpPos]
    let 𝒢 : Fin r → Set (Finset X) := fun i ↦ (_root_.upperClosure (ℱ i) : Set (Finset X))
    have h𝒢Cross : Set.IsCrossIntersectingTuple 𝒢 := hℱ.upperClosure
    have hμq0 : ∀ i : Fin r, 0 ≤ pBiasedMeasure q (𝒢 i) :=
      fun i ↦ pBiasedMeasure_nonneg hqIcc (𝒢 i)
    have hMeanLe : (∑ i : Fin r, pBiasedMeasure q (𝒢 i)) / (r : ℝ) ≤ q := by
      have hrPos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hrPos, mul_comm, mul_criticalBias (by omega)]
      exact critical_sum_le hr h𝒢Cross
    calc
      ∏ i : Fin r, pBiasedMeasure p (ℱ i)
          ≤ ∏ i : Fin r, pBiasedMeasure p (𝒢 i) :=
            Finset.prod_le_prod₀ (fun i _ ↦ pBiasedMeasure_nonneg hpIcc (ℱ i)) fun i _ ↦
              pBiasedMeasure_mono hpIcc subset_upperClosure
      _ ≤ ∏ i : Fin r, (pBiasedMeasure q (𝒢 i)) ^ α :=
            Finset.prod_le_prod₀ (fun i _ ↦ pBiasedMeasure_nonneg hpIcc (𝒢 i)) fun i _ ↦
              comparison_lemma hpPos hp1 hq1 (_root_.upperClosure (ℱ i)).upper
      _ = (∏ i : Fin r, pBiasedMeasure q (𝒢 i)) ^ α :=
            (finset_prod_rpow Finset.univ _ (fun i _ ↦ hμq0 i) α).symm
      _ ≤ (((∑ i : Fin r, pBiasedMeasure q (𝒢 i)) / (r : ℝ)) ^ r) ^ α :=
            Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ hμq0 i)
              (prod_le_mean_pow (by omega) hμq0) hα0
      _ ≤ (q ^ r) ^ α :=
            Real.rpow_le_rpow (pow_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ hμq0 i)
              (Nat.cast_nonneg r)) r)
              (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ ↦ hμq0 i)
                (Nat.cast_nonneg r)) hMeanLe r) hα0
      _ = p ^ r := by
            rw [← Real.rpow_natCast q r, ← Real.rpow_mul hq0.le, mul_comm (r : ℝ) α,
              Real.rpow_mul hq0.le, hqα, Real.rpow_natCast]

/-- **Equal-bias resolution of the Frankl–Tokushige conjecture**: for all $r \ge 2$, $n \in
\mathbb{N}$, $0 \le p \le (r - 1) / r$, and $r$-cross-intersecting tuples $\mathcal{F}$ on
`Fin n`, $\prod_{i=1}^r \mu_p(\mathcal{F}_i) \le \prod_{i=1}^r p$. -/
theorem frankl_tokushige_equal_bias (r n : ℕ) (hr : 2 ≤ r) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ ((r : ℝ) - 1) / (r : ℝ))
    (ℱ : Fin r → Set (Finset (Fin n))) (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    ∏ i : Fin r, pBiasedMeasure p (ℱ i) ≤ ∏ _i : Fin r, p := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact prod_pBiasedMeasure_le_pow hr hp0 (by rwa [criticalBias_apply]) hℱ

/-- **Confirmation of Tokushige's $3$-cross-intersecting product conjecture**: for $0 \le p \le
2 / 3$ and any $3$-cross-intersecting tuple $\mathcal{F}$ on `Fin n`,
$\prod_{i=1}^3 \mu_p(\mathcal{F}_i) \le p^3$. -/
theorem tokushige_three_cross_intersecting_product {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 2 / 3)
    {ℱ : Fin 3 → Set (Finset (Fin n))} (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    ∏ i : Fin 3, pBiasedMeasure p (ℱ i) ≤ p ^ 3 := by
  refine prod_pBiasedMeasure_le_pow (by decide) hp0 ?_ hℱ
  rw [criticalBias_apply]
  norm_num
  exact hp1

/-- For every coordinate $j \in X$, the constant $1$-star tuple `fun _ ↦ principalStar j` is
cross-intersecting. -/
theorem isCrossIntersectingTuple_const_principalStar {ι X : Type*} (j : X) :
    Set.IsCrossIntersectingTuple (fun _ : ι ↦ principalStar j) := by
  simp_rw [principalStar_def]
  exact Set.isCrossIntersectingTuple_const_star j

/-- Every common $1$-star `principalStar j` attains $\prod_{i=1}^r \mu_p(\mathcal{S}_j) = p^r$. -/
theorem prod_pBiasedMeasure_principalStar_eq_pow {X : Type*} [Fintype X]
    (r : ℕ) (p : ℝ) (j : X) :
    (∏ _i : Fin r, pBiasedMeasure p (principalStar j)) = p ^ r := by
  simp [pBiasedMeasure_principalStar]

/-! ### 5. Binomial variance, Chebyshev tail bound, and supercritical sharpness -/

/-- First moment of subset cardinality under $\mu_p$: $\mathbb{E}_p[|A|] = |X| \cdot p$. -/
theorem pBiasedExpect_card {X : Type*} [Fintype X] (p : ℝ) :
    pBiasedExpect p (fun A : Finset X ↦ (A.card : ℝ)) = (Fintype.card X : ℝ) * p := by
  classical
  have hCard : ∀ A : Finset X, (A.card : ℝ) = ∑ x : X, if x ∈ A then (1 : ℝ) else 0 := fun A ↦ by
    have hFilter : Finset.univ.filter (· ∈ A) = A := by ext x; simp
    rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hCoord : ∀ x : X, pBiasedExpect p (fun A : Finset X ↦ if x ∈ A then (1 : ℝ) else 0) = p :=
    fun x ↦ by
      have := pBiasedExpect_indicator p (principalStar x)
      simpa [mem_principalStar_iff, pBiasedMeasure_principalStar] using this
  rw [pBiasedExpect_congr hCard, pBiasedExpect_sum]
  simp [hCoord]

/-- Variance of subset cardinality under $\mu_p$:
$\mathbb{E}_p[(|A| - |X| p)^2] = |X| p (1 - p)$. -/
theorem pBiasedExpect_sq_card_sub_eq {X : Type*} [Fintype X] (p : ℝ) :
    pBiasedExpect p (fun A : Finset X ↦ ((A.card : ℝ) - (Fintype.card X : ℝ) * p) ^ 2) =
      (Fintype.card X : ℝ) * p * (1 - p) := by
  classical
  let Y : X → Finset X → ℝ := fun x A ↦ (if x ∈ A then (1 : ℝ) else 0) - p
  have hSub : ∀ A : Finset X,
      (A.card : ℝ) - (Fintype.card X : ℝ) * p = ∑ x : X, Y x A := fun A ↦ by
    have hCard : (A.card : ℝ) = ∑ x : X, if x ∈ A then (1 : ℝ) else 0 := by
      have hFilter : Finset.univ.filter (· ∈ A) = A := by ext x; simp
      rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [Y, Finset.sum_sub_distrib, ← hCard]
  have hSq : ∀ A : Finset X,
      ((A.card : ℝ) - (Fintype.card X : ℝ) * p) ^ 2 =
        ∑ x : X, ∑ y : X, Y x A * Y y A := fun A ↦ by
    rw [hSub A, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum Finset.univ (fun y ↦ Y y A) (Y x A)
  have hCoord : ∀ x : X, pBiasedExpect p (fun A : Finset X ↦ if x ∈ A then (1 : ℝ) else 0) = p :=
    fun x ↦ by
      have := pBiasedExpect_indicator p (principalStar x)
      simpa [mem_principalStar_iff, pBiasedMeasure_principalStar] using this
  have hPair : ∀ x y : X,
      pBiasedExpect p (fun A : Finset X ↦ Y x A * Y y A) =
        if x = y then p * (1 - p) else 0 := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy
      have hDiag : ∀ A : Finset X,
          Y x A * Y x A = p ^ 2 + (1 - 2 * p) * (if x ∈ A then (1 : ℝ) else 0) := fun A ↦ by
        dsimp [Y]
        split_ifs <;> ring
      simp only [↓reduceIte]
      rw [pBiasedExpect_congr hDiag, pBiasedExpect_add, pBiasedExpect_const,
        pBiasedExpect_mul_left, hCoord x]
      ring
    · have hOff : ∀ A : Finset X, Y x A * Y y A =
          (if A ∈ principalUpper ({x, y} : Finset X) then (1 : ℝ) else 0) -
            p * (if x ∈ A then (1 : ℝ) else 0) -
            p * (if y ∈ A then (1 : ℝ) else 0) + p ^ 2 := fun A ↦ by
        have hMem : A ∈ principalUpper ({x, y} : Finset X) ↔ x ∈ A ∧ y ∈ A := by
          simp [mem_principalUpper_iff, Finset.insert_subset_iff]
        dsimp [Y]
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hMem, hx, hy] <;> ring
      have hTwo : pBiasedExpect p
          (fun A : Finset X ↦ if A ∈ principalUpper ({x, y} : Finset X) then (1 : ℝ) else 0) =
          p ^ 2 := by
        rw [pBiasedExpect_indicator, pBiasedMeasure_principalUpper, Finset.card_pair hxy]
      simp only [hxy, ↓reduceIte]
      rw [pBiasedExpect_congr hOff, pBiasedExpect_add, pBiasedExpect_sub,
        pBiasedExpect_sub, hTwo, pBiasedExpect_mul_left, pBiasedExpect_mul_left, hCoord x,
        hCoord y, pBiasedExpect_const]
      ring
  rw [pBiasedExpect_congr hSq, pBiasedExpect_sum]
  have hRow : ∀ x : X,
      pBiasedExpect p (fun A : Finset X ↦ ∑ y : X, Y x A * Y y A) = p * (1 - p) := fun x ↦ by
    rw [pBiasedExpect_sum]
    simp [hPair x]
  simp only [hRow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Chebyshev lower-tail bound (`≤ t`)** for subset cardinality under $\mu_p$: for
$p \in [0, 1]$ and $t < |X| p$,
$$\mu_p(\{A \subseteq X \mid |A| \le t\}) \le \frac{|X| p (1 - p)}{(|X| p - t)^2}.$$ -/
theorem pBiasedMeasure_card_le_le {X : Type*} [Fintype X] {p t : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t < (Fintype.card X : ℝ) * p) :
    pBiasedMeasure p {A : Finset X | (A.card : ℝ) ≤ t} ≤
      (Fintype.card X : ℝ) * p * (1 - p) / ((Fintype.card X : ℝ) * p - t) ^ 2 := by
  classical
  set ℒ : Set (Finset X) := {A : Finset X | (A.card : ℝ) ≤ t}
  have hDiffPos : 0 < (Fintype.card X : ℝ) * p - t := sub_pos.mpr ht
  have hPoint : ∀ A : Finset X,
      ((Fintype.card X : ℝ) * p - t) ^ 2 * (if A ∈ ℒ then (1 : ℝ) else 0) ≤
        ((A.card : ℝ) - (Fintype.card X : ℝ) * p) ^ 2 := fun A ↦ by
    by_cases hA : A ∈ ℒ
    · simp only [hA, ↓reduceIte, mul_one]
      have hLe : (A.card : ℝ) ≤ t := hA
      nlinarith
    · simp only [hA, ↓reduceIte, mul_zero]
      exact sq_nonneg _
  have hExp := pBiasedExpect_mono hp hPoint
  rw [pBiasedExpect_mul_left, pBiasedExpect_indicator, pBiasedExpect_sq_card_sub_eq] at hExp
  rwa [le_div_iff₀ (pow_pos hDiffPos 2), mul_comm]

/-- **Chebyshev strict lower-tail bound (`< k`)** for subset cardinality under $\mu_p$: for
$p \in [0, 1]$ and $(k : \mathbb{R}) < |X| p$,
$$\mu_p(\{A \subseteq X \mid |A| < k\}) \le \frac{|X| p (1 - p)}{(|X| p - k)^2}.$$ -/
theorem pBiasedMeasure_card_lt_le {X : Type*} [Fintype X] {p : ℝ} {k : ℕ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hk : (k : ℝ) < (Fintype.card X : ℝ) * p) :
    pBiasedMeasure p {A : Finset X | A.card < k} ≤
      (Fintype.card X : ℝ) * p * (1 - p) / ((Fintype.card X : ℝ) * p - (k : ℝ)) ^ 2 :=
  (pBiasedMeasure_mono hp fun _A hA ↦ Set.mem_ofPred.mpr (Nat.cast_lt.mpr hA).le).trans
    (pBiasedMeasure_card_le_le hp hk)

/-- The supercritical upper Hamming family
$\{A \subseteq \mathrm{Fin}\, n \mid |A| > \frac{r - 1}{r} n\}$ showing that the bias threshold
$(r - 1) / r$ in the $p$-biased cross-intersecting product bound is best possible. -/
def supercriticalHammingFamily (r n : ℕ) : Set (Finset (Fin n)) :=
  {A : Finset (Fin n) | (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) < (A.card : ℝ)}

/-- Definitional unfolding of `supercriticalHammingFamily`. -/
theorem supercriticalHammingFamily_def (r n : ℕ) :
    supercriticalHammingFamily r n =
      {A : Finset (Fin n) | (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) < (A.card : ℝ)} := by rfl

/-- Membership characterization for `supercriticalHammingFamily`. -/
@[simp, grind =]
theorem mem_supercriticalHammingFamily_iff {r n : ℕ} {A : Finset (Fin n)} :
    A ∈ supercriticalHammingFamily r n ↔
      (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) < (A.card : ℝ) := by rfl

/-- By the pigeonhole principle on complements, $r$ copies of `supercriticalHammingFamily r n`
form an $r$-cross-intersecting tuple for every $r \ge 2$ and $n \in \mathbb{N}$. -/
theorem isCrossIntersectingTuple_supercriticalHammingFamily {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    Set.IsCrossIntersectingTuple (fun _ : Fin r ↦ supercriticalHammingFamily r n) := by
  rw [Set.isCrossIntersectingTuple_iff]
  intro A hA
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hComplLt : ∀ i : Fin r, (((A i)ᶜ).card : ℝ) < (n : ℝ) / (r : ℝ) := fun i ↦ by
    have hi : (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) < ((A i).card : ℝ) := hA i
    have hLe : (A i).card ≤ n := by simpa using Finset.card_le_univ (A i)
    have hCompl : (((A i)ᶜ).card : ℝ) = (n : ℝ) - ((A i).card : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hLe]
    have hId : (n : ℝ) - (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) = (n : ℝ) / (r : ℝ) := by
      field_simp [hrPos.ne']
      ring
    linarith
  have hSumLt : ((∑ i : Fin r, ((A i)ᶜ).card : ℕ) : ℝ) < (n : ℝ) := by
    have hNe : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc
      ((∑ i : Fin r, ((A i)ᶜ).card : ℕ) : ℝ)
          = ∑ i : Fin r, (((A i)ᶜ).card : ℝ) := Nat.cast_sum _ _
      _ < ∑ _i : Fin r, (n : ℝ) / (r : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hNe fun i _ ↦ hComplLt i
      _ = (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hrPos.ne']
  have hUnionLt : (Finset.univ.biUnion (fun i : Fin r ↦ (A i)ᶜ)).card <
      (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    exact Finset.card_biUnion_le.trans_lt (Nat.cast_lt.mp hSumLt)
  obtain ⟨x, -, hxNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hUnionLt
  refine ⟨x, fun i ↦ ?_⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_compl, not_exists,
    not_not] at hxNot
  exact hxNot i

/-- By the law of large numbers (via Chebyshev's inequality), for $r \ge 2$ and
$p_* < p \le 1$, $\mu_p(\mathrm{supercriticalHammingFamily}\, r\, n) \to 1$ as $n \to \infty$. -/
theorem tendsto_pBiasedMeasure_supercriticalHammingFamily_one {r : ℕ} (hr : 2 ≤ r)
    {p : ℝ} (hp0 : criticalBias r < p) (hp1 : p ≤ 1) :
    Filter.Tendsto (fun n : ℕ ↦ pBiasedMeasure p (supercriticalHammingFamily r n))
      Filter.atTop (nhds 1) := by
  have hpPos : 0 < p := (criticalBias_pos hr).trans hp0
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hpPos.le, hp1⟩
  set δ : ℝ := p - criticalBias r
  have hδ : 0 < δ := sub_pos.mpr hp0
  set C : ℝ := p * (1 - p) / δ ^ 2
  have hComplTendsto : Filter.Tendsto
      (fun n : ℕ ↦ pBiasedMeasure p (supercriticalHammingFamily r n)ᶜ)
      Filter.atTop (nhds 0) := by
    have hUpper : Filter.Tendsto (fun n : ℕ ↦ C * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Filter.Eventually.of_forall fun n ↦ pBiasedMeasure_nonneg hpIcc _) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hEqCompl : (supercriticalHammingFamily r n)ᶜ =
        {A : Finset (Fin n) | (A.card : ℝ) ≤ criticalBias r * (n : ℝ)} := by
      ext A
      simp [criticalBias_apply]
    have htLt : criticalBias r * (n : ℝ) < (Fintype.card (Fin n) : ℝ) * p := by
      rw [Fintype.card_fin]
      nlinarith
    rw [hEqCompl]
    calc
      pBiasedMeasure p {A : Finset (Fin n) | (A.card : ℝ) ≤ criticalBias r * (n : ℝ)}
          ≤ (Fintype.card (Fin n) : ℝ) * p * (1 - p) /
              ((Fintype.card (Fin n) : ℝ) * p - criticalBias r * (n : ℝ)) ^ 2 :=
            pBiasedMeasure_card_le_le hpIcc htLt
      _ = C * (1 / (n : ℝ)) := by
            rw [Fintype.card_fin]
            dsimp [C, δ]
            field_simp [hnPos.ne', hδ.ne']
  have hEq : (fun n : ℕ ↦ pBiasedMeasure p (supercriticalHammingFamily r n)) =
      fun n : ℕ ↦ 1 - pBiasedMeasure p (supercriticalHammingFamily r n)ᶜ := by
    ext n
    linarith [pBiasedMeasure_compl p (supercriticalHammingFamily r n)]
  rw [hEq]
  simpa using tendsto_const_nhds.sub hComplTendsto

/-- For $r \ge 2$ and $(r - 1) / r < p < 1$, all sufficiently large dimensions $n$ satisfy
$p^r < \prod_{i=1}^r \mu_p(\mathrm{supercriticalHammingFamily}\, r\, n)$. -/
theorem eventually_supercritical_prod_gt_pow {r : ℕ} (hr : 2 ≤ r)
    {p : ℝ} (hp0 : criticalBias r < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      p ^ r < ∏ _i : Fin r, pBiasedMeasure p (supercriticalHammingFamily r n) := by
  have hpPos : 0 < p := (criticalBias_pos hr).trans hp0
  have hSingle := tendsto_pBiasedMeasure_supercriticalHammingFamily_one hr hp0 hp1.le
  have hProd : Filter.Tendsto
      (fun n : ℕ ↦ ∏ _i : Fin r, pBiasedMeasure p (supercriticalHammingFamily r n))
      Filter.atTop (nhds 1) := by
    simpa [Finset.prod_const] using hSingle.pow r
  exact hProd.eventually (lt_mem_nhds (pow_lt_one₀ hpPos.le hp1 (by omega)))

/-- Supercritical sharpness witness: for every $r \ge 2$ and $(r - 1) / r < p < 1$, there exists
$n \in \mathbb{N}$ and an $r$-cross-intersecting tuple $\mathcal{F}$ on `Fin n` with
$p^r < \prod_{i=1}^r \mu_p(\mathcal{F}_i)$. -/
theorem exists_supercritical_prod_gt_pow {r : ℕ} (hr : 2 ≤ r)
    {p : ℝ} (hp0 : criticalBias r < p) (hp1 : p < 1) :
    ∃ (n : ℕ) (ℱ : Fin r → Set (Finset (Fin n))),
      Set.IsCrossIntersectingTuple ℱ ∧ p ^ r < ∏ i : Fin r, pBiasedMeasure p (ℱ i) := by
  obtain ⟨n, hn⟩ := (eventually_supercritical_prod_gt_pow hr hp0 hp1).exists
  exact ⟨n, fun _ ↦ supercriticalHammingFamily r n,
    isCrossIntersectingTuple_supercriticalHammingFamily hr n, hn⟩

end Papers.arxiv_2606_15618
