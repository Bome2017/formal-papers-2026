module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a conjecture of
   Goldmakher", arXiv:2605.29111, https://arxiv.org/abs/2605.29111. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29111.Construction
public import PaperLib.NumberTheory.Pretentious.BoundedVariationAveraging

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Prime Real-Part Sum Asymptotics for the Counterexample Function

Asymptotic evaluation of the prime real-part sum
$\mathcal{R}_{f_{\xi, \delta}}(y) = \sum_{p \le y} \frac{\mathrm{Re}(f_{\xi, \delta}(p))}{p}$
from Section 3 of Alexander P. Mangerel, *"On a conjecture of Goldmakher"* (`arXiv:2605.29111`),
together with the unit-frequency Hall–Tenenbaum prime-sum estimate and the logarithmic growth
corollary for $\xi = (\log x)^{-\alpha}$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_29111.exists_abs_sum_primesInRange_periodic_bv_div_sub_le_unit`,
  `Papers.arxiv_2605_29111.not_exists_tenenbaum_pure_variation_error`
* `Papers.arxiv_2605_29111.phiParam`, `Papers.arxiv_2605_29111.phiParam_mem_Ioo`
* `Papers.arxiv_2605_29111.alpha0Param`, `Papers.arxiv_2605_29111.alpha0Param_mem_Ioo`
* `Papers.arxiv_2605_29111.betaParam`, `Papers.arxiv_2605_29111.betaParam_mem_Ioo`
* `Papers.arxiv_2605_29111.exists_primeReSum_counterFunc_small_range`,
  `Papers.arxiv_2605_29111.exists_primeReSum_counterFunc_large_range`,
  `Papers.arxiv_2605_29111.exists_primeReSum_counterFunc_estimate`,
  `Papers.arxiv_2605_29111.exists_primeReSum_counterFunc_ge_at_top`
* `Papers.arxiv_2605_29111.exists_primeReSum_counterFunc_rpow_asymptotic`,
  `Papers.arxiv_2605_29111.exists_primeReSum_counterFunc_large`

## Source correspondence

Corresponds to Section 3 (and `eq:betaDef` in Section 5) of
`GoldConjV3.tex`:
* `lem:TenEst`: `exists_abs_sum_primesInRange_periodic_bv_div_sub_le_unit`,
  `not_exists_tenenbaum_pure_variation_error`
* `eq:phiDef`, `eq:alpha0Bd`, `eq:betaDef`: `phiParam`, `alpha0Param`, `betaParam` and bounds
* `prop:Rx`: `exists_primeReSum_counterFunc_small_range`,
  `exists_primeReSum_counterFunc_large_range`, `exists_primeReSum_counterFunc_estimate`,
  `exists_primeReSum_counterFunc_ge_at_top`
* `cor:largeRx`, `eq:mcRDef`: `exists_primeReSum_counterFunc_rpow_asymptotic`,
  `exists_primeReSum_counterFunc_large`

## Formalization Notes

In `lem:TenEst` (`GoldConjV3.tex`), the error term is stated as $O(V(\phi))$ rather than
$O(V(\phi) + 1)$. For $\phi \equiv 1$ we have $V(\phi) = 0$ while the prime-sum discrepancy on
$(3, 4]$ equals $\log(\log 4 / \log 3) > 0$ (`not_exists_tenenbaum_pure_variation_error`). The
repaired bound with $O(V(\phi) + 1)$ (`exists_abs_sum_primesInRange_periodic_bv_div_sub_le_unit`)
suffices for all applications in the paper.
-/

@[expose] public section

namespace Papers.arxiv_2605_29111

open Finset
open scoped BigOperators

/-! ### Unit-Frequency Hall–Tenenbaum Prime-Sum Estimate -/

/-- Repaired Hall–Tenenbaum bounded-variation prime-sum estimate for unit-bounded frequencies
$t \in [-1, 1] \setminus \{0\}$ and $z > w \ge e^{1/|t|}$: the discrepancy from the mean term is
bounded by $C(V_{[0, 2\pi]}(\phi) + 1)$ for an absolute constant $C > 0$. -/
theorem exists_abs_sum_primesInRange_periodic_bv_div_sub_le_unit :
    ∃ C > 0, ∀ {φ : ℝ → ℝ} {t w z : ℝ},
      t ∈ Set.Icc (-1 : ℝ) 1 → t ≠ 0 →
      Real.exp (1 / |t|) ≤ w → w < z →
      (∀ u, φ (u + 2 * Real.pi) = φ u) →
      BoundedVariationOn φ (Set.Icc 0 (2 * Real.pi)) →
      (∀ u, |φ u| ≤ 1) →
      |∑ p ∈ Pretentious.primesInRange w z, φ (t * Real.log (p : ℝ)) / (p : ℝ) -
        ((1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), φ u) *
          Real.log (Real.log z / Real.log w)| ≤
        C * ((eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal + 1) := by
  obtain ⟨c, C₀, hc, hC₀, hHT⟩ :=
    Pretentious.exists_abs_sum_primesInRange_periodic_bv_div_sub_le
  set L₀ : ℝ := max 1 (c * (Real.log 3) ^ 2)
  set W₀ : ℝ := Real.exp L₀
  set S₀ : ℝ := ∑ p ∈ Pretentious.primesInRange 0 W₀, (1 : ℝ) / (p : ℝ)
  have hL₀_ge : 1 ≤ L₀ := le_max_left _ _
  have hlogW₀ : Real.log W₀ = L₀ := Real.log_exp L₀
  have hW₀_ge2 : 2 ≤ W₀ := by linarith [Real.exp_le_exp.mpr hL₀_ge, Real.exp_one_gt_d9]
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hlogL₀_nn : 0 ≤ Real.log L₀ := Real.log_nonneg hL₀_ge
  refine ⟨C₀ + S₀ + Real.log L₀ + 1, by linarith, ?_⟩
  intro φ t w z ht ht0 hw hwz hper hbv hbd
  have ht_pos : 0 < |t| := abs_pos.mpr ht0
  have hinv_ge : 1 ≤ 1 / |t| := (one_le_div ht_pos).mpr (abs_le.mpr ht)
  have hw_ge2 : 2 ≤ w := by
    linarith [Real.exp_one_gt_d9, (Real.exp_le_exp.mpr hinv_ge).trans hw]
  have hw_pos : 0 < w := by linarith
  have hlogw_ge_inv : 1 / |t| ≤ Real.log w := (Real.le_log_iff_exp_le hw_pos).mpr hw
  have hlogw_pos : 0 < Real.log w := by linarith
  have htw : 1 ≤ |t| * Real.log w :=
    (mul_one_div_cancel ht_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hlogw_ge_inv ht_pos.le)
  have hcut_L₀ : c * (Real.log (2 + |t|)) ^ 2 ≤ L₀ := by
    have hsq : (Real.log (2 + |t|)) ^ 2 ≤ (Real.log 3) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) (by linarith [abs_le.mpr ht])) 2
    exact (mul_le_mul_of_nonneg_left hsq hc.le).trans (le_max_right _ _)
  set V : ℝ := (eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  set μ : ℝ := (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), φ u
  have hμ_le : |μ| ≤ 1 := by
    have hint : |∫ u in (0 : ℝ)..(2 * Real.pi), φ u| ≤ 1 * |2 * Real.pi - 0| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
          (C := 1) (f := φ) fun u _ ↦ by simpa only [Real.norm_eq_abs] using hbd u
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [sub_zero, abs_of_pos h2pi, one_mul] at hint
    dsimp only [μ]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr h2pi)]
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (one_div_mul_cancel h2pi.ne')
  rcases le_or_gt W₀ w with hW₀w | hwW₀
  · have hcut : c * (Real.log (2 + |t|)) ^ 2 ≤ Real.log w :=
      hcut_L₀.trans (hlogW₀ ▸ Real.log_le_log (by linarith) hW₀w)
    exact (hHT hper hbv hbd hw_ge2 hwz.le htw hcut).trans (by nlinarith)
  · have hsmall : ∀ {u : ℝ}, w ≤ u → u ≤ W₀ →
        |∑ p ∈ Pretentious.primesInRange w u, φ (t * Real.log (p : ℝ)) / (p : ℝ) -
          μ * Real.log (Real.log u / Real.log w)| ≤ S₀ + Real.log L₀ := by
      intro u hwu huW₀
      have hsum_le :
          |∑ p ∈ Pretentious.primesInRange w u, φ (t * Real.log (p : ℝ)) / (p : ℝ)| ≤ S₀ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun p hp ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Pretentious.primesInRange_subset_primesInRange (by linarith) huW₀)
              fun _ _ _ ↦ by positivity))
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos
        rw [abs_div, abs_of_pos hp_pos]
        exact div_le_div_of_nonneg_right (hbd _) hp_pos.le
      have hratio_ge : 1 ≤ Real.log u / Real.log w :=
        (one_le_div hlogw_pos).mpr (Real.log_le_log hw_pos hwu)
      have hratio_le : Real.log u / Real.log w ≤ L₀ := by
        rw [div_le_iff₀ hlogw_pos]
        have : Real.log u ≤ L₀ := hlogW₀ ▸ Real.log_le_log (by linarith) huW₀
        nlinarith
      have hlog_nn : 0 ≤ Real.log (Real.log u / Real.log w) := Real.log_nonneg hratio_ge
      have hlog_le : Real.log (Real.log u / Real.log w) ≤ Real.log L₀ :=
        Real.log_le_log (by linarith) hratio_le
      have hmean_le : |μ * Real.log (Real.log u / Real.log w)| ≤ Real.log L₀ := by
        rw [abs_mul, abs_of_nonneg hlog_nn]; nlinarith
      exact (abs_sub _ _).trans (add_le_add hsum_le hmean_le)
    rcases le_or_gt z W₀ with hzW₀ | hW₀z
    · exact (hsmall hwz.le hzW₀).trans (by nlinarith)
    · have hsplit_sum :
          ∑ p ∈ Pretentious.primesInRange w z, φ (t * Real.log (p : ℝ)) / (p : ℝ) =
            (∑ p ∈ Pretentious.primesInRange w W₀, φ (t * Real.log (p : ℝ)) / (p : ℝ)) +
            (∑ p ∈ Pretentious.primesInRange W₀ z, φ (t * Real.log (p : ℝ)) / (p : ℝ)) := by
        rw [← Pretentious.primesInRange_union_primesInRange hwW₀.le hW₀z.le,
          Finset.sum_union (Pretentious.disjoint_primesInRange w W₀ z)]
      have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwz.le)
      have hlogW₀_pos : 0 < Real.log W₀ := by linarith
      have hsplit_log :
          Real.log (Real.log z / Real.log w) =
            Real.log (Real.log W₀ / Real.log w) + Real.log (Real.log z / Real.log W₀) := by
        rw [← Real.log_mul (div_pos hlogW₀_pos hlogw_pos).ne'
          (div_pos hlogz_pos hlogW₀_pos).ne']
        congr 1; field_simp [hlogw_pos.ne', hlogW₀_pos.ne']
      have htw_W₀ : 1 ≤ |t| * Real.log W₀ :=
        htw.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hw_pos hwW₀.le) ht_pos.le)
      have htail := hHT hper hbv hbd hW₀_ge2 hW₀z.le htw_W₀ (hlogW₀ ▸ hcut_L₀)
      have hhead := hsmall hwW₀.le le_rfl
      have hrew :
          (∑ p ∈ Pretentious.primesInRange w z, φ (t * Real.log (p : ℝ)) / (p : ℝ)) -
            μ * Real.log (Real.log z / Real.log w) =
          ((∑ p ∈ Pretentious.primesInRange w W₀, φ (t * Real.log (p : ℝ)) / (p : ℝ)) -
            μ * Real.log (Real.log W₀ / Real.log w)) +
          ((∑ p ∈ Pretentious.primesInRange W₀ z, φ (t * Real.log (p : ℝ)) / (p : ℝ)) -
            μ * Real.log (Real.log z / Real.log W₀)) := by
        rw [hsplit_sum, hsplit_log]; ring
      rw [hrew]
      exact (abs_add_le _ _).trans ((add_le_add hhead htail).trans (by nlinarith))

/-- Counterexample showing that a pure $O(V(\phi))$ error term in the Hall–Tenenbaum prime-sum
bound is false: for $\phi \equiv 1$, $t = 1$, $w = 3$, $z = 4$, the total variation vanishes while
there are no primes in $(3, 4]$ and $\log(\log 4 / \log 3) > 0$. -/
theorem not_exists_tenenbaum_pure_variation_error :
    ¬ ∃ C : ℝ, ∀ {φ : ℝ → ℝ} {t w z : ℝ},
      t ∈ Set.Icc (-1 : ℝ) 1 → t ≠ 0 →
      Real.exp (1 / |t|) ≤ w → w < z →
      (∀ u, φ (u + 2 * Real.pi) = φ u) →
      BoundedVariationOn φ (Set.Icc 0 (2 * Real.pi)) →
      (∀ u, |φ u| ≤ 1) →
      |∑ p ∈ Pretentious.primesInRange w z, φ (t * Real.log (p : ℝ)) / (p : ℝ) -
        ((1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), φ u) *
          Real.log (Real.log z / Real.log w)| ≤
        C * (eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal := by
  rintro ⟨C, hC⟩
  have hevar : eVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 (2 * Real.pi)) = 0 :=
    eVariationOn.constant_on (fun _ ⟨_, _, hy⟩ _ ⟨_, _, hz⟩ ↦ hy.symm.trans hz)
  have hbv : BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 (2 * Real.pi)) := by
    rw [BoundedVariationOn, hevar]; exact ENNReal.zero_ne_top
  have hexp : Real.exp (1 / |(1 : ℝ)|) ≤ (3 : ℝ) := by norm_num; linarith [Real.exp_one_lt_d9]
  have hspec := hC (φ := fun _ ↦ (1 : ℝ)) (t := 1) (w := 3) (z := 4)
    (by norm_num) (by norm_num) hexp (by norm_num) (fun _ ↦ rfl) hbv (fun _ ↦ by norm_num)
  have hempty : Pretentious.primesInRange 3 4 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Pretentious.mem_primesInRange.mp hp with ⟨hp_prime, h3p, hp4⟩
    have h3 : 3 < p := by exact_mod_cast h3p
    have h4 : p ≤ 4 := by exact_mod_cast hp4
    have hp_eq : p = 4 := by omega
    exact absurd (hp_eq ▸ hp_prime) (by decide)
  have hint :
      (1 / (2 * Real.pi)) * ∫ _u in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) = 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    exact one_div_mul_cancel (by positivity)
  have hlog_pos : 0 < Real.log (Real.log 4 / Real.log 3) :=
    Real.log_pos ((one_lt_div (Real.log_pos (by norm_num))).mpr
      (Real.log_lt_log (by norm_num) (by norm_num)))
  rw [hempty, Finset.sum_empty, hint, one_mul, zero_sub, abs_neg, abs_of_pos hlog_pos,
    hevar, ENNReal.toReal_zero, mul_zero] at hspec
  linarith

/-! ### Phase Parameters $\phi(\delta)$, $\alpha_0(\delta)$, and $\beta(\delta, \alpha)$ -/

/-- The asymptotic phase parameter $\phi(\delta) = -\delta(2 - \sqrt{1 - (\delta + 1)^{-2}})$. -/
noncomputable def phiParam (δ : ℝ) : ℝ :=
  -δ * (2 - Real.sqrt (1 - 1 / (δ + 1) ^ 2))

/-- Definitional unfolding of `phiParam`. -/
theorem phiParam_def (δ : ℝ) :
    phiParam δ = -δ * (2 - Real.sqrt (1 - 1 / (δ + 1) ^ 2)) := rfl

/-- For $\delta \in (0, 1/2)$, $\phi(\delta) \in (-2\delta, -\delta)$. -/
theorem phiParam_mem_Ioo {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    phiParam δ ∈ Set.Ioo (-2 * δ) (-δ) := by
  have hδ0 : 0 < δ := hδ.1
  have hinv_pos : 0 < 1 / (δ + 1) ^ 2 := by positivity
  have hinv_lt : 1 / (δ + 1) ^ 2 < 1 := (div_lt_one (by nlinarith)).mpr (by nlinarith)
  have hsqrt_pos : 0 < Real.sqrt (1 - 1 / (δ + 1) ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt : Real.sqrt (1 - 1 / (δ + 1) ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  rw [phiParam_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- Threshold exponent $\alpha_0(\delta) = \frac{|\phi(\delta)|}{\pi(1 - \delta) + |\phi(\delta)|}$.
-/
noncomputable def alpha0Param (δ : ℝ) : ℝ :=
  |phiParam δ| / (Real.pi * (1 - δ) + |phiParam δ|)

/-- Definitional unfolding of `alpha0Param`. -/
theorem alpha0Param_def (δ : ℝ) :
    alpha0Param δ = |phiParam δ| / (Real.pi * (1 - δ) + |phiParam δ|) := rfl

/-- For $\delta \in (0, 1/2)$, $\alpha_0(\delta) \in (0, 4\delta / \pi)$. -/
theorem alpha0Param_mem_Ioo {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    alpha0Param δ ∈ Set.Ioo 0 (4 * δ / Real.pi) := by
  have hδ0 : 0 < δ := hδ.1
  have hδ12 : δ < 1 / 2 := hδ.2
  have hphi := phiParam_mem_Ioo hδ
  have hphi_neg : phiParam δ < 0 := lt_trans hphi.2 (by linarith)
  have habs_pos : 0 < |phiParam δ| := abs_pos.mpr hphi_neg.ne
  have habs_lt : |phiParam δ| < 2 * δ := by rw [abs_of_neg hphi_neg]; linarith [hphi.1]
  have hden_pos : 0 < Real.pi * (1 - δ) + |phiParam δ| :=
    add_pos (mul_pos Real.pi_pos (by linarith)) habs_pos
  rw [alpha0Param_def]
  refine ⟨div_pos habs_pos hden_pos, (div_lt_div_iff₀ hden_pos Real.pi_pos).mpr ?_⟩
  have h1 : 2 * δ * Real.pi < 4 * δ * (1 - δ) * Real.pi :=
    mul_lt_mul_of_pos_right (by nlinarith) Real.pi_pos
  have h2 : |phiParam δ| * Real.pi < 2 * δ * Real.pi :=
    mul_lt_mul_of_pos_right habs_lt Real.pi_pos
  have h3 : 0 < 4 * δ * |phiParam δ| := by positivity
  linarith

/-- Growth exponent $\beta(\delta, \alpha) = \alpha(1 + |\phi(\delta)|/\pi - \delta) -
|\phi(\delta)|/\pi$. -/
noncomputable def betaParam (δ α : ℝ) : ℝ :=
  α * (1 + |phiParam δ| / Real.pi - δ) - |phiParam δ| / Real.pi

/-- Definitional unfolding of `betaParam`. -/
theorem betaParam_def (δ α : ℝ) :
    betaParam δ α = α * (1 + |phiParam δ| / Real.pi - δ) - |phiParam δ| / Real.pi := rfl

/-- For $\delta \in (0, 1/2)$ and $\alpha \in (\alpha_0(\delta), 1)$,
$\beta(\delta, \alpha) \in (0, \alpha)$. -/
theorem betaParam_mem_Ioo {δ α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : α ∈ Set.Ioo (alpha0Param δ) 1) :
    betaParam δ α ∈ Set.Ioo 0 α := by
  have hδ0 : 0 < δ := hδ.1
  have hphi_neg : phiParam δ < 0 := lt_trans (phiParam_mem_Ioo hδ).2 (by linarith)
  have habs_pos : 0 < |phiParam δ| := abs_pos.mpr hphi_neg.ne
  have hα_pos : 0 < α := (alpha0Param_mem_Ioo hδ).1.trans hα.1
  have hden_pos : 0 < Real.pi * (1 - δ) + |phiParam δ| :=
    add_pos (mul_pos Real.pi_pos (by linarith [hδ.2])) habs_pos
  have hlt : |phiParam δ| < α * (Real.pi * (1 - δ) + |phiParam δ|) := by
    have h := hα.1; rwa [alpha0Param_def, div_lt_iff₀ hden_pos] at h
  have hdiv_pos : 0 < |phiParam δ| / Real.pi := div_pos habs_pos Real.pi_pos
  rw [betaParam_def]
  refine ⟨?_, ?_⟩
  · have hstep := div_lt_div_of_pos_right hlt Real.pi_pos
    have hrew : α * (Real.pi * (1 - δ) + |phiParam δ|) / Real.pi =
        α * (1 + |phiParam δ| / Real.pi - δ) := by field_simp [Real.pi_pos.ne']; ring
    linarith
  · have h1 : 0 < (1 - α) * (|phiParam δ| / Real.pi) := mul_pos (by linarith [hα.2]) hdiv_pos
    have h2 : 0 < α * δ := mul_pos hα_pos hδ0
    linarith

/-! ### Prime Real-Part Sum Estimates -/

/-- For nonnegative $x$, `Pretentious.primesInRange 0 x` coincides with `Nat.primesLE ⌊x⌋₊`. -/
private lemma primesInRange_zero_eq_primesLE {x : ℝ} (hx : 0 ≤ x) :
    Pretentious.primesInRange 0 x = Nat.primesLE ⌊x⌋₊ := by
  rw [← EulerProduct.filter_Icc_one_prime_eq_primesLE]
  ext p
  simp only [Pretentious.mem_primesInRange, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨⟨hp.one_lt.le, (Nat.le_floor_iff hx).mpr hpx⟩, hp⟩,
    fun ⟨⟨_, hpx⟩, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hx).mp hpx⟩⟩

/-- Small-range asymptotic for $\mathcal{R}_{f_{\xi, \delta}}(y)$: there is an absolute constant
$C > 0$ such that for all $\delta \in (0, 1/2)$, $\xi \in [-1, 1] \setminus \{0\}$, and
$2 \le y \le e^{1/|\xi|}$, $|\mathcal{R}_{f_{\xi, \delta}}(y) - (1 - \delta)\log\log y| \le C$.
-/
theorem exists_primeReSum_counterFunc_small_range :
    ∃ C > 0, ∀ {δ ξ y : ℝ},
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) → ξ ∈ Set.Icc (-1 : ℝ) 1 → ξ ≠ 0 →
      2 ≤ y → y ≤ Real.exp (1 / |ξ|) →
      |primeReSum (counterFunc ξ δ) y - (1 - δ) * Real.log (Real.log y)| ≤ C := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 + 15 / Real.log 2 + |EulerProduct.meisselMertensConstant|, by positivity, ?_⟩
  intro δ ξ y hδ hξ hξ0 hy2 hy_exp
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ0
  have hξ_le : |ξ| ≤ 1 := abs_le.mpr hξ
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ.2]
  have h1δ_le : 1 - δ ≤ 1 := by linarith [hδ.1]
  have harg_bd : ∀ p ∈ Pretentious.primesInRange 0 y,
      0 < Real.log (p : ℝ) ∧ |ξ| * Real.log (p : ℝ) ≤ 1 := by
    intro p hp
    rcases Pretentious.mem_primesInRange.mp hp with ⟨hp_prime, _, hpy⟩
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hlogp_le : Real.log (p : ℝ) ≤ 1 / |ξ| :=
      (Real.log_le_iff_le_exp (by linarith)).mpr (hpy.trans hy_exp)
    exact ⟨Real.log_pos (by linarith),
      (mul_le_mul_of_nonneg_left hlogp_le hξ_pos.le).trans_eq (mul_one_div_cancel hξ_pos.ne')⟩
  have hsum_eq :
      primeReSum (counterFunc ξ δ) y =
        (1 - δ) * ∑ p ∈ Pretentious.primesInRange 0 y,
          Real.cos (ξ * Real.log (p : ℝ)) / (p : ℝ) := by
    rw [primeReSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hlogp_pos, harg_le⟩ := harg_bd p hp
    have hle := abs_le.mp (show |ξ * Real.log (p : ℝ)| ≤ 1 by rwa [abs_mul, abs_of_pos hlogp_pos])
    have hcos_nn : 0 ≤ Real.cos (ξ * Real.log (p : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    rw [counterFunc_prime ξ δ (Pretentious.mem_primesInRange.mp hp).1, counterPrimeVal_re,
      counterRealPart_def]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcos_nn)), mul_div_assoc]
  have hcos_err :
      |∑ p ∈ Pretentious.primesInRange 0 y,
        (Real.cos (ξ * Real.log (p : ℝ)) - 1) / (p : ℝ)| ≤ 4 := by
    have hmert1 : ∑ p ∈ Pretentious.primesInRange 0 (Real.exp (1 / |ξ|)),
        Real.log (p : ℝ) / (p : ℝ) ≤ 1 / |ξ| + 7 := by
      rw [primesInRange_zero_eq_primesLE (Real.exp_pos _).le]
      have h := EulerProduct.abs_sum_primesLE_log_div_sub_log_le (hy2.trans hy_exp)
      rw [Real.log_exp] at h; linarith [(abs_le.mp h).2]
    have hstep1 :
        ∑ p ∈ Pretentious.primesInRange 0 y, |(Real.cos (ξ * Real.log (p : ℝ)) - 1) / (p : ℝ)| ≤
          (|ξ| / 2) * ∑ p ∈ Pretentious.primesInRange 0 y, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos
      obtain ⟨hlogp_pos, harg_le⟩ := harg_bd p hp
      have hcos_diff :
          |Real.cos (ξ * Real.log (p : ℝ)) - 1| ≤ (|ξ| * Real.log (p : ℝ)) ^ 2 / 2 := by
        have hge := Real.one_sub_sq_div_two_le_cos (x := ξ * Real.log (p : ℝ))
        have hsq : (ξ * Real.log (p : ℝ)) ^ 2 = (|ξ| * Real.log (p : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]; linarith
      have hsq_le : (|ξ| * Real.log (p : ℝ)) ^ 2 ≤ |ξ| * Real.log (p : ℝ) := by
        nlinarith [mul_nonneg hξ_pos.le hlogp_pos.le]
      have hle_half : |Real.cos (ξ * Real.log (p : ℝ)) - 1| ≤ (|ξ| * Real.log (p : ℝ)) / 2 := by
        linarith
      rw [abs_div, abs_of_pos hp_pos]
      exact (div_le_div_of_nonneg_right hle_half hp_pos.le).trans_eq (by ring)
    have hstep2 :
        ∑ p ∈ Pretentious.primesInRange 0 y, Real.log (p : ℝ) / (p : ℝ) ≤
          ∑ p ∈ Pretentious.primesInRange 0 (Real.exp (1 / |ξ|)),
            Real.log (p : ℝ) / (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Pretentious.primesInRange_subset_primesInRange le_rfl hy_exp) fun p hp _ ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hmul := hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hmert1) (by positivity))
    have hsimp : (|ξ| / 2) * (1 / |ξ| + 7) = 1 / 2 + 7 * |ξ| / 2 := by field_simp [hξ_pos.ne']
    linarith
  have hmert2 :
      |(∑ p ∈ Pretentious.primesInRange 0 y, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)| ≤
        15 / Real.log 2 + |EulerProduct.meisselMertensConstant| := by
    rw [primesInRange_zero_eq_primesLE (by linarith), ← EulerProduct.mertensSecondSum_eq y]
    have h := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hy2
    have hdiv : 15 / Real.log y ≤ 15 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) hlog2_pos (Real.log_le_log (by norm_num) hy2)
    rw [show EulerProduct.mertensSecondSum y - Real.log (Real.log y) =
      (EulerProduct.mertensSecondSum y - Real.log (Real.log y) -
        EulerProduct.meisselMertensConstant) + EulerProduct.meisselMertensConstant by ring]
    exact (abs_add_le _ _).trans (add_le_add (h.trans hdiv) le_rfl)
  have hdecomp :
      primeReSum (counterFunc ξ δ) y - (1 - δ) * Real.log (Real.log y) =
        (1 - δ) * ((∑ p ∈ Pretentious.primesInRange 0 y,
            (Real.cos (ξ * Real.log (p : ℝ)) - 1) / (p : ℝ)) +
          ((∑ p ∈ Pretentious.primesInRange 0 y, (1 : ℝ) / (p : ℝ)) -
            Real.log (Real.log y))) := by
    have hadd :
        (∑ p ∈ Pretentious.primesInRange 0 y, (Real.cos (ξ * Real.log (p : ℝ)) - 1) / (p : ℝ)) +
          (∑ p ∈ Pretentious.primesInRange 0 y, (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ Pretentious.primesInRange 0 y, Real.cos (ξ * Real.log (p : ℝ)) / (p : ℝ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq, ← hadd]; ring
  rw [hdecomp, abs_mul, abs_of_pos h1δ_pos]
  exact (mul_le_mul h1δ_le (abs_add_le _ _) (abs_nonneg _) zero_le_one).trans (by linarith)

/-! #### Piecewise Periodic Profile Functions for the Large Range -/

/-- Interval integrals agree when integrands agree on the open interval `(c, d)`. -/
private lemma integral_congr_Ioo {f g : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (h : ∀ x ∈ Set.Ioo c d, f x = g x) :
    ∫ x in c..d, f x = ∫ x in c..d, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ d := by rw [MeasureTheory.ae_iff]; simp [MeasureTheory.measure_singleton]
  filter_upwards [hne] with x hxd hx
  rw [Set.uIoc_of_le hcd] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxd⟩

/-- Scaling a real-valued function by `c` scales its total variation by at most `|c|`. -/
private lemma eVariationOn_const_mul_le (c : ℝ) (g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x ↦ c * g x) s ≤ ENNReal.ofReal |c| * eVariationOn g s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hsum :
      ∑ i ∈ Finset.range n, edist (c * g (u (i + 1))) (c * g (u i)) =
        ENNReal.ofReal |c| * ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg c)]
  rw [hsum]
  gcongr
  exact le_iSup_of_le ⟨n, u, hu, hus⟩ le_rfl

/-- Unified variation and mean-value evaluation for a profile function symmetric about `π`
(`f (2π - u) = f u`) matching `c * cos u * 1_S(u)` on `[0, π]` for an order-connected set `S`
between `(l, r)` and `[l, r]`. -/
private lemma symm_cos_indicator_props {f : ℝ → ℝ} {c l r : ℝ} {S : Set ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Real.pi)
    (hS : S.OrdConnected) (hIoo : Set.Ioo l r ⊆ S) (hIcc : S ⊆ Set.Icc l r)
    (hsymm : ∀ u, f (2 * Real.pi - u) = f u)
    (heq : Set.EqOn f (fun u ↦ c * (Real.cos u * Set.indicator S (fun _ ↦ (1 : ℝ)) u))
      (Set.Icc 0 Real.pi)) :
    BoundedVariationOn f (Set.Icc 0 (2 * Real.pi)) ∧
    (eVariationOn f (Set.Icc 0 (2 * Real.pi))).toReal ≤ 2 * |c| * (Real.pi + 2) ∧
    (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), f u =
      (c / Real.pi) * (Real.sin r - Real.sin l) := by
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, ∀ y ∈ Set.Icc (0 : ℝ) Real.pi,
      |Real.cos x - Real.cos y| ≤ |x - y| :=
    fun x _ y _ ↦ by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y
  have hbv0 := Pretentious.boundedVariationOn_mul_indicator_of_ordConnected
    (f := Real.cos) (a := 0) (b := Real.pi) (S := S) hlip (fun x _ ↦ Real.abs_cos_le_one x) hS
  have hvar0 := Pretentious.eVariationOn_mul_indicator_of_ordConnected_le
    (f := Real.cos) (a := 0) (b := Real.pi) (S := S) Real.pi_pos.le hlip
    (fun x _ ↦ Real.abs_cos_le_one x) hS
  rw [sub_zero] at hvar0
  have hleft : eVariationOn f (Set.Icc 0 Real.pi) ≤ ENNReal.ofReal (|c| * (Real.pi + 2)) := by
    rw [eVariationOn.congr heq]
    have hvar_enn : eVariationOn (fun u ↦ Real.cos u * Set.indicator S (fun _ ↦ (1 : ℝ)) u)
        (Set.Icc 0 Real.pi) ≤ ENNReal.ofReal (Real.pi + 2) :=
      (ENNReal.ofReal_toReal hbv0).symm ▸ ENNReal.ofReal_le_ofReal hvar0
    refine (eVariationOn_const_mul_le c _ _).trans ?_
    rw [ENNReal.ofReal_mul (abs_nonneg c)]; gcongr
  have hright : eVariationOn f (Set.Icc Real.pi (2 * Real.pi)) ≤
      eVariationOn f (Set.Icc 0 Real.pi) := by
    let φ : ℝ → ℝ := fun u ↦ 2 * Real.pi - u
    simpa only [show f ∘ φ = f from funext hsymm] using
      eVariationOn.comp_le_of_antitoneOn (s := Set.Icc 0 Real.pi)
        (t := Set.Icc Real.pi (2 * Real.pi)) f φ
        (fun _ _ _ _ h ↦ by dsimp only [φ]; linarith)
        (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  have hsplit := eVariationOn.Icc_add_Icc f (s := Set.univ) (a := 0) (b := Real.pi)
    (c := 2 * Real.pi) Real.pi_pos.le (by linarith [Real.pi_pos]) (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  have htot : eVariationOn f (Set.Icc 0 (2 * Real.pi)) ≤
      ENNReal.ofReal (2 * |c| * (Real.pi + 2)) := by
    rw [← hsplit]
    refine (add_le_add hleft (hright.trans hleft)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf; exact le_rfl
  have hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi)) :=
    ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne htot
  have hvar_real : (eVariationOn f (Set.Icc 0 (2 * Real.pi))).toReal ≤
      2 * |c| * (Real.pi + 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne htot
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hint_sub : ∀ (p q : ℝ), 0 ≤ p → p ≤ q → q ≤ 2 * Real.pi →
      IntervalIntegrable f MeasureTheory.volume p q := fun p q hp hpq hq ↦
    hbv.intervalIntegrable (by rw [Set.uIcc_of_le hpq]; exact Set.Icc_subset_Icc hp hq)
  have hint_symm : ∫ u in Real.pi..(2 * Real.pi), f u = ∫ u in (0 : ℝ)..Real.pi, f u := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ f (2 * Real.pi - u))
      fun u _ ↦ (hsymm u).symm, intervalIntegral.integral_comp_sub_left]
    ring_nf
  have hint_0l : ∫ u in (0 : ℝ)..l, f u = 0 := by
    rw [integral_congr_Ioo hl (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_]
    · simp
    · rw [heq ⟨hu.1.le, hu.2.le.trans (hlr.trans hr)⟩]; dsimp only
      rw [Set.indicator_of_notMem (fun h ↦ absurd (hIcc h).1 (not_le.mpr hu.2)),
        mul_zero, mul_zero]
  have hint_lr : ∫ u in l..r, f u = c * (Real.sin r - Real.sin l) := by
    rw [integral_congr_Ioo hlr (g := fun u ↦ c * Real.cos u) fun u hu ↦ ?_]
    · rw [intervalIntegral.integral_const_mul, integral_cos]
    · rw [heq ⟨hl.trans hu.1.le, hu.2.le.trans hr⟩]; dsimp only
      rw [Set.indicator_of_mem (hIoo hu), mul_one]
  have hint_rpi : ∫ u in r..Real.pi, f u = 0 := by
    rw [integral_congr_Ioo hr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_]
    · simp
    · rw [heq ⟨hl.trans (hlr.trans hu.1.le), hu.2.le⟩]; dsimp only
      rw [Set.indicator_of_notMem (fun h ↦ absurd (hIcc h).2 (not_le.mpr hu.1)),
        mul_zero, mul_zero]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub 0 l le_rfl hl (by linarith)) (hint_sub l r hl hlr (by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub 0 r le_rfl (hl.trans hlr) (by linarith))
    (hint_sub r Real.pi (hl.trans hlr) hr (by linarith [Real.pi_pos]))
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub 0 Real.pi le_rfl Real.pi_pos.le (by linarith [Real.pi_pos]))
    (hint_sub Real.pi (2 * Real.pi) Real.pi_pos.le (by linarith [Real.pi_pos]) le_rfl)
  refine ⟨hbv, hvar_real, ?_⟩
  rw [show ∫ u in (0 : ℝ)..(2 * Real.pi), f u = 2 * (c * (Real.sin r - Real.sin l)) by linarith]
  field_simp [Real.pi_pos.ne']

/-- Cutoff angle $\arccos(-1 / (1 + \delta)) \in (\pi / 2, \pi)$ and its trigonometric values for
$\delta \in (0, 1/2)$. -/
private lemma arccos_cutoff_props {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let a := Real.arccos (-1 / (1 + δ))
    Real.pi / 2 < a ∧ a < Real.pi ∧
      Real.cos a = -1 / (1 + δ) ∧ Real.sin a = Real.sqrt (1 - 1 / (δ + 1) ^ 2) := by
  intro a
  have h1δ_pos : 0 < 1 + δ := by linarith [hδ.1]
  have hneg_gt : -1 < -1 / (1 + δ) := by
    rw [neg_div, neg_lt_neg_iff]; exact (div_lt_one h1δ_pos).mpr (by linarith [hδ.1])
  have hneg_lt : -1 / (1 + δ) < 0 := by rw [neg_div, neg_lt_zero]; positivity
  have hcos_a : Real.cos a = -1 / (1 + δ) := Real.cos_arccos hneg_gt.le (by linarith)
  have hsin_a : Real.sin a = Real.sqrt (1 - 1 / (δ + 1) ^ 2) := by
    dsimp only [a]; rw [Real.sin_arccos, div_pow, neg_sq, one_pow, add_comm 1 δ]
  have ha_mem : a ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hpi2_lt : Real.pi / 2 < a :=
    (Real.strictAntiOn_cos.lt_iff_gt ha_mem ⟨by positivity, by linarith [Real.pi_pos]⟩).mp
      (by rw [hcos_a, Real.cos_pi_div_two]; exact hneg_lt)
  have ha_lt_pi : a < Real.pi :=
    (Real.strictAntiOn_cos.lt_iff_gt ⟨Real.pi_pos.le, le_rfl⟩ ha_mem).mp
      (by rw [Real.cos_pi, hcos_a]; exact hneg_gt)
  exact ⟨hpi2_lt, ha_lt_pi, hcos_a, hsin_a⟩

/-- First periodic profile function $h_2(u) = (1 - \delta)\cos(u)\mathbf{1}_{\cos u \ge 0}$. -/
private noncomputable def profH2 (δ u : ℝ) : ℝ :=
  if 0 ≤ Real.cos u then (1 - δ) * Real.cos u else 0

/-- Second periodic profile function
$h_3(u) = (1 + \delta)\cos(u)\mathbf{1}_{-1/(1+\delta) < \cos u < 0}$. -/
private noncomputable def profH3 (δ u : ℝ) : ℝ :=
  if Real.cos u < 0 ∧ -1 / (1 + δ) < Real.cos u then (1 + δ) * Real.cos u else 0

/-- Third periodic profile function $h_4(u) = \cos(u)\mathbf{1}_{\cos u \le -1/(1+\delta)}$. -/
private noncomputable def profH4 (δ u : ℝ) : ℝ :=
  if Real.cos u ≤ -1 / (1 + δ) then Real.cos u else 0

/-- Properties of `profH2 δ`: $2\pi$-periodicity, $1$-boundedness, uniform bounded variation, and
exact integral $\frac{1}{2\pi}\int_0^{2\pi} h_2(u)\,du = \frac{1 - \delta}{\pi}$. -/
private lemma profH2_props {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (∀ u, profH2 δ (u + 2 * Real.pi) = profH2 δ u) ∧
    (∀ u, |profH2 δ u| ≤ 1) ∧
    BoundedVariationOn (profH2 δ) (Set.Icc 0 (2 * Real.pi)) ∧
    (eVariationOn (profH2 δ) (Set.Icc 0 (2 * Real.pi))).toReal ≤ 2 * (Real.pi + 2) ∧
    (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), profH2 δ u = (1 - δ) / Real.pi := by
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ.2]
  have h1δ_le : 1 - δ ≤ 1 := by linarith [hδ.1]
  have hmain := symm_cos_indicator_props (f := profH2 δ) (c := 1 - δ) (l := 0)
    (r := Real.pi / 2) (S := Set.Icc 0 (Real.pi / 2))
    le_rfl (by positivity) (by linarith [Real.pi_pos]) Set.ordConnected_Icc
    Set.Ioo_subset_Icc_self Set.Subset.rfl
    (fun u ↦ by simp only [profH2, Real.cos_two_pi_sub])
    (fun u hu ↦ by
      dsimp only [profH2]
      have hiff : 0 ≤ Real.cos u ↔ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
        conv_lhs => rw [← Real.cos_pi_div_two]
        rw [Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩ hu]
        exact ⟨fun h ↦ ⟨hu.1, h⟩, fun h ↦ h.2⟩
      split_ifs with h
      · rw [Set.indicator_of_mem (hiff.mp h), mul_one]
      · rw [Set.indicator_of_notMem (mt hiff.mpr h), mul_zero, mul_zero])
  refine ⟨fun u ↦ by simp only [profH2, Real.cos_add_two_pi], fun u ↦ ?_, hmain.1, ?_, ?_⟩
  · dsimp only [profH2]
    split_ifs with h
    · rw [abs_mul, abs_of_pos h1δ_pos, abs_of_nonneg h]; nlinarith [Real.cos_le_one u]
    · norm_num
  · have h := hmain.2.1; rw [abs_of_pos h1δ_pos] at h; nlinarith [Real.pi_pos]
  · rw [hmain.2.2, Real.sin_pi_div_two, Real.sin_zero]; ring

/-- Properties of `profH3 δ`: $2\pi$-periodicity, $1$-boundedness, uniform bounded variation, and
exact integral
$\frac{1}{2\pi}\int_0^{2\pi} h_3(u)\,du = -\frac{1 + \delta}{\pi}(1 - \sqrt{1 - (\delta+1)^{-2}})$.
-/
private lemma profH3_props {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (∀ u, profH3 δ (u + 2 * Real.pi) = profH3 δ u) ∧
    (∀ u, |profH3 δ u| ≤ 1) ∧
    BoundedVariationOn (profH3 δ) (Set.Icc 0 (2 * Real.pi)) ∧
    (eVariationOn (profH3 δ) (Set.Icc 0 (2 * Real.pi))).toReal ≤ 3 * (Real.pi + 2) ∧
    (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), profH3 δ u =
      -((1 + δ) / Real.pi) * (1 - Real.sqrt (1 - 1 / (δ + 1) ^ 2)) := by
  have h1δ_pos : 0 < 1 + δ := by linarith [hδ.1]
  have h1δ_le : 1 + δ ≤ 3 / 2 := by linarith [hδ.2]
  set a := Real.arccos (-1 / (1 + δ))
  obtain ⟨hpi2_lt, ha_lt_pi, hcos_a, hsin_a⟩ := arccos_cutoff_props hδ
  have hmain := symm_cos_indicator_props (f := profH3 δ) (c := 1 + δ) (l := Real.pi / 2)
    (r := a) (S := Set.Ioo (Real.pi / 2) a)
    (by positivity) hpi2_lt.le ha_lt_pi.le Set.ordConnected_Ioo
    Set.Subset.rfl Set.Ioo_subset_Icc_self
    (fun u ↦ by simp only [profH3, Real.cos_two_pi_sub])
    (fun u hu ↦ by
      dsimp only [profH3]
      have hiff : (Real.cos u < 0 ∧ -1 / (1 + δ) < Real.cos u) ↔ u ∈ Set.Ioo (Real.pi / 2) a := by
        rw [← Real.cos_pi_div_two, ← hcos_a,
          Real.strictAntiOn_cos.lt_iff_gt hu ⟨by positivity, by linarith [Real.pi_pos]⟩,
          Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith [Real.pi_pos], ha_lt_pi.le⟩ hu]
        exact Iff.rfl
      split_ifs with h
      · rw [Set.indicator_of_mem (hiff.mp h), mul_one]
      · rw [Set.indicator_of_notMem (mt hiff.mpr h), mul_zero, mul_zero])
  refine ⟨fun u ↦ by simp only [profH3, Real.cos_add_two_pi], fun u ↦ ?_, hmain.1, ?_, ?_⟩
  · dsimp only [profH3]
    split_ifs with h
    · have h2 := h.2
      rw [neg_div, neg_lt, lt_div_iff₀ h1δ_pos] at h2
      rw [abs_of_neg (mul_neg_of_pos_of_neg h1δ_pos h.1)]; linarith
    · norm_num
  · have h := hmain.2.1; rw [abs_of_pos h1δ_pos] at h; nlinarith [Real.pi_pos]
  · rw [hmain.2.2, hsin_a, Real.sin_pi_div_two]; ring

/-- Properties of `profH4 δ`: $2\pi$-periodicity, $1$-boundedness, uniform bounded variation, and
exact integral $\frac{1}{2\pi}\int_0^{2\pi} h_4(u)\,du = -\frac{\sqrt{1 - (\delta+1)^{-2}}}{\pi}$.
-/
private lemma profH4_props {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (∀ u, profH4 δ (u + 2 * Real.pi) = profH4 δ u) ∧
    (∀ u, |profH4 δ u| ≤ 1) ∧
    BoundedVariationOn (profH4 δ) (Set.Icc 0 (2 * Real.pi)) ∧
    (eVariationOn (profH4 δ) (Set.Icc 0 (2 * Real.pi))).toReal ≤ 2 * (Real.pi + 2) ∧
    (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), profH4 δ u =
      -(Real.sqrt (1 - 1 / (δ + 1) ^ 2) / Real.pi) := by
  set a := Real.arccos (-1 / (1 + δ))
  obtain ⟨hpi2_lt, ha_lt_pi, hcos_a, hsin_a⟩ := arccos_cutoff_props hδ
  have hmain := symm_cos_indicator_props (f := profH4 δ) (c := 1) (l := a)
    (r := Real.pi) (S := Set.Icc a Real.pi)
    (by linarith [Real.pi_pos]) ha_lt_pi.le le_rfl Set.ordConnected_Icc
    Set.Ioo_subset_Icc_self Set.Subset.rfl
    (fun u ↦ by simp only [profH4, Real.cos_two_pi_sub])
    (fun u hu ↦ by
      dsimp only [profH4]
      have hiff : Real.cos u ≤ -1 / (1 + δ) ↔ u ∈ Set.Icc a Real.pi := by
        rw [← hcos_a,
          Real.strictAntiOn_cos.le_iff_ge hu ⟨by linarith [Real.pi_pos], ha_lt_pi.le⟩]
        exact ⟨fun h ↦ ⟨h, hu.2⟩, fun h ↦ h.1⟩
      rw [one_mul]
      split_ifs with h
      · rw [Set.indicator_of_mem (hiff.mp h), mul_one]
      · rw [Set.indicator_of_notMem (mt hiff.mpr h), mul_zero])
  refine ⟨fun u ↦ by simp only [profH4, Real.cos_add_two_pi], fun u ↦ ?_, hmain.1, ?_, ?_⟩
  · dsimp only [profH4]
    split_ifs
    · exact Real.abs_cos_le_one u
    · norm_num
  · simpa only [abs_one, mul_one] using hmain.2.1
  · rw [hmain.2.2, Real.sin_pi, hsin_a]; ring

/-- Pointwise decomposition of `counterRealPart ξ δ p` into the three periodic profile functions
`profH2`, `profH3`, and `profH4` when `0 < 1 + δ`. -/
private lemma counterRealPart_eq_prof_sum (ξ : ℝ) {δ : ℝ} (hδ : 0 < 1 + δ) (p : ℕ) :
    counterRealPart ξ δ p =
      profH2 δ (ξ * Real.log (p : ℝ)) +
      profH3 δ (ξ * Real.log (p : ℝ)) +
      profH4 δ (ξ * Real.log (p : ℝ)) := by
  rw [counterRealPart_def]
  dsimp only [profH2, profH3, profH4]
  set γ := Real.cos (ξ * Real.log (p : ℝ))
  have hneg : -1 / (1 + δ) < 0 := by rw [neg_div, neg_lt_zero]; positivity
  by_cases h1 : 0 ≤ γ
  · have h2 : ¬ (γ < 0 ∧ -1 / (1 + δ) < γ) := fun h ↦ absurd h.1 (not_lt.mpr h1)
    simp [h1, h2, not_le.mpr (lt_of_lt_of_le hneg h1)]
  · push Not at h1
    by_cases h2 : -1 / (1 + δ) < γ
    · simp [not_le.mpr h1, h1, h2, not_le.mpr h2]
    · simp [not_le.mpr h1, h2, le_of_not_gt h2]

/-- Large-range asymptotic for $\mathcal{R}_{f_{\xi, \delta}}(y)$: there is an absolute constant
$C > 0$ such that for all $\delta \in (0, 1/2)$, $\xi \in [-1, 1] \setminus \{0\}$, and
$y > e^{1/|\xi|}$,
$|\mathcal{R}_{f_{\xi, \delta}}(y) - ((1 - \delta)\log(1/|\xi|) -
(|\phi(\delta)|/\pi)\log(|\xi|\log y))| \le C$. -/
theorem exists_primeReSum_counterFunc_large_range :
    ∃ C > 0, ∀ {δ ξ y : ℝ},
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) → ξ ∈ Set.Icc (-1 : ℝ) 1 → ξ ≠ 0 →
      Real.exp (1 / |ξ|) < y →
      |primeReSum (counterFunc ξ δ) y -
        ((1 - δ) * Real.log (1 / |ξ|) -
          (|phiParam δ| / Real.pi) * Real.log (|ξ| * Real.log y))| ≤ C := by
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_primeReSum_counterFunc_small_range
  obtain ⟨C₂, hC₂, hHT⟩ := exists_abs_sum_primesInRange_periodic_bv_div_sub_le_unit
  refine ⟨C₁ + C₂ * (7 * Real.pi + 17), by positivity, ?_⟩
  intro δ ξ y hδ hξ hξ0 hy
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ0
  set w := Real.exp (1 / |ξ|)
  have hw_ge2 : 2 ≤ w := by
    linarith [Real.exp_le_exp.mpr ((one_le_div hξ_pos).mpr (abs_le.mpr hξ)), Real.exp_one_gt_d9]
  have hsmall_w := hsmall hδ hξ hξ0 hw_ge2 le_rfl
  rw [Real.log_exp] at hsmall_w
  obtain ⟨hper2, hbd2, hbv2, hvar2, hmean2⟩ := profH2_props hδ
  obtain ⟨hper3, hbd3, hbv3, hvar3, hmean3⟩ := profH3_props hδ
  obtain ⟨hper4, hbd4, hbv4, hvar4, hmean4⟩ := profH4_props hδ
  have hlog_ratio : Real.log (Real.log y / Real.log w) = Real.log (|ξ| * Real.log y) := by
    rw [Real.log_exp]; congr 1; field_simp [hξ_pos.ne']
  have hHT2 := hHT hξ hξ0 le_rfl hy hper2 hbv2 hbd2
  have hHT3 := hHT hξ hξ0 le_rfl hy hper3 hbv3 hbd3
  have hHT4 := hHT hξ hξ0 le_rfl hy hper4 hbv4 hbd4
  rw [hmean2, hlog_ratio] at hHT2; rw [hmean3, hlog_ratio] at hHT3; rw [hmean4, hlog_ratio] at hHT4
  have hsplit :
      primeReSum (counterFunc ξ δ) y = primeReSum (counterFunc ξ δ) w +
        (∑ p ∈ Pretentious.primesInRange w y, profH2 δ (ξ * Real.log (p : ℝ)) / (p : ℝ)) +
        (∑ p ∈ Pretentious.primesInRange w y, profH3 δ (ξ * Real.log (p : ℝ)) / (p : ℝ)) +
        (∑ p ∈ Pretentious.primesInRange w y, profH4 δ (ξ * Real.log (p : ℝ)) / (p : ℝ)) := by
    rw [primeReSum_def, primeReSum_def,
      ← Pretentious.primesInRange_union_primesInRange (Real.exp_pos _).le hy.le,
      Finset.sum_union (Pretentious.disjoint_primesInRange 0 w y)]
    suffices htail : ∑ p ∈ Pretentious.primesInRange w y, (counterFunc ξ δ p).re / (p : ℝ) =
        (∑ p ∈ Pretentious.primesInRange w y, profH2 δ (ξ * Real.log (p : ℝ)) / (p : ℝ)) +
        (∑ p ∈ Pretentious.primesInRange w y, profH3 δ (ξ * Real.log (p : ℝ)) / (p : ℝ)) +
        (∑ p ∈ Pretentious.primesInRange w y, profH4 δ (ξ * Real.log (p : ℝ)) / (p : ℝ)) by
      linarith
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [counterFunc_prime ξ δ (Pretentious.mem_primesInRange.mp hp).1, counterPrimeVal_re,
      counterRealPart_eq_prof_sum ξ (by linarith [hδ.1]) p]; ring
  have hphi_neg : phiParam δ < 0 := lt_trans (phiParam_mem_Ioo hδ).2 (by linarith [hδ.1])
  have hmean_sum :
      (1 - δ) / Real.pi + (-((1 + δ) / Real.pi) * (1 - Real.sqrt (1 - 1 / (δ + 1) ^ 2))) +
        (-(Real.sqrt (1 - 1 / (δ + 1) ^ 2) / Real.pi)) = -(|phiParam δ| / Real.pi) := by
    rw [abs_of_neg hphi_neg, phiParam_def]; field_simp [Real.pi_pos.ne']; ring
  set e1 := primeReSum (counterFunc ξ δ) w - (1 - δ) * Real.log (1 / |ξ|)
  set e2 := (∑ p ∈ Pretentious.primesInRange w y, profH2 δ (ξ * Real.log (p : ℝ)) / (p : ℝ)) -
    ((1 - δ) / Real.pi) * Real.log (|ξ| * Real.log y)
  set e3 := (∑ p ∈ Pretentious.primesInRange w y, profH3 δ (ξ * Real.log (p : ℝ)) / (p : ℝ)) -
    (-((1 + δ) / Real.pi) * (1 - Real.sqrt (1 - 1 / (δ + 1) ^ 2))) * Real.log (|ξ| * Real.log y)
  set e4 := (∑ p ∈ Pretentious.primesInRange w y, profH4 δ (ξ * Real.log (p : ℝ)) / (p : ℝ)) -
    (-(Real.sqrt (1 - 1 / (δ + 1) ^ 2) / Real.pi)) * Real.log (|ξ| * Real.log y)
  have hrew : primeReSum (counterFunc ξ δ) y -
      ((1 - δ) * Real.log (1 / |ξ|) - (|phiParam δ| / Real.pi) * Real.log (|ξ| * Real.log y)) =
      e1 + e2 + e3 + e4 := by
    have hm := congrArg (· * Real.log (|ξ| * Real.log y)) hmean_sum
    dsimp only [e1, e2, e3, e4]; linarith
  rw [hrew]
  have htri : |e1 + e2 + e3 + e4| ≤ |e1| + |e2| + |e3| + |e4| := by
    linarith [abs_add_le (e1 + e2 + e3) e4, abs_add_le (e1 + e2) e3, abs_add_le e1 e2]
  nlinarith

/-- Combined two-regime asymptotic for $\mathcal{R}_{f_{\xi, \delta}}(y)$ for all $y \ge 2$,
$\delta \in (0, 1/2)$, and $\xi \in [-1, 1] \setminus \{0\}$. -/
theorem exists_primeReSum_counterFunc_estimate :
    ∃ C > 0, ∀ {δ ξ y : ℝ},
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) → ξ ∈ Set.Icc (-1 : ℝ) 1 → ξ ≠ 0 →
      2 ≤ y →
      |primeReSum (counterFunc ξ δ) y -
        (if y ≤ Real.exp (1 / |ξ|) then (1 - δ) * Real.log (Real.log y)
         else (1 - δ) * Real.log (1 / |ξ|) -
           (|phiParam δ| / Real.pi) * Real.log (|ξ| * Real.log y))| ≤ C := by
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_primeReSum_counterFunc_small_range
  obtain ⟨C₂, _, hlarge⟩ := exists_primeReSum_counterFunc_large_range
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro δ ξ y hδ hξ hξ0 hy2
  split_ifs with hle
  · exact (hsmall hδ hξ hξ0 hy2 hle).trans (le_max_left _ _)
  · exact (hlarge hδ hξ hξ0 (lt_of_not_ge hle)).trans (le_max_right _ _)

/-- Monotonicity up to an additive constant in the large range: there is an absolute constant
$C > 0$ such that $\mathcal{R}_{f_{\xi, \delta}}(y) \ge \mathcal{R}_{f_{\xi, \delta}}(x) - C$
whenever $e^{1/|\xi|} < y \le x$. -/
theorem exists_primeReSum_counterFunc_ge_at_top :
    ∃ C > 0, ∀ {δ ξ x y : ℝ},
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) → ξ ∈ Set.Icc (-1 : ℝ) 1 → ξ ≠ 0 →
      Real.exp (1 / |ξ|) < y → y ≤ x →
      primeReSum (counterFunc ξ δ) x - C ≤ primeReSum (counterFunc ξ δ) y := by
  obtain ⟨C, hC, hlarge⟩ := exists_primeReSum_counterFunc_large_range
  refine ⟨2 * C, by linarith, ?_⟩
  intro δ ξ x y hδ hξ hξ0 hy hyx
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ0
  have hy_pos : 0 < y := (Real.exp_pos _).trans hy
  have hlogy_pos : 0 < Real.log y :=
    lt_trans (one_div_pos.mpr hξ_pos) ((Real.lt_log_iff_exp_lt hy_pos).mpr hy)
  have hlog_le : Real.log (|ξ| * Real.log y) ≤ Real.log (|ξ| * Real.log x) :=
    Real.log_le_log (mul_pos hξ_pos hlogy_pos)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hy_pos hyx) hξ_pos.le)
  have hmain_le := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ |phiParam δ| / Real.pi by positivity)
  have hbx := (abs_le.mp (hlarge hδ hξ hξ0 (lt_of_lt_of_le hy hyx))).2
  have hby := (abs_le.mp (hlarge hδ hξ hξ0 hy)).1
  linarith

/-! ### Logarithmic Growth for $\xi = (\log x)^{-\alpha}$ -/

/-- Exact asymptotic $\mathcal{R}_{f_{(\log x)^{-\alpha}, \delta}}(x) =
\beta(\delta, \alpha)\log\log x + O(1)$ with an absolute implicit constant for all
$\delta \in (0, 1/2)$, $\alpha \in (\alpha_0(\delta), 1)$, and $x > e$. -/
theorem exists_primeReSum_counterFunc_rpow_asymptotic :
    ∃ C > 0, ∀ {δ α x : ℝ},
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) → α ∈ Set.Ioo (alpha0Param δ) 1 →
      Real.exp 1 < x →
      |primeReSum (counterFunc ((Real.log x) ^ (-α)) δ) x -
        betaParam δ α * Real.log (Real.log x)| ≤ C := by
  obtain ⟨C, hC, hlarge⟩ := exists_primeReSum_counterFunc_large_range
  refine ⟨C, hC, ?_⟩
  intro δ α x hδ hα hx
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
  have hlogx_gt1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx
  have hlogx_pos : 0 < Real.log x := lt_trans zero_lt_one hlogx_gt1
  have hα_pos : 0 < α := (alpha0Param_mem_Ioo hδ).1.trans hα.1
  set ξ : ℝ := (Real.log x) ^ (-α)
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos hlogx_pos (-α)
  have hξ_mem : ξ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith, Real.rpow_le_one_of_one_le_of_nonpos hlogx_gt1.le (by linarith)⟩
  have habs_ξ : |ξ| = ξ := abs_of_pos hξ_pos
  have hinv_ξ : 1 / |ξ| = (Real.log x) ^ α := by
    rw [habs_ξ, one_div]; dsimp only [ξ]; rw [Real.rpow_neg hlogx_pos.le, inv_inv]
  have hexp_lt_x : Real.exp (1 / |ξ|) < x := by
    rw [hinv_ξ]
    have hrpow_lt : (Real.log x) ^ α < Real.log x := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hlogx_gt1 hα.2
    exact (Real.exp_lt_exp.mpr hrpow_lt).trans_eq (Real.exp_log hx_pos)
  have hmain := hlarge hδ hξ_mem hξ_pos.ne' hexp_lt_x
  have hlog_inv : Real.log (1 / |ξ|) = α * Real.log (Real.log x) := by
    rw [hinv_ξ, Real.log_rpow hlogx_pos]
  have hlog_prod : Real.log (|ξ| * Real.log x) = (1 - α) * Real.log (Real.log x) := by
    have hmul : |ξ| * Real.log x = (Real.log x) ^ (1 - α) := by
      rw [habs_ξ, show ξ * Real.log x = (Real.log x) ^ (-α) * (Real.log x) ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hlogx_pos]; ring_nf
    rw [hmul, Real.log_rpow hlogx_pos]
  have hrew : (1 - δ) * Real.log (1 / |ξ|) -
      (|phiParam δ| / Real.pi) * Real.log (|ξ| * Real.log x) =
      betaParam δ α * Real.log (Real.log x) := by
    rw [hlog_inv, hlog_prod, betaParam_def]; ring
  rwa [hrew] at hmain

/-- For $\delta \in (0, 1/2)$ and $\alpha \in (\alpha_0(\delta), 1)$, the prime real-part sum
$\mathcal{R}_{f_{(\log x)^{-\alpha}, \delta}}(x)$ grows at least as $c \log\log x$ for some
$c > 0$ and all sufficiently large $x > e$. -/
theorem exists_primeReSum_counterFunc_large {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hα : α ∈ Set.Ioo (alpha0Param δ) 1) :
    ∃ c > 0, ∃ x₀ : ℝ, Real.exp 1 < x₀ ∧ ∀ {x : ℝ}, x₀ ≤ x →
      c * Real.log (Real.log x) ≤ primeReSum (counterFunc ((Real.log x) ^ (-α)) δ) x := by
  obtain ⟨C, hC, hasymp⟩ := exists_primeReSum_counterFunc_rpow_asymptotic
  set β : ℝ := betaParam δ α
  have hβ_pos : 0 < β := (betaParam_mem_Ioo hδ hα).1
  set M : ℝ := max 1 (2 * C / β)
  set x₀ : ℝ := Real.exp (Real.exp M)
  have hx₀_gt : Real.exp 1 < x₀ := Real.exp_lt_exp.mpr <| by
    simpa only [Real.exp_zero] using
      Real.exp_lt_exp.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 * C / β)))
  refine ⟨β / 2, by positivity, x₀, hx₀_gt, fun {x} hx ↦ ?_⟩
  have hx_gt : Real.exp 1 < x := lt_of_lt_of_le hx₀_gt hx
  have hlogx_ge : Real.exp M ≤ Real.log x :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans hx_gt)).mpr hx
  have hloglogx_ge : M ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos M).trans_le hlogx_ge)).mpr hlogx_ge
  have h2 := (div_le_iff₀ hβ_pos).mp ((le_max_right 1 (2 * C / β)).trans hloglogx_ge)
  have hlow := (abs_le.mp (hasymp hδ hα hx_gt)).1
  linarith

end Papers.arxiv_2605_29111
