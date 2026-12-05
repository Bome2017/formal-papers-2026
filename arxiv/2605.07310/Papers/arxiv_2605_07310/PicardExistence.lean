module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07310.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# A Priori Estimates and $C^1$ Picard Existence for the Characteristic Integral Equation

This module establishes the a priori estimate for the characteristic derivative operators
$L_a'$ and $\overline{L_a'}$, the signed-power derivative and Hölder/Lipschitz bounds for all
$p > 1$ (including $1 < p < 2$), and $C^1$ convergence of the Picard iteration for
$$w(x, t) = \varepsilon u_x^0(x, t) + \overline{L_a'}(|w|^p)(x, t)$$
on $\mathbb{R} \times [0, T]$.

## Main declarations

- `aprioriConst`, `aprioriConst_pos`: explicit positive constant $C(a)$ independent of
  $T, \varepsilon, R$.
- `duhamelWave1DDeriv_abs_le`, `duhamelWave1DConjDeriv_abs_le`: pointwise a priori bounds for
  $L_a'$ and $\overline{L_a'}$.
- `prop_apriori`: Proposition 5.2, supremum-norm a priori estimate
  $\|\overline{L_a'}(|w|^p)\| \le C \|w\|^p E(T)$.
- `signedPowDeriv`, `hasDerivAt_abs_rpow`, `continuous_signedPowDeriv`: derivative $|z|^{p-2} z$
  of $|z|^p$ and its Lipschitz ($p \ge 2$) and $(p - 1)$-Hölder ($1 < p \le 2$) bounds.
- `picardIter`, `exists_c1_char_solution`: Picard sequence and
  existence of a compactly supported $C^1(\mathbb{R} \times [0, T])$ characteristic solution.

## Source correspondence

- `arXiv:2605.07310`, Section 5: `aprioriConst`,
  `duhamelWave1DDeriv_abs_le`, `duhamelWave1DConjDeriv_abs_le`, `prop_apriori`.
- `arXiv:2605.07310`, Section 5: `picardIter`,
  `exists_c1_char_solution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_07310

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Section 1: A Priori Estimate (Proposition 5.2) -/

/-- Explicit positive constant $C(a)$ in the weighted characteristic a priori estimate,
independent of $T$, $\varepsilon$, and $R$. -/
noncomputable def aprioriConst (a : ℝ) : ℝ :=
  if a < 1 then 2 * max ((2 : ℝ) ^ (a / 2)) 1 / (1 - a)
  else if a = 1 then 2 * Real.sqrt 2
  else 2 * (2 : ℝ) ^ (a / 2) / (a - 1)

lemma aprioriConst_def (a : ℝ) :
    aprioriConst a =
      if a < 1 then 2 * max ((2 : ℝ) ^ (a / 2)) 1 / (1 - a)
      else if a = 1 then 2 * Real.sqrt 2
      else 2 * (2 : ℝ) ^ (a / 2) / (a - 1) := by
  rfl

lemma aprioriConst_pos (a : ℝ) : 0 < aprioriConst a := by
  rw [aprioriConst_def]
  split_ifs with h1 h2
  · exact div_pos (mul_pos two_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) (sub_pos.mpr h1)
  · positivity
  · exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos two_pos _))
      (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)))

private lemma continuous_japaneseWeight (β : ℝ) : Continuous (japaneseWeight β) := by
  rw [show japaneseWeight β = fun x : ℝ ↦ (1 + x ^ 2) ^ (β / 2) from
    funext fun x ↦ japaneseWeight_def β x]
  exact (continuous_const.add (continuous_pow 2)).rpow_const fun x ↦
    Or.inl (by change (1 : ℝ) + x ^ 2 ≠ 0; positivity)

private lemma integral_japaneseWeight_neg_le (a R T : ℝ) (hR : 1 ≤ R) (hT : 0 ≤ T) :
    ∫ y in (-(T + R))..(T + R), japaneseWeight (-a) y ≤
      aprioriConst a * aprioriFactor a R T := by
  have hL : 0 ≤ T + R := by linarith
  have h1L : 1 ≤ 1 + (T + R) := by linarith
  have hB : 1 + (T + R) ≤ T + 2 * R := by linarith
  have hcont := continuous_japaneseWeight (-a)
  have hsplit : ∫ y in (-(T + R))..(T + R), japaneseWeight (-a) y =
      2 * ∫ y in (0 : ℝ)..(T + R), japaneseWeight (-a) y := by
    rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable _ 0)
      (hcont.intervalIntegrable 0 _)]
    have hneg := intervalIntegral.integral_comp_neg (f := japaneseWeight (-a)) (a := (0 : ℝ))
      (b := T + R)
    rw [show ∫ y in (-(T + R))..(0 : ℝ), japaneseWeight (-a) y =
      ∫ y in (0 : ℝ)..(T + R), japaneseWeight (-a) y by
      simpa [japaneseWeight_neg_arg, neg_zero] using hneg.symm]; ring
  have hmono : ∫ y in (0 : ℝ)..(T + R), japaneseWeight (-a) y ≤
      max ((2 : ℝ) ^ (a / 2)) 1 * ∫ u in (1 : ℝ)..(1 + (T + R)), u ^ (-a) := by
    rw [show ∫ u in (1 : ℝ)..(1 + (T + R)), u ^ (-a) = ∫ y in (0 : ℝ)..(T + R), (1 + y) ^ (-a) by
      simpa [add_zero] using (intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ (-a))
        (1 : ℝ) (a := (0 : ℝ)) (b := T + R)).symm, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on hL (hcont.intervalIntegrable _ _) ?_ fun y hy ↦ by
      simpa only [neg_neg, abs_of_nonneg hy.1] using japaneseWeight_le_one_add_abs_pow (-a) y
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hL]
      exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun z hz ↦ Or.inl (by change (1 : ℝ) + z ≠ 0; linarith [hz.1])))
  have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (1 + (T + R)) := by
    rw [uIcc_of_le h1L]; intro hm; linarith [hm.1]
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left hmono zero_le_two).trans ?_
  rw [← mul_assoc, aprioriConst_def, aprioriFactor_def]
  split_ifs with h1 h2
  · rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -a + 1 = 1 - a by ring, Real.one_rpow]
    have h1a : 0 < 1 - a := by linarith
    have hc : (0 : ℝ) ≤ 2 * max ((2 : ℝ) ^ (a / 2)) 1 :=
      mul_nonneg zero_le_two (le_trans zero_le_one (le_max_right _ _))
    have hpow : ((1 + (T + R)) ^ (1 - a) - 1) / (1 - a) ≤ (T + 2 * R) ^ (1 - a) / (1 - a) :=
      div_le_div_of_nonneg_right
        (by linarith [Real.rpow_le_rpow (by linarith) hB h1a.le]) h1a.le
    exact (mul_le_mul_of_nonneg_left hpow hc).trans_eq (by ring)
  · subst h2
    have hinv : ∫ u in (1 : ℝ)..(1 + (T + R)), u ^ (-(1 : ℝ)) = Real.log (1 + (T + R)) := by
      simp_rw [Real.rpow_neg_one]; rw [integral_inv_of_pos zero_lt_one (by linarith), div_one]
    have h1lt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [hinv, (Real.sqrt_eq_rpow 2).symm, max_eq_left h1lt]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hB) (by positivity)
  · have ha : 1 < a := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow,
      max_eq_left (Real.one_le_rpow (by norm_num) (by linarith)), mul_one]
    have hrew : ((1 + (T + R)) ^ (-a + 1) - 1) / (-a + 1) =
        (1 - (1 + (T + R)) ^ (-a + 1)) / (a - 1) := by
      have h1' : a - 1 ≠ 0 := by linarith
      have h2' : -a + 1 ≠ 0 := by linarith
      field_simp [h1', h2']; ring
    rw [hrew]
    have hbd : (1 - (1 + (T + R)) ^ (-a + 1)) / (a - 1) ≤ 1 / (a - 1) :=
      div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + (T + R)) (-a + 1)])
        (by linarith)
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)

private lemma abs_charIntegral_le_aux (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {a R T M : ℝ} {v : ℝ → ℝ → ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hv : ContinuousOn (Function.uncurry v) (univ ×ˢ Icc 0 T))
    (hsupp : ∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → v x t = 0)
    (hbound : ∀ x, ∀ t ∈ Icc 0 T, |v x t| ≤ M) (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |∫ s in (0 : ℝ)..t, v (x + σ * (t - s)) s * japaneseWeight (-a) (x + σ * (t - s))| ≤
      aprioriConst a * M * aprioriFactor a R T := by
  let L := T + R
  let Φ : ℝ → ℝ := (Icc (-L) L).indicator (japaneseWeight (-a))
  have hΦ_int : Integrable Φ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (continuous_japaneseWeight (-a)).integrableOn_Icc
  have hΦ_nn : ∀ y, 0 ≤ Φ y := fun y ↦ indicator_nonneg (fun z _ ↦ japaneseWeight_nonneg (-a) z) y
  have hv_int : IntervalIntegrable
      (fun s ↦ v (x + σ * (t - s)) s * japaneseWeight (-a) (x + σ * (t - s))) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht.1]
      have harg : ContinuousOn (fun s : ℝ ↦ (x + σ * (t - s), s)) (Icc 0 t) :=
        ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).prodMk
          continuous_id).continuousOn
      exact (hv.comp harg fun s hs ↦ ⟨mem_univ _, hs.1, hs.2.trans ht.2⟩).mul
        ((continuous_japaneseWeight (-a)).comp (continuous_const.add
          (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn)
  have hΦ_comp : IntervalIntegrable (fun s ↦ M * Φ (x + σ * (t - s))) volume 0 t := by
    refine IntervalIntegrable.const_mul ?_ M
    rcases hσ with rfl | rfl
    · rw [show (fun s : ℝ ↦ Φ (x + 1 * (t - s))) = fun s ↦ Φ ((x + t) - s) by ext s; ring_nf]
      simpa [sub_self, add_sub_cancel_left] using
        (hΦ_int.intervalIntegrable (a := x + t) (b := x)).comp_sub_left (x + t)
    · rw [show (fun s : ℝ ↦ Φ (x + (-1) * (t - s))) = fun s ↦ Φ ((x - t) + s) by ext s; ring_nf]
      simpa [sub_self, sub_sub_cancel] using
        (hΦ_int.intervalIntegrable (a := x - t) (b := x)).comp_add_left (x - t)
  have hstep1 : |∫ s in (0 : ℝ)..t, v (x + σ * (t - s)) s * japaneseWeight (-a) (x + σ * (t - s))| ≤
      M * ∫ s in (0 : ℝ)..t, Φ (x + σ * (t - s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      (integral_mono_on ht.1 hv_int.abs hΦ_comp fun s hs ↦ ?_)
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [abs_mul, abs_of_nonneg (japaneseWeight_nonneg (-a) _)]
    by_cases hmem : x + σ * (t - s) ∈ Icc (-L) L
    · rw [show Φ (x + σ * (t - s)) = japaneseWeight (-a) (x + σ * (t - s)) from
        indicator_of_mem hmem _]
      exact mul_le_mul_of_nonneg_right (hbound _ s hsT) (japaneseWeight_nonneg (-a) _)
    · have hgt : s + R < |x + σ * (t - s)| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h | h <;> rw [lt_abs] <;> [right; left] <;> linarith [hs.2, ht.2]
      rw [hsupp _ s hsT hgt, abs_zero, zero_mul]; exact mul_nonneg hM (hΦ_nn _)
  have hΦ_le : ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
      ∫ y in a₀..b₀, Φ y ≤ ∫ y in (-L)..L, japaneseWeight (-a) y := fun a₀ b₀ hab ↦ by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
    exact (setIntegral_le_integral hΦ_int (Eventually.of_forall hΦ_nn)).trans_eq
      ((MeasureTheory.integral_indicator measurableSet_Icc).trans integral_Icc_eq_integral_Ioc)
  have hstep2 : ∫ s in (0 : ℝ)..t, Φ (x + σ * (t - s)) ≤ ∫ y in (-L)..L, japaneseWeight (-a) y := by
    rcases hσ with rfl | rfl
    · rw [show (fun s : ℝ ↦ Φ (x + 1 * (t - s))) = fun s ↦ Φ ((x + t) - s) by ext s; ring_nf,
        intervalIntegral.integral_comp_sub_left Φ (x + t)]
      simpa [sub_zero, add_sub_cancel_right] using hΦ_le x (x + t) (by linarith [ht.1])
    · rw [show (fun s : ℝ ↦ Φ (x + (-1) * (t - s))) = fun s ↦ Φ ((x - t) + s) by ext s; ring_nf,
        intervalIntegral.integral_comp_add_left Φ (x - t)]
      simpa [add_zero, sub_add_cancel] using hΦ_le (x - t) x (by linarith [ht.1])
  exact (hstep1.trans (mul_le_mul_of_nonneg_left
    (hstep2.trans (integral_japaneseWeight_neg_le a R T hR hT)) hM)).trans_eq (by ring)

/-- Pointwise comparison $|\overline{L_a'}(v)(x, t)| \le L_a'(|v|)(x, t)$ for $t \ge 0$
(`LRST_arXiv.tex:1646`). -/
lemma abs_duhamelWave1DConjDeriv_le (a : ℝ) (v : ℝ → ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |duhamelWave1DConjDeriv a v x t| ≤ duhamelWave1DDeriv a (fun y s ↦ |v y s|) x t := by
  rw [duhamelWave1DConjDeriv_def, duhamelWave1DDeriv_def]
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht
    (f := fun s ↦ v (x + t - s) s * japaneseWeight (-a) (x + t - s))
  have h2 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht
    (f := fun s ↦ v (x - t + s) s * japaneseWeight (-a) (x - t + s))
  simp only [abs_mul, abs_of_nonneg (japaneseWeight_nonneg (-a) _)] at h1 h2
  have htri := abs_sub
    ((∫ s in (0 : ℝ)..t, v (x + t - s) s * japaneseWeight (-a) (x + t - s)) / 2)
    ((∫ s in (0 : ℝ)..t, v (x - t + s) s * japaneseWeight (-a) (x - t + s)) / 2)
  rw [abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num] at htri
  linarith

/-- Pointwise a priori bound for the characteristic time-derivative operator $L_a'$. -/
theorem duhamelWave1DDeriv_abs_le {a R T M : ℝ} {v : ℝ → ℝ → ℝ}
    (hR : 1 ≤ R) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hv : ContinuousOn (Function.uncurry v) (univ ×ˢ Icc 0 T))
    (hsupp : ∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → v x t = 0)
    (hbound : ∀ x, ∀ t ∈ Icc 0 T, |v x t| ≤ M) :
    ∀ x, ∀ t ∈ Icc 0 T,
      |duhamelWave1DDeriv a v x t| ≤ aprioriConst a * M * aprioriFactor a R T := by
  intro x t ht
  rw [duhamelWave1DDeriv_def]
  have h1 := abs_charIntegral_le_aux 1 (Or.inl rfl) (a := a) hR hT hM hv hsupp hbound x ht
  have h2 := abs_charIntegral_le_aux (-1) (Or.inr rfl) (a := a) hR hT hM hv hsupp hbound x ht
  simp only [show ∀ s : ℝ, x + 1 * (t - s) = x + t - s from fun s ↦ by ring] at h1
  simp only [show ∀ s : ℝ, x + (-1) * (t - s) = x - t + s from fun s ↦ by ring] at h2
  have htri := abs_add_le
    ((∫ s in (0 : ℝ)..t, v (x + t - s) s * japaneseWeight (-a) (x + t - s)) / 2)
    ((∫ s in (0 : ℝ)..t, v (x - t + s) s * japaneseWeight (-a) (x - t + s)) / 2)
  rw [abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num] at htri
  linarith

/-- Pointwise a priori bound for the characteristic space-derivative operator $\overline{L_a'}$. -/
theorem duhamelWave1DConjDeriv_abs_le {a R T M : ℝ} {v : ℝ → ℝ → ℝ}
    (hR : 1 ≤ R) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hv : ContinuousOn (Function.uncurry v) (univ ×ˢ Icc 0 T))
    (hsupp : ∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → v x t = 0)
    (hbound : ∀ x, ∀ t ∈ Icc 0 T, |v x t| ≤ M) :
    ∀ x, ∀ t ∈ Icc 0 T,
      |duhamelWave1DConjDeriv a v x t| ≤ aprioriConst a * M * aprioriFactor a R T := fun x t ht ↦
  (abs_duhamelWave1DConjDeriv_le a v x ht.1).trans <| (le_abs_self _).trans <|
    duhamelWave1DDeriv_abs_le (v := fun y s ↦ |v y s|) hR hT hM
      (continuous_abs.comp_continuousOn hv)
      (fun y s hs hgt ↦ by rw [hsupp y s hs hgt, abs_zero])
      (fun y s hs ↦ by rw [abs_abs]; exact hbound y s hs) x t ht

/-- **Proposition 5.2**: Supremum-norm a priori estimate
$\|\overline{L_a'}(|w|^p)\| \le C(a) \|w\|^p E(T)$ for continuous $w$ supported in
$\{|x| \le t + R\}$. -/
theorem prop_apriori {p a R T : ℝ} {w : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hw : ContinuousOn (Function.uncurry w) (univ ×ˢ Icc 0 T))
    (hsupp : ∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → w x t = 0) :
    sSup { r : ℝ | ∃ x, ∃ t ∈ Icc 0 T,
        r = |duhamelWave1DConjDeriv a (fun y s ↦ |w y s| ^ p) x t| } ≤
      aprioriConst a * (sSup { r : ℝ | ∃ x, ∃ t ∈ Icc 0 T, r = |w x t| }) ^ p *
        aprioriFactor a R T := by
  let S := { r : ℝ | ∃ x, ∃ t ∈ Icc 0 T, r = |w x t| }
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-(T + R)) (T + R) ×ˢ Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    (hw.mono (prod_mono (subset_univ _) Subset.rfl))
  have hB_bdd : BddAbove S := by
    refine ⟨max B 0, ?_⟩
    rintro r ⟨x, t, ht, rfl⟩
    by_cases hx : x ∈ Icc (-(T + R)) (T + R)
    · have h1 : |w x t| ≤ B := by simpa [Real.norm_eq_abs] using hB (x, t) ⟨hx, ht⟩
      exact h1.trans (le_max_left _ _)
    · have hgt : t + R < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h | h <;> rw [lt_abs] <;> [right; left] <;> linarith [ht.2]
      rw [hsupp x t ht hgt, abs_zero]
      exact le_max_right _ _
  have hW_nn : 0 ≤ sSup S := le_trans (abs_nonneg (w 0 0)) (le_csSup hB_bdd ⟨0, 0, h0T, rfl⟩)
  refine csSup_le ⟨_, 0, 0, h0T, rfl⟩ ?_
  rintro r ⟨x, t, ht, rfl⟩
  exact duhamelWave1DConjDeriv_abs_le (v := fun y s ↦ |w y s| ^ p) hR hT
    (Real.rpow_nonneg hW_nn _)
    ((continuous_abs.comp_continuousOn hw).rpow_const fun _ _ ↦ Or.inr (by linarith))
    (fun y s hs hgt ↦ by rw [hsupp y s hs hgt, abs_zero, Real.zero_rpow (by linarith)])
    (fun y s hs ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (le_csSup hB_bdd ⟨y, s, hs, rfl⟩) (by linarith))
    x t ht

/-! ### Section 2: Signed Power Derivative and Hölder/Lipschitz Bounds -/

/-- Signed power derivative $|z|^{p-2} z$ (with value $0$ at $z = 0$), satisfying
$\frac{d}{dz}(|z|^p) = p \cdot \mathrm{signedPowDeriv}(p, z)$ for $p > 1$. -/
noncomputable def signedPowDeriv (p z : ℝ) : ℝ :=
  if z = 0 then 0 else |z| ^ (p - 2) * z

lemma signedPowDeriv_def (p z : ℝ) :
    signedPowDeriv p z = if z = 0 then 0 else |z| ^ (p - 2) * z := by
  rfl

@[simp]
lemma signedPowDeriv_zero (p : ℝ) : signedPowDeriv p 0 = 0 := by
  simp [signedPowDeriv_def]

lemma signedPowDeriv_neg (p z : ℝ) : signedPowDeriv p (-z) = -signedPowDeriv p z := by
  rw [signedPowDeriv_def, signedPowDeriv_def]; by_cases hz : z = 0 <;> simp [hz, abs_neg, mul_neg]

lemma abs_signedPowDeriv {p : ℝ} (hp : 1 < p) (z : ℝ) :
    |signedPowDeriv p z| = |z| ^ (p - 1) := by
  rw [signedPowDeriv_def]
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · simp only [hz, ↓reduceIte, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _)]
    rw [← Real.rpow_add_one (abs_pos.mpr hz).ne']; congr 1; ring

private lemma signedPowDeriv_of_nonneg {p : ℝ} (hp : 1 < p) {z : ℝ} (hz : 0 ≤ z) :
    signedPowDeriv p z = z ^ (p - 1) := by
  rw [signedPowDeriv_def]
  by_cases h0 : z = 0
  · simp [h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hpos : 0 < z := lt_of_le_of_ne hz (Ne.symm h0)
    simp only [h0, ↓reduceIte, abs_of_pos hpos]
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring

/-- For $p > 1$, the signed power derivative $z \mapsto |z|^{p-2} z$ is continuous on
$\mathbb{R}$. -/
lemma continuous_signedPowDeriv {p : ℝ} (hp : 1 < p) : Continuous (signedPowDeriv p) := by
  have hfun : signedPowDeriv p = fun z : ℝ ↦ (max z 0) ^ (p - 1) - (max (-z) 0) ^ (p - 1) := by
    ext z
    rcases le_total 0 z with hz | hz
    · rw [signedPowDeriv_of_nonneg hp hz, max_eq_left hz, max_eq_right (by linarith),
        Real.zero_rpow (by linarith), sub_zero]
    · have h1 := signedPowDeriv_of_nonneg hp (by linarith : 0 ≤ -z)
      rw [signedPowDeriv_neg] at h1
      rw [max_eq_right hz, max_eq_left (by linarith), Real.zero_rpow (by linarith), zero_sub]
      linarith
  rw [hfun]
  exact ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)).sub
    ((continuous_neg.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith))

/-- For $p > 1$, $\frac{d}{dz}(|z|^p) = p \cdot \mathrm{signedPowDeriv}(p, z)$ everywhere on
$\mathbb{R}$. -/
lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * signedPowDeriv p z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 z] fun x : ℝ ↦ (-x) ^ p := by
      filter_upwards [Iio_mem_nhds hz] with x hx; rw [abs_of_neg hx]
    have h1 := signedPowDeriv_of_nonneg hp (by linarith : 0 ≤ -z)
    rw [signedPowDeriv_neg] at h1
    have hd := (Real.hasDerivAt_rpow_const (x := -z) (p := p) (Or.inl (by linarith))).comp z
      (hasDerivAt_neg z)
    rw [show p * (-z) ^ (p - 1) * (-1) = p * signedPowDeriv p z by rw [← h1]; ring] at hd
    exact hd.congr_of_eventuallyEq hev
  · rw [signedPowDeriv_zero, mul_zero, hasDerivAt_iff_tendsto]
    have hlim : Tendsto (fun x : ℝ ↦ |x| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        (continuous_abs.rpow_const (p := p - 1) fun _ ↦ Or.inr (by linarith)).tendsto 0
    refine hlim.congr' (Eventually.of_forall fun x ↦ ?_)
    simp only [sub_zero, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), smul_eq_mul, mul_zero,
      Real.norm_eq_abs]
    by_cases hx : x = 0
    · simp [hx, Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), ← Real.rpow_neg_one |x|,
        ← Real.rpow_add (abs_pos.mpr hx)]; congr 1; ring
  · have hev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 z] fun x : ℝ ↦ x ^ p := by
      filter_upwards [Ioi_mem_nhds hz] with x hx; rw [abs_of_pos hx]
    rw [signedPowDeriv_of_nonneg hp hz.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).congr_of_eventuallyEq hev

/-- Local Lipschitz estimate $||u|^p - |v|^p| \le p M^{p-1} |u - v|$ for $p > 1$ and
$|u|, |v| \le M$. -/
lemma abs_rpow_sub_abs_rpow_le {p M u v : ℝ} (hp : 1 < p) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |(|u| ^ p - |v| ^ p)| ≤ p * M ^ (p - 1) * |u - v| := by
  have hbound : ∀ z ∈ Icc (-M) M, ‖p * signedPowDeriv p z‖ ≤ p * M ^ (p - 1) := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < p), abs_signedPowDeriv hp z]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg z) (abs_le.mpr hz) (by linarith)) (by linarith)
  simpa [Real.norm_eq_abs] using
    (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hasDerivAt_abs_rpow hp z).hasDerivWithinAt) hbound (abs_le.mp hv) (abs_le.mp hu)

private lemma hasDerivAt_signedPowDeriv {p : ℝ} (hp : 2 < p) (z : ℝ) :
    HasDerivAt (signedPowDeriv p) ((p - 1) * |z| ^ (p - 2)) z := by
  have hp1 : 1 < p := by linarith
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hev : signedPowDeriv p =ᶠ[𝓝 z] fun x : ℝ ↦ -((-x) ^ (p - 1)) := by
      filter_upwards [Iio_mem_nhds hz] with x hx
      have h1 := signedPowDeriv_of_nonneg hp1 (by linarith [mem_Iio.mp hx] : 0 ≤ -x)
      rw [signedPowDeriv_neg] at h1; linarith
    have hd := ((Real.hasDerivAt_rpow_const (x := -z) (p := p - 1) (Or.inl (by linarith))).comp z
      (hasDerivAt_neg z)).neg
    rw [show -((p - 1) * (-z) ^ (p - 1 - 1) * (-1)) = (p - 1) * |z| ^ (p - 2) by
      rw [abs_of_neg hz]; ring_nf] at hd
    exact hd.congr_of_eventuallyEq hev
  · rw [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero, hasDerivAt_iff_tendsto]
    have hlim : Tendsto (fun x : ℝ ↦ |x| ^ (p - 2)) (𝓝 0) (𝓝 0) := by
      simpa [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0)] using
        (continuous_abs.rpow_const (p := p - 2) fun _ ↦ Or.inr (by linarith)).tendsto 0
    refine hlim.congr' (Eventually.of_forall fun x ↦ ?_)
    simp only [signedPowDeriv_zero, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs,
      abs_signedPowDeriv hp1 x]
    by_cases hx : x = 0
    · simp [hx, Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p - 2 ≠ 0)]
    · rw [← Real.rpow_neg_one |x|, ← Real.rpow_add (abs_pos.mpr hx)]; congr 1; ring
  · have hev : signedPowDeriv p =ᶠ[𝓝 z] fun x : ℝ ↦ x ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds hz] with x hx; exact signedPowDeriv_of_nonneg hp1 hx.le
    have hd := Real.hasDerivAt_rpow_const (x := z) (p := p - 1) (Or.inl hz.ne')
    rw [show (p - 1) * z ^ (p - 1 - 1) = (p - 1) * |z| ^ (p - 2) by
      rw [abs_of_pos hz]; ring_nf] at hd
    exact hd.congr_of_eventuallyEq hev

/-- Local Lipschitz estimate for $\mathrm{signedPowDeriv}(p, \cdot)$ when $p \ge 2$. -/
lemma signedPowDeriv_sub_abs_le_of_two_le {p M u v : ℝ} (hp : 2 ≤ p)
    (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |signedPowDeriv p u - signedPowDeriv p v| ≤ (p - 1) * M ^ (p - 2) * |u - v| := by
  rcases eq_or_lt_of_le hp with rfl | hpgt
  · have h2 : ∀ z : ℝ, signedPowDeriv 2 z = z := fun z ↦ by
      rw [signedPowDeriv_def]; by_cases hz : z = 0 <;> simp [hz]
    rw [h2 u, h2 v]; norm_num
  · have hbound : ∀ z ∈ Icc (-M) M, ‖(p - 1) * |z| ^ (p - 2)‖ ≤ (p - 1) * M ^ (p - 2) :=
      fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < p - 1),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg z) (abs_le.mpr hz) (by linarith)) (by linarith)
    simpa [Real.norm_eq_abs] using
      (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ ↦ (hasDerivAt_signedPowDeriv hpgt z).hasDerivWithinAt) hbound
        (abs_le.mp hv) (abs_le.mp hu)

/-- Global $(p - 1)$-Hölder estimate for $\mathrm{signedPowDeriv}(p, \cdot)$ when $1 < p \le 2$. -/
lemma signedPowDeriv_sub_abs_le_of_lt_two {p u v : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    |signedPowDeriv p u - signedPowDeriv p v| ≤ 2 * |u - v| ^ (p - 1) := by
  have hα0 : 0 ≤ p - 1 := by linarith
  have hnn : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      |signedPowDeriv p a - signedPowDeriv p b| ≤ 2 * |a - b| ^ (p - 1) := fun a b hb0 hba ↦ by
    rw [signedPowDeriv_of_nonneg hp1 (le_trans hb0 hba), signedPowDeriv_of_nonneg hp1 hb0,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb0 hba hα0)),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    have hsub := Real.rpow_add_le_add_rpow (a := a - b) (b := b) (by linarith) hb0 hα0 (by linarith)
    rw [sub_add_cancel] at hsub
    linarith [Real.rpow_nonneg (by linarith : 0 ≤ a - b) (p - 1)]
  have hle : ∀ a b : ℝ, b ≤ a →
      |signedPowDeriv p a - signedPowDeriv p b| ≤ 2 * |a - b| ^ (p - 1) := fun a b hba ↦ by
    rcases le_total 0 b with hb0 | hb0
    · exact hnn a b hb0 hba
    · rcases le_total 0 a with ha0 | ha0
      · have hb_eq := signedPowDeriv_of_nonneg hp1 (by linarith : 0 ≤ -b)
        rw [signedPowDeriv_neg] at hb_eq
        rw [signedPowDeriv_of_nonneg hp1 ha0,
          show signedPowDeriv p b = -((-b) ^ (p - 1)) by linarith, sub_neg_eq_add,
          abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg (by linarith) _)),
          abs_of_nonneg (by linarith)]
        linarith [Real.rpow_le_rpow ha0 (by linarith : a ≤ a - b) hα0,
          Real.rpow_le_rpow (by linarith : 0 ≤ -b) (by linarith : -b ≤ a - b) hα0]
      · have h := hnn (-b) (-a) (by linarith) (by linarith)
        rw [signedPowDeriv_neg, signedPowDeriv_neg] at h
        simpa [sub_neg_eq_add, show -b - -a = a - b by ring,
          show -signedPowDeriv p b + signedPowDeriv p a =
            signedPowDeriv p a - signedPowDeriv p b by ring] using h
  rcases le_total v u with huv | hvu
  · exact hle u v huv
  · rw [abs_sub_comm, abs_sub_comm u v]; exact hle v u hvu

/-! ### Section 3: Characteristic Integral Calculus and $C^1$ Criterion -/

private lemma hasDerivAt_japaneseWeight_neg (a y : ℝ) :
    HasDerivAt (japaneseWeight (-a)) (-a * y * japaneseWeight (-(a + 2)) y) y := by
  rw [show japaneseWeight (-a) = fun z : ℝ ↦ (1 + z ^ 2) ^ ((-a) / 2) from
    funext fun z ↦ japaneseWeight_def (-a) z, japaneseWeight_def]
  have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)
  have hc := (Real.hasDerivAt_rpow_const (x := 1 + y ^ 2) (p := (-a) / 2)
    (Or.inl (by positivity))).comp y h1
  change HasDerivAt (fun z : ℝ ↦ (1 + z ^ 2) ^ ((-a) / 2)) _ y at hc
  exact hc.congr_deriv (by rw [show (-a) / 2 - 1 = -(a + 2) / 2 by ring]; ring)

private lemma continuousOn_charIntegral (σ : ℝ) {F : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hF : ContinuousOn F (univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, F (p.1 + σ * (p.2 - s), s))
      (univ ×ˢ Icc 0 T) := by
  rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let R₀ := 1 + |σ| * T
  let K : Set (ℝ × ℝ) := Icc (x₀ - R₀) (x₀ + R₀) ×ˢ Icc 0 T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKsub : K ⊆ univ ×ˢ Icc 0 T := prod_mono (subset_univ _) Subset.rfl
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hF.mono hKsub)
  let B' := max B 0 + 1
  have hB'_pos : 0 < B' := by positivity
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hF.mono hKsub)) (ε / (2 * (T + 1))) (by positivity)
  let δ := min 1 (min (δ₁ / (1 + |σ|)) (ε / (2 * B')))
  refine ⟨δ, lt_min zero_lt_one (lt_min (div_pos hδ₁ (by positivity)) (by positivity)), ?_⟩
  rintro ⟨x, t⟩ ⟨_, ht⟩ hdist
  have hx : |x - x₀| < δ := lt_of_le_of_lt (le_max_left _ _) hdist
  have htd : |t - t₀| < δ := lt_of_le_of_lt (le_max_right _ _) hdist
  have hmemK : ∀ {x' t' s : ℝ}, |x' - x₀| ≤ 1 → t' ∈ Icc 0 T → s ∈ Icc 0 T →
      (x' + σ * (t' - s), s) ∈ K := fun {x' t' s} hx' ht' hs ↦ by
    have hts : |t' - s| ≤ T := abs_le.mpr ⟨by linarith [ht'.1, hs.2], by linarith [ht'.2, hs.1]⟩
    have h1 : |(x' + σ * (t' - s)) - x₀| ≤ R₀ := by
      calc |(x' + σ * (t' - s)) - x₀| = |(x' - x₀) + σ * (t' - s)| := by ring_nf
        _ ≤ |x' - x₀| + |σ| * |t' - s| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ R₀ := by dsimp [R₀]; nlinarith [abs_nonneg σ]
    exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩, hs⟩
  have hint : ∀ (x' t' a' b' : ℝ), a' ∈ Icc 0 T → b' ∈ Icc 0 T →
      IntervalIntegrable (fun s ↦ F (x' + σ * (t' - s), s)) volume a' b' := fun x' t' a' b' ha hb ↦
    ContinuousOn.intervalIntegrable <| hF.comp
      ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).prodMk
        continuous_id).continuousOn fun s hs ↦ ⟨mem_univ _, uIcc_subset_Icc ha hb hs⟩
  have hsplit : (∫ s in (0 : ℝ)..t, F (x + σ * (t - s), s)) -
        (∫ s in (0 : ℝ)..t₀, F (x₀ + σ * (t₀ - s), s)) =
      (∫ s in (0 : ℝ)..t₀, (F (x + σ * (t - s), s) - F (x₀ + σ * (t₀ - s), s))) +
        ∫ s in t₀..t, F (x + σ * (t - s), s) := by
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    linarith [integral_add_adjacent_intervals (hint x t 0 t₀ h0T ht₀) (hint x t t₀ t ht₀ ht),
      integral_sub (hint x t 0 t₀ h0T ht₀) (hint x₀ t₀ 0 t₀ h0T ht₀)]
  have hx1 : |x - x₀| ≤ 1 := (hx.trans_le (min_le_left _ _)).le
  have hterm1 : ‖∫ s in (0 : ℝ)..t₀, (F (x + σ * (t - s), s) - F (x₀ + σ * (t₀ - s), s))‖ ≤
      ε / (2 * (T + 1)) * |t₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le ht₀.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht₀.2⟩
    have hqd : dist (x + σ * (t - s), s) (x₀ + σ * (t₀ - s), s) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      have hpos : 0 < 1 + |σ| := by positivity
      calc |(x + σ * (t - s)) - (x₀ + σ * (t₀ - s))| = |(x - x₀) + σ * (t - t₀)| := by ring_nf
        _ ≤ |x - x₀| + |σ| * |t - t₀| := by rw [← abs_mul]; exact abs_add_le _ _
        _ < (1 + |σ|) * δ := by nlinarith [abs_nonneg σ]
        _ ≤ (1 + |σ|) * (δ₁ / (1 + |σ|)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hpos.le
        _ = δ₁ := mul_div_cancel₀ δ₁ hpos.ne'
    exact (huc _ (hmemK hx1 ht hsT) _
      (hmemK (by rw [sub_self, abs_zero]; exact zero_le_one) ht₀ hsT) hqd).le
  have hterm2 : ‖∫ s in t₀..t, F (x + σ * (t - s), s)‖ ≤ B' * |t - t₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      (hB _ (hmemK hx1 ht (uIcc_subset_Icc ht₀ ht (uIoc_subset_uIcc hs)))).trans
        (le_trans (le_max_left _ _) (by linarith))
  have h1lt : ε / (2 * (T + 1)) * |t₀ - 0| < ε / 2 := by
    rw [sub_zero, abs_of_nonneg ht₀.1, div_mul_eq_mul_div,
      div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [ht₀.2]
  have h2lt : B' * |t - t₀| < ε / 2 := by
    calc B' * |t - t₀| < B' * δ := mul_lt_mul_of_pos_left htd hB'_pos
      _ ≤ B' * (ε / (2 * B')) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hB'_pos.le
      _ = ε / 2 := by field_simp [hB'_pos.ne']
  rw [Real.dist_eq, hsplit]
  exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_lt (by linarith)

private lemma continuousOn_duhamelWave1D_ops {a T : ℝ} {v : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn (Function.uncurry v) (univ ×ˢ Icc 0 T)) :
    ContinuousOn (Function.uncurry (duhamelWave1DDeriv a v)) (univ ×ˢ Icc 0 T) ∧
      ContinuousOn (Function.uncurry (duhamelWave1DConjDeriv a v)) (univ ×ˢ Icc 0 T) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ v p.1 p.2 * japaneseWeight (-a) p.1
  have hF : ContinuousOn F (univ ×ˢ Icc 0 T) :=
    hv.mul ((continuous_japaneseWeight (-a)).comp continuous_fst).continuousOn
  have h1 := continuousOn_charIntegral 1 hT hF
  have h2 := continuousOn_charIntegral (-1) hT hF
  have heq1 : (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, F (p.1 + 1 * (p.2 - s), s)) =
      fun p ↦ ∫ s in (0 : ℝ)..p.2, v (p.1 + p.2 - s) s * japaneseWeight (-a) (p.1 + p.2 - s) := by
    ext ⟨x, t⟩; congr 1; ext s; dsimp [F]; ring_nf
  have heq2 : (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, F (p.1 + (-1) * (p.2 - s), s)) =
      fun p ↦ ∫ s in (0 : ℝ)..p.2, v (p.1 - p.2 + s) s * japaneseWeight (-a) (p.1 - p.2 + s) := by
    ext ⟨x, t⟩; congr 1; ext s; dsimp [F]; ring_nf
  rw [heq1] at h1; rw [heq2] at h2
  refine ⟨?_, ?_⟩
  · have he : Function.uncurry (duhamelWave1DDeriv a v) = fun p : ℝ × ℝ ↦
        (∫ s in (0 : ℝ)..p.2, v (p.1 + p.2 - s) s * japaneseWeight (-a) (p.1 + p.2 - s)) / 2 +
        (∫ s in (0 : ℝ)..p.2, v (p.1 - p.2 + s) s * japaneseWeight (-a) (p.1 - p.2 + s)) / 2 :=
      funext fun ⟨x, t⟩ ↦ duhamelWave1DDeriv_def a v x t
    rw [he]; exact (h1.div_const 2).add (h2.div_const 2)
  · have he : Function.uncurry (duhamelWave1DConjDeriv a v) = fun p : ℝ × ℝ ↦
        (∫ s in (0 : ℝ)..p.2, v (p.1 + p.2 - s) s * japaneseWeight (-a) (p.1 + p.2 - s)) / 2 -
        (∫ s in (0 : ℝ)..p.2, v (p.1 - p.2 + s) s * japaneseWeight (-a) (p.1 - p.2 + s)) / 2 :=
      funext fun ⟨x, t⟩ ↦ duhamelWave1DConjDeriv_def a v x t
    rw [he]; exact (h1.div_const 2).sub (h2.div_const 2)

private lemma hasDerivAt_charIntegral_space (σ : ℝ) {F Fy : ℝ × ℝ → ℝ} {T : ℝ}
    (hF : ContinuousOn F (univ ×ˢ Icc 0 T)) (hFy : ContinuousOn Fy (univ ×ˢ Icc 0 T))
    (hdiff : ∀ y, ∀ s ∈ Icc 0 T, HasDerivAt (fun z ↦ F (z, s)) (Fy (y, s)) y)
    (x₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..t, F (x + σ * (t - s), s))
      (∫ s in (0 : ℝ)..t, Fy (x₀ + σ * (t - s), s)) x₀ := by
  let R₀ := 1 + |σ| * T
  let K : Set (ℝ × ℝ) := Icc (x₀ - R₀) (x₀ + R₀) ×ˢ Icc 0 T
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
    (hFy.mono (prod_mono (subset_univ _) Subset.rfl))
  have hslice : ∀ (G : ℝ × ℝ → ℝ), ContinuousOn G (univ ×ˢ Icc 0 T) → ∀ x : ℝ,
      ContinuousOn (fun s ↦ G (x + σ * (t - s), s)) (uIcc 0 t) := fun G hG x ↦ by
    rw [uIcc_of_le ht.1]
    have harg : ContinuousOn (fun s : ℝ ↦ (x + σ * (t - s), s)) (Icc 0 t) :=
      ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).prodMk
        continuous_id).continuousOn
    exact hG.comp harg fun s hs ↦ ⟨mem_univ _, hs.1, hs.2.trans ht.2⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x s ↦ F (x + σ * (t - s), s)) (F' := fun x s ↦ Fy (x + σ * (t - s), s))
    (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦
      ((hslice F hF x).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hslice F hF x₀).intervalIntegrable
    (((hslice Fy hFy x₀).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun s hs x hx ↦ ?_) intervalIntegrable_const
    (Eventually.of_forall fun s hs x _ ↦ ?_)).2
  · rw [uIoc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hx1 : |x - x₀| ≤ 1 := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hx
    have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hsT.2], by linarith [ht.2, hsT.1]⟩
    have h1 : |(x + σ * (t - s)) - x₀| ≤ R₀ := by
      calc |(x + σ * (t - s)) - x₀| = |(x - x₀) + σ * (t - s)| := by ring_nf
        _ ≤ |x - x₀| + |σ| * |t - s| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ R₀ := by dsimp [R₀]; nlinarith [abs_nonneg σ]
    exact hC _ ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩, hsT⟩
  · rw [uIoc_of_le ht.1] at hs
    exact (hdiff (x + σ * (t - s)) s ⟨hs.1.le, hs.2.trans ht.2⟩).comp_add_const x (σ * (t - s))

private lemma hasDerivAt_charIntegral_time (σ : ℝ) {F Fy : ℝ × ℝ → ℝ} {T : ℝ}
    (hF : ContinuousOn F (univ ×ˢ Icc 0 T)) (hFy : ContinuousOn Fy (univ ×ˢ Icc 0 T))
    (hdiff : ∀ y, ∀ s ∈ Icc 0 T, HasDerivAt (fun z ↦ F (z, s)) (Fy (y, s)) y)
    (x : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, F (x + σ * (t - s), s))
      (F (x, t₀) + σ * ∫ s in (0 : ℝ)..t₀, Fy (x + σ * (t₀ - s), s)) t₀ := by
  let δ := min t₀ (T - t₀)
  have hδ : 0 < δ := lt_min ht₀.1 (sub_pos.mpr ht₀.2)
  have hball_sub : Metric.closedBall t₀ (δ / 2) ⊆ Icc 0 T := fun t ht ↦ by
    have hd := abs_le.mp (by simpa [Real.dist_eq] using Metric.mem_closedBall.mp ht : |t - t₀| ≤ _)
    exact ⟨by linarith [min_le_left t₀ (T - t₀)], by linarith [min_le_right t₀ (T - t₀)]⟩
  let K : Set (ℝ × ℝ) := Icc (x - |σ| * T) (x + |σ| * T) ×ˢ Icc 0 T
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
    (hFy.mono (prod_mono (subset_univ _) Subset.rfl))
  let C := max C₀ 0
  have hC : ∀ q ∈ K, ‖Fy q‖ ≤ C := fun q hq ↦ (hC₀ q hq).trans (le_max_left _ _)
  have hmemK : ∀ {t s : ℝ}, t ∈ Icc 0 T → s ∈ Icc 0 T → (x + σ * (t - s), s) ∈ K :=
    fun {t s} ht hs ↦ by
      have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
      have h1 : |(x + σ * (t - s)) - x| ≤ |σ| * T := by
        rw [show x + σ * (t - s) - x = σ * (t - s) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left hts (abs_nonneg σ)
      exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩, hs⟩
  have hchain : ∀ {t s : ℝ}, s ∈ Icc 0 T →
      HasDerivAt (fun u ↦ F (x + σ * (u - s), s)) (σ * Fy (x + σ * (t - s), s)) t :=
    fun {t s} hs ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ x + σ * (u - s)) σ t := by
        simpa using (((hasDerivAt_id t).sub_const s).const_mul σ).const_add x
      have hc := (hdiff (x + σ * (t - s)) s hs).comp t hlin
      change HasDerivAt (fun u ↦ F (x + σ * (u - s), s)) _ t at hc
      exact hc.congr_deriv (mul_comm _ _)
  have hslice : ∀ (G : ℝ × ℝ → ℝ), ContinuousOn G (univ ×ˢ Icc 0 T) → ∀ t : ℝ,
      ContinuousOn (fun s ↦ G (x + σ * (t - s), s)) (Icc 0 T) := fun G hG t ↦
    hG.comp ((continuous_const.add
      (continuous_const.mul (continuous_const.sub continuous_id))).prodMk
        continuous_id).continuousOn fun s hs ↦ ⟨mem_univ _, hs⟩
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t₀, F (x + σ * (t - s), s)
  let B : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, F (x + σ * (t₀ - s), s)
  let R : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, (F (x + σ * (t - s), s) - F (x + σ * (t₀ - s), s))
  have hsub0 : uIcc 0 t₀ ⊆ Icc 0 T := by
    rw [uIcc_of_le ht₀.1.le]; exact Icc_subset_Icc_right ht₀.2.le
  have hA : HasDerivAt A (σ * ∫ s in (0 : ℝ)..t₀, Fy (x + σ * (t₀ - s), s)) t₀ := by
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun t s ↦ F (x + σ * (t - s), s)) (F' := fun t s ↦ σ * Fy (x + σ * (t - s), s))
      (bound := fun _ ↦ |σ| * C) (Metric.closedBall_mem_nhds t₀ (half_pos hδ))
      (Eventually.of_forall fun t ↦
        (((hslice F hF t).mono hsub0).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
      ((hslice F hF t₀).mono hsub0).intervalIntegrable
      ((((continuousOn_const.mul (hslice Fy hFy t₀)).mono hsub0).mono
        uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun s hs t ht ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (hC _ (hmemK (hball_sub ht) (hsub0 (uIoc_subset_uIcc hs)))) (abs_nonneg σ))
      intervalIntegrable_const
      (Eventually.of_forall fun s hs _ _ ↦ hchain (hsub0 (uIoc_subset_uIcc hs)))).2
    rwa [intervalIntegral.integral_const_mul] at hd
  have hB : HasDerivAt B (F (x, t₀)) t₀ := by
    have hcontB := hslice F hF t₀
    have hm : StronglyMeasurableAtFilter (fun s ↦ F (x + σ * (t₀ - s), s)) (𝓝 t₀) volume := by
      have h := hcontB.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t₀
      rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht₀.1 ht₀.2)] at h
    simpa [sub_self, mul_zero, add_zero] using intervalIntegral.integral_hasDerivAt_right
      IntervalIntegrable.refl hm (hcontB.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2))
  have hR : HasDerivAt R 0 t₀ := by
    rw [hasDerivAt_iff_tendsto]
    refine squeeze_zero_norm' (a := fun t ↦ |σ| * C * |t - t₀|) ?_
      (by simpa using ((by fun_prop : Continuous fun t : ℝ ↦ |σ| * C * |t - t₀|).tendsto t₀))
    filter_upwards [Metric.closedBall_mem_nhds t₀ (half_pos hδ)] with t ht
    have hR0 : R t₀ = 0 := by simp [R]
    simp only [hR0, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
    have hRle : |R t| ≤ |σ| * C * |t - t₀| * |t - t₀| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := uIcc_subset_Icc (Ioo_subset_Icc_self ht₀) (hball_sub ht)
        (uIoc_subset_uIcc hs)
      simpa [Real.norm_eq_abs] using
        (convex_closedBall t₀ (δ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ ↦ (hchain hsT).hasDerivWithinAt)
          (fun u hu ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hC _ (hmemK (hball_sub hu) hsT)) (abs_nonneg σ))
          (Metric.mem_closedBall_self (half_pos hδ).le) ht
    by_cases hteq : t = t₀
    · simp [hteq, hR0]
    · have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hteq)
      exact (mul_le_mul_of_nonneg_left hRle (inv_nonneg.mpr hpos.le)).trans_eq
        (by field_simp [hpos.ne'])
  have hev : (fun t ↦ ∫ s in (0 : ℝ)..t, F (x + σ * (t - s), s)) =ᶠ[𝓝 t₀]
      fun t ↦ A t + B t + R t := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
    have hsub1 := uIcc_subset_Icc (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self ht)
    have h1 := integral_add_adjacent_intervals
      (((hslice F hF t).mono hsub0).intervalIntegrable (μ := volume))
      (((hslice F hF t).mono hsub1).intervalIntegrable (μ := volume))
    have h2 := integral_sub (((hslice F hF t).mono hsub1).intervalIntegrable (μ := volume))
      (((hslice F hF t₀).mono hsub1).intervalIntegrable (μ := volume))
    dsimp [A, B, R]; linarith
  exact (((hA.fun_add hB).fun_add hR).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma hasDerivAt_duhamelConj_pow {p a T : ℝ} {w wx : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hw : ContinuousOn (Function.uncurry w) (univ ×ˢ Icc 0 T))
    (hwx : ContinuousOn (Function.uncurry wx) (univ ×ˢ Icc 0 T))
    (hdiff : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun y ↦ w y t) (wx x t) x) :
    (∀ x, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun y ↦ duhamelWave1DConjDeriv a (fun z s ↦ |w z s| ^ p) y t)
        (p * duhamelWave1DConjDeriv a (fun y s ↦ signedPowDeriv p (w y s) * wx y s) x t -
          a * duhamelWave1DConjDeriv (a + 2) (fun y s ↦ |w y s| ^ p * y) x t) x) ∧
    (∀ x, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ duhamelWave1DConjDeriv a (fun z r ↦ |w z r| ^ p) x s)
        (p * duhamelWave1DDeriv a (fun y s ↦ signedPowDeriv p (w y s) * wx y s) x t -
          a * duhamelWave1DDeriv (a + 2) (fun y s ↦ |w y s| ^ p * y) x t) t) := by
  let F : ℝ × ℝ → ℝ := fun q ↦ |w q.1 q.2| ^ p * japaneseWeight (-a) q.1
  let Fy : ℝ × ℝ → ℝ := fun q ↦
    p * (signedPowDeriv p (w q.1 q.2) * wx q.1 q.2 * japaneseWeight (-a) q.1) -
      a * ((|w q.1 q.2| ^ p * q.1) * japaneseWeight (-(a + 2)) q.1)
  have hF : ContinuousOn F (univ ×ˢ Icc 0 T) :=
    ((continuous_abs.comp_continuousOn hw).rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      ((continuous_japaneseWeight (-a)).comp continuous_fst).continuousOn
  have hFy1 : ContinuousOn (fun q : ℝ × ℝ ↦
      signedPowDeriv p (w q.1 q.2) * wx q.1 q.2 * japaneseWeight (-a) q.1) (univ ×ˢ Icc 0 T) :=
    (((continuous_signedPowDeriv hp).comp_continuousOn hw).mul hwx).mul
      ((continuous_japaneseWeight (-a)).comp continuous_fst).continuousOn
  have hFy2 : ContinuousOn (fun q : ℝ × ℝ ↦
      (|w q.1 q.2| ^ p * q.1) * japaneseWeight (-(a + 2)) q.1) (univ ×ˢ Icc 0 T) :=
    (((continuous_abs.comp_continuousOn hw).rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      continuous_fst.continuousOn).mul
      ((continuous_japaneseWeight (-(a + 2))).comp continuous_fst).continuousOn
  have hFy : ContinuousOn Fy (univ ×ˢ Icc 0 T) :=
    (continuousOn_const.mul hFy1).sub (continuousOn_const.mul hFy2)
  have hFd : ∀ y, ∀ s ∈ Icc 0 T, HasDerivAt (fun z ↦ F (z, s)) (Fy (y, s)) y := fun y s hs ↦ by
    have hc := ((hasDerivAt_abs_rpow hp (w y s)).comp y (hdiff y s hs)).mul
      (hasDerivAt_japaneseWeight_neg a y)
    change HasDerivAt (fun z ↦ F (z, s)) _ y at hc
    exact hc.congr_deriv (by dsimp [Fy]; ring)
  have hsplit : ∀ (σ x t : ℝ), t ∈ Icc 0 T →
      ∫ s in (0 : ℝ)..t, Fy (x + σ * (t - s), s) =
        p * (∫ s in (0 : ℝ)..t, signedPowDeriv p (w (x + σ * (t - s)) s) *
              wx (x + σ * (t - s)) s * japaneseWeight (-a) (x + σ * (t - s))) -
        a * (∫ s in (0 : ℝ)..t, (|w (x + σ * (t - s)) s| ^ p * (x + σ * (t - s))) *
              japaneseWeight (-(a + 2)) (x + σ * (t - s))) := fun σ x t ht ↦ by
    have hmap : MapsTo (fun s : ℝ ↦ (x + σ * (t - s), s)) (uIcc 0 t) (univ ×ˢ Icc 0 T) := by
      rw [uIcc_of_le ht.1]; exact fun s hs ↦ ⟨mem_univ _, hs.1, hs.2.trans ht.2⟩
    have harg : ContinuousOn (fun s : ℝ ↦ (x + σ * (t - s), s)) (uIcc 0 t) :=
      ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).prodMk
        continuous_id).continuousOn
    have hi1 : IntervalIntegrable (fun s ↦ p * (signedPowDeriv p (w (x + σ * (t - s)) s) *
        wx (x + σ * (t - s)) s * japaneseWeight (-a) (x + σ * (t - s)))) volume 0 t :=
      (hFy1.comp harg hmap).intervalIntegrable.const_mul p
    have hi2 : IntervalIntegrable (fun s ↦ a * ((|w (x + σ * (t - s)) s| ^ p *
        (x + σ * (t - s))) * japaneseWeight (-(a + 2)) (x + σ * (t - s)))) volume 0 t :=
      (hFy2.comp harg hmap).intervalIntegrable.const_mul a
    dsimp [Fy]
    rw [integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have heq : ∀ y r, duhamelWave1DConjDeriv a (fun z s ↦ |w z s| ^ p) y r =
      (∫ s in (0 : ℝ)..r, F (y + 1 * (r - s), s)) / 2 -
        (∫ s in (0 : ℝ)..r, F (y + (-1) * (r - s), s)) / 2 := fun y r ↦ by
    rw [duhamelWave1DConjDeriv_def]; dsimp [F]; congr 2 <;> congr 1 <;> ext s <;> ring_nf
  refine ⟨fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
  · have hsub := ((hasDerivAt_charIntegral_space 1 hF hFy hFd x ht).div_const 2).fun_sub
      ((hasDerivAt_charIntegral_space (-1) hF hFy hFd x ht).div_const 2)
    rw [show (fun y ↦ duhamelWave1DConjDeriv a (fun z s ↦ |w z s| ^ p) y t) = _ from
      funext fun y ↦ heq y t]
    refine hsub.congr_deriv ?_
    rw [hsplit 1 x t ht, hsplit (-1) x t ht, duhamelWave1DConjDeriv_def, duhamelWave1DConjDeriv_def]
    simp only [show ∀ s : ℝ, x + 1 * (t - s) = x + t - s from fun s ↦ by ring,
      show ∀ s : ℝ, x + (-1) * (t - s) = x - t + s from fun s ↦ by ring]; ring
  · have hsub := ((hasDerivAt_charIntegral_time 1 hF hFy hFd x ht).div_const 2).fun_sub
      ((hasDerivAt_charIntegral_time (-1) hF hFy hFd x ht).div_const 2)
    rw [show (fun r ↦ duhamelWave1DConjDeriv a (fun z s ↦ |w z s| ^ p) x r) = _ from
      funext fun r ↦ heq x r]
    refine hsub.congr_deriv ?_
    have ht' := Ioo_subset_Icc_self ht
    rw [hsplit 1 x t ht', hsplit (-1) x t ht', duhamelWave1DDeriv_def, duhamelWave1DDeriv_def]
    simp only [show ∀ s : ℝ, x + 1 * (t - s) = x + t - s from fun s ↦ by ring,
      show ∀ s : ℝ, x + (-1) * (t - s) = x - t + s from fun s ↦ by ring]; ring

private lemma contDiffOn_one_of_partials {T : ℝ} (hT : 0 < T) {w wx wt : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (univ ×ˢ Icc 0 T))
    (hwx : ContinuousOn (Function.uncurry wx) (univ ×ˢ Icc 0 T))
    (hwt : ContinuousOn (Function.uncurry wt) (univ ×ˢ Icc 0 T))
    (hx : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun y ↦ w y t) (wx x t) x)
    (ht : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ w x s) (wt x t) t) :
    ContDiffOn ℝ 1 (Function.uncurry w) (univ ×ˢ Icc 0 T) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
    wx p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + wt p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have ht_icc : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ w x s) (wt x t) (Icc 0 T) t :=
    fun x t hm ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      (hw.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨mem_univ _, hs⟩)
      (hwt.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨mem_univ _, hs⟩)
      (ht x) hm
  have huIcc_abs : ∀ {a b z : ℝ}, z ∈ uIcc a b → |z - a| ≤ |b - a| := fun {a b z} hz ↦ by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hz
      rw [abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith)]; linarith [hz.2]
    · rw [uIcc_of_ge h] at hz
      rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith)]; linarith [hz.1]
  have hfd : ∀ p ∈ S, HasFDerivWithinAt (Function.uncurry w) (L p) S p := by
    rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hwx_c⟩ := Metric.continuousWithinAt_iff.mp (hwx (x₀, t₀) ⟨mem_univ _, ht₀⟩)
      (c / 2) (half_pos hc)
    obtain ⟨δ₂, hδ₂, hwt_c⟩ := Metric.continuousWithinAt_iff.mp (hwt (x₀, t₀) ⟨mem_univ _, ht₀⟩)
      (c / 2) (half_pos hc)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨x, t⟩ hdist ⟨_, ht_m⟩ ↦ ?_⟩
    have hx_d : |x - x₀| < min δ₁ δ₂ := lt_of_le_of_lt (le_max_left _ _) hdist
    have ht_d : |t - t₀| < min δ₁ δ₂ := lt_of_le_of_lt (le_max_right _ _) hdist
    have h1 : |(w x t - wx x₀ t₀ * x) - (w x₀ t - wx x₀ t₀ * x₀)| ≤ (c / 2) * |x - x₀| := by
      simpa [Real.norm_eq_abs] using
        (convex_uIcc x₀ x).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun y _ ↦ ((hx y t ht_m).sub ((hasDerivAt_id y).const_mul _)).hasDerivWithinAt)
          (fun y hy ↦ by
            rw [mul_one, ← dist_eq_norm]
            exact (@hwx_c (y, t) ⟨mem_univ _, ht_m⟩ (by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
              exact max_lt (((huIcc_abs hy).trans_lt hx_d).trans_le (min_le_left _ _))
                (ht_d.trans_le (min_le_left _ _)))).le)
          left_mem_uIcc right_mem_uIcc
    have h2 : |(w x₀ t - wt x₀ t₀ * t) - (w x₀ t₀ - wt x₀ t₀ * t₀)| ≤ (c / 2) * |t - t₀| := by
      have hsub : uIcc t₀ t ⊆ Icc 0 T := uIcc_subset_Icc ht₀ ht_m
      simpa [Real.norm_eq_abs] using
        (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ ((ht_icc x₀ s (hsub hs)).mono hsub).sub
            ((hasDerivAt_id s).const_mul _).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [mul_one, ← dist_eq_norm]
            exact (@hwt_c (x₀, s) ⟨mem_univ _, hsub hs⟩ (by
              rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
              exact ((huIcc_abs hs).trans_lt ht_d).trans_le (min_le_right _ _))).le)
          left_mem_uIcc right_mem_uIcc
    have hsplit : w x t - w x₀ t₀ - L (x₀, t₀) ((x, t) - (x₀, t₀)) =
        ((w x t - wx x₀ t₀ * x) - (w x₀ t - wx x₀ t₀ * x₀)) +
        ((w x₀ t - wt x₀ t₀ * t) - (w x₀ t₀ - wt x₀ t₀ * t₀)) := by
      simp only [L, Prod.mk_sub_mk, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
    change ‖w x t - w x₀ t₀ - L (x₀, t₀) ((x, t) - (x₀, t₀))‖ ≤ c * ‖(x, t) - (x₀, t₀)‖
    rw [Real.norm_eq_abs, hsplit, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hle := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hmax1 : |x - x₀| ≤ max |x - x₀| |t - t₀| := le_max_left _ _
    have hmax2 : |t - t₀| ≤ max |x - x₀| |t - t₀| := le_max_right _ _
    nlinarith [half_pos hc]
  exact (contDiffOn_succ_iff_fderivWithin (n := 0) hU).mpr
    ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (((hwx.smul continuousOn_const).add
        (hwt.smul continuousOn_const)).congr fun p hp ↦ (hfd p hp).fderivWithin (hU p hp))⟩

/-! ### Section 4: Picard Iteration and $C^1$ Convergence -/

/-- Picard iteration sequence for the $u_x$-closed characteristic integral
equation $w = \varepsilon u_x^0 + \overline{L_a'}(|w|^p)$. -/
noncomputable def picardIter (p a ε : ℝ) (f g : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x t ↦ ε * freeWave1D_x f g x t
  | j + 1 => fun x t ↦
      ε * freeWave1D_x f g x t +
        duhamelWave1DConjDeriv a (fun y s ↦ |picardIter p a ε f g j y s| ^ p) x t

@[simp]
lemma picardIter_zero (p a ε : ℝ) (f g : ℝ → ℝ) (x t : ℝ) :
    picardIter p a ε f g 0 x t = ε * freeWave1D_x f g x t := by
  rfl

lemma picardIter_succ (p a ε : ℝ) (f g : ℝ → ℝ) (j : ℕ) (x t : ℝ) :
    picardIter p a ε f g (j + 1) x t =
      ε * freeWave1D_x f g x t +
        duhamelWave1DConjDeriv a (fun y s ↦ |picardIter p a ε f g j y s| ^ p) x t := by
  rfl

private noncomputable def picardIterX (p a ε : ℝ) (f g : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x t ↦ ε * freeWave1D_xx f g x t
  | j + 1 => fun x t ↦
      ε * freeWave1D_xx f g x t +
        p * duhamelWave1DConjDeriv a
          (fun y s ↦ signedPowDeriv p (picardIter p a ε f g j y s) *
            picardIterX p a ε f g j y s) x t -
        a * duhamelWave1DConjDeriv (a + 2)
          (fun y s ↦ |picardIter p a ε f g j y s| ^ p * y) x t

private lemma freeWave1D_x_props {f g : ℝ → ℝ} {R : ℝ} (hdata : HasCompactInitialData f g R) :
    Continuous (Function.uncurry (freeWave1D_x f g)) ∧
    Continuous (Function.uncurry (freeWave1D_xx f g)) ∧
    Continuous (Function.uncurry (freeWave1D_tx f g)) ∧
    (∀ x t, HasDerivAt (fun y ↦ freeWave1D_x f g y t) (freeWave1D_xx f g x t) x) ∧
    (∀ x t, HasDerivAt (fun s ↦ freeWave1D_x f g x s) (freeWave1D_tx f g x t) t) ∧
    (∀ x t, 0 ≤ t → t + R < |x| → freeWave1D_x f g x t = 0 ∧ freeWave1D_xx f g x t = 0) ∧
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ (∀ x t, |freeWave1D_x f g x t| ≤ M₀) ∧
      (∀ x t, |freeWave1D_xx f g x t| ≤ M₀) := by
  have hdf_c1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hdata.contDiff_f |>.2.2
  have hdf_d := hdf_c1.differentiable one_ne_zero
  have hg_d := hdata.contDiff_g.differentiable one_ne_zero
  have hddf_c := hdf_c1.continuous_deriv le_rfl
  have hdg_c := hdata.contDiff_g.continuous_deriv le_rfl
  have hgb : ∀ φ : ℝ → ℝ, Continuous φ → (∀ z, R < |z| → φ z = 0) → ∃ C ≥ 0, ∀ z, |φ z| ≤ C := by
    intro φ hφ hφ0
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuousOn : ContinuousOn φ (Icc (-R) R))
    refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ Icc (-R) R
    · have h1 : |φ z| ≤ C := by simpa [Real.norm_eq_abs] using hC z hz
      exact h1.trans (le_max_left _ _)
    · have hgt : R < |z| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hz
        rcases hz with h | h <;> rw [lt_abs] <;> [right; left] <;> linarith
      rw [hφ0 z hgt, abs_zero]; exact le_max_right _ _
  obtain ⟨C₁, hC₁, h1⟩ := hgb (deriv f) hdf_c1.continuous
    (fun _ h ↦ hdata.deriv_f_eq_zero_of_abs_gt h)
  obtain ⟨C₂, hC₂, h2⟩ := hgb g hdata.contDiff_g.continuous
    (fun _ h ↦ hdata.g_eq_zero_of_abs_gt h)
  obtain ⟨C₃, hC₃, h3⟩ := hgb (deriv (deriv f)) hddf_c
    (fun _ h ↦ hdata.deriv_deriv_f_eq_zero_of_abs_gt h)
  obtain ⟨C₄, hC₄, h4⟩ := hgb (deriv g) hdg_c (fun _ h ↦ hdata.deriv_g_eq_zero_of_abs_gt h)
  have hcomb : ∀ (φ ψ : ℝ → ℝ), Continuous φ → Continuous ψ →
      Continuous (fun p : ℝ × ℝ ↦
        (φ (p.1 + p.2) + φ (p.1 - p.2) + ψ (p.1 + p.2) - ψ (p.1 - p.2)) / 2) :=
    fun φ ψ hφ hψ ↦ ((((hφ.comp (continuous_fst.add continuous_snd)).add
      (hφ.comp (continuous_fst.sub continuous_snd))).add
      (hψ.comp (continuous_fst.add continuous_snd))).sub
      (hψ.comp (continuous_fst.sub continuous_snd))).div_const 2
  refine ⟨?_, ?_, ?_, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ht hgt ↦ ?_, 1 + C₁ + C₂ + C₃ + C₄,
    by linarith, fun x t ↦ ?_, fun x t ↦ ?_⟩
  · have he : Function.uncurry (freeWave1D_x f g) = fun p : ℝ × ℝ ↦
        (deriv f (p.1 + p.2) + deriv f (p.1 - p.2) + g (p.1 + p.2) - g (p.1 - p.2)) / 2 :=
      funext fun ⟨x, t⟩ ↦ freeWave1D_x_def f g x t
    rw [he]; exact hcomb _ _ hdf_c1.continuous hdata.contDiff_g.continuous
  · have he : Function.uncurry (freeWave1D_xx f g) = fun p : ℝ × ℝ ↦
        (deriv (deriv f) (p.1 + p.2) + deriv (deriv f) (p.1 - p.2) +
          deriv g (p.1 + p.2) - deriv g (p.1 - p.2)) / 2 :=
      funext fun ⟨x, t⟩ ↦ by
        change freeWave1D_xx f g x t = _
        rw [freeWave1D_xx_def, freeWave1D_tt_def]
    rw [he]; exact hcomb _ _ hddf_c hdg_c
  · have he : Function.uncurry (freeWave1D_tx f g) = fun p : ℝ × ℝ ↦
        (deriv (deriv f) (p.1 + p.2) - deriv (deriv f) (p.1 - p.2) +
          deriv g (p.1 + p.2) + deriv g (p.1 - p.2)) / 2 :=
      funext fun ⟨x, t⟩ ↦ freeWave1D_tx_def f g x t
    rw [he]
    exact ((((hddf_c.comp (continuous_fst.add continuous_snd)).sub
      (hddf_c.comp (continuous_fst.sub continuous_snd))).add
      (hdg_c.comp (continuous_fst.add continuous_snd))).add
      (hdg_c.comp (continuous_fst.sub continuous_snd))).div_const 2
  · rw [show (fun y ↦ freeWave1D_x f g y t) = _ from funext fun y ↦ freeWave1D_x_def f g y t,
      freeWave1D_xx_def, freeWave1D_tt_def]
    exact (((((hdf_d _).hasDerivAt.comp_add_const x t).fun_add
      ((hdf_d _).hasDerivAt.comp_sub_const x t)).fun_add
      ((hg_d _).hasDerivAt.comp_add_const x t)).fun_sub
      ((hg_d _).hasDerivAt.comp_sub_const x t)).div_const 2
  · rw [show (fun s ↦ freeWave1D_x f g x s) = _ from funext fun s ↦ freeWave1D_x_def f g x s,
      freeWave1D_tx_def]
    exact ((((((hdf_d _).hasDerivAt.comp_const_add x t).fun_add
      ((hdf_d _).hasDerivAt.comp_const_sub x t)).fun_add
      ((hg_d _).hasDerivAt.comp_const_add x t)).fun_sub
      ((hg_d _).hasDerivAt.comp_const_sub x t)).div_const 2).congr_deriv (by ring)
  · have hp : R < |x + t| := by
      have := abs_sub_abs_le_abs_sub x (-t)
      rw [sub_neg_eq_add, abs_neg, abs_of_nonneg ht] at this; linarith
    have hm : R < |x - t| := by
      have := abs_sub_abs_le_abs_sub x t; rw [abs_of_nonneg ht] at this; linarith
    refine ⟨?_, ?_⟩
    · rw [freeWave1D_x_def, hdata.deriv_f_eq_zero_of_abs_gt hp, hdata.deriv_f_eq_zero_of_abs_gt hm,
        hdata.g_eq_zero_of_abs_gt hp, hdata.g_eq_zero_of_abs_gt hm]; norm_num
    · rw [freeWave1D_xx_def, freeWave1D_tt_def, hdata.deriv_deriv_f_eq_zero_of_abs_gt hp,
        hdata.deriv_deriv_f_eq_zero_of_abs_gt hm, hdata.deriv_g_eq_zero_of_abs_gt hp,
        hdata.deriv_g_eq_zero_of_abs_gt hm]; norm_num
  · rw [freeWave1D_x_def, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub (deriv f (x + t) + deriv f (x - t) + g (x + t)) (g (x - t)),
      abs_add_le (deriv f (x + t) + deriv f (x - t)) (g (x + t)),
      abs_add_le (deriv f (x + t)) (deriv f (x - t)),
      h1 (x + t), h1 (x - t), h2 (x + t), h2 (x - t)]
  · rw [freeWave1D_xx_def, freeWave1D_tt_def, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) + deriv g (x + t))
        (deriv g (x - t)),
      abs_add_le (deriv (deriv f) (x + t) + deriv (deriv f) (x - t)) (deriv g (x + t)),
      abs_add_le (deriv (deriv f) (x + t)) (deriv (deriv f) (x - t)),
      h3 (x + t), h3 (x - t), h4 (x + t), h4 (x - t)]

private lemma duhamelWave1DConjDeriv_eq_zero_of_abs_gt {a R T : ℝ} {v : ℝ → ℝ → ℝ}
    (hsupp : ∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → v x t = 0)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) (hx : t + R < |x|) :
    duhamelWave1DConjDeriv a v x t = 0 := by
  rw [duhamelWave1DConjDeriv_def]
  have hz : ∀ σ : ℝ, |σ| = 1 →
      ∫ s in (0 : ℝ)..t, v (x + σ * (t - s)) s * japaneseWeight (-a) (x + σ * (t - s)) = 0 := by
    intro σ hσ
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le ht.1] at hs
    have hgt : s + R < |x + σ * (t - s)| := by
      have htri := abs_sub_abs_le_abs_sub x (-(σ * (t - s)))
      rw [sub_neg_eq_add, abs_neg, abs_mul, hσ, one_mul,
        abs_of_nonneg (sub_nonneg.mpr hs.2)] at htri
      linarith
    rw [hsupp _ s ⟨hs.1, hs.2.trans ht.2⟩ hgt, zero_mul]
  have h1 := hz 1 (by norm_num); have h2 := hz (-1) (by norm_num)
  simp only [show ∀ s : ℝ, x + 1 * (t - s) = x + t - s from fun s ↦ by ring] at h1
  simp only [show ∀ s : ℝ, x + (-1) * (t - s) = x - t + s from fun s ↦ by ring] at h2
  rw [h1, h2]; norm_num

private lemma duhamelWave1DConjDeriv_sub {a T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 T))
    (hv : ContinuousOn (Function.uncurry v) (univ ×ˢ Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    duhamelWave1DConjDeriv a u x t - duhamelWave1DConjDeriv a v x t =
      duhamelWave1DConjDeriv a (fun y s ↦ u y s - v y s) x t := by
  have hsub : ∀ σ : ℝ,
      (∫ s in (0 : ℝ)..t, (u (x + σ * (t - s)) s - v (x + σ * (t - s)) s) *
        japaneseWeight (-a) (x + σ * (t - s))) =
      (∫ s in (0 : ℝ)..t, u (x + σ * (t - s)) s * japaneseWeight (-a) (x + σ * (t - s))) -
      (∫ s in (0 : ℝ)..t, v (x + σ * (t - s)) s * japaneseWeight (-a) (x + σ * (t - s))) := by
    intro σ
    have hint : ∀ (w : ℝ → ℝ → ℝ), ContinuousOn (Function.uncurry w) (univ ×ˢ Icc 0 T) →
        IntervalIntegrable
          (fun s ↦ w (x + σ * (t - s)) s * japaneseWeight (-a) (x + σ * (t - s))) volume 0 t :=
      fun w hw ↦ ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]
        have harg : ContinuousOn (fun s : ℝ ↦ (x + σ * (t - s), s)) (Icc 0 t) :=
          ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).prodMk
            continuous_id).continuousOn
        exact (hw.comp harg fun s hs ↦ ⟨mem_univ _, hs.1, hs.2.trans ht.2⟩).mul
          ((continuous_japaneseWeight (-a)).comp (continuous_const.add
            (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn)
    simp_rw [sub_mul]; exact integral_sub (hint u hu) (hint v hv)
  have h1 := hsub 1; have h2 := hsub (-1)
  simp only [show ∀ s : ℝ, x + 1 * (t - s) = x + t - s from fun s ↦ by ring] at h1
  simp only [show ∀ s : ℝ, x + (-1) * (t - s) = x - t + s from fun s ↦ by ring] at h2
  rw [duhamelWave1DConjDeriv_def, duhamelWave1DConjDeriv_def, duhamelWave1DConjDeriv_def, h1, h2]
  ring

private lemma duhamelWave1DConjDeriv_add_two_abs_le {a R T M : ℝ} {v : ℝ → ℝ → ℝ}
    (hR : 1 ≤ R) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hv : ContinuousOn (Function.uncurry v) (univ ×ˢ Icc 0 T))
    (hsupp : ∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → v x t = 0)
    (hbound : ∀ x, ∀ t ∈ Icc 0 T, |v x t| ≤ M) (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |duhamelWave1DConjDeriv (a + 2) (fun y s ↦ v y s * y) x t| ≤
      aprioriConst a * (M / 2) * aprioriFactor a R T := by
  let v' : ℝ → ℝ → ℝ := fun y s ↦ v y s * (y * japaneseWeight (-2) y)
  have heq : duhamelWave1DConjDeriv (a + 2) (fun y s ↦ v y s * y) x t =
      duhamelWave1DConjDeriv a v' x t := by
    rw [duhamelWave1DConjDeriv_def, duhamelWave1DConjDeriv_def]
    simp_rw [show ∀ y : ℝ, japaneseWeight (-(a + 2)) y =
      japaneseWeight (-a) y * japaneseWeight (-2) y from fun y ↦ by
        rw [show -(a + 2) = -a + (-2) by ring, japaneseWeight_mul_exp]]
    dsimp [v']; congr 2 <;> congr 1 <;> ext s <;> ring
  rw [heq]
  refine duhamelWave1DConjDeriv_abs_le (v := v') hR hT (by linarith)
    (hv.mul (continuous_fst.mul
      ((continuous_japaneseWeight (-2)).comp continuous_fst)).continuousOn)
    (fun y s hs hgt ↦ by dsimp [v']; rw [hsupp y s hs hgt, zero_mul]) (fun y s hs ↦ ?_) x t ht
  dsimp [v']
  rw [abs_mul, abs_mul, abs_of_nonneg (japaneseWeight_nonneg (-2) y)]
  have habs := abs_mul_japaneseWeight_neg_add_two_le 0 y
  simp only [zero_add, neg_zero, japaneseWeight_zero, mul_one] at habs
  exact (mul_le_mul (hbound y s hs) habs
    (mul_nonneg (abs_nonneg y) (japaneseWeight_nonneg _ _)) hM).trans_eq (by ring)

private lemma exists_uniform_limit_of_geom {T C γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {F : ℕ → ℝ → ℝ → ℝ}
    (hcont : ∀ j, ContinuousOn (Function.uncurry (F j)) (univ ×ˢ Icc 0 T))
    (hstep : ∀ j x, ∀ t ∈ Icc 0 T, |F (j + 1) x t - F j x t| ≤ C * γ ^ j) :
    ∃ Flim : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry Flim) (univ ×ˢ Icc 0 T) ∧
      TendstoUniformlyOn (fun j (p : ℝ × ℝ) ↦ F j p.1 p.2) (Function.uncurry Flim) atTop
        (univ ×ˢ Icc 0 T) ∧
      ∀ j x, ∀ t ∈ Icc 0 T, |F j x t - Flim x t| ≤ C * γ ^ j / (1 - γ) := by
  have hcauchy : ∀ x, ∀ t ∈ Icc 0 T, CauchySeq fun j ↦ F j x t := fun x t ht ↦
    cauchySeq_of_le_geometric γ C hγ1 fun j ↦ by
      rw [Real.dist_eq, abs_sub_comm]; exact hstep j x t ht
  let Flim : ℝ → ℝ → ℝ := fun x t ↦ limUnder atTop fun j ↦ F j x t
  have htend : ∀ x, ∀ t ∈ Icc 0 T, Tendsto (fun j ↦ F j x t) atTop (𝓝 (Flim x t)) :=
    fun x t ht ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x t ht))
  have herr : ∀ j x, ∀ t ∈ Icc 0 T, |F j x t - Flim x t| ≤ C * γ ^ j / (1 - γ) := fun j x t ht ↦ by
    simpa [Real.dist_eq] using dist_le_of_le_geometric_of_tendsto γ C hγ1
      (fun k ↦ by rw [Real.dist_eq, abs_sub_comm]; exact hstep k x t ht) (htend x t ht) j
  have hunif : TendstoUniformlyOn (fun j (p : ℝ × ℝ) ↦ F j p.1 p.2) (Function.uncurry Flim) atTop
      (univ ×ˢ Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun j : ℕ ↦ C * γ ^ j / (1 - γ)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul C).div_const (1 - γ)
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with j hj ⟨x, t⟩ ⟨_, ht⟩
    rw [Real.dist_eq, abs_sub_comm]; exact (herr j x t ht).trans_lt hj
  exact ⟨Flim, hunif.continuousOn (Eventually.of_forall hcont).frequently, hunif, herr⟩

/-- **Existence of a $C^1$ characteristic solution**:
for every $p > 1$, $a \in \mathbb{R}$, and compactly supported $(f, g) \in C_0^2 \times C_0^1$,
there exists $c_0 > 0$ independent of $\varepsilon, T$ such that whenever
$\varepsilon^{p-1} E(T) \le c_0$, the Picard iteration converges to a compactly supported
$C^1(\mathbb{R} \times [0, T])$ solution of $w = \varepsilon u_x^0 + \overline{L_a'}(|w|^p)$. -/
theorem exists_c1_char_solution (a : ℝ) {p R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R) :
    ∃ c₀ > 0, ∀ ε T : ℝ, 0 < ε → 0 < T →
      ε ^ (p - 1) * aprioriFactor a R T ≤ c₀ →
      ∃ w : ℝ → ℝ → ℝ,
        ContDiffOn ℝ 1 (Function.uncurry w) (univ ×ˢ Icc 0 T) ∧
        (∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → w x t = 0) ∧
        (∀ x, ∀ t ∈ Icc 0 T,
          w x t = ε * freeWave1D_x f g x t +
            duhamelWave1DConjDeriv a (fun y s ↦ |w y s| ^ p) x t) := by
  obtain ⟨hc_x, hc_xx, hc_tx, hdx, hdt, hfw_supp, M₀, hM₀_ge, hMx, hMxx⟩ := freeWave1D_x_props hdata
  let K := aprioriConst a
  have hK : 0 < K := aprioriConst_pos a
  have hM₀_pos : 0 < M₀ := by linarith
  have hden_pos : 0 < (p + |a| / 2 + 1) * K * (2 * M₀) ^ (p - 1) := by
    have : 0 < p + |a| / 2 + 1 := by linarith [abs_nonneg a]
    have : 0 < (2 * M₀) ^ (p - 1) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  let c₀ : ℝ := (1 / 4) / ((p + |a| / 2 + 1) * K * (2 * M₀) ^ (p - 1))
  refine ⟨c₀, div_pos (by norm_num) hden_pos, fun ε T hε hT hsmall ↦ ?_⟩
  let E := aprioriFactor a R T
  have hE : 0 < E := aprioriFactor_pos hdata.one_le_R hT.le
  let M := 2 * ε * M₀
  have hM : 0 < M := by positivity
  let θ := K * M ^ (p - 1) * E
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_small : (p + |a| / 2 + 1) * θ ≤ 1 / 4 := by
    have hθ_eq : θ = K * (2 * M₀) ^ (p - 1) * (ε ^ (p - 1) * E) := by
      dsimp [θ, M]
      rw [show 2 * ε * M₀ = (2 * M₀) * ε by ring, Real.mul_rpow (by linarith) hε.le]; ring
    rw [hθ_eq]
    calc (p + |a| / 2 + 1) * (K * (2 * M₀) ^ (p - 1) * (ε ^ (p - 1) * E))
      _ = ((p + |a| / 2 + 1) * K * (2 * M₀) ^ (p - 1)) * (ε ^ (p - 1) * E) := by ring
      _ ≤ ((p + |a| / 2 + 1) * K * (2 * M₀) ^ (p - 1)) * c₀ :=
        mul_le_mul_of_nonneg_left hsmall hden_pos.le
      _ = 1 / 4 := mul_div_cancel₀ (1 / 4) hden_pos.ne'
  have hpθ : p * θ ≤ 1 / 2 := by nlinarith [abs_nonneg a]
  have hpaθ : (p + |a| / 2) * θ ≤ 1 / 2 := by nlinarith
  have hθ_half : θ ≤ 1 / 2 := by nlinarith [abs_nonneg a]
  have hMp : M ^ p = M ^ (p - 1) * M := by
    rw [← Real.rpow_add_one hM.ne']; congr 1; ring
  have mkPowC : ∀ {u : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 T) →
      ContinuousOn (Function.uncurry fun y s ↦ |u y s| ^ p) (univ ×ˢ Icc 0 T) := fun hu ↦
    (continuous_abs.comp_continuousOn hu).rpow_const fun _ _ ↦ Or.inr (by linarith)
  let W := picardIter p a ε f g
  let WX := picardIterX p a ε f g
  have hind : ∀ j : ℕ,
      ContinuousOn (Function.uncurry (W j)) (univ ×ˢ Icc 0 T) ∧
      ContinuousOn (Function.uncurry (WX j)) (univ ×ˢ Icc 0 T) ∧
      (∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → W j x t = 0 ∧ WX j x t = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun y ↦ W j y t) (WX j x t) x) ∧
      (∀ x, ∀ t ∈ Icc 0 T, |W j x t| ≤ M ∧ |WX j x t| ≤ M) := by
    intro j; induction j with
    | zero =>
      refine ⟨(continuous_const.mul hc_x).continuousOn, (continuous_const.mul hc_xx).continuousOn,
        fun x t ht hgt ↦ ?_, fun x t _ ↦ (hdx x t).const_mul ε, fun x t _ ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := hfw_supp x t ht.1 hgt; simp [W, WX, picardIterX, h1, h2]
      · refine ⟨?_, ?_⟩
        · change |ε * freeWave1D_x f g x t| ≤ 2 * ε * M₀
          rw [abs_mul, abs_of_pos hε]; nlinarith [hMx x t]
        · change |ε * freeWave1D_xx f g x t| ≤ 2 * ε * M₀
          rw [abs_mul, abs_of_pos hε]; nlinarith [hMxx x t]
    | succ j ih =>
      obtain ⟨hw_c, hwx_c, hsupp, hdiff, hbd⟩ := ih
      have hpow_c := mkPowC hw_c
      have hpow_s : ∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → |W j x t| ^ p = 0 := fun x t ht hgt ↦ by
        rw [(hsupp x t ht hgt).1, abs_zero, Real.zero_rpow (by linarith)]
      have hpow_b : ∀ x, ∀ t ∈ Icc 0 T, |(|W j x t| ^ p)| ≤ M ^ p := fun x t ht ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hbd x t ht).1 (by linarith)
      have hprod_c : ContinuousOn (Function.uncurry fun y s ↦
          signedPowDeriv p (W j y s) * WX j y s) (univ ×ˢ Icc 0 T) :=
        ((continuous_signedPowDeriv hp).comp_continuousOn hw_c).mul hwx_c
      have hprod_s : ∀ x, ∀ t ∈ Icc 0 T, t + R < |x| →
          signedPowDeriv p (W j x t) * WX j x t = 0 := fun x t ht hgt ↦ by
        rw [(hsupp x t ht hgt).1, signedPowDeriv_zero, zero_mul]
      have hprod_b : ∀ x, ∀ t ∈ Icc 0 T, |signedPowDeriv p (W j x t) * WX j x t| ≤ M ^ p :=
        fun x t ht ↦ by
          rw [abs_mul, abs_signedPowDeriv hp, hMp]
          exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hbd x t ht).1 (by linarith))
            (hbd x t ht).2 (abs_nonneg _) (Real.rpow_nonneg hM.le _)
      refine ⟨(continuous_const.mul hc_x).continuousOn.add
          (continuousOn_duhamelWave1D_ops hT.le hpow_c).2,
        ((continuous_const.mul hc_xx).continuousOn.add
          (continuousOn_const.mul (continuousOn_duhamelWave1D_ops hT.le hprod_c).2)).sub
          (continuousOn_const.mul
            (continuousOn_duhamelWave1D_ops (a := a + 2) (v := fun y s ↦ |W j y s| ^ p * y) hT.le
              (hpow_c.mul continuous_fst.continuousOn)).2),
        fun x t ht hgt ↦ ?_, fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := hfw_supp x t ht.1 hgt
        refine ⟨?_, ?_⟩
        · change ε * freeWave1D_x f g x t + _ = 0
          rw [h1, mul_zero, zero_add, duhamelWave1DConjDeriv_eq_zero_of_abs_gt hpow_s x ht hgt]
        · change ε * freeWave1D_xx f g x t + p * _ - a * _ = 0
          rw [h2, mul_zero, zero_add, duhamelWave1DConjDeriv_eq_zero_of_abs_gt hprod_s x ht hgt,
            duhamelWave1DConjDeriv_eq_zero_of_abs_gt
              (fun y s hs hg ↦ by rw [hpow_s y s hs hg, zero_mul]) x ht hgt]; ring
      · exact (((hdx x t).const_mul ε).fun_add
          ((hasDerivAt_duhamelConj_pow (a := a) hp hw_c hwx_c hdiff).1 x t ht)).congr_deriv
          (by dsimp [WX, picardIterX]; ring)
      · have hL1 := duhamelWave1DConjDeriv_abs_le (a := a) hdata.one_le_R hT.le
          (Real.rpow_nonneg hM.le p) hpow_c hpow_s hpow_b x t ht
        have hL2 := duhamelWave1DConjDeriv_abs_le (a := a) hdata.one_le_R hT.le
          (Real.rpow_nonneg hM.le p) hprod_c hprod_s hprod_b x t ht
        have hL3 := duhamelWave1DConjDeriv_add_two_abs_le (a := a) hdata.one_le_R hT.le
          (Real.rpow_nonneg hM.le p) hpow_c hpow_s hpow_b x ht
        rw [hMp, show aprioriConst a * (M ^ (p - 1) * M) * aprioriFactor a R T = θ * M by
          dsimp [θ, K, E]; ring] at hL1 hL2
        rw [hMp, show aprioriConst a * (M ^ (p - 1) * M / 2) * aprioriFactor a R T = θ * M / 2 by
          dsimp [θ, K, E]; ring] at hL3
        have hx0 : |ε * freeWave1D_x f g x t| ≤ ε * M₀ := by
          rw [abs_mul, abs_of_pos hε]; nlinarith [hMx x t]
        have hxx0 : |ε * freeWave1D_xx f g x t| ≤ ε * M₀ := by
          rw [abs_mul, abs_of_pos hε]; nlinarith [hMxx x t]
        refine ⟨(abs_add_le _ _).trans (by nlinarith [hθ_half]), ?_⟩
        have htri : |WX (j + 1) x t| ≤ |ε * freeWave1D_xx f g x t| +
            p * |duhamelWave1DConjDeriv a (fun y s ↦ signedPowDeriv p (W j y s) * WX j y s) x t| +
            |a| * |duhamelWave1DConjDeriv (a + 2) (fun y s ↦ |W j y s| ^ p * y) x t| := by
          have h1 := abs_sub (ε * freeWave1D_xx f g x t + p * duhamelWave1DConjDeriv a
            (fun y s ↦ signedPowDeriv p (W j y s) * WX j y s) x t)
            (a * duhamelWave1DConjDeriv (a + 2) (fun y s ↦ |W j y s| ^ p * y) x t)
          have h2 := abs_add_le (ε * freeWave1D_xx f g x t)
            (p * duhamelWave1DConjDeriv a (fun y s ↦ signedPowDeriv p (W j y s) * WX j y s) x t)
          rw [abs_mul a] at h1
          rw [abs_mul p, abs_of_pos (by linarith : 0 < p)] at h2
          exact h1.trans (by linarith)
        nlinarith [hpaθ, abs_nonneg a]
  have hW_step : ∀ j x, ∀ t ∈ Icc 0 T, |W (j + 1) x t - W j x t| ≤ (ε * M₀) * (1 / 2) ^ j := by
    intro j; induction j with
    | zero =>
      intro x t ht
      rw [pow_zero, mul_one, show W 1 x t - W 0 x t =
        duhamelWave1DConjDeriv a (fun y s ↦ |W 0 y s| ^ p) x t by
        change (ε * freeWave1D_x f g x t + _) - ε * freeWave1D_x f g x t = _; ring]
      have h0 := hind 0
      have hL := duhamelWave1DConjDeriv_abs_le (a := a) hdata.one_le_R hT.le
        (Real.rpow_nonneg hM.le p) (mkPowC h0.1)
        (fun y s hs hg ↦ by rw [(h0.2.2.1 y s hs hg).1, abs_zero, Real.zero_rpow (by linarith)])
        (fun y s hs ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (h0.2.2.2.2 y s hs).1 (by linarith)) x t ht
      rw [hMp, show aprioriConst a * (M ^ (p - 1) * M) * aprioriFactor a R T = θ * M by
        dsimp [θ, K, E]; ring] at hL
      nlinarith [hθ_half]
    | succ j ih =>
      intro x t ht
      have h1 := hind (j + 1); have h0 := hind j
      rw [show W (j + 2) x t - W (j + 1) x t =
          duhamelWave1DConjDeriv a (fun y s ↦ |W (j + 1) y s| ^ p) x t -
          duhamelWave1DConjDeriv a (fun y s ↦ |W j y s| ^ p) x t by
        simp only [W, picardIter_succ]; ring,
        duhamelWave1DConjDeriv_sub (mkPowC h1.1) (mkPowC h0.1) x ht]
      have hL := duhamelWave1DConjDeriv_abs_le (a := a)
        (v := fun y s ↦ |W (j + 1) y s| ^ p - |W j y s| ^ p) hdata.one_le_R hT.le
        (by positivity : 0 ≤ p * M ^ (p - 1) * ((ε * M₀) * (1 / 2) ^ j))
        ((mkPowC h1.1).sub (mkPowC h0.1))
        (fun y s hs hg ↦ by
          rw [(h1.2.2.1 y s hs hg).1, (h0.2.2.1 y s hs hg).1, abs_zero,
            Real.zero_rpow (by linarith), sub_self])
        (fun y s hs ↦
          (abs_rpow_sub_abs_rpow_le hp (h1.2.2.2.2 y s hs).1 (h0.2.2.2.2 y s hs).1).trans
            (mul_le_mul_of_nonneg_left (ih y s hs) (by positivity))) x t ht
      rw [show aprioriConst a * (p * M ^ (p - 1) * ((ε * M₀) * (1 / 2) ^ j)) * aprioriFactor a R T =
        (p * θ) * ((ε * M₀) * (1 / 2) ^ j) by dsimp [θ, K, E]; ring] at hL
      exact (hL.trans (mul_le_mul_of_nonneg_right hpθ (by positivity))).trans_eq
        (by rw [pow_succ]; ring)
  let α : ℝ := (1 / 2 : ℝ) ^ (min (1 : ℝ) (p - 1))
  have hα_half : 1 / 2 ≤ α := by
    dsimp only [α]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (min_le_left 1 (p - 1))
  have hα_lt1 : α < 1 := Real.rpow_lt_one (by positivity) (by norm_num)
    (lt_min zero_lt_one (by linarith))
  have hspd_diff : ∃ C₁ ≥ 0, ∀ j x, ∀ t ∈ Icc 0 T,
      |signedPowDeriv p (W (j + 1) x t) - signedPowDeriv p (W j x t)| ≤ C₁ * α ^ j := by
    by_cases hp2 : 2 ≤ p
    · refine ⟨(p - 1) * M ^ (p - 2) * (ε * M₀), by positivity, fun j x t ht ↦ ?_⟩
      rw [show α = 1 / 2 by dsimp [α]; rw [min_eq_left (by linarith), Real.rpow_one]]
      exact ((signedPowDeriv_sub_abs_le_of_two_le hp2 ((hind (j + 1)).2.2.2.2 x t ht).1
        ((hind j).2.2.2.2 x t ht).1).trans (mul_le_mul_of_nonneg_left (hW_step j x t ht)
        (by positivity))).trans_eq (by ring)
    · push Not at hp2
      refine ⟨2 * (ε * M₀) ^ (p - 1), by positivity, fun j x t ht ↦ ?_⟩
      have hαeq : α = (1 / 2 : ℝ) ^ (p - 1) := by dsimp [α]; rw [min_eq_right (by linarith)]
      have h2 := Real.rpow_le_rpow (abs_nonneg _) (hW_step j x t ht) (by linarith : 0 ≤ p - 1)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) j,
        ← Real.rpow_mul (by positivity), mul_comm (j : ℝ) (p - 1), Real.rpow_mul (by positivity),
        Real.rpow_natCast, ← hαeq] at h2
      linarith [signedPowDeriv_sub_abs_le_of_lt_two hp hp2.le (u := W (j + 1) x t) (v := W j x t)]
  obtain ⟨C₁, hC₁, hspd_bd⟩ := hspd_diff
  let B : ℝ := p * K * C₁ * M * E + |a| * (K * (p * M ^ (p - 1) * (ε * M₀) / 2) * E)
  have hB : 0 ≤ B := by positivity
  let D : ℕ → ℝ := Nat.rec (2 * M) fun j prev ↦ (1 / 2) * prev + B * α ^ j
  have hWX_step : ∀ j x, ∀ t ∈ Icc 0 T, |WX (j + 1) x t - WX j x t| ≤ D j := by
    intro j; induction j with
    | zero =>
      intro x t ht
      exact (abs_sub _ _).trans (by
        dsimp [D]; linarith [((hind 1).2.2.2.2 x t ht).2, ((hind 0).2.2.2.2 x t ht).2])
    | succ j ih =>
      intro x t ht
      have h1 := hind (j + 1); have h0 := hind j
      have hprod1 : ContinuousOn (Function.uncurry fun y s ↦
          signedPowDeriv p (W (j + 1) y s) * WX (j + 1) y s) (univ ×ˢ Icc 0 T) :=
        ((continuous_signedPowDeriv hp).comp_continuousOn h1.1).mul h1.2.1
      have hprod0 : ContinuousOn (Function.uncurry fun y s ↦
          signedPowDeriv p (W j y s) * WX j y s) (univ ×ˢ Icc 0 T) :=
        ((continuous_signedPowDeriv hp).comp_continuousOn h0.1).mul h0.2.1
      have hsub : WX (j + 2) x t - WX (j + 1) x t =
          p * duhamelWave1DConjDeriv a (fun y s ↦
            signedPowDeriv p (W (j + 1) y s) * WX (j + 1) y s -
              signedPowDeriv p (W j y s) * WX j y s) x t -
          a * duhamelWave1DConjDeriv (a + 2) (fun y s ↦
            (|W (j + 1) y s| ^ p - |W j y s| ^ p) * y) x t := by
        have hA := duhamelWave1DConjDeriv_sub (a := a) hprod1 hprod0 x ht
        have hB' := duhamelWave1DConjDeriv_sub (a := a + 2)
          (u := fun y s ↦ |W (j + 1) y s| ^ p * y) (v := fun y s ↦ |W j y s| ^ p * y)
          ((mkPowC h1.1).mul continuous_fst.continuousOn)
          ((mkPowC h0.1).mul continuous_fst.continuousOn) x ht
        rw [show (fun y s ↦ |W (j + 1) y s| ^ p * y - |W j y s| ^ p * y) =
          fun y s ↦ (|W (j + 1) y s| ^ p - |W j y s| ^ p) * y by ext y s; ring] at hB'
        change (ε * freeWave1D_xx f g x t + p * _ - a * _) -
          (ε * freeWave1D_xx f g x t + p * _ - a * _) = _
        rw [← hA, ← hB']; ring
      have hDnn : 0 ≤ D j := le_trans (abs_nonneg _) (ih x t ht)
      have hL1 := duhamelWave1DConjDeriv_abs_le (a := a)
        (v := fun y s ↦ signedPowDeriv p (W (j + 1) y s) * WX (j + 1) y s -
          signedPowDeriv p (W j y s) * WX j y s) hdata.one_le_R hT.le
        (by positivity : 0 ≤ M ^ (p - 1) * D j + C₁ * α ^ j * M) (hprod1.sub hprod0)
        (fun y s hs hg ↦ by
          rw [(h1.2.2.1 y s hs hg).1, (h0.2.2.1 y s hs hg).1, signedPowDeriv_zero]; ring)
        (fun y s hs ↦ by
          rw [show signedPowDeriv p (W (j + 1) y s) * WX (j + 1) y s -
                signedPowDeriv p (W j y s) * WX j y s =
              signedPowDeriv p (W (j + 1) y s) * (WX (j + 1) y s - WX j y s) +
              (signedPowDeriv p (W (j + 1) y s) - signedPowDeriv p (W j y s)) * WX j y s by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_signedPowDeriv hp]
          exact add_le_add
            (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (h1.2.2.2.2 y s hs).1 (by linarith))
              (ih y s hs) (abs_nonneg _) (Real.rpow_nonneg hM.le _))
            (mul_le_mul (hspd_bd j y s hs) (h0.2.2.2.2 y s hs).2 (abs_nonneg _) (by positivity)))
        x t ht
      have hL2 := duhamelWave1DConjDeriv_add_two_abs_le (a := a)
        (v := fun y s ↦ |W (j + 1) y s| ^ p - |W j y s| ^ p) hdata.one_le_R hT.le
        (by positivity : 0 ≤ p * M ^ (p - 1) * (ε * M₀) * α ^ j) ((mkPowC h1.1).sub (mkPowC h0.1))
        (fun y s hs hg ↦ by
          rw [(h1.2.2.1 y s hs hg).1, (h0.2.2.1 y s hs hg).1, abs_zero,
            Real.zero_rpow (by linarith), sub_self])
        (fun y s hs ↦ ((abs_rpow_sub_abs_rpow_le hp (h1.2.2.2.2 y s hs).1
          (h0.2.2.2.2 y s hs).1).trans (mul_le_mul_of_nonneg_left (hW_step j y s hs)
            (by positivity))).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hα_half j) (by positivity))) x ht
      rw [hsub]
      have htri := abs_sub
        (p * duhamelWave1DConjDeriv a (fun y s ↦ signedPowDeriv p (W (j + 1) y s) * WX (j + 1) y s -
          signedPowDeriv p (W j y s) * WX j y s) x t)
        (a * duhamelWave1DConjDeriv (a + 2)
          (fun y s ↦ (|W (j + 1) y s| ^ p - |W j y s| ^ p) * y) x t)
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p)] at htri
      refine htri.trans ((add_le_add (mul_le_mul_of_nonneg_left hL1 (by linarith))
        (mul_le_mul_of_nonneg_left hL2 (abs_nonneg a))).trans ?_)
      have heq : p * (aprioriConst a * (M ^ (p - 1) * D j + C₁ * α ^ j * M) * aprioriFactor a R T) +
          |a| * (aprioriConst a * (p * M ^ (p - 1) * (ε * M₀) * α ^ j / 2) * aprioriFactor a R T) =
          (p * θ) * D j + B * α ^ j := by dsimp [θ, B, K, E]; ring
      rw [heq]; change (p * θ) * D j + B * α ^ j ≤ (1 / 2) * D j + B * α ^ j
      exact add_le_add (mul_le_mul_of_nonneg_right hpθ hDnn) le_rfl
  let γ : ℝ := (α + 1) / 2
  have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hD_le : ∀ j, D j ≤ (2 * M + 4 * B) * γ ^ j := by
    intro j; induction j with
    | zero => dsimp [D]; rw [pow_zero, mul_one]; linarith
    | succ j ih =>
      have hα_le_γ := pow_le_pow_left₀ (by linarith) (by dsimp [γ]; linarith : α ≤ γ) j
      calc D (j + 1) = (1 / 2) * D j + B * α ^ j := rfl
        _ ≤ (1 / 2) * ((2 * M + 4 * B) * γ ^ j) + B * γ ^ j :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num))
            (mul_le_mul_of_nonneg_left hα_le_γ hB)
        _ = ((1 / 2) * (2 * M + 4 * B) + B) * γ ^ j := by ring
        _ ≤ ((3 / 4 : ℝ) * (2 * M + 4 * B)) * γ ^ j :=
          mul_le_mul_of_nonneg_right (by linarith [hM]) (pow_nonneg hγ0 j)
        _ ≤ (γ * (2 * M + 4 * B)) * γ ^ j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp [γ]; linarith [hα_half]) (by linarith [hM, hB]))
            (pow_nonneg hγ0 j)
        _ = (2 * M + 4 * B) * γ ^ (j + 1) := by rw [pow_succ]; ring
  obtain ⟨w, hw_c, hw_unif, hw_err⟩ := exists_uniform_limit_of_geom
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (fun j ↦ (hind j).1) hW_step
  obtain ⟨wx, hwx_c, hwx_unif, _⟩ := exists_uniform_limit_of_geom hγ0 hγ1
    (fun j ↦ (hind j).2.1) (fun j x t ht ↦ (hWX_step j x t ht).trans (hD_le j))
  have hw_at : ∀ x, ∀ t ∈ Icc 0 T, Tendsto (fun j ↦ W j x t) atTop (𝓝 (w x t)) :=
    fun x t ht ↦ hw_unif.tendsto_at (x := (x, t)) ⟨mem_univ x, ht⟩
  have hw_supp : ∀ x, ∀ t ∈ Icc 0 T, t + R < |x| → w x t = 0 := fun x t ht hgt ↦
    tendsto_nhds_unique ((hw_at x t ht).congr fun j ↦ (hind j).2.2.1 x t ht hgt |>.1)
      tendsto_const_nhds
  have hw_bd : ∀ x, ∀ t ∈ Icc 0 T, |w x t| ≤ M := fun x t ht ↦
    le_of_tendsto ((continuous_abs.tendsto (w x t)).comp (hw_at x t ht))
      (Eventually.of_forall fun j ↦ ((hind j).2.2.2.2 x t ht).1)
  have hw_dx : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun y ↦ w y t) (wx x t) x := fun x t ht ↦ by
    have hunif_t : TendstoUniformly (fun j y ↦ WX j y t) (fun y ↦ wx y t) atTop := by
      rw [Metric.tendstoUniformly_iff]; intro δ hδ
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hwx_unif δ hδ] with j hj y
      exact hj (y, t) ⟨mem_univ y, ht⟩
    exact hasDerivAt_of_tendstoUniformly hunif_t
      (Eventually.of_forall fun j y ↦ (hind j).2.2.2.1 y t ht) (fun y ↦ hw_at y t ht) x
  have hw_eq : ∀ x, ∀ t ∈ Icc 0 T, w x t = ε * freeWave1D_x f g x t +
      duhamelWave1DConjDeriv a (fun y s ↦ |w y s| ^ p) x t := by
    intro x t ht
    have hL_tend : Tendsto (fun j ↦ duhamelWave1DConjDeriv a (fun y s ↦ |W j y s| ^ p) x t)
        atTop (𝓝 (duhamelWave1DConjDeriv a (fun y s ↦ |w y s| ^ p) x t)) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      let C_lim := K * (p * M ^ (p - 1) * (2 * ε * M₀)) * E
      have hlim : Tendsto (fun j : ℕ ↦ C_lim * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C_lim
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 δ hδ)
      refine ⟨N, fun j hj ↦ ?_⟩
      rw [Real.dist_eq, duhamelWave1DConjDeriv_sub (mkPowC (hind j).1) (mkPowC hw_c) x ht]
      have hbd_j := duhamelWave1DConjDeriv_abs_le (a := a)
        (v := fun y s ↦ |W j y s| ^ p - |w y s| ^ p) hdata.one_le_R hT.le
        (by positivity : 0 ≤ p * M ^ (p - 1) * (2 * ε * M₀ * (1 / 2) ^ j))
        ((mkPowC (hind j).1).sub (mkPowC hw_c))
        (fun y s hs hg ↦ by
          rw [((hind j).2.2.1 y s hs hg).1, hw_supp y s hs hg, abs_zero,
            Real.zero_rpow (by linarith), sub_self])
        (fun y s hs ↦ (abs_rpow_sub_abs_rpow_le hp ((hind j).2.2.2.2 y s hs).1 (hw_bd y s hs)).trans
          (mul_le_mul_of_nonneg_left ((hw_err j y s hs).trans_eq (by ring)) (by positivity))) x t ht
      rw [show aprioriConst a * (p * M ^ (p - 1) * (2 * ε * M₀ * (1 / 2) ^ j)) *
        aprioriFactor a R T = C_lim * (1 / 2) ^ j by dsimp [C_lim, K, E]; ring] at hbd_j
      exact hbd_j.trans_lt (hN j hj)
    exact tendsto_nhds_unique ((hw_at x t ht).comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.add hL_tend)
  let wt : ℝ → ℝ → ℝ := fun x t ↦
    ε * freeWave1D_tx f g x t +
      p * duhamelWave1DDeriv a (fun y s ↦ signedPowDeriv p (w y s) * wx y s) x t -
      a * duhamelWave1DDeriv (a + 2) (fun y s ↦ |w y s| ^ p * y) x t
  have hwt_c : ContinuousOn (Function.uncurry wt) (univ ×ˢ Icc 0 T) :=
    ((continuous_const.mul hc_tx).continuousOn.add
      (continuousOn_const.mul (continuousOn_duhamelWave1D_ops (a := a)
        (v := fun y s ↦ signedPowDeriv p (w y s) * wx y s) hT.le
        (((continuous_signedPowDeriv hp).comp_continuousOn hw_c).mul hwx_c)).1)).sub
      (continuousOn_const.mul (continuousOn_duhamelWave1D_ops (a := a + 2)
        (v := fun y s ↦ |w y s| ^ p * y) hT.le
        ((mkPowC hw_c).mul continuous_fst.continuousOn)).1)
  have hw_dt : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ w x s) (wt x t) t := fun x t ht ↦ by
    have hd := ((hdt x t).const_mul ε).fun_add
      ((hasDerivAt_duhamelConj_pow (a := a) hp hw_c hwx_c hw_dx).2 x t ht)
    have hev : (fun s ↦ w x s) =ᶠ[𝓝 t] fun s ↦
        ε * freeWave1D_x f g x s + duhamelWave1DConjDeriv a (fun y r ↦ |w y r| ^ p) x s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hw_eq x s (Ioo_subset_Icc_self hs)
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by dsimp [wt]; ring)
  exact ⟨w, contDiffOn_one_of_partials hT hw_c hwx_c hwt_c hw_dx hw_dt, hw_supp, hw_eq⟩

end Papers.arxiv_2605_07310
