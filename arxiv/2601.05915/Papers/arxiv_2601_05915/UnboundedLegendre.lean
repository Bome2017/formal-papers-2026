module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2601_05915.CountableThermodynamics

/-!
# Unbounded Legendre Temperature and Closed-Form Pressure Duality for $T_p$

Explicit Legendre inverse temperature
$t_\alpha = \log_p\left(\frac{\alpha}{\alpha - \log p}\right)$, derivative-root uniqueness, strict
Legendre minimization, closed-form evaluation of $P(-t_\alpha \log \psi)$, and infimum formulas
over $t > 0$ for the countable-alphabet Schneider map $(T_p, p\mathbb{Z}_p \setminus F)$ under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2601_05915.legendreTemp`,
  `Papers.arxiv_2601_05915.legendreTemp_eq_div_log`,
  `Papers.arxiv_2601_05915.legendreTemp_pos`,
  `Papers.arxiv_2601_05915.rpow_legendreTemp`,
  `Papers.arxiv_2601_05915.geomPressureReal_legendreTemp`.
- `Papers.arxiv_2601_05915.strictMonoOn_deriv_geomPressureReal`,
  `Papers.arxiv_2601_05915.neg_deriv_geomPressureReal_legendreTemp`,
  `Papers.arxiv_2601_05915.neg_deriv_geomPressureReal_eq_iff`,
  `Papers.arxiv_2601_05915.existsUnique_pos_neg_deriv_geomPressureReal_eq`,
  `Papers.arxiv_2601_05915.tendsto_neg_deriv_geomPressureReal_atTop`,
  `Papers.arxiv_2601_05915.tendsto_neg_deriv_geomPressureReal_nhdsGT_zero`.
- `Papers.arxiv_2601_05915.geomPressureReal_add_mul_gt_of_ne_legendreTemp`,
  `Papers.arxiv_2601_05915.geomPressureReal_add_mul_ge_at_legendreTemp`,
  `Papers.arxiv_2601_05915.log_sub_one_lt_geomPressureReal_add_mul`,
  `Papers.arxiv_2601_05915.sInf_Ioi_geomPressureReal_add_mul_of_gt`,
  `Papers.arxiv_2601_05915.sInf_Ioi_geomPressureReal_add_mul_at_log`.

## Source correspondence
Sections 1 and 4 (`Lyapunov_scheinder.tex`, lines 521--533 and 859--866) of Matias Alvarado and
Nicolás Arévalo-Hurtado, *The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$*
(`arXiv:2601.05915`).

## Formalization Notes
None.
-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2601_05915

section UnboundedLegendreTemp
variable (p : ℕ) [hp : Fact p.Prime]

/-- Closed-form Legendre inverse temperature
$t_\alpha = \log_p\left(\frac{\alpha}{\alpha - \log p}\right)$ solving
$-\frac{d}{dt} P(-t \log \psi) = \alpha$ for $\alpha > \log p$. -/
noncomputable def legendreTemp (α : ℝ) : ℝ :=
  Real.logb p (α / (α - Real.log p))

omit hp in
lemma legendreTemp_def (α : ℝ) :
    legendreTemp p α = Real.logb p (α / (α - Real.log p)) := by
  unfold legendreTemp; rfl

omit hp in
/-- Natural-logarithm quotient representation of `legendreTemp p α`. -/
theorem legendreTemp_eq_div_log (α : ℝ) :
    legendreTemp p α = Real.log (α / (α - Real.log p)) / Real.log p := by
  rw [legendreTemp_def, Real.logb]

/-- Strict positivity `0 < legendreTemp p α` for $\alpha > \log p$. -/
theorem legendreTemp_pos {α : ℝ} (hα : Real.log p < α) :
    0 < legendreTemp p α := by
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hsub : 0 < α - Real.log p := sub_pos.mpr hα
  have hgt1 : 1 < α / (α - Real.log p) := (one_lt_div hsub).mpr (by linarith)
  rw [legendreTemp_eq_div_log]
  exact div_pos (Real.log_pos hgt1) hlog

/-- Exponential evaluation $p^{t_\alpha} = \frac{\alpha}{\alpha - \log p}$ for $\alpha > \log p$. -/
theorem rpow_legendreTemp {α : ℝ} (hα : Real.log p < α) :
    (p : ℝ) ^ legendreTemp p α = α / (α - Real.log p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hsub : 0 < α - Real.log p := sub_pos.mpr hα
  have hα0 : 0 < α := hlog.trans hα
  rw [legendreTemp_eq_div_log, Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlog.ne',
    Real.exp_log (div_pos hα0 hsub)]

/-- Denominator identity $p^{t_\alpha} - 1 = \frac{\log p}{\alpha - \log p}$ for
$\alpha > \log p$. -/
theorem rpow_legendreTemp_sub_one {α : ℝ} (hα : Real.log p < α) :
    (p : ℝ) ^ legendreTemp p α - 1 = Real.log p / (α - Real.log p) := by
  have hsub : α - Real.log p ≠ 0 := (sub_pos.mpr hα).ne'
  rw [rpow_legendreTemp p hα]
  field_simp [hsub]
  ring

/-- Closed-form pressure evaluation at `legendreTemp p α` for $\alpha > \log p$:
$P(-t_\alpha \log \psi) = \log(p - 1) + \log(\alpha - \log p) - \log(\log p)$. -/
theorem geomPressureReal_legendreTemp {α : ℝ} (hα : Real.log p < α) :
    geomPressureReal p (legendreTemp p α) =
      Real.log ((p : ℝ) - 1) + Real.log (α - Real.log p) - Real.log (Real.log p) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_sub : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hlog : 0 < Real.log p := Real.log_pos hp1
  have hsub : 0 < α - Real.log p := sub_pos.mpr hα
  rw [geomPressureReal_def, rpow_legendreTemp_sub_one p hα, div_div_eq_mul_div,
    Real.log_div (mul_pos hp_sub hsub).ne' hlog.ne', Real.log_mul hp_sub.ne' hsub.ne']

/-- Strict monotonicity of `deriv (geomPressureReal p)` on $(0, \infty)$. -/
theorem strictMonoOn_deriv_geomPressureReal :
    StrictMonoOn (deriv (geomPressureReal p)) (Set.Ioi 0) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlog : 0 < Real.log p := Real.log_pos hp1
  intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) hlt
  rw [deriv_geomPressureReal p ht₁, deriv_geomPressureReal p ht₂]
  have h1 : 0 < (p : ℝ) ^ t₁ - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht₁)
  have h2 : 0 < (p : ℝ) ^ t₂ - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht₂)
  have hpow : (p : ℝ) ^ t₁ < (p : ℝ) ^ t₂ := Real.rpow_lt_rpow_of_exponent_lt hp1 hlt
  have hfrac : (p : ℝ) ^ t₂ / ((p : ℝ) ^ t₂ - 1) < (p : ℝ) ^ t₁ / ((p : ℝ) ^ t₁ - 1) := by
    rw [div_lt_div_iff₀ h2 h1]; nlinarith
  nlinarith

/-- Strict lower bound $\log p < -\frac{d}{dt} P(-t \log \psi)$ for every $t > 0$. -/
theorem log_lt_neg_deriv_geomPressureReal {t : ℝ} (ht : 0 < t) :
    Real.log p < -deriv (geomPressureReal p) t := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlog : 0 < Real.log p := Real.log_pos hp1
  have hsub : 0 < (p : ℝ) ^ t - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht)
  have hgt1 : 1 < (p : ℝ) ^ t / ((p : ℝ) ^ t - 1) := (one_lt_div hsub).mpr (by linarith)
  rw [deriv_geomPressureReal p ht, neg_mul, neg_neg]
  nlinarith

/-- Exact derivative identity $-\frac{d}{dt} P(-t \log \psi)|_{t = t_\alpha} = \alpha$ for
$\alpha > \log p$. -/
theorem neg_deriv_geomPressureReal_legendreTemp {α : ℝ} (hα : Real.log p < α) :
    -deriv (geomPressureReal p) (legendreTemp p α) = α := by
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hsub : 0 < α - Real.log p := sub_pos.mpr hα
  rw [deriv_geomPressureReal p (legendreTemp_pos p hα), rpow_legendreTemp_sub_one p hα,
    rpow_legendreTemp p hα]
  field_simp [hsub.ne', hlog.ne']

/-- Root characterization on $(0, \infty)$: for $\alpha > \log p$ and $t > 0$,
$-\frac{d}{dt} P(-t \log \psi) = \alpha \iff t = t_\alpha$. -/
theorem neg_deriv_geomPressureReal_eq_iff {α : ℝ} (hα : Real.log p < α) {t : ℝ} (ht : 0 < t) :
    -deriv (geomPressureReal p) t = α ↔ t = legendreTemp p α := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ neg_deriv_geomPressureReal_legendreTemp p hα⟩
  have h0 := neg_deriv_geomPressureReal_legendreTemp p hα
  have hd : deriv (geomPressureReal p) t = deriv (geomPressureReal p) (legendreTemp p α) := by
    linarith
  exact (strictMonoOn_deriv_geomPressureReal p).injOn ht (legendreTemp_pos p hα) hd

/-- Unique positive root of $-\frac{d}{dt} P(-t \log \psi) = \alpha$ for $\alpha > \log p$. -/
theorem existsUnique_pos_neg_deriv_geomPressureReal_eq {α : ℝ} (hα : Real.log p < α) :
    ∃! t : ℝ, 0 < t ∧ -deriv (geomPressureReal p) t = α :=
  ⟨legendreTemp p α, ⟨legendreTemp_pos p hα, neg_deriv_geomPressureReal_legendreTemp p hα⟩,
    fun _ ⟨ht, hderiv⟩ ↦ (neg_deriv_geomPressureReal_eq_iff p hα ht).mp hderiv⟩

/-- Asymptotic limit $\lim_{t \to +\infty} \left(-\frac{d}{dt} P(-t \log \psi)\right) = \log p$. -/
theorem tendsto_neg_deriv_geomPressureReal_atTop :
    Tendsto (fun t : ℝ ↦ -deriv (geomPressureReal p) t) atTop (𝓝 (Real.log p)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have ht1 : Tendsto (fun t : ℝ ↦ (p : ℝ) ^ (-t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t * Real.log p))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
        Filter.Tendsto.atTop_mul_const hlog tendsto_id
    exact hexp.congr fun t ↦ by rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  have hlim : Tendsto (fun t : ℝ ↦ Real.log p * (1 / (1 - (p : ℝ) ^ (-t)))) atTop
      (𝓝 (Real.log p * (1 / (1 - 0)))) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.sub ht1) (by norm_num)).const_mul (Real.log p)
  simp only [sub_zero, div_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [deriv_geomPressureReal p ht]
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hsub : (p : ℝ) ^ t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hp1 ht)).ne'
  have hneg_lt : (p : ℝ) ^ (-t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ht)
  have hsub_neg : 1 - (p : ℝ) ^ (-t) ≠ 0 := (sub_pos.mpr hneg_lt).ne'
  have hmul_one : (p : ℝ) ^ t * (p : ℝ) ^ (-t) = 1 := by
    rw [← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero]
  have hq : (p : ℝ) ^ t / ((p : ℝ) ^ t - 1) = 1 / (1 - (p : ℝ) ^ (-t)) := by
    rw [div_eq_div_iff hsub hsub_neg]; linear_combination -hmul_one
  rw [hq]; ring

/-- Blow-up $\lim_{t \to 0^+} \left(-\frac{d}{dt} P(-t \log \psi)\right) = +\infty$. -/
theorem tendsto_neg_deriv_geomPressureReal_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ -deriv (geomPressureReal p) t) (𝓝[>] 0) atTop := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlog : 0 < Real.log p := Real.log_pos hp1
  have hden : Tendsto (fun t : ℝ ↦ (p : ℝ) ^ t - 1) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : ContinuousAt (fun t : ℝ ↦ (p : ℝ) ^ t - 1) 0 :=
          (Real.continuous_const_rpow (a := (p : ℝ)) hp0.ne').continuousAt.sub continuousAt_const
        simpa [Real.rpow_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ (ht : 0 < _) ↦ sub_pos.mpr (Real.one_lt_rpow hp1 ht))
  have hinv : Tendsto (fun t : ℝ ↦ ((p : ℝ) ^ t - 1)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hmul : Tendsto (fun t : ℝ ↦ Real.log p * ((p : ℝ) ^ t - 1)⁻¹) (𝓝[>] 0) atTop :=
    hinv.const_mul_atTop hlog
  refine tendsto_atTop_mono' (𝓝[>] 0) (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_) hmul
  dsimp only
  rw [deriv_geomPressureReal p ht, neg_mul, neg_neg]
  have hpt : 1 ≤ (p : ℝ) ^ t := (Real.one_lt_rpow hp1 ht).le
  have hsub : 0 < (p : ℝ) ^ t - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (inv_pos.mpr hsub).le hpt) hlog.le

/-- Strict global minimization of $t \mapsto P(-t \log \psi) + t \alpha$ on $(0, \infty)$ at
`legendreTemp p α` for $\alpha > \log p$. -/
theorem geomPressureReal_add_mul_gt_of_ne_legendreTemp {α : ℝ} (hα : Real.log p < α)
    {t : ℝ} (ht : 0 < t) (hne : t ≠ legendreTemp p α) :
    geomPressureReal p (legendreTemp p α) + legendreTemp p α * α <
      geomPressureReal p t + t * α := by
  set t₀ := legendreTemp p α
  have ht₀ : 0 < t₀ := legendreTemp_pos p hα
  let g : ℝ → ℝ := fun s ↦ geomPressureReal p s + s * α
  have hg_deriv {s : ℝ} (hs : 0 < s) :
      HasDerivAt g (deriv (geomPressureReal p) s + α) s := by
    have hd1 := hasDerivAt_geomPressureReal p hs
    rw [← deriv_geomPressureReal p hs] at hd1
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * α) α s := by simpa using (hasDerivAt_id s).mul_const α
    exact hd1.add hd2
  have hd0 : deriv (geomPressureReal p) t₀ + α = 0 := by
    linarith [neg_deriv_geomPressureReal_legendreTemp p hα]
  have hmono := strictMonoOn_deriv_geomPressureReal p
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ deriv (geomPressureReal p) s + α) hlt
      (fun s hs ↦ (hg_deriv (ht.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg_deriv (ht.trans hs.1))
    have hc_pos : 0 < c := ht.trans hc.1
    have hneg : deriv (geomPressureReal p) c + α < 0 := by linarith [hmono hc_pos ht₀ hc.2]
    have hdiff : 0 < t₀ - t := sub_pos.mpr hlt
    have heq := (eq_div_iff hdiff.ne').mp hslope
    have hprod : (deriv (geomPressureReal p) c + α) * (t₀ - t) < 0 :=
      mul_neg_of_neg_of_pos hneg hdiff
    dsimp only [g] at heq
    linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ deriv (geomPressureReal p) s + α) hgt
      (fun s hs ↦ (hg_deriv (ht₀.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg_deriv (ht₀.trans hs.1))
    have hc_pos : 0 < c := ht₀.trans hc.1
    have hpos : 0 < deriv (geomPressureReal p) c + α := by linarith [hmono ht₀ hc_pos hc.1]
    have hdiff : 0 < t - t₀ := sub_pos.mpr hgt
    have heq := (eq_div_iff hdiff.ne').mp hslope
    have hprod : 0 < (deriv (geomPressureReal p) c + α) * (t - t₀) := mul_pos hpos hdiff
    dsimp only [g] at heq
    linarith

/-- Global minimization inequality $P(-t_\alpha \log \psi) + t_\alpha \alpha \le
P(-t \log \psi) + t \alpha$ on $(0, \infty)$ for $\alpha > \log p$. -/
theorem geomPressureReal_add_mul_ge_at_legendreTemp {α : ℝ} (hα : Real.log p < α)
    {t : ℝ} (ht : 0 < t) :
    geomPressureReal p (legendreTemp p α) + legendreTemp p α * α ≤
      geomPressureReal p t + t * α := by
  rcases eq_or_ne t (legendreTemp p α) with rfl | hne
  · exact le_rfl
  · exact (geomPressureReal_add_mul_gt_of_ne_legendreTemp p hα ht hne).le

/-- Strict lower bound $\log(p - 1) < P(-t \log \psi) + t \alpha$ for all $\alpha \ge \log p$ and
$t > 0$. -/
theorem log_sub_one_lt_geomPressureReal_add_mul {α : ℝ} (hα : Real.log p ≤ α)
    {t : ℝ} (ht : 0 < t) :
    Real.log ((p : ℝ) - 1) < geomPressureReal p t + t * α := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_sub : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hpt : 1 < (p : ℝ) ^ t := Real.one_lt_rpow hp1 ht
  have hden : 0 < (p : ℝ) ^ t - 1 := sub_pos.mpr hpt
  have hquot : 1 < (p : ℝ) ^ t / ((p : ℝ) ^ t - 1) := (one_lt_div hden).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) := Real.log_pos hquot
  have hid : geomPressureReal p t + t * Real.log p =
      Real.log ((p : ℝ) - 1) + Real.log ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) := by
    rw [geomPressureReal_def, Real.log_div hp_sub.ne' hden.ne',
      Real.log_div (Real.rpow_pos_of_pos hp0 t).ne' hden.ne', Real.log_rpow hp0]
    ring
  have hmul : t * Real.log p ≤ t * α := mul_le_mul_of_nonneg_left hα ht.le
  linarith

/-- Boundedness below of $\{P(-t \log \psi) + t \alpha : t > 0\}$ for $\alpha \ge \log p$. -/
theorem bddBelow_image_Ioi_geomPressureReal_add_mul {α : ℝ} (hα : Real.log p ≤ α) :
    BddBelow ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) :=
  ⟨Real.log ((p : ℝ) - 1), by
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    exact (log_sub_one_lt_geomPressureReal_add_mul p hα ht).le⟩

/-- Asymptotic limit $\lim_{t \to +\infty} (P(-t \log \psi) + t \log p) = \log(p - 1)$. -/
theorem tendsto_geomPressureReal_add_log_atTop :
    Tendsto (fun t : ℝ ↦ geomPressureReal p t + t * Real.log p) atTop
      (𝓝 (Real.log ((p : ℝ) - 1))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_sub : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hlog : 0 < Real.log p := Real.log_pos hp1
  have ht1 : Tendsto (fun t : ℝ ↦ (p : ℝ) ^ (-t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t * Real.log p))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
        Filter.Tendsto.atTop_mul_const hlog tendsto_id
    exact hexp.congr fun t ↦ by rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  have hsub1 : Tendsto (fun t : ℝ ↦ 1 - (p : ℝ) ^ (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ht1
  have hlog0 : Tendsto (fun t : ℝ ↦ Real.log (1 - (p : ℝ) ^ (-t))) atTop (𝓝 0) := by
    simpa using hsub1.log one_ne_zero
  have hlim : Tendsto (fun t : ℝ ↦ Real.log ((p : ℝ) - 1) - Real.log (1 - (p : ℝ) ^ (-t)))
      atTop (𝓝 (Real.log ((p : ℝ) - 1) - 0)) := tendsto_const_nhds.sub hlog0
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hden : 0 < (p : ℝ) ^ t - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht)
  have hneg_lt : (p : ℝ) ^ (-t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ht)
  have hden2 : 0 < 1 - (p : ℝ) ^ (-t) := sub_pos.mpr hneg_lt
  have hprod : (p : ℝ) ^ t * (1 - (p : ℝ) ^ (-t)) = (p : ℝ) ^ t - 1 := by
    rw [mul_sub, mul_one, ← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero]
  rw [geomPressureReal_def, Real.log_div hp_sub.ne' hden.ne', ← hprod,
    Real.log_mul (Real.rpow_pos_of_pos hp0 t).ne' hden2.ne', Real.log_rpow hp0]
  ring

/-- For $\alpha > \log p$, $\inf \{P(-t \log \psi) + t \alpha : t > 0\} =
P(-t_\alpha \log \psi) + t_\alpha \alpha$. -/
theorem sInf_Ioi_geomPressureReal_add_mul_of_gt {α : ℝ} (hα : Real.log p < α) :
    sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) =
      geomPressureReal p (legendreTemp p α) + legendreTemp p α * α := by
  refine le_antisymm ?_ ?_
  · exact csInf_le (bddBelow_image_Ioi_geomPressureReal_add_mul p hα.le)
      ⟨legendreTemp p α, legendreTemp_pos p hα, rfl⟩
  · refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    exact geomPressureReal_add_mul_ge_at_legendreTemp p hα ht

/-- At the boundary $\alpha = \log p$,
$\inf \{P(-t \log \psi) + t \log p : t > 0\} = \log(p - 1)$. -/
theorem sInf_Ioi_geomPressureReal_add_mul_at_log :
    sInf ((fun t : ℝ ↦ geomPressureReal p t + t * Real.log p) '' Set.Ioi 0) =
      Real.log ((p : ℝ) - 1) := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨t, ht_pos, ht_lt⟩ := (((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_geomPressureReal_add_log_atTop p).eventually
        (Iio_mem_nhds (lt_add_of_pos_right _ hε))))).exists
    exact (csInf_le (bddBelow_image_Ioi_geomPressureReal_add_mul p le_rfl)
      ⟨t, ht_pos, rfl⟩).trans ht_lt.le
  · refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    exact (log_sub_one_lt_geomPressureReal_add_mul p le_rfl ht).le

end UnboundedLegendreTemp

end Papers.arxiv_2601_05915
