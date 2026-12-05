module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Simone Warzel, "Lower
   bound on the mixing time of $p$-spin glasses", arXiv:2605.14681,
   https://arxiv.org/abs/2605.14681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14681.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cutoff-Temperature Asymptotics and Coefficient Correction

Asymptotic behavior of the finite-$p$ cutoff inverse temperature `goodEventCutoffBeta` and the
asymptotic prefactor `cutoffConst`, strict infimum lower bound $(2\beta_c)^{-1} <
C_{\varepsilon,\delta}$ showing the infimum $(2\beta_c)^{-1}$ is unattained on the open feasible
parameter set, exact first-order asymptotics along $\delta = (6\varepsilon)^{1/3}$, refutation of
the printed coefficient `1` in `main.tex:489`, and the sharp repaired upper bound with coefficient
`3` (`arXiv:2605.14681`, Kouraich–Warzel), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14681.tendsto_goodEventCutoffBeta_div`:
  asymptotic limit
  $\beta_{\mathrm{cutoff}}(\varepsilon, \delta, p) / (\ln p / p) \to C_{\varepsilon,\delta}$.
- `Papers.arxiv_2605_14681.lt_artanh_of_mem_Ioo`,
  `Papers.arxiv_2605_14681.artanh_le_add_cube`:
  strict lower and cubic upper bounds on $\mathrm{artanh}$.
- `Papers.arxiv_2605_14681.inv_two_mul_criticalBeta_lt_cutoffConst`,
  `Papers.arxiv_2605_14681.sInf_cutoffConst_eq`,
  `Papers.arxiv_2605_14681.not_exists_cutoffConst_eq_sInf`:
  strict inequality $(2\beta_c)^{-1} < C_{\varepsilon,\delta}$, infimum equality
  $\inf C_{\varepsilon,\delta} = (2\beta_c)^{-1}$, and non-attainment of the minimum.
- `Papers.arxiv_2605_14681.tendsto_cutoffConst_rpow_third_nhdsWithin`,
  `Papers.arxiv_2605_14681.tendsto_cutoffConst_sub_div_rpow_third_nhdsWithin`,
  `Papers.arxiv_2605_14681.not_cutoffConst_rpow_third_le_one_coeff`,
  `Papers.arxiv_2605_14681.eventually_cutoffConst_rpow_third_le`:
  limit $(2\beta_c)^{-1}$ and exact first-order coefficient `3` along
  $\delta = (6\varepsilon)^{1/3}$, disproving coefficient `1` in `main.tex:489`.

## Source correspondence

In `main.tex` (`arXiv:2605.14681`, Section 2.3, lines 469–490):
- `main.tex:471`: `tendsto_goodEventCutoffBeta_div`.
- `main.tex:474-479`: `lt_artanh_of_mem_Ioo`, `inv_two_mul_criticalBeta_lt_cutoffConst`.
- `main.tex:480-490`: `artanh_le_add_cube`, `tendsto_cutoffConst_rpow_third_nhdsWithin`,
  `sInf_cutoffConst_eq`, `not_exists_cutoffConst_eq_sInf`,
  `tendsto_cutoffConst_sub_div_rpow_third_nhdsWithin`, `not_cutoffConst_rpow_third_le_one_coeff`,
  `eventually_cutoffConst_rpow_third_le`.

## Formalization Notes

- **Non-attainment of the minimum and first-order coefficient in `main.tex:480-490`**:
  On the open feasible parameter domain $\varepsilon, \delta \in (0, 1)$ with
  $x_{\varepsilon,\delta} < 1$, $(2\beta_c)^{-1} < C_{\varepsilon,\delta}$ holds strictly
  (`inv_two_mul_criticalBeta_lt_cutoffConst`), so the infimum $(2\beta_c)^{-1}$
  (`sInf_cutoffConst_eq`) is not attained as a minimum (`not_exists_cutoffConst_eq_sInf`).
  Furthermore, evaluating $C_{\varepsilon,\delta}$ at $\delta = (6\varepsilon)^{1/3}$ yields
  $(2\beta_c)^{-1}(1 + 3((3/4)\varepsilon)^{1/3} + O(\varepsilon^{2/3}))$ rather than
  coefficient $1$, because
  $(1 - \delta)^{-1} = 1 + 2((3/4)\varepsilon)^{1/3} + O(\varepsilon^{2/3})$ also contributes at
  order $\varepsilon^{1/3}$ (`tendsto_cutoffConst_sub_div_rpow_third_nhdsWithin`,
  `not_cutoffConst_rpow_third_le_one_coeff`, `eventually_cutoffConst_rpow_third_le`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14681

open Filter
open scoped Topology

section CutoffAsymptotics

/-- Asymptotic cutoff prefactor (`main.tex:471`): for $\varepsilon, \delta \in (0, 1)$ with
$x_{\varepsilon,\delta} < 1$,
$\lim_{p \to \infty} \frac{\beta_{\mathrm{cutoff}}(\varepsilon, \delta, p)}{\ln p / p}
= C_{\varepsilon,\delta}$. -/
theorem tendsto_goodEventCutoffBeta_div {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ∈ Set.Ioo 0 1) (hx1 : paramX ε δ < 1) :
    Tendsto (fun p : ℕ ↦ goodEventCutoffBeta ε δ p / (Real.log (p : ℝ) / (p : ℝ)))
      atTop (𝓝 (cutoffConst ε δ)) := by
  have hx0 : 0 < paramX ε δ := paramX_pos hε.1 hε.2 hδ.1.ne'
  let a : ℝ := Real.artanh (paramX ε δ)
  have ha_pos : 0 < a := Real.artanh_pos ⟨hx0, hx1⟩
  have hlogp_atTop : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto (fun p : ℕ ↦ Real.log a / Real.log (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogp_atTop
  have hrem_bd : ∀ᶠ p : ℕ in atTop,
      0 ≤ -((p : ℝ) * (1 - a / (p : ℝ)) * Real.log (1 - a / (p : ℝ))) ∧
        -((p : ℝ) * (1 - a / (p : ℝ)) * Real.log (1 - a / (p : ℝ))) ≤ a := by
    filter_upwards [eventually_ge_atTop (Nat.ceil a + 1)] with p hp
    have hp_gt : a < (p : ℝ) := (Nat.le_ceil a).trans_lt (by exact_mod_cast (by omega : _ < p))
    have hp_pos : (0 : ℝ) < p := lt_trans ha_pos hp_gt
    have hr_lt1 : a / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hp_gt
    have hr_pos : 0 < a / (p : ℝ) := div_pos ha_pos hp_pos
    have h1mr_pos : 0 < 1 - a / (p : ℝ) := sub_pos.mpr hr_lt1
    have hlog_le0 : Real.log (1 - a / (p : ℝ)) ≤ 0 :=
      Real.log_nonpos h1mr_pos.le (by linarith)
    have hinv_pos : 0 < (1 - a / (p : ℝ))⁻¹ := inv_pos.mpr h1mr_pos
    have hneg_log : -Real.log (1 - a / (p : ℝ)) ≤ (a / (p : ℝ)) / (1 - a / (p : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos hinv_pos
      rw [Real.log_inv] at h1
      have hrew : (1 - a / (p : ℝ))⁻¹ - 1 = (a / (p : ℝ)) / (1 - a / (p : ℝ)) := by
        field_simp [h1mr_pos.ne']
        ring
      linarith
    refine ⟨?_, ?_⟩
    · exact neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp_pos.le h1mr_pos.le) hlog_le0)
    · calc -((p : ℝ) * (1 - a / (p : ℝ)) * Real.log (1 - a / (p : ℝ)))
          = (p : ℝ) * (1 - a / (p : ℝ)) * (-Real.log (1 - a / (p : ℝ))) := by ring
        _ ≤ (p : ℝ) * (1 - a / (p : ℝ)) * ((a / (p : ℝ)) / (1 - a / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hneg_log (by positivity)
        _ = a := by field_simp [hp_pos.ne', h1mr_pos.ne']
  have hterm2 : Tendsto (fun p : ℕ ↦
      -((p : ℝ) * (1 - a / (p : ℝ)) * Real.log (1 - a / (p : ℝ))) / (a * Real.log (p : ℝ)))
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun p : ℕ ↦ a / (a * Real.log (p : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hlogp_atTop.const_mul_atTop ha_pos)
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 2, hrem_bd] with p hp2 ⟨hlo, _⟩
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      exact div_nonneg hlo (by positivity)
    · filter_upwards [eventually_ge_atTop 2, hrem_bd] with p hp2 ⟨_, hhi⟩
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      exact div_le_div_of_nonneg_right hhi (by positivity)
  have hratio : Tendsto (fun p : ℕ ↦
      cutoffConst ε δ * (1 - Real.log a / Real.log (p : ℝ) +
        -((p : ℝ) * (1 - a / (p : ℝ)) * Real.log (1 - a / (p : ℝ))) / (a * Real.log (p : ℝ))))
      atTop (𝓝 (cutoffConst ε δ)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hterm1).add hterm2
    simpa using h1.const_mul (cutoffConst ε δ)
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil a + 1))] with p hp
  have hp2 : 2 ≤ p := le_trans (le_max_left _ _) hp
  have hp_nat : Nat.ceil a + 1 ≤ p := le_trans (le_max_right _ _) hp
  have hp_gt : a < (p : ℝ) :=
    (Nat.le_ceil a).trans_lt (by exact_mod_cast (by omega : Nat.ceil a < p))
  have hp_pos : (0 : ℝ) < p := lt_trans ha_pos hp_gt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have h1mε : 1 - ε ≠ 0 := (sub_pos.mpr hε.2).ne'
  have h1mδ : 1 - δ ≠ 0 := (sub_pos.mpr hδ.2).ne'
  have hβc : criticalBeta ≠ 0 := criticalBeta_pos.ne'
  have hr_eq : paramRadius ε δ p = a / (p : ℝ) := rfl
  rw [goodEventCutoffBeta_def, cutoffConst_def, hr_eq,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp_rw [Real.negMulLog_def]
  rw [Real.log_div ha_pos.ne' hp_pos.ne']
  field_simp [hp_pos.ne', hlogp.ne', ha_pos.ne', hx0.ne', h1mε, h1mδ, hβc]
  ring

/-- Strict hyperbolic-tangent lower bound: $x < \mathrm{artanh}(x)$ for all $x \in (0, 1)$. -/
theorem lt_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : x < Real.artanh x := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 := (Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id' t).const_add 1)
    have hd2 := (Real.hasDerivAt_log ht2).comp t ((hasDerivAt_id' t).const_sub 1)
    refine ((hd1.fun_sub hd2).sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv ?_
    have ht3 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [ht1, ht2, ht3]
    ring
  have hg_cont : ContinuousOn g (Set.Ico 0 1) := by
    dsimp only [g]
    refine (ContinuousOn.sub ?_ ?_).sub (continuousOn_const.mul continuousOn_id)
    · exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun t ht ↦ ne_of_gt (by linarith [ht.1])
    · exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ ne_of_gt (by linarith [ht.2])
  have hg_mono : StrictMonoOn g (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hg_cont ?_
    intro t ht
    rw [interior_Ico] at ht
    rw [(hg_deriv t ht).deriv]
    have ht1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ht0 : 0 < t := ht.1
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 < g x := hg0 ▸ hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hart : Real.artanh x = (1 / 2 : ℝ) * (Real.log (1 + x) - Real.log (1 - x)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith [hx.1], hx.2.le⟩,
      Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  rw [hart]
  dsimp only [g] at hgx
  linarith

/-- Cubic upper bound on $\mathrm{artanh}(x)$ for $x \in [0, 1/2]$:
$\mathrm{artanh}(x) \le x + x^3$. -/
theorem artanh_le_add_cube {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.artanh x ≤ x + x ^ 3 := by
  let h : ℝ → ℝ := fun t ↦ 2 * t + 2 * t ^ 3 - (Real.log (1 + t) - Real.log (1 - t))
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt h (2 * t ^ 2 * (2 - 3 * t ^ 2) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 := (Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id' t).const_add 1)
    have hd2 := (Real.hasDerivAt_log ht2).comp t ((hasDerivAt_id' t).const_sub 1)
    have hpoly : HasDerivAt (fun u : ℝ ↦ 2 * u + 2 * u ^ 3) (2 + 6 * t ^ 2) t := by
      have hp := ((hasDerivAt_id' t).const_mul 2).add ((hasDerivAt_pow 3 t).const_mul 2)
      refine hp.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    refine (hpoly.sub (hd1.fun_sub hd2)).congr_deriv ?_
    have ht3 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [ht1, ht2, ht3]
    ring
  have hh_cont : ContinuousOn h (Set.Icc 0 (1 / 2)) := by
    dsimp only [h]
    refine ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (continuousOn_pow 3))).sub (ContinuousOn.sub ?_ ?_)
    · exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun t ht ↦ ne_of_gt (by linarith [ht.1])
    · exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ ne_of_gt (by linarith [ht.2])
  have hh_mono : MonotoneOn h (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hh_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hh_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t ht).deriv]
      have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h2 : 0 ≤ 2 - 3 * t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_nonneg (mul_nonneg (by positivity) h2) h1.le
  have hh0 : h 0 = 0 := by simp [h]
  have hhx : 0 ≤ h x := hh0 ▸ hh_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hart : Real.artanh x = (1 / 2 : ℝ) * (Real.log (1 + x) - Real.log (1 - x)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩,
      Real.log_div (by linarith) (by linarith)]
  rw [hart]
  dsimp only [h] at hhx
  linarith

/-- Strict lower bound (`main.tex:479, 485`): for all feasible parameters
$\varepsilon, \delta \in (0, 1)$ with $x_{\varepsilon,\delta} < 1$,
$\frac{1}{2 \beta_c} < C_{\varepsilon,\delta}$ strictly. -/
theorem inv_two_mul_criticalBeta_lt_cutoffConst {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ∈ Set.Ioo 0 1) (hx1 : paramX ε δ < 1) :
    (2 * criticalBeta)⁻¹ < cutoffConst ε δ := by
  have hx0 : 0 < paramX ε δ := paramX_pos hε.1 hε.2 hδ.1.ne'
  have hart := lt_artanh_of_mem_Ioo ⟨hx0, hx1⟩
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hprod_lt1 : (1 - ε) * (1 - δ) < 1 := by nlinarith [hε.1, hδ.1]
  have hβc : 0 < criticalBeta := criticalBeta_pos
  have hart_pos : 0 < Real.artanh (paramX ε δ) := Real.artanh_pos ⟨hx0, hx1⟩
  have hnum_gt : paramX ε δ < Real.artanh (paramX ε δ) * (1 + paramX ε δ) := by nlinarith
  have hden_pos : 0 < 2 * criticalBeta * (1 - ε) * (1 - δ) * paramX ε δ := by positivity
  have hden_lt : 2 * criticalBeta * (1 - ε) * (1 - δ) * paramX ε δ <
      2 * criticalBeta * paramX ε δ := by
    have hmul := mul_lt_mul_of_pos_left hprod_lt1 (by positivity : 0 < 2 * criticalBeta)
    nlinarith [mul_lt_mul_of_pos_right hmul hx0]
  have h1 : (2 * criticalBeta)⁻¹ <
      (Real.artanh (paramX ε δ) * (1 + paramX ε δ)) / (2 * criticalBeta * paramX ε δ) := by
    rw [← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hnum_gt]
  have h2 : (Real.artanh (paramX ε δ) * (1 + paramX ε δ)) / (2 * criticalBeta * paramX ε δ) <
      cutoffConst ε δ := by
    rw [cutoffConst_def]
    exact div_lt_div_of_pos_left (mul_pos hart_pos (by positivity)) hden_pos hden_lt
  exact h1.trans h2

private lemma third_param_identities {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≠ 1) :
    let t := ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)
    (6 * ε) ^ ((1 : ℝ) / 3) = 2 * t ∧
      t ^ 3 = (3 / 4 : ℝ) * ε ∧
      paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) = t / (1 - ε) ^ 2 := by
  intro t
  have ht_cube : t ^ 3 = (3 / 4 : ℝ) * ε := by
    dsimp only [t]
    rw [← Real.rpow_natCast (((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have h2_cube : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul zero_le_two]
    norm_num
  have hδ_eq : (6 * ε) ^ ((1 : ℝ) / 3) = 2 * t := by
    dsimp only [t]
    rw [show (6 * ε : ℝ) = 8 * ((3 / 4 : ℝ) * ε) by ring,
      Real.mul_rpow (by norm_num) (by positivity), h2_cube]
  have hx_eq : paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) = t / (1 - ε) ^ 2 := by
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have h1mε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.symm
    rw [paramX_def, hδ_eq, show (2 * t) ^ 2 = 4 * t ^ 2 by ring]
    have hnum : 3 * ε = t * (4 * t ^ 2) := by linarith [ht_cube]
    rw [hnum]
    field_simp [ht_pos.ne', h1mε]
  exact ⟨hδ_eq, ht_cube, hx_eq⟩

private lemma tendsto_rpow_third_nhdsWithin :
    Tendsto (fun ε : ℝ ↦ ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun ε : ℝ ↦ (3 / 4 : ℝ) * ε) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (3 / 4 : ℝ) * ε) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    simpa [mul_zero] using h0
  have hcomp : Tendsto (fun y : ℝ ↦ y ^ ((1 : ℝ) / 3)) (𝓝 0) (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 3))) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)).continuousAt.tendsto
  rw [Real.zero_rpow (by norm_num)] at hcomp
  exact hcomp.comp hmul

private lemma rpow_third_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    let δ := (6 * ε) ^ ((1 : ℝ) / 3)
    ε ∈ Set.Ioo (0 : ℝ) 1 ∧ δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      paramX ε δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  intro δ
  obtain ⟨hδ_eq, ht_cube, hx_eq⟩ := third_param_identities hε0 (by linarith)
  let t : ℝ := ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht3 : t ^ 3 = (3 / 4 : ℝ) * ε := ht_cube
  have ht_lt : t < 1 / 4 := by
    by_contra hge
    push Not at hge
    have hc : (1 / 64 : ℝ) ≤ t ^ 3 :=
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hge 3).trans_eq' (by norm_num)
    rw [ht3] at hc
    linarith [hc, hε1]
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [hδ_eq]; positivity
  have hδ_lt : δ < 1 / 2 := by dsimp only [δ]; rw [hδ_eq]; linarith
  have h1mε : (99 / 100 : ℝ) ≤ 1 - ε := by linarith
  have hx_pos : 0 < paramX ε δ := by rw [hx_eq]; positivity
  have hx_lt : paramX ε δ < 1 / 2 := by
    rw [hx_eq, div_lt_iff₀ (by nlinarith)]
    nlinarith
  exact ⟨⟨hε0, by linarith⟩, ⟨hδ_pos, hδ_lt⟩, ⟨hx_pos, hx_lt⟩⟩

/-- Cutoff-constant convergence (`main.tex:489`): along $\delta(\varepsilon) =
(6\varepsilon)^{1/3}$, $\lim_{\varepsilon \to 0^+} C_{\varepsilon, \delta(\varepsilon)} =
\frac{1}{2 \beta_c}$. -/
theorem tendsto_cutoffConst_rpow_third_nhdsWithin :
    Tendsto (fun ε : ℝ ↦ cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)))
      (𝓝[>] 0) (𝓝 (2 * criticalBeta)⁻¹) := by
  let t : ℝ → ℝ := fun ε ↦ ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)
  have ht_lim : Tendsto t (𝓝[>] 0) (𝓝 0) := tendsto_rpow_third_nhdsWithin
  have hx_lim : Tendsto (fun ε ↦ paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ ↦ t ε / (1 - ε) ^ 2) (𝓝[>] 0) (𝓝 (0 / (1 - 0) ^ 2)) :=
      ht_lim.div (((tendsto_const_nhds.sub tendsto_id).pow 2).mono_left nhdsWithin_le_nhds)
        (by norm_num)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (third_param_identities hε.1 (by linarith [hε.2])).2.2.symm
  have hart_ratio : Tendsto (fun ε ↦ Real.artanh (paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
      paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) (𝓝[>] 0) (𝓝 1) := by
    have hup : Tendsto (fun ε ↦ 1 + paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hx_lim.pow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
      have hmem := (rpow_third_mem_Ioo hε.1 hε.2.le).2.2
      exact (le_div_iff₀ hmem.1).mpr
        (by simpa using (lt_artanh_of_mem_Ioo ⟨hmem.1, by linarith [hmem.2]⟩).le)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
      have hmem := (rpow_third_mem_Ioo hε.1 hε.2.le).2.2
      have hb := artanh_le_add_cube hmem.1.le hmem.2.le
      rw [div_le_iff₀ hmem.1]
      nlinarith
  have hδ_lim : Tendsto (fun ε : ℝ ↦ (6 * ε) ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
    have h2t := ht_lim.const_mul 2
    rw [mul_zero] at h2t
    refine h2t.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (third_param_identities hε.1 (by linarith [hε.2])).1.symm
  have hfac_lim : Tendsto (fun ε : ℝ ↦ (1 + paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
      ((1 - ε) * (1 - (6 * ε) ^ ((1 : ℝ) / 3)))) (𝓝[>] 0) (𝓝 1) := by
    have hden : Tendsto (fun ε : ℝ ↦ (1 - ε) * (1 - (6 * ε) ^ ((1 : ℝ) / 3)))
        (𝓝[>] 0) (𝓝 ((1 - 0) * (1 - 0))) :=
      ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds).mul
        (tendsto_const_nhds.sub hδ_lim)
    norm_num at hden
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).add hx_lim
    exact (hnum.div hden one_ne_zero).trans_eq (by simp)
  have hprod := (tendsto_const_nhds (x := (2 * criticalBeta)⁻¹)).mul (hart_ratio.mul hfac_lim)
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
  have hmem := (rpow_third_mem_Ioo hε.1 hε.2.le).2.2
  have hβc : criticalBeta ≠ 0 := criticalBeta_pos.ne'
  rw [cutoffConst_def]
  field_simp [hβc, hmem.1.ne']

/-- Exact infimum (`main.tex:485`): over the open feasible parameter set
$\{\varepsilon, \delta \in (0, 1) \mid x_{\varepsilon,\delta} < 1\}$, the infimum of
$C_{\varepsilon,\delta}$ equals $(2\beta_c)^{-1}$. -/
theorem sInf_cutoffConst_eq :
    sInf {c : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      paramX ε δ < 1 ∧ c = cutoffConst ε δ} = (2 * criticalBeta)⁻¹ := by
  let S : Set ℝ := {c : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
    paramX ε δ < 1 ∧ c = cutoffConst ε δ}
  have hne : S.Nonempty := by
    refine ⟨cutoffConst (1 / 100) ((6 * (1 / 100)) ^ ((1 : ℝ) / 3)),
      1 / 100, ?_, (6 * (1 / 100)) ^ ((1 : ℝ) / 3), ?_, ?_, rfl⟩
    · norm_num
    · have hmem := (rpow_third_mem_Ioo (by norm_num : (0 : ℝ) < 1 / 100) le_rfl).2.1
      exact ⟨hmem.1, by linarith [hmem.2]⟩
    · have hmem := (rpow_third_mem_Ioo (by norm_num : (0 : ℝ) < 1 / 100) le_rfl).2.2
      linarith [hmem.2]
  have hlb : (2 * criticalBeta)⁻¹ ≤ sInf S := by
    refine le_csInf hne ?_
    rintro _ ⟨ε, hε, δ, hδ, hx1, rfl⟩
    exact (inv_two_mul_criticalBeta_lt_cutoffConst hε hδ hx1).le
  have hub : sInf S ≤ (2 * criticalBeta)⁻¹ := by
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)) <
        (2 * criticalBeta)⁻¹ + r :=
      tendsto_cutoffConst_rpow_third_nhdsWithin.eventually
        (gt_mem_nhds (by linarith : (2 * criticalBeta)⁻¹ < (2 * criticalBeta)⁻¹ + r))
    have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (1 / 100) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)
    obtain ⟨ε, hε_mem, hlt⟩ := (hev2.and hev1).exists
    have hmem := rpow_third_mem_Ioo hε_mem.1 hε_mem.2.le
    have hmemS : cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)) ∈ S :=
      ⟨ε, hmem.1, (6 * ε) ^ ((1 : ℝ) / 3), ⟨hmem.2.1.1, by linarith [hmem.2.1.2]⟩,
        by linarith [hmem.2.2.2], rfl⟩
    have hbdd : BddBelow S :=
      ⟨(2 * criticalBeta)⁻¹, fun c hc ↦ by
        rcases hc with ⟨ε', hε', δ', hδ', hx1', rfl⟩
        exact (inv_two_mul_criticalBeta_lt_cutoffConst hε' hδ' hx1').le⟩
    exact (csInf_le hbdd hmemS).trans hlt.le
  exact le_antisymm hub hlb

/-- Non-attainment of the minimum (`main.tex:487`): no open feasible parameter pair
$(\varepsilon, \delta)$ attains `sInf_cutoffConst_eq` $= (2\beta_c)^{-1}$. -/
theorem not_exists_cutoffConst_eq_sInf :
    ¬ ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      paramX ε δ < 1 ∧ cutoffConst ε δ = (2 * criticalBeta)⁻¹ := by
  rintro ⟨ε, hε, δ, hδ, hx1, heq⟩
  linarith [inv_two_mul_criticalBeta_lt_cutoffConst hε hδ hx1]

/-- Exact first-order asymptotics (`main.tex:489`, correcting the coefficient from `1` to `3`):
$\lim_{\varepsilon \to 0^+} \frac{C_{\varepsilon, (6\varepsilon)^{1/3}} - (2\beta_c)^{-1}}
{(2\beta_c)^{-1} ((3/4)\varepsilon)^{1/3}} = 3$. -/
theorem tendsto_cutoffConst_sub_div_rpow_third_nhdsWithin :
    Tendsto (fun ε : ℝ ↦
      (cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)) - (2 * criticalBeta)⁻¹) /
        ((2 * criticalBeta)⁻¹ * ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)))
      (𝓝[>] 0) (𝓝 3) := by
  let t : ℝ → ℝ := fun ε ↦ ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)
  have ht_lim : Tendsto t (𝓝[>] 0) (𝓝 0) := tendsto_rpow_third_nhdsWithin
  have hx_lim : Tendsto (fun ε ↦ paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ ↦ t ε / (1 - ε) ^ 2) (𝓝[>] 0) (𝓝 (0 / (1 - 0) ^ 2)) :=
      ht_lim.div (((tendsto_const_nhds.sub tendsto_id).pow 2).mono_left nhdsWithin_le_nhds)
        (by norm_num)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (third_param_identities hε.1 (by linarith [hε.2])).2.2.symm
  have hart_ratio : Tendsto (fun ε ↦ Real.artanh (paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
      paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) (𝓝[>] 0) (𝓝 1) := by
    have hup : Tendsto (fun ε ↦ 1 + paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hx_lim.pow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
      have hmem := (rpow_third_mem_Ioo hε.1 hε.2.le).2.2
      exact (le_div_iff₀ hmem.1).mpr
        (by simpa using (lt_artanh_of_mem_Ioo ⟨hmem.1, by linarith [hmem.2]⟩).le)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
      have hmem := (rpow_third_mem_Ioo hε.1 hε.2.le).2.2
      have hb := artanh_le_add_cube hmem.1.le hmem.2.le
      rw [div_le_iff₀ hmem.1]
      nlinarith
  have hart_err : Tendsto (fun ε ↦
      (Real.artanh (paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
        paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) - 1) / t ε) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun ε ↦ t ε / (1 - ε) ^ 4) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ ↦ t ε / (1 - ε) ^ 4) (𝓝[>] 0) (𝓝 (0 / (1 - 0) ^ 4)) :=
        ht_lim.div
          ((((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).pow 4).mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ))))
          (by norm_num)
      norm_num at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
      have hmem := (rpow_third_mem_Ioo hε.1 hε.2.le).2.2
      have ht_pos : 0 < t ε := Real.rpow_pos_of_pos (by positivity [hε.1]) _
      have h1 : 1 ≤ Real.artanh (paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
          paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) :=
        (le_div_iff₀ hmem.1).mpr
          (by simpa using (lt_artanh_of_mem_Ioo ⟨hmem.1, by linarith [hmem.2]⟩).le)
      exact div_nonneg (sub_nonneg.mpr h1) ht_pos.le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
      have hmem := (rpow_third_mem_Ioo hε.1 hε.2.le).2.2
      have ht_pos : 0 < t ε := Real.rpow_pos_of_pos (by positivity [hε.1]) _
      have hb := artanh_le_add_cube hmem.1.le hmem.2.le
      have hle : Real.artanh (paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
          paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) - 1 ≤
          paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) ^ 2 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hmem.1]
        nlinarith
      have hx_eq := (third_param_identities hε.1 (by linarith [hε.2])).2.2
      have hpow4 : paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) ^ 2 / t ε = t ε / (1 - ε) ^ 4 := by
        rw [hx_eq, div_pow, div_div, show ((1 - ε) ^ 2) ^ 2 * t ε = t ε * (1 - ε) ^ 4 by ring,
          sq, mul_div_mul_left _ _ ht_pos.ne']
      exact (div_le_div_of_nonneg_right hle ht_pos.le).trans_eq hpow4
  have hrat_lim : Tendsto (fun ε : ℝ ↦
      (1 / (1 - ε) ^ 2 + 2 + (4 / 3 : ℝ) * t ε ^ 2 * (1 - 2 * t ε)) /
        ((1 - ε) * (1 - 2 * t ε))) (𝓝[>] 0) (𝓝 3) := by
    have hnum : Tendsto (fun ε : ℝ ↦
        1 / (1 - ε) ^ 2 + 2 + (4 / 3 : ℝ) * t ε ^ 2 * (1 - 2 * t ε))
        (𝓝[>] 0) (𝓝 (1 / (1 - (0 : ℝ)) ^ 2 + 2 + (4 / 3 : ℝ) * 0 ^ 2 * (1 - 2 * 0))) :=
      (((tendsto_const_nhds.div (((tendsto_const_nhds.sub tendsto_id).pow 2).mono_left
        nhdsWithin_le_nhds) (by norm_num)).add tendsto_const_nhds).add
        ((tendsto_const_nhds.mul (ht_lim.pow 2)).mul
          (tendsto_const_nhds.sub (ht_lim.const_mul 2))))
    have hden : Tendsto (fun ε : ℝ ↦ (1 - ε) * (1 - 2 * t ε))
        (𝓝[>] 0) (𝓝 ((1 - 0) * (1 - 2 * 0))) :=
      ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds).mul
        (tendsto_const_nhds.sub (ht_lim.const_mul 2))
    have hdiv := hnum.div hden (by norm_num)
    have h0_eq : (1 / (1 - (0 : ℝ)) ^ 2 + 2 + (4 / 3 : ℝ) * 0 ^ 2 * (1 - 2 * 0)) /
        ((1 - 0) * (1 - 2 * 0)) = 3 := by norm_num
    rw [h0_eq] at hdiv
    exact hdiv
  have hcomb : Tendsto (fun ε : ℝ ↦
      (Real.artanh (paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
        paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) *
        ((1 / (1 - ε) ^ 2 + 2 + (4 / 3 : ℝ) * t ε ^ 2 * (1 - 2 * t ε)) /
          ((1 - ε) * (1 - 2 * t ε))) +
      (Real.artanh (paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
        paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) - 1) / t ε) (𝓝[>] 0) (𝓝 3) := by
    have h := (hart_ratio.mul hrat_lim).add hart_err
    simpa using h
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
  obtain ⟨hδ_eq, ht_cube, hx_eq⟩ := third_param_identities hε.1 (by linarith [hε.2])
  have hmem := rpow_third_mem_Ioo hε.1 hε.2.le
  have ht_pos : 0 < t ε := Real.rpow_pos_of_pos (by positivity [hε.1]) _
  have h1mε : 1 - ε ≠ 0 := by linarith [hmem.1.2]
  have h12t : 1 - 2 * t ε ≠ 0 := by linarith [hδ_eq, hmem.2.1.2]
  have hx_pos : 0 < paramX ε ((6 * ε) ^ ((1 : ℝ) / 3)) := hmem.2.2.1
  have hβc : criticalBeta ≠ 0 := criticalBeta_pos.ne'
  have h43ε : (4 / 3 : ℝ) * t ε ^ 3 = ε := by linarith [ht_cube]
  have hnum_eq :
      1 + t ε / (1 - ε) ^ 2 - (1 - ε) * (1 - 2 * t ε) =
        t ε * (1 / (1 - ε) ^ 2 + 2 + (4 / 3 : ℝ) * t ε ^ 2 * (1 - 2 * t ε)) := by
    have hdiff_eq : (1 - 2 * t ε) * ε = (1 - 2 * t ε) * ((4 / 3 : ℝ) * t ε ^ 3) :=
      congrArg ((1 - 2 * t ε) * ·) h43ε.symm
    calc 1 + t ε / (1 - ε) ^ 2 - (1 - ε) * (1 - 2 * t ε)
        = t ε / (1 - ε) ^ 2 + 2 * t ε + (1 - 2 * t ε) * ε := by ring
      _ = t ε / (1 - ε) ^ 2 + 2 * t ε + (1 - 2 * t ε) * ((4 / 3 : ℝ) * t ε ^ 3) := by
          rw [hdiff_eq]
      _ = t ε * (1 / (1 - ε) ^ 2 + 2 + (4 / 3 : ℝ) * t ε ^ 2 * (1 - 2 * t ε)) := by ring
  have hdiff :
      ((1 + paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
          ((1 - ε) * (1 - 2 * t ε)) - 1) / t ε =
        (1 / (1 - ε) ^ 2 + 2 + (4 / 3 : ℝ) * t ε ^ 2 * (1 - 2 * t ε)) /
          ((1 - ε) * (1 - 2 * t ε)) := by
    rw [hx_eq, div_sub_one (mul_ne_zero h1mε h12t), hnum_eq, div_div,
      mul_comm ((1 - ε) * (1 - 2 * t ε)) (t ε), mul_div_mul_left _ _ ht_pos.ne']
  have h1mδ_eq : 1 - (6 * ε) ^ ((1 : ℝ) / 3) = 1 - 2 * t ε := congrArg (1 - ·) hδ_eq
  have hcut_eq : cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)) =
      (2 * criticalBeta)⁻¹ * ((Real.artanh (paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) /
          paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) *
        ((1 + paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))) / ((1 - ε) * (1 - 2 * t ε)))) := by
    rw [cutoffConst_def, h1mδ_eq, ← one_div (2 * criticalBeta), div_mul_div_comm,
      div_mul_div_comm]
    congr 1 <;> ring
  rw [hcut_eq, ← hdiff, ← mul_sub_one,
    mul_div_mul_left _ _ (inv_ne_zero (mul_ne_zero two_ne_zero hβc))]
  ring

/-- Counterexample refuting the coefficient `1` in the upper bound of `main.tex:489`: for every
$M \in \mathbb{R}$ and every $\varepsilon_0 > 0$, there exists a feasible $\varepsilon \in
(0, \min(\varepsilon_0, 1))$ with $\delta = (6 \varepsilon)^{1/3} \in (0, 1)$ and
$x_{\varepsilon,\delta} < 1$ such that
$C_{\varepsilon,\delta} > \frac{1}{2 \beta_c} (1 + ((3/4)\varepsilon)^{1/3} +
M \varepsilon^{2/3})$. -/
theorem not_cutoffConst_rpow_third_le_one_coeff (M : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (min ε₀ 1),
      let δ := (6 * ε) ^ ((1 : ℝ) / 3)
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧ paramX ε δ < 1 ∧
        (2 * criticalBeta)⁻¹ *
            (1 + ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3) + M * ε ^ ((2 : ℝ) / 3)) <
          cutoffConst ε δ := by
  have hlim := tendsto_cutoffConst_sub_div_rpow_third_nhdsWithin
  have hev_gt2 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      2 < (cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)) - (2 * criticalBeta)⁻¹) /
        ((2 * criticalBeta)⁻¹ * ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)) :=
    hlim.eventually (lt_mem_nhds (by norm_num : (2 : ℝ) < 3))
  have h34_pos : (0 : ℝ) < ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) := Real.rpow_pos_of_pos (by norm_num) _
  have hrhs_lim : Tendsto (fun ε : ℝ ↦
      1 + M / ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * ε ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 1) := by
    have hε_lim : Tendsto (fun ε : ℝ ↦ ε ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
      have h := (Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)).continuousAt.tendsto.comp h0
      simpa using h
    have hmul := (tendsto_const_nhds (x := (1 : ℝ))).add
      (hε_lim.const_mul (M / ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3))))
    simpa using hmul
  have hev_lt2 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 + M / ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * ε ^ ((1 : ℝ) / 3) < 2 :=
    hrhs_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hev_small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (min (min ε₀ 1) (1 / 100)) :=
    Ioo_mem_nhdsGT (lt_min (lt_min hε₀ zero_lt_one) (by norm_num))
  obtain ⟨ε, hsmall, hgt2, hlt2⟩ := (hev_small.and (hev_gt2.and hev_lt2)).exists
  have hε0 : 0 < ε := hsmall.1
  have hε_min : ε < min ε₀ 1 := lt_of_lt_of_le hsmall.2 (min_le_left _ _)
  have hε_100 : ε ≤ 1 / 100 := (le_of_lt hsmall.2).trans (min_le_right _ _)
  have hmem := rpow_third_mem_Ioo hε0 hε_100
  refine ⟨ε, ⟨hε0, hε_min⟩, ⟨hmem.2.1.1, by linarith [hmem.2.1.2]⟩, by linarith [hmem.2.2.2], ?_⟩
  have hβc : 0 < criticalBeta := criticalBeta_pos
  have ht_pos : 0 < ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  have hden_pos : 0 < (2 * criticalBeta)⁻¹ * ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3) := by positivity
  have hrpow_id : ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) =
      ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * ε ^ ((2 : ℝ) / 3) := by
    rw [Real.mul_rpow (by norm_num) hε0.le, mul_assoc, ← Real.rpow_add hε0]
    norm_num
  have hlhs_lt : 1 + M / ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * ε ^ ((1 : ℝ) / 3) <
      (cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)) - (2 * criticalBeta)⁻¹) /
        ((2 * criticalBeta)⁻¹ * ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)) :=
    lt_trans hlt2 hgt2
  have hmul := (lt_div_iff₀ hden_pos).mp hlhs_lt
  have hprod : (1 + M / ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * ε ^ ((1 : ℝ) / 3)) *
      ((2 * criticalBeta)⁻¹ * ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)) =
      (2 * criticalBeta)⁻¹ * (((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3) + M * ε ^ ((2 : ℝ) / 3)) := by
    calc (1 + M / ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * ε ^ ((1 : ℝ) / 3)) *
            ((2 * criticalBeta)⁻¹ * ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3))
        = (2 * criticalBeta)⁻¹ * (((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3) +
            (M / ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3))) *
              (((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3))) := by ring
      _ = (2 * criticalBeta)⁻¹ * (((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3) + M * ε ^ ((2 : ℝ) / 3)) := by
          rw [hrpow_id, ← mul_assoc, div_mul_cancel₀ _ h34_pos.ne']
  rw [hprod] at hmul
  linarith

/-- Sharp repaired upper bound (`main.tex:489`): there exists $M > 0$ such that for all
sufficiently small $\varepsilon > 0$ with $\delta = (6 \varepsilon)^{1/3}$,
$C_{\varepsilon,\delta} \le \frac{1}{2 \beta_c} (1 + 3 ((3/4)\varepsilon)^{1/3} +
M \varepsilon^{2/3})$. -/
theorem eventually_cutoffConst_rpow_third_le :
    ∃ M > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)) ≤
        (2 * criticalBeta)⁻¹ *
          (1 + 3 * ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3) + M * ε ^ ((2 : ℝ) / 3)) := by
  let M : ℝ := 50
  refine ⟨M, by norm_num [M], ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
  obtain ⟨hδ_eq, ht_cube, hx_eq⟩ := third_param_identities hε.1 (by linarith [hε.2])
  have hmem := rpow_third_mem_Ioo hε.1 hε.2.le
  let t : ℝ := ((3 / 4 : ℝ) * ε) ^ ((1 : ℝ) / 3)
  let x : ℝ := paramX ε ((6 * ε) ^ ((1 : ℝ) / 3))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity [hε.1]) _
  have ht_lt : t < 1 / 4 := by
    have hδ_lt : (6 * ε) ^ ((1 : ℝ) / 3) < 1 / 2 := hmem.2.1.2
    have h2t : 2 * t = (6 * ε) ^ ((1 : ℝ) / 3) := hδ_eq.symm
    linarith
  have h1mε_pos : 0 < 1 - ε := by linarith [hε.2]
  have h1m2t_lo : (1 / 2 : ℝ) < 1 - 2 * t := by linarith
  have hx_pos : 0 < x := hmem.2.2.1
  have hx_lt : x < 1 / 2 := hmem.2.2.2
  have hx_val : x = t / (1 - ε) ^ 2 := hx_eq
  have h43ε : (4 / 3 : ℝ) * t ^ 3 = ε := by linarith [ht_cube]
  have hart_le : Real.artanh x / x ≤ 1 + x ^ 2 := by
    rw [div_le_iff₀ hx_pos]
    calc Real.artanh x ≤ x + x ^ 3 := artanh_le_add_cube hx_pos.le hx_lt.le
      _ = (1 + x ^ 2) * x := by ring
  have h_fac_le : (1 + x) / ((1 - ε) * (1 - 2 * t)) ≤ 1 + 3 * t + 20 * t ^ 2 := by
    rw [div_le_iff₀ (mul_pos h1mε_pos (by linarith : 0 < 1 - 2 * t))]
    have h1 : x ≤ t + 3 * t * ε := by
      rw [hx_val, div_le_iff₀ (sq_pos_of_pos h1mε_pos)]
      have hsq : 1 - 2 * ε ≤ (1 - ε) ^ 2 := by
        rw [sub_sq]
        linarith [sq_nonneg ε]
      have h13 : 1 ≤ (1 + 3 * ε) * (1 - 2 * ε) := by
        have h6ε : 6 * ε ^ 2 ≤ ε := by
          have hle : 6 * ε ≤ 1 := by linarith [hε.2]
          calc 6 * ε ^ 2 = (6 * ε) * ε := by ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hle hε.1.le
            _ = ε := one_mul ε
        calc (1 : ℝ) ≤ 1 + (ε - 6 * ε ^ 2) := by linarith
          _ = (1 + 3 * ε) * (1 - 2 * ε) := by ring
      calc t = t * 1 := (mul_one t).symm
        _ ≤ t * ((1 + 3 * ε) * (1 - 2 * ε)) := mul_le_mul_of_nonneg_left h13 ht_pos.le
        _ ≤ t * ((1 + 3 * ε) * (1 - ε) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq (by positivity [hε.1])) ht_pos.le
        _ = (t + 3 * t * ε) * (1 - ε) ^ 2 := by ring
    have hε_le : ε ≤ t ^ 2 := by
      have h43t : (4 / 3 : ℝ) * t ≤ 1 := by linarith [ht_lt]
      calc ε = (4 / 3 : ℝ) * t ^ 3 := h43ε.symm
        _ = ((4 / 3 : ℝ) * t) * t ^ 2 := by ring
        _ ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right h43t (sq_nonneg t)
        _ = t ^ 2 := one_mul _
    have hx_le_quad : x ≤ t + t ^ 2 := by
      have h3tε : 3 * t * ε ≤ t ^ 2 := by
        have h3t : 3 * t ≤ 1 := by linarith [ht_lt]
        calc 3 * t * ε ≤ 3 * t * t ^ 2 :=
              mul_le_mul_of_nonneg_left hε_le (by positivity)
          _ ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right h3t (sq_nonneg t)
          _ = t ^ 2 := one_mul _
      linarith
    have ht3_le : 40 * t ^ 3 ≤ 10 * t ^ 2 := by
      have h40t : 40 * t ≤ 10 := by linarith [ht_lt]
      calc 40 * t ^ 3 = (40 * t) * t ^ 2 := by ring
        _ ≤ 10 * t ^ 2 := mul_le_mul_of_nonneg_right h40t (sq_nonneg t)
    have hrem : ε * ((1 + 3 * t + 20 * t ^ 2) * (1 - 2 * t)) ≤ 3 * t ^ 2 := by
      have hpoly_le : (1 + 3 * t + 20 * t ^ 2) * (1 - 2 * t) ≤ 3 := by
        have ht2_le : t ^ 2 ≤ 1 / 16 := by
          have : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
            rw [sq_le_sq, abs_of_pos ht_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            exact ht_lt.le
          linarith
        have h1_le : 1 + 3 * t + 20 * t ^ 2 ≤ 3 := by linarith
        calc (1 + 3 * t + 20 * t ^ 2) * (1 - 2 * t)
            ≤ 3 * 1 := mul_le_mul h1_le (by linarith [ht_pos]) (by positivity) (by norm_num)
          _ = 3 := mul_one 3
      calc ε * ((1 + 3 * t + 20 * t ^ 2) * (1 - 2 * t))
          ≤ ε * 3 := mul_le_mul_of_nonneg_left hpoly_le hε.1.le
        _ ≤ t ^ 2 * 3 := mul_le_mul_of_nonneg_right hε_le (by norm_num)
        _ = 3 * t ^ 2 := by ring
    have hexpand : (1 + 3 * t + 20 * t ^ 2) * ((1 - ε) * (1 - 2 * t)) =
        1 + t + 14 * t ^ 2 - 40 * t ^ 3 - ε * ((1 + 3 * t + 20 * t ^ 2) * (1 - 2 * t)) := by
      ring
    rw [hexpand]
    linarith
  have hprod_le : (Real.artanh x / x) * ((1 + x) / ((1 - ε) * (1 - 2 * t))) ≤
      1 + 3 * t + 32 * t ^ 2 := by
    have hfac_nn : 0 ≤ (1 + x) / ((1 - ε) * (1 - 2 * t)) :=
      div_nonneg (by positivity) (mul_pos h1mε_pos (by linarith : 0 < 1 - 2 * t)).le
    have h1 : (Real.artanh x / x) * ((1 + x) / ((1 - ε) * (1 - 2 * t))) ≤
        (1 + x ^ 2) * (1 + 3 * t + 20 * t ^ 2) :=
      mul_le_mul hart_le h_fac_le hfac_nn (by positivity)
    have h2 : x ^ 2 ≤ 4 * t ^ 2 := by
      have hx2t : x ≤ 2 * t := by
        rw [hx_val, div_le_iff₀ (sq_pos_of_pos h1mε_pos)]
        have hsq : (1 / 2 : ℝ) ≤ (1 - ε) ^ 2 := by
          rw [sub_sq]
          linarith [hε.2, sq_nonneg ε]
        calc t = (2 * t) * (1 / 2) := by ring
          _ ≤ (2 * t) * (1 - ε) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      calc x ^ 2 ≤ (2 * t) ^ 2 := by
            rw [sq_le_sq, abs_of_pos hx_pos, abs_of_pos (by positivity : 0 < 2 * t)]
            exact hx2t
        _ = 4 * t ^ 2 := by ring
    have hmul4 : x ^ 2 * (1 + 3 * t + 20 * t ^ 2) ≤ 4 * t ^ 2 * (1 + 3 * t + 20 * t ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have ht3_4 : 12 * t ^ 3 ≤ 3 * t ^ 2 := by
      have h12t : 12 * t ≤ 3 := by linarith [ht_lt]
      calc 12 * t ^ 3 = (12 * t) * t ^ 2 := by ring
        _ ≤ 3 * t ^ 2 := mul_le_mul_of_nonneg_right h12t (sq_nonneg t)
    have ht4_le : 80 * t ^ 4 ≤ 5 * t ^ 2 := by
      have ht2_le : t ^ 2 ≤ 1 / 16 := by
        have : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [sq_le_sq, abs_of_pos ht_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          exact ht_lt.le
        linarith
      calc 80 * t ^ 4 = 80 * t ^ 2 * t ^ 2 := by ring
        _ ≤ 80 * (1 / 16) * t ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
        _ = 5 * t ^ 2 := by ring
    have hexp : (1 + x ^ 2) * (1 + 3 * t + 20 * t ^ 2) =
        1 + 3 * t + 20 * t ^ 2 + x ^ 2 * (1 + 3 * t + 20 * t ^ 2) := by ring
    have hexp2 : 4 * t ^ 2 * (1 + 3 * t + 20 * t ^ 2) =
        4 * t ^ 2 + 12 * t ^ 3 + 80 * t ^ 4 := by ring
    linarith
  have ht2_eq : t ^ 2 = (3 / 4 : ℝ) ^ ((2 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3) := by
    dsimp only [t]
    rw [Real.mul_rpow (by norm_num) hε.1.le, mul_pow,
      ← Real.rpow_natCast ((3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) 2,
      ← Real.rpow_natCast (ε ^ ((1 : ℝ) / 3)) 2,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hε.1.le]
    norm_num
  have h34_le1 : (3 / 4 : ℝ) ^ ((2 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have h32_le : 32 * t ^ 2 ≤ M * ε ^ ((2 : ℝ) / 3) := by
    rw [ht2_eq]
    have hε23 : 0 ≤ ε ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hε.1.le _
    calc 32 * ((3 / 4 : ℝ) ^ ((2 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3))
        ≤ 32 * (1 * ε ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h34_le1 hε23) (by norm_num)
      _ ≤ M * ε ^ ((2 : ℝ) / 3) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (by norm_num [M]) hε23
  have hcut_eq : cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)) =
      (2 * criticalBeta)⁻¹ * ((Real.artanh x / x) * ((1 + x) / ((1 - ε) * (1 - 2 * t)))) := by
    have hδ_t : (6 * ε) ^ ((1 : ℝ) / 3) = 2 * t := hδ_eq
    change cutoffConst ε ((6 * ε) ^ ((1 : ℝ) / 3)) =
      (2 * criticalBeta)⁻¹ * ((Real.artanh x / x) * ((1 + x) / ((1 - ε) * (1 - 2 * t))))
    rw [cutoffConst_def, hδ_t]
    have hx_def' : paramX ε (2 * t) = x := by dsimp only [x]; rw [hδ_t]
    rw [hx_def', ← one_div (2 * criticalBeta), div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  rw [hcut_eq]
  refine mul_le_mul_of_nonneg_left (hprod_le.trans ?_) (by positivity [criticalBeta_pos])
  dsimp only [t] at h32_le ⊢
  linarith

end CutoffAsymptotics

end Papers.arxiv_2605_14681
