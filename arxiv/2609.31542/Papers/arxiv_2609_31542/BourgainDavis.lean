module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dilworth, Denka Kutzarova, Mikhail
   Ostrovskii, Thomas Speckhofer, "Quotients of $L_1$ by subsequences of the Haar system have
   cotype 2", arXiv:2609.31542, https://arxiv.org/abs/2609.31542v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31542.BourgainDavisExcess

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# The Bourgain–Davis Martingale Transform Inequality

This module completes the formalization of Section 4 of Dilworth, Kutzarova, Ostrovskii, and
Speckhofer, *Quotients of $L_1$ by subsequences of the Haar system have cotype 2*
(`arXiv:2609.31542v1`), establishing the vector-valued
$L^2(\Omega; \ell^p_N) \leftarrow L^2(\Omega; \ell^1_N)$ ($0 < p < 1$) martingale transform
inequality of Bourgain and Davis on arbitrary discrete filtrations and finite measure spaces
with explicit constant `Papers.arxiv_2609_31542.bourgainDavisConst`.

Building on the conditional post-time-$s$ estimate and stopping-time threshold excess bound
from `Papers.arxiv_2609_31542.BourgainDavisExcess`:

1. **Truncated layer-cake integration, Hölder's inequality, and Doob's $L^2$ maximal bound**
   (`Papers.arxiv_2609_31542.bourgain_davis_fintype_lintegral`,
   `Papers.arxiv_2609_31542.integrable_bourgain_davis_fintype`,
   `Papers.arxiv_2609_31542.bourgain_davis_fintype`,
   `Papers.arxiv_2609_31542.bourgain_davis_half_fintype`):
   integrating the excess inequality against $r(r - 1)\lambda^{r - 2}$ ($r = 2 / p > 2$) on
   $(0, M)$ for the bounded truncations $\min(G^*, M)$, cancelling the finite moment via
   Hölder's inequality, applying Doob's $L^2$ maximal inequality to $(F_k)$, and passing to
   $M \to \infty$.
2. **`Fin N` interface and $p = 1 / 2$ specialization**
   (`Papers.arxiv_2609_31542.bourgain_davis_lintegral`,
   `Papers.arxiv_2609_31542.integrable_bourgain_davis`,
   `Papers.arxiv_2609_31542.bourgain_davis`, `Papers.arxiv_2609_31542.bourgain_davis_half`,
   and the non-vacuity witness `Papers.arxiv_2609_31542.exists_bourgain_davis_pos`).

## Main declarations

* `Papers.arxiv_2609_31542.bourgain_davis_fintype_lintegral`,
  `Papers.arxiv_2609_31542.integrable_bourgain_davis_fintype`,
  `Papers.arxiv_2609_31542.bourgain_davis_fintype`,
  `Papers.arxiv_2609_31542.bourgain_davis_half_fintype`.
* `Papers.arxiv_2609_31542.bourgain_davis_lintegral`,
  `Papers.arxiv_2609_31542.integrable_bourgain_davis`,
  `Papers.arxiv_2609_31542.bourgain_davis`,
  `Papers.arxiv_2609_31542.bourgain_davis_half`,
  `Papers.arxiv_2609_31542.exists_bourgain_davis_pos`.

## Source correspondence

* `main.tex` (Section 4, lines 317–329 and Step 3, lines 456–479):
  - `\label{thm:bourgain-davis}` and `\label{eq:goal}`:
    `Papers.arxiv_2609_31542.bourgain_davis_fintype_lintegral`,
    `Papers.arxiv_2609_31542.integrable_bourgain_davis_fintype`,
    `Papers.arxiv_2609_31542.bourgain_davis_fintype`,
    `Papers.arxiv_2609_31542.bourgain_davis_lintegral`,
    `Papers.arxiv_2609_31542.integrable_bourgain_davis`,
    `Papers.arxiv_2609_31542.bourgain_davis`, `Papers.arxiv_2609_31542.bourgain_davis_half`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_31542

/-! ### 1. Truncated Layer-Cake Identities -/

section LayerCake

private lemma disjoint_Ioc_Ioc (a b c : ℝ) : Disjoint (Ioc a b) (Ioc b c) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.1

private lemma lintegral_Ioo_posPart_eq_rpow {r u M : ℝ} (hr : 2 < r)
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    ∫⁻ t in Ioo 0 M, ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * max (u - t) 0) =
      ENNReal.ofReal (u ^ r) := by
  have hr1_pos : 0 < r - 1 := by linarith
  have hr_pos : 0 < r := by linarith
  by_cases hu_zero : u = 0
  · subst hu_zero
    have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) M)),
        ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * max (0 - t) 0) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [zero_sub, max_eq_right (by linarith [ht.1] : -t ≤ 0), mul_zero, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hae, lintegral_zero, Real.zero_rpow hr_pos.ne', ENNReal.ofReal_zero]
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
  have hIoo_eq : ∫⁻ t in Ioo 0 M,
        ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * max (u - t) 0) =
      ∫⁻ t in Ioc 0 u, ENNReal.ofReal (r * (r - 1) * (u * t ^ (r - 2) - t ^ (r - 1))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hu_pos.le huM,
      lintegral_union measurableSet_Ioc (disjoint_Ioc_Ioc 0 u M)]
    have htail : ∫⁻ t in Ioc u M,
        ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * max (u - t) 0) = 0 := by
      have hae : ∀ᵐ t ∂(volume.restrict (Ioc u M)),
          ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * max (u - t) 0) = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [max_eq_right (by linarith [ht.1] : u - t ≤ 0), mul_zero, ENNReal.ofReal_zero]
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [htail, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hpow : t ^ (r - 2) * t = t ^ (r - 1) :=
      calc t ^ (r - 2) * t = t ^ (r - 2) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (r - 1) := by rw [← Real.rpow_add ht.1, show r - 2 + 1 = r - 1 by ring]
    rw [max_eq_left (by linarith [ht.2] : 0 ≤ u - t), mul_sub,
      mul_assoc (r * (r - 1)) (t ^ (r - 2)) t, hpow]; congr 1; ring
  rw [hIoo_eq]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (r - 2)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (r - 1)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu_pos.le).mp
    (((hint1.const_mul u).sub hint2).const_mul (r * (r - 1)))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 u)]
      fun t : ℝ ↦ r * (r - 1) * (u * t ^ (r - 2) - t ^ (r - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpow : t ^ (r - 1) = t ^ (r - 2) * t :=
      calc t ^ (r - 1) = t ^ (r - 2) * t ^ (1 : ℝ) := by
            rw [← Real.rpow_add ht.1, show r - 2 + 1 = r - 1 by ring]
        _ = t ^ (r - 2) * t := by rw [Real.rpow_one]
    have ht_nn : 0 ≤ t ^ (r - 2) := Real.rpow_nonneg ht.1.le _
    have hsub : 0 ≤ u - t := sub_nonneg.mpr ht.2
    rw [hpow, show u * t ^ (r - 2) - t ^ (r - 2) * t = t ^ (r - 2) * (u - t) by ring]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hu_pos.le,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hint1.const_mul u) hint2,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith))]
  congr 1
  have hur : u * u ^ (r - 1) = u ^ r :=
    calc u * u ^ (r - 1) = u ^ (1 : ℝ) * u ^ (r - 1) := by rw [Real.rpow_one]
      _ = u ^ r := by rw [← Real.rpow_add hu_pos, show 1 + (r - 1) = r by ring]
  rw [show r - 2 + 1 = r - 1 by ring, show r - 1 + 1 = r by ring,
    Real.zero_rpow hr1_pos.ne', Real.zero_rpow hr_pos.ne', sub_zero, sub_zero,
    mul_div_assoc', hur]
  field_simp [hr1_pos.ne', hr_pos.ne']; ring

private lemma lintegral_Ioo_indicator_lt_eq_rpow {r u M : ℝ} (hr : 2 < r)
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    ∫⁻ t in Ioo 0 M, ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * if t < u then 1 else 0) =
      ENNReal.ofReal (r * u ^ (r - 1)) := by
  have hr1_pos : 0 < r - 1 := by linarith
  by_cases hu_zero : u = 0
  · subst hu_zero
    have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) M)),
        ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * if t < 0 then 1 else 0) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [ite_eq_right (not_lt_of_ge ht.1.le), mul_zero, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hae, lintegral_zero, Real.zero_rpow hr1_pos.ne', mul_zero,
      ENNReal.ofReal_zero]
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
  have hIoo_eq : ∫⁻ t in Ioo 0 M,
        ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * if t < u then 1 else 0) =
      ∫⁻ t in Ioc 0 u, ENNReal.ofReal (r * (r - 1) * t ^ (r - 2)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hu_pos.le huM,
      lintegral_union measurableSet_Ioc (disjoint_Ioc_Ioc 0 u M)]
    have htail : ∫⁻ t in Ioc u M,
        ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * if t < u then 1 else 0) = 0 := by
      have hae : ∀ᵐ t ∂(volume.restrict (Ioc u M)),
          ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * if t < u then 1 else 0) = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [ite_eq_right (not_lt_of_ge ht.1.le), mul_zero, ENNReal.ofReal_zero]
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [htail, add_zero, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [ite_eq_left ht.2, mul_one]
  rw [hIoo_eq]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (r - 2)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu_pos.le).mp
    (hint1.const_mul (r * (r - 1)))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 u)] fun t : ℝ ↦ r * (r - 1) * t ^ (r - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_nn : 0 ≤ t ^ (r - 2) := Real.rpow_nonneg ht.1.le _
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hu_pos.le,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  congr 1; rw [show r - 2 + 1 = r - 1 by ring, Real.zero_rpow hr1_pos.ne', sub_zero]
  field_simp [hr1_pos.ne']

end LayerCake

/-! ### 2. Step 3: Layer-Cake, Hölder, Doob $L^2$, and Main Inequalities -/

section MainInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ}

private lemma lintegral_min_avgTransRpow_le_layerCake
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : ℕ → Ω → ℝ} {m : ℕ}
    (hH_meas : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hF_L2 : MemLp (fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) 2 μ)
    {M : ℝ} (hM : 0 < M) :
    let F : Ω → ℝ := fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|
    let Fpos : Ω → ℝ := fun ω ↦ max (partialSups (fun k ↦ μ[F | ℱ k]) m ω) 0
    let GM : Ω → ℝ := fun ω ↦ min (partialSups (avgTransRpow μ ℱ H p f) m ω) M
    let r : ℝ := 2 / p
    let Dp : ℝ := (2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p)
    ∫⁻ ω, ENNReal.ofReal ((GM ω) ^ r) ∂μ ≤
      ENNReal.ofReal (r * Dp) *
        ∫⁻ ω, ENNReal.ofReal ((Fpos ω) ^ p) * ENNReal.ofReal ((GM ω) ^ (r - 1)) ∂μ := by
  let F : Ω → ℝ := fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|
  have hF_nn : ∀ ω, 0 ≤ F ω := fun _ ↦
    mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let GHstar : Ω → ℝ := partialSups (avgTransRpow μ ℱ H p f) m
  have hGHstar_meas : Measurable GHstar :=
    (((stronglyAdapted_partialSups_of_adapted
      (stronglyAdapted_avgTransRpow μ hH_meas hp0 f)) m).mono (ℱ.le m)).measurable
  have hGHstar_nn : ∀ ω, 0 ≤ GHstar ω := partialSups_avgTransRpow_nonneg μ ℱ H p f m
  have hGHstar_int : Integrable GHstar μ :=
    integrable_partialSups_avgTransRpow hH_meas hH_bdd hp0 hp1 f m
  let Fstar : Ω → ℝ := partialSups (fun k ↦ μ[F | ℱ k]) m
  let Fpos : Ω → ℝ := fun ω ↦ max (Fstar ω) 0
  have hFpos_meas : Measurable Fpos :=
    ((((stronglyAdapted_partialSups_of_adapted
      (fun _ ↦ stronglyMeasurable_condExp)) m).mono (ℱ.le m)).measurable).max measurable_const
  have hFpos_nn : ∀ ω, 0 ≤ Fpos ω := fun _ ↦ le_max_right _ _
  have hFpos_ae : Fpos =ᵐ[μ] Fstar := by
    filter_upwards [condExp_nonneg (ae_of_all _ hF_nn) (m := ℱ 0)] with ω hω
    refine max_eq_left ?_; dsimp only [Fstar]; rw [partialSups_pi_apply]
    exact le_trans hω (le_partialSups_of_le (fun k ↦ μ[F | ℱ k] ω) (Nat.zero_le m))
  have hFstar_L2 : MemLp Fstar 2 μ := by
    dsimp only [Fstar]; rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g ↦ MemLp g 2 μ)
      (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂) (fun _ _ ↦ hF_L2.condExp (by norm_num))
  have hFpos_L2 : MemLp Fpos 2 μ := hFstar_L2.ae_eq hFpos_ae.symm
  have hFpos_rpow_int : Integrable (fun ω ↦ (Fpos ω) ^ p) μ := by
    have hm : StronglyMeasurable (fun ω ↦ (Fpos ω) ^ p) :=
      (Real.continuous_rpow_const hp0.le).comp_stronglyMeasurable hFpos_meas.stronglyMeasurable
    refine ((integrable_const 1).add (hFpos_L2.integrable one_le_two)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hFpos_nn ω) p)]
    exact rpow_le_one_add_of_zero_lt_lt_one (hFpos_nn ω) hp0 hp1
  let r : ℝ := 2 / p
  have hr_gt_two : 2 < r := by dsimp only [r]; rw [lt_div_iff₀ hp0]; linarith
  have hr_pos : 0 < r := by linarith
  have hr1_pos : 0 < r - 1 := by linarith
  let Dp : ℝ := (2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p)
  have hDp_pos : 0 < Dp :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two p)
      (add_pos_of_pos_of_nonneg zero_lt_one (burkholderWeakMomentConst_pos hp1).le)
  let GM : Ω → ℝ := fun ω ↦ min (GHstar ω) M
  have hGM_meas : Measurable GM := hGHstar_meas.min measurable_const
  have hGM_nn : ∀ ω, 0 ≤ GM ω := fun ω ↦ le_min (hGHstar_nn ω) hM.le
  have hGM_le_M : ∀ ω, GM ω ≤ M := fun _ ↦ min_le_right _ _
  let νM : Measure ℝ := volume.restrict (Ioo 0 M)
  have hswap1_meas : Measurable (fun p_1 : Ω × ℝ ↦
      ENNReal.ofReal (r * (r - 1) * p_1.2 ^ (r - 2) * max (GHstar p_1.1 - p_1.2) 0)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_snd.pow_const (r - 2))).mul
        (((hGHstar_meas.comp measurable_fst).sub measurable_snd).max measurable_const))
  have hswap2_meas : Measurable (fun p_1 : ℝ × Ω ↦
      ENNReal.ofReal (r * (r - 1) * p_1.1 ^ (r - 2) * Dp) *
        (ENNReal.ofReal ((Fpos p_1.2) ^ p) *
          ENNReal.ofReal (if p_1.1 < GM p_1.2 then 1 else 0))) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_fst.pow_const (r - 2))).mul measurable_const)).mul
      ((ENNReal.measurable_ofReal.comp ((hFpos_meas.comp measurable_snd).pow_const p)).mul
        (ENNReal.measurable_ofReal.comp
          (Measurable.ite (measurableSet_lt measurable_fst (hGM_meas.comp measurable_snd))
            measurable_const measurable_const)))
  have h1 : ∫⁻ ω, ENNReal.ofReal ((GM ω) ^ r) ∂μ ≤
      ∫⁻ ω, ∫⁻ t, ENNReal.ofReal
        (r * (r - 1) * t ^ (r - 2) * max (GHstar ω - t) 0) ∂νM ∂μ := by
    refine lintegral_mono fun ω ↦ ?_
    rw [← lintegral_Ioo_posPart_eq_rpow hr_gt_two (hGM_nn ω) (hGM_le_M ω)]
    refine setLIntegral_mono
      (ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (measurable_id.pow_const (r - 2))).mul
          ((measurable_const.sub measurable_id).max measurable_const)))
      fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left
      (max_le_max_right 0 (sub_le_sub_right (min_le_left _ _) t))
      (mul_nonneg (mul_nonneg hr_pos.le hr1_pos.le) (Real.rpow_nonneg ht.1.le _))
  rw [lintegral_lintegral_swap hswap1_meas.aemeasurable] at h1
  have h2 : ∫⁻ t, ∫⁻ ω, ENNReal.ofReal
        (r * (r - 1) * t ^ (r - 2) * max (GHstar ω - t) 0) ∂μ ∂νM ≤
      ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * Dp) *
        (ENNReal.ofReal ((Fpos ω) ^ p) *
          ENNReal.ofReal (if t < GM ω then 1 else 0)) ∂μ ∂νM := by
    refine setLIntegral_mono hswap2_meas.lintegral_prod_right' fun t ht ↦ ?_
    have hc_t : 0 ≤ r * (r - 1) * t ^ (r - 2) :=
      mul_nonneg (mul_nonneg hr_pos.le hr1_pos.le) (Real.rpow_nonneg ht.1.le _)
    have hpos_t : Integrable (fun a ↦ max (GHstar a - t) 0) μ :=
      (hGHstar_int.sub (integrable_const t)).pos_part
    have hlhs_t : ∫⁻ ω, ENNReal.ofReal
          (r * (r - 1) * t ^ (r - 2) * max (GHstar ω - t) 0) ∂μ =
        ENNReal.ofReal (r * (r - 1) * t ^ (r - 2)) *
          ENNReal.ofReal (∫ ω, max (GHstar ω - t) 0 ∂μ) := by
      simp_rw [ENNReal.ofReal_mul hc_t]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hpos_t (ae_of_all _ fun _ ↦ le_max_right _ _)]
    have hexcess := integral_posPart_partialSups_condExpMartingaleTransform_le (m := m)
      hp0 hp1 (fun k _ ↦ hH_meas k) (fun k _ ↦ hH_bdd k) hf ht.1
    have hset_eq : ∫ ω in {ω | t < GHstar ω}, (Fstar ω) ^ p ∂μ =
        ∫ ω in {ω | t < GM ω}, (Fpos ω) ^ p ∂μ := by
      have hS_eq : {ω | t < GHstar ω} = {ω | t < GM ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, GM, lt_min_iff, iff_self_and]; exact fun _ ↦ ht.2
      rw [hS_eq]
      exact setIntegral_congr_ae (measurableSet_lt measurable_const hGM_meas)
        (hFpos_ae.symm.mono fun _ hω _ ↦ by rw [hω])
    have hexcess' : ∫ ω, max (GHstar ω - t) 0 ∂μ ≤
        Dp * ∫ ω in {ω | t < GHstar ω}, (Fstar ω) ^ p ∂μ := by
      simpa only [← avgTransRpow_def] using hexcess
    rw [hset_eq] at hexcess'
    have hrhs_t : ENNReal.ofReal (r * (r - 1) * t ^ (r - 2)) *
          ENNReal.ofReal (Dp * ∫ ω in {ω | t < GM ω}, (Fpos ω) ^ p ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * Dp) *
          (ENNReal.ofReal ((Fpos ω) ^ p) *
            ENNReal.ofReal (if t < GM ω then 1 else 0)) ∂μ := by
      rw [← integral_indicator (measurableSet_lt measurable_const hGM_meas),
        ENNReal.ofReal_mul hDp_pos.le, ← mul_assoc, ← ENNReal.ofReal_mul hc_t,
        ofReal_integral_eq_lintegral_ofReal
          (hFpos_rpow_int.indicator (measurableSet_lt measurable_const hGM_meas))
          (ae_of_all _ fun _ ↦ Set.indicator_apply_nonneg
            fun _ ↦ Real.rpow_nonneg (hFpos_nn _) p),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω ↦ ?_; congr 1
      by_cases hlt : t < GM ω
      · rw [Set.indicator_of_mem hlt, ite_eq_left hlt, ENNReal.ofReal_one, mul_one]
      · rw [Set.indicator_of_notMem hlt, ite_eq_right hlt, ENNReal.ofReal_zero, mul_zero]
    rw [hlhs_t, ← hrhs_t]; gcongr
  have h3 : ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * Dp) *
        (ENNReal.ofReal ((Fpos ω) ^ p) *
          ENNReal.ofReal (if t < GM ω then 1 else 0)) ∂μ ∂νM =
      ENNReal.ofReal (r * Dp) *
        ∫⁻ ω, ENNReal.ofReal ((Fpos ω) ^ p) * ENNReal.ofReal ((GM ω) ^ (r - 1)) ∂μ := by
    rw [lintegral_lintegral_swap hswap2_meas.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    have hset : ∫⁻ t, ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * Dp) *
          (ENNReal.ofReal ((Fpos ω) ^ p) *
            ENNReal.ofReal (if t < GM ω then 1 else 0)) ∂νM =
        ∫⁻ t in Ioo 0 M, (ENNReal.ofReal Dp * ENNReal.ofReal ((Fpos ω) ^ p)) *
          ENNReal.ofReal (r * (r - 1) * t ^ (r - 2) * if t < GM ω then 1 else 0) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hc_t : 0 ≤ r * (r - 1) * t ^ (r - 2) :=
        mul_nonneg (mul_nonneg hr_pos.le hr1_pos.le) (Real.rpow_nonneg ht.1.le _)
      rw [mul_comm (r * (r - 1) * t ^ (r - 2)) Dp, ENNReal.ofReal_mul hDp_pos.le,
        ENNReal.ofReal_mul hc_t]; ring
    rw [hset, lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      lintegral_Ioo_indicator_lt_eq_rpow hr_gt_two (hGM_nn ω) (hGM_le_M ω),
      ENNReal.ofReal_mul hr_pos.le, ENNReal.ofReal_mul hr_pos.le]; ring
  exact (h1.trans h2).trans_eq h3

private lemma lintegral_min_avgTransRpow_le
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : ℕ → Ω → ℝ} {m : ℕ}
    (hH_meas : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hF_L2 : MemLp (fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) 2 μ)
    {M : ℝ} (hM : 0 < M) :
    ∫⁻ ω, ENNReal.ofReal ((min (partialSups (avgTransRpow μ ℱ H p f) m ω) M) ^ (2 / p)) ∂μ ≤
      ENNReal.ofReal (bourgainDavisConst p ^ 2) *
        ∫⁻ ω, ENNReal.ofReal (((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) ^ 2) ∂μ := by
  let F : Ω → ℝ := fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|
  have hF_nn : ∀ ω, 0 ≤ F ω := fun _ ↦
    mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let GHstar : Ω → ℝ := partialSups (avgTransRpow μ ℱ H p f) m
  have hGHstar_meas : Measurable GHstar :=
    (((stronglyAdapted_partialSups_of_adapted
      (stronglyAdapted_avgTransRpow μ hH_meas hp0 f)) m).mono (ℱ.le m)).measurable
  have hGHstar_nn : ∀ ω, 0 ≤ GHstar ω := partialSups_avgTransRpow_nonneg μ ℱ H p f m
  let Fstar : Ω → ℝ := partialSups (fun k ↦ μ[F | ℱ k]) m
  let Fpos : Ω → ℝ := fun ω ↦ max (Fstar ω) 0
  have hFpos_meas : Measurable Fpos :=
    ((((stronglyAdapted_partialSups_of_adapted
      (fun _ ↦ stronglyMeasurable_condExp)) m).mono (ℱ.le m)).measurable).max measurable_const
  have hFpos_nn : ∀ ω, 0 ≤ Fpos ω := fun _ ↦ le_max_right _ _
  have hFpos_ae : Fpos =ᵐ[μ] Fstar := by
    filter_upwards [condExp_nonneg (ae_of_all _ hF_nn) (m := ℱ 0)] with ω hω
    refine max_eq_left ?_; dsimp only [Fstar]; rw [partialSups_pi_apply]
    exact le_trans hω (le_partialSups_of_le (fun k ↦ μ[F | ℱ k] ω) (Nat.zero_le m))
  have hFstar_L2 : MemLp Fstar 2 μ := by
    dsimp only [Fstar]; rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g ↦ MemLp g 2 μ)
      (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂) (fun _ _ ↦ hF_L2.condExp (by norm_num))
  have hFpos_L2 : MemLp Fpos 2 μ := hFstar_L2.ae_eq hFpos_ae.symm
  have hDoob : ∫ ω, (Fpos ω) ^ 2 ∂μ ≤ 4 * ∫ ω, (F ω) ^ 2 ∂μ := by
    have heq_sq : ∫ ω, (Fpos ω) ^ 2 ∂μ = ∫ ω, (Fstar ω) ^ 2 ∂μ :=
      integral_congr_ae (hFpos_ae.mono fun _ hω ↦ by dsimp only; rw [hω])
    have hsub_le := (martingale_condExp F ℱ μ).submartingale.integral_sq_partialSups_le
      (fun k ↦ condExp_nonneg (ae_of_all _ hF_nn)) m (hF_L2.condExp (by norm_num))
    have hce_le : ∫ ω, (μ[F | ℱ m] ω) ^ 2 ∂μ ≤ ∫ ω, (F ω) ^ 2 ∂μ := by
      have h1 := integral_norm_condExp_rpow_le (m := ℱ m) (μ := μ) (f := F)
        (by norm_num : (1 : ℝ) ≤ 2)
        (by simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hF_L2.integrable_sq)
      simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using h1
    linarith
  let r : ℝ := 2 / p
  have hr_gt_two : 2 < r := by dsimp only [r]; rw [lt_div_iff₀ hp0]; linarith
  have hr_pos : 0 < r := by linarith
  have hr1_pos : 0 < r - 1 := by linarith
  let Dp : ℝ := (2 : ℝ) ^ p * (1 + burkholderWeakMomentConst p)
  have hDp_pos : 0 < Dp :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two p)
      (add_pos_of_pos_of_nonneg zero_lt_one (burkholderWeakMomentConst_pos hp1).le)
  let GM : Ω → ℝ := fun ω ↦ min (GHstar ω) M
  have hGM_meas : Measurable GM := hGHstar_meas.min measurable_const
  have hGM_nn : ∀ ω, 0 ≤ GM ω := fun ω ↦ le_min (hGHstar_nn ω) hM.le
  have hGM_le_M : ∀ ω, GM ω ≤ M := fun _ ↦ min_le_right _ _
  have hlayer_GM : ∫⁻ ω, ENNReal.ofReal ((GM ω) ^ r) ∂μ ≤
      ENNReal.ofReal (r * Dp) *
        ∫⁻ ω, ENNReal.ofReal ((Fpos ω) ^ p) * ENNReal.ofReal ((GM ω) ^ (r - 1)) ∂μ :=
    lintegral_min_avgTransRpow_le_layerCake hp0 hp1 hH_meas hH_bdd hf hF_L2 hM
  let L : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal ((GM ω) ^ r) ∂μ
  let J : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal ((Fpos ω) ^ 2) ∂μ
  have hL_lt_top : L < ⊤ :=
    calc L ≤ ∫⁻ _, ENNReal.ofReal (M ^ r) ∂μ := lintegral_mono fun ω ↦
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hGM_nn ω) (hGM_le_M ω) hr_pos.le)
      _ = ENNReal.ofReal (M ^ r) * μ Set.univ := by rw [lintegral_const, mul_comm]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)
  have hholder : ∫⁻ ω, ENNReal.ofReal ((Fpos ω) ^ p) * ENNReal.ofReal ((GM ω) ^ (r - 1)) ∂μ ≤
      J ^ (1 / r) * L ^ (1 - 1 / r) := by
    have ha_nn : 0 ≤ 1 / r := div_nonneg zero_le_one hr_pos.le
    have hb_nn : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr_pos]; linarith
    have hfn_eq : (fun ω ↦ ENNReal.ofReal ((Fpos ω) ^ p) * ENNReal.ofReal ((GM ω) ^ (r - 1))) =
        fun ω ↦ (ENNReal.ofReal ((Fpos ω) ^ 2)) ^ (1 / r) *
          (ENNReal.ofReal ((GM ω) ^ r)) ^ (1 - 1 / r) := by
      ext ω
      have h1 : (ENNReal.ofReal ((Fpos ω) ^ 2)) ^ (1 / r) = ENNReal.ofReal ((Fpos ω) ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) ha_nn, ← Real.rpow_natCast,
          ← Real.rpow_mul (hFpos_nn ω)]; congr 1; dsimp only [r]; push_cast; field_simp [hp0.ne']
      have h2 : (ENNReal.ofReal ((GM ω) ^ r)) ^ (1 - 1 / r) =
          ENNReal.ofReal ((GM ω) ^ (r - 1)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hGM_nn ω) r) hb_nn,
          ← Real.rpow_mul (hGM_nn ω)]; congr 1; field_simp [hr_pos.ne']
      rw [h1, h2]
    rw [hfn_eq]
    exact ENNReal.lintegral_mul_norm_pow_le
      (ENNReal.measurable_ofReal.comp (hFpos_meas.pow_const (2 : ℕ))).aemeasurable
      (ENNReal.measurable_ofReal.comp (hGM_meas.pow_const r)).aemeasurable ha_nn hb_nn (by ring)
  have hL_le_prod : L ≤ ENNReal.ofReal (r * Dp) * (J ^ (1 / r) * L ^ (1 - 1 / r)) :=
    hlayer_GM.trans (by gcongr)
  have hL_le_J : L ≤ (ENNReal.ofReal (r * Dp)) ^ r * J := by
    by_cases hL0 : L = 0
    · simp [hL0]
    · have hpow := ENNReal.rpow_le_rpow hL_le_prod hr_pos.le
      have hsub_mul : (1 - 1 / r) * r = r - 1 := by field_simp [hr_pos.ne']
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, div_mul_cancel₀ 1 hr_pos.ne', ENNReal.rpow_one,
        hsub_mul] at hpow
      have hLr_split : L ^ r = L * L ^ (r - 1) :=
        calc L ^ r = L ^ (1 + (r - 1)) := by congr 1; ring
          _ = L ^ (1 : ℝ) * L ^ (r - 1) := ENNReal.rpow_add 1 (r - 1) hL0 hL_lt_top.ne
          _ = L * L ^ (r - 1) := by rw [ENNReal.rpow_one]
      rw [hLr_split, ← mul_assoc] at hpow
      have hLr1_ne0 : L ^ (r - 1) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hL0) hL_lt_top.ne).ne'
      have hLr1_netop : L ^ (r - 1) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg hr1_pos.le hL_lt_top.ne).ne
      calc L = L * (L ^ (r - 1) * (L ^ (r - 1))⁻¹) := by
              rw [ENNReal.mul_inv_cancel hLr1_ne0 hLr1_netop, mul_one]
        _ = (L * L ^ (r - 1)) * (L ^ (r - 1))⁻¹ := (mul_assoc _ _ _).symm
        _ ≤ ((ENNReal.ofReal (r * Dp) ^ r * J) * L ^ (r - 1)) * (L ^ (r - 1))⁻¹ := by gcongr
        _ = ENNReal.ofReal (r * Dp) ^ r * J := by
              rw [mul_assoc, ENNReal.mul_inv_cancel hLr1_ne0 hLr1_netop, mul_one]
  have hJ_le : J ≤ ENNReal.ofReal 4 * ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂μ := by
    dsimp only [J]
    rw [← ofReal_integral_eq_lintegral_ofReal hFpos_L2.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hF_L2.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hDoob
  have hconst_eq : (ENNReal.ofReal (r * Dp)) ^ r * ENNReal.ofReal 4 =
      ENNReal.ofReal (bourgainDavisConst p ^ 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hr_pos.le hDp_pos.le) hr_pos.le,
      mul_comm _ (ENNReal.ofReal 4), ← ENNReal.ofReal_mul (by norm_num),
      bourgainDavisConst_sq hp0 hp1]
  calc L ≤ (ENNReal.ofReal (r * Dp)) ^ r * J := hL_le_J
    _ ≤ (ENNReal.ofReal (r * Dp)) ^ r *
          (ENNReal.ofReal 4 * ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂μ) := by gcongr
    _ = ENNReal.ofReal (bourgainDavisConst p ^ 2) *
          ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂μ := by rw [← mul_assoc, hconst_eq]

private lemma bourgain_davis_partialSups_fintype_lintegral
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫⁻ ω, ENNReal.ofReal ((partialSups (fun k ω ↦
        (1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
          |condExpMartingaleTransform μ ℱ a k (f i) ω| ^ p) m ω) ^ (2 / p)) ∂μ ≤
      ENNReal.ofReal (bourgainDavisConst p ^ 2) *
        ∫⁻ ω, ENNReal.ofReal (((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) ^ 2) ∂μ := by
  let c : ℝ := 1 / (Fintype.card ι : ℝ)
  let F : Ω → ℝ := fun ω ↦ c * ∑ i : ι, |f i ω|
  have hCp_pos : 0 < bourgainDavisConst p ^ 2 := sq_pos_of_pos (bourgainDavisConst_pos hp0 hp1)
  by_cases hF_top : ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂μ = ⊤
  · rw [show (∫⁻ ω, ENNReal.ofReal (((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) ^ 2) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂μ from rfl, hF_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCp_pos).ne']
    exact le_top
  have hF_aesm : AEStronglyMeasurable F μ :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ
      fun i _ ↦ (hf i).abs.aestronglyMeasurable).const_mul c
  have hF_L2 : MemLp F 2 μ := (memLp_two_iff_integrable_sq hF_aesm).mpr
    ⟨(continuous_pow 2).comp_aestronglyMeasurable hF_aesm,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg (F ω))).mpr
        (lt_top_iff_ne_top.mpr hF_top)⟩
  let H := clampTruncMultiplier m a
  have hH_meas := stronglyMeasurable_clampTruncMultiplier ha_meas
  have hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1 :=
    fun k ↦ ae_of_all _ (abs_clampTruncMultiplier_le_one m a k)
  let GHstar : Ω → ℝ := partialSups (avgTransRpow μ ℱ H p f) m
  have hGHstar_meas : Measurable GHstar :=
    (((stronglyAdapted_partialSups_of_adapted
      (stronglyAdapted_avgTransRpow μ hH_meas hp0 f)) m).mono (ℱ.le m)).measurable
  have hGHstar_nn := partialSups_avgTransRpow_nonneg μ ℱ H p f m
  have hr_pos : 0 < 2 / p := div_pos zero_lt_two hp0
  let fn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal ((min (GHstar ω) ((n : ℝ) + 1)) ^ (2 / p))
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦
    ENNReal.measurable_ofReal.comp ((hGHstar_meas.min measurable_const).pow_const (2 / p))
  have hfn_mono : Monotone fn := fun _ _ hn ω ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (hGHstar_nn ω) (by positivity))
      (min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hn 1)) hr_pos.le)
  have hfn_sup : ∀ ω, ENNReal.ofReal ((GHstar ω) ^ (2 / p)) = ⨆ n : ℕ, fn n ω := fun ω ↦ by
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (le_min (hGHstar_nn ω) (by positivity)) (min_le_left _ _) hr_pos.le))
    obtain ⟨N, hN⟩ := exists_nat_ge (GHstar ω)
    exact (by dsimp only [fn]; rw [min_eq_left (hN.trans (by linarith))] :
      ENNReal.ofReal ((GHstar ω) ^ (2 / p)) = fn N ω).trans_le (le_iSup (fun n ↦ fn n ω) N)
  have hae_eq : (fun ω ↦ ENNReal.ofReal ((partialSups (fun k ω' ↦
          c * ∑ i : ι, |condExpMartingaleTransform μ ℱ a k (f i) ω'| ^ p) m ω) ^ (2 / p))) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal ((GHstar ω) ^ (2 / p)) := by
    filter_upwards [condExpMartingaleTransform_clampTruncMultiplier_ae_eq_all ℱ ha_bdd f]
      with ω hω
    congr 2; dsimp only [GHstar]
    rw [partialSups_pi_apply, partialSups_pi_apply]
    refine partialSups_congr_upto m fun k hkm ↦ ?_
    simp only [avgTransRpow_def, c, H]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hω i k hkm]
  rw [lintegral_congr_ae hae_eq, lintegral_congr hfn_sup, lintegral_iSup hfn_meas hfn_mono]
  exact iSup_le fun n ↦
    lintegral_min_avgTransRpow_le hp0 hp1 hH_meas hH_bdd hf hF_L2 (by positivity)

/-- **`ℝ≥0∞` Bourgain–Davis martingale transform inequality** indexed by any nonempty finite
type `ι` on an arbitrary filtered finite measure space: holds unconditionally in `ℝ≥0∞` for all
integrable functions $(f_i)_{i \in \iota}$. -/
theorem bourgain_davis_fintype_lintegral
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫⁻ ω, ENNReal.ofReal (((1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
        |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ p) ^ (2 / p)) ∂μ ≤
      ENNReal.ofReal (bourgainDavisConst p ^ 2) *
        ∫⁻ ω, ENNReal.ofReal (((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) ^ 2) ∂μ := by
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans
    (bourgain_davis_partialSups_fintype_lintegral hp0 hp1 ha_meas ha_bdd hf)
  refine Real.rpow_le_rpow
    (by simpa only [avgTransRpow_def] using avgTransRpow_nonneg μ ℱ a p f m ω)
    ?_ (div_nonneg zero_le_two hp0.le)
  rw [partialSups_pi_apply]
  exact le_partialSups
    (fun k ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
      |condExpMartingaleTransform μ ℱ a k (f i) ω| ^ p) m

/-- Integrability of the $(2 / p)$-th power of the $\ell^p$-averaged martingale transforms
indexed by a nonempty finite type `ι` whenever the $\ell^1$-average belongs to $L^2(\mu)$. -/
theorem integrable_bourgain_davis_fintype
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hF : MemLp (fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) 2 μ) :
    Integrable (fun ω ↦ ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
      |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ p) ^ (2 / p)) μ := by
  have hbase : StronglyMeasurable[ℱ m] (fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
      |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ p) :=
    stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (Real.continuous_rpow_const hp0.le).comp_stronglyMeasurable
        (stronglyMeasurable_condExpMartingaleTransform μ ℱ ha_meas (f i)).norm)
  have hm := ((Real.continuous_rpow_const (div_nonneg zero_le_two hp0.le)).comp_stronglyMeasurable
    hbase).mono (ℱ.le m)
  have hnn : ∀ ω, 0 ≤ ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
      |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ p) ^ (2 / p) := fun ω ↦
    Real.rpow_nonneg (by simpa only [avgTransRpow_def] using avgTransRpow_nonneg μ ℱ a p f m ω) _
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr ?_⟩
  have hFsq_lt := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mp
    hF.integrable_sq.2
  exact (bourgain_davis_fintype_lintegral hp0 hp1 ha_meas ha_bdd hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFsq_lt)

/-- **Bourgain–Davis martingale transform inequality** (Bochner integral form over a nonempty
finite index type `ι`): on any filtered finite measure space, for $0 < p < 1$, predictable
multipliers $a_{k+1}$ bounded by $1$ almost everywhere for $k < m$, and integrable functions
$(f_i)_{i \in \iota}$ whose $\ell^1$-average lies in $L^2(\mu)$,
$\int_\Omega (\frac{1}{|\iota|} \sum_{i \in \iota} |Tf_i|^p)^{2/p} \, d\mu \le
C_p^2 \int_\Omega (\frac{1}{|\iota|} \sum_{i \in \iota} |f_i|)^2 \, d\mu$. -/
theorem bourgain_davis_fintype
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hF : MemLp (fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) 2 μ) :
    ∫ ω, ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
        |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ p) ^ (2 / p) ∂μ ≤
      bourgainDavisConst p ^ 2 *
        ∫ ω, ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) ^ 2 ∂μ := by
  have hlhs_int := integrable_bourgain_davis_fintype hp0 hp1 ha_meas ha_bdd hf hF
  have hlhs_nn : ∀ ω, 0 ≤ ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
      |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ p) ^ (2 / p) := fun ω ↦
    Real.rpow_nonneg (by simpa only [avgTransRpow_def] using avgTransRpow_nonneg μ ℱ a p f m ω) _
  have hrhs_nn : 0 ≤ bourgainDavisConst p ^ 2 *
      ∫ ω, ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) ^ 2 ∂μ :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hlint := bourgain_davis_fintype_lintegral hp0 hp1 ha_meas ha_bdd hf
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int (ae_of_all _ hlhs_nn),
    ← ofReal_integral_eq_lintegral_ofReal hF.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hlint

/-- Specialization of `bourgain_davis_fintype` to $p = 1 / 2$ with natural fourth power:
$\int_\Omega (\frac{1}{|\iota|} \sum_{i \in \iota} |Tf_i|^{1/2})^4 \, d\mu \le
C_{1/2}^2 \int_\Omega (\frac{1}{|\iota|} \sum_{i \in \iota} |f_i|)^2 \, d\mu$. -/
theorem bourgain_davis_half_fintype
    {ι : Type*} [Fintype ι] [Nonempty ι] {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hF : MemLp (fun ω ↦ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) 2 μ) :
    ∫ ω, ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
        |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ (1 / 2 : ℝ)) ^ 4 ∂μ ≤
      bourgainDavisConst (1 / 2) ^ 2 *
        ∫ ω, ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |f i ω|) ^ 2 ∂μ := by
  simpa only [show (2 : ℝ) / (1 / 2 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using
    bourgain_davis_fintype (p := 1 / 2) (by norm_num) (by norm_num) ha_meas ha_bdd hf hF

/-! ### 3. `Fin N` Interface and $p = 1 / 2$ Specialization -/

/-- **`ℝ≥0∞` Bourgain–Davis martingale transform inequality** over `Fin N` ($1 \le N$):
unconditional in `ℝ≥0∞` for arbitrary integrable functions $f_1, \ldots, f_N \in L^1(\mu)$ on
any filtered finite measure space. -/
theorem bourgain_davis_lintegral
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {f : Fin N → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫⁻ ω, ENNReal.ofReal (((1 / (N : ℝ)) * ∑ i : Fin N,
        |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ p) ^ (2 / p)) ∂μ ≤
      ENNReal.ofReal (bourgainDavisConst p ^ 2) *
        ∫⁻ ω, ENNReal.ofReal (((1 / (N : ℝ)) * ∑ i : Fin N, |f i ω|) ^ 2) ∂μ := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  simpa only [Fintype.card_fin] using bourgain_davis_fintype_lintegral hp0 hp1 ha_meas ha_bdd hf

/-- Integrability of the $(2 / p)$-th power of the $\ell^p_N$-averaged martingale transforms
($1 \le N$, $0 < p < 1$) whenever $\frac{1}{N} \sum_{i=1}^N |f_i| \in L^2(\mu)$. -/
theorem integrable_bourgain_davis
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {f : Fin N → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hF : MemLp (fun ω ↦ (1 / (N : ℝ)) * ∑ i : Fin N, |f i ω|) 2 μ) :
    Integrable (fun ω ↦ ((1 / (N : ℝ)) * ∑ i : Fin N,
      |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ p) ^ (2 / p)) μ := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  simpa only [Fintype.card_fin] using integrable_bourgain_davis_fintype hp0 hp1 ha_meas ha_bdd hf
    (by simpa only [Fintype.card_fin] using hF)

/-- **Bourgain–Davis martingale transform inequality** (Bochner integral form over `Fin N` with
$1 \le N$): on any filtered finite measure space, for $0 < p < 1$, predictable multipliers
$a_{k+1}$ bounded by $1$ almost everywhere for $k < m$, and integrable functions
$f_1, \ldots, f_N \in L^1(\mu)$ whose average $\frac{1}{N} \sum_{i=1}^N |f_i|$ belongs to
$L^2(\mu)$,
$\int_\Omega (\frac{1}{N} \sum_{i=1}^N |Tf_i|^p)^{2/p} \, d\mu \le
C_p^2 \int_\Omega (\frac{1}{N} \sum_{i=1}^N |f_i|)^2 \, d\mu$. -/
theorem bourgain_davis
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {f : Fin N → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hF : MemLp (fun ω ↦ (1 / (N : ℝ)) * ∑ i : Fin N, |f i ω|) 2 μ) :
    ∫ ω, ((1 / (N : ℝ)) * ∑ i : Fin N,
        |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ p) ^ (2 / p) ∂μ ≤
      bourgainDavisConst p ^ 2 *
        ∫ ω, ((1 / (N : ℝ)) * ∑ i : Fin N, |f i ω|) ^ 2 ∂μ := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  simpa only [Fintype.card_fin] using bourgain_davis_fintype hp0 hp1 ha_meas ha_bdd hf
    (by simpa only [Fintype.card_fin] using hF)

/-- **Bourgain–Davis martingale transform inequality at $p = 1 / 2$** over `Fin n` ($1 \le n$)
with natural fourth power:
$\int_\Omega (\frac{1}{n} \sum_{i=1}^n |Tf_i|^{1/2})^4 \, d\mu \le
C_{1/2}^2 \int_\Omega (\frac{1}{n} \sum_{i=1}^n |f_i|)^2 \, d\mu$. -/
theorem bourgain_davis_half
    {a : ℕ → Ω → ℝ} {m : ℕ}
    (ha_meas : ∀ k < m, StronglyMeasurable[ℱ k] (a (k + 1)))
    (ha_bdd : ∀ k < m, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {f : Fin n → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hF : MemLp (fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, |f i ω|) 2 μ) :
    ∫ ω, ((1 / (n : ℝ)) * ∑ i : Fin n,
        |condExpMartingaleTransform μ ℱ a m (f i) ω| ^ (1 / 2 : ℝ)) ^ 4 ∂μ ≤
      bourgainDavisConst (1 / 2) ^ 2 *
        ∫ ω, ((1 / (n : ℝ)) * ∑ i : Fin n, |f i ω|) ^ 2 ∂μ := by
  simpa only [show (2 : ℝ) / (1 / 2 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using
    bourgain_davis (p := 1 / 2) (by norm_num) (by norm_num) ha_meas ha_bdd hn hf hF

end MainInequalities

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness for `bourgain_davis` on a two-point probability space: there exist a
probability space, nontrivial filtration, predictable multiplier, and non-constant functions such
that both sides of the Bourgain–Davis inequality are strictly positive. -/
theorem exists_bourgain_davis_pos :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (a : ℕ → Bool → ℝ) (f : Fin 2 → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ k < 1, StronglyMeasurable[ℱ k] (a (k + 1))) ∧
      (∀ k < 1, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1) ∧
      (∀ i, Integrable (f i) μ) ∧
      MemLp (fun ω ↦ (1 / (2 : ℝ)) * ∑ i : Fin 2, |f i ω|) 2 μ ∧
      0 < ∫ ω, ((1 / (2 : ℝ)) * ∑ i : Fin 2,
          |condExpMartingaleTransform μ ℱ a 1 (f i) ω| ^ (1 / 2 : ℝ)) ^ 4 ∂μ ∧
      ∫ ω, ((1 / (2 : ℝ)) * ∑ i : Fin 2,
          |condExpMartingaleTransform μ ℱ a 1 (f i) ω| ^ (1 / 2 : ℝ)) ^ 4 ∂μ ≤
        bourgainDavisConst (1 / 2) ^ 2 *
          ∫ ω, ((1 / (2 : ℝ)) * ∑ i : Fin 2, |f i ω|) ^ 2 ∂μ := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq
        | 0 => ⊥
        | _ + 1 => ⊤
      mono' := by
        intro i j hij
        rcases i with _ | i <;> rcases j with _ | j <;> first | exact le_rfl | exact bot_le | omega
      le' := fun _ _ _ ↦ MeasurableSet.of_discrete }
  let a : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let f : Fin 2 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  have ha_meas : ∀ k < 1, StronglyMeasurable[ℱ k] (a (k + 1)) := fun _ _ ↦ stronglyMeasurable_const
  have ha_bdd : ∀ k < 1, ∀ᵐ ω ∂μ, |a (k + 1) ω| ≤ 1 := fun _ _ ↦ ae_of_all _ fun _ ↦ by simp [a]
  have hf_int : ∀ i, Integrable (f i) μ := fun _ ↦ Integrable.of_finite
  have hF_L2 : MemLp (fun ω ↦ (1 / (2 : ℝ)) * ∑ i : Fin 2, |f i ω|) 2 μ := MemLp.of_discrete
  refine ⟨μ, ℱ, a, f, hprob, ha_meas, ha_bdd, hf_int, hF_L2, ?_,
    bourgain_davis_half ha_meas ha_bdd (by decide) hf_int hF_L2⟩
  have hce1 : ∀ i, μ[f i | ℱ 1] =ᵐ[μ] f i := fun i ↦
    (condExp_of_stronglyMeasurable (ℱ.le 1)
      (Measurable.stronglyMeasurable fun _ _ ↦ trivial) (hf_int i)).eventuallyEq
  have hae : (fun ω ↦ ((1 / (2 : ℝ)) * ∑ i : Fin 2,
        |condExpMartingaleTransform μ ℱ a 1 (f i) ω| ^ (1 / 2 : ℝ)) ^ 4) =ᵐ[μ]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hce1 0] with b hb0
    simp only [a, condExpMartingaleTransform_const_one, Fin.sum_univ_two, hb0, f]
    cases b <;> norm_num
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact zero_lt_one

end Witness

end Papers.arxiv_2609_31542
