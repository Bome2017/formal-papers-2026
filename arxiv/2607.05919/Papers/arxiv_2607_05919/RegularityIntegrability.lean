/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.SuperSolutions
public import Papers.arxiv_2607_05919.CoulombKernel
public import Papers.arxiv_2607_05919.Defs

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Regularity Lifting, Optimal Integrability, and Decay at Infinity for `arXiv:2607.05919`

This module formalizes Section 4.1 (`20236.tex:1135-1341`) of Tiantian Zhou and Yutian Lei,
*"Distribution solutions of a static dispersion Schrödinger equation"* (`arXiv:2607.05919`):

- `memLp_coulombKernel_of_three_lt`: $L^p(\mathbb{R}^3)$ membership of the modified Coulomb
  kernel $\mathcal{K}_a$ for every $p > 3$.
- `memLp_of_isScaledIntegralSolAE`: regularity lifting (Step 1) via the Hardy–Littlewood–Sobolev
  inequality (`TauCeti.exists_eLpNorm_rieszPotential_le`) and contraction iteration in
  $L^{p_0} \cap L^s$, yielding $u \in L^s(\mathbb{R}^3)$ for every $s > 3$.
- `memLp_top_of_isScaledIntegralSolAE` and `exists_le_of_isIntegralSol`: boundedness
  $u \in L^\infty(\mathbb{R}^3)$ (Step 2).
- `not_memLp_of_le_three_of_isScaledIntegralSolAE`: optimality of the threshold $3$, i.e.
  $u \notin L^s(\mathbb{R}^3)$ for all $0 < s \le 3$ (Step 3).
- `th11_i_scaled_ae` and `th11_i`: Theorem `\ref{th11}`(i) (`20236.tex:378-379`).
- `th2_1` and `continuous_of_isIntegralSol`: Theorem `\ref{th2.1}` (`20236.tex:1274-1341`),
  showing $u(x) \to 0$ as $\|x\| \to \infty$ (together with global Lipschitz continuity).

All results are proved under standard Lean axioms.

## Source correspondence

- Theorem `\ref{th11}`(i) (`20236.tex:378-379`, proof `20236.tex:1140-1268`):
  `memLp_of_isScaledIntegralSolAE`, `memLp_top_of_isScaledIntegralSolAE`,
  `not_memLp_of_le_three_of_isScaledIntegralSolAE`, `th11_i_scaled_ae`, `th11_i`.
- Theorem `\ref{th2.1}` (`20236.tex:1274-1341`): `th2_1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Conversion Helpers and Coulomb Kernel $L^p$ Membership -/

/-- Any almost-everywhere solution of the unscaled integral equation is a scaled solution with
scaling constant $1$. -/
theorem IsIntegralSolAE.toScaled {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSolAE a q u) : IsScaledIntegralSolAE a 1 q u :=
  IsScaledIntegralSolAE.mk' h.aestronglyMeasurable h.ae_pos h.ae_integrable
    (h.ae_eq.mono fun _ hx ↦ by simpa using hx)

/-- Any pointwise solution of the unscaled integral equation is an almost-everywhere scaled
solution with scaling constant $1$. -/
theorem IsIntegralSol.toScaledAE {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSol a q u) : IsScaledIntegralSolAE a 1 q u :=
  h.toAE.toScaled

/-- The modified Coulomb kernel $\mathcal{K}_a$ belongs to $L^p(\mathbb{R}^3)$ for every $p > 3$
and $a > 0$. -/
theorem memLp_coulombKernel_of_three_lt {a p : ℝ} (ha : 0 < a) (hp : 3 < p) :
    MemLp (coulombKernel a) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hmeas : AEStronglyMeasurable (coulombKernel a) volume :=
    (continuous_coulombKernel ha).aestronglyMeasurable
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_netop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖coulombKernel a x‖ ^ p)
      (closedBall 0 1) volume := by
    refine (integrableOn_const (C := (a⁻¹) ^ p)
      (hs := measure_closedBall_lt_top.ne)).mono'
      (hmeas.norm.aemeasurable.pow_const p).aestronglyMeasurable.restrict ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (coulombKernel_nonneg ha.le x)]
    exact Real.rpow_le_rpow (coulombKernel_nonneg ha.le x) (coulombKernel_le_inv ha x) hp0.le
  have hcompl : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖coulombKernel a x‖ ^ p)
      (closedBall 0 1)ᶜ volume := by
    have hpow : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-p))
        (closedBall 0 1)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
        finrank_euclideanSpace_fin]
      push_cast
      linarith
    refine hpow.mono' (hmeas.norm.aemeasurable.pow_const p).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (coulombKernel_nonneg ha.le x)]
    calc (coulombKernel a x) ^ p
        ≤ (‖x‖⁻¹) ^ p :=
            Real.rpow_le_rpow (coulombKernel_nonneg ha.le x)
              (coulombKernel_le_inv_norm ha hx0) hp0.le
      _ = ‖x‖ ^ (-p) := by rw [Real.inv_rpow (norm_nonneg x), Real.rpow_neg (norm_nonneg x)]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖coulombKernel a x‖ ^ p) volume :=
    integrableOn_univ.mp (by rw [← union_compl_self (closedBall 0 1)]; exact hball.union hcompl)
  change eLpNorm (coulombKernel a) (ENNReal.ofReal p) volume < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_netop hmeas,
    ENNReal.toReal_ofReal hp0.le]
  have hlt := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x : EuclideanSpace ℝ (Fin 3) ↦
      Real.rpow_nonneg (norm_nonneg (coulombKernel a x)) p)).mp hint.hasFiniteIntegral
  refine lt_of_le_of_lt ?_ hlt
  refine lintegral_mono fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal (coulombKernel_nonneg ha.le x),
    Real.norm_of_nonneg (coulombKernel_nonneg ha.le x),
    ENNReal.ofReal_rpow_of_nonneg (coulombKernel_nonneg ha.le x) hp0.le]

/-! ### Private Helpers for Regularity Lifting -/

section RegularityLiftingHelpers

private lemma aestronglyMeasurable_coulombConv {a : ℝ} (ha : 0 < a)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∫ y : EuclideanSpace ℝ (Fin 3),
        coulombKernel a (x - y) * g y) volume := by
  have hK : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      coulombKernel a (p.1 - p.2) :=
    (continuous_coulombKernel ha).comp (continuous_fst.sub continuous_snd)
  have hprod : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel a (p.1 - p.2) * g p.2) (volume.prod volume) :=
    hK.aestronglyMeasurable.mul hg.comp_snd
  exact hprod.integral_prod_right'

private lemma lintegral_enorm_coulombKernel_mul_le_riesz {a : ℝ} (ha : 0 < a)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3), ‖coulombKernel a (x - y) * g y‖ₑ ∂volume ≤
      TauCeti.rieszPotential volume 2 g x := by
  rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin]
  refine lintegral_mono_ae ?_
  have hne : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume, y ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with y hy
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
  rw [eNorm_mul]
  gcongr
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
  have hK_le : ‖coulombKernel a (x - y)‖ₑ ≤ ENNReal.ofReal (‖x - y‖⁻¹) := by
    rw [Real.eNorm_eq_ofReal (coulombKernel_nonneg ha.le _)]
    exact ENNReal.ofReal_le_ofReal (coulombKernel_le_inv_norm ha hxy)
  calc ‖coulombKernel a (x - y)‖ₑ
      ≤ ENNReal.ofReal (‖x - y‖⁻¹) := hK_le
    _ = ‖x - y‖ₑ⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hnorm_pos, ofReal_norm]
    _ = ‖x - y‖ₑ ^ ((2 : ℝ) - (3 : ℕ)) := by
        norm_num [ENNReal.rpow_neg_one]

private lemma enorm_integral_coulombKernel_mul_le_riesz {a : ℝ} (ha : 0 < a)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * g y‖ₑ ≤
      TauCeti.rieszPotential volume 2 g x :=
  (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_enorm_coulombKernel_mul_le_riesz ha g x)

private lemma ae_integrable_coulombKernel_mul_of_eLpNorm_riesz_lt_top {a : ℝ} (ha : 0 < a)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : AEStronglyMeasurable g volume) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hfin : eLpNorm (TauCeti.rieszPotential volume 2 g) p volume < ∞) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume,
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ coulombKernel a (x - y) * g y) volume := by
  have hmeas_rp : AEMeasurable (TauCeti.rieszPotential volume 2 g) volume :=
    TauCeti.aemeasurable_rieszPotential hg.eNorm
  have hae_lt : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume,
      TauCeti.rieszPotential volume 2 g x < ∞ := by
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp
      hmeas_rp.aestronglyMeasurable).mp hfin
    have h1 := ae_lt_top' (hmeas_rp.pow_const p.toReal) (by simpa using hlt.ne)
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    filter_upwards [h1] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hx
    exact hx.ne rfl
  filter_upwards [hae_lt] with x hx
  have hK_meas : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ coulombKernel a (x - y) :=
    (continuous_coulombKernel ha).comp (continuous_const.sub continuous_id)
  refine ⟨hK_meas.aestronglyMeasurable.mul hg, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (lintegral_enorm_coulombKernel_mul_le_riesz ha g x).trans_lt hx

private lemma exists_hls_const {t : ℝ} (ht : 3 < t) :
    ∃ C : ℝ≥0, ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      eLpNorm (TauCeti.rieszPotential volume 2 g) (ENNReal.ofReal t) volume ≤
        (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal (3 * t / (3 + 2 * t))) volume := by
  have ht0 : 0 < t := by linarith
  let r : ℝ := 3 * t / (3 + 2 * t)
  have hr_gt1 : 1 < r := by
    dsimp only [r]
    rw [one_lt_div (by linarith)]
    linarith
  have hr0 : 0 < r := zero_lt_one.trans hr_gt1
  let r_nn : ℝ≥0 := ⟨r, hr0.le⟩
  let t_nn : ℝ≥0 := ⟨t, ht0.le⟩
  have hr_nn : (1 : ℝ≥0) < r_nn := by exact_mod_cast hr_gt1
  have hrel : (t_nn : ℝ)⁻¹ = (r_nn : ℝ)⁻¹ - (2 : ℝ) /
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    change t⁻¹ = (3 * t / (3 + 2 * t))⁻¹ - 2 / (3 : ℕ)
    have h1 : (3 + 2 * t : ℝ) ≠ 0 := by linarith
    field_simp [ht0.ne', h1]
    ring
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszPotential_le
    (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) volume (by norm_num : (0 : ℝ) < 2) hr_nn hrel
  refine ⟨C, fun g ↦ ?_⟩
  have ht_eq : ENNReal.ofReal t = (t_nn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal ht0.le]; rfl
  have hr_eq : ENNReal.ofReal (3 * t / (3 + 2 * t)) = (r_nn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr0.le]; rfl
  rw [ht_eq, hr_eq]
  exact hC g

private lemma holderTriple_three_half {t : ℝ} (ht : 3 < t) :
    ENNReal.HolderTriple (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal t)
      (ENNReal.ofReal (3 * t / (3 + 2 * t))) := by
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < 3 * t / (3 + 2 * t) := by positivity
  let p_nn : ℝ≥0 := ⟨3 / 2, by norm_num⟩
  let t_nn : ℝ≥0 := ⟨t, ht0.le⟩
  let r_nn : ℝ≥0 := ⟨3 * t / (3 + 2 * t), hr0.le⟩
  have hp_eq : ENNReal.ofReal (3 / 2 : ℝ) = (p_nn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; rfl
  have ht_eq : ENNReal.ofReal t = (t_nn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal ht0.le]; rfl
  have hr_eq : ENNReal.ofReal (3 * t / (3 + 2 * t)) = (r_nn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr0.le]; rfl
  have hr_nn_ne : r_nn ≠ 0 := by
    intro h
    have hval : (r_nn : ℝ) = 0 := by rw [h]; rfl
    exact hr0.ne' hval
  rw [hp_eq, ht_eq, hr_eq, ENNReal.holderTriple_coe_iff hr_nn_ne, ← NNReal.holderTriple_coe_iff]
  refine ⟨?_, by change (0 : ℝ) < 3 / 2; norm_num, ht0⟩
  change (3 / 2 : ℝ)⁻¹ + t⁻¹ = (3 * t / (3 + 2 * t))⁻¹
  have h1 : (3 + 2 * t : ℝ) ≠ 0 := by linarith
  field_simp [ht0.ne', h1]
  ring

private lemma eLpNorm_rpow_sub_one_le {q : ℝ} (hq3 : 3 < q) {v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv_meas : AEStronglyMeasurable v volume)
    (hv_nn : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, 0 ≤ v x) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin 3) ↦ (v x) ^ (q - 1))
        (ENNReal.ofReal (3 / 2 : ℝ)) volume ≤
      eLpNorm v (ENNReal.ofReal (3 * (q - 1) / 2)) volume ^ (q - 1) := by
  have hq1 : 0 < q - 1 := by linarith
  have hp0 : 0 < 3 * (q - 1) / 2 := by linarith
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (v x) ^ (q - 1)) volume :=
    (hv_meas.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
  refine TauCeti.eLpNorm_le_eLpNorm_rpow hq1.le hmeas ?_ ?_
  · rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_mul hq1.le]
    congr 1
    field_simp [hq1.ne']
  · filter_upwards [hv_nn] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _), Real.norm_of_nonneg hx]

private lemma tendsto_eLpNorm_tail_zero {p₀ : ℝ} (hp₀ : 0 < p₀)
    {u u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_mem : MemLp u (ENNReal.ofReal p₀) volume)
    (hu₀_meas : Measurable u₀) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (Set.indicator {x : EuclideanSpace ℝ (Fin 3) | (n : ℝ) < u₀ x ∨ (n : ℝ) < ‖x‖} u)
        (ENNReal.ofReal p₀) volume) atTop (𝓝 0) := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun n ↦ {x | (n : ℝ) < u₀ x ∨ (n : ℝ) < ‖x‖}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    (measurableSet_lt measurable_const hu₀_meas).union
      (measurableSet_lt measurable_const continuous_norm.measurable)
  let F : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦ ‖Set.indicator (S n) u x‖ ^ p₀
  have hp_ne0 : ENNReal.ofReal p₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hp_netop : ENNReal.ofReal p₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hbound_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖u x‖ ^ p₀) volume := by
    simpa [ENNReal.toReal_ofReal hp₀.le] using hu_mem.integrable_norm_rpow hp_ne0 hp_netop
  have hF_tendsto : Tendsto (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 3), F n x) atTop (𝓝 0) := by
    have h0 := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := F) (f := fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖u x‖ ^ p₀)
      (fun n ↦ ((hu_mem.aestronglyMeasurable.indicator (hS_meas n)).norm.aemeasurable.pow_const
        p₀).aestronglyMeasurable)
      hbound_int
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        simp only [F]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases hx : x ∈ S n
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, norm_zero, Real.zero_rpow hp₀.ne']
          exact Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (max (u₀ x) ‖x‖)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hle : max (u₀ x) ‖x‖ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
        have hnot : x ∉ S n := by
          simp only [S, mem_ofPred_eq, not_or, not_lt]
          exact ⟨(le_max_left _ _).trans hle.le, (le_max_right _ _).trans hle.le⟩
        simp [F, Set.indicator_of_notMem hnot, Real.zero_rpow hp₀.ne'])
    rw [integral_zero] at h0
    exact h0
  have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3), F n x))
      atTop (𝓝 0) := by
    have h1 : Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 3), F n x)
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hF_tendsto
    simpa [Function.comp_def] using h1
  have hrpow : Tendsto (fun n : ℕ ↦
      (ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3), F n x)) ^ p₀⁻¹) atTop (𝓝 0) := by
    have hc := ENNReal.continuous_rpow_const (y := p₀⁻¹)
    have h1 : Tendsto ((fun a : ℝ≥0∞ ↦ a ^ p₀⁻¹) ∘
        fun n : ℕ ↦ ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3), F n x))
        atTop (𝓝 ((0 : ℝ≥0∞) ^ p₀⁻¹)) :=
      (hc.tendsto 0).comp hofReal
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp₀)] using h1
  refine hrpow.congr fun n ↦ ?_
  have hmem_n : MemLp (Set.indicator (S n) u) (ENNReal.ofReal p₀) volume :=
    hu_mem.indicator (hS_meas n).nullMeasurableSet
  have hF_int : Integrable (F n) volume := by
    simpa [F, ENNReal.toReal_ofReal hp₀.le] using hmem_n.integrable_norm_rpow hp_ne0 hp_netop
  have hlint : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3), F n x) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), ‖Set.indicator (S n) u x‖ₑ ^ p₀ ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hF_int
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    simp only [F, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le, ofReal_norm]
  rw [hlint, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hmem_n.aestronglyMeasurable]
  simp [ENNReal.toReal_ofReal hp₀.le]

end RegularityLiftingHelpers

/-! ### Step 1: Regularity Lifting via Hardy–Littlewood–Sobolev -/

/-- Regularity lifting for positive almost-everywhere solutions of the scaled modified Coulomb
integral equation: membership in $L^{3(q-1)/2}(\mathbb{R}^3)$ implies membership in
$L^s(\mathbb{R}^3)$ for every $s > 3$. -/
theorem memLp_of_isScaledIntegralSolAE {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsScaledIntegralSolAE a c q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume)
    {s : ℝ} (hs : 3 < s) :
    MemLp u (ENNReal.ofReal s) volume := by
  have hq3 : 3 < q := by
    by_contra hle
    exact tha1_scaled_ae ha hc hq (not_lt.mp hle) hsol.toSuperSolAE
  let p₀ : ℝ := 3 * (q - 1) / 2
  have hp₀ : 3 < p₀ := by dsimp only [p₀]; linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hs_pos : 0 < s := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  obtain ⟨C_s, hC_s⟩ := exists_hls_const hs
  obtain ⟨C₀, hC₀⟩ := exists_hls_const hp₀
  let u₀ : EuclideanSpace ℝ (Fin 3) → ℝ := hsol.aestronglyMeasurable.mk u
  have hu₀_meas : Measurable u₀ := (hsol.aestronglyMeasurable.stronglyMeasurable_mk).measurable
  have hu_eq : u =ᵐ[volume] u₀ := hsol.aestronglyMeasurable.ae_eq_mk
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun n ↦ {x | (n : ℝ) < u₀ x ∨ (n : ℝ) < ‖x‖}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    (measurableSet_lt measurable_const hu₀_meas).union
      (measurableSet_lt measurable_const continuous_norm.measurable)
  have htail : Tendsto (fun n : ℕ ↦
      eLpNorm (Set.indicator (S n) u) (ENNReal.ofReal p₀) volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_tail_zero hp₀_pos hu_mem hu₀_meas
  have htail_pow : Tendsto (fun n : ℕ ↦
      eLpNorm (Set.indicator (S n) u) (ENNReal.ofReal p₀) volume ^ (q - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto ((fun a : ℝ≥0∞ ↦ a ^ (q - 1)) ∘
        fun n : ℕ ↦ eLpNorm (Set.indicator (S n) u) (ENNReal.ofReal p₀) volume)
        atTop (𝓝 ((0 : ℝ≥0∞) ^ (q - 1))) :=
      ((ENNReal.continuous_rpow_const (y := q - 1)).tendsto 0).comp htail
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hq1_pos] using h1
  have hscale_s : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal c * (C_s : ℝ≥0∞) *
        eLpNorm (Set.indicator (S n) u) (ENNReal.ofReal p₀) volume ^ (q - 1)) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul htail_pow
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)))
  have hscale_0 : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal c * (C₀ : ℝ≥0∞) *
        eLpNorm (Set.indicator (S n) u) (ENNReal.ofReal p₀) volume ^ (q - 1)) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul htail_pow
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)))
  have hhalf_pos : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal c * (C_s : ℝ≥0∞) *
        eLpNorm (Set.indicator (S n) u) (ENNReal.ofReal p₀) volume ^ (q - 1) ≤ 2⁻¹ ∧
      ENNReal.ofReal c * (C₀ : ℝ≥0∞) *
        eLpNorm (Set.indicator (S n) u) (ENNReal.ofReal p₀) volume ^ (q - 1) ≤ 2⁻¹ :=
    ((hscale_s.eventually (gt_mem_nhds hhalf_pos)).and
      (hscale_0.eventually (gt_mem_nhds hhalf_pos))).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
  obtain ⟨N, hN_s, hN_0⟩ := hev.exists
  let uA : EuclideanSpace ℝ (Fin 3) → ℝ := Set.indicator (S N) u
  let uB : EuclideanSpace ℝ (Fin 3) → ℝ := Set.indicator (S N)ᶜ u
  have huA_meas : AEStronglyMeasurable uA volume :=
    hsol.aestronglyMeasurable.indicator (hS_meas N)
  have huB_meas : AEStronglyMeasurable uB volume :=
    hsol.aestronglyMeasurable.indicator (hS_meas N).compl
  have huA_nn : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, 0 ≤ uA x := by
    filter_upwards [hsol.ae_pos] with x hx
    exact Set.indicator_nonneg (fun _ _ ↦ hx.le) x
  have huA_pow_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (uA y) ^ (q - 1)) volume :=
    (huA_meas.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
  have huB_pow_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (uB y) ^ q) volume :=
    (huB_meas.aemeasurable.pow_const q).aestronglyMeasurable
  let T : (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → ℝ) := fun w x ↦
    c * ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * ((uA y) ^ (q - 1) * w y)
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    c * ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * (uB y) ^ q
  -- General contraction and a.e. integrability estimate for `T` at any exponent `t > 3`
  have hT_bound : ∀ {t : ℝ} (ht : 3 < t) {C_t : ℝ≥0}
      (hC_t : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ,
        eLpNorm (TauCeti.rieszPotential volume 2 g) (ENNReal.ofReal t) volume ≤
          (C_t : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal (3 * t / (3 + 2 * t))) volume)
      (hN_t : ENNReal.ofReal c * (C_t : ℝ≥0∞) *
        eLpNorm uA (ENNReal.ofReal p₀) volume ^ (q - 1) ≤ 2⁻¹)
      {w : EuclideanSpace ℝ (Fin 3) → ℝ} (hw_meas : AEStronglyMeasurable w volume),
      eLpNorm (T w) (ENNReal.ofReal t) volume ≤ 2⁻¹ * eLpNorm w (ENNReal.ofReal t) volume ∧
      (MemLp w (ENNReal.ofReal t) volume →
        ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume,
          Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
            coulombKernel a (x - y) * ((uA y) ^ (q - 1) * w y)) volume) := by
    intro t ht C_t hC_t hN_t w hw_meas
    have ht0 : 0 < t := by linarith
    have : ENNReal.HolderTriple (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal t)
        (ENNReal.ofReal (3 * t / (3 + 2 * t))) := holderTriple_three_half ht
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (uA y) ^ (q - 1) * w y
    have hg_meas : AEStronglyMeasurable g volume := huA_pow_meas.mul hw_meas
    have hg_eLp : eLpNorm g (ENNReal.ofReal (3 * t / (3 + 2 * t))) volume ≤
        eLpNorm uA (ENNReal.ofReal p₀) volume ^ (q - 1) * eLpNorm w (ENNReal.ofReal t) volume := by
      have hmul := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
        (p := ENNReal.ofReal (3 / 2 : ℝ)) (q := ENNReal.ofReal t)
        (r := ENNReal.ofReal (3 * t / (3 + 2 * t)))
        (fun x y : ℝ ↦ x * y) 1 continuous_mul huA_pow_meas hw_meas
        (Filter.Eventually.of_forall fun x ↦ by simp [norm_mul])
      simp only [ENNReal.coe_one, one_mul] at hmul
      exact hmul.trans (by gcongr; exact eLpNorm_rpow_sub_one_le hq3 huA_meas huA_nn)
    have hrp_eLp : eLpNorm (TauCeti.rieszPotential volume 2 g) (ENNReal.ofReal t) volume ≤
        (C_t : ℝ≥0∞) * (eLpNorm uA (ENNReal.ofReal p₀) volume ^ (q - 1) *
          eLpNorm w (ENNReal.ofReal t) volume) :=
      (hC_t g).trans (by gcongr)
    have hT_le : eLpNorm (T w) (ENNReal.ofReal t) volume ≤
        2⁻¹ * eLpNorm w (ENNReal.ofReal t) volume := by
      let conv : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
        ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * g y
      have hconv_meas : AEStronglyMeasurable conv volume :=
        aestronglyMeasurable_coulombConv ha hg_meas
      have hT_eq : T w = c • conv := rfl
      calc eLpNorm (T w) (ENNReal.ofReal t) volume
          = ENNReal.ofReal c * eLpNorm conv (ENNReal.ofReal t) volume := by
            rw [hT_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc.le]
        _ ≤ ENNReal.ofReal c * eLpNorm (TauCeti.rieszPotential volume 2 g)
              (ENNReal.ofReal t) volume := by
            gcongr
            exact eLpNorm_mono_eNorm hconv_meas (enorm_integral_coulombKernel_mul_le_riesz ha g)
        _ ≤ ENNReal.ofReal c * ((C_t : ℝ≥0∞) *
              (eLpNorm uA (ENNReal.ofReal p₀) volume ^ (q - 1) *
                eLpNorm w (ENNReal.ofReal t) volume)) := by gcongr
        _ = (ENNReal.ofReal c * (C_t : ℝ≥0∞) *
              eLpNorm uA (ENNReal.ofReal p₀) volume ^ (q - 1)) *
              eLpNorm w (ENNReal.ofReal t) volume := by ring
        _ ≤ 2⁻¹ * eLpNorm w (ENNReal.ofReal t) volume := by gcongr
    refine ⟨hT_le, fun hw_mem ↦ ?_⟩
    have hrp_lt : eLpNorm (TauCeti.rieszPotential volume 2 g) (ENNReal.ofReal t) volume < ∞ := by
      refine hrp_eLp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
      have huA_lt : eLpNorm uA (ENNReal.ofReal p₀) volume < ∞ :=
        (hu_mem.indicator (hS_meas N).nullMeasurableSet).eLpNorm_lt_top
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq1_pos.le huA_lt.ne)
        hw_mem.eLpNorm_lt_top
    exact ae_integrable_coulombKernel_mul_of_eLpNorm_riesz_lt_top ha hg_meas
      (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top hrp_lt
  -- `F ∈ L^t` and a.e. integrability of `K_a(x - ·) * u_B^q` for any `t > 3`
  have hF_prop : ∀ {t : ℝ} (ht : 3 < t),
      MemLp F (ENNReal.ofReal t) volume ∧
      ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume,
        Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ coulombKernel a (x - y) * (uB y) ^ q)
          volume := by
    intro t ht
    have ht0 : 0 < t := by linarith
    obtain ⟨C_t, hC_t⟩ := exists_hls_const ht
    let r : ℝ := 3 * t / (3 + 2 * t)
    have huB_mem : MemLp (fun y : EuclideanSpace ℝ (Fin 3) ↦ (uB y) ^ q)
        (ENNReal.ofReal r) volume := by
      have hdom : MemLp (Set.indicator (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (N : ℝ))
          (fun _ ↦ (N : ℝ) ^ q)) (ENNReal.ofReal r) volume :=
        memLp_indicator_const (ENNReal.ofReal r)
          (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
            (ε := (N : ℝ))).nullMeasurableSet
          ((N : ℝ) ^ q) (Or.inr measure_closedBall_lt_top.ne)
      refine hdom.mono' huB_pow_meas ?_
      filter_upwards [hsol.ae_pos, hu_eq] with y hy hy_eq
      by_cases hyS : y ∈ S N
      · have hzero : uB y = 0 := Set.indicator_of_notMem (by simpa using hyS) u
        rw [hzero, Real.zero_rpow hq.ne', norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg N) q) y
      · have hmem : y ∈ (S N)ᶜ := hyS
        have hnot : ¬ ((N : ℝ) < u₀ y ∨ (N : ℝ) < ‖y‖) := by simpa [S] using hyS
        push Not at hnot
        have hball : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (N : ℝ) := by
          simpa [mem_closedBall, dist_zero_right] using hnot.2
        have huB_eq : uB y = u y := Set.indicator_of_mem hmem u
        rw [huB_eq, Set.indicator_of_mem hball,
          Real.norm_of_nonneg (Real.rpow_nonneg hy.le q)]
        exact Real.rpow_le_rpow hy.le (hy_eq.symm ▸ hnot.1) hq.le
    have hrp_lt : eLpNorm (TauCeti.rieszPotential volume 2
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (uB y) ^ q)) (ENNReal.ofReal t) volume < ∞ :=
      (hC_t _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top huB_mem.eLpNorm_lt_top)
    have hF_eLp : eLpNorm F (ENNReal.ofReal t) volume < ∞ := by
      let convB : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
        ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * (uB y) ^ q
      have hconvB_meas : AEStronglyMeasurable convB volume :=
        aestronglyMeasurable_coulombConv ha huB_pow_meas
      have hF_eq : F = c • convB := rfl
      calc eLpNorm F (ENNReal.ofReal t) volume
          = ENNReal.ofReal c * eLpNorm convB (ENNReal.ofReal t) volume := by
            rw [hF_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc.le]
        _ ≤ ENNReal.ofReal c *
              eLpNorm (TauCeti.rieszPotential volume 2
                (fun y : EuclideanSpace ℝ (Fin 3) ↦ (uB y) ^ q)) (ENNReal.ofReal t) volume := by
            gcongr
            exact eLpNorm_mono_eNorm hconvB_meas
              (enorm_integral_coulombKernel_mul_le_riesz ha _)
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrp_lt
    exact ⟨hF_eLp,
      ae_integrable_coulombKernel_mul_of_eLpNorm_riesz_lt_top ha huB_pow_meas
        (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top hrp_lt⟩
  obtain ⟨hF_p₀, hF_int⟩ := hF_prop hp₀
  obtain ⟨hF_s, _⟩ := hF_prop hs
  -- Fixed-point equation `u =ᵐ T u + F`
  have hu_fp : u =ᵐ[volume] fun x ↦ T u x + F x := by
    have hu_intT := (hT_bound hp₀ hC₀ hN_0 hsol.aestronglyMeasurable).2 hu_mem
    have hsplit : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume,
        (u y) ^ q = (uA y) ^ (q - 1) * u y + (uB y) ^ q := by
      filter_upwards [hsol.ae_pos] with y hy
      by_cases hyS : y ∈ S N
      · have hA : uA y = u y := Set.indicator_of_mem hyS u
        have hB : uB y = 0 := Set.indicator_of_notMem (by simpa using hyS) u
        rw [hA, hB, Real.zero_rpow hq.ne', add_zero]
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        rw [Real.rpow_add hy, Real.rpow_one]
      · have hA : uA y = 0 := Set.indicator_of_notMem hyS u
        have hB : uB y = u y := Set.indicator_of_mem (by simpa using hyS) u
        rw [hA, hB, Real.zero_rpow hq1_pos.ne', zero_mul, zero_add]
    filter_upwards [hsol.ae_eq, hu_intT, hF_int] with x hx hixA hixB
    rw [hx]
    have hint_eq : ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * (u y) ^ q =
        ∫ y : EuclideanSpace ℝ (Fin 3),
          (coulombKernel a (x - y) * ((uA y) ^ (q - 1) * u y) +
            coulombKernel a (x - y) * (uB y) ^ q) := by
      refine integral_congr_ae ?_
      filter_upwards [hsplit] with y hy
      rw [hy, mul_add]
    rw [hint_eq, integral_add hixA hixB, mul_add]
  -- Linearity of `T` on `L^t`
  have hT_sub_p₀ : ∀ {w₁ w₂ : EuclideanSpace ℝ (Fin 3) → ℝ},
      MemLp w₁ (ENNReal.ofReal p₀) volume → MemLp w₂ (ENNReal.ofReal p₀) volume →
      (fun x ↦ T w₁ x - T w₂ x) =ᵐ[volume] T (w₁ - w₂) := by
    intro w₁ w₂ hw₁ hw₂
    have hi₁ := (hT_bound hp₀ hC₀ hN_0 hw₁.aestronglyMeasurable).2 hw₁
    have hi₂ := (hT_bound hp₀ hC₀ hN_0 hw₂.aestronglyMeasurable).2 hw₂
    filter_upwards [hi₁, hi₂] with x hx₁ hx₂
    simp only [T, Pi.sub_apply]
    rw [← mul_sub, ← integral_sub hx₁ hx₂]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  have hT_sub_s : ∀ {w₁ w₂ : EuclideanSpace ℝ (Fin 3) → ℝ},
      MemLp w₁ (ENNReal.ofReal s) volume → MemLp w₂ (ENNReal.ofReal s) volume →
      (fun x ↦ T w₁ x - T w₂ x) =ᵐ[volume] T (w₁ - w₂) := by
    intro w₁ w₂ hw₁ hw₂
    have hi₁ := (hT_bound hs hC_s hN_s hw₁.aestronglyMeasurable).2 hw₁
    have hi₂ := (hT_bound hs hC_s hN_s hw₂.aestronglyMeasurable).2 hw₂
    filter_upwards [hi₁, hi₂] with x hx₁ hx₂
    simp only [T, Pi.sub_apply]
    rw [← mul_sub, ← integral_sub hx₁ hx₂]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  -- Contraction iteration `w 0 = F`, `w (n + 1) = T (w n) + F`
  let w : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := Nat.rec F (fun _ prev x ↦ T prev x + F x)
  have hw_mem : ∀ n : ℕ, MemLp (w n) (ENNReal.ofReal p₀) volume ∧
      MemLp (w n) (ENNReal.ofReal s) volume := by
    intro n
    induction n with
    | zero => exact ⟨hF_p₀, hF_s⟩
    | succ n ih =>
      have hTp₀ : MemLp (T (w n)) (ENNReal.ofReal p₀) volume :=
        ((hT_bound hp₀ hC₀ hN_0 ih.1.aestronglyMeasurable).1).trans_lt
          (ENNReal.mul_lt_top (by norm_num) ih.1.eLpNorm_lt_top)
      have hTs : MemLp (T (w n)) (ENNReal.ofReal s) volume :=
        ((hT_bound hs hC_s hN_s ih.2.aestronglyMeasurable).1).trans_lt
          (ENNReal.mul_lt_top (by norm_num) ih.2.eLpNorm_lt_top)
      exact ⟨hTp₀.add hF_p₀, hTs.add hF_s⟩
  -- Geometric decay of `‖w (n + 1) - w n‖_{L^s}`
  have hw_step_s : ∀ n : ℕ,
      eLpNorm (w (n + 1) - w n) (ENNReal.ofReal s) volume ≤
        (2⁻¹ : ℝ≥0∞) ^ n * eLpNorm (T F) (ENNReal.ofReal s) volume := by
    intro n
    induction n with
    | zero =>
      have hsub : w (0 + 1) - w 0 = T F := by ext x; simp [w]
      rw [hsub, pow_zero, one_mul]
    | succ n ih =>
      have hdiff : w (n + 2) - w (n + 1) = fun x ↦ T (w (n + 1)) x - T (w n) x := by
        ext x; simp [w]
      have hae : w (n + 2) - w (n + 1) =ᵐ[volume] T (w (n + 1) - w n) := by
        rw [hdiff]
        exact hT_sub_s (hw_mem (n + 1)).2 (hw_mem n).2
      calc eLpNorm (w (n + 2) - w (n + 1)) (ENNReal.ofReal s) volume
          = eLpNorm (T (w (n + 1) - w n)) (ENNReal.ofReal s) volume := eLpNorm_congr_ae hae
        _ ≤ 2⁻¹ * eLpNorm (w (n + 1) - w n) (ENNReal.ofReal s) volume :=
            (hT_bound hs hC_s hN_s ((hw_mem (n + 1)).2.sub (hw_mem n).2).aestronglyMeasurable).1
        _ ≤ 2⁻¹ * ((2⁻¹ : ℝ≥0∞) ^ n * eLpNorm (T F) (ENNReal.ofReal s) volume) := by gcongr
        _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) * eLpNorm (T F) (ENNReal.ofReal s) volume := by
            rw [pow_succ', mul_assoc]
  -- Geometric decay of `‖u - w n‖_{L^{p₀}}`
  have hu_step_p₀ : ∀ n : ℕ,
      eLpNorm (u - w n) (ENNReal.ofReal p₀) volume ≤
        (2⁻¹ : ℝ≥0∞) ^ n * eLpNorm (u - F) (ENNReal.ofReal p₀) volume := by
    intro n
    induction n with
    | zero => simp [w]
    | succ n ih =>
      have h1 : u - w (n + 1) =ᵐ[volume] fun x ↦ T u x - T (w n) x := by
        filter_upwards [hu_fp] with x hx
        simp only [Pi.sub_apply, w]
        linarith
      have hae : u - w (n + 1) =ᵐ[volume] T (u - w n) :=
        h1.trans (hT_sub_p₀ hu_mem (hw_mem n).1)
      calc eLpNorm (u - w (n + 1)) (ENNReal.ofReal p₀) volume
          = eLpNorm (T (u - w n)) (ENNReal.ofReal p₀) volume := eLpNorm_congr_ae hae
        _ ≤ 2⁻¹ * eLpNorm (u - w n) (ENNReal.ofReal p₀) volume :=
            (hT_bound hp₀ hC₀ hN_0 (hu_mem.sub (hw_mem n).1).aestronglyMeasurable).1
        _ ≤ 2⁻¹ * ((2⁻¹ : ℝ≥0∞) ^ n * eLpNorm (u - F) (ENNReal.ofReal p₀) volume) := by gcongr
        _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) * eLpNorm (u - F) (ENNReal.ofReal p₀) volume := by
            rw [pow_succ', mul_assoc]
  -- `w n` converges in `Lp ℝ (ENNReal.ofReal s) volume` to some `vStar`
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  let W : ℕ → Lp ℝ (ENNReal.ofReal s) volume := fun n ↦ (hw_mem n).2.toLp (w n)
  have hTF_s : eLpNorm (T F) (ENNReal.ofReal s) volume < ∞ :=
    ((hT_bound hs hC_s hN_s hF_s.aestronglyMeasurable).1).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hF_s.eLpNorm_lt_top)
  have hW_cauchy : CauchySeq W := by
    refine cauchySeq_of_le_geometric (2⁻¹ : ℝ)
      (eLpNorm (T F) (ENNReal.ofReal s) volume).toReal (by norm_num) fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev, Lp.norm_def]
    have hae_sub : ⇑(W (n + 1) - W n) =ᵐ[volume] w (n + 1) - w n := by
      filter_upwards [Lp.coeFn_sub (W (n + 1)) (W n),
        MemLp.coeFn_toLp (hw_mem (n + 1)).2, MemLp.coeFn_toLp (hw_mem n).2] with x hx1 hx2 hx3
      simp only [Pi.sub_apply, W] at hx1 ⊢
      rw [hx1, hx2, hx3]
    rw [eLpNorm_congr_ae hae_sub]
    have hbound := hw_step_s n
    have hfin_rhs : (2⁻¹ : ℝ≥0∞) ^ n * eLpNorm (T F) (ENNReal.ofReal s) volume ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hTF_s.ne
    have hle_real := ENNReal.toReal_mono hfin_rhs hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at hle_real
    have h2 : (2⁻¹ : ℝ≥0∞).toReal = (2⁻¹ : ℝ) := by norm_num
    simpa [h2, mul_comm] using hle_real
  obtain ⟨vStar, hvStar⟩ := cauchySeq_tendsto_of_complete hW_cauchy
  have hvStar_eLp : Tendsto (fun n : ℕ ↦
      eLpNorm (w n - (vStar : EuclideanSpace ℝ (Fin 3) → ℝ)) (ENNReal.ofReal s) volume)
      atTop (𝓝 0) := by
    have hdist : Tendsto (fun n : ℕ ↦ dist (W n) vStar) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hvStar
    have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (dist (W n) vStar)) atTop (𝓝 0) := by
      have h1 : Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ dist (W n) vStar)
          atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hdist
      simpa [Function.comp_def] using h1
    refine hofReal.congr fun n ↦ ?_
    rw [dist_eq_norm, Lp.norm_def]
    have hae_sub : ⇑(W n - vStar) =ᵐ[volume] w n - (vStar : EuclideanSpace ℝ (Fin 3) → ℝ) := by
      filter_upwards [Lp.coeFn_sub (W n) vStar, MemLp.coeFn_toLp (hw_mem n).2] with x hx1 hx2
      simp only [Pi.sub_apply, W] at hx1 ⊢
      rw [hx1, hx2]
    rw [eLpNorm_congr_ae hae_sub,
      ENNReal.ofReal_toReal ((hw_mem n).2.sub (Lp.memLp vStar)).eLpNorm_ne_top]
  -- `w n → u` in `L^{p₀}`
  have hu_eLp : Tendsto (fun n : ℕ ↦ eLpNorm (w n - u) (ENNReal.ofReal p₀) volume)
      atTop (𝓝 0) := by
    have hgeom : Tendsto (fun n : ℕ ↦
        (2⁻¹ : ℝ≥0∞) ^ n * eLpNorm (u - F) (ENNReal.ofReal p₀) volume) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      simpa using ENNReal.Tendsto.mul_const hpow (Or.inr (hu_mem.sub hF_p₀).eLpNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hneg : w n - u = -(u - w n) := by ext x; simp
    rw [hneg, eLpNorm_neg]
    exact hu_step_p₀ n
  -- Pass to a.e.-convergent subsequences to identify `u =ᵐ vStar`
  have hmeas_u : TendstoInMeasure volume w atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hp₀_pos).ne' hu_eLp
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_u.exists_seq_tendsto_ae
  have hvStar_sub : Tendsto (fun k : ℕ ↦
      eLpNorm (w (ns k) - (vStar : EuclideanSpace ℝ (Fin 3) → ℝ)) (ENNReal.ofReal s) volume)
      atTop (𝓝 0) :=
    hvStar_eLp.comp hns_mono.tendsto_atTop
  have hmeas_v : TendstoInMeasure volume (fun k ↦ w (ns k)) atTop
      (vStar : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hs_pos).ne' hvStar_sub
  obtain ⟨ms, hms_mono, hms_ae⟩ := hmeas_v.exists_seq_tendsto_ae
  have hu_eq_v : (vStar : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] u := by
    filter_upwards [hns_ae, hms_ae] with x hxu hxv
    exact tendsto_nhds_unique hxv (hxu.comp hms_mono.tendsto_atTop)
  exact (Lp.memLp vStar).ae_eq hu_eq_v

/-! ### Step 2: $L^\infty$ Boundedness and Global Integrability of $u^q$ -/

/-- For any positive almost-everywhere solution of the scaled modified Coulomb integral equation
in $L^{3(q-1)/2}(\mathbb{R}^3)$, the nonlinearity $u^q$ is globally integrable on
$\mathbb{R}^3$. -/
theorem integrable_rpow_of_isScaledIntegralSolAE {a c q : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hq : 0 < q) {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsScaledIntegralSolAE a c q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ q) volume := by
  have hq3 : 3 < q := by
    by_contra hle
    exact tha1_scaled_ae ha hc hq (not_lt.mp hle) hsol.toSuperSolAE
  have hu_q : MemLp u (ENNReal.ofReal q) volume :=
    memLp_of_isScaledIntegralSolAE ha hc hq hsol hu_mem hq3
  have hint_norm : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖u y‖ ^ q) volume := by
    simpa [ENNReal.toReal_ofReal hq.le] using
      hu_q.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  refine hint_norm.congr ?_
  filter_upwards [hsol.ae_pos] with y hy
  rw [Real.norm_of_nonneg hy.le]

/-- Global $L^\infty$ boundedness for positive almost-everywhere solutions of the scaled modified
Coulomb integral equation belonging to $L^{3(q-1)/2}(\mathbb{R}^3)$. -/
theorem memLp_top_of_isScaledIntegralSolAE {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsScaledIntegralSolAE a c q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    MemLp u ∞ volume := by
  have huq_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ q) volume :=
    integrable_rpow_of_isScaledIntegralSolAE ha hc hq hsol hu_mem
  refine memLp_top_of_bound hsol.aestronglyMeasurable
    (c * a⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 3), (u y) ^ q) ?_
  filter_upwards [hsol.ae_pos, hsol.ae_integrable, hsol.ae_eq] with x hx_pos hx_int hx_eq
  rw [Real.norm_of_nonneg hx_pos.le, hx_eq]
  have hle : ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * (u y) ^ q ≤
      ∫ y : EuclideanSpace ℝ (Fin 3), a⁻¹ * (u y) ^ q := by
    refine integral_mono_ae hx_int (huq_int.const_mul a⁻¹) ?_
    filter_upwards [hsol.ae_pos] with y hy
    exact mul_le_mul_of_nonneg_right (coulombKernel_le_inv ha (x - y))
      (Real.rpow_nonneg hy.le q)
  rw [integral_const_mul] at hle
  calc c * ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * (u y) ^ q
      ≤ c * (a⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 3), (u y) ^ q) :=
        mul_le_mul_of_nonneg_left hle hc.le
    _ = c * a⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 3), (u y) ^ q := by ring

/-- Pointwise uniform upper bound for positive solutions of the modified Coulomb integral
equation belonging to $L^{3(q-1)/2}(\mathbb{R}^3)$. -/
theorem exists_le_of_isIntegralSol {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), u x ≤ M := by
  have huq_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ q) volume :=
    integrable_rpow_of_isScaledIntegralSolAE ha zero_lt_one hq hsol.toScaledAE hu_mem
  refine ⟨a⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 3), (u y) ^ q, fun x ↦ ?_⟩
  rw [hsol.eq x, ← integral_const_mul]
  refine integral_mono (hsol.integrable x) (huq_int.const_mul a⁻¹) fun y ↦ ?_
  exact mul_le_mul_of_nonneg_right (coulombKernel_le_inv ha (x - y))
    (Real.rpow_nonneg (hsol.pos y).le q)

/-! ### Step 3: Optimality of the Integrability Threshold $3$ -/

/-- Optimality of the threshold $3$: no positive almost-everywhere solution of the scaled
modified Coulomb integral equation belongs to $L^s(\mathbb{R}^3)$ for any $0 < s \le 3$. -/
theorem not_memLp_of_le_three_of_isScaledIntegralSolAE {a c q : ℝ} (ha : 0 < a) (hc : 0 < c)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsScaledIntegralSolAE a c q u)
    {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) :
    ¬ MemLp u (ENNReal.ofReal s) volume := by
  intro hu_s
  -- Show `u^q` is integrable on `closedBall 0 1` with strictly positive integral
  obtain ⟨x₀, hx₀_int⟩ := hsol.ae_integrable.exists
  let r₀ : ℝ := ‖x₀‖ + 1
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  let m₀ : ℝ := (1 - Real.exp (-r₀ / a)) / r₀
  have hm₀ : 0 < m₀ := by
    refine div_pos (sub_pos.mpr ?_) hr₀
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hr₀) ha)
  have hK_low_ball : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      m₀ ≤ coulombKernel a (x₀ - y) := by
    intro y hy
    have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
    have hnorm : ‖x₀ - y‖ ≤ r₀ := by
      calc ‖x₀ - y‖ ≤ ‖x₀‖ + ‖y‖ := norm_sub_le x₀ y
        _ ≤ ‖x₀‖ + 1 := by linarith
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hre : ‖r₀ • e₀‖ = r₀ := by
      rw [norm_smul, Real.norm_of_nonneg hr₀.le]
      simp [e₀]
    have hne : r₀ • e₀ ≠ 0 := norm_pos_iff.mp (by rw [hre]; exact hr₀)
    calc m₀ = coulombKernel a (r₀ • e₀) := by
            rw [coulombKernel_eq_of_ne_zero ha hne, hre]
      _ ≤ coulombKernel a (x₀ - y) :=
            coulombKernel_le_coulombKernel_of_norm_le ha (hnorm.trans_eq hre.symm)
  have huq_ball_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ q)
      (closedBall 0 1) volume := by
    refine (hx₀_int.integrableOn.const_mul m₀⁻¹).mono'
      (hsol.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae hsol.ae_pos] with y hy hy_pos
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le q)]
    have h1 := mul_le_mul_of_nonneg_right (hK_low_ball y hy) (Real.rpow_nonneg hy_pos.le q)
    calc (u y) ^ q = m₀⁻¹ * (m₀ * (u y) ^ q) := by field_simp [hm₀.ne']
      _ ≤ m₀⁻¹ * (coulombKernel a (x₀ - y) * (u y) ^ q) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm₀.le)
  let I₁ : ℝ := ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (u y) ^ q
  have hI₁_pos : 0 < I₁ := by
    have hnn : 0 ≤ᵐ[volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)]
        fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ q := by
      filter_upwards [ae_restrict_of_ae hsol.ae_pos] with y hy
      exact Real.rpow_nonneg hy.le q
    rw [integral_pos_iff_support_of_nonneg_ae hnn huq_ball_int]
    have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ q)
        =ᵐ[volume.restrict (closedBall 0 1)] (univ : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [ae_eq_univ]
      filter_upwards [ae_restrict_of_ae hsol.ae_pos] with y hy
      exact (Real.rpow_pos_of_pos hy q).ne'
    rw [measure_congr hsupp, Measure.restrict_apply_univ]
    exact measure_closedBall_pos volume 0 zero_lt_one
  -- Exterior lower bound `u x ≥ C / ‖x‖` for a.e. `x` with `‖x‖ > 2`
  let C : ℝ := c * ((1 - Real.exp (-1 / a)) / 2) * I₁
  have hC_pos : 0 < C := by
    have h1 : 0 < 1 - Real.exp (-1 / a) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ha))
    positivity
  have hlow_ext : ∀ᵐ x ∂volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)ᶜ,
      C * ‖x‖⁻¹ ≤ u x := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
      ae_restrict_of_ae hsol.ae_integrable, ae_restrict_of_ae hsol.ae_eq] with x hx hx_int hx_eq
    have hx2 : 2 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hK_ext : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (1 - Real.exp (-1 / a)) / (2 * ‖x‖) ≤ coulombKernel a (x - y) := by
      intro y hy
      have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
      have hge1 : 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      have hle2 : ‖x - y‖ ≤ 2 * ‖x‖ := by linarith [norm_sub_le x y]
      have hne : x - y ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [coulombKernel_eq_of_ne_zero ha hne]
      have hnum : 0 ≤ 1 - Real.exp (-1 / a) :=
        sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le))
      have hexp : Real.exp (-‖x - y‖ / a) ≤ Real.exp (-1 / a) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hge1) ha.le)
      calc (1 - Real.exp (-1 / a)) / (2 * ‖x‖)
          ≤ (1 - Real.exp (-1 / a)) / ‖x - y‖ :=
              div_le_div_of_nonneg_left hnum (by linarith) hle2
        _ ≤ (1 - Real.exp (-‖x - y‖ / a)) / ‖x - y‖ :=
              div_le_div_of_nonneg_right (sub_le_sub_left hexp 1) (by linarith)
    have hset_le : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          coulombKernel a (x - y) * (u y) ^ q ≤
        ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * (u y) ^ q := by
      refine setIntegral_le_integral hx_int ?_
      filter_upwards [hsol.ae_pos] with y hy
      exact mul_nonneg (coulombKernel_nonneg ha.le _) (Real.rpow_nonneg hy.le q)
    have hball_le : ((1 - Real.exp (-1 / a)) / (2 * ‖x‖)) * I₁ ≤
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          coulombKernel a (x - y) * (u y) ^ q := by
      rw [← integral_const_mul]
      refine integral_mono_ae (huq_ball_int.const_mul _) hx_int.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae hsol.ae_pos] with y hy hy_pos
      exact mul_le_mul_of_nonneg_right (hK_ext y hy) (Real.rpow_nonneg hy_pos.le q)
    rw [hx_eq]
    calc C * ‖x‖⁻¹
        = c * (((1 - Real.exp (-1 / a)) / (2 * ‖x‖)) * I₁) := by
            dsimp only [C]; field_simp [hx_pos.ne']
      _ ≤ c * ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
            coulombKernel a (x - y) * (u y) ^ q :=
            mul_le_mul_of_nonneg_left hball_le hc.le
      _ ≤ c * ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * (u y) ^ q :=
            mul_le_mul_of_nonneg_left hset_le hc.le
  -- Contradict `integrableOn_norm_rpow_compl_closedBall_iff`
  have hint_us : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖u x‖ ^ s)
      (closedBall 0 2)ᶜ volume := by
    have h1 := hu_s.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hs0.le] using h1.integrableOn
  have hpow_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-s))
      (closedBall 0 2)ᶜ volume := by
    refine (hint_us.const_mul ((C ^ s)⁻¹)).mono'
      (continuous_norm.measurable.pow_const (-s)).aestronglyMeasurable.restrict ?_
    filter_upwards [hlow_ext, ae_restrict_of_ae hsol.ae_pos] with x hx hx_pos
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    have hCs : 0 < C ^ s := Real.rpow_pos_of_pos hC_pos s
    have h1 : (C * ‖x‖⁻¹) ^ s ≤ ‖u x‖ ^ s := by
      rw [Real.norm_of_nonneg hx_pos.le]
      exact Real.rpow_le_rpow (mul_nonneg hC_pos.le (inv_nonneg.mpr (norm_nonneg x))) hx hs0.le
    rw [Real.mul_rpow hC_pos.le (inv_nonneg.mpr (norm_nonneg x)),
      Real.inv_rpow (norm_nonneg x), ← Real.rpow_neg (norm_nonneg x)] at h1
    calc ‖x‖ ^ (-s) = (C ^ s)⁻¹ * (C ^ s * ‖x‖ ^ (-s)) := by field_simp [hCs.ne']
      _ ≤ (C ^ s)⁻¹ * ‖u x‖ ^ s := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hCs.le)
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff two_pos,
    finrank_euclideanSpace_fin] at hpow_int
  push_cast at hpow_int
  linarith

/-! ### Optimal Integrability Interval (Theorem 1.2(i)) -/

/-- Scaled almost-everywhere optimal integrability interval: a positive almost-everywhere
solution of the scaled modified Coulomb integral equation belonging to $L^{3(q-1)/2}(\mathbb{R}^3)$
belongs to $L^s(\mathbb{R}^3)$ for every $s \in (3, \infty]$, and does not belong to
$L^s(\mathbb{R}^3)$ for any $0 < s \le 3$. -/
theorem th11_i_scaled_ae {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsScaledIntegralSolAE a c q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    (∀ s : ℝ, 3 < s → MemLp u (ENNReal.ofReal s) volume) ∧
      MemLp u ∞ volume ∧
      ∀ s : ℝ, 0 < s → s ≤ 3 → ¬ MemLp u (ENNReal.ofReal s) volume :=
  ⟨fun _ hs ↦ memLp_of_isScaledIntegralSolAE ha hc hq hsol hu_mem hs,
    memLp_top_of_isScaledIntegralSolAE ha hc hq hsol hu_mem,
    fun _ hs0 hs3 ↦ not_memLp_of_le_three_of_isScaledIntegralSolAE ha hc hsol hs0 hs3⟩

/-- Optimal integrability interval for positive solutions of the modified Coulomb integral
equation in $L^{3(q-1)/2}(\mathbb{R}^3)$: $u \in L^s(\mathbb{R}^3)$ for every $s \in (3, \infty]$,
and the left endpoint $3$ is optimal. -/
theorem th11_i {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    (∀ s : ℝ, 3 < s → MemLp u (ENNReal.ofReal s) volume) ∧
      MemLp u ∞ volume ∧
      ∀ s : ℝ, 0 < s → s ≤ 3 → ¬ MemLp u (ENNReal.ofReal s) volume :=
  th11_i_scaled_ae ha zero_lt_one hq hsol.toScaledAE hu_mem

/-! ### Decay at Infinity and Lipschitz Continuity -/

/-- Positive solutions of the modified Coulomb integral equation belonging to
$L^{3(q-1)/2}(\mathbb{R}^3)$ vanish at infinity. -/
theorem th2_1 {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  have huq_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ q) volume :=
    integrable_rpow_of_isScaledIntegralSolAE ha zero_lt_one hq hsol.toScaledAE hu_mem
  have hcg : (cocompact (EuclideanSpace ℝ (Fin 3))).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact]
    have hbasis : (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))).HasCountableBasis
        (fun _ : ℕ ↦ True) (fun n : ℕ ↦ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (n : ℝ))ᶜ) := by
      refine ⟨⟨fun s ↦ ?_⟩, Set.to_countable _⟩
      rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin 3))).mem_iff]
      constructor
      · rintro ⟨R, -, hR⟩
        obtain ⟨n, hn⟩ := exists_nat_ge R
        exact ⟨n, trivial, (compl_subset_compl.mpr (closedBall_subset_closedBall hn)).trans hR⟩
      · rintro ⟨n, -, hn⟩
        exact ⟨(n : ℝ), trivial, hn⟩
    exact hbasis.isCountablyGenerated
  have hsub_cc : ∀ y : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - y)
        (cocompact (EuclideanSpace ℝ (Fin 3))) (cocompact (EuclideanSpace ℝ (Fin 3))) := by
    intro y
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
    intro b
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (b + ‖y‖)] with x hx
    linarith [norm_sub_norm_le x y]
  have htend : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ∫ y : EuclideanSpace ℝ (Fin 3), coulombKernel a (x - y) * (u y) ^ q)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 (∫ _ : EuclideanSpace ℝ (Fin 3), (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ a⁻¹ * (u y) ^ q) ?_ ?_ (huq_int.const_mul a⁻¹) ?_
    · exact Filter.Eventually.of_forall fun x ↦ (hsol.integrable x).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (coulombKernel_nonneg ha.le _)
        (Real.rpow_nonneg (hsol.pos y).le q))]
      exact mul_le_mul_of_nonneg_right (coulombKernel_le_inv ha (x - y))
        (Real.rpow_nonneg (hsol.pos y).le q)
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      have hK0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ coulombKernel a (x - y))
          (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
        (tendsto_coulombKernel_cocompact ha).comp (hsub_cc y)
      simpa using hK0.mul_const ((u y) ^ q)
  rw [integral_zero] at htend
  exact htend.congr fun x ↦ (hsol.eq x).symm

/-- Every positive solution of the modified Coulomb integral equation belonging to
$L^{3(q-1)/2}(\mathbb{R}^3)$ is continuous on $\mathbb{R}^3$. -/
theorem continuous_of_isIntegralSol {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    Continuous u := by
  have huq_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ q) volume :=
    integrable_rpow_of_isScaledIntegralSolAE ha zero_lt_one hq hsol.toScaledAE hu_mem
  have hI_nn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin 3), (u y) ^ q :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (hsol.pos y).le q
  have hlip : LipschitzWith
      ⟨(2 * a ^ 2)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 3), (u y) ^ q, by positivity⟩ u := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, hsol.eq x₁, hsol.eq x₂,
      ← integral_sub (hsol.integrable x₁) (hsol.integrable x₂)]
    calc |∫ y : EuclideanSpace ℝ (Fin 3), (coulombKernel a (x₁ - y) * (u y) ^ q -
            coulombKernel a (x₂ - y) * (u y) ^ q)|
        ≤ ∫ y : EuclideanSpace ℝ (Fin 3), |coulombKernel a (x₁ - y) * (u y) ^ q -
            coulombKernel a (x₂ - y) * (u y) ^ q| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin 3), ((2 * a ^ 2)⁻¹ * ‖x₁ - x₂‖) * (u y) ^ q := by
          refine integral_mono ((hsol.integrable x₁).sub (hsol.integrable x₂)).abs
            (huq_int.const_mul _) fun y ↦ ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hsol.pos y).le q)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hsol.pos y).le q)
          have hsub : (x₁ - y) - (x₂ - y) = x₁ - x₂ := by abel
          simpa [hsub] using abs_coulombKernel_sub_le ha (x₁ - y) (x₂ - y)
      _ = ((2 * a ^ 2)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 3), (u y) ^ q) * ‖x₁ - x₂‖ := by
          rw [integral_const_mul]; ring
  exact hlip.continuous

end Papers.arxiv_2607_05919

end
