module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05897.DensityEstimator
public import Papers.arxiv_2603_05897.LowerBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sample Local $k$-NN Transfer Upper Bounds and Regularity Bounds

Formalization in Lean with standard axioms of the pure-transfer local $k$-NN upper bounds from
Section 3.1 (Corollary `\label{cor.upper.bound.one.sample.P}`) and Appendix A.5
(Theorem `\label{th.transfer.local.knn.proof}` and its post-theorem Remark) of Petr
Zamolodtchikov's preprint *A Minimax Theory of Nonparametric Regression Under Covariate Shift*
(`arXiv:2603.05897v1`), together with sharp regularity lower bounds on $\theta$ for
$\mathcal{P}(D, \theta)$ and the dimension-13 counterexample noted in `README.md`
(`## Formalization Notes`).

## Main declarations

* `Papers.«arxiv-2603.05897».one_le_theta_of_inLocalMassClass`,
  `Papers.«arxiv-2603.05897».max_unitBall_le_theta_of_inLocalMassClass`,
  `Papers.«arxiv-2603.05897».not_inLocalMassClass_unitBall_dim_thirteen`: sharp lower bounds on
  $\theta$ for $\mathcal{P}(D, \theta)$ and emptiness of $\mathcal{P}(D, \mathrm{Leb}(B(0, 1)))$
  in dimension $d = 13$.
* `Papers.«arxiv-2603.05897».constOneSampleA`, `Papers.«arxiv-2603.05897».oneSampleLocalKNN`,
  `Papers.«arxiv-2603.05897».integrable_sq_oneSampleLocalKNN_sub`,
  `Papers.«arxiv-2603.05897».transferFn_ge_rpow_neg_of_inLocalMassClass`: pure-transfer local
  $k$-NN estimator, sample-wise $L^2(Q)$ integrability, and transfer-function lower bound.
* `Papers.«arxiv-2603.05897».th_transfer_local_knn_at`,
  `Papers.«arxiv-2603.05897».th_transfer_local_knn`,
  `Papers.«arxiv-2603.05897».th_transfer_local_knn_printed`,
  `Papers.«arxiv-2603.05897».rem_transfer_local_knn_ceil`,
  `Papers.«arxiv-2603.05897».cor_upper_bound_one_sample_P`,
  `Papers.«arxiv-2603.05897».cor_upper_bound_one_sample_P_min_one`: pure-transfer excess-risk high
  probability upper bounds.

## Source correspondence

From `main.tex`: Section 3.1
(`\label{cor.upper.bound.one.sample.P}` and line 490 remark on $\mathcal{P}(D, \theta)$) and
Appendix A.5 (`\label{th.transfer.local.knn.proof}` and Remark at lines 1437–1443).

## Source notes

* `\label{th.lower.bound}` / `\label{th.lower.bound.app}` (lines 481, 490, 1838): requires
  $\theta \ge \mathrm{Leb}(B(0, 1))$; in dimension $d = 13$, $\mathrm{Leb}(B(0, 1)) < 1 <
  \mathrm{Leb}(B(0, 1))^{-1}$, so $\mathcal{P}(D, \mathrm{Leb}(B(0, 1)))$ is empty
  (`not_inLocalMassClass_unitBall_dim_thirteen`).
* Remark after `\label{th.transfer.local.knn.proof}` (line 1440): writes $(C / C_\tau)^{r_\beta}$
  instead of $(C / V_\tau)^{r_\beta}$ on $A$ and omits $C^r$ on $2^r (2 C_\tau + 8 L^2)$;
  repaired in `rem_transfer_local_knn_ceil`. Note that `\label{th.transfer.local.knn.proof}`
  itself holds with both the tighter proof factor $(C V_\tau)^{r - r_\beta}$
  (`th_transfer_local_knn`) and the printed factor $(V_\tau / C)^{r - r_\beta}$
  (`th_transfer_local_knn_printed`), since $1 \le C$ and $r - r_\beta \le 0$.
* `\label{cor.upper.bound.one.sample.P}` (lines 465–471): quantifies $\exists \widehat f, N$
  before $\forall \tau > 1$ and lists $\gamma^*$ in $C(\tau)$; repaired in
  `cor_upper_bound_one_sample_P` ($\forall \tau > 1, \exists \widehat f, N$, with $C(\tau)$
  independent of $P, Q, \gamma, \gamma^*$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_05897

/-! ### 1. Necessary lower bounds on `θ` for `InLocalMassClass` -/

section LocalMassThetaBounds

/-- Every `P ∈ InLocalMassClass D θ` satisfies `1 ≤ θ`. -/
theorem one_le_theta_of_inLocalMassClass {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) : 1 ≤ θ := by
  have _hprob := hP.isProbabilityMeasure
  have hθ := hP.theta_pos
  have hne : P.support.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have h1 : P Set.univ = 0 := by
      rw [← Set.compl_empty, ← hemp]
      exact Measure.measure_compl_support
    exact zero_ne_one (h1.symm.trans measure_univ)
  obtain ⟨x, hx⟩ := hne
  have hpx : 0 < localDensity hP x := localDensity_pos_of_mem_support hP hx
  have hlo := localMass_lower hP hx ⟨zero_lt_one, le_rfl⟩
  have hhi := localMass_upper hP hx ⟨zero_lt_one, le_rfl⟩
  simp only [one_pow, mul_one] at hlo hhi
  have hle : θ⁻¹ ≤ θ := le_of_mul_le_mul_right (hlo.trans hhi) hpx
  have hsq : 1 ≤ θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hle hθ.le
    rwa [mul_inv_cancel₀ hθ.ne', ← sq] at this
  nlinarith

/-- Whenever `1 ≤ θ` and `0 < τ`, `1 ≤ constS d θ τ` and `1 ≤ constThresh d θ β τ κ`. -/
lemma one_le_constS_and_constThresh (d : ℕ) {θ β τ κ : ℝ}
    (hθ : 1 ≤ θ) (hτ : 0 < τ) :
    1 ≤ constS d θ τ ∧ 1 ≤ constThresh d θ β τ κ := by
  have hB : 1 ≤ constB d τ := by
    rw [constB_def]; linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hS : 1 ≤ constS d θ τ := by
    rw [constS_def]; exact one_le_mul_of_one_le_of_one_le hθ hB
  exact ⟨hS, hS.trans (constThresh_components d θ β τ κ).1⟩

private lemma lintegral_measure_closedBall_eq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (r : ℝ) :
    (∫⁻ x, P (Metric.closedBall x r) ∂volume) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {q | dist q.1 q.2 ≤ r}
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x y ↦ S.indicator 1 (x, y)
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  have hf_meas : Measurable (Function.uncurry f) :=
    measurable_one.indicator hS_meas
  have h1 : ∀ x, P (Metric.closedBall x r) = ∫⁻ y, f x y ∂P := fun x ↦ by
    have hpre : (Prod.mk x ⁻¹' S) = Metric.closedBall x r := by
      ext y; simp [S, Metric.mem_closedBall, dist_comm]
    rw [show (∫⁻ y, f x y ∂P) = ∫⁻ y, (Prod.mk x ⁻¹' S).indicator 1 y ∂P from rfl,
      lintegral_indicator_one (hS_meas.preimage measurable_prodMk_left), hpre]
  have h2 : ∀ y, (∫⁻ x, f x y ∂volume) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := fun y ↦ by
    have hpre : ((fun x ↦ (x, y)) ⁻¹' S) = Metric.closedBall y r := by
      ext x; simp [S, Metric.mem_closedBall]
    rw [show (∫⁻ x, f x y ∂volume) = ∫⁻ x, ((fun x ↦ (x, y)) ⁻¹' S).indicator 1 x ∂volume from rfl,
      lintegral_indicator_one (hS_meas.preimage measurable_prodMk_right), hpre,
      Measure.addHaar_closedBall_center volume y r]
  simp_rw [h1]
  rw [lintegral_lintegral_swap hf_meas.aemeasurable]
  simp_rw [h2, lintegral_const, measure_univ, mul_one]

/-- Every `P ∈ InLocalMassClass D θ` satisfies
`max (volume.real (closedBall 0 1)) (volume.real (closedBall 0 1))⁻¹ ≤ θ`. -/
theorem max_unitBall_le_theta_of_inLocalMassClass {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) :
    max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ ≤ θ := by
  have _hprob := hP.isProbabilityMeasure
  have hθ := hP.theta_pos
  let ω := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_fin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 |>.measure_lt_top
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ zero_lt_one).ne' hω_fin.ne
  have hP_int : ∫⁻ x, ENNReal.ofReal (localDensity hP x) ∂volume = 1 := by
    calc ∫⁻ x, ENNReal.ofReal (localDensity hP x) ∂volume
        = ∫⁻ x in Set.univ, ENNReal.ofReal (localDensity hP x) ∂volume :=
          (setLIntegral_univ _).symm
      _ = P Set.univ := by
          rw [← withDensity_apply _ MeasurableSet.univ, ← withDensity_localDensity hP]
      _ = 1 := measure_univ
  have hball_int := lintegral_measure_closedBall_eq P 1
  have hlo_pt : ∀ x, ENNReal.ofReal θ⁻¹ * ENNReal.ofReal (localDensity hP x) ≤
      P (Metric.closedBall x 1) := fun x ↦ by
    by_cases hx : x ∈ P.support
    · have hlo := localMass_lower hP hx ⟨zero_lt_one, le_rfl⟩
      simp only [one_pow, mul_one] at hlo
      rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_measureReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal hlo
    · simp [localDensity_eq_zero_of_notMem_support hP hx]
  have hθ_inv_le_ω : θ⁻¹ ≤ ω := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (localDensity hP x)
    have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp (measurable_localDensity hP)
    have hle := (lintegral_const_mul (ENNReal.ofReal θ⁻¹) hg_meas).symm.trans_le
      ((lintegral_mono hlo_pt).trans_eq hball_int)
    change ENNReal.ofReal θ⁻¹ * ∫⁻ x, ENNReal.ofReal (localDensity hP x) ∂volume ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) at hle
    rw [hP_int, mul_one] at hle
    exact (ENNReal.toReal_ofReal (inv_nonneg.mpr hθ.le)) ▸ ENNReal.toReal_mono hω_fin.ne hle
  have hω_le_θ : ω ≤ θ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hω1 : ω = 1 := by
        dsimp [ω]; rw [MeasureTheory.measureReal_def, volume_euclideanSpace_eq_dirac (Fin 0)]
        simp
      rw [hω1]
      exact one_le_theta_of_inLocalMassClass hP
    · have _hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      have hint_p : Integrable (localDensity hP) volume := by
        refine ⟨(measurable_localDensity hP).aestronglyMeasurable,
          hasFiniteIntegral_iff_eNorm.mpr ?_⟩
        have heq : (∫⁻ x, ‖localDensity hP x‖ₑ ∂volume) =
            ∫⁻ x, ENNReal.ofReal (localDensity hP x) ∂volume :=
          lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (localDensity_nonneg hP x)
        rw [heq, hP_int]; exact ENNReal.one_lt_top
      have hae_vol := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume)
        hint_p.locallyIntegrable 1
      have hae_P : ∀ᵐ x ∂P, ∀ {ι : Type} {l : Filter ι}
          (w : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ) (_ : Tendsto δ l (𝓝[>] 0))
          (_ : ∀ᶠ j in l, x ∈ Metric.closedBall (w j) (1 * δ j)),
          Tendsto (fun j ↦ ⨍ y in Metric.closedBall (w j) (δ j), localDensity hP y ∂volume)
            l (𝓝 (localDensity hP x)) :=
        ae_iff.mpr (hP.absolutelyContinuous (ae_iff.mp hae_vol))
      have hae_supp : ∀ᵐ x ∂P, x ∈ P.support := by
        rw [ae_iff]; exact Measure.measure_compl_support
      obtain ⟨x, hx_lim, hx_supp⟩ := (hae_P.and hae_supp).exists
      have hpx_pos : 0 < localDensity hP x := localDensity_pos_of_mem_support hP hx_supp
      let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
      have hδ_le : ∀ k, δ k ≤ 1 := fun k ↦ by
        dsimp [δ]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      have hδ_lim : Tendsto δ atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun k ↦ hδ_pos k⟩
      have htend := hx_lim (fun _ : ℕ ↦ x) δ hδ_lim
        (Eventually.of_forall fun k ↦ Metric.mem_closedBall_self (by positivity))
      have havg_le : ∀ k,
          ⨍ y in Metric.closedBall x (δ k), localDensity hP y ∂volume ≤
            (θ / ω) * localDensity hP x := fun k ↦ by
        have hvol_eq : volume.real (Metric.closedBall x (δ k)) = (δ k) ^ d * ω := by
          have hpi : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
            div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
              (Real.Gamma_pos_of_pos (by positivity))
          dsimp [ω]
          rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
            EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
          simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hpi.le, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (hδ_pos k).le]
        have hint_eq : (∫ y in Metric.closedBall x (δ k), localDensity hP y ∂volume) =
            P.real (Metric.closedBall x (δ k)) := by
          have hwith_real : P (Metric.closedBall x (δ k)) =
              ∫⁻ y in Metric.closedBall x (δ k), ENNReal.ofReal (localDensity hP y) ∂volume := by
            conv_lhs => rw [withDensity_localDensity hP]
            exact withDensity_apply _ measurableSet_closedBall
          rw [MeasureTheory.measureReal_def, hwith_real,
            ← ofReal_integral_eq_lintegral_ofReal hint_p.integrableOn
              (ae_of_all _ (localDensity_nonneg hP)),
            ENNReal.toReal_ofReal (integral_nonneg (localDensity_nonneg hP))]
        rw [setAverage_eq, smul_eq_mul, hint_eq, hvol_eq]
        have hup := localMass_upper hP hx_supp ⟨hδ_pos k, hδ_le k⟩
        have hvol_pos : 0 < (δ k) ^ d * ω := mul_pos (pow_pos (hδ_pos k) d) hω_pos
        exact (mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hvol_pos.le)).trans_eq
          (by field_simp [(pow_pos (hδ_pos k) d).ne', hω_pos.ne'])
      have hlim_le : localDensity hP x ≤ (θ / ω) * localDensity hP x :=
        le_of_tendsto' htend havg_le
      have h1_le : 1 ≤ θ / ω :=
        le_of_mul_le_mul_right (by simpa using hlim_le) hpx_pos
      exact (one_le_div hω_pos).mp h1_le
  exact max_le hω_le_θ ((inv_le_iff_one_le_mul₀ hω_pos).mpr
    ((inv_le_iff_one_le_mul₀ hθ).mp hθ_inv_le_ω |>.trans_eq (mul_comm _ _)))

/-- Counterexample in dimension `d = 13` to `\theta \ge \mathrm{Leb}(B(0, 1))` in
`\label{th.lower.bound}` / `\label{th.lower.bound.app}`:
`volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 13)) 1) < 1`, so
`InLocalMassClass D (volume.real (closedBall 0 1)) P` is empty for every `D > 0`. -/
theorem not_inLocalMassClass_unitBall_dim_thirteen {D : ℝ}
    (P : Measure (EuclideanSpace ℝ (Fin 13))) :
    ¬ InLocalMassClass D
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 13)) 1)) P := by
  intro hP
  have h1 : 1 ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 13)) 1) :=
    one_le_theta_of_inLocalMassClass hP
  have hlt : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 13)) 1) < 1 := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hstep : ∀ x : ℝ, 0 < x → Real.Gamma (x + 1) = x * Real.Gamma x :=
      fun x hx ↦ Real.Gamma_add_one hx.ne'
    have hrec : Real.Gamma ((13 : ℝ) / 2 + 1) = (135135 / 128 : ℝ) * √Real.pi := by
      have hraw : Real.Gamma ((13 : ℝ) / 2 + 1) =
          ((13 : ℝ) / 2) * ((11 : ℝ) / 2) * ((9 : ℝ) / 2) * ((7 : ℝ) / 2) *
            ((5 : ℝ) / 2) * ((3 : ℝ) / 2) * ((1 : ℝ) / 2) * Real.Gamma (1 / 2) := by
        rw [hstep _ (by norm_num),
          show (13 : ℝ) / 2 = (11 : ℝ) / 2 + 1 by norm_num, hstep _ (by norm_num),
          show (11 : ℝ) / 2 = (9 : ℝ) / 2 + 1 by norm_num, hstep _ (by norm_num),
          show (9 : ℝ) / 2 = (7 : ℝ) / 2 + 1 by norm_num, hstep _ (by norm_num),
          show (7 : ℝ) / 2 = (5 : ℝ) / 2 + 1 by norm_num, hstep _ (by norm_num),
          show (5 : ℝ) / 2 = (3 : ℝ) / 2 + 1 by norm_num, hstep _ (by norm_num),
          show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num, hstep _ (by norm_num)]
        ring
      rw [hraw, Real.Gamma_one_half_eq]
      ring
    have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hpow_eq : √Real.pi ^ 13 = Real.pi ^ 6 * √Real.pi := by
      have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      calc √Real.pi ^ 13 = (√Real.pi ^ 2) ^ 6 * √Real.pi := by ring
        _ = Real.pi ^ 6 * √Real.pi := by rw [hsq]
    have hpi6_lt : Real.pi ^ 6 < (135135 / 128 : ℝ) := by
      have hpow6 : Real.pi ^ 6 < (3.15 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide)
      have hnum6 : (3.15 : ℝ) ^ 6 < (135135 / 128 : ℝ) := by norm_num
      exact hpow6.trans hnum6
    have hlt_gamma : √Real.pi ^ 13 < Real.Gamma ((13 : ℝ) / 2 + 1) := by
      rw [hpow_eq, hrec]
      exact mul_lt_mul_of_pos_right hpi6_lt hsqrt_pos
    have hgamma_pos : 0 < Real.Gamma ((13 : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpos_div : 0 ≤ √Real.pi ^ 13 / Real.Gamma ((13 : ℝ) / 2 + 1) :=
      div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hgamma_pos.le
    change (ENNReal.ofReal (√Real.pi ^ 13 / Real.Gamma ((13 : ℝ) / 2 + 1))).toReal < 1
    rw [ENNReal.toReal_ofReal hpos_div]
    exact (div_lt_one hgamma_pos).mpr hlt_gamma
  linarith

end LocalMassThetaBounds

/-! ### 2. Pure-transfer local `k`-NN estimator and Appendix A.5 upper bounds -/

section OneSampleUpperBounds

/-- Constant `A = 8 * L^2 * (2 * κ * S_τ)^(2β/d) * (θ / c_1)^(4β^2 / (d(2β+d)))` in
`\label{th.transfer.local.knn.proof}` (`main.tex:1433`). -/
@[expose] noncomputable def constOneSampleA (d : ℕ) (θ L β τ κ : ℝ) : ℝ :=
  8 * L ^ 2 * (2 * κ * constS d θ τ) ^ (2 * β / (d : ℝ)) *
    (θ / constC1) ^ (4 * β ^ 2 / ((d : ℝ) * (2 * β + (d : ℝ))))

/-- Definitional unfolding of `constOneSampleA`. -/
lemma constOneSampleA_def (d : ℕ) (θ L β τ κ : ℝ) :
    constOneSampleA d θ L β τ κ =
      8 * L ^ 2 * (2 * κ * constS d θ τ) ^ (2 * β / (d : ℝ)) *
        (θ / constC1) ^ (4 * β ^ 2 / ((d : ℝ) * (2 * β + (d : ℝ)))) := rfl

/-- Nonnegativity of `constOneSampleA` when `0 < θ`, `0 < τ`, `0 < κ`. -/
lemma constOneSampleA_nonneg (d : ℕ) {θ L β τ κ : ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hκ : 0 < κ) :
    0 ≤ constOneSampleA d θ L β τ κ := by
  rw [constOneSampleA_def]
  have hS := constS_pos d hθ hτ
  have hc1 := constC1_pos_lt_one.1
  positivity

/-- One-sample local `k`-NN regression estimator from Appendix A.5 (`main.tex:1422-1425`), using
`ℓ`-NN density estimation `knnDensityEst n ℓ X` and plug-in neighbor count
`localKNbr n (Real.log n) β κ`. -/
@[expose] noncomputable def oneSampleLocalKNN {d : ℕ} (n ℓ : ℕ) (β κ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nnEstimator (localKNbr n (Real.log (n : ℝ)) β κ (knnDensityEst n ℓ X)) X Y x

/-- Definitional unfolding of `oneSampleLocalKNN`. -/
lemma oneSampleLocalKNN_def {d : ℕ} (n ℓ : ℕ) (β κ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    oneSampleLocalKNN n ℓ β κ X Y x =
      nnEstimator (localKNbr n (Real.log (n : ℝ)) β κ (knnDensityEst n ℓ X)) X Y x := rfl

/-- Joint measurability of `((X, Y), x) ↦ oneSampleLocalKNN n ℓ β κ X Y x`. -/
theorem measurable_uncurry_oneSampleLocalKNN {d n ℓ : ℕ} (β κ : ℝ) :
    Measurable (fun p : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        EuclideanSpace ℝ (Fin d) ↦
      oneSampleLocalKNN n ℓ β κ p.1.1 p.1.2 p.2) := by
  simp_rw [oneSampleLocalKNN_def]
  exact measurable_uncurry_nnEstimator
    (fun X x ↦ localKNbr n (Real.log (n : ℝ)) β κ (knnDensityEst n ℓ X) x)
    (measurable_uncurry_localKNbr (Real.log (n : ℝ)) β κ)
    (fun X x ↦ min_le_left _ _)

/-- Sample-wise `L^2(Q)` integrability of `(oneSampleLocalKNN n ℓ β κ X Y x - f_star x)^2` for
any probability measure `Q` and `f_star ∈ holderBall d L β`. -/
theorem integrable_sq_oneSampleLocalKNN_sub {d n ℓ : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (β κ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    {L : ℝ} (hβ : 0 < β) {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f_star ∈ holderBall d L β) :
    Integrable (fun x ↦ (oneSampleLocalKNN n ℓ β κ X Y x - f_star x) ^ 2) Q := by
  refine (integrable_sq_twoSampleKNN_sub (Q := Q)
      (fun X' ↦ localKNbr n (Real.log (n : ℝ)) β κ (knnDensityEst n ℓ X'))
      (fun (_ : Fin 0 → EuclideanSpace ℝ (Fin d)) _ ↦ 0)
      (measurable_uncurry_localKNbr _ _ _) measurable_const (fun _ _ ↦ min_le_left _ _)
      (fun _ _ ↦ le_rfl) X Y (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) hβ hf).congr
    (ae_of_all Q fun x ↦ ?_)
  by_cases hk : localKNbr n (Real.log (n : ℝ)) β κ (knnDensityEst n ℓ X) x = 0
  · simp [twoSampleKNN_def, oneSampleLocalKNN_def, hk, nnEstimator_apply]
  · simp [twoSampleKNN_def, oneSampleLocalKNN_def, hk]

/-- Truncated high-density transfer integral bound: if `0 ≤ r ≤ r₀` and `transferFn P Q r < ⊤`,
then on `S = {x | c ≤ localDensity hP x}` (`0 < c`),
`∫ x in S, (localDensity hP x)^(-r₀) ∂Q ≤ c^(r - r₀) * (transferFn P Q r).toReal`. -/
theorem setIntegral_localDensity_rpow_neg_le {d : ℕ} {D θ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : Q ≪ volume) {c r r₀ : ℝ}
    (hc : 0 < c) (_hr : 0 ≤ r) (hrr₀ : r ≤ r₀) (hfin : transferFn P Q r < ⊤) :
    ∫ x in {x | c ≤ localDensity hP x}, (localDensity hP x) ^ (-r₀) ∂Q ≤
      c ^ (r - r₀) * (transferFn P Q r).toReal := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | c ≤ localDensity hP x}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (measurable_localDensity hP)
  have hfn_nn : ∀ x, 0 ≤ (localDensity hP x) ^ (-r₀) :=
    fun x ↦ Real.rpow_nonneg (localDensity_nonneg hP x) _
  have hfn_meas : Measurable fun x ↦ (localDensity hP x) ^ (-r₀) :=
    (measurable_localDensity hP).pow_const (-r₀)
  have hpt_enn : ∀ x ∈ S, ENNReal.ofReal ((localDensity hP x) ^ (-r₀)) ≤
      ENNReal.ofReal (c ^ (r - r₀)) * (ENNReal.ofReal (localDensity hP x))⁻¹ ^ r := fun x hx ↦ by
    have hpx_pos : 0 < localDensity hP x := hc.trans_le hx
    have hle_real : (localDensity hP x) ^ (-r₀) ≤ c ^ (r - r₀) * (localDensity hP x) ^ (-r) := by
      have hpow : (localDensity hP x) ^ (r - r₀) ≤ c ^ (r - r₀) :=
        Real.rpow_le_rpow_of_nonpos hc hx (by linarith)
      calc (localDensity hP x) ^ (-r₀)
          = (localDensity hP x) ^ (r - r₀) * (localDensity hP x) ^ (-r) := by
              rw [← Real.rpow_add hpx_pos]; congr 1; ring
        _ ≤ c ^ (r - r₀) * (localDensity hP x) ^ (-r) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
    calc ENNReal.ofReal ((localDensity hP x) ^ (-r₀))
        ≤ ENNReal.ofReal (c ^ (r - r₀) * (localDensity hP x) ^ (-r)) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (c ^ (r - r₀)) * ENNReal.ofReal ((localDensity hP x) ^ (-r)) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (c ^ (r - r₀)) * (ENNReal.ofReal (localDensity hP x))⁻¹ ^ r := by
          congr 1
          rw [Real.rpow_neg hpx_pos.le, ← Real.inv_rpow hpx_pos.le,
            ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpx_pos), ENNReal.ofReal_inv_of_pos hpx_pos]
  let g_inv : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (localDensity hP x))⁻¹ ^ r
  have hm_inv : Measurable g_inv :=
    ((ENNReal.measurable_ofReal.comp (measurable_localDensity hP)).inv).pow_const r
  have hlint_le : (∫⁻ x in S, ENNReal.ofReal ((localDensity hP x) ^ (-r₀)) ∂Q) ≤
      ENNReal.ofReal (c ^ (r - r₀)) * transferFn P Q r := by
    calc ∫⁻ x in S, ENNReal.ofReal ((localDensity hP x) ^ (-r₀)) ∂Q
        ≤ ∫⁻ x in S, ENNReal.ofReal (c ^ (r - r₀)) * g_inv x ∂Q :=
          setLIntegral_mono' hS_meas hpt_enn
      _ ≤ ∫⁻ x, ENNReal.ofReal (c ^ (r - r₀)) * g_inv x ∂Q := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (c ^ (r - r₀)) * ∫⁻ x, g_inv x ∂Q := lintegral_const_mul _ hm_inv
      _ = ENNReal.ofReal (c ^ (r - r₀)) * transferFn P Q r := by
          rw [← transferFn_eq_lintegral_localDensity hP hQ r]
  have hrhs_ne : ENNReal.ofReal (c ^ (r - r₀)) * transferFn P Q r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hint : IntegrableOn (fun x ↦ (localDensity hP x) ^ (-r₀)) S Q := by
    refine ⟨hfn_meas.aestronglyMeasurable, ?_⟩
    have heq : (∫⁻ x in S, ‖(localDensity hP x) ^ (-r₀)‖ₑ ∂Q) =
        ∫⁻ x in S, ENNReal.ofReal ((localDensity hP x) ^ (-r₀)) ∂Q :=
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hfn_nn x)
    rw [hasFiniteIntegral_iff_eNorm, heq]
    exact hlint_le.trans_lt (lt_top_iff_ne_top.mpr hrhs_ne)
  have hto := ENNReal.toReal_mono hrhs_ne hlint_le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hfn_nn),
    ENNReal.toReal_ofReal (integral_nonneg hfn_nn), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hto
  exact hto

/-- Integrability of `(localDensity hP x)^(-r₀)` on `{x | c ≤ localDensity hP x}` under `Q`. -/
lemma integrableOn_localDensity_rpow_neg {d : ℕ} {D θ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    [IsProbabilityMeasure Q] {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 ≤ r₀) :
    IntegrableOn (fun x ↦ (localDensity hP x) ^ (-r₀)) {x | c ≤ localDensity hP x} Q := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | c ≤ localDensity hP x}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (measurable_localDensity hP)
  have hfn_meas : Measurable fun x ↦ (localDensity hP x) ^ (-r₀) :=
    (measurable_localDensity hP).pow_const (-r₀)
  refine (integrableOn_const (C := c ^ (-r₀)) (hs := measure_ne_top Q S)).mono'
    hfn_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS_meas] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (localDensity_nonneg hP x) _)]
  exact Real.rpow_le_rpow_of_nonpos hc hx (neg_nonpos.mpr hr₀)

/-- Lower bound `ENNReal.ofReal (D ^ (-γ)) ≤ transferFn P Q γ` when `P ∈ InLocalMassClass D θ`,
`Q ∈ HasLebesgueDensity d`, and `0 ≤ γ`. -/
theorem transferFn_ge_rpow_neg_of_inLocalMassClass {d : ℕ} {D θ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : HasLebesgueDensity d Q) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (D ^ (-γ)) ≤ transferFn P Q γ := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hD := hP.D_pos
  rw [transferFn_eq_lintegral_localDensity hP hQ.absolutelyContinuous γ]
  have hlow : ∀ x, ENNReal.ofReal (D ^ (-γ)) ≤ (ENNReal.ofReal (localDensity hP x))⁻¹ ^ γ := by
    intro x
    rw [Real.rpow_neg hD.le, ← Real.inv_rpow hD.le,
      ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hD), ENNReal.ofReal_inv_of_pos hD]
    exact ENNReal.rpow_le_rpow
      (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (localDensity_le hP x))) hγ
  calc ENNReal.ofReal (D ^ (-γ))
      = ∫⁻ _ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (D ^ (-γ)) ∂Q := by simp
    _ ≤ ∫⁻ x, (ENNReal.ofReal (localDensity hP x))⁻¹ ^ γ ∂Q := lintegral_mono hlow

/-- Real-valued lower bound `D ^ (-γ) ≤ (transferFn P Q γ).toReal` when `P ∈ InLocalMassClass D θ`,
`Q ∈ HasLebesgueDensity d`, `0 ≤ γ`, and `transferFn P Q γ < ⊤`. -/
theorem transferFn_toReal_ge_rpow_neg_of_inLocalMassClass {d : ℕ} {D θ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : HasLebesgueDensity d Q) {γ : ℝ} (hγ : 0 ≤ γ) (hfin : transferFn P Q γ < ⊤) :
    D ^ (-γ) ≤ (transferFn P Q γ).toReal := by
  have hnn : 0 ≤ D ^ (-γ) := Real.rpow_nonneg hP.D_pos.le _
  simpa [ENNReal.toReal_ofReal hnn] using
    ENNReal.toReal_mono hfin.ne (transferFn_ge_rpow_neg_of_inLocalMassClass hP hQ hγ)

/-- Existence of a threshold `N ≥ max 3 (2 * d)` such that `K * Real.log n ≤ n` for all `n ≥ N`. -/
lemma exists_nat_threshold_log_le (d : ℕ) (K : ℝ) :
    ∃ N : ℕ, max 3 (2 * d) ≤ N ∧ ∀ n : ℕ, N ≤ n → K * Real.log (n : ℝ) ≤ (n : ℝ) := by
  let K' : ℝ := max 1 K
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let N : ℕ := max (max 3 (2 * d)) (Nat.ceil (4 * K' ^ 2) + 1)
  refine ⟨N, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_ge_ceil : Nat.ceil (4 * K' ^ 2) + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_gt_4K : 4 * K' ^ 2 < (n : ℝ) := by
    calc 4 * K' ^ 2 ≤ (Nat.ceil (4 * K' ^ 2) : ℝ) := Nat.le_ceil _
      _ < (Nat.ceil (4 * K' ^ 2) : ℝ) + 1 := lt_add_one _
      _ ≤ (n : ℝ) := by exact_mod_cast hn_ge_ceil
  have hn_pos : (0 : ℝ) < n := lt_trans (by positivity) hn_gt_4K
  have hlog_le_sqrt : Real.log (n : ℝ) ≤ 2 * √(n : ℝ) := by
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsub := Real.log_le_sub_one_of_pos hsqrt_pos
    have hlog_sq : Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ)) := by
      have hpow : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      calc Real.log (n : ℝ) = Real.log ((√(n : ℝ)) ^ 2) := by rw [hpow]
        _ = 2 * Real.log (√(n : ℝ)) := by rw [Real.log_pow]; norm_num
    linarith
  have hK_sqrt : 2 * K' * √(n : ℝ) ≤ (n : ℝ) := by
    have h2K : 2 * K' < √(n : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      linarith [show (2 * K') ^ 2 = 4 * K' ^ 2 by ring]
    calc 2 * K' * √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_right h2K.le (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  calc K * Real.log (n : ℝ) ≤ K' * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.log_nonneg (by linarith [show 4 ≤ 4 * K' ^ 2 by nlinarith [le_max_left 1 K]]))
    _ ≤ K' * (2 * √(n : ℝ)) := mul_le_mul_of_nonneg_left hlog_le_sqrt hK'_pos.le
    _ = 2 * K' * √(n : ℝ) := by ring
    _ ≤ (n : ℝ) := hK_sqrt

/-- Preimage outer-measure comparison for `HasLaw`: `μ.real (f ⁻¹' s) ≤ ν.real s`. -/
lemma hasLaw_measureReal_preimage_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure E} [IsFiniteMeasure ν] {f : Ω → E}
    (hlaw : HasLaw f ν μ) (s : Set E) :
    μ.real (f ⁻¹' s) ≤ ν.real s := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, ← hlaw.map_eq]
  exact ENNReal.toReal_mono (hlaw.map_eq ▸ measure_ne_top ν s)
    (Measure.le_map_apply hlaw.aemeasurable s)

private lemma oneSampleRateParams_nonneg (d : ℕ) {θ L α ν τ β γ κ : ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hβ : 0 < β) (hγ : 0 ≤ γ) (hκ : 0 < κ) :
    0 < smoothnessRate d β ∧
      0 ≤ min γ (smoothnessRate d β) ∧
      min γ (smoothnessRate d β) ≤ smoothnessRate d β ∧
      0 < constThresh d θ β τ κ ∧
      0 ≤ constNoiseC d α ν τ ∧
      0 < constS d θ τ ∧
      1 ≤ constV d τ ∧
      0 < constV d τ ∧
      0 ≤ constOneSampleA d θ L β τ κ :=
  ⟨smoothnessRate_pos hβ, le_min hγ (smoothnessRate_pos hβ).le, min_le_right _ _,
    constThresh_pos d β κ hθ hτ, constNoiseC_nonneg d α ν τ, constS_pos d hθ hτ,
    one_le_constV d hτ, constV_pos d hτ, constOneSampleA_nonneg d hθ hτ hκ⟩

private noncomputable def oneSampleBnd (d n ℓ : ℕ) (θ α ν τ β L γ κ : ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let r := min γ (smoothnessRate d β)
  (constThresh d θ β τ κ * constV d τ) ^ (r - smoothnessRate d β) *
      (2 * constNoiseC d α ν τ / κ * constS d θ τ ^ smoothnessRate d β +
        constOneSampleA d θ L β τ κ) *
      (transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r +
    (2 * constNoiseC d α ν τ + 8 * L ^ 2) * (transferFn P Q r).toReal *
      (constThresh d θ β τ κ * (ℓ : ℝ) / (n : ℝ)) ^ r

private noncomputable def oneSampleCout (d : ℕ) (θ α ν τ β L : ℝ) : ℝ :=
  let rBeta := smoothnessRate d β
  let C := constThresh d θ β τ 1
  let S_τ := constS d θ τ
  let V_τ := constV d τ
  V_τ ^ rBeta * (2 * constNoiseC d α ν τ / 1 * (S_τ * C / V_τ) ^ rBeta +
    constOneSampleA d θ L β τ 1 * (C / V_τ) ^ rBeta +
    (2 * C) ^ rBeta * (2 * constNoiseC d α ν τ + 8 * L ^ 2)) + 1

private lemma th_transfer_local_knn_at_min {Ω : Type*} [MeasurableSpace Ω] {d n ℓ : ℕ}
    (hd : 1 ≤ d) (hn_min : max 3 (2 * d) ≤ n)
    {D θ α ν τ β L γ₁ γ₂ κ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hε : IsSubExpNoise α ν P_ε)
    (hτ : 0 < τ) (hβ : 0 < β) (_hL : 0 ≤ L) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hκ : 0 < κ)
    (hfin₁ : transferFn P Q (min γ₁ (smoothnessRate d β)) < ⊤)
    (hfin₂ : transferFn P Q (min γ₂ (smoothnessRate d β)) < ⊤)
    (hℓ_lo : Nat.ceil (constV d τ * Real.log (n : ℝ)) ≤ ℓ) (hℓn : ℓ ≤ n)
    (hn_ratio : κ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
      (θ * D / constC1) ^ (2 * β / (d : ℝ)) * Real.log (n : ℝ) ≤ (n : ℝ))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f_star ∈ holderBall d L β)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω}
    (hreg : IsRegressionSample d n P P_ε f_star X ε Y μ) :
    μ.real {ω |
      min (oneSampleBnd d n ℓ θ α ν τ β L γ₁ κ P Q)
          (oneSampleBnd d n ℓ θ α ν τ β L γ₂ κ P Q) <
        ∫ x, (oneSampleLocalKNN n ℓ β κ (fun i ↦ X i ω) (fun i ↦ Y i ω) x -
          f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) := by
  classical
  have _hP_prob := hP.isProbabilityMeasure
  have _hQ_prob := hQ.isProbabilityMeasure
  have _hμ_prob := hreg.1.1
  have hθ := hP.theta_pos
  have hc1 := constC1_pos_lt_one.1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv_pos : 0 < 2 * β + (d : ℝ) := by positivity
  set rBeta := smoothnessRate d β
  set C := constThresh d θ β τ κ
  set C_τ := constNoiseC d α ν τ
  set S_τ := constS d θ τ
  set V_τ := constV d τ
  set A := constOneSampleA d θ L β τ κ
  obtain ⟨hrBeta_pos, _, _, hC_pos, hCτ_nn, hS_pos, hV_ge, hV_pos, hA_nn⟩ :=
    oneSampleRateParams_nonneg d (L := L) (α := α) (ν := ν) hθ hτ hβ hγ₁ hκ
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn_min
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := one_le_real_log_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge
  have hℓ_real_lo : V_τ * Real.log (n : ℝ) ≤ (ℓ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hℓ_lo)
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := (one_le_mul_of_one_le_of_one_le hV_ge hlog_ge).trans hℓ_real_lo
    exact_mod_cast this
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
  have hlog_ceil_le_ℓ : Nat.ceil (Real.log (n : ℝ)) ≤ ℓ :=
    (Nat.ceil_mono (le_mul_of_one_le_left hlog_pos.le hV_ge)).trans hℓ_lo
  have hlog_le_n : Nat.ceil (Real.log (n : ℝ)) ≤ n := hlog_ceil_le_ℓ.trans hℓn
  let kFn : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ :=
    fun X' x ↦ localKNbr n (Real.log (n : ℝ)) β κ (knnDensityEst n ℓ X') x
  let E_L : Set Ω := (fun ω i ↦ X i ω) ⁻¹' lowerRadiusEvent d n ℓ P
  let E_U : Set Ω := (fun ω i ↦ X i ω) ⁻¹' upperRadiusEventAll d n P τ
  let E_V : Set Ω := varNoiseEvent α ν τ kFn X f_star Y
  let good : Set Ω := E_L ∩ E_U ∩ E_V
  have hX_law : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : Fin n ↦ P) μ :=
    hreg.1.iIndepFun_covariate.hasLaw_pi hreg.1.hasLaw_covariate
  have hn_neg_le : (n : ℝ) ^ (-τ) ≤ (n : ℝ) ^ (1 - τ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have hprob_L : μ.real E_Lᶜ ≤ (n : ℝ) ^ (1 - τ) :=
    (hasLaw_measureReal_preimage_le hX_law (lowerRadiusEvent d n ℓ P)ᶜ).trans
      ((measureReal_compl_lowerRadiusEvent_le hd P hP.absolutelyContinuous hn_min hτ hℓ_lo
        hℓn).trans hn_neg_le)
  have hprob_U : μ.real E_Uᶜ ≤ (n : ℝ) ^ (1 - τ) :=
    (hasLaw_measureReal_preimage_le hX_law (upperRadiusEventAll d n P τ)ᶜ).trans
      (measureReal_compl_upperRadiusEventAll_le hd P hP.absolutelyContinuous hn_min hτ)
  have hprob_V : μ.real E_Vᶜ ≤ (n : ℝ) ^ (1 - τ) :=
    (cor_variance_bound_log hd hn_min hreg hε hτ kFn).trans hn_neg_le
  have hgood_bound : ∀ {γ' : ℝ}, 0 ≤ γ' → transferFn P Q (min γ' rBeta) < ⊤ →
      ∀ ω ∈ good,
        ∫ x, (oneSampleLocalKNN n ℓ β κ (fun i ↦ X i ω) (fun i ↦ Y i ω) x - f_star x) ^ 2 ∂Q ≤
          oneSampleBnd d n ℓ θ α ν τ β L γ' κ P Q := by
    intro γ' hγ' hfin' ω ⟨⟨hL_ω, hU_ω⟩, hV_ω⟩
    set r := min γ' rBeta
    obtain ⟨_, hr_nn, hr_le, _, _, _, _, _, _⟩ :=
      oneSampleRateParams_nonneg d (L := L) (α := α) (ν := ν) hθ hτ hβ hγ' hκ
    let Xω := fun i ↦ X i ω
    let Yω := fun i ↦ Y i ω
    let pHat := knnDensityEst n ℓ Xω
    let kω := kFn Xω
    let Δ : Set (EuclideanSpace ℝ (Fin d)) := highDensityLevel (localDensity hP) n C ℓ
    have hΔ_meas : MeasurableSet Δ :=
      measurableSet_highDensityLevel (measurable_localDensity hP) n C ℓ
    have hU_ℓ : Xω ∈ upperRadiusEvent d n ℓ P τ :=
      (mem_upperRadiusEventAll_iff.mp hU_ω) ℓ (Finset.mem_Icc.mpr ⟨hlog_ceil_le_ℓ, hℓn⟩)
    obtain ⟨hinc1, hinc2⟩ := lem_inclusions hd hP hβ hτ hκ hlog_ge hℓ_real_lo hℓn hn_ratio
      hL_ω hU_ℓ
    have hk_bounds : ∀ x, Nat.ceil (Real.log (n : ℝ)) ≤ kω x ∧ kω x ≤ n :=
      fun x ↦ localKNbr_mem_Icc (Real.log (n : ℝ)) β κ pHat hlog_le_n x
    let g_hi : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      (2 * C_τ / κ * S_τ ^ rBeta + A) * (Real.log (n : ℝ) / (n : ℝ)) ^ rBeta *
        (localDensity hP x) ^ (-rBeta)
    let g_lo : ℝ := 2 * C_τ + 8 * L ^ 2
    have hpt : ∀ x, (oneSampleLocalKNN n ℓ β κ Xω Yω x - f_star x) ^ 2 ≤
        Δ.indicator g_hi x + Δᶜ.indicator (fun _ ↦ g_lo) x := fun x ↦ by
      have hdec := prop_decomp_knn hd hn3 hP hτ hβ hf (Δ := Δ) hk_bounds hinc2 hU_ω hV_ω x
      rw [oneSampleLocalKNN_def, ← nnRegEstimator_def]
      by_cases hxΔ : x ∈ Δ
      · have hxΔc : x ∉ Δᶜ := Set.notMem_compl_iff.mpr hxΔ
        simp only [hxΔ, ↓reduceIte] at hdec
        rw [Set.indicator_of_mem hxΔ, Set.indicator_of_notMem hxΔc, add_zero]
        obtain ⟨hu_lo, _, hk_eq⟩ := hinc1 x hxΔ
        obtain ⟨hcS, hcC2, _, _⟩ := constThresh_components d θ β τ κ
        have hx_two := highDensityLevel_subset_of_le (localDensity hP) n (max_le hcS hcC2) ℓ hxΔ
        obtain ⟨h_lo_ratio, h_hi_ratio⟩ :=
          lem_density_ratio_twoSided hd hP hℓ1 hℓn hτ hL_ω hU_ℓ hx_two
        have hpx_pos : 0 < localDensity hP x :=
          lt_of_lt_of_le (div_pos (mul_pos hC_pos hℓ_pos) hn_pos) hxΔ
        have hpHat_lo : S_τ⁻¹ * localDensity hP x ≤ pHat x := by
          have := mul_le_mul_of_nonneg_right h_lo_ratio hpx_pos.le
          rwa [div_mul_cancel₀ _ hpx_pos.ne'] at this
        have hpHat_hi : pHat x ≤ (θ / constC1) * localDensity hP x := by
          have := mul_le_mul_of_nonneg_right h_hi_ratio hpx_pos.le
          rwa [div_mul_cancel₀ _ hpx_pos.ne'] at this
        let u := κ * (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * pHat x) ^ rBeta
        have hk_ge_u : u ≤ (kω x : ℝ) := by
          change u ≤ (kFn Xω x : ℝ)
          rw [show kFn Xω x = Nat.ceil u from hk_eq]
          exact Nat.le_ceil u
        have hk_le_2u : (kω x : ℝ) ≤ 2 * u := by
          change (kFn Xω x : ℝ) ≤ 2 * u
          rw [show kFn Xω x = Nat.ceil u from hk_eq]
          exact nat_ceil_le_two_mul (hlog_ge.trans hu_lo)
        have hexp_sum : (d : ℝ) / (2 * β + (d : ℝ)) + rBeta = 1 := by
          dsimp [rBeta]; rw [smoothnessRate_def]; field_simp [hv_pos.ne']; ring
        have hvar_pt : 2 * C_τ * Real.log (n : ℝ) / (kω x : ℝ) ≤
            (2 * C_τ / κ * S_τ ^ rBeta) * (Real.log (n : ℝ) / (n : ℝ)) ^ rBeta *
              (localDensity hP x) ^ (-rBeta) := by
          have hnp_lo : (n : ℝ) * (S_τ⁻¹ * localDensity hP x) ≤ (n : ℝ) * pHat x :=
            mul_le_mul_of_nonneg_left hpHat_lo hn_pos.le
          have hrpow_lo : ((n : ℝ) * (S_τ⁻¹ * localDensity hP x)) ^ rBeta ≤
              ((n : ℝ) * pHat x) ^ rBeta :=
            Real.rpow_le_rpow (by positivity) hnp_lo hrBeta_pos.le
          have hu_ge : κ * (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
              ((n : ℝ) * (S_τ⁻¹ * localDensity hP x)) ^ rBeta ≤ (kω x : ℝ) :=
            (mul_le_mul_of_nonneg_left hrpow_lo (by positivity)).trans hk_ge_u
          have hden_pos : 0 < κ * (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
              ((n : ℝ) * (S_τ⁻¹ * localDensity hP x)) ^ rBeta := by positivity
          calc 2 * C_τ * Real.log (n : ℝ) / (kω x : ℝ)
              ≤ 2 * C_τ * Real.log (n : ℝ) /
                  (κ * (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
                    ((n : ℝ) * (S_τ⁻¹ * localDensity hP x)) ^ rBeta) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hu_ge
            _ = (2 * C_τ / κ * S_τ ^ rBeta) * (Real.log (n : ℝ) / (n : ℝ)) ^ rBeta *
                  (localDensity hP x) ^ (-rBeta) := by
                have hlog_split : Real.log (n : ℝ) /
                    (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) =
                    (Real.log (n : ℝ)) ^ rBeta := by
                  rw [div_eq_iff (Real.rpow_pos_of_pos hlog_pos _).ne',
                    ← Real.rpow_add hlog_pos, add_comm, hexp_sum, Real.rpow_one]
                rw [Real.mul_rpow hn_pos.le (by positivity),
                  Real.mul_rpow (by positivity) hpx_pos.le,
                  Real.inv_rpow hS_pos.le, Real.div_rpow hlog_pos.le hn_pos.le,
                  Real.rpow_neg hpx_pos.le,
                  show 2 * C_τ * Real.log (n : ℝ) /
                      (κ * (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
                        ((n : ℝ) ^ rBeta * ((S_τ ^ rBeta)⁻¹ * (localDensity hP x) ^ rBeta))) =
                    (2 * C_τ / κ) *
                        (Real.log (n : ℝ) /
                          (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ)))) /
                        ((n : ℝ) ^ rBeta * ((S_τ ^ rBeta)⁻¹ * (localDensity hP x) ^ rBeta)) by
                    ring, hlog_split]
                field_simp [hκ.ne', (Real.rpow_pos_of_pos hn_pos rBeta).ne',
                  (Real.rpow_pos_of_pos hS_pos rBeta).ne',
                  (Real.rpow_pos_of_pos hpx_pos rBeta).ne']
        have hbias_pt : 8 * L ^ 2 * (S_τ * (kω x : ℝ) / ((n : ℝ) * localDensity hP x)) ^
              (2 * β / (d : ℝ)) ≤
            A * (Real.log (n : ℝ) / (n : ℝ)) ^ rBeta * (localDensity hP x) ^ (-rBeta) := by
          have hnp_hi : (n : ℝ) * pHat x ≤ (n : ℝ) * ((θ / constC1) * localDensity hP x) :=
            mul_le_mul_of_nonneg_left hpHat_hi hn_pos.le
          have hrpow_hi : ((n : ℝ) * pHat x) ^ rBeta ≤
              ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ rBeta :=
            Real.rpow_le_rpow (mul_nonneg hn_pos.le (knnDensityEst_nonneg n ℓ Xω x)) hnp_hi
              hrBeta_pos.le
          have hk_le' : (kω x : ℝ) ≤ 2 * κ *
              (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
              ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ rBeta := by
            calc (kω x : ℝ) ≤ 2 * u := hk_le_2u
              _ ≤ 2 * (κ * (Real.log (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
                    ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ rBeta) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hrpow_hi (by positivity)) zero_le_two
              _ = _ := by ring
          have hratio_le : S_τ * (kω x : ℝ) / ((n : ℝ) * localDensity hP x) ≤
              (2 * κ * S_τ) * (θ / constC1) ^ rBeta *
                (Real.log (n : ℝ) / (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
                (localDensity hP x) ^ (-(d : ℝ) / (2 * β + (d : ℝ))) := by
            have hstep := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_le' hS_pos.le)
              (mul_nonneg hn_pos.le hpx_pos.le)
            refine hstep.trans_eq ?_
            have hθc_nn : 0 ≤ θ / constC1 := div_nonneg hθ.le hc1.le
            rw [Real.mul_rpow hn_pos.le (mul_nonneg hθc_nn hpx_pos.le),
              Real.mul_rpow hθc_nn hpx_pos.le, Real.div_rpow hlog_pos.le hn_pos.le,
              neg_div, Real.rpow_neg hpx_pos.le]
            conv_lhs =>
              rw [show (n : ℝ) * localDensity hP x =
                ((n : ℝ) ^ ((d : ℝ) / (2 * β + (d : ℝ))) * (n : ℝ) ^ rBeta) *
                  ((localDensity hP x) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
                    (localDensity hP x) ^ rBeta) by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_add hpx_pos, hexp_sum, Real.rpow_one,
                  Real.rpow_one]]
            field_simp [hn_pos.ne', hpx_pos.ne',
              (Real.rpow_pos_of_pos hn_pos _).ne',
              (Real.rpow_pos_of_pos hpx_pos _).ne']
            ring
          have hpow := Real.rpow_le_rpow (by positivity) hratio_le
            (by positivity : 0 ≤ 2 * β / (d : ℝ))
          have hm1 : 8 * L ^ 2 * (S_τ * (kω x : ℝ) / ((n : ℝ) * localDensity hP x)) ^
              (2 * β / (d : ℝ)) ≤
              8 * L ^ 2 * (((2 * κ * S_τ) * (θ / constC1) ^ rBeta *
                (Real.log (n : ℝ) / (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
                (localDensity hP x) ^ (-(d : ℝ) / (2 * β + (d : ℝ)))) ^ (2 * β / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          refine hm1.trans_eq ?_
          have he1 : rBeta * (2 * β / (d : ℝ)) = 4 * β ^ 2 / ((d : ℝ) * (2 * β + (d : ℝ))) := by
            dsimp [rBeta]; rw [smoothnessRate_def]; field_simp [hd_pos.ne', hv_pos.ne']; ring
          have he2 : (d : ℝ) / (2 * β + (d : ℝ)) * (2 * β / (d : ℝ)) = rBeta := by
            dsimp [rBeta]; rw [smoothnessRate_def]; field_simp [hd_pos.ne', hv_pos.ne']
          have he3 : -(d : ℝ) / (2 * β + (d : ℝ)) * (2 * β / (d : ℝ)) = -rBeta := by
            dsimp [rBeta]; rw [smoothnessRate_def]; field_simp [hd_pos.ne', hv_pos.ne']
          have hks_nn : 0 ≤ 2 * κ * S_τ := mul_nonneg (mul_nonneg zero_le_two hκ.le) hS_pos.le
          have hθc_nn : 0 ≤ θ / constC1 := div_nonneg hθ.le hc1.le
          have hθc_pow_nn : 0 ≤ (θ / constC1) ^ rBeta := Real.rpow_nonneg hθc_nn _
          have hlogdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlog_pos.le hn_pos.le
          have hlogpow_nn : 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) :=
            Real.rpow_nonneg hlogdiv_nn _
          have hpxpow_nn : 0 ≤ (localDensity hP x) ^ (-(d : ℝ) / (2 * β + (d : ℝ))) :=
            Real.rpow_nonneg hpx_pos.le _
          rw [Real.mul_rpow (mul_nonneg (mul_nonneg hks_nn hθc_pow_nn) hlogpow_nn) hpxpow_nn,
            Real.mul_rpow (mul_nonneg hks_nn hθc_pow_nn) hlogpow_nn,
            Real.mul_rpow hks_nn hθc_pow_nn,
            ← Real.rpow_mul hθc_nn, ← Real.rpow_mul hlogdiv_nn,
            ← Real.rpow_mul hpx_pos.le, he1, he2, he3]
          dsimp [A]; rw [constOneSampleA_def]; ring
        dsimp [g_hi]
        linarith [hdec, hvar_pt, hbias_pt]
      · have hxΔc : x ∈ Δᶜ := Set.mem_compl hxΔ
        simp only [hxΔ, ↓reduceIte] at hdec
        rw [Set.indicator_of_notMem hxΔ, Set.indicator_of_mem hxΔc, zero_add]
        have hk_ge_log : Real.log (n : ℝ) ≤ (kω x : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (hk_bounds x).1)
        have hvar_lo : 2 * C_τ * Real.log (n : ℝ) / (kω x : ℝ) ≤ 2 * C_τ := by
          have hk_pos : 0 < (kω x : ℝ) := hlog_pos.trans_le hk_ge_log
          rw [div_le_iff₀ hk_pos]
          exact mul_le_mul_of_nonneg_left hk_ge_log (by positivity)
        dsimp [g_lo]
        linarith
    have hint_lhs : Integrable (fun x ↦ (oneSampleLocalKNN n ℓ β κ Xω Yω x - f_star x) ^ 2) Q :=
      integrable_sq_oneSampleLocalKNN_sub β κ Xω Yω hβ hf
    have hcΔ_pos : 0 < C * (ℓ : ℝ) / (n : ℝ) := div_pos (mul_pos hC_pos hℓ_pos) hn_pos
    have hint_ghi : Integrable (Δ.indicator g_hi) Q := by
      rw [integrable_indicator_iff hΔ_meas]
      exact (integrableOn_localDensity_rpow_neg hP hcΔ_pos hrBeta_pos.le).const_mul _
    have hint_glo : Integrable (Δᶜ.indicator fun _ ↦ g_lo) Q :=
      (integrable_const g_lo).indicator hΔ_meas.compl
    have hint_le : ∫ x, (oneSampleLocalKNN n ℓ β κ Xω Yω x - f_star x) ^ 2 ∂Q ≤
        ∫ x, Δ.indicator g_hi x ∂Q + ∫ x, Δᶜ.indicator (fun _ ↦ g_lo) x ∂Q := by
      refine (integral_mono hint_lhs (hint_ghi.add hint_glo) hpt).trans_eq ?_
      simpa only [Pi.add_apply] using integral_add hint_ghi hint_glo
    rw [integral_indicator hΔ_meas, integral_indicator hΔ_meas.compl,
      setIntegral_const, smul_eq_mul] at hint_le
    have hhi_int : ∫ x in Δ, g_hi x ∂Q ≤
        (C * V_τ) ^ (r - rBeta) * (2 * C_τ / κ * S_τ ^ rBeta + A) *
          (transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r := by
      dsimp [g_hi]
      rw [integral_const_mul]
      have hset := setIntegral_localDensity_rpow_neg_le hP hQ.absolutelyContinuous hcΔ_pos hr_nn
        hr_le hfin'
      have hCℓ_ge : C * V_τ * (Real.log (n : ℝ) / (n : ℝ)) ≤ C * (ℓ : ℝ) / (n : ℝ) := by
        rw [show C * V_τ * (Real.log (n : ℝ) / (n : ℝ)) =
            C * (V_τ * Real.log (n : ℝ)) / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_real_lo hC_pos.le) hn_pos.le
      have hpow_Cℓ : (C * (ℓ : ℝ) / (n : ℝ)) ^ (r - rBeta) ≤
          (C * V_τ * (Real.log (n : ℝ) / (n : ℝ))) ^ (r - rBeta) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hCℓ_ge (by linarith)
      have halg : (Real.log (n : ℝ) / (n : ℝ)) ^ rBeta *
          (C * V_τ * (Real.log (n : ℝ) / (n : ℝ))) ^ (r - rBeta) =
          (C * V_τ) ^ (r - rBeta) * (Real.log (n : ℝ) / (n : ℝ)) ^ r := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          mul_left_comm ((Real.log (n : ℝ) / (n : ℝ)) ^ rBeta),
          ← Real.rpow_add (div_pos hlog_pos hn_pos), add_sub_cancel]
      calc ((2 * C_τ / κ * S_τ ^ rBeta + A) * (Real.log (n : ℝ) / (n : ℝ)) ^ rBeta) *
            ∫ x in Δ, (localDensity hP x) ^ (-rBeta) ∂Q
          ≤ ((2 * C_τ / κ * S_τ ^ rBeta + A) * (Real.log (n : ℝ) / (n : ℝ)) ^ rBeta) *
              ((C * V_τ * (Real.log (n : ℝ) / (n : ℝ))) ^ (r - rBeta) *
                (transferFn P Q r).toReal) :=
            mul_le_mul_of_nonneg_left
              (hset.trans (mul_le_mul_of_nonneg_right hpow_Cℓ ENNReal.toReal_nonneg))
              (by positivity)
        _ = (C * V_τ) ^ (r - rBeta) * (2 * C_τ / κ * S_τ ^ rBeta + A) *
              (transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r := by
            rw [show ((2 * C_τ / κ * S_τ ^ rBeta + A) * (Real.log (n : ℝ) / (n : ℝ)) ^ rBeta) *
                ((C * V_τ * (Real.log (n : ℝ) / (n : ℝ))) ^ (r - rBeta) *
                  (transferFn P Q r).toReal) =
                (2 * C_τ / κ * S_τ ^ rBeta + A) *
                  ((Real.log (n : ℝ) / (n : ℝ)) ^ rBeta *
                    (C * V_τ * (Real.log (n : ℝ) / (n : ℝ))) ^ (r - rBeta)) *
                  (transferFn P Q r).toReal by ring, halg]; ring
    have hlo_int : Q.real Δᶜ * g_lo ≤
        (2 * C_τ + 8 * L ^ 2) * (transferFn P Q r).toReal * (C * (ℓ : ℝ) / (n : ℝ)) ^ r := by
      have hsub_lo : Δᶜ ⊆ {x | localDensity hP x ≤ C * (ℓ : ℝ) / (n : ℝ)} := fun x hx ↦ by
        simp only [Δ, Set.mem_compl_iff, mem_highDensityLevel_iff, not_le] at hx
        exact hx.le
      have hQ_le := (measureReal_mono hsub_lo (measure_ne_top Q _)).trans
        (measureReal_localDensity_le_mul_transferFn hP hQ.absolutelyContinuous hcΔ_pos hr_nn hfin')
      calc Q.real Δᶜ * g_lo
          ≤ ((C * (ℓ : ℝ) / (n : ℝ)) ^ r * (transferFn P Q r).toReal) * g_lo :=
            mul_le_mul_of_nonneg_right hQ_le (by dsimp [g_lo]; positivity)
        _ = (2 * C_τ + 8 * L ^ 2) * (transferFn P Q r).toReal *
              (C * (ℓ : ℝ) / (n : ℝ)) ^ r := by dsimp [g_lo]; ring
    exact hint_le.trans ((add_le_add hhi_int hlo_int).trans_eq rfl)
  have hbad_sub : {ω |
      min (oneSampleBnd d n ℓ θ α ν τ β L γ₁ κ P Q)
          (oneSampleBnd d n ℓ θ α ν τ β L γ₂ κ P Q) <
        ∫ x, (oneSampleLocalKNN n ℓ β κ (fun i ↦ X i ω) (fun i ↦ Y i ω) x - f_star x) ^ 2 ∂Q} ⊆
      E_Lᶜ ∪ E_Uᶜ ∪ E_Vᶜ := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hω.not_ge (le_min (hgood_bound hγ₁ hfin₁ ω hnot) (hgood_bound hγ₂ hfin₂ ω hnot))
  refine (measureReal_mono hbad_sub (measure_ne_top μ _)).trans ?_
  calc μ.real (E_Lᶜ ∪ E_Uᶜ ∪ E_Vᶜ)
      ≤ μ.real (E_Lᶜ ∪ E_Uᶜ) + μ.real E_Vᶜ := measureReal_union_le _ _
    _ ≤ (μ.real E_Lᶜ + μ.real E_Uᶜ) + μ.real E_Vᶜ :=
        add_le_add_left (measureReal_union_le _ _) _
    _ ≤ (n : ℝ) ^ (1 - τ) + (n : ℝ) ^ (1 - τ) + (n : ℝ) ^ (1 - τ) :=
        add_le_add (add_le_add hprob_L hprob_U) hprob_V
    _ = 3 * (n : ℝ) ^ (1 - τ) := by ring

/-- Non-asymptotic fixed-`n` pure-transfer local `k`-NN excess-risk bound under explicit sample-size
conditions (`max 3 (2 * d) ≤ n` and `κ^((2β+d)/d) * (θ D / c₁)^(2β/d) * log n ≤ n`). -/
theorem th_transfer_local_knn_at {Ω : Type*} [MeasurableSpace Ω] {d n ℓ : ℕ}
    (hd : 1 ≤ d) (hn_min : max 3 (2 * d) ≤ n)
    {D θ α ν τ β L γ κ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hε : IsSubExpNoise α ν P_ε)
    (hτ : 0 < τ) (hβ : 0 < β) (_hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hfin : transferFn P Q (min γ (smoothnessRate d β)) < ⊤)
    (hℓ_lo : Nat.ceil (constV d τ * Real.log (n : ℝ)) ≤ ℓ) (hℓn : ℓ ≤ n)
    (hn_ratio : κ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
      (θ * D / constC1) ^ (2 * β / (d : ℝ)) * Real.log (n : ℝ) ≤ (n : ℝ))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f_star ∈ holderBall d L β)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω}
    (hreg : IsRegressionSample d n P P_ε f_star X ε Y μ) :
    μ.real {ω |
      (constThresh d θ β τ κ * constV d τ) ^ (min γ (smoothnessRate d β) - smoothnessRate d β) *
          (2 * constNoiseC d α ν τ / κ * constS d θ τ ^ smoothnessRate d β +
            constOneSampleA d θ L β τ κ) *
          (transferFn P Q (min γ (smoothnessRate d β))).toReal *
          (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) +
        (2 * constNoiseC d α ν τ + 8 * L ^ 2) *
          (transferFn P Q (min γ (smoothnessRate d β))).toReal *
          (constThresh d θ β τ κ * (ℓ : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) <
        ∫ x, (oneSampleLocalKNN n ℓ β κ (fun i ↦ X i ω) (fun i ↦ Y i ω) x -
          f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) := by
  simpa only [oneSampleBnd, min_self] using
    th_transfer_local_knn_at_min hd hn_min hP hQ hε hτ hβ _hL hγ hγ hκ hfin hfin
      hℓ_lo hℓn hn_ratio hf hreg

private lemma th_transfer_local_knn_at_min_zero {Ω : Type*} [MeasurableSpace Ω] {d n ℓ : ℕ}
    (hd : 1 ≤ d) (hn_min : max 3 (2 * d) ≤ n)
    {D θ α ν τ β L γ κ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hε : IsSubExpNoise α ν P_ε)
    (hτ : 0 < τ) (hβ : 0 < β) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hfin : transferFn P Q (min γ (smoothnessRate d β)) < ⊤)
    (hℓ_lo : Nat.ceil (constV d τ * Real.log (n : ℝ)) ≤ ℓ) (hℓn : ℓ ≤ n)
    (hn_ratio : κ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
      (θ * D / constC1) ^ (2 * β / (d : ℝ)) * Real.log (n : ℝ) ≤ (n : ℝ))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f_star ∈ holderBall d L β)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω}
    (hreg : IsRegressionSample d n P P_ε f_star X ε Y μ) :
    μ.real {ω |
      min (oneSampleBnd d n ℓ θ α ν τ β L 0 κ P Q)
          (oneSampleBnd d n ℓ θ α ν τ β L γ κ P Q) <
        ∫ x, (oneSampleLocalKNN n ℓ β κ (fun i ↦ X i ω) (fun i ↦ Y i ω) x -
          f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hfin₀ : transferFn P Q (min 0 (smoothnessRate d β)) < ⊤ := by
    rw [min_eq_left (smoothnessRate_pos hβ).le, transferFn_zero_of_isProbabilityMeasure]
    exact ENNReal.one_lt_top
  exact th_transfer_local_knn_at_min hd hn_min hP hQ hε hτ hβ hL le_rfl hγ hκ hfin₀ hfin
    hℓ_lo hℓn hn_ratio hf hreg

/-- Pure-transfer local `k`-NN excess-risk bound (`\label{th.transfer.local.knn.proof}`,
`main.tex:1420-1435`, with the sharper factor `(C * V_τ)^(r - rBeta)` produced by lines
`1472-1473` and `1482-1483`). -/
theorem th_transfer_local_knn {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν τ β L γ κ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hε : IsSubExpNoise α ν P_ε)
    (hτ : 0 < τ) (hβ : 0 < β) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hfin : transferFn P Q (min γ (smoothnessRate d β)) < ⊤) :
    ∃ N : ℕ, max 3 (2 * d) ≤ N ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n ℓ : ℕ},
        N ≤ n → Nat.ceil (constV d τ * Real.log (n : ℝ)) ≤ ℓ → ℓ ≤ n →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X ε Y μ →
          μ.real {ω |
            (constThresh d θ β τ κ * constV d τ) ^
                  (min γ (smoothnessRate d β) - smoothnessRate d β) *
                (2 * constNoiseC d α ν τ / κ * constS d θ τ ^ smoothnessRate d β +
                  constOneSampleA d θ L β τ κ) *
                (transferFn P Q (min γ (smoothnessRate d β))).toReal *
                (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) +
              (2 * constNoiseC d α ν τ + 8 * L ^ 2) *
                (transferFn P Q (min γ (smoothnessRate d β))).toReal *
                (constThresh d θ β τ κ * (ℓ : ℝ) / (n : ℝ)) ^
                  (min γ (smoothnessRate d β)) <
              ∫ x, (oneSampleLocalKNN n ℓ β κ (fun i ↦ X i ω) (fun i ↦ Y i ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) := by
  obtain ⟨N, hN_min, hN_log⟩ := exists_nat_threshold_log_le d
    (κ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) * (θ * D / constC1) ^ (2 * β / (d : ℝ)))
  exact ⟨N, hN_min, fun {Ω} _ {n ℓ} hn hℓ_lo hℓn {f_star} hf {X ε Y μ} hreg ↦
    th_transfer_local_knn_at hd (hN_min.trans hn) hP hQ hε hτ hβ hL hγ hκ hfin hℓ_lo hℓn
      (hN_log _ hn) hf hreg⟩

private lemma oneSample_printed_bound_ge {d n ℓ : ℕ} {D θ α ν τ β L γ κ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) (hτ : 0 < τ) (hβ : 0 < β) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hn3 : 3 ≤ n) :
    (constThresh d θ β τ κ * constV d τ) ^
          (min γ (smoothnessRate d β) - smoothnessRate d β) *
        (2 * constNoiseC d α ν τ / κ * constS d θ τ ^ smoothnessRate d β +
          constOneSampleA d θ L β τ κ) *
        (transferFn P Q (min γ (smoothnessRate d β))).toReal *
        (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) +
      (2 * constNoiseC d α ν τ + 8 * L ^ 2) *
        (transferFn P Q (min γ (smoothnessRate d β))).toReal *
        (constThresh d θ β τ κ * (ℓ : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) ≤
    (constV d τ / constThresh d θ β τ κ) ^
          (min γ (smoothnessRate d β) - smoothnessRate d β) *
        (2 * constNoiseC d α ν τ / κ * constS d θ τ ^ smoothnessRate d β +
          constOneSampleA d θ L β τ κ) *
        (transferFn P Q (min γ (smoothnessRate d β))).toReal *
        (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) +
      (2 * constNoiseC d α ν τ + 8 * L ^ 2) *
        (transferFn P Q (min γ (smoothnessRate d β))).toReal *
        (constThresh d θ β τ κ * (ℓ : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) := by
  obtain ⟨_, _, hr_le, hC_pos, hCτ_nn, hS_pos, _, hV_pos, hA_nn⟩ :=
    oneSampleRateParams_nonneg d (L := L) (α := α) (ν := ν) hP.theta_pos hτ hβ hγ hκ
  have h1θ : 1 ≤ θ := one_le_theta_of_inLocalMassClass hP
  have h1C : 1 ≤ constThresh d θ β τ κ := (one_le_constS_and_constThresh d h1θ hτ).2
  have hle_base : constV d τ / constThresh d θ β τ κ ≤ constThresh d θ β τ κ * constV d τ :=
    ((div_le_div_of_nonneg_left hV_pos.le zero_lt_one h1C).trans_eq (div_one _)).trans
      (le_mul_of_one_le_left hV_pos.le h1C)
  have hpow : (constThresh d θ β τ κ * constV d τ) ^
        (min γ (smoothnessRate d β) - smoothnessRate d β) ≤
      (constV d τ / constThresh d θ β τ κ) ^
        (min γ (smoothnessRate d β) - smoothnessRate d β) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hV_pos hC_pos) hle_base (sub_nonpos.mpr hr_le)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_real_log_of_three_le hn3)
  refine add_le_add_left ?_ _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by positivity))
      ENNReal.toReal_nonneg)
    (Real.rpow_nonneg (div_nonneg hlog_pos.le (Nat.cast_nonneg n)) _)

/-- Exact printed form of `\label{th.transfer.local.knn.proof}` (`main.tex:1428-1430`) with
`(V_τ / C) ^ (r - rBeta)`, deduced from `th_transfer_local_knn` using `1 ≤ C` and
`r - rBeta ≤ 0`. -/
theorem th_transfer_local_knn_printed {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν τ β L γ κ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hε : IsSubExpNoise α ν P_ε)
    (hτ : 0 < τ) (hβ : 0 < β) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hfin : transferFn P Q (min γ (smoothnessRate d β)) < ⊤) :
    ∃ N : ℕ, max 3 (2 * d) ≤ N ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n ℓ : ℕ},
        N ≤ n → Nat.ceil (constV d τ * Real.log (n : ℝ)) ≤ ℓ → ℓ ≤ n →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X ε Y μ →
          μ.real {ω |
            (constV d τ / constThresh d θ β τ κ) ^
                  (min γ (smoothnessRate d β) - smoothnessRate d β) *
                (2 * constNoiseC d α ν τ / κ * constS d θ τ ^ smoothnessRate d β +
                  constOneSampleA d θ L β τ κ) *
                (transferFn P Q (min γ (smoothnessRate d β))).toReal *
                (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) +
              (2 * constNoiseC d α ν τ + 8 * L ^ 2) *
                (transferFn P Q (min γ (smoothnessRate d β))).toReal *
                (constThresh d θ β τ κ * (ℓ : ℝ) / (n : ℝ)) ^
                  (min γ (smoothnessRate d β)) <
              ∫ x, (oneSampleLocalKNN n ℓ β κ (fun i ↦ X i ω) (fun i ↦ Y i ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) := by
  obtain ⟨N, hN_min, hmain⟩ := th_transfer_local_knn hd hP hQ hε hτ hβ hL hγ hκ hfin
  refine ⟨N, hN_min, fun {Ω} _ {n ℓ} hn hℓ_lo hℓn {f_star} hf {X ε Y μ} hreg ↦ ?_⟩
  have _hμ_prob := hreg.1.1
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans (hN_min.trans hn)
  have hB_le := oneSample_printed_bound_ge (ℓ := ℓ) (α := α) (ν := ν) (L := L) (Q := Q)
    hP hτ hβ hγ hκ hn3
  exact (measureReal_mono (fun ω hω ↦ hB_le.trans_lt hω) (measure_ne_top μ _)).trans
    (hmain hn hℓ_lo hℓn hf hreg)

private lemma oneSample_remark_bound_ge {d n : ℕ} {D θ α ν τ β L γ κ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) (hτ : 0 < τ) (hβ : 0 < β) (_hL : 0 ≤ L)
    (hγ : 0 ≤ γ) (hκ : 0 < κ) (hn3 : 3 ≤ n) :
    (constV d τ / constThresh d θ β τ κ) ^
          (min γ (smoothnessRate d β) - smoothnessRate d β) *
        (2 * constNoiseC d α ν τ / κ * constS d θ τ ^ smoothnessRate d β +
          constOneSampleA d θ L β τ κ) *
        (transferFn P Q (min γ (smoothnessRate d β))).toReal *
        (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) +
      (2 * constNoiseC d α ν τ + 8 * L ^ 2) *
        (transferFn P Q (min γ (smoothnessRate d β))).toReal *
        (constThresh d θ β τ κ * (Nat.ceil (constV d τ * Real.log (n : ℝ)) : ℝ) / (n : ℝ)) ^
          (min γ (smoothnessRate d β)) ≤
    constV d τ ^ (min γ (smoothnessRate d β)) *
      (transferFn P Q (min γ (smoothnessRate d β))).toReal *
      (2 * constNoiseC d α ν τ / κ *
          (constS d θ τ * constThresh d θ β τ κ / constV d τ) ^ smoothnessRate d β +
        constOneSampleA d θ L β τ κ * (constThresh d θ β τ κ / constV d τ) ^ smoothnessRate d β +
        (2 * constThresh d θ β τ κ) ^ (min γ (smoothnessRate d β)) *
          (2 * constNoiseC d α ν τ + 8 * L ^ 2)) *
      (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) := by
  set rBeta := smoothnessRate d β
  set r := min γ rBeta
  set C := constThresh d θ β τ κ
  set C_τ := constNoiseC d α ν τ
  set S_τ := constS d θ τ
  set V_τ := constV d τ
  set A := constOneSampleA d θ L β τ κ
  set ℓ := Nat.ceil (V_τ * Real.log (n : ℝ))
  obtain ⟨_, hr_nn, _, hC_pos, hCτ_nn, hS_pos, hV_ge, hV_pos, hA_nn⟩ :=
    oneSampleRateParams_nonneg d (L := L) (α := α) (ν := ν) hP.theta_pos hτ hβ hγ hκ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := one_le_real_log_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge
  have h1θ : 1 ≤ θ := one_le_theta_of_inLocalMassClass hP
  have h1C : 1 ≤ C := (one_le_constS_and_constThresh d h1θ hτ).2
  have hℓ_le_2V : (ℓ : ℝ) ≤ 2 * V_τ * Real.log (n : ℝ) := by
    have := nat_ceil_le_two_mul (one_le_mul_of_one_le_of_one_le hV_ge hlog_ge)
    linarith
  have hVC_le : (V_τ / C) ^ (r - rBeta) ≤ V_τ ^ r * (C / V_τ) ^ rBeta := by
    have hC_pow : C ^ (rBeta - r) ≤ C ^ rBeta :=
      Real.rpow_le_rpow_of_exponent_le h1C (by linarith)
    calc (V_τ / C) ^ (r - rBeta)
        = (C / V_τ) ^ (rBeta - r) := by
            rw [show V_τ / C = (C / V_τ)⁻¹ by field_simp [hC_pos.ne', hV_pos.ne'],
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]
      _ = C ^ (rBeta - r) * V_τ ^ (-(rBeta - r)) := by
            rw [Real.div_rpow hC_pos.le hV_pos.le, Real.rpow_neg hV_pos.le, div_eq_mul_inv]
      _ ≤ C ^ rBeta * V_τ ^ (-(rBeta - r)) :=
            mul_le_mul_of_nonneg_right hC_pow (by positivity)
      _ = V_τ ^ r * (C / V_τ) ^ rBeta := by
            rw [show -(rBeta - r) = r - rBeta by ring, sub_eq_add_neg,
              Real.rpow_add hV_pos, Real.rpow_neg hV_pos.le,
              Real.div_rpow hC_pos.le hV_pos.le, div_eq_mul_inv]
            ring
  have ht1 : (V_τ / C) ^ (r - rBeta) * (2 * C_τ / κ * S_τ ^ rBeta + A) ≤
      V_τ ^ r * (2 * C_τ / κ * (S_τ * C / V_τ) ^ rBeta + A * (C / V_τ) ^ rBeta) := by
    refine (mul_le_mul_of_nonneg_right hVC_le (by positivity)).trans_eq ?_
    rw [show S_τ * C / V_τ = S_τ * (C / V_τ) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  have ht2 : (C * (ℓ : ℝ) / (n : ℝ)) ^ r ≤
      V_τ ^ r * (2 * C) ^ r * (Real.log (n : ℝ) / (n : ℝ)) ^ r := by
    have hbase : C * (ℓ : ℝ) / (n : ℝ) ≤ V_τ * (2 * C) * (Real.log (n : ℝ) / (n : ℝ)) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_le_2V hC_pos.le)
        hn_pos.le).trans_eq (by ring)
    exact (Real.rpow_le_rpow (by positivity) hbase hr_nn).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hV_pos.le (by positivity)])
  have hlog_pow_nn : 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) ^ r :=
    Real.rpow_nonneg (div_nonneg hlog_pos.le hn_pos.le) _
  have hT_nn : 0 ≤ (transferFn P Q r).toReal := ENNReal.toReal_nonneg
  have hpart1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht1 hT_nn) hlog_pow_nn
  have hpart2 := mul_le_mul_of_nonneg_left ht2
    (mul_nonneg (by positivity : 0 ≤ 2 * C_τ + 8 * L ^ 2) hT_nn)
  linarith [show V_τ ^ r * (2 * C_τ / κ * (S_τ * C / V_τ) ^ rBeta + A * (C / V_τ) ^ rBeta) *
      (transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r +
      (2 * C_τ + 8 * L ^ 2) * (transferFn P Q r).toReal *
        (V_τ ^ r * (2 * C) ^ r * (Real.log (n : ℝ) / (n : ℝ)) ^ r) =
    V_τ ^ r * (transferFn P Q r).toReal *
      (2 * C_τ / κ * (S_τ * C / V_τ) ^ rBeta + A * (C / V_τ) ^ rBeta +
        (2 * C) ^ r * (2 * C_τ + 8 * L ^ 2)) *
      (Real.log (n : ℝ) / (n : ℝ)) ^ r by ring]

/-- Repaired post-theorem Remark (`main.tex:1437-1443`) for `ℓ = ⌈constV d τ * Real.log n⌉`:
specializing `th_transfer_local_knn_printed` (using `ℓ ≤ 2 * V_τ * log n` and `1 ≤ C`, `0 ≤ r`)
yields the factor
`V_τ ^ r * T_P(r) * [2 C_τ / κ * (S_τ C / V_τ)^r_β + A * (C / V_τ)^r_β + (2 C)^r * (2 C_τ + 8 L^2)]`
times `(log n / n)^r` (repairing `(C / C_τ)^r_β` to `(C / V_τ)^r_β` and restoring `C^r` on
`2^r * (2 C_τ + 8 L^2)`). -/
theorem rem_transfer_local_knn_ceil {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν τ β L γ κ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hε : IsSubExpNoise α ν P_ε)
    (hτ : 0 < τ) (hβ : 0 < β) (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hfin : transferFn P Q (min γ (smoothnessRate d β)) < ⊤) :
    ∃ N : ℕ, max 3 (2 * d) ≤ N ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, N ≤ n →
        let ℓ := Nat.ceil (constV d τ * Real.log (n : ℝ))
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X ε Y μ →
          μ.real {ω |
            constV d τ ^ (min γ (smoothnessRate d β)) *
              (transferFn P Q (min γ (smoothnessRate d β))).toReal *
              (2 * constNoiseC d α ν τ / κ *
                  (constS d θ τ * constThresh d θ β τ κ / constV d τ) ^ smoothnessRate d β +
                constOneSampleA d θ L β τ κ *
                  (constThresh d θ β τ κ / constV d τ) ^ smoothnessRate d β +
                (2 * constThresh d θ β τ κ) ^ (min γ (smoothnessRate d β)) *
                  (2 * constNoiseC d α ν τ + 8 * L ^ 2)) *
              (Real.log (n : ℝ) / (n : ℝ)) ^ (min γ (smoothnessRate d β)) <
              ∫ x, (oneSampleLocalKNN n ℓ β κ (fun i ↦ X i ω) (fun i ↦ Y i ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) := by
  obtain ⟨N₁, hN₁_min, hmain⟩ := th_transfer_local_knn_printed hd hP hQ hε hτ hβ hL hγ hκ hfin
  obtain ⟨N₂, _, hN₂_log⟩ := exists_nat_threshold_log_le d (2 * constV d τ)
  refine ⟨max N₁ N₂, hN₁_min.trans (le_max_left _ _), ?_⟩
  intro Ω _mΩ n hn ℓ f_star hf X ε Y μ hreg
  have _hμ_prob := hreg.1.1
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans (hN₁_min.trans hn₁)
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := one_le_real_log_of_three_le hn3
  have hV_ge : 1 ≤ constV d τ := one_le_constV d hτ
  have hℓ_le_2V : (ℓ : ℝ) ≤ 2 * constV d τ * Real.log (n : ℝ) := by
    have := nat_ceil_le_two_mul (one_le_mul_of_one_le_of_one_le hV_ge hlog_ge)
    linarith
  have hℓn : ℓ ≤ n := by
    have : (ℓ : ℝ) ≤ (n : ℝ) := hℓ_le_2V.trans (hN₂_log n hn₂)
    exact_mod_cast this
  have hB_le := oneSample_remark_bound_ge (α := α) (ν := ν) (L := L) (γ := γ) (κ := κ) (Q := Q)
    hP hτ hβ hL hγ hκ hn3
  exact (measureReal_mono (fun ω hω ↦ hB_le.trans_lt hω) (measure_ne_top μ _)).trans
    (hmain hn₁ le_rfl hℓn hf hreg)

private lemma oneSampleBnd_lt_cout {d n : ℕ} {D θ α ν τ β L γ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : InLocalMassClass D θ P) (hQ : HasLebesgueDensity d Q)
    (hτ : 0 < τ) (hβ : 0 < β) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hn3 : 3 ≤ n) (hfin : transferFn P Q (min γ (smoothnessRate d β)) < ⊤) :
    let r := min γ (smoothnessRate d β)
    let ℓ := Nat.ceil (constV d τ * Real.log (n : ℝ))
    oneSampleBnd d n ℓ θ α ν τ β L γ 1 P Q <
      oneSampleCout d θ α ν τ β L *
        ((transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r) := by
  dsimp only
  have _hQ_prob := hQ.isProbabilityMeasure
  set rBeta := smoothnessRate d β; set r := min γ rBeta
  set C := constThresh d θ β τ 1; set C_τ := constNoiseC d α ν τ
  set S_τ := constS d θ τ; set V_τ := constV d τ; set A := constOneSampleA d θ L β τ 1
  have hV_ge : 1 ≤ V_τ := one_le_constV d hτ
  have h1C : 1 ≤ C := (one_le_constS_and_constThresh d (one_le_theta_of_inLocalMassClass hP) hτ).2
  have hCτ_nn : 0 ≤ C_τ := constNoiseC_nonneg d α ν τ
  have hS_pos : 0 < S_τ := constS_pos d hP.theta_pos hτ
  have hA_nn : 0 ≤ A := constOneSampleA_nonneg d hP.theta_pos hτ zero_lt_one
  have hr_nn : 0 ≤ r := le_min hγ (smoothnessRate_pos hβ).le
  have hr_le : r ≤ rBeta := min_le_right _ _
  have hT_pos : 0 < (transferFn P Q r).toReal :=
    ENNReal.toReal_pos (transferFn_pos_of_inLocalMassClass hP hQ hr_nn).ne' hfin.ne
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_real_log_of_three_le hn3)
  have hB1 := oneSample_printed_bound_ge (ℓ := Nat.ceil (V_τ * Real.log (n : ℝ)))
    (α := α) (ν := ν) (L := L) (κ := 1) (Q := Q) hP hτ hβ hγ zero_lt_one hn3
  have hB2 := oneSample_remark_bound_ge (n := n) (α := α) (ν := ν) (L := L) (γ := γ) (κ := 1)
    (Q := Q) hP hτ hβ hL hγ zero_lt_one hn3
  have hVr : V_τ ^ r ≤ V_τ ^ rBeta := Real.rpow_le_rpow_of_exponent_le hV_ge hr_le
  have h2Cr : (2 * C) ^ r ≤ (2 * C) ^ rBeta :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hr_le
  have hcoeff_lt :
      V_τ ^ r * (2 * C_τ / 1 * (S_τ * C / V_τ) ^ rBeta + A * (C / V_τ) ^ rBeta +
        (2 * C) ^ r * (2 * C_τ + 8 * L ^ 2)) < oneSampleCout d θ α ν τ β L := by
    have hmul :
        V_τ ^ r * (2 * C_τ / 1 * (S_τ * C / V_τ) ^ rBeta + A * (C / V_τ) ^ rBeta +
          (2 * C) ^ r * (2 * C_τ + 8 * L ^ 2)) ≤
        V_τ ^ rBeta * (2 * C_τ / 1 * (S_τ * C / V_τ) ^ rBeta + A * (C / V_τ) ^ rBeta +
          (2 * C) ^ rBeta * (2 * C_τ + 8 * L ^ 2)) := by gcongr
    rw [oneSampleCout]; exact hmul.trans_lt (lt_add_one _)
  refine (hB1.trans hB2).trans_lt ?_
  rw [show V_τ ^ r * (transferFn P Q r).toReal *
      (2 * C_τ / 1 * (S_τ * C / V_τ) ^ rBeta + A * (C / V_τ) ^ rBeta +
        (2 * C) ^ r * (2 * C_τ + 8 * L ^ 2)) * (Real.log (n : ℝ) / (n : ℝ)) ^ r =
      (V_τ ^ r * (2 * C_τ / 1 * (S_τ * C / V_τ) ^ rBeta + A * (C / V_τ) ^ rBeta +
        (2 * C) ^ r * (2 * C_τ + 8 * L ^ 2))) *
      ((transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r) by ring]
  exact mul_lt_mul_of_pos_right hcoeff_lt
    (mul_pos hT_pos (Real.rpow_pos_of_pos (div_pos hlog_pos hn_pos) r))

private lemma cor_upper_bound_one_sample_core {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β L τ : ℝ} {P_ε : Measure ℝ}
    (hθ_pos : 0 < θ) (hε : IsSubExpNoise α ν P_ε)
    (hβ : 0 < β) (hL : 0 ≤ L) (hτ : 1 < τ) :
    ∃ (N : ℕ) (C_out : ℝ),
      max 3 (2 * d) ≤ N ∧ 0 < C_out ∧
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))},
        InLocalMassClass D θ P → InLocalMassClass D θ Q →
        ∀ {n : ℕ}, N ≤ n →
        ∀ {γ : ℝ}, 0 ≤ γ → ENNReal.ofReal γ < integrabilityIndex P Q →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X ε Y μ →
          let r := min γ (smoothnessRate d β)
          let ℓ := Nat.ceil (constV d τ * Real.log (n : ℝ))
          μ.real {ω |
            C_out * min 1 ((transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r) ≤
              ∫ x, (oneSampleLocalKNN n ℓ β 1 (fun i ↦ X i ω) (fun i ↦ Y i ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) := by
  by_cases hθ : 1 ≤ θ
  swap
  · refine ⟨max 3 (2 * d), 1, le_rfl, zero_lt_one, fun {P _} hP ↦ ?_⟩
    exact absurd (one_le_theta_of_inLocalMassClass hP) hθ
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hV_ge : 1 ≤ constV d τ := one_le_constV d hτ_pos
  have hCout_pos : 0 < oneSampleCout d θ α ν τ β L := by
    have := constNoiseC_nonneg d α ν τ
    have := constS_pos d hθ_pos hτ_pos
    have := constThresh_pos d β 1 hθ_pos hτ_pos
    have := constOneSampleA_nonneg (β := β) (L := L) d hθ_pos hτ_pos zero_lt_one
    dsimp [oneSampleCout]; positivity
  obtain ⟨N₁, hN₁_min, hN₁_log⟩ := exists_nat_threshold_log_le d
    ((1 : ℝ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) * (θ * D / constC1) ^ (2 * β / (d : ℝ)))
  obtain ⟨N₂, _, hN₂_log⟩ := exists_nat_threshold_log_le d (2 * constV d τ)
  refine ⟨max N₁ N₂, oneSampleCout d θ α ν τ β L,
    hN₁_min.trans (le_max_left _ _), hCout_pos, ?_⟩
  intro P Q hP hQ n hn γ hγ hγ_lt f_star hf Ω _mΩ X ε Y μ hreg r ℓ
  have _hQ_prob := hQ.isProbabilityMeasure; have _hμ_prob := hreg.1.1
  have hr_nn : 0 ≤ r := le_min hγ (smoothnessRate_pos hβ).le
  have hfin_r : transferFn P Q r < ⊤ :=
    transferFn_lt_top_of_le hr_nn (min_le_left _ _)
      (transferFn_lt_top_of_lt_integrabilityIndex hγ hγ_lt)
  have hfin₀ : transferFn P Q (min 0 (smoothnessRate d β)) < ⊤ := by
    rw [min_eq_left (smoothnessRate_pos hβ).le, transferFn_zero_of_isProbabilityMeasure]
    exact ENNReal.one_lt_top
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hn_min : max 3 (2 * d) ≤ n := hN₁_min.trans hn₁
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn_min
  have hℓn : ℓ ≤ n := by
    have := nat_ceil_le_two_mul
      (one_le_mul_of_one_le_of_one_le hV_ge (one_le_real_log_of_three_le hn3))
    exact_mod_cast
      (show (ℓ : ℝ) ≤ 2 * constV d τ * Real.log (n : ℝ) by linarith).trans (hN₂_log n hn₂)
  have hbase_at := th_transfer_local_knn_at_min_zero hd hn_min hP hQ.hasLebesgueDensity hε
    hτ_pos hβ hL hγ zero_lt_one hfin_r le_rfl hℓn (hN₁_log n hn₁) hf hreg
  have hstrict_γ := oneSampleBnd_lt_cout (α := α) (ν := ν) (L := L) hP hQ.hasLebesgueDensity
    hτ_pos hβ hL hγ hn3 hfin_r
  have hstrict_0 := oneSampleBnd_lt_cout (α := α) (ν := ν) (L := L) hP hQ.hasLebesgueDensity
    hτ_pos hβ hL le_rfl hn3 hfin₀
  simp only [min_eq_left (smoothnessRate_pos hβ).le, transferFn_zero_of_isProbabilityMeasure,
    ENNReal.toReal_one, Real.rpow_zero, mul_one] at hstrict_0
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans hbase_at
  dsimp only [r, ℓ] at hω
  rw [mul_min_of_nonneg _ _ hCout_pos.le, mul_one] at hω
  exact lt_of_lt_of_le (lt_min ((min_le_left _ _).trans_lt hstrict_0)
    ((min_le_right _ _).trans_lt hstrict_γ)) hω

/-- Pure-transfer upper bound (`\label{cor.upper.bound.one.sample.P}`, `main.tex:465-471`,
repaired quantifier order): for `1 ≤ d`, `0 < D`, `0 < θ`, `0 < β`, `0 ≤ L`, sub-exponential noise
`IsSubExpNoise α ν P_ε`, and any confidence parameter `1 < τ`, there exist a threshold
`N ≥ max 3 (2 * d)` (depending only on `d, β, θ, D, τ`) and a constant `C_out > 0` (depending only
on `d, β, θ, L, α, ν, τ` — independent of `P, Q, γ, γ*`) such that for all `n ≥ N`, the plug-in
local `k`-NN estimator `oneSampleLocalKNN n ⌈constV d τ * log n⌉ β 1` (depending only on
`d, n, β, τ`) satisfies the high-probability `L^2(Q)` excess-risk bound uniformly over all
`P, Q ∈ InLocalMassClass D θ`, all `γ ∈ [0, integrabilityIndex P Q)`, and all
`f_star ∈ holderBall d L β`. -/
theorem cor_upper_bound_one_sample_P {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β L τ : ℝ} {P_ε : Measure ℝ}
    (_hD : 0 < D) (hθ_pos : 0 < θ) (hε : IsSubExpNoise α ν P_ε)
    (hβ : 0 < β) (hL : 0 ≤ L) (hτ : 1 < τ) :
    ∃ (N : ℕ) (C_out : ℝ),
      max 3 (2 * d) ≤ N ∧ 0 < C_out ∧
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))},
        InLocalMassClass D θ P → InLocalMassClass D θ Q →
        ∀ {n : ℕ}, N ≤ n →
        ∀ {γ : ℝ}, 0 ≤ γ → ENNReal.ofReal γ < integrabilityIndex P Q →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X ε Y μ →
          let r := min γ (smoothnessRate d β)
          let ℓ := Nat.ceil (constV d τ * Real.log (n : ℝ))
          μ.real {ω |
            C_out * (transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r ≤
              ∫ x, (oneSampleLocalKNN n ℓ β 1 (fun i ↦ X i ω) (fun i ↦ Y i ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) := by
  obtain ⟨N, C_out, hN, hC, hmain⟩ :=
    cor_upper_bound_one_sample_core hd hθ_pos hε hβ hL hτ
  refine ⟨N, C_out, hN, hC, ?_⟩
  intro P Q hP hQ n hn γ hγ hγ_lt f_star hf Ω _mΩ X ε Y μ hreg r ℓ
  have _hμ_prob := hreg.1.1
  have hle : C_out * min 1 ((transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r) ≤
      C_out * (transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
  exact (measureReal_mono (fun ω hω ↦ hle.trans hω) (measure_ne_top μ _)).trans
    (hmain hP hQ hn hγ hγ_lt hf hreg)

/-- Pure-transfer upper bound capped at `C_out`: same statement as `cor_upper_bound_one_sample_P`
with excess-risk threshold `C_out * min 1 ((transferFn P Q r).toReal * (Real.log n / n) ^ r)`. -/
theorem cor_upper_bound_one_sample_P_min_one {d : ℕ} (hd : 1 ≤ d)
    {D θ α ν β L τ : ℝ} {P_ε : Measure ℝ}
    (_hD : 0 < D) (hθ_pos : 0 < θ) (hε : IsSubExpNoise α ν P_ε)
    (hβ : 0 < β) (hL : 0 ≤ L) (hτ : 1 < τ) :
    ∃ (N : ℕ) (C_out : ℝ),
      max 3 (2 * d) ≤ N ∧ 0 < C_out ∧
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))},
        InLocalMassClass D θ P → InLocalMassClass D θ Q →
        ∀ {n : ℕ}, N ≤ n →
        ∀ {γ : ℝ}, 0 ≤ γ → ENNReal.ofReal γ < integrabilityIndex P Q →
        ∀ {f_star : EuclideanSpace ℝ (Fin d) → ℝ}, f_star ∈ holderBall d L β →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω},
          IsRegressionSample d n P P_ε f_star X ε Y μ →
          let r := min γ (smoothnessRate d β)
          let ℓ := Nat.ceil (constV d τ * Real.log (n : ℝ))
          μ.real {ω |
            C_out * min 1 ((transferFn P Q r).toReal * (Real.log (n : ℝ) / (n : ℝ)) ^ r) ≤
              ∫ x, (oneSampleLocalKNN n ℓ β 1 (fun i ↦ X i ω) (fun i ↦ Y i ω) x -
                f_star x) ^ 2 ∂Q} ≤ 3 * (n : ℝ) ^ (1 - τ) :=
  cor_upper_bound_one_sample_core hd hθ_pos hε hβ hL hτ

end OneSampleUpperBounds

end Papers.arxiv_2603_05897
