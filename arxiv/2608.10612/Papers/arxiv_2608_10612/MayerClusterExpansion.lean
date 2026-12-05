module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.GibbsLimit
public import Papers.arxiv_2608_10612.MayerPowerSeries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Analytic Mayer Cluster Bounds, Remainder Vanishing, and Independence Characterization

Completion of Section 7 (`\label{Sectiongl}`, equations `(7.9)`, `(7.15)`–`(7.26)`, and the
uniqueness / vanishing-potential discussion on lines 2836–2850) of *Morrey's Derivation of
Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612v1`) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».singleMayerIntegral`,
  `Papers.«arxiv-2608.10612».integrable_singleMayerIntegrand`,
  `Papers.«arxiv-2608.10612».integrable_mayerHl1`,
  `Papers.«arxiv-2608.10612».integrable_mayerhlp`,
  `Papers.«arxiv-2608.10612».mayerhlp_L1_bound_general`: unconditional `L¹` integrability and
  uniform norms of `mayerHl1` and `mayerhlp` for every `HasMorreyPairPotential`.
* `Papers.«arxiv-2608.10612».mayerhlp_L1_bound_7_26_repaired`,
  `Papers.«arxiv-2608.10612».errata_7_26_missing_lp_factor`: repaired `(7.26)` bound
  (`∫ |h_{lp}| ≤ l^p τ₀^p`, hence `(1 / p!) ∫ |h_{lp}| ≤ e^l τ₀^p`) and counterexample on
  `Φ(r) = r^{-4}` proving that printed `(7.26)` without `l^p` or `1 / p!` fails as `l = p → ∞`.
* `Papers.«arxiv-2608.10612».lemma7_1_remainder_tendsto_zero`,
  `Papers.«arxiv-2608.10612».correlation_integral_series_7_9`: passage to the limit `p → ∞` in
  `lemma7_1_repaired` (`(7.4)`) and unique recovery of the integral series `(7.9)` under the
  asymptotic boundary condition `(6.2)`.
* `Papers.«arxiv-2608.10612».mayer_cluster_stirling_bound`,
  `Papers.«arxiv-2608.10612».mayerClusterConstC1`,
  `Papers.«arxiv-2608.10612».mayer_series_7_24_repaired`,
  `Papers.«arxiv-2608.10612».errata_7_24_constant_discrepancy`: Stirling cluster bound `(7.24)` with
  the required `e^l` factor and arithmetic disproof of the `l`-independent constant `C₁` in printed
  `(7.24)`.
* `Papers.«arxiv-2608.10612».independent_correlations_iff_zero_potential`: exact characterization
  proving `g_l ≡ 1` solves the correlation system `(7.3)` iff the radial pair potential vanishes.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 7, lines 2617–2850):
  - `(7.4)` -> `(7.9)`: `lemma7_1_remainder_tendsto_zero`, `correlation_integral_series_7_9`.
  - `(7.24)`: `mayer_cluster_stirling_bound`, `mayer_series_7_24_repaired`,
    `errata_7_24_constant_discrepancy`.
  - `(7.26)`: `mayerhlp_L1_bound_general`, `mayerhlp_L1_bound_7_26_repaired`,
    `errata_7_26_missing_lp_factor`.
  - `g_l ≡ 1 ↔ Φ = 0` (line 2848): `independent_correlations_iff_zero_potential`.

## Formalization notes

* Equation `(7.24)` (lines 2817–2824) omits the factor `e^l` from Stirling's estimate of
  `(l + p)^{p - 1} e^{-p} / p!` (`errata_7_24_constant_discrepancy`).
* Equation `(7.26)` (lines 2838–2843) omits `l^p` (or `1 / p!`) on the raw product kernel `h_{lp}`
  defined in `(7.5)` (`errata_7_26_missing_lp_factor`); once combined with `1 / p!` in `(7.4)`,
  `l^p / p! ≤ e^l` restores exponential growth (`mayerhlp_L1_bound_7_26_repaired`).
  See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteSpace3MCE : SigmaFinite (volume : Measure Space3) := inferInstance

local instance instSigmaFiniteConfig3MCE (p : ℕ) :
    SigmaFinite (volume : Measure (Fin p → Space3)) := inferInstance

/-! ### 1. Unconditional `L¹` Integrability of Mayer Kernels and `(7.26)` -/

/-- Absolute single-particle Mayer f-bond integral `∫_{ℝ³} |1 - exp(-2 A K Φ(‖ξ‖))| dξ`. -/
def singleMayerIntegral (K A : ℝ) (Φ : ℝ → ℝ) : ℝ :=
  ∫ ξ : Space3, |1 - Real.exp (-2 * A * K * Φ ‖ξ‖)|

theorem singleMayerIntegral_def (K A : ℝ) (Φ : ℝ → ℝ) :
    singleMayerIntegral K A Φ = ∫ ξ : Space3, |1 - Real.exp (-2 * A * K * Φ ‖ξ‖)| := by
  unfold singleMayerIntegral; rfl

theorem singleMayerIntegral_nonneg (K A : ℝ) (Φ : ℝ → ℝ) :
    0 ≤ singleMayerIntegral K A Φ := by
  rw [singleMayerIntegral_def]
  exact integral_nonneg fun _ ↦ abs_nonneg _

private lemma abs_one_sub_exp_le_of_le {t M : ℝ} (hM : 0 ≤ M) (ht : t ≤ M) :
    |1 - Real.exp t| ≤ Real.exp M * |t| := by
  rcases le_or_gt t 0 with ht0 | ht0
  · have hexp_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
    have h1 : 1 - Real.exp t ≤ -t := by linarith [Real.add_one_le_exp t]
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le1), abs_of_nonpos ht0]
    exact h1.trans (le_mul_of_one_le_left (neg_nonneg.mpr ht0) (Real.one_le_exp hM))
  · have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht0.le
    have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have h2 : Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hexp_ge1), abs_of_pos ht0, h2]
    exact mul_le_mul (Real.exp_le_exp.mpr ht) h1
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le))) (Real.exp_pos M).le

private lemma ae_ne_zero_space3 : ∀ᵐ ξ : Space3 ∂volume, ξ ≠ 0 := by
  rw [ae_iff]; simp

/-- Unconditional `L¹(ℝ³)` integrability of `ξ ↦ |1 - exp(-2 A K Φ(‖ξ‖))|` for every Morrey pair
potential (`0 ≤ K`, `0 ≤ A`). -/
theorem integrable_singleMayerIntegrand {Φ Φ' : ℝ → ℝ} {s δ K A : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    Integrable fun ξ : Space3 ↦ |1 - Real.exp (-2 * A * K * Φ ‖ξ‖)| := by
  obtain ⟨hs, _, _, _, _, hinf, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  obtain ⟨m_bd, hm0, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  obtain ⟨r₁, hr₁⟩ := Metric.tendsto_atTop.mp hinf 1 zero_lt_one
  let r₂ : ℝ := max 1 r₁
  have hr₂_pos : 0 < r₂ := by positivity
  let Φ₁ : ℝ → ℝ := fun r ↦ if 0 < r then Φ r else 0
  have hΦ₁_meas : Measurable Φ₁ :=
    (hasMorreyPairPotential_continuousOn hΦ).measurable_piecewise continuousOn_const
      measurableSet_Ioi
  let g : Space3 → ℝ := fun ξ ↦ |1 - Real.exp (-2 * A * K * Φ₁ ‖ξ‖)|
  have hg_meas : Measurable g := continuous_abs.measurable.comp
    (measurable_const.sub (((hΦ₁_meas.comp measurable_norm).const_mul (-2 * A * K)).exp))
  have hAK : 0 ≤ A * K := mul_nonneg hA hK
  have hball : IntegrableOn g (Metric.closedBall 0 r₂) := by
    have : Fact (volume (Metric.closedBall (0 : Space3) r₂) < ⊤) := ⟨measure_closedBall_lt_top⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable.restrict
      (1 + Real.exp (2 * A * K * m_bd)) (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [g, Φ₁]
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hle : -2 * A * K * (if 0 < ‖ξ‖ then Φ ‖ξ‖ else 0) ≤ 2 * A * K * m_bd := by
      split_ifs with hp
      · nlinarith [hm_bd ‖ξ‖ hp]
      · simp only [mul_zero]; positivity
    exact (abs_sub _ _).trans (by
      rw [abs_one, abs_of_pos (Real.exp_pos _)]
      linarith [Real.exp_le_exp.mpr hle])
  have hnorm_int : IntegrableOn (fun ξ : Space3 ↦ ‖ξ‖ ^ (-s)) (Metric.closedBall 0 r₂)ᶜ :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hr₂_pos).mpr
      (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)
  have hout : IntegrableOn g (Metric.closedBall 0 r₂)ᶜ := by
    let C_out : ℝ := Real.exp (2 * A * K) * (2 * A * K)
    refine (hnorm_int.const_mul C_out).mono hg_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with ξ hξ
    have hr_gt : r₂ < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    have hpos : 0 < ‖ξ‖ := hr₂_pos.trans hr_gt
    have hr_ge1 : 1 ≤ ‖ξ‖ := (le_max_left 1 r₁).trans hr_gt.le
    have hdist : |‖ξ‖ ^ s * Φ ‖ξ‖| < 1 := by
      simpa [Real.dist_eq] using hr₁ ‖ξ‖ ((le_max_right 1 r₁).trans hr_gt.le)
    have hΦ_abs : |Φ ‖ξ‖| ≤ ‖ξ‖ ^ (-s) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos s)] at hdist
      have hmul := mul_le_mul_of_nonneg_left hdist.le (Real.rpow_pos_of_pos hpos (-s)).le
      rwa [mul_one, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
        one_mul] at hmul
    have hrpow_le1 : ‖ξ‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr_ge1 (by linarith)
    have ht_le : -2 * A * K * Φ₁ ‖ξ‖ ≤ 2 * A * K := by
      simp only [Φ₁, hpos, ↓reduceIte]
      have h1 : |Φ ‖ξ‖| ≤ 1 := hΦ_abs.trans hrpow_le1
      nlinarith [(abs_le.mp h1).1]
    have habs := abs_one_sub_exp_le_of_le (by positivity : 0 ≤ 2 * A * K) ht_le
    dsimp only [g]
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine habs.trans ?_
    simp only [Φ₁, hpos, ↓reduceIte]
    rw [show -2 * A * K * Φ ‖ξ‖ = -(2 * A * K) * Φ ‖ξ‖ by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * A * K)]
    calc Real.exp (2 * A * K) * (2 * A * K * |Φ ‖ξ‖|)
        ≤ Real.exp (2 * A * K) * (2 * A * K * ‖ξ‖ ^ (-s)) := by gcongr
      _ = C_out * ‖ξ‖ ^ (-s) := by dsimp only [C_out]; ring
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← (Metric.closedBall (0 : Space3) r₂).union_compl_self]
    exact hball.union hout
  refine hg_int.congr ?_
  filter_upwards [ae_ne_zero_space3] with ξ hξ
  simp only [g, Φ₁, norm_pos_iff.mpr hξ, ↓reduceIte]

private lemma abs_one_sub_exp_sum_le : ∀ (n : ℕ) (u : Fin n → ℝ) {M : ℝ}, 0 ≤ M →
    (∀ j : Fin n, u j ≤ M) →
    |1 - Real.exp (∑ j : Fin n, u j)| ≤
      (Real.exp M) ^ n * ∑ j : Fin n, |1 - Real.exp (u j)|
  | 0, _, _, _, _ => by simp
  | n + 1, u, M, hM, hu => by
    rw [Fin.sum_univ_succ, Real.exp_add,
      show 1 - Real.exp (u 0) * Real.exp (∑ i : Fin n, u i.succ) =
        (1 - Real.exp (u 0)) + Real.exp (u 0) * (1 - Real.exp (∑ i : Fin n, u i.succ)) by ring]
    have hih := abs_one_sub_exp_sum_le n (fun i ↦ u i.succ) hM (fun i ↦ hu i.succ)
    have h1_le : 1 ≤ (Real.exp M) ^ (n + 1) := one_le_pow₀ (Real.one_le_exp hM)
    have he0 : Real.exp (u 0) ≤ Real.exp M := Real.exp_le_exp.mpr (hu 0)
    calc |(1 - Real.exp (u 0)) + Real.exp (u 0) * (1 - Real.exp (∑ i : Fin n, u i.succ))|
        ≤ |1 - Real.exp (u 0)| + |Real.exp (u 0) * (1 - Real.exp (∑ i : Fin n, u i.succ))| :=
          abs_add_le _ _
      _ = 1 * |1 - Real.exp (u 0)| +
            Real.exp (u 0) * |1 - Real.exp (∑ i : Fin n, u i.succ)| := by
          rw [one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ (Real.exp M) ^ (n + 1) * |1 - Real.exp (u 0)| +
            Real.exp M * ((Real.exp M) ^ n * ∑ i : Fin n, |1 - Real.exp (u i.succ)|) :=
          add_le_add (mul_le_mul_of_nonneg_right h1_le (abs_nonneg _))
            (mul_le_mul he0 hih (abs_nonneg _) (Real.exp_pos M).le)
      _ = (Real.exp M) ^ (n + 1) * ∑ j : Fin (n + 1), |1 - Real.exp (u j)| := by
          rw [Fin.sum_univ_succ, pow_succ']; ring

private lemma one_sub_exp_neg_sum_le : ∀ (n : ℕ) (v : Fin n → ℝ), (∀ j : Fin n, 0 ≤ v j) →
    1 - Real.exp (-(∑ j : Fin n, v j)) ≤ ∑ j : Fin n, (1 - Real.exp (-v j))
  | 0, _, _ => by simp
  | n + 1, v, hv => by
    rw [Fin.sum_univ_succ, neg_add, Real.exp_add,
      show 1 - Real.exp (-v 0) * Real.exp (-(∑ i : Fin n, v i.succ)) =
        (1 - Real.exp (-v 0)) + Real.exp (-v 0) * (1 - Real.exp (-(∑ i : Fin n, v i.succ))) by
          ring]
    have hih := one_sub_exp_neg_sum_le n (fun i ↦ v i.succ) (fun i ↦ hv i.succ)
    have he0 : Real.exp (-v 0) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv 0))
    have hnn : 0 ≤ 1 - Real.exp (-(∑ i : Fin n, v i.succ)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
        hv i.succ)))
    have hs_nn : 0 ≤ ∑ i : Fin n, (1 - Real.exp (-v i.succ)) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (hv i.succ)))
    rw [Fin.sum_univ_succ]
    nlinarith [mul_le_mul he0 hih hnn zero_le_one]

private lemma ae_ne_extXi {m : ℕ} (ξ : Fin m → Space3) :
    ∀ᵐ η₁ : Space3 ∂volume, ∀ j : Fin (m + 1), η₁ ≠ extXi ξ j := by
  rw [ae_iff, show {η₁ : Space3 | ¬ ∀ j : Fin (m + 1), η₁ ≠ extXi ξ j} =
      ⋃ j : Fin (m + 1), {η₁ : Space3 | η₁ = extXi ξ j} by ext; simp [eq_comm]]
  simp_rw [measure_iUnion_null_iff]
  intro j; simp

/-- Unconditional `L¹(ℝ³)` integrability of `mayerHl1 K Φ A ξ` for every Morrey pair potential. -/
theorem integrable_mayerHl1 {Φ Φ' : ℝ → ℝ} {s δ K A : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    {m : ℕ} (ξ : Fin m → Space3) :
    Integrable (mayerHl1 K Φ A ξ) := by
  obtain ⟨m_bd, hm0, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  let Φ₁ : ℝ → ℝ := fun r ↦ if 0 < r then Φ r else 0
  have hΦ₁_meas : Measurable Φ₁ :=
    (hasMorreyPairPotential_continuousOn hΦ).measurable_piecewise continuousOn_const
      measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (mayerHl1 K Φ A ξ) volume := by
    have hm1 : Measurable fun η₁ : Space3 ↦
        1 - Real.exp (-2 * A * K * ∑ j : Fin (m + 1), Φ₁ ‖η₁ - extXi ξ j‖) :=
      measurable_const.sub (((Finset.measurable_sum _ fun j _ ↦
        hΦ₁_meas.comp ((continuous_id.sub continuous_const).norm.measurable)).const_mul
          (-2 * A * K)).exp)
    refine hm1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_ne_extXi ξ] with η₁ hη
    rw [mayerHl1_def, omegaPotential_def]
    congr 3; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Φ₁, norm_pos_iff.mpr (sub_ne_zero.mpr (hη j))]
  have hdom_j : ∀ j : Fin (m + 1),
      Integrable fun η₁ : Space3 ↦ |1 - Real.exp (-2 * A * K * Φ ‖η₁ - extXi ξ j‖)| :=
    fun j ↦ (integrable_singleMayerIntegrand hΦ hK hA).comp_sub_right (extXi ξ j)
  let M : ℝ := 2 * A * K * m_bd
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hdom : Integrable fun η₁ : Space3 ↦
      (Real.exp M) ^ (m + 1) *
        ∑ j : Fin (m + 1), |1 - Real.exp (-2 * A * K * Φ ‖η₁ - extXi ξ j‖)| :=
    (integrable_finsetSum _ fun j _ ↦ hdom_j j).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_ne_extXi ξ] with η₁ hη
  rw [Real.norm_eq_abs, mayerHl1_def, omegaPotential_def, Finset.mul_sum]
  exact abs_one_sub_exp_sum_le (m + 1)
    (fun j ↦ -2 * A * K * Φ ‖η₁ - extXi ξ j‖) hM_nn fun j ↦ by
      have hpos : 0 < ‖η₁ - extXi ξ j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hη j))
      dsimp only [M]; nlinarith [hm_bd _ hpos, mul_nonneg hA hK]

/-- Uniform `L¹` bound on `mayerHl1` for general and nonnegative Morrey pair potentials. -/
theorem integral_abs_mayerHl1_le {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ m_bd ≥ 0, ∀ {K A : ℝ}, 0 ≤ K → 0 ≤ A → ∀ {m : ℕ} (ξ : Fin m → Space3),
      (∫ η₁ : Space3, |mayerHl1 K Φ A ξ η₁| ≤
        ((m + 1 : ℕ) : ℝ) * Real.exp (2 * A * K * m_bd * ((m + 1 : ℕ) : ℝ)) *
          singleMayerIntegral K A Φ) ∧
      ((∀ r > 0, 0 ≤ Φ r) →
        ∫ η₁ : Space3, |mayerHl1 K Φ A ξ η₁| ≤ ((m + 1 : ℕ) : ℝ) * tauZero K A Φ) := by
  obtain ⟨m_bd, hm0, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  refine ⟨m_bd, hm0, fun {K A} hK hA {m} ξ ↦ ?_⟩
  have hdom_j : ∀ j : Fin (m + 1),
      Integrable fun η₁ : Space3 ↦ |1 - Real.exp (-2 * A * K * Φ ‖η₁ - extXi ξ j‖)| :=
    fun j ↦ (integrable_singleMayerIntegrand hΦ hK hA).comp_sub_right (extXi ξ j)
  let M : ℝ := 2 * A * K * m_bd
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hae1 : ∀ᵐ η₁ : Space3 ∂volume,
      |mayerHl1 K Φ A ξ η₁| ≤ (Real.exp M) ^ (m + 1) *
        ∑ j : Fin (m + 1), |1 - Real.exp (-2 * A * K * Φ ‖η₁ - extXi ξ j‖)| := by
    filter_upwards [ae_ne_extXi ξ] with η₁ hη
    rw [mayerHl1_def, omegaPotential_def, Finset.mul_sum]
    exact abs_one_sub_exp_sum_le (m + 1)
      (fun j ↦ -2 * A * K * Φ ‖η₁ - extXi ξ j‖) hM_nn fun j ↦ by
        have hpos : 0 < ‖η₁ - extXi ξ j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hη j))
        dsimp only [M]; nlinarith [hm_bd _ hpos, mul_nonneg hA hK]
  have hb1 : ∫ η₁ : Space3, |mayerHl1 K Φ A ξ η₁| ≤
      ((m + 1 : ℕ) : ℝ) * Real.exp (2 * A * K * m_bd * ((m + 1 : ℕ) : ℝ)) *
        singleMayerIntegral K A Φ := by
    have hle := integral_mono_ae (integrable_mayerHl1 hΦ hK hA ξ).abs
      ((integrable_finsetSum _ fun j _ ↦ hdom_j j).const_mul _) hae1
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hdom_j j] at hle
    have hsh : ∀ j : Fin (m + 1),
        (∫ η₁ : Space3, |1 - Real.exp (-2 * A * K * Φ ‖η₁ - extXi ξ j‖)|) =
          singleMayerIntegral K A Φ := fun j ↦ by
      rw [singleMayerIntegral_def]
      exact integral_sub_right_eq_self
        (fun z : Space3 ↦ |1 - Real.exp (-2 * A * K * Φ ‖z‖)|) (extXi ξ j)
    simp_rw [hsh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    refine hle.trans_eq ?_
    rw [← Real.exp_nat_mul]
    dsimp only [M]; ring_nf
  refine ⟨hb1, fun hΦ_nn ↦ ?_⟩
  have hsingle_eq_tau : singleMayerIntegral K A Φ = tauZero K A Φ := by
    rw [singleMayerIntegral_def, tauZero_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_space3] with z hz
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnn : 0 ≤ Φ ‖z‖ := hΦ_nn ‖z‖ hpos
    have h1 : posPartPhi Φ ‖z‖ = Φ ‖z‖ := by rw [posPartPhi_def]; exact max_eq_left hnn
    have hsub_nn : 0 ≤ 1 - Real.exp (-2 * A * K * Φ ‖z‖) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hA hK]))
    rw [abs_of_nonneg hsub_nn, h1]; ring_nf
  have hae2 : ∀ᵐ η₁ : Space3 ∂volume,
      |mayerHl1 K Φ A ξ η₁| ≤
        ∑ j : Fin (m + 1), |1 - Real.exp (-2 * A * K * Φ ‖η₁ - extXi ξ j‖)| := by
    filter_upwards [ae_ne_extXi ξ] with η₁ hη
    have hv_nn : ∀ j : Fin (m + 1), 0 ≤ 2 * A * K * Φ ‖η₁ - extXi ξ j‖ := fun j ↦ by
      have hp := hΦ_nn _ (norm_pos_iff.mpr (sub_ne_zero.mpr (hη j)))
      nlinarith [mul_nonneg hA hK]
    have hhl1_nn : 0 ≤ mayerHl1 K Φ A ξ η₁ := by
      rw [mayerHl1_def, omegaPotential_def]
      refine sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
      have hs : 0 ≤ ∑ j : Fin (m + 1), Φ ‖η₁ - extXi ξ j‖ := Finset.sum_nonneg fun j _ ↦
        hΦ_nn _ (norm_pos_iff.mpr (sub_ne_zero.mpr (hη j)))
      nlinarith [mul_nonneg hA hK]
    have hsum_neg : -2 * A * K * ∑ j : Fin (m + 1), Φ ‖η₁ - extXi ξ j‖ =
        -(∑ j : Fin (m + 1), (2 * A * K * Φ ‖η₁ - extXi ξ j‖)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [abs_of_nonneg hhl1_nn, mayerHl1_def, omegaPotential_def, hsum_neg]
    refine (one_sub_exp_neg_sum_le (m + 1) _ hv_nn).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_nn : 0 ≤ 1 - Real.exp (-2 * A * K * Φ ‖η₁ - extXi ξ j‖) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hv_nn j]))
    rw [abs_of_nonneg hj_nn]; ring_nf
  have hle2 := integral_mono_ae (integrable_mayerHl1 hΦ hK hA ξ).abs
    (integrable_finsetSum _ fun j _ ↦ hdom_j j) hae2
  rw [integral_finsetSum _ fun j _ ↦ hdom_j j] at hle2
  have hsh2 : ∀ j : Fin (m + 1),
      (∫ η₁ : Space3, |1 - Real.exp (-2 * A * K * Φ ‖η₁ - extXi ξ j‖)|) =
        tauZero K A Φ := fun j ↦ by
    rw [← hsingle_eq_tau, singleMayerIntegral_def]
    exact integral_sub_right_eq_self
      (fun z : Space3 ↦ |1 - Real.exp (-2 * A * K * Φ ‖z‖)|) (extXi ξ j)
  simp_rw [hsh2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle2
  exact hle2

private lemma aestronglyMeasurable_mayerKp {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (K A : ℝ) (p : ℕ) :
    AEStronglyMeasurable (mayerKp K Φ A (p := p)) volume := by
  let Φ₁ : ℝ → ℝ := fun r ↦ if 0 < r then Φ r else 0
  have hΦ₁_meas : Measurable Φ₁ :=
    (hasMorreyPairPotential_continuousOn hΦ).measurable_piecewise continuousOn_const
      measurableSet_Ioi
  have hm : Measurable fun η : Fin p → Space3 ↦
      Real.exp (-A * K * ∑ i : Fin p, ∑ k ∈ Finset.univ.erase i, Φ₁ ‖η i - η k‖) :=
    (((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
      hΦ₁_meas.comp (((continuous_pi_iff.mp continuous_id i).sub
        (continuous_pi_iff.mp continuous_id k)).norm.measurable)).const_mul (-A * K)).exp)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_injective_config3 p] with η hη
  rw [mayerKp_def]; congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : η i - η k ≠ 0 := sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hk).1 (hη h).symm
  simp [Φ₁, norm_pos_iff.mpr hne]

private lemma hae_mayerhlp_le {K A L : ℝ} {Φ : ℝ → ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hL : ∀ (n : ℕ) (y : Fin n → Space3), Function.Injective y →
      -(n : ℝ) * L ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Φ ‖y i - y j‖)
    {m p : ℕ} (ξ : Fin m → Space3) :
    ∀ᵐ η : Fin p → Space3 ∂volume,
      |mayerhlp K Φ A ξ η| ≤
        (Real.exp (A * K * L)) ^ p * ∏ r : Fin p, |mayerHl1 K Φ A ξ (η r)| := by
  filter_upwards [ae_injective_config3 p] with η hη
  rw [mayerhlp_def, mayerHlp_def, abs_mul, Finset.abs_prod]
  have hKp_pos : 0 < mayerKp K Φ A η := by rw [mayerKp_def]; exact Real.exp_pos _
  have hKp_le : mayerKp K Φ A η ≤ (Real.exp (A * K * L)) ^ p := by
    have hlb := hL p η hη
    rw [mayerKp_def, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hA hK])
  rw [abs_of_pos hKp_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right hKp_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)

/-- Unconditional `L¹((ℝ³)^p)` integrability of the full Mayer kernel `mayerhlp K Φ A ξ` for every
Morrey pair potential (`0 ≤ K`, `0 ≤ A`). -/
theorem integrable_mayerhlp {Φ Φ' : ℝ → ℝ} {s δ K A : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    {m p : ℕ} (ξ : Fin m → Space3) :
    Integrable (mayerhlp K Φ A ξ (p := p)) := by
  obtain ⟨L, _, hL⟩ := morrey_pair_sum_lower_bound hΦ
  have hprod_int : Integrable fun η : Fin p → Space3 ↦ ∏ r : Fin p, |mayerHl1 K Φ A ξ (η r)| :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦ (integrable_mayerHl1 hΦ hK hA ξ).abs
  have hmeas : AEStronglyMeasurable (mayerhlp K Φ A ξ (p := p)) volume := by
    have hH : AEStronglyMeasurable (mayerHlp K Φ A ξ (p := p)) volume := by
      rw [show mayerHlp K Φ A ξ (p := p) = fun η ↦ ∏ r : Fin p, mayerHl1 K Φ A ξ (η r) from
        funext (mayerHlp_def K Φ A ξ)]
      exact (MeasureTheory.Integrable.fintype_prod
        fun _ ↦ integrable_mayerHl1 hΦ hK hA ξ).aestronglyMeasurable
    exact (hH.mul (aestronglyMeasurable_mayerKp hΦ K A p)).congr
      (Eventually.of_forall fun η ↦ (mayerhlp_def K Φ A ξ η).symm)
  refine (hprod_int.const_mul ((Real.exp (A * K * L)) ^ p)).mono' hmeas ?_
  filter_upwards [hae_mayerhlp_le hK hA hL ξ] with η hη
  rwa [Real.norm_eq_abs]

/-- General `L¹` norm bound on `mayerhlp` for every Morrey pair potential (`0 ≤ K`, `0 ≤ A`). -/
theorem mayerhlp_L1_bound_general {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ (m_bd L : ℝ), 0 ≤ m_bd ∧ 0 ≤ L ∧
      ∀ {K A : ℝ}, 0 ≤ K → 0 ≤ A → ∀ {m p : ℕ} (ξ : Fin m → Space3),
        ∫ η : Fin p → Space3, |mayerhlp K Φ A ξ η| ≤
          (((m + 1 : ℕ) : ℝ) * Real.exp (2 * A * K * m_bd * ((m + 1 : ℕ) : ℝ)) *
            singleMayerIntegral K A Φ * Real.exp (A * K * L)) ^ p := by
  obtain ⟨m_bd, hm_nn, hhl1_bd⟩ := integral_abs_mayerHl1_le hΦ
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound hΦ
  refine ⟨m_bd, L, hm_nn, hL_nn, fun {K A} hK hA {m p} ξ ↦ ?_⟩
  have hprod_int : Integrable fun η : Fin p → Space3 ↦ ∏ r : Fin p, |mayerHl1 K Φ A ξ (η r)| :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦ (integrable_mayerHl1 hΦ hK hA ξ).abs
  have hle := integral_mono_ae (integrable_mayerhlp hΦ hK hA ξ).abs
    (hprod_int.const_mul ((Real.exp (A * K * L)) ^ p)) (hae_mayerhlp_le hK hA hL ξ)
  rw [integral_const_mul,
    integral_fintype_prod_volume_eq_prod (fun _ : Fin p ↦ fun z ↦ |mayerHl1 K Φ A ξ z|),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  have h1 := (hhl1_bd hK hA ξ).1
  calc ∫ η : Fin p → Space3, |mayerhlp K Φ A ξ η|
      ≤ (Real.exp (A * K * L)) ^ p * (∫ z : Space3, |mayerHl1 K Φ A ξ z|) ^ p := hle
    _ ≤ (Real.exp (A * K * L)) ^ p *
          (((m + 1 : ℕ) : ℝ) * Real.exp (2 * A * K * m_bd * ((m + 1 : ℕ) : ℝ)) *
            singleMayerIntegral K A Φ) ^ p :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) h1 p) (by positivity)
    _ = _ := by rw [← mul_pow]; ring

/-- Repaired `(7.26)` bound for nonnegative Morrey pair potentials (`l = m + 1`):
1. `∫ |mayerhlp K Φ A ξ η| dη ≤ l^p * tauZero K A Φ ^ p`;
2. Divided by `p!` (as in `(7.4)` and `(7.9)`),
   `(1 / p!) * ∫ |mayerhlp K Φ A ξ η| dη ≤ exp(l) * tauZero K A Φ ^ p`. -/
theorem mayerhlp_L1_bound_7_26_repaired {Φ Φ' : ℝ → ℝ} {s δ K A : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hΦ_nn : ∀ r > 0, 0 ≤ Φ r)
    (hK : 0 ≤ K) (hA : 0 ≤ A) {m p : ℕ} (ξ : Fin m → Space3) :
    (∫ η : Fin p → Space3, |mayerhlp K Φ A ξ η| ≤
      ((m + 1 : ℕ) : ℝ) ^ p * (tauZero K A Φ) ^ p) ∧
    (1 / (p.factorial : ℝ)) * ∫ η : Fin p → Space3, |mayerhlp K Φ A ξ η| ≤
      Real.exp ((m + 1 : ℕ) : ℝ) * (tauZero K A Φ) ^ p := by
  obtain ⟨_, _, hhl1_bd⟩ := integral_abs_mayerHl1_le hΦ
  have hprod_int : Integrable fun η : Fin p → Space3 ↦ ∏ r : Fin p, |mayerHl1 K Φ A ξ (η r)| :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦ (integrable_mayerHl1 hΦ hK hA ξ).abs
  have hae : ∀ᵐ η : Fin p → Space3 ∂volume,
      |mayerhlp K Φ A ξ η| ≤ ∏ r : Fin p, |mayerHl1 K Φ A ξ (η r)| := by
    filter_upwards [ae_injective_config3 p] with η hη
    rw [mayerhlp_def, mayerHlp_def, abs_mul, Finset.abs_prod]
    have hKp_pos : 0 < mayerKp K Φ A η := by rw [mayerKp_def]; exact Real.exp_pos _
    have hKp_le1 : mayerKp K Φ A η ≤ 1 := by
      rw [mayerKp_def]
      refine Real.exp_le_one_iff.mpr ?_
      have hs : 0 ≤ ∑ i : Fin p, ∑ k ∈ Finset.univ.erase i, Φ ‖η i - η k‖ :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k hk ↦
          hΦ_nn _ (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
            (Finset.mem_erase.mp hk).1 (hη h).symm))
      nlinarith [mul_nonneg hA hK]
    rw [abs_of_pos hKp_pos]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hKp_le1
  have hle := integral_mono_ae (integrable_mayerhlp hΦ hK hA ξ).abs hprod_int hae
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin p ↦ fun z ↦ |mayerHl1 K Φ A ξ z|),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  have h1 := (hhl1_bd hK hA ξ).2 hΦ_nn
  have hb_raw : ∫ η : Fin p → Space3, |mayerhlp K Φ A ξ η| ≤
      ((m + 1 : ℕ) : ℝ) ^ p * (tauZero K A Φ) ^ p :=
    hle.trans ((pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) h1 p).trans_eq
      (mul_pow _ _ _))
  refine ⟨hb_raw, ?_⟩
  have hτ_nn : 0 ≤ tauZero K A Φ := by
    rw [tauZero_def]; refine integral_nonneg fun z ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
    have hp : 0 ≤ posPartPhi Φ ‖z‖ := by rw [posPartPhi_def]; exact le_max_right _ _
    nlinarith [mul_nonneg hK hp]
  calc (1 / (p.factorial : ℝ)) * ∫ η : Fin p → Space3, |mayerhlp K Φ A ξ η|
      ≤ (1 / (p.factorial : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ p * (tauZero K A Φ) ^ p) :=
        mul_le_mul_of_nonneg_left hb_raw (by positivity)
    _ = (((m + 1 : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * (tauZero K A Φ) ^ p := by ring
    _ ≤ Real.exp ((m + 1 : ℕ) : ℝ) * (tauZero K A Φ) ^ p :=
        mul_le_mul_of_nonneg_right
          (Real.pow_div_factorial_le_exp ((m + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) p)
          (pow_nonneg hτ_nn p)

private lemma tendsto_pow_div_factorial_zero (X : ℝ) :
    Tendsto (fun p : ℕ ↦ X ^ p / (p.factorial : ℝ)) atTop (𝓝 0) := by
  let Y : ℝ := |X|
  have hY_nn : 0 ≤ Y := abs_nonneg X
  have hq0 : 0 ≤ Y / (Y + 1) := div_nonneg hY_nn (by positivity)
  have hq1 : Y / (Y + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one Y)
  have hlim : Tendsto (fun p : ℕ ↦ (Y / (Y + 1)) ^ p * Real.exp (Y + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (Real.exp (Y + 1))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    hlim)
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (a := (p.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos p)), abs_pow]
  change Y ^ p / (p.factorial : ℝ) ≤ (Y / (Y + 1)) ^ p * Real.exp (Y + 1)
  have h1 := Real.pow_div_factorial_le_exp (Y + 1) (by positivity) p
  have h2 : Y ^ p / (p.factorial : ℝ) =
      (Y / (Y + 1)) ^ p * ((Y + 1) ^ p / (p.factorial : ℝ)) := by
    rw [div_pow]; field_simp [(by positivity : (Y + 1) ^ p ≠ 0)]
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0 p)

/-- Counterexample showing that printed `(7.26)` (`∫ |h_{lp}| ≤ P^{l+p+1} r^p` without `l^p` or
`1 / p!`) fails as `l = p → ∞` on the canonical Morrey pair potential `Φ(r) = r^{-4}` (`K = A = 1`):
for every `P > 0` and `r_A > 0`, there exist `m : ℕ` (`l = p = m + 1`) and `ξ : Fin m → Space3`
such that `P ^ (2 * (m + 1) + 1) * r_A ^ (m + 1) < ∫ η, |mayerhlp 1 Φ 1 ξ η|`. -/
theorem errata_7_26_missing_lp_factor :
    let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
    let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
    HasMorreyPairPotential Φ Φ' (7 / 2) 4 ∧
      ∀ {P r_A : ℝ}, 0 < P → 0 < r_A →
        ∃ (m : ℕ) (ξ : Fin m → Space3),
          P ^ ((m + 1) + (m + 1) + 1) * r_A ^ (m + 1) <
            ∫ η : Fin (m + 1) → Space3, |mayerhlp 1 Φ 1 ξ η| := by
  let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
  let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
  have hΦ : HasMorreyPairPotential Φ Φ' (7 / 2) 4 := by
    simpa only [Φ, Φ', show (7 / 2 : ℝ) = (3 + 4) / 2 by norm_num,
      show (fun r : ℝ ↦ -4 * r ^ (-5 : ℝ)) = fun r ↦ -(4 : ℝ) * r ^ (-(4 : ℝ) - 1) by
        ext r; norm_num] using hasMorreyPairPotential_rpow_neg (σ := 4) (by norm_num)
  refine ⟨hΦ, fun {P r_A} hP hr_A ↦ ?_⟩
  let v₀ : ℝ := volume.real (Metric.ball (0 : Space3) 1)
  have hv₀ : 0 < v₀ := volume_real_ball_pos zero_lt_one (0 : Space3)
  let c₀ : ℝ := (1 - Real.exp (-2)) * v₀
  have hc₀ : 0 < c₀ := mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) hv₀
  let q : ℝ := P ^ 2 * r_A / c₀
  have hlim := tendsto_pow_div_factorial_zero q
  obtain ⟨L_idx, hL_idx⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (div_pos (Real.exp_pos (-1)) hP)))
  let m : ℕ := L_idx
  let l : ℕ := m + 1
  have hl_ge : L_idx ≤ l := Nat.le_succ L_idx
  have hq_lt : q ^ l / (l.factorial : ℝ) < Real.exp (-1) / P := hL_idx l hl_ge
  let e0 : Space3 := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  let R_sep : ℝ := (l : ℝ) + 4
  let ξ : Fin m → Space3 := fun i ↦ (((i.1 + 1 : ℕ) : ℝ) * R_sep) • e0
  have hext_eq : ∀ j : Fin l, extXi ξ j = ((j.1 : ℝ) * R_sep) • e0 := fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [extXi_zero]; simp
    · rw [extXi_succ]; dsimp only [ξ]; simp
  have hext_sep : ∀ {j₁ j₂ : Fin l}, j₁ ≠ j₂ → R_sep ≤ ‖extXi ξ j₁ - extXi ξ j₂‖ :=
    fun {j₁ j₂} hne ↦ by
      have hR_pos : 0 < R_sep := by dsimp only [R_sep]; positivity
      rw [hext_eq j₁, hext_eq j₂, ← sub_smul, norm_smul, he0, mul_one, Real.norm_eq_abs,
        ← sub_mul, abs_mul, abs_of_pos hR_pos]
      have hij : 1 ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
        have hne_val : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have : (j₁.1 : ℝ) + 1 ≤ j₂.1 := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : (j₂.1 : ℝ) + 1 ≤ j₁.1 := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith
  let U (σ : Equiv.Perm (Fin l)) : Set (Fin l → Space3) :=
    Set.pi Set.univ fun r ↦ Metric.ball (extXi ξ (σ r)) 1
  have hU_meas : ∀ σ, MeasurableSet (U σ) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_ball
  have hU_disj : Pairwise (Disjoint on U) := fun σ₁ σ₂ hne ↦
    Set.disjoint_left.mpr fun η h1 h2 ↦ by
      have hex : ∃ r : Fin l, σ₁ r ≠ σ₂ r := by
        by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
      obtain ⟨r, hr⟩ := hex
      have hb1 : ‖η r - extXi ξ (σ₁ r)‖ < 1 := by
        simpa [U, Metric.mem_ball, dist_eq_norm] using h1 r (Set.mem_univ r)
      have hb2 : ‖η r - extXi ξ (σ₂ r)‖ < 1 := by
        simpa [U, Metric.mem_ball, dist_eq_norm] using h2 r (Set.mem_univ r)
      have hsep := hext_sep hr
      have htri : ‖extXi ξ (σ₁ r) - extXi ξ (σ₂ r)‖ ≤
          ‖η r - extXi ξ (σ₁ r)‖ + ‖η r - extXi ξ (σ₂ r)‖ := by
        calc ‖extXi ξ (σ₁ r) - extXi ξ (σ₂ r)‖
            = ‖(extXi ξ (σ₁ r) - η r) + (η r - extXi ξ (σ₂ r))‖ := by abel_nf
          _ ≤ ‖extXi ξ (σ₁ r) - η r‖ + ‖η r - extXi ξ (σ₂ r)‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev]
      dsimp only [R_sep] at hsep
      linarith [Nat.cast_nonneg (α := ℝ) l]
  have hU_vol : ∀ σ, volume.real (U σ) = v₀ ^ l := fun σ ↦ by
    have hvol_eq : volume (U σ) = ∏ r : Fin l, volume (Metric.ball (extXi ξ (σ r)) 1) := by
      rw [volume_pi, Measure.pi_pi]
    have hball : ∀ c : Space3, volume (Metric.ball c 1) = volume (Metric.ball (0 : Space3) 1) :=
      fun c ↦ by simp [EuclideanSpace.volume_ball_fin_three]
    rw [Measure.real_def, hvol_eq]
    simp_rw [hball, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    rfl
  have hU_lb : ∀ σ : Equiv.Perm (Fin l),
      Real.exp (-1) * c₀ ^ l ≤ ∫ η in U σ, |mayerhlp 1 Φ 1 ξ η| := fun σ ↦ by
    have hae_ne : ∀ᵐ η : Fin l → Space3 ∂(volume.restrict (U σ)),
        ∀ r : Fin l, η r ≠ extXi ξ (σ r) :=
      (ae_restrict_of_ae (ae_disjoint_config3 l l (extXi ξ))).mono fun _ hη r ↦ hη (σ r) r
    have hae_pt : ∀ᵐ η : Fin l → Space3 ∂(volume.restrict (U σ)),
        Real.exp (-1) * (1 - Real.exp (-2)) ^ l ≤ |mayerhlp 1 Φ 1 ξ η| := by
      filter_upwards [ae_restrict_mem (hU_meas σ), hae_ne] with η hη_mem hη_ne
      have hKp_ge : Real.exp (-1) ≤ mayerKp 1 Φ 1 η := by
        rw [mayerKp_def]; refine Real.exp_le_exp.mpr ?_
        have hpair : ∀ i : Fin l, ∀ k ∈ Finset.univ.erase i,
            Φ ‖η i - η k‖ ≤ ((l : ℝ) ^ 2)⁻¹ := fun i k hk ↦ by
          have hik : σ i ≠ σ k := σ.injective.ne (Finset.mem_erase.mp hk).1.symm
          have hsep := hext_sep hik
          have hb_i : ‖η i - extXi ξ (σ i)‖ < 1 := by
            simpa [U, Metric.mem_ball, dist_eq_norm] using hη_mem i (Set.mem_univ i)
          have hb_k : ‖η k - extXi ξ (σ k)‖ < 1 := by
            simpa [U, Metric.mem_ball, dist_eq_norm] using hη_mem k (Set.mem_univ k)
          have htri : ‖extXi ξ (σ i) - extXi ξ (σ k)‖ ≤
              ‖η i - extXi ξ (σ i)‖ + ‖η i - η k‖ + ‖η k - extXi ξ (σ k)‖ := by
            calc ‖extXi ξ (σ i) - extXi ξ (σ k)‖
                = ‖(extXi ξ (σ i) - η i) + (η i - η k) + (η k - extXi ξ (σ k))‖ := by abel_nf
              _ ≤ ‖(extXi ξ (σ i) - η i) + (η i - η k)‖ + ‖η k - extXi ξ (σ k)‖ := norm_add_le _ _
              _ ≤ ‖extXi ξ (σ i) - η i‖ + ‖η i - η k‖ + ‖η k - extXi ξ (σ k)‖ := by
                  gcongr; exact norm_add_le _ _
              _ = _ := by rw [norm_sub_rev (extXi ξ (σ i)) (η i)]
          have hl_pos : (1 : ℝ) ≤ l := by dsimp only [l]; exact_mod_cast Nat.succ_pos m
          have hdist_ge : (l : ℝ) ≤ ‖η i - η k‖ := by dsimp only [R_sep] at hsep; linarith
          dsimp only [Φ]
          calc ‖η i - η k‖ ^ (-4 : ℝ) ≤ (l : ℝ) ^ (-4 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (by linarith) hdist_ge (by norm_num)
            _ ≤ (l : ℝ) ^ (-2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hl_pos (by norm_num)
            _ = ((l : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg (by positivity), Real.rpow_two]
        have hsum_le : ∑ i : Fin l, ∑ k ∈ Finset.univ.erase i, Φ ‖η i - η k‖ ≤ 1 := by
          calc ∑ i : Fin l, ∑ k ∈ Finset.univ.erase i, Φ ‖η i - η k‖
              ≤ ∑ i : Fin l, ∑ _k ∈ Finset.univ.erase i, ((l : ℝ) ^ 2)⁻¹ :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k hk ↦ hpair i k hk
            _ ≤ ∑ _i : Fin l, (l : ℝ) * ((l : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
                rw [Finset.sum_const, nsmul_eq_mul]
                gcongr
                exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin l)
            _ = 1 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
                field_simp [hl0]
        linarith
      have hhl1_ge : ∀ r : Fin l, 1 - Real.exp (-2) ≤ mayerHl1 1 Φ 1 ξ (η r) := fun r ↦ by
        rw [mayerHl1_def, omegaPotential_def]
        refine sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1
        have hb_r : ‖η r - extXi ξ (σ r)‖ < 1 := by
          simpa [U, Metric.mem_ball, dist_eq_norm] using hη_mem r (Set.mem_univ r)
        have hr_pos : 0 < ‖η r - extXi ξ (σ r)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hη_ne r))
        have hΦ_ge1 : 1 ≤ Φ ‖η r - extXi ξ (σ r)‖ := by
          dsimp only [Φ]
          exact (by norm_num : (1 : ℝ) ≤ (1 : ℝ) ^ (-4 : ℝ)).trans
            (Real.rpow_le_rpow_of_nonpos hr_pos hb_r.le (by norm_num))
        have hsum_ge1 : 1 ≤ ∑ j : Fin l, Φ ‖η r - extXi ξ j‖ :=
          hΦ_ge1.trans (Finset.single_le_sum (f := fun j : Fin l ↦ Φ ‖η r - extXi ξ j‖)
            (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.mem_univ (σ r)))
        linarith
      have hprod_ge : (1 - Real.exp (-2)) ^ l ≤ mayerHlp 1 Φ 1 ξ η := by
        rw [mayerHlp_def]
        calc (1 - Real.exp (-2)) ^ l
            = ∏ _r : Fin l, (1 - Real.exp (-2)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ r : Fin l, mayerHl1 1 Φ 1 ξ (η r) := by
              have h0 : 0 ≤ 1 - Real.exp (-2) :=
                sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
              gcongr with r
              exact hhl1_ge r
      have hnn : 0 ≤ mayerhlp 1 Φ 1 ξ η := by
        rw [mayerhlp_def]
        exact mul_nonneg ((pow_nonneg
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))) l).trans hprod_ge)
          ((Real.exp_pos _).le.trans hKp_ge)
      rw [abs_of_nonneg hnn, mayerhlp_def, mul_comm (Real.exp (-1))]
      exact mul_le_mul hprod_ge hKp_ge (Real.exp_pos (-1)).le
        ((pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))) l).trans hprod_ge)
    have hU_fin : Fact (volume (U σ) < ⊤) := by
      refine ⟨?_⟩
      rw [volume_pi, Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ measure_ball_lt_top
    have hint_le := integral_mono_ae
      (integrable_const _) (integrable_mayerhlp hΦ zero_le_one zero_le_one ξ).abs.integrableOn
      hae_pt
    rw [setIntegral_const, smul_eq_mul, hU_vol σ] at hint_le
    refine le_trans ?_ hint_le
    dsimp only [c₀]; rw [mul_pow]; ring_nf; exact le_rfl
  have hsum_U : ∑ σ : Equiv.Perm (Fin l), ∫ η in U σ, |mayerhlp 1 Φ 1 ξ η| ≤
      ∫ η : Fin l → Space3, |mayerhlp 1 Φ 1 ξ η| := by
    have hint_tot := (integrable_mayerhlp hΦ zero_le_one zero_le_one ξ (p := l)).abs
    rw [← integral_biUnion_finset Finset.univ (fun σ _ ↦ hU_meas σ)
      (fun σ₁ _ σ₂ _ hne ↦ hU_disj hne) (fun σ _ ↦ hint_tot.integrableOn)]
    exact setIntegral_le_integral hint_tot (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have htot_lb : (l.factorial : ℝ) * Real.exp (-1) * c₀ ^ l ≤
      ∫ η : Fin l → Space3, |mayerhlp 1 Φ 1 ξ η| := by
    calc (l.factorial : ℝ) * Real.exp (-1) * c₀ ^ l
        = ∑ _σ : Equiv.Perm (Fin l), (Real.exp (-1) * c₀ ^ l) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ σ : Equiv.Perm (Fin l), ∫ η in U σ, |mayerhlp 1 Φ 1 ξ η| :=
          Finset.sum_le_sum fun σ _ ↦ hU_lb σ
      _ ≤ ∫ η : Fin l → Space3, |mayerhlp 1 Φ 1 ξ η| := hsum_U
  refine ⟨m, ξ, lt_of_lt_of_le ?_ htot_lb⟩
  have h1 : P * (q ^ l / (l.factorial : ℝ)) < Real.exp (-1) := (lt_div_iff₀' hP).mp hq_lt
  have h2 : P * q ^ l < (l.factorial : ℝ) * Real.exp (-1) := by
    have hlf : (0 : ℝ) < l.factorial := Nat.cast_pos.mpr (Nat.factorial_pos l)
    calc P * q ^ l = (P * (q ^ l / (l.factorial : ℝ))) * (l.factorial : ℝ) := by
          field_simp [hlf.ne']
      _ < Real.exp (-1) * (l.factorial : ℝ) := mul_lt_mul_of_pos_right h1 hlf
      _ = (l.factorial : ℝ) * Real.exp (-1) := mul_comm _ _
  have h3 := mul_lt_mul_of_pos_right h2 (pow_pos hc₀ l)
  have hrew : P * q ^ l * c₀ ^ l = P ^ (l + l + 1) * r_A ^ l := by
    dsimp only [q]
    rw [div_pow, mul_assoc P, div_mul_cancel₀ _ (pow_ne_zero l hc₀.ne'), mul_pow, ← pow_mul]
    ring
  rwa [hrew] at h3

/-! ### 2. Passage `p → ∞` in Lemma 7.1 (`(7.4)`) and Integral Series `(7.9)` -/

/-- For every Morrey pair potential, if `‖fderiv ℝ (g p) ζ‖ ≤ C_g * B_g ^ p`, the `p`-th remainder
term in `lemma7_1_repaired` (`(7.4)`) converges to `0` as `p → ∞` for every density `ρ ∈ ℝ`. -/
theorem lemma7_1_remainder_tendsto_zero {Φ Φ' : ℝ → ℝ} {s δ K D A ρ C_g B_g : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hK : 0 ≤ K) (hD : 0 < D) (hA : 0 ≤ A)
    (hCg : 0 ≤ C_g) (hBg : 0 ≤ B_g) {m : ℕ} (ξ v : Fin m → Space3)
    (g : (q : ℕ) → (Fin (m + q) → Space3) → ℝ)
    (hfd_le : ∀ (p : ℕ) (η : Fin p → Space3),
      |fderiv ℝ (fun ξ' ↦ g p (Fin.append ξ' η)) ξ v| ≤ C_g * B_g ^ p) :
    Tendsto
      (fun p : ℕ ↦ (ρ ^ p / ((p.factorial : ℝ) * D ^ p)) *
        ∫ η : Fin p → Space3, mayerhlp K Φ A ξ η *
          fderiv ℝ (fun ξ' ↦ g p (Fin.append ξ' η)) ξ v)
      atTop (𝓝 0) := by
  obtain ⟨m_bd, L, _, _, hhlp_bd⟩ := mayerhlp_L1_bound_general hΦ
  let R_m : ℝ := ((m + 1 : ℕ) : ℝ) * Real.exp (2 * A * K * m_bd * ((m + 1 : ℕ) : ℝ)) *
    singleMayerIntegral K A Φ * Real.exp (A * K * L)
  have hRm_nn : 0 ≤ R_m := by
    dsimp only [R_m]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (singleMayerIntegral_nonneg K A Φ)) (Real.exp_pos _).le
  let X : ℝ := (|ρ| / D) * R_m * B_g
  have hlim : Tendsto (fun p : ℕ ↦ C_g * (X ^ p / (p.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_div_factorial_zero X).const_mul C_g
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hlim)
  rw [Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (a := (p.factorial : ℝ) * D ^ p)
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) (pow_pos hD p)), abs_pow]
  have hint_bd : |∫ η : Fin p → Space3, mayerhlp K Φ A ξ η *
        fderiv ℝ (fun ξ' ↦ g p (Fin.append ξ' η)) ξ v| ≤
      (C_g * B_g ^ p) * R_m ^ p := by
    calc |∫ η : Fin p → Space3, mayerhlp K Φ A ξ η *
            fderiv ℝ (fun ξ' ↦ g p (Fin.append ξ' η)) ξ v|
        ≤ ∫ η : Fin p → Space3, |mayerhlp K Φ A ξ η *
            fderiv ℝ (fun ξ' ↦ g p (Fin.append ξ' η)) ξ v| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ η : Fin p → Space3, (C_g * B_g ^ p) * |mayerhlp K Φ A ξ η| := by
          by_cases hint : Integrable (fun η : Fin p → Space3 ↦
              |mayerhlp K Φ A ξ η * fderiv ℝ (fun ξ' ↦ g p (Fin.append ξ' η)) ξ v|)
          · exact integral_mono hint
              ((integrable_mayerhlp hΦ hK hA ξ).abs.const_mul (C_g * B_g ^ p)) fun η ↦ by
                rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hfd_le p η) (abs_nonneg _)
          · rw [integral_undef hint]
            exact integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg hCg (pow_nonneg hBg p))
              (abs_nonneg _)
      _ = (C_g * B_g ^ p) * ∫ η : Fin p → Space3, |mayerhlp K Φ A ξ η| := integral_const_mul _ _
      _ ≤ (C_g * B_g ^ p) * R_m ^ p :=
          mul_le_mul_of_nonneg_left (hhlp_bd hK hA ξ) (mul_nonneg hCg (pow_nonneg hBg p))
  calc (|ρ| ^ p / ((p.factorial : ℝ) * D ^ p)) *
        |∫ η : Fin p → Space3, mayerhlp K Φ A ξ η *
          fderiv ℝ (fun ξ' ↦ g p (Fin.append ξ' η)) ξ v|
      ≤ (|ρ| ^ p / ((p.factorial : ℝ) * D ^ p)) * ((C_g * B_g ^ p) * R_m ^ p) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = C_g * (X ^ p / (p.factorial : ℝ)) := by
        have hXp : X ^ p = (|ρ| ^ p / D ^ p) * R_m ^ p * B_g ^ p := by
          dsimp only [X]
          rw [mul_pow, mul_pow, div_pow]
        rw [hXp]
        field_simp [hD.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]

/-- Recovery of the integral correlation identity `g₀(ξ) = 1 - S(ξ)` (`(7.9)`) from its
differential form `∇_ξ g₀ = -∇_ξ S` (obtained by passing `p → ∞` in `(7.4)`) together with the
asymptotic boundary conditions `g₀ → 1` (`(6.2)`) and `S → 0` at infinite particle separation. -/
theorem correlation_integral_series_7_9 {m : ℕ} (hm : 1 ≤ m)
    {g₀ S : (Fin m → Space3) → ℝ}
    (hg₀_diff : Differentiable ℝ g₀) (hS_diff : Differentiable ℝ S)
    (hg₀_bdry : SatisfiesCorrelationBoundary g₀)
    (hS_bdry : Tendsto S
      (Filter.comap
        (fun ξ : Fin m → Space3 ↦
          ⨅ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2},
            ‖extXi ξ p.1.1 - extXi ξ p.1.2‖)
        atTop)
      (𝓝 0))
    (hgrad : ∀ (ξ : Fin m → Space3) (i : Fin m) (α : Fin 3),
      fderiv ℝ g₀ ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
        -fderiv ℝ S ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) :
    ∀ ξ : Fin m → Space3, g₀ ξ = 1 - S ξ := by
  have hfd_zero : ∀ ξ : Fin m → Space3, fderiv ℝ (fun ξ' ↦ g₀ ξ' + S ξ') ξ = 0 := fun ξ ↦ by
    have hadd : fderiv ℝ (fun ξ' ↦ g₀ ξ' + S ξ') ξ = fderiv ℝ g₀ ξ + fderiv ℝ S ξ :=
      ((hg₀_diff ξ).hasFDerivAt.add (hS_diff ξ).hasFDerivAt).fderiv
    rw [hadd]
    ext w
    have hw : w = ∑ i : Fin m, ∑ α : Fin 3,
        (w i α) • Pi.single i (EuclideanSpace.single α (1 : ℝ)) := by
      ext j β
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Fin.sum_univ_three]
        fin_cases β <;> simp
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hw, map_sum, zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_sum]
      exact Finset.sum_eq_zero fun α _ ↦ by
        rw [map_smul, add_apply, hgrad ξ i α, neg_add_cancel, smul_zero]
  have hconst := is_const_of_fderiv_eq_zero (hg₀_diff.add hS_diff) hfd_zero
  let e0 : Space3 := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  let ξ_base : Fin m → Space3 := fun i ↦ ((i.1 + 1 : ℕ) : ℝ) • e0
  have hext_base : ∀ (t : ℝ) (j : Fin (m + 1)),
      extXi (t • ξ_base) j = (t * (j.1 : ℝ)) • e0 := fun t j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [extXi_zero]; simp
    · rw [extXi_succ]; dsimp only [ξ_base]; simp [smul_smul]
  let sepFn : (Fin m → Space3) → ℝ := fun ξ ↦
    ⨅ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ‖extXi ξ p.1.1 - extXi ξ p.1.2‖
  have : Nonempty {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2} :=
    ⟨⟨(0, ⟨1, by omega⟩), fun h ↦ by simpa using congrArg Fin.val h⟩⟩
  have hsep_ge : ∀ t : ℝ, 0 ≤ t → t ≤ sepFn (t • ξ_base) := fun t ht ↦ by
    dsimp only [sepFn]
    refine le_ciInf fun p ↦ ?_
    rw [hext_base t p.1.1, hext_base t p.1.2, ← sub_smul, norm_smul, he0, mul_one,
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ht]
    have hij : 1 ≤ |(p.1.1.1 : ℝ) - (p.1.2.1 : ℝ)| := by
      have hne_val : p.1.1.1 ≠ p.1.2.1 := fun h ↦ p.2 (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have : (p.1.1.1 : ℝ) + 1 ≤ p.1.2.1 := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : (p.1.2.1 : ℝ) + 1 ≤ p.1.1.1 := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    exact le_mul_of_one_le_right ht hij
  have hsep_tend : Tendsto (fun t : ℝ ↦ sepFn (t • ξ_base)) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hsep_ge t ht)
      tendsto_id
  have hray_comap : Tendsto (fun t : ℝ ↦ t • ξ_base) atTop (Filter.comap sepFn atTop) :=
    Filter.tendsto_comap_iff.mpr hsep_tend
  rw [satisfiesCorrelationBoundary_of_pos hm] at hg₀_bdry
  have hsum_lim : Tendsto (fun t : ℝ ↦ g₀ (t • ξ_base) + S (t • ξ_base)) atTop (𝓝 (1 + 0)) :=
    (hg₀_bdry.comp hray_comap).add (hS_bdry.comp hray_comap)
  have hconst_lim : Tendsto (fun t : ℝ ↦ g₀ (t • ξ_base) + S (t • ξ_base)) atTop
      (𝓝 (g₀ 0 + S 0)) := by
    refine tendsto_const_nhds.congr fun t ↦ ?_
    exact hconst 0 (t • ξ_base)
  have hval0 : g₀ 0 + S 0 = 1 + 0 := tendsto_nhds_unique hconst_lim hsum_lim
  intro ξ
  have hξ := hconst ξ 0
  dsimp only [Pi.add_apply] at hξ
  linarith

/-! ### 3. Stirling Cluster Estimate `(7.24)` and Constant Discrepancy -/

/-- Stirling bound for the `(7.24)` Mayer tree factor (`p ≥ 1`):
`(l + p)^{p - 1} e^{-p} / p! ≤ e^l (2 π)^{-1/2} p^{-3/2}`. -/
theorem mayer_cluster_stirling_bound (l : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ((l + p : ℕ) : ℝ) ^ (p - 1) * Real.exp (-(p : ℝ)) / (p.factorial : ℝ) ≤
      Real.exp (l : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlp_pos : (0 : ℝ) < ((l + p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < l + p)
  have hstir := Stirling.le_factorial_stirling p
  have h1 : (1 + (l : ℝ) / (p : ℝ)) ^ p ≤ Real.exp (l : ℝ) := by
    calc (1 + (l : ℝ) / (p : ℝ)) ^ p
        ≤ (Real.exp ((l : ℝ) / (p : ℝ))) ^ p :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp ((l : ℝ) / (p : ℝ))]) p
      _ = Real.exp (l : ℝ) := by
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hp_pos.ne']
  have hlp_pow : ((l + p : ℕ) : ℝ) ^ (p - 1) ≤ Real.exp (l : ℝ) * (p : ℝ) ^ (p - 1) := by
    have heq : ((l + p : ℕ) : ℝ) ^ p = (1 + (l : ℝ) / (p : ℝ)) ^ p * (p : ℝ) ^ p := by
      rw [← mul_pow]; congr 1; push_cast; field_simp [hp_pos.ne']; ring
    have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
    have hmul : ((l + p : ℕ) : ℝ) ^ (p - 1) * ((l + p : ℕ) : ℝ) ≤
        (Real.exp (l : ℝ) * (p : ℝ) ^ (p - 1)) * ((l + p : ℕ) : ℝ) := by
      have hlhs : ((l + p : ℕ) : ℝ) ^ (p - 1) * ((l + p : ℕ) : ℝ) = ((l + p : ℕ) : ℝ) ^ p := by
        rw [← pow_succ, hp_sub]
      have hrhs1 : (Real.exp (l : ℝ) * (p : ℝ) ^ (p - 1)) * (p : ℝ) =
          Real.exp (l : ℝ) * (p : ℝ) ^ p := by
        rw [mul_assoc, ← pow_succ, hp_sub]
      have hle_p : (p : ℝ) ≤ ((l + p : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) l]
      calc ((l + p : ℕ) : ℝ) ^ (p - 1) * ((l + p : ℕ) : ℝ)
          = (1 + (l : ℝ) / (p : ℝ)) ^ p * (p : ℝ) ^ p := hlhs.trans heq
        _ ≤ Real.exp (l : ℝ) * (p : ℝ) ^ p :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hp_pos.le p)
        _ = (Real.exp (l : ℝ) * (p : ℝ) ^ (p - 1)) * (p : ℝ) := hrhs1.symm
        _ ≤ (Real.exp (l : ℝ) * (p : ℝ) ^ (p - 1)) * ((l + p : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hle_p (by positivity)
    exact le_of_mul_le_mul_right hmul hlp_pos
  have hfac_pos : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * p) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) hp_pos)
  have hp_rpow : ((p : ℝ) ^ (p - 1) * Real.exp (-(p : ℝ))) /
        (Real.sqrt (2 * Real.pi * p) * ((p : ℝ) / Real.exp 1) ^ p) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hexp_p : Real.exp (-(p : ℝ)) = (Real.exp 1 ^ p)⁻¹ := by
      rw [← Real.exp_nat_mul, mul_one, Real.exp_neg]
    have hp_split : (p : ℝ) ^ p = (p : ℝ) ^ (p - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    have hsq_split : Real.sqrt (2 * Real.pi * p) = Real.sqrt (2 * Real.pi) * Real.sqrt p :=
      Real.sqrt_mul (by positivity) (p : ℝ)
    have hrpow_32' : ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ))⁻¹ = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have h12 : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) = (p : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hp_pos.ne']; norm_num
      rw [h12, ← Real.rpow_neg hp_pos.le]
    rw [div_pow, hexp_p, hp_split, hsq_split, Real.sqrt_eq_rpow (p : ℝ), ← hrpow_32']
    have hp_ne : (p : ℝ) ^ (p - 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
    have he_ne : Real.exp 1 ^ p ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
    have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : (p : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
    field_simp [hp_ne, he_ne, hs1, hs2, hp_pos.ne']
  calc ((l + p : ℕ) : ℝ) ^ (p - 1) * Real.exp (-(p : ℝ)) / (p.factorial : ℝ)
      ≤ (Real.exp (l : ℝ) * (p : ℝ) ^ (p - 1)) * Real.exp (-(p : ℝ)) / (p.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlp_pow (Real.exp_pos _).le) hfac_pos.le
    _ ≤ (Real.exp (l : ℝ) * (p : ℝ) ^ (p - 1)) * Real.exp (-(p : ℝ)) /
          (Real.sqrt (2 * Real.pi * p) * ((p : ℝ) / Real.exp 1) ^ p) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos hsqrt_pos (pow_pos (div_pos hp_pos (Real.exp_pos 1)) p)) hstir
    _ = Real.exp (l : ℝ) * (((p : ℝ) ^ (p - 1) * Real.exp (-(p : ℝ))) /
          (Real.sqrt (2 * Real.pi * p) * ((p : ℝ) / Real.exp 1) ^ p)) := by ring
    _ = Real.exp (l : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [hp_rpow, mul_assoc]

private lemma zetaThreeHalves_summable_and_le_three :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  have hterm : ∀ m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) := fun m ↦ by
    let k : ℝ := ((m + 2 : ℕ) : ℝ)
    let km1 : ℝ := ((m + 1 : ℕ) : ℝ)
    have hkm1_eq : k - 1 = km1 := by dsimp only [k, km1]; push_cast; ring
    have hkm1_pos : 0 < km1 := by dsimp only [km1]; positivity
    have hk_pos : 0 < k := by dsimp only [k]; positivity
    have hrpow : k ^ (-(3 / 2 : ℝ)) = 1 / (k * Real.sqrt k) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num),
        show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, one_div, ← Real.rpow_neg hk_pos.le]
    rw [hrpow]
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hskm1_pos : 0 < Real.sqrt km1 := Real.sqrt_pos.mpr hkm1_pos
    have hle_sqrt : Real.sqrt km1 ≤ Real.sqrt k :=
      Real.sqrt_le_sqrt (by dsimp only [k, km1]; push_cast; linarith)
    have hdiff : (Real.sqrt k - Real.sqrt km1) * (Real.sqrt k + Real.sqrt km1) = 1 := by
      calc (Real.sqrt k - Real.sqrt km1) * (Real.sqrt k + Real.sqrt km1)
          = Real.sqrt k ^ 2 - Real.sqrt km1 ^ 2 := by ring
        _ = k - km1 := by rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hkm1_pos.le]
        _ = 1 := by dsimp only [k, km1]; push_cast; ring
    have hprod_le : Real.sqrt km1 * (Real.sqrt k + Real.sqrt km1) ≤ 2 * k := by
      calc Real.sqrt km1 * (Real.sqrt k + Real.sqrt km1)
          ≤ Real.sqrt k * (Real.sqrt k + Real.sqrt k) :=
            mul_le_mul hle_sqrt (by linarith) (by positivity) hsk_pos.le
        _ = 2 * Real.sqrt k ^ 2 := by ring
        _ = 2 * k := by rw [Real.sq_sqrt hk_pos.le]
    have hmul_sum : Real.sqrt km1 ≤ 2 * k * (Real.sqrt k - Real.sqrt km1) := by
      have hpos_sum : 0 < Real.sqrt k + Real.sqrt km1 := by positivity
      refine le_of_mul_le_mul_right ?_ hpos_sum
      calc Real.sqrt km1 * (Real.sqrt k + Real.sqrt km1)
          ≤ 2 * k := hprod_le
        _ = 2 * k * ((Real.sqrt k - Real.sqrt km1) * (Real.sqrt k + Real.sqrt km1)) := by
            rw [hdiff, mul_one]
        _ = 2 * k * (Real.sqrt k - Real.sqrt km1) * (Real.sqrt k + Real.sqrt km1) := by ring
    change 1 / (k * Real.sqrt k) ≤ 2 * (1 / Real.sqrt km1 - 1 / Real.sqrt k)
    rw [div_sub_div 1 1 hskm1_pos.ne' hsk_pos.ne', one_mul, mul_one, mul_div_assoc',
      div_le_div_iff₀ (mul_pos hk_pos hsk_pos) (mul_pos hskm1_pos hsk_pos)]
    nlinarith [hsk_pos]
  have hsum_range : ∀ M : ℕ,
      (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    intro M
    rcases M with _ | M
    · simp
    · rw [Finset.sum_range_succ']
      have h0 : (((0 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) = 1 := by norm_num
      have htel : ∑ m ∈ Finset.range M,
          2 * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) =
          2 * (1 - 1 / Real.sqrt ((M + 1 : ℕ) : ℝ)) := by
        have hsub : ∀ m : ℕ,
            2 * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) =
              -(2 / Real.sqrt ((m + 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := fun m ↦ by
          ring
        simp_rw [hsub, Finset.sum_neg_distrib,
          Finset.sum_range_sub (fun m : ℕ ↦ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ))]
        simp [Real.sqrt_one]; ring
      have hle_M : (∑ m ∈ Finset.range M, ((m + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
        calc (∑ m ∈ Finset.range M, ((m + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))
            ≤ ∑ m ∈ Finset.range M,
                2 * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun m _ ↦ hterm m
          _ = 2 * (1 - 1 / Real.sqrt ((M + 1 : ℕ) : ℝ)) := htel
          _ ≤ 2 := by
              have : 0 ≤ 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by positivity
              linarith
      linarith
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hsum_range
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hsum_range⟩

/-- Printed `(7.24)` universal constant `C₁ = e^{-1} + (2π)^{-1/2} ∑_{p=1}^∞ p^{-3/2}`. -/
def mayerClusterConstC1 : ℝ :=
  Real.exp (-1) + (Real.sqrt (2 * Real.pi))⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))

theorem mayerClusterConstC1_def :
    mayerClusterConstC1 =
      Real.exp (-1) +
        (Real.sqrt (2 * Real.pi))⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  unfold mayerClusterConstC1; rfl

/-- Absolute convergence and repaired `(7.24)` upper bound for both the Mayer tree series and the
cluster expansion `(7.23)` under the `(7.15)` coefficient bounds when `|P_A * r_A * y| ≤ e^{-1}`,
exhibiting the factor `e^l` omitted in printed `(7.24)`. -/
theorem mayer_series_7_24_repaired {m : ℕ} {P_A r_A E_val y : ℝ}
    (hP1 : 1 ≤ P_A) (hr1 : 1 ≤ r_A) (hy : |P_A * r_A * y| ≤ Real.exp (-1))
    {f : (q : ℕ) → (Fin m → Space3) → ℝ} (ξ : Fin m → Space3) (hf0 : f 0 ξ = 1)
    (hf_bd : ∀ q : ℕ, 1 ≤ q →
      |f q ξ| ≤ P_A ^ ((m + 1) + q) * r_A ^ (q - 1) *
        ((m + 1 : ℕ) : ℝ) * ((m + 1 + q : ℕ) : ℝ) ^ (q - 1)) :
    let l : ℕ := m + 1
    (∀ {x : ℝ}, 0 ≤ x → x ≤ Real.exp (-1) →
      Summable (fun p : ℕ ↦ ((l + p : ℕ) : ℝ) ^ ((p : ℤ) - 1) * x ^ p / (p.factorial : ℝ)) ∧
      (∑' p : ℕ, ((l + p : ℕ) : ℝ) ^ ((p : ℤ) - 1) * x ^ p / (p.factorial : ℝ)) ≤
        mayerClusterConstC1 * Real.exp (l : ℝ)) ∧
    Summable (fun q : ℕ ↦ |E_val ^ l * f q ξ * (-y) ^ q / (q.factorial : ℝ)|) ∧
    |∑' q : ℕ, E_val ^ l * f q ξ * (-y) ^ q / (q.factorial : ℝ)| ≤
      mayerClusterConstC1 * (l : ℝ) * (Real.exp 1 * P_A * |E_val|) ^ l := by
  intro l
  obtain ⟨hζ_sum, _⟩ := zetaThreeHalves_summable_and_le_three
  have hl_pos : 1 ≤ l := Nat.succ_pos m
  have hl_rpos : (1 : ℝ) ≤ l := by exact_mod_cast hl_pos
  have htree : ∀ {x : ℝ}, 0 ≤ x → x ≤ Real.exp (-1) →
      Summable (fun p : ℕ ↦ ((l + p : ℕ) : ℝ) ^ ((p : ℤ) - 1) * x ^ p / (p.factorial : ℝ)) ∧
      (∑' p : ℕ, ((l + p : ℕ) : ℝ) ^ ((p : ℤ) - 1) * x ^ p / (p.factorial : ℝ)) ≤
        mayerClusterConstC1 * Real.exp (l : ℝ) := fun {x} hx0 hx_le ↦ by
    let g_p : ℕ → ℝ := fun p ↦ ((l + p : ℕ) : ℝ) ^ ((p : ℤ) - 1) * x ^ p / (p.factorial : ℝ)
    have hg_nn (p : ℕ) : 0 ≤ g_p p := div_nonneg
      (mul_nonneg (zpow_nonneg (by positivity) _) (pow_nonneg hx0 p)) (by positivity)
    have hg0 : g_p 0 ≤ Real.exp (l : ℝ) * Real.exp (-1) := by
      dsimp only [g_p]
      simp only [add_zero, CharP.cast_eq_zero, zero_sub, zpow_neg, zpow_one, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      have h1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl_rpos
      have h2 : (1 : ℝ) ≤ Real.exp ((l : ℝ) - 1) := Real.one_le_exp (by linarith)
      have h3 : Real.exp ((l : ℝ) - 1) = Real.exp (l : ℝ) * Real.exp (-1) := by
        rw [sub_eq_add_neg, Real.exp_add]
      linarith
    have hg_succ (n : ℕ) : g_p (n + 1) ≤ Real.exp (l : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [g_p]
      have hzp : ((l + (n + 1) : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℤ) - 1) =
          ((l + (n + 1) : ℕ) : ℝ) ^ n := by
        rw [show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega, zpow_natCast]
      have hxp : x ^ (n + 1) ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) :=
        (pow_le_pow_left₀ hx0 hx_le (n + 1)).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
      rw [hzp]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxp (by positivity))
        (by positivity)).trans (mayer_cluster_stirling_bound l (Nat.succ_pos n))
    have hsucc_sum : Summable (fun n : ℕ ↦ g_p (n + 1)) :=
      (hζ_sum.mul_left (Real.exp (l : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹)).of_nonneg_of_le
        (fun n ↦ hg_nn (n + 1)) hg_succ
    have hsum_gp : Summable g_p := (summable_nat_add_iff 1).mp hsucc_sum
    refine ⟨hsum_gp, ?_⟩
    rw [hsum_gp.tsum_eq_zero_add]
    have htail : (∑' n : ℕ, g_p (n + 1)) ≤
        Real.exp (l : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      (hsucc_sum.tsum_le_tsum hg_succ
        (hζ_sum.mul_left (Real.exp (l : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹))).trans_eq tsum_mul_left
    have hC1_eq : Real.exp (l : ℝ) * Real.exp (-1) +
        Real.exp (l : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
        mayerClusterConstC1 * Real.exp (l : ℝ) := by
      rw [mayerClusterConstC1_def]; ring
    linarith
  refine ⟨htree, ?_⟩
  let x : ℝ := |P_A * r_A * y|
  obtain ⟨htree_sum, htree_le⟩ := htree (abs_nonneg _) hy
  let term_q : ℕ → ℝ := fun q ↦ E_val ^ l * f q ξ * (-y) ^ q / (q.factorial : ℝ)
  let b_q : ℕ → ℝ := fun q ↦
    ((l : ℝ) * (P_A * |E_val|) ^ l) *
      (((l + q : ℕ) : ℝ) ^ ((q : ℤ) - 1) * x ^ q / (q.factorial : ℝ))
  have ha_le_b (q : ℕ) : |term_q q| ≤ b_q q := by
    dsimp only [term_q, b_q]
    rcases q with _ | n
    · simp only [hf0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, abs_pow,
        add_zero, CharP.cast_eq_zero, zero_sub, zpow_neg, zpow_one]
      have hcancel : (l : ℝ) * (P_A * |E_val|) ^ l * (l : ℝ)⁻¹ = (P_A * |E_val|) ^ l := by
        field_simp [(by positivity : (l : ℝ) ≠ 0)]
      rw [hcancel, mul_pow]
      exact le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) l) (one_le_pow₀ hP1)
    · have hfb := hf_bd (n + 1) (Nat.succ_pos n)
      have hP_pos : 0 < P_A := zero_lt_one.trans_le hP1
      have hr_pos : 0 < r_A := zero_lt_one.trans_le hr1
      rw [abs_div,
        abs_of_pos (a := ((n + 1).factorial : ℝ))
          (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))),
        abs_mul, abs_mul, abs_pow, abs_pow, abs_neg]
      have hzp : ((l + (n + 1) : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℤ) - 1) =
          ((m + 1 + (n + 1) : ℕ) : ℝ) ^ n := by
        dsimp only [l]
        rw [show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega, zpow_natCast]
      rw [hzp]
      have hr_pow : r_A ^ n ≤ r_A ^ (n + 1) := pow_le_pow_right₀ hr1 (Nat.le_succ n)
      have hnum : |E_val| ^ l * |f (n + 1) ξ| * |y| ^ (n + 1) ≤
          (l : ℝ) * (P_A * |E_val|) ^ l *
            (((m + 1 + (n + 1) : ℕ) : ℝ) ^ n * x ^ (n + 1)) := by
        calc |E_val| ^ l * |f (n + 1) ξ| * |y| ^ (n + 1)
            ≤ |E_val| ^ l * (P_A ^ (l + (n + 1)) * r_A ^ n *
                (l : ℝ) * ((m + 1 + (n + 1) : ℕ) : ℝ) ^ n) * |y| ^ (n + 1) := by
              gcongr; exact hfb
          _ ≤ |E_val| ^ l * (P_A ^ (l + (n + 1)) * r_A ^ (n + 1) *
                (l : ℝ) * ((m + 1 + (n + 1) : ℕ) : ℝ) ^ n) * |y| ^ (n + 1) := by gcongr
          _ = (l : ℝ) * (P_A * |E_val|) ^ l *
                (((m + 1 + (n + 1) : ℕ) : ℝ) ^ n * (P_A * r_A * |y|) ^ (n + 1)) := by
              rw [pow_add, mul_pow, mul_pow, mul_pow]; ring
          _ = (l : ℝ) * (P_A * |E_val|) ^ l *
                (((m + 1 + (n + 1) : ℕ) : ℝ) ^ n * x ^ (n + 1)) := by
              dsimp only [x]; rw [abs_mul, abs_mul, abs_of_pos hP_pos, abs_of_pos hr_pos]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
  have hb_sum : Summable b_q := htree_sum.mul_left ((l : ℝ) * (P_A * |E_val|) ^ l)
  have ha_sum : Summable (fun q ↦ |term_q q|) :=
    hb_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ha_le_b
  have hnorm_sum : Summable (fun q ↦ ‖term_q q‖) :=
    ha_sum.congr fun q ↦ (Real.norm_eq_abs (term_q q)).symm
  refine ⟨ha_sum, ?_⟩
  have htsum_norm : |∑' q : ℕ, term_q q| ≤ ∑' q : ℕ, |term_q q| := by
    have h1 := norm_tsum_le_tsum_norm hnorm_sum
    rwa [Real.norm_eq_abs, tsum_congr fun q ↦ Real.norm_eq_abs (term_q q)] at h1
  calc |∑' q : ℕ, term_q q|
      ≤ ∑' q : ℕ, |term_q q| := htsum_norm
    _ ≤ ∑' q : ℕ, b_q q := ha_sum.tsum_le_tsum ha_le_b hb_sum
    _ = ((l : ℝ) * (P_A * |E_val|) ^ l) *
          ∑' p : ℕ, ((l + p : ℕ) : ℝ) ^ ((p : ℤ) - 1) * x ^ p / (p.factorial : ℝ) :=
        tsum_mul_left
    _ ≤ ((l : ℝ) * (P_A * |E_val|) ^ l) * (mayerClusterConstC1 * Real.exp (l : ℝ)) :=
        mul_le_mul_of_nonneg_left htree_le (by positivity)
    _ = mayerClusterConstC1 * (l : ℝ) * (Real.exp 1 * P_A * |E_val|) ^ l := by
        rw [mul_pow (Real.exp 1 * P_A) |E_val|, mul_pow (Real.exp 1) P_A, ← Real.exp_nat_mul,
          mul_one]
        ring

/-- Arithmetic disproof of the `l`-independent constant `C₁` in printed `(7.24)`:
`mayerClusterConstC1 < 2`, whereas at `l = 12, p = 4` and `P_T |y| = e^{-1}` the single `p = 4`
summand `(12 + 4)^{4 - 1} e^{-4} / 4! = 16^3 e^{-4} / 24` exceeds `2 > mayerClusterConstC1`. -/
theorem errata_7_24_constant_discrepancy :
    mayerClusterConstC1 < 2 ∧
      2 < ((12 + 4 : ℕ) : ℝ) ^ (4 - 1) * (Real.exp (-1)) ^ 4 / ((4 : ℕ).factorial : ℝ) := by
  obtain ⟨_, hζ_le3⟩ := zetaThreeHalves_summable_and_le_three
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_inv_lt : Real.exp (-1) < 0.37 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    exact (by norm_num : (0.37 : ℝ)⁻¹ < 2.718).trans he_gt
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.two_le_pi])
  have hinv_sqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (2 : ℝ)⁻¹ :=
    (inv_le_inv₀ (by linarith) zero_lt_two).mpr hsqrt_ge
  have hζ_nn : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    tsum_nonneg fun _ ↦ by positivity
  have hC1_lt : mayerClusterConstC1 < 2 := by
    rw [mayerClusterConstC1_def]
    have hprod : (Real.sqrt (2 * Real.pi))⁻¹ *
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ (2 : ℝ)⁻¹ * 3 :=
      mul_le_mul hinv_sqrt hζ_le3 hζ_nn (by norm_num)
    linarith
  refine ⟨hC1_lt, ?_⟩
  have he_lt : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
  have he4_lt : Real.exp 4 < (68 / 25 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by omega)
  have hexp_m4 : (Real.exp (-1)) ^ 4 = (Real.exp 4)⁻¹ := by
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (-1) = -4 by norm_num, Real.exp_neg]
  have he4_inv_gt : ((68 / 25 : ℝ) ^ 4)⁻¹ < (Real.exp (-1)) ^ 4 := by
    rw [hexp_m4]; exact inv_strictAnti₀ (Real.exp_pos 4) he4_lt
  have hnum_eq : ((12 + 4 : ℕ) : ℝ) ^ (4 - 1) / ((4 : ℕ).factorial : ℝ) = 512 / 3 := by
    norm_num [Nat.factorial]
  calc (2 : ℝ) < (512 / 3 : ℝ) * ((68 / 25 : ℝ) ^ 4)⁻¹ := by norm_num
    _ < (((12 + 4 : ℕ) : ℝ) ^ (4 - 1) / ((4 : ℕ).factorial : ℝ)) * (Real.exp (-1)) ^ 4 := by
        rw [hnum_eq]; exact mul_lt_mul_of_pos_left he4_inv_gt (by norm_num)
    _ = ((12 + 4 : ℕ) : ℝ) ^ (4 - 1) * (Real.exp (-1)) ^ 4 / ((4 : ℕ).factorial : ℝ) := by ring

/-! ### 4. Characterization of Independent Correlations `g_l ≡ 1 ↔ Φ = 0` -/

/-- Exact characterization of independent equilibrium correlations (line 2848): for any `C¹` radial
pair potential `z ↦ Φ ‖z‖` vanishing at infinity with integrable Mayer f-bond and `L¹ ∩ L^∞`
Boltzmann gradient (`K, ρ, D, A ≠ 0`), the constant unit functions `g_l ≡ 1` solve the correlation
system `(7.3)` across all cluster orders iff `Φ(r) = 0` for all `r ≥ 0`. -/
theorem independent_correlations_iff_zero_potential {K ρ D A : ℝ}
    (hK : K ≠ 0) (hρ : ρ ≠ 0) (hD : D ≠ 0) (hA : A ≠ 0)
    {Φ : ℝ → ℝ}
    (hΦ_c1 : ContDiff ℝ 1 (fun z : Space3 ↦ Φ ‖z‖))
    (hΦ_inf : Tendsto Φ atTop (𝓝 0))
    (hu_int : Integrable (fun z : Space3 ↦ Real.exp (-2 * A * K * Φ ‖z‖) - 1))
    (hd_int : Integrable (fun z : Space3 ↦
      ‖fderiv ℝ (fun y : Space3 ↦ Real.exp (-2 * A * K * Φ ‖y‖)) z‖))
    (hd_bdd : BddAbove (Set.range fun z : Space3 ↦
      ‖fderiv ℝ (fun y : Space3 ↦ Real.exp (-2 * A * K * Φ ‖y‖)) z‖)) :
    (∀ (m : ℕ) (ξ : Fin m → Space3),
      SatisfiesCorrelationSystem K ρ D A Φ (fun _ ↦ 1) (fun _ ↦ 1) ξ) ↔
    (∀ r ≥ 0, Φ r = 0) := by
  constructor
  · intro hsys
    let F : Space3 → ℝ := fun z ↦ Φ ‖z‖
    let E : Space3 → ℝ := fun z ↦ Real.exp (-2 * A * K * F z)
    let u : Space3 → ℝ := fun z ↦ E z - 1
    have hE_c1 : ContDiff ℝ 1 E := Real.contDiff_exp.comp (contDiff_const.mul hΦ_c1)
    have hE_diff : Differentiable ℝ E := hE_c1.differentiable one_ne_zero
    have hE_cont : Continuous E := hE_c1.continuous
    have hu_cont : Continuous u := hE_cont.sub continuous_const
    have hfdE_cont : Continuous (fderiv ℝ E) := hE_c1.continuous_fderiv one_ne_zero
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hΦ_inf 1 zero_lt_one
    let R₁ : ℝ := max 1 R₀
    obtain ⟨M₁, hM₁⟩ := isCompact_closedBall (x := (0 : Space3)) (r := R₁)
      |>.exists_bound_of_continuousOn hu_cont.continuousOn
    let M_u : ℝ := max 0 (max M₁ (Real.exp (2 * |A| * |K|) + 1))
    have hu_bd (z : Space3) : |u z| ≤ M_u := by
      by_cases hz : z ∈ Metric.closedBall (0 : Space3) R₁
      · have h1 : |u z| ≤ M₁ := by simpa [Real.norm_eq_abs] using hM₁ z hz
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hr_gt : R₁ < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hΦ_lt : |Φ ‖z‖| < 1 := by
          simpa [Real.dist_eq] using hR₀ ‖z‖ ((le_max_right 1 R₀).trans hr_gt.le)
        have hexp_le : -2 * A * K * F z ≤ 2 * |A| * |K| := by
          have habs : |-2 * A * K * F z| ≤ 2 * |A| * |K| := by
            dsimp only [F]
            rw [show -2 * A * K * Φ ‖z‖ = (-(2 : ℝ)) * A * K * Φ ‖z‖ by ring,
              abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-(2 : ℝ)) < 0), neg_neg]
            exact mul_le_of_le_one_right (by positivity) hΦ_lt.le
          exact (le_abs_self _).trans habs
        have h2 : |u z| ≤ Real.exp (2 * |A| * |K|) + 1 :=
          (abs_sub _ _).trans (by
            rw [abs_of_pos (Real.exp_pos _), abs_one]
            linarith [Real.exp_le_exp.mpr hexp_le])
        exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hE_bd (z : Space3) : |E z| ≤ M_u + 1 := by
      have h1 : E z = u z + 1 := by dsimp only [u]; ring
      rw [h1]; exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hu_bd z])
    obtain ⟨M_d0, hM_d0⟩ := hd_bdd
    let M_d : ℝ := max 0 M_d0
    have hd_le (z : Space3) : ‖fderiv ℝ E z‖ ≤ M_d := (hM_d0 ⟨z, rfl⟩).trans (le_max_right _ _)
    have h_conv_E (w : Space3) (α : Fin 3) :
        ∫ η : Space3, E η * (fderiv ℝ E (η - w) (EuclideanSpace.single α (1 : ℝ))) = 0 := by
      let eα : Space3 := EuclideanSpace.single α (1 : ℝ)
      let ξw : Fin 1 → Space3 := fun _ ↦ w
      have h1 := ((satisfiesCorrelationSystem_iff K ρ D A Φ (fun _ ↦ 1) (fun _ ↦ 1) ξw).mp
        (hsys 1 ξw)).1 0 α
      have hfd1 : fderiv ℝ (fun _ : Fin 1 → Space3 ↦ (1 : ℝ)) ξw (Pi.single 0 eα) = 0 := by simp
      rw [hfd1] at h1
      have h_int0 : ∫ η : Space3,
          fderiv ℝ (fun ξ' : Fin 1 → Space3 ↦
            1 - Real.exp (-2 * A * K * omegaPotential Φ ξ' η)) ξw (Pi.single 0 eα) = 0 := by
        simp only [one_mul] at h1
        rcases mul_eq_zero.mp h1.symm with hρD | hint
        · exact absurd hρD (neg_ne_zero.mpr (div_ne_zero hρ hD))
        · exact hint
      have hpt (η : Space3) :
          fderiv ℝ (fun ξ' : Fin 1 → Space3 ↦
            1 - Real.exp (-2 * A * K * omegaPotential Φ ξ' η)) ξw (Pi.single 0 eα) =
          E η * (fderiv ℝ E (η - w) eα) := by
        have hrew : (fun ξ' : Fin 1 → Space3 ↦
            1 - Real.exp (-2 * A * K * omegaPotential Φ ξ' η)) =
            fun ξ' ↦ 1 - E η * E (η - ξ' 0) := by
          ext ξ'
          rw [omegaPotential_def, Fin.sum_univ_two, extXi_zero, sub_zero,
            show (1 : Fin 2) = (0 : Fin 1).succ from rfl, extXi_succ, mul_add, Real.exp_add]
        let pr0 : (Fin 1 → Space3) →L[ℝ] Space3 := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
        have hsub : HasFDerivAt (fun ξ' : Fin 1 → Space3 ↦ η - ξ' 0) (-pr0) ξw :=
          ((hasFDerivAt_const η ξw).sub pr0.hasFDerivAt).congr_fderiv
            (ContinuousLinearMap.ext fun _ ↦ by simp)
        have hE_sh : HasFDerivAt (fun ξ' : Fin 1 → Space3 ↦ E (η - ξ' 0))
            ((fderiv ℝ E (η - w)).comp (-pr0)) ξw :=
          HasFDerivAt.comp (f := fun ξ' : Fin 1 → Space3 ↦ η - ξ' 0)
            ξw (hE_diff (η - w)).hasFDerivAt hsub
        have htot : HasFDerivAt (fun ξ' : Fin 1 → Space3 ↦ 1 - E η * E (η - ξ' 0))
            (0 - (E η) • ((fderiv ℝ E (η - w)).comp (-pr0))) ξw :=
          (hasFDerivAt_const (1 : ℝ) ξw).sub (hE_sh.const_mul (E η))
        rw [hrew, htot.fderiv]
        simp [pr0, smul_eq_mul]
      simp_rw [hpt] at h_int0
      exact h_int0
    have h_odd_E (w : Space3) (α : Fin 3) :
        ∫ η : Space3, fderiv ℝ E (η - w) (EuclideanSpace.single α (1 : ℝ)) = 0 := by
      let eα : Space3 := EuclideanSpace.single α (1 : ℝ)
      rw [integral_sub_right_eq_self (fun z : Space3 ↦ fderiv ℝ E z eα) w]
      have hneg (z : Space3) : fderiv ℝ E (-z) eα = -(fderiv ℝ E z eα) := by
        have heven : (fun y : Space3 ↦ E (-y)) = E := funext fun y ↦ by
          dsimp only [E, F]; rw [norm_neg]
        have hcomp : HasFDerivAt (fun y : Space3 ↦ E (-y))
            ((fderiv ℝ E (-z)).comp (-ContinuousLinearMap.id ℝ Space3)) z :=
          HasFDerivAt.comp (f := fun y : Space3 ↦ -y)
            z (hE_diff (-z)).hasFDerivAt (hasFDerivAt_id z).neg
        rw [heven] at hcomp
        have heq := congrArg (fun L : Space3 →L[ℝ] ℝ ↦ L eα) hcomp.fderiv.symm
        simp only [ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.id_apply, map_neg] at heq
        linarith
      have h1 := integral_neg_eq_self (fun z : Space3 ↦ fderiv ℝ E z eα) volume
      have h2 : (∫ z : Space3, fderiv ℝ E (-z) eα) = -∫ z : Space3, fderiv ℝ E z eα := by
        simp_rw [hneg]; exact integral_neg _
      linarith
    have h_int_d (w v : Space3) : Integrable (fun η : Space3 ↦ fderiv ℝ E (η - w) v) :=
      ((hd_int.comp_sub_right w).mul_const ‖v‖).mono'
        (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          (hfdE_cont.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
        (Eventually.of_forall fun η ↦ (fderiv ℝ E (η - w)).le_opNorm v)
    have h_int_Ed (w v : Space3) : Integrable (fun η : Space3 ↦ E η * fderiv ℝ E (η - w) v) :=
      ((h_int_d w v).norm.const_mul (M_u + 1)).mono'
        (hE_cont.mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          (hfdE_cont.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
        (Eventually.of_forall fun η ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hE_bd η) (norm_nonneg _))
    have h_conv_u_vec (w v : Space3) : ∫ η : Space3, u η * (fderiv ℝ E (η - w) v) = 0 := by
      have hα (α : Fin 3) :
          ∫ η : Space3, u η * (fderiv ℝ E (η - w) (EuclideanSpace.single α (1 : ℝ))) = 0 := by
        let eα := EuclideanSpace.single α (1 : ℝ)
        have hsub : (fun η : Space3 ↦ u η * fderiv ℝ E (η - w) eα) =
            fun η ↦ E η * fderiv ℝ E (η - w) eα - fderiv ℝ E (η - w) eα :=
          funext fun η ↦ by dsimp only [u]; ring
        rw [hsub, integral_sub (h_int_Ed w eα) (h_int_d w eα), h_conv_E w α, h_odd_E w α, sub_zero]
      have hv_eq : v = ∑ α : Fin 3, (v α) • EuclideanSpace.single α (1 : ℝ) := by
        ext β; rw [Fin.sum_univ_three]; fin_cases β <;> simp
      have hsum_fn : (fun η : Space3 ↦ u η * (fderiv ℝ E (η - w) v)) =
          fun η ↦ ∑ α : Fin 3, (v α) *
            (u η * fderiv ℝ E (η - w) (EuclideanSpace.single α (1 : ℝ))) := funext fun η ↦ by
        conv_lhs => rw [hv_eq]
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]; ring
      have hint_uα (α : Fin 3) : Integrable (fun η : Space3 ↦
          (v α) * (u η * fderiv ℝ E (η - w) (EuclideanSpace.single α (1 : ℝ)))) :=
        (((h_int_Ed w (EuclideanSpace.single α 1)).sub
          (h_int_d w (EuclideanSpace.single α 1))).const_mul (v α)).congr
          (Eventually.of_forall fun η ↦ by dsimp only [u, Pi.sub_apply]; ring)
      rw [hsum_fn, integral_finsetSum _ fun α _ ↦ hint_uα α]
      exact Finset.sum_eq_zero fun α _ ↦ by rw [integral_const_mul, hα α, mul_zero]
    let G : Space3 → ℝ := fun w ↦ ∫ η : Space3, u η * u (η - w)
    have hG_const (w : Space3) : G w = G 0 := by
      let h : ℝ → ℝ := fun t ↦ G (t • w)
      have hh_deriv (t₀ : ℝ) : HasDerivAt h 0 t₀ := by
        let Fp : ℝ → Space3 → ℝ := fun t η ↦ u η * u (η - t • w)
        let Fp' : ℝ → Space3 → ℝ := fun t η ↦ -u η * (fderiv ℝ E (η - t • w) w)
        let bound : Space3 → ℝ := fun η ↦ |u η| * (M_d * ‖w‖)
        have hs_nhds : Metric.ball t₀ 1 ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ zero_lt_one
        have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (Fp t) volume :=
          Eventually.of_forall fun _ ↦
            (hu_cont.mul (hu_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
        have hF_int : Integrable (Fp t₀) volume :=
          (hu_int.norm.mul_const M_u).mono'
            (hu_cont.mul (hu_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
            (Eventually.of_forall fun η ↦ by
              dsimp only [Fp]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hu_bd _) (abs_nonneg _))
        have hFp'_meas : AEStronglyMeasurable (Fp' t₀) volume :=
          (hu_cont.neg.mul ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
            (hfdE_cont.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
        have h_bound : ∀ᵐ η : Space3 ∂volume, ∀ t ∈ Metric.ball t₀ 1, ‖Fp' t η‖ ≤ bound η :=
          Eventually.of_forall fun η t _ ↦ by
            dsimp only [Fp', bound]; rw [Real.norm_eq_abs, abs_mul, abs_neg]
            exact mul_le_mul_of_nonneg_left
              (((fderiv ℝ E (η - t • w)).le_opNorm w).trans
                (mul_le_mul_of_nonneg_right (hd_le _) (norm_nonneg w)))
              (abs_nonneg _)
        have hbound_int : Integrable bound volume :=
          (hu_int.norm.mul_const (M_d * ‖w‖)).congr
            (Eventually.of_forall fun _ ↦ by dsimp only [bound, u, E, F]; rw [Real.norm_eq_abs])
        have h_diff : ∀ᵐ η : Space3 ∂volume,
            ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (Fp · η) (Fp' t η) t :=
          Eventually.of_forall fun η t _ ↦ by
            have hsh : HasDerivAt (fun t' : ℝ ↦ η - t' • w) (-w) t :=
              ((hasDerivAt_const t η).sub ((hasDerivAt_id t).smul_const w)).congr_deriv (by simp)
            have hu_fd : HasFDerivAt u (fderiv ℝ E (η - t • w)) (η - t • w) :=
              (hE_diff (η - t • w)).hasFDerivAt.sub_const 1
            refine ((hu_fd.comp_hasDerivAt t hsh).const_mul (u η)).congr_deriv ?_
            dsimp only [Fp']; rw [map_neg]; ring
        have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
          hFp'_meas h_bound hbound_int h_diff).2
        refine hd.congr_deriv ?_
        have hpull : (∫ η : Space3, Fp' t₀ η) =
            -(∫ η : Space3, u η * (fderiv ℝ E (η - t₀ • w) w)) := by
          rw [show Fp' t₀ = fun η ↦ -(u η * (fderiv ℝ E (η - t₀ • w) w)) from
            funext fun _ ↦ by dsimp only [Fp']; ring, integral_neg]
        rw [hpull, h_conv_u_vec (t₀ • w) w, neg_zero]
      have hconst := is_const_of_deriv_eq_zero
        (fun t ↦ (hh_deriv t).differentiableAt) (fun t ↦ (hh_deriv t).deriv) 1 0
      simpa [h, one_smul, zero_smul] using hconst
    let e0 : Space3 := EuclideanSpace.single 0 (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hbound_u_int : Integrable (fun η : Space3 ↦ |u η| * M_u) volume :=
      (hu_int.norm.mul_const M_u).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [u, E, F]; rw [Real.norm_eq_abs])
    have hG_lim0 : Tendsto (fun n : ℕ ↦ G ((n : ℝ) • e0)) atTop (𝓝 0) := by
      have hmeas (n : ℕ) : AEStronglyMeasurable
          (fun η : Space3 ↦ u η * u (η - (n : ℝ) • e0)) volume :=
        (hu_cont.mul (hu_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      have hdom (n : ℕ) : ∀ᵐ η : Space3 ∂volume,
          ‖u η * u (η - (n : ℝ) • e0)‖ ≤ |u η| * M_u :=
        Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hu_bd _) (abs_nonneg _)
      have hpt : ∀ᵐ η : Space3 ∂volume,
          Tendsto (fun n : ℕ ↦ u η * u (η - (n : ℝ) • e0)) atTop (𝓝 0) :=
        Eventually.of_forall fun η ↦ by
          have hnorm_inf : Tendsto (fun n : ℕ ↦ ‖η - (n : ℝ) • e0‖) atTop atTop := by
            refine tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ) + (-‖η‖)) (fun n : ℕ ↦ ?_)
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -‖η‖)))
            have htri : ‖(n : ℝ) • e0‖ ≤ ‖η‖ + ‖η - (n : ℝ) • e0‖ := by
              calc ‖(n : ℝ) • e0‖ = ‖η - (η - (n : ℝ) • e0)‖ := by abel_nf
                _ ≤ ‖η‖ + ‖η - (n : ℝ) • e0‖ := norm_sub_le _ _
            rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (Nat.cast_nonneg n)] at htri
            linarith
          have hu_zero : Tendsto (fun n : ℕ ↦ u (η - (n : ℝ) • e0)) atTop (𝓝 0) := by
            have h1 := ((Real.continuous_exp.tendsto 0).comp
              (by simpa using (hΦ_inf.comp hnorm_inf).const_mul (-2 * A * K))).sub_const 1
            simpa [u, E, F] using h1
          simpa using hu_zero.const_mul (u η)
      simpa [G] using tendsto_integral_of_dominated_convergence _ hmeas hbound_u_int hdom hpt
    have hG_const_lim : Tendsto (fun n : ℕ ↦ G ((n : ℝ) • e0)) atTop (𝓝 (G 0)) :=
      tendsto_const_nhds.congr fun n ↦ (hG_const ((n : ℝ) • e0)).symm
    have hG0 : G 0 = 0 := tendsto_nhds_unique hG_const_lim hG_lim0
    have hG0_eq : (∫ η : Space3, u η * u η) = 0 := by simpa [G, sub_zero] using hG0
    have hu_sq_int : Integrable (fun η : Space3 ↦ u η * u η) volume :=
      hbound_u_int.mono' (hu_cont.mul hu_cont).aestronglyMeasurable
        (Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hu_bd η) (abs_nonneg _))
    have hae0 : (fun η : Space3 ↦ u η * u η) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun η ↦ mul_self_nonneg (u η)) hu_sq_int).mp hG0_eq
    have hall0 : (fun η : Space3 ↦ u η * u η) = 0 :=
      (Continuous.ae_eq_iff_eq volume (hu_cont.mul hu_cont) continuous_const).mp hae0
    intro r hr
    have hu0 : u (r • e0) = 0 := mul_self_eq_zero.mp (congrFun hall0 (r • e0))
    have hexp1 : Real.exp (-2 * A * K * Φ r) = 1 := by
      have hnorm : ‖r • e0‖ = r := by rw [norm_smul, he0, mul_one, Real.norm_of_nonneg hr]
      dsimp only [u, E, F] at hu0; rw [hnorm] at hu0; linarith
    have hlog0 : -2 * A * K * Φ r = 0 := by
      have h := congrArg Real.log hexp1
      rwa [Real.log_exp, Real.log_one] at h
    exact (mul_eq_zero.mp hlog0).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hA) hK)
  · intro h0 m ξ
    rw [satisfiesCorrelationSystem_iff]
    have homega0 (ξ' : Fin m → Space3) (η' : Space3) : omegaPotential Φ ξ' η' = 0 := by
      rw [omegaPotential_def]; exact Finset.sum_eq_zero fun _ _ ↦ h0 _ (norm_nonneg _)
    have hker1 (η : Space3) :
        (fun ξ' : Fin m → Space3 ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ' η)) =
          fun _ ↦ 0 := funext fun ξ' ↦ by simp [homega0 ξ' η]
    have hker2 : (fun η' : Space3 ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ η')) =
        fun _ ↦ 0 := funext fun η' ↦ by simp [homega0 ξ η']
    refine ⟨fun i α ↦ ?_, fun α ↦ ?_⟩
    · simp_rw [hker1]; simp
    · rw [hker2]; simp

end

end Papers.arxiv_2608_10612
