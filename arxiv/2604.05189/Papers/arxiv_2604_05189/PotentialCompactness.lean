module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05189.PotentialTheory

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Local `L¹` Convergence and Vague Compactness for Shifted Logarithmic Potentials

Defines local `L¹(ℂ)` convergence (`TendstoL1Loc`, `TendstoL1LocEReal`), proves distributional
continuity of `(2π)⁻¹ Δ` under `TendstoL1Loc`, establishes the local `L¹` compactness theorem for
shifted logarithmic potentials, and transfers almost-everywhere potential convergence to vague
convergence (`MeasureTheory.TendstoVaguely`) under standard Lean axioms.

The general `O(1)` asymptotic total-mass theorem for distributional Riesz measures lives in
`Papers/arxiv_2604_05189/RieszMass.lean`.

## Main declarations

* `Papers.arxiv_2604_05189.TendstoL1Loc`, `Papers.arxiv_2604_05189.TendstoL1LocEReal`,
  `Papers.arxiv_2604_05189.tendstoL1LocEReal_of_tendstoL1Loc`: local `L¹(ℂ)` convergence and
  compatibility with `EReal`-valued potentials.
* `Papers.arxiv_2604_05189.tendsto_integral_laplacian_of_tendstoL1Loc`: distributional
  continuity of `(2π)⁻¹ Δ` under `TendstoL1Loc`.
* `Papers.arxiv_2604_05189.tendstoL1Loc_shifted_logPotential`: local `L¹(ℂ)` convergence of
  shifted logarithmic potentials from Lebesgue almost-everywhere convergence.
* `Papers.arxiv_2604_05189.tendstoVaguely_of_tendstoL1Loc_shifted_logPotential`,
  `Papers.arxiv_2604_05189.tendstoVaguely_of_ae_tendsto_shifted_logPotential`: vague
  convergence (`MeasureTheory.TendstoVaguely`) of `(μ n)` to the distributional Riesz measure
  `(2π)⁻¹ Δv` from almost-everywhere convergence of shifted logarithmic potentials.

## Source correspondence

Reference: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`).

* Theorem 13 (`\label{thr5:mainm}`, Steps 2 & 3) and Theorem 18 (`\label{thr:r_positive}`,
  Steps 2 & 3): `tendstoL1Loc_shifted_logPotential`, `tendsto_integral_laplacian_of_tendstoL1Loc`,
  `tendstoVaguely_of_tendstoL1Loc_shifted_logPotential`,
  `tendstoVaguely_of_ae_tendsto_shifted_logPotential`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal CompactlySupported Distributions BoundedContinuousFunction ContDiff
  Laplacian

namespace Papers.arxiv_2604_05189

/-! ### 1. Local `L¹` convergence and distributional continuity -/

/-- Local `L¹(ℂ)` convergence of a sequence of real-valued functions `u n` to `v` with respect to
planar Lebesgue measure. -/
def TendstoL1Loc (u : ℕ → ℂ → ℝ) (v : ℂ → ℝ) : Prop :=
  (∀ n, MeasureTheory.LocallyIntegrable (u n) MeasureTheory.volume) ∧
    MeasureTheory.LocallyIntegrable v MeasureTheory.volume ∧
    ∀ K : Set ℂ, IsCompact K →
      Filter.Tendsto (fun n ↦ ∫ z in K, |u n z - v z|) Filter.atTop (nhds 0)

/-- Extended-real local `L¹(ℂ)` convergence of `u : ℕ → ℂ → EReal` to a finite limit `v : ℂ → ℝ`,
measured via the `ℝ≥0∞`-valued Lebesgue integral of `(u n z - (v z : EReal)).abs` on every compact
set `K ⊆ ℂ`. -/
def TendstoL1LocEReal (u : ℕ → ℂ → EReal) (v : ℂ → ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K →
    Filter.Tendsto (fun n ↦ ∫⁻ z in K, (u n z - (v z : EReal)).abs) Filter.atTop (nhds 0)

/-- Explicit unfolding of `TendstoL1Loc`. -/
theorem tendstoL1Loc_def (u : ℕ → ℂ → ℝ) (v : ℂ → ℝ) :
    TendstoL1Loc u v = ((∀ n, LocallyIntegrable (u n) volume) ∧ LocallyIntegrable v volume ∧
      ∀ K : Set ℂ, IsCompact K → Tendsto (fun n ↦ ∫ z in K, |u n z - v z|) atTop (nhds 0)) :=
  rfl

/-- Equivalence characterization of `TendstoL1Loc`. -/
@[simp, grind =]
theorem tendstoL1Loc_iff {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ} :
    TendstoL1Loc u v ↔ (∀ n, LocallyIntegrable (u n) volume) ∧ LocallyIntegrable v volume ∧
      ∀ K : Set ℂ, IsCompact K → Tendsto (fun n ↦ ∫ z in K, |u n z - v z|) atTop (nhds 0) :=
  Iff.rfl

/-- Explicit unfolding of `TendstoL1LocEReal`. -/
theorem tendstoL1LocEReal_def (u : ℕ → ℂ → EReal) (v : ℂ → ℝ) :
    TendstoL1LocEReal u v =
      (∀ K : Set ℂ, IsCompact K →
        Tendsto (fun n ↦ ∫⁻ z in K, (u n z - (v z : EReal)).abs) atTop (nhds 0)) :=
  rfl

/-- Equivalence characterization of `TendstoL1LocEReal`. -/
@[simp, grind =]
theorem tendstoL1LocEReal_iff {u : ℕ → ℂ → EReal} {v : ℂ → ℝ} :
    TendstoL1LocEReal u v ↔
      ∀ K : Set ℂ, IsCompact K →
        Tendsto (fun n ↦ ∫⁻ z in K, (u n z - (v z : EReal)).abs) atTop (nhds 0) :=
  Iff.rfl

/-- If `u_ereal n` agrees with `(u n · : EReal)` Lebesgue almost everywhere for each `n`, then
`TendstoL1Loc u v` implies `TendstoL1LocEReal u_ereal v`. -/
theorem tendstoL1LocEReal_of_tendstoL1Loc {u_ereal : ℕ → ℂ → EReal} {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hae : ∀ n, u_ereal n =ᵐ[volume] fun z ↦ (u n z : EReal)) (h : TendstoL1Loc u v) :
    TendstoL1LocEReal u_ereal v := by
  intro K hK
  have hconv : Tendsto (fun n ↦ ENNReal.ofReal (∫ z in K, |u n z - v z|)) atTop
      (nhds (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp (h.2.2 K hK)
  rw [ENNReal.ofReal_zero] at hconv
  refine hconv.congr fun n ↦ ?_
  have hint : IntegrableOn (fun z ↦ |u n z - v z|) K volume :=
    ((h.1 n).integrableOn_isCompact hK).sub (h.2.1.integrableOn_isCompact hK) |>.abs
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hae n)] with z hz
  rw [hz, ← EReal.coe_sub, EReal.abs_def]

/-- Distributional continuity of `(2π)⁻¹ Δ` under `TendstoL1Loc`: if `u` converges to `v` in
`L¹_loc(ℂ)`, then `(2π)⁻¹ ∫ u n * Δφ → (2π)⁻¹ ∫ v * Δφ` for every test function `φ`. -/
theorem tendsto_integral_laplacian_of_tendstoL1Loc {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (h : TendstoL1Loc u v) (φ : 𝓓((⊤ : Opens ℂ), ℝ)) :
    Tendsto (fun n ↦ (2 * Real.pi)⁻¹ * ∫ z, u n z * Δ (φ : ℂ → ℝ) z) atTop
      (nhds ((2 * Real.pi)⁻¹ * ∫ z, v z * Δ (φ : ℂ → ℝ) z)) := by
  refine Tendsto.const_mul (2 * Real.pi)⁻¹ ?_
  have hφ2 : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have hΔc : HasCompactSupport (Δ (φ : ℂ → ℝ)) := hφc.laplacian
  have hΔ_cont : Continuous (Δ (φ : ℂ → ℝ)) := hφ2.continuous_laplacian
  let K : Set ℂ := tsupport (Δ (φ : ℂ → ℝ))
  have hK : IsCompact K := hΔc
  obtain ⟨B, hB⟩ := hΔ_cont.bounded_above_of_compact_support hΔc
  have hdiff : Tendsto (fun n ↦ (∫ z, u n z * Δ (φ : ℂ → ℝ) z) -
      ∫ z, v z * Δ (φ : ℂ → ℝ) z) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun n ↦ B * ∫ z in K, |u n z - v z|) (fun n ↦ ?_) ?_
    · have hint_u : Integrable (fun z ↦ u n z * Δ (φ : ℂ → ℝ) z) volume :=
        (h.1 n).integrable_smul_right_of_hasCompactSupport hΔ_cont hΔc
      have hint_v : Integrable (fun z ↦ v z * Δ (φ : ℂ → ℝ) z) volume :=
        h.2.1.integrable_smul_right_of_hasCompactSupport hΔ_cont hΔc
      rw [← integral_sub hint_u hint_v]
      have hsupp_zero : ∀ z ∉ K, u n z * Δ (φ : ℂ → ℝ) z - v z * Δ (φ : ℂ → ℝ) z = 0 := by
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero, sub_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero]
      have hint_abs : IntegrableOn (fun z ↦ |u n z - v z|) K volume :=
        (((h.1 n).integrableOn_isCompact hK).sub (h.2.1.integrableOn_isCompact hK)).abs
      calc ‖∫ z in K, (u n z * Δ (φ : ℂ → ℝ) z - v z * Δ (φ : ℂ → ℝ) z)‖
          ≤ ∫ z in K, ‖u n z * Δ (φ : ℂ → ℝ) z - v z * Δ (φ : ℂ → ℝ) z‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z in K, B * |u n z - v z| := by
            refine integral_mono (((hint_u.sub hint_v).norm).integrableOn)
              (hint_abs.const_mul B) fun z ↦ ?_
            rw [← sub_mul, norm_mul, Real.norm_eq_abs (u n z - v z), mul_comm]
            exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)
        _ = B * ∫ z in K, |u n z - v z| := integral_const_mul B _
    · simpa only [mul_zero] using (h.2.2 K hK).const_mul B
  simpa using hdiff.add_const (∫ z, v z * Δ (φ : ℂ → ℝ) z)

/-! ### 2. Smooth kernel approximation and far-field Lipschitz compactness -/

/-- Smooth regularized logarithmic kernel `K_Λ(ζ) = (1/2) log (‖ζ‖² + e^{-2Λ})`. -/
private def smoothLogKernel (Λ : ℝ) (ζ : ℂ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (‖ζ‖ ^ 2 + Real.exp (-2 * Λ))

private lemma continuous_smoothLogKernel (Λ : ℝ) : Continuous (smoothLogKernel Λ) :=
  continuous_const.mul <|
    ((continuous_norm.pow 2).add continuous_const).log fun _ ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.exp_pos _)).ne'

/-- Pointwise bound on `|smoothLogKernel Λ ζ - Real.log ‖ζ‖|` for `ζ ≠ 0`: bounded by
`(1/2) e^{-Λ}` when `‖ζ‖ ≥ e^{-Λ/2}`, and by `|Real.log ‖ζ‖| + (1/2) log 2` when `‖ζ‖ < e^{-Λ/2}`
(`0 ≤ Λ`). -/
private lemma abs_smoothLogKernel_sub_log_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    |smoothLogKernel Λ ζ - Real.log ‖ζ‖| ≤
      (1 / 2 : ℝ) * Real.exp (-Λ) +
        (ball (0 : ℂ) (Real.exp (-Λ / 2))).indicator
          (fun w ↦ |Real.log ‖w‖| + (1 / 2 : ℝ) * Real.log 2) ζ := by
  have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hsq_pos : 0 < ‖ζ‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hexp_pos : 0 < Real.exp (-2 * Λ) := Real.exp_pos _
  have hdiff_eq : smoothLogKernel Λ ζ - Real.log ‖ζ‖ =
      (1 / 2 : ℝ) * Real.log (1 + Real.exp (-2 * Λ) / ‖ζ‖ ^ 2) := by
    have hlog_sq : Real.log ‖ζ‖ = (1 / 2 : ℝ) * Real.log (‖ζ‖ ^ 2) := by
      rw [Real.log_pow]; ring
    have hquot : (‖ζ‖ ^ 2 + Real.exp (-2 * Λ)) / ‖ζ‖ ^ 2 =
        1 + Real.exp (-2 * Λ) / ‖ζ‖ ^ 2 := by
      field_simp [hsq_pos.ne']
    rw [smoothLogKernel, hlog_sq, ← mul_sub,
      ← Real.log_div (add_pos hsq_pos hexp_pos).ne' hsq_pos.ne', hquot]
  have hnonneg : 0 ≤ smoothLogKernel Λ ζ - Real.log ‖ζ‖ := by
    rw [hdiff_eq]
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hexp_pos.le hsq_pos.le)))
  rw [abs_of_nonneg hnonneg]
  by_cases hmem : ζ ∈ ball (0 : ℂ) (Real.exp (-Λ / 2))
  · rw [Set.indicator_of_mem hmem]
    have hlt : ‖ζ‖ < Real.exp (-Λ / 2) := by simpa using hmem
    have hlt_one : ‖ζ‖ ≤ 1 := hlt.le.trans (Real.exp_le_one_iff.mpr (by linarith))
    have hsq_lt : ‖ζ‖ ^ 2 ≤ Real.exp (-Λ) := by
      calc ‖ζ‖ ^ 2 ≤ (Real.exp (-Λ / 2)) ^ 2 := sq_le_sq' (by linarith) hlt.le
        _ = Real.exp (-Λ) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp_le : Real.exp (-2 * Λ) ≤ Real.exp (-Λ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsum_le : ‖ζ‖ ^ 2 + Real.exp (-2 * Λ) ≤ 2 * 1 := by
      have h1 : Real.exp (-Λ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hker_le : smoothLogKernel Λ ζ ≤ (1 / 2 : ℝ) * Real.log 2 := by
      rw [smoothLogKernel]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.log_le_log (add_pos hsq_pos hexp_pos) (by linarith)
    have hneg_log : -Real.log ‖ζ‖ = |Real.log ‖ζ‖| :=
      (abs_of_nonpos (Real.log_nonpos hnorm_pos.le hlt_one)).symm
    linarith [Real.exp_pos (-Λ)]
  · rw [Set.indicator_of_notMem hmem, add_zero, hdiff_eq]
    have hge : Real.exp (-Λ / 2) ≤ ‖ζ‖ := not_lt.mp (by simpa using hmem)
    have hsq_ge : Real.exp (-Λ) ≤ ‖ζ‖ ^ 2 := by
      calc Real.exp (-Λ) = (Real.exp (-Λ / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ ‖ζ‖ ^ 2 := sq_le_sq' (by linarith [Real.exp_pos (-Λ / 2)]) hge
    have hdiv_le : Real.exp (-2 * Λ) / ‖ζ‖ ^ 2 ≤ Real.exp (-Λ) := by
      calc Real.exp (-2 * Λ) / ‖ζ‖ ^ 2
          ≤ Real.exp (-2 * Λ) / Real.exp (-Λ) :=
            div_le_div_of_nonneg_left hexp_pos.le (Real.exp_pos _) hsq_ge
        _ = Real.exp (-Λ) := by rw [← Real.exp_sub]; ring_nf
    have hlog_le : Real.log (1 + Real.exp (-2 * Λ) / ‖ζ‖ ^ 2) ≤ Real.exp (-Λ) := by
      calc Real.log (1 + Real.exp (-2 * Λ) / ‖ζ‖ ^ 2)
          ≤ (1 + Real.exp (-2 * Λ) / ‖ζ‖ ^ 2) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ = Real.exp (-2 * Λ) / ‖ζ‖ ^ 2 := by ring
        _ ≤ Real.exp (-Λ) := hdiv_le
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)

/-- Uniform `L¹(B₀)` approximation bound between `∫ K_Λ(z - w) dρ(w)` and `logPotential ρ z` for
any compactly supported subprobability measure `ρ` (`ρ Set.univ ≤ 1`). -/
private lemma l1_ball_smoothLogKernel_sub_logPotential_le {ρ : Measure ℂ} {R r₀ Λ : ℝ}
    (hρ_mass : ρ Set.univ ≤ 1) (hρ_supp : ρ (closedBall 0 R)ᶜ = 0) (hΛ : 0 ≤ Λ) :
    ∫ z in closedBall (0 : ℂ) r₀,
        |(∫ w, smoothLogKernel Λ (z - w) ∂ρ) - logPotential ρ z| ≤
      (1 / 2 : ℝ) * Real.exp (-Λ) * volume.real (closedBall (0 : ℂ) r₀) +
        ∫ ζ in ball (0 : ℂ) (Real.exp (-Λ / 2)),
          (|Real.log ‖ζ‖| + (1 / 2 : ℝ) * Real.log 2) := by
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ_mass ENNReal.one_lt_top⟩
  let B₀ : Set ℂ := closedBall (0 : ℂ) r₀
  have hB₀ : IsCompact B₀ := isCompact_closedBall 0 r₀
  have hprod_log := integrable_log_norm_sub_prod ⟨R, hρ_supp⟩ hB₀
  obtain ⟨B_ker, hB_ker⟩ :=
    (isCompact_closedBall (0 : ℂ) (max r₀ 0 + max R 0 + 1)).exists_bound_of_continuousOn
      (continuous_smoothLogKernel Λ).continuousOn
  have hae_R : ∀ᵐ w ∂ρ, w ∈ closedBall (0 : ℂ) R := by rw [ae_iff]; exact hρ_supp
  have hmem_prod : ∀ᵐ p ∂(volume.restrict B₀).prod ρ, p ∈ B₀ ×ˢ closedBall (0 : ℂ) R := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_closedBall.prod measurableSet_closedBall)]
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    filter_upwards [hae_R] with w hw
    exact ⟨hz, hw⟩
  have : IsFiniteMeasure (volume.restrict B₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB₀.measure_lt_top⟩
  have hprod_ker : Integrable (fun p : ℂ × ℂ ↦ smoothLogKernel Λ (p.1 - p.2))
      ((volume.restrict B₀).prod ρ) := by
    refine Integrable.of_bound ((continuous_smoothLogKernel Λ).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable B_ker ?_
    filter_upwards [hmem_prod] with p ⟨hz, hw⟩
    refine hB_ker (p.1 - p.2) ?_
    rw [mem_closedBall_zero_iff]
    have hz_n : ‖p.1‖ ≤ max r₀ 0 := (mem_closedBall_zero_iff.mp hz).trans (le_max_left _ _)
    have hw_n : ‖p.2‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hw).trans (le_max_left _ _)
    linarith [norm_sub_le p.1 p.2]
  have hprod_diff : Integrable (fun p : ℂ × ℂ ↦
      |smoothLogKernel Λ (p.1 - p.2) - Real.log ‖p.1 - p.2‖|)
      ((volume.restrict B₀).prod ρ) :=
    (hprod_ker.sub hprod_log).abs
  have hint_ker_z : ∀ z ∈ B₀, Integrable (fun w ↦ smoothLogKernel Λ (z - w)) ρ := fun z hz ↦ by
    refine Integrable.of_bound ((continuous_smoothLogKernel Λ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable B_ker ?_
    filter_upwards [hae_R] with w hw
    refine hB_ker (z - w) ?_
    rw [mem_closedBall_zero_iff]
    have hz_n : ‖z‖ ≤ max r₀ 0 := (mem_closedBall_zero_iff.mp hz).trans (le_max_left _ _)
    have hw_n : ‖w‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hw).trans (le_max_left _ _)
    linarith [norm_sub_le z w]
  have hae_log_z : ∀ᵐ z ∂volume.restrict B₀, Integrable (fun w ↦ Real.log ‖z - w‖) ρ :=
    hprod_log.prod_right_ae
  have hae_le : ∀ᵐ z ∂volume.restrict B₀,
      |(∫ w, smoothLogKernel Λ (z - w) ∂ρ) - logPotential ρ z| ≤
        ∫ w, |smoothLogKernel Λ (z - w) - Real.log ‖z - w‖| ∂ρ := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall, hae_log_z] with z hz hint_log
    rw [logPotential_def, ← integral_sub (hint_ker_z z hz) hint_log, ← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun w ↦ smoothLogKernel Λ (z - w) - Real.log ‖z - w‖)
  let g_err : ℂ → ℝ :=
    (ball (0 : ℂ) (Real.exp (-Λ / 2))).indicator
      (fun w ↦ |Real.log ‖w‖| + (1 / 2 : ℝ) * Real.log 2)
  have hint_ball_err : IntegrableOn (fun w : ℂ ↦ |Real.log ‖w‖| + (1 / 2 : ℝ) * Real.log 2)
      (ball (0 : ℂ) (Real.exp (-Λ / 2))) volume :=
    ((TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact
      (isCompact_closedBall 0 (Real.exp (-Λ / 2)))).mono_set ball_subset_closedBall).abs.add
        (integrableOn_const measure_ball_lt_top.ne)
  have hint_g_err : Integrable g_err volume :=
    hint_ball_err.integrable_indicator measurableSet_ball
  have hslice_le : ∀ w : ℂ,
      ∫ z in B₀, |smoothLogKernel Λ (z - w) - Real.log ‖z - w‖| ≤
        (1 / 2 : ℝ) * Real.exp (-Λ) * volume.real B₀ +
          ∫ ζ in ball (0 : ℂ) (Real.exp (-Λ / 2)),
            (|Real.log ‖ζ‖| + (1 / 2 : ℝ) * Real.log 2) := fun w ↦ by
    have hint_lhs :
        IntegrableOn (fun z ↦ |smoothLogKernel Λ (z - w) - Real.log ‖z - w‖|) B₀ volume := by
      have hm_z : Continuous (fun z ↦ smoothLogKernel Λ (z - w)) :=
        (continuous_smoothLogKernel Λ).comp (continuous_id.sub continuous_const)
      have hlog_z : IntegrableOn (fun z ↦ Real.log ‖z - w‖) B₀ volume := by
        have hcomp := (TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume)
          ).integrableOn_isCompact (hB₀.image (continuous_id.sub continuous_const)
            (f := fun z : ℂ ↦ z - w))
        have hemb := (Homeomorph.subRight w).measurableEmbedding
        have hmp : MeasurePreserving (fun z : ℂ ↦ z - w) volume volume :=
          measurePreserving_sub_right volume w
        have hpre : (fun z ↦ z - w) ⁻¹' ((fun z ↦ z - w) '' B₀) = B₀ :=
          Set.preimage_image_eq B₀ (Homeomorph.subRight w).injective
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage hemb).mpr hcomp
      exact ((hm_z.continuousOn.integrableOn_compact hB₀).sub hlog_z).abs
    have hae_ne_w : ∀ᵐ z ∂volume.restrict B₀, z - w ≠ 0 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      have hset : {z : ℂ | ¬z - w ≠ 0} = {w} := by
        ext z; simp [sub_eq_zero]
      rw [hset]
      exact measure_singleton w
    have hbound_on_B₀ : ∀ᵐ z ∂volume.restrict B₀,
        |smoothLogKernel Λ (z - w) - Real.log ‖z - w‖| ≤
          (1 / 2 : ℝ) * Real.exp (-Λ) + g_err (z - w) := by
      filter_upwards [hae_ne_w] with z hzw
      exact abs_smoothLogKernel_sub_log_le hΛ hzw
    have hint_rhs :
        IntegrableOn (fun z ↦ (1 / 2 : ℝ) * Real.exp (-Λ) + g_err (z - w)) B₀ volume :=
      (integrableOn_const hB₀.measure_lt_top.ne).add (hint_g_err.comp_sub_right w).integrableOn
    have hg_nn : 0 ≤ᵐ[volume] fun z ↦ g_err (z - w) :=
      ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ add_nonneg (abs_nonneg _)
        (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))) _
    calc ∫ z in B₀, |smoothLogKernel Λ (z - w) - Real.log ‖z - w‖|
        ≤ ∫ z in B₀, ((1 / 2 : ℝ) * Real.exp (-Λ) + g_err (z - w)) :=
          integral_mono_ae hint_lhs hint_rhs hbound_on_B₀
      _ = (1 / 2 : ℝ) * Real.exp (-Λ) * volume.real B₀ + ∫ z in B₀, g_err (z - w) := by
          rw [integral_add (integrableOn_const hB₀.measure_lt_top.ne)
            (hint_g_err.comp_sub_right w).integrableOn, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (1 / 2 : ℝ) * Real.exp (-Λ) * volume.real B₀ + ∫ z, g_err (z - w) :=
          add_le_add_right (setIntegral_le_integral (hint_g_err.comp_sub_right w) hg_nn) _
      _ = (1 / 2 : ℝ) * Real.exp (-Λ) * volume.real B₀ +
            ∫ ζ in ball (0 : ℂ) (Real.exp (-Λ / 2)),
              (|Real.log ‖ζ‖| + (1 / 2 : ℝ) * Real.log 2) := by
          rw [integral_sub_right_eq_self g_err w, integral_indicator measurableSet_ball]
  have hint_abs_diff : IntegrableOn
      (fun z ↦ |(∫ w, smoothLogKernel Λ (z - w) ∂ρ) - logPotential ρ z|) B₀ volume :=
    ((hprod_ker.integral_prod_left).sub (hprod_log.integral_prod_left)).abs
  have hρ_real_le : ρ.real Set.univ ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hρ_mass)
  let E_bound : ℝ := (1 / 2 : ℝ) * Real.exp (-Λ) * volume.real B₀ +
    ∫ ζ in ball (0 : ℂ) (Real.exp (-Λ / 2)), (|Real.log ‖ζ‖| + (1 / 2 : ℝ) * Real.log 2)
  have hE_nn : 0 ≤ E_bound := by
    refine add_nonneg (by positivity) (integral_nonneg fun _ ↦ add_nonneg (abs_nonneg _) ?_)
    exact mul_nonneg (by positivity) (Real.log_nonneg one_le_two)
  calc ∫ z in B₀, |(∫ w, smoothLogKernel Λ (z - w) ∂ρ) - logPotential ρ z|
      ≤ ∫ z in B₀, (∫ w, |smoothLogKernel Λ (z - w) - Real.log ‖z - w‖| ∂ρ) :=
        integral_mono_ae hint_abs_diff hprod_diff.integral_prod_left hae_le
    _ = ∫ w, (∫ z in B₀, |smoothLogKernel Λ (z - w) - Real.log ‖z - w‖|) ∂ρ :=
        integral_integral_swap hprod_diff
    _ ≤ ∫ _w, E_bound ∂ρ :=
        integral_mono hprod_diff.integral_prod_right (integrable_const E_bound) hslice_le
    _ = ρ.real Set.univ * E_bound := by rw [integral_const, smul_eq_mul]
    _ ≤ 1 * E_bound := mul_le_mul_of_nonneg_right hρ_real_le hE_nn
    _ = E_bound := one_mul E_bound

/-- The approximation bound in `l1_ball_smoothLogKernel_sub_logPotential_le` tends to `0` as
`Λ → ∞`. -/
private lemma tendsto_smoothLogKernel_error_atTop (r₀ : ℝ) :
    Tendsto (fun Λ : ℝ ↦
      (1 / 2 : ℝ) * Real.exp (-Λ) * volume.real (closedBall (0 : ℂ) r₀) +
        ∫ ζ in ball (0 : ℂ) (Real.exp (-Λ / 2)),
          (|Real.log ‖ζ‖| + (1 / 2 : ℝ) * Real.log 2)) atTop (nhds 0) := by
  have h1 : Tendsto (fun Λ : ℝ ↦
      (1 / 2 : ℝ) * Real.exp (-Λ) * volume.real (closedBall (0 : ℂ) r₀)) atTop (nhds 0) := by
    have hexp : Tendsto (fun Λ : ℝ ↦ Real.exp (-Λ)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using (hexp.const_mul (1 / 2 : ℝ)).mul_const (volume.real (closedBall (0 : ℂ) r₀))
  have h2 : Tendsto (fun Λ : ℝ ↦ ∫ ζ in ball (0 : ℂ) (Real.exp (-Λ / 2)),
      (|Real.log ‖ζ‖| + (1 / 2 : ℝ) * Real.log 2)) atTop (nhds 0) := by
    let f : ℂ → ℝ := (closedBall (0 : ℂ) 1).indicator
      (fun ζ ↦ |Real.log ‖ζ‖| + (1 / 2 : ℝ) * Real.log 2)
    have hf_int : Integrable f volume := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_closedBall
      exact (TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact
        (isCompact_closedBall 0 1)).abs.add (integrableOn_const measure_closedBall_lt_top.ne)
    have hlint_ne_top : (∫⁻ ζ, ENNReal.ofReal (f ζ) ∂volume) ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int]
      · exact ENNReal.ofReal_ne_top
      · exact ae_of_all _ fun ζ ↦ Set.indicator_nonneg (fun _ _ ↦ add_nonneg (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))) ζ
    have hvol_zero : Tendsto (fun Λ : ℝ ↦ volume (ball (0 : ℂ) (Real.exp (-Λ / 2))))
        atTop (nhds 0) := by
      have hrad : Tendsto (fun Λ : ℝ ↦ Real.exp (-Λ / 2)) atTop (nhds 0) := by
        have hlin : Tendsto (fun Λ : ℝ ↦ -Λ / 2) atTop atBot := by
          simpa [neg_div] using tendsto_neg_atTop_atBot.atBot_div_const (two_pos : (0 : ℝ) < 2)
        exact Real.tendsto_exp_atBot.comp hlin
      have hball_vol : ∀ Λ : ℝ, volume (ball (0 : ℂ) (Real.exp (-Λ / 2))) =
          ENNReal.ofReal (Real.exp (-Λ / 2)) ^ 2 * (NNReal.pi : ℝ≥0∞) := fun Λ ↦ by
        rw [Complex.volume_ball]
      simp_rw [hball_vol]
      have hof : Tendsto (fun Λ : ℝ ↦ ENNReal.ofReal (Real.exp (-Λ / 2))) atTop (nhds 0) := by
        have hc : Tendsto (fun Λ : ℝ ↦ ENNReal.ofReal (Real.exp (-Λ / 2))) atTop
            (nhds (ENNReal.ofReal 0)) :=
          (ENNReal.continuous_ofReal.tendsto 0).comp hrad
        simpa [ENNReal.ofReal_zero] using hc
      have hsq : Tendsto (fun Λ : ℝ ↦ ENNReal.ofReal (Real.exp (-Λ / 2)) ^ 2) atTop (nhds 0) := by
        simpa [sq] using ENNReal.Tendsto.mul hof (Or.inr ENNReal.zero_ne_top) hof
          (Or.inr ENNReal.zero_ne_top)
      simpa using ENNReal.Tendsto.mul_const hsq (Or.inr ENNReal.coe_ne_top)
    have hset_lint := tendsto_setLIntegral_zero hlint_ne_top hvol_zero
    have htoReal : Tendsto (fun Λ : ℝ ↦
        (∫⁻ ζ in ball (0 : ℂ) (Real.exp (-Λ / 2)), ENNReal.ofReal (f ζ)).toReal)
        atTop (nhds 0) := by
      have hc : Tendsto (fun Λ : ℝ ↦
          (∫⁻ ζ in ball (0 : ℂ) (Real.exp (-Λ / 2)), ENNReal.ofReal (f ζ)).toReal)
          atTop (nhds (0 : ℝ≥0∞).toReal) :=
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hset_lint
      simpa using hc
    refine htoReal.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
    have hsub : ball (0 : ℂ) (Real.exp (-Λ / 2)) ⊆ closedBall (0 : ℂ) 1 :=
      (ball_subset_closedBall).trans
        (closedBall_subset_closedBall (Real.exp_le_one_iff.mpr (by linarith)))
    have hf_nn : 0 ≤ᵐ[volume.restrict (ball (0 : ℂ) (Real.exp (-Λ / 2)))] f :=
      ae_of_all _ fun ζ ↦ Set.indicator_nonneg (fun _ _ ↦ add_nonneg (abs_nonneg _)
        (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))) ζ
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn hf_nn,
      ENNReal.toReal_ofReal (integral_nonneg fun ζ ↦ Set.indicator_nonneg
        (fun _ _ ↦ add_nonneg (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))) ζ)]
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    exact Set.indicator_of_mem (hsub hζ) _
  simpa using h1.add h2

/-- Lipschitz estimate for the far-field potential `z ↦ ∫ log ‖z - w‖ dσ(w) - c` on
`closedBall 0 r₀` when `σ` is supported outside `closedBall 0 (2 * r₀ + 2)` and has mass `≤ 1`. -/
private lemma lipschitzOnWith_one_far_logPotential {σ : Measure ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hσ_mass : σ Set.univ ≤ 1) (hσ_in : σ (closedBall 0 (2 * r₀ + 2)) = 0)
    (hσ_out : ∃ R, σ (closedBall 0 R)ᶜ = 0) (c : ℝ) :
    LipschitzOnWith 1 (fun z ↦ logPotential σ z - c) (closedBall 0 r₀) := by
  have : IsFiniteMeasure σ := ⟨lt_of_le_of_lt hσ_mass ENNReal.one_lt_top⟩
  obtain ⟨R_out, hR_out⟩ := hσ_out
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right]
  have hz₁_le : ‖z₁‖ ≤ r₀ := mem_closedBall_zero_iff.mp hz₁
  have hz₂_le : ‖z₂‖ ≤ r₀ := mem_closedBall_zero_iff.mp hz₂
  have hae_far : ∀ᵐ w ∂σ, 2 * r₀ + 2 < ‖w‖ ∧ ‖w‖ ≤ max R_out 0 := by
    have h1 : ∀ᵐ w ∂σ, w ∉ closedBall (0 : ℂ) (2 * r₀ + 2) := compl_mem_ae_iff.mpr hσ_in
    have h2 : ∀ᵐ w ∂σ, w ∈ closedBall (0 : ℂ) R_out := by rw [ae_iff]; exact hR_out
    filter_upwards [h1, h2] with w hw1 hw2
    exact ⟨not_le.mp (by simpa [mem_closedBall_zero_iff] using hw1),
      (mem_closedBall_zero_iff.mp hw2).trans (le_max_left _ _)⟩
  have hint_z : ∀ z : ℂ, ‖z‖ ≤ r₀ → Integrable (fun w ↦ Real.log ‖z - w‖) σ := fun z hz ↦ by
    let M : ℝ := max |Real.log (r₀ + 2)| |Real.log (r₀ + max R_out 0 + 1)|
    have hm_meas : Measurable (fun w : ℂ ↦ Real.log ‖z - w‖) := by fun_prop
    refine Integrable.of_bound hm_meas.aestronglyMeasurable M ?_
    filter_upwards [hae_far] with w ⟨hw_gt, hw_le⟩
    have hlow : r₀ + 2 ≤ ‖z - w‖ := by
      have hrev : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
      rw [norm_sub_rev] at hrev
      linarith
    have hhigh : ‖z - w‖ ≤ r₀ + max R_out 0 + 1 := by linarith [norm_sub_le z w]
    have hlog_low : Real.log (r₀ + 2) ≤ Real.log ‖z - w‖ :=
      Real.log_le_log (by linarith) hlow
    have hlog_high : Real.log ‖z - w‖ ≤ Real.log (r₀ + max R_out 0 + 1) :=
      Real.log_le_log (by linarith) hhigh
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (r₀ + 2)),
        le_max_left |Real.log (r₀ + 2)| |Real.log (r₀ + max R_out 0 + 1)|]
    · linarith [le_abs_self (Real.log (r₀ + max R_out 0 + 1)),
        le_max_right |Real.log (r₀ + 2)| |Real.log (r₀ + max R_out 0 + 1)|]
  have hpoint : ∀ᵐ w ∂σ, |Real.log ‖z₁ - w‖ - Real.log ‖z₂ - w‖| ≤ dist z₁ z₂ := by
    filter_upwards [hae_far] with w hw
    have hw_gt : 2 * r₀ + 2 < ‖w‖ := hw.1
    have h1_ge : 1 ≤ ‖z₁ - w‖ := by
      have hrev : ‖w‖ - ‖z₁‖ ≤ ‖w - z₁‖ := norm_sub_norm_le w z₁
      rw [norm_sub_rev] at hrev; linarith
    have h2_ge : 1 ≤ ‖z₂ - w‖ := by
      have hrev : ‖w‖ - ‖z₂‖ ≤ ‖w - z₂‖ := norm_sub_norm_le w z₂
      rw [norm_sub_rev] at hrev; linarith
    have h1_pos : 0 < ‖z₁ - w‖ := zero_lt_one.trans_le h1_ge
    have h2_pos : 0 < ‖z₂ - w‖ := zero_lt_one.trans_le h2_ge
    have hdiff_norm : |‖z₁ - w‖ - ‖z₂ - w‖| ≤ dist z₁ z₂ := by
      simpa [dist_eq_norm, sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z₁ - w) (z₂ - w)
    rw [abs_le]
    constructor
    · have hub : Real.log ‖z₂ - w‖ - Real.log ‖z₁ - w‖ ≤ dist z₁ z₂ := by
        rw [← Real.log_div h2_pos.ne' h1_pos.ne']
        calc Real.log (‖z₂ - w‖ / ‖z₁ - w‖)
            ≤ ‖z₂ - w‖ / ‖z₁ - w‖ - 1 := Real.log_le_sub_one_of_pos (div_pos h2_pos h1_pos)
          _ = (‖z₂ - w‖ - ‖z₁ - w‖) / ‖z₁ - w‖ := by field_simp
          _ ≤ |‖z₁ - w‖ - ‖z₂ - w‖| / 1 := by
              rw [abs_sub_comm]
              exact div_le_div₀ (abs_nonneg _) (le_abs_self _) zero_lt_one h1_ge
          _ ≤ dist z₁ z₂ := by linarith
      linarith
    · rw [← Real.log_div h1_pos.ne' h2_pos.ne']
      calc Real.log (‖z₁ - w‖ / ‖z₂ - w‖)
          ≤ ‖z₁ - w‖ / ‖z₂ - w‖ - 1 := Real.log_le_sub_one_of_pos (div_pos h1_pos h2_pos)
        _ = (‖z₁ - w‖ - ‖z₂ - w‖) / ‖z₂ - w‖ := by field_simp
        _ ≤ |‖z₁ - w‖ - ‖z₂ - w‖| / 1 :=
            div_le_div₀ (abs_nonneg _) (le_abs_self _) zero_lt_one h2_ge
        _ ≤ dist z₁ z₂ := by linarith
  have hσ_real_le : σ.real Set.univ ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hσ_mass)
  rw [logPotential_def, logPotential_def, ← integral_sub (hint_z z₁ hz₁_le) (hint_z z₂ hz₂_le)]
  calc |∫ w, (Real.log ‖z₁ - w‖ - Real.log ‖z₂ - w‖) ∂σ|
      ≤ ∫ w, |Real.log ‖z₁ - w‖ - Real.log ‖z₂ - w‖| ∂σ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun w ↦ Real.log ‖z₁ - w‖ - Real.log ‖z₂ - w‖)
    _ ≤ ∫ _w, dist z₁ z₂ ∂σ :=
        integral_mono_ae ((hint_z z₁ hz₁_le).sub (hint_z z₂ hz₂_le)).abs
          (integrable_const _) hpoint
    _ = σ.real Set.univ * dist z₁ z₂ := by rw [integral_const, smul_eq_mul]
    _ ≤ 1 * dist z₁ z₂ := mul_le_mul_of_nonneg_right hσ_real_le dist_nonneg
    _ = dist z₁ z₂ := one_mul _

/-- Equi-Lipschitz convergence on a dense subset of a compact set `B₀` upgrades to uniform
convergence on `B₀` against a `1`-Lipschitz limit function. -/
private lemma exists_lipschitzOnWith_tendstoUniformlyOn_of_dense {f : ℕ → ℂ → ℝ} {B₀ D : Set ℂ}
    (hB₀ : IsCompact B₀) (hDB₀ : D ⊆ B₀) (hdense : B₀ ⊆ closure D)
    (hlip : ∀ n, LipschitzOnWith 1 (f n) B₀)
    (hconv : ∀ z ∈ D, ∃ l : ℝ, Tendsto (fun n ↦ f n z) atTop (nhds l)) :
    ∃ h₀ : ℂ → ℝ, ContinuousOn h₀ B₀ ∧ TendstoUniformlyOn f h₀ atTop B₀ := by
  have hcauchy_B₀ : ∀ z ∈ B₀, CauchySeq (fun n ↦ f n z) := fun z hz ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨w, hwD, hzw⟩ := Metric.mem_closure_iff.mp (hdense hz) (ε / 3) (by positivity)
    obtain ⟨l, hl⟩ := hconv w hwD
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have h1 : dist (f n z) (f n w) ≤ dist z w := by
      simpa using (hlip n).dist_le_mul z hz w (hDB₀ hwD)
    have h2 : dist (f m w) (f m z) ≤ dist w z := by
      simpa using (hlip m).dist_le_mul w (hDB₀ hwD) z hz
    have h3 : dist (f n w) (f m w) < ε / 3 := hN n hn m hm
    calc dist (f n z) (f m z)
        ≤ dist (f n z) (f n w) + dist (f n w) (f m z) := dist_triangle _ _ _
      _ ≤ dist (f n z) (f n w) + (dist (f n w) (f m w) + dist (f m w) (f m z)) := by
          gcongr; exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by rw [dist_comm w z] at h2; linarith
      _ = ε := by ring
  let h₀ : ℂ → ℝ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ B₀, Tendsto (fun n ↦ f n z) atTop (nhds (h₀ z)) := fun z hz ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy_B₀ z hz))
  have hlip_h₀ : LipschitzOnWith 1 h₀ B₀ := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [NNReal.coe_one, one_mul]
    exact le_of_tendsto ((hpoint z₁ hz₁).dist (hpoint z₂ hz₂))
      (Eventually.of_forall fun n ↦ by simpa using (hlip n).dist_le_mul z₁ hz₁ z₂ hz₂)
  refine ⟨h₀, hlip_h₀.continuousOn, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨t, ht_sub, ht_cov⟩ := hB₀.elim_nhds_subcover (fun x ↦ ball x (ε / 3))
    fun x _ ↦ ball_mem_nhds x (by positivity)
  have hall : ∀ᶠ n in atTop, ∀ w ∈ t, dist (h₀ w) (f n w) < ε / 3 := by
    rw [eventually_all_finset]
    intro w hw
    filter_upwards [Metric.tendsto_nhds.mp (hpoint w (ht_sub w hw)) (ε / 3) (by positivity)]
      with n hn
    rwa [dist_comm]
  filter_upwards [hall] with n hn z hz
  obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (ht_cov hz)
  have hwB₀ : w ∈ B₀ := ht_sub w hwt
  have h1 : dist (h₀ z) (h₀ w) ≤ dist z w := by simpa using hlip_h₀.dist_le_mul z hz w hwB₀
  have h2 : dist (f n w) (f n z) ≤ dist w z := by simpa using (hlip n).dist_le_mul w hwB₀ z hz
  have h3 : dist (h₀ w) (f n w) < ε / 3 := hn w hwt
  have hzw' : dist z w < ε / 3 := by simpa [mem_ball] using hzw
  calc dist (h₀ z) (f n z)
      ≤ dist (h₀ z) (h₀ w) + dist (h₀ w) (f n z) := dist_triangle _ _ _
    _ ≤ dist (h₀ z) (h₀ w) + (dist (h₀ w) (f n w) + dist (f n w) (f n z)) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by rw [dist_comm w z] at h2; linarith
    _ = ε := by ring

/-! ### 3. Main `L¹_loc` convergence and vague convergence theorems -/

/-- **Shifted Logarithmic Potential `L¹_loc(ℂ)` Convergence Theorem**: if `(μ n)` is a sequence of
compactly supported Borel probability measures on `ℂ`, `(c n)` is a sequence of real constants, and
`logPotential (μ n) z - c n → v z` for Lebesgue-almost every `z : ℂ` with `v` locally integrable on
`ℂ`, then `fun z ↦ logPotential (μ n) z - c n` converges to `v` in `L¹_loc(ℂ)`. -/
theorem tendstoL1Loc_shifted_logPotential {μ : ℕ → Measure ℂ} {c : ℕ → ℝ} {v : ℂ → ℝ}
    (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hsupp : ∀ n, ∃ R, μ n (closedBall 0 R)ᶜ = 0)
    (hv_loc : LocallyIntegrable v volume)
    (hae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ logPotential (μ n) z - c n) atTop (nhds (v z))) :
    TendstoL1Loc (fun n z ↦ logPotential (μ n) z - c n) v := by
  let u : ℕ → ℂ → ℝ := fun n z ↦ logPotential (μ n) z - c n
  have hu_loc : ∀ n, LocallyIntegrable (u n) volume := fun n ↦ by
    have := hprob n
    exact (locallyIntegrable_logPotential (hsupp n)).sub (locallyIntegrable_const (c n))
  refine ⟨hu_loc, hv_loc, fun K hK ↦ ?_⟩
  obtain ⟨r_raw, hrK⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let r₀ : ℝ := max r_raw 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B₀ : Set ℂ := closedBall (0 : ℂ) r₀
  have hKB₀ : K ⊆ B₀ := hrK.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hB₀_comp : IsCompact B₀ := isCompact_closedBall 0 r₀
  suffices hball : Tendsto (fun n ↦ ∫ z in B₀, |u n z - v z|) atTop (nhds 0) by
    refine squeeze_zero (fun _ ↦ setIntegral_nonneg hK.measurableSet fun _ _ ↦ abs_nonneg _)
      (fun n ↦ ?_) hball
    exact setIntegral_mono_set
      (((hu_loc n).integrableOn_isCompact hB₀_comp).sub
        (hv_loc.integrableOn_isCompact hB₀_comp)).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ fun _ hx ↦ hKB₀ hx)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let B_big : Set ℂ := closedBall (0 : ℂ) (2 * r₀ + 3)
  have hB_big_comp : IsCompact B_big := isCompact_closedBall 0 (2 * r₀ + 3)
  let ν₀ : ℕ → Measure ℂ := fun k ↦ (μ (ns k)).restrict B_big
  have hν₀_mass : ∀ k, ν₀ k Set.univ ≤ 1 := fun k ↦ by
    have := hprob (ns k)
    calc ν₀ k Set.univ = μ (ns k) B_big := Measure.restrict_apply_univ _
      _ ≤ μ (ns k) Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  obtain ⟨ν, φ, hν_reg, hν_fin, hν_mass, hφ_mono, hvague_ν⟩ :=
    MeasureTheory.exists_subseq_vague_tendsto ν₀ ENNReal.one_ne_top hν₀_mass
  have hν_supp_B_big : ν B_bigᶜ = 0 := by
    rw [← nonpos_iff_eq_zero, hB_big_comp.isClosed.isOpen_compl.measure_eq_iSup_isCompact]
    refine iSup₂_le fun L hL_sub ↦ iSup_le fun hL_comp ↦ ?_
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      hL_comp hB_big_comp.isClosed.isOpen_compl hL_sub
    let f : C_c(ℂ, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
    have hf_ν₀_zero : ∀ k, ∫ w, f w ∂(ν₀ (φ k)) = 0 := fun k ↦ by
      refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hg3 hmem hw
    have hf_ν_zero : ∫ w, f w ∂ν = 0 :=
      tendsto_nhds_unique (hvague_ν f) (tendsto_const_nhds.congr fun k ↦ (hf_ν₀_zero k).symm)
    have hL_real : ν.real L ≤ 0 := by
      rw [← hf_ν_zero, ← integral_indicator_one hL_comp.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hL_comp.measurableSet)
        f.integrable fun w ↦ ?_
      by_cases hw : w ∈ L
      · rw [Set.indicator_of_mem hw, Pi.one_apply]
        exact (hg1 hw).ge
      · rw [Set.indicator_of_notMem hw]
        exact (hg4 w).1
    have hL_zero : ν.real L = 0 := le_antisymm hL_real measureReal_nonneg
    have hL0 : ν L = 0 := by
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff, hL_comp.measure_lt_top.ne] using hL_zero
    exact hL0.le
  have hnear_L1 : Tendsto (fun k ↦ ∫ z in B₀,
      |logPotential (ν₀ (φ k)) z - logPotential ν z|) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Λ, hΛ_ge0, hΛ_err⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧
        (1 / 2 : ℝ) * Real.exp (-Λ) * volume.real B₀ +
          ∫ ζ in ball (0 : ℂ) (Real.exp (-Λ / 2)),
            (|Real.log ‖ζ‖| + (1 / 2 : ℝ) * Real.log 2) < ε / 3 := by
      have hlim := Metric.tendsto_atTop.mp (tendsto_smoothLogKernel_error_atTop r₀)
        (ε / 3) (by positivity)
      obtain ⟨Λ₀, hΛ₀⟩ := hlim
      refine ⟨max Λ₀ 0, le_max_right _ _, ?_⟩
      have hdist := hΛ₀ (max Λ₀ 0) (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hdist
      · exact hdist
      · refine add_nonneg (by positivity) (integral_nonneg fun _ ↦ add_nonneg (abs_nonneg _) ?_)
        exact mul_nonneg (by positivity) (Real.log_nonneg one_le_two)
    obtain ⟨g_cut, hg_cut1, hg_cut2, -, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      hB_big_comp isOpen_univ (subset_univ B_big)
    let χ : C_c(ℂ, ℝ) := ⟨g_cut, hasCompactSupport_def.mpr hg_cut2⟩
    let F_reg : (Measure ℂ) → ℂ → ℝ := fun ρ z ↦ ∫ w, smoothLogKernel Λ (z - w) ∂ρ
    have hK_unif : UniformContinuousOn (smoothLogKernel Λ)
        (closedBall (0 : ℂ) (r₀ + (2 * r₀ + 3) + 1)) :=
      (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
        (continuous_smoothLogKernel Λ).continuousOn
    have hF_equi : EquicontinuousOn (fun k ↦ F_reg (ν₀ (φ k))) B₀ := by
      intro z₀ hz₀
      rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
      intro η hη
      have hη' : 0 < η / 2 := half_pos hη
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hK_unif (η / 2) hη'
      rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨ball z₀ δ, Metric.ball_mem_nhds z₀ hδ_pos, fun z ⟨hz_ball, hzB₀⟩ k ↦ ?_⟩
      have hdist : dist z z₀ < δ := mem_ball.mp hz_ball
      have : IsFiniteMeasure (ν₀ (φ k)) := ⟨lt_of_le_of_lt (hν₀_mass (φ k)) ENNReal.one_lt_top⟩
      have hsupp_k : ν₀ (φ k) B_bigᶜ = 0 := by
        simp [ν₀, Measure.restrict_apply hB_big_comp.isClosed.isOpen_compl.measurableSet]
      have hae_B_big : ∀ᵐ w ∂ν₀ (φ k), w ∈ B_big := by rw [ae_iff]; exact hsupp_k
      obtain ⟨B_bd, hB_bd⟩ := (isCompact_closedBall (0 : ℂ) (r₀ + (2 * r₀ + 3) + 1))
        |>.exists_bound_of_continuousOn (continuous_smoothLogKernel Λ).continuousOn
      have hint_pt : ∀ ζ ∈ B₀, Integrable (fun w ↦ smoothLogKernel Λ (ζ - w)) (ν₀ (φ k)) :=
        fun ζ _ ↦ by
          refine Integrable.of_bound ((continuous_smoothLogKernel Λ).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable B_bd ?_
          filter_upwards [hae_B_big] with w hw
          refine hB_bd (ζ - w) ?_
          rw [mem_closedBall_zero_iff]
          linarith [norm_sub_le ζ w, mem_closedBall_zero_iff.mp (by assumption : ζ ∈ B₀),
            mem_closedBall_zero_iff.mp hw]
      rw [Set.mem_ofPred_eq]
      dsimp only [F_reg]
      rw [Real.dist_eq]
      rw [← integral_sub (hint_pt z₀ hz₀) (hint_pt z hzB₀)]
      have hmass_real : (ν₀ (φ k)).real Set.univ ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν₀_mass (φ k))
      calc |∫ w, (smoothLogKernel Λ (z₀ - w) - smoothLogKernel Λ (z - w)) ∂ν₀ (φ k)|
          ≤ (η / 2) * (ν₀ (φ k)).real Set.univ := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le_const ?_
            filter_upwards [hae_B_big] with w hw
            rw [Real.norm_eq_abs]
            have hz₀w : z₀ - w ∈ closedBall (0 : ℂ) (r₀ + (2 * r₀ + 3) + 1) := by
              rw [mem_closedBall_zero_iff]
              linarith [norm_sub_le z₀ w, mem_closedBall_zero_iff.mp hz₀,
                mem_closedBall_zero_iff.mp hw]
            have hzw : z - w ∈ closedBall (0 : ℂ) (r₀ + (2 * r₀ + 3) + 1) := by
              rw [mem_closedBall_zero_iff]
              linarith [norm_sub_le z w, mem_closedBall_zero_iff.mp hzB₀,
                mem_closedBall_zero_iff.mp hw]
            have hd_zw : dist (z₀ - w) (z - w) < δ := by
              rw [dist_eq_norm, sub_sub_sub_cancel_right, norm_sub_rev]
              simpa [dist_eq_norm] using hdist
            exact (by simpa [Real.dist_eq] using hδ (z₀ - w) hz₀w (z - w) hzw hd_zw : _ < _).le
        _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left hmass_real hη'.le
        _ < η := by linarith
    have hF_point : ∀ z ∈ B₀, Tendsto (fun k ↦ F_reg (ν₀ (φ k)) z) atTop (nhds (F_reg ν z)) :=
      fun z _ ↦ by
        let gz : C_c(ℂ, ℝ) :=
          ⟨⟨fun w ↦ smoothLogKernel Λ (z - w) * χ w,
              ((continuous_smoothLogKernel Λ).comp
                (continuous_const.sub continuous_id)).mul χ.continuous⟩,
            χ.hasCompactSupport.mul_left⟩
        have heq_k : ∀ k, F_reg (ν₀ (φ k)) z = ∫ w, gz w ∂(ν₀ (φ k)) := fun k ↦ by
          refine setIntegral_congr_fun hB_big_comp.measurableSet fun w hw ↦ ?_
          change smoothLogKernel Λ (z - w) = smoothLogKernel Λ (z - w) * g_cut w
          rw [hg_cut1 hw, Pi.one_apply, mul_one]
        have heq_ν : F_reg ν z = ∫ w, gz w ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [show ∀ᵐ w ∂ν, w ∈ B_big by rw [ae_iff]; exact hν_supp_B_big]
            with w hw
          change smoothLogKernel Λ (z - w) = smoothLogKernel Λ (z - w) * g_cut w
          rw [hg_cut1 hw, Pi.one_apply, mul_one]
        simpa only [heq_k, heq_ν] using hvague_ν gz
    have hF_unif : TendstoUniformlyOn (fun k ↦ F_reg (ν₀ (φ k))) (F_reg ν) atTop B₀ :=
      EquicontinuousOn.tendstoUniformlyOn_of_tendsto hF_equi hB₀_comp hF_point
    have hvol_pos : 0 < volume.real B₀ + 1 := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hF_unif
      ((ε / 3) / (volume.real B₀ + 1)) (by positivity)).exists_forall_of_atTop
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg hB₀_comp.measurableSet fun _ _ ↦ abs_nonneg _)]
    have hsupp_k : ν₀ (φ k) B_bigᶜ = 0 := by
      simp [ν₀, Measure.restrict_apply hB_big_comp.isClosed.isOpen_compl.measurableSet]
    have herr_k :=
      l1_ball_smoothLogKernel_sub_logPotential_le (r₀ := r₀) (hν₀_mass (φ k)) hsupp_k hΛ_ge0
    have herr_ν :=
      l1_ball_smoothLogKernel_sub_logPotential_le (r₀ := r₀) hν_mass hν_supp_B_big hΛ_ge0
    have : IsFiniteMeasure (ν₀ (φ k)) := ⟨lt_of_le_of_lt (hν₀_mass (φ k)) ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (volume.restrict B₀) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hB₀_comp.measure_lt_top⟩
    have hint_F : ∀ ρ : Measure ℂ, IsFiniteMeasure ρ → ρ B_bigᶜ = 0 →
        IntegrableOn (F_reg ρ) B₀ volume := fun ρ _ hρ_s ↦ by
      obtain ⟨B_bd, hB_bd⟩ := (isCompact_closedBall (0 : ℂ) (r₀ + (2 * r₀ + 3) + 1))
        |>.exists_bound_of_continuousOn (continuous_smoothLogKernel Λ).continuousOn
      have hmem_p : ∀ᵐ p ∂(volume.restrict B₀).prod ρ, p ∈ B₀ ×ˢ B_big := by
        rw [Measure.ae_prod_mem_iff_ae_ae_mem
          (measurableSet_closedBall.prod measurableSet_closedBall)]
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        filter_upwards [show ∀ᵐ w ∂ρ, w ∈ B_big by rw [ae_iff]; exact hρ_s] with w hw
        exact ⟨hz, hw⟩
      have hp_int : Integrable (fun p : ℂ × ℂ ↦ smoothLogKernel Λ (p.1 - p.2))
          ((volume.restrict B₀).prod ρ) := by
        refine Integrable.of_bound ((continuous_smoothLogKernel Λ).comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable B_bd ?_
        filter_upwards [hmem_p] with p ⟨hz, hw⟩
        refine hB_bd (p.1 - p.2) ?_
        rw [mem_closedBall_zero_iff]
        linarith [norm_sub_le p.1 p.2, mem_closedBall_zero_iff.mp hz,
          mem_closedBall_zero_iff.mp hw]
      exact hp_int.integral_prod_left
    have hint_Fk := hint_F (ν₀ (φ k)) inferInstance hsupp_k
    have hint_Fν := hint_F ν hν_fin hν_supp_B_big
    have hint_Lk : IntegrableOn (logPotential (ν₀ (φ k))) B₀ volume :=
      (locallyIntegrable_logPotential ⟨2 * r₀ + 3, hsupp_k⟩).integrableOn_isCompact hB₀_comp
    have hint_Lν : IntegrableOn (logPotential ν) B₀ volume :=
      (locallyIntegrable_logPotential ⟨2 * r₀ + 3, hν_supp_B_big⟩).integrableOn_isCompact hB₀_comp
    have hmid_le : ∫ z in B₀, |F_reg (ν₀ (φ k)) z - F_reg ν z| < ε / 3 := by
      calc ∫ z in B₀, |F_reg (ν₀ (φ k)) z - F_reg ν z|
          ≤ ∫ _z in B₀, ((ε / 3) / (volume.real B₀ + 1)) := by
            refine setIntegral_mono_on (hint_Fk.sub hint_Fν).abs
              (integrableOn_const hB₀_comp.measure_lt_top.ne) hB₀_comp.measurableSet fun z hz ↦ ?_
            rw [abs_sub_comm]
            exact (by simpa [Real.dist_eq] using hN k hk z hz : _ < _).le
        _ = volume.real B₀ * ((ε / 3) / (volume.real B₀ + 1)) := by
            rw [setIntegral_const, smul_eq_mul]
        _ < (volume.real B₀ + 1) * ((ε / 3) / (volume.real B₀ + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        _ = ε / 3 := mul_div_cancel₀ _ hvol_pos.ne'
    have htri_int : ∫ z in B₀, |logPotential (ν₀ (φ k)) z - logPotential ν z| ≤
        (∫ z in B₀, |F_reg (ν₀ (φ k)) z - logPotential (ν₀ (φ k)) z|) +
          ((∫ z in B₀, |F_reg (ν₀ (φ k)) z - F_reg ν z|) +
            ∫ z in B₀, |F_reg ν z - logPotential ν z|) := by
      have hI1 : IntegrableOn (fun z ↦ |F_reg (ν₀ (φ k)) z - logPotential (ν₀ (φ k)) z|)
          B₀ volume := (hint_Fk.sub hint_Lk).abs
      have hI2 : IntegrableOn (fun z ↦ |F_reg (ν₀ (φ k)) z - F_reg ν z|) B₀ volume :=
        (hint_Fk.sub hint_Fν).abs
      have hI3 : IntegrableOn (fun z ↦ |F_reg ν z - logPotential ν z|) B₀ volume :=
        (hint_Fν.sub hint_Lν).abs
      have hI0 : IntegrableOn (fun z ↦ |logPotential (ν₀ (φ k)) z - logPotential ν z|) B₀ volume :=
        (hint_Lk.sub hint_Lν).abs
      calc ∫ z in B₀, |logPotential (ν₀ (φ k)) z - logPotential ν z|
          ≤ ∫ z in B₀, |F_reg (ν₀ (φ k)) z - logPotential (ν₀ (φ k)) z| +
              (|F_reg (ν₀ (φ k)) z - F_reg ν z| + |F_reg ν z - logPotential ν z|) := by
            refine integral_mono hI0 (hI1.add (hI2.add hI3)) fun z ↦ ?_
            dsimp only
            have h1 : logPotential (ν₀ (φ k)) z - logPotential ν z =
                (logPotential (ν₀ (φ k)) z - F_reg (ν₀ (φ k)) z) +
                  ((F_reg (ν₀ (φ k)) z - F_reg ν z) + (F_reg ν z - logPotential ν z)) := by ring
            rw [abs_sub_comm (F_reg (ν₀ (φ k)) z) (logPotential (ν₀ (φ k)) z)]
            calc |logPotential (ν₀ (φ k)) z - logPotential ν z|
                ≤ |logPotential (ν₀ (φ k)) z - F_reg (ν₀ (φ k)) z| +
                    |(F_reg (ν₀ (φ k)) z - F_reg ν z) + (F_reg ν z - logPotential ν z)| := by
                  rw [h1]; exact abs_add_le _ _
              _ ≤ |logPotential (ν₀ (φ k)) z - F_reg (ν₀ (φ k)) z| +
                    (|F_reg (ν₀ (φ k)) z - F_reg ν z| + |F_reg ν z - logPotential ν z|) := by
                  gcongr; exact abs_add_le _ _
        _ = (∫ z in B₀, |F_reg (ν₀ (φ k)) z - logPotential (ν₀ (φ k)) z|) +
              ∫ z in B₀, (|F_reg (ν₀ (φ k)) z - F_reg ν z| + |F_reg ν z - logPotential ν z|) :=
            integral_add hI1 (hI2.add hI3)
        _ = (∫ z in B₀, |F_reg (ν₀ (φ k)) z - logPotential (ν₀ (φ k)) z|) +
              ((∫ z in B₀, |F_reg (ν₀ (φ k)) z - F_reg ν z|) +
                ∫ z in B₀, |F_reg ν z - logPotential ν z|) := by
            rw [integral_add hI2 hI3]
    linarith
  have hnear_meas : TendstoInMeasure (volume.restrict B₀)
      (fun k ↦ logPotential (ν₀ (φ k))) atTop (logPotential ν) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have hconv : Tendsto (fun k ↦ ENNReal.ofReal
          (∫ z in B₀, |logPotential (ν₀ (φ k)) z - logPotential ν z|)) atTop
          (nhds (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hnear_L1
    rw [ENNReal.ofReal_zero] at hconv
    refine hconv.congr fun k ↦ ?_
    have : IsFiniteMeasure (ν₀ (φ k)) := ⟨lt_of_le_of_lt (hν₀_mass (φ k)) ENNReal.one_lt_top⟩
    have hsupp_k : ν₀ (φ k) B_bigᶜ = 0 := by
      simp [ν₀, Measure.restrict_apply hB_big_comp.isClosed.isOpen_compl.measurableSet]
    have hint_diff : IntegrableOn (fun z ↦ logPotential (ν₀ (φ k)) z - logPotential ν z) B₀
        volume :=
      ((locallyIntegrable_logPotential ⟨2 * r₀ + 3, hsupp_k⟩).integrableOn_isCompact hB₀_comp).sub
        ((locallyIntegrable_logPotential ⟨2 * r₀ + 3, hν_supp_B_big⟩).integrableOn_isCompact
          hB₀_comp)
    rw [ofReal_integral_eq_lintegral_ofReal hint_diff.abs (ae_of_all _ fun _ ↦ abs_nonneg _),
      eLpNorm_one_eq_lintegral_eNorm]
    · refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [Real.eNorm_eq_ofReal_abs]
    · exact hint_diff.aestronglyMeasurable
  obtain ⟨ψ, hψ_mono, hae_near⟩ := hnear_meas.exists_seq_tendsto_ae
  let m : ℕ → ℕ := fun j ↦ ns (φ (ψ j))
  have hm_atTop : Tendsto m atTop atTop :=
    hns.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  let σ : ℕ → Measure ℂ := fun j ↦ (μ (m j)).restrict B_bigᶜ
  have hσ_mass : ∀ j, σ j Set.univ ≤ 1 := fun j ↦ by
    have := hprob (m j)
    calc σ j Set.univ = μ (m j) B_bigᶜ := Measure.restrict_apply_univ _
      _ ≤ μ (m j) Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hσ_in : ∀ j, σ j (closedBall 0 (2 * r₀ + 2)) = 0 := fun j ↦ by
    rw [Measure.restrict_apply measurableSet_closedBall]
    have hdisj : closedBall (0 : ℂ) (2 * r₀ + 2) ∩ B_bigᶜ = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_compl_iff, mem_empty_iff_false,
        iff_false, not_and, Classical.not_not, B_big]
      intro hw; linarith
    simp [hdisj]
  have hσ_out : ∀ j, ∃ R, σ j (closedBall 0 R)ᶜ = 0 := fun j ↦ by
    obtain ⟨R, hR⟩ := hsupp (m j)
    exact ⟨R, le_antisymm ((Measure.restrict_apply_le _ _).trans hR.le) (bot_le)⟩
  have hfar_lip : ∀ j, LipschitzOnWith 1 (fun z ↦ logPotential (σ j) z - c (m j)) B₀ :=
    fun j ↦ lipschitzOnWith_one_far_logPotential hr₀_pos.le (hσ_mass j) (hσ_in j) (hσ_out j)
      (c (m j))
  have hae_split : ∀ j, ∀ᵐ z ∂volume,
      u (m j) z = logPotential (ν₀ (φ (ψ j))) z + (logPotential (σ j) z - c (m j)) := fun j ↦ by
    have := hprob (m j)
    filter_upwards [ae_volume_singleton_eq_zero_and_integrable_log (hsupp (m j))] with z hzh
    have hint := hzh.2
    dsimp only [u, ν₀, σ, m]
    rw [logPotential_def, logPotential_def, logPotential_def,
      ← integral_add_compl hB_big_comp.measurableSet hint]
    ring
  have hae_good : ∀ᵐ z ∂volume.restrict B₀,
      Tendsto (fun j ↦ u (m j) z) atTop (nhds (v z)) ∧
        Tendsto (fun j ↦ logPotential (ν₀ (φ (ψ j))) z) atTop (nhds (logPotential ν z)) ∧
        ∀ j, u (m j) z = logPotential (ν₀ (φ (ψ j))) z + (logPotential (σ j) z - c (m j)) := by
    have hae_u : ∀ᵐ z ∂volume.restrict B₀, Tendsto (fun j ↦ u (m j) z) atTop (nhds (v z)) := by
      filter_upwards [ae_restrict_of_ae hae] with z hz using hz.comp hm_atTop
    have hae_all_split : ∀ᵐ z ∂volume.restrict B₀,
        ∀ j, u (m j) z = logPotential (ν₀ (φ (ψ j))) z + (logPotential (σ j) z - c (m j)) :=
      ae_restrict_of_ae (ae_all_iff.mpr hae_split)
    filter_upwards [hae_u, hae_near, hae_all_split] with z h1 h2 h3 using ⟨h1, h2, h3⟩
  let D : Set ℂ := B₀ ∩ {z : ℂ |
    Tendsto (fun j ↦ u (m j) z) atTop (nhds (v z)) ∧
      Tendsto (fun j ↦ logPotential (ν₀ (φ (ψ j))) z) atTop (nhds (logPotential ν z)) ∧
      ∀ j, u (m j) z = logPotential (ν₀ (φ (ψ j))) z + (logPotential (σ j) z - c (m j))}
  have hD_compl_ball : volume (ball (0 : ℂ) r₀ \ D) = 0 := by
    have hnull : (volume.restrict B₀) Dᶜ = 0 := by
      rw [← mem_ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_closedBall, hae_good] with z hz hg
      exact ⟨hz, hg⟩
    rw [Measure.restrict_apply' measurableSet_closedBall] at hnull
    refine measure_mono_null (fun z ⟨hz_ball, hz_notD⟩ ↦ ?_) hnull
    exact ⟨hz_notD, ball_subset_closedBall hz_ball⟩
  have hB₀_closure_D : B₀ ⊆ closure D := by
    have hball_sub : ball (0 : ℂ) r₀ ⊆ closure D := by
      intro z hz
      rw [Metric.mem_closure_iff]
      intro δ hδ
      let U : Set ℂ := ball z δ ∩ ball 0 r₀
      have hU_open : IsOpen U := isOpen_ball.inter isOpen_ball
      have hzU : z ∈ U := ⟨mem_ball_self hδ, hz⟩
      have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨z, hzU⟩
      have hUD_pos : 0 < volume (U ∩ D) := by
        by_contra! hle
        have hUD_zero : volume (U ∩ D) = 0 := nonpos_iff_eq_zero.mp hle
        have hU_sub : U ⊆ (U ∩ D) ∪ (ball 0 r₀ \ D) := fun w hw ↦ by
          by_cases hwD : w ∈ D
          · exact Or.inl ⟨hw, hwD⟩
          · exact Or.inr ⟨hw.2, hwD⟩
        have hU_zero : volume U = 0 :=
          le_antisymm ((measure_mono hU_sub).trans
            ((measure_union_le _ _).trans_eq (by rw [hUD_zero, hD_compl_ball, add_zero])))
            bot_le
        exact hU_pos.ne' hU_zero
      obtain ⟨w, hwUD⟩ := nonempty_of_measure_ne_zero hUD_pos.ne'
      exact ⟨w, hwUD.2, mem_ball'.mp hwUD.1.1⟩
    calc B₀ = closure (ball (0 : ℂ) r₀) := (closure_ball 0 hr₀_pos.ne').symm
      _ ⊆ closure (closure D) := closure_mono hball_sub
      _ = closure D := closure_closure
  have hfar_conv_D : ∀ z ∈ D, ∃ l : ℝ,
      Tendsto (fun j ↦ logPotential (σ j) z - c (m j)) atTop (nhds l) := by
    rintro z ⟨-, hu_z, hnear_z, hsp_z⟩
    refine ⟨v z - logPotential ν z, ?_⟩
    refine (hu_z.sub hnear_z).congr fun j ↦ ?_
    linarith [hsp_z j]
  obtain ⟨h₀, hh₀_cont, hfar_unif⟩ :=
    exists_lipschitzOnWith_tendstoUniformlyOn_of_dense hB₀_comp inter_subset_left hB₀_closure_D
      hfar_lip hfar_conv_D
  have hv_eq_ae : v =ᵐ[volume.restrict B₀] fun z ↦ logPotential ν z + h₀ z := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall, hae_good] with z hzB₀
      ⟨hu_z, hnear_z, hsp_z⟩
    have hfar_z : Tendsto (fun j ↦ logPotential (σ j) z - c (m j)) atTop (nhds (h₀ z)) :=
      hfar_unif.tendsto_at hzB₀
    have hsum_z : Tendsto (fun j ↦ u (m j) z) atTop (nhds (logPotential ν z + h₀ z)) :=
      (hnear_z.add hfar_z).congr fun j ↦ (hsp_z j).symm
    exact tendsto_nhds_unique hu_z hsum_z
  refine ⟨φ ∘ ψ, ?_⟩
  have hfar_L1 : Tendsto (fun j ↦ ∫ z in B₀,
      |(logPotential (σ j) z - c (m j)) - h₀ z|) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hvol_pos : 0 < volume.real B₀ + 1 := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hfar_unif
      (ε / (volume.real B₀ + 1)) (by positivity)).exists_forall_of_atTop
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg hB₀_comp.measurableSet fun _ _ ↦ abs_nonneg _)]
    have hint_fj : IntegrableOn (fun z ↦ (logPotential (σ j) z - c (m j)) - h₀ z) B₀ volume :=
      ((hfar_lip j).continuousOn.sub hh₀_cont).integrableOn_compact hB₀_comp
    calc ∫ z in B₀, |(logPotential (σ j) z - c (m j)) - h₀ z|
        ≤ ∫ _z in B₀, (ε / (volume.real B₀ + 1)) := by
          refine setIntegral_mono_on hint_fj.abs
            (integrableOn_const hB₀_comp.measure_lt_top.ne) hB₀_comp.measurableSet fun z hz ↦ ?_
          rw [abs_sub_comm]
          have hjz : dist (h₀ z) (logPotential (σ j) z - c (m j)) < ε / (volume.real B₀ + 1) :=
            hN j hj z hz
          rw [Real.dist_eq] at hjz
          exact hjz.le
      _ = volume.real B₀ * (ε / (volume.real B₀ + 1)) := by rw [setIntegral_const, smul_eq_mul]
      _ < (volume.real B₀ + 1) * (ε / (volume.real B₀ + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε := mul_div_cancel₀ _ hvol_pos.ne'
  have hnear_sub : Tendsto (fun j ↦ ∫ z in B₀,
      |logPotential (ν₀ (φ (ψ j))) z - logPotential ν z|) atTop (nhds 0) :=
    hnear_L1.comp hψ_mono.tendsto_atTop
  refine squeeze_zero (fun _ ↦ setIntegral_nonneg hB₀_comp.measurableSet fun _ _ ↦ abs_nonneg _)
    (fun j ↦ ?_) (by simpa using hnear_sub.add hfar_L1)
  have : IsFiniteMeasure (ν₀ (φ (ψ j))) :=
    ⟨lt_of_le_of_lt (hν₀_mass (φ (ψ j))) ENNReal.one_lt_top⟩
  have hsupp_kj : ν₀ (φ (ψ j)) B_bigᶜ = 0 := by
    simp [ν₀, Measure.restrict_apply hB_big_comp.isClosed.isOpen_compl.measurableSet]
  have hint_near : IntegrableOn
      (fun z ↦ |logPotential (ν₀ (φ (ψ j))) z - logPotential ν z|) B₀ volume :=
    (((locallyIntegrable_logPotential ⟨2 * r₀ + 3, hsupp_kj⟩).integrableOn_isCompact hB₀_comp).sub
      ((locallyIntegrable_logPotential ⟨2 * r₀ + 3, hν_supp_B_big⟩).integrableOn_isCompact
        hB₀_comp)).abs
  have hint_far : IntegrableOn
      (fun z ↦ |(logPotential (σ j) z - c (m j)) - h₀ z|) B₀ volume :=
    (((hfar_lip j).continuousOn.sub hh₀_cont).integrableOn_compact hB₀_comp).abs
  rw [← integral_add hint_near hint_far]
  refine integral_mono_ae
    (((hu_loc (m j)).integrableOn_isCompact hB₀_comp).sub
      (hv_loc.integrableOn_isCompact hB₀_comp)).abs
    (hint_near.add hint_far) ?_
  filter_upwards [ae_restrict_of_ae (hae_split j), hv_eq_ae] with z hsp hveq
  dsimp only [Function.comp_apply]
  change |u (m j) z - v z| ≤ _
  rw [hsp, hveq]
  have htri : (logPotential (ν₀ (φ (ψ j))) z + (logPotential (σ j) z - c (m j))) -
      (logPotential ν z + h₀ z) =
      (logPotential (ν₀ (φ (ψ j))) z - logPotential ν z) +
        ((logPotential (σ j) z - c (m j)) - h₀ z) := by ring
  rw [htri]
  exact abs_add_le _ _

/-- **Vague convergence from `L¹_loc` convergence of shifted logarithmic potentials**: if `(μ n)`
is a sequence of compactly supported probability measures on `ℂ` whose shifted logarithmic
potentials `logPotential (μ n) - c n` converge in `L¹_loc(ℂ)` to `v`, and `(2π)⁻¹ Δv = μ_lim`
against all smooth test functions for a locally finite Borel measure `μ_lim`, then
`MeasureTheory.TendstoVaguely μ Filter.atTop μ_lim` and `μ_lim Set.univ ≤ 1`. -/
theorem tendstoVaguely_of_tendstoL1Loc_shifted_logPotential {μ : ℕ → Measure ℂ} {c : ℕ → ℝ}
    {v : ℂ → ℝ} {μ_lim : Measure ℂ} [IsLocallyFiniteMeasure μ_lim]
    (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hsupp : ∀ n, ∃ R, μ n (closedBall 0 R)ᶜ = 0)
    (hl1 : TendstoL1Loc (fun n z ↦ logPotential (μ n) z - c n) v)
    (hriesz : ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      (2 * Real.pi)⁻¹ * ∫ z, v z * Δ (φ : ℂ → ℝ) z = ∫ z, φ z ∂μ_lim) :
    MeasureTheory.TendstoVaguely μ Filter.atTop μ_lim ∧ μ_lim Set.univ ≤ 1 := by
  have hμ_mass : ∀ n, μ n Set.univ ≤ 1 := fun n ↦ by
    have := hprob n
    exact le_of_eq measure_univ
  have htest : ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      Tendsto (fun n ↦ ∫ z, φ z ∂(μ n)) atTop (nhds (∫ z, φ z ∂μ_lim)) := fun φ ↦ by
    have hlim := tendsto_integral_laplacian_of_tendstoL1Loc hl1 φ
    rw [hriesz φ] at hlim
    refine hlim.congr fun n ↦ ?_
    have := hprob n
    exact integral_logPotential_sub_const_mul_laplacian (hsupp n) φ (c n)
  have hlim_mass : μ_lim Set.univ ≤ 1 := by
    have hball_le : ∀ j : ℕ, μ_lim (closedBall (0 : ℂ) j) ≤ 1 := fun j ↦ by
      obtain ⟨χ, hχ01, hχ1, -⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
        (Ω := (⊤ : Opens ℂ)) (isCompact_closedBall (0 : ℂ) j) isOpen_univ
        (subset_univ _) (subset_univ _)
      have hind_int : Integrable ((closedBall (0 : ℂ) j).indicator (1 : ℂ → ℝ)) μ_lim :=
        (integrableOn_const
          (isCompact_closedBall (0 : ℂ) j).measure_lt_top.ne).integrable_indicator
            measurableSet_closedBall
      have hφ_int : Integrable (χ : ℂ → ℝ) μ_lim :=
        χ.contDiff.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
      have hK_le : μ_lim.real (closedBall (0 : ℂ) j) ≤ ∫ z, χ z ∂μ_lim := by
        rw [← integral_indicator_one measurableSet_closedBall]
        refine integral_mono hind_int hφ_int fun z ↦ ?_
        by_cases hz : z ∈ closedBall (0 : ℂ) j
        · rw [Set.indicator_of_mem hz, Pi.one_apply, hχ1.self_of_nhdsSet z hz]
        · rw [Set.indicator_of_notMem hz]
          exact (hχ01 z).1
      have hint_le : ∫ z, χ z ∂μ_lim ≤ 1 := by
        refine le_of_tendsto' (htest χ) fun n ↦ ?_
        have := hprob n
        calc ∫ z, χ z ∂(μ n)
            ≤ ∫ _z, (1 : ℝ) ∂(μ n) :=
              integral_mono
                (χ.contDiff.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport)
                (integrable_const 1) fun z ↦ (hχ01 z).2
          _ = 1 := by simp
      calc μ_lim (closedBall (0 : ℂ) j)
          = ENNReal.ofReal (μ_lim.real (closedBall (0 : ℂ) j)) :=
            (ENNReal.ofReal_toReal (isCompact_closedBall (0 : ℂ) j).measure_lt_top.ne).symm
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hK_le.trans hint_le)
        _ = 1 := ENNReal.ofReal_one
    have hlim : Tendsto (fun j : ℕ ↦ μ_lim (closedBall (0 : ℂ) j)) atTop
        (𝓝 (μ_lim (⋃ j : ℕ, closedBall (0 : ℂ) j))) :=
      tendsto_measure_iUnion_atTop fun _ _ hij ↦
        closedBall_subset_closedBall (Nat.cast_le.mpr hij)
    have hunion : (⋃ j : ℕ, closedBall (0 : ℂ) j) = Set.univ := by
      ext z
      simp only [mem_iUnion, mem_closedBall_zero_iff, mem_univ, iff_true]
      exact exists_nat_ge ‖z‖
    rw [hunion] at hlim
    exact le_of_tendsto' hlim hball_le
  exact ⟨tendstoVaguely_of_tendsto_testFunction ENNReal.one_ne_top hμ_mass hlim_mass htest,
    hlim_mass⟩

/-- **Vague convergence from a.e. convergence of shifted logarithmic potentials**: if `(μ n)` is a
sequence of compactly supported probability measures on `ℂ` such that
`logPotential (μ n) z - c n → v z` Lebesgue almost everywhere with `v` continuous and subharmonic
on `ℂ`, then `MeasureTheory.TendstoVaguely μ Filter.atTop (rieszMeasure v)` and
`rieszMeasure v Set.univ ≤ 1`. -/
theorem tendstoVaguely_of_ae_tendsto_shifted_logPotential {μ : ℕ → Measure ℂ} {c : ℕ → ℝ}
    {v : ℂ → ℝ} (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hsupp : ∀ n, ∃ R, μ n (closedBall 0 R)ᶜ = 0)
    (hv_cont : Continuous v)
    (hv_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Set.univ)
    (hae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ logPotential (μ n) z - c n) atTop (nhds (v z))) :
    MeasureTheory.TendstoVaguely μ Filter.atTop (rieszMeasure v) ∧
      rieszMeasure v Set.univ ≤ 1 := by
  have hl1 := tendstoL1Loc_shifted_logPotential hprob hsupp hv_cont.locallyIntegrable hae
  have hμ := isDistributionalRieszMeasure_rieszMeasure hv_cont hv_psh
  exact tendstoVaguely_of_tendstoL1Loc_shifted_logPotential hprob hsupp hl1 hμ.2.2

end Papers.arxiv_2604_05189
