module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.Defs
public import PaperLib.Probability.LogSobolev.BakryEmery

import PaperLib.Probability.LogSobolev.Entropy
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Bakry--Émery Logarithmic Sobolev Bound for Relative Fisher Information

This module establishes the Bakry--Émery logarithmic Sobolev inequality
$\mathrm{KL}(\mu_U \| \mu_V) \le \frac{1}{2\kappa_V} \mathcal{I}(\mu_U \| \mu_V)$ for strongly
log-concave probability measures on a finite-dimensional real inner product space under standard
Lean axioms, supporting Section 4 (`\label{sec:convlogconc}`, Eq. `(13)`) of `arXiv:2609.18118v1`.

## Main declarations

- `Papers.arxiv_2609_18118.klDiv_le_div_relativeFisherInfo_of_strongConvexOn`: Bakry--Émery
  logarithmic Sobolev bound $\mathrm{KL}(\mu_U \| \mu_V) \le \frac{1}{2\kappa_V}
  \mathcal{I}(\mu_U \| \mu_V)$ for strongly convex potentials $U$ and $V$.

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 4 (`\label{sec:convlogconc}`, Eq. `(13)`, lines 529–538): Bakry--Émery
    logarithmic Sobolev inequality in terms of relative Fisher information.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ContDiff Convolution ENNReal Gradient NNReal InnerProductSpace

namespace Papers.arxiv_2609_18118

section BakryEmeryRelativeFisher

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_unit_ball_cutoff :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x : E, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x : E, ‖x‖ ≤ 1 → χ x = 1) ∧ (∀ x : E, 2 ≤ ‖x‖ → χ x = 0) ∧
      ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ x : E, ‖fderiv ℝ χ x‖ ≤ D₀ := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hbc : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (hbc.continuous_fderiv (by simp)).continuousOn
  refine ⟨b, hbc, b.hasCompactSupport, fun x ↦ ⟨b.nonneg' x, b.le_one⟩,
    fun x hx ↦ b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hx),
    fun x hx ↦ b.zero_of_le_dist (by simpa [dist_zero_left] using hx),
    max D 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · exact (hD x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
      (le_max_left _ _)
  · push Not at hx
    have hev : (b : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds hx)
        fun y hy ↦ b.zero_of_le_dist (by
          have hy' : 2 < ‖y‖ := hy
          simpa [dist_zero_left] using hy'.le)
    rw [hev.fderiv_eq]; simp

private lemma exists_scaled_unit_ball_cutoff :
    ∃ (χ₁ : E → ℝ) (D₀ : ℝ), ContDiff ℝ ∞ χ₁ ∧ HasCompactSupport χ₁ ∧
      (∀ x : E, 0 ≤ χ₁ x ∧ χ₁ x ≤ 1) ∧ (∀ x : E, ‖x‖ ≤ 1 → χ₁ x = 1) ∧
      (∀ x : E, 2 ≤ ‖x‖ → χ₁ x = 0) ∧ 0 ≤ D₀ ∧
      (∀ n : ℕ, ContDiff ℝ ∞ (fun x : E ↦ χ₁ (((n : ℝ) + 1)⁻¹ • x))) ∧
      (∀ n : ℕ, ∀ x : E, fderiv ℝ (fun y : E ↦ χ₁ (((n : ℝ) + 1)⁻¹ • y)) x =
        ((n : ℝ) + 1)⁻¹ • fderiv ℝ χ₁ (((n : ℝ) + 1)⁻¹ • x)) ∧
      (∀ n : ℕ, ∀ x : E,
        ‖fderiv ℝ (fun y : E ↦ χ₁ (((n : ℝ) + 1)⁻¹ • y)) x‖ ≤ ((n : ℝ) + 1)⁻¹ * D₀) := by
  obtain ⟨χ₁, hχ₁c, hχ₁cs, hχ₁01, hχ₁_one, hχ₁_zero, D₀, hD₀, hfd⟩ :=
    exists_unit_ball_cutoff (E := E)
  have hχ_fd (n : ℕ) (x : E) : fderiv ℝ (fun y : E ↦ χ₁ (((n : ℝ) + 1)⁻¹ • y)) x =
      ((n : ℝ) + 1)⁻¹ • fderiv ℝ χ₁ (((n : ℝ) + 1)⁻¹ • x) := by
    have h1 : HasFDerivAt (fun y : E ↦ ((n : ℝ) + 1)⁻¹ • y)
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    change fderiv ℝ (χ₁ ∘ fun y : E ↦ ((n : ℝ) + 1)⁻¹ • y) x = _
    rw [((hχ₁c.differentiable (by simp) _).hasFDerivAt.comp x h1).fderiv]
    ext v; simp
  refine ⟨χ₁, D₀, hχ₁c, hχ₁cs, hχ₁01, hχ₁_one, hχ₁_zero, hD₀,
    fun _ ↦ hχ₁c.comp (contDiff_const.smul contDiff_id), hχ_fd, fun n x ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hχ_fd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le)]
  exact mul_le_mul_of_nonneg_left (hfd _) (inv_nonneg.mpr hnpos.le)

variable [MeasurableSpace E] [BorelSpace E]

private lemma logConcaveMeasure_eq_tilted (V : E → ℝ) :
    logConcaveMeasure V = (volume : Measure E).tilted (fun x ↦ -V x) := by
  rw [logConcaveMeasure_def, Measure.tilted]
  congr 1 with x
  rw [logConcaveDensity_apply, logConcavePartition_def, div_eq_inv_mul]

private lemma locallyLipschitz_log_density_div {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V) :
    LocallyLipschitz (fun x : E ↦ Real.log (logConcaveDensity U x / logConcaveDensity V x)) := by
  have hZU : 0 < logConcavePartition U := hU.logConcavePartition_pos hκ_U
  have hZV : 0 < logConcavePartition V := hV.logConcavePartition_pos hκ_V
  have heq : (fun x : E ↦ Real.log (logConcaveDensity U x / logConcaveDensity V x)) =
      fun x : E ↦ (V x - U x) + Real.log (logConcavePartition V / logConcavePartition U) := by
    ext x
    rw [logConcaveDensity_apply, logConcaveDensity_apply]
    have hdiv : ((logConcavePartition U)⁻¹ * Real.exp (-U x)) /
        ((logConcavePartition V)⁻¹ * Real.exp (-V x)) =
        Real.exp (V x - U x) * (logConcavePartition V / logConcavePartition U) := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]; field_simp [hZU.ne', hZV.ne']
    rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (div_pos hZV hZU).ne', Real.log_exp]
  rw [heq]
  exact ((strongConvexOn_zero.mp (hV.mono hκ_V.le)).locallyLipschitz.sub
    (strongConvexOn_zero.mp (hU.mono hκ_U.le)).locallyLipschitz).add
    (LocallyLipschitz.const _)

private lemma integral_fderiv_normed_shrinking_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (n : ℕ) (x : E),
      ∫ z : E, ‖fderiv ℝ ((ContDiffBump.shrinking (c := (0 : E)) zero_lt_one n).normed volume)
        (x - z)‖ ∂volume ≤ C₀ * ((n : ℝ) + 1) := by
  let b0 : ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one 0
  let C₀ : ℝ := ∫ u : E, ‖fderiv ℝ (b0.normed volume) u‖ ∂volume
  have hb0_int : Integrable (fun u : E ↦ ‖fderiv ℝ (b0.normed volume) u‖) volume :=
    (((b0.contDiff_normed (n := 1)).continuous_fderiv
      (by simp)).norm).integrable_of_hasCompactSupport
      (b0.hasCompactSupport_normed.fderiv (𝕜 := ℝ)).norm
  refine ⟨C₀, integral_nonneg fun _ ↦ norm_nonneg _, fun n x ↦ ?_⟩
  let bn : ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one n
  let k : ℝ := (n : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have h_scale (w : E) :
      bn.normed volume w = (k ^ Module.finrank ℝ E) * b0.normed volume (k • w) := by
    simp only [ContDiffBump.normed_def, bn, b0]
    have hint : ∫ y : E, (ContDiffBump.shrinking (c := (0 : E)) zero_lt_one 0) (k • y) ∂volume =
        k⁻¹ ^ Module.finrank ℝ E *
          ∫ y : E, (ContDiffBump.shrinking (c := (0 : E)) zero_lt_one 0) y ∂volume := by
      simpa [Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), abs_of_pos hk_pos, inv_pow] using
        Measure.integral_comp_smul volume (fun y : E ↦
          (ContDiffBump.shrinking (c := (0 : E)) zero_lt_one 0) y) k
    have heq : (fun y : E ↦ (ContDiffBump.shrinking (c := (0 : E)) zero_lt_one n) y) =
        fun y : E ↦ (ContDiffBump.shrinking (c := (0 : E)) zero_lt_one 0) (k • y) :=
      funext fun y ↦ ContDiffBump.shrinking_apply_eq zero_lt_one n y
    rw [congrFun heq w, heq, hint]
    have hpos : 0 < ∫ y : E, (ContDiffBump.shrinking (c := (0 : E)) zero_lt_one 0) y ∂volume :=
      (ContDiffBump.shrinking zero_lt_one 0).integral_pos
    field_simp [hpos.ne', hk_pos.ne']
    simp [hk_pos.ne']
  have hfd_scale (w : E) :
      fderiv ℝ (bn.normed volume) w =
        (k ^ Module.finrank ℝ E * k) • fderiv ℝ (b0.normed volume) (k • w) := by
    rw [show bn.normed volume = fun y : E ↦ (k ^ Module.finrank ℝ E) * b0.normed volume (k • y)
      from funext h_scale]
    have hb0_diff : DifferentiableAt ℝ (b0.normed volume) (k • w) :=
      (b0.contDiff_normed (n := 1)).differentiable one_ne_zero (k • w)
    have hsm : HasFDerivAt (fun y : E ↦ k • y) (k • ContinuousLinearMap.id ℝ E) w :=
      ((hasFDerivAt_id w).const_smul k).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    change fderiv ℝ
      (fun y : E ↦ (k ^ Module.finrank ℝ E) * (b0.normed volume ∘ fun z : E ↦ k • z) y) w = _
    rw [((hb0_diff.hasFDerivAt.comp w hsm).const_mul (k ^ Module.finrank ℝ E)).fderiv]
    ext v; simp [mul_assoc, mul_comm, mul_left_comm]
  rw [show ∫ z : E, ‖fderiv ℝ (bn.normed volume) (x - z)‖ ∂volume =
      ∫ w : E, ‖fderiv ℝ (bn.normed volume) w‖ ∂volume by
    simpa using integral_sub_left_eq_self (fun w : E ↦ ‖fderiv ℝ (bn.normed volume) w‖) volume x]
  have hnorm_eq : (fun w : E ↦ ‖fderiv ℝ (bn.normed volume) w‖) =
      fun w : E ↦ (k ^ Module.finrank ℝ E * k) * ‖fderiv ℝ (b0.normed volume) (k • w)‖ :=
    funext fun w ↦ by rw [hfd_scale w, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_eq, integral_const_mul]
  have hchg : ∫ w : E, ‖fderiv ℝ (b0.normed volume) (k • w)‖ ∂volume =
      k⁻¹ ^ Module.finrank ℝ E * C₀ := by
    simpa [C₀, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), abs_of_pos hk_pos, inv_pow] using
      Measure.integral_comp_smul volume (fun u : E ↦ ‖fderiv ℝ (b0.normed volume) u‖) k
  rw [hchg]
  refine (show (k ^ Module.finrank ℝ E * k) * (k⁻¹ ^ Module.finrank ℝ E * C₀) = C₀ * k by
    field_simp [hk_pos.ne']
    simp [hk_pos.ne']).le

private lemma tendsto_fderiv_normed_shrinking_convolution {φ : E → ℝ} (hφ_loc : LocallyLipschitz φ)
    {x : E} (hφ_diff : DifferentiableAt ℝ φ x) :
    Tendsto (fun n : ℕ ↦
      fderiv ℝ (((ContDiffBump.shrinking (c := (0 : E)) zero_lt_one n).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x)
      atTop (𝓝 (fderiv ℝ φ x)) := by
  let L : E →L[ℝ] ℝ := fderiv ℝ φ x
  let err : E → ℝ := fun y ↦ φ y - φ x - L (y - x)
  have herr_cont : Continuous err :=
    hφ_loc.continuous.sub continuous_const |>.sub
      (L.continuous.comp (continuous_id.sub continuous_const))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C₀, _, h_all⟩ := integral_fderiv_normed_shrinking_le (E := E)
  let ε' : ℝ := ε / (C₀ + 1)
  have hε' : 0 < ε' := by positivity
  have herr_fd : HasFDerivAt err (0 : E →L[ℝ] ℝ) x := by
    have h1 : HasFDerivAt (fun y : E ↦ φ y - φ x) L x :=
      hφ_diff.hasFDerivAt.sub_const (φ x)
    have h2 : HasFDerivAt (fun y : E ↦ L (y - x)) (L.comp (ContinuousLinearMap.id ℝ E)) x :=
      L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    exact (h1.sub h2).congr_fderiv (by ext v; simp)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (herr_fd.isLittleO.def hε')
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  let bn : ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one n
  let ρn : E → ℝ := bn.normed volume
  have hρn_supp : HasCompactSupport ρn := bn.hasCompactSupport_normed
  have hρn_c : ContDiff ℝ ∞ ρn := bn.contDiff_normed
  have hconv_err : (ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] err) =
      fun y : E ↦
        ((ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y - φ x - L (y - x)) +
          ∫ z : E, ρn z * L z ∂volume := by
    ext y
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, err]
    have hid (z : E) : ρn z * (φ (y - z) - φ x - L (y - z - x)) =
        ρn z * φ (y - z) - (φ x + L (y - x)) * ρn z + ρn z * L z := by
      have hL : L (y - z - x) = L (y - x) - L z := by
        rw [show y - z - x = (y - x) - z by abel, map_sub]
      rw [hL]; ring
    simp_rw [hid]
    have hi1' : Integrable (fun t : E ↦ ρn t * φ (y - t)) volume :=
      hρn_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρn_c.continuous
        (hφ_loc.continuous.locallyIntegrable (μ := volume)) y
    have hi2 : Integrable (fun t : E ↦ (φ x + L (y - x)) * ρn t) volume :=
      (bn.integrable_normed (μ := volume)).const_mul (φ x + L (y - x))
    have hi3 : Integrable (fun t : E ↦ ρn t * L t) volume :=
      (hρn_c.continuous.mul L.continuous).integrable_of_hasCompactSupport (μ := volume)
        hρn_supp.mul_right
    rw [integral_add (f := fun t ↦ ρn t * φ (y - t) - (φ x + L (y - x)) * ρn t)
      (g := fun t ↦ ρn t * L t) (hi1'.sub hi2) hi3,
      integral_sub (f := fun t ↦ ρn t * φ (y - t)) (g := fun t ↦ (φ x + L (y - x)) * ρn t)
        hi1' hi2, integral_const_mul, bn.integral_normed (μ := volume), mul_one]; ring
  have hfd_sub : fderiv ℝ (ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] err) x =
      fderiv ℝ (ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x - L := by
    rw [hconv_err]
    have hd1 := ((hρn_supp.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (n := 1)
      (hρn_c.of_le (by simp))
      (hφ_loc.continuous.locallyIntegrable (μ := volume))).differentiable one_ne_zero) x
    have hd3 : DifferentiableAt ℝ (fun y : E ↦ L (y - x)) x :=
      L.differentiableAt.comp x (differentiableAt_id.sub_const x)
    have hL3 : fderiv ℝ (fun y : E ↦ L (y - x)) x = L := by
      have h2 : HasFDerivAt (fun y : E ↦ L (y - x)) (L.comp (ContinuousLinearMap.id ℝ E)) x :=
        L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
      simpa using h2.fderiv
    rw [fderiv_add_const]
    change fderiv ℝ ((fun y : E ↦ (ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y - φ x) -
      fun y : E ↦ L (y - x)) x = _
    rw [fderiv_sub (hd1.sub_const _) hd3, fderiv_sub_const, hL3]
  rw [dist_eq_norm, ← hfd_sub,
    (hρn_supp.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρn_c.of_le (by simp))
      (herr_cont.locallyIntegrable (μ := volume)) x).fderiv]
  simp only [MeasureTheory.convolution_def]
  have hr_lt : (1 : ℝ) / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
    linarith
  have hbound_pt (t : E) :
      ‖((ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ))
        (fderiv ℝ ρn t)) (err (x - t))‖ ≤
        (ε' * ((1 : ℝ) / ((n : ℝ) + 1))) * ‖fderiv ℝ ρn t‖ := by
    have hnorm_t : ‖((ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ))
        (fderiv ℝ ρn t)) (err (x - t))‖ ≤ |err (x - t)| * ‖fderiv ℝ ρn t‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      rw [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left ((fderiv ℝ ρn t).le_opNorm w)
        (abs_nonneg (err (x - t)))).trans_eq (mul_assoc _ _ _).symm
    refine hnorm_t.trans ?_
    by_cases ht : t ∈ Metric.ball (0 : E) bn.rOut
    · have ht_norm : ‖t‖ ≤ 1 / ((n : ℝ) + 1) := by
        rw [Metric.mem_ball, dist_zero_right, ContDiffBump.rOut_shrinking zero_lt_one n] at ht
        exact ht.le
      have h_err_le : |err (x - t)| ≤ ε' * ‖t‖ := by
        have h := hδ (show dist (x - t) x < δ by
          simpa [dist_eq_norm, norm_neg] using ht_norm.trans_lt hr_lt)
        simpa [err, Real.norm_eq_abs, norm_neg] using h
      exact mul_le_mul_of_nonneg_right
        (h_err_le.trans (mul_le_mul_of_nonneg_left ht_norm hε'.le)) (norm_nonneg _)
    · have hmin : IsMinOn ρn Set.univ t := fun w _ ↦ by
        have hnot : t ∉ Function.support ρn := by
          rwa [bn.support_normed_eq (μ := volume)]
        rw [Function.notMem_support.mp hnot]
        exact bn.nonneg_normed w
      have h0 : fderiv ℝ ρn t = 0 := (hmin.isLocalMin (f := ρn) univ_mem).fderiv_eq_zero
      rw [h0]
      simp only [norm_zero, mul_zero, le_rfl]
  calc ‖∫ t : E, ((ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ))
          (fderiv ℝ ρn t)) (err (x - t)) ∂volume‖
      ≤ ∫ t : E, ‖((ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ))
          (fderiv ℝ ρn t)) (err (x - t))‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ t : E, (ε' * ((1 : ℝ) / ((n : ℝ) + 1))) * ‖fderiv ℝ ρn t‖ ∂volume := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ?_
          (ae_of_all _ hbound_pt)
        exact (((hρn_c.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
          (hρn_supp.fderiv (𝕜 := ℝ)).norm).const_mul _
    _ = (ε' * ((1 : ℝ) / ((n : ℝ) + 1))) * ∫ t : E, ‖fderiv ℝ ρn t‖ ∂volume :=
        integral_const_mul _ _
    _ ≤ (ε' * ((1 : ℝ) / ((n : ℝ) + 1))) * (C₀ * ((n : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hneg : ∫ t : E, ‖fderiv ℝ ρn t‖ ∂volume =
            ∫ z : E, ‖fderiv ℝ ρn (0 - z)‖ ∂volume := by
          simpa using (integral_neg_eq_self (fun t : E ↦ ‖fderiv ℝ ρn t‖) volume).symm
        rw [hneg]
        exact h_all n 0
    _ < ε := by
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [show (ε' * ((1 : ℝ) / ((n : ℝ) + 1))) * (C₀ * ((n : ℝ) + 1)) = ε * (C₀ / (C₀ + 1)) by
          dsimp only [ε']; field_simp [hnpos.ne']]
        have hfrac : C₀ / (C₀ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith

private lemma exists_smooth_approx_of_locallyLipschitz {φ : E → ℝ} (hφ_loc : LocallyLipschitz φ) :
    ∃ ψ : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      (∀ r : ℝ, TendstoUniformlyOn ψ φ atTop (Metric.closedBall (0 : E) r)) ∧
      (∀ r : ℝ, 0 ≤ r →
        ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∀ x : E, ‖x‖ ≤ r → ‖fderiv ℝ (ψ n) x‖ ≤ L) ∧
      (∀ᵐ x : E, Tendsto (fun n ↦ fderiv ℝ (ψ n) x) atTop (𝓝 (fderiv ℝ φ x))) := by
  have hφ_cont : Continuous φ := hφ_loc.continuous
  let ψ (n : ℕ) : E → ℝ :=
    ((ContDiffBump.shrinking (c := (0 : E)) zero_lt_one n).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  refine ⟨ψ, fun n ↦
    (ContDiffBump.shrinking zero_lt_one n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContDiffBump.shrinking zero_lt_one n).contDiff_normed
      hφ_cont.locallyIntegrable,
    fun r ↦ ContDiffBump.tendstoUniformlyOn_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) zero_lt_one
      (((isCompact_closedBall (0 : E) (r + 1)).uniformContinuousOn_of_continuous
        hφ_cont.continuousOn).mono fun y hy ↦ by
        rw [Metric.mem_thickening_iff] at hy
        obtain ⟨z, hz, hzy⟩ := hy
        rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
        calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
          _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
          _ = dist y z + ‖z‖ := by rw [dist_eq_norm]
          _ ≤ 1 + r := by linarith [show dist y z < 1 from hzy, hz]
          _ = r + 1 := by ring)
      hφ_cont.aestronglyMeasurable,
    fun r hr ↦ ?_,
    (hφ_loc.locallyLipschitzOn.ae_differentiableAt_of_mem isOpen_univ).mono fun x hx ↦
      tendsto_fderiv_normed_shrinking_convolution hφ_loc (hx trivial)⟩
  let B : Set E := Metric.closedBall (0 : E) (r + 2)
  have hB : IsCompact B := isCompact_closedBall (0 : E) (r + 2)
  choose K_loc t_loc ht_nhds hK_lip using hφ_loc
  obtain ⟨s, hs⟩ := hB.elim_finite_subcover (fun x : E ↦ interior (t_loc x))
    (fun _ ↦ isOpen_interior)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (ht_nhds x)⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric hB
    (c := fun i : s ↦ interior (t_loc i.1))
    (fun _ ↦ isOpen_interior)
    (fun x hx ↦ by
      have hx' := hs hx
      simp only [Set.mem_iUnion] at hx' ⊢
      obtain ⟨y, hy, hyx⟩ := hx'
      exact ⟨⟨y, hy⟩, hyx⟩)
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hφ_cont.continuousOn
  let M₀ : ℝ := max M 0
  let L_lip : ℝ := max (∑ i ∈ s, (K_loc i : ℝ)) (2 * M₀ / δ)
  have hL_nonneg : 0 ≤ L_lip := le_trans (by positivity) (le_max_right _ _)
  have hL_lip : ∀ x ∈ B, ∀ y ∈ B, |φ x - φ y| ≤ L_lip * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : dist x y < δ
    · obtain ⟨i, hi⟩ := hδ x hx
      have hxi : x ∈ t_loc i.1 := interior_subset (hi (Metric.mem_ball_self hδ_pos))
      have hyi : y ∈ t_loc i.1 := interior_subset (hi (by simpa [dist_comm] using hxy))
      have hlip := (hK_lip i.1).dist_le_mul x hxi y hyi
      rw [Real.dist_eq, dist_eq_norm] at hlip
      have hKi_le : (K_loc i.1 : ℝ) ≤ L_lip :=
        (Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg (K_loc j)) i.2).trans
          (le_max_left _ _)
      exact hlip.trans (mul_le_mul_of_nonneg_right hKi_le (norm_nonneg _))
    · push Not at hxy
      rw [dist_eq_norm] at hxy
      have hxM : |φ x| ≤ M₀ :=
        (by simpa [Real.norm_eq_abs] using hM x hx : |φ x| ≤ M).trans (le_max_left _ _)
      have hyM : |φ y| ≤ M₀ :=
        (by simpa [Real.norm_eq_abs] using hM y hy : |φ y| ≤ M).trans (le_max_left _ _)
      calc |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
        _ ≤ 2 * M₀ := by linarith
        _ = (2 * M₀ / δ) * δ := by field_simp [hδ_pos.ne']
        _ ≤ L_lip * ‖x - y‖ :=
            mul_le_mul (le_max_right _ _) hxy hδ_pos.le hL_nonneg
  refine ⟨L_lip, hL_nonneg, fun n x hx ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hL_nonneg fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hψ_diff : DifferentiableAt ℝ (ψ n) x :=
      (((ContDiffBump.shrinking zero_lt_one n).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (ContDiffBump.shrinking zero_lt_one n).contDiff_normed
        hφ_cont.locallyIntegrable).differentiable one_ne_zero) x
    have hline : HasDerivAt (fun t : ℝ ↦ ψ n (x + t • v)) (fderiv ℝ (ψ n) x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hψ_diff0 : HasFDerivAt (ψ n) (fderiv ℝ (ψ n) x) (x + (0 : ℝ) • v) := by
        simpa using hψ_diff.hasFDerivAt
      simpa [Function.comp_def] using hψ_diff0.comp_hasDerivAt (0 : ℝ) h1
    refine le_of_tendsto (hline.tendsto_slope_zero.norm) ?_
    have hnhds : Metric.ball (0 : ℝ) (1 / ‖v‖) \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (0 : ℝ) (by positivity)) {0}
    filter_upwards [hnhds] with t ht
    have htv : ‖t • v‖ < 1 := by
      have ht1 : |t| < 1 / ‖v‖ := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht.1
      rw [norm_smul, Real.norm_eq_abs]
      exact (lt_div_iff₀ (norm_pos_iff.mpr hv)).mp ht1
    have hdiff_conv : |ψ n (x + t • v) - ψ n x| ≤ L_lip * ‖t • v‖ := by
      dsimp only [ψ]
      rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def, ← integral_sub]
      · simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← mul_sub]
        let bn : ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one n
        rw [← Real.norm_eq_abs]
        calc ‖∫ z : E, bn.normed volume z * (φ (x + t • v - z) - φ (x - z)) ∂volume‖
            ≤ ∫ z : E, ‖bn.normed volume z * (φ (x + t • v - z) - φ (x - z))‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ z : E, bn.normed volume z * (L_lip * ‖t • v‖) ∂volume := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                ((bn.integrable_normed (μ := volume)).mul_const (L_lip * ‖t • v‖))
                (ae_of_all _ fun z ↦ ?_)
              dsimp only
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bn.nonneg_normed z)]
              by_cases hz : z ∈ Metric.ball (0 : E) bn.rOut
              · have hz1 : ‖z‖ ≤ 1 := by
                  rw [Metric.mem_ball, dist_zero_right,
                    ContDiffBump.rOut_shrinking zero_lt_one n] at hz
                  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
                    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
                  linarith
                have hm1 : x + t • v - z ∈ B := by
                  rw [Metric.mem_closedBall, dist_zero_right]
                  calc ‖x + t • v - z‖ ≤ ‖x + t • v‖ + ‖z‖ := norm_sub_le _ _
                    _ ≤ (‖x‖ + ‖t • v‖) + ‖z‖ := add_le_add_left (norm_add_le x (t • v)) ‖z‖
                    _ ≤ r + 2 := by linarith
                have hm2 : x - z ∈ B := by
                  rw [Metric.mem_closedBall, dist_zero_right]
                  calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
                    _ ≤ r + 2 := by linarith
                have hlip := hL_lip _ hm1 _ hm2
                rw [show (x + t • v - z) - (x - z) = t • v by abel] at hlip
                exact mul_le_mul_of_nonneg_left hlip (bn.nonneg_normed z)
              · simp [Function.notMem_support.mp (by rwa [bn.support_normed_eq (μ := volume)])]
          _ = (L_lip : ℝ) * ‖t • v‖ := by
              rw [integral_mul_const, bn.integral_normed (μ := volume), one_mul]
      · exact ((ContDiffBump.shrinking zero_lt_one n).hasCompactSupport_normed
          (μ := volume)).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          ((ContDiffBump.shrinking zero_lt_one n).contDiff_normed (n := 0)).continuous
          (hφ_cont.locallyIntegrable (μ := volume)) _
      · exact ((ContDiffBump.shrinking zero_lt_one n).hasCompactSupport_normed
          (μ := volume)).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          ((ContDiffBump.shrinking zero_lt_one n).contDiff_normed (n := 0)).continuous
          (hφ_cont.locallyIntegrable (μ := volume)) _
    simp only [smul_eq_mul, zero_add, zero_smul, add_zero, norm_mul, Real.norm_eq_abs, abs_inv]
    rw [inv_mul_le_iff₀ (abs_pos.mpr ht.2)]
    calc |ψ n (x + t • v) - ψ n x| ≤ (L_lip : ℝ) * ‖t • v‖ := hdiff_conv
      _ = |t| * ((L_lip : ℝ) * ‖v‖) := by rw [norm_smul, Real.norm_eq_abs]; ring

private lemma abs_mul_log_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr ⟨by linarith [Real.self_sub_one_le_mul_log ha],
      (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    linarith [mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma tendsto_entropy_of_dominated {μ : Measure E} {g : ℕ → E → ℝ} {f b₁ b₂ : E → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (g n) μ) (hb₁ : Integrable b₁ μ) (hb₂ : Integrable b₂ μ)
    (h1 : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ b₁ x) (h2 : ∀ n, ∀ᵐ x ∂μ, ‖g n x * Real.log (g n x)‖ ≤ b₂ x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ μ.entropy (g n)) atTop (𝓝 (μ.entropy f)) := by
  simp_rw [Measure.entropy_def]
  exact (tendsto_integral_of_dominated_convergence b₂
      (fun n ↦ continuous_mul_log.comp_aestronglyMeasurable (hm n)) hb₂ h2
      (ht.mono fun _ hx ↦ continuous_mul_log.continuousAt.tendsto.comp hx)).sub
    (continuous_mul_log.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence b₁ hm hb₁ h1 ht))

private lemma memLp_two_of_poincare_approx {μ : Measure E} [IsProbabilityMeasure μ]
    {κ_U : ℝ} (hκ_U : 0 < κ_U) (hP : μ.PoincareInequality (1 / κ_U))
    (hμ_ac : μ ≪ volume) {φ : E → ℝ} (hφ_loc : LocallyLipschitz φ)
    (hdf : Integrable (fun x : E ↦ ‖fderiv ℝ φ x‖ ^ 2) μ)
    {ψ : ℕ → E → ℝ} (hψ_c : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ_unif : ∀ r : ℝ, TendstoUniformlyOn ψ φ atTop (Metric.closedBall (0 : E) r))
    (hψ_lip : ∀ r : ℝ, 0 ≤ r →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∀ x : E, ‖x‖ ≤ r → ‖fderiv ℝ (ψ n) x‖ ≤ L)
    (hψ_fd_ae : ∀ᵐ x : E, Tendsto (fun n ↦ fderiv ℝ (ψ n) x) atTop (𝓝 (fderiv ℝ φ x))) :
    MemLp φ 2 μ := by
  obtain ⟨k, hkc, hk_id, hk_zero, _⟩ :=
    TauCeti.exists_contDiff_cutoff_id (r := 1) (R := 2) zero_lt_one one_lt_two
  obtain ⟨χ₁, D₀, _, _, hχ₁01, hχ₁_one, hχ₁_zero, _, hχ_c, _, hχ_fd_norm⟩ :=
    exists_scaled_unit_ball_cutoff (E := E)
  obtain ⟨Ck0, hCk⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hkc.continuous.continuousOn
  obtain ⟨Dk0, hDk⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (((hkc.of_le (by decide)).deriv' (n := 0)).continuous).continuousOn
  let Ck : ℝ := max Ck0 1
  let Dk : ℝ := max Dk0 1
  have hCk_all (s : ℝ) : |k s| ≤ Ck := by
    by_cases hs : |s| ≤ 2
    · exact (show |k s| ≤ Ck0 from by simpa [Real.norm_eq_abs] using hCk s (abs_le.mp hs)).trans
        (le_max_left _ _)
    · rw [hk_zero s (le_of_not_ge hs), abs_zero]; positivity
  have hDk_all (s : ℝ) : |deriv k s| ≤ Dk := by
    by_cases hs : |s| ≤ 2
    · exact (show |deriv k s| ≤ Dk0 from by
        simpa [Real.norm_eq_abs] using hDk s (abs_le.mp hs)).trans (le_max_left _ _)
    · have hev : k =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem
          (isOpen_lt continuous_const continuous_abs |>.mem_nhds (not_le.mp hs))
          fun y hy ↦ hk_zero y (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
  let χ_n (n : ℕ) (x : E) : ℝ := χ₁ (((n : ℝ) + 1)⁻¹ • x)
  let h_n (n : ℕ) (x : E) : ℝ := χ_n n x * (((n : ℝ) + 1) * k (φ x / ((n : ℝ) + 1)))
  have hn_meas_all (n : ℕ) : Measurable (h_n n) :=
    ((hχ_c n).continuous.mul (continuous_const.mul
      (hkc.continuous.comp (hφ_loc.continuous.div_const ((n : ℝ) + 1))))).measurable
  have hn_bdd_all (n : ℕ) (x : E) : |h_n n x| ≤ Ck * ((n : ℝ) + 1) := by
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [h_n, χ_n]
    rw [abs_mul, abs_mul, abs_of_nonneg (hχ₁01 (((n : ℝ) + 1)⁻¹ • x)).1, abs_of_pos hR]
    exact (((mul_le_mul_of_nonneg_right (hχ₁01 (((n : ℝ) + 1)⁻¹ • x)).2 (by positivity)).trans_eq
      (one_mul _)).trans (mul_le_mul_of_nonneg_left (hCk_all (φ x / ((n : ℝ) + 1)))
      hR.le)).trans_eq (mul_comm _ _)
  let M_var : ℝ :=
    (1 / κ_U) * ∫ x : E, (2 * (Ck * D₀) ^ 2 + 2 * Dk ^ 2 * ‖fderiv ℝ φ x‖ ^ 2) ∂μ
  have hvar_bdd (n : ℕ) : variance (h_n n) μ ≤ M_var := by
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    obtain ⟨L_lip, _, hL_lip⟩ := hψ_lip (2 * R) (by positivity)
    let fnm (m : ℕ) (x : E) : ℝ := χ_n n x * (R * k (ψ m x / R))
    have hfnm_c (m : ℕ) : ContDiff ℝ ∞ (fnm m) :=
      (hχ_c n).mul (contDiff_const.mul (hkc.comp ((hψ_c m).div_const R)))
    have hfnm_bdd (m : ℕ) (x : E) : |fnm m x| ≤ Ck * R := by
      dsimp only [fnm, χ_n]
      rw [abs_mul, abs_mul, abs_of_nonneg (hχ₁01 (R⁻¹ • x)).1, abs_of_pos hR]
      exact (((mul_le_mul_of_nonneg_right (hχ₁01 (R⁻¹ • x)).2 (by positivity)).trans_eq
        (one_mul _)).trans (mul_le_mul_of_nonneg_left (hCk_all (ψ m x / R)) hR.le)).trans_eq
        (mul_comm _ _)
    have hfd_fnm (m : ℕ) (x : E) :
        fderiv ℝ (fnm m) x =
          (R * k (ψ m x / R)) • fderiv ℝ (χ_n n) x +
            (χ_n n x * deriv k (ψ m x / R)) • fderiv ℝ (ψ m) x := by
      have h1 : HasFDerivAt (fun y : E ↦ R * k (ψ m y / R))
          ((deriv k (ψ m x / R)) • fderiv ℝ (ψ m) x) x := by
        have hk0 : HasFDerivAt (fun y : E ↦ ψ m y / R)
            (R⁻¹ • fderiv ℝ (ψ m) x) x :=
          (((hψ_c m).differentiable (by simp) x).hasFDerivAt.mul_const R⁻¹).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv _ _)
        have hk1 := ((hkc.differentiable (by simp) (ψ m x / R)).hasDerivAt.hasFDerivAt.comp
          x hk0).const_mul R
        refine hk1.congr_fderiv ?_
        ext v; simp; field_simp [hR.ne']
      change fderiv ℝ ((fun y : E ↦ χ₁ (((n : ℝ) + 1)⁻¹ • y)) * fun y : E ↦ R * k (ψ m y / R)) x = _
      rw [(((hχ_c n).differentiable (by simp) x).hasFDerivAt.mul h1).fderiv, add_comm]
      ext v; simp [χ_n, mul_smul]
    have hfd_fnm_norm (m : ℕ) (x : E) :
        ‖fderiv ℝ (fnm m) x‖ ≤ Ck * D₀ + Dk * ‖fderiv ℝ (ψ m) x‖ := by
      rw [hfd_fnm m x]
      calc ‖(R * k (ψ m x / R)) • fderiv ℝ (χ_n n) x +
              (χ_n n x * deriv k (ψ m x / R)) • fderiv ℝ (ψ m) x‖
          ≤ |R * k (ψ m x / R)| * ‖fderiv ℝ (χ_n n) x‖ +
              |χ_n n x * deriv k (ψ m x / R)| * ‖fderiv ℝ (ψ m) x‖ :=
            (norm_add_le _ _).trans (by simp [norm_smul])
        _ ≤ (Ck * R) * (R⁻¹ * D₀) + (1 * Dk) * ‖fderiv ℝ (ψ m) x‖ := by
            rw [abs_mul, abs_mul, abs_of_pos hR, abs_of_nonneg (hχ₁01 _).1]
            exact add_le_add
              (mul_le_mul (by nlinarith [hCk_all (ψ m x / R)]) (hχ_fd_norm n x)
                (norm_nonneg _) (by positivity))
              (mul_le_mul (mul_le_mul (hχ₁01 _).2 (hDk_all _) (abs_nonneg _) zero_le_one)
                le_rfl (norm_nonneg _) (by positivity))
        _ = Ck * D₀ + Dk * ‖fderiv ℝ (ψ m) x‖ := by field_simp [hR.ne']
    have hfnm_var (m : ℕ) :
        variance (fnm m) μ ≤ (1 / κ_U) * ∫ x : E, ‖fderiv ℝ (fnm m) x‖ ^ 2 ∂μ :=
      hP.apply (fnm m) (hfnm_c m)
        (MemLp.of_bound ((hfnm_c m).continuous.aestronglyMeasurable) (Ck * R)
          (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hfnm_bdd m x))
        (MemLp.of_bound (((hfnm_c m).continuous_fderiv (by simp)).norm.aestronglyMeasurable)
          (Ck * D₀ + Dk * L_lip) (ae_of_all _ fun x ↦ by
            by_cases hx : ‖x‖ ≤ 2 * R
            · rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact (hfd_fnm_norm m x).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hL_lip m x hx) (by positivity)))
            · push Not at hx
              have hev : fnm m =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
                Filter.eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds hx)
                  fun y hy ↦ by
                    have hy' : 2 * R < ‖y‖ := hy
                    have hy2 : 2 ≤ ‖R⁻¹ • y‖ := by
                      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
                        inv_mul_eq_div, le_div_iff₀ hR]
                      linarith
                    simp [fnm, χ_n, R, hχ₁_zero _ hy2]
              rw [Real.norm_of_nonneg (norm_nonneg _), hev.fderiv_eq]
              simp only [fderiv_const_apply, norm_zero]; positivity))
    let V_lim (x : E) : E →L[ℝ] ℝ :=
      (R * k (φ x / R)) • fderiv ℝ (χ_n n) x +
        (χ_n n x * deriv k (φ x / R)) • fderiv ℝ φ x
    have hψ_pt (x : E) : Tendsto (fun m : ℕ ↦ ψ m x) atTop (𝓝 (φ x)) :=
      (hψ_unif ‖x‖).tendsto_at
        (show x ∈ Metric.closedBall (0 : E) ‖x‖ by simp [Metric.mem_closedBall, dist_zero_right])
    have h_lhs : Tendsto (fun m : ℕ ↦ variance (fnm m) μ) atTop (𝓝 (variance (h_n n) μ)) := by
      have hvar_m (m : ℕ) : variance (fnm m) μ =
          (∫ x : E, fnm m x ^ 2 ∂μ) - (∫ x : E, fnm m x ∂μ) ^ 2 :=
        variance_eq_sub (MemLp.of_bound ((hfnm_c m).continuous.aestronglyMeasurable)
          (Ck * R) (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hfnm_bdd m x))
      have hvar_h : variance (h_n n) μ =
          (∫ x : E, h_n n x ^ 2 ∂μ) - (∫ x : E, h_n n x ∂μ) ^ 2 :=
        variance_eq_sub (MemLp.of_bound (hn_meas_all n).aestronglyMeasurable
          (Ck * R) (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hn_bdd_all n x))
      simp_rw [fun m ↦ hvar_m m, hvar_h]
      refine (tendsto_integral_of_dominated_convergence (fun _ ↦ (Ck * R) ^ 2)
        (fun m ↦ ((hfnm_c m).continuous.pow 2).aestronglyMeasurable)
        (integrable_const _)
        (fun m ↦ ae_of_all _ fun x ↦ by
          dsimp only [Pi.pow_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfnm_bdd m x) 2)
        (ae_of_all _ fun x ↦ ((continuous_const.mul (continuous_const.mul (hkc.continuous.comp
          (continuous_id.div_const R)))).continuousAt.tendsto.comp (hψ_pt x)).pow 2)).sub
        ((tendsto_integral_of_dominated_convergence (fun _ ↦ Ck * R)
          (fun m ↦ (hfnm_c m).continuous.aestronglyMeasurable) (integrable_const _)
          (fun m ↦ ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hfnm_bdd m x)
          (ae_of_all _ fun x ↦ (continuous_const.mul (continuous_const.mul (hkc.continuous.comp
            (continuous_id.div_const R)))).continuousAt.tendsto.comp (hψ_pt x))).pow 2)
    let B_m : ℝ := 2 * (Ck * D₀) ^ 2 + 2 * (Dk * L_lip) ^ 2
    have h_rhs : Tendsto (fun m : ℕ ↦ (1 / κ_U) * ∫ x : E, ‖fderiv ℝ (fnm m) x‖ ^ 2 ∂μ) atTop
        (𝓝 ((1 / κ_U) * ∫ x : E, ‖V_lim x‖ ^ 2 ∂μ)) := by
      refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun _ ↦ B_m)
        (fun m ↦ (((hfnm_c m).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
        (integrable_const B_m)
        (fun m ↦ ae_of_all _ fun x ↦ ?_) ?_)
      · by_cases hx : ‖x‖ ≤ 2 * R
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 := (hfd_fnm_norm m x).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hL_lip m x hx) (by positivity)))
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          dsimp only [B_m]; nlinarith [sq_nonneg (Ck * D₀ - Dk * L_lip)]
        · push Not at hx
          have hev : fnm m =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds hx)
              fun y hy ↦ by
                have hy' : 2 * R < ‖y‖ := hy
                have hy2 : 2 ≤ ‖R⁻¹ • y‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
                    inv_mul_eq_div, le_div_iff₀ hR]
                  linarith
                have hχ0 : χ_n n y = 0 := hχ₁_zero _ hy2
                simp [fnm, hχ0]
          rw [Real.norm_eq_abs, hev.fderiv_eq]
          simp only [fderiv_const_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, abs_zero]
          dsimp [B_m]; positivity
      · filter_upwards [hμ_ac.ae_le hψ_fd_ae] with x hx
        have h1 : Tendsto (fun m : ℕ ↦ (R * k (ψ m x / R)) • fderiv ℝ (χ_n n) x) atTop
            (𝓝 ((R * k (φ x / R)) • fderiv ℝ (χ_n n) x)) :=
          ((continuous_const.mul (hkc.continuous.comp
            (continuous_id.div_const R))).continuousAt.tendsto.comp (hψ_pt x)).smul_const _
        have h2 : Tendsto (fun m : ℕ ↦ (χ_n n x * deriv k (ψ m x / R)) • fderiv ℝ (ψ m) x) atTop
            (𝓝 ((χ_n n x * deriv k (φ x / R)) • fderiv ℝ φ x)) :=
          ((continuous_const.mul (((hkc.of_le (by decide)).deriv' (n := 0)).continuous.comp
            (continuous_id.div_const R))).continuousAt.tendsto.comp (hψ_pt x)).smul hx
        have h3 : Tendsto (fun m : ℕ ↦ fderiv ℝ (fnm m) x) atTop (𝓝 (V_lim x)) :=
          (h1.add h2).congr fun m ↦ (hfd_fnm m x).symm
        exact h3.norm.pow 2
    have hvar_V : variance (h_n n) μ ≤ (1 / κ_U) * ∫ x : E, ‖V_lim x‖ ^ 2 ∂μ :=
      le_of_tendsto_of_tendsto' h_lhs h_rhs hfnm_var
    let G (x : E) : ℝ := 2 * (Ck * D₀) ^ 2 + 2 * Dk ^ 2 * ‖fderiv ℝ φ x‖ ^ 2
    have hG_int : Integrable G μ := (integrable_const _).add (hdf.const_mul _)
    have hV_le (x : E) : ‖V_lim x‖ ^ 2 ≤ G x := by
      have h1 : ‖V_lim x‖ ≤ Ck * D₀ + Dk * ‖fderiv ℝ φ x‖ := by
        dsimp only [V_lim]
        calc ‖(R * k (φ x / R)) • fderiv ℝ (χ_n n) x +
                (χ_n n x * deriv k (φ x / R)) • fderiv ℝ φ x‖
            ≤ |R * k (φ x / R)| * ‖fderiv ℝ (χ_n n) x‖ +
                |χ_n n x * deriv k (φ x / R)| * ‖fderiv ℝ φ x‖ :=
              (norm_add_le _ _).trans (by simp [norm_smul])
          _ ≤ (Ck * R) * (R⁻¹ * D₀) + (1 * Dk) * ‖fderiv ℝ φ x‖ := by
              rw [abs_mul, abs_mul, abs_of_pos hR, abs_of_nonneg (hχ₁01 _).1]
              exact add_le_add
                (mul_le_mul (by nlinarith [hCk_all (φ x / R)]) (hχ_fd_norm n x)
                  (norm_nonneg _) (by positivity))
                (mul_le_mul (mul_le_mul (hχ₁01 _).2 (hDk_all _) (abs_nonneg _) zero_le_one)
                  le_rfl (norm_nonneg _) (by positivity))
          _ = Ck * D₀ + Dk * ‖fderiv ℝ φ x‖ := by field_simp [hR.ne']
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp only [G]; nlinarith [sq_nonneg (Ck * D₀ - Dk * ‖fderiv ℝ φ x‖)]
    refine hvar_V.trans (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) hG_int (ae_of_all _ hV_le)) (by positivity))
  -- Pin `∫ h_n dμ` on a large sublevel set `S_{N₀}` to bound `∫ h_n^2 dμ` uniformly
  let S (N : ℕ) : Set E := {x : E | ‖x‖ ≤ (N : ℝ) ∧ |φ x| ≤ (N : ℝ)}
  have hS_mono : Monotone S := fun m n hmn x hx ↦
    ⟨hx.1.trans (Nat.cast_le.mpr hmn), hx.2.trans (Nat.cast_le.mpr hmn)⟩
  have hS_union : (⋃ N : ℕ, S N) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, S, mem_ofPred_eq]
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ |φ x|)
    exact ⟨N, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN⟩
  have hS_lim : Tendsto (fun N : ℕ ↦ μ (S N)) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hS_mono
    rwa [hS_union, measure_univ] at h1
  have hS_ev : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ≥0∞) < μ (S N) :=
    hS_lim.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := hS_ev.exists
  have hS_meas : MeasurableSet (S N₀) :=
    (isClosed_le continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (continuous_abs.comp hφ_loc.continuous) continuous_const).measurableSet
  have hS_real : (1 / 2 : ℝ) ≤ μ.real (S N₀) := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ _) hN₀.le
    simpa [Measure.real] using h1
  let B_int : ℝ := 2 * ((N₀ : ℝ) + Real.sqrt (max M_var 0))
  have hL2_bdd (n : ℕ) (hn : N₀ ≤ n) : ∫ x : E, h_n n x ^ 2 ∂μ ≤ M_var + B_int ^ 2 := by
    let R : ℝ := (n : ℝ) + 1
    have hR_gt : (N₀ : ℝ) < R := by
      dsimp [R]; linarith [Nat.cast_le (α := ℝ).mpr hn]
    have hR : 0 < R := by positivity
    have hn_lp2 : MemLp (h_n n) 2 μ :=
      MemLp.of_bound (hn_meas_all n).aestronglyMeasurable (Ck * R)
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hn_bdd_all n x)
    have hn_eq_on_S {x : E} (hx : x ∈ S N₀) : h_n n x = φ x := by
      have hx1 : ‖R⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div, div_le_one hR]
        exact hx.1.trans hR_gt.le
      have hx2 : |φ x / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR, div_le_one hR]
        exact hx.2.trans hR_gt.le
      simp [h_n, χ_n, R, hχ₁_one _ hx1, hk_id _ hx2, mul_div_cancel₀ _ hR.ne']
    let c : ℝ := ∫ y : E, h_n n y ∂μ
    have h_norm_lp2 : MemLp (fun x : E ↦ |h_n n x - c|) 2 μ :=
      (hn_lp2.sub (memLp_const c)).norm
    have h_abs_int : ∫ x : E, |h_n n x - c| ∂μ ≤ Real.sqrt (max M_var 0) := by
      have hv0 : 0 ≤ variance (fun x : E ↦ |h_n n x - c|) μ := variance_nonneg _ μ
      rw [variance_eq_sub h_norm_lp2] at hv0
      have hsq_eq : ∫ x : E, |h_n n x - c| ^ 2 ∂μ = variance (h_n n) μ := by
        rw [variance_eq_integral (hn_meas_all n).aemeasurable]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [sq_abs]
      dsimp only [Pi.pow_apply] at hv0
      rw [hsq_eq] at hv0
      have hsq_le : (∫ x : E, |h_n n x - c| ∂μ) ^ 2 ≤ max M_var 0 :=
        (le_of_sub_nonneg hv0).trans ((hvar_bdd n).trans (le_max_left _ _))
      exact Real.le_sqrt_of_sq_le hsq_le
    have hc_le : |c| ≤ B_int := by
      have hpt {x : E} (hx : x ∈ S N₀) : |c| ≤ (N₀ : ℝ) + |h_n n x - c| := by
        calc |c| = |h_n n x - (h_n n x - c)| := by ring_nf
          _ ≤ |h_n n x| + |h_n n x - c| := abs_sub _ _
          _ ≤ (N₀ : ℝ) + |h_n n x - c| := by
              rw [hn_eq_on_S hx]; exact add_le_add_left hx.2 _
      have hint_S : ∫ _ in S N₀, |c| ∂μ ≤ ∫ x in S N₀, ((N₀ : ℝ) + |h_n n x - c|) ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
          ((integrableOn_const (measure_ne_top μ _)).add
            (h_norm_lp2.integrable one_le_two).integrableOn)
          hS_meas fun _ hx ↦ hpt hx
      rw [setIntegral_const, smul_eq_mul, integral_add (integrableOn_const (measure_ne_top μ _))
        (h_norm_lp2.integrable one_le_two).integrableOn,
        setIntegral_const, smul_eq_mul] at hint_S
      have hset_le : ∫ x in S N₀, |h_n n x - c| ∂μ ≤ ∫ x : E, |h_n n x - c| ∂μ :=
        setIntegral_le_integral (h_norm_lp2.integrable one_le_two)
          (ae_of_all _ fun _ ↦ abs_nonneg _)
      have hmul : (1 / 2 : ℝ) * |c| ≤ (N₀ : ℝ) + Real.sqrt (max M_var 0) := by
        have hN0_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
        have hS_le1 : μ.real (S N₀) ≤ 1 := by
          rw [Measure.real]
          exact (ENNReal.toReal_mono (measure_ne_top μ _)
            (measure_mono (Set.subset_univ _))).trans_eq (by simp)
        nlinarith [abs_nonneg c, hS_real, mul_le_mul_of_nonneg_left hS_le1 hN0_nn]
      dsimp only [B_int]; linarith
    have hvar_n := hvar_bdd n
    rw [variance_eq_sub hn_lp2] at hvar_n
    dsimp only [c, Pi.pow_apply] at hc_le hvar_n
    nlinarith [sq_nonneg (∫ x : E, h_n n x ∂μ), sq_abs (∫ x : E, h_n n x ∂μ),
      pow_le_pow_left₀ (abs_nonneg (∫ x : E, h_n n x ∂μ)) hc_le 2]
  -- Fatou's lemma gives `MemLp φ 2 μ`
  rw [memLp_two_iff_integrable_sq hφ_loc.continuous.aestronglyMeasurable]
  refine ⟨(hφ_loc.continuous.pow 2).aestronglyMeasurable, ?_⟩
  have hfatou := MeasureTheory.lintegral_liminf_le (μ := μ) (u := atTop)
    (f := fun k : ℕ ↦ fun x : E ↦ ENNReal.ofReal (h_n (k + N₀) x ^ 2))
    (fun k ↦ ((hn_meas_all (k + N₀)).pow_const 2).ennreal_ofReal)
  have hlim_pt (x : E) :
      Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal (h_n (m + N₀) x ^ 2)) atTop =
        ENNReal.ofReal (φ x ^ 2) := by
    refine Tendsto.liminf_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_)
    refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max ‖x‖ |φ x|)
    filter_upwards [eventually_ge_atTop K₀] with m hm
    let R : ℝ := ((m + N₀ : ℕ) : ℝ) + 1
    have hR_gt : max ‖x‖ |φ x| < R := by
      dsimp [R]; push_cast
      linarith [hK₀, (Nat.cast_le (α := ℝ)).mpr hm, (Nat.cast_nonneg (α := ℝ) N₀)]
    have hR : 0 < R := lt_of_le_of_lt (le_max_of_le_left (norm_nonneg x)) hR_gt
    have hx1 : ‖R⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div, div_le_one hR]
      exact (le_max_left _ _).trans hR_gt.le
    have hx2 : |φ x / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hR, div_le_one hR]
      exact (le_max_right _ _).trans hR_gt.le
    symm
    change χ₁ (R⁻¹ • x) * (R * k (φ x / R)) = φ x
    rw [hχ₁_one _ hx1, hk_id _ hx2, one_mul, mul_div_cancel₀ _ hR.ne']
  simp_rw [hlim_pt] at hfatou
  have hlim_le :
      Filter.liminf (fun m : ℕ ↦ ∫⁻ x : E, ENNReal.ofReal (h_n (m + N₀) x ^ 2) ∂μ) atTop ≤
        ENNReal.ofReal (M_var + B_int ^ 2) := by
    refine Filter.liminf_le_of_frequently_le (Filter.Eventually.of_forall fun m ↦ ?_).frequently
    have hk_int : Integrable (fun x : E ↦ h_n (m + N₀) x ^ 2) μ :=
      Integrable.of_bound ((hn_meas_all (m + N₀)).pow_const 2).aestronglyMeasurable
        ((Ck * (((m + N₀ : ℕ) : ℝ) + 1)) ^ 2) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hn_bdd_all (m + N₀) x) 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hk_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hL2_bdd (m + N₀) (Nat.le_add_left N₀ m))
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs] using hfatou.trans_lt (hlim_le.trans_lt ENNReal.ofReal_lt_top)

/-- **Bakry--Émery logarithmic Sobolev bound for relative Fisher information**:
if $V$ is $\kappa_V$-strongly convex ($\kappa_V > 0$) and $U$ is $\kappa_U$-strongly convex
($\kappa_U > 0$) with finite relative Fisher information, then
$\mathrm{KL}(\mu_U \| \mu_V) \le \frac{1}{2\kappa_V}\mathcal{I}(\mu_U \| \mu_V)$. -/
theorem klDiv_le_div_relativeFisherInfo_of_strongConvexOn {U V : E → ℝ} {κ_U κ_V : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U)
    (hκ_V : 0 < κ_V) (hV : StrongConvexOn Set.univ κ_V V)
    (h_fish : Integrable (fun x : E ↦
      ‖∇ (fun y : E ↦ Real.log (logConcaveDensity U y / logConcaveDensity V y)) x‖ ^ 2)
      (logConcaveMeasure U)) :
    (InformationTheory.klDiv (logConcaveMeasure U) (logConcaveMeasure V)).toReal ≤
      (1 / (2 * κ_V)) *
        relativeFisherInfo (logConcaveMeasure U) (logConcaveDensity U) (logConcaveDensity V) := by
  let μ : Measure E := logConcaveMeasure U
  let ν : Measure E := logConcaveMeasure V
  let ρU : E → ℝ := logConcaveDensity U
  let ρV : E → ℝ := logConcaveDensity V
  let φ : E → ℝ := fun x ↦ Real.log (ρU x / ρV x)
  let g : E → ℝ := fun x ↦ ρU x / ρV x
  have _ := hU.isProbabilityMeasure_logConcaveMeasure hκ_U
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ_V
  have hφ_loc : LocallyLipschitz φ := locallyLipschitz_log_density_div hκ_U hU hκ_V hV
  have hdf : Integrable (fun x : E ↦ ‖fderiv ℝ φ x‖ ^ 2) μ :=
    h_fish.congr (ae_of_all _ fun x ↦ by dsimp only; rw [TauCeti.norm_gradient_eq_norm_fderiv])
  have hg_pos (x : E) : 0 < g x :=
    div_pos (hU.logConcaveDensity_pos hκ_U x) (hV.logConcaveDensity_pos hκ_V x)
  have hg_meas : Measurable g :=
    (hU.continuous_logConcaveDensity.div hV.continuous_logConcaveDensity
      fun x ↦ (hV.logConcaveDensity_pos hκ_V x).ne').measurable
  have hμ_wd : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    dsimp only [μ, ν]
    rw [logConcaveMeasure_def U, logConcaveMeasure_def V]
    have heq_dens : (fun x : E ↦ ENNReal.ofReal (logConcaveDensity U x)) =
        (fun x : E ↦ ENNReal.ofReal (logConcaveDensity V x)) *
          (fun x : E ↦ ENNReal.ofReal (g x)) := by
      ext x
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hV.logConcaveDensity_pos hκ_V x).le]
      dsimp only [g, ρU, ρV]
      rw [mul_div_cancel₀ _ (hV.logConcaveDensity_pos hκ_V x).ne']
    rw [heq_dens, withDensity_mul _ hV.continuous_logConcaveDensity.measurable.ennreal_ofReal
      hg_meas.ennreal_ofReal]
  have hg_int_one : ∫ x : E, g x ∂ν = 1 := by
    dsimp only [ν, g, ρU, ρV]
    rw [logConcaveMeasure_def V, integral_withDensity_eq_integral_toReal_smul
      hV.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun x : E ↦ (ENNReal.ofReal (logConcaveDensity V x)).toReal •
        (logConcaveDensity U x / logConcaveDensity V x)) = logConcaveDensity U := by
      ext x
      rw [ENNReal.toReal_ofReal (hV.logConcaveDensity_pos hκ_V x).le, smul_eq_mul,
        mul_div_cancel₀ _ (hV.logConcaveDensity_pos hκ_V x).ne']
    rw [heq]; exact hU.integral_logConcaveDensity hκ_U
  obtain ⟨ψ, hψ_c, hψ_unif, hψ_lip, hψ_fd_ae⟩ := exists_smooth_approx_of_locallyLipschitz hφ_loc
  have hP : μ.PoincareInequality (1 / κ_U) := by
    simpa [μ, logConcaveMeasure_eq_tilted U] using
      MeasureTheory.Measure.poincareInequality_tilted_of_strongConvexOn hU hκ_U
  have hφ_memLp2 : MemLp φ 2 μ :=
    memLp_two_of_poincare_approx hκ_U hP (logConcaveMeasure_absolutelyContinuous_volume U)
      hφ_loc hdf hψ_c hψ_unif hψ_lip hψ_fd_ae
  have hg_int : Integrable g ν := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have heq_n : (fun x : E ↦ ‖g x‖ₑ) = fun x : E ↦ ENNReal.ofReal (g x) :=
      funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hg_pos x)]
    rw [HasFiniteIntegral, heq_n, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← hμ_wd]
    exact measure_lt_top μ Set.univ
  have hglog_int : Integrable (fun x : E ↦ g x * Real.log (g x)) ν := by
    have hφ_int : Integrable φ μ := hφ_memLp2.integrable one_le_two
    rw [hμ_wd, integrable_withDensity_iff hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hφ_int
    refine hφ_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [φ]; rw [ENNReal.toReal_ofReal (hg_pos x).le]; exact mul_comm _ _
  have hkl_eq : (InformationTheory.klDiv μ ν).toReal = ν.entropy g := by
    have hkl := MeasureTheory.Measure.klDiv_withDensity_eq_ofReal_entropy
      (ae_of_all _ fun x ↦ (hg_pos x).le) hg_int hglog_int hg_int_one
    rw [← hμ_wd] at hkl
    rw [hkl, ENNReal.toReal_ofReal (ν.entropy_nonneg (ae_of_all _ fun x ↦ (hg_pos x).le)
      hg_int hglog_int)]
  have hLSI : ν.LogSobolevInequality (1 / κ_V) := by
    simpa [ν, logConcaveMeasure_eq_tilted V] using
      MeasureTheory.Measure.logSobolevInequality_tilted_of_strongConvexOn hV hκ_V
  obtain ⟨χ₁, D₀, _, hχ₁cs, hχ₁01, hχ₁_one, hχ₁_zero, hD₀, hχ_c, _, hχ_fd_norm0⟩ :=
    exists_scaled_unit_ball_cutoff (E := E)
  let χ_n (n : ℕ) (x : E) : ℝ := χ₁ (((n : ℝ) + 1)⁻¹ • x)
  have hχ_cs (n : ℕ) : HasCompactSupport (χ_n n) :=
    hχ₁cs.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)
  have hχ_fd_norm (n : ℕ) (x : E) : ‖fderiv ℝ (χ_n n) x‖ ≤ D₀ := by
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hnpos]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (hχ_fd_norm0 n x).trans ((mul_le_mul_of_nonneg_right hinv1 hD₀).trans_eq (one_mul D₀))
  let f_n (n : ℕ) (x : E) : ℝ := χ_n n x * Real.exp (φ x / 2)
  have hf_n_sq (n : ℕ) (x : E) : f_n n x ^ 2 = χ_n n x ^ 2 * g x := by
    dsimp only [f_n, g, φ]
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (Real.log (ρU x / ρV x) / 2) = Real.log (ρU x / ρV x) by ring,
      Real.exp_log (hg_pos x)]
  have hstep_n (n : ℕ) :
      ν.entropy (fun x : E ↦ f_n n x ^ 2) ≤
        2 * (1 / κ_V) * ∫ x : E,
          (2 * D₀ ^ 2 * Set.indicator {y : E | (n : ℝ) + 1 ≤ ‖y‖} 1 x +
            (1 / 4 + (1 / 4) * Set.indicator {y : E | (n : ℝ) + 1 ≤ ‖y‖} 1 x) *
              ‖fderiv ℝ φ x‖ ^ 2) ∂μ := by
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    obtain ⟨L_lip, _, hL_lip⟩ := hψ_lip (2 * R) (by positivity)
    obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : E) (2 * R)).exists_bound_of_continuousOn
      hφ_loc.continuous.continuousOn
    obtain ⟨N_u, hN_u⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hψ_unif (2 * R)) 1 zero_lt_one)
    let M_ψ : ℝ := max (|Mφ| + 1) (⨆ m : Fin (N_u + 1),
      sSup ((fun x : E ↦ |ψ m x|) '' Metric.closedBall (0 : E) (2 * R)))
    have hψ_bdd_ball (m : ℕ) {x : E} (hx : ‖x‖ ≤ 2 * R) : |ψ m x| ≤ M_ψ := by
      have hx_mem : x ∈ Metric.closedBall (0 : E) (2 * R) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      by_cases hm : N_u ≤ m
      · have hdist := hN_u m hm x hx_mem
        rw [Real.dist_eq, abs_sub_comm] at hdist
        have hφx : |φ x| ≤ |Mφ| :=
          (show |φ x| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ x hx_mem).trans (le_abs_self _)
        have h1 : |ψ m x| ≤ |Mφ| + 1 := by
          linarith [abs_sub_abs_le_abs_sub (ψ m x) (φ x), hdist.le]
        exact h1.trans (le_max_left _ _)
      · push Not at hm
        let i : Fin (N_u + 1) := ⟨m, Nat.lt_succ_of_lt hm⟩
        have hbdd_i : BddAbove ((fun y : E ↦ |ψ i y|) '' Metric.closedBall (0 : E) (2 * R)) :=
          ((isCompact_closedBall (0 : E) (2 * R)).image
            (continuous_abs.comp (hψ_c i).continuous)).bddAbove
        have hle_i : |ψ m x| ≤ sSup ((fun y : E ↦ |ψ i y|) '' Metric.closedBall (0 : E) (2 * R)) :=
          le_csSup hbdd_i ⟨x, hx_mem, rfl⟩
        exact (hle_i.trans (le_ciSup (f := fun j : Fin (N_u + 1) ↦
          sSup ((fun y : E ↦ |ψ j y|) '' Metric.closedBall (0 : E) (2 * R)))
          (Finite.bddAbove_range _) i)).trans (le_max_right _ _)
    let M_exp : ℝ := Real.exp (M_ψ / 2)
    let fnm (m : ℕ) (x : E) : ℝ := χ_n n x * Real.exp (ψ m x / 2)
    have hfnm_c (m : ℕ) : ContDiff ℝ ∞ (fnm m) :=
      (hχ_c n).mul (((hψ_c m).div_const 2).exp)
    have hfnm_cs (m : ℕ) : HasCompactSupport (fnm m) := (hχ_cs n).mul_right
    have hfnm_bdd (m : ℕ) (x : E) : |fnm m x| ≤ M_exp := by
      by_cases hx : ‖x‖ ≤ 2 * R
      · dsimp only [fnm, M_exp]
        rw [abs_mul, abs_of_nonneg (hχ₁01 _).1, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (ψ m x / 2) ≤ Real.exp (M_ψ / 2) :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hψ_bdd_ball m hx)).2])
        exact ((mul_le_mul_of_nonneg_right (hχ₁01 (R⁻¹ • x)).2 (Real.exp_pos _).le).trans_eq
          (one_mul _)).trans hexp
      · push Not at hx
        have hx2 : 2 ≤ ‖R⁻¹ • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div, le_div_iff₀ hR]
          linarith
        simp [fnm, χ_n, R, hχ₁_zero _ hx2, M_exp, (Real.exp_pos _).le]
    have hfd_fnm (m : ℕ) (x : E) :
        fderiv ℝ (fnm m) x =
          Real.exp (ψ m x / 2) • fderiv ℝ (χ_n n) x +
            (χ_n n x * (Real.exp (ψ m x / 2) / 2)) • fderiv ℝ (ψ m) x := by
      have h1 : HasFDerivAt (fun y : E ↦ Real.exp (ψ m y / 2))
          ((Real.exp (ψ m x / 2) / 2) • fderiv ℝ (ψ m) x) x := by
        have he1 :=
          (((hψ_c m).differentiable (by simp) x).hasFDerivAt.mul_const (1 / 2 : ℝ)).exp
        have he2 : HasFDerivAt (fun y : E ↦ Real.exp (ψ m y / 2))
            (Real.exp (ψ m x * (1 / 2)) • (1 / 2 : ℝ) • fderiv ℝ (ψ m) x) x :=
          he1.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
        refine he2.congr_fderiv ?_
        ext v; simp [smul_smul, div_eq_mul_inv, mul_comm]
      change fderiv ℝ ((fun y : E ↦ χ₁ (((n : ℝ) + 1)⁻¹ • y)) *
        fun y : E ↦ Real.exp (ψ m y / 2)) x = _
      rw [(((hχ_c n).differentiable (by simp) x).hasFDerivAt.mul h1).fderiv, add_comm]
      ext v; simp [χ_n, mul_smul]
    let B_g : ℝ := 2 * (D₀ * M_exp) ^ 2 + 2 * (M_exp / 2 * L_lip) ^ 2
    have hfd_fnm_sq_bdd (m : ℕ) (x : E) : ‖fderiv ℝ (fnm m) x‖ ^ 2 ≤ B_g := by
      by_cases hx : ‖x‖ ≤ 2 * R
      · rw [hfd_fnm m x]
        have h1 : ‖Real.exp (ψ m x / 2) • fderiv ℝ (χ_n n) x +
            (χ_n n x * (Real.exp (ψ m x / 2) / 2)) • fderiv ℝ (ψ m) x‖ ≤
            D₀ * M_exp + M_exp / 2 * L_lip := by
          have hexp : Real.exp (ψ m x / 2) ≤ M_exp :=
            Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hψ_bdd_ball m hx)).2])
          have htri :
              ‖Real.exp (ψ m x / 2) • fderiv ℝ (χ_n n) x +
                (χ_n n x * (Real.exp (ψ m x / 2) / 2)) • fderiv ℝ (ψ m) x‖ ≤
                |Real.exp (ψ m x / 2)| * ‖fderiv ℝ (χ_n n) x‖ +
                |χ_n n x * (Real.exp (ψ m x / 2) / 2)| * ‖fderiv ℝ (ψ m) x‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (hχ₁01 _).1,
            abs_of_pos (by positivity)] at htri
          have hterm1 : Real.exp (ψ m x / 2) * ‖fderiv ℝ (χ_n n) x‖ ≤ M_exp * D₀ :=
            mul_le_mul hexp (hχ_fd_norm n x) (norm_nonneg _) (by positivity)
          have hterm2 : χ₁ (((n : ℝ) + 1)⁻¹ • x) * (Real.exp (ψ m x / 2) / 2) ≤ M_exp / 2 := by
            have hle := mul_le_mul (hχ₁01 (((n : ℝ) + 1)⁻¹ • x)).2
              (div_le_div_of_nonneg_right hexp zero_le_two) (by positivity) zero_le_one
            linarith
          have hterm3 : χ₁ (((n : ℝ) + 1)⁻¹ • x) * (Real.exp (ψ m x / 2) / 2) *
              ‖fderiv ℝ (ψ m) x‖ ≤ (M_exp / 2) * L_lip :=
            mul_le_mul hterm2 (hL_lip m x hx) (norm_nonneg _) (by positivity)
          exact htri.trans (by linarith)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        dsimp only [B_g]; nlinarith [sq_nonneg (D₀ * M_exp - M_exp / 2 * L_lip)]
      · push Not at hx
        have hev : fnm m =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds hx)
            fun y hy ↦ by
              have hy2 : 2 ≤ ‖R⁻¹ • y‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div,
                  le_div_iff₀ hR]
                linarith [show 2 * R < ‖y‖ from hy]
              simp [fnm, χ_n, R, hχ₁_zero _ hy2]
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
        dsimp [B_g]; positivity
    obtain ⟨K_ent, hK_ent⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := M_exp ^ 2)).exists_bound_of_continuousOn
        continuous_mul_log.continuousOn
    have hfnm_sq_bdd (m : ℕ) (x : E) : fnm m x ^ 2 ≤ M_exp ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfnm_bdd m x) 2
    have hlsi_m (m : ℕ) :
        ν.entropy (fun x : E ↦ fnm m x ^ 2) ≤
          2 * (1 / κ_V) * ∫ x : E, ‖fderiv ℝ (fnm m) x‖ ^ 2 ∂ν :=
      hLSI.apply (fnm m) (hfnm_c m)
        (MemLp.of_bound (((hfnm_c m).continuous_fderiv (by simp)).norm.aestronglyMeasurable)
          (Real.sqrt B_g) (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact Real.le_sqrt_of_sq_le (hfd_fnm_sq_bdd m x)))
        (Integrable.of_bound (((hfnm_c m).continuous.pow 2).aestronglyMeasurable) (M_exp ^ 2)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hfnm_sq_bdd m x))
        (Integrable.of_bound
          ((continuous_mul_log.comp ((hfnm_c m).continuous.pow 2)).aestronglyMeasurable)
          K_ent (ae_of_all _ fun x ↦ hK_ent _ ⟨sq_nonneg _, hfnm_sq_bdd m x⟩))
    have h_ent_lim : Tendsto (fun m : ℕ ↦ ν.entropy (fun x : E ↦ fnm m x ^ 2)) atTop
        (𝓝 (ν.entropy (fun x : E ↦ f_n n x ^ 2))) :=
      tendsto_entropy_of_dominated
        (fun m ↦ ((hfnm_c m).continuous.pow 2).aestronglyMeasurable)
        (integrable_const (M_exp ^ 2)) (integrable_const K_ent)
        (fun m ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hfnm_sq_bdd m x)
        (fun m ↦ ae_of_all _ fun x ↦ hK_ent _ ⟨sq_nonneg _, hfnm_sq_bdd m x⟩)
        (ae_of_all _ fun x ↦ by
          have hψx : Tendsto (fun m : ℕ ↦ ψ m x) atTop (𝓝 (φ x)) :=
            (hψ_unif ‖x‖).tendsto_at
              (show x ∈ Metric.closedBall (0 : E) ‖x‖ by
                simp [Metric.mem_closedBall, dist_zero_right])
          exact (Continuous.tendsto (f := fun s : ℝ ↦ (χ_n n x * Real.exp (s / 2)) ^ 2)
            (by fun_prop) (φ x)).comp hψx)
    let V_R (x : E) : E →L[ℝ] ℝ :=
      Real.exp (φ x / 2) • fderiv ℝ (χ_n n) x +
        (χ_n n x * (Real.exp (φ x / 2) / 2)) • fderiv ℝ φ x
    have hψ_fd_ν : ∀ᵐ x ∂(logConcaveMeasure V),
        Tendsto (fun m : ℕ ↦ fderiv ℝ (ψ m) x) atTop (𝓝 (fderiv ℝ φ x)) :=
      (logConcaveMeasure_absolutelyContinuous_volume V).ae_le hψ_fd_ae
    have h_en_lim : Tendsto (fun m : ℕ ↦ 2 * (1 / κ_V) * ∫ x : E, ‖fderiv ℝ (fnm m) x‖ ^ 2 ∂ν) atTop
        (𝓝 (2 * (1 / κ_V) * ∫ x : E, ‖V_R x‖ ^ 2 ∂ν)) := by
      dsimp only [ν]
      refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun _ ↦ B_g)
        (fun m ↦ (((hfnm_c m).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
        (integrable_const B_g)
        (fun m ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hfd_fnm_sq_bdd m x) ?_)
      filter_upwards [hψ_fd_ν] with x hx
      have hψx : Tendsto (fun m : ℕ ↦ ψ m x) atTop (𝓝 (φ x)) :=
        (hψ_unif ‖x‖).tendsto_at
          (show x ∈ Metric.closedBall (0 : E) ‖x‖ by simp [Metric.mem_closedBall, dist_zero_right])
      have h1 : Tendsto (fun m : ℕ ↦ Real.exp (ψ m x / 2) • fderiv ℝ (χ_n n) x) atTop
          (𝓝 (Real.exp (φ x / 2) • fderiv ℝ (χ_n n) x)) :=
        ((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousAt.tendsto.comp
          hψx).smul_const _
      have h2 : Tendsto (fun m : ℕ ↦ (χ_n n x * (Real.exp (ψ m x / 2) / 2)) • fderiv ℝ (ψ m) x)
          atTop (𝓝 ((χ_n n x * (Real.exp (φ x / 2) / 2)) • fderiv ℝ φ x)) :=
        ((continuous_const.mul ((Real.continuous_exp.comp
          (continuous_id.div_const 2)).div_const 2)).continuousAt.tendsto.comp
          hψx).smul hx
      have h3 : Tendsto (fun m : ℕ ↦ fderiv ℝ (fnm m) x) atTop (𝓝 (V_R x)) :=
        (h1.add h2).congr fun m ↦ (hfd_fnm m x).symm
      exact h3.norm.pow 2
    have h_ent_VR : ν.entropy (fun x : E ↦ f_n n x ^ 2) ≤ 2 * (1 / κ_V) * ∫ x : E, ‖V_R x‖ ^ 2 ∂ν :=
      le_of_tendsto_of_tendsto' h_ent_lim h_en_lim hlsi_m
    -- Bound `‖V_R x‖ ^ 2 ≤ g x * H_n x` and convert `∫ g * H_n dν` to `∫ H_n dμ`
    let H_n (x : E) : ℝ :=
      2 * D₀ ^ 2 * Set.indicator {y : E | R ≤ ‖y‖} 1 x +
        (1 / 4 + (1 / 4) * Set.indicator {y : E | R ≤ ‖y‖} 1 x) * ‖fderiv ℝ φ x‖ ^ 2
    have hHn_int_μ : Integrable H_n μ := by
      have hind_meas : MeasurableSet {y : E | R ≤ ‖y‖} :=
        isClosed_le continuous_const continuous_norm |>.measurableSet
      have hind_int : Integrable (Set.indicator {y : E | R ≤ ‖y‖} (1 : E → ℝ)) μ :=
        (integrable_const 1).indicator hind_meas
      have hind_mul_int : Integrable (fun x : E ↦
          Set.indicator {y : E | R ≤ ‖y‖} 1 x * ‖fderiv ℝ φ x‖ ^ 2) μ := by
        refine hdf.mono' (hind_int.aestronglyMeasurable.mul hdf.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ φ x‖)]
        by_cases hx : R ≤ ‖x‖
        · simp [hx]
        · simp [hx, sq_nonneg ‖fderiv ℝ φ x‖]
      dsimp only [H_n]
      have hsplit : (fun x : E ↦ 2 * D₀ ^ 2 * Set.indicator {y : E | R ≤ ‖y‖} 1 x +
          (1 / 4 + (1 / 4) * Set.indicator {y : E | R ≤ ‖y‖} 1 x) * ‖fderiv ℝ φ x‖ ^ 2) =
          fun x : E ↦ 2 * D₀ ^ 2 * Set.indicator {y : E | R ≤ ‖y‖} 1 x +
            ((1 / 4) * ‖fderiv ℝ φ x‖ ^ 2 +
              (1 / 4) * (Set.indicator {y : E | R ≤ ‖y‖} 1 x * ‖fderiv ℝ φ x‖ ^ 2)) := by
        ext x; ring
      rw [hsplit]
      exact (hind_int.const_mul _).add ((hdf.const_mul _).add (hind_mul_int.const_mul _))
    have hgHn_int_ν : Integrable (fun x : E ↦ g x * H_n x) ν := by
      rw [hμ_wd, integrable_withDensity_iff hg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hHn_int_μ
      refine hHn_int_μ.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hg_pos x).le]
      ring
    have hexp_sq (x : E) : Real.exp (φ x / 2) ^ 2 = g x := by
      dsimp only [φ, g]
      rw [← Real.exp_nat_mul]
      push_cast
      rw [show (2 : ℝ) * (Real.log (ρU x / ρV x) / 2) = Real.log (ρU x / ρV x) by ring,
        Real.exp_log (hg_pos x)]
    have hVR_le (x : E) : ‖V_R x‖ ^ 2 ≤ g x * H_n x := by
      by_cases hxR : ‖x‖ < R
      · have hev : χ_n n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (isOpen_lt continuous_norm continuous_const |>.mem_nhds hxR)
            fun y hy ↦ by
              have hy1 : ‖R⁻¹ • y‖ ≤ 1 := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div,
                  div_le_one hR]
                exact (show ‖y‖ < R from hy).le
              exact hχ₁_one _ hy1
        have hfd0 : fderiv ℝ (χ_n n) x = 0 := by
          rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
        have hχ1 : χ_n n x = 1 := hev.eq_of_nhds
        have hVeq : V_R x = (Real.exp (φ x / 2) / 2) • fderiv ℝ φ x := by
          simp [V_R, hfd0, hχ1]
        rw [hVeq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, hexp_sq x]
        dsimp only [H_n]
        rw [Set.indicator_of_notMem (by simp [hxR])]
        simp only [mul_zero, zero_add, add_zero]
        nlinarith [hg_pos x, sq_nonneg ‖fderiv ℝ φ x‖]
      · push Not at hxR
        have h1 : ‖V_R x‖ ≤
            Real.exp (φ x / 2) * D₀ + (Real.exp (φ x / 2) / 2) * ‖fderiv ℝ φ x‖ := by
          have htri :
              ‖Real.exp (φ x / 2) • fderiv ℝ (χ_n n) x +
                (χ_n n x * (Real.exp (φ x / 2) / 2)) • fderiv ℝ φ x‖ ≤
                |Real.exp (φ x / 2)| * ‖fderiv ℝ (χ_n n) x‖ +
                |χ_n n x * (Real.exp (φ x / 2) / 2)| * ‖fderiv ℝ φ x‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (hχ₁01 _).1,
            abs_of_pos (by positivity)] at htri
          exact htri.trans (add_le_add
            (mul_le_mul_of_nonneg_left (hχ_fd_norm n x) (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hχ₁01 _).2
              (by positivity)).trans_eq (one_mul _)) (norm_nonneg _)))
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : ‖V_R x‖ ^ 2 ≤ 2 * (Real.exp (φ x / 2) * D₀) ^ 2 +
            2 * ((Real.exp (φ x / 2) / 2) * ‖fderiv ℝ φ x‖) ^ 2 := by
          nlinarith
            [sq_nonneg (Real.exp (φ x / 2) * D₀ - (Real.exp (φ x / 2) / 2) * ‖fderiv ℝ φ x‖)]
        have h4 : 2 * (Real.exp (φ x / 2) * D₀) ^ 2 +
            2 * ((Real.exp (φ x / 2) / 2) * ‖fderiv ℝ φ x‖) ^ 2 =
            g x * (2 * D₀ ^ 2 + (1 / 2) * ‖fderiv ℝ φ x‖ ^ 2) := by
          rw [mul_pow, mul_pow, div_pow, hexp_sq x]; ring
        dsimp only [H_n]
        rw [Set.indicator_of_mem (show x ∈ {y : E | R ≤ ‖y‖} from hxR)]
        simp only [Pi.one_apply, mul_one]
        linarith [show g x * (2 * D₀ ^ 2 + (1 / 4 + 1 / 4) * ‖fderiv ℝ φ x‖ ^ 2) =
          g x * (2 * D₀ ^ 2 + (1 / 2) * ‖fderiv ℝ φ x‖ ^ 2) by ring]
    have hint_eq : ∫ x : E, g x * H_n x ∂ν = ∫ x : E, H_n x ∂μ := by
      rw [hμ_wd, integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hg_pos x).le, smul_eq_mul]
    refine h_ent_VR.trans ?_
    rw [← hint_eq]
    exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      hgHn_int_ν (ae_of_all _ hVR_le)) (by positivity)
  -- Finally pass `n → ∞` to obtain `ν.entropy g ≤ (1 / (2 * κ_V)) * ∫ ‖fderiv ℝ φ‖^2 dμ`
  have hf_n_sq_le (n : ℕ) (x : E) : f_n n x ^ 2 ≤ g x := by
    rw [hf_n_sq n x]
    have hχsq : χ_n n x ^ 2 ≤ 1 := by
      nlinarith [(hχ₁01 (((n : ℝ) + 1)⁻¹ • x)).1, (hχ₁01 (((n : ℝ) + 1)⁻¹ • x)).2]
    exact (mul_le_mul_of_nonneg_right hχsq (hg_pos x).le).trans_eq (one_mul _)
  have h_final_lhs : Tendsto (fun n : ℕ ↦ ν.entropy (fun x : E ↦ f_n n x ^ 2)) atTop
      (𝓝 (ν.entropy g)) := by
    refine tendsto_entropy_of_dominated
      (fun n ↦ (((hχ_c n).continuous.mul
        (Real.continuous_exp.comp (hφ_loc.continuous.div_const 2))).pow 2).aestronglyMeasurable)
      hg_int (hglog_int.norm.add (integrable_const 1))
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hf_n_sq_le n x)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_mul_log_le_of_le (sq_nonneg _) (hf_n_sq_le n x))
      (ae_of_all _ fun x ↦ by
        simp_rw [hf_n_sq]
        have hχ_tend : Tendsto (fun n : ℕ ↦ χ_n n x) atTop (𝓝 (1 : ℝ)) := by
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨K₀, hK₀⟩ := exists_nat_ge ‖x‖
          filter_upwards [eventually_ge_atTop K₀] with n hn
          have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hx1 : ‖(((n : ℝ) + 1)⁻¹) • x‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
              inv_mul_eq_div, div_le_one hR]
            linarith [Nat.cast_le (α := ℝ).mpr hn]
          exact (hχ₁_one _ hx1).symm
        simpa only [one_pow, one_mul] using (hχ_tend.pow 2).mul_const (g x))
  have h_final_rhs : Tendsto (fun n : ℕ ↦
      2 * (1 / κ_V) * ∫ x : E,
        (2 * D₀ ^ 2 * Set.indicator {y : E | (n : ℝ) + 1 ≤ ‖y‖} 1 x +
          (1 / 4 + (1 / 4) * Set.indicator {y : E | (n : ℝ) + 1 ≤ ‖y‖} 1 x) *
            ‖fderiv ℝ φ x‖ ^ 2) ∂μ) atTop
      (𝓝 ((1 / (2 * κ_V)) * relativeFisherInfo μ ρU ρV)) := by
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x : E,
        (2 * D₀ ^ 2 * Set.indicator {y : E | (n : ℝ) + 1 ≤ ‖y‖} 1 x +
          (1 / 4 + (1 / 4) * Set.indicator {y : E | (n : ℝ) + 1 ≤ ‖y‖} 1 x) *
            ‖fderiv ℝ φ x‖ ^ 2) ∂μ) atTop
        (𝓝 (∫ x : E, (1 / 4 : ℝ) * ‖fderiv ℝ φ x‖ ^ 2 ∂μ)) := by
      have hind_meas (n : ℕ) : MeasurableSet {y : E | (n : ℝ) + 1 ≤ ‖y‖} :=
        isClosed_le continuous_const continuous_norm |>.measurableSet
      refine tendsto_integral_of_dominated_convergence
        (fun x : E ↦ 2 * D₀ ^ 2 + (1 / 2) * ‖fderiv ℝ φ x‖ ^ 2)
        (fun n ↦
          ((integrable_const (2 * D₀ ^ 2)).indicator (hind_meas n) |>.aestronglyMeasurable.congr
            (ae_of_all _ fun x ↦ by
              by_cases hx : (n : ℝ) + 1 ≤ ‖x‖ <;> simp [hx])).add
            (((integrable_const (1 / 4 : ℝ)).add ((integrable_const (1 / 4 : ℝ)).indicator
              (hind_meas n))).aestronglyMeasurable.mul hdf.aestronglyMeasurable |>.congr
              (ae_of_all _ fun x ↦ by
                by_cases hx : (n : ℝ) + 1 ≤ ‖x‖ <;> simp [hx])))
        ((integrable_const _).add (hdf.const_mul _))
        (fun n ↦ ae_of_all _ fun x ↦ by
          by_cases hx : (n : ℝ) + 1 ≤ ‖x‖
          · simp only [mem_ofPred_eq, hx, Set.indicator_of_mem, Pi.one_apply, mul_one,
              Real.norm_eq_abs]
            rw [abs_of_nonneg (by positivity)]
            linarith [sq_nonneg ‖fderiv ℝ φ x‖]
          · simp only [mem_ofPred_eq, hx, not_false_eq_true, Set.indicator_of_notMem, mul_zero,
              add_zero, Real.norm_eq_abs]
            rw [abs_of_nonneg (by positivity)]
            nlinarith [sq_nonneg D₀, sq_nonneg ‖fderiv ℝ φ x‖])
        (ae_of_all _ fun x ↦ by
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨K₀, hK₀⟩ := exists_nat_ge ‖x‖
          filter_upwards [eventually_ge_atTop K₀] with n hn
          have hnot : ¬ ((n : ℝ) + 1 ≤ ‖x‖) := by linarith [Nat.cast_le (α := ℝ).mpr hn]
          simp [hnot])
    have hfr : (∫ x : E, ‖∇ (fun y : E ↦ Real.log (ρU y / ρV y)) x‖ ^ 2 ∂μ) =
        ∫ x : E, ‖fderiv ℝ φ x‖ ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [TauCeti.norm_gradient_eq_norm_fderiv])
    have heq_target : (1 / (2 * κ_V)) * relativeFisherInfo μ ρU ρV =
        2 * (1 / κ_V) * ∫ x : E, (1 / 4 : ℝ) * ‖fderiv ℝ φ x‖ ^ 2 ∂μ := by
      rw [integral_const_mul, relativeFisherInfo_def, hfr]; ring
    rw [heq_target]; exact hlim_int.const_mul _
  rw [hkl_eq]; exact le_of_tendsto_of_tendsto' h_final_lhs h_final_rhs hstep_n

end BakryEmeryRelativeFisher

end Papers.arxiv_2609_18118

end

end
