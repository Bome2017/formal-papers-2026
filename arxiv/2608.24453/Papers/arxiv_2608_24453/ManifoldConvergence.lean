module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2608_24453.OttAntonsenManifolds
public import Papers.arxiv_2608_24453.UnstableManifold
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Convergence of Finite-Dimensional Unstable Manifolds to the Ott–Antonsen Manifolds

This module formalizes Section 4 (`MFL_CL_connection.tex`, Theorem `\label{conv_manifolds}` and the
following Remark) together with the continuum-limit Ott–Antonsen manifold definitions from
`Intro.tex` (`\eqref{CL_OA_Man}`, `\eqref{inv_CDF_1}`, `\eqref{inv_CDF_2}`) of Kuehn and Landi,
*Unstable Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold*
(`arXiv:2608.24453`), under standard Lean axioms.

## Main declarations

- `stepIndex`, `empiricalCircleMeasure`, `empiricalWasserstein`: empirical-measure lift $\mu^N$ into
  the $p$-Wasserstein space on $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$.
- `oaMeasure_eq_map_ansatzPhi`, `wassersteinEDist_empirical_ansatzPhiVec_le`: exact pushforward
  representation of $f_{\alpha,\beta}\,\mathrm{d}\theta$ by the continuous ansatz $\phi$ and the
  explicit $O((1 - \beta)^{-1} N^{-1})$ coupling bound in every $p$-Wasserstein metric ($p \ge 1$).
- `hausdorffDist_empirical_unstable_oaManifold_le`: estimate `\eqref{est_MFL}` for the $W_p$
  Hausdorff distance between $\mu^N(W^{\mathrm{u}}(\theta^N_q)_{\tilde{\beta}})$ and
  $\mathcal{M}_{\mathrm{OA},\tilde{\beta}}$.
- `stepLiftReal`, `stepLiftLp`, `stepLiftLpOf`: step-function lift operator $L_N$ into
  $L^\infty([0, 1])$ and $L^p([0, 1])$.
- `clIncoherentEquilibrium`, `clPhaseShift`, `clJumpPoint`, `clInvCDFBranch`, `clUnstableFunc`,
  `clUnstableFunc_eq_invCDF`, `clUnstableLp`, `clUnstableManifold`: continuum-limit Ott–Antonsen
  manifold $W^{\mathrm{u}}(y_{q-\pi})_{\tilde{\beta}}$ and its identification with
  `\eqref{CL_OA_Man}`–`\eqref{inv_CDF_2}`.
- `hausdorffDist_stepLift_unstable_clManifold_le`, `conv_manifolds`: estimate `\eqref{est_CL}` and
  combined Theorem `\label{conv_manifolds}`.
- `eLpNorm_le_eLpNorm_top_unitInterval`, `hausdorffDist_stepLift_unstable_clManifold_Lp_le`,
  `hausdorffDist_wasserstein_mono_of_le`, `hausdorffDist_wasserstein_le_pi_mul_rpow_of_le`:
  the Remark after Theorem `\label{conv_manifolds}` on $L^p$ monotonicity and $W_p$/$W_q$
  equivalence on $\mathbb{T}$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24453

/-- Positivity of `2 * π` for the circle `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPosManifoldConvergence : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma isProbabilityMeasure_volume_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma exists_int_add_mul_two_pi_mem_Icc' (x : ℝ) :
    ∃ m : ℤ, x + (m : ℝ) * (2 * Real.pi) ∈ Set.Icc (-Real.pi) Real.pi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine ⟨⌊(Real.pi - x) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have hlt := Int.sub_one_lt_floor ((Real.pi - x) / (2 * Real.pi))
    have hmul := (mul_lt_mul_iff_of_pos_right h2pi).mpr hlt
    rw [sub_mul, one_mul, div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith
  · have hle := Int.floor_le ((Real.pi - x) / (2 * Real.pi))
    have hmul := (mul_le_mul_iff_of_pos_right h2pi).mpr hle
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith

private lemma exists_int_add_mul_pi_mem_Icc' (x : ℝ) :
    ∃ m : ℤ, x + (m : ℝ) * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨⌊(Real.pi / 2 - x) / Real.pi⌋, ?_, ?_⟩
  · have hlt := Int.sub_one_lt_floor ((Real.pi / 2 - x) / Real.pi)
    have hmul := (mul_lt_mul_iff_of_pos_right hpi).mpr hlt
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hpi.ne'] at hmul
    linarith
  · have hle := Int.floor_le ((Real.pi / 2 - x) / Real.pi)
    have hmul := (mul_le_mul_iff_of_pos_right hpi).mpr hle
    rw [div_mul_cancel₀ _ hpi.ne'] at hmul
    linarith

private lemma dist_addCircle_mk_le (x y : ℝ) :
    dist (x : AddCircle (2 * Real.pi)) (y : AddCircle (2 * Real.pi)) ≤ |x - y| := by
  rw [dist_eq_norm]
  have hsub : (x : AddCircle (2 * Real.pi)) - (y : AddCircle (2 * Real.pi)) =
      ((x - y : ℝ) : AddCircle (2 * Real.pi)) := rfl
  rw [hsub]
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (m := x - y) :
      ‖((x - y : ℝ) : AddCircle (2 * Real.pi))‖ ≤ ‖x - y‖)

/-! ### 1. Partition Index and Empirical-Measure Lift `\mu^N` -/

section EmpiricalLift

/-- Partition index mapping `y ∈ [0, 1]` to the bin `i ∈ Fin N` with
`y ∈ [i / N, (i + 1) / N)` (and `N - 1` at `y = 1`). -/
noncomputable def stepIndex {N : ℕ} (hN : 1 ≤ N) (y : ℝ) : Fin N :=
  ⟨min (N - 1) (Nat.floor ((N : ℝ) * max 0 y)), by omega⟩

theorem stepIndex_def {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    stepIndex hN y = ⟨min (N - 1) (Nat.floor ((N : ℝ) * max 0 y)), by omega⟩ := by rfl

theorem stepIndex_eq_of_mem_Ico {N : ℕ} (hN : 1 ≤ N) (i : Fin N) {y : ℝ}
    (hy : y ∈ Set.Ico ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N)) :
    stepIndex hN y = i := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hy0 : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) hNpos.le) hy.1
  have hlo : (i : ℝ) ≤ (N : ℝ) * y := by
    have := (div_le_iff₀ hNpos).mp hy.1; linarith
  have hhi : (N : ℝ) * y < ((i : ℕ) : ℝ) + 1 := by
    have := (lt_div_iff₀ hNpos).mp hy.2; linarith
  have hfl : Nat.floor ((N : ℝ) * max 0 y) = (i : ℕ) := by
    rw [max_eq_right hy0]
    exact (Nat.floor_eq_iff (mul_nonneg hNpos.le hy0)).mpr ⟨hlo, hhi⟩
  ext
  simp [stepIndex_def, hfl, Nat.min_eq_right (by omega : (i : ℕ) ≤ N - 1)]

theorem stepIndex_one {N : ℕ} (hN : 1 ≤ N) :
    stepIndex hN 1 = ⟨N - 1, by omega⟩ := by
  ext
  simp [stepIndex_def, Nat.floor_natCast]

theorem stepIndex_eq_last_of_mem_Icc {N : ℕ} (hN : 1 ≤ N) {y : ℝ}
    (hy : y ∈ Set.Icc (((N - 1 : ℕ) : ℝ) / N) 1) :
    stepIndex hN y = ⟨N - 1, by omega⟩ := by
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · exact stepIndex_one hN
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have h1 : (((N - 1 : ℕ) + 1 : ℝ) / N) = 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel, div_self hNpos.ne']
    exact stepIndex_eq_of_mem_Ico hN ⟨N - 1, by omega⟩ ⟨hy.1, by simpa [h1] using hlt⟩

theorem measurable_stepIndex {N : ℕ} (hN : 1 ≤ N) : Measurable (stepIndex hN) := by
  have hfun : stepIndex hN =
      (fun k : ℕ ↦ (⟨min (N - 1) k, by omega⟩ : Fin N)) ∘
        (fun y : ℝ ↦ Nat.floor ((N : ℝ) * max 0 y)) := by
    ext y; rfl
  rw [hfun]
  exact measurable_from_top.comp
    ((Monotone.measurable Nat.floor_mono).comp
      (measurable_const.mul (measurable_const.max measurable_id)))

/-- Every point `y ∈ [0, 1]` lies within `1 / (2N)` of the midpoint node of its bin. -/
theorem abs_ansatzNode_stepIndex_sub_le {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |ansatzNode N (stepIndex hN y) - y| ≤ 1 / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · rw [stepIndex_one hN, ansatzNode_def, Fin.val_mk, Nat.cast_sub hN, Nat.cast_one]
    have hdiff : (2 * ((N : ℝ) - 1) + 1) / (2 * (N : ℝ)) - 1 = -(1 / (2 * (N : ℝ))) := by
      field_simp [hNpos.ne']; ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
  · set k : ℕ := Nat.floor ((N : ℝ) * y)
    have hk_lt : k < N := (Nat.floor_lt (mul_nonneg hNpos.le hy.1)).mpr (by nlinarith)
    have hk_lo : (k : ℝ) / N ≤ y := by
      rw [div_le_iff₀ hNpos, mul_comm]
      exact Nat.floor_le (mul_nonneg hNpos.le hy.1)
    have hk_hi : y < ((k : ℝ) + 1) / N := by
      rw [lt_div_iff₀ hNpos, mul_comm]
      exact Nat.lt_floor_add_one _
    have hidx : stepIndex hN y = ⟨k, hk_lt⟩ :=
      stepIndex_eq_of_mem_Ico hN ⟨k, hk_lt⟩ ⟨hk_lo, hk_hi⟩
    rw [hidx, ansatzNode_def, Fin.val_mk, abs_le]
    have hmid : (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) = (k : ℝ) / N + 1 / (2 * (N : ℝ)) := by
      field_simp [hNpos.ne']
    have hstep : ((k : ℝ) + 1) / N = (k : ℝ) / N + 1 / (N : ℝ) := by
      field_simp [hNpos.ne']
    have hhalf : 1 / (N : ℝ) = 2 * (1 / (2 * (N : ℝ))) := by
      field_simp [hNpos.ne']
    constructor <;> linarith

/-- Empirical-measure lift `\mu^N(\theta) = N^{-1} \sum_{i=1}^N \delta_{\theta_i}` on the circle
`AddCircle (2 * Real.pi)` (`MFL_CL_connection.tex`, lines 35–38). -/
noncomputable def empiricalCircleMeasure {N : ℕ} [NeZero N]
    (θ : Fin N → AddCircle (2 * Real.pi)) : Measure (AddCircle (2 * Real.pi)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype θ : Measure (AddCircle (2 * Real.pi)))

theorem empiricalCircleMeasure_def {N : ℕ} [NeZero N] (θ : Fin N → AddCircle (2 * Real.pi)) :
    empiricalCircleMeasure θ =
      (TauCeti.Probability.empiricalMeasureOfFintype θ : Measure (AddCircle (2 * Real.pi))) := by
  rfl

theorem isProbabilityMeasure_empiricalCircleMeasure {N : ℕ} [NeZero N]
    (θ : Fin N → AddCircle (2 * Real.pi)) :
    IsProbabilityMeasure (empiricalCircleMeasure θ) := by
  rw [empiricalCircleMeasure_def]
  infer_instance

theorem empiricalCircleMeasure_apply {N : ℕ} [NeZero N] (θ : Fin N → AddCircle (2 * Real.pi))
    {s : Set (AddCircle (2 * Real.pi))} (hs : MeasurableSet s) :
    empiricalCircleMeasure θ s =
      ((N : ℝ≥0∞)⁻¹) * ∑ i : Fin N, s.indicator (1 : AddCircle (2 * Real.pi) → ℝ≥0∞) (θ i) := by
  rw [empiricalCircleMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
    Fintype.card_fin]

theorem hasFiniteMoment_empiricalCircleMeasure (p : ℝ≥0∞) {N : ℕ} [NeZero N]
    (θ : Fin N → AddCircle (2 * Real.pi)) :
    TauCeti.HasFiniteMoment p (empiricalCircleMeasure θ) := by
  have : IsProbabilityMeasure (empiricalCircleMeasure θ) :=
    isProbabilityMeasure_empiricalCircleMeasure θ
  exact TauCeti.hasFiniteMoment_of_boundedSpace (p := p) (empiricalCircleMeasure θ)

/-- Empirical-measure lift viewed as an element of `TauCeti.WassersteinSpace p (AddCircle (2π))`. -/
noncomputable def empiricalWasserstein (p : ℝ≥0∞) {N : ℕ} [NeZero N]
    (θ : Fin N → AddCircle (2 * Real.pi)) :
    TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi)) :=
  let μ : ProbabilityMeasure (AddCircle (2 * Real.pi)) :=
    TauCeti.Probability.empiricalMeasureOfFintype θ
  TauCeti.WassersteinSpace.mk μ
    (TauCeti.hasFiniteMoment_of_boundedSpace (p := p) (μ : Measure (AddCircle (2 * Real.pi))))

theorem empiricalWasserstein_def (p : ℝ≥0∞) {N : ℕ} [NeZero N]
    (θ : Fin N → AddCircle (2 * Real.pi)) :
    empiricalWasserstein p θ =
      let μ : ProbabilityMeasure (AddCircle (2 * Real.pi)) :=
        TauCeti.Probability.empiricalMeasureOfFintype θ
      TauCeti.WassersteinSpace.mk μ
        (TauCeti.hasFiniteMoment_of_boundedSpace (p := p)
          (μ : Measure (AddCircle (2 * Real.pi)))) := by rfl

@[simp]
theorem empiricalWasserstein_apply (p : ℝ≥0∞) {N : ℕ} [NeZero N]
    (θ : Fin N → AddCircle (2 * Real.pi)) :
    (empiricalWasserstein p θ : ProbabilityMeasure (AddCircle (2 * Real.pi))) =
      TauCeti.Probability.empiricalMeasureOfFintype θ := by
  rw [empiricalWasserstein_def]
  exact TauCeti.WassersteinSpace.coe_mk _ _

/-- The empirical measure of `θ : Fin N → AddCircle (2π)` equals the pushforward of Lebesgue
measure on `[0, 1]` by the piecewise-constant step map `ξ ↦ θ (stepIndex hN ξ)`. -/
theorem empiricalCircleMeasure_eq_map_stepIndex {N : ℕ} [NeZero N]
    (θ : Fin N → AddCircle (2 * Real.pi)) :
    empiricalCircleMeasure θ =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun ξ ↦ θ (stepIndex (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) ξ)) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmeas : Measurable (fun ξ : ℝ ↦ θ (stepIndex hN ξ)) :=
    measurable_of_finite θ |>.comp (measurable_stepIndex hN)
  ext s hs
  rw [empiricalCircleMeasure_apply θ hs, Measure.map_apply hmeas hs,
    Measure.restrict_congr_set Ico_ae_eq_Icc.symm, Measure.restrict_apply (hmeas hs)]
  let bin : Fin N → Set ℝ := fun i ↦ Set.Ico ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N)
  have hIco_union : Set.Ico (0 : ℝ) 1 = ⋃ i : Fin N, bin i := by
    ext y
    simp only [Set.mem_Ico, Set.mem_iUnion, bin]
    constructor
    · intro ⟨hy0, hy1⟩
      set k : ℕ := Nat.floor ((N : ℝ) * y)
      have hk_lt : k < N := (Nat.floor_lt (mul_nonneg hNpos.le hy0)).mpr (by nlinarith)
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hNpos, mul_comm]; exact Nat.floor_le (mul_nonneg hNpos.le hy0)
      · rw [lt_div_iff₀ hNpos, mul_comm]; exact Nat.lt_floor_add_one _
    · rintro ⟨i, hlo, hhi⟩
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hNpos.le) hlo, ?_⟩
      have hi1 : ((i : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt
      exact lt_of_lt_of_le hhi ((div_le_one hNpos).mpr hi1)
  have hdisj :
      Pairwise (Disjoint on fun i : Fin N ↦ (fun ξ ↦ θ (stepIndex hN ξ)) ⁻¹' s ∩ bin i) := by
    intro i j hij
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    rw [Set.disjoint_left]
    intro y hyi hyj
    have h1 := stepIndex_eq_of_mem_Ico hN i hyi
    have h2 := stepIndex_eq_of_mem_Ico hN j hyj
    exact hij (h1.symm.trans h2)
  rw [hIco_union, Set.inter_iUnion,
    measure_iUnion hdisj (fun i ↦ (hmeas hs).inter measurableSet_Ico),
    tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : θ i ∈ s
  · have hset : (fun ξ ↦ θ (stepIndex hN ξ)) ⁻¹' s ∩ bin i = bin i := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
      intro hy; rw [stepIndex_eq_of_mem_Ico hN i hy]; exact hi
    rw [hset, Real.volume_Ico, Set.indicator_of_mem hi, Pi.one_apply, mul_one]
    have hsub : (((i : ℕ) + 1 : ℝ) / N) - ((i : ℝ) / N) = (N : ℝ)⁻¹ := by
      field_simp [hNpos.ne']; ring
    rw [hsub, ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  · have hset : (fun ξ ↦ θ (stepIndex hN ξ)) ⁻¹' s ∩ bin i = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hy hbin; rw [stepIndex_eq_of_mem_Ico hN i hbin] at hy; exact hi hy
    rw [hset, measure_empty, Set.indicator_of_notMem hi, mul_zero]

end EmpiricalLift

/-! ### 2. Pushforward Representation of `oaMeasure` and Direct `W_p` Bound (`\eqref{est_MFL}`) -/

section WassersteinConvergence

private lemma deriv_ansatzPhi_mul_oaDensityReal (α A : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (ξ : ℝ) :
    deriv (ansatzPhi α β A) ξ * oaDensityReal α β (ansatzPhi α β A ξ) = 1 := by
  have h1β : 1 - β ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - β ^ 2).ne'
  have hden : 1 - 2 * β * Real.cos (α + ansatzPhi α β A ξ) + β ^ 2 ≠ 0 :=
    (oaDensityReal_denom_pos hβ0 hβ1 _).ne'
  rw [(hasDerivAt_ansatzPhi_xi hβ0 hβ1 α A ξ).deriv, mul_div_assoc,
    one_sub_sq_div_eq_cos_ansatzPhi hβ0 hβ1 α A ξ, oaDensityReal_def,
    add_comm (ansatzPhi α β A ξ) α]
  field_simp [Real.two_pi_pos.ne', h1β, hden]

/-- Exact pushforward identity: for every `α, A ∈ ℝ` and `β ∈ [0, 1)`, the Ott–Antonsen measure
`oaMeasure α β` is the pushforward of Lebesgue measure on `[0, 1]` by the continuous ansatz
`ξ ↦ (ansatzPhi α β A ξ : AddCircle (2 * Real.pi))`. -/
theorem oaMeasure_eq_map_ansatzPhi (α A : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    oaMeasure α β =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun ξ ↦ (ansatzPhi α β A ξ : AddCircle (2 * Real.pi))) := by
  let φ : ℝ → ℝ := ansatzPhi α β A
  let T : ℝ → AddCircle (2 * Real.pi) := fun ξ ↦ (φ ξ : AddCircle (2 * Real.pi))
  have hφ_cont : Continuous φ := (lipschitzWith_ansatzPhi_xi hβ0 hβ1 α A).continuous
  have hφ_mono : StrictMono φ := strictMono_ansatzPhi_xi hβ0 hβ1 α A
  have hT_meas : Measurable T := AddCircle.measurable_mk'.comp hφ_cont.measurable
  have hφ1 : φ 1 = φ 0 + 2 * Real.pi := by
    dsimp [φ]
    rw [ansatzPhi_def, ansatzPhi_def, show (1 : ℝ) = 0 + 1 by norm_num, ansatzVarphi_shift_one]
    ring
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (φ 0) (φ 0 + 2 * Real.pi) := by
    rw [← hφ1]
    ext y
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨hφ_mono hx0, hφ_mono hx1⟩
    · rintro ⟨hy0, hy1⟩
      have hmem : y ∈ Set.Icc (φ 0) (φ 1) := ⟨hy0.le, hy1.le⟩
      obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hmem
      refine ⟨x, ⟨?_, ?_⟩, hfx⟩
      · rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
        · exact absurd hfx hy0.ne
        · exact hlt
      · rcases eq_or_lt_of_le hxIcc.2 with rfl | hlt
        · exact absurd hfx hy1.ne'
        · exact hlt
  ext s hs
  rw [Measure.map_apply hT_meas hs, oaMeasure_apply α β hs, ← lintegral_indicator hs,
    ← AddCircle.lintegral_preimage (T := 2 * Real.pi) (φ 0)]
  have hIoc_Ioo :
      ∫⁻ x in Set.Ioc (φ 0) (φ 0 + 2 * Real.pi),
          s.indicator (fun θ ↦ ENNReal.ofReal (oaDensity α β θ)) (x : AddCircle (2 * Real.pi)) =
        ∫⁻ x in Set.Ioo (φ 0) (φ 0 + 2 * Real.pi),
          s.indicator (fun θ ↦ ENNReal.ofReal (oaDensity α β θ)) (x : AddCircle (2 * Real.pi)) :=
    setLIntegral_congr Ioo_ae_eq_Ioc.symm
  rw [hIoc_Ioo, ← himg]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Set.Ioo (0 : ℝ) 1) (f := φ) (f' := deriv φ) measurableSet_Ioo
    (fun x _ ↦ (hasDerivAt_ansatzPhi_xi hβ0 hβ1 α A x).differentiableAt.hasDerivAt.hasDerivWithinAt)
    hφ_mono.injective.injOn
    (fun y ↦ s.indicator (fun θ ↦ ENNReal.ofReal (oaDensity α β θ)) (y : AddCircle (2 * Real.pi)))
  rw [hcov]
  have hpoint : ∀ ξ : ℝ,
      ENNReal.ofReal |deriv φ ξ| *
          s.indicator (fun θ ↦ ENNReal.ofReal (oaDensity α β θ)) (φ ξ : AddCircle (2 * Real.pi)) =
        (T ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) ξ := fun ξ ↦ by
    by_cases hξ : T ξ ∈ s
    · have hpos : 0 < deriv φ ξ :=
        let hb := deriv_ansatzPhi_xi_bounds hβ0 hβ1 α A ξ; lt_of_lt_of_le hb.1 hb.2.1
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem (Set.mem_preimage.mpr hξ), Pi.one_apply,
        abs_of_pos hpos, oaDensity_mk, ← ENNReal.ofReal_mul hpos.le,
        deriv_ansatzPhi_mul_oaDensityReal α A hβ0 hβ1 ξ, ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hξ),
        mul_zero]
  rw [show (∫⁻ ξ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv φ ξ| *
      s.indicator (fun θ ↦ ENNReal.ofReal (oaDensity α β θ)) (φ ξ : AddCircle (2 * Real.pi))) =
      ∫⁻ ξ in Set.Ioo (0 : ℝ) 1, (T ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) ξ from
    lintegral_congr hpoint]
  rw [lintegral_indicator (hT_meas hs), show (fun a : ℝ ↦ (1 : ℝ → ℝ≥0∞) a) = fun _ ↦ 1 from rfl,
    setLIntegral_one, Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Explicit extended $p$-Wasserstein coupling bound between the empirical measure of the discrete
ansatz `ansatzPhiVec N α β A` and the Ott–Antonsen measure `oaMeasure α β`, valid for all
`p : ℝ≥0∞`, all `N ≥ 1`, `β ∈ [0, 1)`, and `α, A ∈ ℝ`. -/
theorem wassersteinEDist_empirical_ansatzPhiVec_le_ofReal (p : ℝ≥0∞)
    {N : ℕ} [NeZero N] (α A : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    TauCeti.wassersteinEDist p
        (empiricalCircleMeasure (torusProj (ansatzPhiVec N α β A))) (oaMeasure α β) ≤
      ENNReal.ofReal ((Real.pi * (1 + β) / (1 - β)) / N) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1m : 0 < 1 - β := sub_pos.mpr hβ1
  set μU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μU := isProbabilityMeasure_volume_Icc_zero_one
  let S : ℝ → AddCircle (2 * Real.pi) := fun ξ ↦ torusProj (ansatzPhiVec N α β A) (stepIndex hN ξ)
  let T : ℝ → AddCircle (2 * Real.pi) := fun ξ ↦ (ansatzPhi α β A ξ : AddCircle (2 * Real.pi))
  have hS_meas : Measurable S :=
    (measurable_of_finite _).comp (measurable_stepIndex hN)
  have hT_meas : Measurable T :=
    AddCircle.measurable_mk'.comp (lipschitzWith_ansatzPhi_xi hβ0 hβ1 α A).continuous.measurable
  rw [empiricalCircleMeasure_eq_map_stepIndex, oaMeasure_eq_map_ansatzPhi α A hβ0 hβ1]
  have hdiag_meas : Measurable (fun ξ : ℝ ↦ (ξ, ξ)) := measurable_id.prodMk measurable_id
  have hcoup : TauCeti.IsCoupling (μU.map fun ξ ↦ (ξ, ξ)) μU μU :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas, Function.comp_def]; simp,
     by rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas, Function.comp_def]; simp⟩
  have hW := TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist (p := p) hcoup
    measurable_edist hS_meas.aemeasurable hT_meas.aemeasurable
  refine hW.trans ?_
  let C : ℝ := (Real.pi * (1 + β) / (1 - β)) / N
  have hC_nn : 0 ≤ C := by positivity
  have hfun_meas : Measurable (fun z : ℝ × ℝ ↦ edist (S z.1) (T z.2)) :=
    measurable_edist.comp ((hS_meas.comp measurable_fst).prodMk (hT_meas.comp measurable_snd))
  have hmeas_bd : MeasurableSet {z : ℝ × ℝ | ‖edist (S z.1) (T z.2)‖ₑ ≤ ENNReal.ofReal C} :=
    measurableSet_le hfun_meas measurable_const
  have hae : ∀ᵐ z ∂(μU.map fun ξ ↦ (ξ, ξ)),
      ‖edist (S z.1) (T z.2)‖ₑ ≤ ENNReal.ofReal C := by
    rw [ae_map_iff hdiag_meas.aemeasurable hmeas_bd]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    change edist (S ξ) (T ξ) ≤ ENNReal.ofReal C
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdist : dist (S ξ) (T ξ) ≤ |ansatzPhi α β A (ansatzNode N (stepIndex hN ξ)) -
        ansatzPhi α β A ξ| := by
      simpa [S, T, torusProj_def, ansatzPhiVec_apply, ansatzPhiNode_def] using
        dist_addCircle_mk_le (ansatzPhi α β A (ansatzNode N (stepIndex hN ξ))) (ansatzPhi α β A ξ)
    have hlip := (lipschitzWith_ansatzPhi_xi hβ0 hβ1 α A).dist_le_mul
      (ansatzNode N (stepIndex hN ξ)) ξ
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hstep := abs_ansatzNode_stepIndex_sub_le hN hξ
    calc dist (S ξ) (T ξ)
        ≤ (2 * Real.pi * (1 + β) / (1 - β)) * |ansatzNode N (stepIndex hN ξ) - ξ| :=
          hdist.trans hlip
      _ ≤ (2 * Real.pi * (1 + β) / (1 - β)) * (1 / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = C := by dsimp [C]; field_simp [hNpos.ne', h1m.ne']
  have hprob : IsProbabilityMeasure (μU.map fun ξ ↦ (ξ, ξ)) :=
    ⟨by rw [Measure.map_apply hdiag_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmono : eLpNorm (fun z : ℝ × ℝ ↦ edist (S z.1) (T z.2)) p (μU.map fun ξ ↦ (ξ, ξ)) ≤
      eLpNorm (fun z : ℝ × ℝ ↦ edist (S z.1) (T z.2)) ⊤ (μU.map fun ξ ↦ (ξ, ξ)) := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := μU.map fun ξ ↦ (ξ, ξ))
      (f := fun z : ℝ × ℝ ↦ edist (S z.1) (T z.2)) (p := p) (q := ⊤) le_top
    simpa using h
  refine hmono.trans ?_
  have hfun_aesm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ edist (S z.1) (T z.2))
      (μU.map fun ξ ↦ (ξ, ξ)) := hfun_meas.aestronglyMeasurable
  rw [eLpNorm_exponent_top hfun_aesm]
  exact eLpNormEssSup_le_of_ae_eNorm_bound hae

/-- Real-valued $p$-Wasserstein approximation bound between the empirical measure of
`ansatzPhiVec N α β A` and `oaMeasure α β`, for every `p : ℝ`, `N ≥ 1`, `β ∈ [0, 1)`, `α, A ∈ ℝ`. -/
theorem wassersteinEDist_empirical_ansatzPhiVec_le (p : ℝ)
    {N : ℕ} [NeZero N] (α A : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (empiricalCircleMeasure (torusProj (ansatzPhiVec N α β A))) (oaMeasure α β)).toReal ≤
      (Real.pi * (1 + β) / (1 - β)) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1m : 0 < 1 - β := sub_pos.mpr hβ1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (wassersteinEDist_empirical_ansatzPhiVec_le_ofReal (ENNReal.ofReal p) α A hβ0 hβ1)

/-- Distance bound in `TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi))` between the empirical
lift of `ansatzPhiVec N α β A` and `oaWasserstein p α β`. -/
theorem dist_empiricalWasserstein_ansatzPhiVec_oaWasserstein_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {N : ℕ} [NeZero N] (α A : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    dist (empiricalWasserstein p (torusProj (ansatzPhiVec N α β A)))
        (oaWasserstein p α β hβ0 hβ1) ≤
      (Real.pi * (1 + β) / (1 - β)) / N := by
  rw [TauCeti.WassersteinSpace.dist_def, empiricalWasserstein_apply, oaWasserstein_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1m : 0 < 1 - β := sub_pos.mpr hβ1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (wassersteinEDist_empirical_ansatzPhiVec_le_ofReal p α A hβ0 hβ1)

/-- First part of Theorem `\label{conv_manifolds}` (`\eqref{est_MFL}`): explicit $O(N^{-1})$
bound on the $p$-Wasserstein Hausdorff distance between the empirically lifted restricted unstable
manifold $\mu^N(W^{\mathrm{u}}(\theta^N_q)_{\tilde{\beta}})$ and the restricted Ott–Antonsen
manifold $\mathcal{M}_{\mathrm{OA},\tilde{\beta}}$. -/
theorem hausdorffDist_empirical_unstable_oaManifold_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {N : ℕ} [NeZero N] (q : AddCircle (2 * Real.pi)) {βtilde : ℝ}
    (hβt0 : 0 ≤ βtilde) (hβt1 : βtilde < 1) :
    Metric.hausdorffDist
        (empiricalWasserstein p '' unstableParamSetRestricted N q βtilde)
        (oaManifold p βtilde hβt1) ≤
      (Real.pi * (1 + βtilde) / (1 - βtilde)) / N := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1mt : 0 < 1 - βtilde := sub_pos.mpr hβt1
  have hmono : ∀ {β : ℝ}, 0 ≤ β → β ≤ βtilde →
      (Real.pi * (1 + β) / (1 - β)) / N ≤ (Real.pi * (1 + βtilde) / (1 - βtilde)) / N := by
    intro β hβ0 hβle
    have h1m : 0 < 1 - β := sub_pos.mpr (lt_of_le_of_lt hβle hβt1)
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    rw [div_le_div_iff₀ h1m h1mt]
    nlinarith [Real.pi_pos]
  obtain ⟨q₀, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro μ ⟨θ, hθ, rfl⟩
    rw [mem_unstableParamSetRestricted_iff] at hθ
    obtain ⟨α, hα, β, hβ, A, _, rfl, _⟩ := hθ
    refine ⟨oaWasserstein p α β hβ.1.1 (lt_of_le_of_lt hβ.1.2 hβt1), ?_, ?_⟩
    · exact (mem_oaManifold_iff p βtilde hβt1 _).mpr ⟨α, hα, β, hβ.1.1, hβ.1.2, rfl⟩
    · exact (dist_empiricalWasserstein_ansatzPhiVec_oaWasserstein_le α A hβ.1.1
        (lt_of_le_of_lt hβ.1.2 hβt1)).trans (hmono hβ.1.1 hβ.1.2)
  · rintro ν hν
    rw [mem_oaManifold_iff] at hν
    obtain ⟨α, hα, β, hβ0, hβle, rfl⟩ := hν
    have hβ1 : β < 1 := lt_of_le_of_lt hβle hβt1
    obtain ⟨A, hA, hmean⟩ := exists_A_meanPhase_eq hN hβ0 hβ1 α q₀
    refine ⟨empiricalWasserstein p (torusProj (ansatzPhiVec N α β A)), ?_, ?_⟩
    · exact ⟨torusProj (ansatzPhiVec N α β A),
        mem_unstableParamSetRestricted_iff.mpr
          ⟨α, hα, β, ⟨⟨hβ0, hβle⟩, ⟨hβ0, hβ1⟩⟩, A, hA, rfl, hmean⟩, rfl⟩
    · rw [dist_comm]
      exact (dist_empiricalWasserstein_ansatzPhiVec_oaWasserstein_le α A hβ0 hβ1).trans
        (hmono hβ0 hβle)

end WassersteinConvergence

/-! ### 3. Step-Function Lift `L_N` and Continuum-Limit Manifold `W^u(y_{q-\pi})` -/

section ContinuumLimitManifold

/-- Real-valued step-function lift `L_N(x)(y) = x_i` on bin `I_i` (`MFL_CL_connection.tex`,
lines 39–47). -/
noncomputable def stepLiftReal {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) (y : ℝ) : ℝ :=
  x (stepIndex hN y)

theorem stepLiftReal_def {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) (y : ℝ) :
    stepLiftReal hN x y = x (stepIndex hN y) := by rfl

theorem stepLiftReal_apply_Ico {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N)
    {y : ℝ} (hy : y ∈ Set.Ico ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N)) :
    stepLiftReal hN x y = x i := by
  rw [stepLiftReal_def, stepIndex_eq_of_mem_Ico hN i hy]

theorem stepLiftReal_apply_last_Icc {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) {y : ℝ}
    (hy : y ∈ Set.Icc (((N - 1 : ℕ) : ℝ) / N) 1) :
    stepLiftReal hN x y = x ⟨N - 1, by omega⟩ := by
  rw [stepLiftReal_def, stepIndex_eq_last_of_mem_Icc hN hy]

theorem measurable_stepLiftReal {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    Measurable (stepLiftReal hN x) :=
  (measurable_of_finite (fun i : Fin N ↦ x i)).comp (measurable_stepIndex hN)

theorem memLp_stepLiftReal {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) (p : ℝ≥0∞) :
    MemLp (stepLiftReal hN x) p (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc_zero_one
  have htop : MemLp (stepLiftReal hN x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    memLp_top_of_bound (measurable_stepLiftReal hN x).aestronglyMeasurable ‖x‖
      (.of_forall fun y ↦ by
        rw [stepLiftReal_def]
        exact PiLp.norm_apply_le x (stepIndex hN y))
  exact htop.mono_exponent le_top

/-- Step-function lift `L_N : ℝ^N → L^p([0, 1])` for any exponent `p : ℝ≥0∞`. -/
noncomputable def stepLiftLpOf (p : ℝ≥0∞) {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_stepLiftReal hN x p).toLp (stepLiftReal hN x)

theorem stepLiftLpOf_def (p : ℝ≥0∞) {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    stepLiftLpOf p hN x = (memLp_stepLiftReal hN x p).toLp (stepLiftReal hN x) := by rfl

/-- Step-function lift `L_N : ℝ^N → L^∞([0, 1])` (`MFL_CL_connection.tex`, lines 39–47). -/
noncomputable def stepLiftLp {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  stepLiftLpOf ⊤ hN x

theorem stepLiftLp_def {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    stepLiftLp hN x = stepLiftLpOf ⊤ hN x := by rfl

/-- Continuum-limit incoherent equilibrium `y_q(ξ) = 2π ξ + q` (`Intro.tex`, line 70). -/
noncomputable def clIncoherentEquilibrium (q ξ : ℝ) : ℝ :=
  2 * Real.pi * ξ + q

theorem clIncoherentEquilibrium_def (q ξ : ℝ) :
    clIncoherentEquilibrium q ξ = 2 * Real.pi * ξ + q := by rfl

/-- Phase shift `C(α, β) = -(1 / π) arctan(β sin α / (1 - β cos α))` of `\eqref{CL_OA_Man}`. -/
noncomputable def clPhaseShift (α β : ℝ) : ℝ :=
  -(1 / Real.pi) * Real.arctan (β * Real.sin α / (1 - β * Real.cos α))

theorem clPhaseShift_def (α β : ℝ) :
    clPhaseShift α β = -(1 / Real.pi) * Real.arctan (β * Real.sin α / (1 - β * Real.cos α)) := by
  rfl

/-- Branch-cut location `c(α, β) = 1 / 2 - (1 / π) arctan(((1 + β) / (1 - β)) tan(α / 2))` of
`\eqref{inv_CDF_1}`. -/
noncomputable def clJumpPoint (α β : ℝ) : ℝ :=
  1 / 2 - (1 / Real.pi) * Real.arctan ((1 + β) / (1 - β) * Real.tan (α / 2))

theorem clJumpPoint_def (α β : ℝ) :
    clJumpPoint α β =
      1 / 2 - (1 / Real.pi) * Real.arctan ((1 + β) / (1 - β) * Real.tan (α / 2)) := by rfl

/-- Principal inverse-CDF branch `G_{α, β}(ξ)` of `\eqref{inv_CDF_2}`. -/
noncomputable def clInvCDFBranch (α β ξ : ℝ) : ℝ :=
  2 * Real.arctan ((1 - β) / (1 + β) *
    Real.tan (Real.pi * ξ + Real.arctan ((1 + β) / (1 - β) * Real.tan (α / 2)))) - α

theorem clInvCDFBranch_def (α β ξ : ℝ) :
    clInvCDFBranch α β ξ =
      2 * Real.arctan ((1 - β) / (1 + β) *
        Real.tan (Real.pi * ξ + Real.arctan ((1 + β) / (1 - β) * Real.tan (α / 2)))) - α := by rfl

/-- Smooth global element `g_{α, β}(ξ)` of the continuum-limit Ott–Antonsen manifold
`W^u(y_{q-π})` (`Intro.tex` `\eqref{CL_OA_Man}`, `MFL_CL_connection.tex` line 81). -/
noncomputable def clUnstableFunc (q α β ξ : ℝ) : ℝ :=
  ansatzPhi α β ((q + α - Real.pi) / 2) ξ

theorem clUnstableFunc_def (q α β ξ : ℝ) :
    clUnstableFunc q α β ξ = ansatzPhi α β ((q + α - Real.pi) / 2) ξ := by rfl

@[simp]
theorem clUnstableFunc_beta_zero (q α ξ : ℝ) :
    clUnstableFunc q α 0 ξ = clIncoherentEquilibrium (q - Real.pi) ξ := by
  rw [clUnstableFunc_def, ansatzPhi_def, ansatzVarphi_beta_zero, clIncoherentEquilibrium_def]
  ring

theorem clUnstableFunc_add_two_pi (q α β ξ : ℝ) :
    clUnstableFunc q (α + 2 * Real.pi) β ξ = clUnstableFunc q α β ξ := by
  rw [clUnstableFunc_def, clUnstableFunc_def,
    show (q + (α + 2 * Real.pi) - Real.pi) / 2 = (q + α - Real.pi) / 2 + Real.pi by ring,
    ansatzPhi_shift_two_pi_pi]

theorem clUnstableFunc_add_int_mul_two_pi (q α β ξ : ℝ) (m : ℤ) :
    clUnstableFunc q (α + (m : ℝ) * (2 * Real.pi)) β ξ = clUnstableFunc q α β ξ := by
  induction m using Int.induction_on generalizing α with
  | zero => simp
  | succ k ih =>
    have ih' := ih α
    push_cast at ih' ⊢
    rw [show α + ((k : ℝ) + 1) * (2 * Real.pi) = (α + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by
      ring, clUnstableFunc_add_two_pi, ih']
  | pred k ih =>
    have ih' := ih α
    push_cast at ih' ⊢
    have hstep := clUnstableFunc_add_two_pi q (α - ((k : ℝ) + 1) * (2 * Real.pi)) β ξ
    rw [show α - ((k : ℝ) + 1) * (2 * Real.pi) + 2 * Real.pi =
      α + -((k : ℝ)) * (2 * Real.pi) by ring] at hstep
    rw [show α + (-((k : ℝ)) - 1) * (2 * Real.pi) = α - ((k : ℝ) + 1) * (2 * Real.pi) by ring,
      ← hstep, ih']

/-- Every element `g_{α, β} ∈ W^u(y_{q-π})` has exact spatial mean `q` over `[0, 1]`. -/
theorem integral_clUnstableFunc {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (q α : ℝ) :
    ∫ ξ in (0 : ℝ)..1, clUnstableFunc q α β ξ = q := by
  simp_rw [clUnstableFunc_def]
  rw [integral_ansatzPhi hβ0 hβ1]
  ring

/-- Exact identification of `clUnstableFunc q α β ξ` with the inverse-CDF formula
`\eqref{CL_OA_Man}`–`\eqref{inv_CDF_2}` on the two branches separated by `c(α, β)`. -/
theorem clUnstableFunc_eq_invCDF {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {α : ℝ}
    (hα1 : -Real.pi < α) (hα2 : α < Real.pi) (q ξ : ℝ) :
    let z : ℝ := ξ + clPhaseShift α β + (q - Real.pi) / (2 * Real.pi)
    (z ∈ Set.Ioo (clJumpPoint α β - 1) (clJumpPoint α β) →
      clUnstableFunc q α β ξ = clInvCDFBranch α β z) ∧
    (z ∈ Set.Ioo (clJumpPoint α β) (clJumpPoint α β + 1) →
      clUnstableFunc q α β ξ = clInvCDFBranch α β z + 2 * Real.pi) := by
  intro z
  have htrig := arctan_tan_half_sub_arctan hβ0 hβ1 hα1 hα2
  have harg : Real.pi * z + Real.arctan ((1 + β) / (1 - β) * Real.tan (α / 2)) =
      Real.pi * ξ + (q + α - Real.pi) / 2 := by
    dsimp [z]
    rw [clPhaseShift_def]
    have h1 : Real.pi * (-(1 / Real.pi) *
        Real.arctan (β * Real.sin α / (1 - β * Real.cos α))) =
        -Real.arctan (β * Real.sin α / (1 - β * Real.cos α)) := by
      field_simp [Real.pi_pos.ne']
    have h2 : Real.pi * ((q - Real.pi) / (2 * Real.pi)) = (q - Real.pi) / 2 := by
      field_simp [Real.pi_pos.ne']
    rw [mul_add, mul_add, h1, h2]
    linarith
  have hjmp : Real.pi * clJumpPoint α β + Real.arctan ((1 + β) / (1 - β) * Real.tan (α / 2)) =
      Real.pi / 2 := by
    rw [clJumpPoint_def]
    field_simp [Real.pi_pos.ne']
    ring
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hk : Real.pi * ξ + (q + α - Real.pi) / 2 ∈
        Set.Ioo (Real.pi * ((0 : ℤ) - 1 / 2)) (Real.pi * ((0 : ℤ) + 1 / 2)) := by
      rw [← harg]; push_cast
      have hlo : Real.pi * (clJumpPoint α β - 1) < Real.pi * z :=
        mul_lt_mul_of_pos_left hz.1 Real.pi_pos
      have hhi : Real.pi * z < Real.pi * clJumpPoint α β :=
        mul_lt_mul_of_pos_left hz.2 Real.pi_pos
      exact ⟨by linarith, by linarith⟩
    rw [clUnstableFunc_def, ansatzPhi_def,
      ansatzVarphi_eq_two_arctan_tan hβ0 hβ1 ((q + α - Real.pi) / 2) ξ 0 hk, clInvCDFBranch_def,
      harg]
    simp
  · have hk : Real.pi * ξ + (q + α - Real.pi) / 2 ∈
        Set.Ioo (Real.pi * ((1 : ℤ) - 1 / 2)) (Real.pi * ((1 : ℤ) + 1 / 2)) := by
      rw [← harg]; push_cast
      have hlo : Real.pi * clJumpPoint α β < Real.pi * z :=
        mul_lt_mul_of_pos_left hz.1 Real.pi_pos
      have hhi : Real.pi * z < Real.pi * (clJumpPoint α β + 1) :=
        mul_lt_mul_of_pos_left hz.2 Real.pi_pos
      exact ⟨by linarith, by linarith⟩
    rw [clUnstableFunc_def, ansatzPhi_def,
      ansatzVarphi_eq_two_arctan_tan hβ0 hβ1 ((q + α - Real.pi) / 2) ξ 1 hk, clInvCDFBranch_def,
      harg]
    push_cast; ring

@[continuity, fun_prop]
theorem continuous_clUnstableFunc (q α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Continuous (clUnstableFunc q α β) := by
  simpa only [funext (clUnstableFunc_def q α β)] using
    (lipschitzWith_ansatzPhi_xi hβ0 hβ1 α ((q + α - Real.pi) / 2)).continuous

theorem memLp_clUnstableFunc (q α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p : ℝ≥0∞) :
    MemLp (clUnstableFunc q α β) p (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc_zero_one
  have hcont := continuous_clUnstableFunc q α hβ0 hβ1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have htop : MemLp (clUnstableFunc q α β) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    memLp_top_of_bound hcont.aestronglyMeasurable M
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ; exact hM ξ hξ)
  exact htop.mono_exponent le_top

/-- Element `g_{α, β}` of the continuum-limit Ott–Antonsen manifold in `L^p([0, 1])`. -/
noncomputable def clUnstableLpOf (p : ℝ≥0∞) (q α β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_clUnstableFunc q α hβ0 hβ1 p).toLp (clUnstableFunc q α β)

theorem clUnstableLpOf_def (p : ℝ≥0∞) (q α β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    clUnstableLpOf p q α β hβ0 hβ1 =
      (memLp_clUnstableFunc q α hβ0 hβ1 p).toLp (clUnstableFunc q α β) := by rfl

theorem clUnstableLpOf_add_int_mul_two_pi (p : ℝ≥0∞) (q α : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : ℤ) :
    clUnstableLpOf p q (α + (m : ℝ) * (2 * Real.pi)) β hβ0 hβ1 =
      clUnstableLpOf p q α β hβ0 hβ1 := by
  apply Lp.ext
  filter_upwards [(memLp_clUnstableFunc q (α + (m : ℝ) * (2 * Real.pi)) hβ0 hβ1 p).coeFn_toLp,
    (memLp_clUnstableFunc q α hβ0 hβ1 p).coeFn_toLp] with ξ h1 h2
  rw [clUnstableLpOf_def, clUnstableLpOf_def]
  exact h1.trans ((clUnstableFunc_add_int_mul_two_pi q α β ξ m).trans h2.symm)

/-- Element `g_{α, β}` of the continuum-limit Ott–Antonsen manifold in `L^∞([0, 1])`. -/
noncomputable def clUnstableLp (q α β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  clUnstableLpOf ⊤ q α β hβ0 hβ1

theorem clUnstableLp_def (q α β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    clUnstableLp q α β hβ0 hβ1 = clUnstableLpOf ⊤ q α β hβ0 hβ1 := by rfl

/-- Restricted continuum-limit Ott–Antonsen manifold `W^u(y_{q-π})_{βtilde}` in `L^p([0, 1])`. -/
def clUnstableManifoldLp (p : ℝ≥0∞) (q βtilde : ℝ) (hβt1 : βtilde < 1) :
    Set (Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  { g | ∃ α ∈ Set.Icc (-Real.pi) Real.pi, ∃ β : ℝ, ∃ hβ0 : 0 ≤ β, ∃ hβle : β ≤ βtilde,
    g = clUnstableLpOf p q α β hβ0 (lt_of_le_of_lt hβle hβt1) }

theorem clUnstableManifoldLp_def (p : ℝ≥0∞) (q βtilde : ℝ) (hβt1 : βtilde < 1) :
    clUnstableManifoldLp p q βtilde hβt1 =
      { g | ∃ α ∈ Set.Icc (-Real.pi) Real.pi, ∃ β : ℝ, ∃ hβ0 : 0 ≤ β, ∃ hβle : β ≤ βtilde,
        g = clUnstableLpOf p q α β hβ0 (lt_of_le_of_lt hβle hβt1) } := by rfl

@[simp]
theorem mem_clUnstableManifoldLp_iff (p : ℝ≥0∞) (q βtilde : ℝ) (hβt1 : βtilde < 1)
    (g : Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    g ∈ clUnstableManifoldLp p q βtilde hβt1 ↔
      ∃ α ∈ Set.Icc (-Real.pi) Real.pi, ∃ β : ℝ, ∃ hβ0 : 0 ≤ β, ∃ hβle : β ≤ βtilde,
        g = clUnstableLpOf p q α β hβ0 (lt_of_le_of_lt hβle hβt1) := Iff.rfl

/-- Restricted continuum-limit Ott–Antonsen manifold `W^u(y_{q-π})_{βtilde}` in `L^∞([0, 1])`. -/
def clUnstableManifold (q βtilde : ℝ) (hβt1 : βtilde < 1) :
    Set (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  clUnstableManifoldLp ⊤ q βtilde hβt1

theorem clUnstableManifold_def (q βtilde : ℝ) (hβt1 : βtilde < 1) :
    clUnstableManifold q βtilde hβt1 = clUnstableManifoldLp ⊤ q βtilde hβt1 := by rfl

@[simp]
theorem mem_clUnstableManifold_iff (q βtilde : ℝ) (hβt1 : βtilde < 1)
    (g : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    g ∈ clUnstableManifold q βtilde hβt1 ↔
      ∃ α ∈ Set.Icc (-Real.pi) Real.pi, ∃ β : ℝ, ∃ hβ0 : 0 ≤ β, ∃ hβle : β ≤ βtilde,
        g = clUnstableLp q α β hβ0 (lt_of_le_of_lt hβle hβt1) := Iff.rfl

end ContinuumLimitManifold

/-! ### 4. Continuum-Limit Convergence (`\eqref{est_CL}`), Theorem `conv_manifolds`, and Remark -/

section ContinuumConvergenceAndRemark

/-- Pointwise uniform error bound on `[0, 1]` between the step-function lift of
`unstableRealVec N q β A` and the continuum-limit manifold element `g_{-q + 2A + π, β}`. -/
theorem abs_stepLiftReal_unstableRealVec_sub_clUnstableFunc_le {N : ℕ} (hN : 1 ≤ N) (q A : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    |stepLiftReal hN (unstableRealVec N q β A) ξ -
        clUnstableFunc q (-q + 2 * A + Real.pi) β ξ| ≤
      (3 * Real.pi * (1 + β) / (2 * (1 - β))) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1m : 0 < 1 - β := sub_pos.mpr hβ1
  have hcl : clUnstableFunc q (-q + 2 * A + Real.pi) β ξ =
      ansatzVarphi β A ξ - (-q + 2 * A + Real.pi) := by
    rw [clUnstableFunc_def, show (q + (-q + 2 * A + Real.pi) - Real.pi) / 2 = A by ring,
      ansatzPhi_def]
  have hstep : stepLiftReal hN (unstableRealVec N q β A) ξ =
      ansatzVarphi β A (ansatzNode N (stepIndex hN ξ)) - alphaOfMeanPhase N q β A := by
    rw [stepLiftReal_def, unstableRealVec_apply, ansatzPhiNode_def, ansatzPhi_def]
  have hsplit : stepLiftReal hN (unstableRealVec N q β A) ξ -
      clUnstableFunc q (-q + 2 * A + Real.pi) β ξ =
      (ansatzVarphi β A (ansatzNode N (stepIndex hN ξ)) - ansatzVarphi β A ξ) -
        (alphaOfMeanPhase N q β A - (-q + 2 * A + Real.pi)) := by
    rw [hcl, hstep]; ring
  have hterm1 : |ansatzVarphi β A (ansatzNode N (stepIndex hN ξ)) - ansatzVarphi β A ξ| ≤
      (Real.pi * (1 + β) / (1 - β)) / N := by
    have hlip := (lipschitzWith_ansatzPhi_xi hβ0 hβ1 0 A).dist_le_mul
      (ansatzNode N (stepIndex hN ξ)) ξ
    simp only [Real.dist_eq, ansatzPhi_def, sub_zero] at hlip
    calc |ansatzVarphi β A (ansatzNode N (stepIndex hN ξ)) - ansatzVarphi β A ξ|
        ≤ (2 * Real.pi * (1 + β) / (1 - β)) * |ansatzNode N (stepIndex hN ξ) - ξ| := hlip
      _ ≤ (2 * Real.pi * (1 + β) / (1 - β)) * (1 / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (abs_ansatzNode_stepIndex_sub_le hN hξ) (by positivity)
      _ = (Real.pi * (1 + β) / (1 - β)) / N := by field_simp [hNpos.ne', h1m.ne']
  have hterm2 : |alphaOfMeanPhase N q β A - (-q + 2 * A + Real.pi)| ≤
      (Real.pi * (1 + β) / (1 - β)) / (2 * N) := by
    have hmean := mean_ansatzPhiNode_sub_limit_le hN hβ0 hβ1 0 A
    have heq : alphaOfMeanPhase N q β A - (-q + 2 * A + Real.pi) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ansatzPhiNode N 0 β A i - (-0 + 2 * A + Real.pi) := by
      rw [alphaOfMeanPhase_def]
      simp only [ansatzPhiNode_def, ansatzPhi_def, sub_zero]
      ring
    rwa [heq]
  rw [hsplit]
  calc |(ansatzVarphi β A (ansatzNode N (stepIndex hN ξ)) - ansatzVarphi β A ξ) -
          (alphaOfMeanPhase N q β A - (-q + 2 * A + Real.pi))|
      ≤ |ansatzVarphi β A (ansatzNode N (stepIndex hN ξ)) - ansatzVarphi β A ξ| +
          |alphaOfMeanPhase N q β A - (-q + 2 * A + Real.pi)| := abs_sub _ _
    _ ≤ (Real.pi * (1 + β) / (1 - β)) / N + (Real.pi * (1 + β) / (1 - β)) / (2 * N) :=
        add_le_add hterm1 hterm2
    _ = (3 * Real.pi * (1 + β) / (2 * (1 - β))) / N := by field_simp [hNpos.ne', h1m.ne']; ring

/-- Monotonicity of `L^p` norms on the probability space `([0, 1], volume.restrict [0, 1])`:
`‖f‖_{L^p} ≤ ‖f‖_{L^∞}` for every `p : ℝ≥0∞` (Remark after Theorem `\label{conv_manifolds}`). -/
theorem eLpNorm_le_eLpNorm_top_unitInterval (f : ℝ → ℝ) (p : ℝ≥0∞) :
    eLpNorm f p (volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      eLpNorm f ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc_zero_one
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (f := f) (p := p) (q := ⊤) le_top
  simpa using h

/-- Explicit `L^p([0, 1])` distance bound (for any `p : ℝ≥0∞` with `1 ≤ p`, including `p = ⊤`)
between `stepLiftLpOf p hN (unstableRealVec N q β A)` and
`clUnstableLpOf p q (-q + 2 * A + Real.pi) β`. -/
theorem dist_stepLiftLpOf_unstableRealVec_clUnstableLpOf_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {N : ℕ} (hN : 1 ≤ N) (q A : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    dist (stepLiftLpOf p hN (unstableRealVec N q β A))
        (clUnstableLpOf p q (-q + 2 * A + Real.pi) β hβ0 hβ1) ≤
      (3 * Real.pi * (1 + β) / (2 * (1 - β))) / N := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc_zero_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1m : 0 < 1 - β := sub_pos.mpr hβ1
  set C : ℝ := (3 * Real.pi * (1 + β) / (2 * (1 - β))) / N
  have hC_nn : 0 ≤ C := by positivity
  rw [dist_eq_norm, Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hC_nn ?_
  have hdiff_ae :
      (⇑(stepLiftLpOf p hN (unstableRealVec N q β A) -
          clUnstableLpOf p q (-q + 2 * A + Real.pi) β hβ0 hβ1)) =ᵐ[
            volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun ξ ↦ stepLiftReal hN (unstableRealVec N q β A) ξ -
          clUnstableFunc q (-q + 2 * A + Real.pi) β ξ := by
    filter_upwards [Lp.coeFn_sub (stepLiftLpOf p hN (unstableRealVec N q β A))
        (clUnstableLpOf p q (-q + 2 * A + Real.pi) β hβ0 hβ1),
      (memLp_stepLiftReal hN (unstableRealVec N q β A) p).coeFn_toLp,
      (memLp_clUnstableFunc q (-q + 2 * A + Real.pi) hβ0 hβ1 p).coeFn_toLp] with ξ hsub h1 h2
    rw [hsub, Pi.sub_apply, stepLiftLpOf_def, clUnstableLpOf_def, h1, h2]
  rw [eLpNorm_congr_ae hdiff_ae]
  refine (eLpNorm_le_eLpNorm_top_unitInterval _ p).trans ?_
  have hdiff_meas : Measurable (fun ξ ↦ stepLiftReal hN (unstableRealVec N q β A) ξ -
      clUnstableFunc q (-q + 2 * A + Real.pi) β ξ) :=
    (measurable_stepLiftReal hN _).sub (continuous_clUnstableFunc _ _ hβ0 hβ1).measurable
  rw [eLpNorm_exponent_top hdiff_meas.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [Real.norm_eq_abs]
  exact abs_stepLiftReal_unstableRealVec_sub_clUnstableFunc_le hN q A hβ0 hβ1 hξ

/-- Continuum-limit Hausdorff convergence in `L^p([0, 1])` for every `p : ℝ≥0∞` with `1 ≤ p`
(covers `\eqref{est_CL}` at `p = ⊤` and the `L^p` Remark for all finite `p ≥ 1`). -/
theorem hausdorffDist_stepLift_unstable_clManifold_Lp_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {N : ℕ} (hN : 1 ≤ N) (q : ℝ) {βtilde : ℝ} (hβt0 : 0 ≤ βtilde) (hβt1 : βtilde < 1) :
    Metric.hausdorffDist
        (stepLiftLpOf p hN '' unstableRealSetRestricted N q βtilde)
        (clUnstableManifoldLp p q βtilde hβt1) ≤
      (3 * Real.pi * (1 + βtilde) / (2 * (1 - βtilde))) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1mt : 0 < 1 - βtilde := sub_pos.mpr hβt1
  have hmono : ∀ {β : ℝ}, 0 ≤ β → β ≤ βtilde →
      (3 * Real.pi * (1 + β) / (2 * (1 - β))) / N ≤
        (3 * Real.pi * (1 + βtilde) / (2 * (1 - βtilde))) / N := by
    intro β hβ0 hβle
    have h1m : 0 < 1 - β := sub_pos.mpr (lt_of_le_of_lt hβle hβt1)
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro f ⟨x, hx, rfl⟩
    rw [mem_unstableRealSetRestricted_iff] at hx
    obtain ⟨β, hβ, A, _, rfl⟩ := hx
    have hβ1 : β < 1 := lt_of_le_of_lt hβ.2 hβt1
    obtain ⟨m, hm⟩ := exists_int_add_mul_two_pi_mem_Icc' (-q + 2 * A + Real.pi)
    refine ⟨clUnstableLpOf p q ((-q + 2 * A + Real.pi) + (m : ℝ) * (2 * Real.pi)) β hβ.1 hβ1,
      (mem_clUnstableManifoldLp_iff p q βtilde hβt1 _).mpr ⟨_, hm, β, hβ.1, hβ.2, rfl⟩, ?_⟩
    rw [clUnstableLpOf_add_int_mul_two_pi p q (-q + 2 * A + Real.pi) hβ.1 hβ1 m]
    exact (dist_stepLiftLpOf_unstableRealVec_clUnstableLpOf_le p hN q A hβ.1 hβ1).trans
      (hmono hβ.1 hβ.2)
  · rintro g hg
    rw [mem_clUnstableManifoldLp_iff] at hg
    obtain ⟨α, _, β, hβ0, hβle, rfl⟩ := hg
    have hβ1 : β < 1 := lt_of_le_of_lt hβle hβt1
    obtain ⟨m, hm⟩ := exists_int_add_mul_pi_mem_Icc' ((q + α - Real.pi) / 2)
    set A : ℝ := (q + α - Real.pi) / 2 + (m : ℝ) * Real.pi
    refine ⟨stepLiftLpOf p hN (unstableRealVec N q β A),
      ⟨unstableRealVec N q β A,
        mem_unstableRealSetRestricted_iff.mpr ⟨β, ⟨hβ0, hβle⟩, A, hm, rfl⟩, rfl⟩, ?_⟩
    have hα_eq : -q + 2 * A + Real.pi = α + (m : ℝ) * (2 * Real.pi) := by dsimp [A]; ring
    rw [dist_comm, ← clUnstableLpOf_add_int_mul_two_pi p q α hβ0 hβ1 m, ← hα_eq]
    exact (dist_stepLiftLpOf_unstableRealVec_clUnstableLpOf_le p hN q A hβ0 hβ1).trans
      (hmono hβ0 hβle)

/-- Second part of Theorem `\label{conv_manifolds}` (`\eqref{est_CL}`): explicit $O(N^{-1})$
bound on the $L^\infty([0, 1])$ Hausdorff distance between
$L_N(W^{\mathrm{u}}(\theta^N_q)_{\tilde{\beta}})$ and
$W^{\mathrm{u}}(y_{q-\pi})_{\tilde{\beta}}$. -/
theorem hausdorffDist_stepLift_unstable_clManifold_le {N : ℕ} (hN : 1 ≤ N) (q : ℝ)
    {βtilde : ℝ} (hβt0 : 0 ≤ βtilde) (hβt1 : βtilde < 1) :
    Metric.hausdorffDist
        (stepLiftLp hN '' unstableRealSetRestricted N q βtilde)
        (clUnstableManifold q βtilde hβt1) ≤
      (3 * Real.pi * (1 + βtilde) / (2 * (1 - βtilde))) / N :=
  hausdorffDist_stepLift_unstable_clManifold_Lp_le ⊤ hN q hβt0 hβt1

/-- Theorem `\label{conv_manifolds}` (`\eqref{est_MFL}` and `\eqref{est_CL}`): for every
`\tilde{\beta} ∈ [0, 1)` and `p ≥ 1`, there exist positive constants `C_p(βtilde) > 0` and
`C(βtilde) > 0` (independent of `N` and `q`) such that for all `N ≥ 3` and `q ∈ ℝ`, both the
$W_p$ Hausdorff distance to $\mathcal{M}_{\mathrm{OA},\tilde{\beta}}$ and the $L^\infty$
Hausdorff distance to $W^{\mathrm{u}}(y_{q-\pi})_{\tilde{\beta}}$ decay at rate $O(N^{-1})$. -/
theorem conv_manifolds {βtilde : ℝ} (hβt0 : 0 ≤ βtilde) (hβt1 : βtilde < 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C_p > 0, ∃ C > 0, ∀ (N : ℕ) (hN : 3 ≤ N) (q : ℝ),
      have : NeZero N := ⟨by omega⟩
      Metric.hausdorffDist
          (empiricalWasserstein p ''
            unstableParamSetRestricted N (q : AddCircle (2 * Real.pi)) βtilde)
          (oaManifold p βtilde hβt1) ≤ C_p / N ∧
      Metric.hausdorffDist
          (stepLiftLp (by omega : 1 ≤ N) '' unstableRealSetRestricted N q βtilde)
          (clUnstableManifold q βtilde hβt1) ≤ C / N := by
  have h1mt : 0 < 1 - βtilde := sub_pos.mpr hβt1
  refine ⟨Real.pi * (1 + βtilde) / (1 - βtilde), by positivity,
    3 * Real.pi * (1 + βtilde) / (2 * (1 - βtilde)), by positivity, fun N hN q ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  exact ⟨hausdorffDist_empirical_unstable_oaManifold_le (q : AddCircle (2 * Real.pi)) hβt0 hβt1,
    hausdorffDist_stepLift_unstable_clManifold_le (by omega : 1 ≤ N) q hβt0 hβt1⟩

/-- Natural lift of a probability measure on `AddCircle (2 * Real.pi)` into
`TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi))`. -/
noncomputable def circleProbaToWasserstein (p : ℝ≥0∞)
    (μ : ProbabilityMeasure (AddCircle (2 * Real.pi))) :
    TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi)) :=
  TauCeti.WassersteinSpace.mk μ
    (TauCeti.hasFiniteMoment_of_boundedSpace (p := p) (μ : Measure (AddCircle (2 * Real.pi))))

theorem circleProbaToWasserstein_def (p : ℝ≥0∞)
    (μ : ProbabilityMeasure (AddCircle (2 * Real.pi))) :
    circleProbaToWasserstein p μ =
      TauCeti.WassersteinSpace.mk μ
        (TauCeti.hasFiniteMoment_of_boundedSpace (p := p)
          (μ : Measure (AddCircle (2 * Real.pi)))) := by rfl

@[simp]
theorem circleProbaToWasserstein_apply (p : ℝ≥0∞)
    (μ : ProbabilityMeasure (AddCircle (2 * Real.pi))) :
    (circleProbaToWasserstein p μ : ProbabilityMeasure (AddCircle (2 * Real.pi))) = μ := by
  rw [circleProbaToWasserstein_def, TauCeti.WassersteinSpace.coe_mk]

private lemma edist_circleWasserstein_le_pi (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ ν : TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi))) :
    edist μ ν ≤ ENNReal.ofReal Real.pi := by
  rw [TauCeti.WassersteinSpace.edist_def]
  let μM : Measure (AddCircle (2 * Real.pi)) := (μ : ProbabilityMeasure (AddCircle (2 * Real.pi)))
  let νM : Measure (AddCircle (2 * Real.pi)) := (ν : ProbabilityMeasure (AddCircle (2 * Real.pi)))
  let π : Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) := μM.prod νM
  have hcoup : TauCeti.IsCoupling π μM νM := TauCeti.isCoupling_prod μM νM
  have hW : TauCeti.wassersteinEDist p μM νM ≤
      eLpNorm (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ edist z.1 z.2) p π := by
    simpa only [Measure.map_id, id_eq] using
      TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist (p := p) (f := id) (g := id)
        hcoup measurable_edist aemeasurable_id aemeasurable_id
  refine hW.trans ?_
  have hmono :
      eLpNorm (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ edist z.1 z.2) p π ≤
      eLpNorm (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ edist z.1 z.2) ⊤ π := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := π)
      (f := fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ edist z.1 z.2)
      (p := p) (q := ⊤) le_top
    simpa using h
  refine hmono.trans ?_
  have haesm : AEStronglyMeasurable
      (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ edist z.1 z.2) π :=
    measurable_edist.aestronglyMeasurable
  rw [eLpNorm_exponent_top haesm]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun z ↦ by
    change edist z.1 z.2 ≤ ENNReal.ofReal Real.pi
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_addCircle_le_pi z.1 z.2))

private lemma hausdorffEDist_circleWasserstein_ne_top (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {S T : Set (TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi)))}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    Metric.hausdorffEDist S T ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.pi)) ?_
  obtain ⟨μ₀, hμ₀⟩ := hS
  obtain ⟨ν₀, hν₀⟩ := hT
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · exact fun μ _ ↦ ⟨ν₀, hν₀, edist_circleWasserstein_le_pi p μ ν₀⟩
  · exact fun ν _ ↦ ⟨μ₀, hμ₀, edist_circleWasserstein_le_pi p ν μ₀⟩

/-- Remark after Theorem `\label{conv_manifolds}` (monotonicity of $W_p$ Hausdorff distances on
$\mathbb{T}$): for `1 ≤ p₁ ≤ p₂`, the $W_{p_1}$ Hausdorff distance between any two nonempty sets of
probability measures on `AddCircle (2 * Real.pi)` is bounded by their $W_{p_2}$ Hausdorff
distance. -/
theorem hausdorffDist_wasserstein_mono_of_le (p₁ p₂ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal p₂)] (hp₁₂ : p₁ ≤ p₂)
    {S T : Set (ProbabilityMeasure (AddCircle (2 * Real.pi)))}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    Metric.hausdorffDist
        (circleProbaToWasserstein (ENNReal.ofReal p₁) '' S)
        (circleProbaToWasserstein (ENNReal.ofReal p₁) '' T) ≤
      Metric.hausdorffDist
        (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S)
        (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T) := by
  set d₂ := Metric.hausdorffDist
    (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S)
    (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T)
  have hS₂ : (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S).Nonempty := hS.image _
  have hT₂ : (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T).Nonempty := hT.image _
  have hne : Metric.hausdorffEDist
      (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S)
      (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T) ≠ ⊤ :=
    hausdorffEDist_circleWasserstein_ne_top (ENNReal.ofReal p₂) hS₂ hT₂
  have hne_symm : Metric.hausdorffEDist
      (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T)
      (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S) ≠ ⊤ :=
    hausdorffEDist_circleWasserstein_ne_top (ENNReal.ofReal p₂) hT₂ hS₂
  have heps : ∀ ε : ℝ, 0 < ε →
      Metric.hausdorffDist
        (circleProbaToWasserstein (ENNReal.ofReal p₁) '' S)
        (circleProbaToWasserstein (ENNReal.ofReal p₁) '' T) ≤ d₂ + ε := by
    intro ε hε
    have hd₂_nn : 0 ≤ d₂ := Metric.hausdorffDist_nonneg
    refine Metric.hausdorffDist_le_of_mem_dist (by linarith) ?_ ?_
    · rintro _ ⟨μ, hμ, rfl⟩
      have hinf : Metric.infDist (circleProbaToWasserstein (ENNReal.ofReal p₂) μ)
          (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T) < d₂ + ε :=
        lt_of_le_of_lt
          (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_image_of_mem _ hμ) hne)
          (lt_add_of_pos_right d₂ hε)
      obtain ⟨_, ⟨ν, hν, rfl⟩, hdist⟩ := (Metric.infDist_lt_iff hT₂).mp hinf
      refine ⟨circleProbaToWasserstein (ENNReal.ofReal p₁) ν, Set.mem_image_of_mem _ hν, ?_⟩
      rw [TauCeti.WassersteinSpace.dist_def, circleProbaToWasserstein_apply,
        circleProbaToWasserstein_apply]
      rw [TauCeti.WassersteinSpace.dist_def, circleProbaToWasserstein_apply,
        circleProbaToWasserstein_apply] at hdist
      exact (wassersteinEDist_mono_of_le hp₁₂).trans hdist.le
    · rintro _ ⟨ν, hν, rfl⟩
      have hinf : Metric.infDist (circleProbaToWasserstein (ENNReal.ofReal p₂) ν)
          (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S) < d₂ + ε := by
        have hcomm : d₂ = Metric.hausdorffDist
            (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T)
            (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S) := Metric.hausdorffDist_comm
        rw [hcomm]
        exact lt_of_le_of_lt
          (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_image_of_mem _ hν) hne_symm)
          (lt_add_of_pos_right _ hε)
      obtain ⟨_, ⟨μ, hμ, rfl⟩, hdist⟩ := (Metric.infDist_lt_iff hS₂).mp hinf
      refine ⟨circleProbaToWasserstein (ENNReal.ofReal p₁) μ, Set.mem_image_of_mem _ hμ, ?_⟩
      rw [TauCeti.WassersteinSpace.dist_def, circleProbaToWasserstein_apply,
        circleProbaToWasserstein_apply]
      rw [TauCeti.WassersteinSpace.dist_def, circleProbaToWasserstein_apply,
        circleProbaToWasserstein_apply] at hdist
      exact (wassersteinEDist_mono_of_le hp₁₂).trans hdist.le
  exact le_of_forall_pos_le_add heps

/-- Remark after Theorem `\label{conv_manifolds}` (Hölder equivalence of $W_p$ Hausdorff distances
on $\mathbb{T}$): for `1 ≤ p₂ ≤ p₁`,
`d_H^{p₁}(S, T) ≤ π^{1 - p₂ / p₁} · (d_H^{p₂}(S, T))^{p₂ / p₁}`. -/
theorem hausdorffDist_wasserstein_le_pi_mul_rpow_of_le (p₁ p₂ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal p₂)] (hp₂ : 1 ≤ p₂) (hp₂₁ : p₂ ≤ p₁)
    {S T : Set (ProbabilityMeasure (AddCircle (2 * Real.pi)))}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    Metric.hausdorffDist
        (circleProbaToWasserstein (ENNReal.ofReal p₁) '' S)
        (circleProbaToWasserstein (ENNReal.ofReal p₁) '' T) ≤
      Real.pi ^ (1 - p₂ / p₁) *
        (Metric.hausdorffDist
          (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S)
          (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T)) ^ (p₂ / p₁) := by
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hp₂) hp₂₁
  have hp₂_pos : 0 < p₂ := lt_of_lt_of_le zero_lt_one hp₂
  have hrat_nn : 0 ≤ p₂ / p₁ := div_nonneg hp₂_pos.le hp₁_pos.le
  set d₂ := Metric.hausdorffDist
    (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S)
    (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T)
  have hS₂ : (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S).Nonempty := hS.image _
  have hT₂ : (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T).Nonempty := hT.image _
  have hne : Metric.hausdorffEDist
      (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S)
      (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T) ≠ ⊤ :=
    hausdorffEDist_circleWasserstein_ne_top (ENNReal.ofReal p₂) hS₂ hT₂
  have hne_symm : Metric.hausdorffEDist
      (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T)
      (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S) ≠ ⊤ :=
    hausdorffEDist_circleWasserstein_ne_top (ENNReal.ofReal p₂) hT₂ hS₂
  have heps : ∀ ε : ℝ, 0 < ε →
      Metric.hausdorffDist
        (circleProbaToWasserstein (ENNReal.ofReal p₁) '' S)
        (circleProbaToWasserstein (ENNReal.ofReal p₁) '' T) ≤
        Real.pi ^ (1 - p₂ / p₁) * (d₂ + ε) ^ (p₂ / p₁) := by
    intro ε hε
    have hd₂_nn : 0 ≤ d₂ := Metric.hausdorffDist_nonneg
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro _ ⟨μ, hμ, rfl⟩
      have hinf : Metric.infDist (circleProbaToWasserstein (ENNReal.ofReal p₂) μ)
          (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T) < d₂ + ε :=
        lt_of_le_of_lt
          (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_image_of_mem _ hμ) hne)
          (lt_add_of_pos_right d₂ hε)
      obtain ⟨_, ⟨ν, hν, rfl⟩, hdist⟩ := (Metric.infDist_lt_iff hT₂).mp hinf
      refine ⟨circleProbaToWasserstein (ENNReal.ofReal p₁) ν, Set.mem_image_of_mem _ hν, ?_⟩
      rw [TauCeti.WassersteinSpace.dist_def, circleProbaToWasserstein_apply,
        circleProbaToWasserstein_apply]
      rw [TauCeti.WassersteinSpace.dist_def, circleProbaToWasserstein_apply,
        circleProbaToWasserstein_apply] at hdist
      exact (wassersteinEDist_le_pi_mul_rpow_of_le hp₂ hp₂₁).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hdist.le hrat_nn)
          (by positivity))
    · rintro _ ⟨ν, hν, rfl⟩
      have hinf : Metric.infDist (circleProbaToWasserstein (ENNReal.ofReal p₂) ν)
          (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S) < d₂ + ε := by
        have hcomm : d₂ = Metric.hausdorffDist
            (circleProbaToWasserstein (ENNReal.ofReal p₂) '' T)
            (circleProbaToWasserstein (ENNReal.ofReal p₂) '' S) := Metric.hausdorffDist_comm
        rw [hcomm]
        exact lt_of_le_of_lt
          (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_image_of_mem _ hν) hne_symm)
          (lt_add_of_pos_right _ hε)
      obtain ⟨_, ⟨μ, hμ, rfl⟩, hdist⟩ := (Metric.infDist_lt_iff hS₂).mp hinf
      refine ⟨circleProbaToWasserstein (ENNReal.ofReal p₁) μ, Set.mem_image_of_mem _ hμ, ?_⟩
      rw [TauCeti.WassersteinSpace.dist_def, circleProbaToWasserstein_apply,
        circleProbaToWasserstein_apply]
      rw [TauCeti.WassersteinSpace.dist_def, circleProbaToWasserstein_apply,
        circleProbaToWasserstein_apply] at hdist
      exact (wassersteinEDist_le_pi_mul_rpow_of_le hp₂ hp₂₁).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hdist.le hrat_nn)
          (by positivity))
  have htend : Tendsto (fun ε : ℝ ↦ Real.pi ^ (1 - p₂ / p₁) * (d₂ + ε) ^ (p₂ / p₁))
      (𝓝[>] 0) (𝓝 (Real.pi ^ (1 - p₂ / p₁) * d₂ ^ (p₂ / p₁))) := by
    have hcont : Continuous fun ε : ℝ ↦ Real.pi ^ (1 - p₂ / p₁) * (d₂ + ε) ^ (p₂ / p₁) :=
      continuous_const.mul ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hrat_nn)
    simpa only [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (eventually_nhdsWithin_of_forall fun _ hε ↦ heps _ hε)

end ContinuumConvergenceAndRemark

end Papers.arxiv_2608_24453
