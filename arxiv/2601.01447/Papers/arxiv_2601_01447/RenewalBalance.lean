module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01447.StoppedDiffusion

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Generator Expectation and Single-Jump Renewal Balance for the Stopped Diffusion

Formalization of the Dynkin/Itô generator expectation identity and the exponential-clock renewal
balance identity for the candidate survival function $G$ along the shifted jump-free reserve
diffusion $Y^{s_0, x_0}$ stopped at $\tau^{s_0, x_0}$ (Section 3, Lemma 4, lines 366–375) for
Platon Promyslov's *"On the integro-differential equation arising in the ruin problem for annuity
payment models"* (`arXiv:2601.01447`).

## Main declarations

* `Papers.«arxiv-2601.01447».stoppedDiff_generator_expectation`: generator expectation identity
  for $G(Y^{s_0, x_0}_{T \wedge \tau^{s_0, x_0}})$.
* `Papers.«arxiv-2601.01447».shiftedReserveHat_renewal_balance`: single-jump renewal balance
  $$e^{-\lambda (T - s_0)} \mathbb{E}[G(Y^{s_0, x_0}_{T \wedge \tau^{s_0, x_0}})]
    + \lambda \int_{s_0}^T e^{-\lambda (r - s_0)}
      \mathbb{E}\!\left[\mathbf{1}_{\{r < \tau^{s_0, x_0}\}}
      \int_{\mathbb{R}} G(Y^{s_0, x_0}_r + y)\,\nu(dy)\right] dr = G(x_0).$$

## Source correspondence

* Section 3 (Lemma 4, lines 366–375): `stoppedDiff_generator_expectation`,
  `shiftedReserveHat_renewal_balance`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

section GeneratorAndRenewal

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma jumpDiff_integrable {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (x : ℝ) :
    Integrable (fun y ↦ survivalCandidate p hp hν hγ hu₀ (x + y) -
      survivalCandidate p hp hν hγ hu₀ x) ν := by
  have := hν.isProbabilityMeasure
  refine Integrable.of_bound
    (((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp
      (measurable_const_add x)).sub measurable_const).aestronglyMeasurable 2
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := survivalCandidate_nonneg hp hν hγ hu₀ (x + y)
  have h2 := survivalCandidate_le_one hp hν hγ hu₀ (x + y)
  have h3 := survivalCandidate_nonneg hp hν hγ hu₀ x
  have h4 := survivalCandidate_le_one hp hν hγ hu₀ x
  constructor <;> linarith

private lemma jumpTarget_integrable {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (x : ℝ) :
    Integrable (fun y ↦ survivalCandidate p hp hν hγ hu₀ (x + y)) ν := by
  have := hν.isProbabilityMeasure
  refine Integrable.of_bound
    ((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp
      (measurable_const_add x)).aestronglyMeasurable 1
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (survivalCandidate_nonneg hp hν hγ hu₀ (x + y))]
  exact survivalCandidate_le_one hp hν hγ hu₀ (x + y)

private lemma jumpDiff_integral_abs_le {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (x : ℝ) :
    |∫ y, (survivalCandidate p hp hν hγ hu₀ (x + y) -
      survivalCandidate p hp hν hγ hu₀ x) ∂ν| ≤ 1 := by
  have := hν.isProbabilityMeasure
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (jumpDiff_integrable hp hν hγ hu₀ x).abs (integrable_const 1)
    fun y ↦ ?_).trans (by simp)
  have h1 := survivalCandidate_nonneg hp hν hγ hu₀ (x + y)
  have h2 := survivalCandidate_le_one hp hν hγ hu₀ (x + y)
  have h3 := survivalCandidate_nonneg hp hν hγ hu₀ x
  have h4 := survivalCandidate_le_one hp hν hγ hu₀ x
  rw [abs_le]
  constructor <;> linarith

private lemma jumpDiff_integral_rev_abs_le {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (x : ℝ) :
    |∫ y, (survivalCandidate p hp hν hγ hu₀ x -
      survivalCandidate p hp hν hγ hu₀ (x + y)) ∂ν| ≤ 1 := by
  have hneg : (∫ y, (survivalCandidate p hp hν hγ hu₀ x -
      survivalCandidate p hp hν hγ hu₀ (x + y)) ∂ν) =
      -(∫ y, (survivalCandidate p hp hν hγ hu₀ (x + y) -
        survivalCandidate p hp hν hγ hu₀ x) ∂ν) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ by ring)
  rw [hneg, abs_neg]
  exact jumpDiff_integral_abs_le hp hν hγ hu₀ x

private lemma jumpTarget_integral_abs_le {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (x : ℝ) :
    |∫ y, survivalCandidate p hp hν hγ hu₀ (x + y) ∂ν| ≤ 1 := by
  have := hν.isProbabilityMeasure
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (jumpTarget_integrable hp hν hγ hu₀ x).abs (integrable_const 1)
    fun y ↦ ?_).trans (by simp)
  rw [abs_of_nonneg (survivalCandidate_nonneg hp hν hγ hu₀ (x + y))]
  exact survivalCandidate_le_one hp hν hγ hu₀ (x + y)

private lemma measurable_jumpDiff_integral {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Measurable (fun x : ℝ ↦ ∫ y, (survivalCandidate p hp hν hγ hu₀ (x + y) -
      survivalCandidate p hp hν hγ hu₀ x) ∂ν) := by
  have := hν.isProbabilityMeasure
  have hmeas2 : Measurable (fun q : ℝ × ℝ ↦
      survivalCandidate p hp hν hγ hu₀ (q.1 + q.2) - survivalCandidate p hp hν hγ hu₀ q.1) :=
    ((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp
      (measurable_fst.add measurable_snd)).sub
      ((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp measurable_fst)
  exact hmeas2.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_jumpDiff_integral_rev {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Measurable (fun x : ℝ ↦ ∫ y, (survivalCandidate p hp hν hγ hu₀ x -
      survivalCandidate p hp hν hγ hu₀ (x + y)) ∂ν) := by
  have := hν.isProbabilityMeasure
  have hmeas2 : Measurable (fun q : ℝ × ℝ ↦
      survivalCandidate p hp hν hγ hu₀ q.1 - survivalCandidate p hp hν hγ hu₀ (q.1 + q.2)) :=
    ((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp measurable_fst).sub
      ((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp
        (measurable_fst.add measurable_snd))
  exact hmeas2.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_jumpTarget_integral {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Measurable (fun x : ℝ ↦ ∫ y, survivalCandidate p hp hν hγ hu₀ (x + y) ∂ν) := by
  have := hν.isProbabilityMeasure
  have hmeas2 : Measurable (fun q : ℝ × ℝ ↦ survivalCandidate p hp hν hγ hu₀ (q.1 + q.2)) :=
    (survivalCandidate_continuous hp hν hγ hu₀).measurable.comp (measurable_fst.add measurable_snd)
  exact hmeas2.stronglyMeasurable.integral_prod_right.measurable

private lemma isFiniteMeasure_nnvolume_Ioc (a b : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Ioc a b)) := by
  have h0b : IsFiniteMeasure (nnvolume.restrict (Ioc 0 b)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc]
    infer_instance
  exact isFiniteMeasure_of_le (nnvolume.restrict (Ioc 0 b))
    (Measure.restrict_mono (Ioc_subset_Ioc_left zero_le) le_rfl)

private lemma nnvolume_singleton_eq_zero (v : ℝ≥0) : nnvolume ({v} : Set ℝ≥0) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [nnvolume_def]
  exact (Measure.comap_apply_le NNReal.toReal volume
    (measurableSet_singleton v).nullMeasurableSet).trans (by simp [Set.image_singleton])

private lemma exp_neg_mul_sub_le_one {lam : ℝ} (hlam : 0 < lam) {s₀ r : ℝ≥0} (hsr : s₀ ≤ r) :
    Real.exp (-lam * ((r : ℝ) - (s₀ : ℝ))) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hlam.le) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsr)))

/-- Auxiliary localization exit time of `shiftedReserveHat p W s₀ x₀` from `(1/(n+1), n+1)`. -/
private def bandExitTime (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0) (x₀ : ℝ) (n : ℕ) :
    Ω → WithTop ℝ≥0 :=
  hittingAfter (shiftedReserveHat p W s₀ x₀)
    (Iic (1 / ((n : ℝ) + 1)) ∪ Ici ((n : ℝ) + 1)) s₀

private lemma isStoppingTime_bandExitTime {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) (s₀ : ℝ≥0) (x₀ : ℝ) (n : ℕ) :
    IsStoppingTime m.ℱ (bandExitTime p m.W s₀ x₀ n) :=
  (adapted_shiftedReserveHat p hm.isFilteredPreBrownian.adapted
    hm.continuous_W s₀ x₀).isStoppingTime_hittingAfter_of_isClosed
    (fun ω ↦ continuous_shiftedReserveHat p s₀ x₀ (hm.continuous_W ω))
    (isClosed_Iic.union isClosed_Ici) s₀

omit [MeasurableSpace Ω] in
private lemma bandExitTime_ge (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (ω : Ω) :
    (s₀ : WithTop ℝ≥0) ≤ bandExitTime p W s₀ x₀ n ω := by
  simp only [bandExitTime, hittingAfter_def]
  split_ifs with h
  · exact WithTop.coe_le_coe.mpr (le_csInf h fun _ hu ↦ hu.1)
  · exact le_top

omit [MeasurableSpace Ω] in
private lemma bandExitTime_mono (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0) (x₀ : ℝ) :
    Monotone (bandExitTime p W s₀ x₀) := by
  intro k n hkn ω
  have hsub : Iic (1 / ((n : ℝ) + 1)) ∪ Ici ((n : ℝ) + 1) ⊆
      Iic (1 / ((k : ℝ) + 1)) ∪ Ici ((k : ℝ) + 1) := by
    intro y hy
    rcases hy with hy1 | hy2
    · exact Or.inl (hy1.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hkn 1)))
    · exact Or.inr ((by exact_mod_cast Nat.add_le_add_right hkn 1 : (k : ℝ) + 1 ≤ n + 1).trans hy2)
  exact hittingAfter_anti (shiftedReserveHat p W s₀ x₀) s₀ hsub ω

omit [MeasurableSpace Ω] in
private lemma bandExitTime_le_stoppedDiffRuinTime (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (s₀ : ℝ≥0) (x₀ : ℝ) (n : ℕ) (ω : Ω) :
    bandExitTime p W s₀ x₀ n ω ≤ stoppedDiffRuinTime p W s₀ x₀ ω := by
  have hsub : Iic (0 : ℝ) ⊆ Iic (1 / ((n : ℝ) + 1)) ∪ Ici ((n : ℝ) + 1) :=
    fun _ hy ↦ Or.inl (hy.trans (by positivity))
  exact hittingAfter_anti (shiftedReserveHat p W s₀ x₀) s₀ hsub ω

omit [MeasurableSpace Ω] in
private lemma shiftedReserveHat_mem_Icc_of_le_bandExitTime (p : AnnuityParams)
    {W : ℝ≥0 → Ω → ℝ} (s₀ : ℝ≥0) {x₀ : ℝ} {n : ℕ}
    (hx_low : 1 / ((n : ℝ) + 1) < x₀) (hx_high : x₀ < (n : ℝ) + 1)
    {r : ℝ≥0} {ω : Ω} (hW : Continuous (fun t ↦ W t ω))
    (hsr : s₀ ≤ r) (hr : (r : WithTop ℝ≥0) ≤ bandExitTime p W s₀ x₀ n ω) :
    shiftedReserveHat p W s₀ x₀ r ω ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  rcases eq_or_lt_of_le hsr with rfl | hlt
  · rw [shiftedReserveHat_of_le p W x₀ le_rfl ω]
    exact ⟨hx_low.le, hx_high.le⟩
  · have hstrict : ∀ v ∈ Ico s₀ r,
        shiftedReserveHat p W s₀ x₀ v ω ∈ Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      intro v hv
      have hv_lt : (v : WithTop ℝ≥0) < bandExitTime p W s₀ x₀ n ω :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hv.2) hr
      have hnot : ¬ shiftedReserveHat p W s₀ x₀ v ω ∈
          Iic (1 / ((n : ℝ) + 1)) ∪ Ici ((n : ℝ) + 1) :=
        fun hmem ↦ hv_lt.not_ge (hittingAfter_le_of_mem hv.1 hmem)
      simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at hnot
      exact hnot
    let u : ℕ → ℝ≥0 := fun k ↦ max s₀ (r - Real.toNNReal (1 / ((k : ℝ) + 1)))
    have hu_mem (k : ℕ) : u k ∈ Ico s₀ r := by
      refine ⟨le_max_left _ _, max_lt hlt ?_⟩
      exact tsub_lt_self (pos_of_gt hlt) (Real.toNNReal_pos.mpr (by positivity))
    have hu_lim : Tendsto u atTop (𝓝 r) := by
      have h1 : Tendsto (fun k : ℕ ↦ r - Real.toNNReal (1 / ((k : ℝ) + 1)))
          atTop (𝓝 (r - 0)) := by
        refine tendsto_const_nhds.sub (NNReal.tendsto_coe.mp ?_)
        have hcoe : (fun k : ℕ ↦ (Real.toNNReal (1 / ((k : ℝ) + 1)) : ℝ)) =
            fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
          ext k; exact Real.coe_toNNReal _ (by positivity)
        rw [hcoe, NNReal.coe_zero]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      rw [tsub_zero] at h1
      simpa [u, max_eq_right hlt.le] using (tendsto_const_nhds (x := s₀)).max h1
    have hY_lim : Tendsto (fun k ↦ shiftedReserveHat p W s₀ x₀ (u k) ω) atTop
        (𝓝 (shiftedReserveHat p W s₀ x₀ r ω)) :=
      ((continuous_shiftedReserveHat p s₀ x₀ hW).tendsto r).comp hu_lim
    exact ⟨ge_of_tendsto' hY_lim fun k ↦ (hstrict (u k) (hu_mem k)).1.le,
      le_of_tendsto' hY_lim fun k ↦ (hstrict (u k) (hu_mem k)).2.le⟩

omit [MeasurableSpace Ω] in
private lemma eventually_lt_bandExitTime_of_lt_ruin (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (s₀ : ℝ≥0) {x₀ : ℝ} {r : ℝ≥0} (hsr : s₀ ≤ r) {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω))
    (hr_lt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω) :
    ∀ᶠ n in atTop, (r : WithTop ℝ≥0) < bandExitTime p W s₀ x₀ n ω := by
  have hpos_on : ∀ v ∈ Icc s₀ r, 0 < shiftedReserveHat p W s₀ x₀ v ω := fun v hv ↦
    shiftedReserveHat_pos_of_lt_stoppedDiffRuinTime p W s₀ x₀ hv.1
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hv.2) hr_lt)
  obtain ⟨v_min, hv_min_mem, hv_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hsr)
      (continuous_shiftedReserveHat p s₀ x₀ hW).continuousOn
  obtain ⟨v_max, hv_max_mem, hv_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hsr)
      (continuous_shiftedReserveHat p s₀ x₀ hW).continuousOn
  obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt (hpos_on v_min hv_min_mem)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (shiftedReserveHat p W s₀ x₀ v_max ω)
  filter_upwards [Ici_mem_atTop (max M₁ M₂)] with n (hn : max M₁ M₂ ≤ n)
  by_contra hle
  push Not at hle
  cases hτn : bandExitTime p W s₀ x₀ n ω with
  | top => exact absurd (hτn ▸ hle) (not_le_of_gt (WithTop.coe_lt_top r))
  | coe u =>
    have hu_le_r : u ≤ r := WithTop.coe_le_coe.mp (hτn ▸ hle)
    obtain ⟨v, hv_eq, hsu, hv_mem⟩ :=
      (isClosed_Iic.union isClosed_Ici).exists_hittingAfter_eq
        (continuous_shiftedReserveHat p s₀ x₀ hW)
        (by dsimp only [bandExitTime] at hτn; rw [hτn]; exact WithTop.coe_ne_top)
    have hvu : v = u := WithTop.coe_injective (hv_eq.symm.trans hτn)
    subst hvu
    have hv_Icc : v ∈ Icc s₀ r := ⟨hsu, hu_le_r⟩
    rcases hv_mem with hv1 | hv2
    · have h1 : 1 / ((n : ℝ) + 1) < shiftedReserveHat p W s₀ x₀ v ω :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right ((le_max_left _ _).trans hn) 1)).trans_lt
          (hM₁.trans_le (hv_min hv_Icc))
      linarith [show shiftedReserveHat p W s₀ x₀ v ω ≤ 1 / ((n : ℝ) + 1) from hv1]
    · have h2 : shiftedReserveHat p W s₀ x₀ v ω < (n : ℝ) + 1 :=
        (hv_max hv_Icc).trans_lt (hM₂.trans_le (by
          have : (M₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
          linarith))
      linarith [show (n : ℝ) + 1 ≤ shiftedReserveHat p W s₀ x₀ v ω from hv2]

omit [MeasurableSpace Ω] in
private lemma tendsto_stoppedProcess_bandExitTime (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (s₀ : ℝ≥0) {x₀ : ℝ} (hx₀ : 0 < x₀) (T : ℝ≥0) (hsT : s₀ ≤ T) (ω : Ω)
    (hW : Continuous (fun t ↦ W t ω)) :
    Tendsto (fun n ↦ stoppedProcess (shiftedReserveHat p W s₀ x₀)
        (bandExitTime p W s₀ x₀ n) T ω) atTop
      (𝓝 (stoppedProcess (shiftedReserveHat p W s₀ x₀)
        (stoppedDiffRuinTime p W s₀ x₀) T ω)) := by
  by_cases hT : (T : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω
  · have hev : ∀ᶠ n in atTop,
        stoppedProcess (shiftedReserveHat p W s₀ x₀) (bandExitTime p W s₀ x₀ n) T ω =
          stoppedProcess (shiftedReserveHat p W s₀ x₀) (stoppedDiffRuinTime p W s₀ x₀) T ω := by
      filter_upwards [eventually_lt_bandExitTime_of_lt_ruin p s₀ hsT hW hT] with n hn
      rw [stoppedProcess_eq_of_le hn.le, stoppedProcess_eq_of_le hT.le]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · have hle_T : stoppedDiffRuinTime p W s₀ x₀ ω ≤ (T : WithTop ℝ≥0) := le_of_not_gt hT
    cases hτw : stoppedDiffRuinTime p W s₀ x₀ ω with
    | top => exact absurd (hτw ▸ hle_T) (not_le_of_gt (WithTop.coe_lt_top T))
    | coe u =>
      have hu_le_T : u ≤ T := WithTop.coe_le_coe.mp (hτw ▸ hle_T)
      have hYu : shiftedReserveHat p W s₀ x₀ u ω = 0 :=
        shiftedReserveHat_eq_zero_of_stoppedDiffRuinTime_eq p s₀ hx₀ hW hτw
      have hrhs : stoppedProcess (shiftedReserveHat p W s₀ x₀)
          (stoppedDiffRuinTime p W s₀ x₀) T ω = 0 := by
        rw [stoppedProcess_eq_of_ge (hτw ▸ hle_T)]
        have huntop : (stoppedDiffRuinTime p W s₀ x₀ ω).untopA = u := by rw [hτw]; rfl
        rw [huntop, hYu]
      rw [hrhs]
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hx₀
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt x₀
      let N₀ := max N₁ N₂
      have hx_low (n : ℕ) (hn : N₀ ≤ n) : 1 / ((n : ℝ) + 1) < x₀ :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right ((le_max_left _ _).trans hn) 1)).trans_lt hN₁
      have hx_high (n : ℕ) (hn : N₀ ≤ n) : x₀ < (n : ℝ) + 1 :=
        hN₂.trans_le (by
          have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
          linarith)
      let un (n : ℕ) : ℝ≥0 := (bandExitTime p W s₀ x₀ n ω).untopA
      have hun_coe (n : ℕ) : bandExitTime p W s₀ x₀ n ω = (un n : WithTop ℝ≥0) := by
        have hle_u : bandExitTime p W s₀ x₀ n ω ≤ (u : WithTop ℝ≥0) :=
          hτw ▸ bandExitTime_le_stoppedDiffRuinTime p W s₀ x₀ n ω
        cases h : bandExitTime p W s₀ x₀ n ω with
        | top => exact absurd (h ▸ hle_u) (not_le_of_gt (WithTop.coe_lt_top u))
        | coe v =>
          simp only [un, h]
          rfl
      have hun_Icc (n : ℕ) : un n ∈ Icc s₀ u := by
        refine ⟨?_, ?_⟩
        · have hge := bandExitTime_ge p W s₀ x₀ n ω
          rw [hun_coe n, WithTop.coe_le_coe] at hge
          exact hge
        · have hle := hτw ▸ bandExitTime_le_stoppedDiffRuinTime p W s₀ x₀ n ω
          rw [hun_coe n, WithTop.coe_le_coe] at hle
          exact hle
      have hun_mono : Monotone un := fun k n hkn ↦ by
        have hm := bandExitTime_mono p W s₀ x₀ hkn ω
        rw [hun_coe k, hun_coe n, WithTop.coe_le_coe] at hm
        exact hm
      have hun_lim : Tendsto un atTop (𝓝 (⨆ n, un n)) :=
        tendsto_atTop_ciSup hun_mono ⟨u, fun x ⟨k, hk⟩ ↦ hk ▸ (hun_Icc k).2⟩
      have hYun_lim : Tendsto (fun n ↦ shiftedReserveHat p W s₀ x₀ (un n) ω) atTop
          (𝓝 (shiftedReserveHat p W s₀ x₀ (⨆ n, un n) ω)) :=
        ((continuous_shiftedReserveHat p s₀ x₀ hW).tendsto _).comp hun_lim
      obtain ⟨B, hB⟩ := exists_nat_gt (|shiftedReserveHat p W s₀ x₀ (⨆ n, un n) ω| + 1)
      have hYun_zero : Tendsto (fun n ↦ shiftedReserveHat p W s₀ x₀ (un n) ω) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_ ?_
        · filter_upwards [Ici_mem_atTop N₀] with n (hn : N₀ ≤ n)
          have hmem := shiftedReserveHat_mem_Icc_of_le_bandExitTime p s₀
            (hx_low n hn) (hx_high n hn) hW (hun_Icc n).1 (hun_coe n).ge
          exact (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)).trans hmem.1
        · filter_upwards [Ici_mem_atTop (max N₀ B),
            hYun_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n
            (hn : max N₀ B ≤ n) hball
          obtain ⟨v, hv_eq, _, hv_mem⟩ :=
            (isClosed_Iic.union isClosed_Ici).exists_hittingAfter_eq
              (continuous_shiftedReserveHat p s₀ x₀ hW)
              (by dsimp only [bandExitTime] at hun_coe
                  rw [hun_coe n]; exact WithTop.coe_ne_top)
          have hvu : v = un n := WithTop.coe_injective (hv_eq.symm.trans (hun_coe n))
          subst hvu
          rcases hv_mem with hv1 | hv2
          · exact hv1
          · rw [Real.dist_eq, abs_sub_lt_iff] at hball
            rw [mem_Ici] at hv2
            have hBn : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
            have habs : shiftedReserveHat p W s₀ x₀ (un n) ω ≤
                |shiftedReserveHat p W s₀ x₀ (⨆ k, un k) ω| + 1 := by
              linarith [le_abs_self (shiftedReserveHat p W s₀ x₀ (⨆ k, un k) ω), hball.1]
            linarith
      refine hYun_zero.congr' ?_
      filter_upwards with n
      have hle_T_n : bandExitTime p W s₀ x₀ n ω ≤ (T : WithTop ℝ≥0) := by
        rw [hun_coe n, WithTop.coe_le_coe]
        exact (hun_Icc n).2.trans hu_le_T
      rw [stoppedProcess_eq_of_ge hle_T_n]

private lemma measurable_untopA : Measurable (WithTop.untopA : WithTop ℝ≥0 → ℝ≥0) := by
  intro s hs
  classical
  let emb : ℝ≥0 → WithTop ℝ≥0 := fun a ↦ (a : WithTop ℝ≥0)
  let d : ℝ≥0 := Classical.arbitrary ℝ≥0
  have heq : (WithTop.untopA : WithTop ℝ≥0 → ℝ≥0) ⁻¹' s =
      (emb '' s) ∪ (if d ∈ s then ({⊤} : Set (WithTop ℝ≥0)) else ∅) := by
    ext x
    cases x with
    | top =>
      simp only [mem_preimage, mem_union, mem_image, emb]
      have htop : (⊤ : WithTop ℝ≥0).untopA = d := rfl
      rw [htop]
      split_ifs with h0
      · simp [h0]
      · simp only [mem_empty_iff_false, or_false, not_exists, not_and, h0, false_iff]
        intro a _ ha
        exact WithTop.coe_ne_top ha
    | coe v =>
      simp only [mem_preimage, mem_union, mem_image, emb]
      have hcoe : (v : WithTop ℝ≥0).untopA = v := rfl
      rw [hcoe]
      split_ifs with h0
      · simp only [mem_singleton_iff, WithTop.coe_ne_top, or_false]
        exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨a, ha, hav⟩ ↦ Option.some.inj hav ▸ ha⟩
      · simp only [mem_empty_iff_false, or_false]
        exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨a, ha, hav⟩ ↦ Option.some.inj hav ▸ ha⟩
  rw [heq]
  exact ((WithTop.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image).mpr hs).union
    (by split_ifs
        · exact measurableSet_singleton _
        · exact MeasurableSet.empty)

private lemma integrable_survivalCandidate_stopped {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime m.ℱ τ) (s₀ : ℝ≥0) (x₀ : ℝ) (r : ℝ≥0) :
    Integrable (fun ω ↦ survivalCandidate p hp hν hγ hu₀
      (stoppedProcess (shiftedReserveHat p m.W s₀ x₀) τ r ω)) m.P := by
  have := hm.isProbabilityMeasure
  have hY_meas : Measurable (Function.uncurry (shiftedReserveHat p m.W s₀ x₀)) :=
    ((isStronglyPredictable_shiftedReserveHat p hm.isFilteredPreBrownian.adapted
      hm.continuous_W s₀ x₀).mono m.ℱ.predictable_le_prod).measurable
  have ht_meas : Measurable (fun ω ↦ (min (r : WithTop ℝ≥0) (τ ω)).untopA) :=
    measurable_untopA.comp (measurable_const.min hτ.measurable')
  have hstop_meas : Measurable (fun ω ↦
      stoppedProcess (shiftedReserveHat p m.W s₀ x₀) τ r ω) :=
    hY_meas.comp (ht_meas.prodMk measurable_id)
  refine Integrable.of_bound
    (((survivalCandidate_continuous hp hν hγ hu₀).measurable.comp hstop_meas).aestronglyMeasurable)
    1 (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (survivalCandidate_nonneg hp hν hγ hu₀ _)]
  exact survivalCandidate_le_one hp hν hγ hu₀ _

private lemma integral_Ioc_exp_sub_eq {lam : ℝ} (hlam : 0 < lam) {a b : ℝ≥0} (hab : a ≤ b)
    (s₀ : ℝ≥0) :
    (∫ r in Ioc a b, lam * Real.exp (-lam * ((r : ℝ) - (s₀ : ℝ))) ∂nnvolume) =
      Real.exp (-lam * ((a : ℝ) - (s₀ : ℝ))) - Real.exp (-lam * ((b : ℝ) - (s₀ : ℝ))) := by
  let f : ℝ → ℝ := fun x ↦ lam * Real.exp (-lam * (x - (s₀ : ℝ)))
  have hf_cont : Continuous f :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have hint_0c (c : ℝ≥0) : IntegrableOn (fun r : ℝ≥0 ↦ f (r : ℝ)) (Ioc 0 c) nnvolume := by
    have _ := isFiniteMeasure_nnvolume_Ioc 0 c
    refine Integrable.of_bound
      ((hf_cont.measurable.comp
        (NNReal.continuous_coe : Continuous fun x : ℝ≥0 ↦ (x : ℝ)).measurable).aestronglyMeasurable)
      (lam * Real.exp (lam * (s₀ : ℝ))) (.of_forall fun r ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hlam.le
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := NNReal.coe_nonneg r
    nlinarith
  have hsub_0 (c : ℝ≥0) : (∫ r in Ioc 0 c, f (r : ℝ) ∂nnvolume) =
      Real.exp (lam * (s₀ : ℝ)) - Real.exp (-lam * ((c : ℝ) - (s₀ : ℝ))) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc]
    change (∫ x : Ici (0 : ℝ), f x ∂Measure.comap Subtype.val (volume.restrict (Ioc 0 ↑c))) = _
    have hsub : Ioc (0 : ℝ) ↑c ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
    rw [MeasureTheory.integral_subtype_comap measurableSet_Ici f,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg c)]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (c : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-lam * (t - (s₀ : ℝ)))) (f x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ -lam * (t - (s₀ : ℝ))) (-lam) x := by
        simpa using ((hasDerivAt_id x).sub_const (s₀ : ℝ)).const_mul (-lam)
      have hd2 := ((Real.hasDerivAt_exp (-lam * (x - (s₀ : ℝ)))).comp x hd1).neg
      exact hd2.congr_deriv (by dsimp only [f]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable _ _)]
    simp only [zero_sub, mul_neg]
    rw [show -(-lam * (s₀ : ℝ)) = lam * (s₀ : ℝ) by ring]
    ring
  have hsp := integral_Ioc_split_nnreal hab (hint_0c b)
  rw [hsub_0 b, hsub_0 a] at hsp
  linarith

/-- **Dynkin/Itô generator expectation identity** (Section 3, Lemma 4, lines 366–371): for every
$s_0 \le T$ and $x_0 \in \mathbb{R}$,
$$\mathbb{E}[G(Y^{s_0, x_0}_{T \wedge \tau^{s_0, x_0}})]
  = G(x_0) + p.\mathrm{lam} \int_{s_0}^T \mathbb{E}\!\left[\mathbf{1}_{\{r < \tau^{s_0, x_0}\}}
    \int_{\mathbb{R}} (G(Y^{s_0, x_0}_r) - G(Y^{s_0, x_0}_r + y))\,\nu(dy)\right] dr.$$ -/
theorem stoppedDiff_generator_expectation {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {s₀ T : ℝ≥0} (hsT : s₀ ≤ T) (x₀ : ℝ) :
    ∫ ω, survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (shiftedReserveHat p m.W s₀ x₀)
          (stoppedDiffRuinTime p m.W s₀ x₀) T ω) ∂m.P =
      survivalCandidate p hp hν hγ hu₀ x₀ +
        p.lam * ∫ r in Ioc s₀ T,
          ∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            ∫ y, (survivalCandidate p hp hν hγ hu₀ (shiftedReserveHat p m.W s₀ x₀ r ω) -
              survivalCandidate p hp hν hγ hu₀
                (shiftedReserveHat p m.W s₀ x₀ r ω + y)) ∂ν
          else 0) ∂m.P ∂nnvolume := by
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let G := survivalCandidate p hp hν hγ hu₀
  let Y := shiftedReserveHat p m.W s₀ x₀
  let τ := stoppedDiffRuinTime p m.W s₀ x₀
  by_cases hx₀ : x₀ ≤ 0
  · have hτ_eq : ∀ ω, τ ω = s₀ := fun ω ↦ stoppedDiffRuinTime_eq_of_nonpos p m.W s₀ hx₀ ω
    have hG_x₀ : G x₀ = 0 := survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hx₀
    have hlhs : ∫ ω, G (stoppedProcess Y τ T ω) ∂m.P = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      have hle : τ ω ≤ (T : WithTop ℝ≥0) := by
        rw [hτ_eq ω, WithTop.coe_le_coe]; exact hsT
      rw [stoppedProcess_eq_of_ge hle]
      have huntop : (τ ω).untopA = s₀ := by rw [hτ_eq ω]; rfl
      rw [huntop]
      dsimp only [G, Y]
      rw [shiftedReserveHat_of_le p m.W x₀ le_rfl ω]
      exact hG_x₀
    have hrhs : ∫ r in Ioc s₀ T,
        ∫ ω, (if (r : WithTop ℝ≥0) < τ ω then
          ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) ∂m.P ∂nnvolume = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      have hnot : ¬ (r : WithTop ℝ≥0) < τ ω := by
        rw [hτ_eq ω, WithTop.coe_lt_coe]; exact not_lt.mpr hr.1.le
      rw [ite_eq_right hnot]
      rfl
    dsimp only [G, Y, τ] at hlhs hG_x₀ hrhs ⊢
    rw [hlhs, hG_x₀, hrhs, mul_zero, add_zero]
  · push Not at hx₀
    have hc : ∀ᵐ ω ∂m.P, Continuous (fun t ↦ m.W t ω) := .of_forall hm.continuous_W
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hx₀
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt x₀
    let N₀ := max N₁ N₂
    have hx_low (n : ℕ) (hn : N₀ ≤ n) : 1 / ((n : ℝ) + 1) < x₀ :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right ((le_max_left _ _).trans hn) 1)).trans_lt hN₁
    have hx_high (n : ℕ) (hn : N₀ ≤ n) : x₀ < (n : ℝ) + 1 :=
      hN₂.trans_le (by
        have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
        linarith)
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_bound_id_mul_deriv_survivalCandidate hp hν hγ hu₀
    let τn := bandExitTime p m.W s₀ x₀
    have h_approx (n : ℕ) (hn : N₀ ≤ n) :
        ∫ ω, G (stoppedProcess Y (τn n) T ω) ∂m.P =
          G x₀ + p.lam * ∫ r in Ioc s₀ T,
            ∫ ω, (if (r : WithTop ℝ≥0) ≤ τn n ω then
              ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) ∂m.P ∂nnvolume := by
      have hXU : ∀ᵐ ω ∂m.P, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ τn n ω → Y r ω ∈ Ioi (0 : ℝ) := by
        refine .of_forall fun ω r hr ↦ ?_
        dsimp only [Y, τn] at hr ⊢
        by_cases hsr : s₀ ≤ r
        · have hmem := shiftedReserveHat_mem_Icc_of_le_bandExitTime p s₀
            (hx_low n hn) (hx_high n hn) (hm.continuous_W ω) hsr hr
          exact lt_of_lt_of_le (by positivity) hmem.1
        · push Not at hsr
          rw [shiftedReserveHat_of_le p m.W x₀ hsr.le ω]
          exact hx₀
      have hIto := (shiftedReserveHat_isItoProcess hm s₀ x₀).stoppedProcess_comp_contDiffOn
        (isStoppingTime_bandExitTime hm s₀ x₀ n) isOpen_Ioi
        (survivalCandidate_contDiffOn hp hν hγ hu₀)
        (survivalCandidate_continuous hp hν hγ hu₀).measurable hXU
      let σn : ℝ≥0 → Ω → ℝ := fun r ω ↦ if (r : WithTop ℝ≥0) ≤ τn n ω then
        deriv G (Y r ω) * (if s₀ < r then p.vol * Y r ω else 0) else 0
      have hσn_bi : BrownianIntegrable m.ℱ m.P σn := by
        refine ⟨hIto.locallyBrownianIntegrable_diff.isStronglyPredictable, fun R ↦ ?_⟩
        refine MemLp.of_bound
          ((hIto.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
            m.ℱ.predictable_le_prod).measurable).aestronglyMeasurable
          (C₁ * ((n : ℝ) + 1) * (|p.vol| * ((n : ℝ) + 1))) (.of_forall fun q ↦ ?_)
        dsimp only [Function.uncurry, σn, G, Y, τn]
        rw [Real.norm_eq_abs]
        split_ifs with hq1 hq2
        · have hmem := shiftedReserveHat_mem_Icc_of_le_bandExitTime p s₀
            (hx_low n hn) (hx_high n hn) (hm.continuous_W q.2) hq2.le hq1
          have hY_pos : 0 < shiftedReserveHat p m.W s₀ x₀ q.1 q.2 :=
            lt_of_lt_of_le (by positivity) hmem.1
          have hd_le : |deriv (survivalCandidate p hp hν hγ hu₀)
              (shiftedReserveHat p m.W s₀ x₀ q.1 q.2)| ≤ C₁ * ((n : ℝ) + 1) := by
            have h1 := hC₁ (shiftedReserveHat p m.W s₀ x₀ q.1 q.2) hY_pos
            have h2 : |deriv (survivalCandidate p hp hν hγ hu₀)
                (shiftedReserveHat p m.W s₀ x₀ q.1 q.2)| ≤
                C₁ / shiftedReserveHat p m.W s₀ x₀ q.1 q.2 := by
              rwa [le_div_iff₀' hY_pos]
            calc |deriv (survivalCandidate p hp hν hγ hu₀)
                    (shiftedReserveHat p m.W s₀ x₀ q.1 q.2)|
                ≤ C₁ / shiftedReserveHat p m.W s₀ x₀ q.1 q.2 := h2
              _ ≤ C₁ / (1 / ((n : ℝ) + 1)) :=
                  div_le_div_of_nonneg_left hC₁_pos.le (by positivity) hmem.1
              _ = C₁ * ((n : ℝ) + 1) := by field_simp
          have hv_le : |p.vol * shiftedReserveHat p m.W s₀ x₀ q.1 q.2| ≤
              |p.vol| * ((n : ℝ) + 1) := by
            rw [abs_mul, abs_of_pos hY_pos]
            exact mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg _)
          rw [abs_mul]
          exact mul_le_mul hd_le hv_le (abs_nonneg _) (by positivity)
        · rw [mul_zero, abs_zero]; positivity
        · rw [abs_zero]; positivity
      have hloc_eq := hm.isFilteredPreBrownian.localItoIntegral_eq_itoIntegral_indist hc hσn_bi
      have hmart0 := hm.isFilteredPreBrownian.integral_itoIntegral_eq_zero hc hσn_bi T
      have hY0 : ∀ ω, stoppedProcess (fun t ω' ↦ G (Y t ω')) (τn n) 0 ω = G x₀ := fun ω ↦ by
        dsimp only [G, Y, τn]
        have h0 : (0 : WithTop ℝ≥0) ≤ bandExitTime p m.W s₀ x₀ n ω :=
          le_trans (WithTop.coe_le_coe.mpr zero_le) (bandExitTime_ge p m.W s₀ x₀ n ω)
        rw [stoppedProcess_eq_of_le h0, shiftedReserveHat_of_le p m.W x₀ zero_le ω]
      have hG_stop (t : ℝ≥0) (ω : Ω) :
          stoppedProcess (fun r ω' ↦ G (Y r ω')) (τn n) t ω =
            G (stoppedProcess Y (τn n) t ω) := by
        by_cases hle : (t : WithTop ℝ≥0) ≤ τn n ω
        · simp only [stoppedProcess_eq_of_le hle]
        · simp only [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
      let μn : ℝ≥0 → Ω → ℝ := fun r ω ↦
        if (r : WithTop ℝ≥0) ≤ τn n ω then
          deriv G (Y r ω) * (if s₀ < r then p.drift * Y r ω - p.c else 0) +
            (1 / 2) * deriv (deriv G) (Y r ω) * (if s₀ < r then p.vol * Y r ω else 0) ^ 2
        else 0
      have hμn_eq (r : ℝ≥0) (ω : Ω) : μn r ω =
          if s₀ < r ∧ (r : WithTop ℝ≥0) ≤ τn n ω then
            -p.lam * ∫ y, (G (Y r ω + y) - G (Y r ω)) ∂ν
          else 0 := by
        dsimp only [μn, G, Y, τn]
        by_cases hr1 : (r : WithTop ℝ≥0) ≤ bandExitTime p m.W s₀ x₀ n ω <;> by_cases hr2 : s₀ < r
        · rw [ite_eq_left hr1, ite_eq_left hr2, ite_eq_left hr2, ite_eq_left ⟨hr2, hr1⟩]
          have hmem := shiftedReserveHat_mem_Icc_of_le_bandExitTime p s₀
            (hx_low n hn) (hx_high n hn) (hm.continuous_W ω) hr2.le hr1
          have hY_pos : 0 < shiftedReserveHat p m.W s₀ x₀ r ω :=
            lt_of_lt_of_le (by positivity) hmem.1
          obtain ⟨_, _, hide⟩ := survivalCandidate_satisfiesRuinsIDE hp hν hγ hu₀
            (shiftedReserveHat p m.W s₀ x₀ r ω) hY_pos
          simp only [AnnuityParams.drift_def, AnnuityParams.vol_def]
          linarith
        · rw [ite_eq_left hr1, ite_eq_right hr2, ite_eq_right hr2,
            ite_eq_right (fun h : s₀ < r ∧ _ ↦ hr2 h.1)]
          ring
        · rw [ite_eq_right hr1,
            ite_eq_right (fun h : _ ∧ (r : WithTop ℝ≥0) ≤ bandExitTime p m.W s₀ x₀ n ω ↦ hr1 h.2)]
        · rw [ite_eq_right hr1, ite_eq_right (fun h : s₀ < r ∧ _ ↦ hr2 h.1)]
      have hmeas_Y : Measurable (Function.uncurry Y) :=
        ((isStronglyPredictable_shiftedReserveHat p hm.isFilteredPreBrownian.adapted
          hm.continuous_W s₀ x₀).mono m.ℱ.predictable_le_prod).measurable
      have hmeas_τn : MeasurableSet {q : ℝ≥0 × Ω | (q.1 : WithTop ℝ≥0) ≤ τn n q.2} :=
        m.ℱ.predictable_le_prod _
          (isStoppingTime_bandExitTime hm s₀ x₀ n).measurableSet_predictable_ge
      let F : ℝ≥0 × Ω → ℝ := fun q ↦
        if s₀ < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τn n q.2 then
          -p.lam * ∫ y, (G (Y q.1 q.2 + y) - G (Y q.1 q.2)) ∂ν
        else 0
      have hF_meas : Measurable F :=
        Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter hmeas_τn)
          (measurable_const.mul ((measurable_jumpDiff_integral hp hν hγ hu₀).comp hmeas_Y))
          measurable_const
      have _ := isFiniteMeasure_nnvolume_Ioc 0 T
      have hF_int : Integrable F ((nnvolume.restrict (Ioc 0 T)).prod m.P) := by
        refine Integrable.of_bound hF_meas.aestronglyMeasurable p.lam (.of_forall fun q ↦ ?_)
        dsimp only [F]
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_mul, abs_neg, abs_of_pos hp.lam_pos]
          exact mul_le_of_le_one_right hp.lam_pos.le (jumpDiff_integral_abs_le hp hν hγ hu₀ _)
        · rw [abs_zero]; exact hp.lam_pos.le
      have hae_eq : (fun ω ↦ G (stoppedProcess Y (τn n) T ω)) =ᵐ[m.P]
          fun ω ↦ G x₀ + (∫ r in Ioc 0 T, F (r, ω) ∂nnvolume) +
            hm.isFilteredPreBrownian.itoIntegral σn T ω := by
        filter_upwards [hIto.eq_indist, hloc_eq.ae_eq_eval T] with ω h1 h2
        have h1T := h1 T
        rw [hG_stop T ω, hY0 ω, h2] at h1T
        have hint_eq : (∫ r in Ioc 0 T, μn r ω ∂nnvolume) =
            ∫ r in Ioc 0 T, F (r, ω) ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ hμn_eq r ω
        rw [hint_eq] at h1T
        exact h1T
      let g₁ : Ω → ℝ := fun _ ↦ G x₀
      let g₂ : Ω → ℝ := fun ω ↦ ∫ r in Ioc 0 T, F (r, ω) ∂nnvolume
      let g₃ : Ω → ℝ := hm.isFilteredPreBrownian.itoIntegral σn T
      have hg₁ : Integrable g₁ m.P := integrable_const (G x₀)
      have hg₂ : Integrable g₂ m.P := hF_int.integral_prod_right
      have hg₃ : Integrable g₃ m.P :=
        (hm.isFilteredPreBrownian.memLp_itoIntegral hc hσn_bi T).integrable one_le_two
      have h12_int : (∫ ω, (g₁ + g₂) ω ∂m.P) = (∫ ω, g₁ ω ∂m.P) + (∫ ω, g₂ ω ∂m.P) :=
        integral_add hg₁ hg₂
      have h123_int := integral_add (hg₁.add hg₂) hg₃
      rw [h12_int] at h123_int
      simp only [Pi.add_apply] at h123_int
      rw [integral_congr_ae hae_eq, h123_int]
      dsimp only [g₁, g₂, g₃]
      rw [hmart0, add_zero, integral_const, probReal_univ, one_smul,
        ← integral_prod_symm F hF_int, integral_prod F hF_int]
      congr 1
      have hIoc_split : (∫ r in Ioc 0 T, ∫ ω, F (r, ω) ∂m.P ∂nnvolume) =
          ∫ r in Ioc s₀ T, ∫ ω, F (r, ω) ∂m.P ∂nnvolume := by
        rw [integral_Ioc_split_nnreal hsT hF_int.integral_prod_left]
        have h0 : (∫ r in Ioc 0 s₀, ∫ ω, F (r, ω) ∂m.P ∂nnvolume) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
          refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
          dsimp only [F]
          rw [ite_eq_right (fun h : s₀ < r ∧ _ ↦ not_lt.mpr hr.2 h.1)]
          rfl
        rw [h0, zero_add]
      rw [hIoc_split, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [F]
      by_cases hτr : (r : WithTop ℝ≥0) ≤ τn n ω
      · rw [ite_eq_left ⟨hr.1, hτr⟩, ite_eq_left hτr, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        ring
      · rw [ite_eq_right (fun h : s₀ < r ∧ _ ↦ hτr h.2), ite_eq_right hτr, mul_zero]
    have h_lhs_lim : Tendsto (fun n ↦ ∫ ω, G (stoppedProcess Y (τn n) T ω) ∂m.P) atTop
        (𝓝 (∫ ω, G (stoppedProcess Y τ T ω) ∂m.P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (integrable_survivalCandidate_stopped hp hν hγ hu₀ hm
          (isStoppingTime_bandExitTime hm s₀ x₀ n) s₀ x₀ T).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ .of_forall fun ω ↦ ?_)
        (.of_forall fun ω ↦
          ((survivalCandidate_continuous hp hν hγ hu₀).tendsto _).comp
            (tendsto_stoppedProcess_bandExitTime p s₀ hx₀ T hsT ω (hm.continuous_W ω)))
      rw [Real.norm_eq_abs, abs_of_nonneg (survivalCandidate_nonneg hp hν hγ hu₀ _)]
      exact survivalCandidate_le_one hp hν hγ hu₀ _
    let μP := (nnvolume.restrict (Ioc s₀ T)).prod m.P
    have hμP_fin : IsFiniteMeasure μP := by
      have _ := isFiniteMeasure_nnvolume_Ioc s₀ T
      infer_instance
    let Hn (n : ℕ) (q : ℝ≥0 × Ω) : ℝ :=
      if (q.1 : WithTop ℝ≥0) ≤ τn n q.2 then
        ∫ y, (G (Y q.1 q.2) - G (Y q.1 q.2 + y)) ∂ν
      else 0
    let Hlim (q : ℝ≥0 × Ω) : ℝ :=
      if (q.1 : WithTop ℝ≥0) < τ q.2 then
        ∫ y, (G (Y q.1 q.2) - G (Y q.1 q.2 + y)) ∂ν
      else 0
    have hmeas_Y : Measurable (Function.uncurry Y) :=
      ((isStronglyPredictable_shiftedReserveHat p hm.isFilteredPreBrownian.adapted
        hm.continuous_W s₀ x₀).mono m.ℱ.predictable_le_prod).measurable
    have hmeas_τ : MeasurableSet {q : ℝ≥0 × Ω | (q.1 : WithTop ℝ≥0) < τ q.2} :=
      measurableSet_lt (WithTop.measurable_coe.comp measurable_fst)
        ((isStoppingTime_stoppedDiffRuinTime hm s₀ x₀).measurable'.comp measurable_snd)
    have hHn_meas (n : ℕ) : Measurable (Hn n) :=
      Measurable.ite
        (m.ℱ.predictable_le_prod _
          (isStoppingTime_bandExitTime hm s₀ x₀ n).measurableSet_predictable_ge)
        ((measurable_jumpDiff_integral_rev hp hν hγ hu₀).comp hmeas_Y) measurable_const
    have hHlim_meas : Measurable Hlim :=
      Measurable.ite hmeas_τ
        ((measurable_jumpDiff_integral_rev hp hν hγ hu₀).comp hmeas_Y) measurable_const
    have hae_Hn : ∀ᵐ q ∂μP, Tendsto (fun n ↦ Hn n q) atTop (𝓝 (Hlim q)) := by
      let bad : Set (ℝ≥0 × Ω) := {q | ¬ Tendsto (fun n ↦ Hn n q) atTop (𝓝 (Hlim q))}
      have hmeas_bad : MeasurableSet bad := by
        have heq : {q : ℝ≥0 × Ω | Tendsto (fun n ↦ Hn n q) atTop (𝓝 (Hlim q))} =
            {q : ℝ≥0 × Ω | Tendsto (fun n ↦ (Hn n - Hlim) q) atTop (𝓝 0)} := by
          ext q; simp [tendsto_sub_nhds_zero_iff]
        exact (heq ▸ measurableSet_tendsto (𝓝 0) fun n ↦ (hHn_meas n).sub hHlim_meas).compl
      have hzero : ∀ ω, (nnvolume.restrict (Ioc s₀ T)) (Prod.mk ω ⁻¹' (Prod.swap ⁻¹' bad)) = 0 := by
        intro ω
        change (nnvolume.restrict (Ioc s₀ T))
          {r : ℝ≥0 | ¬ Tendsto (fun n ↦ Hn n (r, ω)) atTop (𝓝 (Hlim (r, ω)))} = 0
        rw [← ae_iff, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (nnvolume_singleton_eq_zero (τ ω).untopA)] with
          r hr_ne (hr : r ∈ Ioc s₀ T)
        rw [mem_compl_iff, mem_singleton_iff] at hr_ne
        have hr_ne_τ : (r : WithTop ℝ≥0) ≠ τ ω := by
          intro heq
          apply hr_ne
          simp only [← heq]
          rfl
        by_cases hr_lt : (r : WithTop ℝ≥0) < τ ω
        · have hev : ∀ᶠ n in atTop, Hn n (r, ω) = Hlim (r, ω) := by
            filter_upwards [eventually_lt_bandExitTime_of_lt_ruin p s₀ hr.1.le
              (hm.continuous_W ω) hr_lt] with n hn
            dsimp only [Hn, Hlim]
            rw [ite_eq_left hn.le, ite_eq_left hr_lt]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · have hτ_lt_r : τ ω < (r : WithTop ℝ≥0) :=
            lt_of_le_of_ne (le_of_not_gt hr_lt) hr_ne_τ.symm
          have hev : ∀ n, Hn n (r, ω) = Hlim (r, ω) := fun n ↦ by
            have hnot_n : ¬ (r : WithTop ℝ≥0) ≤ τn n ω :=
              not_le.mpr (lt_of_le_of_lt
                (bandExitTime_le_stoppedDiffRuinTime p m.W s₀ x₀ n ω) hτ_lt_r)
            dsimp only [Hn, Hlim]
            rw [ite_eq_right hnot_n, ite_eq_right hr_lt]
          exact tendsto_const_nhds.congr fun n ↦ (hev n).symm
      dsimp only [μP]
      rw [ae_iff, ← Measure.prod_swap, Measure.map_apply measurable_swap hmeas_bad,
        Measure.prod_apply (hmeas_bad.preimage measurable_swap)]
      simp only [hzero, lintegral_zero]
    have hHn_int (n : ℕ) : Integrable (Hn n) μP := by
      refine Integrable.of_bound (hHn_meas n).aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
      dsimp only [Hn, G, Y]
      rw [Real.norm_eq_abs]
      split_ifs
      · exact jumpDiff_integral_rev_abs_le hp hν hγ hu₀ _
      · rw [abs_zero]; exact zero_le_one
    have hHlim_int : Integrable Hlim μP := by
      refine Integrable.of_bound hHlim_meas.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
      dsimp only [Hlim, G, Y]
      rw [Real.norm_eq_abs]
      split_ifs
      · exact jumpDiff_integral_rev_abs_le hp hν hγ hu₀ _
      · rw [abs_zero]; exact zero_le_one
    have h_rhs_lim : Tendsto
        (fun n ↦ G x₀ + p.lam * ∫ r in Ioc s₀ T,
          ∫ ω, (if (r : WithTop ℝ≥0) ≤ τn n ω then
            ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) ∂m.P ∂nnvolume) atTop
        (𝓝 (G x₀ + p.lam * ∫ r in Ioc s₀ T,
          ∫ ω, (if (r : WithTop ℝ≥0) < τ ω then
            ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) ∂m.P ∂nnvolume)) := by
      have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hHn_meas n).aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ .of_forall fun q ↦ by
          dsimp only [Hn, G, Y]; rw [Real.norm_eq_abs]; split_ifs
          · exact jumpDiff_integral_rev_abs_le hp hν hγ hu₀ _
          · rw [abs_zero]; exact zero_le_one)
        hae_Hn
      have hp1 (n : ℕ) : (∫ q, Hn n q ∂μP) =
          ∫ r in Ioc s₀ T, ∫ ω, (if (r : WithTop ℝ≥0) ≤ τn n ω then
            ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) ∂m.P ∂nnvolume :=
        integral_prod (Hn n) (hHn_int n)
      have hp2 : (∫ q, Hlim q ∂μP) =
          ∫ r in Ioc s₀ T, ∫ ω, (if (r : WithTop ℝ≥0) < τ ω then
            ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) ∂m.P ∂nnvolume :=
        integral_prod Hlim hHlim_int
      rw [hp2] at hdct
      have hdct' := hdct.congr' (.of_forall hp1)
      exact tendsto_const_nhds.add (hdct'.const_mul p.lam)
    have hev_eq : (fun n ↦ ∫ ω, G (stoppedProcess Y (τn n) T ω) ∂m.P) =ᶠ[atTop]
        (fun n ↦ G x₀ + p.lam * ∫ r in Ioc s₀ T,
          ∫ ω, (if (r : WithTop ℝ≥0) ≤ τn n ω then
            ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) ∂m.P ∂nnvolume) := by
      filter_upwards [Ici_mem_atTop N₀] with n hn
      exact h_approx n hn
    exact tendsto_nhds_unique (h_lhs_lim.congr' hev_eq) h_rhs_lim

/-- **Single-jump renewal balance** (Section 3, Lemma 4, lines 366–375): for any $s_0 \le T$ and
any initial post-jump level $x_0 \in \mathbb{R}$,
$$e^{-p.\mathrm{lam}(T - s_0)} \mathbb{E}[G(Y^{s_0, x_0}_{T \wedge \tau^{s_0, x_0}})]
  + p.\mathrm{lam} \int_{s_0}^T e^{-p.\mathrm{lam}(r - s_0)}
    \mathbb{E}\!\left[\mathbf{1}_{\{r < \tau^{s_0, x_0}\}}
      \int_{\mathbb{R}} G(Y^{s_0, x_0}_r + y)\,\nu(dy)\right] dr
  = G(x_0).$$ -/
theorem shiftedReserveHat_renewal_balance {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    {s₀ T : ℝ≥0} (hsT : s₀ ≤ T) (x₀ : ℝ) :
    Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) *
        (∫ ω, survivalCandidate p hp hν hγ hu₀
          (stoppedProcess (shiftedReserveHat p m.W s₀ x₀)
            (stoppedDiffRuinTime p m.W s₀ x₀) T ω) ∂m.P) +
      p.lam * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
        (∫ ω, (if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
          ∫ y, survivalCandidate p hp hν hγ hu₀
            (shiftedReserveHat p m.W s₀ x₀ r ω + y) ∂ν
        else 0) ∂m.P) ∂nnvolume =
      survivalCandidate p hp hν hγ hu₀ x₀ := by
  have := hm.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  have := hp.lam_pos
  let G := survivalCandidate p hp hν hγ hu₀
  let Y := shiftedReserveHat p m.W s₀ x₀
  let τ := stoppedDiffRuinTime p m.W s₀ x₀
  let f (r : ℝ≥0) : ℝ := ∫ ω, G (stoppedProcess Y τ r ω) ∂m.P
  let h (r : ℝ≥0) : ℝ := p.lam * ∫ ω,
    (if (r : WithTop ℝ≥0) < τ ω then ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) ∂m.P
  let j (r : ℝ≥0) : ℝ := p.lam * ∫ ω,
    (if (r : WithTop ℝ≥0) < τ ω then ∫ y, G (Y r ω + y) ∂ν else 0) ∂m.P
  have hmeas_Y : Measurable (Function.uncurry Y) :=
    ((isStronglyPredictable_shiftedReserveHat p hm.isFilteredPreBrownian.adapted
      hm.continuous_W s₀ x₀).mono m.ℱ.predictable_le_prod).measurable
  have hmeas_τ : MeasurableSet {q : ℝ≥0 × Ω | (q.1 : WithTop ℝ≥0) < τ q.2} :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_fst)
      ((isStoppingTime_stoppedDiffRuinTime hm s₀ x₀).measurable'.comp measurable_snd)
  have hH_meas : Measurable (fun q : ℝ≥0 × Ω ↦
      if (q.1 : WithTop ℝ≥0) < τ q.2 then ∫ y, (G (Y q.1 q.2) - G (Y q.1 q.2 + y)) ∂ν else 0) :=
    Measurable.ite hmeas_τ
      ((measurable_jumpDiff_integral_rev hp hν hγ hu₀).comp hmeas_Y) measurable_const
  have hJ_meas : Measurable (fun q : ℝ≥0 × Ω ↦
      if (q.1 : WithTop ℝ≥0) < τ q.2 then ∫ y, G (Y q.1 q.2 + y) ∂ν else 0) :=
    Measurable.ite hmeas_τ ((measurable_jumpTarget_integral hp hν hγ hu₀).comp hmeas_Y)
      measurable_const
  have hh_meas : Measurable h :=
    measurable_const.mul hH_meas.stronglyMeasurable.integral_prod_right.measurable
  have hj_meas : Measurable j :=
    measurable_const.mul hJ_meas.stronglyMeasurable.integral_prod_right.measurable
  have hH_int (r : ℝ≥0) : Integrable (fun ω ↦
      if (r : WithTop ℝ≥0) < τ ω then ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) m.P := by
    refine Integrable.of_bound
      (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)
    dsimp only [G, Y]
    rw [Real.norm_eq_abs]; split_ifs
    · exact jumpDiff_integral_rev_abs_le hp hν hγ hu₀ _
    · rw [abs_zero]; exact zero_le_one
  have hJ_int (r : ℝ≥0) : Integrable (fun ω ↦
      if (r : WithTop ℝ≥0) < τ ω then ∫ y, G (Y r ω + y) ∂ν else 0) m.P := by
    refine Integrable.of_bound
      (hJ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)
    dsimp only [G, Y]
    rw [Real.norm_eq_abs]; split_ifs
    · exact jumpTarget_integral_abs_le hp hν hγ hu₀ _
    · rw [abs_zero]; exact zero_le_one
  have hh_bdd (r : ℝ≥0) : |h r| ≤ p.lam := by
    dsimp only [h]
    rw [abs_mul, abs_of_pos hp.lam_pos]
    refine mul_le_of_le_one_right hp.lam_pos.le ?_
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono (hH_int r).abs (integrable_const 1) fun ω ↦ ?_).trans (by simp)
    dsimp only [G, Y]
    split_ifs
    · exact jumpDiff_integral_rev_abs_le hp hν hγ hu₀ _
    · rw [abs_zero]; exact zero_le_one
  have hrel_j (r : ℝ≥0) (hsr : s₀ < r) : j r = p.lam * f r - h r := by
    dsimp only [j, f, h]
    have hsub_int : (∫ ω, (if (r : WithTop ℝ≥0) < τ ω then
          ∫ y, (G (Y r ω) - G (Y r ω + y)) ∂ν else 0) ∂m.P) =
        (∫ ω, G (stoppedProcess Y τ r ω) ∂m.P) -
          ∫ ω, (if (r : WithTop ℝ≥0) < τ ω then ∫ y, G (Y r ω + y) ∂ν else 0) ∂m.P := by
      have hi1 := integrable_survivalCandidate_stopped hp hν hγ hu₀ hm
        (isStoppingTime_stoppedDiffRuinTime hm s₀ x₀) s₀ x₀ r
      rw [← integral_sub hi1 (hJ_int r)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [G, Y, τ]
      have hG_stop : survivalCandidate p hp hν hγ hu₀
          (stoppedProcess (shiftedReserveHat p m.W s₀ x₀)
            (stoppedDiffRuinTime p m.W s₀ x₀) r ω) =
          if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω then
            survivalCandidate p hp hν hγ hu₀ (shiftedReserveHat p m.W s₀ x₀ r ω)
          else 0 := by
        by_cases hx₀ : 0 < x₀
        · exact survivalCandidate_stoppedProcess_eq_ite hp hν hγ hu₀ s₀ hx₀ r (hm.continuous_W ω)
        · push Not at hx₀
          have hτ_eq : stoppedDiffRuinTime p m.W s₀ x₀ ω = s₀ :=
            stoppedDiffRuinTime_eq_of_nonpos p m.W s₀ hx₀ ω
          have hnot : ¬ (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω := by
            rw [hτ_eq, WithTop.coe_lt_coe]; exact not_lt.mpr hsr.le
          rw [ite_eq_right hnot,
            stoppedProcess_eq_of_ge (by rw [hτ_eq]; exact WithTop.coe_le_coe.mpr hsr.le)]
          have huntop : (stoppedDiffRuinTime p m.W s₀ x₀ ω).untopA = s₀ := by rw [hτ_eq]; rfl
          rw [huntop, shiftedReserveHat_of_le p m.W x₀ le_rfl ω]
          exact survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hx₀
      rw [hG_stop]
      by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p m.W s₀ x₀ ω
      · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt,
          integral_sub (integrable_const _) (jumpTarget_integrable hp hν hγ hu₀ _),
          integral_const, probReal_univ, one_smul]
      · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hlt, sub_zero]
    rw [hsub_int]
    ring
  have hf_eq (r : ℝ≥0) (hsr : s₀ ≤ r) : f r = G x₀ + ∫ v in Ioc s₀ r, h v ∂nnvolume := by
    dsimp only [f, h, G, Y, τ]
    rw [integral_const_mul]
    exact stoppedDiff_generator_expectation hp hν hγ hu₀ hm hsr x₀
  let μT := nnvolume.restrict (Ioc s₀ T)
  have hμT_fin : IsFiniteMeasure μT := isFiniteMeasure_nnvolume_Ioc s₀ T
  let K : ℝ≥0 × ℝ≥0 → ℝ := fun q ↦
    if q.1 ≤ q.2 then p.lam * Real.exp (-p.lam * ((q.2 : ℝ) - (s₀ : ℝ))) * h q.1 else 0
  have hcoe_meas : Measurable (fun x : ℝ≥0 ↦ (x : ℝ)) := NNReal.continuous_coe.measurable
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((hcoe_meas.comp measurable_snd).sub measurable_const)))).mul
        (hh_meas.comp measurable_fst))
      measurable_const
  have hK_int : Integrable K (μT.prod μT) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable (p.lam * p.lam) ?_
    dsimp only [μT]
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine .of_forall fun q hq ↦ ?_
    dsimp only [K]
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_pos hp.lam_pos, abs_of_pos (Real.exp_pos _)]
      calc p.lam * Real.exp (-p.lam * ((q.2 : ℝ) - (s₀ : ℝ))) * |h q.1|
          ≤ (p.lam * 1) * p.lam :=
            mul_le_mul (mul_le_mul_of_nonneg_left (exp_neg_mul_sub_le_one hp.lam_pos hq.2.1.le)
              hp.lam_pos.le) (hh_bdd q.1) (abs_nonneg _) (by positivity)
        _ = p.lam * p.lam := by ring
    · rw [abs_zero]; positivity
  have hfubini : (∫ r in Ioc s₀ T, p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
        ∫ v in Ioc s₀ r, h v ∂nnvolume ∂nnvolume) =
      ∫ v in Ioc s₀ T, h v * (Real.exp (-p.lam * ((v : ℝ) - (s₀ : ℝ))) -
        Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ)))) ∂nnvolume := by
    have hlhs : (∫ r in Ioc s₀ T, p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
          ∫ v in Ioc s₀ r, h v ∂nnvolume ∂nnvolume) =
        ∫ r, ∫ v, K (v, r) ∂μT ∂μT := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [← integral_const_mul]
      have hIoc_eq : Ioc s₀ r = Ioc s₀ T ∩ Iic r := by
        ext v; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; constructor
        · intro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hr.2⟩, h2⟩
        · intro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      rw [hIoc_eq, ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      simp only [K, indicator, mem_Iic]
    have hrhs : (∫ v in Ioc s₀ T, h v * (Real.exp (-p.lam * ((v : ℝ) - (s₀ : ℝ))) -
          Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ)))) ∂nnvolume) =
        ∫ v, ∫ r, K (v, r) ∂μT ∂μT := by
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
      rw [← integral_Ioc_exp_sub_eq hp.lam_pos hv.2 s₀, ← integral_const_mul]
      have hIoc_eq : Ioc v T = Ioc s₀ T ∩ Ioi v := by
        ext r; simp only [mem_Ioc, mem_inter_iff, mem_Ioi]; constructor
        · intro ⟨h1, h2⟩; exact ⟨⟨hv.1.trans h1, h2⟩, h1⟩
        · intro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
      have hae_Ioi_Ici : (fun r : ℝ≥0 ↦ (Ioi v).indicator
            (fun r ↦ h v * (p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))))) r) =ᵐ[μT]
          fun r ↦ K (v, r) := by
        dsimp only [μT]
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (nnvolume_singleton_eq_zero v)] with r hr_ne _
        rw [mem_compl_iff, mem_singleton_iff] at hr_ne
        simp only [K, indicator, mem_Ioi]
        by_cases hvr : v < r
        · rw [ite_eq_left hvr, ite_eq_left hvr.le]; ring
        · have hnot_le : ¬ v ≤ r := not_le.mpr (lt_of_le_of_ne (not_lt.mp hvr) hr_ne)
          rw [ite_eq_right hvr, ite_eq_right hnot_le]
      rw [hIoc_eq, ← setIntegral_indicator measurableSet_Ioi]
      exact integral_congr_ae hae_Ioi_Ici
    rw [hlhs, hrhs, ← integral_prod_symm K hK_int, integral_prod K hK_int]
  have hint_j : (∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
        ∫ ω, (if (r : WithTop ℝ≥0) < τ ω then ∫ y, G (Y r ω + y) ∂ν else 0) ∂m.P ∂nnvolume) =
      (1 / p.lam) * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * j r ∂nnvolume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    dsimp only [j]
    field_simp [hp.lam_pos.ne']
  have hint_j_split : (∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * j r ∂nnvolume) =
      (∫ r in Ioc s₀ T, p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * G x₀ ∂nnvolume) +
      (∫ r in Ioc s₀ T, p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
        ∫ v in Ioc s₀ r, h v ∂nnvolume ∂nnvolume) -
      ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * h r ∂nnvolume := by
    have h1 : IntegrableOn (fun r : ℝ≥0 ↦ p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * G x₀)
        (Ioc s₀ T) nnvolume := by
      refine Integrable.of_bound ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hcoe_meas.sub measurable_const)))).mul
        measurable_const).aestronglyMeasurable (p.lam * |G x₀|) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun r hr ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp.lam_pos, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hp.lam_pos.le (exp_neg_mul_sub_le_one hp.lam_pos hr.1.le))
        (abs_nonneg _)
    have h2 : IntegrableOn (fun r : ℝ≥0 ↦ p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
          ∫ v in Ioc s₀ r, h v ∂nnvolume) (Ioc s₀ T) nnvolume := by
      have hp_right := hK_int.integral_prod_right
      dsimp only [μT] at hp_right
      refine hp_right.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun r hr ↦ ?_
      rw [← integral_const_mul]
      have hIoc_eq : Ioc s₀ r = Ioc s₀ T ∩ Iic r := by
        ext v; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; constructor
        · intro ⟨ha, hb⟩; exact ⟨⟨ha, hb.trans hr.2⟩, hb⟩
        · intro ⟨⟨ha, _⟩, hb⟩; exact ⟨ha, hb⟩
      rw [hIoc_eq, ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      simp only [K, indicator, mem_Iic]
    have h3 : IntegrableOn (fun r : ℝ≥0 ↦ Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * h r)
        (Ioc s₀ T) nnvolume := by
      refine Integrable.of_bound ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hcoe_meas.sub measurable_const))).mul
        hh_meas).aestronglyMeasurable p.lam ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun r hr ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * |h r|
          ≤ 1 * p.lam := mul_le_mul (exp_neg_mul_sub_le_one hp.lam_pos hr.1.le)
            (hh_bdd r) (abs_nonneg _) zero_le_one
        _ = p.lam := one_mul _
    have h12 := integral_add h1 h2
    have h123 := integral_sub (h1.add h2) h3
    simp only [Pi.add_apply] at h123
    rw [h12] at h123
    rw [← h123]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [hrel_j r hr.1, hf_eq r hr.1.le]
    ring
  have h_const_int :
      (∫ r in Ioc s₀ T, p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * G x₀ ∂nnvolume) =
      G x₀ * (1 - Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ)))) := by
    have heq : (fun r : ℝ≥0 ↦ p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) * G x₀) =
        fun r : ℝ≥0 ↦ G x₀ * (p.lam * Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ)))) := by
      ext r; ring
    rw [heq, integral_const_mul, integral_Ioc_exp_sub_eq hp.lam_pos hsT s₀]
    simp
  have h_sub_int : (∫ v in Ioc s₀ T, h v * (Real.exp (-p.lam * ((v : ℝ) - (s₀ : ℝ))) -
        Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ)))) ∂nnvolume) =
      (∫ v in Ioc s₀ T, Real.exp (-p.lam * ((v : ℝ) - (s₀ : ℝ))) * h v ∂nnvolume) -
      Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) * ∫ v in Ioc s₀ T, h v ∂nnvolume := by
    have hi_h : IntegrableOn h (Ioc s₀ T) nnvolume :=
      Integrable.of_bound hh_meas.aestronglyMeasurable p.lam (.of_forall fun v ↦ hh_bdd v)
    have hi_1 : IntegrableOn (fun v : ℝ≥0 ↦ Real.exp (-p.lam * ((v : ℝ) - (s₀ : ℝ))) * h v)
        (Ioc s₀ T) nnvolume := by
      refine Integrable.of_bound ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.sub measurable_const))).mul
        hh_meas).aestronglyMeasurable p.lam ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun v hv ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-p.lam * ((v : ℝ) - (s₀ : ℝ))) * |h v|
          ≤ 1 * p.lam := mul_le_mul (exp_neg_mul_sub_le_one hp.lam_pos hv.1.le)
            (hh_bdd v) (abs_nonneg _) zero_le_one
        _ = p.lam := one_mul _
    rw [← integral_const_mul, ← integral_sub hi_1 (hi_h.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    ring
  change Real.exp (-p.lam * ((T : ℝ) - (s₀ : ℝ))) * f T +
    p.lam * ∫ r in Ioc s₀ T, Real.exp (-p.lam * ((r : ℝ) - (s₀ : ℝ))) *
      ∫ ω, (if (r : WithTop ℝ≥0) < τ ω then ∫ y, G (Y r ω + y) ∂ν else 0) ∂m.P ∂nnvolume = G x₀
  rw [hint_j, hint_j_split, hfubini, h_const_int, h_sub_int, hf_eq T hsT]
  field_simp [hp.lam_pos.ne']
  ring

end GeneratorAndRenewal

end Papers.arxiv_2601_01447

end
