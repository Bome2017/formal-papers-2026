module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.StochasticApproxConvergence
public import Papers.arxiv_2601_00151.StochasticApproxNoise

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2601_00151.StochasticApproxMixing
import TauCeti.Probability.Ergodic.BernoulliShift
import TauCeti.Probability.Independence.InfinitePi

/-!
# Linear Stochastic Approximation Convergence Under Non-Markov Ergodicity (Lemma 4, Prop. 1)

Formalizes Lemma 4 (`bound_lemma`, Appendix C), Proposition 1 (`key_prop_at`, `key_prop`, and
`key_prop_of_isMixingAssmp`), and a non-degenerate non-Markov two-state concrete witness from
Section 2.1 of `arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 2.1
  (`\label{key_prop}`, `\label{bound_lemma}`) and Appendix C (`\label{bound_lemma_proof}`).

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

section StoppingAndRobbinsBounds

private lemma robbin_bound_const {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π] {A_fn : α → Matrix (Fin d) (Fin d) ℝ}
    {b_fn : α → EuclideanSpace ℝ (Fin d)} {αSeq : ℕ → ℝ}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) {Z : ℕ → Ω → α}
    (hErg : IsPoissonErgodic P ℱ π A_fn b_fn Z) (hα_nn : ∀ t : ℕ, 0 ≤ αSeq t)
    (hA : IsCoerciveMatrix (statMeanMatrix π A_fn)) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : (statMeanMatrix π A_fn).toEuclideanLin θStar = statMeanVec π b_fn) :
    let θ := linearSAIter A_fn b_fn αSeq θ₀ Z; let M := saNoiseTerm π A_fn b_fn θ Z
    ∃ σMin K : ℝ, 0 < σMin ∧ 0 ≤ K ∧
      (∀ t ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ≤ (1 + K * αSeq t ^ 2) * ‖θ t ω - θStar‖ ^ 2 -
        2 * αSeq t * σMin * ‖θ t ω - θStar‖ ^ 2 + 2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫ +
        K * αSeq t ^ 2) ∧
      (∀ t ω, ‖θ (t + 1) ω - θStar‖ ^ 2 - ‖θ t ω - θStar‖ ^ 2 ≤
        (K * αSeq t + K * αSeq t ^ 2) * (1 + ‖θ t ω - θStar‖ ^ 2)) := by
  intro θ M; obtain ⟨K₀, hK0, hAK, hbK⟩ := hErg.uniform_bdd
  obtain ⟨σMin, hσ_pos, hσ⟩ := hA.exists_pos_lower_bound
  have hA_mean := spectralNorm_statMeanMatrix_le (π := π) hErg.measurable_A hK0 hAK
  let R₁ : ℝ := 2 * K₀ * (1 + ‖θStar‖); have hR1_nn : 0 ≤ R₁ := by positivity
  let K : ℝ := max (2 * K₀ ^ 2 + 4 * R₁ ^ 2) (4 * R₁)
  have hM_le : ∀ t ω, ‖M t ω‖ ≤ R₁ * (‖θ t ω - θStar‖ + 1) :=
    norm_saNoiseTerm_le (π := π) hErg.measurable_A hErg.measurable_b hK0 hAK hbK θ Z θStar
  have hsq_id : ∀ t ω, ‖θ (t + 1) ω - θStar‖ ^ 2 = ‖θ t ω - θStar‖ ^ 2 + 2 * ⟪θ t ω - θStar,
      αSeq t • (-(statMeanMatrix π A_fn).toEuclideanLin (θ t ω - θStar) + M t ω)⟫ +
      ‖αSeq t • (-(statMeanMatrix π A_fn).toEuclideanLin (θ t ω - θStar) + M t ω)‖ ^ 2 :=
    fun t ω ↦ by rw [linearSAIter_sub_eq π A_fn b_fn αSeq θ₀ Z hθStar t ω, norm_add_sq_real]
  have hstep_sq : ∀ t ω, ‖αSeq t • (-(statMeanMatrix π A_fn).toEuclideanLin
      (θ t ω - θStar) + M t ω)‖ ^ 2 ≤ K * αSeq t ^ 2 * (1 + ‖θ t ω - θStar‖ ^ 2) := fun t ω ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nn t), mul_pow]
    set δ := θ t ω - θStar; set Aδ := (statMeanMatrix π A_fn).toEuclideanLin δ
    have hAδ := (norm_toEuclideanLin_le_spectralNorm (statMeanMatrix π A_fn) δ).trans
      (mul_le_mul_of_nonneg_right hA_mean (norm_nonneg δ))
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [norm_neg] using norm_add_le (-Aδ) (M t ω)) 2
    have hy1 := pow_le_pow_left₀ (norm_nonneg (M t ω)) (hM_le t ω) 2; rw [mul_pow] at hy1
    have hq : ‖-Aδ + M t ω‖ ^ 2 ≤ K * (1 + ‖δ‖ ^ 2) :=
      (show ‖-Aδ + M t ω‖ ^ 2 ≤ (2 * K₀ ^ 2 + 4 * R₁ ^ 2) * (1 + ‖δ‖ ^ 2) by
        nlinarith [sq_nonneg (‖Aδ‖ - ‖M t ω‖), sq_nonneg (‖δ‖ - 1), norm_nonneg Aδ]).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hq (sq_nonneg (αSeq t))).trans_eq (by ring)
  refine ⟨σMin, K, hσ_pos, le_trans (by positivity) (le_max_right _ _), fun t ω ↦ ?_, fun t ω ↦ ?_⟩
  · have hcr : 2 * ⟪θ t ω - θStar, αSeq t • (-(statMeanMatrix π A_fn).toEuclideanLin
        (θ t ω - θStar) + M t ω)⟫ ≤ -2 * αSeq t * σMin * ‖θ t ω - θStar‖ ^ 2 +
        2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫ := by
      rw [real_inner_smul_right, inner_add_right, inner_neg_right]
      linarith [mul_le_mul_of_nonneg_left (hσ (θ t ω - θStar)) (mul_nonneg zero_le_two (hα_nn t))]
    linarith [hsq_id t ω, hstep_sq t ω]
  · have hcr : 2 * ⟪θ t ω - θStar, αSeq t • (-(statMeanMatrix π A_fn).toEuclideanLin
        (θ t ω - θStar) + M t ω)⟫ ≤ 2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫ := by
      rw [real_inner_smul_right, inner_add_right, inner_neg_right]
      linarith [mul_nonneg (mul_nonneg zero_le_two (hα_nn t))
        ((hσ (θ t ω - θStar)).trans' (mul_nonneg hσ_pos.le (sq_nonneg _)))]
    set a := ‖θ t ω - θStar‖
    have hcs := (real_inner_le_norm (θ t ω - θStar) (M t ω)).trans
      (mul_le_mul_of_nonneg_left (hM_le t ω) (norm_nonneg _))
    have hprod : ⟪θ t ω - θStar, M t ω⟫ ≤ 2 * R₁ * (1 + a ^ 2) := by nlinarith [sq_nonneg (a - 1)]
    have h2 : 2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫ ≤ 4 * R₁ * αSeq t * (1 + a ^ 2) :=
      (mul_le_mul_of_nonneg_left hprod (mul_nonneg zero_le_two (hα_nn t))).trans_eq (by ring)
    have h3 : 4 * R₁ * αSeq t * (1 + a ^ 2) ≤ K * αSeq t * (1 + a ^ 2) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hα_nn t)) (by positivity)
    linarith [hsq_id t ω, hstep_sq t ω]

private lemma lt_saStoppingTime_iff {Ω : Type*} {d : ℕ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {C : ℝ} {n : ℕ} {ω : Ω} :
    ((n : ℕ∞) < saStoppingTime θ θStar C ω) ↔ ∀ t ≤ n, ‖θ t ω - θStar‖ ^ 2 ≤ C := by
  refine Iff.trans ?_ coe_add_one_le_saStoppingTime_iff
  rcases eq_or_ne (saStoppingTime θ θStar C ω) ⊤ with h | h
  · simp [h]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
    rw [← hk, ENat.natCast_lt_natCast, ENat.natCast_le_natCast]; exact Nat.lt_iff_add_one_le

private lemma saStoppingTime_ne_top_iff {Ω : Type*} {d : ℕ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {C : ℝ} {ω : Ω} (hne : saStoppingTime θ θStar C ω ≠ ⊤) :
    ∃ s₁ : ℕ, saStoppingTime θ θStar C ω = (s₁ : ℕ∞) ∧
      C < ‖θ s₁ ω - θStar‖ ^ 2 ∧ ∀ t < s₁, ‖θ t ω - θStar‖ ^ 2 ≤ C := by
  obtain ⟨s₁, hs₁⟩ := ENat.ne_top_iff_exists.mp hne
  have hs_le : ∀ t < s₁, ‖θ t ω - θStar‖ ^ 2 ≤ C := fun t ht ↦
    coe_add_one_le_saStoppingTime_iff.mp (hs₁ ▸ Nat.cast_le.mpr ht) t le_rfl
  refine ⟨s₁, hs₁.symm, ?_, hs_le⟩; by_contra hle; push Not at hle
  have hsucc : ((s₁ + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω :=
    coe_add_one_le_saStoppingTime_iff.mpr fun t ht ↦ (lt_or_eq_of_le ht).elim (hs_le t) (· ▸ hle)
  rw [← hs₁, ENat.natCast_le_natCast] at hsucc; omega

private lemma measurableSet_norm_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ mΩ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ t : ℕ, StronglyMeasurable[ℱ t] (θ t)) (θStar : EuclideanSpace ℝ (Fin d))
    (C : ℝ) (t : ℕ) : MeasurableSet {ω | ‖θ t ω - θStar‖ ^ 2 ≤ C} :=
  measurableSet_le
    (((((hθ t).mono (ℱ.le t)).sub stronglyMeasurable_const).norm).pow 2).measurable measurable_const

private lemma measurableSet_saStoppingTime_eq_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ mΩ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ t : ℕ, StronglyMeasurable[ℱ t] (θ t)) (θStar : EuclideanSpace ℝ (Fin d)) (C : ℝ) :
    MeasurableSet {ω | saStoppingTime θ θStar C ω = ⊤} := by
  rw [show {ω | saStoppingTime θ θStar C ω = ⊤} = ⋂ t : ℕ, {ω | ‖θ t ω - θStar‖ ^ 2 ≤ C} by
    ext ω; simp [saStoppingTime_eq_top_iff]]
  exact MeasurableSet.iInter (measurableSet_norm_sq_le hθ θStar C)

private lemma stronglyMeasurable_saNoiseTerm {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {d : ℕ} {ℱ : Filtration ℕ mΩ} (π : Measure α)
    {A_fn : α → Matrix (Fin d) (Fin d) ℝ} {b_fn : α → EuclideanSpace ℝ (Fin d)}
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθ : ∀ t, StronglyMeasurable[ℱ t] (θ t))
    {Z : ℕ → Ω → α} (hZ_meas : ∀ t, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) :
    StronglyMeasurable (saNoiseTerm π A_fn b_fn θ Z t) := by
  refine stronglyMeasurable_of_measurable_coord fun i ↦ ?_
  have hmZ := (hZ_meas t).mono (ℱ.le (t + 1)) le_rfl; have hmθ := (hθ t).mono (ℱ.le t)
  rw [show (fun ω ↦ (saNoiseTerm π A_fn b_fn θ Z t ω).ofLp i) = fun ω ↦
      (∑ j : Fin d, (statMeanMatrix π A_fn i j - A_fn (Z t ω) i j) * (θ t ω).ofLp j) +
        ((b_fn (Z t ω)).ofLp i - (statMeanVec π b_fn).ofLp i) by
    ext ω; simp only [saNoiseTerm_apply, PiLp.add_apply, PiLp.sub_apply]
    change ((statMeanMatrix π A_fn - A_fn (Z t ω)).mulVec (θ t ω).ofLp) i + _ = _
    simp [Matrix.mulVec, dotProduct]]
  exact (Finset.measurable_sum _ fun j _ ↦ (measurable_const.sub ((hA_meas i j).comp hmZ)).mul
    ((EuclideanSpace.proj j).continuous.comp_stronglyMeasurable hmθ).measurable).add
    (((hb_meas i).comp hmZ).sub measurable_const)

end StoppingAndRobbinsBounds

section BoundLemmaSection

private lemma tendsto_measure_pow_lt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : Measurable f) {c : ℝ} (hc : 1 < c) :
    Tendsto (fun n : ℕ ↦ P {ω | c ^ n < f ω}) atTop (𝓝 0) := by
  have hinter : (⋂ n : ℕ, {ω | c ^ n < f ω}) = ∅ := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_lt]
    exact (tendsto_pow_atTop_atTop_of_one_lt hc).eventually_ge_atTop (f ω) |>.exists
  exact (tendsto_measure_iInter_atTop
    (fun _ ↦ (measurableSet_lt measurable_const hf).nullMeasurableSet)
    (fun _ _ hmn _ hω ↦ lt_of_le_of_lt (pow_le_pow_right₀ hc.le hmn) hω)
    ⟨0, measure_ne_top P _⟩).trans_eq (by rw [hinter, measure_empty])

private lemma tendsto_prob_natCast_lt_dyadicStoppingTime
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π] {A_fn : α → Matrix (Fin d) (Fin d) ℝ}
    {b_fn : α → EuclideanSpace ℝ (Fin d)} {αSeq : ℕ → ℝ} {θ₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {Z : ℕ → Ω → α} (hErg : IsPoissonErgodic P ℱ π A_fn b_fn Z)
    (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀)
    (hα : IsDecreasingRobbinsMonro αSeq) (hA : IsCoerciveMatrix (statMeanMatrix π A_fn))
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : (statMeanMatrix π A_fn).toEuclideanLin θStar = statMeanVec π b_fn) :
    let θ := linearSAIter A_fn b_fn αSeq θ₀ Z
    ∃ r : ℕ, (∀ t ≥ r, ∀ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 + 1 ≤
        (3 / 2 : ℝ) * (‖θ t ω - θStar‖ ^ 2 + 1)) ∧
      Tendsto (fun n : ℕ ↦ P {ω | dyadicStoppingTime θ θStar n ω ≤ (n : ℕ∞)}) atTop (𝓝 0) := by
  intro θ; obtain ⟨hα_rm, _⟩ := isDecreasingRobbinsMonro_iff.mp hα
  have hθ_sm := stronglyMeasurable_linearSAIter (αSeq := αSeq)
    hErg.measurable_A hErg.measurable_b hZ_meas hθ₀_meas
  obtain ⟨_, K, _, _, _, hgrow⟩ := robbin_bound_const θ₀ hErg hα_rm.nonneg hA hθStar
  have htend0 : Tendsto (fun t : ℕ ↦ K * αSeq t + K * αSeq t ^ 2) atTop (𝓝 0) := by
    have h0 := hα_rm.tendsto_zero; simpa using (h0.const_mul K).add ((h0.pow 2).const_mul K)
  obtain ⟨r, hr⟩ :=
    (htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  have hstep32 : ∀ t ≥ r, ∀ ω,
      ‖θ (t + 1) ω - θStar‖ ^ 2 + 1 ≤ (3 / 2 : ℝ) * (‖θ t ω - θStar‖ ^ 2 + 1) := fun t ht ω ↦ by
    linarith [(hgrow t ω).trans (mul_le_mul_of_nonneg_right (hr t ht).le (by positivity))]
  have hpow32 : ∀ t ≥ r, ∀ ω,
      ‖θ t ω - θStar‖ ^ 2 + 1 ≤ (3 / 2 : ℝ) ^ (t - r) * (‖θ r ω - θStar‖ ^ 2 + 1) := by
    intro t ht ω; induction t, ht using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      refine (hstep32 k hk ω).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq ?_)
      rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ']; ring
  refine ⟨r, hstep32, ?_⟩; let g : ℕ → Ω → ℝ := fun t ω ↦ ‖θ t ω - θStar‖ ^ 2
  have hg_meas : ∀ t, Measurable (g t) := fun t ↦
    (((((hθ_sm t).mono (ℱ.le t)).sub stronglyMeasurable_const).norm).pow 2).measurable
  have hfin : Tendsto (fun n ↦ ∑ t ∈ Finset.range r, P {ω | (2 : ℝ) ^ n < g t ω}) atTop (𝓝 0) := by
    have hterm := fun t ↦ tendsto_measure_pow_lt_zero (P := P) (g t) (hg_meas t) one_lt_two
    induction Finset.range r using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha]; simpa using (hterm a).add ih
  have hsum_lim : Tendsto (fun n ↦ (∑ t ∈ Finset.range r, P {ω | (2 : ℝ) ^ n < g t ω}) +
      P {ω | (4 / 3 : ℝ) ^ n < g r ω + 1}) atTop (𝓝 0) := by
    simpa only [add_zero] using hfin.add (tendsto_measure_pow_lt_zero (P := P)
      (fun ω ↦ g r ω + 1) ((hg_meas r).add_const 1) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop r] with n _
  refine (measure_mono fun ω hω ↦ ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _) le_rfl))
  rw [Set.mem_ofPred_eq, dyadicStoppingTime_apply] at hω
  have hnot := not_lt.mpr hω; rw [lt_saStoppingTime_iff] at hnot; push Not at hnot
  obtain ⟨t, _, hgt⟩ := hnot; rcases lt_or_ge t r with htr | hrt
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr htr, hgt⟩)
  · right; have h1 := hpow32 t hrt ω
    have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (show t - r ≤ n by omega)
    have h3 : (2 : ℝ) ^ n < (3 / 2 : ℝ) ^ n * (g r ω + 1) := by
      linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ g r ω + 1 by dsimp [g]; positivity)]
    change (4 / 3 : ℝ) ^ n < g r ω + 1
    rw [show (4 / 3 : ℝ) ^ n = (2 : ℝ) ^ n / (3 / 2 : ℝ) ^ n by rw [← div_pow]; norm_num,
      div_lt_iff₀ (by positivity), mul_comm]; exact h3

private lemma bound_lemma_pt_est {Ω : Type*} {d : ℕ}
    {θ M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θStar : EuclideanSpace ℝ (Fin d)}
    {αSeq : ℕ → ℝ} {σMin K_rob : ℝ} (hσ_pos : 0 < σMin) (hK_nn : 0 ≤ K_rob)
    (hα_nn : ∀ t, 0 ≤ αSeq t) (htail_sum : ∀ n, Summable fun j : ℕ ↦ αSeq (n + j) ^ 2)
    (hrobbin : ∀ t ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ≤ (1 + K_rob * αSeq t ^ 2) * ‖θ t ω - θStar‖ ^ 2 -
      2 * αSeq t * σMin * ‖θ t ω - θStar‖ ^ 2 + 2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫ +
      K_rob * αSeq t ^ 2) {r n : ℕ} (hnr : r ≤ n) (hn2 : 2 ≤ n)
    (hstep32 : ∀ t ≥ r, ∀ ω,
      ‖θ (t + 1) ω - θStar‖ ^ 2 + 1 ≤ (3 / 2 : ℝ) * (‖θ t ω - θStar‖ ^ 2 + 1))
    {ω : Ω} (hBn : (n : ℕ∞) < dyadicStoppingTime θ θStar n ω)
    (hne_top : dyadicStoppingTime θ θStar (n + 1) ω ≠ ⊤) :
    ENNReal.ofReal (1 / 16) ≤ ENNReal.ofReal (32 * K_rob ^ 2 * (∑' j : ℕ, αSeq (n + j) ^ 2) ^ 2) +
      ENNReal.ofReal (8 / ((2 : ℝ) ^ n) ^ 2) * ⨆ k : ℕ, ENNReal.ofReal ((∑ t ∈ Finset.Icc n k,
        Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar ((2 : ℝ) ^ (n + 1)) ω'}
          (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω) ^ 2) := by
  let C1 : ℝ := (2 : ℝ) ^ (n + 1); let tailSq : ℝ := ∑' j : ℕ, αSeq (n + j) ^ 2
  let supNoise : ℝ≥0∞ := ⨆ k : ℕ, ENNReal.ofReal ((∑ t ∈ Finset.Icc n k, Set.indicator
    {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C1 ω'}
    (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω) ^ 2)
  rw [dyadicStoppingTime_apply, lt_saStoppingTime_iff] at hBn
  rw [dyadicStoppingTime_apply] at hne_top
  obtain ⟨s₁, hs₁, hs₁_gt, hs₁_le⟩ := saStoppingTime_ne_top_iff hne_top
  have hns1 : n < s₁ := by
    by_contra hle; push Not at hle; have := hBn s₁ hle
    have : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    linarith
  let Tset : Finset ℕ := (Finset.range s₁).filter fun t ↦ ‖θ t ω - θStar‖ ^ 2 ≤ (2 : ℝ) ^ n
  have hn_mem : n ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hns1, hBn n le_rfl⟩
  let m : ℕ := Tset.max' ⟨n, hn_mem⟩; have hm_mem := Tset.max'_mem ⟨n, hn_mem⟩
  have hm_ge : n ≤ m := Finset.le_max' Tset n hn_mem
  have hm_lt : m < s₁ := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_le2n : ‖θ m ω - θStar‖ ^ 2 ≤ (2 : ℝ) ^ n := (Finset.mem_filter.mp hm_mem).2
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
  have hgap_lb : (2 : ℝ) ^ n / 4 ≤ ‖θ s₁ ω - θStar‖ ^ 2 - ‖θ (m + 1) ω - θStar‖ ^ 2 := by
    have hτ := hstep32 m (le_trans hnr hm_ge) ω
    have h2n_ge : (4 : ℝ) ≤ (2 : ℝ) ^ n :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2) ▸ pow_le_pow_right₀ (by norm_num) hn2
    linarith
  let noiseSum : ℕ → ℝ := fun k ↦ ∑ t ∈ Finset.Icc n k, 2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫
  have hdiff_ub : ‖θ s₁ ω - θStar‖ ^ 2 - ‖θ (m + 1) ω - θStar‖ ^ 2 ≤
      4 * K_rob * (2 : ℝ) ^ n * tailSq + (noiseSum (s₁ - 1) - noiseSum m) := by
    have htel : ‖θ s₁ ω - θStar‖ ^ 2 - ‖θ (m + 1) ω - θStar‖ ^ 2 =
        ∑ t ∈ Finset.Ico (m + 1) s₁, (‖θ (t + 1) ω - θStar‖ ^ 2 - ‖θ t ω - θStar‖ ^ 2) := by
      rw [Finset.sum_Ico_eq_sub _ hm_lt, Finset.sum_range_sub (fun k ↦ ‖θ k ω - θStar‖ ^ 2) s₁,
        Finset.sum_range_sub (fun k ↦ ‖θ k ω - θStar‖ ^ 2) (m + 1)]; ring
    have hsplit : ∑ t ∈ Finset.Ico (m + 1) s₁, 2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫ =
        noiseSum (s₁ - 1) - noiseSum m := by
      have hs := Finset.sum_Ico_consecutive (f := fun t ↦ 2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫)
        (by change n ≤ m + 1; omega) hm_lt
      simp only [noiseSum, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
        Nat.succ_eq_add_one, show (s₁ - 1) + 1 = s₁ by omega] at hs ⊢; linarith
    rw [htel, ← hsplit]
    refine (Finset.sum_le_sum (g := fun t ↦ 4 * K_rob * (2 : ℝ) ^ n * αSeq t ^ 2 +
        2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫) fun t ht ↦ ?_).trans ?_
    · have := hs₁_le t (Finset.mem_Ico.mp ht).2
      have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h1δ : 1 + ‖θ t ω - θStar‖ ^ 2 ≤ 4 * (2 : ℝ) ^ n := by linarith
      have hdiss := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hα_nn t)) hσ_pos.le)
        (sq_nonneg ‖θ t ω - θStar‖)
      have hK_mul : K_rob * αSeq t ^ 2 * (1 + ‖θ t ω - θStar‖ ^ 2) ≤
          4 * K_rob * (2 : ℝ) ^ n * αSeq t ^ 2 :=
        (mul_le_mul_of_nonneg_left h1δ (mul_nonneg hK_nn (sq_nonneg (αSeq t)))).trans_eq (by ring)
      linarith [hrobbin t ω]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico (by change n ≤ m + 1; omega) le_rfl)
        fun _ _ _ ↦ sq_nonneg _).trans ?_
      rw [Finset.sum_Ico_eq_sum_range]; simpa only [tailSq, add_comm n] using
        (htail_sum n).sum_le_tsum (Finset.range (s₁ - n)) fun _ _ ↦ sq_nonneg _
  have hind_le : ∀ k < s₁, ENNReal.ofReal ((noiseSum k) ^ 2) ≤ supNoise := fun k _ ↦
    le_iSup_of_le k (ENNReal.ofReal_le_ofReal (le_of_eq (congrArg (· ^ 2)
      (Finset.sum_congr rfl fun t ht ↦ (Set.indicator_of_mem (show ((t + 1 : ℕ) : ℕ∞) ≤
        saStoppingTime θ θStar C1 ω by
          dsimp [C1]; rw [hs₁]; exact Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp ht).2; omega))
        (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫)).symm))))
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
  have hsq_gap : ((2 : ℝ) ^ n) ^ 2 / 16 ≤ 32 * K_rob ^ 2 * ((2 : ℝ) ^ n) ^ 2 * tailSq ^ 2 +
      4 * ((noiseSum (s₁ - 1)) ^ 2 + (noiseSum m) ^ 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) (hgap_lb.trans hdiff_ub) 2
    nlinarith [sq_nonneg (4 * K_rob * (2 : ℝ) ^ n * tailSq - (noiseSum (s₁ - 1) - noiseSum m)),
      sq_nonneg (noiseSum (s₁ - 1) + noiseSum m)]
  have hdiv_le : (1 / 16 : ℝ) ≤ 32 * K_rob ^ 2 * tailSq ^ 2 +
      4 / ((2 : ℝ) ^ n) ^ 2 * ((noiseSum (s₁ - 1)) ^ 2 + (noiseSum m) ^ 2) := by
    have hd := div_le_div_of_nonneg_right hsq_gap hpow_pos.le
    rw [show (((2 : ℝ) ^ n) ^ 2 / 16) / ((2 : ℝ) ^ n) ^ 2 = 1 / 16 by
      field_simp [hpow_pos.ne']] at hd; exact hd.trans_eq (by field_simp [hpow_pos.ne'])
  refine (ENNReal.ofReal_le_ofReal hdiv_le).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]; refine add_le_add le_rfl ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  calc ENNReal.ofReal (4 / ((2 : ℝ) ^ n) ^ 2) *
        (ENNReal.ofReal ((noiseSum (s₁ - 1)) ^ 2) + ENNReal.ofReal ((noiseSum m) ^ 2))
      ≤ ENNReal.ofReal (4 / ((2 : ℝ) ^ n) ^ 2) * (supNoise + supNoise) :=
        mul_le_mul_of_nonneg_left (add_le_add (hind_le _ (by omega)) (hind_le m hm_lt)) bot_le
    _ = ENNReal.ofReal (8 / ((2 : ℝ) ^ n) ^ 2) * supNoise := by
        rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity),
          show 4 / ((2 : ℝ) ^ n) ^ 2 * 2 = 8 / ((2 : ℝ) ^ n) ^ 2 by ring]

/-- **Lemma 4 (`\label{bound_lemma}`, Appendix C)**: Under `IsPoissonErgodic`, adaptedness,
nonincreasing Robbins–Monro step sizes, and coercivity of $A$, the probability that the
dyadic stopping time $\sigma_n = \inf\{t : \|\theta_t - \theta^*\|^2 > 2^n\}$ is infinite
tends to $1$ as $n \to \infty$ (both in `ℝ≥0∞` and via `P.real`). -/
theorem bound_lemma
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π] {A_fn : α → Matrix (Fin d) (Fin d) ℝ}
    {b_fn : α → EuclideanSpace ℝ (Fin d)} {αSeq : ℕ → ℝ}
    {θ₀ : Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → α}
    (hErg : IsPoissonErgodic P ℱ π A_fn b_fn Z) (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀) (hα : IsDecreasingRobbinsMonro αSeq)
    (hA : IsCoerciveMatrix (statMeanMatrix π A_fn)) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : (statMeanMatrix π A_fn).toEuclideanLin θStar = statMeanVec π b_fn) :
    let θ := linearSAIter A_fn b_fn αSeq θ₀ Z
    Tendsto (fun n : ℕ ↦ P {ω | dyadicStoppingTime θ θStar n ω = ⊤}) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ P.real {ω | dyadicStoppingTime θ θStar n ω = ⊤}) atTop (𝓝 1) := by
  intro θ; obtain ⟨hα_rm, hα_anti⟩ := isDecreasingRobbinsMonro_iff.mp hα
  let M := saNoiseTerm π A_fn b_fn θ Z
  have hθ_sm := stronglyMeasurable_linearSAIter (αSeq := αSeq)
    hErg.measurable_A hErg.measurable_b hZ_meas hθ₀_meas
  obtain ⟨σMin, K_rob, hσ_pos, hK_nn, hrobbin, _⟩ :=
    robbin_bound_const θ₀ hErg hα_rm.nonneg hA hθStar
  obtain ⟨r, hstep32, hle_zero⟩ :=
    tendsto_prob_natCast_lt_dyadicStoppingTime hErg hZ_meas hθ₀_meas hα hA hθStar
  obtain ⟨K_L2, _, hL2⟩ := l2_bound_stopped_sum_lemma hErg hZ_meas hθ₀_meas hα_rm.nonneg
    hα_anti hα_rm.summable_sq θStar
  let B : ℕ → Set Ω := fun n ↦ {ω | (n : ℕ∞) < dyadicStoppingTime θ θStar n ω}
  let E : ℕ → Set Ω := fun n ↦ B n ∩ {ω | dyadicStoppingTime θ θStar (n + 1) ω ≠ ⊤}
  let tailSq : ℕ → ℝ := fun n ↦ ∑' j : ℕ, αSeq (n + j) ^ 2
  have htail_sum : ∀ n, Summable (fun j : ℕ ↦ αSeq (n + j) ^ 2) := fun n ↦
    hα_rm.summable_sq.comp_injective (add_right_injective n)
  have hE_le : ∀ n ≥ max r 2, ENNReal.ofReal (1 / 16) * P (E n) ≤
      ENNReal.ofReal (32 * K_rob ^ 2 * tailSq n ^ 2 + 40 * K_L2 * tailSq n) := by
    intro n hn; let C1 : ℝ := (2 : ℝ) ^ (n + 1)
    let supNoise : Ω → ℝ≥0∞ := fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((∑ t ∈ Finset.Icc n k,
      Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C1 ω'}
        (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω) ^ 2)
    have hB_meas : MeasurableSet (B n) := by
      rw [show B n = ⋂ t ∈ Finset.range (n + 1), {ω | ‖θ t ω - θStar‖ ^ 2 ≤ (2 : ℝ) ^ n} by
        ext ω; simp [B, dyadicStoppingTime_apply, lt_saStoppingTime_iff]]
      exact Finset.measurableSet_biInter _ fun t _ ↦ measurableSet_norm_sq_le hθ_sm θStar _ t
    have hE_meas : MeasurableSet (E n) := hB_meas.inter (by
      simp_rw [dyadicStoppingTime_def]
      exact (measurableSet_saStoppingTime_eq_top hθ_sm θStar _).compl)
    have hsup_meas : Measurable supNoise := Measurable.iSup fun k ↦ (Measurable.pow_const
      (Finset.measurable_sum _ fun t _ ↦ (measurable_const.mul ((((hθ_sm t).mono
        (ℱ.le t)).sub stronglyMeasurable_const).inner (stronglyMeasurable_saNoiseTerm π
          hErg.measurable_A hErg.measurable_b hθ_sm hZ_meas t)).measurable).indicator
        (ℱ.le t _ (measurableSet_coe_add_one_le_saStoppingTime hθ_sm θStar C1 t))) 2).ennreal_ofReal
    have hlint_lhs : ENNReal.ofReal (1 / 16) * P (E n) = ∫⁻ _ in E n, ENNReal.ofReal (1 / 16) ∂P :=
      by rw [setLIntegral_const, mul_comm]
    have hlint_rhs : ∫⁻ ω in E n, (ENNReal.ofReal (32 * K_rob ^ 2 * tailSq n ^ 2) +
          ENNReal.ofReal (8 / ((2 : ℝ) ^ n) ^ 2) * supNoise ω) ∂P ≤
        ENNReal.ofReal (32 * K_rob ^ 2 * tailSq n ^ 2 + 40 * K_L2 * tailSq n) := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hsup_meas]
      have hcoeff : ENNReal.ofReal (8 / ((2 : ℝ) ^ n) ^ 2) *
          ENNReal.ofReal (K_L2 * (1 + C1 ^ 2) * tailSq n) ≤
          ENNReal.ofReal (40 * K_L2 * tailSq n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
        have hC1 : 1 + C1 ^ 2 ≤ 5 * ((2 : ℝ) ^ n) ^ 2 := by
          have : C1 ^ 2 = 4 * ((2 : ℝ) ^ n) ^ 2 := by dsimp [C1]; ring
          linarith
        have hpos_sq : 0 < ((2 : ℝ) ^ n) ^ 2 := by positivity
        calc 8 / ((2 : ℝ) ^ n) ^ 2 * (K_L2 * (1 + C1 ^ 2) * tailSq n)
            ≤ 8 / ((2 : ℝ) ^ n) ^ 2 * (K_L2 * (5 * ((2 : ℝ) ^ n) ^ 2) * tailSq n) := by gcongr
          _ = 40 * K_L2 * tailSq n := by field_simp [hpos_sq.ne']; ring
      have h1 := mul_le_mul_of_nonneg_left (hL2 C1 (by positivity) n)
        (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (8 / ((2 : ℝ) ^ n) ^ 2))
      refine (add_le_add_right h1 _).trans ((add_le_add_right hcoeff _).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact hlint_lhs.symm ▸ (setLIntegral_mono_ae' hE_meas (ae_of_all _ fun ω ⟨hBn, hne⟩ ↦
      bound_lemma_pt_est hσ_pos hK_nn hα_rm.nonneg htail_sum hrobbin (le_trans (le_max_left r 2) hn)
        (le_trans (le_max_right r 2) hn) hstep32 hBn hne)).trans hlint_rhs
  have htail_zero : Tendsto tailSq atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun t ↦ αSeq t ^ 2)).congr fun n ↦ tsum_congr fun j ↦ by rw [add_comm n j]
  have hE_zero : Tendsto (fun n ↦ P (E n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ 32 * K_rob ^ 2 * tailSq n ^ 2 + 40 * K_L2 * tailSq n)
        atTop (𝓝 0) := by
      simpa using ((htail_zero.pow 2).const_mul (32 * K_rob ^ 2)).add
        (htail_zero.const_mul (40 * K_L2))
    have hmul_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
      (by simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0)
      (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨max r 2, hE_le⟩)
    have hc_ne : ENNReal.ofReal (1 / 16) ≠ 0 := by positivity
    have hdiv := ENNReal.Tendsto.const_mul hmul_zero (a := (ENNReal.ofReal (1 / 16))⁻¹)
      (Or.inr (ENNReal.inv_ne_top.mpr hc_ne))
    rw [mul_zero] at hdiv; exact hdiv.congr fun n ↦ by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne ENNReal.ofReal_ne_top, one_mul]
  have hnt : Tendsto (fun n : ℕ ↦ P {ω | dyadicStoppingTime θ θStar (n + 1) ω ≠ ⊤})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hE_zero.add hle_zero) (fun _ ↦ bot_le)
      fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases hBn : ω ∈ B n
    · exact Or.inl ⟨hBn, hω⟩
    · change ¬ (n : ℕ∞) < dyadicStoppingTime θ θStar n ω at hBn
      exact Or.inr (by rw [Set.mem_ofPred_eq, ← dyadicStoppingTime_apply]; exact not_lt.mp hBn)
  have hsucc_enn : Tendsto (fun n : ℕ ↦ P {ω | dyadicStoppingTime θ θStar (n + 1) ω = ⊤})
      atTop (𝓝 1) := by
    have hsub : ∀ n, P {ω | dyadicStoppingTime θ θStar (n + 1) ω = ⊤} =
        1 - P {ω | dyadicStoppingTime θ θStar (n + 1) ω ≠ ⊤} := fun n ↦ by
      have hm : MeasurableSet {ω | dyadicStoppingTime θ θStar (n + 1) ω ≠ ⊤} := by
        simp_rw [dyadicStoppingTime_def]
        exact (measurableSet_saStoppingTime_eq_top hθ_sm θStar _).compl
      rw [show {ω | dyadicStoppingTime θ θStar (n + 1) ω = ⊤} =
          {ω | dyadicStoppingTime θ θStar (n + 1) ω ≠ ⊤}ᶜ by ext ω; simp,
        measure_compl hm (measure_ne_top P _), measure_univ]
    simp_rw [hsub]; simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds hnt (Or.inl ENNReal.one_ne_top)
  have henn := (tendsto_add_atTop_iff_nat (f := fun k ↦
    P {ω | dyadicStoppingTime θ θStar k ω = ⊤}) 1).mp hsucc_enn
  exact ⟨henn, (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp henn |>.congr fun _ ↦ rfl⟩

end BoundLemmaSection

section KeyPropSection

private lemma abel_sum_identity (c w : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, c i * w i = c N * (∑ i ∈ Finset.range N, w i) +
      ∑ i ∈ Finset.range N, (c i - c (i + 1)) * (∑ j ∈ Finset.range (i + 1), w j) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ w, Finset.sum_range_succ
      (fun i ↦ (c i - c (i + 1)) * ∑ j ∈ Finset.range (i + 1), w j), Finset.sum_range_succ w]; ring

private lemma tendsto_sum_mul_of_antitone {c w : ℕ → ℝ} (hc_anti : Antitone c)
    (hc_nn : ∀ i, 0 ≤ c i)
    (hw : ∃ L : ℝ, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, w i) atTop (𝓝 L)) :
    ∃ L' : ℝ, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, c i * w i) atTop (𝓝 L') := by
  obtain ⟨L, hL⟩ := hw; obtain ⟨M, hM⟩ := hL.abs.bddAbove_range
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, rfl⟩)
  have hc_lim := tendsto_atTop_ciInf hc_anti ⟨0, by rintro _ ⟨i, rfl⟩; exact hc_nn i⟩
  let g : ℕ → ℝ := fun i ↦ (c i - c (i + 1)) * (∑ j ∈ Finset.range (i + 1), w j)
  have hg_sum : Summable g := Summable.of_abs <| summable_of_sum_range_le
    (fun _ ↦ abs_nonneg _) (c := M * c 0) fun N ↦ by
      have hle : ∀ i, |g i| ≤ M * (c i - c (i + 1)) := fun i ↦ by
        have hci : 0 ≤ c i - c (i + 1) := sub_nonneg.mpr (hc_anti (Nat.le_succ i))
        rw [abs_mul, abs_of_nonneg hci, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM ⟨i + 1, rfl⟩) hci
      refine (Finset.sum_le_sum fun i _ ↦ hle i).trans ?_
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      exact mul_le_mul_of_nonneg_left (by linarith [hc_nn N]) hM_nn
  exact ⟨(⨅ i, c i) * L + ∑' i, g i, ((hc_lim.mul hL).add hg_sum.hasSum.tendsto_sum_nat).congr
    fun N ↦ (abel_sum_identity c w N).symm⟩

private lemma tendsto_prod_one_add_sq {a : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t) (ha_sum : Summable a) :
    ∃ B ≥ 1, Tendsto (fun t : ℕ ↦ ∏ i ∈ Finset.range t, (1 + a i)) atTop (𝓝 B) := by
  let Q : ℕ → ℝ := fun t ↦ ∏ i ∈ Finset.range t, (1 + a i)
  have hQ_pos : ∀ t, 0 < Q t := fun t ↦
    Finset.prod_pos fun i _ ↦ add_pos_of_pos_of_nonneg zero_lt_one (ha i)
  have hQ_mono : Monotone Q := monotone_nat_of_le_succ fun t ↦ by
    dsimp [Q]; rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hQ_pos t).le (by linarith [ha t])
  have hQ_bdd : BddAbove (Set.range Q) := ⟨Real.exp (∑' i, a i), by
    rintro _ ⟨t, rfl⟩
    calc Q t ≤ ∏ i ∈ Finset.range t, Real.exp (a i) := Finset.prod_le_prod₀
          (fun i _ ↦ add_nonneg zero_le_one (ha i)) fun i _ ↦
            by linarith [Real.add_one_le_exp (a i)]
      _ = Real.exp (∑ i ∈ Finset.range t, a i) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' i, a i) := Real.exp_le_exp.mpr (ha_sum.sum_le_tsum _ fun i _ ↦ ha i)⟩
  exact ⟨⨆ t, Q t, (Finset.prod_range_zero _ : Q 0 = 1) ▸ le_ciSup hQ_bdd 0,
    tendsto_atTop_ciSup hQ_mono hQ_bdd⟩

/-- **Proposition 1 (`\label{key_prop}`) — explicit limit form**: Under `IsPoissonErgodic`,
adaptedness, nonincreasing Robbins–Monro learning rates, and coercivity of $A$, for any
$\theta^*$ solving $A \theta^* = b$, the iterates `linearSAIter A_fn b_fn αSeq θ₀ Z` converge
almost surely to $\theta^*$. -/
theorem key_prop_at
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π] {A_fn : α → Matrix (Fin d) (Fin d) ℝ}
    {b_fn : α → EuclideanSpace ℝ (Fin d)} {αSeq : ℕ → ℝ}
    {θ₀ : Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → α}
    (hErg : IsPoissonErgodic P ℱ π A_fn b_fn Z) (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀) (hα : IsDecreasingRobbinsMonro αSeq)
    (hA : IsCoerciveMatrix (statMeanMatrix π A_fn)) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : (statMeanMatrix π A_fn).toEuclideanLin θStar = statMeanVec π b_fn) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ linearSAIter A_fn b_fn αSeq θ₀ Z t ω) atTop (𝓝 θStar) := by
  obtain ⟨hα_rm, hα_anti⟩ := isDecreasingRobbinsMonro_iff.mp hα
  let θ := linearSAIter A_fn b_fn αSeq θ₀ Z; let M := saNoiseTerm π A_fn b_fn θ Z
  have hθ_sm := stronglyMeasurable_linearSAIter (αSeq := αSeq)
    hErg.measurable_A hErg.measurable_b hZ_meas hθ₀_meas
  obtain ⟨σMin, K, hσ_pos, hK_nn, hrobbin, _⟩ := robbin_bound_const θ₀ hErg hα_rm.nonneg hA hθStar
  obtain ⟨_, _, hP_tend⟩ := tendsto_prod_one_add_sq
    (fun t ↦ mul_nonneg hK_nn (sq_nonneg (αSeq t))) (hα_rm.summable_sq.mul_left K)
  let prodFac : ℕ → ℝ := fun t ↦ ∏ i ∈ Finset.range t, (1 + K * αSeq i ^ 2)
  have hprod_ge1 : ∀ t, 1 ≤ prodFac t := fun t ↦ by
    induction t with
    | zero => simp [prodFac]
    | succ m ih =>
      dsimp [prodFac] at ih ⊢; rw [Finset.prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le ih
        (le_add_of_nonneg_right (mul_nonneg hK_nn (sq_nonneg _)))
  have hprod_pos : ∀ t, 0 < prodFac t := fun t ↦ lt_of_lt_of_le one_pos (hprod_ge1 t)
  have hprod_anti : Antitone (fun i : ℕ ↦ (prodFac (i + 1))⁻¹) := fun a b hab ↦
    inv_anti₀ (hprod_pos (a + 1)) ((monotone_nat_of_le_succ fun t ↦ by
      dsimp [prodFac]; rw [Finset.prod_range_succ]
      exact le_mul_of_one_le_right (hprod_pos t).le
        (le_add_of_nonneg_right (mul_nonneg hK_nn (sq_nonneg _)))) (Nat.add_le_add_right hab 1))
  have h_on_n : ∀ n : ℕ, ∀ᵐ ω ∂P,
      dyadicStoppingTime θ θStar n ω = ⊤ → Tendsto (fun t ↦ θ t ω) atTop (𝓝 θStar) := by
    intro n; let C : ℝ := (2 : ℝ) ^ n
    let δHat : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ stopInd θ θStar C t ω • (θ t ω - θStar)
    let w : ℕ → Ω → ℝ := fun t ω ↦
      Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ dyadicStoppingTime θ θStar n ω'}
        (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω
    have hstop_anti : ∀ t ω, stopInd θ θStar C (t + 1) ω ≤ stopInd θ θStar C t ω := fun t ω ↦ by
      rw [stopInd_apply, stopInd_apply]
      by_cases h1 : ((t + 1 + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
      · rw [Set.indicator_of_mem h1,
          Set.indicator_of_mem ((Nat.cast_le.mpr (Nat.le_succ (t + 1))).trans h1)]
      · rw [Set.indicator_of_notMem h1]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hδHat_sq : ∀ t ω, ‖δHat t ω‖ ^ 2 = stopInd θ θStar C t ω * ‖θ t ω - θStar‖ ^ 2 :=
      fun t ω ↦ by dsimp [δHat]; rw [stopInd_apply, Set.indicator_apply]; split_ifs <;> simp
    have hw_eq : ∀ t ω, stopInd θ θStar C t ω * (2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫) = w t ω :=
      fun t ω ↦ by simp [w, stopInd_apply, dyadicStoppingTime_apply, C, Set.indicator_apply]
    have hstopped : ∀ t ω, ‖δHat (t + 1) ω‖ ^ 2 ≤ (1 + K * αSeq t ^ 2) * ‖δHat t ω‖ ^ 2 -
        2 * αSeq t * σMin * ‖δHat t ω‖ ^ 2 + w t ω + K * αSeq t ^ 2 := fun t ω ↦ by
      have h01 : 0 ≤ stopInd θ θStar C t ω ∧ stopInd θ θStar C t ω ≤ 1 := by
        rw [stopInd_apply, Set.indicator_apply]; split_ifs <;> norm_num
      have h1 : ‖δHat (t + 1) ω‖ ^ 2 ≤ stopInd θ θStar C t ω * ‖θ (t + 1) ω - θStar‖ ^ 2 :=
        (hδHat_sq (t + 1) ω).symm ▸ mul_le_mul_of_nonneg_right (hstop_anti t ω) (sq_nonneg _)
      have h2 : stopInd θ θStar C t ω * ‖θ (t + 1) ω - θStar‖ ^ 2 ≤
          (1 + K * αSeq t ^ 2) * ‖δHat t ω‖ ^ 2 - 2 * αSeq t * σMin * ‖δHat t ω‖ ^ 2 +
            w t ω + stopInd θ θStar C t ω * (K * αSeq t ^ 2) := by
        refine (mul_le_mul_of_nonneg_left (hrobbin t ω) h01.1).trans_eq ?_
        rw [hδHat_sq t ω, ← hw_eq t ω]; ring
      linarith [mul_le_of_le_one_left (mul_nonneg hK_nn (sq_nonneg (αSeq t))) h01.2]
    filter_upwards [(as_conv_lemma hErg hZ_meas hθ₀_meas hα_rm.nonneg hα_anti hα_rm.summable_sq
      θStar n).1] with ω ⟨Lw, hLw⟩
    have hLw0 : Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range k, w t ω) atTop (𝓝 Lw) := by
      have h0 : ∀ᶠ k in atTop,
          ∑ t ∈ Finset.range k, w t ω = ∑ t ∈ Finset.range ((k - 1) + 1), w t ω :=
        eventually_ge_atTop 1 |>.mono fun _ hk ↦ by rw [Nat.sub_add_cancel hk]
      exact (hLw.comp (tendsto_sub_atTop_nat 1)).congr' (h0.mono fun _ h ↦ h.symm)
    let c : ℕ → ℝ := fun t ↦ (prodFac (t + 1))⁻¹
    obtain ⟨Lc, hLc⟩ := tendsto_sum_mul_of_antitone hprod_anti
      (fun i ↦ inv_nonneg.mpr (hprod_pos _).le) ⟨Lw, hLw0⟩
    let a : ℕ → ℝ := fun t ↦ c t * w t ω + c t * (K * αSeq t ^ 2)
    have ha_sum_k : Summable (fun t ↦ c t * (K * αSeq t ^ 2)) := Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (inv_nonneg.mpr (hprod_pos _).le) (mul_nonneg hK_nn (sq_nonneg _)))
      (fun t ↦ mul_le_of_le_one_left (mul_nonneg hK_nn (sq_nonneg _))
        (inv_le_one_of_one_le₀ (hprod_ge1 (t + 1)))) (hα_rm.summable_sq.mul_left K)
    have hB_tend : Tendsto (fun N ↦ ∑ t ∈ Finset.range N, a t) atTop
        (𝓝 (Lc + ∑' t, c t * (K * αSeq t ^ 2))) := by
      simpa only [a, Finset.sum_add_distrib] using hLc.add ha_sum_k.hasSum.tendsto_sum_nat
    let X : ℕ → ℝ := fun t ↦ ‖δHat t ω‖ ^ 2 / prodFac t
    let U : ℕ → ℝ := fun t ↦ X t - ∑ i ∈ Finset.range t, a i
    have hU_anti : Antitone U := antitone_nat_of_succ_le fun t ↦ by
      have hnn := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hα_rm.nonneg t)) hσ_pos.le)
        (sq_nonneg ‖δHat t ω‖)
      have hdrop : ‖δHat (t + 1) ω‖ ^ 2 ≤ (1 + K * αSeq t ^ 2) * ‖δHat t ω‖ ^ 2 + w t ω +
          K * αSeq t ^ 2 := by linarith [hstopped t ω]
      have hpos1 : 0 < 1 + K * αSeq t ^ 2 := by positivity
      have hX_step : X (t + 1) ≤ X t + a t :=
        (div_le_div_of_nonneg_right hdrop (hprod_pos (t + 1)).le).trans_eq (by
          dsimp [X, a, c, prodFac]; rw [Finset.prod_range_succ]
          field_simp [(hprod_pos t).ne', hpos1.ne']; ring)
      dsimp [U]; rw [Finset.sum_range_succ]; linarith
    obtain ⟨MB, hMB⟩ := hB_tend.bddAbove_range
    have hU_bdd : BddBelow (Set.range U) := ⟨-MB, by
      rintro _ ⟨t, rfl⟩; dsimp [U]
      linarith [div_nonneg (sq_nonneg ‖δHat t ω‖) (hprod_pos t).le, hMB ⟨t, rfl⟩]⟩
    have hX_tend : Tendsto X atTop (𝓝 ((⨅ t, U t) + (Lc + ∑' t, c t * (K * αSeq t ^ 2)))) := by
      simpa only [U, sub_add_cancel] using (tendsto_atTop_ciInf hU_anti hU_bdd).add hB_tend
    obtain ⟨Lδ, hLδ_nn, hLδ⟩ : ∃ Lδ ≥ 0, Tendsto (fun t ↦ ‖δHat t ω‖ ^ 2) atTop (𝓝 Lδ) := by
      have heq : (fun t ↦ ‖δHat t ω‖ ^ 2) = fun t ↦ prodFac t * X t := funext fun t ↦ by
        dsimp [X]; field_simp [(hprod_pos t).ne']
      have htend := hP_tend.mul hX_tend; rw [← heq] at htend
      exact ⟨_, ge_of_tendsto' htend (fun _ ↦ sq_nonneg _), htend⟩
    have hδ_le_C : ∀ t, ‖δHat t ω‖ ^ 2 ≤ C := fun t ↦ by
      rw [hδHat_sq, stopInd_apply, Set.indicator_apply]; split_ifs with hmem
      · rw [one_mul]; exact coe_add_one_le_saStoppingTime_iff.mp hmem t le_rfl
      · rw [zero_mul]; positivity
    have hLδ_zero : Lδ = 0 := by
      by_contra hne; have hL_pos : 0 < Lδ := lt_of_le_of_ne hLδ_nn (Ne.symm hne)
      obtain ⟨t₀, ht₀⟩ := ((tendsto_const_nhds (x := Lδ / 2)).eventually_lt hLδ
        (half_lt_self hL_pos)).exists_forall_of_atTop
      obtain ⟨Mw, hMw⟩ := hLw0.bddAbove_range
      have hsumm_diss := summable_of_sum_range_le (fun t ↦ mul_nonneg (mul_nonneg
        (mul_nonneg zero_le_two (hα_rm.nonneg t)) hσ_pos.le) (sq_nonneg _))
        (c := ‖δHat 0 ω‖ ^ 2 + (K * (C + 1)) * (∑' t, αSeq t ^ 2) + Mw) fun N ↦ by
          have hstep : ∑ t ∈ Finset.range N, 2 * αSeq t * σMin * ‖δHat t ω‖ ^ 2 ≤
              (∑ t ∈ Finset.range N, (‖δHat t ω‖ ^ 2 - ‖δHat (t + 1) ω‖ ^ 2)) +
                (K * (C + 1)) * (∑ t ∈ Finset.range N, αSeq t ^ 2) +
                ∑ t ∈ Finset.range N, w t ω := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have := mul_le_mul_of_nonneg_left (hδ_le_C t) (mul_nonneg hK_nn (sq_nonneg (αSeq t)))
            linarith [hstopped t ω]
          have htel := Finset.sum_range_sub' (fun t ↦ ‖δHat t ω‖ ^ 2) N
          have hm1 : (K * (C + 1)) * (∑ t ∈ Finset.range N, αSeq t ^ 2) ≤
              (K * (C + 1)) * ∑' t, αSeq t ^ 2 := mul_le_mul_of_nonneg_left
            (hα_rm.summable_sq.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (by positivity)
          linarith [hMw ⟨N, rfl⟩, sq_nonneg ‖δHat N ω‖]
      refine hα_rm.not_summable ((summable_nat_add_iff t₀).mp (Summable.of_nonneg_of_le
        (fun j ↦ hα_rm.nonneg _) (fun j ↦ ?_)
        (((summable_nat_add_iff t₀).mpr hsumm_diss).mul_left (σMin * Lδ)⁻¹)))
      have hmul := mul_le_mul_of_nonneg_left (ht₀ (j + t₀) (Nat.le_add_left t₀ j)).le
        (mul_nonneg zero_le_two (mul_nonneg (hα_rm.nonneg (j + t₀)) hσ_pos.le))
      exact (le_inv_mul_iff₀ (mul_pos hσ_pos hL_pos)).mpr (by linarith)
    intro htop
    have heq_norm : (fun t ↦ ‖θ t ω - θStar‖ ^ 2) = fun t ↦ ‖δHat t ω‖ ^ 2 := funext fun t ↦ by
      have hmem : ω ∈ {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'} := by
        change ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
        rw [← dyadicStoppingTime_apply, htop]; exact le_top
      rw [hδHat_sq, stopInd_apply, Set.indicator_of_mem hmem, one_mul]
    have hsq0 : Tendsto (fun t ↦ ‖θ t ω - θStar‖ ^ 2) atTop (𝓝 0) := by
      rw [heq_norm, ← hLδ_zero]; exact hLδ
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (((Real.continuous_sqrt.tendsto 0).comp hsq0).congr
      (fun _ ↦ by simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)])
      |>.trans_eq (by rw [Real.sqrt_zero]))
  have hae_top : ∀ᵐ ω ∂P, ∃ n : ℕ, dyadicStoppingTime θ θStar n ω = ⊤ := by
    let U : Set Ω := ⋃ n : ℕ, {ω | dyadicStoppingTime θ θStar n ω = ⊤}
    have hU_one : P U = 1 := le_antisymm ((measure_mono (Set.subset_univ U)).trans_eq measure_univ)
      (le_of_tendsto (bound_lemma hErg hZ_meas hθ₀_meas hα hA hθStar).1 (Eventually.of_forall
        fun n ↦ measure_mono
          (Set.subset_iUnion (fun k ↦ {ω | dyadicStoppingTime θ θStar k ω = ⊤}) n)))
    have hUm : MeasurableSet U := MeasurableSet.iUnion fun n ↦ by
      simp only [dyadicStoppingTime_def]; exact measurableSet_saStoppingTime_eq_top hθ_sm θStar _
    rw [ae_iff, show {ω | ¬ ∃ n : ℕ, dyadicStoppingTime θ θStar n ω = ⊤} = Uᶜ by ext ω; simp [U],
      measure_compl hUm (measure_ne_top P U), measure_univ, hU_one, tsub_self]
  filter_upwards [ae_all_iff.mpr h_on_n, hae_top] with ω hω ⟨n, hn⟩; exact hω n hn

/-- **Proposition 1 (`\label{key_prop}`)**: Under `IsPoissonErgodic`, adaptedness, nonincreasing
Robbins–Monro learning rates, and coercivity of the stationary average matrix $A$, there exists a
unique $\theta^* \in \mathbb{R}^d$ solving $A \theta^* = b$, and `linearSAIter` converges
$P$-almost surely to $\theta^*$. -/
theorem key_prop
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π] {A_fn : α → Matrix (Fin d) (Fin d) ℝ}
    {b_fn : α → EuclideanSpace ℝ (Fin d)} {αSeq : ℕ → ℝ}
    {θ₀ : Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → α}
    (hErg : IsPoissonErgodic P ℱ π A_fn b_fn Z) (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀) (hα : IsDecreasingRobbinsMonro αSeq)
    (hA : IsCoerciveMatrix (statMeanMatrix π A_fn)) :
    ∃! θStar : EuclideanSpace ℝ (Fin d),
      (statMeanMatrix π A_fn).toEuclideanLin θStar = statMeanVec π b_fn ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ linearSAIter A_fn b_fn αSeq θ₀ Z t ω) atTop (𝓝 θStar) := by
  obtain ⟨θStar, hθStar, huniq⟩ := hA.existsUnique_mulVec_eq (statMeanVec π b_fn)
  exact ⟨θStar, ⟨hθStar, key_prop_at hErg hZ_meas hθ₀_meas hα hA hθStar⟩,
    fun θ' ⟨hθ', _⟩ ↦ huniq θ' hθ'⟩

/-- **Proposition 1 (`\label{key_prop}`) under `IsMixingAssmp`**: derives almost-sure convergence
of `linearSAIter` to the unique solution of $A \theta^* = b$ from strong $\alpha$-mixing
(`IsMixingAssmp`), past-filtration containment, Cesàro averaging, and bounded measurability. -/
theorem key_prop_of_isMixingAssmp
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π] {A_fn : α → Matrix (Fin d) (Fin d) ℝ}
    {b_fn : α → EuclideanSpace ℝ (Fin d)} {αSeq : ℕ → ℝ}
    {θ₀ : Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → α}
    (hℱ_past : ∀ t : ℕ, ℱ t ≤ natPastSigma Z t) (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hcesaro : ∀ f : α → ℝ, Measurable f → (∃ M : ℝ, ∀ z, |f z| ≤ M) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, f (Z (t + 1) ω))
        atTop (𝓝 (∫ z, f z ∂π)))
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    (hbdd : ∃ K : ℝ, 0 ≤ K ∧ (∀ z : α, spectralNorm (A_fn z) ≤ K) ∧ (∀ z : α, ‖b_fn z‖ ≤ K))
    (hMix : IsMixingAssmp P ℱ π A_fn b_fn Z) (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀)
    (hα : IsDecreasingRobbinsMonro αSeq) (hA : IsCoerciveMatrix (statMeanMatrix π A_fn)) :
    ∃! θStar : EuclideanSpace ℝ (Fin d),
      (statMeanMatrix π A_fn).toEuclideanLin θStar = statMeanVec π b_fn ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ linearSAIter A_fn b_fn αSeq θ₀ Z t ω) atTop (𝓝 θStar) :=
  key_prop (isPoissonErgodic_of_isMixingAssmp hℱ_past
    (fun t ↦ (hZ_meas t).mono (ℱ.le (t + 1)) le_rfl) hcesaro hA_meas hb_meas hbdd hMix)
    hZ_meas hθ₀_meas hα hA

end KeyPropSection

section ConcreteNonMarkovWitness

private noncomputable def fairCoinBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_fairCoinBool : IsProbabilityMeasure fairCoinBool := ⟨by
  simp only [fairCoinBool, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
    measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private lemma ma1Bool_eval_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℕ → Ω → Bool) (hc_meas : ∀ t, Measurable (c t))
    (hc_indep : iIndepFun c P) (hc_law : ∀ t b, P {ω | c t ω = b} = (2⁻¹ : ℝ≥0∞))
    (t : ℕ) (f : Bool → ℝ) :
    ∫ ω, f (c t ω && c (t + 1) ω) ∂P = (3 / 4 : ℝ) * f false + (1 / 4 : ℝ) * f true := by
  have hpair := hc_indep.indepFun (Nat.ne_of_lt (Nat.lt_succ_self t))
  let S : Bool → Bool → Set Ω := fun b₀ b₁ ↦ {ω | c t ω = b₀ ∧ c (t + 1) ω = b₁}
  have hSm : ∀ b₀ b₁, MeasurableSet (S b₀ b₁) := fun b₀ b₁ ↦
    ((hc_meas t) (measurableSet_singleton b₀)).inter
      ((hc_meas (t + 1)) (measurableSet_singleton b₁))
  have hSr : ∀ b₀ b₁, P.real (S b₀ b₁) = (1 / 4 : ℝ) := fun b₀ b₁ ↦ by
    have hp : P (S b₀ b₁) = (4⁻¹ : ℝ≥0∞) := by
      rw [show S b₀ b₁ = (c t ⁻¹' {b₀}) ∩ (c (t + 1) ⁻¹' {b₁}) from rfl,
        hpair.measure_inter_preimage_eq_mul {b₀} {b₁} (measurableSet_singleton b₀)
          (measurableSet_singleton b₁)]
      change P {ω | c t ω = b₀} * P {ω | c (t + 1) ω = b₁} = 4⁻¹
      rw [hc_law t b₀, hc_law (t + 1) b₁, ← ENNReal.mul_inv (by simp) (by simp),
        show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
    simp [Measure.real, hp]
  rw [show (fun ω ↦ f (c t ω && c (t + 1) ω)) = fun ω ↦
      ∑ p : Bool × Bool, (S p.1 p.2).indicator (fun _ ↦ f (p.1 && p.2)) ω by
    ext ω; rw [Fintype.sum_prod_type]
    cases h0 : c t ω <;> cases h1 : c (t + 1) ω <;> simp [S, h0, h1],
    integral_finsetSum _ fun p _ ↦ (integrable_const _).indicator (hSm p.1 p.2)]
  simp only [integral_indicator_const _ (hSm _ _), smul_eq_mul, hSr, Fintype.sum_prod_type,
    Fintype.sum_bool]; norm_num; ring

private lemma ma1Bool_gordin_scalar_le {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    {π : Measure Bool} (c : ℕ → (ℕ → Bool) → Bool) (hc_meas : ∀ n, Measurable (c n))
    (hc_indep : iIndepFun c P) (hc_law : ∀ n b, P {ω | c n ω = b} = (2⁻¹ : ℝ≥0∞))
    (hπ_int : ∀ f : Bool → ℝ, ∫ z, f z ∂π = (3 / 4 : ℝ) * f false + (1 / 4 : ℝ) * f true)
    (ℱ : Filtration ℕ MeasurableSpace.pi)
    (hℱ_eq : ∀ t, ℱ t = ⨆ s ∈ Set.Iic (t + 1), MeasurableSpace.comap (c s) inferInstance)
    (t : ℕ) (g : Bool → ℝ) (hg : ∀ z, |g z| ≤ 4) :
    let Z : ℕ → (ℕ → Bool) → Bool := fun s ω ↦ c s ω && c (s + 1) ω
    ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal
      |P[fun ω' ↦ g (Z (t + k) ω') | ℱ t] ω - ∫ z, g z ∂π|) ^ 2 ∂P ≤
      ENNReal.ofReal ((16 : ℝ) ^ 2) := by
  intro Z; have hcl : ∀ n, MeasurableSpace.comap (c n) inferInstance ≤ MeasurableSpace.pi :=
    fun n ↦ (hc_meas n).comap_le
  have h4 : ∀ z, -4 ≤ g z ∧ g z ≤ 4 := fun z ↦ abs_le.mp (hg z)
  have hm_int : |∫ z, g z ∂π| ≤ 4 := by
    rw [hπ_int]; exact abs_le.mpr ⟨by linarith [h4 false, h4 true], by linarith [h4 false, h4 true]⟩
  have hterm : ∀ k : ℕ, ∀ᵐ ω ∂P,
      |P[fun ω' ↦ g (Z (t + k) ω') | ℱ t] ω - ∫ z, g z ∂π| ≤ (if k < 2 then 8 else 0) := by
    intro k; split_ifs with hk
    · have hI : Integrable (fun ω' ↦ g (Z (t + k) ω')) P := Integrable.of_bound
        ((measurable_of_finite g).comp ((measurable_of_finite fun p : Bool × Bool ↦ p.1 && p.2).comp
          ((hc_meas (t + k)).prodMk (hc_meas (t + k + 1))))).aestronglyMeasurable 4
        (ae_of_all _ fun ω' ↦ by simpa [Real.norm_eq_abs] using hg _)
      have hlo : (fun _ ↦ (-4 : ℝ)) ≤ᵐ[P] P[fun ω' ↦ g (Z (t + k) ω') | ℱ t] := by
        simpa only [condExp_const (ℱ.le t) (-4 : ℝ)] using condExp_mono (m := ℱ t)
          (integrable_const (-4 : ℝ)) hI (ae_of_all _ fun ω' ↦ (h4 _).1)
      have hhi : P[fun ω' ↦ g (Z (t + k) ω') | ℱ t] ≤ᵐ[P] fun _ ↦ (4 : ℝ) := by
        simpa only [condExp_const (ℱ.le t) (4 : ℝ)] using condExp_mono (m := ℱ t) hI
          (integrable_const (4 : ℝ)) (ae_of_all _ fun ω' ↦ (h4 _).2)
      filter_upwards [hlo, hhi] with ω h1 h2
      exact (abs_sub _ _).trans (by linarith [abs_le.mpr ⟨h1, h2⟩])
    · have hind : Indep (⨆ s ∈ Set.Ici (t + 2), MeasurableSpace.comap (c s) inferInstance)
          (ℱ t) P := by
        rw [hℱ_eq t]; exact indep_iSup_of_disjoint hcl hc_indep (Set.disjoint_left.mpr fun s h1 h2 ↦
          by simp only [Set.mem_Ici] at h1; simp only [Set.mem_Iic] at h2; omega)
      have hm0 : Measurable[⨆ s ∈ Set.Ici (t + 2), MeasurableSpace.comap (c s) inferInstance]
          (c (t + k)) := (comap_measurable (c (t + k))).mono
        (le_iSup₂_of_le (t + k) (by simp only [Set.mem_Ici]; omega) le_rfl) le_rfl
      have hm1 : Measurable[⨆ s ∈ Set.Ici (t + 2), MeasurableSpace.comap (c s) inferInstance]
          (c (t + k + 1)) := (comap_measurable (c (t + k + 1))).mono
        (le_iSup₂_of_le (t + k + 1) (by simp only [Set.mem_Ici]; omega) le_rfl) le_rfl
      have hgm : StronglyMeasurable[⨆ s ∈ Set.Ici (t + 2),
          MeasurableSpace.comap (c s) inferInstance] (fun ω' ↦ g (Z (t + k) ω')) :=
        ((measurable_of_finite fun p : Bool × Bool ↦ g (p.1 && p.2)).comp
          (hm0.prodMk hm1)).stronglyMeasurable
      have hce := (condExp_indep_eq (iSup₂_le fun s _ ↦ hcl s) (ℱ.le t) hgm hind).trans
        (ae_of_all _ fun _ ↦ (ma1Bool_eval_integral c hc_meas hc_indep hc_law (t + k) g).trans
          (hπ_int g).symm)
      filter_upwards [hce] with ω hω; rw [hω, sub_self, abs_zero]
  have hae : ∀ᵐ ω ∂P, (∑' k : ℕ, ENNReal.ofReal
      |P[fun ω' ↦ g (Z (t + k) ω') | ℱ t] ω - ∫ z, g z ∂π|) ≤ ENNReal.ofReal 16 := by
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    refine (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hω k)).trans_eq ?_
    rw [tsum_eq_sum (s := {0, 1}) fun k hk ↦ by
      have : ¬ k < 2 := fun h ↦ hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      simp [this], Finset.sum_pair (by decide),
      show (if (0 : ℕ) < 2 then (8 : ℝ) else 0) = 8 by norm_num,
      show (if (1 : ℕ) < 2 then (8 : ℝ) else 0) = 8 by norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  exact (lintegral_mono_ae (hae.mono fun ω hω ↦ pow_le_pow_left' hω 2)).trans
    (by rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_pow (by norm_num)])

/-- Concrete non-degenerate two-state non-Markov linear stochastic approximation witness
on $\Omega = \mathbb{N} \to \mathrm{Bool}$ with fair i.i.d. coins $\omega_t$ and 1-dependent
non-Markov process $Z_t(\omega) = \omega_t \mathbin{\&\&} \omega_{t+1}$, jointly satisfying
all hypotheses of `key_prop`, exhibiting genuine non-Markov history dependence, and converging
almost surely to $\theta^*$. -/
theorem exists_nonMarkov_linearSA_witness :
    ∃ (mΩ : MeasurableSpace (ℕ → Bool)) (P : @Measure (ℕ → Bool) mΩ)
      (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ mΩ) (π : Measure Bool)
      (_ : IsProbabilityMeasure π) (A_fn : Bool → Matrix (Fin 1) (Fin 1) ℝ)
      (b_fn : Bool → EuclideanSpace ℝ (Fin 1)) (αSeq : ℕ → ℝ)
      (θ₀ : (ℕ → Bool) → EuclideanSpace ℝ (Fin 1)) (Z : ℕ → (ℕ → Bool) → Bool)
      (_ : IsPoissonErgodic P ℱ π A_fn b_fn Z)
      (_ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (_ : StronglyMeasurable[ℱ 0] θ₀)
      (_ : IsDecreasingRobbinsMonro αSeq) (_ : IsCoerciveMatrix (statMeanMatrix π A_fn))
      (θStar : EuclideanSpace ℝ (Fin 1)),
      P ({ω | Z 2 ω = true} ∩ {ω | Z 1 ω = false} ∩ {ω | Z 0 ω = true}) = 0 ∧
      0 < P ({ω | Z 2 ω = true} ∩ {ω | Z 1 ω = false} ∩ {ω | Z 0 ω = false}) ∧
      (statMeanMatrix π A_fn).toEuclideanLin θStar = statMeanVec π b_fn ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ linearSAIter A_fn b_fn αSeq θ₀ Z t ω) atTop (𝓝 θStar) := by
  have hcoin : IsProbabilityMeasure fairCoinBool := isProbabilityMeasure_fairCoinBool
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ fairCoinBool
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let c : ℕ → (ℕ → Bool) → Bool := fun n ω ↦ ω n
  have hc_meas : ∀ n : ℕ, Measurable (c n) := fun n ↦ measurable_pi_apply n
  have hc_indep : iIndepFun c P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hc_law : ∀ n (b : Bool), P {ω | c n ω = b} = (2⁻¹ : ℝ≥0∞) := fun n b ↦ by
    rw [show {ω : ℕ → Bool | c n ω = b} = (fun ω ↦ ω n) ⁻¹' {b} from rfl,
      ← Measure.map_apply (hc_meas n) (measurableSet_singleton b)]
    dsimp only [P]; rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairCoinBool) n]
    cases b <;> simp [fairCoinBool]
  let Z : ℕ → (ℕ → Bool) → Bool := fun t ω ↦ c t ω && c (t + 1) ω
  let π : Measure Bool := (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hπ_int : ∀ f : Bool → ℝ, ∫ z, f z ∂π = (3 / 4 : ℝ) * f false + (1 / 4 : ℝ) * f true := by
    intro f; rw [integral_add_measure
        (Integrable.of_finite.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num)))
        (Integrable.of_finite.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; norm_num
  let ℱ : Filtration ℕ MeasurableSpace.pi :=
    { seq := fun t ↦ ⨆ s ∈ Set.Iic (t + 1), MeasurableSpace.comap (c s) inferInstance
      mono' := fun _ _ hab ↦ iSup₂_mono' fun s hs ↦
        ⟨s, le_trans hs (Nat.add_le_add_right hab 1), le_rfl⟩
      le' := fun t ↦ iSup₂_le fun s _ ↦ (hc_meas s).comap_le }
  have hZ_meas : ∀ t, Measurable[ℱ (t + 1)] (Z t) := fun t ↦ by
    have hm0 : Measurable[⨆ s ∈ Set.Iic (t + 1 + 1), MeasurableSpace.comap (c s) inferInstance]
        (c t) := (comap_measurable (c t)).mono
      (le_iSup₂_of_le t (Set.mem_Iic.mpr (by omega)) le_rfl) le_rfl
    have hm1 : Measurable[⨆ s ∈ Set.Iic (t + 1 + 1), MeasurableSpace.comap (c s) inferInstance]
        (c (t + 1)) := (comap_measurable (c (t + 1))).mono
      (le_iSup₂_of_le (t + 1) (Set.mem_Iic.mpr (by omega)) le_rfl) le_rfl
    exact (measurable_of_finite fun p : Bool × Bool ↦ p.1 && p.2).comp (hm0.prodMk hm1)
  have hZ_pi : ∀ t, Measurable (Z t) := fun t ↦ (hZ_meas t).mono (ℱ.le (t + 1)) le_rfl
  let A_fn : Bool → Matrix (Fin 1) (Fin 1) ℝ := fun z ↦ Matrix.of fun _ _ ↦ if z then 2 else 1
  let b_fn : Bool → EuclideanSpace ℝ (Fin 1) := fun z ↦ WithLp.toLp 2 fun _ ↦ if z then 4 else 0
  have hA_meas : ∀ i j : Fin 1, Measurable fun z ↦ A_fn z i j := fun _ _ ↦ measurable_of_finite _
  have hb_meas : ∀ i : Fin 1, Measurable fun z ↦ (b_fn z).ofLp i := fun _ ↦ measurable_of_finite _
  have hAK : ∀ z : Bool, spectralNorm (A_fn z) ≤ 4 := fun z ↦
    (spectralNorm_le_frobeniusNorm _).trans (by rw [frobeniusNorm_def]; cases z <;> norm_num [A_fn])
  have hbK : ∀ z : Bool, ‖b_fn z‖ ≤ 4 := fun z ↦ by
    rw [EuclideanSpace.norm_eq]; cases z <;> norm_num [b_fn]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcesaro : ∀ f : Bool → ℝ, Measurable f → (∃ M : ℝ, ∀ z, |f z| ≤ M) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, f (Z (t + 1) ω))
        atTop (𝓝 (∫ z, f z ∂π)) := by
    intro f _ ⟨M, hM⟩; have herg := Measure.ergodic_shift_infinitePi_const (α := Bool) fairCoinBool
    have hg_int : Integrable (fun ω ↦ f (Z 1 ω)) P := Integrable.of_bound
      ((measurable_of_finite f).comp (hZ_pi 1)).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hM _)
    have hsh : ∀ (t : ℕ) (ω : ℕ → Bool) (k : ℕ),
        ((TauCeti.Probability.shift Bool)^[t] ω) k = ω (k + t) := fun t ↦ by
      induction t with
      | zero => intro ω k; simp
      | succ s ih =>
        intro ω k; rw [Function.iterate_succ', Function.comp_apply,
          TauCeti.Probability.shift_apply, ih]; congr 1; omega
    filter_upwards [herg.ae_tendsto_birkhoffAverage_integral hg_int] with ω hω
    rw [(ma1Bool_eval_integral c hc_meas hc_indep hc_law 1 f).trans (hπ_int f).symm] at hω
    refine hω.congr fun N ↦ ?_; dsimp only [birkhoffAverage, birkhoffSum]; rw [smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Z, c, hsh, add_comm 1 t, add_comm 2 t]
  have hbdd_l2_A : ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℕ, ∫⁻ ω, (ennrealGordinMatrixSum P ℱ π A_fn Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2) := by
    refine ⟨16, by norm_num, fun t ↦ ?_⟩; simp_rw [ennrealGordinMatrixSum_def]
    refine (lintegral_mono fun ω ↦ pow_le_pow_left' (tsum_le_tsum fun k ↦ ?_) 2).trans
      (ma1Bool_gordin_scalar_le c hc_meas hc_indep hc_law hπ_int ℱ (fun _ ↦ rfl) t
        (fun z ↦ A_fn z 0 0) fun z ↦ by cases z <;> norm_num [A_fn])
    refine ENNReal.ofReal_le_ofReal ((spectralNorm_le_frobeniusNorm _).trans_eq ?_)
    rw [frobeniusNorm_def]
    simp only [Fin.sum_univ_one, Matrix.sub_apply, condExpMatrix_apply, statMeanMatrix_apply,
      Real.sqrt_sq_eq_abs]; rfl
  have hbdd_l2_b : ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℕ, ∫⁻ ω, (ennrealGordinVecSum P ℱ π b_fn Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2) := by
    refine ⟨16, by norm_num, fun t ↦ ?_⟩; let proj := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hb_π : Integrable b_fn π := Integrable.of_bound
      (stronglyMeasurable_euclidean_of_coord hb_meas).aestronglyMeasurable 4 (ae_of_all _ hbK)
    have hbZ : ∀ k, Integrable (fun ω' ↦ b_fn (Z (t + k) ω')) P := fun k ↦ Integrable.of_bound
      (stronglyMeasurable_euclidean_of_coord fun i ↦
        (hb_meas i).comp (hZ_pi (t + k))).aestronglyMeasurable 4 (ae_of_all _ fun _ ↦ hbK _)
    have hcomm_all : ∀ᵐ ω ∂P, ∀ k,
        ‖P[fun ω' ↦ b_fn (Z (t + k) ω') | ℱ t] ω - statMeanVec π b_fn‖ =
        |P[fun ω' ↦ (b_fn (Z (t + k) ω')).ofLp 0 | ℱ t] ω - ∫ z, (b_fn z).ofLp 0 ∂π| := by
      filter_upwards [ae_all_iff.mpr fun k ↦ proj.comp_condExp_comm (hbZ k) (m := ℱ t)] with ω hω k
      rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs, PiLp.sub_apply]
      have h1 : (P[fun ω' ↦ b_fn (Z (t + k) ω') | ℱ t] ω).ofLp 0 =
          P[fun ω' ↦ (b_fn (Z (t + k) ω')).ofLp 0 | ℱ t] ω := by
        change (⇑proj ∘ P[fun ω' ↦ b_fn (Z (t + k) ω') | ℱ t]) ω = _; rw [hω k]; rfl
      have h2 : (statMeanVec π b_fn).ofLp 0 = ∫ z, (b_fn z).ofLp 0 ∂π := by
        rw [statMeanVec_def]; exact (proj.integral_comp_comm hb_π).symm
      rw [h1, h2]
    simp_rw [ennrealGordinVecSum_def]
    refine (lintegral_mono_ae (hcomm_all.mono fun ω hω ↦ pow_le_pow_left' (tsum_le_tsum fun k ↦
      le_of_eq (congrArg ENNReal.ofReal (hω k))) 2)).trans ?_
    exact ma1Bool_gordin_scalar_le c hc_meas hc_indep hc_law hπ_int ℱ (fun _ ↦ rfl) t
      (fun z ↦ (b_fn z).ofLp 0) fun z ↦ by cases z <;> norm_num [b_fn]
  have hErg : IsPoissonErgodic P ℱ π A_fn b_fn Z :=
    ⟨hcesaro, hbdd_l2_A, hbdd_l2_b, hA_meas, hb_meas, ⟨4, by norm_num, hAK, hbK⟩⟩
  let θ₀ : (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀ := stronglyMeasurable_const
  let αSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hα : IsDecreasingRobbinsMonro αSeq := isDecreasingRobbinsMonro_iff.mpr
    ⟨isRobbinsMonroStepSize_one_div_succ, fun m n hmn ↦
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)⟩
  have hA_coerc : IsCoerciveMatrix (statMeanMatrix π A_fn) := by
    rw [isCoerciveMatrix_iff]; intro v hv
    have hv0 : v.ofLp 0 ≠ 0 := fun h ↦ hv (by ext i; rw [Fin.eq_zero i]; exact h)
    have hinner : ⟪v, (statMeanMatrix π A_fn).toEuclideanLin v⟫ = (5 / 4 : ℝ) * (v.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change ((statMeanMatrix π A_fn).mulVec v.ofLp) ⬝ᵥ v.ofLp = _
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      rw [statMeanMatrix_apply, hπ_int]; norm_num [A_fn]; ring
    rw [hinner]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hv0)
  obtain ⟨θStar, ⟨hθStar, hconv⟩, _⟩ := key_prop hErg hZ_meas hθ₀_meas hα hA_coerc
  have hnm0 : ({ω : ℕ → Bool | Z 2 ω = true} ∩ {ω | Z 1 ω = false} ∩ {ω | Z 0 ω = true}) = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h2, h1⟩, h0⟩
    have h0' : c 0 ω = true ∧ c 1 ω = true := by simpa [Z, Bool.and_eq_true] using h0
    have h2' : c 2 ω = true ∧ c 3 ω = true := by simpa [Z, Bool.and_eq_true] using h2
    simp [Z, h0'.2, h2'.1] at h1
  have hnm1 : (0 : ℝ≥0∞) < P ({ω | Z 2 ω = true} ∩ {ω | Z 1 ω = false} ∩ {ω | Z 0 ω = false}) := by
    let s₀ : Finset ℕ := Finset.range 4
    let t₀ : ℕ → Set Bool := fun i ↦ if i < 2 then {false} else {true}
    have hsub : (s₀ : Set ℕ).pi t₀ ⊆
        {ω | Z 2 ω = true} ∩ {ω | Z 1 ω = false} ∩ {ω | Z 0 ω = false} := fun ω hω ↦ by
      simp only [Set.mem_pi, Finset.mem_coe] at hω
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [Z, c,
        show ω 0 = false by simpa [t₀] using hω 0 (by simp [s₀]),
        show ω 1 = false by simpa [t₀] using hω 1 (by simp [s₀]),
        show ω 2 = true by simpa [t₀] using hω 2 (by simp [s₀]),
        show ω 3 = true by simpa [t₀] using hω 3 (by simp [s₀])]
    have hm : P ((s₀ : Set ℕ).pi t₀) = (2⁻¹ : ℝ≥0∞) ^ 4 := by
      dsimp only [P]; rw [Measure.infinitePi_pi (fun _ : ℕ ↦ fairCoinBool)
        (fun i _ ↦ by dsimp [t₀]; split_ifs <;> exact measurableSet_singleton _)]
      simp only [s₀, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, t₀]
      simp [show fairCoinBool {false} = 2⁻¹ by simp [fairCoinBool],
        show fairCoinBool {true} = 2⁻¹ by simp [fairCoinBool]]; ring
    exact lt_of_lt_of_le (by rw [hm]; exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) 4)
      (measure_mono hsub)
  exact ⟨MeasurableSpace.pi, P, hP_prob, ℱ, π, hπ_prob, A_fn, b_fn, αSeq, θ₀, Z,
    hErg, hZ_meas, hθ₀_meas, hα, hA_coerc, θStar, by rw [hnm0, measure_empty], hnm1, hθStar, hconv⟩

end ConcreteNonMarkovWitness

end Papers.arxiv_2601_00151
