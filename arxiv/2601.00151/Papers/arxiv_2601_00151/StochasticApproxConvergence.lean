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

public import Papers.arxiv_2601_00151.StochasticApproxPoisson

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# Almost-Sure Convergence of Stopped Noise Series (Lemma 2, Appendix A)

Formalizes Lemma 2 (`\label{as_conv_lemma}`) of Section 2.1 and Appendix A of
`arXiv:2601.00151v1`: almost-sure convergence of the stopped inner-product noise series and
unstopped convergence on $\{\sigma_n = \infty\}$, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 2.1
  (`\label{as_conv_lemma}`) and Appendix A (`\label{as_conv_lemma_proof}`).

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

section StoppedNoiseASConv

/-- **Lemma 2 (`\label{as_conv_lemma}`, Appendix A)**: Under `IsPoissonErgodic`, the stopped
inner-product noise series $\sum_{t=0}^k \mathbf{1}_{\{t+1 \le \sigma_n\}} 2\alpha_t
\langle \theta_t - \theta^*, M_t \rangle$ converges almost surely as $k \to \infty$, and in
particular the unstopped series $\sum_{t=0}^k 2\alpha_t \langle \theta_t - \theta^*, M_t \rangle$
converges almost surely on the event $\{\sigma_n = \top\}$. -/
theorem as_conv_lemma
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π]
    {A_fn : α → Matrix (Fin d) (Fin d) ℝ} {b_fn : α → EuclideanSpace ℝ (Fin d)}
    {αSeq : ℕ → ℝ} {θ₀ : Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → α}
    (hErg : IsPoissonErgodic P ℱ π A_fn b_fn Z)
    (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀)
    (hα_nn : ∀ t : ℕ, 0 ≤ αSeq t) (hα_anti : Antitone αSeq)
    (hα_sq : Summable fun t : ℕ ↦ αSeq t ^ 2)
    (θStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    let θ := linearSAIter A_fn b_fn αSeq θ₀ Z
    let M := saNoiseTerm π A_fn b_fn θ Z
    (∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range (k + 1),
      Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ dyadicStoppingTime θ θStar n ω'}
        (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω) atTop (𝓝 L)) ∧
    (∀ᵐ ω ∂P, dyadicStoppingTime θ θStar n ω = ⊤ →
      ∃ L : ℝ, Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range (k + 1),
        2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫) atTop (𝓝 L)) := by
  intro θ M
  let C : ℝ := (2 : ℝ) ^ n
  have hC0 : 0 ≤ C := by positivity
  let ϕ := poissonPot P ℱ π A_fn b_fn Z θStar
  let md := fun t ω ↦ stopInd θ θStar C t ω * (2 * αSeq t) *
    (⟪θ t ω - θStar, M t ω⟫ + ϕ (t + 1) (θ t ω) ω - ϕ t (θ t ω) ω)
  obtain ⟨M_sq, hM0, hcore⟩ := poisson_decomp_core hErg hZ_meas hθ₀_meas hα_nn hα_anti θStar
  obtain ⟨hmd, hmd_L2, hmd_int, hm1, hm2, hm3, hi1, hi2, hi3, hb1, hb2, hb3⟩ := hcore C hC0
  have h1_ae : ∀ᵐ ω ∂P, ∃ L₁ : ℝ, Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range (k + 1), md t ω)
      atTop (𝓝 L₁) := by
    have hsum_md : Summable (fun t : ℕ ↦ ∫ ω, (1 : ℝ) ^ 2 * ‖md t ω‖ ^ 2 ∂P) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
        (hα_sq.mul_left (M_sq * (1 + C ^ 2)))
      simp only [one_pow, one_mul, Real.norm_eq_abs, sq_abs]
      exact hmd_int t
    obtain ⟨S_lim, _, _, hae⟩ := hmd.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
      (stronglyAdapted_const ℱ (1 : ℝ)) (fun t ↦ by simpa using hmd_L2 t) hsum_md
    filter_upwards [hae] with ω hω
    refine ⟨S_lim ω, ?_⟩
    have hcomp := hω.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, weightedNoiseSum_const_one, martingaleSum_def] using hcomp
  let t2 : ℕ → Ω → ℝ := fun t ω ↦
    stopInd θ θStar C t ω * (2 * αSeq t) * (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)
  have h2_ae : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ t2 t ω) := by
    let g2 : ℕ → Ω → ℝ := fun t ω ↦ |t2 t ω|
    have hg2_le : ∀ t ω, g2 t ω ≤
        αSeq t ^ 2 + (stopInd θ θStar C t ω *
          (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)) ^ 2 := fun t ω ↦ by
      have heq : g2 t ω = 2 * αSeq t *
          |stopInd θ θStar C t ω *
            (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)| := by
        dsimp [g2, t2]
        rw [mul_right_comm, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hα_nn t))]
        ring
      rw [heq]
      nlinarith [sq_nonneg (αSeq t -
        |stopInd θ θStar C t ω * (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)|), sq_abs
        (stopInd θ θStar C t ω * (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω))]
    have hg2_int : ∀ t : ℕ, Integrable (g2 t) P := fun t ↦ by
      have hm_eq : (fun ω ↦ stopInd θ θStar C t ω * (ϕ (t + 1) (θ (t + 1) ω) ω -
          ϕ (t + 1) (θ t ω) ω) * (2 * αSeq t)) = t2 t := by
        ext; dsimp [t2]; ring
      exact ((integrable_const (αSeq t ^ 2)).add (hi3 t)).mono'
        (continuous_abs.measurable.comp
          (hm_eq ▸ (hm3 t).mul_const (2 * αSeq t))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hg2_le t ω)
    have hsum_g2 : Summable (fun t : ℕ ↦ ∫ ω, g2 t ω ∂P) :=
      Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun t ↦ by
        refine (integral_mono (hg2_int t) ((integrable_const _).add (hi3 t)) (hg2_le t)).trans ?_
        have hsum_int := integral_add (integrable_const (αSeq t ^ 2)) (hi3 t)
        change ∫ x, αSeq t ^ 2 + (stopInd θ θStar C t x * (ϕ (t + 1) (θ (t + 1) x) x -
          ϕ (t + 1) (θ t x) x)) ^ 2 ∂P ≤ _
        rw [hsum_int, integral_const, probReal_univ, one_smul]
        linarith [hb3 t]) (hα_sq.add (hα_sq.mul_left (M_sq * (1 + C ^ 2))))
    filter_upwards [ae_summable_of_nonneg_of_summable_integral hg2_int
      (fun _ ↦ ae_of_all _ fun _ ↦ abs_nonneg _) hsum_g2] with ω hω using hω.of_abs
  let ψ : ℕ → Ω → ℝ := fun t ω ↦ stopInd θ θStar C t ω * (2 * αSeq t) * ϕ t (θ t ω) ω
  have h3_ae : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ ψ (k + 1) ω) atTop (𝓝 0) := by
    let g3 : ℕ → Ω → ℝ := fun t ω ↦ (ψ t ω) ^ 2
    have hg3_int : ∀ t : ℕ, Integrable (g3 t) P := fun t ↦ by
      have heq : g3 t = fun ω ↦ 4 * αSeq t ^ 2 * (stopInd θ θStar C t ω * ϕ t (θ t ω) ω) ^ 2 := by
        ext ω; dsimp [g3, ψ]; ring
      rw [heq]; exact (hi1 t).const_mul _
    have hsum_g3 : Summable (fun t : ℕ ↦ ∫ ω, g3 t ω ∂P) :=
      Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun t ↦ by
        have heq : (fun ω ↦ g3 t ω) =
            fun ω ↦ 4 * αSeq t ^ 2 * (stopInd θ θStar C t ω * ϕ t (θ t ω) ω) ^ 2 := by
          ext ω; dsimp [g3, ψ]; ring
        rw [heq, integral_const_mul]
        have := mul_le_mul_of_nonneg_left (hb1 t) (show 0 ≤ 4 * αSeq t ^ 2 by positivity)
        linarith) (hα_sq.mul_left (4 * (M_sq * (1 + C ^ 2))))
    filter_upwards [ae_summable_of_nonneg_of_summable_integral hg3_int
      (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _) hsum_g3] with ω hω
    have h0 := hω.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h0
    simp only [Real.sqrt_zero] at hsqrt
    have habs : Tendsto (fun k : ℕ ↦ |ψ (k + 1) ω|) atTop (𝓝 0) :=
      hsqrt.congr fun k ↦ by dsimp [Function.comp_apply, g3]; exact Real.sqrt_sq_eq_abs _
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  let t4 : ℕ → Ω → ℝ := fun t ω ↦
    stopInd θ θStar C (t + 1) ω * (2 * (αSeq (t + 1) - αSeq t)) * ϕ (t + 1) (θ (t + 1) ω) ω
  have h4_ae : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ t4 t ω) := by
    let g4 : ℕ → Ω → ℝ := fun t ω ↦ |t4 t ω|
    have hw_nn : ∀ t : ℕ, 0 ≤ αSeq t - αSeq (t + 1) :=
      fun t ↦ sub_nonneg.mpr (hα_anti (Nat.le_succ t))
    have hw_sum : Summable (fun t : ℕ ↦ αSeq t - αSeq (t + 1)) :=
      summable_of_sum_range_le (c := αSeq 0) hw_nn fun N ↦ by
        rw [Finset.sum_range_sub']; linarith [hα_nn N]
    have hg4_le : ∀ t ω, g4 t ω ≤ (αSeq t - αSeq (t + 1)) *
        (1 + (stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω) ^ 2) := fun t ω ↦ by
      have heq : g4 t ω = (αSeq t - αSeq (t + 1)) *
          (2 * |stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω|) := by
        dsimp [g4, t4]
        rw [show stopInd θ θStar C (t + 1) ω * (2 * (αSeq (t + 1) - αSeq t)) *
            ϕ (t + 1) (θ (t + 1) ω) ω =
            -(2 * (αSeq t - αSeq (t + 1))) *
              (stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω) by ring,
          abs_mul, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two (hw_nn t))]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by
        nlinarith [sq_nonneg (|stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω| - 1),
          sq_abs (stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω)]) (hw_nn t)
    have hg4_int : ∀ t : ℕ, Integrable (g4 t) P := fun t ↦ by
      have hm_eq : (fun ω ↦ stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω *
          (2 * (αSeq (t + 1) - αSeq t))) = t4 t := by
        ext; dsimp [t4]; ring
      exact (((integrable_const (1 : ℝ)).add (hi1 (t + 1))).const_mul _).mono'
        (continuous_abs.measurable.comp
          (hm_eq ▸ (hm1 (t + 1)).mul_const (2 * (αSeq (t + 1) - αSeq t)))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hg4_le t ω)
    have hsum_g4 : Summable (fun t : ℕ ↦ ∫ ω, g4 t ω ∂P) :=
      Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun t ↦ by
        refine (integral_mono (hg4_int t) (((integrable_const _).add (hi1 (t + 1))).const_mul _)
          (hg4_le t)).trans ?_
        rw [integral_const_mul]
        have hsum_int := integral_add (integrable_const (1 : ℝ)) (hi1 (t + 1))
        change (αSeq t - αSeq (t + 1)) * ∫ a, 1 + (stopInd θ θStar C (t + 1) a *
          ϕ (t + 1) (θ (t + 1) a) a) ^ 2 ∂P ≤ _
        rw [hsum_int, integral_const, probReal_univ, one_smul]
        exact mul_le_mul_of_nonneg_left (by linarith [hb1 (t + 1)]) (hw_nn t))
        (hw_sum.mul_right (1 + M_sq * (1 + C ^ 2)))
    filter_upwards [ae_summable_of_nonneg_of_summable_integral hg4_int
      (fun _ ↦ ae_of_all _ fun _ ↦ abs_nonneg _) hsum_g4] with ω hω using hω.of_abs
  let t5 : ℕ → Ω → ℝ := fun t ω ↦
    (stopInd θ θStar C t ω - stopInd θ θStar C (t + 1) ω) *
      (2 * αSeq t) * ϕ (t + 1) (θ (t + 1) ω) ω
  have h5_all : ∀ ω : Ω, ∃ L₅ : ℝ,
      Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range (k + 1), t5 t ω) atTop (𝓝 L₅) := by
    intro ω
    have hI_anti : Antitone (fun t : ℕ ↦ stopInd θ θStar C t ω) := fun a b hab ↦ by
      dsimp only
      rw [stopInd_apply, stopInd_apply]
      by_cases hb : ((b + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
      · have ha : ((a + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω :=
          (Nat.cast_le.mpr (Nat.add_le_add_right hab 1)).trans hb
        rw [Set.indicator_of_mem hb, Set.indicator_of_mem ha]
      · by_cases ha : ((a + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
        · rw [Set.indicator_of_notMem hb, Set.indicator_of_mem ha]; exact zero_le_one
        · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem ha]
    by_cases hex : ∃ t₀ : ℕ, stopInd θ θStar C t₀ ω ≠ stopInd θ θStar C (t₀ + 1) ω
    · obtain ⟨t₀, ht₀⟩ := hex
      have hI_t01 : stopInd θ θStar C (t₀ + 1) ω = 0 := by
        simp only [stopInd_apply] at ht₀ ⊢
        by_cases h1 : ((t₀ + 1 + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
        · have h0 : ((t₀ + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω :=
            (Nat.cast_le.mpr (Nat.le_succ (t₀ + 1))).trans h1
          rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1] at ht₀
          exact False.elim (ht₀ rfl)
        · exact Set.indicator_of_notMem h1 _
      have hzero_after : ∀ t > t₀, t5 t ω = 0 := fun t ht ↦ by
        have hle1 : stopInd θ θStar C t ω ≤ 0 := hI_t01 ▸ hI_anti (by omega)
        have hnn1 : 0 ≤ stopInd θ θStar C t ω := by
          rw [stopInd_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hnn2 : 0 ≤ stopInd θ θStar C (t + 1) ω := by
          rw [stopInd_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hle2 : stopInd θ θStar C (t + 1) ω ≤ stopInd θ θStar C t ω :=
          hI_anti (Nat.le_succ t)
        have hsub0 : stopInd θ θStar C t ω - stopInd θ θStar C (t + 1) ω = 0 := by linarith
        dsimp [t5]; rw [hsub0, zero_mul, zero_mul]
      refine ⟨∑ t ∈ Finset.range (t₀ + 1), t5 t ω, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop t₀] with k hk
      exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hk 1)) fun t _ hnot ↦
        hzero_after t (by simp only [Finset.mem_range, not_lt] at hnot; omega)
    · push Not at hex
      refine ⟨0, tendsto_const_nhds.congr fun k ↦ ?_⟩
      symm; refine Finset.sum_eq_zero fun t _ ↦ ?_
      dsimp [t5]; rw [sub_eq_zero.mpr (hex t), zero_mul, zero_mul]
  have hstopped : ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range (k + 1),
      Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ dyadicStoppingTime θ θStar n ω'}
        (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω) atTop (𝓝 L) := by
    filter_upwards [h1_ae, h2_ae, h3_ae, h4_ae] with ω ⟨L₁, hL₁⟩ h2ω h3ω h4ω
    obtain ⟨L₅, hL₅⟩ := h5_all ω
    have ht2 := h2ω.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have ht4 := h4ω.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have ht3 : Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range (k + 1), (ψ t ω - ψ (t + 1) ω))
        atTop (𝓝 (ψ 0 ω - 0)) :=
      (tendsto_const_nhds.sub h3ω).congr fun k ↦ by
        rw [Finset.sum_range_sub']
    refine ⟨L₁ + ∑' t, t2 t ω + (ψ 0 ω - 0) + ∑' t, t4 t ω - L₅, ?_⟩
    refine (((hL₁.add ht2).add ht3).add ht4 |>.sub hL₅).congr fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hind : Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ dyadicStoppingTime θ θStar n ω'}
        (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω =
        stopInd θ θStar C t ω * (2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫) := by
      simp [stopInd_apply, dyadicStoppingTime_apply, C, Set.indicator_apply]
    rw [hind]; dsimp [md, t2, ψ, t4, t5]; ring
  refine ⟨hstopped, hstopped.mono fun ω ⟨L, hL⟩ htop ↦ ⟨L, hL.congr fun k ↦ ?_⟩⟩
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmem : ((t + 1 : ℕ) : ℕ∞) ≤ dyadicStoppingTime θ θStar n ω := by rw [htop]; exact le_top
  exact Set.indicator_of_mem hmem _

end StoppedNoiseASConv

end Papers.arxiv_2601_00151
