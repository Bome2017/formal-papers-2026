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
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Maximal $L^2$ Noise Tail Bound (Lemma 3, Appendix B)

Formalizes Lemma 3 (`\label{L2_bound_lemma}`) of Section 2.1 and Appendix B of
`arXiv:2601.00151v1`: maximal $L^2$ tail bound for stopped linear stochastic approximation
inner-product noise sums, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 2.1
  (`\label{L2_bound_lemma}`) and Appendix B (`\label{L2_bound_lemma_proof}`).

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

section NonMarkovMaximalL2Noise

/-- Maximal $L^2$ tail inequality for inner-stopped noise sums
$\sup_{k \in \mathbb{N}} \left(\sum_{t=n}^k \mathbf{1}_{\{t+1 \le \sigma(C)\}}
2\alpha_t \langle \theta_t - \theta^*, M_t \rangle\right)^2$. -/
theorem l2_bound_stopped_sum_lemma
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
    (θStar : EuclideanSpace ℝ (Fin d)) :
    let θ := linearSAIter A_fn b_fn αSeq θ₀ Z
    let M := saNoiseTerm π A_fn b_fn θ Z
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ), 0 ≤ C → ∀ n : ℕ,
      ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal
        ((∑ t ∈ Finset.Icc n k,
          Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'}
            (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω) ^ 2)) ∂P ≤
        ENNReal.ofReal (K * (1 + C ^ 2) * ∑' t : ℕ, αSeq (n + t) ^ 2) := by
  intro θ M
  let ϕ := poissonPot P ℱ π A_fn b_fn Z θStar
  let md := fun C t ω ↦ stopInd θ θStar C t ω * (2 * αSeq t) *
    (⟪θ t ω - θStar, M t ω⟫ + ϕ (t + 1) (θ t ω) ω - ϕ t (θ t ω) ω)
  obtain ⟨M_sq, hM0, hcore⟩ := poisson_decomp_core hErg hZ_meas hθ₀_meas hα_nn hα_anti θStar
  let S_α : ℝ := ∑' t : ℕ, αSeq t ^ 2
  have hSα0 : 0 ≤ S_α := tsum_nonneg fun _ ↦ sq_nonneg _
  let K : ℝ := 5 * (28 + 4 * S_α) * M_sq
  refine ⟨K, by dsimp [K]; positivity, fun C hC0 n ↦ ?_⟩
  obtain ⟨hmd, hmd_L2, hmd_int, hm1, hm2, hm3, hi1, hi2, hi3, hb1, hb2, hb3⟩ := hcore C hC0
  let tailSq : ℝ := ∑' j : ℕ, αSeq (n + j) ^ 2
  have htail_sum : Summable (fun j : ℕ ↦ αSeq (n + j) ^ 2) :=
    hα_sq.comp_injective (add_right_injective n)
  have htail_nn : 0 ≤ tailSq := tsum_nonneg fun _ ↦ sq_nonneg _
  have hαn_le_tail : αSeq n ^ 2 ≤ tailSq := by
    simpa using htail_sum.le_tsum 0 fun _ _ ↦ sq_nonneg _
  have htail_le_Sα : tailSq ≤ S_α := by
    have hshift : S_α = (∑ t ∈ Finset.range n, αSeq t ^ 2) + tailSq := by
      simpa [S_α, tailSq, add_comm n] using (hα_sq.sum_add_tsum_nat_add n).symm
    linarith [Finset.sum_nonneg (s := Finset.range n) fun t _ ↦ sq_nonneg (αSeq t)]
  let S₁ : ℕ → Ω → ℝ := fun k ω ↦ ∑ t ∈ Finset.Icc n k, md C t ω
  let S₂ : ℕ → Ω → ℝ := fun k ω ↦ ∑ t ∈ Finset.Icc n k,
    stopInd θ θStar C t ω * (2 * αSeq t) * (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)
  let ψ : ℕ → Ω → ℝ := fun t ω ↦ stopInd θ θStar C t ω * (2 * αSeq t) * ϕ t (θ t ω) ω
  let S₃ : ℕ → Ω → ℝ := fun k ω ↦ ∑ t ∈ Finset.Icc n k, (ψ t ω - ψ (t + 1) ω)
  let S₄ : ℕ → Ω → ℝ := fun k ω ↦ ∑ t ∈ Finset.Icc n k,
    stopInd θ θStar C (t + 1) ω * (2 * (αSeq (t + 1) - αSeq t)) * ϕ (t + 1) (θ (t + 1) ω) ω
  let S₅ : ℕ → Ω → ℝ := fun k ω ↦ ∑ t ∈ Finset.Icc n k,
    (stopInd θ θStar C t ω - stopInd θ θStar C (t + 1) ω) *
      (2 * αSeq t) * ϕ (t + 1) (θ (t + 1) ω) ω
  have hpt_5 : ∀ (k : ℕ) (ω : Ω),
      ENNReal.ofReal ((∑ t ∈ Finset.Icc n k,
        Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'}
          (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω) ^ 2) ≤
      5 * ENNReal.ofReal ((S₁ k ω) ^ 2) + 5 * ENNReal.ofReal ((S₂ k ω) ^ 2) +
        5 * ENNReal.ofReal ((S₃ k ω) ^ 2) + 5 * ENNReal.ofReal ((S₄ k ω) ^ 2) +
        5 * ENNReal.ofReal ((S₅ k ω) ^ 2) := by
    intro k ω
    have hsum_eq : (∑ t ∈ Finset.Icc n k,
        Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'}
          (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω) =
        S₁ k ω + S₂ k ω + S₃ k ω + S₄ k ω - S₅ k ω := by
      dsimp [S₁, S₂, S₃, S₄, S₅, ψ, md]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hind : Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'}
          (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω =
          stopInd θ θStar C t ω * (2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫) := by
        simp [stopInd_apply, Set.indicator_apply]
      rw [hind]; ring
    have hcs5 : (S₁ k ω + S₂ k ω + S₃ k ω + S₄ k ω - S₅ k ω) ^ 2 ≤
        5 * (S₁ k ω) ^ 2 + 5 * (S₂ k ω) ^ 2 + 5 * (S₃ k ω) ^ 2 +
          5 * (S₄ k ω) ^ 2 + 5 * (S₅ k ω) ^ 2 := by
      nlinarith [sq_nonneg (S₁ k ω - S₂ k ω), sq_nonneg (S₁ k ω - S₃ k ω),
        sq_nonneg (S₁ k ω - S₄ k ω), sq_nonneg (S₁ k ω + S₅ k ω),
        sq_nonneg (S₂ k ω - S₃ k ω), sq_nonneg (S₂ k ω - S₄ k ω),
        sq_nonneg (S₂ k ω + S₅ k ω), sq_nonneg (S₃ k ω - S₄ k ω),
        sq_nonneg (S₃ k ω + S₅ k ω), sq_nonneg (S₄ k ω + S₅ k ω)]
    rw [hsum_eq]
    refine (ENNReal.ofReal_le_ofReal hcs5).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  have hb_S1 : ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal ((S₁ k ω) ^ 2)) ∂P ≤
      ENNReal.ofReal (4 * M_sq * (1 + C ^ 2) * tailSq) := by
    let dn : ℕ → Ω → ℝ := fun t ω ↦ (if n ≤ t then (1 : ℝ) else 0) • md C t ω
    have hdn : IsMartingaleDifference dn ℱ P :=
      hmd.smul_deterministic fun t ↦ if n ≤ t then 1 else 0
    have hdn_L2 : ∀ t : ℕ, MemLp (dn t) 2 P := fun t ↦ by
      change MemLp ((if n ≤ t then (1 : ℝ) else 0) • md C t) 2 P
      exact (hmd_L2 t).const_smul _
    have hmart : Martingale (martingaleSum dn) ℱ P := hdn.martingale_martingaleSum
    let ps : ℕ → Ω → ℝ := fun N ω ↦
      partialSups (fun m ω' ↦ ‖martingaleSum dn m ω'‖) N ω
    have hdn_ms_L2 : ∀ m : ℕ, MemLp (martingaleSum dn m) 2 P := fun m ↦ by
      induction m with
      | zero =>
        have h0 : martingaleSum dn 0 = 0 := funext fun ω ↦ martingaleSum_zero dn ω
        rw [h0]; exact MemLp.zero
      | succ r ihr =>
        have hr : martingaleSum dn (r + 1) = martingaleSum dn r + dn r :=
          funext fun ω ↦ martingaleSum_succ dn r ω
        rw [hr]; exact ihr.add (hdn_L2 r)
    have hm_meas : ∀ m : ℕ, Measurable (fun ω ↦ ‖martingaleSum dn m ω‖) := fun m ↦
      ((hmart.stronglyMeasurable m).mono (ℱ.le m)).norm.measurable
    have hps_m : ∀ m : ℕ, Measurable (ps m) := fun m ↦ by
      induction m with
      | zero => simp [ps, partialSups_zero]
      | succ r ihr =>
        have : ps (r + 1) = fun ω ↦ max (ps r ω) ‖martingaleSum dn (r + 1) ω‖ := by
          ext ω; simp [ps]
        rw [this]; exact ihr.max (hm_meas (r + 1))
    have hps_N : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal ((ps N ω) ^ 2) ∂P ≤
        ENNReal.ofReal (4 * M_sq * (1 + C ^ 2) * tailSq) := fun N ↦ by
      have hdoob := hmart.integral_sq_partialSups_norm_le N (hdn_ms_L2 N)
      have hsum_var : ∫ ω, ‖martingaleSum dn N ω‖ ^ 2 ∂P ≤
          M_sq * (1 + C ^ 2) * tailSq := by
        rw [hdn.integral_norm_martingaleSum_sq_eq hdn_L2 N]
        have hle_sum : ∑ t ∈ Finset.range N, ∫ ω, ‖dn t ω‖ ^ 2 ∂P ≤
            ∑ j ∈ Finset.range N, M_sq * (1 + C ^ 2) * αSeq (n + j) ^ 2 := by
          rcases le_or_gt N n with hNn | hnN
          · refine (Finset.sum_eq_zero fun t ht ↦ ?_).trans_le
              (Finset.sum_nonneg fun _ _ ↦ by positivity)
            have hlt : ¬ n ≤ t := not_le.mpr ((Finset.mem_range.mp ht).trans_le hNn)
            simp [dn, hlt]
          · rw [← Finset.sum_range_add_sum_Ico _ hnN.le]
            have h0 : ∑ t ∈ Finset.range n, ∫ ω, ‖dn t ω‖ ^ 2 ∂P = 0 :=
              Finset.sum_eq_zero fun t ht ↦ by
                simp [dn, not_le.mpr (Finset.mem_range.mp ht)]
            rw [h0, zero_add]
            have hreindex : ∑ t ∈ Finset.Ico n N, ∫ ω, ‖dn t ω‖ ^ 2 ∂P =
                ∑ j ∈ Finset.range (N - n), ∫ ω, ‖dn (n + j) ω‖ ^ 2 ∂P := by
              rw [Finset.sum_Ico_eq_sum_range]
            rw [hreindex]
            refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N n))
                fun _ _ _ ↦ by positivity)
            have heq_sq : (fun ω ↦ ‖dn (n + j) ω‖ ^ 2) = fun ω ↦ (md C (n + j) ω) ^ 2 := by
              ext ω
              have hn : n ≤ n + j := Nat.le_add_right n j
              simp [dn, hn, Real.norm_eq_abs, sq_abs]
            rw [heq_sq]
            exact hmd_int (n + j)
        exact hle_sum.trans (((htail_sum.mul_left _).sum_le_tsum (Finset.range N)
          fun _ _ ↦ by positivity).trans_eq tsum_mul_left)
      have hps_L2 : Integrable (fun ω ↦ (ps N ω) ^ 2) P := by
        have hle_sum_sq : ∀ (k : ℕ) (ω : Ω), (ps k ω) ^ 2 ≤
            ∑ m ∈ Finset.range (k + 1), ‖martingaleSum dn m ω‖ ^ 2 := fun k ω ↦ by
          induction k with
          | zero => simp [ps, partialSups_zero]
          | succ r ihr =>
            have hmax : ps (r + 1) ω = max (ps r ω) ‖martingaleSum dn (r + 1) ω‖ := by
              simp [ps]
            rw [hmax, Finset.sum_range_succ]
            rcases max_cases (ps r ω) ‖martingaleSum dn (r + 1) ω‖ with ⟨h1, _⟩ | ⟨h2, _⟩
            · rw [h1]; exact ihr.trans (le_add_of_nonneg_right (sq_nonneg _))
            · rw [h2]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        exact (integrable_finsetSum (Finset.range (N + 1)) fun m _ ↦
          (hdn_ms_L2 m).integrable_sq).mono' ((hps_m N).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ps N ω))]
            simpa only [Real.norm_eq_abs, sq_abs] using hle_sum_sq N ω)
      rw [← ofReal_integral_eq_lintegral_ofReal hps_L2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hdoob, hsum_var])
    have hS1_le_ps : ∀ (k : ℕ) (ω : Ω),
        ENNReal.ofReal ((S₁ k ω) ^ 2) ≤ ⨆ N : ℕ, ENNReal.ofReal ((ps N ω) ^ 2) := by
      intro k ω
      rcases lt_or_ge k n with hkn | hnk
      · have h0 : S₁ k ω = 0 := by simp [S₁, Finset.Icc_eq_empty (not_le.mpr hkn)]
        rw [h0, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        exact zero_le
      · refine le_iSup_of_le (k + 1) (ENNReal.ofReal_le_ofReal ?_)
        have hS1_eq : S₁ k ω = martingaleSum dn (k + 1) ω := by
          rw [martingaleSum_def, ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hnk)]
          have h0 : ∑ t ∈ Finset.range n, dn t ω = 0 :=
            Finset.sum_eq_zero fun t ht ↦ by simp [dn, not_le.mpr (Finset.mem_range.mp ht)]
          rw [h0, zero_add]
          change _ = ∑ t ∈ Finset.Ico n (Order.succ k), dn t ω
          rw [Finset.Ico_succ_right_eq_Icc]
          exact Finset.sum_congr rfl fun t ht ↦ by
            simp [dn, (Finset.mem_Icc.mp ht).1]
        have hle_ps : |S₁ k ω| ≤ ps (k + 1) ω := by
          rw [hS1_eq, ← Real.norm_eq_abs]
          exact le_partialSups_of_le (fun m ω' ↦ ‖martingaleSum dn m ω'‖) (le_refl (k + 1)) ω
        rw [← sq_abs (S₁ k ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle_ps 2
    have hps_mono : ∀ ω, Monotone (fun N : ℕ ↦ ENNReal.ofReal ((ps N ω) ^ 2)) := fun ω a b hab ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        ((norm_nonneg (martingaleSum dn 0 ω)).trans
          (le_partialSups_of_le (fun m ω' ↦ ‖martingaleSum dn m ω'‖) (Nat.zero_le a) ω))
        ((partialSups (fun m ω' ↦ ‖martingaleSum dn m ω'‖)).monotone hab ω) 2)
    have hps_meas : ∀ N : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal ((ps N ω) ^ 2)) P := fun N ↦
      ((hps_m N).pow_const 2).ennreal_ofReal.aemeasurable
    refine (lintegral_mono fun ω ↦ iSup_le fun k ↦ hS1_le_ps k ω).trans ?_
    rw [lintegral_iSup' hps_meas (ae_of_all _ hps_mono)]
    exact iSup_le hps_N
  have hb_S2 : ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal ((S₂ k ω) ^ 2)) ∂P ≤
      ENNReal.ofReal (4 * S_α * M_sq * (1 + C ^ 2) * tailSq) := by
    let Δ : ℕ → Ω → ℝ := fun t ω ↦
      stopInd θ θStar C t ω * (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)
    have hpt : ∀ (k : ℕ) (ω : Ω), ENNReal.ofReal ((S₂ k ω) ^ 2) ≤
        ENNReal.ofReal (4 * tailSq) * ∑' j : ℕ, ENNReal.ofReal ((Δ (n + j) ω) ^ 2) := by
      intro k ω
      have hcs : (S₂ k ω) ^ 2 ≤
          (∑ t ∈ Finset.Icc n k, (2 * αSeq t) ^ 2) * ∑ t ∈ Finset.Icc n k, (Δ t ω) ^ 2 := by
        simpa [S₂, Δ, mul_comm, mul_left_comm, mul_assoc] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc n k) (fun t ↦ 2 * αSeq t) (fun t ↦ Δ t ω)
      rcases lt_or_ge k n with hkn | hnk
      · simp [S₂, Finset.Icc_eq_empty (not_le.mpr hkn)]
      · have hreindex : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.Icc n k, f t =
            ∑ j ∈ Finset.range (k + 1 - n), f (n + j) := fun f ↦ by
          rw [← Finset.Ico_succ_right_eq_Icc]
          simpa [add_comm n] using Finset.sum_Ico_eq_sum_range f n (k + 1)
        have h1 : ∑ t ∈ Finset.Icc n k, (2 * αSeq t) ^ 2 ≤ 4 * tailSq := by
          rw [hreindex]
          have heq : ∑ j ∈ Finset.range (k + 1 - n), (2 * αSeq (n + j)) ^ 2 =
              4 * ∑ j ∈ Finset.range (k + 1 - n), αSeq (n + j) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left
            (htail_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (by positivity)
        have h2 : ENNReal.ofReal (∑ t ∈ Finset.Icc n k, (Δ t ω) ^ 2) ≤
            ∑' j : ℕ, ENNReal.ofReal ((Δ (n + j) ω) ^ 2) := by
          rw [hreindex, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          exact sum_le_tsum _
        refine (ENNReal.ofReal_le_ofReal (hcs.trans
          (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))).trans ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_right h2 _
    refine (lintegral_mono fun ω ↦ iSup_le fun k ↦ hpt k ω).trans ?_
    rw [lintegral_const_mul _ (Measurable.tsum fun j ↦ ((hm3 (n + j)).pow_const 2).ennreal_ofReal),
      lintegral_tsum fun j ↦ ((hm3 (n + j)).pow_const 2).ennreal_ofReal.aemeasurable]
    have htsum_le : (∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal ((Δ (n + j) ω) ^ 2) ∂P) ≤
        ENNReal.ofReal (M_sq * (1 + C ^ 2) * tailSq) := by
      rw [show M_sq * (1 + C ^ 2) * tailSq = ∑' j : ℕ, M_sq * (1 + C ^ 2) * αSeq (n + j) ^ 2 from
        tsum_mul_left.symm,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (htail_sum.mul_left _)]
      refine tsum_le_tsum fun j ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hi3 (n + j)) (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hb3 (n + j))
    refine (mul_le_mul_right htsum_le _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left htail_le_Sα
      (show 0 ≤ 4 * M_sq * (1 + C ^ 2) * tailSq by positivity)
    linarith
  have hb_S3 : ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal ((S₃ k ω) ^ 2)) ∂P ≤
      ENNReal.ofReal (16 * M_sq * (1 + C ^ 2) * tailSq) := by
    have hpt : ∀ (k : ℕ) (ω : Ω), ENNReal.ofReal ((S₃ k ω) ^ 2) ≤
        2 * ENNReal.ofReal ((ψ n ω) ^ 2) +
          2 * ∑' j : ℕ, ENNReal.ofReal ((ψ (n + j) ω) ^ 2) := by
      intro k ω
      rcases lt_or_ge k n with hkn | hnk
      · simp [S₃, Finset.Icc_eq_empty (not_le.mpr hkn)]
      · have htel : S₃ k ω = ψ n ω - ψ (k + 1) ω := sum_Icc_telescope hnk
        have hsq2 : (S₃ k ω) ^ 2 ≤ 2 * (ψ n ω) ^ 2 + 2 * (ψ (k + 1) ω) ^ 2 := by
          rw [htel]; nlinarith [sq_nonneg (ψ n ω + ψ (k + 1) ω)]
        have hk1 : ENNReal.ofReal ((ψ (k + 1) ω) ^ 2) ≤
            ∑' j : ℕ, ENNReal.ofReal ((ψ (n + j) ω) ^ 2) := by
          have hidx : k + 1 = n + (k + 1 - n) := by omega
          rw [hidx]
          exact le_tsum (f := fun j ↦ ENNReal.ofReal ((ψ (n + j) ω) ^ 2)) (k + 1 - n)
        refine (ENNReal.ofReal_le_ofReal hsq2).trans ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        exact add_le_add_right (mul_le_mul_right hk1 2) _
    have hψ_meas : ∀ s : ℕ, Measurable (fun ω ↦ (ψ s ω) ^ 2) := fun s ↦ by
      have : (fun ω ↦ (ψ s ω) ^ 2) =
          fun ω ↦ 4 * αSeq s ^ 2 * (stopInd θ θStar C s ω * ϕ s (θ s ω) ω) ^ 2 := by
        ext ω; dsimp [ψ]; ring
      rw [this]; exact measurable_const.mul ((hm1 s).pow_const 2)
    have hψ_lint : ∀ s : ℕ, ∫⁻ ω, ENNReal.ofReal ((ψ s ω) ^ 2) ∂P ≤
        ENNReal.ofReal (4 * M_sq * (1 + C ^ 2) * αSeq s ^ 2) := fun s ↦ by
      have heq : (fun ω ↦ (ψ s ω) ^ 2) =
          fun ω ↦ 4 * αSeq s ^ 2 * (stopInd θ θStar C s ω * ϕ s (θ s ω) ω) ^ 2 := by
        ext ω; dsimp [ψ]; ring
      change ∫⁻ ω, ENNReal.ofReal ((fun ω ↦ (ψ s ω) ^ 2) ω) ∂P ≤ _
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal ((hi1 s).const_mul _)
        (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (by
        have := mul_le_mul_of_nonneg_left (hb1 s) (show 0 ≤ 4 * αSeq s ^ 2 by positivity)
        linarith)
    refine (lintegral_mono fun ω ↦ iSup_le fun k ↦ hpt k ω).trans ?_
    rw [lintegral_add_left ((hψ_meas n).ennreal_ofReal.const_mul 2),
      lintegral_const_mul _ (hψ_meas n).ennreal_ofReal,
      lintegral_const_mul _ (Measurable.tsum fun j ↦ (hψ_meas (n + j)).ennreal_ofReal),
      lintegral_tsum fun j ↦ (hψ_meas (n + j)).ennreal_ofReal.aemeasurable]
    have htsum_ψ : (∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal ((ψ (n + j) ω) ^ 2) ∂P) ≤
        ENNReal.ofReal (4 * M_sq * (1 + C ^ 2) * tailSq) := by
      rw [show 4 * M_sq * (1 + C ^ 2) * tailSq =
          ∑' j : ℕ, 4 * M_sq * (1 + C ^ 2) * αSeq (n + j) ^ 2 from tsum_mul_left.symm,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (htail_sum.mul_left _)]
      exact tsum_le_tsum fun j ↦ hψ_lint (n + j)
    refine (add_le_add (mul_le_mul_right (hψ_lint n) 2) (mul_le_mul_right htsum_ψ 2)).trans ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hαn_le_tail (show 0 ≤ 8 * M_sq * (1 + C ^ 2) by positivity)
    linarith
  have hb_S4 : ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal ((S₄ k ω) ^ 2)) ∂P ≤
      ENNReal.ofReal (4 * M_sq * (1 + C ^ 2) * tailSq) := by
    let w : ℕ → ℝ := fun t ↦ αSeq t - αSeq (t + 1)
    have hw_nn : ∀ t : ℕ, 0 ≤ w t := fun t ↦ sub_nonneg.mpr (hα_anti (Nat.le_succ t))
    have hw_tail : Summable (fun j : ℕ ↦ w (n + j)) :=
      summable_of_sum_range_le (fun j ↦ hw_nn (n + j)) fun N ↦ by
        have htel : ∑ j ∈ Finset.range N, w (n + j) = αSeq n - αSeq (n + N) := by
          simpa [w, add_assoc] using Finset.sum_range_sub' (fun j ↦ αSeq (n + j)) N
        rw [htel]; linarith [hα_nn (n + N)]
    have hw_tsum_le : ∑' j : ℕ, w (n + j) ≤ αSeq n :=
      hw_tail.tsum_le_of_sum_range_le fun N ↦ by
        have htel : ∑ j ∈ Finset.range N, w (n + j) = αSeq n - αSeq (n + N) := by
          simpa [w, add_assoc] using Finset.sum_range_sub' (fun j ↦ αSeq (n + j)) N
        rw [htel]; linarith [hα_nn (n + N)]
    let X : ℕ → Ω → ℝ := fun t ω ↦ stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω
    have hpt : ∀ (k : ℕ) (ω : Ω), ENNReal.ofReal ((S₄ k ω) ^ 2) ≤
        ENNReal.ofReal (4 * αSeq n) *
          ∑' j : ℕ, ENNReal.ofReal (w (n + j) * (X (n + j) ω) ^ 2) := by
      intro k ω
      rcases lt_or_ge k n with hkn | hnk
      · simp [S₄, Finset.Icc_eq_empty (not_le.mpr hkn)]
      · have hS4_eq : S₄ k ω =
            ∑ t ∈ Finset.Icc n k, (-2 * √(w t)) * (√(w t) * X t ω) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp [X, w]
          have hsq := Real.mul_self_sqrt (hw_nn t)
          calc
            stopInd θ θStar C (t + 1) ω * (2 * (αSeq (t + 1) - αSeq t)) *
                ϕ (t + 1) (θ (t + 1) ω) ω
                = -2 * (αSeq t - αSeq (t + 1)) *
                    (stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω) := by ring
            _ = -2 * (√(αSeq t - αSeq (t + 1)) * √(αSeq t - αSeq (t + 1))) *
                    (stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω) := by rw [hsq]
            _ = -2 * √(αSeq t - αSeq (t + 1)) * (√(αSeq t - αSeq (t + 1)) *
                    (stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω)) := by ring
        have hcs : (S₄ k ω) ^ 2 ≤
            (∑ t ∈ Finset.Icc n k, 4 * w t) * ∑ t ∈ Finset.Icc n k, w t * (X t ω) ^ 2 := by
          rw [hS4_eq]
          refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc n k)
            (fun t ↦ -2 * √(w t)) (fun t ↦ √(w t) * X t ω)).trans_eq ?_
          congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ ?_
          · rw [mul_pow, Real.sq_sqrt (hw_nn t)]; ring
          · rw [mul_pow, Real.sq_sqrt (hw_nn t)]
        have h1 : ∑ t ∈ Finset.Icc n k, 4 * w t ≤ 4 * αSeq n := by
          rw [← Finset.mul_sum, show ∑ t ∈ Finset.Icc n k, w t = αSeq n - αSeq (k + 1) from
            sum_Icc_telescope hnk]
          linarith [hα_nn (k + 1)]
        have h2 : ENNReal.ofReal (∑ t ∈ Finset.Icc n k, w t * (X t ω) ^ 2) ≤
            ∑' j : ℕ, ENNReal.ofReal (w (n + j) * (X (n + j) ω) ^ 2) := by
          rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
            show ∑ t ∈ Finset.Ico n (k + 1), w t * (X t ω) ^ 2 =
              ∑ j ∈ Finset.range (k + 1 - n), w (n + j) * (X (n + j) ω) ^ 2 by
              simpa [add_comm n] using
                Finset.sum_Ico_eq_sum_range (fun t ↦ w t * (X t ω) ^ 2) n (k + 1),
            ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hw_nn _) (sq_nonneg _)]
          exact sum_le_tsum _
        refine (ENNReal.ofReal_le_ofReal (hcs.trans
          (mul_le_mul_of_nonneg_right h1
            (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw_nn t) (sq_nonneg _))))).trans ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (hα_nn n))]
        exact mul_le_mul_right h2 _
    have hX_meas : ∀ j : ℕ, Measurable (fun ω ↦ w (n + j) * (X (n + j) ω) ^ 2) := fun j ↦
      measurable_const.mul ((hm1 (n + j + 1)).pow_const 2)
    refine (lintegral_mono fun ω ↦ iSup_le fun k ↦ hpt k ω).trans ?_
    rw [lintegral_const_mul _ (Measurable.tsum fun j ↦ (hX_meas j).ennreal_ofReal),
      lintegral_tsum fun j ↦ (hX_meas j).ennreal_ofReal.aemeasurable]
    have htsum_X : (∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal (w (n + j) * (X (n + j) ω) ^ 2) ∂P) ≤
        ENNReal.ofReal (M_sq * (1 + C ^ 2) * αSeq n) := by
      have hle_j : ∀ j : ℕ, ∫⁻ ω, ENNReal.ofReal (w (n + j) * (X (n + j) ω) ^ 2) ∂P ≤
          ENNReal.ofReal (w (n + j) * (M_sq * (1 + C ^ 2))) := fun j ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hi1 (n + j + 1)).const_mul _)
          (ae_of_all _ fun _ ↦ mul_nonneg (hw_nn _) (sq_nonneg _)), integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb1 (n + j + 1)) (hw_nn _))
      refine (tsum_le_tsum hle_j).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hw_nn _) (by positivity))
        (hw_tail.mul_right _), tsum_mul_right]
      exact ENNReal.ofReal_le_ofReal (by
        have := mul_le_mul_of_nonneg_right hw_tsum_le (show 0 ≤ M_sq * (1 + C ^ 2) by positivity)
        linarith)
    refine (mul_le_mul_right htsum_X _).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hα_nn n))]
    exact ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_left hαn_le_tail (show 0 ≤ 4 * M_sq * (1 + C ^ 2) by positivity)
      linarith)
  have hb_S5 : ∫⁻ ω, (⨆ k : ℕ, ENNReal.ofReal ((S₅ k ω) ^ 2)) ∂P ≤
      ENNReal.ofReal (4 * M_sq * (1 + C ^ 2) * tailSq) := by
    let Y5 : ℕ → Ω → ℝ := fun t ω ↦
      2 * αSeq t * (stopInd θ θStar C t ω * ϕ (t + 1) (θ (t + 1) ω) ω)
    have hpt : ∀ (k : ℕ) (ω : Ω), ENNReal.ofReal ((S₅ k ω) ^ 2) ≤
        ∑' j : ℕ, ENNReal.ofReal ((Y5 (n + j) ω) ^ 2) := by
      intro k ω
      rcases lt_or_ge k n with hkn | hnk
      · simp [S₅, Finset.Icc_eq_empty (not_le.mpr hkn)]
      · let v : ℕ → ℝ := fun t ↦ stopInd θ θStar C t ω - stopInd θ θStar C (t + 1) ω
        have hv_nn : ∀ t : ℕ, 0 ≤ v t := fun t ↦ by
          dsimp [v]; rw [stopInd_apply, stopInd_apply]
          by_cases h1 : ((t + 1 + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
          · have h0 : ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω :=
              (Nat.cast_le.mpr (Nat.le_succ (t + 1))).trans h1
            rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1, sub_self]
          · by_cases h0 : ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
            · rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, sub_zero]; exact zero_le_one
            · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, sub_self]
        have hv_mul : ∀ t : ℕ, v t * stopInd θ θStar C t ω = v t := fun t ↦ by
          dsimp [v]; rw [stopInd_apply, stopInd_apply]
          by_cases h0 : ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
          · rw [Set.indicator_of_mem h0, mul_one]
          · have h1 : ¬ ((t + 1 + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω := fun h ↦
              h0 ((Nat.cast_le.mpr (Nat.le_succ (t + 1))).trans h)
            rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, sub_self, mul_zero]
        have hv_le1 : ∀ t : ℕ, v t ≤ 1 := fun t ↦ by
          have : stopInd θ θStar C t ω ≤ 1 := by
            rw [stopInd_apply]
            by_cases h : ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
            · rw [Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h]; exact zero_le_one
          have : 0 ≤ stopInd θ θStar C (t + 1) ω := by
            rw [stopInd_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          dsimp [v]; linarith
        have hS5_eq : S₅ k ω = ∑ t ∈ Finset.Icc n k, √(v t) * (√(v t) * Y5 t ω) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp [Y5]
          calc
            (stopInd θ θStar C t ω - stopInd θ θStar C (t + 1) ω) * (2 * αSeq t) *
                ϕ (t + 1) (θ (t + 1) ω) ω
                = v t * (2 * αSeq t) * ϕ (t + 1) (θ (t + 1) ω) ω := by rfl
            _ = (v t * stopInd θ θStar C t ω) * (2 * αSeq t) * ϕ (t + 1) (θ (t + 1) ω) ω := by
                  rw [hv_mul t]
            _ = (√(v t) * √(v t)) *
                  (2 * αSeq t * (stopInd θ θStar C t ω * ϕ (t + 1) (θ (t + 1) ω) ω)) := by
                  rw [Real.mul_self_sqrt (hv_nn t)]; ring
            _ = √(v t) * (√(v t) *
                  (2 * αSeq t * (stopInd θ θStar C t ω * ϕ (t + 1) (θ (t + 1) ω) ω))) := by ring
        have hcs : (S₅ k ω) ^ 2 ≤
            (∑ t ∈ Finset.Icc n k, v t) * ∑ t ∈ Finset.Icc n k, v t * (Y5 t ω) ^ 2 := by
          rw [hS5_eq]
          refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc n k)
            (fun t ↦ √(v t)) (fun t ↦ √(v t) * Y5 t ω)).trans_eq ?_
          congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ ?_
          · exact Real.sq_sqrt (hv_nn t)
          · rw [mul_pow, Real.sq_sqrt (hv_nn t)]
        have hv_sum : ∑ t ∈ Finset.Icc n k, v t ≤ 1 := by
          rw [show ∑ t ∈ Finset.Icc n k, v t =
              stopInd θ θStar C n ω - stopInd θ θStar C (k + 1) ω from sum_Icc_telescope hnk]
          have h1 : stopInd θ θStar C n ω ≤ 1 := by
            rw [stopInd_apply]
            by_cases h : ((n + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
            · rw [Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h]; exact zero_le_one
          have h2 : 0 ≤ stopInd θ θStar C (k + 1) ω := by
            rw [stopInd_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          linarith
        have hle_sum : (S₅ k ω) ^ 2 ≤ ∑ t ∈ Finset.Icc n k, (Y5 t ω) ^ 2 :=
          hcs.trans ((mul_le_of_le_one_left
            (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hv_nn t) (sq_nonneg _)) hv_sum).trans
            (Finset.sum_le_sum fun t _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hv_le1 t)))
        refine (ENNReal.ofReal_le_ofReal hle_sum).trans ?_
        rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
          show ∑ t ∈ Finset.Ico n (k + 1), (Y5 t ω) ^ 2 =
            ∑ j ∈ Finset.range (k + 1 - n), (Y5 (n + j) ω) ^ 2 by
            simpa [add_comm n] using
              Finset.sum_Ico_eq_sum_range (fun t ↦ (Y5 t ω) ^ 2) n (k + 1),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        exact sum_le_tsum _
    have hY5_meas : ∀ j : ℕ, Measurable (fun ω ↦ (Y5 (n + j) ω) ^ 2) := fun j ↦ by
      have : (fun ω ↦ (Y5 (n + j) ω) ^ 2) = fun ω ↦ 4 * αSeq (n + j) ^ 2 *
          (stopInd θ θStar C (n + j) ω * ϕ (n + j + 1) (θ (n + j + 1) ω) ω) ^ 2 := by
        ext ω; dsimp [Y5]; ring
      rw [this]; exact measurable_const.mul ((hm2 (n + j)).pow_const 2)
    refine (lintegral_mono fun ω ↦ iSup_le fun k ↦ hpt k ω).trans ?_
    rw [lintegral_tsum fun j ↦ (hY5_meas j).ennreal_ofReal.aemeasurable,
      show 4 * M_sq * (1 + C ^ 2) * tailSq =
        ∑' j : ℕ, 4 * M_sq * (1 + C ^ 2) * αSeq (n + j) ^ 2 from tsum_mul_left.symm,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (htail_sum.mul_left _)]
    refine tsum_le_tsum fun j ↦ ?_
    have heq : (fun ω ↦ (Y5 (n + j) ω) ^ 2) = fun ω ↦ 4 * αSeq (n + j) ^ 2 *
        (stopInd θ θStar C (n + j) ω * ϕ (n + j + 1) (θ (n + j + 1) ω) ω) ^ 2 := by
      ext ω; dsimp [Y5]; ring
    change ∫⁻ a, ENNReal.ofReal ((fun ω ↦ (Y5 (n + j) ω) ^ 2) a) ∂P ≤ _
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal ((hi2 (n + j)).const_mul _)
      (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_left (hb2 (n + j))
        (show 0 ≤ 4 * αSeq (n + j) ^ 2 by positivity)
      linarith)
  have hSup_meas : ∀ F : ℕ → Ω → ℝ, (∀ k, Measurable (F k)) →
      Measurable (fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal ((F k ω) ^ 2)) :=
    fun F hF ↦ Measurable.iSup fun k ↦ ((hF k).pow_const 2).ennreal_ofReal
  have hS1_m : ∀ k, Measurable (S₁ k) := fun k ↦
    Finset.measurable_sum _ fun t _ ↦
      ((hmd.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).measurable
  have hS2_m : ∀ k, Measurable (S₂ k) := fun k ↦
    Finset.measurable_sum _ fun t _ ↦ by
      have heq : (fun ω ↦ stopInd θ θStar C t ω * (ϕ (t + 1) (θ (t + 1) ω) ω -
          ϕ (t + 1) (θ t ω) ω) * (2 * αSeq t)) =
          fun ω ↦ stopInd θ θStar C t ω * (2 * αSeq t) *
            (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω) := by ext; ring
      exact heq ▸ (hm3 t).mul_const (2 * αSeq t)
  have hS3_m : ∀ k, Measurable (S₃ k) := fun k ↦
    Finset.measurable_sum _ fun t _ ↦ by
      have heq1 : (fun ω ↦ stopInd θ θStar C t ω * ϕ t (θ t ω) ω * (2 * αSeq t)) = ψ t := by
        ext; dsimp [ψ]; ring
      have heq2 : (fun ω ↦ stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω *
          (2 * αSeq (t + 1))) = ψ (t + 1) := by ext; dsimp [ψ]; ring
      exact (heq1 ▸ (hm1 t).mul_const (2 * αSeq t)).sub
        (heq2 ▸ (hm1 (t + 1)).mul_const (2 * αSeq (t + 1)))
  have hS4_m : ∀ k, Measurable (S₄ k) := fun k ↦
    Finset.measurable_sum _ fun t _ ↦ by
      have heq : (fun ω ↦ stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω *
          (2 * (αSeq (t + 1) - αSeq t))) =
          fun ω ↦ stopInd θ θStar C (t + 1) ω * (2 * (αSeq (t + 1) - αSeq t)) *
            ϕ (t + 1) (θ (t + 1) ω) ω := by ext; ring
      exact heq ▸ (hm1 (t + 1)).mul_const (2 * (αSeq (t + 1) - αSeq t))
  have hS5_m : ∀ k, Measurable (S₅ k) := fun k ↦
    Finset.measurable_sum _ fun t _ ↦ by
      have heq : (fun ω ↦ (stopInd θ θStar C t ω - stopInd θ θStar C (t + 1) ω) *
          (2 * αSeq t) * ϕ (t + 1) (θ (t + 1) ω) ω) = fun ω ↦ (2 * αSeq t) *
          (stopInd θ θStar C t ω * ϕ (t + 1) (θ (t + 1) ω) ω -
            stopInd θ θStar C (t + 1) ω * ϕ (t + 1) (θ (t + 1) ω) ω) := by ext; ring
      rw [heq]; exact measurable_const.mul ((hm2 t).sub (hm1 (t + 1)))
  have hpt_sup : ∀ ω, (⨆ k : ℕ, ENNReal.ofReal
      ((∑ t ∈ Finset.Icc n k,
        Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'}
          (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω) ^ 2)) ≤
      5 * (⨆ k, ENNReal.ofReal ((S₁ k ω) ^ 2)) + 5 * (⨆ k, ENNReal.ofReal ((S₂ k ω) ^ 2)) +
        5 * (⨆ k, ENNReal.ofReal ((S₃ k ω) ^ 2)) + 5 * (⨆ k, ENNReal.ofReal ((S₄ k ω) ^ 2)) +
        5 * (⨆ k, ENNReal.ofReal ((S₅ k ω) ^ 2)) := fun ω ↦
    iSup_le fun k ↦ (hpt_5 k ω).trans (add_le_add
      (add_le_add (add_le_add (add_le_add
        (mul_le_mul_right (le_iSup (fun m ↦ ENNReal.ofReal ((S₁ m ω) ^ 2)) k) 5)
        (mul_le_mul_right (le_iSup (fun m ↦ ENNReal.ofReal ((S₂ m ω) ^ 2)) k) 5))
        (mul_le_mul_right (le_iSup (fun m ↦ ENNReal.ofReal ((S₃ m ω) ^ 2)) k) 5))
        (mul_le_mul_right (le_iSup (fun m ↦ ENNReal.ofReal ((S₄ m ω) ^ 2)) k) 5))
        (mul_le_mul_right (le_iSup (fun m ↦ ENNReal.ofReal ((S₅ m ω) ^ 2)) k) 5))
  refine (lintegral_mono hpt_sup).trans ?_
  have m1 := (hSup_meas S₁ hS1_m).const_mul 5
  have m2 := (hSup_meas S₂ hS2_m).const_mul 5
  have m3 := (hSup_meas S₃ hS3_m).const_mul 5
  have m4 := (hSup_meas S₄ hS4_m).const_mul 5
  have hint12 : ∫⁻ ω, (5 * (⨆ k, ENNReal.ofReal ((S₁ k ω) ^ 2)) +
      5 * (⨆ k, ENNReal.ofReal ((S₂ k ω) ^ 2))) ∂P =
      ∫⁻ ω, 5 * (⨆ k, ENNReal.ofReal ((S₁ k ω) ^ 2)) ∂P +
      ∫⁻ ω, 5 * (⨆ k, ENNReal.ofReal ((S₂ k ω) ^ 2)) ∂P :=
    lintegral_add_left m1 _
  have hint123 : ∫⁻ ω, ((5 * (⨆ k, ENNReal.ofReal ((S₁ k ω) ^ 2)) +
      5 * (⨆ k, ENNReal.ofReal ((S₂ k ω) ^ 2))) +
      5 * (⨆ k, ENNReal.ofReal ((S₃ k ω) ^ 2))) ∂P =
      ∫⁻ ω, (5 * (⨆ k, ENNReal.ofReal ((S₁ k ω) ^ 2)) +
        5 * (⨆ k, ENNReal.ofReal ((S₂ k ω) ^ 2))) ∂P +
      ∫⁻ ω, 5 * (⨆ k, ENNReal.ofReal ((S₃ k ω) ^ 2)) ∂P :=
    lintegral_add_left (m1.add m2) _
  have hint1234 : ∫⁻ ω, (((5 * (⨆ k, ENNReal.ofReal ((S₁ k ω) ^ 2)) +
      5 * (⨆ k, ENNReal.ofReal ((S₂ k ω) ^ 2))) +
      5 * (⨆ k, ENNReal.ofReal ((S₃ k ω) ^ 2))) +
      5 * (⨆ k, ENNReal.ofReal ((S₄ k ω) ^ 2))) ∂P =
      ∫⁻ ω, ((5 * (⨆ k, ENNReal.ofReal ((S₁ k ω) ^ 2)) +
        5 * (⨆ k, ENNReal.ofReal ((S₂ k ω) ^ 2))) +
        5 * (⨆ k, ENNReal.ofReal ((S₃ k ω) ^ 2))) ∂P +
      ∫⁻ ω, 5 * (⨆ k, ENNReal.ofReal ((S₄ k ω) ^ 2)) ∂P :=
    lintegral_add_left ((m1.add m2).add m3) _
  have hint12345 : ∫⁻ ω, ((((5 * (⨆ k, ENNReal.ofReal ((S₁ k ω) ^ 2)) +
      5 * (⨆ k, ENNReal.ofReal ((S₂ k ω) ^ 2))) +
      5 * (⨆ k, ENNReal.ofReal ((S₃ k ω) ^ 2))) +
      5 * (⨆ k, ENNReal.ofReal ((S₄ k ω) ^ 2))) +
      5 * (⨆ k, ENNReal.ofReal ((S₅ k ω) ^ 2))) ∂P =
      ∫⁻ ω, (((5 * (⨆ k, ENNReal.ofReal ((S₁ k ω) ^ 2)) +
        5 * (⨆ k, ENNReal.ofReal ((S₂ k ω) ^ 2))) +
        5 * (⨆ k, ENNReal.ofReal ((S₃ k ω) ^ 2))) +
        5 * (⨆ k, ENNReal.ofReal ((S₄ k ω) ^ 2))) ∂P +
      ∫⁻ ω, 5 * (⨆ k, ENNReal.ofReal ((S₅ k ω) ^ 2)) ∂P :=
    lintegral_add_left (((m1.add m2).add m3).add m4) _
  rw [hint12345, hint1234, hint123, hint12,
    lintegral_const_mul _ (hSup_meas S₁ hS1_m),
    lintegral_const_mul _ (hSup_meas S₂ hS2_m), lintegral_const_mul _ (hSup_meas S₃ hS3_m),
    lintegral_const_mul _ (hSup_meas S₄ hS4_m), lintegral_const_mul _ (hSup_meas S₅ hS5_m)]
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_right hb_S1 5) (mul_le_mul_right hb_S2 5))
    (mul_le_mul_right hb_S3 5)) (mul_le_mul_right hb_S4 5))
    (mul_le_mul_right hb_S5 5)).trans ?_
  have h5_ofReal : ∀ x : ℝ, (5 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (5 * x) := fun x ↦ by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 5)]; simp
  simp_rw [h5_ofReal]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  change _ ≤ ENNReal.ofReal (K * (1 + C ^ 2) * tailSq)
  exact ENNReal.ofReal_le_ofReal (by
    have hK_eq : K * (1 + C ^ 2) * tailSq =
        5 * (4 * M_sq * (1 + C ^ 2) * tailSq) +
        5 * (4 * S_α * M_sq * (1 + C ^ 2) * tailSq) +
        5 * (16 * M_sq * (1 + C ^ 2) * tailSq) +
        5 * (4 * M_sq * (1 + C ^ 2) * tailSq) +
        5 * (4 * M_sq * (1 + C ^ 2) * tailSq) := by
      dsimp [K]; ring
    linarith)

/-- **Lemma 3 (`\label{L2_bound_lemma}`, Appendix B)**: Maximal $L^2$ tail bound for stopped linear
stochastic approximation noise sums:
$$E\left[\sup_{k > n} \mathbf{1}_{\{k+1 \le \sigma(C)\}}
  \left(\sum_{t=n}^k 2\alpha_t \langle \theta_t - \theta^*, M_t \rangle\right)^2\right]
  \le K (1 + C^2) \sum_{t=n}^\infty \alpha_t^2.$$ -/
theorem l2_bound_lemma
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
    (θStar : EuclideanSpace ℝ (Fin d)) :
    let θ := linearSAIter A_fn b_fn αSeq θ₀ Z
    let M := saNoiseTerm π A_fn b_fn θ Z
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ), 0 ≤ C → ∀ n : ℕ,
      ∫⁻ ω, (⨆ (k : ℕ) (_ : n < k), ENNReal.ofReal
        (Set.indicator {ω' | ((k + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'}
          (fun ω' ↦ (∑ t ∈ Finset.Icc n k,
            2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ^ 2) ω)) ∂P ≤
        ENNReal.ofReal (K * (1 + C ^ 2) * ∑' t : ℕ, αSeq (n + t) ^ 2) := by
  intro θ M
  obtain ⟨K, hK0, hK⟩ :=
    l2_bound_stopped_sum_lemma hErg hZ_meas hθ₀_meas hα_nn hα_anti hα_sq θStar
  refine ⟨K, hK0, fun C hC0 n ↦ (lintegral_mono fun ω ↦ iSup₂_le fun k _ ↦ ?_).trans (hK C hC0 n)⟩
  refine le_iSup_of_le k (ENNReal.ofReal_le_ofReal ?_)
  by_cases hmem : ((k + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
  · rw [Set.indicator_of_mem hmem]
    have hsum : ∑ t ∈ Finset.Icc n k, 2 * αSeq t * ⟪θ t ω - θStar, M t ω⟫ =
        ∑ t ∈ Finset.Icc n k,
          Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'}
            (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫) ω :=
      Finset.sum_congr rfl fun t ht ↦ (Set.indicator_of_mem (a := ω)
        ((Nat.cast_le.mpr (Nat.add_le_add_right (Finset.mem_Icc.mp ht).2 1)).trans hmem)
        (fun ω' ↦ 2 * αSeq t * ⟪θ t ω' - θStar, M t ω'⟫)).symm
    rw [hsum]
  · rw [Set.indicator_of_notMem hmem]; exact sq_nonneg _


end NonMarkovMaximalL2Noise

end Papers.arxiv_2601_00151
