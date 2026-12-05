module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2602_03738.LogisticBarbalat
public import Papers.arxiv_2602_03738.DiscreteHarnack
public import Papers.arxiv_2602_03738.OrderStatistics

import PaperLib.MeasureTheory.Integral.ImproperOlivier
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Order-Statistic Convergence and Anti-Oscillation Estimates

Provides the auxiliary differential-integral comparison, subset minimum convergence, gap
persistence, and order-statistic anti-oscillation estimates underlying Theorem 3.1
(`Thm: Exp, logistic weight dynamics`, `main.tex:255-302`) of Nugent, Calatayud Fernández,
and Gomes (`arXiv:2602.03738v1`).

## Main declarations

- `subset_min_convergence`: convergence of the subset minimum opinion under integrable
  outgoing boundary weights.
- `gap_stability_interval`: persistence of order-statistic index partitions across uniformly
  gapped time intervals.
- `orderStat_no_oscillation`: elimination of persistent upward excursions of
  `Fintype.orderStatistic` using the discrete Harnack adjoint balance (`DiscreteHarnack.lean`).
-/

open Filter MeasureTheory Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2602_03738

section

private lemma integrableOn_tail_lt {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ici 0) volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∫ s in Set.Ici (N₀ : ℝ), g s < δ := by
  have htail : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ici (n : ℝ), g s) atTop (𝓝 0) := by
    have hL' : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ici (n : ℝ), g s) atTop
        (𝓝 (∫ s in ⋂ n : ℕ, Set.Ici (n : ℝ), g s)) := by
      refine tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ici) ?_ ?_
      · intro m n hmn
        exact Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn)
      · exact ⟨0, by simpa using hg_int⟩
    have hinter : (⋂ n : ℕ, Set.Ici (n : ℝ)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt x
      have hx' : (n : ℝ) ≤ x := Set.mem_iInter.mp hx n
      linarith
    simpa [hinter] using hL'
  exact (tendsto_order.1 htail).2 δ hδ |>.exists

private lemma inf'_add_integral_le {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (U : Finset (Fin N)) (hU : U.Nonempty) (W : ℝ → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hW_cont : ContinuousOn W (Set.Icc a b))
    (h_lb : ∀ t ∈ Set.Ico a b, ∀ i ∈ U, x t i = U.inf' hU (x t) →
      0 ≤ opinionRhs φ x w i t + W t) :
    U.inf' hU (x a) ≤ U.inf' hU (x b) + ∫ s in a..b, W s := by
  let mU : ℝ → ℝ := fun t ↦ U.inf' hU (x t)
  let intW : ℝ → ℝ := fun t ↦ ∫ s in a..t, W s
  have hcont_mU : ContinuousOn mU (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc a b).domRestrict mU =
        fun t : Set.Icc a b ↦ U.inf' hU (fun i ↦ x t.1 i) := rfl
    rw [heq]
    refine Continuous.finset_inf'_apply hU fun i _ ↦ ?_
    exact continuousOn_iff_continuous_domRestrict.mp
      ((htraj.continuousOn_opinion i).mono fun _ (h : _ ∈ Set.Icc a b) ↦ ha.trans h.1)
  have hcont_intW : ContinuousOn intW (Set.Icc a b) := by
    intro t ht
    have hintu : IntegrableOn W (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact hW_cont.integrableOn_Icc
    simpa [intW, Set.uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval hintu t
        (by rw [Set.uIcc_of_le hab]; exact ht)
  have hcont_neg : ContinuousOn (fun t ↦ -(mU t + intW t)) (Set.Icc a b) :=
    (hcont_mU.add hcont_intW).neg
  have hliminf : ∀ t ∈ Set.Ico a b, ∀ r : ℝ, 0 < r →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (-(mU z + intW z) - -(mU t + intW t)) < r := by
    intro t ht r hr
    have ht0 : 0 ≤ t := ha.trans ht.1
    obtain ⟨u, _, hu_gt, hu_tendsto⟩ := exists_seq_strictAnti_tendsto t
    have hu_nhds : Tendsto u atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall hu_gt)
    have h_all : ∀ k : ℕ, ∃ i ∈ U, mU (u k) = x (u k) i := fun k ↦ by
      obtain ⟨i, hi, hxi⟩ := Finset.exists_mem_eq_inf' hU (fun i ↦ x (u k) i)
      exact ⟨i, hi, hxi⟩
    choose idx hidxU hidx using h_all
    obtain ⟨i₀, hi₀⟩ := Finite.exists_infinite_fiber idx
    have hfreq_idx : ∃ᶠ k in atTop, idx k = i₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hi₀)
    have hi₀U : i₀ ∈ U := by
      obtain ⟨k, hk⟩ := hfreq_idx.exists
      rw [← hk]; exact hidxU k
    have ht_mem : t ∈ Set.Icc a b := ⟨ht.1, ht.2.le⟩
    have hmU_tendsto : Tendsto (fun k ↦ mU (u k)) atTop (𝓝 (mU t)) := by
      have hu_mem : ∀ᶠ k in atTop, u k ∈ Set.Icc a b := by
        have hlt : ∀ᶠ k in atTop, u k < b := hu_tendsto.eventually (Iio_mem_nhds ht.2)
        filter_upwards [hlt] with k hk
        exact ⟨ht.1.trans (le_of_lt (hu_gt k)), le_of_lt hk⟩
      exact (hcont_mU.continuousWithinAt ht_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto hu_mem)
    have hi₀_tendsto : Tendsto (fun k ↦ x (u k) i₀) atTop (𝓝 (x t i₀)) :=
      (htraj.hasDerivAt_opinion t ht0 i₀).continuousAt.tendsto.comp hu_tendsto
    have hi₀_min : x t i₀ = mU t :=
      tendsto_nhds_unique_of_frequently_eq hi₀_tendsto hmU_tendsto
        (hfreq_idx.mono fun k hk ↦ by rw [hidx k, hk])
    have hd_nonneg : 0 ≤ opinionRhs φ x w i₀ t + W t := h_lb t ht i₀ hi₀U hi₀_min
    have hintW_deriv : HasDerivWithinAt intW (W t) (Set.Ioi t) t := by
      have hcat : ContinuousWithinAt W (Set.Icc a b) t := hW_cont.continuousWithinAt ht_mem
      have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2.le
      have hint_at : IntervalIntegrable W volume a t :=
        (hW_cont.mono hsub).intervalIntegrable_of_Icc ht.1
      have hIcc_mem : Set.Icc a b ∈ 𝓝[Set.Ioi t] t := mem_nhdsWithin_Ioi_of_Icc ht.1 ht.2
      have hmeas : StronglyMeasurableAtFilter W (𝓝[Set.Ioi t] t) volume :=
        ⟨Set.Icc a b, hIcc_mem, hW_cont.aestronglyMeasurable measurableSet_Icc⟩
      have hcat_ioi : ContinuousWithinAt W (Set.Ioi t) t :=
        hcat.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIcc_mem))
      have hd : HasDerivWithinAt intW (W t) (Set.Ici t) t :=
        intervalIntegral.integral_hasDerivWithinAt_right hint_at hmeas hcat_ioi
      exact hd.mono Set.Ioi_subset_Ici_self
    have hderiv_sum : HasDerivWithinAt (fun s ↦ -(x s i₀ + intW s))
        (-(opinionRhs φ x w i₀ t + W t)) (Set.Ioi t) t :=
      ((htraj.hasDerivAt_opinion_sum_univ ht0 i₀).hasDerivWithinAt.add hintW_deriv).neg
    have hslopes : Tendsto (fun k ↦ (u k - t)⁻¹ * (-(x (u k) i₀ + intW (u k)) -
        -(x t i₀ + intW t))) atTop (𝓝 (-(opinionRhs φ x w i₀ t + W t))) :=
      tendsto_slope_of_hasDerivWithinAt_Ioi hderiv_sum hu_gt hu_tendsto
    have hev_lt : ∀ᶠ k in atTop, (u k - t)⁻¹ *
        (-(x (u k) i₀ + intW (u k)) - -(x t i₀ + intW t)) < r :=
      hslopes.eventually (Iio_mem_nhds (by linarith))
    have hfreq_u : ∃ᶠ k in atTop, (u k - t)⁻¹ *
        (-(mU (u k) + intW (u k)) - -(mU t + intW t)) < r := by
      refine (hfreq_idx.and_eventually hev_lt).mono fun k ⟨hk, hlt⟩ ↦ ?_
      rw [hidx k, hk, ← hi₀_min]
      exact hlt
    exact hu_nhds.frequently hfreq_u
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (K := 0) (ε := 0) hcont_neg hliminf le_rfl
    (fun _ _ ↦ by simp only [zero_mul, add_zero, le_rfl]) b ⟨hab, le_rfl⟩
  have hzero : gronwallBound (-(mU a + intW a)) 0 0 (b - a) = -(mU a + intW a) := by
    rw [gronwallBound_K0]; dsimp only; ring
  have hint_a : intW a = 0 := by simp [intW]
  rw [hzero, hint_a] at hgron
  linarith

/-- Convergence of the minimum opinion in a nonempty subset `S` when outgoing cross-weights to
`Sᶜ` are globally integrable on `[0, ∞)`. -/
public theorem subset_min_convergence {N : ℕ} {φ : ℝ → ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_nonneg : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r)
    (S : Finset (Fin N)) (hS : S.Nonempty)
    (hSc_int : ∀ i ∈ S, ∀ j ∈ Sᶜ, IntegrableOn (fun t ↦ w t i j) (Set.Ici 0) volume) :
    ∃ xStar ∈ Set.Icc (-1 : ℝ) 1, Tendsto (fun t ↦ S.inf' hS (fun i ↦ x t i)) atTop (𝓝 xStar) := by
  let mS : ℝ → ℝ := fun t ↦ S.inf' hS (fun i ↦ x t i)
  let R : ℝ → ℝ := fun t ↦ 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, w t i j
  have hR_nonneg : ∀ t ≥ 0, 0 ≤ R t := fun t ht ↦ by
    dsimp [R]
    exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ (htraj.weight_mem_box t ht i j).1)
  have hR_cont : ContinuousOn R (Set.Ici 0) := by
    dsimp [R]
    refine continuousOn_const.mul (continuousOn_sum_Ici S _ fun i _ ↦ ?_)
    exact continuousOn_sum_Ici Sᶜ _ fun j _ ↦ htraj.continuousOn_weight i j
  have hR_int : IntegrableOn R (Set.Ici 0) volume := by
    dsimp [R]
    refine (integrableOn_sum_Ici S _ fun i hi ↦ ?_).const_mul 2
    exact integrableOn_sum_Ici Sᶜ _ fun j hj ↦ hSc_int i hi j hj
  let intR : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, R s
  have hF_mono : Monotone (fun t : ℝ ↦ mS (max t 0) + intR (max t 0)) := by
    intro a b hab
    have ha0 : 0 ≤ max a 0 := le_max_right a 0
    have hab' : max a 0 ≤ max b 0 := max_le_max_right 0 hab
    have hinf := inf'_add_integral_le htraj S hS R ha0 hab'
      (hR_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha0)))
      fun t ht i₀ hi₀S hi₀_min ↦ ?_
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hR_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ha0)
        ((hR_cont.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr ha0))).intervalIntegrable_of_Icc (μ := volume) hab')
      dsimp [mS, intR] at hinf hadd ⊢
      linarith
    · have ht0 : 0 ≤ t := ha0.trans ht.1
      have hdeg_pos : 0 < degree (w t) i₀ :=
        degree_pos (htraj.weight_mem_box t ht0) (htraj.diag_eq_one t ht0) i₀
      have hdeg_ge : 1 ≤ degree (w t) i₀ :=
        degree_ge_one (htraj.weight_mem_box t ht0) (htraj.diag_eq_one t ht0) i₀
      have hsplit : ∑ j : Fin N, w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀) =
          (∑ j ∈ S, w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀)) +
          ∑ q ∈ Sᶜ, w t i₀ q * φ (x t q - x t i₀) * (x t q - x t i₀) := by
        rw [← Finset.sum_add_sum_compl S]
      have hS_nn : 0 ≤ ∑ j ∈ S, w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀) := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hw := (htraj.weight_mem_box t ht0 i₀ j).1
        have hφ := hφ_nonneg _ (htraj.opinion_diff_mem_Icc ht0 i₀ j)
        have hdiff : 0 ≤ x t j - x t i₀ := by
          have hle : S.inf' hS (x t) ≤ x t j := Finset.inf'_le (x t) hj
          linarith
        exact mul_nonneg (mul_nonneg hw hφ) hdiff
      have hSc_bd : |∑ q ∈ Sᶜ, w t i₀ q * φ (x t q - x t i₀) * (x t q - x t i₀)| ≤ R t := by
        calc |∑ q ∈ Sᶜ, w t i₀ q * φ (x t q - x t i₀) * (x t q - x t i₀)|
            ≤ ∑ q ∈ Sᶜ, |w t i₀ q * φ (x t q - x t i₀) * (x t q - x t i₀)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q ∈ Sᶜ, 2 * w t i₀ q := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              have hw := htraj.weight_mem_box t ht0 i₀ q
              have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht0 i₀ q)
              have hd := htraj.opinion_diff_mem_Icc ht0 i₀ q
              rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφ.1]
              have hdiff : |x t q - x t i₀| ≤ 2 := abs_le.mpr ⟨hd.1, hd.2⟩
              calc w t i₀ q * φ (x t q - x t i₀) * |x t q - x t i₀|
                  ≤ (w t i₀ q * 1) * 2 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hφ.2 hw.1) hdiff (abs_nonneg _)
                      (mul_nonneg hw.1 zero_le_one)
                _ = 2 * w t i₀ q := by ring
          _ = 2 * ∑ q ∈ Sᶜ, w t i₀ q := by rw [← Finset.mul_sum]
          _ ≤ R t := by
              dsimp [R]
              have hle := Finset.single_le_sum
                (f := fun a ↦ ∑ q ∈ Sᶜ, w t a q)
                (fun a _ ↦ Finset.sum_nonneg fun q _ ↦ (htraj.weight_mem_box t ht0 a q).1) hi₀S
              linarith
      have hR_nn : 0 ≤ R t := hR_nonneg t ht0
      have hdiv : (1 / degree (w t) i₀) *
          ∑ q ∈ Sᶜ, w t i₀ q * φ (x t q - x t i₀) * (x t q - x t i₀) ≥ -R t := by
        have habs : |(1 / degree (w t) i₀) *
            ∑ q ∈ Sᶜ, w t i₀ q * φ (x t q - x t i₀) * (x t q - x t i₀)| ≤ R t := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hdeg_pos)]
          have hinv : 1 / degree (w t) i₀ ≤ 1 := (div_le_one hdeg_pos).mpr hdeg_ge
          calc (1 / degree (w t) i₀) *
                |∑ q ∈ Sᶜ, w t i₀ q * φ (x t q - x t i₀) * (x t q - x t i₀)|
              ≤ 1 * R t := mul_le_mul hinv hSc_bd (abs_nonneg _) zero_le_one
            _ = R t := one_mul _
        linarith [(abs_le.mp habs).1]
      rw [opinionRhs_def, hsplit, mul_add]
      have h1 : 0 ≤ (1 / degree (w t) i₀) *
          ∑ j ∈ S, w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀) :=
        mul_nonneg (by positivity) hS_nn
      linarith
  have hF_bdd : BddAbove (Set.range (fun t : ℝ ↦ mS (max t 0) + intR (max t 0))) := by
    refine ⟨1 + ∫ s in Set.Ici (0 : ℝ), R s, ?_⟩
    rintro _ ⟨t, rfl⟩
    set u := max t 0
    have hu : 0 ≤ u := le_max_right t 0
    obtain ⟨i₀, _, hxi₀⟩ := Finset.exists_mem_eq_inf' hS (fun i ↦ x u i)
    have hm_le : mS u ≤ 1 := by
      dsimp [mS]; rw [hxi₀]; exact (htraj.opinion_mem_Icc u hu i₀).2
    have hint_le : intR u ≤ ∫ s in Set.Ici (0 : ℝ), R s := by
      dsimp [intR]
      rw [intervalIntegral.integral_of_le hu]
      exact setIntegral_mono_set hR_int
        (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ hR_nonneg s hs)
        (Eventually.of_forall fun _ h ↦ h.1.le)
    linarith
  have hF_tendsto : Tendsto (fun t ↦ mS t + intR t) atTop
      (𝓝 (⨆ t : ℝ, (mS (max t 0) + intR (max t 0)))) :=
    (tendsto_atTop_ciSup hF_mono hF_bdd).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp [max_eq_left ht])
  have hintR_tendsto : Tendsto intR atTop (𝓝 (∫ s in Set.Ici (0 : ℝ), R s)) :=
    tendsto_intervalIntegral_Ici_atTop hR_int
  set xStar : ℝ := (⨆ t : ℝ, (mS (max t 0) + intR (max t 0))) - ∫ s in Set.Ici (0 : ℝ), R s
  have hmS_tendsto : Tendsto mS atTop (𝓝 xStar) := by
    simpa [xStar] using hF_tendsto.sub hintR_tendsto
  have hxStar_mem : xStar ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨ge_of_tendsto hmS_tendsto ?_, le_of_tendsto hmS_tendsto ?_⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      obtain ⟨i₀, _, hxi₀⟩ := Finset.exists_mem_eq_inf' hS (fun i ↦ x t i)
      dsimp [mS]; rw [hxi₀]; exact (htraj.opinion_mem_Icc t ht i₀).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      obtain ⟨i₀, _, hxi₀⟩ := Finset.exists_mem_eq_inf' hS (fun i ↦ x t i)
      dsimp [mS]; rw [hxi₀]; exact (htraj.opinion_mem_Icc t ht i₀).2
  exact ⟨xStar, hxStar_mem, hmS_tendsto⟩

private lemma gap_partition_step {N : ℕ} {f : Fin N → ℝ} {S : Finset (Fin N)}
    (k : Fin (Fintype.card S)) (hk_pos : 0 < k.1) {c_lo c_hi : ℝ} (hc : c_lo < c_hi)
    (hlo : Fintype.orderStatistic ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
      (fun u : S ↦ f u.1) < c_lo)
    (hhi : c_hi ≤ Fintype.orderStatistic k (fun u : S ↦ f u.1)) :
    let B := S.filter (fun i ↦ f i < c_lo)
    B.card = k.1 ∧ (∀ i ∈ B, f i < c_lo) ∧ (∀ j ∈ S \ B, c_hi ≤ f j) := by
  classical
  intro B
  let k_prev : Fin (Fintype.card S) := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
  obtain ⟨A, hAS, hAcard, hAle⟩ := exists_subset_card_le_orderStatistic S f k_prev
  obtain ⟨C, hCS, hCcard, hCge⟩ := exists_subset_card_ge_orderStatistic S f k
  have hAB : A ⊆ B := fun i hiA ↦
    Finset.mem_filter.mpr ⟨hAS hiA, lt_of_le_of_lt (hAle i hiA) hlo⟩
  have hCSB : C ⊆ S \ B := fun j hjC ↦ by
    refine Finset.mem_sdiff.mpr ⟨hCS hjC, fun hjB ↦ ?_⟩
    have hj_lt : f j < c_lo := (Finset.mem_filter.mp hjB).2
    have hj_ge : c_hi ≤ f j := hhi.trans (hCge j hjC)
    linarith
  have hBsub : B ⊆ S := Finset.filter_subset _ S
  have hcardA : k_prev.1 + 1 ≤ B.card := hAcard ▸ Finset.card_le_card hAB
  have hcardC : S.card - k.1 ≤ (S \ B).card := hCcard ▸ Finset.card_le_card hCSB
  have hcardS : (S \ B).card = S.card - B.card := Finset.card_sdiff_of_subset hBsub
  have hB_le_S : B.card ≤ S.card := Finset.card_le_card hBsub
  have hScard : Fintype.card S = S.card := Fintype.card_coe S
  have hk_prev_val : k_prev.1 = k.1 - 1 := rfl
  have hBcard : B.card = k.1 := by omega
  have hC_eq_SB : C = S \ B := Finset.eq_of_subset_of_card_le hCSB (by omega)
  refine ⟨hBcard, fun i hi ↦ (Finset.mem_filter.mp hi).2, fun j hj ↦ ?_⟩
  rw [← hC_eq_SB] at hj
  exact hhi.trans (hCge j hj)

/-- Persistence of the lower `k`-element subset partition `B = {i ∈ S | x a i < c_lo}` on a
uniformly gapped interval `[a, b]`. -/
public theorem gap_stability_interval {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    {S : Finset (Fin N)} (k : Fin (Fintype.card S)) (hk_pos : 0 < k.1)
    {c_lo c_hi : ℝ} (hc : c_lo < c_hi) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hlo : ∀ t ∈ Set.Icc a b,
      Fintype.orderStatistic ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
        (fun u : S ↦ x t u.1) < c_lo)
    (hhi : ∀ t ∈ Set.Icc a b, c_hi ≤ Fintype.orderStatistic k (fun u : S ↦ x t u.1)) :
    let B := S.filter (fun i ↦ x a i < c_lo)
    B.card = k.1 ∧ (∀ t ∈ Set.Icc a b, ∀ i ∈ B, x t i < c_lo) ∧
      (∀ t ∈ Set.Icc a b, ∀ j ∈ S \ B, c_hi ≤ x t j) := by
  intro B
  have h0 := gap_partition_step (f := x a) k hk_pos hc
    (hlo a ⟨le_rfl, hab⟩) (hhi a ⟨le_rfl, hab⟩)
  have hmem_gap : ∀ t ∈ Set.Icc a b, ∀ i ∈ S, x t i < c_lo ∨ c_hi ≤ x t i := by
    intro t ht i hiS
    let B_t := S.filter (fun u ↦ x t u < c_lo)
    have ht0 := gap_partition_step (f := x t) k hk_pos hc (hlo t ht) (hhi t ht)
    by_cases hiBt : i ∈ B_t
    · exact Or.inl (ht0.2.1 i hiBt)
    · exact Or.inr (ht0.2.2 i (Finset.mem_sdiff.mpr ⟨hiS, hiBt⟩))
  have hBsub : B ⊆ S := Finset.filter_subset _ S
  refine ⟨h0.1, ?_, ?_⟩
  · intro t ht i hiB
    rcases hmem_gap t ht i (hBsub hiB) with hlt | hge
    · exact hlt
    · exfalso
      have hxa : x a i < c_lo := h0.2.1 i hiB
      have hcont : ContinuousOn (fun s ↦ x s i) (Set.Icc a t) :=
        (htraj.continuousOn_opinion i).mono fun s hs ↦ ha.trans hs.1
      have hc_mem : c_lo ∈ Set.Icc (x a i) (x t i) := ⟨hxa.le, hc.le.trans hge⟩
      obtain ⟨s, hs_mem, hs_eq⟩ :=
        intermediate_value_Icc ht.1 hcont hc_mem
      rcases hmem_gap s ⟨hs_mem.1, hs_mem.2.trans ht.2⟩ i (hBsub hiB) with h1 | h2
      · linarith
      · linarith
  · intro t ht j hjSB
    rcases hmem_gap t ht j (Finset.mem_sdiff.mp hjSB).1 with hlt | hge
    · exfalso
      have hxa : c_hi ≤ x a j := h0.2.2 j hjSB
      have hcont : ContinuousOn (fun s ↦ x s j) (Set.Icc a t) :=
        (htraj.continuousOn_opinion j).mono fun s hs ↦ ha.trans hs.1
      have hc_mem : c_lo ∈ Set.Icc (x t j) (x a j) := ⟨hlt.le, hc.le.trans hxa⟩
      obtain ⟨s, hs_mem, hs_eq⟩ :=
        intermediate_value_Icc' ht.1 hcont hc_mem
      rcases hmem_gap s ⟨hs_mem.1, hs_mem.2.trans ht.2⟩ j (Finset.mem_sdiff.mp hjSB).1
        with h1 | h2
      · linarith
      · linarith
    · exact hge


/-- Eliminates recurrent upward oscillations of the `k`-th order statistic above `xStar` when
the preceding order statistics converge to `xStar`. -/
public theorem orderStat_no_oscillation {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i)
    (S : Finset (Fin N)) (hS : S.Nonempty)
    (hSc_int : ∀ i ∈ S, ∀ j ∈ Sᶜ, IntegrableOn (fun t ↦ w t i j) (Set.Ici 0) volume)
    {xStar : ℝ}
    (hmS : Tendsto (fun t ↦ S.inf' hS (fun i ↦ x t i)) atTop (𝓝 xStar))
    (k : Fin (Fintype.card S))
    (hk_prev : ∀ r : Fin (Fintype.card S), r < k →
      Tendsto (fun t ↦ Fintype.orderStatistic r (fun u : S ↦ x t u.1)) atTop (𝓝 xStar))
    (hk_down : ∀ ε > 0, ∀ T : ℝ,
      ∃ t ≥ T, Fintype.orderStatistic k (fun u : S ↦ x t u.1) < xStar + ε) :
    Tendsto (fun t ↦ Fintype.orderStatistic k (fun u : S ↦ x t u.1)) atTop (𝓝 xStar) := by
  by_cases hk0 : k.1 = 0
  · have heq : (fun t ↦ Fintype.orderStatistic k (fun u : S ↦ x t u.1)) =
        fun t ↦ S.inf' hS (fun i ↦ x t i) := by
      ext t
      have hk_eq : k = ⟨0, by rw [Fintype.card_coe]; exact hS.card_pos⟩ := Fin.ext hk0
      rw [hk_eq, orderStatistic_zero_eq_inf']
    rwa [heq]
  · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
    let k_prev : Fin (Fintype.card S) := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
    have hprev_tendsto :
        Tendsto (fun t ↦ Fintype.orderStatistic k_prev (fun u : S ↦ x t u.1)) atTop (𝓝 xStar) :=
      hk_prev k_prev (Nat.sub_lt hk_pos one_pos)
    by_contra hnot
    have hN_pos : (0 : ℝ) < N := by
      obtain ⟨i₀, _⟩ := hS
      exact Nat.cast_pos.mpr (Fin.pos i₀)
    have hε_ex : ∃ ε > 0, ∀ T : ℝ,
        ∃ t ≥ T, xStar + 2 * ε ≤ Fintype.orderStatistic k (fun u : S ↦ x t u.1) := by
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε₀, hε₀, hT₀⟩ := hnot
      obtain ⟨T_m, hT_m⟩ := Metric.tendsto_atTop.mp hmS (ε₀ / 2) (half_pos hε₀)
      refine ⟨ε₀ / 2, half_pos hε₀, fun T ↦ ?_⟩
      obtain ⟨t, ht_ge, ht_dist⟩ := hT₀ (max T (max T_m 0))
      have ht0 : 0 ≤ t := (le_max_right T_m 0).trans ((le_max_right T _).trans ht_ge)
      have hm_lt := hT_m t ((le_max_left T_m 0).trans ((le_max_right T _).trans ht_ge))
      rw [Real.dist_eq] at hm_lt ht_dist
      have h0_le_k : S.inf' hS (x t) ≤ Fintype.orderStatistic k (fun u : S ↦ x t u.1) := by
        rw [← orderStatistic_zero_eq_inf' hS (x t)]
        exact Fintype.orderStatistic_mono (fun u : S ↦ x t u.1) (Nat.zero_le k.1)
      have hlow : xStar - ε₀ / 2 < Fintype.orderStatistic k (fun u : S ↦ x t u.1) := by
        linarith [(abs_lt.mp hm_lt).1]
      have hnot_lt : ¬ Fintype.orderStatistic k (fun u : S ↦ x t u.1) < xStar + ε₀ := fun hlt ↦ by
        have hlt' : |Fintype.orderStatistic k (fun u : S ↦ x t u.1) - xStar| < ε₀ :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      exact ⟨t, (le_max_left T _).trans ht_ge, by linarith [not_lt.mp hnot_lt]⟩
    obtain ⟨ε, hε, hup⟩ := hε_ex
    let αN : ℝ := 1 / ((N : ℝ) * ((N : ℝ) + 1) ^ N)
    have hαN_pos : 0 < αN := by positivity
    let M : ℝ := 12 * (N : ℝ) + αN * c * ε
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (ε / 4) (αN * c * ε ^ 2 / (2 * M))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_quarter : δ ≤ ε / 4 := min_le_left _ _
    have hδ_mul : (12 * (N : ℝ) / (αN * c * ε) + 1) * δ ≤ ε / 2 := by
      have h1 : 12 * (N : ℝ) / (αN * c * ε) + 1 = M / (αN * c * ε) := by
        dsimp [M]; field_simp [hαN_pos.ne', hc.ne', hε.ne']
      rw [h1]
      calc (M / (αN * c * ε)) * δ
          ≤ (M / (αN * c * ε)) * (αN * c * ε ^ 2 / (2 * M)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / 2 := by field_simp [hM_pos.ne', hαN_pos.ne', hc.ne', hε.ne']
    let R : ℝ → ℝ := fun t ↦ 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, w t i j
    have hR_nonneg : ∀ t ≥ 0, 0 ≤ R t := fun t ht ↦ by
      dsimp [R]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ (htraj.weight_mem_box t ht i j).1)
    have hR_int : IntegrableOn R (Set.Ici 0) volume :=
      (integrableOn_sum_Ici S _ fun i hi ↦
        integrableOn_sum_Ici Sᶜ _ fun j hj ↦ hSc_int i hi j hj).const_mul 2
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hmS δ hδ_pos
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hprev_tendsto δ hδ_pos
    obtain ⟨N₀, hN₀⟩ := integrableOn_tail_lt hR_int hδ_pos
    let T₀ : ℝ := max (max T₁ T₂) (N₀ : ℝ)
    have hT₀0 : 0 ≤ T₀ := (Nat.cast_nonneg N₀).trans (le_max_right _ _)
    obtain ⟨t₁, ht₁_ge, ht₁_hi⟩ := hup T₀
    obtain ⟨t₂, ht₂_ge, ht₂_lo⟩ := hk_down ε (by linarith) (t₁ + 1)
    have ht₁_lt_t₂ : t₁ < t₂ := by linarith
    have hcont_yk :
        ContinuousOn (fun t ↦ Fintype.orderStatistic k (fun u : S ↦ x t u.1)) (Set.Icc t₁ t₂) :=
      (continuousOn_orderStatistic hS (fun i _ ↦ htraj.continuousOn_opinion i) k).mono
        fun s hs ↦ (hT₀0.trans ht₁_ge).trans hs.1
    let A₁ : Set ℝ :=
      {t ∈ Set.Icc t₁ t₂ | xStar + 2 * ε ≤ Fintype.orderStatistic k (fun u : S ↦ x t u.1)}
    have hA₁_closed : IsClosed A₁ := by
      have heq : A₁ = {t ∈ Set.Icc t₁ t₂ |
          Fintype.orderStatistic k (fun u : S ↦ x t u.1) ∈ Set.Ici (xStar + 2 * ε)} := rfl
      rw [heq]
      exact hcont_yk.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hA₁_ne : A₁.Nonempty := ⟨t₁, ⟨le_rfl, ht₁_lt_t₂.le⟩, ht₁_hi⟩
    have hA₁_bdd : BddAbove A₁ := ⟨t₂, fun _ h ↦ h.1.2⟩
    let a : ℝ := sSup A₁
    have ha_mem : a ∈ A₁ := hA₁_closed.csSup_mem hA₁_ne hA₁_bdd
    have ha_ge_T₀ : T₀ ≤ a := ht₁_ge.trans ha_mem.1.1
    have ha0 : 0 ≤ a := hT₀0.trans ha_ge_T₀
    have ha_lt_t₂ : a < t₂ := by
      rcases eq_or_lt_of_le ha_mem.1.2 with hab_eq | hlt
      · have h2 := ha_mem.2
        rw [hab_eq] at h2
        linarith
      · exact hlt
    let A₂ : Set ℝ :=
      {t ∈ Set.Icc a t₂ | Fintype.orderStatistic k (fun u : S ↦ x t u.1) ≤ xStar + ε}
    have hA₂_closed : IsClosed A₂ := by
      have heq : A₂ = {t ∈ Set.Icc a t₂ |
          Fintype.orderStatistic k (fun u : S ↦ x t u.1) ∈ Set.Iic (xStar + ε)} := rfl
      rw [heq]
      exact (hcont_yk.mono (Set.Icc_subset_Icc_left ha_mem.1.1)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hA₂_ne : A₂.Nonempty := ⟨t₂, ⟨ha_lt_t₂.le, le_rfl⟩, ht₂_lo.le⟩
    have hA₂_bdd : BddBelow A₂ := ⟨a, fun _ h ↦ h.1.1⟩
    let b : ℝ := sInf A₂
    have hb_mem : b ∈ A₂ := hA₂_closed.csInf_mem hA₂_ne hA₂_bdd
    have hab : a ≤ b := hb_mem.1.1
    have ha_lt_b : a < b := by
      rcases eq_or_lt_of_le hab with hab_eq | hlt
      · have h1 := ha_mem.2
        have h2 := hb_mem.2
        rw [← hab_eq] at h2
        linarith
      · exact hlt
    have hhi_ab : ∀ t ∈ Set.Icc a b,
        xStar + ε ≤ Fintype.orderStatistic k (fun u : S ↦ x t u.1) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | htb
      · have hlim : Tendsto (fun s ↦ Fintype.orderStatistic k (fun u : S ↦ x s u.1))
            (𝓝[Set.Ico a b] b) (𝓝 (Fintype.orderStatistic k (fun u : S ↦ x b u.1))) := by
          have hcat : ContinuousWithinAt
              (fun s ↦ Fintype.orderStatistic k (fun u : S ↦ x s u.1)) (Set.Icc a b) b :=
            (hcont_yk.mono (Set.Icc_subset_Icc ha_mem.1.1 hb_mem.1.2)).continuousWithinAt
              ⟨hab, le_rfl⟩
          exact hcat.tendsto.mono_left (nhdsWithin_mono b Set.Ico_subset_Icc_self)
        have hIco_ne : (𝓝[Set.Ico a b] b).NeBot :=
          right_nhdsWithin_Ico_neBot ha_lt_b
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        by_contra hlt_s
        have hsA₂ : s ∈ A₂ := ⟨⟨hs.1, hs.2.le.trans hb_mem.1.2⟩, (not_le.mp hlt_s).le⟩
        have hb_le : b ≤ s := csInf_le hA₂_bdd hsA₂
        linarith [hs.2]
      · by_contra hlt_t
        have htA₂ : t ∈ A₂ := ⟨⟨ht.1, ht.2.trans hb_mem.1.2⟩, (not_le.mp hlt_t).le⟩
        have hb_le : b ≤ t := csInf_le hA₂_bdd htA₂
        linarith
    have hlo_ab : ∀ t ∈ Set.Icc a b,
        Fintype.orderStatistic k_prev (fun u : S ↦ x t u.1) < xStar + δ := by
      intro t ht
      have h1 := hT₂ t ((le_max_right T₁ T₂).trans ((le_max_left _ (N₀ : ℝ)).trans
        (ha_ge_T₀.trans ht.1)))
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    have hm_ab : ∀ t ∈ Set.Icc a b, xStar - δ < S.inf' hS (x t) := by
      intro t ht
      have h1 := hT₁ t ((le_max_left T₁ T₂).trans ((le_max_left _ (N₀ : ℝ)).trans
        (ha_ge_T₀.trans ht.1)))
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hc_gap : xStar + δ < xStar + ε := by linarith
    have hstab := gap_stability_interval htraj k hk_pos hc_gap ha0 hab hlo_ab hhi_ab
    let B : Finset (Fin N) := S.filter (fun i ↦ x a i < xStar + δ)
    have hB_ne : B.Nonempty := Finset.card_pos.mp (hstab.1 ▸ hk_pos)
    have hB_sub : B ⊆ S := Finset.filter_subset _ S
    have hcross := adjoint_cross_weight_integral_le hstd htraj hc hφ hw_symm hB_ne hB_sub ha0 hab
      (gap := ε - δ) (M_lo := xStar - δ) (M_hi := xStar + δ) (by linarith)
      (fun t ht i hi j hj ↦ by
        have h1 := hstab.2.1 t ht i hi
        have h2 := hstab.2.2 t ht j hj
        linarith)
      (fun i hi ↦ (hm_ab a ⟨le_rfl, hab⟩).le.trans (Finset.inf'_le _ (hB_sub hi)))
      (fun i hi ↦ (hstab.2.1 b ⟨hab, le_rfl⟩ i hi).le)
    have hR_cont : ContinuousOn R (Set.Icc a b) := by
      dsimp [R]
      refine continuousOn_const.mul (continuousOn_sum S _ _ fun i _ ↦
        continuousOn_sum Sᶜ _ _ fun j _ ↦
          (htraj.continuousOn_weight i j).mono fun s hs ↦ ha0.trans hs.1)
    have hintR_bd : ∫ t in a..b, R t ≤ δ := by
      rw [intervalIntegral.integral_of_le hab]
      have hsub : Set.Ioc a b ⊆ Set.Ici (N₀ : ℝ) := fun s hs ↦
        ((le_max_right (max T₁ T₂) (N₀ : ℝ)).trans ha_ge_T₀).trans hs.1.le
      have hle' : ∫ t in Set.Ioc a b, R t ≤ ∫ t in Set.Ici (N₀ : ℝ), R t :=
        setIntegral_mono_set (hR_int.mono_set (Set.Ici_subset_Ici.mpr (Nat.cast_nonneg N₀)))
          (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦
            hR_nonneg s ((Nat.cast_nonneg N₀).trans hs)) hsub.eventuallySubset
      linarith
    have hw_nn_ab : ∀ t ∈ Set.Icc a b, 0 ≤ ∑ i ∈ B, ∑ j ∈ S \ B, w t i j := fun t ht ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        (htraj.weight_mem_box t (ha0.trans ht.1) i j).1
    have hw_cont_ab : ContinuousOn (fun t ↦ ∑ i ∈ B, ∑ j ∈ S \ B, w t i j) (Set.Icc a b) :=
      continuousOn_sum B _ _ fun i _ ↦ continuousOn_sum (S \ B) _ _ fun j _ ↦
        (htraj.continuousOn_weight i j).mono fun s hs ↦ ha0.trans hs.1
    have hw_int_nn : 0 ≤ ∫ t in a..b, ∑ i ∈ B, ∑ j ∈ S \ B, w t i j :=
      intervalIntegral.integral_nonneg hab fun t ht ↦ hw_nn_ab t ht
    have hε_half_le : ε / 2 ≤ ε - δ := by linarith
    have hcross' : (αN * c * (ε / 2) / (N : ℝ)) *
        ∫ t in a..b, ∑ i ∈ B, ∑ j ∈ S \ B, w t i j ≤ 3 * δ := by
      have h1 : (αN * c * (ε / 2) / (N : ℝ)) * ∫ t in a..b, ∑ i ∈ B, ∑ j ∈ S \ B, w t i j ≤
          (αN * c * (ε - δ) / (N : ℝ)) * ∫ t in a..b, ∑ i ∈ B, ∑ j ∈ S \ B, w t i j := by
        refine mul_le_mul_of_nonneg_right ?_ hw_int_nn
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hε_half_le (by positivity)) (by positivity)
      linarith
    have hw_int_bd : ∫ t in a..b, ∑ i ∈ B, ∑ j ∈ S \ B, w t i j ≤
        (6 * (N : ℝ) / (αN * c * ε)) * δ := by
      have hcoef_pos : 0 < αN * c * (ε / 2) / (N : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcross'
        (by positivity : 0 ≤ 2 * (N : ℝ) / (αN * c * ε))
      have heq1 : (2 * (N : ℝ) / (αN * c * ε)) *
          ((αN * c * (ε / 2) / (N : ℝ)) * ∫ t in a..b, ∑ i ∈ B, ∑ j ∈ S \ B, w t i j) =
          ∫ t in a..b, ∑ i ∈ B, ∑ j ∈ S \ B, w t i j := by
        field_simp [hN_pos.ne', hαN_pos.ne', hc.ne', hε.ne']
      have heq2 : (2 * (N : ℝ) / (αN * c * ε)) * (3 * δ) = (6 * (N : ℝ) / (αN * c * ε)) * δ := by
        ring
      linarith
    have hSB_ne : (S \ B).Nonempty := by
      have hB_card : B.card = k.1 := hstab.1
      have hScard : Fintype.card S = S.card := Fintype.card_coe S
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hB_sub]
      have hk := k.2
      omega
    let W : ℝ → ℝ := fun t ↦ 2 * ∑ i ∈ B, ∑ j ∈ S \ B, w t i j + R t
    have hW_cont : ContinuousOn W (Set.Icc a b) :=
      (continuousOn_const.mul hw_cont_ab).add hR_cont
    have hinf := inf'_add_integral_le htraj (S \ B) hSB_ne W ha0 hab hW_cont
      fun t ht j₀ hj₀ hj₀_min ↦ by
        have ht0 : 0 ≤ t := ha0.trans ht.1
        have hdeg_pos : 0 < degree (w t) j₀ :=
          degree_pos (htraj.weight_mem_box t ht0) (htraj.diag_eq_one t ht0) j₀
        have hdeg_ge : 1 ≤ degree (w t) j₀ :=
          degree_ge_one (htraj.weight_mem_box t ht0) (htraj.diag_eq_one t ht0) j₀
        have hsplit1 : ∑ u : Fin N, w t j₀ u * φ (x t u - x t j₀) * (x t u - x t j₀) =
            (∑ u ∈ S, w t j₀ u * φ (x t u - x t j₀) * (x t u - x t j₀)) +
            ∑ q ∈ Sᶜ, w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀) := by
          rw [← Finset.sum_add_sum_compl S]
        have hsplit2 : ∑ u ∈ S, w t j₀ u * φ (x t u - x t j₀) * (x t u - x t j₀) =
            (∑ u ∈ S \ B, w t j₀ u * φ (x t u - x t j₀) * (x t u - x t j₀)) +
            ∑ i ∈ B, w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀) := by
          rw [← Finset.sum_sdiff (s₁ := B) (s₂ := S) hB_sub, add_comm]
        have hSB_nn : 0 ≤ ∑ u ∈ S \ B, w t j₀ u * φ (x t u - x t j₀) * (x t u - x t j₀) := by
          refine Finset.sum_nonneg fun u hu ↦ ?_
          have hw := (htraj.weight_mem_box t ht0 j₀ u).1
          have hφ_nn := (hφ _ (htraj.opinion_diff_mem_Icc ht0 j₀ u)).le
          have hdiff : 0 ≤ x t u - x t j₀ := by
            have hle : (S \ B).inf' hSB_ne (x t) ≤ x t u := Finset.inf'_le (x t) hu
            linarith
          exact mul_nonneg (mul_nonneg hw (le_trans hc.le hφ_nn)) hdiff
        have hB_bd : |∑ i ∈ B, w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀)| ≤
            2 * ∑ i ∈ B, ∑ j ∈ S \ B, w t i j := by
          calc |∑ i ∈ B, w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀)|
              ≤ ∑ i ∈ B, |w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ B, 2 * w t i j₀ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hw := htraj.weight_mem_box t ht0 j₀ i
                have hw' : 0 ≤ w t i j₀ := by rw [← hw_symm t ht0 j₀ i]; exact hw.1
                have hφr := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht0 j₀ i)
                have hd := htraj.opinion_diff_mem_Icc ht0 j₀ i
                rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφr.1,
                  hw_symm t ht0 j₀ i]
                have hdiff : |x t i - x t j₀| ≤ 2 := abs_le.mpr ⟨hd.1, hd.2⟩
                calc w t i j₀ * φ (x t i - x t j₀) * |x t i - x t j₀|
                    ≤ (w t i j₀ * 1) * 2 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hφr.2 hw') hdiff (abs_nonneg _)
                        (mul_nonneg hw' zero_le_one)
                  _ = 2 * w t i j₀ := by ring
            _ = 2 * ∑ i ∈ B, w t i j₀ := by rw [← Finset.mul_sum]
            _ ≤ 2 * ∑ i ∈ B, ∑ j ∈ S \ B, w t i j := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
                exact Finset.single_le_sum (f := fun j ↦ w t i j)
                  (fun j _ ↦ (htraj.weight_mem_box t ht0 i j).1) hj₀
        have hSc_bd : |∑ q ∈ Sᶜ, w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀)| ≤ R t := by
          calc |∑ q ∈ Sᶜ, w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀)|
              ≤ ∑ q ∈ Sᶜ, |w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ q ∈ Sᶜ, 2 * w t j₀ q := by
                refine Finset.sum_le_sum fun q _ ↦ ?_
                have hw := htraj.weight_mem_box t ht0 j₀ q
                have hφr := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht0 j₀ q)
                have hd := htraj.opinion_diff_mem_Icc ht0 j₀ q
                rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφr.1]
                have hdiff : |x t q - x t j₀| ≤ 2 := abs_le.mpr ⟨hd.1, hd.2⟩
                calc w t j₀ q * φ (x t q - x t j₀) * |x t q - x t j₀|
                    ≤ (w t j₀ q * 1) * 2 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hφr.2 hw.1) hdiff (abs_nonneg _)
                        (mul_nonneg hw.1 zero_le_one)
                  _ = 2 * w t j₀ q := by ring
            _ = 2 * ∑ q ∈ Sᶜ, w t j₀ q := by rw [← Finset.mul_sum]
            _ ≤ R t := by
                dsimp [R]
                have hj₀S : j₀ ∈ S := (Finset.mem_sdiff.mp hj₀).1
                have hle := Finset.single_le_sum (f := fun a ↦ ∑ q ∈ Sᶜ, w t a q)
                  (fun a _ ↦ Finset.sum_nonneg fun q _ ↦ (htraj.weight_mem_box t ht0 a q).1) hj₀S
                linarith
        have hinv : 1 / degree (w t) j₀ ≤ 1 := (div_le_one hdeg_pos).mpr hdeg_ge
        have hneg_bd : -W t ≤ (1 / degree (w t) j₀) *
            ((∑ i ∈ B, w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀)) +
             ∑ q ∈ Sᶜ, w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀)) := by
          have habs : |(1 / degree (w t) j₀) *
              ((∑ i ∈ B, w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀)) +
               ∑ q ∈ Sᶜ, w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀))| ≤ W t := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hdeg_pos)]
            calc (1 / degree (w t) j₀) *
                  |(∑ i ∈ B, w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀)) +
                   ∑ q ∈ Sᶜ, w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀)|
                ≤ 1 * (|∑ i ∈ B, w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀)| +
                    |∑ q ∈ Sᶜ, w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀)|) :=
                  mul_le_mul hinv (abs_add_le _ _) (abs_nonneg _) zero_le_one
              _ ≤ 2 * ∑ i ∈ B, ∑ j ∈ S \ B, w t i j + R t := by linarith
          linarith [(abs_le.mp habs).1]
        rw [opinionRhs_def, hsplit1, hsplit2]
        have heq_rhs : (1 / degree (w t) j₀) *
            (((∑ u ∈ S \ B, w t j₀ u * φ (x t u - x t j₀) * (x t u - x t j₀)) +
              ∑ i ∈ B, w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀)) +
             ∑ q ∈ Sᶜ, w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀)) =
            (1 / degree (w t) j₀) *
              (∑ u ∈ S \ B, w t j₀ u * φ (x t u - x t j₀) * (x t u - x t j₀)) +
            (1 / degree (w t) j₀) *
              ((∑ i ∈ B, w t j₀ i * φ (x t i - x t j₀) * (x t i - x t j₀)) +
               ∑ q ∈ Sᶜ, w t j₀ q * φ (x t q - x t j₀) * (x t q - x t j₀)) := by ring
        rw [heq_rhs]
        have hpos1 : 0 ≤ (1 / degree (w t) j₀) *
            (∑ u ∈ S \ B, w t j₀ u * φ (x t u - x t j₀) * (x t u - x t j₀)) :=
          mul_nonneg (by positivity) hSB_nn
        linarith
    have hintW : ∫ s in a..b, W s =
        2 * (∫ s in a..b, ∑ i ∈ B, ∑ j ∈ S \ B, w s i j) + ∫ s in a..b, R s := by
      have h1 : IntervalIntegrable (fun t ↦ 2 * ∑ i ∈ B, ∑ j ∈ S \ B, w t i j) volume a b :=
        (continuousOn_const.mul hw_cont_ab).intervalIntegrable_of_Icc hab
      have h2 : IntervalIntegrable R volume a b := hR_cont.intervalIntegrable_of_Icc hab
      dsimp [W]
      rw [intervalIntegral.integral_add h1 h2]
      congr 1
      exact intervalIntegral.integral_const_mul 2 _
    obtain ⟨hSB_a, hya⟩ := orderStatistic_eq_sdiff_inf' (x a) k hB_sub hstab.1 hc_gap
      (fun i hi ↦ (hstab.2.1 a ⟨le_rfl, hab⟩ i hi).le) (hstab.2.2 a ⟨le_rfl, hab⟩)
    obtain ⟨hSB_b, hyb⟩ := orderStatistic_eq_sdiff_inf' (x b) k hB_sub hstab.1 hc_gap
      (fun i hi ↦ (hstab.2.1 b ⟨hab, le_rfl⟩ i hi).le) (hstab.2.2 b ⟨hab, le_rfl⟩)
    have hya' : Fintype.orderStatistic k (fun u : S ↦ x a u.1) = (S \ B).inf' hSB_ne (x a) :=
      hya
    have hyb' : Fintype.orderStatistic k (fun u : S ↦ x b u.1) = (S \ B).inf' hSB_ne (x b) :=
      hyb
    have hfinal : Fintype.orderStatistic k (fun u : S ↦ x a u.1) -
        Fintype.orderStatistic k (fun u : S ↦ x b u.1) ≤ ε / 2 := by
      calc Fintype.orderStatistic k (fun u : S ↦ x a u.1) -
            Fintype.orderStatistic k (fun u : S ↦ x b u.1)
          = (S \ B).inf' hSB_ne (x a) - (S \ B).inf' hSB_ne (x b) := by rw [hya', hyb']
        _ ≤ ∫ s in a..b, W s := by linarith
        _ = 2 * (∫ s in a..b, ∑ i ∈ B, ∑ j ∈ S \ B, w s i j) + ∫ s in a..b, R s := hintW
        _ ≤ 2 * ((6 * (N : ℝ) / (αN * c * ε)) * δ) + δ := by linarith
        _ = (12 * (N : ℝ) / (αN * c * ε) + 1) * δ := by ring
        _ ≤ ε / 2 := hδ_mul
    linarith [ha_mem.2, hb_mem.2]

end

end Papers.arxiv_2602_03738
