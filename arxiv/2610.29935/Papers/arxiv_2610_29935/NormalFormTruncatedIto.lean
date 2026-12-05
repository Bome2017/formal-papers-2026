module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.NormalFormModeMajorants
public import Papers.arxiv_2610_29935.InteractionModeIto
public import Papers.arxiv_2610_29935.StochasticEstimates

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Truncated Pairwise Itô-IBP Reductions and Wiener-Integral Approximation

This module establishes the dominated-convergence, Fatou-density, and cylindrical Wiener-integral
approximation machinery together with the Step-1 and Step-2 truncated Itô integration-by-parts
reductions (`stopped_trunc_ito_approx`) used to prove Lemma 5.1.

## Source correspondence

* Section 3 (`\label{NF1a}`–`\label{NF2f}`) and Section 5.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Dominated-Convergence, Fatou-Density, and Wiener-Limit Helpers -/

section Helpers

theorem tendsto_tsum_filter_atTop {ι : Type*} {f : ι → ℂ} (hf : Summable f)
    {P : ℕ → ι → Prop} [∀ L x, Decidable (P L x)]
    (hP : ∀ x : ι, ∀ᶠ L in atTop, P L x) :
    Tendsto (fun L : ℕ ↦ ∑' x : ι, if P L x then f x else 0) atTop (𝓝 (∑' x : ι, f x)) := by
  refine tendsto_tsum_of_dominated_convergence hf.norm
    (fun x ↦ tendsto_const_nhds.congr' ((hP x).mono fun L hL ↦ by simp [hL]))
    (Eventually.of_forall fun L x ↦ ?_)
  by_cases h : P L x <;> simp [h, norm_nonneg]

theorem tendsto_setIntegral_tsum_filter_atTop {ι : Type*} {t' : ℝ}
    {f : ℝ → ι → ℂ} {B : ℝ}
    (hf_sum : ∀ s ∈ Icc (0 : ℝ) t', Summable (f s))
    (hf_bd : ∀ s ∈ Icc (0 : ℝ) t', (∑' x : ι, ‖f s x‖) ≤ B)
    {P : ℕ → ι → Prop} [∀ L x, Decidable (P L x)]
    (hP : ∀ x : ι, ∀ᶠ L in atTop, P L x)
    (hsm : ∀ L : ℕ, AEStronglyMeasurable
      (fun s : ℝ ↦ ∑' x : ι, if P L x then f s x else 0)
      (volume.restrict (Icc (0 : ℝ) t'))) :
    Tendsto (fun L : ℕ ↦ ∫ s in Icc (0 : ℝ) t', ∑' x : ι, if P L x then f s x else 0)
      atTop (𝓝 (∫ s in Icc (0 : ℝ) t', ∑' x : ι, f s x)) := by
  have hfin : volume (Icc (0 : ℝ) t') ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max B 0) hsm
    (integrableOn_const hfin) (fun L ↦ (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
      tendsto_tsum_filter_atTop (hf_sum s hs) hP)
  have hsub : Summable (fun x : ι ↦ if P L x then f s x else 0) :=
    Summable.of_norm_bounded (hf_sum s hs).norm fun x ↦ by
      by_cases h : P L x <;> simp [h, norm_nonneg]
  refine (norm_tsum_le_tsum_norm hsub.norm).trans
    ((hsub.norm.tsum_le_tsum (fun x ↦ ?_) (hf_sum s hs).norm).trans
      ((hf_bd s hs).trans (le_max_left B 0)))
  by_cases h : P L x <;> simp [h, norm_nonneg]

theorem integrableOn_tsum_of_limit {ι : Type*} {t' : ℝ}
    {f : ℝ → ι → ℂ} {B : ℝ}
    (hf_sum : ∀ s ∈ Icc (0 : ℝ) t', Summable (f s))
    (hf_bd : ∀ s ∈ Icc (0 : ℝ) t', (∑' x : ι, ‖f s x‖) ≤ B)
    {P : ℕ → ι → Prop} [∀ L x, Decidable (P L x)]
    (hP : ∀ x : ι, ∀ᶠ L in atTop, P L x)
    (hsm : ∀ L : ℕ, AEStronglyMeasurable
      (fun s : ℝ ↦ ∑' x : ι, if P L x then f s x else 0)
      (volume.restrict (Icc (0 : ℝ) t'))) :
    IntegrableOn (fun s : ℝ ↦ ∑' x : ι, f s x) (Icc (0 : ℝ) t') := by
  have hsm_lim : AEStronglyMeasurable (fun s : ℝ ↦ ∑' x : ι, f s x)
      (volume.restrict (Icc (0 : ℝ) t')) :=
    aestronglyMeasurable_of_tendsto_ae atTop hsm
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        tendsto_tsum_filter_atTop (hf_sum s hs) hP)
  refine (integrableOn_const (C := max B 0) isCompact_Icc.measure_lt_top.ne).mono' hsm_lim
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  exact (norm_tsum_le_tsum_norm (hf_sum s hs).norm).trans
    ((hf_bd s hs).trans (le_max_left B 0))

theorem eventually_abs_le_natCast (k : ℤ) : ∀ᶠ L : ℕ in atTop, |k| ≤ (L : ℤ) := by
  filter_upwards [eventually_ge_atTop k.natAbs] with L hL
  have h : (k.natAbs : ℤ) ≤ (L : ℤ) := Int.ofNat_le.2 hL
  simpa [Int.natCast_natAbs] using h

theorem eq_on_Iic_of_rat {E : Type*} [MetricSpace E] {T : ℝ≥0} {f g : ℝ≥0 → E}
    (hf : ContinuousOn f (Iic T)) (hg : ContinuousOn g (Iic T))
    (hT : f T = g T) (hq : ∀ q : ℚ, f (min T (Real.toNNReal (q : ℝ))) =
      g (min T (Real.toNNReal (q : ℝ)))) :
    ∀ t ≤ T, f t = g t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hT
  · apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨δ₁, hδ₁, hf_cl⟩ := Metric.continuousOn_iff.1 hf t ht (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hg_cl⟩ := Metric.continuousOn_iff.1 hg t ht (ε / 2) (half_pos hε)
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hlt_r : (t : ℝ) < min ((t : ℝ) + δ) (T : ℝ) :=
      lt_min (by linarith) (by exact_mod_cast hlt)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt_r
    have hq_nn : 0 ≤ (q : ℝ) := le_trans (NNReal.coe_nonneg t) hq_lo.le
    set r : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hr_coe : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal (q : ℝ) hq_nn
    have hr_le : r ≤ T := by
      rw [← NNReal.coe_le_coe, hr_coe]
      exact (hq_hi.trans_le (min_le_right _ _)).le
    have hr_eq : min T r = r := min_eq_right hr_le
    have hdist : dist r t < δ := by
      rw [NNReal.dist_eq, hr_coe, abs_of_pos (sub_pos.2 hq_lo)]
      linarith [hq_hi.trans_le (min_le_left _ _)]
    have hfr : dist (f r) (f t) < ε / 2 :=
      hf_cl r hr_le (hdist.trans_le (min_le_left _ _))
    have hgr : dist (g r) (g t) < ε / 2 :=
      hg_cl r hr_le (hdist.trans_le (min_le_right _ _))
    have heq_r : f r = g r := by simpa only [r, hr_eq] using hq q
    calc dist (f t) (g t)
        ≤ dist (f t) (f r) + dist (f r) (g t) := dist_triangle _ _ _
      _ = dist (f r) (f t) + dist (g r) (g t) := by rw [dist_comm (f t), heq_r]
      _ ≤ ε / 2 + ε / 2 := add_le_add hfr.le hgr.le
      _ = ε := add_halves ε

theorem ae_forall_eq_of_L2_and_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℝ≥0} {I W : ℝ≥0 → Ω → ℂ} {J : ℕ → ℝ≥0 → Ω → ℂ}
    (hI_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ I t ω) (Iic T))
    (hW_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ W t ω) (Iic T))
    (hI_sm : ∀ t ≤ T, AEStronglyMeasurable (I t) P)
    (hJ_sm : ∀ (L : ℕ), ∀ t ≤ T, AEStronglyMeasurable (J L t) P)
    (hIJ_int : ∀ (L : ℕ), ∀ t ≤ T, Integrable (fun ω ↦ ‖I t ω - J L t ω‖ ^ 2) P)
    (hIJ_lim : ∀ t ≤ T, Tendsto (fun L : ℕ ↦ ∫ ω, ‖I t ω - J L t ω‖ ^ 2 ∂P) atTop (𝓝 0))
    (hJW_lim : ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun L : ℕ ↦ J L t ω) atTop (𝓝 (W t ω))) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, I t ω = W t ω := by
  have hsingle : ∀ t ≤ T, ∀ᵐ ω ∂P, I t ω = W t ω := by
    intro t ht
    have hW_sm : AEStronglyMeasurable (W t) P :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun L ↦ hJ_sm L t ht)
        (hJW_lim.mono fun ω hω ↦ hω t ht)
    have hdiff_sm : AEStronglyMeasurable (fun ω ↦ I t ω - W t ω) P :=
      (hI_sm t ht).sub hW_sm
    have hm_seq : ∀ L : ℕ,
        AEMeasurable (fun ω ↦ ENNReal.ofReal (‖I t ω - J L t ω‖ ^ 2)) P := fun L ↦
      ((((hI_sm t ht).sub (hJ_sm L t ht)).norm.pow 2).aemeasurable).ennreal_ofReal
    have hliminf_ae : (fun ω ↦ ENNReal.ofReal (‖I t ω - W t ω‖ ^ 2)) =ᵐ[P]
        fun ω ↦ liminf (fun L : ℕ ↦ ENNReal.ofReal (‖I t ω - J L t ω‖ ^ 2)) atTop := by
      filter_upwards [hJW_lim] with ω hω
      have hc : Tendsto (fun L : ℕ ↦ ENNReal.ofReal (‖I t ω - J L t ω‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (‖I t ω - W t ω‖ ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((((tendsto_const_nhds (x := I t ω)).sub (hω t ht)).norm).pow 2)
      exact hc.liminf_eq.symm
    have hlint_zero : (∫⁻ ω, ENNReal.ofReal (‖I t ω - W t ω‖ ^ 2) ∂P) = 0 := by
      refine le_antisymm ?_ zero_le
      calc ∫⁻ ω, ENNReal.ofReal (‖I t ω - W t ω‖ ^ 2) ∂P
          = ∫⁻ ω, liminf (fun L : ℕ ↦ ENNReal.ofReal (‖I t ω - J L t ω‖ ^ 2)) atTop ∂P :=
            lintegral_congr_ae hliminf_ae
        _ ≤ liminf (fun L : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (‖I t ω - J L t ω‖ ^ 2) ∂P) atTop :=
            lintegral_liminf_le' hm_seq
        _ = 0 := by
            have htend : Tendsto
                (fun L : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (‖I t ω - J L t ω‖ ^ 2) ∂P) atTop (𝓝 0) := by
              have h1 : Tendsto
                  (fun L : ℕ ↦ ENNReal.ofReal (∫ ω, ‖I t ω - J L t ω‖ ^ 2 ∂P)) atTop
                  (𝓝 (ENNReal.ofReal 0)) :=
                ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hIJ_lim t ht)
              rw [ENNReal.ofReal_zero] at h1
              refine h1.congr fun L ↦ ?_
              exact (ofReal_integral_eq_lintegral_ofReal (hIJ_int L t ht)
                (Eventually.of_forall fun _ ↦ sq_nonneg _))
            exact htend.liminf_eq
    have hae0 := (lintegral_eq_zero_iff'
      ((hdiff_sm.norm.pow 2).aemeasurable.ennreal_ofReal)).1 hlint_zero
    filter_upwards [hae0] with ω hω
    have hsq0 : ‖I t ω - W t ω‖ ^ 2 = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.1 hω) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
  have hT_ae := hsingle T le_rfl
  have hQ_ae : ∀ᵐ ω ∂P, ∀ q : ℚ,
      I (min T (Real.toNNReal (q : ℝ))) ω = W (min T (Real.toNNReal (q : ℝ))) ω :=
    ae_all_iff.2 fun q ↦ hsingle (min T (Real.toNNReal (q : ℝ))) (min_le_left _ _)
  filter_upwards [hT_ae, hQ_ae] with ω hTω hQω
  exact eq_on_Iic_of_rat (hI_cont ω) (hW_cont ω) hTω hQω

theorem isComplexWienerIntegral_finset_sum {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0} (S : Finset α)
    {Φ : α → ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {I : α → ℝ≥0 → Ω → ℂ}
    (h : ∀ x ∈ S, IsComplexWienerIntegral ℱ P β T (Φ x) (I x)) :
    IsComplexWienerIntegral ℱ P β T
      (fun s ω ↦ ∑ x ∈ S, Φ x s ω) (fun t ω ↦ ∑ x ∈ S, I x t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      convert isComplexWienerIntegral_zero (ℱ := ℱ) (P := P) (T := T) hβ <;> simp
  | insert a s has ih =>
      have ha := h a (Finset.mem_insert_self a s)
      have hs := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
      have hsum := ha.add hβ hs
      have heq_I : (fun t ω ↦ I a t ω + ∑ x ∈ s, I x t ω) =
          fun t ω ↦ ∑ x ∈ insert a s, I x t ω := by
        funext t ω; exact (Finset.sum_insert (f := fun x ↦ I x t ω) has).symm
      rw [heq_I] at hsum
      refine hsum.congr_integrand fun r _ ω ↦ ?_
      exact (Finset.sum_insert (f := fun x ↦ Φ x r ω) has).symm

theorem stopped_eq_self_of_gt_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    {G : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {M : ℝ≥0 → Ω → ℂ}
    (hM : IsComplexWienerIntegral ℱ P β T G M)
    (hG0 : ∀ s ≤ T, ∀ ω, ¬ s ≤ τ ω → G s ω = 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, M (min t (τ ω)) ω = M t ω := by
  have hstop := hM.stopped hβ hτ_le hτ_stop
  refine hstop.ae_forall_eq_of_ae_eq hβ hM (Eventually.of_forall fun ω ↦ ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
  by_cases hle : s.toNNReal ≤ τ ω
  · simp [hle]
  · simp [hle, hG0 s.toNNReal hsT ω hle]

theorem scalar_wiener_tendsto_of_hs_dct {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {G : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {I : ℝ≥0 → Ω → ℂ}
    (hI : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T G I)
    {G_tr : ℕ → ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {J : ℕ → ℝ≥0 → Ω → ℂ}
    (hJ : ∀ L : ℕ, IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T (G_tr L) (J L))
    {Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ0 : Φ0.IsHilbertSchmidt)
    {c : ℝ} (_hc : 0 ≤ c)
    (hbd : ∀ (L : ℕ) (s : ℝ≥0), s ≤ T → ∀ ω (k : ℤ),
      ‖(G s ω - G_tr L s ω) (realFourierBasis k)‖ ≤ c * ‖Φ0 (realFourierBasis k)‖)
    (hlim : ∀ (s : ℝ≥0), s ≤ T → ∀ ω (k : ℤ),
      Tendsto (fun L : ℕ ↦ G_tr L s ω (realFourierBasis k)) atTop
        (𝓝 (G s ω (realFourierBasis k)))) :
    ∀ t ≤ T, Tendsto (fun L : ℕ ↦ ∫ ω, ‖I t ω - J L t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hdiff (L : ℕ) := hI.wSub hβ (hJ L)
  have hΦ0_sum : Summable (fun k : ℤ ↦ ‖Φ0 (realFourierBasis k)‖ ^ 2) :=
    (isHilbertSchmidt_iff_summable_realFourierBasis Φ0).1 hΦ0
  set C0 : ℝ := c ^ 2 * ∑' k : ℤ, ‖Φ0 (realFourierBasis k)‖ ^ 2
  have hsq_eq (L : ℕ) (s : ℝ≥0) (ω : Ω) :
      (G s ω - G_tr L s ω).hilbertSchmidtNorm ^ 2 =
        ∑' k : ℤ, ‖(G s ω - G_tr L s ω) (realFourierBasis k)‖ ^ 2 := by
    rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ realFourierBasis]
    have he : (G s ω - G_tr L s ω).hilbertSchmidtEnergy realFourierBasis =
        ∑' k : ℤ, ENNReal.ofReal (‖(G s ω - G_tr L s ω) (realFourierBasis k)‖ ^ 2) := by
      simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun k ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hsq_le (L : ℕ) (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      (G s ω - G_tr L s ω).hilbertSchmidtNorm ^ 2 ≤ C0 := by
    rw [hsq_eq]
    have hsum_L : Summable (fun k : ℤ ↦ ‖(G s ω - G_tr L s ω) (realFourierBasis k)‖ ^ 2) :=
      (hΦ0_sum.mul_left (c ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd L s hs ω k) 2
    refine (hsum_L.tsum_le_tsum (fun k ↦ ?_) (hΦ0_sum.mul_left (c ^ 2))).trans_eq tsum_mul_left
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd L s hs ω k) 2
  have hsq_lim (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      Tendsto (fun L : ℕ ↦ (G s ω - G_tr L s ω).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq_eq]
    have h0 : Tendsto (fun L : ℕ ↦ ∑' k : ℤ, ‖(G s ω - G_tr L s ω) (realFourierBasis k)‖ ^ 2)
        atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (hΦ0_sum.mul_left (c ^ 2))
        (fun k ↦ ?_) (Eventually.of_forall fun L k ↦ ?_)
      · have hsub_k := ((tendsto_const_nhds (x := G s ω (realFourierBasis k))).sub
          (hlim s hs ω k)).norm.pow 2
        simpa [sub_self] using hsub_k
      · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbd L s hs ω k) 2
    simpa only [tsum_zero] using h0
  have hae_all : ∀ᵐ ω ∂P, ∀ L : ℕ, IntegrableOn
      (fun s : ℝ ↦ (G s.toNNReal ω - G_tr L s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Icc (0 : ℝ) T) :=
    ae_all_iff.2 fun L ↦ (hdiff L).ae_integrableOn_hilbertSchmidtNorm_sq
  have hIcc_lim : ∀ᵐ ω ∂P, Tendsto (fun L : ℕ ↦
      ∫ s in Icc (0 : ℝ) T, (G s.toNNReal ω - G_tr L s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      atTop (𝓝 0) := by
    filter_upwards [hae_all] with ω hω
    have h0 := tendsto_integral_of_dominated_convergence (fun _ ↦ C0)
      (fun L ↦ (hω L).aestronglyMeasurable)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (fun L ↦ (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hsq_le L s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        hsq_lim s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) ω)
    simpa using h0
  have hT_lim : Tendsto (fun L : ℕ ↦ ∫ ω,
      (∫ s in Icc (0 : ℝ) T, (G s.toNNReal ω - G_tr L s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (fun _ ↦ (T : ℝ) * C0)
      (fun L ↦ (hdiff L).integrable_integral_hilbertSchmidtNorm_sq.aestronglyMeasurable)
      (integrable_const _)
      (fun L ↦ (hae_all).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        calc ∫ s in Icc (0 : ℝ) T, (G s.toNNReal ω - G_tr L s.toNNReal ω).hilbertSchmidtNorm ^ 2
            ≤ ∫ _ in Icc (0 : ℝ) T, C0 := setIntegral_mono_on (hω L)
              (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
              fun s hs ↦ hsq_le L s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) ω
          _ = (T : ℝ) * C0 := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (NNReal.coe_nonneg T),
                sub_zero])
      hIcc_lim
    simpa using h0
  intro t ht
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun L ↦ ?_) hT_lim
  rw [(hdiff L).integral_norm_sq_eq ht]
  have ht_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) t, (G s.toNNReal ω - G_tr L s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    exact ((hdiff L).integrable_integral_hilbertSchmidtNorm_sq).mono'
      (by
        have hp := isStronglyProgressiveOn_hilbertSchmidtNorm_sq realFourierBasis
          (hdiff L).isStronglyProgressiveOn (fun r hr ω ↦ (hdiff L).isHilbertSchmidt hr ω)
        exact (hp.stronglyMeasurable_indicator_Icc.integral_prod_left'
          (μ := volume.restrict (Icc (0 : ℝ) t))).aestronglyMeasurable.congr
          (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
            dsimp only
            rw [Set.indicator_of_mem
              (show s ∈ Icc (0 : ℝ) T from ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.2 ht)⟩)]))
      (hae_all.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        exact setIntegral_mono_set (hω L) (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))))
  refine integral_mono_ae ht_int (hdiff L).integrable_integral_hilbertSchmidtNorm_sq
    (hae_all.mono fun ω hω ↦
      setIntegral_mono_set (hω L) (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))))

end Helpers

/-! ### Section 2: Pairwise Step-1 & Step-2 Itô-IBP and Truncated Wiener Approximation -/

section TruncatedItoApprox

/-- Pairwise Step-1 and Step-2 stochastic integration-by-parts identities together with
$L^2(\Omega)$ convergence of the truncated finite-sum stochastic integrals to mode `n` of
`I2 + (I31 + I32)`. -/
theorem stopped_trunc_ito_approx {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {K : ℝ} (hK : 1 ≤ K) (M : Option ℕ)
    {T : ℝ≥0} {R0 : ℝ} (hR0 : 0 ≤ R0) (u₀ : RealHSpaceZero 0)
    {Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ0 : Φ0.IsHilbertSchmidt)
    {Ψinter v : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hv_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (v t))
    (hv_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T))
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (hv_le_stop : ∀ ω, ∀ s ≤ τ ω, ‖v s ω‖ ≤ R0)
    (hv_int2 : Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 2) P)
    (hv0_ae : ∀ᵐ ω ∂P, v 0 ω = u₀)
    (hrep : ∀ k : ℤ, ComplexBoundedItoRepOn ℱ P β T
      (fun t ω ↦ (v (min t (τ ω)) ω).coeff k)
      (fun s ω ↦ if s ≤ τ ω then opN1Coeff M (s : ℝ) (v s ω).coeff (v s ω).coeff k else 0)
      (fun s ω ↦ if s ≤ τ ω then (modeEvalRealCLM 0 (s : ℝ) k).comp Φ0 else 0)
      (fun t ω ↦ (Ψinter (min t (τ ω)) ω).coeff k))
    {I2 I31 I32 : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hI2 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (v r ω) Φ0 else 0) I2)
    (hI31 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma31 K M (r : ℝ) (v r ω) (v r ω) Φ0 else 0) I31)
    (hI32 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma32 K M (r : ℝ) (v r ω) (v r ω) Φ0 else 0) I32)
    (n : ℤ) :
    ∃ (I2L : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0)
      (M1_term : ℤ → ℝ≥0 → Ω → ℂ) (M3_term : (ℤ × ℤ) → ℝ≥0 → Ω → ℂ),
      (∀ (L : ℕ), ∀ t ≤ T, AEStronglyMeasurable
        (fun ω ↦ (I2L L t ω).coeff n + ∑ p ∈ step2Finset L K M n, M3_term p t ω) P) ∧
      (∀ (L : ℕ), ∀ t ≤ T, Integrable
        (fun ω ↦ ‖((I2 t ω).coeff n + ((I31 t ω).coeff n + (I32 t ω).coeff n)) -
          ((I2L L t ω).coeff n + ∑ p ∈ step2Finset L K M n, M3_term p t ω)‖ ^ 2) P) ∧
      (∀ t ≤ T, Tendsto (fun L : ℕ ↦ ∫ ω,
        ‖((I2 t ω).coeff n + ((I31 t ω).coeff n + (I32 t ω).coeff n)) -
          ((I2L L t ω).coeff n + ∑ p ∈ step2Finset L K M n, M3_term p t ω)‖ ^ 2 ∂P)
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ n₁ : ℤ, memA1c K M n n₁ (n - n₁) → ∀ t ≤ T,
        (-Complex.I * (n : ℂ)) *
          (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            oscPhase s (modulation n n₁ (n - n₁)) *
              ((v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁))) =
        (oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) (modulation n n₁ (n - n₁)) /
            (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
            (v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁) -
          1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
            u₀.coeff n₁ * u₀.coeff (n - n₁)) +
        (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
          -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
            (oscPhase s (modulation n n₁ (n - n₁)) *
              ((v s.toNNReal ω).coeff n₁ *
                  opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
                (v s.toNNReal ω).coeff (n - n₁) *
                  opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁ +
                hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                  ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0)))) +
        M1_term n₁ t ω) ∧
      (∀ᵐ ω ∂P, ∀ p : ℤ × ℤ, memA2c K M n p.1 p.2 (n - p.1 - p.2) → ∀ t ≤ T,
        ((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) *
          (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
              ((v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                (v s.toNNReal ω).coeff (n - p.1 - p.2))) =
        (-(2 / 9 : ℂ) *
            (oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
              (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                ((n - p.2 : ℤ) : ℂ)) *
              (v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
              (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)) -
          (-(2 / 9 : ℂ) *
            (1 / (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
              u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2)))) +
        (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
          ((2 / 9 : ℂ) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ))) *
            (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
              (((v s.toNNReal ω).coeff p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.1 +
                  (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.2) +
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                  opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                    (n - p.1 - p.2) +
                ((v s.toNNReal ω).coeff (n - p.1 - p.2) *
                    hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                      ((modeEvalRealCLM 0 s p.2).comp Φ0) +
                  (v s.toNNReal ω).coeff p.2 *
                    hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                      ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
                  (v s.toNNReal ω).coeff p.1 *
                    hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                      ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0))))) +
        M3_term p t ω) ∧
      (∀ᵐ ω ∂P, ∀ (L : ℕ), ∀ t ≤ T,
        (∑ n₁ ∈ step1Finset L K M n, M1_term n₁ t ω) = (I2L L t ω).coeff n) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hK0 : 0 ≤ K := by linarith
  let Ln : RealHSpaceZero 0 →L[ℝ] ℂ := RealHSpaceZero.coeffCLM 0 n
  have hI2L_all (L : ℕ) := stopped_stochInt_opGamma2_sub_trunc_le hβ L K M hΦ0 hτ_le hτ_stop
    hv_adapt hv_cont hv_int2
  choose I2L hI2L using fun L ↦ (hI2L_all L).1
  have hI2L_lim : ∀ t ≤ T,
      Tendsto (fun L : ℕ ↦ ∫ ω, ‖(I2 t ω).coeff n - (I2L L t ω).coeff n‖ ^ 2 ∂P)
        atTop (𝓝 0) := by
    intro t ht
    let CL : ℕ → ℝ := fun L ↦
      (4 * constGamma2Tail ^ 2) * ((L : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (T : ℝ) *
        Φ0.hilbertSchmidtNorm ^ 2 * ∫ ω, stoppedSupNorm v τ ω ^ 2 ∂P
    have hCL_lim : Tendsto CL atTop (𝓝 0) := by
      have hrpow : Tendsto (fun L : ℕ ↦ ((L : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := ((hrpow.const_mul (4 * constGamma2Tail ^ 2)).mul_const (T : ℝ)).mul_const
        (Φ0.hilbertSchmidtNorm ^ 2) |>.mul_const (∫ ω, stoppedSupNorm v τ ω ^ 2 ∂P)
      simpa [CL] using h1
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun L ↦ ?_) hCL_lim
    have hbd := (hI2L_all L).2 hI2 (hI2L L)
    refine le_trans ?_ hbd
    have hsub_sup := (hI2.wSub hβ (hI2L L)).hasContinuousSupMoment
    have hint_s : Integrable (fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖I2 r ω - I2L L r ω‖) '' Iic T) ^ 2)
        P := hsub_sup.memLp_sSup_norm.integrable_sq
    have hint_n : Integrable (fun ω ↦ ‖(I2 t ω).coeff n - (I2L L t ω).coeff n‖ ^ 2) P := by
      simpa only [Ln, RealHSpaceZero.coeffCLM_apply] using
        (((hI2.comp_left hβ Ln).wSub hβ ((hI2L L).comp_left hβ Ln)).hasContinuousSupMoment
          |>.memLp_eval ht).norm.integrable_sq
    refine integral_mono hint_n hint_s fun ω ↦ ?_
    have hcn : ‖(I2 t ω).coeff n - (I2L L t ω).coeff n‖ ≤ ‖I2 t ω - I2L L t ω‖ := by
      rw [← RealHSpaceZero.coeff_sub]
      have hsq : ‖(I2 t ω - I2L L t ω).coeff n‖ ^ 2 ≤ ‖I2 t ω - I2L L t ω‖ ^ 2 := by
        have hle := (RealHSpace.hasSum_norm_sq (I2 t ω - I2L L t ω).1).summable.le_tsum n
          fun _ _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
        rw [(RealHSpace.hasSum_norm_sq (I2 t ω - I2L L t ω).1).tsum_eq] at hle
        simpa [TauCeti.CircleSobolev.weight_zero_left, RealHSpaceZero.coeff] using hle
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hcn.trans (norm_le_sSup_image_Iic ht (hsub_sup.continuousOn_path ω))) 2
  have hibp1 : ∀ n₁ : ℤ, memA1c K M n n₁ (n - n₁) →
      ∃ M1 : ℝ≥0 → Ω → ℂ,
        IsComplexWienerIntegral ℱ P β T
          (fun s ω ↦ if s ≤ τ ω then
            ((-Complex.I * (n : ℂ)) *
              (-(oscPhase (s : ℝ) (modulation n n₁ (n - n₁)) /
                (Complex.I * (modulation n n₁ (n - n₁) : ℂ))))) •
              ((v s ω).coeff n₁ • ((modeEvalRealCLM 0 (s : ℝ) (n - n₁)).comp Φ0) +
                (v s ω).coeff (n - n₁) • ((modeEvalRealCLM 0 (s : ℝ) n₁).comp Φ0))
            else 0) M1 ∧
        (∀ᵐ ω ∂P, ∀ t ≤ T,
          (-Complex.I * (n : ℂ)) *
            (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
              oscPhase s (modulation n n₁ (n - n₁)) *
                ((v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁))) =
          (oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) (modulation n n₁ (n - n₁)) /
              (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
              (v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁) -
            1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
              u₀.coeff n₁ * u₀.coeff (n - n₁)) +
          (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
              (oscPhase s (modulation n n₁ (n - n₁)) *
                ((v s.toNNReal ω).coeff n₁ *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
                  (v s.toNNReal ω).coeff (n - n₁) *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁ +
                  hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                    ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0)))) +
          M1 t ω) := by
    intro n₁ hmA
    have hμ := memA1c_modulation_ne_zero hK0 hmA
    obtain ⟨M0, hM0_w, _, hM0_eq⟩ :=
      complex_ito_ibp_prod2 hβ hμ (hrep n₁) (hrep (n - n₁))
    let M1 : ℝ≥0 → Ω → ℂ := fun t ω ↦ (-Complex.I * (n : ℂ)) * M0 t ω
    have hM1_w : IsComplexWienerIntegral ℱ P β T
        (fun s ω ↦ if s ≤ τ ω then
          ((-Complex.I * (n : ℂ)) *
            (-(oscPhase (s : ℝ) (modulation n n₁ (n - n₁)) /
              (Complex.I * (modulation n n₁ (n - n₁) : ℂ))))) •
            ((v s ω).coeff n₁ • ((modeEvalRealCLM 0 (s : ℝ) (n - n₁)).comp Φ0) +
              (v s ω).coeff (n - n₁) • ((modeEvalRealCLM 0 (s : ℝ) n₁).comp Φ0))
          else 0) M1 := by
      refine (hM0_w.smul hβ (-Complex.I * (n : ℂ))).congr_integrand fun s _ ω ↦ ?_
      by_cases hs : s ≤ τ ω
      · simp only [hs, ↓reduceIte, min_eq_left hs]
        ext f; simp only [smul_apply, add_apply, smul_eq_mul]; ring
      · simp [hs]
    have hM1_stop := stopped_eq_self_of_gt_zero hβ hτ_le hτ_stop hM1_w fun s _ ω hs ↦ by
      simp [hs]
    have hpre := step1_prefactor_eq hK0 hmA
    refine ⟨M1, hM1_w, ?_⟩
    filter_upwards [hM0_eq, hM1_stop, hv0_ae] with ω heq hst hv0 t ht
    have ht' : min t (τ ω) ≤ T := (min_le_right t (τ ω)).trans (hτ_le ω)
    have heq_t := congrArg (fun z : ℂ ↦ (-Complex.I * (n : ℂ)) * z) (heq (min t (τ ω)) ht')
    have h0_eq : (v (min 0 (τ ω)) ω).coeff n₁ * (v (min 0 (τ ω)) ω).coeff (n - n₁) =
        u₀.coeff n₁ * u₀.coeff (n - n₁) := by simp [hv0]
    have hmin_idem : min (min t (τ ω)) (τ ω) = min t (τ ω) :=
      min_eq_left (min_le_right t (τ ω))
    have hlhs : (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
        oscPhase (s.toNNReal : ℝ) (modulation n n₁ (n - n₁)) *
          ((v (min s.toNNReal (τ ω)) ω).coeff n₁ *
            (v (min s.toNNReal (τ ω)) ω).coeff (n - n₁))) =
        ∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
          oscPhase s (modulation n n₁ (n - n₁)) *
            ((v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁)) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
        have hs_le : s.toNNReal ≤ τ ω :=
          (Real.toNNReal_le_iff_le_coe.2 hs.2).trans (min_le_right t (τ ω))
        rw [hs_nn, min_eq_left hs_le]
    have hrhs_int : (-Complex.I * (n : ℂ)) *
        (-(1 / (Complex.I * (modulation n n₁ (n - n₁) : ℂ))) *
          ∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            oscPhase (s.toNNReal : ℝ) (modulation n n₁ (n - n₁)) *
              ((v (min s.toNNReal (τ ω)) ω).coeff n₁ *
                  (if s.toNNReal ≤ τ ω then
                    opN1Coeff M (s.toNNReal : ℝ) (v s.toNNReal ω).coeff
                      (v s.toNNReal ω).coeff (n - n₁) else 0) +
                (v (min s.toNNReal (τ ω)) ω).coeff (n - n₁) *
                  (if s.toNNReal ≤ τ ω then
                    opN1Coeff M (s.toNNReal : ℝ) (v s.toNNReal ω).coeff
                      (v s.toNNReal ω).coeff n₁ else 0) +
                hsCovarComplex
                  (if s.toNNReal ≤ τ ω then
                    (modeEvalRealCLM 0 (s.toNNReal : ℝ) n₁).comp Φ0 else 0)
                  (if s.toNNReal ≤ τ ω then
                    (modeEvalRealCLM 0 (s.toNNReal : ℝ) (n - n₁)).comp Φ0 else 0))) =
        ∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
          -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
            (oscPhase s (modulation n n₁ (n - n₁)) *
              ((v s.toNNReal ω).coeff n₁ *
                  opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
                (v s.toNNReal ω).coeff (n - n₁) *
                  opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁ +
                hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                  ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0))) := by
      rw [← mul_assoc, show (-Complex.I * (n : ℂ)) *
          -(1 / (Complex.I * (modulation n n₁ (n - n₁) : ℂ))) =
        -((-Complex.I * (n : ℂ)) / (Complex.I * (modulation n n₁ (n - n₁) : ℂ))) by ring,
        hpre, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
      have hs_le : s.toNNReal ≤ τ ω :=
        (Real.toNNReal_le_iff_le_coe.2 hs.2).trans (min_le_right t (τ ω))
      simp only [hs_le, ↓reduceIte, min_eq_left hs_le, hs_nn]
    rw [hlhs, h0_eq, hmin_idem] at heq_t
    have hM1_eq : (-Complex.I * (n : ℂ)) * M0 (min t (τ ω)) ω = M1 t ω := hst t ht
    have hbd_eq : (-Complex.I * (n : ℂ)) *
        ((oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) (modulation n n₁ (n - n₁)) *
            ((v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁)) -
          u₀.coeff n₁ * u₀.coeff (n - n₁)) /
          (Complex.I * (modulation n n₁ (n - n₁) : ℂ))) =
        oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) (modulation n n₁ (n - n₁)) /
            (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
            (v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁) -
          1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
            u₀.coeff n₁ * u₀.coeff (n - n₁) := by
      calc _ = ((-Complex.I * (n : ℂ)) / (Complex.I * (modulation n n₁ (n - n₁) : ℂ))) *
            (oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) (modulation n n₁ (n - n₁)) *
              ((v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁)) -
            u₀.coeff n₁ * u₀.coeff (n - n₁)) := by ring
        _ = _ := by rw [hpre]; ring
    linear_combination heq_t + hbd_eq + hrhs_int + hM1_eq
  have hibp2 : ∀ p : ℤ × ℤ, memA2c K M n p.1 p.2 (n - p.1 - p.2) →
      ∃ M3 : ℝ≥0 → Ω → ℂ,
        IsComplexWienerIntegral ℱ P β T
          (fun s ω ↦ if s ≤ τ ω then
            (((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) *
              (-(oscPhase (s : ℝ) (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                (Complex.I * ((-3 * (p.1 + p.2) * (n - p.1) * (n - p.2) : ℤ) : ℂ))))) •
              (((v s ω).coeff p.2 * (v s ω).coeff (n - p.1 - p.2)) •
                  ((modeEvalRealCLM 0 (s : ℝ) p.1).comp Φ0) +
                ((v s ω).coeff p.1 * (v s ω).coeff (n - p.1 - p.2)) •
                  ((modeEvalRealCLM 0 (s : ℝ) p.2).comp Φ0) +
                ((v s ω).coeff p.1 * (v s ω).coeff p.2) •
                  ((modeEvalRealCLM 0 (s : ℝ) (n - p.1 - p.2)).comp Φ0))
            else 0) M3 ∧
        (∀ᵐ ω ∂P, ∀ t ≤ T,
          ((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) *
            (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
              oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                ((v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                  (v s.toNNReal ω).coeff (n - p.1 - p.2))) =
          (-(2 / 9 : ℂ) *
              (oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                (v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
                (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)) -
            (-(2 / 9 : ℂ) *
              (1 / (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                  ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2)))) +
          (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            ((2 / 9 : ℂ) /
              (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                ((n - p.2 : ℤ) : ℂ))) *
              (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                (((v s.toNNReal ω).coeff p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.1 +
                    (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.2) +
                  (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                      (n - p.1 - p.2) +
                  ((v s.toNNReal ω).coeff (n - p.1 - p.2) *
                      hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                        ((modeEvalRealCLM 0 s p.2).comp Φ0) +
                    (v s.toNNReal ω).coeff p.2 *
                      hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                        ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
                    (v s.toNNReal ω).coeff p.1 *
                      hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                        ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0))))) +
          M3 t ω) := by
    intro p hmA2c
    have hν := memA2c_phase_ne_zero hK0 hmA2c
    obtain ⟨M0, hM0_w, _, hM0_eq⟩ :=
      complex_ito_ibp_prod3 hβ hν (hrep p.1) (hrep p.2) (hrep (n - p.1 - p.2))
    let cp : ℂ := (2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)
    let M3 : ℝ≥0 → Ω → ℂ := fun t ω ↦ cp * M0 t ω
    have hM3_w : IsComplexWienerIntegral ℱ P β T
        (fun s ω ↦ if s ≤ τ ω then
          (cp *
            (-(oscPhase (s : ℝ) (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
              (Complex.I * ((-3 * (p.1 + p.2) * (n - p.1) * (n - p.2) : ℤ) : ℂ))))) •
            (((v s ω).coeff p.2 * (v s ω).coeff (n - p.1 - p.2)) •
                ((modeEvalRealCLM 0 (s : ℝ) p.1).comp Φ0) +
              ((v s ω).coeff p.1 * (v s ω).coeff (n - p.1 - p.2)) •
                ((modeEvalRealCLM 0 (s : ℝ) p.2).comp Φ0) +
              ((v s ω).coeff p.1 * (v s ω).coeff p.2) •
                ((modeEvalRealCLM 0 (s : ℝ) (n - p.1 - p.2)).comp Φ0))
          else 0) M3 := by
      refine (hM0_w.smul hβ cp).congr_integrand fun s _ ω ↦ ?_
      by_cases hs : s ≤ τ ω
      · simp only [hs, ↓reduceIte, min_eq_left hs]
        ext f; simp only [smul_apply, add_apply, smul_eq_mul]; ring
      · simp [hs]
    have hM3_stop := stopped_eq_self_of_gt_zero hβ hτ_le hτ_stop hM3_w fun s _ ω hs ↦ by
      simp [hs]
    have hpre := step2_prefactor_eq hK0 hmA2c
    refine ⟨M3, hM3_w, ?_⟩
    filter_upwards [hM0_eq, hM3_stop, hv0_ae] with ω heq hst hv0 t ht
    have ht' : min t (τ ω) ≤ T := (min_le_right t (τ ω)).trans (hτ_le ω)
    have heq_t := congrArg (fun z : ℂ ↦ cp * z) (heq (min t (τ ω)) ht')
    have h0_eq : (v (min 0 (τ ω)) ω).coeff p.1 * (v (min 0 (τ ω)) ω).coeff p.2 *
        (v (min 0 (τ ω)) ω).coeff (n - p.1 - p.2) =
        u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2) := by simp [hv0]
    have hmin_idem : min (min t (τ ω)) (τ ω) = min t (τ ω) :=
      min_eq_left (min_le_right t (τ ω))
    have hlhs : (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
        oscPhase (s.toNNReal : ℝ) (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
          ((v (min s.toNNReal (τ ω)) ω).coeff p.1 *
            (v (min s.toNNReal (τ ω)) ω).coeff p.2 *
            (v (min s.toNNReal (τ ω)) ω).coeff (n - p.1 - p.2))) =
        ∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
          oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
            ((v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
              (v s.toNNReal ω).coeff (n - p.1 - p.2)) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
        have hs_le : s.toNNReal ≤ τ ω :=
          (Real.toNNReal_le_iff_le_coe.2 hs.2).trans (min_le_right t (τ ω))
        rw [hs_nn, min_eq_left hs_le]
    set ν : ℤ := -3 * (p.1 + p.2) * (n - p.1) * (n - p.2)
    set Dp : ℂ := ((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
      ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)
    have hrhs_int : cp *
        (-(1 / (Complex.I * (ν : ℂ))) *
          ∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            oscPhase (s.toNNReal : ℝ) ν *
              ((v (min s.toNNReal (τ ω)) ω).coeff p.2 *
                  (v (min s.toNNReal (τ ω)) ω).coeff (n - p.1 - p.2) *
                  (if s.toNNReal ≤ τ ω then
                    opN1Coeff M (s.toNNReal : ℝ) (v s.toNNReal ω).coeff
                      (v s.toNNReal ω).coeff p.1 else 0) +
                (v (min s.toNNReal (τ ω)) ω).coeff p.1 *
                  (v (min s.toNNReal (τ ω)) ω).coeff (n - p.1 - p.2) *
                  (if s.toNNReal ≤ τ ω then
                    opN1Coeff M (s.toNNReal : ℝ) (v s.toNNReal ω).coeff
                      (v s.toNNReal ω).coeff p.2 else 0) +
                (v (min s.toNNReal (τ ω)) ω).coeff p.1 *
                  (v (min s.toNNReal (τ ω)) ω).coeff p.2 *
                  (if s.toNNReal ≤ τ ω then
                    opN1Coeff M (s.toNNReal : ℝ) (v s.toNNReal ω).coeff
                      (v s.toNNReal ω).coeff (n - p.1 - p.2) else 0) +
                (v (min s.toNNReal (τ ω)) ω).coeff (n - p.1 - p.2) *
                  hsCovarComplex
                    (if s.toNNReal ≤ τ ω then
                      (modeEvalRealCLM 0 (s.toNNReal : ℝ) p.1).comp Φ0 else 0)
                    (if s.toNNReal ≤ τ ω then
                      (modeEvalRealCLM 0 (s.toNNReal : ℝ) p.2).comp Φ0 else 0) +
                (v (min s.toNNReal (τ ω)) ω).coeff p.2 *
                  hsCovarComplex
                    (if s.toNNReal ≤ τ ω then
                      (modeEvalRealCLM 0 (s.toNNReal : ℝ) p.1).comp Φ0 else 0)
                    (if s.toNNReal ≤ τ ω then
                      (modeEvalRealCLM 0 (s.toNNReal : ℝ) (n - p.1 - p.2)).comp Φ0 else 0) +
                (v (min s.toNNReal (τ ω)) ω).coeff p.1 *
                  hsCovarComplex
                    (if s.toNNReal ≤ τ ω then
                      (modeEvalRealCLM 0 (s.toNNReal : ℝ) p.2).comp Φ0 else 0)
                    (if s.toNNReal ≤ τ ω then
                      (modeEvalRealCLM 0 (s.toNNReal : ℝ) (n - p.1 - p.2)).comp Φ0 else 0))) =
        ∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
          ((2 / 9 : ℂ) / Dp) *
            (oscPhase s ν *
              (((v s.toNNReal ω).coeff p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.1 +
                  (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.2) +
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                  opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                    (n - p.1 - p.2) +
                ((v s.toNNReal ω).coeff (n - p.1 - p.2) *
                    hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                      ((modeEvalRealCLM 0 s p.2).comp Φ0) +
                  (v s.toNNReal ω).coeff p.2 *
                    hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                      ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
                  (v s.toNNReal ω).coeff p.1 *
                    hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                      ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0)))) := by
      have hc_neg : cp * -(1 / (Complex.I * (ν : ℂ))) = (2 / 9 : ℂ) / Dp := by
        calc cp * -(1 / (Complex.I * (ν : ℂ)))
            = -(cp / (Complex.I * (ν : ℂ))) := by ring
          _ = -(-(2 / 9 : ℂ) / Dp) := by rw [hpre]
          _ = (2 / 9 : ℂ) / Dp := by ring
      rw [← mul_assoc, hc_neg, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
      have hs_le : s.toNNReal ≤ τ ω :=
        (Real.toNNReal_le_iff_le_coe.2 hs.2).trans (min_le_right t (τ ω))
      simp only [hs_le, ↓reduceIte, min_eq_left hs_le, hs_nn]
      ring
    rw [hlhs, h0_eq, hmin_idem] at heq_t
    have hM3_eq : cp * M0 (min t (τ ω)) ω = M3 t ω := hst t ht
    have hbd_eq : cp *
        ((oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) ν *
            ((v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
              (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)) -
          u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2)) /
          (Complex.I * (ν : ℂ))) =
        -(2 / 9 : ℂ) *
            (oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) ν / Dp *
              (v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
              (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)) -
          (-(2 / 9 : ℂ) *
            (1 / Dp * u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2))) := by
      calc _ = (cp / (Complex.I * (ν : ℂ))) *
            (oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) ν *
              ((v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
                (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)) -
            u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2)) := by ring
        _ = _ := by rw [hpre]; ring
    linear_combination heq_t + hbd_eq + hrhs_int + hM3_eq
  let M1_term : (n₁ : ℤ) → ℝ≥0 → Ω → ℂ := fun n₁ ↦
    if h : memA1c K M n n₁ (n - n₁) then (hibp1 n₁ h).choose else 0
  let Φ1_term : (n₁ : ℤ) → ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ) := fun n₁ s ω ↦
    if memA1c K M n n₁ (n - n₁) then
      if s ≤ τ ω then
        ((-Complex.I * (n : ℂ)) *
          (-(oscPhase (s : ℝ) (modulation n n₁ (n - n₁)) /
            (Complex.I * (modulation n n₁ (n - n₁) : ℂ))))) •
          ((v s ω).coeff n₁ • ((modeEvalRealCLM 0 (s : ℝ) (n - n₁)).comp Φ0) +
            (v s ω).coeff (n - n₁) • ((modeEvalRealCLM 0 (s : ℝ) n₁).comp Φ0))
        else 0
    else 0
  have hM1_w_all : ∀ n₁ : ℤ, IsComplexWienerIntegral ℱ P β T (Φ1_term n₁) (M1_term n₁) := by
    intro n₁
    by_cases hm : memA1c K M n n₁ (n - n₁)
    · dsimp only [M1_term, Φ1_term]; simp only [hm, ↓reduceDIte, ↓reduceIte]
      exact (hibp1 n₁ hm).choose_spec.1
    · dsimp only [M1_term, Φ1_term]; simp only [hm, ↓reduceDIte, ↓reduceIte]
      exact isComplexWienerIntegral_zero hβ
  have hJ2_eq_I2L : ∀ L : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      (∑ n₁ ∈ step1Finset L K M n, M1_term n₁ t ω) = (I2L L t ω).coeff n := by
    intro L
    have hsum_w := isComplexWienerIntegral_finset_sum hβ (step1Finset L K M n)
      (fun n₁ _ ↦ hM1_w_all n₁)
    have hI2L_n : IsComplexWienerIntegral ℱ P β T
        (fun s ω ↦ if s ≤ τ ω then Ln.comp (opGamma2Trunc L K M (s : ℝ) (v s ω) Φ0) else 0)
        (fun t ω ↦ (I2L L t ω).coeff n) := by
      rw [isComplexWienerIntegral_iff_cylindrical hβ]
      have hfn : (fun t ω ↦ (I2L L t ω).coeff n) = fun t ω ↦ Ln (I2L L t ω) := by
        funext t ω; exact (RealHSpaceZero.coeffCLM_apply n (I2L L t ω)).symm
      rw [hfn]
      refine ((hI2L L).comp_left hβ Ln).congr_integrand fun s _ ω ↦ ?_
      by_cases hs : s ≤ τ ω <;> simp [hs]
    refine hsum_w.ae_forall_eq_of_ae_eq hβ hI2L_n (Eventually.of_forall fun ω ↦ ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    ext f
    by_cases hs : s.toNNReal ≤ τ ω
    · simp only [sum_apply, Φ1_term, hs, ↓reduceIte,
        ContinuousLinearMap.comp_apply, Ln, RealHSpaceZero.coeffCLM_apply]
      rw [← step1_stoch_trunc_eq L hK0 M (s.toNNReal : ℝ) (v s.toNNReal ω) Φ0 f n]
      refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
      have hm := ((mem_step1Finset_iff L K M n n₁).1 hn₁).1
      simp [hm]; ring
    · simp [Φ1_term, hs]
  let M3_term : (ℤ × ℤ) → ℝ≥0 → Ω → ℂ := fun p ↦
    if h : memA2c K M n p.1 p.2 (n - p.1 - p.2) then (hibp2 p h).choose else 0
  let Φ3_term : (ℤ × ℤ) → ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ) := fun p s ω ↦
    if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      if s ≤ τ ω then
        (((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) *
          (-(oscPhase (s : ℝ) (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
            (Complex.I * ((-3 * (p.1 + p.2) * (n - p.1) * (n - p.2) : ℤ) : ℂ))))) •
          (((v s ω).coeff p.2 * (v s ω).coeff (n - p.1 - p.2)) •
              ((modeEvalRealCLM 0 (s : ℝ) p.1).comp Φ0) +
            ((v s ω).coeff p.1 * (v s ω).coeff (n - p.1 - p.2)) •
              ((modeEvalRealCLM 0 (s : ℝ) p.2).comp Φ0) +
            ((v s ω).coeff p.1 * (v s ω).coeff p.2) •
              ((modeEvalRealCLM 0 (s : ℝ) (n - p.1 - p.2)).comp Φ0))
        else 0
    else 0
  have hM3_w_all : ∀ p : ℤ × ℤ, IsComplexWienerIntegral ℱ P β T (Φ3_term p) (M3_term p) := by
    intro p
    by_cases hm : memA2c K M n p.1 p.2 (n - p.1 - p.2)
    · dsimp only [M3_term, Φ3_term]; simp only [hm, ↓reduceDIte, ↓reduceIte]
      exact (hibp2 p hm).choose_spec.1
    · dsimp only [M3_term, Φ3_term]; simp only [hm, ↓reduceDIte, ↓reduceIte]
      exact isComplexWienerIntegral_zero hβ
  let J3 : ℕ → ℝ≥0 → Ω → ℂ := fun L t ω ↦ ∑ p ∈ step2Finset L K M n, M3_term p t ω
  let G3_trunc : ℕ → ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ) :=
    fun L s ω ↦ ∑ p ∈ step2Finset L K M n, Φ3_term p s ω
  have hJ3_cyl : ∀ L : ℕ,
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T (G3_trunc L) (J3 L) := fun L ↦
    (isComplexWienerIntegral_finset_sum hβ (step2Finset L K M n)
      (fun p _ ↦ hM3_w_all p)).isCylindricalHSWienerIntegral hβ
  let G3_full : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ) := fun s ω ↦
    if s ≤ τ ω then
      Ln.comp (opGamma31 K M (s : ℝ) (v s ω) (v s ω) Φ0 +
        opGamma32 K M (s : ℝ) (v s ω) (v s ω) Φ0)
    else 0
  have hI3_full : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T G3_full
      (fun t ω ↦ (I31 t ω).coeff n + (I32 t ω).coeff n) := by
    have hfn : (fun t ω ↦ (I31 t ω).coeff n + (I32 t ω).coeff n) =
        fun t ω ↦ Ln (I31 t ω + I32 t ω) := by
      funext t ω; simp [Ln]
    rw [hfn]
    refine (((hI31.wAdd hβ hI32).comp_left hβ Ln)).congr_integrand fun s _ ω ↦ ?_
    dsimp only [G3_full]
    by_cases hs : s ≤ τ ω <;> simp [hs]
  have hI3_lim : ∀ t ≤ T,
      Tendsto (fun L : ℕ ↦ ∫ ω, ‖((I31 t ω).coeff n + (I32 t ω).coeff n) - J3 L t ω‖ ^ 2 ∂P)
        atTop (𝓝 0) := by
    set W2 : ℝ := ∑' m : ℤ, TauCeti.CircleSobolev.weight (-2) m
    have hW2 : 0 ≤ W2 := tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
    refine scalar_wiener_tendsto_of_hs_dct hβ hI3_full hJ3_cyl hΦ0
      (c := (8 / 3 : ℝ) * W2 * R0 ^ 2) (by positivity) (fun L s hsT ω k ↦ ?_)
      (fun s hsT ω k ↦ ?_)
    · dsimp only [G3_full, G3_trunc]
      rw [sub_apply]
      by_cases hs : s ≤ τ ω
      · have hv_s : ‖v s ω‖ ≤ R0 := hv_le_stop ω s hs
        let g := Φ0 (realFourierBasis k)
        simp only [hs, ↓reduceIte, ContinuousLinearMap.comp_apply, Ln,
          RealHSpaceZero.coeffCLM_apply, add_apply, RealHSpaceZero.coeff_add,
          coeff_opGamma31 le_rfl hK0, coeff_opGamma32 le_rfl hK0, sum_apply]
        have htrunc : (∑ p ∈ step2Finset L K M n, Φ3_term p s ω (realFourierBasis k)) =
            (4 / 9 : ℂ) *
              (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                  oscPhase (s : ℝ) (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
                    (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                      ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                    (v s ω).coeff p.1 * (v s ω).coeff (n - p.1 - p.2) * g.coeff p.2
                else 0) else 0) +
            (2 / 9 : ℂ) *
              (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                  oscPhase (s : ℝ) (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) +
                      (n - p.1 - p.2) ^ 3)) /
                    (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                      ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                    (v s ω).coeff p.1 * (v s ω).coeff p.2 * g.coeff (n - p.1 - p.2)
                else 0) else 0) := by
          rw [← step2_stoch_trunc_eq L hK0 M (s : ℝ) (v s ω) Φ0 (realFourierBasis k) n]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hm := ((mem_step2Finset_iff L K M n p).1 hp).1
          simp [Φ3_term, hm, hs]; ring
        rw [htrunc, opGamma31Coeff_def, opGamma32Coeff_def]
        have hs31 := (opGamma31Coeff_l2s_bound le_rfl hK0 M (s : ℝ)
          (summable_coeff_realHSpaceZero (v s ω))
          (summable_coeff_realHSpaceZero (v s ω)) (summable_coeff_realHSpace g)).1 n
        have hs32 := (opGamma32Coeff_l2s_bound le_rfl hK0 M (s : ℝ)
          (summable_coeff_realHSpaceZero (v s ω))
          (summable_coeff_realHSpaceZero (v s ω)) (summable_coeff_realHSpace g)).1 n
        have hs31L : Summable (fun p : ℤ × ℤ ↦ if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase (s : ℝ) (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                  ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                (v s ω).coeff p.1 * (v s ω).coeff (n - p.1 - p.2) * g.coeff p.2
            else 0) else 0) :=
          Summable.of_norm_bounded hs31.norm fun p ↦ by
            by_cases hL : |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) <;> simp [hL, norm_nonneg]
        have hs32L : Summable (fun p : ℤ × ℤ ↦ if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase (s : ℝ) (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) +
                  (n - p.1 - p.2) ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                  ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                (v s ω).coeff p.1 * (v s ω).coeff p.2 * g.coeff (n - p.1 - p.2)
            else 0) else 0) :=
          Summable.of_norm_bounded hs32.norm fun p ↦ by
            by_cases hL : |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) <;> simp [hL, norm_nonneg]
        have hrew : ∀ a₁ a₂ b₁ b₂ : ℂ,
            ((4 / 9 : ℂ) * a₁ + (2 / 9 : ℂ) * a₂) - ((4 / 9 : ℂ) * b₁ + (2 / 9 : ℂ) * b₂) =
              (4 / 9 : ℂ) * (a₁ - b₁) + (2 / 9 : ℂ) * (a₂ - b₂) := fun _ _ _ _ ↦ by ring
        rw [hrew, ← hs31.tsum_sub hs31L, ← hs32.tsum_sub hs32L]
        refine (norm_add_le _ _).trans
          ((add_le_add (b := (16 / 9 : ℝ) * W2 * R0 ^ 2 * ‖g‖)
            (d := (8 / 9 : ℝ) * W2 * R0 ^ 2 * ‖g‖) ?_ ?_).trans_eq
            (by change _ = (8 / 3 : ℝ) * W2 * R0 ^ 2 * ‖g‖; ring))
        · rw [norm_mul, show ‖(4 / 9 : ℂ)‖ = (4 / 9 : ℝ) by norm_num]
          have h1 := (norm_tsum_le_tsum_norm (hs31.sub hs31L).norm).trans
            ((hs31.sub hs31L).norm.tsum_le_tsum (fun p ↦ by
              by_cases hL : |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) <;>
                simp [hL, norm_nonneg]) hs31.norm)
          have h2 := h1.trans (tsum_norm_opGamma31_le hK0 M (s : ℝ) hR0 hv_s g n)
          calc (4 / 9 : ℝ) * _ ≤ (4 / 9 : ℝ) * (4 * W2 * R0 ^ 2 * ‖g‖) :=
                mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = (16 / 9 : ℝ) * W2 * R0 ^ 2 * ‖g‖ := by ring
        · rw [norm_mul, show ‖(2 / 9 : ℂ)‖ = (2 / 9 : ℝ) by norm_num]
          have h1 := (norm_tsum_le_tsum_norm (hs32.sub hs32L).norm).trans
            ((hs32.sub hs32L).norm.tsum_le_tsum (fun p ↦ by
              by_cases hL : |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) <;>
                simp [hL, norm_nonneg]) hs32.norm)
          have h2 := h1.trans (tsum_norm_opGamma32_le hK0 M (s : ℝ) hR0 hv_s g n)
          calc (2 / 9 : ℝ) * _ ≤ (2 / 9 : ℝ) * (4 * W2 * R0 ^ 2 * ‖g‖) :=
                mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = (8 / 9 : ℝ) * W2 * R0 ^ 2 * ‖g‖ := by ring
      · simpa [hs, Φ3_term] using mul_nonneg (by positivity) (norm_nonneg _)
    · dsimp only [G3_full, G3_trunc]
      by_cases hs : s ≤ τ ω
      · let g := Φ0 (realFourierBasis k)
        simp only [hs, ↓reduceIte, ContinuousLinearMap.comp_apply, Ln,
          RealHSpaceZero.coeffCLM_apply, add_apply, RealHSpaceZero.coeff_add,
          coeff_opGamma31 le_rfl hK0, coeff_opGamma32 le_rfl hK0, sum_apply]
        have htrunc : ∀ L : ℕ,
            (∑ p ∈ step2Finset L K M n, Φ3_term p s ω (realFourierBasis k)) =
            (4 / 9 : ℂ) *
              (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                  oscPhase (s : ℝ) (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
                    (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                      ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                    (v s ω).coeff p.1 * (v s ω).coeff (n - p.1 - p.2) * g.coeff p.2
                else 0) else 0) +
            (2 / 9 : ℂ) *
              (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                  oscPhase (s : ℝ) (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) +
                      (n - p.1 - p.2) ^ 3)) /
                    (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                      ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                    (v s ω).coeff p.1 * (v s ω).coeff p.2 * g.coeff (n - p.1 - p.2)
                else 0) else 0) := fun L ↦ by
          rw [← step2_stoch_trunc_eq L hK0 M (s : ℝ) (v s ω) Φ0 (realFourierBasis k) n]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hm := ((mem_step2Finset_iff L K M n p).1 hp).1
          simp [Φ3_term, hm, hs]; ring
        simp_rw [htrunc, opGamma31Coeff_def, opGamma32Coeff_def]
        have hs31 := (opGamma31Coeff_l2s_bound le_rfl hK0 M (s : ℝ)
          (summable_coeff_realHSpaceZero (v s ω))
          (summable_coeff_realHSpaceZero (v s ω)) (summable_coeff_realHSpace g)).1 n
        have hs32 := (opGamma32Coeff_l2s_bound le_rfl hK0 M (s : ℝ)
          (summable_coeff_realHSpaceZero (v s ω))
          (summable_coeff_realHSpaceZero (v s ω)) (summable_coeff_realHSpace g)).1 n
        have hP2 : ∀ p : ℤ × ℤ, ∀ᶠ L : ℕ in atTop, |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) :=
          fun p ↦ (eventually_abs_le_natCast p.1).and (eventually_abs_le_natCast p.2)
        exact ((tendsto_tsum_filter_atTop hs31 hP2).const_mul (4 / 9 : ℂ)).add
          ((tendsto_tsum_filter_atTop hs32 hP2).const_mul (2 / 9 : ℂ))
      · simp [hs, Φ3_term]
  let I_tot : ℝ≥0 → Ω → ℂ := fun t ω ↦
    (I2 t ω).coeff n + ((I31 t ω).coeff n + (I32 t ω).coeff n)
  let J_tot : ℕ → ℝ≥0 → Ω → ℂ := fun L t ω ↦ (I2L L t ω).coeff n + J3 L t ω
  have hItot_cyl : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun s ω ↦ (if s ≤ τ ω then Ln.comp (opGamma2 K M (s : ℝ) (v s ω) Φ0) else 0) +
        G3_full s ω) I_tot := by
    have hI2_n : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ if s ≤ τ ω then Ln.comp (opGamma2 K M (s : ℝ) (v s ω) Φ0) else 0)
        (fun t ω ↦ (I2 t ω).coeff n) := by
      have hfn : (fun t ω ↦ (I2 t ω).coeff n) = fun t ω ↦ Ln (I2 t ω) := by
        funext t ω; exact (RealHSpaceZero.coeffCLM_apply n (I2 t ω)).symm
      rw [hfn]
      refine (hI2.comp_left hβ Ln).congr_integrand fun s _ ω ↦ ?_
      by_cases hs : s ≤ τ ω <;> simp [hs]
    exact hI2_n.wAdd hβ hI3_full
  have hJtot_cyl : ∀ L : ℕ, IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun s ω ↦ (if s ≤ τ ω then Ln.comp (opGamma2Trunc L K M (s : ℝ) (v s ω) Φ0) else 0) +
        G3_trunc L s ω) (J_tot L) := fun L ↦ by
    have hI2L_n : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ if s ≤ τ ω then Ln.comp (opGamma2Trunc L K M (s : ℝ) (v s ω) Φ0) else 0)
        (fun t ω ↦ (I2L L t ω).coeff n) := by
      have hfn : (fun t ω ↦ (I2L L t ω).coeff n) = fun t ω ↦ Ln (I2L L t ω) := by
        funext t ω; exact (RealHSpaceZero.coeffCLM_apply n (I2L L t ω)).symm
      rw [hfn]
      refine ((hI2L L).comp_left hβ Ln).congr_integrand fun s _ ω ↦ ?_
      by_cases hs : s ≤ τ ω <;> simp [hs]
    exact hI2L_n.wAdd hβ (hJ3_cyl L)
  have hIJ_lim : ∀ t ≤ T,
      Tendsto (fun L : ℕ ↦ ∫ ω, ‖I_tot t ω - J_tot L t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    intro t ht
    have hsum_lim : Tendsto (fun L : ℕ ↦
        2 * (∫ ω, ‖(I2 t ω).coeff n - (I2L L t ω).coeff n‖ ^ 2 ∂P) +
        2 * (∫ ω, ‖((I31 t ω).coeff n + (I32 t ω).coeff n) - J3 L t ω‖ ^ 2 ∂P))
        atTop (𝓝 0) := by
      simpa using ((hI2L_lim t ht).const_mul 2).add ((hI3_lim t ht).const_mul 2)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun L ↦ ?_) hsum_lim
    have hm0 := ((hItot_cyl.wSub hβ (hJtot_cyl L)).hasContinuousSupMoment.memLp_eval
      ht).norm.integrable_sq
    have hm1 : Integrable (fun x ↦ ‖(I2 t x).coeff n - (I2L L t x).coeff n‖ ^ 2) P := by
      simpa only [Ln, RealHSpaceZero.coeffCLM_apply] using
        (((hI2.comp_left hβ Ln).wSub hβ ((hI2L L).comp_left hβ Ln))
          |>.hasContinuousSupMoment.memLp_eval ht).norm.integrable_sq
    have hm2 := ((hI3_full.wSub hβ (hJ3_cyl L)).hasContinuousSupMoment.memLp_eval
      ht).norm.integrable_sq
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hm1.const_mul 2) (hm2.const_mul 2)]
    refine integral_mono hm0 ((hm1.const_mul 2).fun_add (hm2.const_mul 2)) fun ω ↦ ?_
    dsimp only [I_tot, J_tot, Pi.add_apply]
    set a := (I2 t ω).coeff n - (I2L L t ω).coeff n
    set b := ((I31 t ω).coeff n + (I32 t ω).coeff n) - J3 L t ω
    have heq : ((I2 t ω).coeff n + ((I31 t ω).coeff n + (I32 t ω).coeff n)) -
        ((I2L L t ω).coeff n + J3 L t ω) = a + b := by ring
    rw [heq]
    have htri := norm_add_le a b
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]
  have hibp1_ae : ∀ᵐ ω ∂P, ∀ n₁ : ℤ, memA1c K M n n₁ (n - n₁) → ∀ t ≤ T,
      (-Complex.I * (n : ℂ)) *
        (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
          oscPhase s (modulation n n₁ (n - n₁)) *
            ((v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁))) =
      (oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) (modulation n n₁ (n - n₁)) /
          (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
          (v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁) -
        1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
          u₀.coeff n₁ * u₀.coeff (n - n₁)) +
      (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
        -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
          (oscPhase s (modulation n n₁ (n - n₁)) *
            ((v s.toNNReal ω).coeff n₁ *
                opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
              (v s.toNNReal ω).coeff (n - n₁) *
                opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁ +
              hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0)))) +
      M1_term n₁ t ω := by
    refine ae_all_iff.2 fun n₁ ↦ ?_
    by_cases hm : memA1c K M n n₁ (n - n₁)
    · filter_upwards [(hibp1 n₁ hm).choose_spec.2] with ω hω _ t ht
      dsimp only [M1_term]; simp only [hm, ↓reduceDIte]; exact hω t ht
    · exact Eventually.of_forall fun _ h ↦ absurd h hm
  have hibp2_ae : ∀ᵐ ω ∂P, ∀ p : ℤ × ℤ, memA2c K M n p.1 p.2 (n - p.1 - p.2) → ∀ t ≤ T,
      ((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) *
        (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
          oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
            ((v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
              (v s.toNNReal ω).coeff (n - p.1 - p.2))) =
      (-(2 / 9 : ℂ) *
          (oscPhase ((min t (τ ω) : ℝ≥0) : ℝ) (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            (v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
            (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)) -
        (-(2 / 9 : ℂ) *
          (1 / (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
              ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
            u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2)))) +
      (∫ s in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
        ((2 / 9 : ℂ) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
            (((v s.toNNReal ω).coeff p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                  opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.1 +
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                  opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.2) +
              (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                  (n - p.1 - p.2) +
              ((v s.toNNReal ω).coeff (n - p.1 - p.2) *
                  hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                    ((modeEvalRealCLM 0 s p.2).comp Φ0) +
                (v s.toNNReal ω).coeff p.2 *
                  hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                    ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
                (v s.toNNReal ω).coeff p.1 *
                  hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                    ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0))))) +
      M3_term p t ω := by
    refine ae_all_iff.2 fun p ↦ ?_
    by_cases hm : memA2c K M n p.1 p.2 (n - p.1 - p.2)
    · filter_upwards [(hibp2 p hm).choose_spec.2] with ω hω _ t ht
      dsimp only [M3_term]; simp only [hm, ↓reduceDIte]; exact hω t ht
    · exact Eventually.of_forall fun _ h ↦ absurd h hm
  exact ⟨I2L, M1_term, M3_term,
    fun L t ht ↦ ((hJtot_cyl L).hasContinuousSupMoment.memLp_eval ht).aestronglyMeasurable,
    fun L t ht ↦
      ((hItot_cyl.wSub hβ (hJtot_cyl L)).hasContinuousSupMoment.memLp_eval ht).norm.integrable_sq,
    hIJ_lim, hibp1_ae, hibp2_ae, ae_all_iff.2 hJ2_eq_I2L⟩

end TruncatedItoApprox

end Papers.arxiv_2610_29935
