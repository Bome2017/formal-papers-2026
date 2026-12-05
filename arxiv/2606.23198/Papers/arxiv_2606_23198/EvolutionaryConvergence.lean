module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2606_23198.SubgradientFlow

import PaperLib.Analysis.GradientFlow.EVIRegularity
import PaperLib.Analysis.Variational.BrezisChainRule
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.GradientFlow.EVI.Stability
import TauCeti.Order.Filter.AtTopBot

/-!
# Evolutionary Convergence of Subgradient Flows Under Mosco Convergence

This module formalizes under standard Lean axioms Attouch's evolutionary convergence theorem for
convex subgradient flows under Mosco convergence: uniform convergence of trajectories on compact
intervals `[0, T]` and `t dt`-weighted `L²` convergence of derivatives on `[0, T]`, both for
sequences (`ℕ`) and for positive parameter families (`ε → 0⁺`).

## Main declarations

* `Papers.arxiv_2606_23198.tendstoMosco_subgradientFlow_convergence`: sequential Attouch
  convergence theorem under `TauCeti.TendstoMosco`.
* `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_subgradientFlow_convergence`: `ε → 0⁺` filter
  convergence theorem under `TendstoMoscoNhdsGT`.
* `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_subgradientFlow_convergence_euclidean`:
  Euclidean-space specialization (`EuclideanSpace ℝ (Fin d)`).

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{thm:gamma_convergence}` (Section 5.3.1): `tendstoMosco_subgradientFlow_convergence`,
  `tendstoMoscoNhdsGT_subgradientFlow_convergence`,
  `tendstoMoscoNhdsGT_subgradientFlow_convergence_euclidean`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_23198

section EvolutionaryConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma memLp_deriv_of_lipschitzWith_local {u : ℝ → E} {K : ℝ≥0} (hLip : LipschitzWith K u)
    (a b : ℝ) : MemLp (deriv u) 2 (volume.restrict (Icc a b)) :=
  MemLp.of_bound (aestronglyMeasurable_deriv u _) (K : ℝ)
    (Eventually.of_forall fun _ ↦ norm_deriv_le_of_lipschitz hLip)

private lemma tendstoUniformlyOn_eviFlow_of_tendstoMosco
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TauCeti.TendstoMosco F f)
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    {u₀_seq : ℕ → E} {u₀ : E}
    (hu₀_seq : ∀ n, (TauCeti.subdifferential (innerₗ E) (F n) (u₀_seq n)).Nonempty)
    (hu₀ : (TauCeti.subdifferential (innerₗ E) f u₀).Nonempty)
    (hu₀_lim : Tendsto u₀_seq atTop (𝓝 u₀)) {T : ℝ} :
    TendstoUniformlyOn (fun n t ↦ TauCeti.eviFlow 0 (F n) t.toNNReal (u₀_seq n))
      (fun t ↦ TauCeti.eviFlow 0 f t.toNNReal u₀) atTop (Icc 0 T) := by
  obtain ⟨v₀, hv₀⟩ := hu₀
  set z₀ := u₀ + v₀
  have hu₀_prox : u₀ = TauCeti.proximalMap f 1 z₀ :=
    (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc zero_lt_one).2
      ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv
        zero_lt_one).2 (by simpa [z₀] using hv₀))
  set uhat₀ : ℕ → E := fun n ↦ TauCeti.proximalMap (F n) 1 z₀
  set vhat₀ : ℕ → E := fun n ↦ ((1 : ℝ≥0) : ℝ)⁻¹ • (z₀ - uhat₀ n)
  have hvhat₀_sub : ∀ n, vhat₀ n ∈ TauCeti.subdifferential (innerₗ E) (F n) (uhat₀ n) := fun n ↦
    TauCeti.smul_sub_proximalMap_mem_subdifferential (hF_prop n) (hF_conv n) (hF_lsc n)
      zero_lt_one z₀
  obtain ⟨C_m, -, hC_m⟩ :=
    exists_uniform_radial_minorant_of_tendstoMosco hM hF_prop hf_prop hF_conv hF_lsc
  have hminor : ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y :=
    ⟨C_m, C_m, fun n y ↦ by
      simpa only [show -C_m - C_m * ‖y‖ = -C_m * (1 + ‖y‖) by ring] using hC_m n y⟩
  have huhat₀_lim : Tendsto uhat₀ atTop (𝓝 u₀) :=
    hu₀_prox ▸ hM.tendsto_proximalMap hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc hminor
      zero_lt_one z₀
  have hvhat₀_lim : Tendsto vhat₀ atTop (𝓝 v₀) := by
    simpa [vhat₀, z₀, add_sub_cancel_left] using (tendsto_const_nhds (x := z₀)).sub huhat₀_lim
  obtain ⟨L_raw, hL_raw⟩ :=
    isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto vhat₀ hvhat₀_lim)
  set L : ℝ≥0 := (max L_raw 0).toNNReal
  have hvhat₀_le : ∀ n, ‖vhat₀ n‖₊ ≤ L := fun n ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hL_raw _ (mem_range_self n)).trans (le_max_left _ _)
  obtain ⟨R_raw, hR_raw⟩ :=
    isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto uhat₀ huhat₀_lim)
  set R₀ : ℝ := max R_raw 0
  have huhat₀_bdd : ∀ n, ‖uhat₀ n‖ ≤ R₀ := fun n ↦
    (hR_raw _ (mem_range_self n)).trans (le_max_left _ _)
  set uhat : ℕ → ℝ → E := fun n t ↦ TauCeti.eviFlow 0 (F n) t.toNNReal (uhat₀ n)
  set u_lim : ℝ → E := fun t ↦ TauCeti.eviFlow 0 f t.toNNReal u₀
  have hu_lim_evi := TauCeti.isEVISolution_eviFlow
    (mem_eviDomain_zero_of_nonempty hf_prop hf_conv hf_lsc ⟨v₀, hv₀⟩)
  have huhat₀_dom : ∀ n, uhat₀ n ∈ TauCeti.eviDomain 0 (F n) := fun n ↦
    mem_eviDomain_zero_of_nonempty (hF_prop n) (hF_conv n) (hF_lsc n) ⟨_, hvhat₀_sub n⟩
  have huhat_lip : ∀ n, LipschitzWith (2 * L) (uhat n) := fun n ↦
    LipschitzWith.of_dist_le_mul fun s t ↦
      ((lipschitzWith_eviFlow_zero (hF_prop n) (hF_conv n) (hF_lsc n)
        (hvhat₀_sub n)).dist_le_mul s t).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (mul_le_mul_right (hvhat₀_le n) 2))
          dist_nonneg)
  have huhat_unif : TendstoUniformlyOn uhat u_lim atTop (Icc 0 T) := by
    by_contra hnot
    rw [Metric.tendstoUniformlyOn_iff] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨φ, hφ_mono, hφ_bad⟩ := extraction_of_frequently_atTop hfreq
    choose t_bad ht_bad_mem ht_bad_dist using hφ_bad
    let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    let h_bcf : ℕ → ℕ → BoundedContinuousFunction (Icc (0 : ℝ) 1) E := fun M k ↦
      BoundedContinuousFunction.mkOfCompact
        ⟨fun s ↦ uhat (φ k) (((M : ℝ) + 1) * s.1),
          (huhat_lip (φ k)).continuous.comp (continuous_const.mul continuous_subtype_val)⟩
    have harz : ∀ M (ψ : ℕ → ℕ), StrictMono ψ → ∃ y, ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
        Tendsto (fun n ↦ h_bcf M (ψ (ψ' n))) atTop (𝓝 y) := fun M ψ _ ↦ by
      set rad : ℝ := ((2 * L : ℝ≥0) : ℝ) * ((M : ℝ) + 1) + R₀
      set A : Set (BoundedContinuousFunction (Icc (0 : ℝ) 1) E) := range (fun n ↦ h_bcf M (ψ n))
      have hin_ball : ∀ (g : BoundedContinuousFunction (Icc (0 : ℝ) 1) E) (s : Icc (0 : ℝ) 1),
          g ∈ A → g s ∈ closedBall (0 : E) rad := by
        rintro _ s ⟨n, rfl⟩
        rw [mem_closedBall_zero_iff, BoundedContinuousFunction.mkOfCompact_apply,
          ContinuousMap.coe_mk]
        set r := ((M : ℝ) + 1) * s.1
        have hr_nn : 0 ≤ r := mul_nonneg (by positivity) s.2.1
        have hr_le : r ≤ (M : ℝ) + 1 := mul_le_of_le_one_right (by positivity) s.2.2
        have hd := (huhat_lip (φ (ψ n))).dist_le_mul r 0
        rw [show uhat (φ (ψ n)) 0 = uhat₀ (φ (ψ n)) by simp [uhat], dist_eq_norm,
          Real.dist_eq, sub_zero, abs_of_nonneg hr_nn] at hd
        calc ‖uhat (φ (ψ n)) r‖
            ≤ ‖uhat (φ (ψ n)) r - uhat₀ (φ (ψ n))‖ + ‖uhat₀ (φ (ψ n))‖ :=
              (congrArg norm (sub_add_cancel _ _).symm).trans_le (norm_add_le _ _)
          _ ≤ rad := add_le_add
              (hd.trans (mul_le_mul_of_nonneg_left hr_le (NNReal.coe_nonneg _))) (huhat₀_bdd _)
      have hequi : Equicontinuous ((↑) : A → Icc (0 : ℝ) 1 → E) :=
        Metric.equicontinuous_of_continuity_modulus
          (fun d ↦ (((2 * L : ℝ≥0) : ℝ) * ((M : ℝ) + 1)) * d)
          (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul _) _ fun s₁ s₂ ⟨_, n, rfl⟩ ↦ by
            dsimp [h_bcf]
            refine ((huhat_lip (φ (ψ n))).dist_le_mul _ _).trans_eq ?_
            rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ (M : ℝ) + 1), ← Real.dist_eq, ← Subtype.dist_eq]
            simp only [mul_assoc, NNReal.coe_mul, NNReal.coe_ofNat]
      have hcomp := BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) rad)
        (isCompact_closedBall _ _) A hin_ball hequi
      obtain ⟨y, -, ψ', hψ', hy⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
      exact ⟨y, ψ', hψ', hy⟩
    obtain ⟨θ, hθ_mono, hθ_conv⟩ := TauCeti.extraction_forall_exists_tendsto harz
    choose H_lim hH_lim using hθ_conv
    have hH_unif : ∀ M, TendstoUniformly (fun n ↦ h_bcf M (θ n)) (H_lim M) atTop := fun M ↦
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hH_lim M)
    let u_star : ℝ → E := fun t ↦
      let r := max t 0
      H_lim ⌊r⌋₊ ⟨r / ((⌊r⌋₊ : ℝ) + 1), div_nonneg (le_max_right _ _) (by positivity),
        (div_le_one (by positivity)).2 (Nat.lt_floor_add_one r).le⟩
    have hunif_M : ∀ M : ℕ, TendstoUniformlyOn (fun n ↦ uhat (φ (θ n))) u_star atTop
        (Icc 0 ((M : ℝ) + 1)) := fun M ↦ by
      have hscale : ∀ t ∈ Icc (0 : ℝ) ((M : ℝ) + 1), t / ((M : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
        fun t ht ↦ ⟨div_nonneg ht.1 (by positivity), (div_le_one (by positivity)).2 ht.2⟩
      have hpt_eq : ∀ t (ht : t ∈ Icc (0 : ℝ) ((M : ℝ) + 1)),
          u_star t = H_lim M ⟨t / ((M : ℝ) + 1), hscale t ht⟩ := fun t ht ↦ by
        have hM_pt := (hH_unif M).tendsto_at ⟨t / ((M : ℝ) + 1), hscale t ht⟩
        have hfl_pt := (hH_unif ⌊max t 0⌋₊).tendsto_at
          ⟨max t 0 / ((⌊max t 0⌋₊ : ℝ) + 1), div_nonneg (le_max_right _ _) (by positivity),
            (div_le_one (by positivity)).2 (Nat.lt_floor_add_one _).le⟩
        have heq_seq : (fun n ↦ h_bcf ⌊max t 0⌋₊ (θ n) ⟨max t 0 / ((⌊max t 0⌋₊ : ℝ) + 1),
            div_nonneg (le_max_right _ _) (by positivity),
            (div_le_one (by positivity)).2 (Nat.lt_floor_add_one _).le⟩) =
            fun n ↦ h_bcf M (θ n) ⟨t / ((M : ℝ) + 1), hscale t ht⟩ := by
          ext n
          dsimp [h_bcf]
          simp only [max_eq_left ht.1]
          rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
        exact tendsto_nhds_unique (heq_seq ▸ hfl_pt) hM_pt
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [Metric.tendstoUniformly_iff.1 (hH_unif M) δ hδ] with n hn t ht
      rw [hpt_eq t ht]
      have hval : h_bcf M (θ n) ⟨t / ((M : ℝ) + 1), hscale t ht⟩ = uhat (φ (θ n)) t := by
        change (⟨fun s ↦ uhat (φ (θ n)) (((M : ℝ) + 1) * s.1), _⟩ :
          C(Icc (0 : ℝ) 1, E)) ⟨t / ((M : ℝ) + 1), hscale t ht⟩ = uhat (φ (θ n)) t
        dsimp
        rw [mul_div_cancel₀ _ (by positivity)]
      simpa only [hval] using hn ⟨t / ((M : ℝ) + 1), hscale t ht⟩
    have hu_star_cont : ContinuousOn u_star (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
      have hc := (hunif_M ⌊t⌋₊).continuousOn (Eventually.of_forall (fun n ↦
        (huhat_lip (φ (θ n))).continuous.continuousOn)).frequently t
          ⟨ht, (Nat.lt_floor_add_one t).le⟩
      have hmem : Icc (0 : ℝ) ((⌊t⌋₊ : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (Nat.lt_floor_add_one t)))
      exact hc.mono_of_mem_nhdsWithin hmem
    have hpt_lim : ∀ t ≥ 0, Tendsto (fun n ↦ uhat (φ (θ n)) t) atTop (𝓝 (u_star t)) :=
      fun t ht ↦ (hunif_M ⌊t⌋₊).tendsto_at ⟨ht, (Nat.lt_floor_add_one t).le⟩
    have hu_star0 : u_star 0 = u₀ := tendsto_nhds_unique (hpt_lim 0 le_rfl)
      ((huhat₀_lim.comp (hφ_mono.comp hθ_mono).tendsto_atTop).congr fun n ↦ by simp [uhat])
    have hu_star_evi : TauCeti.IsEVISolution 0 f u_star :=
      ((hM.comp (hφ_mono.comp hθ_mono).tendsto_atTop).tendstoGamma).isEVISolution_of_tendsto
        (fun _ ↦ hF_lsc _) (fun _ ↦ TauCeti.isEVISolution_eviFlow (huhat₀_dom _))
        hpt_lim hu_star_cont hf_prop.exists_ne_top (fun t _ ↦ hf_prop.ne_bot (u_star t))
    have heq_lim : EqOn u_star u_lim (Ici 0) :=
      hu_star_evi.eqOn hu_lim_evi hf_lsc (by simp [u_lim, hu_star0])
    have hunif_T : TendstoUniformlyOn (fun n ↦ uhat (φ (θ n))) u_lim atTop (Icc 0 T) :=
      ((hunif_M ⌊max T 0⌋₊).mono (Icc_subset_Icc_right
        ((le_max_left T 0).trans (Nat.lt_floor_add_one _).le))).congr_right
          (heq_lim.mono Icc_subset_Ici_self)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif_T ε hε)
    exact not_lt_of_ge (ht_bad_dist (θ N)) (hN N le_rfl (t_bad (θ N)) (ht_bad_mem (θ N)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdist0 : Tendsto (fun n ↦ dist (u₀_seq n) (uhat₀ n)) atTop (𝓝 0) := by
    simpa using hu₀_lim.dist huhat₀_lim
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 huhat_unif (ε / 2) (half_pos hε),
    hdist0.eventually (Iio_mem_nhds (half_pos hε))] with n hn_u hn_d t ht
  have hu₀n_dom := mem_eviDomain_zero_of_nonempty (hF_prop n) (hF_conv n) (hF_lsc n) (hu₀_seq n)
  have hcontr : dist (TauCeti.eviFlow 0 (F n) t.toNNReal (u₀_seq n)) (uhat n t) ≤
      dist (u₀_seq n) (uhat₀ n) := by
    simpa using TauCeti.dist_eviFlow_le (hF_lsc n) hu₀n_dom (huhat₀_dom n) t.toNNReal
  calc dist (u_lim t) (TauCeti.eviFlow 0 (F n) t.toNNReal (u₀_seq n))
      ≤ dist (u_lim t) (uhat n t) +
          dist (TauCeti.eviFlow 0 (F n) t.toNNReal (u₀_seq n)) (uhat n t) :=
        dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hn_u t ht) (hcontr.trans_lt hn_d)
    _ = ε := add_halves ε

private lemma tendsto_energy_eviFlow_of_tendstoMosco
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TauCeti.TendstoMosco F f)
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    {u₀_seq : ℕ → E} {u₀ : E}
    (hu₀_seq : ∀ n, (TauCeti.subdifferential (innerₗ E) (F n) (u₀_seq n)).Nonempty)
    (hu₀ : (TauCeti.subdifferential (innerₗ E) f u₀).Nonempty)
    (hu₀_lim : Tendsto u₀_seq atTop (𝓝 u₀)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ (F n (TauCeti.eviFlow 0 (F n) t.toNNReal (u₀_seq n))).toReal) atTop
      (𝓝 ((f (TauCeti.eviFlow 0 f t.toNNReal u₀)).toReal)) := by
  set u_n : ℕ → ℝ → E := fun n s ↦ TauCeti.eviFlow 0 (F n) s.toNNReal (u₀_seq n)
  set u : ℝ → E := fun s ↦ TauCeti.eviFlow 0 f s.toNNReal u₀
  have hu_evi := TauCeti.isEVISolution_eviFlow
    (mem_eviDomain_zero_of_nonempty hf_prop hf_conv hf_lsc hu₀)
  have hu_n_evi : ∀ n, TauCeti.IsEVISolution 0 (F n) (u_n n) := fun n ↦
    TauCeti.isEVISolution_eviFlow
      (mem_eviDomain_zero_of_nonempty (hF_prop n) (hF_conv n) (hF_lsc n) (hu₀_seq n))
  have hunif := tendstoUniformlyOn_eviFlow_of_tendstoMosco hM hF_prop hf_prop hF_conv hf_conv
    hF_lsc hf_lsc hu₀_seq hu₀ hu₀_lim (T := t)
  have hcoe_eq : ∀ n, ((F n (u_n n t)).toReal : EReal) = F n (u_n n t) := fun n ↦
    EReal.coe_toReal ((hu_n_evi n).apply_ne_top ht) ((hF_prop n).ne_bot _)
  have hcoe_u : ((f (u t)).toReal : EReal) = f (u t) :=
    EReal.coe_toReal (hu_evi.apply_ne_top ht) (hf_prop.ne_bot _)
  refine EReal.tendsto_coe.1 <| tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [hcoe_u, liminf_congr (Eventually.of_forall hcoe_eq)]
    exact hM.tendstoGamma.le_liminf (hunif.tendsto_at ⟨ht.le, le_rfl⟩)
  · rw [hcoe_u]
    refine le_of_forall_gt_imp_ge_of_dense (a₁ := limsup (fun n ↦ ((F n (u_n n t)).toReal : EReal))
      atTop) (a₂ := f (u t)) fun c hc ↦ ?_
    rcases eq_or_ne c (⊤ : EReal) with rfl | hc_top
    · exact le_top
    rcases eq_or_ne c (⊥ : EReal) with rfl | hc_bot
    · exact absurd hc not_lt_bot
    set r : ℝ := c.toReal
    have hc_eq : (r : EReal) = c := EReal.coe_toReal hc_top hc_bot
    rw [← hc_eq, ← hcoe_u, EReal.coe_lt_coe_iff] at hc
    obtain ⟨v₀, hv₀⟩ := hu₀
    have hLip_u := lipschitzWith_eviFlow_zero hf_prop hf_conv hf_lsc hv₀
    have hflow_u := isSubgradientFlow_of_isEVISolution_of_lipschitz hf_prop hu_evi hLip_u
    rw [isSubgradientFlow_def] at hflow_u
    have hflow_sub : ∀ᵐ s ∂volume.restrict (Icc (t / 2) (t + 1)),
        -deriv u s ∈ TauCeti.subdifferential (innerₗ E) f (u s) :=
      (ae_restrict_iff' measurableSet_Icc).2 <|
        ((ae_restrict_iff' measurableSet_Ioi).1 hflow_u).mono fun s hs hs_mem ↦
          (hs (lt_of_lt_of_le (half_pos ht) hs_mem.1)).2
    have hac_g : AbsolutelyContinuousOnInterval (fun s ↦ (f (u s)).toReal) (t / 2) (t + 1) :=
      TauCeti.absolutelyContinuousOnInterval_toReal_comp_of_mem_subdifferential hf_prop hf_conv
        hf_lsc (by linarith) hLip_u.lipschitzOnWith.absolutelyContinuousOnInterval
        (memLp_deriv_of_lipschitzWith_local hLip_u _ _)
        (memLp_deriv_of_lipschitzWith_local hLip_u _ _).neg hflow_sub
    have hcont_t : ContinuousAt (fun s ↦ (f (u s)).toReal) t :=
      hac_g.continuousOn.continuousAt (uIcc_of_le (by linarith : t / 2 ≤ t + 1) ▸
        Icc_mem_nhds (by linarith) (by linarith))
    set ε := (r - (f (u t)).toReal) / 2
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.1 hcont_t ε (by dsimp [ε]; linarith)
    set s := max (t - min (δ / 2) (t / 4)) (t / 2)
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos ht) (le_max_right _ _)
    have hst : s < t := max_lt (by linarith [lt_min (half_pos hδ_pos) (by positivity :
      0 < t / 4)]) (half_lt_self ht)
    have hfus_lt : (f (u s)).toReal < (f (u t)).toReal + ε := by
      have hd := hδ_lt (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hst), neg_sub]
        linarith [le_max_left (t - min (δ / 2) (t / 4)) (t / 2), min_le_left (δ / 2) (t / 4)])
      rw [Real.dist_eq] at hd; linarith [(abs_lt.1 hd).2]
    obtain ⟨v_rec, hv_lim, hv_sup⟩ := hM.tendstoGamma.exists_tendsto_limsup_le (u s)
    have hpen_lim : Tendsto (fun n ↦ (((dist (u_n n s) (v_rec n) ^ 2 -
        Real.exp (0 * (t - s)) * dist (u_n n t) (v_rec n) ^ 2) /
        (2 * ∫ q in (0 : ℝ)..(t - s), Real.exp (0 * q)) : ℝ) : EReal)) atTop
        (𝓝 (((0 - 1 * dist (u t) (u s) ^ 2) / (2 * (t - s)) : ℝ) : EReal)) := by
      have hus_lim := hunif.tendsto_at ⟨hs_pos.le, hst.le⟩
      have hut_lim := hunif.tendsto_at ⟨ht.le, le_rfl⟩
      simp only [zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      have hreal : Tendsto (fun n ↦ (dist (u_n n s) (v_rec n) ^ 2 -
          dist (u_n n t) (v_rec n) ^ 2) / (2 * (t - s))) atTop
          (𝓝 ((0 - dist (u t) (u s) ^ 2) / (2 * (t - s)))) := by
        have hlim := (((hus_lim.dist hv_lim).pow 2).sub
          ((hut_lim.dist hv_lim).pow 2)).div_const (2 * (t - s))
        simpa [u, dist_self] using hlim
      refine EReal.tendsto_coe.2 (hreal.congr fun n ↦ ?_)
      simp [u_n]
    have hreg_ev : ∀ n, ((F n (u_n n t)).toReal : EReal) ≤ F n (v_rec n) +
        (((dist (u_n n s) (v_rec n) ^ 2 -
          Real.exp (0 * (t - s)) * dist (u_n n t) (v_rec n) ^ 2) /
          (2 * ∫ q in (0 : ℝ)..(t - s), Real.exp (0 * q)) : ℝ) : EReal) := fun n ↦
      (hcoe_eq n).trans_le ((hu_n_evi n).apply_le_of_nonneg (hF_lsc n) hs_pos.le hst)
    have hls_le : limsup (fun n ↦ ((F n (u_n n t)).toReal : EReal)) atTop ≤
        f (u s) + (((0 - 1 * dist (u t) (u s) ^ 2) / (2 * (t - s)) : ℝ) : EReal) :=
      (limsup_le_limsup (Eventually.of_forall hreg_ev)).trans <|
        (EReal.limsup_add_le (.inr (by rw [hpen_lim.limsup_eq]; exact EReal.coe_ne_top _))
          (.inr (by rw [hpen_lim.limsup_eq]; exact EReal.coe_ne_bot _))).trans <| by
            rw [hpen_lim.limsup_eq]; exact add_le_add hv_sup le_rfl
    refine (hls_le.trans_lt ?_).le
    rw [← hc_eq, ← EReal.coe_toReal (hu_evi.apply_ne_top hs_pos) (hf_prop.ne_bot _),
      ← EReal.coe_add, EReal.coe_lt_coe_iff]
    have hnonpos : (0 - 1 * dist (u t) (u s) ^ 2) / (2 * (t - s)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (dist (u t) (u s))]) (by linarith)
    dsimp [ε] at hfus_lt; linarith

private lemma energy_identity_eviFlow {f : E → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {u₀ : E}
    (hu₀ : (TauCeti.subdifferential (innerₗ E) f u₀).Nonempty) {T : ℝ} (hT : 0 ≤ T) :
    let u := fun t : ℝ ↦ TauCeti.eviFlow 0 f t.toNNReal u₀
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, |(f (u t)).toReal| ≤ B) ∧
      IntegrableOn (fun t ↦ (f (u t)).toReal) (Icc 0 T) volume ∧
      IntegrableOn (fun t ↦ t * ‖deriv u t‖ ^ 2) (Icc 0 T) volume ∧
      ∫ t in (0 : ℝ)..T, t * ‖deriv u t‖ ^ 2 =
        (∫ t in (0 : ℝ)..T, (f (u t)).toReal) - T * (f (u T)).toReal := by
  intro u
  obtain ⟨v₀, hv₀⟩ := hu₀
  have hu₀_top : f u₀ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv₀
  have hu_evi := TauCeti.isEVISolution_eviFlow
    (mem_eviDomain_zero_of_nonempty hf_prop hf_conv hf_lsc ⟨v₀, hv₀⟩)
  have hLip : LipschitzWith (2 * ‖v₀‖₊) u := lipschitzWith_eviFlow_zero hf_prop hf_conv hf_lsc hv₀
  have hflow := isSubgradientFlow_of_isEVISolution_of_lipschitz hf_prop hu_evi hLip
  rw [isSubgradientFlow_def] at hflow
  obtain ⟨C, hC_nn, hC⟩ := exists_radial_minorant_single hf_prop hf_conv hf_lsc
  set g : ℝ → ℝ := fun t ↦ (f (u t)).toReal
  have hg_meas : Measurable g :=
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    (measurable_ereal_toReal.comp hf_lsc.measurable).comp hLip.continuous.measurable
  set B_low := -C * (1 + (‖u₀‖ + ((2 * ‖v₀‖₊ : ℝ≥0) : ℝ) * T))
  set B_all := max |B_low| |(f u₀).toReal|
  have hg_bdd : ∀ t ∈ Icc 0 T, |g t| ≤ B_all := fun t ht ↦ by
    have hut_top : f (u t) ≠ ⊤ := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simpa [u] using hu₀_top
      · exact hu_evi.apply_ne_top ht_pos
    have hup : g t ≤ (f u₀).toReal := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp [g, u]
      · have hr := hu_evi.apply_le hf_lsc ht_pos (y := u₀)
        simp only [Real.toNNReal_zero, TauCeti.eviFlow_zero, dist_self,
          zero_pow two_ne_zero, zero_sub, zero_mul, Real.exp_zero, one_mul,
          intervalIntegral.integral_const, smul_eq_mul] at hr
        exact EReal.toReal_le_toReal (hr.trans (add_le_of_nonpos_right (EReal.coe_nonpos.2 <|
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))))
          (hf_prop.ne_bot _) hu₀_top
    have hd := hLip.dist_le_mul t 0
    rw [show u 0 = u₀ by simp [u], dist_eq_norm, Real.dist_eq, sub_zero,
      abs_of_nonneg ht.1] at hd
    have hnorm_ut : ‖u t‖ ≤ ‖u₀‖ + ((2 * ‖v₀‖₊ : ℝ≥0) : ℝ) * T :=
      ((congrArg norm (sub_add_cancel (u t) u₀).symm).trans_le (norm_add_le _ _)).trans
        (by linarith [hd.trans (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg _))])
    have hmin := hC (u t)
    rw [← EReal.coe_toReal hut_top (hf_prop.ne_bot _), EReal.coe_le_coe_iff] at hmin
    have hlo : B_low ≤ g t := by dsimp only [B_low, g]; nlinarith
    exact abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le B_low).trans hlo),
      hup.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hg_int : IntegrableOn g (Icc 0 T) volume :=
    (MemLp.of_bound hg_meas.aestronglyMeasurable B_all
      ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
        simpa [Real.norm_eq_abs] using hg_bdd t ht)).integrable le_rfl
  have hdu_int : IntegrableOn (fun t ↦ t * ‖deriv u t‖ ^ 2) (Icc 0 T) volume :=
    (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
        (((aestronglyMeasurable_deriv u _).norm).pow 2)) (T * ((2 * ‖v₀‖₊ : ℝ≥0) : ℝ) ^ 2)
      ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
        change ‖t * ‖deriv u t‖ ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg ht.1 (sq_nonneg _))]
        exact mul_le_mul ht.2 (pow_le_pow_left₀ (norm_nonneg _)
          (norm_deriv_le_of_lipschitz hLip) 2) (sq_nonneg _) hT)).integrable le_rfl
  refine ⟨⟨B_all, by positivity, hg_bdd⟩, hg_int, hdu_int, ?_⟩
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  have hsub_eq : ∀ r ∈ Ioo (0 : ℝ) T,
      ∫ t in r..T, t * ‖deriv u t‖ ^ 2 = (∫ t in r..T, g t) - T * g T + r * g r := fun r hr ↦ by
    have hflow_Icc : ∀ᵐ t ∂volume.restrict (Icc r T),
        -deriv u t ∈ TauCeti.subdifferential (innerₗ E) f (u t) :=
      (ae_restrict_iff' measurableSet_Icc).2 <|
        ((ae_restrict_iff' measurableSet_Ioi).1 hflow).mono fun t ht ht_mem ↦
          (ht (lt_of_lt_of_le hr.1 ht_mem.1)).2
    have hg_ac : AbsolutelyContinuousOnInterval g r T :=
      TauCeti.absolutelyContinuousOnInterval_toReal_comp_of_mem_subdifferential hf_prop hf_conv
        hf_lsc hr.2.le hLip.lipschitzOnWith.absolutelyContinuousOnInterval
        (memLp_deriv_of_lipschitzWith_local hLip r T)
        (memLp_deriv_of_lipschitzWith_local hLip r T).neg hflow_Icc
    have htg_ac : AbsolutelyContinuousOnInterval (fun t ↦ t * g t) r T :=
      (((by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ t).contDiffOn).absolutelyContinuousOnInterval).smul
        hg_ac
    have hchain := TauCeti.ae_hasDerivAt_toReal_comp_of_mem_subdifferential hf_prop hf_conv hf_lsc
      hr.2.le hLip.lipschitzOnWith.absolutelyContinuousOnInterval
      (memLp_deriv_of_lipschitzWith_local hLip r T)
      (memLp_deriv_of_lipschitzWith_local hLip r T).neg hflow_Icc
    have hderiv_ae : ∀ᵐ t ∂volume, t ∈ uIoc r T →
        deriv (fun s ↦ s * g s) t = g t - t * ‖deriv u t‖ ^ 2 := by
      rw [uIoc_of_le hr.2.le, ← ae_restrict_iff' measurableSet_Ioc,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [hflow_Icc, hchain] with t hmem hch
      have hd_g : HasDerivAt g (-‖deriv u t‖ ^ 2) t :=
        (hch (-deriv u t) hmem).congr_deriv (by rw [inner_neg_right, real_inner_self_eq_norm_sq])
      exact (((hasDerivAt_id t).mul hd_g).congr_deriv (by simp; ring)).deriv
    have hftc := htg_ac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae hderiv_ae,
      intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2.le).2
          (hg_int.mono_set (Icc_subset_Icc_left hr.1.le)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2.le).2
          (hdu_int.mono_set (Icc_subset_Icc_left hr.1.le)))] at hftc
    linarith
  have hgt_to_Ioc : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝[Ioc 0 T] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset (Ioo_mem_nhdsGT hT_pos) fun _ hr ↦ ⟨hr.1, hr.2.le⟩⟩
  have hlhs_lim : Tendsto (fun r ↦ ∫ t in r..T, t * ‖deriv u t‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..T, t * ‖deriv u t‖ ^ 2)) :=
    ((uIcc_of_le hT_pos.le ▸ intervalIntegral.continuousOn_primitive_interval_left
      (uIcc_of_le hT_pos.le ▸ hdu_int)) 0 ⟨le_rfl, hT_pos.le⟩).mono Ioc_subset_Icc_self
      |>.tendsto.comp hgt_to_Ioc
  have hg_prim_lim : Tendsto (fun r ↦ ∫ t in r..T, g t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..T, g t)) :=
    ((uIcc_of_le hT_pos.le ▸ intervalIntegral.continuousOn_primitive_interval_left
      (uIcc_of_le hT_pos.le ▸ hg_int)) 0 ⟨le_rfl, hT_pos.le⟩).mono Ioc_subset_Icc_self
      |>.tendsto.comp hgt_to_Ioc
  have hrg_lim : Tendsto (fun r ↦ r * g r) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (Filter.mem_of_superset (Ioo_mem_nhdsGT hT_pos) fun r hr ↦ by
      change |r * g r| ≤ r * B_all
      rw [abs_mul, abs_of_pos hr.1]
      exact mul_le_mul_of_nonneg_left (hg_bdd r ⟨hr.1.le, hr.2.le⟩) hr.1.le)
      (by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const B_all)
  have hrhs_lim : Tendsto (fun r ↦ (∫ t in r..T, g t) - T * g T + r * g r) (𝓝[>] 0)
      (𝓝 ((∫ t in (0 : ℝ)..T, g t) - T * g T)) := by
    simpa using (hg_prim_lim.sub tendsto_const_nhds).add hrg_lim
  change ∫ t in (0 : ℝ)..T, t * ‖deriv u t‖ ^ 2 = (∫ t in (0 : ℝ)..T, g t) - T * g T
  exact tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hT_pos) fun r hr ↦
      (hsub_eq r hr).symm))

private lemma tendsto_integral_energy_eviFlow
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TauCeti.TendstoMosco F f)
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    {u₀_seq : ℕ → E} {u₀ : E}
    (hu₀_seq : ∀ n, (TauCeti.subdifferential (innerₗ E) (F n) (u₀_seq n)).Nonempty)
    (hu₀ : (TauCeti.subdifferential (innerₗ E) f u₀).Nonempty)
    (hu₀_lim : Tendsto u₀_seq atTop (𝓝 u₀)) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T,
        (F n (TauCeti.eviFlow 0 (F n) t.toNNReal (u₀_seq n))).toReal) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, (f (TauCeti.eviFlow 0 f t.toNNReal u₀)).toReal)) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  set u_n : ℕ → ℝ → E := fun n t ↦ TauCeti.eviFlow 0 (F n) t.toNNReal (u₀_seq n)
  set u : ℝ → E := fun t ↦ TauCeti.eviFlow 0 f t.toNNReal u₀
  set g_n : ℕ → ℝ → ℝ := fun n t ↦ (F n (u_n n t)).toReal
  set g : ℝ → ℝ := fun t ↦ (f (u t)).toReal
  have hunif := tendstoUniformlyOn_eviFlow_of_tendstoMosco hM hF_prop hf_prop hF_conv hf_conv
    hF_lsc hf_lsc hu₀_seq hu₀ hu₀_lim (T := T)
  obtain ⟨⟨B_g, hBg_nn, hg_bdd⟩, hg_int, -, -⟩ :=
    energy_identity_eviFlow hf_prop hf_conv hf_lsc hu₀ hT_pos.le
  have hgn_int : ∀ n, IntegrableOn (g_n n) (Icc 0 T) volume := fun n ↦
    (energy_identity_eviFlow (hF_prop n) (hF_conv n) (hF_lsc n) (hu₀_seq n) hT_pos.le).2.1
  obtain ⟨v₀, hv₀⟩ := hu₀
  have hu₀_top : f u₀ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv₀
  have hLip_u := lipschitzWith_eviFlow_zero hf_prop hf_conv hf_lsc hv₀
  obtain ⟨R_u_raw, hR_u_raw⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_Icc.image_of_continuousOn (s := Icc 0 T) hLip_u.continuous.continuousOn).isBounded
  set R_traj : ℝ := max R_u_raw 0 + 1
  have hev_traj : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ‖u_n n t‖ ≤ R_traj := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif 1 zero_lt_one] with n hn t ht
    have hu_le : ‖u t‖ ≤ max R_u_raw 0 :=
      (hR_u_raw _ (mem_image_of_mem u ht)).trans (le_max_left _ _)
    have hd := hn t ht; rw [dist_comm, dist_eq_norm] at hd
    calc ‖u_n n t‖ ≤ ‖u_n n t - u t‖ + ‖u t‖ :=
          (congrArg norm (sub_add_cancel _ _).symm).trans_le (norm_add_le _ _)
      _ ≤ R_traj := by dsimp [R_traj]; linarith
  obtain ⟨C_m, hCm_nn, hC_m⟩ :=
    exists_uniform_radial_minorant_of_tendstoMosco hM hF_prop hf_prop hF_conv hF_lsc
  set m_low : ℝ := -C_m * (1 + R_traj)
  have hu_n_evi : ∀ n, TauCeti.IsEVISolution 0 (F n) (u_n n) := fun n ↦
    TauCeti.isEVISolution_eviFlow
      (mem_eviDomain_zero_of_nonempty (hF_prop n) (hF_conv n) (hF_lsc n) (hu₀_seq n))
  have hev_m_low : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, m_low ≤ g_n n t := by
    filter_upwards [hev_traj] with n hn t ht
    have hntop : F n (u_n n t) ≠ ⊤ := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · obtain ⟨w₀, hw₀⟩ := hu₀_seq n
        simpa [u_n] using TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hw₀
      · exact (hu_n_evi n).apply_ne_top ht_pos
    have hm := hC_m n (u_n n t)
    rw [← EReal.coe_toReal hntop ((hF_prop n).ne_bot _), EReal.coe_le_coe_iff] at hm
    dsimp [m_low, g_n]
    nlinarith [hn t ht]
  obtain ⟨y_rec, hy_lim, hy_sup⟩ := hM.tendstoGamma.exists_tendsto_limsup_le u₀
  have hlt_fu0 : f u₀ < (((f u₀).toReal + 1 : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hu₀_top (hf_prop.ne_bot u₀)]
    rw [EReal.coe_lt_coe_iff]; linarith
  have hev_y : ∀ᶠ n in atTop, F n (y_rec n) ≠ ⊤ ∧ (F n (y_rec n)).toReal ≤ (f u₀).toReal + 1 :=
    (eventually_lt_of_limsup_lt (hy_sup.trans_lt hlt_fu0)).mono fun n hn ↦ by
      have hnt : F n (y_rec n) ≠ ⊤ := ne_top_of_lt hn
      conv_lhs at hn => rw [← EReal.coe_toReal hnt ((hF_prop n).ne_bot _)]
      exact ⟨hnt, (EReal.coe_lt_coe_iff.1 hn).le⟩
  have hlbb_n : ∀ n, ∀ B : Set E, IsBounded B → ∃ c : ℝ, ∀ z ∈ B, (c : EReal) ≤ F n z :=
    fun n B hB ↦ by
      obtain ⟨Rb, hRb⟩ := isBounded_iff_forall_norm_le.1 hB
      exact ⟨-C_m * (1 + max Rb 0), fun z hz ↦ (EReal.coe_le_coe_iff.2 <| by
        nlinarith [(hRb z hz).trans (le_max_left Rb 0)]).trans (hC_m n z)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K_const : ℝ := max |m_low| (|(f u₀).toReal + 1|) + B_g + 1
  have hK_pos : 0 < K_const := by dsimp [K_const]; positivity
  set δ : ℝ := min (T / 2) (ε / (6 * K_const))
  have hδ_pos : 0 < δ := lt_min (half_pos hT_pos) (by positivity)
  have hδ_lt_T : δ < T := (min_le_left _ _).trans_lt (half_lt_self hT_pos)
  have hδ_K : δ * K_const ≤ ε / 6 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le).trans_eq (by field_simp)
  have hdy0 : Tendsto (fun n ↦ dist (u₀_seq n) (y_rec n) ^ 2 / 2) atTop (𝓝 0) := by
    simpa using ((hu₀_lim.dist hy_lim).pow 2).div_const 2
  have hgδ_lim := tendsto_energy_eviFlow_of_tendstoMosco hM hF_prop hf_prop hF_conv hf_conv
    hF_lsc hf_lsc hu₀_seq ⟨v₀, hv₀⟩ hu₀_lim hδ_pos
  have hdct : Tendsto (fun n ↦ ∫ t in δ..T, g_n n t) atTop (𝓝 (∫ t in δ..T, g t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun n t ↦ g_n n t) (f := g) (μ := volume) (a := δ) (b := T) (l := atTop)
      (fun _ ↦ max |m_low| |g δ + 1|) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n ↦ ?_
      rw [uIoc_of_le hδ_lt_T.le]
      exact ((hgn_int n).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hδ_pos.le))).aestronglyMeasurable
    · filter_upwards [hev_m_low, hgδ_lim.eventually (Iio_mem_nhds (by linarith : g δ < g δ + 1))]
        with n hn_lo hn_up
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hδ_lt_T.le] at ht
      have hanti : g_n n t ≤ g_n n δ := EReal.toReal_le_toReal
        (((hu_n_evi n).antitoneOn (hF_lsc n)) hδ_pos (hδ_pos.trans ht.1) ht.1.le)
        ((hF_prop n).ne_bot _) ((hu_n_evi n).apply_ne_top hδ_pos)
      change |g_n n t| ≤ max |m_low| |g δ + 1|
      exact abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le m_low).trans (hn_lo t ⟨(hδ_pos.trans ht.1).le, ht.2⟩)),
        (hanti.trans (by exact hn_up.le)).trans ((le_abs_self _).trans (le_max_right _ _))⟩
    · refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hδ_lt_T.le] at ht
      exact tendsto_energy_eviFlow_of_tendstoMosco hM hF_prop hf_prop hF_conv hf_conv
        hF_lsc hf_lsc hu₀_seq ⟨v₀, hv₀⟩ hu₀_lim (hδ_pos.trans ht.1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 <| hev_m_low.and <| hev_y.and <|
    (hdy0.eventually (Iio_mem_nhds (by positivity : 0 < ε / 6))).and <|
    (eventually_atTop.2 (Metric.tendsto_atTop.1 hdct (ε / 3) (by positivity)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_lo, hn_y, hn_dy, hn_dct⟩ := hN n hn
  have hgn_ii0δ : IntervalIntegrable (g_n n) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδ_pos.le).2
      ((hgn_int n).mono_set (Icc_subset_Icc_right hδ_lt_T.le))
  have hgn_iiδT : IntervalIntegrable (g_n n) volume δ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδ_lt_T.le).2
      ((hgn_int n).mono_set (Icc_subset_Icc_left hδ_pos.le))
  have hg_ii0δ : IntervalIntegrable g volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδ_pos.le).2
      (hg_int.mono_set (Icc_subset_Icc_right hδ_lt_T.le))
  have hg_iiδT : IntervalIntegrable g volume δ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδ_lt_T.le).2
      (hg_int.mono_set (Icc_subset_Icc_left hδ_pos.le))
  have hint_0δ_lo : δ * m_low ≤ ∫ t in (0 : ℝ)..δ, g_n n t := by
    have := intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const hgn_ii0δ
      fun t ht ↦ hn_lo t ⟨ht.1, ht.2.trans hδ_lt_T.le⟩
    simpa [mul_comm] using this
  have hint_0δ_hi : ∫ t in (0 : ℝ)..δ, g_n n t ≤ δ * ((f u₀).toReal + 1) + ε / 6 := by
    have hevi0 := (hu_n_evi n).exp_mul_dist_sq_sub_le_integral_zero (hF_lsc n) (hlbb_n n)
      hn_y.1 le_rfl hδ_pos.le hδ_pos
    simp only [zero_mul, Real.exp_zero, one_mul] at hevi0
    rw [intervalIntegral.integral_sub intervalIntegrable_const hgn_ii0δ,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, show u_n n 0 = u₀_seq n by
        simp [u_n]] at hevi0
    linarith [mul_le_mul_of_nonneg_left hn_y.2 hδ_pos.le,
      show 0 ≤ dist (u_n n δ) (y_rec n) ^ 2 / 2 by positivity, mem_Iio.1 hn_dy]
  have habs_0δ_n : |∫ t in (0 : ℝ)..δ, g_n n t| ≤ δ * max |m_low| (|(f u₀).toReal + 1|) + ε / 6 :=
    abs_le.2 ⟨by nlinarith [le_max_left |m_low| (|(f u₀).toReal + 1|), neg_abs_le m_low],
      by nlinarith [le_max_right |m_low| (|(f u₀).toReal + 1|), le_abs_self ((f u₀).toReal + 1)]⟩
  have habs_0δ_u : |∫ t in (0 : ℝ)..δ, g t| ≤ δ * B_g := by
    change ‖∫ t in (0 : ℝ)..δ, g t‖ ≤ δ * B_g
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_pos hδ_pos, mul_comm])
    rw [uIoc_of_le hδ_pos.le] at ht
    simpa [Real.norm_eq_abs] using hg_bdd t ⟨ht.1.le, ht.2.trans hδ_lt_T.le⟩
  have hsplit_n := (intervalIntegral.integral_add_adjacent_intervals hgn_ii0δ hgn_iiδT).symm
  have hsplit_u := (intervalIntegral.integral_add_adjacent_intervals hg_ii0δ hg_iiδT).symm
  change dist (∫ t in (0 : ℝ)..T, g_n n t) (∫ t in (0 : ℝ)..T, g t) < ε
  rw [Real.dist_eq] at hn_dct ⊢
  rw [hsplit_n, hsplit_u]
  have htri : |((∫ t in (0 : ℝ)..δ, g_n n t) + ∫ t in δ..T, g_n n t) -
      ((∫ t in (0 : ℝ)..δ, g t) + ∫ t in δ..T, g t)| ≤
      |∫ t in (0 : ℝ)..δ, g_n n t| + |∫ t in (0 : ℝ)..δ, g t| +
        |(∫ t in δ..T, g_n n t) - ∫ t in δ..T, g t| :=
    (congrArg abs (by ring)).trans_le
      ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl))
  dsimp [K_const] at hδ_K; linarith

private lemma integral_mul_inner_deriv_eq_ibp {v ψ ψ' : ℝ → E} {Kv : ℝ≥0}
    (hLip_v : LipschitzWith Kv v) (hcont_ψ : Continuous ψ) (hcont_ψ' : Continuous ψ')
    (hd_ψ : ∀ t, HasDerivAt ψ (ψ' t) t) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, t * ⟪deriv v t, ψ t⟫ =
      T * ⟪v T, ψ T⟫ - ∫ t in (0 : ℝ)..T, ⟪v t, ψ t + t • ψ' t⟫ := by
  set φ : ℝ → E := fun t ↦ t • ψ t
  set φ' : ℝ → E := fun t ↦ ψ t + t • ψ' t
  have hd_φ : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦
    ((hasDerivAt_id t).smul (hd_ψ t)).congr_deriv (by dsimp [φ']; rw [one_smul, add_comm])
  have hcont_φ' : Continuous φ' := hcont_ψ.add (continuous_id.smul hcont_ψ')
  obtain ⟨B_φ', hB_φ'⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_Icc.image_of_continuousOn (s := Icc 0 T) hcont_φ'.continuousOn).isBounded
  set L_φ : ℝ≥0 := (max B_φ' 0).toNNReal
  have hLip_φ : LipschitzOnWith L_φ φ (Icc 0 T) := by
    refine (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ (hd_φ t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hB_φ' _ (mem_image_of_mem φ' ht)).trans (le_max_left _ _)
  obtain ⟨B_v, hB_v⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_Icc.image_of_continuousOn (s := Icc 0 T) hLip_v.continuous.continuousOn).isBounded
  obtain ⟨B_φ, hB_φ⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_Icc.image_of_continuousOn (s := Icc 0 T)
      (continuous_id.smul hcont_ψ).continuousOn).isBounded
  set Mv : ℝ := max B_v 0
  set Mφ : ℝ := max B_φ 0
  set q : ℝ → ℝ := fun t ↦ ⟪v t, φ t⟫
  have hq_lip : LipschitzOnWith (Kv * Mφ.toNNReal + Mv.toNNReal * L_φ) q (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.dist_eq]
    have hv_s : ‖v s‖ ≤ Mv := (hB_v _ (mem_image_of_mem v hs)).trans (le_max_left _ _)
    have hφ_t : ‖φ t‖ ≤ Mφ := (hB_φ _ (mem_image_of_mem φ ht)).trans (le_max_left _ _)
    have hv_d : ‖v s - v t‖ ≤ (Kv : ℝ) * dist s t := by
      simpa only [dist_eq_norm] using hLip_v.dist_le_mul s t
    have hφ_d : ‖φ s - φ t‖ ≤ (L_φ : ℝ) * dist s t := by
      simpa only [dist_eq_norm] using hLip_φ.dist_le_mul s hs t ht
    calc |q s - q t| = |⟪v s - v t, φ t⟫ + ⟪v s, φ s - φ t⟫| := by
          congr 1; dsimp [q]; rw [inner_sub_left, inner_sub_right]; ring
      _ ≤ ‖v s - v t‖ * ‖φ t‖ + ‖v s‖ * ‖φ s - φ t‖ :=
          (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
            (abs_real_inner_le_norm _ _))
      _ ≤ (Kv : ℝ) * dist s t * Mφ + Mv * ((L_φ : ℝ) * dist s t) :=
          add_le_add (mul_le_mul hv_d hφ_t (norm_nonneg _) (by positivity))
            (mul_le_mul hv_s hφ_d (norm_nonneg _) (le_max_right _ _))
      _ = ((Kv * Mφ.toNNReal + Mv.toNNReal * L_φ : ℝ≥0) : ℝ) * dist s t := by
          push_cast; rw [Real.coe_toNNReal Mφ (le_max_right _ _),
            Real.coe_toNNReal Mv (le_max_right _ _)]; ring
  have hq_ac : AbsolutelyContinuousOnInterval q 0 T := hq_lip.absolutelyContinuousOnInterval
  have hderiv_ae : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      deriv q t = t * ⟪deriv v t, ψ t⟫ + ⟪v t, φ' t⟫ := by
    filter_upwards [hLip_v.ae_differentiableAt_real] with t hdv _
    rw [(hdv.hasDerivAt.inner ℝ (hd_φ t)).deriv]
    dsimp [φ]; rw [real_inner_smul_right]; ring
  have hint_lhs : IntervalIntegrable (fun t ↦ t * ⟪deriv v t, ψ t⟫) volume 0 T := by
    obtain ⟨B_ψ, hB_ψ⟩ := isBounded_iff_forall_norm_le.1
      (isCompact_Icc.image_of_continuousOn (s := Icc 0 T) hcont_ψ.continuousOn).isBounded
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 <|
      (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
        (continuous_inner.comp_aestronglyMeasurable
          ((stronglyMeasurable_deriv v).aestronglyMeasurable.prodMk
            hcont_ψ.aestronglyMeasurable)))
        (T * ((Kv : ℝ) * max B_ψ 0))
        ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ ?_)).integrable
        le_rfl
    change |t * ⟪deriv v t, ψ t⟫| ≤ _
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul ht.2 ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_deriv_le_of_lipschitz hLip_v)
        ((hB_ψ _ (mem_image_of_mem ψ ht)).trans (le_max_left _ _))
        (norm_nonneg _) (NNReal.coe_nonneg _))) (abs_nonneg _) hT.le
  have hint_rhs : IntervalIntegrable (fun t ↦ ⟪v t, φ' t⟫) volume 0 T :=
    (hLip_v.continuous.inner hcont_φ').intervalIntegrable 0 T
  have hftc := hq_ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hderiv_ae,
    intervalIntegral.integral_add hint_lhs hint_rhs,
    show q 0 = 0 by simp [q, φ], show q T = T * ⟪v T, ψ T⟫ by simp [q, φ, real_inner_smul_right],
    sub_zero] at hftc
  linarith

private lemma abs_integral_mul_inner_sub_le_sqrt
    {T : ℝ} {v : ℝ → E} {Kv : ℝ≥0} (hLip_v : LipschitzWith Kv v) {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    {Kg : ℝ} (hg_bnd : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ Kg)
    {M : ℝ} (hT : 0 ≤ T) (hM_nn : 0 ≤ M)
    (hM_le : ∫ t in (0 : ℝ)..T, t * ‖deriv v t‖ ^ 2 ≤ M) :
    |∫ t in (0 : ℝ)..T, t * ⟪deriv v t, g t⟫| ≤
      Real.sqrt M * Real.sqrt (T * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) := by
  have hprod_ii : IntervalIntegrable (fun t ↦ t * ⟪deriv v t, g t⟫) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 <|
      (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
        (continuous_inner.comp_aestronglyMeasurable
          ((stronglyMeasurable_deriv v).aestronglyMeasurable.prodMk hg_meas)))
        (T * ((Kv : ℝ) * max Kg 0))
        ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
          change |t * ⟪deriv v t, g t⟫| ≤ _
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_mul ht.2 ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (norm_deriv_le_of_lipschitz hLip_v)
              ((hg_bnd t ht).trans (le_max_left _ _)) (norm_nonneg _) (NNReal.coe_nonneg _)))
            (abs_nonneg _) hT)).integrable le_rfl
  have hf2_ii : IntervalIntegrable (fun t ↦ t * ‖deriv v t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 <|
      (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
        ((aestronglyMeasurable_deriv v _).norm.pow 2)) (T * (Kv : ℝ) ^ 2)
        ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
          change ‖t * ‖deriv v t‖ ^ 2‖ ≤ _
          rw [Real.norm_of_nonneg (mul_nonneg ht.1 (sq_nonneg _))]
          exact mul_le_mul ht.2 (pow_le_pow_left₀ (norm_nonneg _)
            (norm_deriv_le_of_lipschitz hLip_v) 2) (sq_nonneg _) hT)).integrable le_rfl
  have hg2_ii : IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 <|
      (MemLp.of_bound (hg_meas.norm.pow 2) (max Kg 0 ^ 2)
        ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
          change ‖‖g t‖ ^ 2‖ ≤ _
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((hg_bnd t ht).trans (le_max_left _ _)) 2)).integrable le_rfl
  have htg2_ii : IntervalIntegrable (fun t ↦ t * ‖g t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 <|
      (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul (hg_meas.norm.pow 2))
        (T * max Kg 0 ^ 2)
        ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
          change ‖t * ‖g t‖ ^ 2‖ ≤ _
          rw [Real.norm_of_nonneg (mul_nonneg ht.1 (sq_nonneg _))]
          exact mul_le_mul ht.2 (pow_le_pow_left₀ (norm_nonneg _)
            ((hg_bnd t ht).trans (le_max_left _ _)) 2) (sq_nonneg _) hT)).integrable le_rfl
  set I := ∫ t in (0 : ℝ)..T, t * ⟪deriv v t, g t⟫
  set G := T * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2
  have hG_nn : 0 ≤ G := mul_nonneg hT (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  have hquad : ∀ C : ℝ, 0 < C → 2 * |I| ≤ C * M + C⁻¹ * G := fun C hC ↦ by
    have hs_le : ∀ s : ℝ, s ^ 2 = 1 → 2 * (s * I) ≤ C * M + C⁻¹ * G := fun s hsq ↦ by
      have hpt : ∀ t ∈ Icc 0 T,
          2 * (s * (t * ⟪deriv v t, g t⟫)) ≤ C * (t * ‖deriv v t‖ ^ 2) + C⁻¹ * (t * ‖g t‖ ^ 2) :=
        fun t ht ↦ by
          have h0 : 0 ≤ ‖(Real.sqrt C) • deriv v t - (s * (Real.sqrt C)⁻¹) • g t‖ ^ 2 :=
            sq_nonneg _
          have hexp : ‖(Real.sqrt C) • deriv v t - (s * (Real.sqrt C)⁻¹) • g t‖ ^ 2 =
              C * ‖deriv v t‖ ^ 2 - 2 * (s * ⟪deriv v t, g t⟫) + C⁻¹ * ‖g t‖ ^ 2 := by
            rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
              Real.norm_of_nonneg (Real.sqrt_nonneg C)]
            have hn_s : ‖s * (Real.sqrt C)⁻¹‖ = |s| * (Real.sqrt C)⁻¹ := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg C))]
            rw [hn_s, mul_pow, mul_pow, Real.sq_sqrt hC.le, mul_pow, sq_abs, hsq, one_mul,
              inv_pow, Real.sq_sqrt hC.le, conj_trivial]
            have hsc : Real.sqrt C * (s * (Real.sqrt C)⁻¹) = s := by
              have hsne : Real.sqrt C ≠ 0 := (Real.sqrt_pos.2 hC).ne'
              field_simp
            have hmid : Real.sqrt C * (s * (Real.sqrt C)⁻¹ * ⟪deriv v t, g t⟫) =
                s * ⟪deriv v t, g t⟫ := by
              rw [← mul_assoc, hsc]
            rw [hmid]
          linarith [mul_le_mul_of_nonneg_left (h0.trans_eq hexp) ht.1]
      have hint_pt := intervalIntegral.integral_mono_on hT ((hprod_ii.const_mul s).const_mul 2)
        ((hf2_ii.const_mul C).add (htg2_ii.const_mul C⁻¹)) hpt
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hf2_ii.const_mul C) (htg2_ii.const_mul C⁻¹),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_pt
      have htg_le_G : ∫ t in (0 : ℝ)..T, t * ‖g t‖ ^ 2 ≤ G := by
        rw [show G = ∫ t in (0 : ℝ)..T, T * ‖g t‖ ^ 2 from
          (intervalIntegral.integral_const_mul T _).symm]
        exact intervalIntegral.integral_mono_on hT htg2_ii (hg2_ii.const_mul T) fun t ht ↦
          mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)
      nlinarith [inv_pos.2 hC]
    rcases abs_choice I with h | h <;> rw [h]
    · simpa using hs_le 1 (by norm_num)
    · simpa using hs_le (-1) (by norm_num)
  by_cases hM0 : M = 0
  · rw [hM0, Real.sqrt_zero, zero_mul, abs_nonpos_iff]
    by_contra hI_ne
    have hI_pos : 0 < |I| := abs_pos.2 hI_ne
    set C := (G + 1) / |I|
    have hq := hquad C (by positivity)
    rw [hM0, mul_zero, zero_add, show C⁻¹ * G = G * |I| / (G + 1) by
      dsimp [C]; field_simp] at hq
    have hlt1 : G * |I| / (G + 1) < |I| := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    by_cases hG0 : G = 0
    · rw [hG0, Real.sqrt_zero, mul_zero, abs_nonpos_iff]
      by_contra hI_ne
      have hI_pos : 0 < |I| := abs_pos.2 hI_ne
      set C := |I| / M
      have hq := hquad C (by positivity)
      rw [hG0, mul_zero, add_zero, show C * M = |I| by dsimp [C]; field_simp] at hq
      linarith
    · have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      have hq := hquad (Real.sqrt G / Real.sqrt M) (by positivity)
      have hsqrt_eq : (Real.sqrt G / Real.sqrt M) * M + (Real.sqrt G / Real.sqrt M)⁻¹ * G =
          2 * (Real.sqrt M * Real.sqrt G) := by
        have hm_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM_pos).ne'
        have hg_ne : Real.sqrt G ≠ 0 := (Real.sqrt_pos.2 hG_pos).ne'
        have hm2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nn
        have hg2 : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG_nn
        calc (Real.sqrt G / Real.sqrt M) * M + (Real.sqrt G / Real.sqrt M)⁻¹ * G
            = (Real.sqrt G / Real.sqrt M) * Real.sqrt M ^ 2 +
                (Real.sqrt M / Real.sqrt G) * Real.sqrt G ^ 2 := by
              rw [hm2, hg2, inv_div]
          _ = 2 * (Real.sqrt M * Real.sqrt G) := by field_simp; ring
      linarith

private lemma tendsto_integral_mul_inner_deriv
    {u_n : ℕ → ℝ → E} {u : ℝ → E} {Ku : ℝ≥0}
    (hLip_n : ∀ n, ∃ Kn : ℝ≥0, LipschitzWith Kn (u_n n)) (hLip_u : LipschitzWith Ku u)
    {T : ℝ} (hT : 0 < T) (hunif : TendstoUniformlyOn u_n u atTop (Icc 0 T))
    (hM_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∫ t in (0 : ℝ)..T, t * ‖deriv (u_n n) t‖ ^ 2 ≤ M) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, deriv u t⟫) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, t * ‖deriv u t‖ ^ 2)) := by
  obtain ⟨M, hM_nn, hM⟩ := hM_bdd
  let D : ℝ → ℝ → E := fun h s ↦ h⁻¹ • (u (s + h) - u s)
  let V : ℝ → ℝ → ℝ → E := fun h η t ↦ η⁻¹ • ∫ s in t..(t + η), D h s
  have hD_cont : ∀ h, Continuous (D h) := fun h ↦
    continuous_const.smul ((hLip_u.continuous.comp (continuous_id.add continuous_const)).sub
      hLip_u.continuous)
  have hD_norm : ∀ {h : ℝ}, 0 < h → ∀ s, ‖D h s‖ ≤ Ku := fun {h} hh s ↦ by
    dsimp [D]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
    have hd := hLip_u.dist_le_mul (s + h) s
    rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh] at hd
    exact (inv_mul_le_iff₀ hh).2 (hd.trans_eq (mul_comm _ _))
  have hV_deriv : ∀ {h η : ℝ}, 0 < η → ∀ t, HasDerivAt (V h η) (η⁻¹ • (D h (t + η) - D h t)) t :=
    fun {h η} hη t ↦ by
      have hprim : ∀ r, HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, D h s) (D h r) r := fun r ↦
        ((hD_cont h).integral_hasStrictDerivAt 0 r).hasDerivAt
      have hdiff : V h η = fun x ↦ η⁻¹ • ((∫ s in (0 : ℝ)..(x + η), D h s) -
          ∫ s in (0 : ℝ)..x, D h s) := by
        ext x; dsimp [V]; congr 1
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((hD_cont h).intervalIntegrable (μ := volume) 0 x)
          ((hD_cont h).intervalIntegrable (μ := volume) x (x + η))
        exact eq_sub_of_add_eq' hadj
      rw [hdiff]
      exact (((hprim (t + η)).comp_add_const t η).sub (hprim t)).const_smul η⁻¹
  have hV_norm : ∀ {h η : ℝ}, 0 < h → 0 < η → ∀ t, ‖V h η t‖ ≤ Ku := fun {h η} hh hη t ↦ by
    dsimp [V]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + η)
      (C := (Ku : ℝ)) fun s _ ↦ hD_norm hh s
    rw [add_sub_cancel_left, abs_of_pos hη] at hint
    exact (inv_mul_le_iff₀ hη).2 (hint.trans_eq (mul_comm _ _))
  have hshift_gt : ∀ t : ℝ, Tendsto (fun r : ℝ ↦ t + r) (𝓝[>] 0) (𝓝[>] t) := fun t ↦
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using tendsto_const_nhds.add ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
        nhdsWithin_le_nhds),
        Filter.mem_of_superset (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
          fun r (hr : 0 < r) ↦ by simpa using hr⟩
  have hDh_lim : Tendsto (fun h ↦ ∫ t in (0 : ℝ)..T, ‖deriv u t - D h t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hzero : ∫ _ in (0 : ℝ)..T, (0 : ℝ) = 0 := by simp
    have ht_zero : Tendsto (fun h ↦ ∫ t in (0 : ℝ)..T, ‖deriv u t - D h t‖ ^ 2) (𝓝[>] 0)
        (𝓝 (∫ _ in (0 : ℝ)..T, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := fun h t ↦ ‖deriv u t - D h t‖ ^ 2) (f := fun _ ↦ (0 : ℝ)) (μ := volume)
        (a := 0) (b := T) (l := 𝓝[>] 0) (fun _ ↦ (2 * (Ku : ℝ)) ^ 2) ?_ ?_
        intervalIntegrable_const ?_
      · exact Eventually.of_forall fun h ↦
          (((aestronglyMeasurable_deriv u _).sub (hD_cont h).aestronglyMeasurable).norm.pow 2)
            |>.restrict
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        refine Eventually.of_forall fun t _ ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          ((add_le_add (norm_deriv_le_of_lipschitz hLip_u) (hD_norm hh t)).trans_eq
            (two_mul _).symm)) 2
      · filter_upwards [hLip_u.ae_differentiableAt_real] with t hdt _
        have hsl := ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1
          hdt.hasDerivAt.hasDerivWithinAt).comp (hshift_gt t)
        have hD_pt : Tendsto (fun h ↦ D h t) (𝓝[>] 0) (𝓝 (deriv u t)) :=
          hsl.congr fun h ↦ by simp [slope, D]
        have hsub : Tendsto (fun h ↦ deriv u t - D h t) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := deriv u t)).sub hD_pt
        simpa using (hsub.norm).pow 2
    rwa [hzero] at ht_zero
  have hVη_lim : ∀ {h : ℝ}, 0 < h →
      Tendsto (fun η ↦ ∫ t in (0 : ℝ)..T, ‖deriv u t - V h η t‖ ^ 2) (𝓝[>] 0)
        (𝓝 (∫ t in (0 : ℝ)..T, ‖deriv u t - D h t‖ ^ 2)) := fun {h} hh ↦ by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun η t ↦ ‖deriv u t - V h η t‖ ^ 2) (f := fun t ↦ ‖deriv u t - D h t‖ ^ 2)
      (μ := volume) (a := 0) (b := T) (l := 𝓝[>] 0) (fun _ ↦ (2 * (Ku : ℝ)) ^ 2) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      have hV_c : Continuous (V h η) :=
        continuous_iff_continuousAt.2 fun t ↦ (hV_deriv hη t).continuousAt
      exact (((aestronglyMeasurable_deriv u _).sub hV_c.aestronglyMeasurable).norm.pow 2).restrict
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      refine Eventually.of_forall fun t _ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        ((add_le_add (norm_deriv_le_of_lipschitz hLip_u) (hV_norm hh hη t)).trans_eq
          (two_mul _).symm)) 2
    · refine Eventually.of_forall fun t _ ↦ ?_
      have hprim : ∀ r, HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, D h s) (D h r) r := fun r ↦
        ((hD_cont h).integral_hasStrictDerivAt 0 r).hasDerivAt
      have hsl := ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1
        (hprim t).hasDerivWithinAt).comp (hshift_gt t)
      have hV_pt : Tendsto (fun η ↦ V h η t) (𝓝[>] 0) (𝓝 (D h t)) :=
        hsl.congr fun η ↦ by
          dsimp [Function.comp_def, slope, V]
          have hadj := eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
            ((hD_cont h).intervalIntegrable (μ := volume) 0 t)
            ((hD_cont h).intervalIntegrable (μ := volume) t (t + η)))
          rw [hadj, add_sub_cancel_left]
      exact ((tendsto_const_nhds (x := deriv u t)).sub hV_pt).norm.pow 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Mu : ℝ := T * (T * (Ku : ℝ) ^ 2)
  have hMu_le : ∫ t in (0 : ℝ)..T, t * ‖deriv u t‖ ^ 2 ≤ Mu := by
    have hii : IntervalIntegrable (fun t ↦ t * ‖deriv u t‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 <|
        (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
          ((aestronglyMeasurable_deriv u _).norm.pow 2)) (T * (Ku : ℝ) ^ 2)
          ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
            change ‖t * ‖deriv u t‖ ^ 2‖ ≤ _
            rw [Real.norm_of_nonneg (mul_nonneg ht.1 (sq_nonneg _))]
            exact mul_le_mul ht.2 (pow_le_pow_left₀ (norm_nonneg _)
              (norm_deriv_le_of_lipschitz hLip_u) 2) (sq_nonneg _) hT.le)).integrable le_rfl
    refine (intervalIntegral.integral_mono_on hT.le hii intervalIntegrable_const
      fun t ht ↦ mul_le_mul ht.2 (pow_le_pow_left₀ (norm_nonneg _)
        (norm_deriv_le_of_lipschitz hLip_u) 2) (sq_nonneg _) hT.le).trans_eq ?_
    simp only [Mu, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  set K_sqrt : ℝ := (Real.sqrt M + Real.sqrt Mu) * Real.sqrt T + 1
  have hKs_pos : 0 < K_sqrt := by dsimp [K_sqrt]; positivity
  have hδ2_pos : 0 < (ε / (3 * K_sqrt)) ^ 2 := by positivity
  obtain ⟨h, hh_lt, hh_pos⟩ := ((hDh_lim.eventually (Iio_mem_nhds hδ2_pos)).and
    self_mem_nhdsWithin).exists
  have hh_pos' : 0 < h := hh_pos
  have hη_mem : ∀ᶠ η in 𝓝[>] 0,
      ∫ t in (0 : ℝ)..T, ‖deriv u t - V h η t‖ ^ 2 < (ε / (3 * K_sqrt)) ^ 2 :=
    (hVη_lim hh_pos').eventually (Iio_mem_nhds (by linarith [hh_lt]))
  obtain ⟨η, hη_lt, hη_pos⟩ := (hη_mem.and self_mem_nhdsWithin).exists
  have hη_pos' : 0 < η := hη_pos
  set ψ : ℝ → E := V h η
  set ψ' : ℝ → E := fun t ↦ η⁻¹ • (D h (t + η) - D h t)
  have hcont_ψ' : Continuous ψ' := continuous_const.smul
    (((hD_cont h).comp (continuous_id.add continuous_const)).sub (hD_cont h))
  have hcont_ψ : Continuous ψ :=
    continuous_iff_continuousAt.2 fun t ↦ (hV_deriv hη_pos' t).continuousAt
  have hI_ψ_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, ψ t⟫) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, t * ⟪deriv u t, ψ t⟫)) := by
    have hibp_n : ∀ n, ∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, ψ t⟫ =
        T * ⟪u_n n T, ψ T⟫ - ∫ t in (0 : ℝ)..T, ⟪u_n n t, ψ t + t • ψ' t⟫ := fun n ↦ by
      obtain ⟨Kn, hLip_n'⟩ := hLip_n n
      exact integral_mul_inner_deriv_eq_ibp hLip_n' hcont_ψ hcont_ψ' (hV_deriv hη_pos') hT
    have hibp_u : ∫ t in (0 : ℝ)..T, t * ⟪deriv u t, ψ t⟫ =
        T * ⟪u T, ψ T⟫ - ∫ t in (0 : ℝ)..T, ⟪u t, ψ t + t • ψ' t⟫ :=
      integral_mul_inner_deriv_eq_ibp hLip_u hcont_ψ hcont_ψ' (hV_deriv hη_pos') hT
    simp_rw [hibp_n, hibp_u]
    refine (tendsto_const_nhds.mul ((hunif.tendsto_at ⟨hT.le, le_rfl⟩).inner
      tendsto_const_nhds)).sub ?_
    obtain ⟨B_φ', hB_φ'⟩ := isBounded_iff_forall_norm_le.1
      (isCompact_Icc.image_of_continuousOn (s := Icc 0 T)
        (hcont_ψ.add (continuous_id.smul hcont_ψ')).continuousOn).isBounded
    obtain ⟨B_u, hB_u⟩ := isBounded_iff_forall_norm_le.1
      (isCompact_Icc.image_of_continuousOn (s := Icc 0 T) hLip_u.continuous.continuousOn).isBounded
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (max B_u 0 + 1) * max B_φ' 0) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun n ↦ by
        obtain ⟨Kn, hLip_n'⟩ := hLip_n n
        exact (hLip_n'.continuous.inner (hcont_ψ.add
          (continuous_id.smul hcont_ψ'))).aestronglyMeasurable.restrict
    · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif 1 zero_lt_one] with n hn
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hT.le] at ht
      have ht_Icc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
      have hd : ‖u_n n t - u t‖ < 1 := by
        simpa [dist_comm, dist_eq_norm] using hn t ht_Icc
      have hut : ‖u t‖ ≤ max B_u 0 :=
        (hB_u _ (mem_image_of_mem u ht_Icc)).trans (le_max_left B_u 0)
      have hnt : ‖u_n n t‖ ≤ max B_u 0 + 1 := by
        have htri : ‖u_n n t‖ ≤ ‖u_n n t - u t‖ + ‖u t‖ :=
          (congrArg norm (sub_add_cancel _ _).symm).trans_le (norm_add_le _ _)
        linarith
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hnt
        ((hB_φ' _ (mem_image_of_mem _ ht_Icc)).trans (le_max_left _ _))
        (norm_nonneg _) (by positivity))
    · refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hT.le] at ht
      exact (hunif.tendsto_at ⟨ht.1.le, ht.2⟩).inner tendsto_const_nhds
  have hsqrt_err : Real.sqrt (T * ∫ t in (0 : ℝ)..T, ‖deriv u t - ψ t‖ ^ 2) ≤
      Real.sqrt T * (ε / (3 * K_sqrt)) := by
    rw [Real.sqrt_mul hT.le]
    exact mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hη_lt.le).trans_eq (Real.sqrt_sq (by positivity))) (Real.sqrt_nonneg _)
  have hdiff_meas : AEStronglyMeasurable (fun t ↦ deriv u t - ψ t) (volume.restrict (Icc 0 T)) :=
    ((aestronglyMeasurable_deriv u _).sub hcont_ψ.aestronglyMeasurable).restrict
  have hdiff_bnd : ∀ t ∈ Icc 0 T, ‖deriv u t - ψ t‖ ≤ 2 * (Ku : ℝ) := fun t _ ↦
    (norm_sub_le _ _).trans
      ((add_le_add (norm_deriv_le_of_lipschitz hLip_u) (hV_norm hh_pos' hη_pos' t)).trans_eq
        (two_mul _).symm)
  have herr_u : |∫ t in (0 : ℝ)..T, t * ⟪deriv u t, deriv u t - ψ t⟫| ≤
      Real.sqrt Mu * (Real.sqrt T * (ε / (3 * K_sqrt))) :=
    (abs_integral_mul_inner_sub_le_sqrt hLip_u hdiff_meas hdiff_bnd hT.le (by positivity)
      hMu_le).trans (mul_le_mul_of_nonneg_left hsqrt_err (Real.sqrt_nonneg _))
  have herr_n : ∀ n, |∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, deriv u t - ψ t⟫| ≤
      Real.sqrt M * (Real.sqrt T * (ε / (3 * K_sqrt))) := fun n ↦ by
    obtain ⟨Kn, hLip_n'⟩ := hLip_n n
    exact (abs_integral_mul_inner_sub_le_sqrt hLip_n' hdiff_meas hdiff_bnd hT.le hM_nn
      (hM n)).trans (mul_le_mul_of_nonneg_left hsqrt_err (Real.sqrt_nonneg _))
  have h_sum_bound : (Real.sqrt M + Real.sqrt Mu) * (Real.sqrt T * (ε / (3 * K_sqrt))) < ε / 3 := by
    have heq : (Real.sqrt M + Real.sqrt Mu) * (Real.sqrt T * (ε / (3 * K_sqrt))) =
        ((Real.sqrt M + Real.sqrt Mu) * Real.sqrt T) / K_sqrt * (ε / 3) := by
      have hne : K_sqrt ≠ 0 := hKs_pos.ne'
      field_simp
    rw [heq]
    have hlt1 : (Real.sqrt M + Real.sqrt Mu) * Real.sqrt T / K_sqrt < 1 := by
      rw [div_lt_one hKs_pos]; dsimp [K_sqrt]; linarith
    nlinarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hI_ψ_lim (ε / 3) (by positivity)
  refine ⟨N, fun n hnN ↦ ?_⟩
  have hn := hN n hnN
  have hsplit_n : (∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, deriv u t⟫) -
      ∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, ψ t⟫ =
      ∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, deriv u t - ψ t⟫ := by
    obtain ⟨Kn, hLip_n'⟩ := hLip_n n
    have hii1 : IntervalIntegrable (fun t ↦ t * ⟪deriv (u_n n) t, deriv u t⟫) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 <|
        (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
          (continuous_inner.comp_aestronglyMeasurable
            ((stronglyMeasurable_deriv (u_n n)).aestronglyMeasurable.prodMk
              (stronglyMeasurable_deriv u).aestronglyMeasurable)))
          (T * ((Kn : ℝ) * (Ku : ℝ)))
          ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
            change |t * ⟪deriv (u_n n) t, deriv u t⟫| ≤ _
            rw [abs_mul, abs_of_nonneg ht.1]
            exact mul_le_mul ht.2 ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul (norm_deriv_le_of_lipschitz hLip_n') (norm_deriv_le_of_lipschitz hLip_u)
                (norm_nonneg _) (NNReal.coe_nonneg _))) (abs_nonneg _) hT.le)).integrable le_rfl
    have hii2 : IntervalIntegrable (fun t ↦ t * ⟪deriv (u_n n) t, ψ t⟫) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 <|
        (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
          (continuous_inner.comp_aestronglyMeasurable
            ((stronglyMeasurable_deriv (u_n n)).aestronglyMeasurable.prodMk
              hcont_ψ.aestronglyMeasurable)))
          (T * ((Kn : ℝ) * (Ku : ℝ)))
          ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
            change |t * ⟪deriv (u_n n) t, ψ t⟫| ≤ _
            rw [abs_mul, abs_of_nonneg ht.1]
            exact mul_le_mul ht.2 ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul (norm_deriv_le_of_lipschitz hLip_n') (hV_norm hh_pos' hη_pos' t)
                (norm_nonneg _) (NNReal.coe_nonneg _))) (abs_nonneg _) hT.le)).integrable le_rfl
    rw [← intervalIntegral.integral_sub hii1 hii2]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [inner_sub_right, mul_sub]
  have hsplit_u : (∫ t in (0 : ℝ)..T, t * ‖deriv u t‖ ^ 2) -
      ∫ t in (0 : ℝ)..T, t * ⟪deriv u t, ψ t⟫ =
      ∫ t in (0 : ℝ)..T, t * ⟪deriv u t, deriv u t - ψ t⟫ := by
    have hii1 : IntervalIntegrable (fun t ↦ t * ‖deriv u t‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 <|
        (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
          ((aestronglyMeasurable_deriv u _).norm.pow 2)) (T * (Ku : ℝ) ^ 2)
          ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
            change ‖t * ‖deriv u t‖ ^ 2‖ ≤ _
            rw [Real.norm_of_nonneg (mul_nonneg ht.1 (sq_nonneg _))]
            exact mul_le_mul ht.2 (pow_le_pow_left₀ (norm_nonneg _)
              (norm_deriv_le_of_lipschitz hLip_u) 2) (sq_nonneg _) hT.le)).integrable le_rfl
    have hii2 : IntervalIntegrable (fun t ↦ t * ⟪deriv u t, ψ t⟫) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 <|
        (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
          (continuous_inner.comp_aestronglyMeasurable
            ((stronglyMeasurable_deriv u).aestronglyMeasurable.prodMk
              hcont_ψ.aestronglyMeasurable)))
          (T * ((Ku : ℝ) * (Ku : ℝ)))
          ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
            change |t * ⟪deriv u t, ψ t⟫| ≤ _
            rw [abs_mul, abs_of_nonneg ht.1]
            exact mul_le_mul ht.2 ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul (norm_deriv_le_of_lipschitz hLip_u) (hV_norm hh_pos' hη_pos' t)
                (norm_nonneg _) (NNReal.coe_nonneg _))) (abs_nonneg _) hT.le)).integrable le_rfl
    rw [← intervalIntegral.integral_sub hii1 hii2]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, mul_sub]
  rw [Real.dist_eq] at hn ⊢
  calc |(∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, deriv u t⟫) -
        ∫ t in (0 : ℝ)..T, t * ‖deriv u t‖ ^ 2|
      = |(∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, deriv u t - ψ t⟫) +
          ((∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, ψ t⟫) -
            ∫ t in (0 : ℝ)..T, t * ⟪deriv u t, ψ t⟫) -
          ∫ t in (0 : ℝ)..T, t * ⟪deriv u t, deriv u t - ψ t⟫| := by
        congr 1; linarith
    _ ≤ |∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, deriv u t - ψ t⟫| +
          |(∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, ψ t⟫) -
            ∫ t in (0 : ℝ)..T, t * ⟪deriv u t, ψ t⟫| +
          |∫ t in (0 : ℝ)..T, t * ⟪deriv u t, deriv u t - ψ t⟫| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have htot : |∫ t in (0 : ℝ)..T, t * ⟪deriv (u_n n) t, deriv u t - ψ t⟫| +
            |∫ t in (0 : ℝ)..T, t * ⟪deriv u t, deriv u t - ψ t⟫| ≤
            (Real.sqrt M + Real.sqrt Mu) * (Real.sqrt T * (ε / (3 * K_sqrt))) := by
          linarith [herr_n n, herr_u]
        linarith
    _ = ε := by ring

/-- **Attouch evolutionary convergence of subgradient flows (sequential form).** Let `F n` and `f`
be proper, lower semicontinuous functionals with convex real epigraphs on a finite-dimensional
real inner product space `E`, such that `F n` Mosco-converges to `f`. Let `u_n` (`n : ℕ`) and
`u` be Lipschitz subgradient flows of `F n` and `f` with `u_n n 0 = u₀_seq n`, `u 0 = u₀`,
`u₀_seq n ∈ dom ∂(F n)`, `u₀ ∈ dom ∂f`, and `u₀_seq → u₀`. Then for every `T ≥ 0`:
1. `u_n n → u` uniformly on `[0, T]`;
2. `∫ t in 0..T, t * ‖deriv (u_n n) t - deriv u t‖ ^ 2 → 0` (and the equivalent weighted `L²`
   integral with respect to `volume.withDensity (fun t ↦ ENNReal.ofReal t)` on `Icc 0 T` converges
   to `0`). -/
theorem tendstoMosco_subgradientFlow_convergence
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TauCeti.TendstoMosco F f)
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    {u_n : ℕ → ℝ → E} {u : ℝ → E} {K_n : ℕ → ℝ≥0} {K : ℝ≥0}
    (hLip_n : ∀ n, LipschitzOnWith (K_n n) (u_n n) (Ici 0))
    (hLip_u : LipschitzOnWith K u (Ici 0))
    (hflow_n : ∀ n, IsSubgradientFlow (F n) (u_n n)) (hflow_u : IsSubgradientFlow f u)
    {u₀_seq : ℕ → E} {u₀ : E}
    (hu₀_seq : ∀ n, (TauCeti.subdifferential (innerₗ E) (F n) (u₀_seq n)).Nonempty)
    (hu₀ : (TauCeti.subdifferential (innerₗ E) f u₀).Nonempty)
    (hu_n0 : ∀ n, u_n n 0 = u₀_seq n) (hu0 : u 0 = u₀)
    (hu₀_lim : Tendsto u₀_seq atTop (𝓝 u₀)) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn u_n u atTop (Icc 0 T) ∧
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, t * ‖deriv (u_n n) t - deriv u t‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ t in Icc 0 T, ‖deriv (u_n n) t - deriv u t‖ ^ 2 ∂
        (volume.withDensity fun t ↦ ENNReal.ofReal t)) atTop (𝓝 0) := by
  set v_n : ℕ → ℝ → E := fun n t ↦ TauCeti.eviFlow 0 (F n) t.toNNReal (u₀_seq n)
  set v : ℝ → E := fun t ↦ TauCeti.eviFlow 0 f t.toNNReal u₀
  have hv_ex_n := fun n ↦
    brezis_subgradient_flow (hF_prop n) (hF_conv n) (hF_lsc n) (hu₀_seq n)
  have hv_ex := brezis_subgradient_flow hf_prop hf_conv hf_lsc hu₀
  have hLip_v : ∃ Kv : ℝ≥0, LipschitzWith Kv v := by
    obtain ⟨w₀, hw₀⟩ := hu₀
    exact ⟨_, lipschitzWith_eviFlow_zero hf_prop hf_conv hf_lsc hw₀⟩
  have hLip_vn : ∀ n, ∃ Kn : ℝ≥0, LipschitzWith Kn (v_n n) := fun n ↦ by
    obtain ⟨w₀, hw₀⟩ := hu₀_seq n
    exact ⟨_, lipschitzWith_eviFlow_zero (hF_prop n) (hF_conv n) (hF_lsc n) hw₀⟩
  have heq_u : EqOn u v (Ici 0) := by
    obtain ⟨u_br, K_br, hLip_br, -, hu0_br, hflow_br, -, huniq_br⟩ := hv_ex
    have heq1 := huniq_br u K hLip_u hflow_u hu0
    have hLip_v_on : LipschitzOnWith hLip_v.choose v (Ici 0) := hLip_v.choose_spec.lipschitzOnWith
    have hv_flow := isSubgradientFlow_of_isEVISolution_of_lipschitz hf_prop
      (TauCeti.isEVISolution_eviFlow (mem_eviDomain_zero_of_nonempty hf_prop hf_conv hf_lsc hu₀))
      hLip_v.choose_spec
    have heq2 := huniq_br v _ hLip_v_on hv_flow (by simp [v])
    exact fun t ht ↦ (heq1 ht).trans (heq2 ht).symm
  have heq_vn : ∀ n, EqOn (u_n n) (v_n n) (Ici 0) := fun n ↦ by
    obtain ⟨u_br, K_br, hLip_br, -, hu0_br, hflow_br, -, huniq_br⟩ := hv_ex_n n
    have heq1 := huniq_br (u_n n) (K_n n) (hLip_n n) (hflow_n n) (hu_n0 n)
    have hv_lip := (hLip_vn n).choose_spec
    have hv_flow := isSubgradientFlow_of_isEVISolution_of_lipschitz (hF_prop n)
      (TauCeti.isEVISolution_eviFlow
        (mem_eviDomain_zero_of_nonempty (hF_prop n) (hF_conv n) (hF_lsc n) (hu₀_seq n)))
      hv_lip
    have heq2 := huniq_br (v_n n) _ hv_lip.lipschitzOnWith hv_flow (by simp [v_n])
    exact fun t ht ↦ (heq1 ht).trans (heq2 ht).symm
  have hderiv_u_ae : ∀ᵐ t ∂volume, t ∈ Ioi 0 → deriv u t = deriv v t :=
    Eventually.of_forall fun t ht ↦
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht)
        (heq_u.mono Ioi_subset_Ici_self)).deriv_eq
  have hderiv_vn_ae : ∀ n, ∀ᵐ t ∂volume, t ∈ Ioi 0 → deriv (u_n n) t = deriv (v_n n) t :=
    fun n ↦ Eventually.of_forall fun t ht ↦
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht)
        ((heq_vn n).mono Ioi_subset_Ici_self)).deriv_eq
  have hunif_v := tendstoUniformlyOn_eviFlow_of_tendstoMosco hM hF_prop hf_prop hF_conv hf_conv
    hF_lsc hf_lsc hu₀_seq hu₀ hu₀_lim (T := T)
  have hunif_u : TendstoUniformlyOn u_n u atTop (Icc 0 T) :=
    (hunif_v.congr_right (heq_u.symm.mono Icc_subset_Ici_self)).congr
      (Eventually.of_forall fun n t ht ↦ (heq_vn n (Icc_subset_Ici_self ht)).symm)
  have hint_deriv_v : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, t * ‖deriv (v_n n) t - deriv v t‖ ^ 2)
      atTop (𝓝 0) := by
    rcases hT.eq_or_lt with rfl | hT_pos
    · simp
    obtain ⟨-, -, hdv_int, hid_v⟩ :=
      energy_identity_eviFlow hf_prop hf_conv hf_lsc hu₀ hT_pos.le
    have hE_n : ∀ n, ∫ t in (0 : ℝ)..T, t * ‖deriv (v_n n) t‖ ^ 2 =
        (∫ t in (0 : ℝ)..T, (F n (v_n n t)).toReal) - T * (F n (v_n n T)).toReal := fun n ↦
      (energy_identity_eviFlow (hF_prop n) (hF_conv n) (hF_lsc n) (hu₀_seq n) hT_pos.le).2.2.2
    have hE_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, t * ‖deriv (v_n n) t‖ ^ 2) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, t * ‖deriv v t‖ ^ 2)) := by
      have h_eq : (fun n ↦ ∫ t in (0 : ℝ)..T, t * ‖deriv (v_n n) t‖ ^ 2) =
          fun n ↦ (∫ t in (0 : ℝ)..T, (F n (v_n n t)).toReal) - T * (F n (v_n n T)).toReal :=
        funext hE_n
      rw [h_eq, hid_v]
      exact (tendsto_integral_energy_eviFlow hM hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc
        hu₀_seq hu₀ hu₀_lim hT_pos.le).sub
        (tendsto_const_nhds.mul (tendsto_energy_eviFlow_of_tendstoMosco hM hF_prop hf_prop
          hF_conv hf_conv hF_lsc hf_lsc hu₀_seq hu₀ hu₀_lim hT_pos))
    obtain ⟨M, hM_bdd⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ hE_lim)
    have hM_nn : 0 ≤ M := by
      have h0 : 0 ≤ ∫ t in (0 : ℝ)..T, t * ‖deriv (v_n 0) t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hT_pos.le fun t ht ↦ mul_nonneg ht.1 (sq_nonneg _)
      exact h0.trans ((le_abs_self _).trans (hM_bdd _ (mem_range_self 0)))
    have hM_le : ∀ n, ∫ t in (0 : ℝ)..T, t * ‖deriv (v_n n) t‖ ^ 2 ≤ M := fun n ↦
      (le_abs_self _).trans (hM_bdd _ (mem_range_self n))
    have hin_lim := tendsto_integral_mul_inner_deriv hLip_vn hLip_v.choose_spec hT_pos hunif_v
      ⟨M, hM_nn, hM_le⟩
    have hexpand : ∀ n, ∫ t in (0 : ℝ)..T, t * ‖deriv (v_n n) t - deriv v t‖ ^ 2 =
        (∫ t in (0 : ℝ)..T, t * ‖deriv (v_n n) t‖ ^ 2) -
          2 * (∫ t in (0 : ℝ)..T, t * ⟪deriv (v_n n) t, deriv v t⟫) +
          ∫ t in (0 : ℝ)..T, t * ‖deriv v t‖ ^ 2 := fun n ↦ by
      obtain ⟨Kn, hLip_n'⟩ := hLip_vn n
      set Kv := hLip_v.choose
      have hLip_v' := hLip_v.choose_spec
      have hii1 : IntervalIntegrable (fun t ↦ t * ‖deriv (v_n n) t‖ ^ 2) volume 0 T :=
        (energy_identity_eviFlow (hF_prop n) (hF_conv n) (hF_lsc n) (hu₀_seq n) hT_pos.le).2.2.1
          |> (intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).2
      have hii2 : IntervalIntegrable (fun t ↦ t * ⟪deriv (v_n n) t, deriv v t⟫) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).2 <|
          (MemLp.of_bound (measurable_id.aestronglyMeasurable.mul
            (continuous_inner.comp_aestronglyMeasurable
              ((stronglyMeasurable_deriv (v_n n)).aestronglyMeasurable.prodMk
                (stronglyMeasurable_deriv v).aestronglyMeasurable)))
            (T * ((Kn : ℝ) * (Kv : ℝ)))
            ((ae_restrict_iff' measurableSet_Icc).2 <| Eventually.of_forall fun t ht ↦ by
              change |t * ⟪deriv (v_n n) t, deriv v t⟫| ≤ _
              rw [abs_mul, abs_of_nonneg ht.1]
              exact mul_le_mul ht.2 ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul (norm_deriv_le_of_lipschitz hLip_n')
                  (norm_deriv_le_of_lipschitz hLip_v') (norm_nonneg _) (NNReal.coe_nonneg _)))
                (abs_nonneg _) hT_pos.le)).integrable le_rfl
      have hii3 : IntervalIntegrable (fun t ↦ t * ‖deriv v t‖ ^ 2) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).2 hdv_int
      have heq_f : (fun t ↦ t * ‖deriv (v_n n) t - deriv v t‖ ^ 2) =
          fun t ↦ t * ‖deriv (v_n n) t‖ ^ 2 - 2 * (t * ⟪deriv (v_n n) t, deriv v t⟫) +
            t * ‖deriv v t‖ ^ 2 := by
        ext t; rw [norm_sub_sq_real]; ring
      rw [heq_f, intervalIntegral.integral_add (hii1.sub (hii2.const_mul 2)) hii3,
        intervalIntegral.integral_sub hii1 (hii2.const_mul 2), intervalIntegral.integral_const_mul]
    simp_rw [hexpand]
    have hfin := (hE_lim.sub (hin_lim.const_mul 2)).add
      (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, t * ‖deriv v t‖ ^ 2))
    have hlim_zero : ((∫ t in (0 : ℝ)..T, t * ‖deriv v t‖ ^ 2) -
        2 * ∫ t in (0 : ℝ)..T, t * ‖deriv v t‖ ^ 2) +
        ∫ t in (0 : ℝ)..T, t * ‖deriv v t‖ ^ 2 = 0 := by ring
    rwa [hlim_zero] at hfin
  have hint_deriv_u : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, t * ‖deriv (u_n n) t - deriv u t‖ ^ 2)
      atTop (𝓝 0) := by
    refine hint_deriv_v.congr fun n ↦ intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderiv_u_ae, hderiv_vn_ae n] with t htu htvn ht_mem
    rcases hT.eq_or_lt with rfl | hT_pos
    · simp only [uIoc_of_le le_rfl, mem_Ioc] at ht_mem; linarith [ht_mem.1, ht_mem.2]
    rw [uIoc_of_le hT_pos.le] at ht_mem
    rw [htvn ht_mem.1, htu ht_mem.1]
  have hwd_eq : ∀ n, ∫ t in Icc 0 T, ‖deriv (u_n n) t - deriv u t‖ ^ 2 ∂
      (volume.withDensity fun t ↦ ENNReal.ofReal t) =
      ∫ t in (0 : ℝ)..T, t * ‖deriv (u_n n) t - deriv u t‖ ^ 2 := fun n ↦ by
    have hf_m : Measurable (fun t : ℝ ↦ ENNReal.ofReal t) := ENNReal.measurable_ofReal
    have hf_top : ∀ᵐ t ∂volume.restrict (Icc 0 T), ENNReal.ofReal t < ∞ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hsw := setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
      (s := Icc 0 T) hf_m hf_top (fun t ↦ ‖deriv (u_n n) t - deriv u t‖ ^ 2) measurableSet_Icc
    rw [hsw, intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [ENNReal.toReal_ofReal ht.1.le, smul_eq_mul]
  simp_rw [hwd_eq]
  exact ⟨hunif_u, hint_deriv_u, hint_deriv_u⟩

/-- **Attouch evolutionary convergence of subgradient flows (`ε → 0⁺` filter form).** For a
positive-parameter family `F : ℝ → E → EReal` Mosco-converging to `f` along `𝓝[>] 0`, every
corresponding family of Lipschitz subgradient-flow trajectories `u ε` starting at `u₀_fam ε → u₀`
converges uniformly on `[0, T]` to the subgradient flow `u` of `f` from `u₀`, with `t dt`-weighted
`L²` convergence of derivatives on `[0, T]`. -/
theorem tendstoMoscoNhdsGT_subgradientFlow_convergence
    {F : ℝ → E → EReal} {f : E → EReal} (hM : TendstoMoscoNhdsGT F f)
    (hF_prop : ∀ ⦃ε : ℝ⦄, 0 < ε → TauCeti.IsProper (F ε)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ ⦃ε : ℝ⦄, 0 < ε → Convex ℝ {p : E × ℝ | F ε p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ ⦃ε : ℝ⦄, 0 < ε → LowerSemicontinuous (F ε)) (hf_lsc : LowerSemicontinuous f)
    {u_fam : ℝ → ℝ → E} {u : ℝ → E} {K_fam : ℝ → ℝ≥0} {K : ℝ≥0}
    (hLip_fam : ∀ ⦃ε : ℝ⦄, 0 < ε → LipschitzOnWith (K_fam ε) (u_fam ε) (Ici 0))
    (hLip_u : LipschitzOnWith K u (Ici 0))
    (hflow_fam : ∀ ⦃ε : ℝ⦄, 0 < ε → IsSubgradientFlow (F ε) (u_fam ε))
    (hflow_u : IsSubgradientFlow f u)
    {u₀_fam : ℝ → E} {u₀ : E}
    (hu₀_fam : ∀ ⦃ε : ℝ⦄, 0 < ε → (TauCeti.subdifferential (innerₗ E) (F ε) (u₀_fam ε)).Nonempty)
    (hu₀ : (TauCeti.subdifferential (innerₗ E) f u₀).Nonempty)
    (hu_fam0 : ∀ ⦃ε : ℝ⦄, 0 < ε → u_fam ε 0 = u₀_fam ε) (hu0 : u 0 = u₀)
    (hu₀_lim : Tendsto u₀_fam (𝓝[>] 0) (𝓝 u₀)) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn u_fam u (𝓝[>] 0) (Icc 0 T) ∧
      Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..T, t * ‖deriv (u_fam ε) t - deriv u t‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ‖deriv (u_fam ε) t - deriv u t‖ ^ 2 ∂
        (volume.withDensity fun t ↦ ENNReal.ofReal t)) (𝓝[>] 0) (𝓝 0) := by
  have hseq : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      TendstoUniformlyOn (fun k ↦ u_fam (ε k)) u atTop (Icc 0 T) ∧
      Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, t * ‖deriv (u_fam (ε k)) t - deriv u t‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ t in Icc 0 T, ‖deriv (u_fam (ε k)) t - deriv u t‖ ^ 2 ∂
        (volume.withDensity fun t ↦ ENNReal.ofReal t)) atTop (𝓝 0) := fun ε hpos hlim ↦
    tendstoMosco_subgradientFlow_convergence (tendstoMoscoNhdsGT_iff_seq.1 hM ε hpos hlim)
      (fun k ↦ hF_prop (hpos k)) hf_prop (fun k ↦ hF_conv (hpos k)) hf_conv
      (fun k ↦ hF_lsc (hpos k)) hf_lsc (fun k ↦ hLip_fam (hpos k)) hLip_u
      (fun k ↦ hflow_fam (hpos k)) hflow_u (fun k ↦ hu₀_fam (hpos k)) hu₀
      (fun k ↦ hu_fam0 (hpos k)) hu0
      (hu₀_lim.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hpos⟩)) hT
  have hseq_gt : ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) →
      TendstoUniformlyOn (fun k ↦ u_fam (ε k)) u atTop (Icc 0 T) ∧
      Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, t * ‖deriv (u_fam (ε k)) t - deriv u t‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ t in Icc 0 T, ‖deriv (u_fam (ε k)) t - deriv u t‖ ^ 2 ∂
        (volume.withDensity fun t ↦ ENNReal.ofReal t)) atTop (𝓝 0) := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_nhdsWithin_iff.1 hε).2
    let ε' : ℕ → ℝ := fun k ↦ ε (k + N)
    have hε'_pos : ∀ k, 0 < ε' k := fun k ↦ hN (k + N) (Nat.le_add_left N k)
    have hε'_lim : Tendsto ε' atTop (𝓝 0) :=
      (tendsto_nhdsWithin_iff.1 hε).1.comp (tendsto_add_atTop_nat N)
    obtain ⟨h1, h2, h3⟩ := hseq ε' hε'_pos hε'_lim
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
      intro δ hδ
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (h1 δ hδ)
      refine eventually_atTop.2 ⟨K₀ + N, fun n hn t ht ↦ ?_⟩
      simpa only [ε', Nat.sub_add_cancel (Nat.le_of_add_left_le hn)] using
        hK₀ (n - N) (Nat.le_sub_of_add_le hn) t ht
    · exact (tendsto_add_atTop_iff_nat N).1 h2
    · exact (tendsto_add_atTop_iff_nat N).1 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    by_contra hnot
    have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ¬ ∀ t ∈ Icc 0 T, dist (u t) (u_fam ε t) < δ :=
      fun hev ↦ hnot (hev.mono fun _ h ↦ not_not.1 h)
    choose ε hε_mem hε_bad using fun k : ℕ ↦
      (hfreq.and_eventually (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))).exists
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ (hε_bad k).1
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hε_bad k).1.le) (fun k ↦ (hε_bad k).2.le)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨K₀, hK₀⟩ :=
      eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hseq ε hε_pos hε_lim).1 δ hδ)
    exact hε_mem K₀ (hK₀ K₀ le_rfl)
  · exact tendsto_of_seq_tendsto fun ε hε ↦ (hseq_gt ε hε).2.1
  · exact tendsto_of_seq_tendsto fun ε hε ↦ (hseq_gt ε hε).2.2

/-- Euclidean-space specialization (`ℝ^d = EuclideanSpace ℝ (Fin d)`) of
`tendstoMoscoNhdsGT_subgradientFlow_convergence`. -/
theorem tendstoMoscoNhdsGT_subgradientFlow_convergence_euclidean {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EReal} {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hM : TendstoMoscoNhdsGT F f)
    (hF_prop : ∀ ⦃ε : ℝ⦄, 0 < ε → TauCeti.IsProper (F ε)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ ⦃ε : ℝ⦄, 0 < ε →
      Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | F ε p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ ⦃ε : ℝ⦄, 0 < ε → LowerSemicontinuous (F ε)) (hf_lsc : LowerSemicontinuous f)
    {u_fam : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    {K_fam : ℝ → ℝ≥0} {K : ℝ≥0}
    (hLip_fam : ∀ ⦃ε : ℝ⦄, 0 < ε → LipschitzOnWith (K_fam ε) (u_fam ε) (Ici 0))
    (hLip_u : LipschitzOnWith K u (Ici 0))
    (hflow_fam : ∀ ⦃ε : ℝ⦄, 0 < ε → IsSubgradientFlow (F ε) (u_fam ε))
    (hflow_u : IsSubgradientFlow f u)
    {u₀_fam : ℝ → EuclideanSpace ℝ (Fin d)} {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀_fam : ∀ ⦃ε : ℝ⦄, 0 < ε →
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (F ε) (u₀_fam ε)).Nonempty)
    (hu₀ : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f u₀).Nonempty)
    (hu_fam0 : ∀ ⦃ε : ℝ⦄, 0 < ε → u_fam ε 0 = u₀_fam ε) (hu0 : u 0 = u₀)
    (hu₀_lim : Tendsto u₀_fam (𝓝[>] 0) (𝓝 u₀)) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn u_fam u (𝓝[>] 0) (Icc 0 T) ∧
      Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..T, t * ‖deriv (u_fam ε) t - deriv u t‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ‖deriv (u_fam ε) t - deriv u t‖ ^ 2 ∂
        (volume.withDensity fun t ↦ ENNReal.ofReal t)) (𝓝[>] 0) (𝓝 0) :=
  tendstoMoscoNhdsGT_subgradientFlow_convergence hM hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc
    hLip_fam hLip_u hflow_fam hflow_u hu₀_fam hu₀ hu_fam0 hu0 hu₀_lim hT

end EvolutionaryConvergence

end Papers.arxiv_2606_23198
