module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30648.Environment

import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Cutset Weight Replicas and Sub-Gaussian Cutset Concentration

This module formalizes cutset weight replica environments and uniform sub-Gaussian concentration
across expanding tree cutsets from Section 3 of Oraby and Telcs (`arXiv:2609.30648v1`), including
both parts of `\label{leveluniform}`, the polynomial cutset weight envelope `\label{eq1n0}`, and
super-polynomial and expectation-based companions covering $\gamma = +\infty$, $\gamma_v = +\infty$,
and $\alpha = \pm\infty$, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.30648».IsCutsetReplicaEnv`, `Papers.«arxiv-2609.30648».maxCutsetLogDev`:
  cutset replica environment predicate, product-space constructors, and maximum absolute
  log-deviation across level cutsets.
* `Papers.«arxiv-2609.30648».ae_tendsto_maxCutsetLogDev_div_log_zero`,
  `Papers.«arxiv-2609.30648».ae_tendsto_log_sum_cutset_div_log`: uniform cutset log-deviation
  vanishing and total cutset conductance exponent $g + \alpha$ (`\label{leveluniform}`).
* `Papers.«arxiv-2609.30648».ae_eventually_forall_cutset_rpow_bounds`: uniform polynomial weight
  envelope $k^{a - \varepsilon} \le w_{k,\ell} \le k^{a + \varepsilon}$ (`\label{eq1n0}`).
* `Papers.«arxiv-2609.30648».ae_eventually_forall_cutset_sq_le_mul`,
  `Papers.«arxiv-2609.30648».exists_summable_inv_mul_and_ae_eventually_cutset_ge`:
  super-polynomial and expectation-based cutset lower bounds for `RSSTw` and `BPVETw` transience.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2609.30648v1`):
* Section 3 (`\label{leveluniform}`, lines 253–267; `\label{eq1n0}`, lines 293–298).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

section CutsetConcentration

variable {Ω_d Ω_w : Type*} [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]

private lemma tendsto_ereal_of_tendsto_add_cutset {u w : ℕ → ℝ} {g : ℝ} {α : EReal}
    (hu : Tendsto u atTop (𝓝 g))
    (hw : Tendsto (fun n : ℕ ↦ (w n : EReal)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ ((u n + w n : ℝ) : EReal)) atTop (𝓝 ((g : EReal) + α)) := by
  induction α using EReal.rec with
  | bot =>
    rw [EReal.add_bot, EReal.tendsto_coe_nhds_bot_iff]
    exact hu.add_atBot (EReal.tendsto_coe_nhds_bot_iff.mp hw)
  | coe a =>
    rw [← EReal.coe_add]
    exact EReal.tendsto_coe.mpr (hu.add (EReal.tendsto_coe.mp hw))
  | top =>
    rw [EReal.coe_add_top, EReal.tendsto_coe_nhds_top_iff]
    exact hu.add_atTop (EReal.tendsto_coe_nhds_top_iff.mp hw)

/-- Cutset weight replica environment `(Q, r, wRep)`: `(Q, r)` is a random weight environment,
each replica weight `wRep k ℓ` (`k ≥ 1, ℓ : ℕ`) is measurable, and `wRep k ℓ` equals `Q`-almost
surely the cumulative product `∏_{i=1}^k r_{i,k,ℓ}` of mutually independent positive ratios
identically distributed with `r_1, …, r_k`. -/
def IsCutsetReplicaEnv (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (wRep : ℕ → ℕ → Ω_w → ℝ) : Prop :=
  IsRandomWeightEnv Q r ∧
    (∀ k ≥ 1, ∀ ℓ, Measurable (wRep k ℓ)) ∧
    ∀ k ≥ 1, ∀ ℓ : ℕ, ∃ rRep : ℕ → Ω_w → ℝ,
      (∀ i ∈ Finset.Icc 1 k, Measurable (rRep i)) ∧
      (∀ i ∈ Finset.Icc 1 k, ∀ᵐ ω ∂Q, 0 < rRep i ω) ∧
      iIndepFun (fun i : Finset.Icc 1 k ↦ rRep i.1) Q ∧
      (∀ i ∈ Finset.Icc 1 k, IdentDistrib (rRep i) (r i) Q Q) ∧
      wRep k ℓ =ᵐ[Q] envWeight rRep k

/-- Definitional unfolding of `IsCutsetReplicaEnv`. -/
theorem isCutsetReplicaEnv_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (wRep : ℕ → ℕ → Ω_w → ℝ) :
    IsCutsetReplicaEnv Q r wRep =
      (IsRandomWeightEnv Q r ∧ (∀ k ≥ 1, ∀ ℓ, Measurable (wRep k ℓ)) ∧
        ∀ k ≥ 1, ∀ ℓ : ℕ, ∃ rRep : ℕ → Ω_w → ℝ,
          (∀ i ∈ Finset.Icc 1 k, Measurable (rRep i)) ∧
          (∀ i ∈ Finset.Icc 1 k, ∀ᵐ ω ∂Q, 0 < rRep i ω) ∧
          iIndepFun (fun i : Finset.Icc 1 k ↦ rRep i.1) Q ∧
          (∀ i ∈ Finset.Icc 1 k, IdentDistrib (rRep i) (r i) Q Q) ∧
          wRep k ℓ =ᵐ[Q] envWeight rRep k) := by rfl

/-- Characterization of `IsCutsetReplicaEnv`. -/
@[simp, grind =]
theorem isCutsetReplicaEnv_iff {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ} :
    IsCutsetReplicaEnv Q r wRep ↔
      IsRandomWeightEnv Q r ∧ (∀ k ≥ 1, ∀ ℓ, Measurable (wRep k ℓ)) ∧
        ∀ k ≥ 1, ∀ ℓ : ℕ, ∃ rRep : ℕ → Ω_w → ℝ,
          (∀ i ∈ Finset.Icc 1 k, Measurable (rRep i)) ∧
          (∀ i ∈ Finset.Icc 1 k, ∀ᵐ ω ∂Q, 0 < rRep i ω) ∧
          iIndepFun (fun i : Finset.Icc 1 k ↦ rRep i.1) Q ∧
          (∀ i ∈ Finset.Icc 1 k, IdentDistrib (rRep i) (r i) Q Q) ∧
          wRep k ℓ =ᵐ[Q] envWeight rRep k := Iff.rfl

/-- Level-uniform single-ray constructor `wRep k _ = envWeight r k`. -/
theorem isCutsetReplicaEnv_const {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ}
    (henv : IsRandomWeightEnv Q r) : IsCutsetReplicaEnv Q r (fun k _ ↦ envWeight r k) := by
  refine ⟨henv, fun k _ _ ↦ henv.measurable_envWeight k, fun k _ _ ↦ ⟨r,
    fun i hi ↦ henv.measurable (Finset.mem_Icc.mp hi).1,
    fun i hi ↦ henv.ae_pos (Finset.mem_Icc.mp hi).1, ?_,
    fun i hi ↦ IdentDistrib.refl (henv.measurable (Finset.mem_Icc.mp hi).1).aemeasurable,
    Filter.EventuallyEq.rfl⟩⟩
  let g : Finset.Icc 1 k → {j : ℕ // 1 ≤ j} := fun i ↦ ⟨i.1, (Finset.mem_Icc.mp i.2).1⟩
  have hg : Function.Injective g := fun _ _ h ↦
    Subtype.ext (by simpa [g] using congrArg Subtype.val h)
  exact henv.iIndepFun.precomp hg

/-- Canonical independent-cutset-copy product-space constructor on `(ℕ × ℕ) → (ℕ → ℝ)`:
all cutset replicas `{w_{k,ℓ}}_{ℓ ∈ ℕ}` are mutually independent across `ℓ` within each level `k`
and satisfy `IsCutsetReplicaEnv`. -/
theorem isCutsetReplicaEnv_infinitePi (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (hpos : ∀ n ≥ 1, ∀ᵐ x ∂(μ n), 0 < x) :
    let Q := Measure.infinitePi (fun _ : ℕ × ℕ ↦ Measure.infinitePi μ)
    let r : ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ := fun n ω ↦ ω (0, 0) n
    let wRep : ℕ → ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ :=
      fun k ℓ ω ↦ envWeight (fun i ω' ↦ ω' (k, ℓ) i) k ω
    IsCutsetReplicaEnv Q r wRep ∧ ∀ k : ℕ, iIndepFun (fun ℓ : ℕ ↦ wRep k ℓ) Q := by
  intro Q r wRep
  have hbase := isRandomWeightEnv_infinitePi μ hpos
  have hmp : ∀ p : ℕ × ℕ, MeasurePreserving (Function.eval p) Q (Measure.infinitePi μ) :=
    fun p ↦ measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ Measure.infinitePi μ) p
  have hcoord_meas : ∀ p i, Measurable (fun ω : (ℕ × ℕ) → (ℕ → ℝ) ↦ ω p i) :=
    fun p i ↦ (measurable_pi_apply i).comp (measurable_pi_apply p)
  have hray_env : ∀ p : ℕ × ℕ, IsRandomWeightEnv Q (fun i ω ↦ ω p i) := fun p ↦ by
    rw [isRandomWeightEnv_iff]
    refine ⟨fun n _ ↦ hcoord_meas p n, ?_, fun n hn ↦ ?_⟩
    · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      have hind_base := ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        hbase.iIndepFun S hsets
      have hpre_i : ∀ i ∈ S, Q ((fun ω ↦ ω p i.1) ⁻¹' sets i) =
          (Measure.infinitePi μ) ((fun x : ℕ → ℝ ↦ x i.1) ⁻¹' sets i) := fun i hi ↦ by
        have hm : MeasurableSet ((fun x : ℕ → ℝ ↦ x i.1) ⁻¹' sets i) :=
          (measurable_pi_apply i.1) (hsets i hi)
        exact (hmp p).measure_preimage hm.nullMeasurableSet
      have hpre_inter : (⋂ i ∈ S, (fun ω : (ℕ × ℕ) → (ℕ → ℝ) ↦ ω p i.1) ⁻¹' sets i) =
          (Function.eval p) ⁻¹' (⋂ i ∈ S, (fun x : ℕ → ℝ ↦ x i.1) ⁻¹' sets i) := by
        ext ω; simp
      have hm_inter : MeasurableSet (⋂ i ∈ S, (fun x : ℕ → ℝ ↦ x i.1) ⁻¹' sets i) :=
        Finset.measurableSet_biInter S fun i hi ↦ (measurable_pi_apply i.1) (hsets i hi)
      rw [hpre_inter, (hmp p).measure_preimage hm_inter.nullMeasurableSet, hind_base]
      exact Finset.prod_congr rfl fun i hi ↦ (hpre_i i hi).symm
    · exact (hmp p).quasiMeasurePreserving.ae (hbase.ae_pos hn)
  refine ⟨⟨hray_env (0, 0), fun k _ ℓ ↦ (hray_env (k, ℓ)).measurable_envWeight k,
    fun k _ ℓ ↦ ⟨fun i ω ↦ ω (k, ℓ) i,
      fun i _ ↦ hcoord_meas (k, ℓ) i,
      fun i hi ↦ (hray_env (k, ℓ)).ae_pos (Finset.mem_Icc.mp hi).1, ?_,
      fun i _ ↦ ⟨(hcoord_meas (k, ℓ) i).aemeasurable, (hcoord_meas (0, 0) i).aemeasurable, ?_⟩,
      Filter.EventuallyEq.rfl⟩⟩, fun k ↦ ?_⟩
  · let g : Finset.Icc 1 k → {j : ℕ // 1 ≤ j} := fun i ↦ ⟨i.1, (Finset.mem_Icc.mp i.2).1⟩
    have hg : Function.Injective g := fun _ _ h ↦
      Subtype.ext (by simpa [g] using congrArg Subtype.val h)
    exact (hray_env (k, ℓ)).iIndepFun.precomp hg
  · calc Q.map (fun ω ↦ ω (k, ℓ) i)
        = (Q.map (Function.eval (k, ℓ))).map (Function.eval i) :=
          (Measure.map_map (measurable_pi_apply i) (measurable_pi_apply (k, ℓ))).symm
      _ = (Q.map (Function.eval (0, 0))).map (Function.eval i) := by
          rw [(hmp (k, ℓ)).map_eq, (hmp (0, 0)).map_eq]
      _ = Q.map (fun ω ↦ ω (0, 0) i) :=
          Measure.map_map (measurable_pi_apply i) (measurable_pi_apply (0, 0))
  · have hind_all := iIndepFun_infinitePi
      (P := fun _ : ℕ × ℕ ↦ Measure.infinitePi μ)
      (X := fun _ (x : ℕ → ℝ) ↦ ∏ i ∈ Finset.Icc 1 k, x i)
      (fun _ ↦ Finset.measurable_prod (Finset.Icc 1 k) fun i _ ↦ measurable_pi_apply i)
    have hinj : Function.Injective (fun ℓ : ℕ ↦ (k, ℓ)) := fun _ _ h ↦ (Prod.mk.inj h).2
    simpa only [wRep, envWeight_def] using hind_all.precomp hinj

namespace IsCutsetReplicaEnv

variable {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}

/-- Underlying single-ray environment. -/
theorem isRandomWeightEnv (h : IsCutsetReplicaEnv Q r wRep) : IsRandomWeightEnv Q r := h.1

/-- Measurability of `wRep k ℓ` for `k ≥ 1`. -/
theorem measurable_wRep (h : IsCutsetReplicaEnv Q r wRep) {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    Measurable (wRep k ℓ) := h.2.1 k hk ℓ

/-- Almost-sure positivity of `wRep k ℓ` for `k ≥ 1`. -/
theorem ae_wRep_pos (h : IsCutsetReplicaEnv Q r wRep) {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    ∀ᵐ ω ∂Q, 0 < wRep k ℓ ω := by
  obtain ⟨rRep, _, hpos, _, _, heq⟩ := h.2.2 k hk ℓ
  have hall : ∀ᵐ ω ∂Q, ∀ i ∈ Finset.Icc 1 k, 0 < rRep i ω :=
    (ae_ball_iff (Finset.Icc 1 k).countable_toSet).mpr hpos
  filter_upwards [heq, hall] with ω hω hall_ω
  rw [hω]; exact envWeight_pos hall_ω

/-- Simultaneous almost-sure positivity of `wRep k ℓ ω` across all `k ≥ 1` and `ℓ : ℕ`. -/
theorem ae_forall_wRep_pos (h : IsCutsetReplicaEnv Q r wRep) :
    ∀ᵐ ω ∂Q, ∀ k ≥ 1, ∀ ℓ, 0 < wRep k ℓ ω := by
  rw [ae_all_iff]; intro k
  by_cases hk : 1 ≤ k
  · exact (ae_all_iff.mpr fun ℓ ↦ h.ae_wRep_pos hk ℓ).mono fun _ hω _ ↦ hω
  · exact Filter.Eventually.of_forall fun _ hge ↦ absurd hge hk

/-- Each centered cutset log-weight `log(wRep k ℓ) - m_k` is sub-Gaussian with cumulative variance
proxy `V_k = ∑_{i=1}^k c_i`. -/
theorem hasSubgaussianMGF_log_sub_meanLogWeight
    (h : IsCutsetReplicaEnv Q r wRep)
    {c : ℕ → ℝ≥0} (hc : ∀ n ≥ 1, HasSubgaussianMGF (logIncrement Q r n) (c n) Q)
    {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    HasSubgaussianMGF (fun ω ↦ Real.log (wRep k ℓ ω) - meanLogWeight Q r k)
      (∑ i ∈ Finset.Icc 1 k, c i) Q := by
  obtain ⟨rRep, _, hpos, hind, hident, heq⟩ := h.2.2 k hk ℓ
  let ξRep : Finset.Icc 1 k → Ω_w → ℝ :=
    fun i ω ↦ Real.log (rRep i.1 ω) - ∫ ω', Real.log (r i.1 ω') ∂Q
  have hind_ξ : iIndepFun ξRep Q :=
    hind.comp (fun i x ↦ Real.log x - ∫ ω', Real.log (r i.1 ω') ∂Q)
      fun _ ↦ Real.measurable_log.sub_const _
  have hsub_i : ∀ i ∈ (Finset.univ : Finset (Finset.Icc 1 k)),
      HasSubgaussianMGF (ξRep i) (c i.1) Q := fun i _ ↦ by
    have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
    have hid_i : IdentDistrib (logIncrement Q r i.1) (ξRep i) Q Q := by
      rw [logIncrement_def]
      exact (hident i.1 i.2).symm.comp (Real.measurable_log.sub_const _)
    exact (hc i.1 hi1).congr_identDistrib hid_i
  have hsum_sub := HasSubgaussianMGF.sum_of_iIndepFun hind_ξ hsub_i
  have hpar : (∑ i ∈ (Finset.univ : Finset (Finset.Icc 1 k)), c i.1) =
      ∑ i ∈ Finset.Icc 1 k, c i := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Icc 1 k) c]
  rw [hpar] at hsum_sub
  refine hsum_sub.congr ?_
  have hall : ∀ᵐ ω ∂Q, ∀ i ∈ Finset.Icc 1 k, 0 < rRep i ω :=
    (ae_ball_iff (Finset.Icc 1 k).countable_toSet).mpr hpos
  filter_upwards [heq, hall] with ω hω hall_ω
  have hsum_eq : (∑ i ∈ (Finset.univ : Finset (Finset.Icc 1 k)), ξRep i ω) =
      ∑ i ∈ Finset.Icc 1 k, (Real.log (rRep i ω) - ∫ ω', Real.log (r i ω') ∂Q) := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.Icc 1 k)
      (fun i ↦ Real.log (rRep i ω) - ∫ ω', Real.log (r i ω') ∂Q)
  rw [hsum_eq, Finset.sum_sub_distrib, ← log_envWeight hall_ω, ← hω, meanLogWeight_def]

end IsCutsetReplicaEnv

private lemma exists_pos_hasSubgaussianMGF {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ}
    (hA' : HasCondAPrime Q r) :
    ∃ c : ℕ → ℝ≥0, (∀ n ≥ 1, 0 < c n) ∧
      Summable (fun k : ℕ ↦ (c (k + 2) : ℝ) / Real.log ((k + 2 : ℕ) : ℝ)) ∧
      ∀ n ≥ 1, HasSubgaussianMGF (logIncrement Q r n) (c n) Q := by
  obtain ⟨_, c₀, hsum₀, hc₀⟩ := hasCondAPrime_iff_hasSubgaussianMGF.mp hA'
  let δ : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (1 / ((n : ℝ) ^ 2))
  refine ⟨fun n ↦ c₀ n + δ n, fun n hn ↦ ?_, ?_, fun n hn ↦ ?_⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) ^ 2) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    exact add_pos_of_nonneg_of_pos (c₀ n).coe_nonneg (Real.toNNReal_pos.mpr hpos)
  · have hδ_sum : Summable (fun k : ℕ ↦ (δ (k + 2) : ℝ) / Real.log ((k + 2 : ℕ) : ℝ)) := by
      have hsq : Summable (fun k : ℕ ↦ (Real.log 2)⁻¹ * (1 / (((k + 2 : ℕ) : ℝ) ^ 2))) :=
        ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsq
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog_ge : Real.log 2 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast (show 2 ≤ k + 2 by omega))
      dsimp only [δ]
      rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, div_div, div_div]
      gcongr
    exact (hsum₀.add hδ_sum).congr fun _ ↦ by push_cast; ring
  · refine ⟨(hc₀ n hn).integrable_exp_mul, fun t ↦ ((hc₀ n hn).mgf_le t).trans ?_⟩
    refine Real.exp_le_exp.mpr ?_
    have hle : (c₀ n : ℝ) ≤ ((c₀ n + δ n : ℝ≥0) : ℝ) := by exact_mod_cast le_self_add
    gcongr

private lemma ennreal_tsum_ne_top_of_eventually_le {f : ℕ → ENNReal} {g : ℕ → ℝ}
    (hf : ∀ n, f n ≠ ⊤) (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g)
    (hle : ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal (g n)) : (∑' n : ℕ, f n) ≠ ⊤ := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hle
  let h : ℕ → ENNReal := fun n ↦ if n < K then f n else ENNReal.ofReal (g n)
  have hle_h : f ≤ h := fun n ↦ by
    dsimp only [h]
    split_ifs with hn
    · exact le_rfl
    · exact hK n (Nat.le_of_not_lt hn)
  refine ne_of_lt ((tsum_le_tsum hle_h).trans_lt ?_)
  have hsplit : ∑' n : ℕ, h n ≤ (∑ n ∈ Finset.range K, f n) + ∑' n : ℕ, ENNReal.ofReal (g n) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    have hpt : ∀ n ∈ Finset.range N, h n ≤
        (if n < K then f n else 0) + ENNReal.ofReal (g n) := fun n _ ↦ by
      dsimp only [h]; split_ifs <;> simp
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ (sum_le_tsum (Finset.range N))
    have hsub : (∑ n ∈ Finset.range N, if n < K then f n else 0) ≤ ∑ n ∈ Finset.range K, f n := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset fun n hn ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    exact hsub
  refine hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.sum_lt_top.mpr fun n _ ↦ (hf n).lt_top
  · rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg]; exact ENNReal.ofReal_lt_top

/-- Maximum absolute log-deviation `max_{1 ≤ ℓ ≤ m} |log w_{k,ℓ}(ω₂) - m_k|` across the first `m`
cutset replicas at level `k` (`0` when `m = 0`). -/
noncomputable def maxCutsetLogDev (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ)
    (wRep : ℕ → ℕ → Ω_w → ℝ) (k m : ℕ) (ω₂ : Ω_w) : ℝ :=
  (((Finset.range m).sup
    (fun j ↦ Real.toNNReal |Real.log (wRep k (j + 1) ω₂) - meanLogWeight Q r k|) : ℝ≥0) : ℝ)

/-- Definitional formula for `maxCutsetLogDev`. -/
theorem maxCutsetLogDev_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ)
    (wRep : ℕ → ℕ → Ω_w → ℝ) (k m : ℕ) (ω₂ : Ω_w) :
    maxCutsetLogDev Q r wRep k m ω₂ = (((Finset.range m).sup
      (fun j ↦ Real.toNNReal |Real.log (wRep k (j + 1) ω₂) - meanLogWeight Q r k|) : ℝ≥0) : ℝ) :=
  by rfl

/-- Pointwise evaluation of `maxCutsetLogDev`. -/
theorem maxCutsetLogDev_apply (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ)
    (wRep : ℕ → ℕ → Ω_w → ℝ) (k m : ℕ) (ω₂ : Ω_w) :
    maxCutsetLogDev Q r wRep k m ω₂ = (((Finset.range m).sup
      (fun j ↦ Real.toNNReal |Real.log (wRep k (j + 1) ω₂) - meanLogWeight Q r k|) : ℝ≥0) : ℝ) :=
  by rfl

/-- At `m = 0`, `maxCutsetLogDev` is `0`. -/
@[simp, grind =]
theorem maxCutsetLogDev_zero (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ)
    (wRep : ℕ → ℕ → Ω_w → ℝ) (k : ℕ) (ω₂ : Ω_w) :
    maxCutsetLogDev Q r wRep k 0 ω₂ = 0 := by simp [maxCutsetLogDev]

/-- `maxCutsetLogDev` is everywhere nonnegative. -/
theorem maxCutsetLogDev_nonneg (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ)
    (wRep : ℕ → ℕ → Ω_w → ℝ) (k m : ℕ) (ω₂ : Ω_w) :
    0 ≤ maxCutsetLogDev Q r wRep k m ω₂ := by rw [maxCutsetLogDev_def]; exact NNReal.coe_nonneg _

/-- Monotonicity of `maxCutsetLogDev` in the cutset size `m`. -/
theorem maxCutsetLogDev_mono {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ}
    {wRep : ℕ → ℕ → Ω_w → ℝ} {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ω₂ : Ω_w) :
    maxCutsetLogDev Q r wRep k m₁ ω₂ ≤ maxCutsetLogDev Q r wRep k m₂ ω₂ := by
  rw [maxCutsetLogDev_def, maxCutsetLogDev_def]
  exact_mod_cast Finset.sup_mono (Finset.range_mono hm)

/-- Characterization `maxCutsetLogDev Q r wRep k m ω₂ ≤ B ↔ ∀ ℓ ∈ Icc 1 m, |log w_{k,ℓ} - m_k| ≤ B`
for `B ≥ 0`. -/
theorem maxCutsetLogDev_le_iff {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ}
    {wRep : ℕ → ℕ → Ω_w → ℝ} {k m : ℕ} {ω₂ : Ω_w} {B : ℝ} (hB : 0 ≤ B) :
    maxCutsetLogDev Q r wRep k m ω₂ ≤ B ↔
      ∀ ℓ ∈ Finset.Icc 1 m, |Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k| ≤ B := by
  rw [maxCutsetLogDev_def, ← Real.le_toNNReal_iff_coe_le hB, Finset.sup_le_iff]
  constructor
  · intro h ℓ hℓ
    have hmem : ℓ - 1 ∈ Finset.range m := by
      simp only [Finset.mem_Icc, Finset.mem_range] at hℓ ⊢; omega
    have hsub : ℓ - 1 + 1 = ℓ := by simp only [Finset.mem_Icc] at hℓ; omega
    have hle := h (ℓ - 1) hmem
    rwa [hsub, Real.toNNReal_le_toNNReal_iff hB] at hle
  · intro h j hj
    have hmem : j + 1 ∈ Finset.Icc 1 m := by
      simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    exact Real.toNNReal_le_toNNReal (h (j + 1) hmem)

/-- Pointwise bound `|log w_{k,ℓ} - m_k| ≤ maxCutsetLogDev Q r wRep k m ω₂` for `1 ≤ ℓ ≤ m`. -/
theorem abs_log_sub_le_maxCutsetLogDev {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ}
    {wRep : ℕ → ℕ → Ω_w → ℝ} {k m ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 m) (ω₂ : Ω_w) :
    |Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k| ≤ maxCutsetLogDev Q r wRep k m ω₂ :=
  (maxCutsetLogDev_le_iff (maxCutsetLogDev_nonneg Q r wRep k m ω₂)).mp le_rfl ℓ hℓ

private lemma measure_maxCutsetLogDev_gt_le {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    (hrep : IsCutsetReplicaEnv Q r wRep) {c : ℕ → ℝ≥0}
    (hc : ∀ n ≥ 1, HasSubgaussianMGF (logIncrement Q r n) (c n) Q)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Q {ω₂ | t < maxCutsetLogDev Q r wRep k m ω₂} ≤
      ENNReal.ofReal
        ((m : ℝ) * (2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 k, (c i : ℝ))))) := by
  have hsub : {ω₂ | t < maxCutsetLogDev Q r wRep k m ω₂} ⊆
      ⋃ ℓ ∈ Finset.Icc 1 m, {ω₂ | t ≤ |Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k|} := by
    intro ω₂ hω₂
    change t < maxCutsetLogDev Q r wRep k m ω₂ at hω₂
    have hnot : ¬ ∀ ℓ ∈ Finset.Icc 1 m, |Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k| ≤ t :=
      fun hall ↦ (not_le.mpr hω₂) ((maxCutsetLogDev_le_iff ht).mpr hall)
    push Not at hnot
    obtain ⟨ℓ, hℓ, hlt⟩ := hnot
    exact Set.mem_biUnion hℓ hlt.le
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ ℓ ∈ Finset.Icc 1 m,
      Q {ω₂ | t ≤ |Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 k, (c i : ℝ)))) := by
    intro ℓ _
    have hsg := hrep.hasSubgaussianMGF_log_sub_meanLogWeight hc hk ℓ
    have hreal : Q.real {ω₂ | t ≤ |Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k|} ≤
        2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 k, (c i : ℝ))) := by
      have hsplit := TauCeti.measureReal_le_abs_le_add
        (μ := Q) (f := fun ω₂ ↦ Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k) (ε := t)
      have hpos := hsg.measure_ge_le ht
      have hneg := hsg.neg.measure_ge_le ht
      dsimp only [Pi.neg_apply] at hneg
      push_cast at hpos hneg
      linarith
    rw [← MeasureTheory.ofReal_measureReal (measure_ne_top Q _)]
    exact ENNReal.ofReal_le_ofReal hreal
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

private lemma measure_exists_cutset_lt_le {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    (hrep : IsCutsetReplicaEnv Q r wRep) {c : ℕ → ℝ≥0}
    (hc : ∀ n ≥ 1, HasSubgaussianMGF (logIncrement Q r n) (c n) Q)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Q {ω₂ | ∃ ℓ ∈ Finset.Icc 1 m, Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k < -t} ≤
      ENNReal.ofReal ((m : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 k, (c i : ℝ)))) := by
  have hsub : {ω₂ | ∃ ℓ ∈ Finset.Icc 1 m, Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k < -t} ⊆
      ⋃ ℓ ∈ Finset.Icc 1 m, {ω₂ | t ≤ -(Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k)} := by
    intro ω₂ ⟨ℓ, hℓ, hlt⟩
    refine Set.mem_biUnion hℓ ?_
    change t ≤ -(Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k)
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ ℓ ∈ Finset.Icc 1 m,
      Q {ω₂ | t ≤ -(Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k)} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 k, (c i : ℝ)))) := by
    intro ℓ _
    have hneg := (hrep.hasSubgaussianMGF_log_sub_meanLogWeight hc hk ℓ).neg.measure_ge_le ht
    dsimp only [Pi.neg_apply] at hneg
    push_cast at hneg
    rw [← MeasureTheory.ofReal_measureReal (measure_ne_top Q _)]
    exact ENNReal.ofReal_le_ofReal hneg
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

/-- **Uniform cutset log-deviation vanishing (`\label{leveluniform}`, Part 1)**: if
`log Z_k / log k → g` (`g : ℝ`) `P`-almost surely, then under `IsCutsetReplicaEnv Q r wRep` and
`HasCondAPrime Q r`, `max_{1 ≤ ℓ ≤ Z_k} |log w_{k,ℓ} - m_k| / log k → 0` `(P.prod Q)`-a.s. -/
theorem ae_tendsto_maxCutsetLogDev_div_log_zero
    {P : Measure Ω_d} {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {Z : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ} {g : ℝ}
    (hZ : ∀ᵐ ω₁ ∂P, Tendsto (fun k : ℕ ↦ Real.log (Z k ω₁) / Real.log k) atTop (𝓝 g))
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) :
    ∀ᵐ ω ∂(P.prod Q),
      Tendsto (fun k : ℕ ↦ maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2 / Real.log k) atTop (𝓝 0) := by
  let N : ℕ → ℕ := fun k ↦ Nat.floor ((k : ℝ) ^ (|g| + 1))
  obtain ⟨c, hc_pos, hsum_c, hc_subG⟩ := exists_pos_hasSubgaussianMGF hA'
  let V : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.Icc 1 k, (c i : ℝ)
  have hV_zero : Tendsto (fun k : ℕ ↦ V k / Real.log k) atTop (𝓝 0) :=
    tendsto_sum_div_log_zero_of_summable_div_log hsum_c
  have hQ_det : ∀ m : ℕ, ∀ᵐ ω₂ ∂Q, ∀ᶠ k : ℕ in atTop,
      maxCutsetLogDev Q r wRep k (N k) ω₂ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * Real.log k := by
    intro m
    set ε : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by positivity
    let bad : ℕ → Set Ω_w := fun k ↦ {ω₂ | ε * Real.log k < maxCutsetLogDev Q r wRep k (N k) ω₂}
    suffices hbc : (∑' k : ℕ, Q (bad k)) ≠ ⊤ by
      filter_upwards [ae_eventually_notMem hbc] with ω₂ hω₂
      exact hω₂.mono fun k hk ↦ not_lt.mp hk
    have hη : 0 < ε ^ 2 / (2 * (|g| + 3)) := by positivity
    refine ennreal_tsum_ne_top_of_eventually_le (fun k ↦ measure_ne_top Q _)
      (fun k ↦ by positivity) ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2) ?_
    filter_upwards [eventually_ge_atTop 2, hV_zero.eventually (gt_mem_nhds hη)] with k hk hVk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    have hVk_pos : 0 < V k := Finset.sum_pos (fun i hi ↦ hc_pos i (Finset.mem_Icc.mp hi).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have htail := measure_maxCutsetLogDev_gt_le hrep hc_subG (by omega : 1 ≤ k) (N k)
      (mul_nonneg hε.le hlog_pos.le)
    refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
    have hNk : (N k : ℝ) ≤ (k : ℝ) ^ (|g| + 1) := Nat.floor_le (by positivity)
    have hexp_le : -((ε * Real.log k) ^ 2) / (2 * V k) ≤ -((|g| + 3) * Real.log k) := by
      have hdiv : V k < ε ^ 2 / (2 * (|g| + 3)) * Real.log k := (div_lt_iff₀ hlog_pos).mp hVk
      have hmul : 2 * (|g| + 3) * V k < ε ^ 2 * Real.log k := by
        have hpos2 : (0 : ℝ) < 2 * (|g| + 3) := by positivity
        have := mul_lt_mul_of_pos_left hdiv hpos2
        field_simp [hpos2.ne'] at this
        linarith
      rw [div_le_iff₀ (by positivity : 0 < 2 * V k)]
      nlinarith
    have hprod_le : (N k : ℝ) * (2 * Real.exp (-((ε * Real.log k) ^ 2) / (2 * V k))) ≤
        2 * (1 / (k : ℝ) ^ 2) := by
      calc (N k : ℝ) * (2 * Real.exp (-((ε * Real.log k) ^ 2) / (2 * V k)))
          ≤ (k : ℝ) ^ (|g| + 1) * (2 * Real.exp (-((|g| + 3) * Real.log k))) := by gcongr
        _ = 2 * ((k : ℝ) ^ (|g| + 1) * (k : ℝ) ^ (-(|g| + 3))) := by
            rw [Real.rpow_def_of_pos hk_pos (-(|g| + 3))]; ring_nf
        _ = 2 * (k : ℝ) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_add hk_pos]; congr 2; ring
        _ = 2 * (1 / (k : ℝ) ^ 2) := by
            rw [Real.rpow_neg hk_pos.le, ← one_div, Real.rpow_two]
    exact hprod_le
  have hQ_all : ∀ᵐ ω₂ ∂Q, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
      maxCutsetLogDev Q r wRep k (N k) ω₂ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * Real.log k :=
    ae_all_iff.mpr hQ_det
  have hP_le : ∀ᵐ ω₁ ∂P, ∀ᶠ k : ℕ in atTop, Z k ω₁ ≤ N k := by
    filter_upwards [hZ] with ω₁ hω₁
    filter_upwards [eventually_ge_atTop 2,
      hω₁.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self g) (lt_add_one |g|)))]
      with k hk hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    have hZk_le : (Z k ω₁ : ℝ) ≤ (k : ℝ) ^ (|g| + 1) := by
      rcases Nat.eq_zero_or_pos (Z k ω₁) with h0 | hpos
      · rw [h0, Nat.cast_zero]; positivity
      · have hlogZ : Real.log (Z k ω₁ : ℝ) < (|g| + 1) * Real.log k :=
          (div_lt_iff₀ hlog_pos).mp hlt
        calc (Z k ω₁ : ℝ)
            = Real.exp (Real.log (Z k ω₁ : ℝ)) := (Real.exp_log (by exact_mod_cast hpos)).symm
          _ ≤ Real.exp ((|g| + 1) * Real.log k) := Real.exp_le_exp.mpr hlogZ.le
          _ = (k : ℝ) ^ (|g| + 1) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    exact Nat.le_floor hZk_le
  have hP_prod : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), ∀ᶠ k : ℕ in atTop, Z k ω.1 ≤ N k :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hP_le
  have hQ_prod : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
      maxCutsetLogDev Q r wRep k (N k) ω.2 ≤ (1 / ((m + 1 : ℕ) : ℝ)) * Real.log k :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hQ_all
  filter_upwards [hP_prod, hQ_prod] with ω hZN hdev
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and (hZN.and (hdev m)))
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hk2, hZk, hdm⟩ := hK k hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk2)
  have hnn : 0 ≤ maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2 / Real.log k :=
    div_nonneg (maxCutsetLogDev_nonneg Q r wRep k (Z k ω.1) ω.2) hlog_pos.le
  rw [Real.dist_0_eq_abs, abs_of_nonneg hnn]
  have hle_m : maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2 / Real.log k ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlog_pos]
    exact (maxCutsetLogDev_mono hZk ω.2).trans hdm
  exact hle_m.trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hm)

/-- **Total cutset conductance growth (`\label{leveluniform}`, Part 2)**: under
`log Z_k / log k → g` (`g : ℝ`), `IsCutsetReplicaEnv Q r wRep`, `HasCondAPrime Q r`, and
`HasLogDrift Q r α` (for any `α : EReal`, finite, `⊤`, or `⊥`),
`log (∑_{ℓ=1}^{Z_k} w_{k,ℓ}) / log k → (g : EReal) + α` `(P.prod Q)`-a.s. -/
theorem ae_tendsto_log_sum_cutset_div_log
    {P : Measure Ω_d} {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {Z : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ} {g : ℝ} {α : EReal}
    (hZ_pos : ∀ k, ∀ᵐ ω₁ ∂P, 1 ≤ Z k ω₁)
    (hZ : ∀ᵐ ω₁ ∂P, Tendsto (fun k : ℕ ↦ Real.log (Z k ω₁) / Real.log k) atTop (𝓝 g))
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) (hdrift : HasLogDrift Q r α) :
    ∀ᵐ ω ∂(P.prod Q),
      Tendsto (fun k : ℕ ↦
        ((Real.log (∑ ℓ ∈ Finset.Icc 1 (Z k ω.1), wRep k ℓ ω.2) / Real.log k : ℝ) : EReal))
        atTop (𝓝 ((g : EReal) + α)) := by
  have hZ_all_pos : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), ∀ k, 1 ≤ Z k ω.1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_all_iff.mpr hZ_pos)
  have hZ_prod : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q),
      Tendsto (fun k : ℕ ↦ Real.log (Z k ω.1) / Real.log k) atTop (𝓝 g) :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hZ
  have hw_pos : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), ∀ k ≥ 1, ∀ ℓ, 0 < wRep k ℓ ω.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      hrep.ae_forall_wRep_pos
  filter_upwards [hZ_all_pos, hZ_prod, hw_pos,
    ae_tendsto_maxCutsetLogDev_div_log_zero hZ hrep hA'] with ω hZpos hZg hwpos hdev
  have hlow : Tendsto (fun k : ℕ ↦
      (((Real.log (Z k ω.1) / Real.log k - maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2 / Real.log k) +
        meanLogWeight Q r k / Real.log k : ℝ) : EReal)) atTop (𝓝 ((g : EReal) + α)) := by
    have hsub : Tendsto (fun k : ℕ ↦
        Real.log (Z k ω.1) / Real.log k - maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2 / Real.log k)
        atTop (𝓝 g) := by simpa only [sub_zero] using hZg.sub hdev
    exact tendsto_ereal_of_tendsto_add_cutset hsub hdrift.tendsto_meanLogWeight_div_log
  have hhigh : Tendsto (fun k : ℕ ↦
      (((Real.log (Z k ω.1) / Real.log k + maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2 / Real.log k) +
        meanLogWeight Q r k / Real.log k : ℝ) : EReal)) atTop (𝓝 ((g : EReal) + α)) := by
    have hadd : Tendsto (fun k : ℕ ↦
        Real.log (Z k ω.1) / Real.log k + maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2 / Real.log k)
        atTop (𝓝 g) := by simpa only [add_zero] using hZg.add hdev
    exact tendsto_ereal_of_tendsto_add_cutset hadd hdrift.tendsto_meanLogWeight_div_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    have hZ1 : 0 < (Z k ω.1 : ℝ) := by exact_mod_cast hZpos k
    set δ : ℝ := maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2
    have hsum_ge : (Z k ω.1 : ℝ) * Real.exp (meanLogWeight Q r k - δ) ≤
        ∑ ℓ ∈ Finset.Icc 1 (Z k ω.1), wRep k ℓ ω.2 := by
      have hterm : ∀ ℓ ∈ Finset.Icc 1 (Z k ω.1),
          Real.exp (meanLogWeight Q r k - δ) ≤ wRep k ℓ ω.2 := fun ℓ hℓ ↦ by
        have habs := abs_log_sub_le_maxCutsetLogDev (Q := Q) (r := r) (wRep := wRep) (k := k)
          hℓ ω.2
        have hle : meanLogWeight Q r k - δ ≤ Real.log (wRep k ℓ ω.2) := by
          linarith [(abs_le.mp habs).1]
        exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (hwpos k (by omega) ℓ))
      calc (Z k ω.1 : ℝ) * Real.exp (meanLogWeight Q r k - δ)
          = ∑ _ℓ ∈ Finset.Icc 1 (Z k ω.1), Real.exp (meanLogWeight Q r k - δ) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 (Z k ω.1), wRep k ℓ ω.2 := Finset.sum_le_sum hterm
    have hlog_ge : Real.log (Z k ω.1) + (meanLogWeight Q r k - δ) ≤
        Real.log (∑ ℓ ∈ Finset.Icc 1 (Z k ω.1), wRep k ℓ ω.2) := by
      have hl := Real.log_le_log (mul_pos hZ1 (Real.exp_pos _)) hsum_ge
      rwa [Real.log_mul hZ1.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    refine EReal.coe_le_coe_iff.mpr ?_
    have hdiv := div_le_div_of_nonneg_right hlog_ge hlog_pos.le
    refine le_trans ?_ hdiv
    apply le_of_eq; ring
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    have hZ1 : 0 < (Z k ω.1 : ℝ) := by exact_mod_cast hZpos k
    set δ : ℝ := maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2
    have hsum_pos : 0 < ∑ ℓ ∈ Finset.Icc 1 (Z k ω.1), wRep k ℓ ω.2 :=
      Finset.sum_pos (fun ℓ _ ↦ hwpos k (by omega) ℓ) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hZpos k⟩⟩
    have hsum_le : ∑ ℓ ∈ Finset.Icc 1 (Z k ω.1), wRep k ℓ ω.2 ≤
        (Z k ω.1 : ℝ) * Real.exp (meanLogWeight Q r k + δ) := by
      have hterm : ∀ ℓ ∈ Finset.Icc 1 (Z k ω.1),
          wRep k ℓ ω.2 ≤ Real.exp (meanLogWeight Q r k + δ) := fun ℓ hℓ ↦ by
        have habs := abs_log_sub_le_maxCutsetLogDev (Q := Q) (r := r) (wRep := wRep) (k := k)
          hℓ ω.2
        have hle : Real.log (wRep k ℓ ω.2) ≤ meanLogWeight Q r k + δ := by
          linarith [(abs_le.mp habs).2]
        exact (Real.exp_log (hwpos k (by omega) ℓ)).symm.trans_le (Real.exp_le_exp.mpr hle)
      calc ∑ ℓ ∈ Finset.Icc 1 (Z k ω.1), wRep k ℓ ω.2
          ≤ ∑ _ℓ ∈ Finset.Icc 1 (Z k ω.1), Real.exp (meanLogWeight Q r k + δ) :=
              Finset.sum_le_sum hterm
        _ = (Z k ω.1 : ℝ) * Real.exp (meanLogWeight Q r k + δ) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hlog_le : Real.log (∑ ℓ ∈ Finset.Icc 1 (Z k ω.1), wRep k ℓ ω.2) ≤
        Real.log (Z k ω.1) + (meanLogWeight Q r k + δ) := by
      have hl := Real.log_le_log hsum_pos hsum_le
      rwa [Real.log_mul hZ1.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    refine EReal.coe_le_coe_iff.mpr ?_
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
    refine hdiv.trans (le_of_eq ?_); ring

/-- Uniform polynomial weight envelope `k^(a - ε) ≤ w_{k,ℓ} ≤ k^(a + ε)` (`\label{eq1n0}`) for
finite `g : ℝ` and finite `a : ℝ`, derived from `ae_tendsto_maxCutsetLogDev_div_log_zero`. -/
theorem ae_eventually_forall_cutset_rpow_bounds
    {P : Measure Ω_d} {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {Z : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ} {g a : ℝ}
    (hZ : ∀ᵐ ω₁ ∂P, Tendsto (fun k : ℕ ↦ Real.log (Z k ω₁) / Real.log k) atTop (𝓝 g))
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r)
    (hdrift : HasLogDrift Q r (a : EReal)) :
    ∀ᵐ ω ∂(P.prod Q), ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ ℓ ∈ Finset.Icc 1 (Z k ω.1),
      (k : ℝ) ^ (a - ε) ≤ wRep k ℓ ω.2 ∧ wRep k ℓ ω.2 ≤ (k : ℝ) ^ (a + ε) := by
  have hw_pos : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), ∀ k ≥ 1, ∀ ℓ, 0 < wRep k ℓ ω.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      hrep.ae_forall_wRep_pos
  have hm_tend : Tendsto (fun k : ℕ ↦ meanLogWeight Q r k / Real.log k) atTop (𝓝 a) :=
    EReal.tendsto_coe.mp hdrift.tendsto_meanLogWeight_div_log
  filter_upwards [hw_pos, ae_tendsto_maxCutsetLogDev_div_log_zero hZ hrep hA'] with ω hwpos hdev
  intro ε hε
  have hdev_ev := hdev.eventually (gt_mem_nhds (half_pos hε))
  have hm_lo := hm_tend.eventually (lt_mem_nhds (by linarith : a - ε / 2 < a))
  have hm_hi := hm_tend.eventually (gt_mem_nhds (by linarith : a < a + ε / 2))
  filter_upwards [eventually_ge_atTop 2, hdev_ev, hm_lo, hm_hi] with k hk hdk hlo hhi ℓ hℓ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  have habs := abs_log_sub_le_maxCutsetLogDev (Q := Q) (r := r) (wRep := wRep) (k := k) hℓ ω.2
  have hdk' : maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2 < (ε / 2) * Real.log k :=
    (div_lt_iff₀ hlog_pos).mp hdk
  have hlo' : (a - ε / 2) * Real.log k < meanLogWeight Q r k := (lt_div_iff₀ hlog_pos).mp hlo
  have hhi' : meanLogWeight Q r k < (a + ε / 2) * Real.log k := (div_lt_iff₀ hlog_pos).mp hhi
  have hlog_lo : (a - ε) * Real.log k ≤ Real.log (wRep k ℓ ω.2) := by
    linarith [(abs_le.mp habs).1]
  have hlog_hi : Real.log (wRep k ℓ ω.2) ≤ (a + ε) * Real.log k := by
    linarith [(abs_le.mp habs).2]
  constructor
  · rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    exact (Real.exp_le_exp.mpr hlog_lo).trans_eq (Real.exp_log (hwpos k (by omega) ℓ))
  · rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    exact (Real.exp_log (hwpos k (by omega) ℓ)).symm.trans_le (Real.exp_le_exp.mpr hlog_hi)

/-- **Super-polynomial cutset lower-tail companion (`g = ⊤, α ≠ ⊥`)**: if `log Z_k / log k → +∞`
`P`-a.s. with `1 ≤ Z_k` `P`-a.s., `IsCutsetReplicaEnv Q r wRep`, `HasCondAPrime Q r`, and
`HasLogDrift Q r α` with `α ≠ ⊥`, then eventually `k² ≤ Z_k * w_{k,ℓ}` uniformly for
`1 ≤ ℓ ≤ Z_k`, `(P.prod Q)`-almost surely. -/
theorem ae_eventually_forall_cutset_sq_le_mul
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {Z : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ} {α : EReal}
    (hZ_meas : ∀ k, Measurable (Z k))
    (hZ_pos : ∀ k, ∀ᵐ ω₁ ∂P, 1 ≤ Z k ω₁)
    (hZ_top : ∀ᵐ ω₁ ∂P, Tendsto (fun k : ℕ ↦ Real.log (Z k ω₁) / Real.log k) atTop atTop)
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r)
    (hdrift : HasLogDrift Q r α) (hα : α ≠ ⊥) :
    ∀ᵐ ω ∂(P.prod Q), ∀ᶠ k : ℕ in atTop, ∀ ℓ ∈ Finset.Icc 1 (Z k ω.1),
      (k : ℝ) ^ (2 : ℝ) ≤ (Z k ω.1 : ℝ) * wRep k ℓ ω.2 := by
  obtain ⟨c, hc_pos, hsum_c, hc_subG⟩ := exists_pos_hasSubgaussianMGF hA'
  let V : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.Icc 1 k, (c i : ℝ)
  have hV_zero : Tendsto (fun k : ℕ ↦ V k / Real.log k) atTop (𝓝 0) :=
    tendsto_sum_div_log_zero_of_summable_div_log hsum_c
  let goodZ : ℕ → Set Ω_d := fun k ↦ {ω₁ | 16 * Real.log k ≤ Real.log (Z k ω₁ : ℝ)}
  let bad : ℕ → Set (Ω_d × Ω_w) := fun k ↦
    {ω | ω.1 ∈ goodZ k ∧ ∃ ℓ ∈ Finset.Icc 1 (Z k ω.1),
      Real.log (wRep k ℓ ω.2) - meanLogWeight Q r k < -(1 / 2 : ℝ) * Real.log (Z k ω.1 : ℝ)}
  have hbad_meas : ∀ k ≥ 1, MeasurableSet (bad k) := fun k hk ↦ by
    have hZk := hZ_meas k
    have hgood_m : MeasurableSet (goodZ k) :=
      measurableSet_le measurable_const (by fun_prop)
    have hcut_m : MeasurableSet {ω : Ω_d × Ω_w | ∃ ℓ ∈ Finset.Icc 1 (Z k ω.1),
        Real.log (wRep k ℓ ω.2) - meanLogWeight Q r k < -(1 / 2 : ℝ) * Real.log (Z k ω.1 : ℝ)} := by
      have heq : {ω : Ω_d × Ω_w | ∃ ℓ ∈ Finset.Icc 1 (Z k ω.1),
          Real.log (wRep k ℓ ω.2) - meanLogWeight Q r k < -(1 / 2 : ℝ) * Real.log (Z k ω.1 : ℝ)} =
          ⋃ ℓ : ℕ, {ω : Ω_d × Ω_w | 1 ≤ ℓ ∧ ℓ ≤ Z k ω.1} ∩
            {ω : Ω_d × Ω_w | Real.log (wRep k ℓ ω.2) - meanLogWeight Q r k <
              -(1 / 2 : ℝ) * Real.log (Z k ω.1 : ℝ)} := by
        ext ω; simp [Finset.mem_Icc]
      rw [heq]
      refine MeasurableSet.iUnion fun ℓ ↦ ?_
      have hw_m := hrep.measurable_wRep hk ℓ
      have hle_m : MeasurableSet {ω : Ω_d × Ω_w | ℓ ≤ Z k ω.1} :=
        (Set.to_countable (Set.Ici ℓ)).measurableSet.preimage (hZk.comp measurable_fst)
      refine MeasurableSet.inter ((MeasurableSet.const (1 ≤ ℓ)).inter hle_m) ?_
      exact measurableSet_lt (by fun_prop) (by fun_prop)
    exact (measurable_fst hgood_m).inter hcut_m
  have hbc : (∑' k : ℕ, (P.prod Q) (bad k)) ≠ ⊤ := by
    refine ennreal_tsum_ne_top_of_eventually_le (fun k ↦ measure_ne_top _ _)
      (fun k ↦ by positivity) (Real.summable_one_div_nat_pow.mpr one_lt_two) ?_
    filter_upwards [eventually_ge_atTop 2, hV_zero.eventually (gt_mem_nhds zero_lt_one)]
      with k hk hVk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    have hVk_pos : 0 < V k := Finset.sum_pos (fun i hi ↦ hc_pos i (Finset.mem_Icc.mp hi).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hVk_le : V k ≤ Real.log k := by
      simpa only [one_mul] using ((div_lt_iff₀ hlog_pos).mp hVk).le
    rw [Measure.prod_apply (hbad_meas k (by omega))]
    have hslice : ∀ ω₁ : Ω_d, Q (Prod.mk ω₁ ⁻¹' bad k) ≤ ENNReal.ofReal (1 / (k : ℝ) ^ 2) := by
      intro ω₁
      by_cases hmem : ω₁ ∈ goodZ k
      · have hlogZ : 16 * Real.log k ≤ Real.log (Z k ω₁ : ℝ) := hmem
        have hlogZ_pos : 0 < Real.log (Z k ω₁ : ℝ) := by linarith
        have hZ1 : (1 : ℝ) ≤ (Z k ω₁ : ℝ) := by
          by_contra hlt
          have h0 : Z k ω₁ = 0 := by
            have : (Z k ω₁ : ℝ) < 1 := not_le.mp hlt
            exact Nat.lt_one_iff.mp (by exact_mod_cast this)
          simp [h0] at hlogZ_pos
        have hpre : Prod.mk ω₁ ⁻¹' bad k = {ω₂ | ∃ ℓ ∈ Finset.Icc 1 (Z k ω₁),
            Real.log (wRep k ℓ ω₂) - meanLogWeight Q r k <
              -((1 / 2 : ℝ) * Real.log (Z k ω₁ : ℝ))} := by
          ext ω₂; simp [bad, hmem, neg_mul]
        rw [hpre]
        refine (measure_exists_cutset_lt_le hrep hc_subG (by omega : 1 ≤ k) (Z k ω₁)
          (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hexp_le : -(((1 / 2 : ℝ) * Real.log (Z k ω₁ : ℝ)) ^ 2) / (2 * V k) ≤
            -(2 * Real.log (Z k ω₁ : ℝ)) := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * V k)]
          have h16 : 16 * V k ≤ Real.log (Z k ω₁ : ℝ) := by linarith
          nlinarith
        calc (Z k ω₁ : ℝ) * Real.exp (-(((1 / 2 : ℝ) * Real.log (Z k ω₁ : ℝ)) ^ 2) / (2 * V k))
            ≤ (Z k ω₁ : ℝ) * Real.exp (-(2 * Real.log (Z k ω₁ : ℝ))) := by gcongr
          _ = Real.exp (Real.log (Z k ω₁ : ℝ)) * Real.exp (-(2 * Real.log (Z k ω₁ : ℝ))) := by
              rw [Real.exp_log (by linarith)]
          _ = Real.exp (-Real.log (Z k ω₁ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(2 * Real.log k)) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / (k : ℝ) ^ 2 := by
              rw [Real.exp_neg, ← one_div, show 2 * Real.log k = Real.log ((k : ℝ) ^ 2) by
                rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
      · have hpre : Prod.mk ω₁ ⁻¹' bad k = ∅ := by ext ω₂; simp [bad, hmem]
        simp [hpre]
    calc ∫⁻ ω₁, Q (Prod.mk ω₁ ⁻¹' bad k) ∂P
        ≤ ∫⁻ _ω₁, ENNReal.ofReal (1 / (k : ℝ) ^ 2) ∂P := lintegral_mono hslice
      _ = ENNReal.ofReal (1 / (k : ℝ) ^ 2) := by simp
  obtain ⟨C, hC_ev⟩ : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, -C * Real.log k ≤ meanLogWeight Q r k := by
    have hm := hdrift.tendsto_meanLogWeight_div_log
    induction α using EReal.rec with
    | bot => exact absurd rfl hα
    | coe a =>
      refine ⟨|a| + 1, ?_⟩
      filter_upwards [eventually_ge_atTop 2,
        (EReal.tendsto_coe.mp hm).eventually
          (lt_mem_nhds (by linarith [neg_abs_le a] : -(|a| + 1) < a))] with k hk hlt
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
      exact ((lt_div_iff₀ hlog_pos).mp hlt).le
    | top =>
      refine ⟨0, ?_⟩
      filter_upwards [eventually_ge_atTop 2,
        (EReal.tendsto_coe_nhds_top_iff.mp hm).eventually_gt_atTop 0] with k hk hgt
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
      simpa using ((lt_div_iff₀ hlog_pos).mp hgt).le
  have hZ_top_prod : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q),
      Tendsto (fun k : ℕ ↦ Real.log (Z k ω.1) / Real.log k) atTop atTop :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hZ_top
  have hZ_pos_prod : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), ∀ k, 1 ≤ Z k ω.1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_all_iff.mpr hZ_pos)
  have hw_pos : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), ∀ k ≥ 1, ∀ ℓ, 0 < wRep k ℓ ω.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      hrep.ae_forall_wRep_pos
  filter_upwards [ae_eventually_notMem hbc, hZ_top_prod, hZ_pos_prod, hw_pos]
    with ω hnotbad hZtop hZpos hwpos
  set M₀ : ℝ := max 16 (2 * (C + 2))
  filter_upwards [eventually_ge_atTop 2, hC_ev, hnotbad, hZtop.eventually_ge_atTop M₀]
    with k hk hCk hnb hZM ℓ hℓ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  have hZ1 : (0 : ℝ) < (Z k ω.1 : ℝ) := by exact_mod_cast hZpos k
  have hlogZ_ge : M₀ * Real.log k ≤ Real.log (Z k ω.1 : ℝ) := (le_div_iff₀ hlog_pos).mp hZM
  have hgood : ω.1 ∈ goodZ k := by
    have : 16 ≤ M₀ := le_max_left _ _
    change 16 * Real.log k ≤ Real.log (Z k ω.1 : ℝ)
    nlinarith
  have hnotlt : ¬ (Real.log (wRep k ℓ ω.2) - meanLogWeight Q r k <
      -(1 / 2 : ℝ) * Real.log (Z k ω.1 : ℝ)) := fun hlt ↦ hnb ⟨hgood, ℓ, hℓ, hlt⟩
  have hge_log : 2 * Real.log k ≤ Real.log (Z k ω.1 : ℝ) + Real.log (wRep k ℓ ω.2) := by
    have h2C : 2 * (C + 2) ≤ M₀ := le_max_right _ _
    nlinarith [not_lt.mp hnotlt]
  calc (k : ℝ) ^ (2 : ℝ) = Real.exp (2 * Real.log k) := by
        rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    _ ≤ Real.exp (Real.log (Z k ω.1 : ℝ) + Real.log (wRep k ℓ ω.2)) := Real.exp_le_exp.mpr hge_log
    _ = (Z k ω.1 : ℝ) * wRep k ℓ ω.2 := by
        rw [Real.exp_add, Real.exp_log hZ1, Real.exp_log (hwpos k (by omega) ℓ)]

/-- **Deterministic expectation-based cutset lower bound** (for both finite and infinite `γ_v, α`
with `1 < γ_v + α` and `¬ (γ_v = ⊤ ∧ α = ⊥)`): given `M k = E_P[Z k] ≥ 1` with
`log (M k) / log k → γ_v` in `EReal`, there exists a positive deterministic sequence `wLow` such
that `∑ (M (k+1) * wLow (k+1))⁻¹ < ∞` and `wLow k ≤ w_{k,ℓ}` for all `1 ≤ ℓ ≤ Z_k` eventually
`(P.prod Q)`-almost surely. -/
theorem exists_summable_inv_mul_and_ae_eventually_cutset_ge
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {Z : ℕ → Ω_d → ℕ} {M : ℕ → ℝ} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    {γ_v α : EReal}
    (hZ_meas : ∀ k, Measurable (Z k))
    (hM_ge : ∀ k, 1 ≤ M k)
    (hZ_int : ∀ k, Integrable (fun ω₁ ↦ (Z k ω₁ : ℝ)) P)
    (hZ_mean : ∀ k, ∫ ω₁, (Z k ω₁ : ℝ) ∂P = M k)
    (hM_tend : Tendsto (fun k : ℕ ↦ ((Real.log (M k) / Real.log k : ℝ) : EReal)) atTop (𝓝 γ_v))
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r)
    (hdrift : HasLogDrift Q r α)
    (hgt : (1 : EReal) < γ_v + α) (hne : ¬ (γ_v = ⊤ ∧ α = ⊥)) :
    ∃ wLow : ℕ → ℝ, (∀ k ≥ 1, 0 < wLow k) ∧
      Summable (fun k : ℕ ↦ 1 / (M (k + 1) * wLow (k + 1))) ∧
      ∀ᵐ ω ∂(P.prod Q), ∀ᶠ k : ℕ in atTop, ∀ ℓ ∈ Finset.Icc 1 (Z k ω.1),
        wLow k ≤ wRep k ℓ ω.2 := by
  obtain ⟨c, hc_pos, hsum_c, hc_subG⟩ := exists_pos_hasSubgaussianMGF hA'
  let V : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.Icc 1 k, (c i : ℝ)
  have hV_zero : Tendsto (fun k : ℕ ↦ V k / Real.log k) atTop (𝓝 0) :=
    tendsto_sum_div_log_zero_of_summable_div_log hsum_c
  have hw_pos : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), ∀ k ≥ 1, ∀ ℓ, 0 < wRep k ℓ ω.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      hrep.ae_forall_wRep_pos
  have hprod_tail : ∀ (t : ℕ → ℝ) (ht : ∀ k ≥ 2, 0 ≤ t k),
      (∀ᶠ k : ℕ in atTop, M k * Real.exp (-(t k) ^ 2 / (2 * V k)) ≤ 1 / (k : ℝ) ^ 2) →
      ∀ᵐ ω ∂(P.prod Q), ∀ᶠ k : ℕ in atTop, ∀ ℓ ∈ Finset.Icc 1 (Z k ω.1),
        Real.exp (meanLogWeight Q r k - t k) ≤ wRep k ℓ ω.2 := by
    intro t ht hdom
    let bad : ℕ → Set (Ω_d × Ω_w) := fun k ↦
      {ω | ∃ ℓ ∈ Finset.Icc 1 (Z k ω.1),
        Real.log (wRep k ℓ ω.2) - meanLogWeight Q r k < -t k}
    have hbad_meas : ∀ k ≥ 1, MeasurableSet (bad k) := fun k hk ↦ by
      have heq : bad k = ⋃ ℓ : ℕ, {ω : Ω_d × Ω_w | 1 ≤ ℓ ∧ ℓ ≤ Z k ω.1} ∩
          {ω : Ω_d × Ω_w | Real.log (wRep k ℓ ω.2) - meanLogWeight Q r k < -t k} := by
        ext ω; simp [bad, Finset.mem_Icc]
      rw [heq]
      have hZk := hZ_meas k
      refine MeasurableSet.iUnion fun ℓ ↦ ?_
      have hw_m := hrep.measurable_wRep hk ℓ
      have hle_m : MeasurableSet {ω : Ω_d × Ω_w | ℓ ≤ Z k ω.1} :=
        (Set.to_countable (Set.Ici ℓ)).measurableSet.preimage (hZk.comp measurable_fst)
      refine MeasurableSet.inter ((MeasurableSet.const (1 ≤ ℓ)).inter hle_m) ?_
      exact measurableSet_lt (by fun_prop) measurable_const
    have hbc : (∑' k : ℕ, (P.prod Q) (bad k)) ≠ ⊤ := by
      refine ennreal_tsum_ne_top_of_eventually_le (fun k ↦ measure_ne_top _ _)
        (fun _ ↦ by positivity) (Real.summable_one_div_nat_pow.mpr one_lt_two) ?_
      filter_upwards [eventually_ge_atTop 2, hdom] with k hk hdk
      rw [Measure.prod_apply (hbad_meas k (by omega))]
      have hslice : ∀ ω₁ : Ω_d, Q (Prod.mk ω₁ ⁻¹' bad k) ≤
          ENNReal.ofReal ((Z k ω₁ : ℝ) * Real.exp (-(t k) ^ 2 / (2 * V k))) := fun ω₁ ↦
        measure_exists_cutset_lt_le hrep hc_subG (by omega : 1 ≤ k) (Z k ω₁) (ht k hk)
      calc ∫⁻ ω₁, Q (Prod.mk ω₁ ⁻¹' bad k) ∂P
          ≤ ∫⁻ ω₁, ENNReal.ofReal ((Z k ω₁ : ℝ) * Real.exp (-(t k) ^ 2 / (2 * V k))) ∂P :=
              lintegral_mono hslice
        _ = ENNReal.ofReal (∫ ω₁, (Z k ω₁ : ℝ) * Real.exp (-(t k) ^ 2 / (2 * V k)) ∂P) :=
              (MeasureTheory.ofReal_integral_eq_lintegral_ofReal ((hZ_int k).mul_const _)
                (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
        _ = ENNReal.ofReal (M k * Real.exp (-(t k) ^ 2 / (2 * V k))) := by
              rw [integral_mul_const, hZ_mean k]
        _ ≤ ENNReal.ofReal (1 / (k : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hdk
    filter_upwards [ae_eventually_notMem hbc, hw_pos] with ω hnb hwpos
    filter_upwards [eventually_ge_atTop 1, hnb] with k hk hnot ℓ hℓ
    have hge : meanLogWeight Q r k - t k ≤ Real.log (wRep k ℓ ω.2) := by
      have : ¬ (Real.log (wRep k ℓ ω.2) - meanLogWeight Q r k < -t k) := fun hlt ↦ hnot ⟨ℓ, hℓ, hlt⟩
      linarith
    exact (Real.exp_le_exp.mpr hge).trans_eq (Real.exp_log (hwpos k hk ℓ))
  induction γ_v using EReal.rec with
  | bot =>
    have hnn : (0 : EReal) ≤ ⊥ :=
      ge_of_tendsto hM_tend ((eventually_ge_atTop 2).mono fun k hk ↦
        EReal.coe_nonneg.mpr (div_nonneg (Real.log_nonneg (hM_ge k))
          (Real.log_pos (by exact_mod_cast hk)).le))
    exact absurd hnn (by simp)
  | coe g =>
    have hb_exists : ∃ b : ℝ, 1 - g < b ∧ (b : EReal) < α := by
      induction α using EReal.rec with
      | bot => rw [EReal.add_bot] at hgt; exact absurd hgt (by simp)
      | coe a =>
        rw [← EReal.coe_add, ← EReal.coe_one, EReal.coe_lt_coe_iff] at hgt
        refine ⟨(1 - g + a) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact ⟨2 - g, by linarith, EReal.coe_lt_top _⟩
    obtain ⟨b, hgb, hbα⟩ := hb_exists
    obtain ⟨δ, hδ_pos, hδ_ev⟩ : ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ k : ℕ in atTop, (b + δ) * Real.log k ≤ meanLogWeight Q r k := by
      have hm := hdrift.tendsto_meanLogWeight_div_log
      induction α using EReal.rec with
      | bot => exact absurd hbα (by simp)
      | coe a =>
        have hba : b < a := EReal.coe_lt_coe_iff.mp hbα
        refine ⟨(a - b) / 2, by linarith, ?_⟩
        filter_upwards [eventually_ge_atTop 2,
          (EReal.tendsto_coe.mp hm).eventually (lt_mem_nhds (by linarith : b + (a - b) / 2 < a))]
          with k hk hlt
        exact ((lt_div_iff₀ (Real.log_pos (by exact_mod_cast hk))).mp hlt).le
      | top =>
        refine ⟨1, zero_lt_one, ?_⟩
        filter_upwards [eventually_ge_atTop 2,
          (EReal.tendsto_coe_nhds_top_iff.mp hm).eventually_gt_atTop (b + 1)] with k hk hgt
        exact ((lt_div_iff₀ (Real.log_pos (by exact_mod_cast hk))).mp hgt).le
    have hM_real : Tendsto (fun k : ℕ ↦ Real.log (M k) / Real.log k) atTop (𝓝 g) :=
      EReal.tendsto_coe.mp hM_tend
    refine ⟨fun k ↦ (k : ℝ) ^ b, fun k hk ↦ Real.rpow_pos_of_pos (by exact_mod_cast hk) b, ?_, ?_⟩
    · set p : ℝ := (g + b + 1) / 2 with hp_def
      have hp1 : 1 < p := by rw [hp_def]; linarith
      have hsum_p : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ p) :=
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp1)
      refine Summable.of_norm_bounded_eventually_nat hsum_p ?_
      have hM_lo := (tendsto_add_atTop_nat 1).eventually
        ((eventually_ge_atTop 2).and
          (hM_real.eventually (lt_mem_nhds (by rw [hp_def]; linarith : p - b < g))))
      filter_upwards [hM_lo] with k ⟨hk2, hMk⟩
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hk2)
      have hM_ge_pow : ((k + 1 : ℕ) : ℝ) ^ (p - b) ≤ M (k + 1) := by
        have hlt := (lt_div_iff₀ hlog_pos).mp hMk
        calc ((k + 1 : ℕ) : ℝ) ^ (p - b) = Real.exp ((p - b) * Real.log ((k + 1 : ℕ) : ℝ)) := by
              rw [Real.rpow_def_of_pos hk_pos, mul_comm]
          _ ≤ Real.exp (Real.log (M (k + 1))) := Real.exp_le_exp.mpr hlt.le
          _ = M (k + 1) := Real.exp_log (lt_of_lt_of_le zero_lt_one (hM_ge (k + 1)))
      have hprod_ge : ((k + 1 : ℕ) : ℝ) ^ p ≤ M (k + 1) * ((k + 1 : ℕ) : ℝ) ^ b := by
        calc ((k + 1 : ℕ) : ℝ) ^ p
            = ((k + 1 : ℕ) : ℝ) ^ (p - b) * ((k + 1 : ℕ) : ℝ) ^ b := by
                rw [← Real.rpow_add hk_pos, sub_add_cancel]
          _ ≤ M (k + 1) * ((k + 1 : ℕ) : ℝ) ^ b := by gcongr
      rw [Real.norm_of_nonneg (by
        exact div_nonneg zero_le_one
          (mul_nonneg (le_trans zero_le_one (hM_ge _)) (Real.rpow_nonneg hk_pos.le b)))]
      exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hk_pos p) hprod_ge
    · have htail := hprod_tail (fun k ↦ δ * Real.log k)
        (fun k hk ↦ mul_nonneg hδ_pos.le (Real.log_pos (by exact_mod_cast hk)).le) ?_
      · filter_upwards [htail] with ω hω
        filter_upwards [eventually_ge_atTop 2, hδ_ev, hω] with k hk hδk hwk ℓ hℓ
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        calc (k : ℝ) ^ b = Real.exp (b * Real.log k) := by
              rw [Real.rpow_def_of_pos hk_pos, mul_comm]
          _ ≤ Real.exp (meanLogWeight Q r k - δ * Real.log k) :=
              Real.exp_le_exp.mpr (by linarith)
          _ ≤ wRep k ℓ ω.2 := hwk ℓ hℓ
      · have hη : 0 < δ ^ 2 / (2 * (|g| + 3)) := by positivity
        filter_upwards [eventually_ge_atTop 2, hV_zero.eventually (gt_mem_nhds hη),
          hM_real.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self g) (lt_add_one |g|)))]
          with k hk hVk hMk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
        have hVk_pos : 0 < V k := Finset.sum_pos (fun i hi ↦ hc_pos i (Finset.mem_Icc.mp hi).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        have hM_le : M k ≤ (k : ℝ) ^ (|g| + 1) := by
          have hlt := (div_lt_iff₀ hlog_pos).mp hMk
          calc M k = Real.exp (Real.log (M k)) :=
                (Real.exp_log (lt_of_lt_of_le zero_lt_one (hM_ge k))).symm
            _ ≤ Real.exp ((|g| + 1) * Real.log k) := Real.exp_le_exp.mpr hlt.le
            _ = (k : ℝ) ^ (|g| + 1) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
        have hexp_le : -((δ * Real.log k) ^ 2) / (2 * V k) ≤ -((|g| + 3) * Real.log k) := by
          have hdiv : V k < δ ^ 2 / (2 * (|g| + 3)) * Real.log k := (div_lt_iff₀ hlog_pos).mp hVk
          have hpos2 : (0 : ℝ) < 2 * (|g| + 3) := by positivity
          have hmul : 2 * (|g| + 3) * V k < δ ^ 2 * Real.log k := by
            have := mul_lt_mul_of_pos_left hdiv hpos2
            field_simp [hpos2.ne'] at this; linarith
          rw [div_le_iff₀ (by positivity : 0 < 2 * V k)]; nlinarith
        calc M k * Real.exp (-((δ * Real.log k) ^ 2) / (2 * V k))
            ≤ (k : ℝ) ^ (|g| + 1) * Real.exp (-((|g| + 3) * Real.log k)) := by gcongr
          _ = (k : ℝ) ^ (|g| + 1) * (k : ℝ) ^ (-(|g| + 3)) := by
              rw [Real.rpow_def_of_pos hk_pos (-(|g| + 3))]; ring_nf
          _ = (k : ℝ) ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hk_pos]; congr 1; ring
          _ = 1 / (k : ℝ) ^ 2 := by rw [Real.rpow_neg hk_pos.le, ← one_div, Real.rpow_two]
  | top =>
    have hα_ne : α ≠ ⊥ := fun hbot ↦ hne ⟨rfl, hbot⟩
    have hM_top : Tendsto (fun k : ℕ ↦ Real.log (M k) / Real.log k) atTop atTop :=
      EReal.tendsto_coe_nhds_top_iff.mp hM_tend
    obtain ⟨C, hC_ev⟩ : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, -C * Real.log k ≤ meanLogWeight Q r k := by
      have hm := hdrift.tendsto_meanLogWeight_div_log
      induction α using EReal.rec with
      | bot => exact absurd rfl hα_ne
      | coe a =>
        refine ⟨|a| + 1, ?_⟩
        filter_upwards [eventually_ge_atTop 2,
          (EReal.tendsto_coe.mp hm).eventually
            (lt_mem_nhds (by linarith [neg_abs_le a] : -(|a| + 1) < a))] with k hk hlt
        exact ((lt_div_iff₀ (Real.log_pos (by exact_mod_cast hk))).mp hlt).le
      | top =>
        refine ⟨0, ?_⟩
        filter_upwards [eventually_ge_atTop 2,
          (EReal.tendsto_coe_nhds_top_iff.mp hm).eventually_gt_atTop 0] with k hk hgt
        simpa using ((lt_div_iff₀ (Real.log_pos (by exact_mod_cast hk))).mp hgt).le
    let wLow : ℕ → ℝ := fun k ↦ (M k) ^ (-(1 / 2 : ℝ)) * Real.exp (meanLogWeight Q r k)
    refine ⟨wLow, fun k _ ↦ mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hM_ge k)) _)
      (Real.exp_pos _), ?_, ?_⟩
    · have hsum_sq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      refine Summable.of_norm_bounded_eventually_nat hsum_sq ?_
      have hev := (tendsto_add_atTop_nat 1).eventually
        ((eventually_ge_atTop 2).and (hC_ev.and (hM_top.eventually_ge_atTop (2 * (C + 2)))))
      filter_upwards [hev] with k ⟨hk2, hCk, hMk⟩
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hk2)
      have hM_pos : 0 < M (k + 1) := lt_of_lt_of_le zero_lt_one (hM_ge (k + 1))
      have hlogM : 2 * (C + 2) * Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (M (k + 1)) :=
        (le_div_iff₀ hlog_pos).mp hMk
      have hprod_ge : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ M (k + 1) * wLow (k + 1) := by
        have hrw : M (k + 1) * wLow (k + 1) =
            Real.exp ((1 / 2 : ℝ) * Real.log (M (k + 1)) + meanLogWeight Q r (k + 1)) := by
          dsimp only [wLow]
          rw [← mul_assoc, ← Real.rpow_one_add' hM_pos.le (by norm_num),
            Real.rpow_def_of_pos hM_pos, ← Real.exp_add]
          congr 1; ring
        rw [hrw]
        calc ((k + 1 : ℕ) : ℝ) ^ 2 = Real.exp (2 * Real.log ((k + 1 : ℕ) : ℝ)) := by
              rw [show 2 * Real.log ((k + 1 : ℕ) : ℝ) = Real.log (((k + 1 : ℕ) : ℝ) ^ 2) by
                rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
          _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (M (k + 1)) + meanLogWeight Q r (k + 1)) :=
              Real.exp_le_exp.mpr (by linarith)
      rw [Real.norm_of_nonneg (div_nonneg zero_le_one (mul_nonneg hM_pos.le
        (mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.exp_pos _).le)))]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hprod_ge
    · have htail := hprod_tail (fun k ↦ (1 / 2 : ℝ) * Real.log (M k))
        (fun k _ ↦ mul_nonneg (by norm_num) (Real.log_nonneg (hM_ge k))) ?_
      · filter_upwards [htail] with ω hω
        filter_upwards [hω] with k hwk ℓ hℓ
        have hM_pos : 0 < M k := lt_of_lt_of_le zero_lt_one (hM_ge k)
        have hw_eq : wLow k = Real.exp (meanLogWeight Q r k - (1 / 2 : ℝ) * Real.log (M k)) := by
          dsimp only [wLow]
          rw [Real.rpow_def_of_pos hM_pos, ← Real.exp_add]; congr 1; ring
        rw [hw_eq]; exact hwk ℓ hℓ
      · filter_upwards [eventually_ge_atTop 2, hV_zero.eventually (gt_mem_nhds zero_lt_one),
          hM_top.eventually_ge_atTop 16] with k hk hVk hMk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
        have hVk_pos : 0 < V k := Finset.sum_pos (fun i hi ↦ hc_pos i (Finset.mem_Icc.mp hi).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        have hVk_le : V k ≤ Real.log k := by
          simpa only [one_mul] using ((div_lt_iff₀ hlog_pos).mp hVk).le
        have hlogM : 16 * Real.log k ≤ Real.log (M k) := (le_div_iff₀ hlog_pos).mp hMk
        have hM_pos : 0 < M k := lt_of_lt_of_le zero_lt_one (hM_ge k)
        have hexp_le : -(((1 / 2 : ℝ) * Real.log (M k)) ^ 2) / (2 * V k) ≤
            -(2 * Real.log (M k)) := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * V k)]
          have h16 : 16 * V k ≤ Real.log (M k) := by linarith
          nlinarith
        calc M k * Real.exp (-(((1 / 2 : ℝ) * Real.log (M k)) ^ 2) / (2 * V k))
            ≤ M k * Real.exp (-(2 * Real.log (M k))) := by gcongr
          _ = Real.exp (Real.log (M k)) * Real.exp (-(2 * Real.log (M k))) := by
              rw [Real.exp_log hM_pos]
          _ = Real.exp (-Real.log (M k)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(2 * Real.log k)) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / (k : ℝ) ^ 2 := by
              rw [Real.exp_neg, ← one_div, show 2 * Real.log k = Real.log ((k : ℝ) ^ 2) by
                rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]

end CutsetConcentration

end Papers.arxiv_2609_30648
