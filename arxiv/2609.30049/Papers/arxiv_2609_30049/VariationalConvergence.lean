module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30049.VariationalExistence
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# $\Gamma$-Convergence and Convergence of Optimal Recovery Minimizers

This module formalizes Section 5.2 (`\label{sec:convergence-minimizer}`, lines 1805–2117) of
Wang, Simpson, and Knap (*Optimal Recovery for Solving Variational Problems*, `arXiv:2609.30049v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Equi-coercivity (`Theorem 5.2`, Pillar 1, lines 1970–2012)**:
  `isEquiCoerciveFamily_discreteGammaFunctional`.
* **Weak $\Gamma$-liminf inequality (`Theorem 5.2`, Pillar 2, lines 2014–2051)**:
  `liminf_le_discreteGammaFunctional`.
* **Weak/strong $\Gamma$-recovery sequence (`Theorem 5.2`, Pillar 3, lines 2052–2109)**:
  `exists_recovery_discreteGammaFunctional`.
* **Weak $\Gamma$-convergence, weak convergence of minimizers in $W^{1,p}(\Omega)$, and strong
  convergence in $H^1(\Omega)$ (`Theorem 5.2`, lines 1915–1924)**:
  `tendstoGammaWeak_discreteGammaFunctional`,
  `tendstoWeak_discreteGammaFunctional_minimizer`,
  `tendsto_discreteGammaFunctional_minimizer_h1`, and concrete non-vacuity witness
  `helmholtzW1pEnergy_satisfies_hypotheses`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_30049

open Bornology Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal Topology

private lemma tendsto_map_of_norm_map_sub_tendsto_zero {X W : Type*}
    [AddCommGroup X] [Module ℝ X] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (L : X →ₗ[ℝ] W) {vSeq : ℕ → X} {v : X}
    (h : Tendsto (fun n ↦ ‖L (v - vSeq n)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ L (vSeq n)) atTop (𝓝 (L v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact h.congr fun n ↦ by rw [← norm_neg, ← L.map_neg, neg_sub, L.map_sub]

private lemma eq_of_strictConvexOn_isMinOn {X : Type*} [AddCommGroup X] [Module ℝ X]
    {s : Set X} {J : X → ℝ} (hs : Convex ℝ s) (hJ : StrictConvexOn ℝ univ J)
    {y z : X} (hy : y ∈ s) (hz : z ∈ s) (hymin : IsMinOn J s y) (hzmin : IsMinOn J s z) :
    y = z := by
  by_contra hne
  have hlt := hJ.2 (mem_univ y) (mem_univ z) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z ∈ s :=
    hs hy hz (by norm_num) (by norm_num) (by norm_num)
  have h1 : J y ≤ J ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) := hymin hmid
  have h2 : J z ≤ J ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) := hzmin hmid
  simp only [smul_eq_mul] at hlt; linarith

private lemma tendsto_grad_norm_zero_of_midpoint_sconv (U G : Type*)
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (grad : U → G)
    (hgrad_mid : ∀ u v, grad ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      (1 / 2 : ℝ) • grad u + (1 / 2 : ℝ) • grad v)
    (hpara : ∀ x y : G, ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 4 : ℝ) * ‖x - y‖ ^ 2)
    {J : U → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hJ_conv : ConvexOn ℝ univ J) (hJ_lsc : LowerSemicontinuous J)
    (hJ_sconv : ConvexOn ℝ univ (fun u ↦ J u - (μ / 2) * ‖grad u‖ ^ 2))
    {uSeq : ℕ → U} {uStar : U}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ U (uSeq n)) atTop (𝓝 (toWeakSpace ℝ U uStar)))
    (hJ_lim : Tendsto (fun n ↦ J (uSeq n)) atTop (𝓝 (J uStar))) :
    Tendsto (fun n ↦ ‖grad (uSeq n) - grad uStar‖) atTop (𝓝 0) := by
  let mSeq : ℕ → U := fun n ↦ (1 / 2 : ℝ) • uSeq n + (1 / 2 : ℝ) • uStar
  have hm_weak :
      Tendsto (fun n ↦ toWeakSpace ℝ U (mSeq n)) atTop (𝓝 (toWeakSpace ℝ U uStar)) := by
    have h1 : Tendsto (fun n ↦ (1 / 2 : ℝ) • toWeakSpace ℝ U (uSeq n) +
        (1 / 2 : ℝ) • toWeakSpace ℝ U uStar) atTop
        (𝓝 ((1 / 2 : ℝ) • toWeakSpace ℝ U uStar + (1 / 2 : ℝ) • toWeakSpace ℝ U uStar)) :=
      (hweak.const_smul (1 / 2 : ℝ)).add (tendsto_const_nhds.const_smul (1 / 2 : ℝ))
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul] at h1
    exact h1.congr fun n ↦ by simp [mSeq, map_add, map_smul]
  have hm_liminf : (J uStar : EReal) ≤ liminf (fun n ↦ (J (mSeq n) : EReal)) atTop :=
    TauCeti.isWeakSeqLowerSemicontinuousOn_iff.1
      (hJ_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ (hJ_lsc.lowerSemicontinuousOn univ))
      (mem_univ uStar) (fun _ ↦ mem_univ _) hm_weak
  have hsq : Tendsto (fun n ↦ ‖grad (uSeq n) - grad uStar‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hδ : 0 < (μ / 12) * ε := by positivity
    have hev_m : ∀ᶠ n in atTop, J uStar - (μ / 12) * ε < J (mSeq n) := by
      filter_upwards [eventually_lt_of_lt_liminf
        ((EReal.coe_lt_coe_iff.2 (sub_lt_self _ hδ)).trans_le hm_liminf)] with n hn
      exact EReal.coe_lt_coe_iff.1 hn
    filter_upwards [hev_m,
      hJ_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right (J uStar) hδ))] with n hmn hun
    have hmid := hJ_sconv.2 (mem_univ (uSeq n)) (mem_univ uStar)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hmid
    rw [smul_eq_mul, smul_eq_mul,
      show (1 / 2 : ℝ) • uSeq n + (1 / 2 : ℝ) • uStar = mSeq n from rfl,
      show grad (mSeq n) = (1 / 2 : ℝ) • grad (uSeq n) + (1 / 2 : ℝ) • grad uStar from
        hgrad_mid (uSeq n) uStar,
      hpara] at hmid
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact lt_of_mul_lt_mul_left (a := μ / 8) (by linarith) (by positivity)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

section Theorem5_2

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (WithLp 2 (ℝ × E)) ℝ]

/-- Morrey boundary-trace estimate for nodal RKHS functions vanishing at boundary collocation
points `xb : Fin (Mb + 1) → frontier Ω` (Eqs. (5.8)–(5.10), lines 1990–2001). -/
private theorem norm_frontierTrace_le_fillDistance_rpow
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hK_cont : ContinuousOn
      (fun q : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set (WithLp 2 (ℝ × E))) ×ˢ closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (ι : H →L[ℝ] W1p volume Ω (p : ℝ≥0∞))
    (hι_val : ∀ v : H,
      TauCeti.W1p.value (ι v) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (v : WithLp 2 (ℝ × E) → ℝ)) :
    ∃ C_tr : ℝ, 0 ≤ C_tr ∧ ∀ {MΩ Mb : ℕ}
      {xΩ : Fin MΩ → WithLp 2 (ℝ × E)} {xb : Fin (Mb + 1) → WithLp 2 (ℝ × E)},
      (∀ i, xΩ i ∈ closure (Ω : Set (WithLp 2 (ℝ × E)))) →
      (∀ j, xb j ∈ frontier (Ω : Set (WithLp 2 (ℝ × E)))) →
      ∀ v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb), (∀ j, v (xb j) = 0) →
        ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (ι v)‖ ≤
          C_tr * (Metric.fillDistance (Set.range xb)
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^
              ((1 - (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) / p : ℝ≥0) : ℝ) * ‖ι v‖ := by
  classical
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  let γ : ℝ≥0 := 1 - (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) / p
  let oneConst : W1p volume Ω (p : ℝ≥0∞) := TauCeti.W1p.const 1
  obtain ⟨T, hT⟩ := TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith hp hΩ hb
  let C_tr := ‖T‖ * ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb oneConst‖
  refine ⟨C_tr, by positivity, fun {MΩ Mb xΩ xb} hxΩ hxb v hv hvb ↦ ?_⟩
  have hv_cont : ContinuousOn (v : WithLp 2 (ℝ × E) → ℝ) (closure (Ω : Set (WithLp 2 (ℝ × E)))) :=
    continuousOn_closure_of_mem_nodalSubspace hK_cont (Sum.elim xΩ xb)
      (fun k ↦ Sum.casesOn k hxΩ fun j ↦ frontier_subset_closure (hxb j)) hv
  let fT : WithLp 2 (ℝ × E) → ℝ :=
    fun y ↦ if hy : y ∈ closure (Ω : Set (WithLp 2 (ℝ × E))) then T (ι v) ⟨y, hy⟩ else 0
  have hfT_cont : ContinuousOn fT (closure (Ω : Set (WithLp 2 (ℝ × E)))) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (T (ι v)).continuous using 1
    ext y
    exact dite_eq_left y.property
  have hae_Ω : fT =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (v : WithLp 2 (ℝ × E) → ℝ) := by
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
    filter_upwards [hT (ι v),
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hι_val v)] with y hyT hyV hyΩ
    dsimp only [fT]
    rw [dite_eq_left (subset_closure hyΩ), hyT hyΩ, hyV hyΩ]
  have heq_Ω : EqOn fT (v : WithLp 2 (ℝ × E) → ℝ) (Ω : Set (WithLp 2 (ℝ × E))) :=
    Measure.eqOn_open_of_ae_eq hae_Ω Ω.isOpen (hfT_cont.mono subset_closure)
      (hv_cont.mono subset_closure)
  have heq_cl : ∀ (y : WithLp 2 (ℝ × E)) (hy : y ∈ closure (Ω : Set (WithLp 2 (ℝ × E)))),
      v y = T (ι v) ⟨y, hy⟩ := by
    intro y hy
    obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hy
    have hz_cl : Tendsto (fun n ↦ (⟨z n, subset_closure (hz_mem n)⟩ :
        closure (Ω : Set (WithLp 2 (ℝ × E))))) atTop (𝓝 ⟨y, hy⟩) :=
      tendsto_subtype_rng.mpr hz_lim
    have hlim1 : Tendsto (fun n ↦ T (ι v) ⟨z n, subset_closure (hz_mem n)⟩)
        atTop (𝓝 (T (ι v) ⟨y, hy⟩)) :=
      ((T (ι v)).continuous.tendsto ⟨y, hy⟩).comp hz_cl
    have hlim2 : Tendsto (fun n ↦ v (z n)) atTop (𝓝 (v y)) :=
      (hv_cont y hy).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hz_lim (Eventually.of_forall fun n ↦ subset_closure (hz_mem n)))
    refine tendsto_nhds_unique hlim2 (hlim1.congr fun n ↦ ?_)
    have h1 := heq_Ω (hz_mem n)
    dsimp only [fT] at h1
    rwa [dite_eq_left (subset_closure (hz_mem n))] at h1
  let hbDist := Metric.fillDistance (Set.range xb) (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have hhb_nonneg : 0 ≤ hbDist := Metric.fillDistance_nonneg _ _
  have hpt_bdry : ∀ y ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))),
      |v y| ≤ ‖T‖ * hbDist ^ (γ : ℝ) * ‖ι v‖ := by
    intro y hy
    have hy_cl : y ∈ closure (Ω : Set (WithLp 2 (ℝ × E))) := frontier_subset_closure hy
    have hinf_le : Metric.infDist y (Set.range xb) ≤ hbDist :=
      Metric.le_fillDistance_of_mem (hb.closure.subset frontier_subset_closure) hy
    have hrange_ne : (Set.range xb).Nonempty := ⟨xb 0, mem_range_self 0⟩
    have hrange_comp : IsCompact (Set.range xb) := (Set.finite_range xb).isCompact
    obtain ⟨w, hw_mem, hw_dist⟩ := hrange_comp.exists_infDist_eq_dist hrange_ne y
    obtain ⟨j₀, rfl⟩ := hw_mem
    have hxj_cl : xb j₀ ∈ closure (Ω : Set (WithLp 2 (ℝ × E))) :=
      frontier_subset_closure (hxb j₀)
    have hvy : v y = (T (ι v)) ⟨y, hy_cl⟩ := heq_cl y hy_cl
    have hvxj : (0 : ℝ) = (T (ι v)) ⟨xb j₀, hxj_cl⟩ := (hvb j₀).symm.trans (heq_cl (xb j₀) hxj_cl)
    have hhold := (T (ι v)).holderWith.dist_le ⟨y, hy_cl⟩ ⟨xb j₀, hxj_cl⟩
    have hnn : (nnHolderNorm (1 - (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) / p)
        (T (ι v) : closure (Ω : Set (WithLp 2 (ℝ × E))) → ℝ) : ℝ) ≤ ‖T‖ * ‖ι v‖ := by
      have hndef := (T (ι v)).norm_def
      rw [(T (ι v)).coe_toBoundedContinuousFunction] at hndef
      linarith [hndef, norm_nonneg (T (ι v)).toBoundedContinuousFunction, T.le_opNorm (ι v)]
    have hdist_le : dist y (xb j₀) ≤ hbDist := hw_dist.symm.trans_le hinf_le
    have hrpow_dist : dist y (xb j₀) ^ (γ : ℝ) ≤ hbDist ^ (γ : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hdist_le (NNReal.coe_nonneg γ)
    calc |v y| = dist ((T (ι v)) ⟨y, hy_cl⟩) ((T (ι v)) ⟨xb j₀, hxj_cl⟩) := by
          rw [← hvy, ← hvxj, Real.dist_eq, sub_zero]
      _ ≤ (nnHolderNorm (1 - (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) / p)
            (T (ι v) : closure (Ω : Set (WithLp 2 (ℝ × E))) → ℝ) : ℝ) *
            dist (⟨y, hy_cl⟩ : closure (Ω : Set (WithLp 2 (ℝ × E)))) ⟨xb j₀, hxj_cl⟩ ^ (γ : ℝ) :=
          hhold
      _ ≤ (‖T‖ * ‖ι v‖) * hbDist ^ (γ : ℝ) :=
          mul_le_mul hnn hrpow_dist (Real.rpow_nonneg dist_nonneg _) (by positivity)
      _ = ‖T‖ * hbDist ^ (γ : ℝ) * ‖ι v‖ := by ring
  let M : ℝ := ‖T‖ * hbDist ^ (γ : ℝ) * ‖ι v‖
  have hM_nonneg : 0 ≤ M := by positivity
  let f_tr := TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (ι v)
  let one_tr := TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb oneConst
  have htr_v := TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (@ENNReal.coe_ne_top p) hΩ hb
    hv_cont (hι_val v)
  have htr_1 := TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (@ENNReal.coe_ne_top p) hΩ hb
    continuousOn_const
    (by rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const (p : ℝ≥0∞) _ (1 : ℝ))
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : (0 : ℝ) < (p : ℝ) := ENNReal.toReal_pos hp0 ENNReal.coe_ne_top
  have hae_norm : ∀ᵐ y ∂(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      ‖f_tr y‖ ≤ M * ‖one_tr y‖ := by
    filter_upwards [htr_v, htr_1, ae_restrict_mem isClosed_frontier.measurableSet]
      with y hyv hy1 hyF
    rw [hyv, hy1, Real.norm_eq_abs]
    change |v y| ≤ M * ‖(1 : ℝ)‖
    rw [norm_one, mul_one]
    exact hpt_bdry y hyF
  have hint_rpow (g : Lp ℝ (p : ℝ≥0∞)
      ((μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
      Integrable (fun y ↦ ‖g y‖ ^ (p : ℝ))
        ((μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))) := by
    have hm := (Lp.memLp g).norm_rpow hp0 ENNReal.coe_ne_top
    have hint1 := hm.integrable_norm_rpow one_ne_zero ENNReal.one_ne_top
    simp only [ENNReal.toReal_one, Real.rpow_one, ENNReal.coe_toReal] at hint1
    exact hint1.congr (Eventually.of_forall fun y ↦
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (g y)) _))
  have hae_rpow : ∀ᵐ y ∂(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      ‖f_tr y‖ ^ (p : ℝ) ≤ M ^ (p : ℝ) * ‖one_tr y‖ ^ (p : ℝ) := by
    filter_upwards [hae_norm] with y hy
    calc ‖f_tr y‖ ^ (p : ℝ)
        ≤ (M * ‖one_tr y‖) ^ (p : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hy hp_pos.le
      _ = M ^ (p : ℝ) * ‖one_tr y‖ ^ (p : ℝ) := Real.mul_rpow hM_nonneg (norm_nonneg _)
  have hint_mono := integral_mono_ae (hint_rpow f_tr) ((hint_rpow one_tr).const_mul (M ^ (p : ℝ)))
    hae_rpow
  rw [integral_const_mul] at hint_mono
  have hlp_f := Lp.integral_norm_rpow_eq_norm_rpow hp0 ENNReal.coe_ne_top f_tr
  have hlp_1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 ENNReal.coe_ne_top one_tr
  simp only [ENNReal.coe_toReal] at hlp_f hlp_1
  rw [hlp_f, hlp_1, ← Real.mul_rpow hM_nonneg (norm_nonneg _)] at hint_mono
  have hnorm_le : ‖f_tr‖ ≤ M * ‖one_tr‖ := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hint_mono
      (one_div_pos.mpr hp_pos).le
    rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (mul_nonneg hM_nonneg (norm_nonneg _)),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hr
    exact hr
  exact hnorm_le.trans_eq (by dsimp only [C_tr, M, one_tr, hbDist, γ]; ring)

private theorem exists_mem_nodalSubspace_of_discreteGammaFunctional_le_coe
    {Ω : Opens (WithLp 2 (ℝ × E))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ι : H →L[ℝ] W1p volume Ω p) {MΩ Mb : ℕ}
    {xΩ : Fin MΩ → WithLp 2 (ℝ × E)} {xb : Fin Mb → WithLp 2 (ℝ × E)}
    {J : W1p volume Ω p → ℝ} {u : W1p volume Ω p} {β : ℝ}
    (hle : discreteGammaFunctional ι xΩ xb J u ≤ (β : EReal)) :
    (∃ v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb), (∀ j, v (xb j) = 0) ∧ ι v = u) ∧
      J u ≤ β := by
  have hmem : ∃ v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb), (∀ j, v (xb j) = 0) ∧ ι v = u := by
    by_contra hnot
    rw [discreteGammaFunctional_of_not_mem ι J hnot] at hle
    exact EReal.coe_ne_top β (top_le_iff.mp hle)
  refine ⟨hmem, ?_⟩
  obtain ⟨v, hv, hvb, rfl⟩ := hmem
  rw [discreteGammaFunctional_of_mem ι J hv hvb, EReal.coe_le_coe_iff] at hle
  exact hle

/-- **Theorem 5.2, Pillar 1 (Equi-coercivity, lines 1970–2012)**:
the sequence of discrete extended functionals `{F_n}` is equi-coercive on `W^{1,p}(Ω)` when `p > d`
and `h_{n, ∂Ω} → 0`. -/
theorem isEquiCoerciveFamily_discreteGammaFunctional
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hK_cont : ContinuousOn
      (fun q : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set (WithLp 2 (ℝ × E))) ×ˢ closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (ι : H →L[ℝ] W1p volume Ω (p : ℝ≥0∞))
    (hι_val : ∀ v : H,
      TauCeti.W1p.value (ι v) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (v : WithLp 2 (ℝ × E) → ℝ))
    {MΩ Mb : ℕ → ℕ}
    {xΩ : ∀ n, Fin (MΩ n) → WithLp 2 (ℝ × E)}
    {xb : ∀ n, Fin (Mb n + 1) → WithLp 2 (ℝ × E)}
    (hxΩ : ∀ n i, xΩ n i ∈ closure (Ω : Set (WithLp 2 (ℝ × E))))
    (hxb : ∀ n j, xb n j ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (hG : ∀ n, (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))).PosDef)
    (hfillb : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xb n))
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) atTop (𝓝 0))
    {J : W1p volume Ω (p : ℝ≥0∞) → ℝ}
    (hJ_c3 : SatisfiesC3 Ω (p : ℝ≥0∞) J) :
    IsEquiCoerciveFamily (fun n ↦ discreteGammaFunctional ι (xΩ n) (xb n) J) := by
  rw [isEquiCoerciveFamily_iff]
  intro β
  obtain ⟨C, hC, hpoinc⟩ :=
    generalized_poincare_boundary_trace (@ENNReal.coe_ne_top p) hΩ hb hconn hne
  obtain ⟨C_tr, hC_tr, htr_est⟩ :=
    norm_frontierTrace_le_fillDistance_rpow hΩ hb hp hK_cont ι hι_val
  obtain ⟨α₁, α₂, hα₁, hc3⟩ := (satisfiesC3_iff).mp hJ_c3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have hd : (0 : ℝ) ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) := Nat.cast_nonneg _
    exact hd.trans_lt (NNReal.coe_lt_coe.mpr hp)
  let C₁ : ℝ := (max (β - α₂) 0 / α₁) ^ ((1 : ℝ) / (p : ℝ))
  have hgrad_bound : ∀ n u,
      discreteGammaFunctional ι (xΩ n) (xb n) J u ≤ (β : EReal) →
        ‖TauCeti.W1p.gradient u‖ ≤ C₁ := by
    intro n u hle
    have hJu := (exists_mem_nodalSubspace_of_discreteGammaFunctional_le_coe ι hle).2
    have hpow : ‖TauCeti.W1p.gradient u‖ ^ (p : ℝ) ≤ max (β - α₂) 0 / α₁ := by
      rw [le_div_iff₀ hα₁, mul_comm]
      have h1 : α₁ * ‖TauCeti.W1p.gradient u‖ ^ (p : ℝ) + α₂ ≤ J u := by simpa using hc3 u
      linarith [le_max_left (β - α₂) 0]
    calc ‖TauCeti.W1p.gradient u‖
        = (‖TauCeti.W1p.gradient u‖ ^ (p : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ C₁ := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (by positivity)
  let γ : ℝ≥0 := 1 - (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) / p
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by
    dsimp only [γ]
    rw [NNReal.coe_pos, tsub_pos_iff_lt, div_lt_one ((Nat.cast_nonneg _).trans_lt hp)]; exact hp
  have hlim_γ : Tendsto (fun n ↦
      C * C_tr * (Metric.fillDistance (Set.range (xb n))
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const hγ_pos.le).tendsto 0
    rw [Real.zero_rpow hγ_pos.ne'] at h1
    simpa using (h1.comp hfillb).const_mul (C * C_tr)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim_γ.eventually (Iio_mem_nhds hhalf))
  have htail_bound : ∀ n ≥ N₀, ∀ u,
      discreteGammaFunctional ι (xΩ n) (xb n) J u ≤ (β : EReal) →
        ‖u‖ ≤ 2 * C * C₁ := by
    intro n hn u hle
    obtain ⟨⟨v, hv, hvb, rfl⟩, _⟩ :=
      exists_mem_nodalSubspace_of_discreteGammaFunctional_le_coe ι hle
    have h1 := hpoinc (ι v)
    have h2 := hgrad_bound n (ι v) hle
    have h3 := htr_est (hxΩ n) (hxb n) v hv hvb
    have hsmall : C * C_tr * (Metric.fillDistance (Set.range (xb n))
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ) ≤ 1 / 2 := (hN₀ n hn).le
    have h4 : C * ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (ι v)‖ ≤
        (1 / 2) * ‖ι v‖ := by
      calc C * ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (ι v)‖
          ≤ C * (C_tr * (Metric.fillDistance (Set.range (xb n))
              (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ) * ‖ι v‖) :=
            mul_le_mul_of_nonneg_left h3 hC.le
        _ = (C * C_tr * (Metric.fillDistance (Set.range (xb n))
              (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ)) * ‖ι v‖ := by ring
        _ ≤ (1 / 2) * ‖ι v‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    linarith [mul_le_mul_of_nonneg_left h2 hC.le]
  have hfin_bound : ∀ n : ℕ, ∃ R_n : ℝ, ∀ u,
      discreteGammaFunctional ι (xΩ n) (xb n) J u ≤ (β : EReal) → ‖u‖ ≤ R_n := by
    intro n
    let L_lat : (Fin (MΩ n) → ℝ) →ₗ[ℝ] H :=
      { toFun := optimalRecoveryLatentRepresenter H (xΩ n) (xb n)
        map_add' z₁ z₂ := by
          simp only [optimalRecoveryLatentRepresenter_def, optimalRecoveryRepresenter_def]
          have hsum : Sum.elim (z₁ + z₂) (0 : Fin (Mb n + 1) → ℝ) =
              Sum.elim z₁ 0 + Sum.elim z₂ 0 := by ext (i | j) <;> simp
          rw [hsum, Matrix.mulVec_add, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [add_smul]
        map_smul' c z := by
          simp only [optimalRecoveryLatentRepresenter_def, optimalRecoveryRepresenter_def,
            RingHom.id_apply]
          have hsmul : Sum.elim (c • z) (0 : Fin (Mb n + 1) → ℝ) =
              c • Sum.elim z 0 := by ext (i | j) <;> simp
          rw [hsmul, Matrix.mulVec_smul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_smul] }
    let L_ι : (Fin (MΩ n) → ℝ) →ₗ[ℝ] W1p volume Ω (p : ℝ≥0∞) := ι.toLinearMap.comp L_lat
    let L_grad : (Fin (MΩ n) → ℝ) →ₗ[ℝ] Lp (WithLp 2 (ℝ × E)) (p : ℝ≥0∞)
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      TauCeti.W1p.gradientL.toLinearMap.comp L_ι
    have hker_grad : LinearMap.ker L_grad = ⊥ := by
      rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
      intro z hz
      have hgrad : TauCeti.W1p.gradient
          (ι (optimalRecoveryLatentRepresenter H (xΩ n) (xb n) z)) = 0 := by
        simpa only [L_grad, L_ι, L_lat, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.coe_coe, TauCeti.W1p.gradientL_apply] using hz
      exact eq_zero_of_gradient_latentRepresenter_eq_zero hconn hK_cont ι hι_val
        (hxΩ n) (fun j ↦ frontier_subset_closure (hxb n j)) (hG n) hgrad
    obtain ⟨c, _, hc⟩ := L_grad.exists_antilipschitzWith hker_grad
    let L_clm := L_ι.toContinuousLinearMap
    refine ⟨‖L_clm‖ * ((c : ℝ) * C₁), fun u hle ↦ ?_⟩
    obtain ⟨⟨v, hv, hvb, rfl⟩, _⟩ :=
      exists_mem_nodalSubspace_of_discreteGammaFunctional_le_coe ι hle
    have hv_eq := eq_optimalRecoveryLatentRepresenter_of_mem_nodalSubspace H (hG n) hv hvb
    let z : Fin (MΩ n) → ℝ := fun i ↦ v (xΩ n i)
    have hιv : ι v = L_clm z := by
      change ι v = ι (optimalRecoveryLatentRepresenter H (xΩ n) (xb n) z)
      exact congrArg ι hv_eq
    have hanti : ‖z‖ ≤ (c : ℝ) * ‖L_grad z‖ := by
      have hd := hc z 0
      rw [edist_zero_right, map_zero, edist_zero_right, eNorm_eq_nnNorm, eNorm_eq_nnNorm,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe] at hd
      exact_mod_cast hd
    have hLgrad_z : L_grad z = TauCeti.W1p.gradient (ι v) := by
      change TauCeti.W1p.gradientL (L_clm z) = TauCeti.W1p.gradient (ι v)
      rw [← hιv, TauCeti.W1p.gradientL_apply]
    rw [hLgrad_z] at hanti
    have hz_le : ‖z‖ ≤ (c : ℝ) * C₁ :=
      hanti.trans (mul_le_mul_of_nonneg_left (hgrad_bound n (ι v) hle) c.2)
    rw [hιv]
    exact (L_clm.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz_le (norm_nonneg _))
  choose R hR using hfin_bound
  let B : ℝ := max (2 * C * C₁)
    ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ R)
  refine isBounded_iff_forall_norm_le.2 ⟨B, fun u hu ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hu
  rcases lt_or_ge n N₀ with hlt | hge
  · exact (hR n u hn).trans
      ((Finset.le_sup' R (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))).trans (le_max_right _ _))
  · exact (htail_bound n hge u hn).trans (le_max_left _ _)

/-- **Theorem 5.2, Pillar 2 (Liminf inequality, lines 2014–2051)**:
for every weakly convergent sequence `u_n ⇀ u` in `W^{1,p}(Ω)`,
`F(u) ≤ liminf_{n → ∞} F_n(u_n)`. -/
theorem liminf_le_discreteGammaFunctional
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hK_cont : ContinuousOn
      (fun q : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set (WithLp 2 (ℝ × E))) ×ˢ closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (ι : H →L[ℝ] W1p volume Ω (p : ℝ≥0∞))
    (hι_val : ∀ v : H,
      TauCeti.W1p.value (ι v) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (v : WithLp 2 (ℝ × E) → ℝ))
    {MΩ Mb : ℕ → ℕ}
    {xΩ : ∀ n, Fin (MΩ n) → WithLp 2 (ℝ × E)}
    {xb : ∀ n, Fin (Mb n + 1) → WithLp 2 (ℝ × E)}
    (hxΩ : ∀ n i, xΩ n i ∈ closure (Ω : Set (WithLp 2 (ℝ × E))))
    (hxb : ∀ n j, xb n j ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (hG : ∀ n, (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))).PosDef)
    (hfillb : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xb n))
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) atTop (𝓝 0))
    {J : W1p volume Ω (p : ℝ≥0∞) → ℝ}
    (hJ_conv : ConvexOn ℝ univ J)
    (hJ_lsc : LowerSemicontinuous J)
    (hJ_c3 : SatisfiesC3 Ω (p : ℝ≥0∞) J)
    {u : W1p volume Ω (p : ℝ≥0∞)} {uSeq : ℕ → W1p volume Ω (p : ℝ≥0∞)}
    (hu : TendstoWeak uSeq u) :
    limitGammaFunctional Ω (p : ℝ≥0∞) J u ≤
      liminf (fun n ↦ discreteGammaFunctional ι (xΩ n) (xb n) J (uSeq n)) atTop := by
  by_cases humem : u ∈ TauCeti.w1p0Submodule volume Ω (p : ℝ≥0∞)
  · rw [limitGammaFunctional_of_mem J humem]
    calc (J u : EReal)
        ≤ liminf (fun n ↦ (J (uSeq n) : EReal)) atTop :=
          TauCeti.isWeakSeqLowerSemicontinuousOn_iff.1
            (hJ_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
              (hJ_lsc.lowerSemicontinuousOn univ))
            (mem_univ u) (fun _ ↦ mem_univ _) (tendstoWeak_iff.1 hu)
      _ ≤ liminf (fun n ↦ discreteGammaFunctional ι (xΩ n) (xb n) J (uSeq n)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n ↦
            coe_le_discreteGammaFunctional ι (xΩ n) (xb n) J (uSeq n))
  · rw [limitGammaFunctional_of_not_mem J humem, top_le_iff]
    by_contra hne_top
    have hlt_top :
        liminf (fun n ↦ discreteGammaFunctional ι (xΩ n) (xb n) J (uSeq n)) atTop < ⊤ :=
      Ne.lt_top hne_top
    obtain ⟨α, hα⟩ : ∃ α : ℝ,
        liminf (fun n ↦ discreteGammaFunctional ι (xΩ n) (xb n) J (uSeq n)) atTop <
          (α : EReal) := by
      induction hval :
          liminf (fun n ↦ discreteGammaFunctional ι (xΩ n) (xb n) J (uSeq n)) atTop with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.2 (lt_add_one r)⟩
      | top => exact False.elim (lt_irrefl ⊤ (hval ▸ hlt_top))
    have hfreq : ∃ᶠ n in atTop,
        discreteGammaFunctional ι (xΩ n) (xb n) J (uSeq n) < (α : EReal) :=
      frequently_lt_of_liminf_lt (h := hα)
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
    have hcoerc := isEquiCoerciveFamily_discreteGammaFunctional hΩ hb hconn hne hp hK_cont
      ι hι_val hxΩ hxb hG hfillb hJ_c3
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 ((isEquiCoerciveFamily_iff.1 hcoerc) α)
    obtain ⟨C_tr, _, htr_est⟩ :=
      norm_frontierTrace_le_fillDistance_rpow hΩ hb hp hK_cont ι hι_val
    let γ : ℝ≥0 := 1 - (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) / p
    have hγ_pos : (0 : ℝ) < (γ : ℝ) := by
      dsimp only [γ]
      rw [NNReal.coe_pos, tsub_pos_iff_lt,
        div_lt_one (((Nat.cast_nonneg _) : (0 : ℝ≥0) ≤ _).trans_lt hp)]
      exact hp
    have htr_tendsto : Tendsto
        (fun k ↦ ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (uSeq (φ k))‖)
        atTop (𝓝 0) := by
      have hbound : ∀ k : ℕ,
          ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (uSeq (φ k))‖ ≤
            C_tr * max B 0 * (Metric.fillDistance (Set.range (xb (φ k)))
              (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ) := by
        intro k
        have hle_α :
            discreteGammaFunctional ι (xΩ (φ k)) (xb (φ k)) J (uSeq (φ k)) ≤ (α : EReal) :=
          (hφ_lt k).le
        obtain ⟨⟨v, hv, hvb, hιv⟩, _⟩ :=
          exists_mem_nodalSubspace_of_discreteGammaFunctional_le_coe ι hle_α
        have hu_le : ‖uSeq (φ k)‖ ≤ max B 0 :=
          (hB (uSeq (φ k)) (mem_iUnion.2 ⟨φ k, hle_α⟩)).trans (le_max_left B 0)
        rw [← hιv] at hu_le ⊢
        calc ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (ι v)‖
            ≤ C_tr * (Metric.fillDistance (Set.range (xb (φ k)))
                (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ) * ‖ι v‖ :=
              htr_est (hxΩ (φ k)) (hxb (φ k)) v hv hvb
          _ ≤ C_tr * (Metric.fillDistance (Set.range (xb (φ k)))
                (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ) * max B 0 :=
              mul_le_mul_of_nonneg_left hu_le (by
                have := Metric.fillDistance_nonneg (Set.range (xb (φ k)))
                  (frontier (Ω : Set (WithLp 2 (ℝ × E))))
                positivity)
          _ = C_tr * max B 0 * (Metric.fillDistance (Set.range (xb (φ k)))
                (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ) := by ring
      have hlim_rhs : Tendsto (fun k ↦
          C_tr * max B 0 * (Metric.fillDistance (Set.range (xb (φ k)))
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ)) atTop (𝓝 0) := by
        have h1 := (Real.continuous_rpow_const hγ_pos.le).tendsto 0
        rw [Real.zero_rpow hγ_pos.ne'] at h1
        simpa using (h1.comp (hfillb.comp hφ_mono.tendsto_atTop)).const_mul (C_tr * max B 0)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim_rhs
    have htr_weak : TendstoWeak
        (fun k ↦ TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (uSeq (φ k)))
        (TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb u) :=
      TendstoWeak.clm_comp (TauCeti.W1p.frontierTrace (Ω := Ω) (@ENNReal.coe_ne_top p) hΩ hb)
        (hu.comp hφ_mono.tendsto_atTop)
    have htr_norm_zero : ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb u‖ = 0 := by
      have hle := TauCeti.norm_le_liminf_of_tendsto_toWeakSpace (tendstoWeak_iff.1 htr_weak)
      rw [htr_tendsto.liminf_eq] at hle
      exact le_antisymm hle (norm_nonneg _)
    exact humem ((TauCeti.W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero
      (@ENNReal.coe_ne_top p) hΩ hb u).2 (norm_eq_zero.mp htr_norm_zero))

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace H] in
private theorem tendsto_gradient_rpow_of_fderiv_lip
    {Ω : Opens (WithLp 2 (ℝ × E))} {R₀ M₂' q : ℝ}
    (hR₀ : (Ω : Set (WithLp 2 (ℝ × E))) ⊆ closedBall 0 R₀)
    (hM₂' : 0 ≤ M₂') (hq : 0 < q)
    {kFun : WithLp 2 (ℝ × E) → H} {v : H} {e : ℕ → H}
    (he_norm : ∀ n, ‖e n‖ ≤ ‖v‖)
    (hdk_lip : ∀ x y : WithLp 2 (ℝ × E),
      x ∈ closedBall 0 (R₀ + 1) → y ∈ closedBall 0 (R₀ + 1) →
        ‖fderiv ℝ kFun x - fderiv ℝ kFun y‖ ≤ M₂' * ‖x - y‖)
    (hw_fderiv : ∀ (w : H) (y : WithLp 2 (ℝ × E)),
      HasFDerivAt (w : WithLp 2 (ℝ × E) → ℝ) ((innerSL ℝ w).comp (fderiv ℝ kFun y)) y)
    {sup_e : ℕ → ℝ} (hsup_nonneg : ∀ n, 0 ≤ sup_e n)
    (hsup_tendsto : Tendsto sup_e atTop (𝓝 0))
    (he_unif : ∀ n : ℕ, ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), |(e n) x| ≤ sup_e n)
    (x : WithLp 2 (ℝ × E)) (hx : x ∈ (Ω : Set (WithLp 2 (ℝ × E)))) :
    Tendsto (fun n ↦ ‖_root_.gradient (e n : WithLp 2 (ℝ × E) → ℝ) x‖ ^ q) atTop (𝓝 0) := by
  have hnorm_tendsto :
      Tendsto (fun n ↦ ‖_root_.gradient (e n : WithLp 2 (ℝ × E) → ℝ) x‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    let L₂ : ℝ := ‖v‖ * M₂'
    have hL₂_nn : 0 ≤ L₂ := mul_nonneg (norm_nonneg v) hM₂'
    have hL₂_pos : 0 < L₂ + 1 := by linarith
    let t : ℝ := min (min (δ / 2) (1 / 2)) (ε / (4 * (L₂ + 1)))
    have ht_pos : 0 < t := by positivity
    have ht_lt_δ : t < δ :=
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hLt_lt : L₂ * t < ε / 2 := by
      have ht_le : t ≤ ε / (4 * (L₂ + 1)) := min_le_right _ _
      have h1 : L₂ * t ≤ (L₂ + 1) * (ε / (4 * (L₂ + 1))) :=
        mul_le_mul (by linarith) ht_le ht_pos.le (by positivity)
      have h2 : (L₂ + 1) * (ε / (4 * (L₂ + 1))) = ε / 4 := by field_simp [hL₂_pos.ne']
      linarith
    have hdiv_lim : Tendsto (fun n ↦ 2 * sup_e n / t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (hsup_tendsto.const_mul 2).mul_const t⁻¹
    filter_upwards [hdiv_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hn_div
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), TauCeti.norm_gradient_eq_norm_fderiv]
    have hop : ‖fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ 2 * sup_e n / t + L₂ * t := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (add_nonneg (div_nonneg (mul_nonneg zero_le_two (hsup_nonneg n)) ht_pos.le)
          (mul_nonneg hL₂_nn ht_pos.le)) fun w ↦ ?_
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let uDir : WithLp 2 (ℝ × E) := ‖w‖⁻¹ • w
        have hu_norm : ‖uDir‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
        let φ : WithLp 2 (ℝ × E) → ℝ := fun z ↦
          (e n) z - fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x (z - x)
        have hxR₀ : dist x 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hx)
        have ht_le_one : t ≤ 1 :=
          (min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))
        have hball_K : closedBall x t ⊆ closedBall (0 : WithLp 2 (ℝ × E)) (R₀ + 1) := fun z hz ↦ by
          rw [mem_closedBall] at hz ⊢; linarith [dist_triangle z x 0]
        have hf_z : ∀ z : WithLp 2 (ℝ × E), HasFDerivAt φ
            (fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) z -
              fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x) z := fun z ↦ by
          have hlin : HasFDerivAt (fun y ↦ fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x (y - x))
              (fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x) z :=
            ((fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x).hasFDerivAt.sub_const
              (fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x x)).congr_of_eventuallyEq
              (Eventually.of_forall fun y ↦ map_sub _ y x)
          exact ((hw_fderiv (e n) z).sub hlin).congr_fderiv (by rw [(hw_fderiv (e n) z).fderiv])
        have hφ_lip : ‖φ (x + t • uDir) - φ x‖ ≤ (L₂ * t) * ‖(x + t • uDir) - x‖ := by
          refine (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ (hf_z z).differentiableAt) (fun z hz ↦ ?_) (mem_closedBall_self ht_pos.le) ?_
          · rw [(hf_z z).fderiv, (hw_fderiv (e n) z).fderiv, (hw_fderiv (e n) x).fderiv,
              ← ContinuousLinearMap.comp_sub]
            have hz_sub : ‖z - x‖ ≤ t := by rwa [← dist_eq_norm, ← mem_closedBall]
            calc ‖(innerSL ℝ (e n)).comp (fderiv ℝ kFun z - fderiv ℝ kFun x)‖
                ≤ ‖innerSL ℝ (e n)‖ * ‖fderiv ℝ kFun z - fderiv ℝ kFun x‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖v‖ * (M₂' * ‖z - x‖) := by
                  rw [innerSL_apply_norm]
                  exact mul_le_mul (he_norm n)
                    (hdk_lip z x (hball_K hz) (Metric.mem_closedBall.mpr (by linarith)))
                    (norm_nonneg _) (norm_nonneg v)
              _ ≤ L₂ * t := by
                  dsimp only [L₂]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hz_sub hL₂_nn
          · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
        have hstep_norm : ‖(x + t • uDir) - x‖ = t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
        rw [hstep_norm, mul_assoc, ← sq] at hφ_lip
        have hx_step_Ω : x + t • uDir ∈ (Ω : Set (WithLp 2 (ℝ × E))) :=
          hball_sub (by rw [mem_ball, dist_eq_norm, hstep_norm]; exact ht_lt_δ)
        have hφ_diff : φ (x + t • uDir) - φ x =
            (e n) (x + t • uDir) - (e n) x - t * fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x uDir := by
          simp [φ, add_sub_cancel_left, map_smul, smul_eq_mul]; ring
        rw [hφ_diff, Real.norm_eq_abs] at hφ_lip
        have hex1 := he_unif n x hx
        have hex2 := he_unif n (x + t • uDir) hx_step_Ω
        have hprod_le : t * |fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x uDir| ≤
            2 * sup_e n + L₂ * t ^ 2 := by
          have habs_t : |t * fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x uDir| =
              t * |fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x uDir| := by
            rw [abs_mul, abs_of_pos ht_pos]
          have h1 := abs_sub_le (t * fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x uDir)
            ((e n) (x + t • uDir) - (e n) x) 0
          have h2 := abs_sub ((e n) (x + t • uDir)) ((e n) x)
          rw [sub_zero, sub_zero, abs_sub_comm] at h1
          linarith
        have hu_bound : |fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x uDir| ≤
            2 * sup_e n / t + L₂ * t :=
          ((le_div_iff₀' ht_pos).mpr hprod_le).trans_eq (by field_simp [ht_pos.ne'])
        have hw_eq_smul : fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x w =
            ‖w‖ * fderiv ℝ (e n : WithLp 2 (ℝ × E) → ℝ) x uDir := by
          simp [uDir, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne']
        rw [Real.norm_eq_abs, hw_eq_smul, abs_mul, abs_of_pos hw_pos, mul_comm ‖w‖]
        exact mul_le_mul_of_nonneg_right hu_bound hw_pos.le
    linarith [mem_Iio.mp hn_div]
  have hrpow := ((Real.continuous_rpow_const hq.le).tendsto 0).comp hnorm_tendsto
  rw [Real.zero_rpow hq.ne'] at hrpow
  exact hrpow.congr fun _ ↦ rfl

omit [CompleteSpace H] in
private theorem tendsto_w1p_norm_zero_of_unif_and_grad
    {Ω : Opens (WithLp 2 (ℝ × E))} (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (ι : H →L[ℝ] W1p volume Ω (p : ℝ≥0∞))
    (hι_val : ∀ w : H, TauCeti.W1p.value (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (w : WithLp 2 (ℝ × E) → ℝ))
    (hι_grad : ∀ w : H, TauCeti.W1p.gradient (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient (w : WithLp 2 (ℝ × E) → ℝ))
    {e : ℕ → H} {sup_e : ℕ → ℝ} {B_grad : ℝ}
    (hsup_nonneg : ∀ n, 0 ≤ sup_e n) (hsup_tendsto : Tendsto sup_e atTop (𝓝 0))
    (he_unif : ∀ n : ℕ, ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), |(e n) x| ≤ sup_e n)
    (hgrad_pt : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))),
      Tendsto (fun n ↦ ‖_root_.gradient (e n : WithLp 2 (ℝ × E) → ℝ) x‖ ^ (p : ℝ)) atTop (𝓝 0))
    (hgrad_bound : ∀ n, ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))),
      ‖_root_.gradient (e n : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ B_grad) :
    Tendsto (fun n ↦ ‖ι (e n)‖) atTop (𝓝 0) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : (0 : ℝ) < (p : ℝ) := ENNReal.toReal_pos hp0 ENNReal.coe_ne_top
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  let C_vol : ℝ := (measureUnivNNReal (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) : ℝ) ^
    ((p : ℝ≥0∞).toReal)⁻¹
  have hval_tendsto : Tendsto (fun n ↦ ‖TauCeti.W1p.value (ι (e n))‖) atTop (𝓝 0) := by
    have hc0 := hsup_tendsto.const_mul C_vol; rw [mul_zero] at hc0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ Lp.norm_le_of_ae_bound (hsup_nonneg n) ?_)
      hc0
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (hι_val (e n))] with x hxv hxΩ'
    rw [hxv hxΩ', Real.norm_eq_abs]; exact he_unif n x hxΩ'
  have hgrad_dom : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
      ‖‖_root_.gradient (e n : WithLp 2 (ℝ × E) → ℝ) x‖ ^ (p : ℝ)‖ ≤ B_grad ^ (p : ℝ) := fun n ↦ by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]; refine Eventually.of_forall fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hgrad_bound n x hx) hp_pos.le
  have hgrad_int_lim : Tendsto (fun n ↦ ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      ‖_root_.gradient (e n : WithLp 2 (ℝ × E) → ℝ) x‖ ^ (p : ℝ)) atTop (𝓝 0) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B_grad ^ (p : ℝ))
      (fun n ↦ ((TauCeti.measurable_gradient _).norm.pow_const (p : ℝ)).aestronglyMeasurable)
      (integrable_const _) hgrad_dom
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr (Eventually.of_forall hgrad_pt))
  have hrpow_lim : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (ι (e n))‖ ^ (p : ℝ)) atTop (𝓝 0) := by
    refine hgrad_int_lim.congr fun n ↦ ?_
    have hlp := Lp.integral_norm_rpow_eq_norm_rpow hp0 ENNReal.coe_ne_top
      (TauCeti.W1p.gradient (ι (e n)))
    simp only [ENNReal.coe_toReal] at hlp; rw [← hlp]
    exact integral_congr_ae ((hι_grad (e n)).symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := one_div_pos.mpr hp_pos
  have hgrad_tendsto : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (ι (e n))‖) atTop (𝓝 0) := by
    have hroot := ((Real.continuous_rpow_const hinv_pos.le).tendsto 0).comp hrpow_lim
    rw [Real.zero_rpow hinv_pos.ne'] at hroot
    refine hroot.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hsum0 := hval_tendsto.add hgrad_tendsto; rw [add_zero] at hsum0
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ TauCeti.W1p.norm_le_norm_value_add_norm_gradient (ι (e n))) hsum0

/-- Helper for Pillar 3: for a fixed RKHS element `v ∈ H` whose kernel section map
`y ↦ RKHS.kerFun H y 1` is `C^2`, its RKHS nodal projections `v_n` onto
`Sum.elim (xΩ n) (xb n)` converge strongly to `v` in `W^{1,p}(Ω)` as `h_{n, Ω} → 0`. -/
private theorem tendsto_nodalProj_of_contDiff_kerFun
    {Ω : Opens (WithLp 2 (ℝ × E))} (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hker_c2 : ContDiff ℝ 2 (fun y : WithLp 2 (ℝ × E) ↦ RKHS.kerFun H y 1))
    (ι : H →L[ℝ] W1p volume Ω (p : ℝ≥0∞))
    (hι_val : ∀ w : H, TauCeti.W1p.value (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (w : WithLp 2 (ℝ × E) → ℝ))
    (hι_grad : ∀ w : H, TauCeti.W1p.gradient (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient (w : WithLp 2 (ℝ × E) → ℝ))
    {MΩ Mb : ℕ → ℕ} {xΩ : ∀ n, Fin (MΩ n + 1) → WithLp 2 (ℝ × E)}
    {xb : ∀ n, Fin (Mb n + 1) → WithLp 2 (ℝ × E)}
    (hxΩ : ∀ n i, xΩ n i ∈ closure (Ω : Set (WithLp 2 (ℝ × E))))
    (hG : ∀ n, (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))).PosDef)
    (hfillΩ : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xΩ n))
      (Ω : Set (WithLp 2 (ℝ × E)))) atTop (𝓝 0)) (v : H) :
    let vSeq : ℕ → H := fun n ↦
      optimalRecoveryRepresenter (rieszDualityOp H)
        (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))
        (fun k ↦ v (Sum.elim (xΩ n) (xb n) k))
    Tendsto (fun n ↦ ι (vSeq n)) atTop (𝓝 (ι v)) := by
  intro vSeq
  let kFun : WithLp 2 (ℝ × E) → H := fun y ↦ RKHS.kerFun H y 1
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' ENNReal.coe_ne_top
  let e : ℕ → H := fun n ↦ v - vSeq n
  have hw_eq (w : H) : (w : WithLp 2 (ℝ × E) → ℝ) = fun y ↦ (innerSL ℝ w) (kFun y) := by
    ext y; rw [innerSL_apply_apply, real_inner_comm, RKHS.kerFun_inner]; simp
  have he_norm : ∀ n : ℕ, ‖e n‖ ≤ ‖v‖ := fun n ↦ by
    have hv_mem : vSeq n ∈ RKHS.nodalSubspace H (Sum.elim (xΩ n) (xb n)) := by
      dsimp only [vSeq]; rw [optimalRecoveryRepresenter_def]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      rw [rieszDualityOp_rkhs_eval]; exact RKHS.kerFun_mem_nodalSubspace _ k
    have hv_interp : ∀ k, (vSeq n) (Sum.elim (xΩ n) (xb n) k) = v (Sum.elim (xΩ n) (xb n) k) :=
      fun k ↦ by dsimp only [vSeq]; rw [← RKHS.eval_apply]; exact
        optimalRecoveryRepresenter_constraint (hG n) _ k
    have hpyth := RKHS.norm_sq_eq_add_norm_sub_sq_of_interpolates hv_mem hv_interp
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mp (by linarith [sq_nonneg ‖vSeq n‖])
  have he_node : ∀ n i, (e n) (xΩ n i) = 0 := fun n i ↦ by
    have hv_interp : (vSeq n) (xΩ n i) = v (xΩ n i) := by
      simpa only [RKHS.eval_apply, Sum.elim_inl] using optimalRecoveryRepresenter_constraint (hG n)
        (fun k ↦ v (Sum.elim (xΩ n) (xb n) k)) (Sum.inl i)
    rw [← RKHS.eval_apply, show e n = v - vSeq n from rfl, map_sub,
      RKHS.eval_apply, RKHS.eval_apply, hv_interp, sub_self]
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall (0 : WithLp 2 (ℝ × E))
  let K_ball := closedBall (0 : WithLp 2 (ℝ × E)) (R₀ + 1)
  have hK_comp : IsCompact K_ball := isCompact_closedBall _ _
  have hK_conv : Convex ℝ K_ball := convex_closedBall _ _
  have hΩ_sub : closure (Ω : Set (WithLp 2 (ℝ × E))) ⊆ K_ball := fun y hy ↦
    Metric.mem_closedBall.mpr (by
      have hle : dist y 0 ≤ R₀ :=
        isClosed_le (continuous_id.dist continuous_const) continuous_const
          |>.closure_subset_iff.mpr (fun z hz ↦ Metric.mem_closedBall.mp (hR₀ hz)) hy
      linarith)
  have hker_c1 : ContDiff ℝ 1 kFun := hker_c2.of_le one_le_two
  have hdk_c1 : ContDiff ℝ 1 (fderiv ℝ kFun) := hker_c2.fderiv_right (by norm_num)
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn
    (hker_c1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn
    (hdk_c1.continuous_fderiv one_ne_zero).continuousOn
  let M₁' := max M₁ 0; let M₂' := max M₂ 0
  have hker_lip : ∀ x y : WithLp 2 (ℝ × E), x ∈ K_ball → y ∈ K_ball →
      ‖kFun x - kFun y‖ ≤ M₁' * ‖x - y‖ := fun x y hx hy ↦
    hK_conv.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hker_c1.differentiable one_ne_zero z)
      (fun z hz ↦ (hM₁ z hz).trans (le_max_left M₁ 0)) hy hx
  have hdk_lip : ∀ x y : WithLp 2 (ℝ × E), x ∈ K_ball → y ∈ K_ball →
      ‖fderiv ℝ kFun x - fderiv ℝ kFun y‖ ≤ M₂' * ‖x - y‖ := fun x y hx hy ↦
    hK_conv.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdk_c1.differentiable one_ne_zero z)
      (fun z hz ↦ (hM₂ z hz).trans (le_max_left M₂ 0)) hy hx
  have hw_fderiv (w : H) (y : WithLp 2 (ℝ × E)) :
      HasFDerivAt (w : WithLp 2 (ℝ × E) → ℝ) ((innerSL ℝ w).comp (fderiv ℝ kFun y)) y := by
    rw [hw_eq w]
    exact (innerSL ℝ w).hasFDerivAt.comp y (hker_c1.differentiable one_ne_zero y).hasFDerivAt
  let sup_e : ℕ → ℝ := fun n ↦
    ‖v‖ * M₁' * Metric.fillDistance (Set.range (xΩ n)) (Ω : Set (WithLp 2 (ℝ × E)))
  have hsup_nonneg : ∀ n, 0 ≤ sup_e n := fun n ↦ by
    have := Metric.fillDistance_nonneg (Set.range (xΩ n)) (Ω : Set (WithLp 2 (ℝ × E))); positivity
  have hsup_tendsto : Tendsto sup_e atTop (𝓝 0) := by
    simpa [sup_e] using hfillΩ.const_mul (‖v‖ * M₁')
  have he_unif : ∀ n : ℕ, ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), |(e n) x| ≤ sup_e n := fun n x hx ↦ by
    have hinf_le : Metric.infDist x (Set.range (xΩ n)) ≤
        Metric.fillDistance (Set.range (xΩ n)) (Ω : Set (WithLp 2 (ℝ × E))) :=
      Metric.le_fillDistance_of_mem hb hx
    obtain ⟨w, ⟨i₀, rfl⟩, hw_dist⟩ :=
      (Set.finite_range (xΩ n)).isCompact.exists_infDist_eq_dist ⟨xΩ n 0, mem_range_self 0⟩ x
    have hdist_le : ‖x - xΩ n i₀‖ ≤
        Metric.fillDistance (Set.range (xΩ n)) (Ω : Set (WithLp 2 (ℝ × E))) := by
      rw [← dist_eq_norm]; exact hw_dist.symm.trans_le hinf_le
    have hlip := hker_lip x (xΩ n i₀) (hΩ_sub (subset_closure hx)) (hΩ_sub (hxΩ n i₀))
    have hrep : (e n) x = ⟪e n, kFun x - kFun (xΩ n i₀)⟫_ℝ := by
      have hk (y : WithLp 2 (ℝ × E)) : ⟪e n, kFun y⟫_ℝ = (e n) y := by
        rw [real_inner_comm, RKHS.kerFun_inner]; simp
      rw [inner_sub_right, hk x, hk (xΩ n i₀), he_node n i₀, sub_zero]
    calc |(e n) x| = |⟪e n, kFun x - kFun (xΩ n i₀)⟫_ℝ| := congrArg abs hrep
      _ ≤ ‖e n‖ * ‖kFun x - kFun (xΩ n i₀)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (M₁' * ‖x - xΩ n i₀‖) :=
          mul_le_mul (he_norm n) hlip (norm_nonneg _) (norm_nonneg v)
      _ ≤ ‖v‖ * (M₁' * Metric.fillDistance (Set.range (xΩ n)) (Ω : Set (WithLp 2 (ℝ × E)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdist_le (le_max_right M₁ 0)) (norm_nonneg v)
      _ = sup_e n := by ring
  have hgrad_bound : ∀ n, ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))),
      ‖_root_.gradient (e n : WithLp 2 (ℝ × E) → ℝ) x‖ ≤ ‖v‖ * M₁' := fun n x hx ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, (hw_fderiv (e n) x).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul (he_norm n) ((hM₁ x (hΩ_sub (subset_closure hx))).trans (le_max_left M₁ 0))
      (norm_nonneg _) (norm_nonneg v)
  have he_lim : Tendsto (fun n ↦ ‖ι (e n)‖) atTop (𝓝 0) :=
    tendsto_w1p_norm_zero_of_unif_and_grad hb ι hι_val hι_grad hsup_nonneg hsup_tendsto he_unif
      (tendsto_gradient_rpow_of_fderiv_lip hR₀ (le_max_right M₂ 0) hp_pos he_norm hdk_lip
        hw_fderiv hsup_nonneg hsup_tendsto he_unif) hgrad_bound
  exact tendsto_map_of_norm_map_sub_tendsto_zero ι.toLinearMap he_lim

/-- **Theorem 5.2, Pillar 3 (Recovery sequence, lines 2052–2109)**:
for every `u ∈ W^{1,p}(Ω)`, there exists a sequence `{u_n}` with `u_n ⇀ u` in `W^{1,p}(Ω)` and
`F_n(u_n) → F(u)`. -/
theorem exists_recovery_discreteGammaFunctional
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hK_cont : ContinuousOn
      (fun q : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set (WithLp 2 (ℝ × E))) ×ˢ closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hker_c2 : ContDiff ℝ 2 (fun y : WithLp 2 (ℝ × E) ↦ RKHS.kerFun H y 1))
    (ι : H →L[ℝ] W1p volume Ω (p : ℝ≥0∞))
    (hι_val : ∀ w : H,
      TauCeti.W1p.value (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (w : WithLp 2 (ℝ × E) → ℝ))
    (hι_grad : ∀ w : H,
      TauCeti.W1p.gradient (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        _root_.gradient (w : WithLp 2 (ℝ × E) → ℝ))
    (hCc_sub : ∀ φ : 𝓓(Ω, ℝ), ∃ w : H,
      ι w = TauCeti.W1p.ofTestFunctionₗ volume Ω (p : ℝ≥0∞) φ ∧
        ∀ x : WithLp 2 (ℝ × E), w x = φ x)
    {MΩ Mb : ℕ → ℕ}
    {xΩ : ∀ n, Fin (MΩ n + 1) → WithLp 2 (ℝ × E)}
    {xb : ∀ n, Fin (Mb n + 1) → WithLp 2 (ℝ × E)}
    (hxΩ : ∀ n i, xΩ n i ∈ closure (Ω : Set (WithLp 2 (ℝ × E))))
    (hxb : ∀ n j, xb n j ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (hG : ∀ n, (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))).PosDef)
    (hfillΩ : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xΩ n))
      (Ω : Set (WithLp 2 (ℝ × E)))) atTop (𝓝 0))
    (hfillb : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xb n))
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) atTop (𝓝 0))
    {J : W1p volume Ω (p : ℝ≥0∞) → ℝ}
    (hJ_conv : ConvexOn ℝ univ J)
    (hJ_lsc : LowerSemicontinuous J)
    (hJ_c3 : SatisfiesC3 Ω (p : ℝ≥0∞) J)
    (hJ_c4 : SatisfiesC4 Ω (p : ℝ≥0∞) J)
    (u : W1p volume Ω (p : ℝ≥0∞)) :
    ∃ uSeq : ℕ → W1p volume Ω (p : ℝ≥0∞),
      TendstoWeak uSeq u ∧
        Tendsto (fun n ↦ discreteGammaFunctional ι (xΩ n) (xb n) J (uSeq n)) atTop
          (𝓝 (limitGammaFunctional Ω (p : ℝ≥0∞) J u)) := by
  classical
  by_cases humem : u ∈ TauCeti.w1p0Submodule volume Ω (p : ℝ≥0∞)
  · have hcl : u ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ω (p : ℝ≥0∞))) := by
      rwa [← TauCeti.coe_w1p0Submodule]
    have hex_φ : ∀ k : ℕ, ∃ φ : 𝓓(Ω, ℝ),
        dist (TauCeti.W1p.ofTestFunctionₗ volume Ω (p : ℝ≥0∞) φ) u < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp hcl (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨φ, by rwa [dist_comm]⟩
    choose φ hφ_dist using hex_φ
    choose w hw_ι hw_eval using fun k ↦ hCc_sub (φ k)
    have hw_bdry : ∀ k n j, (w k) (xb n j) = 0 := by
      intro k n j
      rw [hw_eval k]
      have hnot_Ω : xb n j ∉ (Ω : Set (WithLp 2 (ℝ × E))) := by
        have hfr := hxb n j
        rw [Ω.isOpen.frontier_eq] at hfr
        exact hfr.2
      exact image_eq_zero_of_notMem_tsupport fun hts ↦ hnot_Ω ((φ k).tsupport_subset hts)
    let vProj : ℕ → ℕ → H := fun k n ↦
      optimalRecoveryRepresenter (rieszDualityOp H)
        (fun m ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) m))
        (fun m ↦ (w k) (Sum.elim (xΩ n) (xb n) m))
    have hvProj_mem : ∀ k n, vProj k n ∈ rkhsNodalSubspace H (Sum.elim (xΩ n) (xb n)) := by
      intro k n
      rw [mem_rkhsNodalSubspace_iff]
      dsimp only [vProj]
      rw [optimalRecoveryRepresenter_def]
      refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_
      rw [rieszDualityOp_rkhs_eval]
      exact RKHS.kerFun_mem_nodalSubspace _ m
    have hvProj_bdry : ∀ k n j, (vProj k n) (xb n j) = 0 := by
      intro k n j
      have hc := optimalRecoveryRepresenter_constraint (hG n)
        (fun m ↦ (w k) (Sum.elim (xΩ n) (xb n) m)) (Sum.inr j)
      simp only [RKHS.eval_apply, Sum.elim_inr] at hc
      exact hc.trans (hw_bdry k n j)
    have hvProj_lim : ∀ k : ℕ, Tendsto (fun n ↦ ι (vProj k n)) atTop (𝓝 (ι (w k))) := fun k ↦
      tendsto_nodalProj_of_contDiff_kerFun hb hker_c2 ι hι_val hι_grad hxΩ hG hfillΩ (w k)
    have hex_M : ∀ k : ℕ, ∃ M_k : ℕ, ∀ n ≥ M_k,
        dist (ι (vProj k n)) (ι (w k)) < 1 / ((k : ℝ) + 1) := fun k ↦
      eventually_atTop.1
        ((Metric.tendsto_nhds.mp (hvProj_lim k)) (1 / ((k : ℝ) + 1)) (by positivity))
    choose M hM using hex_M
    let N : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
    have hN_mono : StrictMono N :=
      strictMono_nat_of_lt_succ fun k ↦ (Nat.lt_succ_self (N k)).trans_le (le_max_left _ _)
    have hMN : ∀ k, M k ≤ N k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
    let idx : ℕ → ℕ := Nat.rec 0 fun n prev ↦ if N (prev + 1) ≤ n + 1 then prev + 1 else prev
    have hidx_succ (m : ℕ) :
        idx (m + 1) = if N (idx m + 1) ≤ m + 1 then idx m + 1 else idx m := rfl
    have hidx_mono : Monotone idx :=
      monotone_nat_of_le_succ fun n ↦ by rw [hidx_succ]; split_ifs <;> omega
    have hidx_inv : ∀ n, idx n = 0 ∨ N (idx n) ≤ n := fun n ↦ by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [hidx_succ]; split_ifs with h
        · exact Or.inr h
        · exact ih.imp id fun hle ↦ hle.trans (Nat.le_succ n)
    have hidx_id : ∀ K, K ≤ idx (N K) := fun K ↦ by
      induction K with
      | zero => exact Nat.zero_le _
      | succ K ih =>
        have hlt_K : N K < N (K + 1) := hN_mono (Nat.lt_add_one K)
        have hpred : N K ≤ N (K + 1) - 1 := by omega
        have hstep : idx (N (K + 1)) = idx ((N (K + 1) - 1) + 1) :=
          congrArg idx (show N (K + 1) = (N (K + 1) - 1) + 1 by omega)
        have hle_prev : K ≤ idx (N (K + 1) - 1) := ih.trans (hidx_mono hpred)
        rw [hstep, hidx_succ]
        rcases eq_or_lt_of_le hle_prev with hEq | hLt
        · rw [← hEq]; exact (ite_eq_left (show N (K + 1) ≤ N (K + 1) - 1 + 1 by omega)).ge
        · split_ifs <;> omega
    have hidx_atTop : Tendsto idx atTop atTop :=
      tendsto_atTop_atTop.mpr fun K ↦ ⟨N K, fun n hn ↦ (hidx_id K).trans (hidx_mono hn)⟩
    have hidx_le : ∀ n ≥ N 0, M (idx n) ≤ n := fun n hn ↦
      (hMN (idx n)).trans ((hidx_inv n).elim (fun h0 ↦ by simpa [h0] using hn) id)
    have hu_strong : Tendsto (fun n ↦ ι (vProj (idx n) n)) atTop (𝓝 u) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
      obtain ⟨N_idx, hN_idx⟩ := eventually_atTop.1 (hidx_atTop (eventually_ge_atTop K))
      rw [eventually_atTop]
      refine ⟨max (N 0) N_idx, fun n hn ↦ ?_⟩
      have hk_le : M (idx n) ≤ n := hidx_le n ((le_max_left _ _).trans hn)
      have hK_le : K ≤ idx n := hN_idx n ((le_max_right _ _).trans hn)
      generalize idx n = m at hk_le hK_le ⊢
      have hd1 := hM m n hk_le
      have hd2 : dist (ι (w m)) u < 1 / ((m : ℝ) + 1) := by rw [hw_ι m]; exact hφ_dist m
      have h2_div : 2 / ((m : ℝ) + 1) < ε := by
        have hpos_den : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos_den]
        have hK_eps : 2 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
        have hK_cast : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hK_le
        nlinarith only [hε, hK_eps, hK_cast]
      have hsum_div : 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by ring
      have htri := dist_triangle (ι (vProj m n)) (ι (w m)) u
      linarith only [hd1, hd2, h2_div, hsum_div, htri]
    refine ⟨fun n ↦ ι (vProj (idx n) n), TendstoWeak.of_tendsto hu_strong, ?_⟩
    rw [limitGammaFunctional_of_mem J humem]
    have hJ_lim := EReal.tendsto_coe.2 ((satisfiesC4_iff.mp hJ_c4) u _ hu_strong)
    exact hJ_lim.congr fun n ↦
      (discreteGammaFunctional_of_mem ι J (hvProj_mem (idx n) n) (hvProj_bdry (idx n) n)).symm
  · refine ⟨fun _ ↦ u, tendstoWeak_const u, ?_⟩
    rw [limitGammaFunctional_of_not_mem J humem]
    have hliminf := liminf_le_discreteGammaFunctional hΩ hb hconn hne hp hK_cont ι hι_val
      hxΩ hxb hG hfillb hJ_conv hJ_lsc hJ_c3 (tendstoWeak_const u)
    rw [limitGammaFunctional_of_not_mem J humem] at hliminf
    exact tendsto_of_le_liminf_of_limsup_le hliminf le_top

/-- **Theorem 5.2, part 1 (Weak $\Gamma$-convergence, lines 1915–1921)**:
under Conditions `C.2`–`C.4`, `p > d`, `C_c^∞(Ω) ⊂ H`, `K ∈ C^2`, and vanishing interior/boundary
fill distances `h_{n, Ω} → 0`, `h_{n, ∂Ω} → 0`, the discrete functionals `F_n` $\Gamma$-converge
weakly to `F` on `W^{1,p}(Ω)`. -/
theorem tendstoGammaWeak_discreteGammaFunctional
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hK_cont : ContinuousOn
      (fun q : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set (WithLp 2 (ℝ × E))) ×ˢ closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hker_c2 : ContDiff ℝ 2 (fun y : WithLp 2 (ℝ × E) ↦ RKHS.kerFun H y 1))
    (ι : H →L[ℝ] W1p volume Ω (p : ℝ≥0∞))
    (hι_val : ∀ w : H, TauCeti.W1p.value (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (w : WithLp 2 (ℝ × E) → ℝ))
    (hι_grad : ∀ w : H, TauCeti.W1p.gradient (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient (w : WithLp 2 (ℝ × E) → ℝ))
    (hCc_sub : ∀ φ : 𝓓(Ω, ℝ), ∃ w : H,
      ι w = TauCeti.W1p.ofTestFunctionₗ volume Ω (p : ℝ≥0∞) φ ∧ ∀ x : WithLp 2 (ℝ × E), w x = φ x)
    {MΩ Mb : ℕ → ℕ} {xΩ : ∀ n, Fin (MΩ n + 1) → WithLp 2 (ℝ × E)}
    {xb : ∀ n, Fin (Mb n + 1) → WithLp 2 (ℝ × E)}
    (hxΩ : ∀ n i, xΩ n i ∈ closure (Ω : Set (WithLp 2 (ℝ × E))))
    (hxb : ∀ n j, xb n j ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (hG : ∀ n, (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))).PosDef)
    (hfillΩ : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xΩ n))
      (Ω : Set (WithLp 2 (ℝ × E)))) atTop (𝓝 0))
    (hfillb : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xb n))
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) atTop (𝓝 0))
    {J : W1p volume Ω (p : ℝ≥0∞) → ℝ} (hJ_conv : ConvexOn ℝ univ J)
    (hJ_c3 : SatisfiesC3 Ω (p : ℝ≥0∞) J) (hJ_c4 : SatisfiesC4 Ω (p : ℝ≥0∞) J) :
    TendstoGammaWeak (fun n ↦ discreteGammaFunctional ι (xΩ n) (xb n) J)
      (limitGammaFunctional Ω (p : ℝ≥0∞) J) := by
  have hJ_lsc : LowerSemicontinuous J := (satisfiesC4_iff_continuous.mp hJ_c4).lowerSemicontinuous
  rw [tendstoGammaWeak_iff]
  exact ⟨fun u uSeq hu ↦ liminf_le_discreteGammaFunctional hΩ hb hconn hne hp hK_cont ι hι_val
      hxΩ hxb hG hfillb hJ_conv hJ_lsc hJ_c3 hu,
    fun u ↦ exists_recovery_discreteGammaFunctional hΩ hb hconn hne hp hK_cont hker_c2 ι
      hι_val hι_grad hCc_sub hxΩ hxb hG hfillΩ hfillb hJ_conv hJ_lsc hJ_c3 hJ_c4 u⟩

/-- **Theorem 5.2, part 2 (Weak convergence of optimal recovery minimizers in `W^{1,p}(Ω)`,
lines 1921–1922)**:
under `p > d`, strict convexity of `J`, and Conditions `C.3`–`C.4`, the continuous problem has a
unique minimizer `u_star ∈ W^{1,p}_0(Ω)`, and every sequence `u_M_star` of global minimizers of
`discreteGammaFunctional` converges weakly to `u_star` in `W^{1,p}(Ω)` with
`J(u_M_star n) → J(u_star)`. -/
theorem tendstoWeak_discreteGammaFunctional_minimizer
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hK_cont : ContinuousOn
      (fun q : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set (WithLp 2 (ℝ × E))) ×ˢ closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hker_c2 : ContDiff ℝ 2 (fun y : WithLp 2 (ℝ × E) ↦ RKHS.kerFun H y 1))
    (ι : H →L[ℝ] W1p volume Ω (p : ℝ≥0∞))
    (hι_val : ∀ w : H,
      TauCeti.W1p.value (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (w : WithLp 2 (ℝ × E) → ℝ))
    (hι_grad : ∀ w : H,
      TauCeti.W1p.gradient (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        _root_.gradient (w : WithLp 2 (ℝ × E) → ℝ))
    (hCc_sub : ∀ φ : 𝓓(Ω, ℝ), ∃ w : H,
      ι w = TauCeti.W1p.ofTestFunctionₗ volume Ω (p : ℝ≥0∞) φ ∧
        ∀ x : WithLp 2 (ℝ × E), w x = φ x)
    {MΩ Mb : ℕ → ℕ} {xΩ : ∀ n, Fin (MΩ n + 1) → WithLp 2 (ℝ × E)}
    {xb : ∀ n, Fin (Mb n + 1) → WithLp 2 (ℝ × E)}
    (hxΩ : ∀ n i, xΩ n i ∈ closure (Ω : Set (WithLp 2 (ℝ × E))))
    (hxb : ∀ n j, xb n j ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (hG : ∀ n, (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))).PosDef)
    (hfillΩ : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xΩ n))
      (Ω : Set (WithLp 2 (ℝ × E)))) atTop (𝓝 0))
    (hfillb : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xb n))
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) atTop (𝓝 0))
    {J : W1p volume Ω (p : ℝ≥0∞) → ℝ}
    (hJ_strict : StrictConvexOn ℝ univ J)
    (hJ_c3 : SatisfiesC3 Ω (p : ℝ≥0∞) J) (hJ_c4 : SatisfiesC4 Ω (p : ℝ≥0∞) J) :
    ∃! u_star : W1p volume Ω (p : ℝ≥0∞),
      u_star ∈ TauCeti.w1p0Submodule volume Ω (p : ℝ≥0∞) ∧
        IsMinOn J (TauCeti.w1p0Submodule volume Ω (p : ℝ≥0∞) : Set (W1p volume Ω (p : ℝ≥0∞)))
          u_star ∧
        ∀ u_M_star : ℕ → W1p volume Ω (p : ℝ≥0∞),
          (∀ n, IsMinOn (discreteGammaFunctional ι (xΩ n) (xb n) J) univ (u_M_star n)) →
            TendstoWeak u_M_star u_star ∧
              Tendsto (fun n ↦ J (u_M_star n)) atTop (𝓝 (J u_star)) := by
  have hd_ge_one : (1 : ℝ≥0) ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) := by
    have hfin : Module.finrank ℝ (WithLp 2 (ℝ × E)) = 1 + Module.finrank ℝ E := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ (WithLp 2 (ℝ × E)))
  have hp_gt_one : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hd_ge_one.trans_lt hp
  have hJ_cont : Continuous J := satisfiesC4_iff_continuous.mp hJ_c4
  have hJ_strict0 := hJ_strict.subset (subset_univ _)
    (TauCeti.w1p0Submodule volume Ω (p : ℝ≥0∞)).convex
  obtain ⟨u_star, ⟨hu_mem0, hu_min0⟩, hu_uniq0⟩ :=
    existsUnique_variational_minimizer hp_gt_one ENNReal.coe_ne_top hΩ hb hconn hne
      hJ_strict0 hJ_cont.continuousOn.lowerSemicontinuousOn hJ_c3
  have hF_min : IsMinOn (limitGammaFunctional Ω (p : ℝ≥0∞) J) univ u_star := fun y _ ↦ by
    change limitGammaFunctional Ω (p : ℝ≥0∞) J u_star ≤ limitGammaFunctional Ω (p : ℝ≥0∞) J y
    rw [limitGammaFunctional_of_mem J hu_mem0]
    by_cases hy : y ∈ TauCeti.w1p0Submodule volume Ω (p : ℝ≥0∞)
    · rw [limitGammaFunctional_of_mem J hy, EReal.coe_le_coe_iff]; exact hu_min0 hy
    · rw [limitGammaFunctional_of_not_mem J hy]; exact le_top
  have hF_uniq : ∀ y, IsMinOn (limitGammaFunctional Ω (p : ℝ≥0∞) J) univ y → y = u_star :=
    fun y hy_min ↦ by
      have hy_mem0 : y ∈ TauCeti.w1p0Submodule volume Ω (p : ℝ≥0∞) := by
        by_contra hnot
        have hle : limitGammaFunctional Ω (p : ℝ≥0∞) J y ≤
            limitGammaFunctional Ω (p : ℝ≥0∞) J u_star := hy_min (mem_univ u_star)
        rw [limitGammaFunctional_of_not_mem J hnot, limitGammaFunctional_of_mem J hu_mem0] at hle
        exact EReal.coe_ne_top _ (top_le_iff.mp hle)
      refine hu_uniq0 y ⟨hy_mem0, fun z hz ↦ ?_⟩
      have hle : limitGammaFunctional Ω (p : ℝ≥0∞) J y ≤
          limitGammaFunctional Ω (p : ℝ≥0∞) J z := hy_min (mem_univ z)
      rwa [limitGammaFunctional_of_mem J hy_mem0, limitGammaFunctional_of_mem J hz,
        EReal.coe_le_coe_iff] at hle
  have hcoerc := isEquiCoerciveFamily_discreteGammaFunctional hΩ hb hconn hne hp hK_cont
    ι hι_val hxΩ hxb hG hfillb hJ_c3
  have hgamma := tendstoGammaWeak_discreteGammaFunctional hΩ hb hconn hne hp hK_cont hker_c2
    ι hι_val hι_grad hCc_sub hxΩ hxb hG hfillΩ hfillb hJ_strict.convexOn hJ_c3 hJ_c4
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (W1p volume Ω (p : ℝ≥0∞))) :=
    TauCeti.W1p.surjective_inclusionInDoubleDual hp_gt_one ENNReal.coe_ne_top
  refine ⟨u_star, ⟨hu_mem0, hu_min0, fun u_M_star hu_M_min ↦ ?_⟩,
    fun y ⟨hy_mem0, hy_min0, _⟩ ↦ hu_uniq0 y ⟨hy_mem0, hy_min0⟩⟩
  have hweak : TendstoWeak u_M_star u_star :=
    hgamma.tendstoWeak_of_isMinOn hrefl hcoerc hF_min hF_uniq hu_M_min
  refine ⟨hweak, ?_⟩
  have hFn_eq : ∀ n,
      discreteGammaFunctional ι (xΩ n) (xb n) J (u_M_star n) = (J (u_M_star n) : EReal) :=
    fun n ↦ by
      let v0 := optimalRecoveryLatentRepresenter H (xΩ n) (xb n) 0
      have hv0_feas : discreteGammaFunctional ι (xΩ n) (xb n) J (ι v0) = (J (ι v0) : EReal) :=
        discreteGammaFunctional_of_mem ι J
          (optimalRecoveryLatentRepresenter_mem_rkhsNodalSubspace H (xΩ n) (xb n) 0)
          (optimalRecoveryLatentRepresenter_apply_inr H (hG n) 0)
      have hle : discreteGammaFunctional ι (xΩ n) (xb n) J (u_M_star n) ≤ (J (ι v0) : EReal) :=
        hv0_feas ▸ hu_M_min n (mem_univ (ι v0))
      obtain ⟨⟨v, hv, hvb, hιv⟩, _⟩ :=
        exists_mem_nodalSubspace_of_discreteGammaFunctional_le_coe ι hle
      rw [← hιv, discreteGammaFunctional_of_mem ι J hv hvb]
  obtain ⟨hgamma_liminf, hgamma_rec⟩ := tendstoGammaWeak_iff.1 hgamma
  obtain ⟨w_rec, -, hw_lim⟩ := hgamma_rec u_star
  rw [limitGammaFunctional_of_mem J hu_mem0] at hw_lim
  have hliminf := hgamma_liminf u_star u_M_star hweak
  rw [limitGammaFunctional_of_mem J hu_mem0] at hliminf
  have hlimsup : limsup (fun n ↦ discreteGammaFunctional ι (xΩ n) (xb n) J (u_M_star n)) atTop ≤
      (J u_star : EReal) :=
    (limsup_le_limsup (Eventually.of_forall fun n ↦ hu_M_min n (mem_univ (w_rec n)))).trans_eq
      hw_lim.limsup_eq
  exact EReal.tendsto_coe.1 ((tendsto_of_le_liminf_of_limsup_le hliminf hlimsup).congr hFn_eq)

private lemma norm_affineComb_sq_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x y : F) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have h1 := norm_add_sq_real (a • x) (b • y); have h2 := norm_sub_sq_real x y
  rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at h1
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq] at h1 ⊢; linear_combination h1 + a * (1 - a) * h2

private lemma half_affine_sq_lt {vu vv gu gv dv dg a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < dv + dg) :
    (1 / 2 : ℝ) * ((a * vu + b * vv - a * b * dv) + (a * gu + b * gv - a * b * dg)) <
      a * ((1 / 2 : ℝ) * (vu + gu)) + b * ((1 / 2 : ℝ) * (vv + gv)) := by
  linarith [mul_pos (mul_pos ha hb) hd]

private lemma half_affine_sq_le {vu vv dv a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ dv) :
    (1 / 2 : ℝ) * (a * vu + b * vv - a * b * dv) ≤
      a * ((1 / 2 : ℝ) * vu) + b * ((1 / 2 : ℝ) * vv) := by
  linarith [mul_nonneg (mul_nonneg ha hb) hd]

private lemma lp_midpoint_sq_eq {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 2)
    (x y : Lp F q ν) :
    ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
  subst hq
  rw [norm_affineComb_sq_eq _ _ (a := 1 / 2) (b := 1 / 2) (by norm_num)]; ring

private theorem tendsto_of_grad_norm_tendsto_zero
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hK_cont : ContinuousOn
      (fun q : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set (WithLp 2 (ℝ × E))) ×ˢ closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (ι : H →L[ℝ] W1p volume Ω (p : ℝ≥0∞))
    (hι_val : ∀ w : H, TauCeti.W1p.value (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (w : WithLp 2 (ℝ × E) → ℝ))
    {MΩ Mb : ℕ → ℕ} {xΩ : ∀ n, Fin (MΩ n + 1) → WithLp 2 (ℝ × E)}
    {xb : ∀ n, Fin (Mb n + 1) → WithLp 2 (ℝ × E)}
    (hxΩ : ∀ n i, xΩ n i ∈ closure (Ω : Set (WithLp 2 (ℝ × E))))
    (hxb : ∀ n j, xb n j ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (hG : ∀ n, (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))).PosDef)
    (hfillb : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xb n))
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) atTop (𝓝 0))
    {J : W1p volume Ω (p : ℝ≥0∞) → ℝ} (hJ_c3 : SatisfiesC3 Ω (p : ℝ≥0∞) J)
    {u_star : W1p volume Ω (p : ℝ≥0∞)}
    (hu_mem0 : u_star ∈ TauCeti.w1p0Submodule volume Ω (p : ℝ≥0∞))
    {u_M_star : ℕ → W1p volume Ω (p : ℝ≥0∞)}
    (hu_M_min : ∀ n, IsMinOn (discreteGammaFunctional ι (xΩ n) (xb n) J) univ (u_M_star n))
    (hJ_lim : Tendsto (fun n ↦ J (u_M_star n)) atTop (𝓝 (J u_star)))
    (hgrad_lim : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (u_M_star n - u_star)‖) atTop (𝓝 0)) :
    Tendsto u_M_star atTop (𝓝 u_star) := by
  have hcoerc := isEquiCoerciveFamily_discreteGammaFunctional hΩ hb hconn hne hp hK_cont
    ι hι_val hxΩ hxb hG hfillb hJ_c3
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
    ((isEquiCoerciveFamily_iff.1 hcoerc) (J u_star + 1))
  obtain ⟨C_tr, _, htr_est⟩ := norm_frontierTrace_le_fillDistance_rpow hΩ hb hp hK_cont ι hι_val
  let γ : ℝ≥0 := 1 - (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) / p
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by
    rw [NNReal.coe_pos, tsub_pos_iff_lt, div_lt_one ((Nat.cast_nonneg _).trans_lt hp)]; exact hp
  have htr_lim : Tendsto
      (fun n ↦ ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (u_M_star n - u_star)‖)
      atTop (𝓝 0) := by
    have htr_u0 : TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb u_star = 0 :=
      (TauCeti.W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero _ hΩ hb u_star).1 hu_mem0
    have hlim_rhs : Tendsto (fun n ↦ C_tr * max B 0 *
        (Metric.fillDistance (Set.range (xb n)) (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^
          (γ : ℝ)) atTop (𝓝 0) := by
      have h1 := (Real.continuous_rpow_const hγ_pos.le).tendsto 0
      rw [Real.zero_rpow hγ_pos.ne'] at h1
      simpa using (h1.comp hfillb).const_mul (C_tr * max B 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hJ_lim.eventually (Iio_mem_nhds (lt_add_one (J u_star)))] with n hnJ
    rw [(TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb).map_sub, htr_u0, sub_zero]
    let v0 := optimalRecoveryLatentRepresenter H (xΩ n) (xb n) 0
    have hv0_feas : discreteGammaFunctional ι (xΩ n) (xb n) J (ι v0) = (J (ι v0) : EReal) :=
      discreteGammaFunctional_of_mem ι J
        (optimalRecoveryLatentRepresenter_mem_rkhsNodalSubspace H (xΩ n) (xb n) 0)
        (optimalRecoveryLatentRepresenter_apply_inr H (hG n) 0)
    have hfin_n : discreteGammaFunctional ι (xΩ n) (xb n) J (u_M_star n) ≤ (J (ι v0) : EReal) := by
      have h1 := hu_M_min n (mem_univ (ι v0))
      change discreteGammaFunctional ι (xΩ n) (xb n) J (u_M_star n) ≤
        discreteGammaFunctional ι (xΩ n) (xb n) J (ι v0) at h1
      rwa [hv0_feas] at h1
    obtain ⟨⟨v, hv, hvb, hιv⟩, _⟩ :=
      exists_mem_nodalSubspace_of_discreteGammaFunctional_le_coe ι hfin_n
    have hFn_le : discreteGammaFunctional ι (xΩ n) (xb n) J (u_M_star n) ≤
        ((J u_star + 1 : ℝ) : EReal) := by
      rw [← hιv, discreteGammaFunctional_of_mem ι J hv hvb, hιv]
      exact EReal.coe_le_coe_iff.mpr hnJ.le
    have hu_le : ‖u_M_star n‖ ≤ max B 0 :=
      (hB (u_M_star n) (mem_iUnion.2 ⟨n, hFn_le⟩)).trans (le_max_left B 0)
    rw [← hιv] at hu_le ⊢
    calc ‖TauCeti.W1p.frontierTrace (@ENNReal.coe_ne_top p) hΩ hb (ι v)‖
        ≤ C_tr * (Metric.fillDistance (Set.range (xb n))
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ) * ‖ι v‖ :=
          htr_est (hxΩ n) (hxb n) v hv hvb
      _ ≤ C_tr * (Metric.fillDistance (Set.range (xb n))
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ) * max B 0 :=
          mul_le_mul_of_nonneg_left hu_le (by
            have := Metric.fillDistance_nonneg (Set.range (xb n))
              (frontier (Ω : Set (WithLp 2 (ℝ × E)))); positivity)
      _ = C_tr * max B 0 * (Metric.fillDistance (Set.range (xb n))
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))) ^ (γ : ℝ) := by ring
  obtain ⟨C_p, _, hpoinc⟩ :=
    generalized_poincare_boundary_trace (@ENNReal.coe_ne_top p) hΩ hb hconn hne
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hpoinc (u_M_star n - u_star))
    (by simpa using (hgrad_lim.add htr_lim).const_mul C_p)

private lemma tendsto_w1p_grad_zero_of_sconv {Ω : Opens (WithLp 2 (ℝ × E))}
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p = 2)
    {J : W1p volume Ω (p : ℝ≥0∞) → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hJ_strict : StrictConvexOn ℝ univ J) (hJ_c4 : SatisfiesC4 Ω (p : ℝ≥0∞) J)
    (hJ_grad_sconv : ConvexOn ℝ univ
      (fun u : W1p volume Ω (p : ℝ≥0∞) ↦ J u - (μ / 2) * ‖TauCeti.W1p.gradient u‖ ^ 2))
    {uSeq : ℕ → W1p volume Ω (p : ℝ≥0∞)} {uStar : W1p volume Ω (p : ℝ≥0∞)}
    (hu_weak : TendstoWeak uSeq uStar)
    (hJ_lim : Tendsto (fun n ↦ J (uSeq n)) atTop (𝓝 (J uStar))) :
    Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (uSeq n - uStar)‖) atTop (𝓝 0) :=
  (tendsto_grad_norm_zero_of_midpoint_sconv (W1p volume Ω (p : ℝ≥0∞))
    (Lp (WithLp 2 (ℝ × E)) (p : ℝ≥0∞) (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    TauCeti.W1p.gradient
    (fun u v ↦ by simp only [← TauCeti.W1p.gradientL_apply, map_add, map_smul])
    (lp_midpoint_sq_eq (by subst hp; norm_num)) hμ hJ_strict.convexOn
    (satisfiesC4_iff_continuous.mp hJ_c4).lowerSemicontinuous hJ_grad_sconv
    (tendstoWeak_iff.1 hu_weak) hJ_lim).congr
    fun _ ↦ by rw [TauCeti.W1p.gradient_sub]

private theorem tendsto_discreteGammaFunctional_minimizer_h1_aux
    [Subsingleton E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    (hK_cont : ContinuousOn
      (fun q : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set (WithLp 2 (ℝ × E))) ×ˢ closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hker_c2 : ContDiff ℝ 2 (fun y : WithLp 2 (ℝ × E) ↦ RKHS.kerFun H y 1))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = ((2 : ℝ≥0) : ℝ≥0∞)) (ι : H →L[ℝ] W1p volume Ω q)
    (hι_val : ∀ w : H, TauCeti.W1p.value (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (w : WithLp 2 (ℝ × E) → ℝ))
    (hι_grad : ∀ w : H, TauCeti.W1p.gradient (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient (w : WithLp 2 (ℝ × E) → ℝ))
    (hCc_sub : ∀ φ : 𝓓(Ω, ℝ), ∃ w : H,
      ι w = TauCeti.W1p.ofTestFunctionₗ volume Ω q φ ∧ ∀ x : WithLp 2 (ℝ × E), w x = φ x)
    {MΩ Mb : ℕ → ℕ} {xΩ : ∀ n, Fin (MΩ n + 1) → WithLp 2 (ℝ × E)}
    {xb : ∀ n, Fin (Mb n + 1) → WithLp 2 (ℝ × E)}
    (hxΩ : ∀ n i, xΩ n i ∈ closure (Ω : Set (WithLp 2 (ℝ × E))))
    (hxb : ∀ n j, xb n j ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (hG : ∀ n, (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))).PosDef)
    (hfillΩ : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xΩ n))
      (Ω : Set (WithLp 2 (ℝ × E)))) atTop (𝓝 0))
    (hfillb : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xb n))
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) atTop (𝓝 0))
    {J : W1p volume Ω q → ℝ} {μ : ℝ} (hμ : 0 < μ) (hJ_strict : StrictConvexOn ℝ univ J)
    (hJ_grad_sconv : ConvexOn ℝ univ
      (fun u : W1p volume Ω q ↦ J u - (μ / 2) * ‖TauCeti.W1p.gradient u‖ ^ 2))
    (hJ_c3 : SatisfiesC3 Ω q J) (hJ_c4 : SatisfiesC4 Ω q J) :
    ∃! u_star : W1p volume Ω q,
      u_star ∈ TauCeti.w1p0Submodule volume Ω q ∧
        IsMinOn J (TauCeti.w1p0Submodule volume Ω q : Set (W1p volume Ω q)) u_star ∧
        ∀ u_M_star : ℕ → W1p volume Ω q,
          (∀ n, IsMinOn (discreteGammaFunctional ι (xΩ n) (xb n) J) univ (u_M_star n)) →
            Tendsto u_M_star atTop (𝓝 u_star) := by
  subst hq
  have hp2 : (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < (2 : ℝ≥0) := by
    have hfin : Module.finrank ℝ (WithLp 2 (ℝ × E)) = 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod, Module.finrank_self,
        Module.finrank_zero_of_subsingleton, add_zero]
    rw [hfin]; norm_num
  obtain ⟨u_star, ⟨hu_mem0, hu_min0, hu_weak_all⟩, _⟩ :=
    tendstoWeak_discreteGammaFunctional_minimizer (p := 2) hΩ hb hconn hne hp2 hK_cont hker_c2
      ι hι_val hι_grad hCc_sub hxΩ hxb hG hfillΩ hfillb hJ_strict hJ_c3 hJ_c4
  refine ⟨u_star, ⟨hu_mem0, hu_min0, fun u_M_star hu_M_min ↦ ?_⟩, fun y ⟨hy0, hymin, _⟩ ↦
    eq_of_strictConvexOn_isMinOn (TauCeti.w1p0Submodule volume Ω _).convex hJ_strict
      hy0 hu_mem0 hymin hu_min0⟩
  obtain ⟨hu_weak, hJ_lim⟩ := hu_weak_all u_M_star hu_M_min
  exact tendsto_of_grad_norm_tendsto_zero hΩ hb hconn hne hp2 hK_cont ι hι_val hxΩ hxb hG
    hfillb hJ_c3 hu_mem0 hu_M_min hJ_lim
    (tendsto_w1p_grad_zero_of_sconv rfl hμ hJ_strict hJ_c4 hJ_grad_sconv hu_weak hJ_lim)

/-- **Theorem 5.2, part 3 (Strong convergence in `H^1(Ω)` at `p = 2`, line 1922)**:
when `p = 2` on a 1D domain (`[Subsingleton E]`, so `d = 1 < 2 = p` holds) and `J` is `μ`-strongly
convex in the gradient (`0 < μ` and `u ↦ J u - (μ / 2) * ‖∇u‖²` is convex on `H^1(Ω)`), every
sequence `u_M_star` of discrete minimizers converges strongly in `H^1(Ω)` to `u_star`. -/
theorem tendsto_discreteGammaFunctional_minimizer_h1
    [Subsingleton E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    (hK_cont : ContinuousOn
      (fun q : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set (WithLp 2 (ℝ × E))) ×ˢ closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hker_c2 : ContDiff ℝ 2 (fun y : WithLp 2 (ℝ × E) ↦ RKHS.kerFun H y 1))
    (ι : H →L[ℝ] W1p volume Ω 2)
    (hι_val : ∀ w : H, TauCeti.W1p.value (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (w : WithLp 2 (ℝ × E) → ℝ))
    (hι_grad : ∀ w : H, TauCeti.W1p.gradient (ι w) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient (w : WithLp 2 (ℝ × E) → ℝ))
    (hCc_sub : ∀ φ : 𝓓(Ω, ℝ), ∃ w : H,
      ι w = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ ∧ ∀ x : WithLp 2 (ℝ × E), w x = φ x)
    {MΩ Mb : ℕ → ℕ} {xΩ : ∀ n, Fin (MΩ n + 1) → WithLp 2 (ℝ × E)}
    {xb : ∀ n, Fin (Mb n + 1) → WithLp 2 (ℝ × E)}
    (hxΩ : ∀ n i, xΩ n i ∈ closure (Ω : Set (WithLp 2 (ℝ × E))))
    (hxb : ∀ n j, xb n j ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (hG : ∀ n, (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim (xΩ n) (xb n) k))).PosDef)
    (hfillΩ : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xΩ n))
      (Ω : Set (WithLp 2 (ℝ × E)))) atTop (𝓝 0))
    (hfillb : Tendsto (fun n ↦ Metric.fillDistance (Set.range (xb n))
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) atTop (𝓝 0))
    {J : W1p volume Ω 2 → ℝ} {μ : ℝ} (hμ : 0 < μ) (hJ_strict : StrictConvexOn ℝ univ J)
    (hJ_grad_sconv : ConvexOn ℝ univ
      (fun u : W1p volume Ω 2 ↦ J u - (μ / 2) * ‖TauCeti.W1p.gradient u‖ ^ 2))
    (hJ_c3 : SatisfiesC3 Ω 2 J) (hJ_c4 : SatisfiesC4 Ω 2 J) :
    ∃! u_star : W1p volume Ω 2,
      u_star ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
        IsMinOn J (TauCeti.w1p0Submodule volume Ω 2 : Set (W1p volume Ω 2)) u_star ∧
        ∀ u_M_star : ℕ → W1p volume Ω 2,
          (∀ n, IsMinOn (discreteGammaFunctional ι (xΩ n) (xb n) J) univ (u_M_star n)) →
            Tendsto u_M_star atTop (𝓝 u_star) := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact tendsto_discreteGammaFunctional_minimizer_h1_aux hΩ hb hconn hne hK_cont hker_c2
    (by norm_num) ι hι_val hι_grad hCc_sub hxΩ hxb hG hfillΩ hfillb
    hμ hJ_strict hJ_grad_sconv hJ_c3 hJ_c4

/-- Concrete unconditional non-vacuity witness for the energy hypotheses of `Theorem 5.1` and
`Theorem 5.2`: the canonical Helmholtz/Dirichlet functional `J(u) = (1 / 2) * ‖u‖²` on `H^1(Ω)`
simultaneously satisfies `StrictConvexOn ℝ univ J`, `SatisfiesC3 Ω 2 J`, `SatisfiesC4 Ω 2 J`, and
gradient `1`-strong convexity `ConvexOn ℝ univ (fun u ↦ J u - (1 / 2) * ‖∇u‖²)`. -/
theorem helmholtzW1pEnergy_satisfies_hypotheses (Ω : Opens (WithLp 2 (ℝ × E))) :
    let J : W1p volume Ω 2 → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    StrictConvexOn ℝ univ J ∧
      ConvexOn ℝ univ (fun u : W1p volume Ω 2 ↦ J u - (1 / 2) * ‖TauCeti.W1p.gradient u‖ ^ 2) ∧
      SatisfiesC3 Ω 2 J ∧
      SatisfiesC4 Ω 2 J := by
  intro J
  refine ⟨⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩,
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩, ?_, ?_⟩
  · dsimp only [J, smul_eq_mul]
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have hv_comb : TauCeti.W1p.value (a • u + b • v) =
        a • TauCeti.W1p.value u + b • TauCeti.W1p.value v := by
      simp only [← TauCeti.W1p.valueL_apply, map_add, map_smul]
    have hg_comb : TauCeti.W1p.gradient (a • u + b • v) =
        a • TauCeti.W1p.gradient u + b • TauCeti.W1p.gradient v := by
      simp only [← TauCeti.W1p.gradientL_apply, map_add, map_smul]
    rw [hv_comb, hg_comb, norm_affineComb_sq_eq _ _ hab, norm_affineComb_sq_eq _ _ hab]
    have hv_sub : TauCeti.W1p.value (u - v) =
        TauCeti.W1p.value u - TauCeti.W1p.value v := by
      simp only [← TauCeti.W1p.valueL_apply, map_sub]
    have hg_sub : TauCeti.W1p.gradient (u - v) =
        TauCeti.W1p.gradient u - TauCeti.W1p.gradient v := TauCeti.W1p.gradient_sub u v
    have hdiff_pos : 0 < ‖TauCeti.W1p.value u - TauCeti.W1p.value v‖ ^ 2 +
        ‖TauCeti.W1p.gradient u - TauCeti.W1p.gradient v‖ ^ 2 := by
      rw [← hv_sub, ← hg_sub, ← TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
    exact half_affine_sq_lt ha hb hdiff_pos
  · have hval_eq (w : W1p volume Ω 2) :
        J w - (1 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2 = (1 / 2) * ‖TauCeti.W1p.value w‖ ^ 2 := by
      dsimp only [J]; rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; ring
    simp only [hval_eq, smul_eq_mul]
    have hv_comb : TauCeti.W1p.value (a • u + b • v) =
        a • TauCeti.W1p.value u + b • TauCeti.W1p.value v := by
      simp only [← TauCeti.W1p.valueL_apply, map_add, map_smul]
    rw [hv_comb, norm_affineComb_sq_eq _ _ hab]
    exact half_affine_sq_le ha hb (sq_nonneg _)
  · rw [satisfiesC3_iff]
    refine ⟨1 / 2, 0, by norm_num, fun u ↦ ?_⟩
    dsimp only [J]
    rw [ENNReal.toReal_ofNat, Real.rpow_two, add_zero,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have hv_nn : 0 ≤ ‖TauCeti.W1p.value u‖ ^ 2 := sq_nonneg _
    let vu : ℝ := ‖TauCeti.W1p.value u‖ ^ 2
    let gu : ℝ := ‖TauCeti.W1p.gradient u‖ ^ 2
    change (1 / 2 : ℝ) * gu ≤ (1 / 2 : ℝ) * (vu + gu)
    change 0 ≤ vu at hv_nn; linarith only [hv_nn]
  · rw [satisfiesC4_iff_continuous]; exact continuous_const.mul (continuous_norm.pow 2)

end Theorem5_2

end Papers.arxiv_2609_30049
