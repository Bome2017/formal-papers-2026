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

public import Papers.arxiv_2601_00151.PolicyEvaluationMDP

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Projected Bellman Contraction and Gram Matrix Spectrum

Formalizes Proposition 2 (`comp_contr`, $L^2(\pi_S)$ contraction of $\Pi T^\gamma$), feature Gram
matrix positive definiteness, minimum-eigenvalue lower bound, and unique projected fixed-point
parameterization from Section 2.3 of `arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 2.3
  (`\label{lin_app_proj}`, `\label{comp_contr}`).

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Section 2.3: Linear Function Approximation and Contraction (`comp_contr`) -/

section ProjectedBellmanContraction

private lemma sq_integral_le_integral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  let c := ∫ x, g x ∂μ
  have hle : ∫ x, (2 * c * g x - c ^ 2) ∂μ ≤ ∫ x, g x ^ 2 ∂μ :=
    integral_mono ((hg.const_mul (2 * c)).sub (integrable_const (c ^ 2))) hg2
      fun x ↦ by nlinarith [sq_nonneg (g x - c)]
  rw [integral_sub (hg.const_mul (2 * c)) (integrable_const (c ^ 2)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hle
  change 2 * c * c - c ^ 2 ≤ ∫ x, g x ^ 2 ∂μ at hle; linarith

theorem statTransKernel_comp_compProd_eq {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsFiniteMeasure π] {γ : Kernel S U}
    (hcons : IsStationaryPolicyConsistent π γ) :
    statTransKernel π ∘ₘ ((statStateMarginal π) ⊗ₘ γ) = statStateMarginal π := by
  obtain ⟨hcons1, hcons2⟩ := isStationaryPolicyConsistent_iff.mp hcons
  rw [← hcons1, statTransKernel_def, statStateActionMarginal_def]
  have hX : AEMeasurable (fun z : S × S × ℝ × U ↦ (z.2.1, z.2.2.2)) π :=
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).aemeasurable
  have hY : AEMeasurable (fun z : S × S × ℝ × U ↦ z.1) π := measurable_fst.aemeasurable
  rw [condDistrib_comp_map hX hY, ← statNextStateMarginal_def, hcons2]

theorem ae_abs_statStageCost_le {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    (hcons : IsStationaryPolicyConsistent π γ) {M : ℝ} (hM : ∀ᵐ z ∂π, |z.2.2.1| ≤ M) :
    0 ≤ M ∧ ∀ᵐ s ∂(statStateMarginal π), ∀ᵐ u ∂(γ s), |statStageCost π s u| ≤ M := by
  have : (ae π).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero π)
  obtain ⟨z₀, hz₀⟩ := hM.exists
  refine ⟨(abs_nonneg _).trans hz₀, ?_⟩
  let X : S × S × ℝ × U → S × U := fun z ↦ (z.2.1, z.2.2.2)
  let Y : S × S × ℝ × U → ℝ := fun z ↦ z.2.2.1
  have hX : Measurable X := (measurable_fst.comp measurable_snd).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hY : Measurable Y := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hmap : ∀ᵐ p ∂(π.map fun z ↦ (X z, Y z)), |p.2| ≤ M := by
    have hset : MeasurableSet {p : (S × U) × ℝ | |p.2| ≤ M} :=
      measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
    rw [ae_map_iff (hX.prodMk hY).aemeasurable hset]; exact hM
  rw [← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
    ← statStateActionMarginal_def, (isStationaryPolicyConsistent_iff.mp hcons).1] at hmap
  filter_upwards [Measure.ae_ae_of_ae_compProd (Measure.ae_ae_of_ae_compProd hmap)] with s hs
  filter_upwards [hs] with u hu
  rw [statStageCost_def]; exact abs_integral_le_of_ae_le hu

theorem memLp_two_transOp {S U : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] [MeasurableSpace U] {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π]
    {γ : Kernel S U} [IsMarkovKernel γ] (hcons : IsStationaryPolicyConsistent π γ)
    {h : S → ℝ} (hh : MemLp h 2 (statStateMarginal π)) :
    MemLp (fun s ↦ ∫ u, (∫ s₁, h s₁ ∂(statTransKernel π (s, u))) ∂(γ s)) 2
      (statStateMarginal π) ∧
      ∫ s, (∫ u, (∫ s₁, h s₁ ∂(statTransKernel π (s, u))) ∂(γ s)) ^ 2 ∂(statStateMarginal π) ≤
        ∫ s, h s ^ 2 ∂(statStateMarginal π) := by
  have hinv := statTransKernel_comp_compProd_eq hcons
  have hh_int : Integrable h (statTransKernel π ∘ₘ ((statStateMarginal π) ⊗ₘ γ)) := by
    rw [hinv]; exact hh.integrable one_le_two
  have hh2_int : Integrable (fun s₁ ↦ h s₁ ^ 2)
      (statTransKernel π ∘ₘ ((statStateMarginal π) ⊗ₘ γ)) := by rw [hinv]; exact hh.integrable_sq
  let g₁ : S × U → ℝ := fun su ↦ ∫ s₁, h s₁ ∂(statTransKernel π su)
  have hg₁_aesm : AEStronglyMeasurable g₁ ((statStateMarginal π) ⊗ₘ γ) := by
    have hae : AEStronglyMeasurable h
        ((statTransKernel π ∘ₖ Kernel.const Unit ((statStateMarginal π) ⊗ₘ γ)) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]; exact hh_int.1
    exact hae.integral_kernel_comp
  have hg₁_sq_le_ae : ∀ᵐ su ∂((statStateMarginal π) ⊗ₘ γ),
      g₁ su ^ 2 ≤ ∫ s₁, h s₁ ^ 2 ∂(statTransKernel π su) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hh_int,
      Measure.ae_integrable_of_integrable_comp hh2_int] with su h1 h2
    exact sq_integral_le_integral_sq h1 h2
  have hint_h2_comp : Integrable (fun su ↦ ∫ s₁, h s₁ ^ 2 ∂(statTransKernel π su))
      ((statStateMarginal π) ⊗ₘ γ) := by
    have hcomp : Integrable (fun s₁ ↦ h s₁ ^ 2)
        ((statTransKernel π ∘ₖ Kernel.const Unit ((statStateMarginal π) ⊗ₘ γ)) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    exact hcomp.integral_comp
  have hg₁_L2 : MemLp g₁ 2 ((statStateMarginal π) ⊗ₘ γ) := by
    rw [memLp_two_iff_integrable_sq hg₁_aesm]
    refine Integrable.mono' hint_h2_comp (hg₁_aesm.pow 2) ?_
    filter_upwards [hg₁_sq_le_ae] with su hsu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsu
  have hg₁_sq_int_le :
      ∫ su, g₁ su ^ 2 ∂((statStateMarginal π) ⊗ₘ γ) ≤ ∫ s, h s ^ 2 ∂(statStateMarginal π) := by
    refine (integral_mono_ae hg₁_L2.integrable_sq hint_h2_comp hg₁_sq_le_ae).trans_eq ?_
    have hcomp : Integrable (fun s₁ ↦ h s₁ ^ 2)
        ((statTransKernel π ∘ₖ Kernel.const Unit ((statStateMarginal π) ⊗ₘ γ)) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    have heq := ProbabilityTheory.Kernel.integral_comp hcomp
    simpa only [Kernel.const_apply, ← Measure.comp_eq_comp_const_apply, hinv] using heq.symm
  let g₂ : S → ℝ := fun s ↦ ∫ u, g₁ (s, u) ∂(γ s)
  have hg₁_cp : Integrable g₁
      ((Kernel.const Unit (statStateMarginal π) ⊗ₖ Kernel.prodMkLeft Unit γ) ()) :=
    hg₁_L2.integrable one_le_two
  have hg₁2_cp : Integrable (fun su ↦ g₁ su ^ 2)
      ((Kernel.const Unit (statStateMarginal π) ⊗ₖ Kernel.prodMkLeft Unit γ) ()) :=
    hg₁_L2.integrable_sq
  have hg₂_aesm : AEStronglyMeasurable g₂ (statStateMarginal π) := hg₁_cp.1.integral_kernel_compProd
  have hg₂_sq_le_ae : ∀ᵐ s ∂(statStateMarginal π), g₂ s ^ 2 ≤ ∫ u, g₁ (s, u) ^ 2 ∂(γ s) := by
    filter_upwards [hg₁_cp.ae_of_compProd, hg₁2_cp.ae_of_compProd] with s h1 h2
    exact sq_integral_le_integral_sq h1 h2
  have hg₂_L2 : MemLp g₂ 2 (statStateMarginal π) := by
    rw [memLp_two_iff_integrable_sq hg₂_aesm]
    refine Integrable.mono' hg₁2_cp.integral_compProd (hg₂_aesm.pow 2) ?_
    filter_upwards [hg₂_sq_le_ae] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hs
  refine ⟨hg₂_L2, (integral_mono_ae hg₂_L2.integrable_sq hg₁2_cp.integral_compProd
    hg₂_sq_le_ae).trans ?_⟩
  have hcp_eq : ∫ x, ∫ y, g₁ (x, y) ^ 2 ∂(Kernel.prodMkLeft Unit γ) ((), x) ∂(statStateMarginal π) =
      ∫ su, g₁ su ^ 2 ∂((statStateMarginal π) ⊗ₘ γ) := by
    rw [Measure.integral_compProd hg₁_L2.integrable_sq]; rfl
  rw [hcp_eq]; exact hg₁_sq_int_le

theorem policyBellmanFun_stat_ae_eq_decomp {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ)
    {h : S → ℝ} (hh : MemLp h 2 (statStateMarginal π)) :
    policyBellmanFun (statStageCost π) (statTransKernel π) γ β h =ᵐ[statStateMarginal π]
      fun s ↦ (∫ u, statStageCost π s u ∂(γ s)) +
        β * ∫ u, (∫ s₁, h s₁ ∂(statTransKernel π (s, u))) ∂(γ s) := by
  obtain ⟨M, hM⟩ := hc_bdd
  obtain ⟨_, hae_c⟩ := ae_abs_statStageCost_le hcons hM
  have hh_int : Integrable h (statTransKernel π ∘ₘ ((statStateMarginal π) ⊗ₘ γ)) := by
    rw [statTransKernel_comp_compProd_eq hcons]; exact hh.integrable one_le_two
  have hg₁_cp : Integrable (fun su ↦ ∫ s₁, h s₁ ∂(statTransKernel π su))
      ((Kernel.const Unit (statStateMarginal π) ⊗ₖ Kernel.prodMkLeft Unit γ) ()) := by
    have hcomp : Integrable h
        ((statTransKernel π ∘ₖ Kernel.const Unit ((statStateMarginal π) ⊗ₘ γ)) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    exact hcomp.integral_comp
  filter_upwards [hae_c, hg₁_cp.ae_of_compProd] with s hcs hg₁s
  have hcs_int : Integrable (statStageCost π s) (γ s) :=
    Integrable.mono' (integrable_const M)
      ((stronglyMeasurable_statStageCost π).comp_measurable
        measurable_prodMk_left).aestronglyMeasurable
      (hcs.mono fun u hu ↦ by rwa [Real.norm_eq_abs])
  have hg₁s' : Integrable (fun u ↦ ∫ s₁, h s₁ ∂(statTransKernel π (s, u))) (γ s) := hg₁s
  rw [policyBellmanFun_apply, integral_add hcs_int (hg₁s'.const_mul β), integral_const_mul]

/-- Square-integrability of `policyBellmanFun (statStageCost π) (statTransKernel π) γ β f` in
$L^2(\pi_S)$ whenever $f \in L^2(\pi_S)$ and the cost coordinate is $\pi$-a.e. bounded. -/
theorem memLp_policyBellmanFun_stat {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ)
    {f : S → ℝ} (hf : MemLp f 2 (statStateMarginal π)) :
    MemLp (policyBellmanFun (statStageCost π) (statTransKernel π) γ β f) 2
      (statStateMarginal π) := by
  obtain ⟨M, hM⟩ := hc_bdd
  obtain ⟨_, hae_c⟩ := ae_abs_statStageCost_le hcons hM
  have hcBar_L2 : MemLp (fun s ↦ ∫ u, statStageCost π s u ∂(γ s)) 2 (statStateMarginal π) := by
    refine MemLp.of_bound
      (stronglyMeasurable_statStageCost π).integral_kernel_prod_right.aestronglyMeasurable M ?_
    filter_upwards [hae_c] with s hs; rw [Real.norm_eq_abs]; exact abs_integral_le_of_ae_le hs
  exact (hcBar_L2.add ((memLp_two_transOp hcons hf).1.const_mul β)).ae_eq
    (policyBellmanFun_stat_ae_eq_decomp hcons ⟨M, hM⟩ β hf).symm

/-- Policy Bellman operator $T^\gamma : L^2(\pi_S) \to L^2(\pi_S)$ for the stationary regime
Markov decision process. -/
noncomputable def statPolicyBellmanLp {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ)
    (f : Lp ℝ 2 (statStateMarginal π)) : Lp ℝ 2 (statStateMarginal π) :=
  (memLp_policyBellmanFun_stat hcons hc_bdd β (Lp.memLp f)).toLp
    (policyBellmanFun (statStageCost π) (statTransKernel π) γ β f)

theorem statPolicyBellmanLp_coeFn {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ)
    (f : Lp ℝ 2 (statStateMarginal π)) :
    ⇑(statPolicyBellmanLp hcons hc_bdd β f) =ᵐ[statStateMarginal π]
      policyBellmanFun (statStageCost π) (statTransKernel π) γ β f :=
  (memLp_policyBellmanFun_stat hcons hc_bdd β (Lp.memLp f)).coeFn_toLp

/-- Non-expansiveness / $\beta$-Lipschitz continuity of the stationary policy Bellman operator
`statPolicyBellmanLp` on $L^2(\pi_S)$. -/
theorem norm_statPolicyBellmanLp_sub_le {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) {β : ℝ} (hβ₀ : 0 ≤ β)
    (f g : Lp ℝ 2 (statStateMarginal π)) :
    ‖statPolicyBellmanLp hcons hc_bdd β f - statPolicyBellmanLp hcons hc_bdd β g‖ ≤
      β * ‖f - g‖ := by
  have hinv := statTransKernel_comp_compProd_eq hcons
  have hf_int : Integrable f (statTransKernel π ∘ₘ ((statStateMarginal π) ⊗ₘ γ)) := by
    rw [hinv]; exact (Lp.memLp f).integrable one_le_two
  have hg_int : Integrable g (statTransKernel π ∘ₘ ((statStateMarginal π) ⊗ₘ γ)) := by
    rw [hinv]; exact (Lp.memLp g).integrable one_le_two
  have hfg_ae_su : ∀ᵐ su ∂((statStateMarginal π) ⊗ₘ γ),
      ∫ s₁, (f s₁ - g s₁) ∂(statTransKernel π su) =
        ∫ s₁, f s₁ ∂(statTransKernel π su) - ∫ s₁, g s₁ ∂(statTransKernel π su) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hf_int,
      Measure.ae_integrable_of_integrable_comp hg_int] with su h1 h2
    exact integral_sub h1 h2
  have hg₁f_cp : Integrable (fun su ↦ ∫ s₁, f s₁ ∂(statTransKernel π su))
      ((Kernel.const Unit (statStateMarginal π) ⊗ₖ Kernel.prodMkLeft Unit γ) ()) := by
    have hcomp : Integrable f
        ((statTransKernel π ∘ₖ Kernel.const Unit ((statStateMarginal π) ⊗ₘ γ)) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    exact hcomp.integral_comp
  have hg₁g_cp : Integrable (fun su ↦ ∫ s₁, g s₁ ∂(statTransKernel π su))
      ((Kernel.const Unit (statStateMarginal π) ⊗ₖ Kernel.prodMkLeft Unit γ) ()) := by
    have hcomp : Integrable g
        ((statTransKernel π ∘ₖ Kernel.const Unit ((statStateMarginal π) ⊗ₘ γ)) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    exact hcomp.integral_comp
  have hdiff_ae : ⇑(statPolicyBellmanLp hcons hc_bdd β f -
      statPolicyBellmanLp hcons hc_bdd β g) =ᵐ[statStateMarginal π]
      fun s ↦ β * ∫ u, (∫ s₁, (f s₁ - g s₁) ∂(statTransKernel π (s, u))) ∂(γ s) := by
    filter_upwards [Lp.coeFn_sub (statPolicyBellmanLp hcons hc_bdd β f)
        (statPolicyBellmanLp hcons hc_bdd β g),
      statPolicyBellmanLp_coeFn hcons hc_bdd β f, statPolicyBellmanLp_coeFn hcons hc_bdd β g,
      policyBellmanFun_stat_ae_eq_decomp hcons hc_bdd β (Lp.memLp f),
      policyBellmanFun_stat_ae_eq_decomp hcons hc_bdd β (Lp.memLp g),
      Measure.ae_ae_of_ae_compProd hfg_ae_su, hg₁f_cp.ae_of_compProd,
      hg₁g_cp.ae_of_compProd] with s hsub hcf hcg hdf hdg hsu hf_u hg_u
    rw [Pi.sub_apply] at hsub
    rw [hsub, hcf, hcg, hdf, hdg]
    have hf_u' : Integrable (fun u ↦ ∫ s₁, f s₁ ∂(statTransKernel π (s, u))) (γ s) := hf_u
    have hg_u' : Integrable (fun u ↦ ∫ s₁, g s₁ ∂(statTransKernel π (s, u))) (γ s) := hg_u
    rw [integral_congr_ae hsu, integral_sub hf_u' hg_u']; ring
  have hsq_lhs : ‖statPolicyBellmanLp hcons hc_bdd β f -
      statPolicyBellmanLp hcons hc_bdd β g‖ ^ 2 ≤ (β * ‖f - g‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hint_eq : (∫ s, ⟪(statPolicyBellmanLp hcons hc_bdd β f -
          statPolicyBellmanLp hcons hc_bdd β g) s,
        (statPolicyBellmanLp hcons hc_bdd β f -
          statPolicyBellmanLp hcons hc_bdd β g) s⟫ ∂(statStateMarginal π)) =
        β ^ 2 * ∫ s, (∫ u, (∫ s₁, (f s₁ - g s₁) ∂(statTransKernel π (s, u))) ∂(γ s)) ^ 2
          ∂(statStateMarginal π) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hdiff_ae.mono fun s hs ↦ ?_)
      dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hs]; ring
    rw [hint_eq, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    refine (memLp_two_transOp hcons ((Lp.memLp f).sub (Lp.memLp g))).2.trans_eq ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((Lp.coeFn_sub f g).mono fun s hs ↦ ?_)
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hs, Pi.sub_apply]
  nlinarith [norm_nonneg (statPolicyBellmanLp hcons hc_bdd β f -
    statPolicyBellmanLp hcons hc_bdd β g), mul_nonneg hβ₀ (norm_nonneg (f - g))]

/-- Projected policy Bellman operator $\Pi T^\gamma : L^2(\pi_S) \to L^2(\pi_S)$ onto the linear
feature subspace. -/
noncomputable def projectedPolicyBellmanLp {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ)
    (f : Lp ℝ 2 (statStateMarginal π)) : Lp ℝ 2 (statStateMarginal π) :=
  featureProj (statStateMarginal π) hφ (statPolicyBellmanLp hcons hc_bdd β f)

theorem projectedPolicyBellmanLp_def {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ) :
    projectedPolicyBellmanLp hφ hcons hc_bdd β =
      fun f ↦ featureProj (statStateMarginal π) hφ (statPolicyBellmanLp hcons hc_bdd β f) := by rfl

@[simp]
theorem projectedPolicyBellmanLp_apply {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) (β : ℝ)
    (f : Lp ℝ 2 (statStateMarginal π)) :
    projectedPolicyBellmanLp hφ hcons hc_bdd β f =
      featureProj (statStateMarginal π) hφ (statPolicyBellmanLp hcons hc_bdd β f) := by rfl

/-- **Proposition 2 (`\label{comp_contr}`)**: the projected policy Bellman operator $\Pi T^\gamma$
is a $\beta$-contraction on $L^2(\pi_S)$ and admits a unique fixed point in $L^2(\pi_S)$. -/
theorem comp_contr {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (projectedPolicyBellmanLp hφ hcons hc_bdd β) ∧
      ∃! VStar : Lp ℝ 2 (statStateMarginal π),
        projectedPolicyBellmanLp hφ hcons hc_bdd β VStar = VStar := by
  have hcontr : ContractingWith ⟨β, hβ₀⟩ (projectedPolicyBellmanLp hφ hcons hc_bdd β) := by
    refine ⟨hβ₁, (lipschitzWith_iff_norm_sub_le).mpr fun f g ↦ ?_⟩
    rw [projectedPolicyBellmanLp_apply, projectedPolicyBellmanLp_apply, ← map_sub, featureProj_def]
    exact ((featureSubspace (statStateMarginal π) hφ).norm_starProjection_apply_le _).trans
      (norm_statPolicyBellmanLp_sub_le hcons hc_bdd hβ₀ f g)
  exact ⟨hcontr, hcontr.fixedPoint _, hcontr.fixedPoint_isFixedPt,
    fun V hV ↦ hcontr.fixedPoint_unique hV⟩

end ProjectedBellmanContraction

/-! ### Gram Matrix Positive Definiteness, Spectral Bound, and Unique Parameterization -/

section GramMatrixProperties

/-- Symmetry (`IsHermitian`) of the feature Gram matrix
$\Sigma_\mu = \int \Phi\Phi^\intercal\,d\mu$. -/
theorem isHermitian_featureGramMatrix {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (φ : Fin d → X → ℝ) : (featureGramMatrix μ φ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, featureGramMatrix_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Inner-product identity
$\langle \theta_1, \Sigma_\mu \theta_2 \rangle = \langle [\theta_1^\intercal
\Phi]_{L^2(\mu)}, [\theta_2^\intercal \Phi]_{L^2(\mu)} \rangle_{L^2(\mu)}$. -/
theorem inner_featureGramMatrix_eq_inner_featureToLp {X : Type*} [MeasurableSpace X] {d : ℕ}
    {μ : Measure X} [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪θ₁, (featureGramMatrix μ φ).toEuclideanLin θ₂⟫ =
      ⟪featureToLp μ hφ θ₁, featureToLp μ hφ θ₂⟫ := by
  have hφ' := isUnitBoundedBasis_iff.mp hφ
  have hint_ij : ∀ i j : Fin d, Integrable (fun x ↦ φ i x * φ j x) μ := fun i j ↦
    Integrable.mono' (integrable_const 1) ((hφ'.1 i).mul (hφ'.1 j)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hφ'.2 i x) (hφ'.2 j x) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  rw [L2.inner_def]
  have hcoe : (fun x ↦ ⟪(featureToLp μ hφ θ₁) x, (featureToLp μ hφ θ₂) x⟫) =ᵐ[μ]
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (θ₁.ofLp i * θ₂.ofLp j) * (φ i x * φ j x) := by
    filter_upwards [(memLp_two_linearApprox hφ θ₁).coeFn_toLp,
      (memLp_two_linearApprox hφ θ₂).coeFn_toLp] with x hx₁ hx₂
    rw [featureToLp_apply, featureToLp_apply, hx₁, hx₂, RCLike.inner_apply, conj_trivial,
      linearApprox_apply, linearApprox_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, featureVec_ofLp, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae hcoe, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint_ij i j).const_mul _]
  have hrhs : (∑ i : Fin d, ∫ x, ∑ j : Fin d, (θ₁.ofLp i * θ₂.ofLp j) * (φ i x * φ j x) ∂μ) =
      ∑ i : Fin d, ∑ j : Fin d, (θ₁.ofLp i * θ₂.ofLp j) * ∫ x, φ i x * φ j x ∂μ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_ij i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hrhs, inner_toEuclideanLin_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [featureGramMatrix_apply]

/-- Under $L^2(\mu)$-independence (`IsBasisL2Independent`), the linear embedding `featureToLp` is
injective. -/
theorem featureToLp_injective {X : Type*} [MeasurableSpace X] {d : ℕ}
    {μ : Measure X} [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent μ φ) : Function.Injective (featureToLp μ hφ) := by
  rw [injective_iff_map_eq_zero]
  intro θ hθ
  have hGram : (featureGramMatrix μ φ).toEuclideanLin θ = 0 := by
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [inner_zero_right, inner_featureGramMatrix_eq_inner_featureToLp hφ v θ, hθ, inner_zero_right]
  obtain ⟨U, hU⟩ := isBasisL2Independent_iff.mp hind
  have h1 : (U⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ).val * featureGramMatrix μ φ = 1 := by
    rw [← hU]; exact U.inv_mul
  ext i
  have hmul : (((U⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ).val *
      featureGramMatrix μ φ).mulVec θ.ofLp) i = 0 := by
    rw [← Matrix.mulVec_mulVec]
    have hG0 : (featureGramMatrix μ φ).mulVec θ.ofLp = 0 :=
      congrArg WithLp.ofLp hGram
    simp [hG0]
  rw [h1, Matrix.one_mulVec] at hmul
  exact hmul

/-- Positive definiteness of the feature Gram matrix under `IsUnitBoundedBasis` and
`IsBasisL2Independent`. -/
theorem posDef_featureGramMatrix {X : Type*} [MeasurableSpace X] {d : ℕ}
    {μ : Measure X} [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent μ φ) : (featureGramMatrix μ φ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_featureGramMatrix μ φ, fun x hx ↦ ?_⟩
  let θ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hθ : θ ≠ 0 := fun h ↦ hx (by simpa [θ] using congrArg WithLp.ofLp h)
  have hdot : star x ⬝ᵥ (featureGramMatrix μ φ *ᵥ x) =
      ⟪θ, (featureGramMatrix μ φ).toEuclideanLin θ⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change star x ⬝ᵥ (featureGramMatrix μ φ *ᵥ x) = (featureGramMatrix μ φ *ᵥ x) ⬝ᵥ star x
    rw [dotProduct_comm]
  rw [hdot, inner_featureGramMatrix_eq_inner_featureToLp hφ θ θ, real_inner_self_eq_norm_sq]
  have hne : featureToLp μ hφ θ ≠ 0 := fun h ↦
    hθ (featureToLp_injective hφ hind (h.trans (map_zero _).symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Positivity of the minimum eigenvalue $\sigma_{\min} > 0$ of a positive definite Gram matrix. -/
theorem minEigenvalue_pos_of_posDef {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hPos : A.PosDef) : 0 < minEigenvalue hPos.isHermitian := by
  rw [minEigenvalue_def, Finset.lt_inf'_iff]; exact fun i _ ↦ hPos.eigenvalues_pos i

/-- Rayleigh quotient lower bound $\sigma_{\min} \|\theta\|^2 \le \|\theta^\intercal
\Phi\|_{L^2(\mu)}^2$ for the feature Gram matrix. -/
theorem minEigenvalue_mul_norm_sq_le {X : Type*} [MeasurableSpace X] {d : ℕ} [NeZero d]
    {μ : Measure X} [IsFiniteMeasure μ] {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hHerm : (featureGramMatrix μ φ).IsHermitian) (θ : EuclideanSpace ℝ (Fin d)) :
    minEigenvalue hHerm * ‖θ‖ ^ 2 ≤ ‖featureToLp μ hφ θ‖ ^ 2 := by
  have hR : ‖featureToLp μ hφ θ‖ ^ 2 = ⟪θ, (featureGramMatrix μ φ).toEuclideanLin θ⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_featureGramMatrix_eq_inner_featureToLp hφ θ θ]
  rw [hR]
  let b := hHerm.eigenvectorBasis
  have hquad : ⟪θ, (featureGramMatrix μ φ).toEuclideanLin θ⟫ =
      ∑ j : Fin d, hHerm.eigenvalues j * ‖b.repr θ j‖ ^ 2 := by
    conv_lhs => rw [← b.sum_repr θ]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hHerm.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ b.repr θ j)
  have hnorm_sq : ‖θ‖ ^ 2 = ∑ j : Fin d, ‖b.repr θ j‖ ^ 2 := by
    rw [← b.repr.norm_map θ, EuclideanSpace.norm_sq_eq]
  rw [hquad, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [minEigenvalue_def]; exact Finset.inf'_le _ (Finset.mem_univ j)

/-- Existence and uniqueness of the parameter vector $\theta^* \in \mathbb{R}^d$ realizing the
unique fixed point of $\Pi T^\gamma$ under $L^2(\pi_S)$-independence of the basis. -/
theorem existsUnique_tdFixedPointParam {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal π) φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃! θStar : EuclideanSpace ℝ (Fin d),
      projectedPolicyBellmanLp hφ hcons hc_bdd β (featureToLp (statStateMarginal π) hφ θStar) =
        featureToLp (statStateMarginal π) hφ θStar := by
  obtain ⟨_, VStar, hV_fix, hV_uniq⟩ := comp_contr hφ hcons hc_bdd hβ₀ hβ₁
  have hV_mem : VStar ∈ featureSubspace (statStateMarginal π) hφ := by
    rw [← hV_fix, projectedPolicyBellmanLp_apply, featureProj_def]
    exact Submodule.starProjection_apply_mem _ _
  rw [featureSubspace_def] at hV_mem
  obtain ⟨θStar, hθStar⟩ := hV_mem
  refine ⟨θStar, ?_, fun θ hθ ↦ ?_⟩
  · dsimp only; rwa [hθStar]
  exact featureToLp_injective hφ hind ((hV_uniq _ hθ).trans hθStar.symm)

end GramMatrixProperties

end Papers.arxiv_2601_00151
