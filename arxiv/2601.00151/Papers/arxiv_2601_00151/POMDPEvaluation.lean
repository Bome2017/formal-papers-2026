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

public import Papers.arxiv_2601_00151.POMDPEvaluationMixing

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Finite-Memory POMDP Evaluation Error Bounds: Assumption 8 and Theorem 3 Repairs (Section 4.4)

Formalizes Assumption 8 (`IsNearLinearApproxPOMDPValue`) and sharp repaired versions of Theorem 3
from Section 4.4 of `arXiv:2601.00151v1` under standard Lean axioms (see `POMDPEvaluationMixing`
for Corollary 1, Doeblin–Poisson ergodicity, Assumption 7, Lemma 6, and Remark 4, and
`POMDPEvaluationWitness` for the `N ≥ 1` counterexample `exists_counterexample_thm3_N_ge_one`):
1. `thm3_repaired_general`: general-$N$ evaluation error bound under Assumption 8
   (`IsNearLinearApproxPOMDPValue`) and stationary invariant law `augFinMemStatZLaw`,
   incorporating the $L^2(\pi_H)$ stationary-vs-open-loop model discrepancy
   $\|J_\beta^N(\cdot, \gamma^N) - J_\beta^\pi(\cdot, \gamma^N)\|_{L^2(\pi_H)}$ amplified by
   $\frac{2 - \beta}{1 - \beta} \sqrt{d / \sigma_{\min}}$.
2. `thm3_repaired_zero_memory`: sharp exact Theorem 3 bound for zero-memory ($N = 0$), proving that
   the stationary conditional cost and transition kernel agree $(\pi_H \otimes \gamma^0)$-a.e. with
   `(approxFinMemCost P 0 π_X, approxFinMemKernel P 0 π_X)` so the model discrepancy vanishes.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.4
  (`\label{near_lin_pomdp}` and Theorem 3).

## Formalization notes

Theorem 3 in `arXiv:2601.00151v1` omits the stationary-vs-open-loop model discrepancy for
$N \ge 1$, falsely identifying the stationary TD(0) limit MDP with the $\pi_X$-approximate open-loop
MDP; see `POMDPEvaluationWitness.lean` (`exists_counterexample_thm3_N_ge_one`) and
`Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix

section Assumption8AndThm3Repairs

private lemma int_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private lemma int_abs_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) {C₁ C₂ : ℝ}
    (hC₁ : ∀ x, |f x| ≤ C₁) (hC₂ : ∀ x, |g x| ≤ C₂) :
    Integrable (fun x ↦ |f x - g x|) μ :=
  int_abs (continuous_abs.measurable.comp (hf.sub hg)) (C := C₁ + C₂) fun x ↦ by
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hC₁ x) (hC₂ x))

/-- **Assumption 8 (`\label{near_lin_pomdp}`)**: uniform near-linearity of the $\pi$-approximate
finite-memory value function `approxPolicyValue P N π γN` in the basis `φ`. -/
def IsNearLinearApproxPOMDPValue {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U] {d : ℕ}
    (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X) (γN : Kernel (FinMemHistory Y U N) U)
    (φ : Fin d → FinMemHistory Y U N → ℝ) (lam : ℝ) : Prop :=
  ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ h : FinMemHistory Y U N,
    |approxPolicyValue P N π γN h - linearApprox φ θHat h| ≤ lam

theorem isNearLinearApproxPOMDPValue_def {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] {d : ℕ} (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    (γN : Kernel (FinMemHistory Y U N) U) (φ : Fin d → FinMemHistory Y U N → ℝ) (lam : ℝ) :
    IsNearLinearApproxPOMDPValue P N π γN φ lam =
      ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ h : FinMemHistory Y U N,
        |approxPolicyValue P N π γN h - linearApprox φ θHat h| ≤ lam := by rfl

@[simp]
theorem isNearLinearApproxPOMDPValue_iff {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] {d : ℕ} {P : POMDP X Y U} {N : ℕ} {π : ProbabilityMeasure X}
    {γN : Kernel (FinMemHistory Y U N) U} {φ : Fin d → FinMemHistory Y U N → ℝ} {lam : ℝ} :
    IsNearLinearApproxPOMDPValue P N π γN φ lam ↔
      ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ h : FinMemHistory Y U N,
        |approxPolicyValue P N π γN h - linearApprox φ θHat h| ≤ lam := by rfl

private lemma statPolicyBellmanContr {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π]
    {γ : Kernel S U} [IsMarkovKernel γ] (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (statPolicyBellmanLp hcons hc_bdd β) :=
  ⟨hβ₁, lipschitzWith_iff_norm_sub_le.mpr (norm_statPolicyBellmanLp_sub_le hcons hc_bdd hβ₀)⟩

/-- Unique $L^2(\pi_S)$ fixed point $J_\beta^\pi$ of the stationary policy Bellman operator
`statPolicyBellmanLp`. -/
noncomputable def statPolicyValueLp {S U : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] [MeasurableSpace U] {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π]
    {γ : Kernel S U} [IsMarkovKernel γ] (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Lp ℝ 2 (statStateMarginal π) :=
  ContractingWith.fixedPoint (statPolicyBellmanLp hcons hc_bdd β)
    (statPolicyBellmanContr hcons hc_bdd hβ₀ hβ₁)

theorem statPolicyValueLp_isFixedPt {S U : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] [MeasurableSpace U] {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π]
    {γ : Kernel S U} [IsMarkovKernel γ] (hcons : IsStationaryPolicyConsistent π γ)
    (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    statPolicyBellmanLp hcons hc_bdd β (statPolicyValueLp hcons hc_bdd hβ₀ hβ₁) =
      statPolicyValueLp hcons hc_bdd hβ₀ hβ₁ :=
  ContractingWith.fixedPoint_isFixedPt (statPolicyBellmanContr hcons hc_bdd hβ₀ hβ₁)

theorem statPolicyValueLp_eq_toLp_mdpPolicyValue {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π]
    {γ : Kernel S U} [IsMarkovKernel γ] (hcons : IsStationaryPolicyConsistent π γ)
    {M : ℝ} (hM_cost : ∀ s u, |statStageCost π s u| ≤ M)
    (hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M') {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    let J := mdpPolicyValue (statStageCost π) (statTransKernel π) γ β
    let hJ : MemLp J 2 (statStateMarginal π) :=
      memLp_two_mdpPolicyValue (stronglyMeasurable_statStageCost π).measurable hM_cost hβ₀ hβ₁ _
    statPolicyValueLp hcons hc_bdd hβ₀ hβ₁ = hJ.toLp J := by
  intro J hJ
  have hT_fix : policyBellmanFun (statStageCost π) (statTransKernel π) γ β J = J :=
    policyBellmanFun_mdpPolicyValue_eq (stronglyMeasurable_statStageCost π).measurable
      hM_cost hβ₀ hβ₁
  have hJ_ae_su : ∀ᵐ su ∂((statStateMarginal π) ⊗ₘ γ),
      ∫ s₁, (hJ.toLp J) s₁ ∂(statTransKernel π su) = ∫ s₁, J s₁ ∂(statTransKernel π su) := by
    have hae : ((hJ.toLp J : S → ℝ)) =ᵐ[statTransKernel π ∘ₘ ((statStateMarginal π) ⊗ₘ γ)] J := by
      rw [statTransKernel_comp_compProd_eq hcons]; exact hJ.coeFn_toLp
    filter_upwards [Measure.ae_ae_of_ae_comp hae] with su hsu; exact integral_congr_ae hsu
  have hfp : Function.IsFixedPt (statPolicyBellmanLp hcons hc_bdd β) (hJ.toLp J) := by
    refine Lp.ext ?_
    filter_upwards [statPolicyBellmanLp_coeFn hcons hc_bdd β (hJ.toLp J), hJ.coeFn_toLp,
      Measure.ae_ae_of_ae_compProd hJ_ae_su] with s hTs hJs hsu
    rw [hTs, hJs, policyBellmanFun_apply]
    have hu_eq : ∫ u, (statStageCost π s u + β * ∫ s₁, (hJ.toLp J) s₁ ∂(statTransKernel π (s, u)))
        ∂(γ s) =
        ∫ u, (statStageCost π s u + β * ∫ s₁, J s₁ ∂(statTransKernel π (s, u))) ∂(γ s) :=
      integral_congr_ae (hsu.mono fun u hu ↦ by dsimp only; rw [hu])
    rw [hu_eq, ← policyBellmanFun_apply, hT_fix]
  exact ((statPolicyBellmanContr hcons hc_bdd hβ₀ hβ₁).fixedPoint_unique hfp).symm

theorem memLp_two_approxPolicyValue {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X) (γN : Kernel (FinMemHistory Y U N) U)
    [IsMarkovKernel γN] {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M)
    (μ : Measure (FinMemHistory Y U N)) [IsFiniteMeasure μ] :
    MemLp (approxPolicyValue P N π γN) 2 μ := by
  rw [show approxPolicyValue P N π γN =
      mdpPolicyValue (approxFinMemCost P N π) (approxFinMemKernel P N π) γN P.β from
      funext (approxPolicyValue_def P N π γN)]
  exact memLp_two_mdpPolicyValue (measurable_approxFinMemCost P N π hM)
    (abs_approxFinMemCost_le P N π hM) P.hβ_nonneg P.hβ_lt_one μ

private lemma abs_sub_linearApprox_le_of_fixedPt {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ} [NeZero d]
    {π_Z : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π_Z]
    {γ : Kernel S U} [IsMarkovKernel γ] {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal π_Z) φ)
    (hcons : IsStationaryPolicyConsistent π_Z γ)
    {hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂π_Z, |z.2.2.1| ≤ M'} {β lam : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hlam : 0 ≤ lam) {Jπ_Lp : Lp ℝ 2 (statStateMarginal π_Z)}
    (hTJ : statPolicyBellmanLp hcons hc_bdd β Jπ_Lp = Jπ_Lp)
    {J : S → ℝ} (hJ_L2 : MemLp J 2 (statStateMarginal π_Z))
    {θHat θStar : EuclideanSpace ℝ (Fin d)} (hθHat : ∀ s : S, |J s - linearApprox φ θHat s| ≤ lam)
    (hfix : projectedPolicyBellmanLp hφ hcons hc_bdd β
      (featureToLp (statStateMarginal π_Z) hφ θStar) =
        featureToLp (statStateMarginal π_Z) hφ θStar) (s : S) :
    |J s - linearApprox φ θStar s| ≤
      lam * (1 + ((2 - β) / (1 - β)) *
        √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix (statStateMarginal π_Z) φ))) +
      (((2 - β) / (1 - β)) *
        √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix (statStateMarginal π_Z) φ))) *
        ‖hJ_L2.toLp J - Jπ_Lp‖ := by
  let μS := statStateMarginal π_Z
  let J_Lp := hJ_L2.toLp J
  let emb := featureToLp μS hφ
  have hJ_hat_L2 : ‖J_Lp - emb θHat‖ ≤ lam := by
    have hsq : ‖J_Lp - emb θHat‖ ^ 2 ≤ lam ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine (integral_mono_ae (L2.integrable_inner _ _) (integrable_const (lam ^ 2)) ?_).trans_eq
        (by simp)
      filter_upwards [Lp.coeFn_sub J_Lp (emb θHat), hJ_L2.coeFn_toLp,
        (memLp_two_linearApprox (μ := μS) hφ θHat).coeFn_toLp] with x hsub hxJ hxH
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hsub, Pi.sub_apply, hxJ,
        featureToLp_apply, hxH]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hθHat x) 2
    exact le_of_sq_le_sq hsq hlam
  let δ_L2 : ℝ := ‖J_Lp - Jπ_Lp‖
  have hπ_hat_L2 : ‖Jπ_Lp - emb θHat‖ ≤ lam + δ_L2 := by
    have hsub : Jπ_Lp - emb θHat = (J_Lp - emb θHat) - (J_Lp - Jπ_Lp) := by abel
    have htri : ‖Jπ_Lp - emb θHat‖ ≤ ‖J_Lp - emb θHat‖ + ‖J_Lp - Jπ_Lp‖ := by
      rw [hsub]; exact norm_sub_le _ _
    dsimp only [δ_L2]
    linarith
  have hproj_opt : ‖Jπ_Lp - featureProj μS hφ Jπ_Lp‖ ≤ ‖Jπ_Lp - emb θHat‖ := by
    rw [featureProj_def, Submodule.starProjection_minimal]
    have hbdd : BddBelow (Set.range fun x : featureSubspace μS hφ ↦ ‖Jπ_Lp - (x : Lp ℝ 2 μS)‖) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hbdd ⟨emb θHat, by rw [featureSubspace_def]; exact ⟨θHat, rfl⟩⟩
  have hl2 : ‖Jπ_Lp - emb θStar‖ ≤ (1 / (1 - β)) * ‖Jπ_Lp - featureProj μS hφ Jπ_Lp‖ := by
    let P_T := projectedPolicyBellmanLp hφ hcons hc_bdd β
    have hP_TJ : P_T Jπ_Lp = featureProj μS hφ Jπ_Lp := by
      dsimp only [P_T]; rw [projectedPolicyBellmanLp_apply, hTJ]
    have hcontr : ContractingWith ⟨β, hβ₀⟩ P_T := (comp_contr hφ hcons hc_bdd hβ₀ hβ₁).1
    have hlip : ‖P_T Jπ_Lp - emb θStar‖ ≤ β * ‖Jπ_Lp - emb θStar‖ := by
      have h := lipschitzWith_iff_norm_sub_le.mp hcontr.toLipschitzWith Jπ_Lp (emb θStar)
      change ‖P_T Jπ_Lp - P_T (emb θStar)‖ ≤ β * ‖Jπ_Lp - emb θStar‖ at h
      dsimp only [P_T, emb, μS] at h
      rwa [hfix] at h
    have htri : ‖Jπ_Lp - emb θStar‖ ≤ ‖Jπ_Lp - P_T Jπ_Lp‖ + ‖P_T Jπ_Lp - emb θStar‖ := by
      have hsub : Jπ_Lp - emb θStar = (Jπ_Lp - P_T Jπ_Lp) + (P_T Jπ_Lp - emb θStar) := by abel
      rw [hsub]; exact norm_add_le _ _
    have hle : (1 - β) * ‖Jπ_Lp - emb θStar‖ ≤ ‖Jπ_Lp - featureProj μS hφ Jπ_Lp‖ := by
      rw [← hP_TJ]; linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hβ₁), mul_comm]; exact hle
  have hdiff_L2 : ‖emb (θStar - θHat)‖ ≤ ((2 - β) / (1 - β)) * (lam + δ_L2) := by
    rw [map_sub]
    have htri : ‖emb θStar - emb θHat‖ ≤ ‖Jπ_Lp - emb θHat‖ + ‖Jπ_Lp - emb θStar‖ := by
      have h1 : emb θStar - emb θHat = (Jπ_Lp - emb θHat) - (Jπ_Lp - emb θStar) := by abel
      rw [h1]; exact norm_sub_le _ _
    have h1mβ : 0 < 1 - β := sub_pos.mpr hβ₁
    have hproj_le : (1 / (1 - β)) * ‖Jπ_Lp - featureProj μS hφ Jπ_Lp‖ ≤
        (1 / (1 - β)) * (lam + δ_L2) :=
      mul_le_mul_of_nonneg_left (hproj_opt.trans hπ_hat_L2) (by positivity)
    have hsum_le : ‖emb θStar - emb θHat‖ ≤ (lam + δ_L2) + (1 / (1 - β)) * (lam + δ_L2) := by
      linarith
    refine hsum_le.trans_eq ?_; field_simp; ring
  let hHerm := isHermitian_featureGramMatrix μS φ
  have hσ_pos : 0 < minEigenvalue hHerm :=
    minEigenvalue_pos_of_posDef (posDef_featureGramMatrix hφ hind)
  have hray := minEigenvalue_mul_norm_sq_le hφ hHerm (θStar - θHat)
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ₁
  have h2mβ : 0 ≤ 2 - β := by linarith
  have hδ_nn : 0 ≤ δ_L2 := norm_nonneg _
  have hparam_le : ‖θStar - θHat‖ ≤
      ((2 - β) / (1 - β)) * (lam + δ_L2) / √(minEigenvalue hHerm) := by
    have hsq_le : ‖θStar - θHat‖ ^ 2 ≤
        (((2 - β) / (1 - β)) * (lam + δ_L2) / √(minEigenvalue hHerm)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hσ_pos.le, le_div_iff₀ hσ_pos, mul_comm]
      exact hray.trans (by nlinarith [norm_nonneg (emb (θStar - θHat)),
        show 0 ≤ ((2 - β) / (1 - β)) * (lam + δ_L2) by positivity])
    have hrhs_nn : 0 ≤ ((2 - β) / (1 - β)) * (lam + δ_L2) / √(minEigenvalue hHerm) := by
      positivity
    nlinarith [norm_nonneg (θStar - θHat)]
  have hpt : |linearApprox φ θHat s - linearApprox φ θStar s| ≤
      ‖θStar - θHat‖ * ‖featureVec φ s‖ := by
    rw [linearApprox_apply, linearApprox_apply, ← inner_sub_left, ← neg_sub θStar θHat,
      inner_neg_left, abs_neg]
    exact abs_real_inner_le_norm (θStar - θHat) (featureVec φ s)
  have hmul_le : ‖θStar - θHat‖ * ‖featureVec φ s‖ ≤
      (((2 - β) / (1 - β)) * (lam + δ_L2) / √(minEigenvalue hHerm)) * √(d : ℝ) :=
    mul_le_mul hparam_le (norm_featureVec_le hφ s) (norm_nonneg _) (by positivity)
  have hsplit : |J s - linearApprox φ θStar s| ≤
      |J s - linearApprox φ θHat s| + |linearApprox φ θHat s - linearApprox φ θStar s| := by
    have heq : J s - linearApprox φ θStar s =
        (J s - linearApprox φ θHat s) + (linearApprox φ θHat s - linearApprox φ θStar s) := by ring
    rw [heq]; exact abs_add_le _ _
  have hfinal : |J s - linearApprox φ θStar s| ≤
      lam + (((2 - β) / (1 - β)) * (lam + δ_L2) / √(minEigenvalue hHerm)) * √(d : ℝ) := by
    linarith [hθHat s]
  refine hfinal.trans_eq ?_; rw [Real.sqrt_div (Nat.cast_nonneg d)]; ring

/-- **Sharp Repair B (general $N$)**: expected evaluation error between the true belief-MDP
value `belPolicyValue` and the TD(0) linear approximation `linearApprox φ θStar` for any
$N \in \mathbb{N}$ under Assumption 8 (`IsNearLinearApproxPOMDPValue`) and stationary invariant law
`augFinMemStatZLaw`, incorporating the $L^2(\pi_H)$ stationary-vs-open-loop model discrepancy
$\|J_\beta^N(\cdot, \gamma^N) - J_\beta^\pi(\cdot, \gamma^N)\|_{L^2(\pi_H)}$ amplified by
$\frac{2 - \beta}{1 - \beta} \sqrt{d / \sigma_{\min}}$. -/
theorem thm3_repaired_general {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U] {d : ℕ} [NeZero d]
    (P : POMDP X Y U) (N : ℕ) (μ₀ π_X : ProbabilityMeasure X) {M : ℝ}
    (hM : ∀ x u, |P.c x u| ≤ M) (γInit : InitPolicy Y U N)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN]
    {π_aug : Measure (FinMemHistory Y U N × X × U)} [IsProbabilityMeasure π_aug]
    (hinv : (augFinMemKernel P N γN).Invariant π_aug)
    {φ : Fin d → FinMemHistory Y U N → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal (augFinMemStatZLaw P N γN π_aug)) φ)
    {hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂(augFinMemStatZLaw P N γN π_aug), |z.2.2.1| ≤ M'}
    {lam : ℝ} (hlam : 0 ≤ lam) (hnear : IsNearLinearApproxPOMDPValue P N π_X γN φ lam)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hfix : projectedPolicyBellmanLp hφ (isStationaryPolicyConsistent_augFinMem P N γN hinv)
        hc_bdd P.β (featureToLp (statStateMarginal (augFinMemStatZLaw P N γN π_aug)) hφ θStar) =
      featureToLp (statStateMarginal (augFinMemStatZLaw P N γN π_aug)) hφ θStar) :
    let π_Z := augFinMemStatZLaw P N γN π_aug
    let μS := statStateMarginal π_Z
    let hcons := isStationaryPolicyConsistent_augFinMem P N γN hinv
    let JN := approxPolicyValue P N π_X γN
    let hJN : MemLp JN 2 μS := memLp_two_approxPolicyValue P N π_X γN hM μS
    ∫ z, |belPolicyValue P N (γN.comap Prod.snd measurable_snd) z -
        linearApprox φ θStar z.2| ∂(initBelLaw P N μ₀ γInit) ≤
      (M / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P N μ₀ π_X t +
        lam * (1 + ((2 - P.β) / (1 - P.β)) *
          √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix μS φ))) +
        (((2 - P.β) / (1 - P.β)) *
          √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix μS φ))) *
          ‖hJN.toLp JN - statPolicyValueLp hcons hc_bdd P.hβ_nonneg P.hβ_lt_one‖ := by
  intro π_Z μS hcons JN hJN
  obtain ⟨θHat, hθHat⟩ := isNearLinearApproxPOMDPValue_iff.mp hnear
  have hTJ := statPolicyValueLp_isFixedPt hcons hc_bdd P.hβ_nonneg P.hβ_lt_one
  have huni : ∀ h : FinMemHistory Y U N, |JN h - linearApprox φ θStar h| ≤
      lam * (1 + ((2 - P.β) / (1 - P.β)) *
        √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix μS φ))) +
      (((2 - P.β) / (1 - P.β)) *
        √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix μS φ))) *
        ‖hJN.toLp JN - statPolicyValueLp hcons hc_bdd P.hβ_nonneg P.hβ_lt_one‖ :=
    abs_sub_linearApprox_le_of_fixedPt hφ hind hcons P.hβ_nonneg P.hβ_lt_one hlam hTJ hJN
      hθHat hfix
  let ν₀ := initBelLaw P N μ₀ γInit
  let J := belPolicyValue P N (γN.comap Prod.snd measurable_snd)
  let V := linearApprox φ θStar
  have hJ_eq : J = mdpPolicyValue (finMemBelCost P N) (finMemBelKernel P N)
      (γN.comap Prod.snd measurable_snd) P.β := funext (belPolicyValue_def P N _)
  have hJN_eq : JN = mdpPolicyValue (approxFinMemCost P N π_X) (approxFinMemKernel P N π_X)
      γN P.β := funext (approxPolicyValue_def P N π_X γN)
  have hJ_m : Measurable J := by
    rw [hJ_eq]; exact measurable_mdpPolicyValue (measurable_finMemBelCost P N hM)
      (abs_finMemBelCost_le P N hM) P.hβ_nonneg P.hβ_lt_one
  have hJN_m : Measurable JN := by
    rw [hJN_eq]; exact measurable_mdpPolicyValue (measurable_approxFinMemCost P N π_X hM)
      (abs_approxFinMemCost_le P N π_X hM) P.hβ_nonneg P.hβ_lt_one
  have hV_m : Measurable V := measurable_linearApprox hφ θStar
  have hJ_b : ∀ z, |J z| ≤ M / (1 - P.β) := by
    rw [hJ_eq]; exact abs_mdpPolicyValue_le (abs_finMemBelCost_le P N hM) P.hβ_nonneg P.hβ_lt_one
  have hJN_b : ∀ h, |JN h| ≤ M / (1 - P.β) := by
    rw [hJN_eq]; exact abs_mdpPolicyValue_le (abs_approxFinMemCost_le P N π_X hM)
      P.hβ_nonneg P.hβ_lt_one
  have hV_b : ∀ h, |V h| ≤ ∑ i : Fin d, |θStar.ofLp i| := abs_linearApprox_le hφ θStar
  have hI0 : Integrable (fun z ↦ |J z - V z.2|) ν₀ :=
    int_abs_sub hJ_m (hV_m.comp measurable_snd) hJ_b (fun z ↦ hV_b z.2)
  have hI1 : Integrable (fun z ↦ |JN z.2 - J z|) ν₀ :=
    int_abs_sub (hJN_m.comp measurable_snd) hJ_m (fun z ↦ hJN_b z.2) hJ_b
  have hI2 : Integrable (fun z ↦ |JN z.2 - V z.2|) ν₀ :=
    int_abs_sub (hJN_m.comp measurable_snd) (hV_m.comp measurable_snd)
      (fun z ↦ hJN_b z.2) (fun z ↦ hV_b z.2)
  have hint_tri : ∫ z, |J z - V z.2| ∂ν₀ ≤
      ∫ z, |JN z.2 - J z| ∂ν₀ + ∫ z, |JN z.2 - V z.2| ∂ν₀ := by
    have hsum12 : Integrable (fun z ↦ |JN z.2 - J z| + |JN z.2 - V z.2|) ν₀ := hI1.add hI2
    refine (integral_mono hI0 hsum12 fun z ↦ ?_).trans_eq (integral_add hI1 hI2)
    rw [abs_sub_comm (JN z.2) (J z)]
    exact abs_sub_le (J z) (JN z.2) (V z.2)
  have hb1 := cont_bound_policy P N μ₀ π_X hM γInit γN
  have hb2 : ∫ z, |JN z.2 - V z.2| ∂ν₀ ≤
      lam * (1 + ((2 - P.β) / (1 - P.β)) *
        √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix μS φ))) +
      (((2 - P.β) / (1 - P.β)) *
        √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix μS φ))) *
        ‖hJN.toLp JN - statPolicyValueLp hcons hc_bdd P.hβ_nonneg P.hβ_lt_one‖ :=
    (integral_mono hI2 (integrable_const _) fun z ↦ huni z.2).trans_eq (by simp)
  linarith

private lemma zero_mem_augFinMem_statModel_ae_eq {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    (P : POMDP X Y U) (γ0 : Kernel (FinMemHistory Y U 0) U) [IsMarkovKernel γ0]
    {π_aug : Measure (FinMemHistory Y U 0 × X × U)} [IsProbabilityMeasure π_aug]
    (hinv : (augFinMemKernel P 0 γ0).Invariant π_aug)
    (π_X : ProbabilityMeasure X) (hπ_X : (π_X : Measure X) = π_aug.map (fun e ↦ e.2.1)) :
    let π_Z := augFinMemStatZLaw P 0 γ0 π_aug
    (∀ᵐ su ∂((statStateMarginal π_Z) ⊗ₘ γ0),
      statStageCost π_Z su.1 su.2 = approxFinMemCost P 0 π_X su.1 su.2) ∧
    (∀ᵐ su ∂((statStateMarginal π_Z) ⊗ₘ γ0),
      statTransKernel π_Z su = approxFinMemKernel P 0 π_X su) := by
  intro π_Z
  classical
  let κ := augFinMemKernel P 0 γ0
  let μH := statStateMarginal π_Z
  let h0Of : Y → FinMemHistory Y U 0 := fun y ↦ (fun _ ↦ y, Fin.elim0)
  have hh0Of : Measurable h0Of :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk
      (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i)
  have hshift0 : ∀ (h : FinMemHistory Y U 0) (u : U) (y : Y), shiftHistory h u y = h0Of y :=
    fun h u y ↦ by
      rw [shiftHistory_def]; apply Prod.ext
      · funext i; fin_cases i; rfl
      · funext i; exact Fin.elim0 i
  let κ_fil : Kernel (FinMemHistory Y U 0) X :=
    (filterKernel P 0).comap (fun h ↦ ((π_X, Fin.elim0), h.1)) (by fun_prop)
  have hκ_fil_eq : ∀ h : FinMemHistory Y U 0, κ_fil h = (filterBelief P 0 π_X h : Measure X) :=
    fun h ↦ by
      rw [Kernel.comap_apply, filterBelief_toMeasure]
      have h0 : h.2 = Fin.elim0 := Subsingleton.elim _ _; rw [h0]
  have hS : μH = π_aug.map Prod.fst := statStateMarginal_augFinMemStatZLaw P 0 γ0 π_aug
  have hSA : statStateActionMarginal π_Z = μH ⊗ₘ γ0 :=
    (isStationaryPolicyConsistent_iff.mp (isStationaryPolicyConsistent_augFinMem P 0 γ0 hinv)).1
  let obsState0 : Kernel X (FinMemHistory Y U 0 × X) :=
    (Kernel.id ×ₖ P.O).map fun q ↦ (h0Of q.2, q.1)
  have hm_os : Measurable (fun q : X × Y ↦ (h0Of q.2, q.1)) :=
    (hh0Of.comp measurable_snd).prodMk measurable_fst
  have : IsMarkovKernel obsState0 := Kernel.IsMarkovKernel.map _ hm_os
  let k_fx : Kernel (X × (FinMemHistory Y U 0 × X)) U :=
    γ0.comap (fun p : X × (FinMemHistory Y U 0 × X) ↦ p.2.1) (measurable_fst.comp measurable_snd)
  let f_fx : (FinMemHistory Y U 0 × X) × U → FinMemHistory Y U 0 × X × U :=
    fun q ↦ (q.1.1, (q.1.2, q.2))
  have hm_fx : Measurable f_fx := by fun_prop
  let fullFromX0 : Kernel X (FinMemHistory Y U 0 × X × U) := (obsState0 ⊗ₖ k_fx).map f_fx
  have : IsMarkovKernel fullFromX0 := Kernel.IsMarkovKernel.map _ hm_fx
  have hfull_apply : ∀ (x' : X) {B : Set (FinMemHistory Y U 0 × X × U)}, MeasurableSet B →
      fullFromX0 x' B = ∫⁻ y', ∫⁻ u', B.indicator 1 (h0Of y', x', u')
        ∂(γ0 (h0Of y')) ∂(P.O x') := fun x' B hB ↦ by
    rw [Kernel.map_apply _ hm_fx, Measure.map_apply hm_fx hB, Kernel.compProd_apply (hm_fx hB)]
    have hprod : (Kernel.id ×ₖ P.O) x' = (P.O x').map (Prod.mk x') := by
      ext A hA; rw [Kernel.id_prod_apply' P.O x' hA, Measure.map_apply measurable_prodMk_left hA]
    have hos : obsState0 x' = (P.O x').map (fun y' ↦ (h0Of y', x')) := by
      rw [Kernel.map_apply _ hm_os, hprod, Measure.map_map hm_os measurable_prodMk_left]; rfl
    let k_fx' : Kernel (FinMemHistory Y U 0 × X) U := γ0.comap Prod.fst measurable_fst
    have hk_eq : (fun b : FinMemHistory Y U 0 × X ↦ (k_fx (x', b)) (Prod.mk b ⁻¹' f_fx ⁻¹' B)) =
        fun b ↦ k_fx' b (Prod.mk b ⁻¹' f_fx ⁻¹' B) := rfl
    have hlm := lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := k_fx') (hm_fx hB))
      (hh0Of.prodMk (measurable_const (a := x'))) (μ := P.O x')
    rw [hos, hk_eq, hlm]
    refine lintegral_congr_ae (.of_forall fun y' ↦ ?_)
    dsimp only [k_fx', f_fx]
    rw [Kernel.comap_apply, ← lintegral_indicator_one (measurable_prodMk_left (hm_fx hB))]; rfl
  have hκ_factor : κ = (fullFromX0 ∘ₖ P.T).comap (fun e ↦ (e.2.1, e.2.2)) (by fun_prop) := by
    ext e B hB
    dsimp only [κ]
    rw [augFinMemKernel_def, Kernel.map_apply _ hm_fx, Measure.map_apply hm_fx hB,
      Kernel.compProd_apply (hm_fx hB), Kernel.comap_apply, Kernel.comp_apply' _ _ _ hB]
    let f1 : (FinMemHistory Y U 0 × X × U) × (X × Y) → FinMemHistory Y U 0 × X :=
      fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1)
    have hm1 : Measurable f1 :=
      (measurable_shiftHistory.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd)))).prodMk (measurable_fst.comp measurable_snd)
    let kU : Kernel (FinMemHistory Y U 0 × X) U := γ0.comap Prod.fst measurable_fst
    have hm_u : Measurable fun b : FinMemHistory Y U 0 × X ↦ kU b (Prod.mk b ⁻¹' (f_fx ⁻¹' B)) :=
      Kernel.measurable_kernel_prodMk_left (hm_fx hB)
    rw [Kernel.map_apply _ hm1]
    have hprod : ((Kernel.id ×ₖ (stateObsStepKernel P).comap
        (fun p : FinMemHistory Y U 0 × X × U ↦ (p.2.1, p.2.2)) (by fun_prop)) e) =
        (((Kernel.id ×ₖ P.O) ∘ₖ P.T) (e.2.1, e.2.2)).map (Prod.mk e) := by
      ext A hA
      rw [Kernel.id_prod_apply' _ e hA, Kernel.comap_apply,
        Measure.map_apply measurable_prodMk_left hA, stateObsStepKernel_def]
    simp_rw [Kernel.comap_apply]
    change ∫⁻ b, kU b (Prod.mk b ⁻¹' (f_fx ⁻¹' B)) ∂_ = _
    rw [lintegral_map hm_u hm1, hprod]
    have hlm1 := lintegral_map (hm_u.comp hm1) (measurable_prodMk_left (x := e))
      (μ := ((Kernel.id ×ₖ P.O) ∘ₖ P.T) (e.2.1, e.2.2))
    have hkc := Kernel.lintegral_comp (Kernel.id ×ₖ P.O) P.T (e.2.1, e.2.2)
      ((hm_u.comp hm1).comp (measurable_prodMk_left (x := e)))
    simp only [Function.comp_apply] at hlm1 hkc
    rw [hlm1, hkc]
    refine lintegral_congr_ae (.of_forall fun x' ↦ ?_)
    dsimp only
    rw [hfull_apply x' hB]
    have hprod2 : (Kernel.id ×ₖ P.O) x' = (P.O x').map (Prod.mk x') := by
      ext A hA; rw [Kernel.id_prod_apply' P.O x' hA, Measure.map_apply measurable_prodMk_left hA]
    have hlm2 := lintegral_map ((hm_u.comp hm1).comp (measurable_prodMk_left (x := e)))
      (measurable_prodMk_left (x := x')) (μ := P.O x')
    simp only [Function.comp_apply] at hlm2
    rw [hprod2, hlm2]
    refine lintegral_congr_ae (.of_forall fun y' ↦ ?_)
    dsimp only [kU, f1, f_fx]
    rw [Kernel.comap_apply, ← lintegral_indicator_one (measurable_prodMk_left (hm_fx hB))]
    simp only [hshift0]; rfl
  have hm_x : Measurable (fun e : FinMemHistory Y U 0 × X × U ↦ e.2.1) :=
    measurable_fst.comp measurable_snd
  have hm_xu : Measurable (fun e : FinMemHistory Y U 0 × X × U ↦ (e.2.1, e.2.2)) :=
    hm_x.prodMk (measurable_snd.comp measurable_snd)
  have hπ_aug_eq : π_aug = fullFromX0 ∘ₘ (π_X : Measure X) := by
    have hX_eq : P.T ∘ₘ (π_aug.map (fun e ↦ (e.2.1, e.2.2))) = (π_X : Measure X) := by
      ext A hA
      conv_rhs => rw [hπ_X, ← hinv.def]
      rw [Measure.map_apply hm_x hA, Measure.bind_apply (hm_x hA) κ.aemeasurable,
        Measure.bind_apply hA P.T.aemeasurable, lintegral_map (P.T.measurable_coe hA) hm_xu]
      refine lintegral_congr_ae (.of_forall fun e ↦ ?_)
      dsimp only
      rw [hκ_factor, Kernel.comap_apply, Kernel.comp_apply' _ _ _ (hm_x hA),
        ← lintegral_indicator_one hA]
      refine lintegral_congr_ae (.of_forall fun x' ↦ ?_)
      dsimp only
      rw [hfull_apply x' (hm_x hA)]
      have hind : ∀ y' u', ((fun e : FinMemHistory Y U 0 × X × U ↦ e.2.1) ⁻¹' A).indicator
          (1 : FinMemHistory Y U 0 × X × U → ℝ≥0∞) (h0Of y', x', u') = A.indicator 1 x' :=
        fun _ _ ↦ by simp [Set.indicator_apply]
      simp_rw [hind, lintegral_const, measure_univ, mul_one]
      rw [lintegral_const, measure_univ, mul_one]
    calc π_aug = κ ∘ₘ π_aug := hinv.def.symm
      _ = (fullFromX0 ∘ₖ P.T) ∘ₘ (π_aug.map (fun e ↦ (e.2.1, e.2.2))) := by
          ext B hB
          rw [Measure.bind_apply hB κ.aemeasurable,
            Measure.bind_apply hB (fullFromX0 ∘ₖ P.T).aemeasurable,
            lintegral_map ((fullFromX0 ∘ₖ P.T).measurable_coe hB) hm_xu]
          refine lintegral_congr_ae (.of_forall fun e ↦ ?_)
          dsimp only
          rw [hκ_factor, Kernel.comap_apply]
      _ = fullFromX0 ∘ₘ (P.T ∘ₘ (π_aug.map (fun e ↦ (e.2.1, e.2.2)))) :=
          (Measure.comp_assoc).symm
      _ = fullFromX0 ∘ₘ (π_X : Measure X) := by rw [hX_eq]
  let ρ₀ : Measure (FinMemHistory Y U 0 × X) := π_aug.map (fun e ↦ (e.1, e.2.1))
  have hm_ol' : Measurable (fun q : (Fin 1 → Y) × X ↦
      (((q.1, Fin.elim0) : FinMemHistory Y U 0), q.2)) :=
    (measurable_fst.prodMk (measurable_const (a := (Fin.elim0 : Fin 0 → U)))).prodMk
      measurable_snd
  have hol : openLoopLastKernel P 0 (π_X, Fin.elim0) =
      ((π_X : Measure X) ⊗ₘ P.O).map fun p ↦ (fun _ : Fin 1 ↦ p.2, p.1) := by
    have hm3 : Measurable (fun q : (Fin 1 → X) × (Fin 1 → Y) ↦ (q.2, q.1 (Fin.last 0))) :=
      measurable_snd.prodMk ((measurable_pi_apply (Fin.last 0)).comp measurable_fst)
    have hm4 : Measurable (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.1, fun _ : Fin 1 ↦ p.2)) :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_fst).prodMk
        (measurable_pi_iff.mpr fun _ ↦ measurable_snd)
    rw [openLoopLastKernel_def, Kernel.map_apply _ hm3, openLoopStateObsKernel_zero,
      Kernel.map_apply _ hm4, Measure.map_map hm3 hm4]
    refine congrArg (Measure.map fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, p.1)) ?_
    rw [Kernel.comp_apply, Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.id ×ₖ P.O).aemeasurable, Measure.compProd_apply hA]
    refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [Kernel.id_prod_apply' P.O x hA]
  have hm_hx : Measurable (fun e : FinMemHistory Y U 0 × X × U ↦ (e.1, e.2.1)) :=
    measurable_fst.prodMk hm_x
  have hρ₀_eq : ρ₀ = (openLoopLastKernel P 0 (π_X, Fin.elim0)).map
      (fun q ↦ (((q.1, Fin.elim0) : FinMemHistory Y U 0), q.2)) := by
    ext B hB
    have hm_ol_pair : Measurable (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, p.1)) :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_snd).prodMk measurable_fst
    have hind_pre : ∀ a : X × Y,
        (((fun q ↦ (((q.1, Fin.elim0) : FinMemHistory Y U 0), q.2)) ∘
          fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, p.1)) ⁻¹' B).indicator
            (1 : X × Y → ℝ≥0∞) a = B.indicator 1 (h0Of a.2, a.1) := fun a ↦ by
      rw [Set.indicator_apply, Set.indicator_apply]; rfl
    have hm_b_os : Measurable (fun a : X × Y ↦
        B.indicator (1 : FinMemHistory Y U 0 × X → ℝ≥0∞) (h0Of a.2, a.1)) :=
      (measurable_const.indicator hB).comp ((hh0Of.comp measurable_snd).prodMk measurable_fst)
    rw [hol, Measure.map_map hm_ol' hm_ol_pair, Measure.map_apply (hm_ol'.comp hm_ol_pair) hB,
      ← lintegral_indicator_one ((hm_ol'.comp hm_ol_pair) hB)]
    simp_rw [hind_pre]
    rw [Measure.lintegral_compProd hm_b_os]
    dsimp [ρ₀]
    rw [hπ_aug_eq, Measure.map_apply hm_hx hB,
      Measure.bind_apply (hm_hx hB) fullFromX0.aemeasurable]
    refine lintegral_congr_ae (.of_forall fun x' ↦ ?_)
    dsimp only
    rw [hfull_apply x' (hm_hx hB)]
    refine lintegral_congr_ae (.of_forall fun y' ↦ ?_)
    have hind : ∀ u', ((fun e : FinMemHistory Y U 0 × X × U ↦ (e.1, e.2.1)) ⁻¹' B).indicator
        (1 : FinMemHistory Y U 0 × X × U → ℝ≥0∞) (h0Of y', x', u') =
        B.indicator 1 (h0Of y', x') := fun _ ↦ by simp [Set.indicator_apply]
    simp_rw [hind, lintegral_const, measure_univ, mul_one]
  have hρ₀_dis : ρ₀ = μH ⊗ₘ κ_fil := by
    have hdis := Kernel.disintegrate (openLoopLastKernel P 0) (openLoopLastKernel P 0).condKernel
    have hdis0 := congrArg (fun k : Kernel _ _ ↦ (k (π_X, Fin.elim0)).map
      fun q : (Fin 1 → Y) × X ↦ (((q.1, Fin.elim0) : FinMemHistory Y U 0), q.2)) hdis
    rw [← hρ₀_eq] at hdis0; rw [← hdis0]
    ext B hB
    rw [Measure.map_apply hm_ol' hB, Kernel.compProd_apply (hm_ol' hB), Measure.compProd_apply hB]
    have hfst : ρ₀.fst = μH := by
      rw [hS, Measure.fst]; exact Measure.map_map measurable_fst hm_hx
    have hm_y0 : Measurable (fun y : Fin 1 → Y ↦ ((y, Fin.elim0) : FinMemHistory Y U 0)) :=
      measurable_id.prodMk (measurable_const (a := (Fin.elim0 : Fin 0 → U)))
    have hρ_fst : ρ₀.fst = ((openLoopLastKernel P 0 (π_X, Fin.elim0)).fst).map
        (fun y ↦ ((y, Fin.elim0) : FinMemHistory Y U 0)) := by
      rw [Measure.fst, Measure.fst, hρ₀_eq, Measure.map_map measurable_fst hm_ol',
        Measure.map_map hm_y0 measurable_fst]; rfl
    rw [← hfst, hρ_fst, lintegral_map (Kernel.measurable_kernel_prodMk_left hB) hm_y0]
    refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [Kernel.comap_apply, filterKernel_def]; rfl
  let f_ehu : FinMemHistory Y U 0 × X × U → (FinMemHistory Y U 0 × U) × X :=
    fun e ↦ ((e.1, e.2.2), e.2.1)
  have hm_ehu : Measurable f_ehu :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  have hπ_dis : π_aug.map f_ehu =
      (μH ⊗ₘ γ0) ⊗ₘ (κ_fil.comap Prod.fst measurable_fst) := by
    ext B hB
    conv_lhs => rw [hπ_aug_eq]
    rw [Measure.map_apply hm_ehu hB, Measure.bind_apply (hm_ehu hB) fullFromX0.aemeasurable,
      Measure.compProd_apply hB,
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left
        (κ := κ_fil.comap Prod.fst measurable_fst) hB)]
    have hL : ∫⁻ x', fullFromX0 x' (f_ehu ⁻¹' B) ∂(π_X : Measure X) =
        ∫⁻ hx : FinMemHistory Y U 0 × X, ∫⁻ u,
          B.indicator (1 : (FinMemHistory Y U 0 × U) × X → ℝ≥0∞) ((hx.1, u), hx.2)
          ∂(γ0 hx.1) ∂ρ₀ := by
      have hρ_eq' : ρ₀ = ((π_X : Measure X) ⊗ₘ P.O).map fun p ↦ (h0Of p.2, p.1) := by
        have hm_ol_pair : Measurable (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, p.1)) :=
          (measurable_pi_iff.mpr fun _ ↦ measurable_snd).prodMk measurable_fst
        rw [hρ₀_eq, hol, Measure.map_map hm_ol' hm_ol_pair]; rfl
      have hm_hu : Measurable (fun hx : FinMemHistory Y U 0 × X ↦
          ∫⁻ u, B.indicator (1 : (FinMemHistory Y U 0 × U) × X → ℝ≥0∞) ((hx.1, u), hx.2)
            ∂(γ0 hx.1)) :=
        ((measurable_const.indicator hB).comp
          (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
            (measurable_snd.comp measurable_fst))).lintegral_kernel_prod_right'
          (κ := γ0.comap Prod.fst measurable_fst)
      have hm_hu' : Measurable (fun p : X × Y ↦
          ∫⁻ u, B.indicator (1 : (FinMemHistory Y U 0 × U) × X → ℝ≥0∞) ((h0Of p.2, u), p.1)
            ∂(γ0 (h0Of p.2))) := hm_hu.comp hm_os
      rw [hρ_eq', lintegral_map hm_hu hm_os]
      dsimp only
      rw [Measure.lintegral_compProd hm_hu']
      refine lintegral_congr_ae (.of_forall fun x' ↦ ?_)
      dsimp only
      rw [hfull_apply x' (hm_ehu hB)]; rfl
    rw [hL, hρ₀_dis, Measure.lintegral_compProd]
    · refine lintegral_congr_ae (.of_forall fun h ↦ ?_)
      dsimp only
      have hm_ux : Measurable (Function.uncurry fun x u ↦
          B.indicator (1 : (FinMemHistory Y U 0 × U) × X → ℝ≥0∞) ((h, u), x)) :=
        (measurable_const.indicator hB).comp
          ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
      rw [lintegral_lintegral_swap hm_ux.aemeasurable]
      refine lintegral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [Kernel.comap_apply, ← lintegral_indicator_one (measurable_prodMk_left hB)]; rfl
    · exact ((measurable_const.indicator hB).comp (((measurable_fst.comp measurable_fst).prodMk
        measurable_snd).prodMk (measurable_snd.comp measurable_fst))).lintegral_kernel_prod_right'
        (κ := γ0.comap Prod.fst measurable_fst)
  have hm_c : Measurable (fun q : (FinMemHistory Y U 0 × U) × X ↦ P.c q.2 q.1.2) :=
    P.measurable_c.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  let κ_cost : Kernel (FinMemHistory Y U 0 × U) ℝ :=
    (Kernel.id ×ₖ (κ_fil.comap Prod.fst measurable_fst)).map fun q ↦ P.c q.2 q.1.2
  have hm_su_z : Measurable (fun z : FinMemHistory Y U 0 × FinMemHistory Y U 0 × ℝ × U ↦
      (z.2.1, z.2.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hm_c_z : Measurable (fun z : FinMemHistory Y U 0 × FinMemHistory Y U 0 × ℝ × U ↦
      z.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hcost_eq : π_Z.map (fun z ↦ ((z.2.1, z.2.2.2), z.2.2.1)) =
      π_Z.map (fun z ↦ (z.2.1, z.2.2.2)) ⊗ₘ κ_cost := by
    rw [← statStateActionMarginal_def, hSA]
    dsimp only [π_Z]
    rw [augFinMemStatZLaw_def]
    let f_cost : FinMemHistory Y U 0 × FinMemHistory Y U 0 × ℝ × U →
        (FinMemHistory Y U 0 × U) × ℝ := fun z ↦ ((z.2.1, z.2.2.2), z.2.2.1)
    have hm1 : Measurable f_cost := hm_su_z.prodMk hm_c_z
    let g_cost : (FinMemHistory Y U 0 × U) × X → (FinMemHistory Y U 0 × U) × ℝ :=
      fun p ↦ (p.1, P.c p.2 p.1.2)
    have hmg_cost : Measurable g_cost := measurable_fst.prodMk hm_c
    change ((π_aug ⊗ₘ κ).map (augFinMemPairMap P 0)).map f_cost = _
    rw [Measure.map_map hm1 (measurable_augFinMemPairMap P 0)]
    have hc1 : f_cost ∘ augFinMemPairMap P 0 = g_cost ∘ f_ehu ∘ Prod.fst :=
      funext fun q ↦ by simp [f_cost, g_cost, f_ehu, augFinMemPairMap_apply]
    rw [hc1, ← Measure.map_map hmg_cost (hm_ehu.comp measurable_fst),
      ← Measure.map_map hm_ehu measurable_fst]
    have hfst_c : (π_aug ⊗ₘ κ).map Prod.fst = π_aug := Measure.fst_compProd _ _
    rw [hfst_c, hπ_dis]
    ext B hB
    rw [Measure.map_apply hmg_cost hB, Measure.compProd_apply (hmg_cost hB),
      Measure.compProd_apply hB]
    refine lintegral_congr_ae (.of_forall fun su ↦ ?_)
    have hprod : (Kernel.id ×ₖ (κ_fil.comap Prod.fst measurable_fst)) su =
        (κ_fil su.1).map (Prod.mk su) := by
      ext A hA; rw [Kernel.id_prod_apply' _ su hA, Kernel.comap_apply,
        Measure.map_apply measurable_prodMk_left hA]
    dsimp only
    rw [Kernel.map_apply _ hm_c, hprod, Measure.map_map hm_c measurable_prodMk_left,
      Measure.map_apply (hm_c.comp measurable_prodMk_left) (measurable_prodMk_left hB),
      Kernel.comap_apply]; rfl
  have hcd_cost := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (hX := hm_su_z) (hY := hm_c_z) hcost_eq
  rw [← statStateActionMarginal_def, hSA] at hcd_cost
  refine ⟨hcd_cost.mono fun su hsu ↦ ?_, ?_⟩
  · rw [statStageCost_def, hsu, Kernel.map_apply _ hm_c,
      show (fun r : ℝ ↦ r) = id from rfl,
      integral_map hm_c.aemeasurable measurable_id.aestronglyMeasurable]
    dsimp only [id_eq]
    have hprod : (Kernel.id ×ₖ (κ_fil.comap Prod.fst measurable_fst)) su =
        (κ_fil su.1).map (Prod.mk su) := by
      ext A hA; rw [Kernel.id_prod_apply' _ su hA, Kernel.comap_apply,
        Measure.map_apply measurable_prodMk_left hA]
    rw [hprod, integral_map measurable_prodMk_left.aemeasurable hm_c.aestronglyMeasurable,
      approxFinMemCost_def, finMemBelCost_apply]
    simp only [hκ_fil_eq]
  · have hm_z1 : Measurable (fun z : FinMemHistory Y U 0 × FinMemHistory Y U 0 × ℝ × U ↦
        z.1) := measurable_fst
    have htr_eq : π_Z.map (fun z ↦ ((z.2.1, z.2.2.2), z.1)) =
        π_Z.map (fun z ↦ (z.2.1, z.2.2.2)) ⊗ₘ approxFinMemKernel P 0 π_X := by
      rw [← statStateActionMarginal_def, hSA]
      dsimp only [π_Z]
      rw [augFinMemStatZLaw_def]
      let f_tr : FinMemHistory Y U 0 × FinMemHistory Y U 0 × ℝ × U →
          (FinMemHistory Y U 0 × U) × FinMemHistory Y U 0 := fun z ↦ ((z.2.1, z.2.2.2), z.1)
      have hm1 : Measurable f_tr := hm_su_z.prodMk hm_z1
      change ((π_aug ⊗ₘ κ).map (augFinMemPairMap P 0)).map f_tr = _
      rw [Measure.map_map hm1 (measurable_augFinMemPairMap P 0)]
      ext B hB
      rw [Measure.map_apply (hm1.comp (measurable_augFinMemPairMap P 0)) hB,
        Measure.compProd_apply ((hm1.comp (measurable_augFinMemPairMap P 0)) hB),
        Measure.compProd_apply hB]
      have hL_fn : ∀ e : FinMemHistory Y U 0 × X × U,
          κ e (Prod.mk e ⁻¹' ((f_tr ∘ augFinMemPairMap P 0) ⁻¹' B)) =
          ∫⁻ x', ∫⁻ y', B.indicator 1 ((e.1, e.2.2), h0Of y') ∂(P.O x')
            ∂(P.T (e.2.1, e.2.2)) := fun e ↦ by
        rw [hκ_factor, Kernel.comap_apply,
          Kernel.comp_apply' _ _ _ (measurable_prodMk_left ((hm1.comp
            (measurable_augFinMemPairMap P 0)) hB))]
        refine lintegral_congr_ae (.of_forall fun x' ↦ ?_)
        dsimp only
        rw [hfull_apply x' (measurable_prodMk_left ((hm1.comp
          (measurable_augFinMemPairMap P 0)) hB))]
        refine lintegral_congr_ae (.of_forall fun y' ↦ ?_)
        have hind : ∀ u',
            (Prod.mk e ⁻¹' ((f_tr ∘ augFinMemPairMap P 0) ⁻¹' B)).indicator
              (1 : FinMemHistory Y U 0 × X × U → ℝ≥0∞) (h0Of y', x', u') =
              B.indicator 1 ((e.1, e.2.2), h0Of y') := fun u' ↦ by
          rw [Set.indicator_apply, Set.indicator_apply]
          simp only [Set.mem_preimage, Function.comp_apply, augFinMemPairMap_apply, f_tr]; rfl
        simp_rw [hind, lintegral_const, measure_univ, mul_one]
      simp_rw [hL_fn]
      have hm_step : Measurable (fun p : (FinMemHistory Y U 0 × U) × X ↦
          ∫⁻ x', ∫⁻ y', B.indicator 1 (p.1, h0Of y') ∂(P.O x') ∂(P.T (p.2, p.1.2))) := by
        let kT : Kernel ((FinMemHistory Y U 0 × U) × X) X :=
          P.T.comap (fun p : (FinMemHistory Y U 0 × U) × X ↦ (p.2, p.1.2)) (by fun_prop)
        have hm_ind : Measurable (fun q : ((FinMemHistory Y U 0 × U) × X × X) × Y ↦
            B.indicator (1 : (FinMemHistory Y U 0 × U) × FinMemHistory Y U 0 → ℝ≥0∞)
              (q.1.1, h0Of q.2)) :=
          (measurable_const.indicator hB).comp ((measurable_fst.comp measurable_fst).prodMk
            (hh0Of.comp measurable_snd))
        have hm_y : Measurable (fun q : ((FinMemHistory Y U 0 × U) × X) × X ↦
            ∫⁻ y', B.indicator (1 : (FinMemHistory Y U 0 × U) × FinMemHistory Y U 0 → ℝ≥0∞)
              (q.1.1, h0Of y') ∂(P.O q.2)) :=
          (hm_ind.comp (by fun_prop :
            Measurable fun q : (((FinMemHistory Y U 0 × U) × X) × X) × Y ↦
              ((q.1.1.1, (q.1.1.2, q.1.2)), q.2))).lintegral_kernel_prod_right'
            (κ := P.O.comap Prod.snd measurable_snd)
        exact hm_y.lintegral_kernel_prod_right' (κ := kT)
      have hmap_lhs : ∫⁻ e, (∫⁻ x', ∫⁻ y', B.indicator 1 ((e.1, e.2.2), h0Of y') ∂(P.O x')
            ∂(P.T (e.2.1, e.2.2))) ∂π_aug =
          ∫⁻ su, ∫⁻ x, (∫⁻ x', ∫⁻ y', B.indicator 1 (su, h0Of y') ∂(P.O x') ∂(P.T (x, su.2)))
            ∂(κ_fil su.1) ∂(μH ⊗ₘ γ0) := by
        rw [← lintegral_map hm_step hm_ehu, hπ_dis, Measure.lintegral_compProd hm_step]
        refine lintegral_congr_ae (.of_forall fun su ↦ ?_); dsimp only; rw [Kernel.comap_apply]
      rw [hmap_lhs]
      refine lintegral_congr_ae (.of_forall fun su ↦ ?_)
      dsimp only
      have hsh : shiftHistory su.1 su.2 = h0Of := funext fun y ↦ hshift0 su.1 su.2 y
      have hm_sh_su : Measurable (shiftHistory su.1 su.2) :=
        measurable_shiftHistory.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))
      rw [show (approxFinMemKernel P 0 π_X) su = (approxFinMemKernel P 0 π_X) (su.1, su.2) from rfl,
        approxFinMemKernel_eq_nextObs_map,
        Measure.map_apply hm_sh_su (measurable_prodMk_left hB),
        ← lintegral_indicator_one (hm_sh_su (measurable_prodMk_left hB))]
      have hind_sh : ∀ y', ((shiftHistory su.1 su.2) ⁻¹' (Prod.mk su ⁻¹' B)).indicator
          (1 : Y → ℝ≥0∞) y' = B.indicator 1 (su, h0Of y') := fun y' ↦ by
        rw [hsh]; rfl
      simp_rw [hind_sh]
      have hno : nextObsKernel P 0 ((π_X, su.1), su.2) =
          (P.O ∘ₖ P.T) ∘ₘ ((κ_fil su.1).prod (Measure.dirac su.2)) := by
        rw [nextObsKernel_def, Kernel.comp_apply]
        congr 1
        rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.deterministic_apply]
        dsimp only [κ_fil]; rw [Kernel.comap_apply, Subsingleton.elim su.1.2 Fin.elim0]
      have hm_ind_y : Measurable (fun y' : Y ↦ B.indicator
          (1 : (FinMemHistory Y U 0 × U) × FinMemHistory Y U 0 → ℝ≥0∞) (su, h0Of y')) :=
        (measurable_const.indicator hB).comp (measurable_const.prodMk hh0Of)
      have hm_pt : Measurable (fun p : X × U ↦ ∫⁻ y', B.indicator
          (1 : (FinMemHistory Y U 0 × U) × FinMemHistory Y U 0 → ℝ≥0∞) (su, h0Of y')
            ∂((P.O ∘ₖ P.T) p)) :=
        (hm_ind_y.comp measurable_snd).lintegral_kernel_prod_right' (κ := P.O ∘ₖ P.T)
      have hlp := lintegral_prod (fun p : X × U ↦ ∫⁻ y', B.indicator
        (1 : (FinMemHistory Y U 0 × U) × FinMemHistory Y U 0 → ℝ≥0∞) (su, h0Of y')
          ∂((P.O ∘ₖ P.T) p)) hm_pt.aemeasurable (μ := κ_fil su.1) (ν := Measure.dirac su.2)
      rw [hno, Measure.lintegral_bind (Kernel.aemeasurable _) hm_ind_y.aemeasurable, hlp]
      refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [lintegral_dirac'
        (f := fun u ↦ ∫⁻ y', B.indicator 1 (su, h0Of y') ∂((P.O ∘ₖ P.T) (x, u)))
        su.2 (hm_pt.comp measurable_prodMk_left),
        Kernel.lintegral_comp P.O P.T (x, su.2) hm_ind_y]
    have hcd_tr := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (hX := hm_su_z) (hY := hm_z1) htr_eq
    rw [← statStateActionMarginal_def, hSA] at hcd_tr
    exact hcd_tr.mono fun su hsu ↦ by rw [statTransKernel_def]; exact hsu

/-- **Sharp Repair A (Exact Theorem 3 for memory $N = 0$)**: when $N = 0$, the stationary
conditional cost and transition kernel agree $(\pi_H \otimes \gamma^0)$-a.e. with the
$\pi_X$-approximate finite-memory MDP `(approxFinMemCost P 0 π_X, approxFinMemKernel P 0 π_X)`,
so the TD(0) fixed point $\theta^*$ satisfies the paper's exact Theorem 3 bound. -/
theorem thm3_repaired_zero_memory {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U] {d : ℕ} [NeZero d]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M)
    (γInit : InitPolicy Y U 0) (γ0 : Kernel (FinMemHistory Y U 0) U) [IsMarkovKernel γ0]
    {π_aug : Measure (FinMemHistory Y U 0 × X × U)} [IsProbabilityMeasure π_aug]
    (hinv : (augFinMemKernel P 0 γ0).Invariant π_aug)
    (π_X : ProbabilityMeasure X) (hπ_X : (π_X : Measure X) = π_aug.map (fun e ↦ e.2.1))
    {φ : Fin d → FinMemHistory Y U 0 → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal (augFinMemStatZLaw P 0 γ0 π_aug)) φ)
    {hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂(augFinMemStatZLaw P 0 γ0 π_aug), |z.2.2.1| ≤ M'}
    {lam : ℝ} (hlam : 0 ≤ lam) (hnear : IsNearLinearApproxPOMDPValue P 0 π_X γ0 φ lam)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hfix : projectedPolicyBellmanLp hφ (isStationaryPolicyConsistent_augFinMem P 0 γ0 hinv)
        hc_bdd P.β (featureToLp (statStateMarginal (augFinMemStatZLaw P 0 γ0 π_aug)) hφ θStar) =
      featureToLp (statStateMarginal (augFinMemStatZLaw P 0 γ0 π_aug)) hφ θStar) :
    ∫ z, |belPolicyValue P 0 (γ0.comap Prod.snd measurable_snd) z -
        linearApprox φ θStar z.2| ∂(initBelLaw P 0 μ₀ γInit) ≤
      (M / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P 0 μ₀ π_X t +
        lam * (1 + ((2 - P.β) / (1 - P.β)) *
          √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix
            (statStateMarginal (augFinMemStatZLaw P 0 γ0 π_aug)) φ))) := by
  let π_Z := augFinMemStatZLaw P 0 γ0 π_aug
  let μS := statStateMarginal π_Z
  have hcons := isStationaryPolicyConsistent_augFinMem P 0 γ0 hinv
  obtain ⟨hcost_ae, htr_ae⟩ := zero_mem_augFinMem_statModel_ae_eq P γ0 hinv π_X hπ_X
  let J := approxPolicyValue P 0 π_X γ0
  have hJ_eq : J = mdpPolicyValue (approxFinMemCost P 0 π_X) (approxFinMemKernel P 0 π_X)
      γ0 P.β := funext (approxPolicyValue_def P 0 π_X γ0)
  have hJ_m : Measurable J := by
    rw [hJ_eq]; exact measurable_mdpPolicyValue (measurable_approxFinMemCost P 0 π_X hM)
      (abs_approxFinMemCost_le P 0 π_X hM) P.hβ_nonneg P.hβ_lt_one
  have hJ_b : ∀ h, |J h| ≤ M / (1 - P.β) := by
    rw [hJ_eq]; exact abs_mdpPolicyValue_le (abs_approxFinMemCost_le P 0 π_X hM)
      P.hβ_nonneg P.hβ_lt_one
  have hJ_L2 : MemLp J 2 μS :=
    MemLp.of_bound hJ_m.aestronglyMeasurable (M / (1 - P.β)) (ae_of_all _ fun h ↦ by
      rw [Real.norm_eq_abs]; exact hJ_b h)
  let J_Lp := hJ_L2.toLp J
  have hTJ : statPolicyBellmanLp hcons hc_bdd P.β J_Lp = J_Lp := by
    have hfp := approxBellmanOp_approxPolicyValue_eq P 0 π_X γ0 hM
    have hJ_ae_su : ∀ᵐ su ∂(μS ⊗ₘ γ0),
        ∫ s₁, (J_Lp : FinMemHistory Y U 0 → ℝ) s₁ ∂(statTransKernel π_Z su) =
          ∫ s₁, J s₁ ∂(approxFinMemKernel P 0 π_X su) := by
      have hae : (J_Lp : FinMemHistory Y U 0 → ℝ) =ᵐ[statTransKernel π_Z ∘ₘ (μS ⊗ₘ γ0)] J := by
        rw [statTransKernel_comp_compProd_eq hcons]; exact hJ_L2.coeFn_toLp
      filter_upwards [Measure.ae_ae_of_ae_comp hae, htr_ae] with su h1 h2
      rw [h2]; exact integral_congr_ae (by rwa [← h2])
    refine Lp.ext ?_
    filter_upwards [statPolicyBellmanLp_coeFn hcons hc_bdd P.β J_Lp, hJ_L2.coeFn_toLp,
      Measure.ae_ae_of_ae_compProd hcost_ae, Measure.ae_ae_of_ae_compProd hJ_ae_su]
      with h hT hJ hc_h hj_h
    rw [hT, hJ, policyBellmanFun_apply]
    have hu_eq : ∫ u, (statStageCost π_Z h u +
        P.β * ∫ s₁, (J_Lp : FinMemHistory Y U 0 → ℝ) s₁ ∂(statTransKernel π_Z (h, u))) ∂(γ0 h) =
        ∫ u, (approxFinMemCost P 0 π_X h u +
          P.β * ∫ s₁, J s₁ ∂(approxFinMemKernel P 0 π_X (h, u))) ∂(γ0 h) :=
      integral_congr_ae ((hc_h.and hj_h).mono fun u ⟨hu1, hu2⟩ ↦ by dsimp only; rw [hu1, hu2])
    rw [hu_eq, ← approxBellmanOp_apply, congrFun hfp h]
  obtain ⟨θHat, hθHat⟩ := isNearLinearApproxPOMDPValue_iff.mp hnear
  have huni_raw := abs_sub_linearApprox_le_of_fixedPt hφ hind hcons P.hβ_nonneg P.hβ_lt_one
    hlam hTJ hJ_L2 hθHat hfix
  have huni : ∀ h : FinMemHistory Y U 0, |J h - linearApprox φ θStar h| ≤
      lam * (1 + ((2 - P.β) / (1 - P.β)) *
        √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix μS φ))) := fun h ↦ by
    simpa [J_Lp, sub_self, norm_zero, mul_zero, add_zero] using huni_raw h
  let ν₀ := initBelLaw P 0 μ₀ γInit
  let Jbel := belPolicyValue P 0 (γ0.comap Prod.snd measurable_snd)
  let V := linearApprox φ θStar
  have hJbel_eq : Jbel = mdpPolicyValue (finMemBelCost P 0) (finMemBelKernel P 0)
      (γ0.comap Prod.snd measurable_snd) P.β := funext (belPolicyValue_def P 0 _)
  have hJbel_m : Measurable Jbel := by
    rw [hJbel_eq]; exact measurable_mdpPolicyValue (measurable_finMemBelCost P 0 hM)
      (abs_finMemBelCost_le P 0 hM) P.hβ_nonneg P.hβ_lt_one
  have hJbel_b : ∀ z, |Jbel z| ≤ M / (1 - P.β) := by
    rw [hJbel_eq]; exact abs_mdpPolicyValue_le (abs_finMemBelCost_le P 0 hM)
      P.hβ_nonneg P.hβ_lt_one
  have hV_m : Measurable V := measurable_linearApprox hφ θStar
  have hV_b : ∀ h, |V h| ≤ ∑ i : Fin d, |θStar.ofLp i| := abs_linearApprox_le hφ θStar
  have hI0 : Integrable (fun z ↦ |Jbel z - V z.2|) ν₀ :=
    int_abs_sub hJbel_m (hV_m.comp measurable_snd) hJbel_b (fun z ↦ hV_b z.2)
  have hI1 : Integrable (fun z ↦ |J z.2 - Jbel z|) ν₀ :=
    int_abs_sub (hJ_m.comp measurable_snd) hJbel_m (fun z ↦ hJ_b z.2) hJbel_b
  have hI2 : Integrable (fun z ↦ |J z.2 - V z.2|) ν₀ :=
    int_abs_sub (hJ_m.comp measurable_snd) (hV_m.comp measurable_snd)
      (fun z ↦ hJ_b z.2) (fun z ↦ hV_b z.2)
  have hint_tri : ∫ z, |Jbel z - V z.2| ∂ν₀ ≤ ∫ z, |J z.2 - Jbel z| ∂ν₀ +
      ∫ z, |J z.2 - V z.2| ∂ν₀ := by
    have hsum12 : Integrable (fun z ↦ |J z.2 - Jbel z| + |J z.2 - V z.2|) ν₀ := hI1.add hI2
    refine (integral_mono hI0 hsum12 fun z ↦ ?_).trans_eq (integral_add hI1 hI2)
    rw [abs_sub_comm (J z.2) (Jbel z)]
    exact abs_sub_le (Jbel z) (J z.2) (V z.2)
  have hb1 := cont_bound_policy P 0 μ₀ π_X hM γInit γ0
  have hb2 : ∫ z, |J z.2 - V z.2| ∂ν₀ ≤ lam * (1 + ((2 - P.β) / (1 - P.β)) *
      √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix μS φ))) :=
    (integral_mono hI2 (integrable_const _) fun z ↦ huni z.2).trans_eq (by simp)
  linarith

end Assumption8AndThm3Repairs

end Papers.arxiv_2601_00151
