module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v2),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.WCCCP
public import Papers.arxiv_2606_27767.MMDDecomposition
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.GeneralizedGeodesic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.GeneralizedGeodesic.Stability

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Convex.Superlinear
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy

/-!
# Nonsmooth WCCCP Rates and Generalized Geodesics on $\mathcal{P}_2(\mathbb{R}^d)$

This module formalizes two v2 additions and strengthenings from Clément Bonet,
Pierre-Cyril Aubin-Frankowski, and Youssef Mroueh, *Difference of Convex Programming in the
Wasserstein Space with Applications to MMD Optimization* (`arXiv:2606.27767v2`):

1. **Nonsmooth strengthening of Proposition 5**:
   `Papers.arxiv_2606_27767.wcccpGap_ge_of_isTotallyConvexCurveOn`,
   `Papers.arxiv_2606_27767.prop_cv_convexity_nonsmooth_on`, and
   `Papers.arxiv_2606_27767.prop_cv_convexity_nonsmooth`, deriving the step-size bound without
   assuming W-differentiability of $\mathcal{F}^+$.
2. **Convergence along generalized geodesics**:
   `Papers.arxiv_2606_27767.negEntropyP2`, `Papers.arxiv_2606_27767.IsWCCCPStepEReal`,
   `Papers.arxiv_2606_27767.IsWCCCPSeqEReal`,
   `Papers.arxiv_2606_27767.IsConvexAlongGeneralizedGeodesics`,
   `Papers.arxiv_2606_27767.prop_cv_generalized_geodesics`,
   `Papers.arxiv_2606_27767.prop_cv_generalized_geodesics_of_lip`, and the intended-domain
   non-vacuity witness `Papers.arxiv_2606_27767.nonvacuous_cv_generalized_geodesics`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_27767

/-! ### 1. Nonsmooth Strengthening of Proposition 5 -/

section NonsmoothConvexity

theorem IsTotallyConvexCurve.to_on {d : ℕ} {α : ℝ} {F : P2 d → ℝ}
    (h : IsTotallyConvexCurve α F) (S : Set (P2 d)) : IsTotallyConvexCurveOn S α F :=
  isTotallyConvexCurveOn_iff.mpr fun μ T U t _ _ _ ht ↦ (isTotallyConvexCurve_iff.mp h) μ T U t ht

/-- **Nonsmooth surrogate gap lower bound** (`appendix.tex`, lines 757–780): if
$\mathcal{F}^+$ is $\alpha_+$-totally convex along $L^2$-curves on $S$ (with no W-differentiability
assumption on $\mathcal{F}^+$), then at any WCCCP step $(\mu, \mu_{\mathrm{next}}, T)$ with
$\mu, \mu_{\mathrm{next}} \in S$, we have $C(\mu) \ge \frac{\alpha_+}{2}\|T - \mathrm{id}\|^2$. -/
theorem wcccpGap_ge_of_isTotallyConvexCurveOn {d : ℕ} {S : Set (P2 d)}
    {F Fp Fm : P2 d → ℝ} {αp : ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hFp_conv : IsTotallyConvexCurveOn S αp Fp) (hF : ∀ ν, F ν = Fp ν - Fm ν)
    (hstep : IsWCCCPStep Fp Fm μ μNext T) (hμ : μ ∈ S) (hμNext : μNext ∈ S) :
    (αp / 2) * ‖T - idLp μ‖ ^ 2 ≤ wcccpGap F Fp Fm μ := by
  have ⟨hmin_step, hpush_eq⟩ := isWCCCPStep_iff.mp hstep
  let g : ℝ → ℝ := fun t ↦ wcccpSubObj Fp Fm μ ((1 - t) • T + t • idLp μ) - Fm μ
  have hg0 : g 0 = wcccpSubObj Fp Fm μ T - Fm μ := by
    simp only [g, sub_zero, one_smul, zero_smul, add_zero]
  have hg1 : g 1 = Fp μ - Fm μ := by
    simp only [g, sub_self, zero_smul, one_smul, zero_add, wcccpSubObj_idLp]
  have hgap_eq : wcccpGap F Fp Fm μ = g 1 - g 0 := by
    rw [wcccpGap_eq_of_step hF hstep, hg1, hg0, wcccpSubObj_def, hpush_eq]
    have hneg : idLp μ - T = -(T - idLp μ) := by abel
    rw [hneg, inner_neg_right]
    ring
  have hmin : ∀ t : ℝ, g 0 ≤ g t := fun t ↦ by
    rw [hg0]
    exact sub_le_sub_right (hmin_step (Set.mem_univ _)) _
  have hlin : ∀ t : ℝ, (1 - t) • T + t • idLp μ - idLp μ = (1 - t) • (T - idLp μ) := fun t ↦ by
    calc (1 - t) • T + t • idLp μ - idLp μ
        = (1 - t) • T + t • idLp μ - ((1 - t) + t) • idLp μ := by rw [sub_add_cancel, one_smul]
      _ = (1 - t) • (T - idLp μ) := by module
  have hpushT : pushforwardP2 μ T ∈ S := hpush_eq ▸ hμNext
  have hpushId : pushforwardP2 μ (idLp μ) ∈ S := by
    simpa only [pushforwardP2_idLp] using hμ
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      αp * ((1 - t) / 2) * ‖T - idLp μ‖ ^ 2 ≤ wcccpGap F Fp Fm μ := fun t ht ↦ by
    have hcurve := (isTotallyConvexCurveOn_iff.mp hFp_conv) μ T (idLp μ) t
      hμ hpushT hpushId ⟨ht.1.le, ht.2.le⟩
    have hgt : g t ≤ (1 - t) * g 0 + t * g 1 - αp * (t * (1 - t) / 2) * ‖T - idLp μ‖ ^ 2 := by
      rw [hg0, hg1]
      dsimp only [g]
      rw [wcccpSubObj_def, wcccpSubObj_def, hlin t, inner_smul_right]
      rw [pushforwardP2_idLp] at hcurve
      linarith
    have hmul : t * (αp * ((1 - t) / 2) * ‖T - idLp μ‖ ^ 2) ≤ t * wcccpGap F Fp Fm μ := by
      rw [hgap_eq]
      linarith [hmin t, hgt]
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ αp * ((1 - t) / 2) * ‖T - idLp μ‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((αp / 2) * ‖T - idLp μ‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ αp * ((1 - t) / 2) * ‖T - idLp μ‖ ^ 2) := by fun_prop
    have heq0 : αp * ((1 - (0 : ℝ)) / 2) * ‖T - idLp μ‖ ^ 2 = (αp / 2) * ‖T - idLp μ‖ ^ 2 := by
      ring
    rw [← heq0]
    exact hcont.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)

/-- **Proposition 5 (`\label{prop:cv_convexity}` — Nonsmooth Subset Form)**:
the step-size convergence bound Eq. (16) holds assuming only curve-based $\alpha_+$-total
convexity of $\mathcal{F}^+$ on $S$ (`IsTotallyConvexCurveOn S αp Fp`), without any
W-differentiability assumption on $\mathcal{F}^+$. W-differentiability and the Lipschitz
gradient condition are needed only for the gradient-norm bound Eq. (18). -/
theorem prop_cv_convexity_nonsmooth_on {d : ℕ} {S : Set (P2 d)} {F Fp Fm : P2 d → ℝ}
    {αp αm : ℝ} {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hsum : 0 < αp + αm) (hF : ∀ ν, F ν = Fp ν - Fm ν)
    (hseq : IsWCCCPSeq Fp Fm μSeq TSeq) (hmem : ∀ k, μSeq k ∈ S)
    (hFp_conv : IsTotallyConvexCurveOn S αp Fp) (hFm_conv : IsTotallyConvexOn S αm Fm)
    {K : ℕ} (hK : 1 ≤ K) :
    (finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
        finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ∧
      finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
        (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K)) ∧
      (∀ (L : ℝ),
        (∀ k, HasLiftedGradAt Fp (μSeq k) (TSeq k)) →
        (∀ k, ‖compLp (TSeq k) (wassersteinGrad Fp (pushforwardP2 (μSeq k) (TSeq k))) -
          wassersteinGrad Fp (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖) →
        (∀ k, IsWDifferentiableAt Fp (μSeq k)) →
        (∀ k, IsWDifferentiableAt Fm (μSeq k)) →
        finMin hK (fun k ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2) ≤
          (2 * L ^ 2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K)) := by
  have hstep_bound : ∀ k, ‖TSeq k - idLp (μSeq k)‖ ^ 2 ≤
      (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1))) := fun k ↦ by
    have hk := isWCCCPSeq_apply hseq k
    have hdesc := (prop_descent_lemma hF hk).1
    have hpush_eq : pushforwardP2 (μSeq k) (TSeq k) = μSeq (k + 1) :=
      (isWCCCPStep_iff.mp hk).2.symm
    have hp := wcccpGap_ge_of_isTotallyConvexCurveOn hFp_conv hF hk (hmem k) (hmem (k + 1))
    have hm := (isTotallyConvexOn_iff.mp hFm_conv) (μSeq k) (TSeq k) (idLp (μSeq k)) (hmem k)
      (hpush_eq ▸ hmem (k + 1)) (by simpa only [pushforwardP2_idLp] using hmem k)
    have hcomb : ((αp + αm) / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2 ≤
        F (μSeq k) - F (μSeq (k + 1)) := by
      linarith
    have hpos : 0 < (αp + αm) / 2 := half_pos hsum
    calc ‖TSeq k - idLp (μSeq k)‖ ^ 2
        = (2 / (αp + αm)) * (((αp + αm) / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2) := by field_simp
      _ ≤ (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hmin_T : finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
      (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
    calc finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2)
        ≤ finMin hK (fun k ↦ (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1)))) :=
          finMin_mono hK fun k _ ↦ hstep_bound k
      _ ≤ (∑ k ∈ Finset.range K, (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1)))) / K :=
          finMin_le_avg hK _
      _ = (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ F (μSeq k)) K, mul_div_assoc]
  have hdist_le : finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
      finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) := by
    refine finMin_mono hK fun k _ ↦ ?_
    rw [(isWCCCPStep_iff.mp (isWCCCPSeq_apply hseq k)).2, dist_comm]
    exact pow_le_pow_left₀ dist_nonneg (dist_pushforwardP2_idLp (μSeq k) (TSeq k)) 2
  refine ⟨⟨hdist_le, hmin_T⟩, fun L hFp hLip hFp_diff hFm_diff ↦ ?_⟩
  have hF_eq : F = fun ν ↦ Fp ν - Fm ν := funext hF
  have hgrad_bound : ∀ k, ‖wassersteinGrad F (μSeq k)‖ ^ 2 ≤
      L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2 := fun k ↦ by
    have hgrad_eq : wassersteinGrad F (μSeq k) =
        wassersteinGrad Fp (μSeq k) - wassersteinGrad Fm (μSeq k) := by
      rw [hF_eq]; exact wassersteinGrad_sub (hFp_diff k) (hFm_diff k)
    have hfoc := wcccpStep_foc (isWCCCPSeq_apply hseq k) (hFp k)
    have hnorm : ‖wassersteinGrad F (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖ := by
      rw [hgrad_eq, ← hfoc, norm_sub_rev]
      exact hLip k
    calc ‖wassersteinGrad F (μSeq k)‖ ^ 2
        ≤ (L * ‖TSeq k - idLp (μSeq k)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2 := by ring
  calc finMin hK (fun k ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2)
      ≤ finMin hK (fun k ↦ L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2) :=
        finMin_mono hK fun k _ ↦ hgrad_bound k
    _ ≤ (∑ k ∈ Finset.range K, L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2) / K :=
        finMin_le_avg hK _
    _ = L ^ 2 * ((∑ k ∈ Finset.range K, ‖TSeq k - idLp (μSeq k)‖ ^ 2) / K) := by
        rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ L ^ 2 * ((∑ k ∈ Finset.range K,
          (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1)))) / K) := by
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hstep_bound k)
            (Nat.cast_nonneg K)) (sq_nonneg L)
    _ = (2 * L ^ 2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ F (μSeq k)) K]
        ring

/-- **Proposition 5 (`\label{prop:cv_convexity}` — Nonsmooth Global Form)**: global version on
$\mathcal{P}_2(\mathbb{R}^d)$ deduced from `prop_cv_convexity_nonsmooth_on`. -/
theorem prop_cv_convexity_nonsmooth {d : ℕ} {F Fp Fm : P2 d → ℝ} {αp αm : ℝ}
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hsum : 0 < αp + αm) (hF : ∀ ν, F ν = Fp ν - Fm ν)
    (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hFp_conv : IsTotallyConvexCurve αp Fp) (hFm_conv : IsTotallyConvex αm Fm)
    {K : ℕ} (hK : 1 ≤ K) :
    (finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
        finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ∧
      finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
        (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K)) ∧
      (∀ (L : ℝ),
        (∀ k, HasLiftedGradAt Fp (μSeq k) (TSeq k)) →
        (∀ k, ‖compLp (TSeq k) (wassersteinGrad Fp (pushforwardP2 (μSeq k) (TSeq k))) -
          wassersteinGrad Fp (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖) →
        (∀ k, IsWDifferentiableAt Fp (μSeq k)) →
        (∀ k, IsWDifferentiableAt Fm (μSeq k)) →
        finMin hK (fun k ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2) ≤
          (2 * L ^ 2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K)) :=
  prop_cv_convexity_nonsmooth_on hsum hF hseq (fun _ ↦ Set.mem_univ _)
    (hFp_conv.to_on Set.univ) (hFm_conv.to_on Set.univ) hK

end NonsmoothConvexity

/-! ### 2. Convergence Along Generalized Geodesics (`prop:cv_generalized_geodesics`) -/

section GeneralizedGeodesics

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Euc d ↦ Real.exp (-b * ‖x‖ ^ 2)) MeasureTheory.volume := by
  have hpi : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * y i ^ 2))
      (Measure.pi fun _ : Fin d ↦ (MeasureTheory.volume : Measure ℝ)) :=
    Integrable.fintype_prod (fun _ ↦ integrable_exp_neg_mul_sq hb)
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp : Integrable
      ((fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * y i ^ 2)) ∘
        ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
      MeasureTheory.volume :=
    hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.2 hpi
  refine hcomp.congr (.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, ← Real.exp_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs, Finset.mul_sum]
  rfl

private lemma integrable_sq_norm_of_P2 {d : ℕ} (μ : P2 d) :
    Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) (μ : Measure (Euc d)) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp μ.hasFiniteMoment.memLp_id

/-- Negative differential entropy $\mathcal{H}(\mu) = \int \log(\mathrm{d}\mu/\mathrm{d}\lambda)
\,\mathrm{d}\mu$ on $\mathcal{P}_2(\mathbb{R}^d)$, valued in $[-\infty, +\infty]$ via
`TauCeti.boltzmannEntropy`. -/
noncomputable def negEntropyP2 {d : ℕ} (μ : P2 d) : EReal :=
  TauCeti.boltzmannEntropy MeasureTheory.volume (μ : Measure (Euc d))

theorem negEntropyP2_def {d : ℕ} (μ : P2 d) :
    negEntropyP2 μ = TauCeti.boltzmannEntropy MeasureTheory.volume (μ : Measure (Euc d)) := by
  rw [negEntropyP2]

theorem negEntropyP2_ne_bot {d : ℕ} (μ : P2 d) : negEntropyP2 μ ≠ ⊥ := by
  rw [negEntropyP2_def]
  have hexp : Integrable (fun x : Euc d ↦ Real.exp (-‖x‖ ^ 2)) MeasureTheory.volume := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_norm_sq (d := d) zero_lt_one
  exact TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hexp (integrable_sq_norm_of_P2 μ).neg

theorem negEntropyP2_eq_top_of_not_mem_P2Ac {d : ℕ} {μ : P2 d} (h : μ ∉ P2Ac d) :
    negEntropyP2 μ = ⊤ := by
  rw [negEntropyP2_def]
  exact TauCeti.boltzmannEntropy_of_not_absolutelyContinuous (by simpa [mem_P2Ac_iff] using h)

/-- Extended-real WCCCP majorization subproblem objective on $L^2(\mu)$:
$\mathcal{J}(T) := \mathcal{F}^+(T_\# \mu) - \langle \nabla_{W_2}\mathcal{F}^-(\mu),
T - \mathrm{id}\rangle_{L^2(\mu)}$. -/
noncomputable def wcccpSubObjEReal {d : ℕ} (Fp : P2 d → EReal) (Fm : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : EReal :=
  Fp (pushforwardP2 μ T) - ((inner ℝ (wassersteinGrad Fm μ) (T - idLp μ) : ℝ) : EReal)

@[simp]
theorem wcccpSubObjEReal_def {d : ℕ} (Fp : P2 d → EReal) (Fm : P2 d → ℝ) (μ : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    wcccpSubObjEReal Fp Fm μ T =
      Fp (pushforwardP2 μ T) - ((inner ℝ (wassersteinGrad Fm μ) (T - idLp μ) : ℝ) : EReal) := by
  rw [wcccpSubObjEReal]

theorem wcccpSubObjEReal_idLp {d : ℕ} (Fp : P2 d → EReal) (Fm : P2 d → ℝ) (μ : P2 d) :
    wcccpSubObjEReal Fp Fm μ (idLp μ) = Fp μ := by
  simp [wcccpSubObjEReal_def, pushforwardP2_idLp]

/-- One iteration of WCCCP for an extended-real-valued $\mathcal{F}^+ : \mathcal{P}_2(\mathbb{R}^d)
\to [-\infty, +\infty]$. -/
def IsWCCCPStepEReal {d : ℕ} (Fp : P2 d → EReal) (Fm : P2 d → ℝ) (μ μNext : P2 d)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) : Prop :=
  IsMinOn (wcccpSubObjEReal Fp Fm μ) Set.univ T ∧ μNext = pushforwardP2 μ T

@[simp]
theorem isWCCCPStepEReal_iff {d : ℕ} {Fp : P2 d → EReal} {Fm : P2 d → ℝ} {μ μNext : P2 d}
    {T : Lp (Euc d) 2 (μ : Measure (Euc d))} :
    IsWCCCPStepEReal Fp Fm μ μNext T ↔
      IsMinOn (wcccpSubObjEReal Fp Fm μ) Set.univ T ∧ μNext = pushforwardP2 μ T :=
  Iff.rfl

/-- A sequence of extended-real WCCCP iterates $(\mu_k, T_k)_{k \ge 0}$. -/
def IsWCCCPSeqEReal {d : ℕ} (Fp : P2 d → EReal) (Fm : P2 d → ℝ) (μSeq : ℕ → P2 d)
    (TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))) : Prop :=
  ∀ k : ℕ, IsWCCCPStepEReal Fp Fm (μSeq k) (μSeq (k + 1)) (TSeq k)

theorem isWCCCPSeqEReal_apply {d : ℕ} {Fp : P2 d → EReal} {Fm : P2 d → ℝ} {μSeq : ℕ → P2 d}
    {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (h : IsWCCCPSeqEReal Fp Fm μSeq TSeq) (k : ℕ) :
    IsWCCCPStepEReal Fp Fm (μSeq k) (μSeq (k + 1)) (TSeq k) :=
  h k

theorem isWCCCPSeqEReal_of_forall {d : ℕ} {Fp : P2 d → EReal} {Fm : P2 d → ℝ} {μSeq : ℕ → P2 d}
    {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (h : ∀ k : ℕ, IsWCCCPStepEReal Fp Fm (μSeq k) (μSeq (k + 1)) (TSeq k)) :
    IsWCCCPSeqEReal Fp Fm μSeq TSeq :=
  h

/-- $\alpha$-convexity of $\mathcal{F}^+ : \mathcal{P}_2(\mathbb{R}^d) \to [-\infty, +\infty]$
along all generalized geodesics based at every absolutely continuous measure
$\sigma \in \mathcal{P}_{\mathrm{ac}}(\mathbb{R}^d)$. -/
def IsConvexAlongGeneralizedGeodesics {d : ℕ} (α : ℝ) (Fp : P2 d → EReal) : Prop :=
  ∀ σ : P2 d, σ ∈ P2Ac d → TauCeti.ConvexAlongGeneralizedGeodesics α Fp σ

@[simp]
theorem isConvexAlongGeneralizedGeodesics_iff {d : ℕ} {α : ℝ} {Fp : P2 d → EReal} :
    IsConvexAlongGeneralizedGeodesics α Fp ↔
      ∀ σ : P2 d, σ ∈ P2Ac d → TauCeti.ConvexAlongGeneralizedGeodesics α Fp σ :=
  Iff.rfl

private lemma strongConvexOn_bregman_ge {d : ℕ} {V : Euc d → ℝ} {α : ℝ}
    (hV_cd : ContDiff ℝ 1 V) (hV_sc : StrongConvexOn Set.univ α V) (x y : Euc d) :
    V x + ⟪∇ V x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ V y := by
  have hd : HasFDerivWithinAt V (InnerProductSpace.toDual ℝ (Euc d) (∇ V x)) Set.univ x :=
    (hV_cd.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have h := hV_sc.add_add_le_of_hasFDerivWithinAt (Set.mem_univ x) (Set.mem_univ y) hd
  simpa only [InnerProductSpace.toDual_apply_apply] using h

private lemma strongConvexOn_norm_le_grad_sub {d : ℕ} {V : Euc d → ℝ} {α : ℝ}
    (hV_cd : ContDiff ℝ 1 V) (hV_sc : StrongConvexOn Set.univ α V) (x y : Euc d) :
    α * ‖y - x‖ ≤ ‖∇ V y - ∇ V x‖ := by
  have h1 := strongConvexOn_bregman_ge hV_cd hV_sc x y
  have h2 := strongConvexOn_bregman_ge hV_cd hV_sc y x
  have hsub : x - y = -(y - x) := by abel
  rw [hsub, inner_neg_right, norm_neg] at h2
  have hmono : α * ‖y - x‖ ^ 2 ≤ ⟪∇ V y - ∇ V x, y - x⟫ := by
    rw [inner_sub_left]; linarith
  have hcs := le_trans hmono (real_inner_le_norm (∇ V y - ∇ V x) (y - x))
  rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · nlinarith

private lemma strongConvexOn_gradient_surjective {d : ℕ} {V : Euc d → ℝ} {α : ℝ}
    (hα : 0 < α) (hV_cd : ContDiff ℝ 1 V) (hV_sc : StrongConvexOn Set.univ α V) :
    Function.Surjective (∇ V) := by
  intro y
  have hsup : Tendsto (fun x : Euc d ↦ V x / ‖x‖) (cocompact (Euc d)) atTop := by
    have hlow : ∀ᶠ x : Euc d in cocompact (Euc d),
        (α / 2) * ‖x‖ - ‖∇ V 0‖ - |V 0| ≤ V x / ‖x‖ := by
      filter_upwards [(tendsto_norm_cocompact_atTop (E := Euc d)).eventually_ge_atTop (1 : ℝ)]
        with x hx
      have hb := strongConvexOn_bregman_ge hV_cd hV_sc 0 x; rw [sub_zero] at hb
      exact (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hx)).2
        (by nlinarith [abs_real_inner_le_norm (∇ V 0) x, neg_abs_le (V 0), abs_nonneg (V 0),
          neg_abs_le ⟪∇ V 0, x⟫])
    exact tendsto_atTop_mono' _ hlow
      ((((tendsto_norm_cocompact_atTop (E := Euc d)).const_mul_atTop (half_pos hα)).atTop_add
        (tendsto_const_nhds (x := -‖∇ V 0‖))).atTop_add (tendsto_const_nhds (x := -|V 0|)))
  obtain ⟨x, hx⟩ := TauCeti.exists_isMinOn_sub_of_superlinear hV_cd.continuous hsup (innerSL ℝ y)
  refine ⟨x, ext_inner_right ℝ fun v ↦ ?_⟩
  have hloc : IsLocalMin (fun z : Euc d ↦ V z - ⟪y, z⟫) x :=
    Filter.Eventually.of_forall fun z ↦ hx (Set.mem_univ z)
  have hfderiv : HasFDerivAt (fun z : Euc d ↦ V z - ⟪y, z⟫)
      (InnerProductSpace.toDual ℝ (Euc d) (∇ V x) - innerSL ℝ y) x :=
    (hV_cd.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.sub (innerSL ℝ y).hasFDerivAt
  have hv := ContinuousLinearMap.ext_iff.mp (hfderiv.fderiv.symm.trans hloc.fderiv_eq_zero) v
  simpa only [sub_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    zero_apply, sub_eq_zero] using hv

private lemma pushforwardP2_gradient_mem_P2Ac {d : ℕ} {V : Euc d → ℝ} {α : ℝ}
    (hα : 0 < α) (hV_cd : ContDiff ℝ 1 V) (hV_sc : StrongConvexOn Set.univ α V)
    {μ : P2 d} (hμ_ac : μ ∈ P2Ac d) (hm : MemLp (∇ V) 2 (μ : Measure (Euc d))) :
    pushforwardP2 μ (hm.toLp (∇ V)) ∈ P2Ac d := by
  rw [mem_P2Ac_iff, coe_pushforwardP2, Measure.map_congr hm.coeFn_toLp]
  have hsurj := strongConvexOn_gradient_surjective hα hV_cd hV_sc
  choose invGrad hinvGrad using hsurj
  have hlip : LipschitzOnWith ⟨1 / α, by positivity⟩ invGrad Set.univ := by
    refine LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h := strongConvexOn_norm_le_grad_sub hV_cd hV_sc (invGrad v) (invGrad u)
    rw [hinvGrad u, hinvGrad v] at h
    calc ‖invGrad u - invGrad v‖
        = (1 / α) * (α * ‖invGrad u - invGrad v‖) := by field_simp
      _ ≤ (1 / α) * ‖u - v‖ := mul_le_mul_of_nonneg_left h (by positivity)
  have hinj : Function.Injective (∇ V) := fun x₁ x₂ h ↦ by
    have h0 := strongConvexOn_norm_le_grad_sub hV_cd hV_sc x₁ x₂
    rw [h, sub_self, norm_zero] at h0
    have hnorm0 : ‖x₂ - x₁‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (x₂ - x₁)]) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  refine Measure.AbsolutelyContinuous.mk fun E hE_meas hE_null ↦ ?_
  rw [Measure.map_apply (hV_cd.continuous_gradient one_ne_zero).measurable hE_meas]
  have hsub : (∇ V) ⁻¹' E ⊆ invGrad '' E := fun x hx ↦
    ⟨∇ V x, hx, hinj (hinvGrad (∇ V x))⟩
  have hvol_img : MeasureTheory.volume (invGrad '' E) = 0 :=
    (hlip.mono (Set.subset_univ E)).addHaar_image_eq_zero
      MeasureTheory.volume MeasureTheory.volume le_rfl hE_null
  exact (mem_P2Ac_iff.mp hμ_ac) (measure_mono_null hsub hvol_img)

private lemma isOptimal_gradient_id_coupling {d : ℕ} {V : Euc d → ℝ} {α : ℝ}
    (hα : 0 < α) (hV_cd : ContDiff ℝ 1 V) (hV_sc : StrongConvexOn Set.univ α V)
    {μ : P2 d} (hm : MemLp (∇ V) 2 (μ : Measure (Euc d))) :
    let σ := pushforwardP2 μ (hm.toLp (∇ V))
    let π := (μ : Measure (Euc d)).map (fun x ↦ (∇ V x, x))
    TauCeti.IsCoupling π (σ : Measure (Euc d)) (μ : Measure (Euc d)) ∧
      eLpNorm (fun z : Euc d × Euc d ↦ edist z.1 z.2) 2 π =
        TauCeti.wassersteinEDist 2 (σ : Measure (Euc d)) (μ : Measure (Euc d)) := by
  intro σ π
  have hgrad_meas : Measurable (∇ V) := (hV_cd.continuous_gradient one_ne_zero).measurable
  have hpair_meas : Measurable (fun x : Euc d ↦ (∇ V x, x)) :=
    hgrad_meas.prodMk measurable_id'
  have hσ_eq : (σ : Measure (Euc d)) = (μ : Measure (Euc d)).map (∇ V) := by
    rw [coe_pushforwardP2, Measure.map_congr hm.coeFn_toLp]
  have hcoup : TauCeti.IsCoupling π (σ : Measure (Euc d)) (μ : Measure (Euc d)) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hpair_meas, hσ_eq]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hpair_meas]
      exact Measure.map_id
  refine ⟨hcoup, ?_⟩
  let u : Euc d → EReal :=
    TauCeti.fenchelConjugate (innerₗ (Euc d)) (fun x ↦ (V x : EReal))
  have hsub : ∀ x : Euc d, x ∈ TauCeti.subdifferential (innerₗ (Euc d)) u (∇ V x) := fun x ↦ by
    have hmem : ∇ V x ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun z ↦ (V z : EReal)) x := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      have hb := strongConvexOn_bregman_ge hV_cd hV_sc x z
      have hnn : 0 ≤ (α / 2) * ‖z - x‖ ^ 2 := by positivity
      change V x + ⟪z - x, ∇ V x⟫ ≤ V z
      rw [real_inner_comm]
      linarith
    have hflip :=
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ (Euc d)) hmem
    have hB : (innerₗ (Euc d)).flip = innerₗ (Euc d) := by
      ext a b; exact real_inner_comm a b
    rwa [hB] at hflip
  have hrange : ∀ᵐ z ∂π, z.1 = ∇ V z.2 := by
    have hcl : IsClosed {z : Euc d × Euc d | z.1 = ∇ V z.2} :=
      isClosed_eq continuous_fst ((hV_cd.continuous_gradient one_ne_zero).comp continuous_snd)
    exact (ae_map_iff hpair_meas.aemeasurable hcl.measurableSet).2 (.of_forall fun _ ↦ rfl)
  have hae : ∀ᵐ z ∂π, z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) u z.1 :=
    hrange.mono fun z hz ↦ by rw [hz]; exact hsub z.2
  have hopt := hcoup.isOptimalCoupling_of_ae_mem_subdifferential
    σ.hasFiniteMoment.memLp_id μ.hasFiniteMoment.memLp_id hae
  exact ((TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1
    (TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two hopt)).2

private lemma isOptimal_gradient_step_coupling {d : ℕ} {Fp : P2 d → EReal} {Fm : P2 d → ℝ}
    {V : Euc d → ℝ} (hV_cd : ContDiff ℝ 1 V)
    {μ μNext : P2 d} {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hstep : IsWCCCPStepEReal Fp Fm μ μNext T)
    (hFp_top : Fp μNext ≠ ⊤) (hFp_bot : Fp μNext ≠ ⊥)
    (hm : MemLp (∇ V) 2 (μ : Measure (Euc d)))
    (hgrad : (wassersteinGrad Fm μ : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] ∇ V)
    (hσ_ac : pushforwardP2 μ (hm.toLp (∇ V)) ∈ P2Ac d) :
    let σ := pushforwardP2 μ (hm.toLp (∇ V))
    let Tf := (Lp.aestronglyMeasurable T).mk T
    let π := (μ : Measure (Euc d)).map (fun x ↦ (∇ V x, Tf x))
    TauCeti.IsCoupling π (σ : Measure (Euc d)) (μNext : Measure (Euc d)) ∧
      eLpNorm (fun z : Euc d × Euc d ↦ edist z.1 z.2) 2 π =
        TauCeti.wassersteinEDist 2 (σ : Measure (Euc d)) (μNext : Measure (Euc d)) := by
  intro σ Tf π
  have hgrad_meas : Measurable (∇ V) := (hV_cd.continuous_gradient one_ne_zero).measurable
  have hTf_meas : Measurable Tf := (Lp.aestronglyMeasurable T).measurable_mk
  have hTf_ae : (T : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] Tf :=
    (Lp.aestronglyMeasurable T).ae_eq_mk
  have hσ_eq : (σ : Measure (Euc d)) = (μ : Measure (Euc d)).map (∇ V) := by
    rw [coe_pushforwardP2, Measure.map_congr hm.coeFn_toLp]
  have hpush_eq : μNext = pushforwardP2 μ T := (isWCCCPStepEReal_iff.mp hstep).2
  have hμNext_eq : (μNext : Measure (Euc d)) = (μ : Measure (Euc d)).map Tf := by
    rw [hpush_eq, coe_pushforwardP2, Measure.map_congr hTf_ae]
  have hcoup : TauCeti.IsCoupling π (σ : Measure (Euc d)) (μNext : Measure (Euc d)) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst (hgrad_meas.prodMk hTf_meas), hσ_eq]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd (hgrad_meas.prodMk hTf_meas), hμNext_eq]
      rfl
  refine ⟨hcoup, ?_⟩
  obtain ⟨πstar, hπstar_coup, hπstar_eLp⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top (σ : Measure (Euc d)) (μNext : Measure (Euc d)) ⟨π, hcoup⟩
  have hπstar_opt := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).2 ⟨hπstar_coup, hπstar_eLp⟩
  obtain ⟨S, hS_meas, hπstar_graph⟩ :=
    hπstar_opt.exists_eq_graphPlan_of_absolutelyContinuous (mem_P2Ac_iff.mp hσ_ac)
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist σ μNext)
  have hS_map : (σ : Measure (Euc d)).map S = (μNext : Measure (Euc d)) := by
    have hsnd := hπstar_coup.snd_eq
    rw [hπstar_graph, TauCeti.graphPlan_def, Measure.snd,
      Measure.map_map measurable_snd (measurable_id'.prodMk hS_meas)] at hsnd
    exact hsnd
  let T'fun : Euc d → Euc d := S ∘ ∇ V
  have hT'fun_map : (μ : Measure (Euc d)).map T'fun = (μNext : Measure (Euc d)) := by
    rw [← hS_map, hσ_eq, Measure.map_map hS_meas hgrad_meas]
  have hT'_mem : MemLp T'fun 2 (μ : Measure (Euc d)) :=
    TauCeti.memLp_of_hasFiniteMoment_map (hS_meas.comp hgrad_meas).aemeasurable
      (hT'fun_map ▸ μNext.hasFiniteMoment)
  let T' : Lp (Euc d) 2 (μ : Measure (Euc d)) := hT'_mem.toLp T'fun
  have hpush_T' : pushforwardP2 μ T' = μNext := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [coe_pushforwardP2, Measure.map_congr hT'_mem.coeFn_toLp, hT'fun_map]
  have hmin_le : wcccpSubObjEReal Fp Fm μ T ≤ wcccpSubObjEReal Fp Fm μ T' :=
    (isWCCCPStepEReal_iff.mp hstep).1 (Set.mem_univ T')
  rw [wcccpSubObjEReal_def, wcccpSubObjEReal_def, ← hpush_eq, hpush_T',
    ← EReal.coe_toReal hFp_top hFp_bot, ← EReal.coe_sub, ← EReal.coe_sub,
    EReal.coe_le_coe_iff, inner_sub_right, inner_sub_right] at hmin_le
  have hgradLp_eq : wassersteinGrad Fm μ = hm.toLp (∇ V) := by
    ext1; exact hgrad.trans hm.coeFn_toLp.symm
  have hnorm_T_eq : ‖T‖ ^ 2 = ‖T'‖ ^ 2 := by
    rw [norm_Lp_sq_eq_integral, norm_Lp_sq_eq_integral]
    have h1 : ∫ x, ‖(T : Euc d → Euc d) x‖ ^ 2 ∂(μ : Measure (Euc d)) =
        ∫ y, ‖y‖ ^ 2 ∂(μNext : Measure (Euc d)) := by
      rw [hμNext_eq, integral_map hTf_meas.aemeasurable (by fun_prop)]
      exact integral_congr_ae (hTf_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have h2 : ∫ x, ‖(T' : Euc d → Euc d) x‖ ^ 2 ∂(μ : Measure (Euc d)) =
        ∫ y, ‖y‖ ^ 2 ∂(μNext : Measure (Euc d)) := by
      rw [← hT'fun_map, integral_map (hS_meas.comp hgrad_meas).aemeasurable (by fun_prop)]
      exact integral_congr_ae (hT'_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h1, h2]
  have hcost_le : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π ≤ dist σ μNext ^ 2 := by
    have hleft_eq : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = ‖hm.toLp (∇ V) - T‖ ^ 2 := by
      rw [integral_map (hgrad_meas.prodMk hTf_meas).aemeasurable (by fun_prop),
        norm_Lp_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hm.toLp (∇ V)) T, hm.coeFn_toLp, hTf_ae] with x hsub h1 h2
      simp only [hsub, Pi.sub_apply, h1, h2]
    have hstar_eq : dist σ μNext ^ 2 = ‖hm.toLp (∇ V) - T'‖ ^ 2 := by
      have hS_norm_ae : AEStronglyMeasurable (fun x : Euc d ↦ ‖x - S x‖ ^ 2)
          ((μ : Measure (Euc d)).map (∇ V)) :=
        ((continuous_id.measurable.sub hS_meas).norm.pow_const 2).aestronglyMeasurable
      rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hπstar_opt, hπstar_graph,
        TauCeti.graphPlan_def, integral_map (measurable_id'.prodMk hS_meas).aemeasurable
          (by fun_prop),
        hσ_eq, integral_map hgrad_meas.aemeasurable hS_norm_ae, norm_Lp_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hm.toLp (∇ V)) T', hm.coeFn_toLp, hT'_mem.coeFn_toLp]
        with x hsub h1 h2
      dsimp only [T'] at hsub ⊢
      simp only [hsub, Pi.sub_apply, h1, h2, T'fun, Function.comp_apply]
    rw [hleft_eq, hstar_eq, norm_sub_sq_real, norm_sub_sq_real, ← hgradLp_eq]
    linarith
  have hopt := TauCeti.WassersteinSpace.isOptimalCoupling_of_integral_le_dist_sq hcoup hcost_le
  exact ((TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 hopt).2

private lemma generalized_geodesic_step_bound {d : ℕ} {G : P2 d → ℝ} {Vm : Euc d → ℝ}
    {Fp : P2 d → EReal} {Fm : P2 d → ℝ} {αp αm : ℝ}
    (hαm : 0 < αm) (hFp_def : ∀ μ, Fp μ = negEntropyP2 μ + ((G μ : ℝ) : EReal))
    (hFm_def : ∀ μ, Fm μ = potentialEnergyP2 Vm μ)
    (hVm_cd : ContDiff ℝ 1 Vm) (hVm_sc : StrongConvexOn Set.univ αm Vm)
    (hFp_gg : IsConvexAlongGeneralizedGeodesics αp Fp)
    {μ μNext : P2 d} {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hstep : IsWCCCPStepEReal Fp Fm μ μNext T)
    (hμ_top : Fp μ ≠ ⊤) (hμNext_top : Fp μNext ≠ ⊤) (hμ_ac : μ ∈ P2Ac d)
    (hVm_mem : MemLp (∇ Vm) 2 (μ : Measure (Euc d)))
    (hVm_grad : (wassersteinGrad Fm μ : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] ∇ Vm)
    (hVm_int_μ : Integrable Vm (μ : Measure (Euc d)))
    (hVm_int_next : Integrable Vm (μNext : Measure (Euc d))) :
    ((αp + αm) / 2) * ‖T - idLp μ‖ ^ 2 ≤
      ((Fp μ).toReal - Fm μ) - ((Fp μNext).toReal - Fm μNext) := by
  have hFp_ne_bot : ∀ ν : P2 d, Fp ν ≠ ⊥ := fun ν ↦ by
    rw [hFp_def ν]
    exact EReal.add_ne_bot_iff.2 ⟨negEntropyP2_ne_bot ν, EReal.coe_ne_bot (G ν)⟩
  have hpush_eq : μNext = pushforwardP2 μ T := (isWCCCPStepEReal_iff.mp hstep).2
  let σ : P2 d := pushforwardP2 μ (hVm_mem.toLp (∇ Vm))
  have hσ_ac : σ ∈ P2Ac d := pushforwardP2_gradient_mem_P2Ac hαm hVm_cd hVm_sc hμ_ac hVm_mem
  let Tf : Euc d → Euc d := (Lp.aestronglyMeasurable T).mk T
  have hgrad_meas : Measurable (∇ Vm) := (hVm_cd.continuous_gradient one_ne_zero).measurable
  have hTf_meas : Measurable Tf := (Lp.aestronglyMeasurable T).measurable_mk
  have hTf_ae : (T : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] Tf :=
    (Lp.aestronglyMeasurable T).ae_eq_mk
  let γ : Measure (Euc d × Euc d × Euc d) :=
    (μ : Measure (Euc d)).map (fun x ↦ (∇ Vm x, Tf x, x))
  have hγ_meas : Measurable (fun x : Euc d ↦ (∇ Vm x, Tf x, x)) :=
    hgrad_meas.prodMk (hTf_meas.prodMk measurable_id)
  have hleft_map : γ.map (Prod.map id Prod.fst) =
      (μ : Measure (Euc d)).map (fun x ↦ (∇ Vm x, Tf x)) := by
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) hγ_meas]; rfl
  have hright_map : γ.map (Prod.map id Prod.snd) =
      (μ : Measure (Euc d)).map (fun x ↦ (∇ Vm x, x)) := by
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) hγ_meas]; rfl
  have hleft := isOptimal_gradient_step_coupling hVm_cd hstep hμNext_top (hFp_ne_bot μNext)
    hVm_mem hVm_grad hσ_ac
  have hright := isOptimal_gradient_id_coupling hαm hVm_cd hVm_sc hVm_mem
  have hγ_plan : TauCeti.IsGeneralizedGeodesicPlan 2 γ (σ : Measure (Euc d))
      (μNext : Measure (Euc d)) (μ : Measure (Euc d)) :=
    { isCoupling_left := hleft_map ▸ hleft.1
      eLpNorm_left := hleft_map ▸ hleft.2
      isCoupling_right := hright_map ▸ hright.1
      eLpNorm_right := hright_map ▸ hright.2 }
  have hconv := (TauCeti.convexAlongGeneralizedGeodesics_def.1
    ((isConvexAlongGeneralizedGeodesics_iff.mp hFp_gg) σ hσ_ac)) hμNext_top hμ_top hγ_plan
  have hγ_snd : γ.snd = (μ : Measure (Euc d)).map (fun x ↦ (Tf x, x)) := by
    rw [Measure.snd, Measure.map_map measurable_snd hγ_meas]; rfl
  have hγ_cost : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ.snd = ‖T - idLp μ‖ ^ 2 := by
    have hp_meas : Measurable (fun x : Euc d ↦ (Tf x, x)) := hTf_meas.prodMk measurable_id'
    rw [hγ_snd, integral_map hp_meas.aemeasurable (by fun_prop), norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub T (idLp μ), hTf_ae, idLp_ae_eq μ] with x hsub h1 h2
    simp only [hsub, Pi.sub_apply, h1, h2, id_eq]
  have hlin : ∀ t : ℝ, (1 - t) • T + t • idLp μ - idLp μ = (1 - t) • (T - idLp μ) := fun t ↦ by
    calc (1 - t) • T + t • idLp μ - idLp μ
        = (1 - t) • T + t • idLp μ - ((1 - t) + t) • idLp μ := by rw [sub_add_cancel, one_smul]
      _ = (1 - t) • (T - idLp μ) := by module
  have hFp_gap : (αp / 2) * ‖T - idLp μ‖ ^ 2 ≤
      (Fp μ).toReal - (Fp μNext).toReal + inner ℝ (wassersteinGrad Fm μ) (T - idLp μ) := by
    have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (αp / 2) * (1 - t) * ‖T - idLp μ‖ ^ 2 ≤
          (Fp μ).toReal - (Fp μNext).toReal + inner ℝ (wassersteinGrad Fm μ) (T - idLp μ) := by
      intro t ht
      let St : Lp (Euc d) 2 (μ : Measure (Euc d)) := (1 - t) • T + t • idLp μ
      have hSt_law : ((pushforwardP2 μ St : ProbabilityMeasure (Euc d)) : Measure (Euc d)) =
          TauCeti.generalizedGeodesic γ t := by
        rw [coe_pushforwardP2, TauCeti.generalizedGeodesic_def,
          Measure.map_map (by fun_prop) hγ_meas]
        refine Measure.map_congr ?_
        filter_upwards [Lp.coeFn_add ((1 - t) • T) (t • idLp μ), Lp.coeFn_smul (1 - t) T,
          Lp.coeFn_smul t (idLp μ), hTf_ae, idLp_ae_eq μ] with x hadd hsm1 hsm2 h1 h2
        dsimp only [St, Function.comp_apply]
        simp only [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, h1, h2, id_eq]
      have hSt_ne_top : Fp (pushforwardP2 μ St) ≠ ⊤ :=
        hconv.apply_ne_top hμNext_top hμ_top ⟨ht.1.le, ht.2.le⟩ hSt_law
      have hconv_t := (TauCeti.convexAlongGeneralizedGeodesicPlan_def.1 hconv) t
        ⟨ht.1.le, ht.2.le⟩ (pushforwardP2 μ St) hSt_law
      rw [hγ_cost] at hconv_t
      have hconv_real : (Fp (pushforwardP2 μ St)).toReal ≤
          (1 - t) * (Fp μNext).toReal + t * (Fp μ).toReal -
            (αp / 2 * t * (1 - t) * ‖T - idLp μ‖ ^ 2) := by
        rw [← EReal.coe_toReal hSt_ne_top (hFp_ne_bot _),
          ← EReal.coe_toReal hμNext_top (hFp_ne_bot μNext),
          ← EReal.coe_toReal hμ_top (hFp_ne_bot μ),
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub,
          EReal.coe_le_coe_iff] at hconv_t
        exact hconv_t
      have hmin_t : wcccpSubObjEReal Fp Fm μ T ≤ wcccpSubObjEReal Fp Fm μ St :=
        (isWCCCPStepEReal_iff.mp hstep).1 (Set.mem_univ St)
      rw [wcccpSubObjEReal_def, wcccpSubObjEReal_def, ← hpush_eq, hlin t, inner_smul_right,
        ← EReal.coe_toReal hμNext_top (hFp_ne_bot μNext),
        ← EReal.coe_toReal hSt_ne_top (hFp_ne_bot _),
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hmin_t
      have hmul : t * ((αp / 2) * (1 - t) * ‖T - idLp μ‖ ^ 2) ≤
          t * ((Fp μ).toReal - (Fp μNext).toReal +
            inner ℝ (wassersteinGrad Fm μ) (T - idLp μ)) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul ht.1
    have hlim : Tendsto (fun t : ℝ ↦ (αp / 2) * (1 - t) * ‖T - idLp μ‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((αp / 2) * ‖T - idLp μ‖ ^ 2)) := by
      have hcont : Continuous (fun t : ℝ ↦ (αp / 2) * (1 - t) * ‖T - idLp μ‖ ^ 2) := by fun_prop
      simpa only [sub_zero, mul_one] using
        hcont.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)
  have hFm_gap : (αm / 2) * ‖T - idLp μ‖ ^ 2 ≤
      Fm μNext - Fm μ - inner ℝ (wassersteinGrad Fm μ) (T - idLp μ) := by
    have hμNext_eq : (μNext : Measure (Euc d)) = (μ : Measure (Euc d)).map Tf := by
      rw [hpush_eq, coe_pushforwardP2, Measure.map_congr hTf_ae]
    have hVm_comp_int : Integrable (fun x ↦ Vm (Tf x)) (μ : Measure (Euc d)) :=
      (integrable_map_measure hVm_cd.continuous.aestronglyMeasurable
        hTf_meas.aemeasurable).mp (hμNext_eq ▸ hVm_int_next)
    have hFm_next : Fm μNext = ∫ x, Vm (Tf x) ∂(μ : Measure (Euc d)) := by
      rw [hFm_def μNext, potentialEnergyP2_def, hμNext_eq,
        integral_map hTf_meas.aemeasurable hVm_cd.continuous.aestronglyMeasurable]
    have hsub_ae : ((T - idLp μ : Lp (Euc d) 2 (μ : Measure (Euc d))) : Euc d → Euc d) =ᵐ[(μ :
        Measure (Euc d))] fun x ↦ Tf x - x := by
      filter_upwards [Lp.coeFn_sub T (idLp μ), hTf_ae, idLp_ae_eq μ] with x hsub h1 h2
      simp only [hsub, Pi.sub_apply, h1, h2, id_eq]
    have hsub_Lp : MemLp (fun x ↦ Tf x - x) 2 (μ : Measure (Euc d)) :=
      (Lp.memLp (T - idLp μ)).ae_eq hsub_ae
    have hinner_int : Integrable (fun x ↦ ⟪∇ Vm x, Tf x - x⟫) (μ : Measure (Euc d)) := by
      have hf2 := (memLp_two_iff_integrable_sq_norm hVm_mem.aestronglyMeasurable).mp hVm_mem
      have hg2 := (memLp_two_iff_integrable_sq_norm hsub_Lp.aestronglyMeasurable).mp hsub_Lp
      refine ((hf2.const_mul (1 / 2 : ℝ)).add (hg2.const_mul (1 / 2 : ℝ))).mono'
        (hVm_mem.aestronglyMeasurable.inner hsub_Lp.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      nlinarith [abs_real_inner_le_norm (∇ Vm x) (Tf x - x), sq_nonneg (‖∇ Vm x‖ - ‖Tf x - x‖)]
    have hinner_eq : inner ℝ (wassersteinGrad Fm μ) (T - idLp μ) =
        ∫ x, ⟪∇ Vm x, Tf x - x⟫ ∂(μ : Measure (Euc d)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hVm_grad, hsub_ae] with x hg hs; simp only [hg, hs]
    have hsq_int : Integrable (fun x ↦ (αm / 2) * ‖Tf x - x‖ ^ 2) (μ : Measure (Euc d)) :=
      ((memLp_two_iff_integrable_sq_norm hsub_Lp.aestronglyMeasurable).mp hsub_Lp).const_mul _
    have hsq_eq : (αm / 2) * ‖T - idLp μ‖ ^ 2 =
        ∫ x, (αm / 2) * ‖Tf x - x‖ ^ 2 ∂(μ : Measure (Euc d)) := by
      rw [integral_const_mul, norm_Lp_sq_eq_integral]
      exact congrArg _ (integral_congr_ae (hsub_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
    have hdiff_int : Integrable (fun x ↦ Vm (Tf x) - Vm x) (μ : Measure (Euc d)) :=
      hVm_comp_int.sub hVm_int_μ
    rw [hsq_eq, hFm_next, hFm_def μ, potentialEnergyP2_def, hinner_eq,
      ← integral_sub hVm_comp_int hVm_int_μ, ← integral_sub hdiff_int hinner_int]
    refine integral_mono_ae hsq_int (hdiff_int.sub hinner_int) (.of_forall fun x ↦ ?_)
    linarith [strongConvexOn_bregman_ge hVm_cd hVm_sc x (Tf x)]
  linarith

/-- **Proposition** (`neurips_2026.tex`, lines 398–400;
proof in `appendix.tex`, lines 882–904): if $\mathcal{F}^+ = \mathcal{H} + \mathcal{G}$ is
$\alpha_+$-convex along generalized geodesics based at every $\sigma \in \mathcal{P}_{\mathrm{ac}}$,
and $\mathcal{F}^-(\mu) = \int V_-\,\mathrm{d}\mu$ with $C^1$ $\alpha_-$-strongly convex $V_-$
($\alpha_+ \ge 0$, $\alpha_- > 0$), then along any extended-real WCCCP sequence $(\mu_k, T_k)$
initialized with $\mathcal{F}^+(\mu_0) < +\infty$, every iterate stays in
$\mathcal{P}_{\mathrm{ac}}(\mathbb{R}^d)$ with finite $\mathcal{F}^+(\mu_k)$ and satisfies the
$O(1/K)$ step-size rate. -/
theorem prop_cv_generalized_geodesics {d : ℕ} {G : P2 d → ℝ} {Vm : Euc d → ℝ}
    {Fp : P2 d → EReal} {Fm : P2 d → ℝ} {αp αm : ℝ}
    (hαp : 0 ≤ αp) (hαm : 0 < αm)
    (hFp_def : ∀ μ, Fp μ = negEntropyP2 μ + ((G μ : ℝ) : EReal))
    (hFm_def : ∀ μ, Fm μ = potentialEnergyP2 Vm μ)
    (hVm_cd : ContDiff ℝ 1 Vm) (hVm_sc : StrongConvexOn Set.univ αm Vm)
    (hFp_gg : IsConvexAlongGeneralizedGeodesics αp Fp)
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hseq : IsWCCCPSeqEReal Fp Fm μSeq TSeq) (hFp_fin0 : Fp (μSeq 0) ≠ ⊤)
    (hVm_mem : ∀ k, MemLp (∇ Vm) 2 (μSeq k : Measure (Euc d)))
    (hVm_grad : ∀ k, (wassersteinGrad Fm (μSeq k) : Euc d → Euc d) =ᵐ[(μSeq k : Measure (Euc d))]
      ∇ Vm)
    (hVm_int : ∀ k, Integrable Vm (μSeq k : Measure (Euc d)))
    {K : ℕ} (hK : 1 ≤ K) :
    let F : P2 d → ℝ := fun μ ↦ (Fp μ).toReal - Fm μ
    (∀ k : ℕ, Fp (μSeq k) ≠ ⊤ ∧ Fp (μSeq k) ≠ ⊥ ∧ μSeq k ∈ P2Ac d) ∧
    finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
      finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ∧
    finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
      (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
  intro F
  have hFp_ne_bot : ∀ ν : P2 d, Fp ν ≠ ⊥ := fun ν ↦ by
    rw [hFp_def ν]
    exact EReal.add_ne_bot_iff.2 ⟨negEntropyP2_ne_bot ν, EReal.coe_ne_bot (G ν)⟩
  have htop_ac : ∀ ν : P2 d, Fp ν ≠ ⊤ → ν ∈ P2Ac d := fun ν hν ↦ by
    by_contra hnot
    exact hν (by rw [hFp_def ν, negEntropyP2_eq_top_of_not_mem_P2Ac hnot, EReal.top_add_coe])
  have hfin : ∀ k : ℕ, Fp (μSeq k) ≠ ⊤ ∧ Fp (μSeq k) ≠ ⊥ ∧ μSeq k ∈ P2Ac d := by
    intro k
    induction k with
    | zero => exact ⟨hFp_fin0, hFp_ne_bot _, htop_ac _ hFp_fin0⟩
    | succ k ih =>
      have hk := isWCCCPSeqEReal_apply hseq k
      have hmin_id : wcccpSubObjEReal Fp Fm (μSeq k) (TSeq k) ≤
          wcccpSubObjEReal Fp Fm (μSeq k) (idLp (μSeq k)) :=
        (isWCCCPStepEReal_iff.mp hk).1 (Set.mem_univ _)
      rw [wcccpSubObjEReal_def, wcccpSubObjEReal_idLp, ← (isWCCCPStepEReal_iff.mp hk).2] at hmin_id
      have hnext_top : Fp (μSeq (k + 1)) ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.top_sub_coe] at hmin_id
        exact ih.1 (top_unique hmin_id)
      exact ⟨hnext_top, hFp_ne_bot _, htop_ac _ hnext_top⟩
  have hsum : 0 < αp + αm := by linarith
  have hstep_bound : ∀ k : ℕ, ‖TSeq k - idLp (μSeq k)‖ ^ 2 ≤
      (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1))) := fun k ↦ by
    have hcomb := generalized_geodesic_step_bound hαm hFp_def hFm_def hVm_cd hVm_sc hFp_gg
      (isWCCCPSeqEReal_apply hseq k) (hfin k).1 (hfin (k + 1)).1 (hfin k).2.2
      (hVm_mem k) (hVm_grad k) (hVm_int k) (hVm_int (k + 1))
    calc ‖TSeq k - idLp (μSeq k)‖ ^ 2
        = (2 / (αp + αm)) * (((αp + αm) / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2) := by field_simp
      _ ≤ (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hmin_T : finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
      (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
    calc finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2)
        ≤ finMin hK (fun k ↦ (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1)))) :=
          finMin_mono hK fun k _ ↦ hstep_bound k
      _ ≤ (∑ k ∈ Finset.range K, (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1)))) / K :=
          finMin_le_avg hK _
      _ = (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ F (μSeq k)) K, mul_div_assoc]
  have hdist_le : finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
      finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) := by
    refine finMin_mono hK fun k _ ↦ ?_
    rw [(isWCCCPStepEReal_iff.mp (isWCCCPSeqEReal_apply hseq k)).2, dist_comm]
    exact pow_le_pow_left₀ dist_nonneg (dist_pushforwardP2_idLp (μSeq k) (TSeq k)) 2
  exact ⟨hfin, hdist_le, hmin_T⟩

/-- Corollary of `prop_cv_generalized_geodesics` for $C^{1,1}$ strongly convex $V_-$, discharging
the $L^2(\mu_k)$-integrability and Wasserstein gradient hypotheses automatically via
`wassersteinGrad_potentialEnergyP2_ae_eq`. -/
theorem prop_cv_generalized_geodesics_of_lip {d : ℕ} {G : P2 d → ℝ} {Vm : Euc d → ℝ}
    {Fp : P2 d → EReal} {Fm : P2 d → ℝ} {αp αm L : ℝ}
    (hαp : 0 ≤ αp) (hαm : 0 < αm) (hL : 0 ≤ L)
    (hFp_def : ∀ μ, Fp μ = negEntropyP2 μ + ((G μ : ℝ) : EReal))
    (hFm_def : ∀ μ, Fm μ = potentialEnergyP2 Vm μ)
    (hVm_cd : ContDiff ℝ 1 Vm)
    (hVm_lip : ∀ x y : Euc d, ‖∇ Vm x - ∇ Vm y‖ ≤ L * ‖x - y‖)
    (hVm_sc : StrongConvexOn Set.univ αm Vm)
    (hFp_gg : IsConvexAlongGeneralizedGeodesics αp Fp)
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hseq : IsWCCCPSeqEReal Fp Fm μSeq TSeq) (hFp_fin0 : Fp (μSeq 0) ≠ ⊤)
    {K : ℕ} (hK : 1 ≤ K) :
    let F : P2 d → ℝ := fun μ ↦ (Fp μ).toReal - Fm μ
    (∀ k : ℕ, Fp (μSeq k) ≠ ⊤ ∧ Fp (μSeq k) ≠ ⊥ ∧ μSeq k ∈ P2Ac d) ∧
    finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
      finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ∧
    finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
      (2 / (αp + αm)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
  have hgl : ∀ x : Euc d, ‖∇ Vm x‖ ≤ ‖∇ Vm 0‖ + L * ‖x‖ := fun x ↦ by
    have hl := hVm_lip x 0; rw [sub_zero] at hl
    linarith [norm_sub_norm_le (∇ Vm x) (∇ Vm 0)]
  have hVm_mem : ∀ k, MemLp (∇ Vm) 2 (μSeq k : Measure (Euc d)) := fun k ↦
    ((memLp_const ‖∇ Vm 0‖).add ((μSeq k).hasFiniteMoment.memLp_id.norm.const_mul L)).mono'
      (hVm_cd.continuous_gradient one_ne_zero).aestronglyMeasurable
      (.of_forall fun x ↦ hgl x)
  have hVm_grad : ∀ k,
      (wassersteinGrad Fm (μSeq k) : Euc d → Euc d) =ᵐ[(μSeq k : Measure (Euc d))] ∇ Vm := by
    rw [show Fm = potentialEnergyP2 Vm from funext hFm_def]
    exact fun k ↦ wassersteinGrad_potentialEnergyP2_ae_eq hVm_cd hL hVm_lip (μSeq k)
  have hVm_int : ∀ k, Integrable Vm (μSeq k : Measure (Euc d)) := fun k ↦ by
    let C : ℝ := |Vm 0| + ‖∇ Vm 0‖ + L
    refine (((integrable_const (1 : ℝ)).add (integrable_sq_norm_of_P2 (μSeq k))).const_mul C).mono'
      hVm_cd.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hlo := strongConvexOn_bregman_ge hVm_cd hVm_sc 0 x; rw [sub_zero] at hlo
    have hhi := strongConvexOn_bregman_ge hVm_cd hVm_sc x 0
    rw [zero_sub, inner_neg_right, norm_neg] at hhi
    have hlin_x : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
    have h1 : |Vm 0| ≤ |Vm 0| * (1 + ‖x‖ ^ 2) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg ‖x‖])
    have h2 : ‖∇ Vm 0‖ * ‖x‖ ≤ ‖∇ Vm 0‖ * (1 + ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlin_x (norm_nonneg _)
    have h3 : L * ‖x‖ ^ 2 ≤ L * (1 + ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hL
    have hprod := mul_le_mul_of_nonneg_right (hgl x) (norm_nonneg x)
    constructor <;> dsimp only [C, Pi.add_apply]
    · nlinarith [neg_abs_le (Vm 0), neg_abs_le ⟪∇ Vm 0, x⟫, abs_real_inner_le_norm (∇ Vm 0) x,
        show 0 ≤ (αm / 2) * ‖x‖ ^ 2 by positivity, show 0 ≤ L * (1 + ‖x‖ ^ 2) by positivity]
    · nlinarith [le_abs_self (Vm 0), le_abs_self ⟪∇ Vm x, x⟫, abs_real_inner_le_norm (∇ Vm x) x,
        show 0 ≤ (αm / 2) * ‖x‖ ^ 2 by positivity]
  exact prop_cv_generalized_geodesics hαp hαm hFp_def hFm_def hVm_cd hVm_sc hFp_gg
    hseq hFp_fin0 hVm_mem hVm_grad hVm_int hK

end GeneralizedGeodesics

/-! ### 3. Intended-Domain Non-Vacuity Witness (`nonvacuous_cv_generalized_geodesics`) -/

section NonVacuity

private lemma rearrangement_sum_mul_le {n : ℕ} {a b : Fin n → ℝ}
    (hmono : ∀ i j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) :
    ∀ π : Equiv.Perm (Fin n), ∑ i : Fin n, a i * b (π i) ≤ ∑ i : Fin n, a i * b i := by
  suffices h : ∀ k : ℕ, ∀ π : Equiv.Perm (Fin n),
      (Finset.univ.filter fun i : Fin n ↦ π i ≠ i).card = k →
      ∑ i : Fin n, a i * b (π i) ≤ ∑ i : Fin n, a i * b i from
    fun π ↦ h _ π rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro π hk
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ π i ≠ i
    by_cases hS : S.Nonempty
    · obtain ⟨i₀, hi₀, hmax_a⟩ := S.exists_max_image a hS
      let Smax : Finset (Fin n) := S.filter fun i ↦ a i = a i₀
      obtain ⟨m, hm_mem, hmax_b⟩ := Smax.exists_max_image b ⟨i₀, Finset.mem_filter.2 ⟨hi₀, rfl⟩⟩
      have hmS : m ∈ S := (Finset.mem_filter.1 hm_mem).1
      have ham_eq : a m = a i₀ := (Finset.mem_filter.1 hm_mem).2
      have hm_ne : π m ≠ m := (Finset.mem_filter.1 hmS).2
      let j : Fin n := π m
      let p : Fin n := π.symm m
      have hp_eq : π p = m := π.apply_symm_apply m
      have hp_ne_m : p ≠ m := fun hpm ↦ hm_ne (by simpa [hpm] using hp_eq)
      have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦ hm_ne (π.injective h)⟩
      have hpS : p ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦ hp_ne_m (hp_eq ▸ h).symm⟩
      have hap_le : a p ≤ a m := ham_eq ▸ hmax_a p hpS
      have hbj_le : b j ≤ b m := by
        rcases (ham_eq ▸ hmax_a j hjS).eq_or_lt with heq | hlt
        · exact hmax_b j (Finset.mem_filter.2 ⟨hjS, heq.trans ham_eq⟩)
        · nlinarith [hmono m j]
      let π' : Equiv.Perm (Fin n) := Equiv.swap j m * π
      have hπ'_m : π' m = m := by simp [π', j]
      have hπ'_p : π' p = j := by simp [π', hp_eq]
      have hπ'_other : ∀ i : Fin n, i ≠ m → i ≠ p → π' i = π i := fun i him hip ↦ by
        dsimp only [π']
        rw [Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ him (π.injective h))
          (fun h ↦ hip (π.injective (h.trans hp_eq.symm)))
      let S' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ π' i ≠ i
      have hS'_sub : S' ⊆ S := fun i hi ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hfix ↦
          (Finset.mem_filter.1 hi).2 ((hπ'_other i (fun h ↦ hm_ne (h ▸ hfix))
            (fun h ↦ hp_ne_m (by rw [← hp_eq, ← h, hfix]))).trans hfix)⟩
      have hcard_lt : S'.card < k := hk ▸ Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset hS'_sub).2 ⟨m, hmS, by simp [S', hπ'_m]⟩)
      have hstep_le : ∑ i : Fin n, a i * b (π i) ≤ ∑ i : Fin n, a i * b (π' i) := by
        have hsum_diff : ∑ i : Fin n, (a i * b (π' i) - a i * b (π i)) =
            ∑ i ∈ ({m, p} : Finset (Fin n)), (a i * b (π' i) - a i * b (π i)) :=
          (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rw [hπ'_other i hi.1 hi.2, sub_self]).symm
        have hsub : ∑ i : Fin n, a i * b (π' i) - ∑ i : Fin n, a i * b (π i) =
            (a m - a p) * (b m - b j) := by
          rw [← Finset.sum_sub_distrib, hsum_diff, Finset.sum_pair hp_ne_m.symm, hπ'_m, hπ'_p,
            hp_eq]
          dsimp only [j]
          ring
        linarith [mul_nonneg (sub_nonneg.2 hap_le) (sub_nonneg.2 hbj_le)]
      exact hstep_le.trans (ih S'.card hcard_lt π' rfl)
    · have hfix : ∀ i : Fin n, π i = i := fun i ↦ by
        by_contra hne; exact hS ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩⟩
      exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [hfix i])

private lemma euc1_inner_eq (u v : Euc 1) : ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [mul_comm]

private lemma negEntropyP2_isConvexAlongGeneralizedGeodesics_one :
    IsConvexAlongGeneralizedGeodesics (0 : ℝ) (negEntropyP2 (d := 1)) := by
  rw [isConvexAlongGeneralizedGeodesics_iff]
  intro σ hσ_ac
  rw [TauCeti.convexAlongGeneralizedGeodesics_def]
  intro ν₀ ν₁ hν₀_top _ γ hγ
  have hν₀_ac : (ν₀ : Measure (Euc 1)) ≪ MeasureTheory.volume := by
    by_contra hnot
    exact hν₀_top (negEntropyP2_eq_top_of_not_mem_P2Ac (by simpa [mem_P2Ac_iff] using hnot))
  have hopt_left := TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two
    ((TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).2 ⟨hγ.isCoupling_left, hγ.eLpNorm_left⟩)
  have hopt_right := TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two
    ((TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).2 ⟨hγ.isCoupling_right, hγ.eLpNorm_right⟩)
  obtain ⟨u₀, hu₀_conv, _, hu₀_bot, hu₀_diff, hleft_graph⟩ :=
    hopt_left.exists_eq_graphPlan_gradient (mem_P2Ac_iff.mp hσ_ac)
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top σ ν₀)
  obtain ⟨u₁, hu₁_conv, _, hu₁_bot, hu₁_diff, hright_graph⟩ :=
    hopt_right.exists_eq_graphPlan_gradient (mem_P2Ac_iff.mp hσ_ac)
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top σ ν₁)
  let g₀ : Euc 1 → Euc 1 := ∇ fun x ↦ (u₀ x).toReal
  let g₁ : Euc 1 → Euc 1 := ∇ fun x ↦ (u₁ x).toReal
  have hg₀_meas : Measurable g₀ := TauCeti.measurable_gradient _
  have hg₁_meas : Measurable g₁ := TauCeti.measurable_gradient _
  have hγ_left_ae : ∀ᵐ w ∂γ, w.2.1 = g₀ w.1 := by
    have hset : MeasurableSet {z : Euc 1 × Euc 1 | z.2 = g₀ z.1} :=
      measurableSet_eq_fun measurable_snd (hg₀_meas.comp measurable_fst)
    have h1 : ∀ᵐ z ∂(γ.map (Prod.map id Prod.fst)), z.2 = g₀ z.1 := by
      rw [hleft_graph, TauCeti.graphPlan_def]
      exact (ae_map_iff (measurable_id'.prodMk hg₀_meas).aemeasurable hset).2
        (.of_forall fun _ ↦ rfl)
    exact (ae_map_iff (measurable_id.prodMap measurable_fst).aemeasurable hset).1 h1
  have hγ_right_ae : ∀ᵐ w ∂γ, w.2.2 = g₁ w.1 := by
    have hset : MeasurableSet {z : Euc 1 × Euc 1 | z.2 = g₁ z.1} :=
      measurableSet_eq_fun measurable_snd (hg₁_meas.comp measurable_fst)
    have h1 : ∀ᵐ z ∂(γ.map (Prod.map id Prod.snd)), z.2 = g₁ z.1 := by
      rw [hright_graph, TauCeti.graphPlan_def]
      exact (ae_map_iff (measurable_id'.prodMk hg₁_meas).aemeasurable hset).2
        (.of_forall fun _ ↦ rfl)
    exact (ae_map_iff (measurable_id.prodMap measurable_snd).aemeasurable hset).1 h1
  have hγ_snd_eq : γ.snd = (σ : Measure (Euc 1)).map (fun x ↦ (g₀ x, g₁ x)) := by
    have hae : (Prod.snd : Euc 1 × Euc 1 × Euc 1 → Euc 1 × Euc 1) =ᵐ[γ]
        fun w ↦ (g₀ w.1, g₁ w.1) := by
      filter_upwards [hγ_left_ae, hγ_right_ae] with w h0 h1; exact Prod.ext h0 h1
    rw [Measure.snd, Measure.map_congr hae, ← hγ.fst_eq, Measure.fst,
      Measure.map_map (hg₀_meas.prodMk hg₁_meas) measurable_fst]; rfl
  let Spre : Set (Euc 1) :=
    {x : Euc 1 | g₀ x ∈ TauCeti.subdifferential (innerₗ (Euc 1)) u₀ x ∧
      g₁ x ∈ TauCeti.subdifferential (innerₗ (Euc 1)) u₁ x}
  have hSpre_ae : ∀ᵐ x ∂(σ : Measure (Euc 1)), x ∈ Spre := by
    filter_upwards [hu₀_diff, hu₁_diff] with x hx0 hx1
    exact ⟨TauCeti.gradient_toReal_mem_subdifferential hu₀_conv hu₀_bot hx0.1.self_of_nhds hx0.2,
      TauCeti.gradient_toReal_mem_subdifferential hu₁_conv hu₁_bot hx1.1.self_of_nhds hx1.2⟩
  let S₀ : Set (Euc 1 × Euc 1) := (fun x ↦ (g₀ x, g₁ x)) '' Spre
  let S : Set (Euc 1 × Euc 1) := closure S₀
  have hS₀_comono : ∀ a ∈ S₀, ∀ b ∈ S₀,
      0 ≤ (a.1.ofLp 0 - b.1.ofLp 0) * (a.2.ofLp 0 - b.2.ofLp 0) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h0 := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ (Euc 1)) hx.1 hy.1
    have h1 := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ (Euc 1)) hx.2 hy.2
    change ⟪y - x, g₀ x⟫ ≤ ⟪y - x, g₀ y⟫ at h0
    change ⟪y - x, g₁ x⟫ ≤ ⟪y - x, g₁ y⟫ at h1
    rw [euc1_inner_eq, euc1_inner_eq] at h0 h1
    have h0' : 0 ≤ (y.ofLp 0 - x.ofLp 0) * ((g₀ y).ofLp 0 - (g₀ x).ofLp 0) := by
      change (y.ofLp 0 - x.ofLp 0) * (g₀ x).ofLp 0 ≤ (y.ofLp 0 - x.ofLp 0) * (g₀ y).ofLp 0 at h0
      linarith
    have h1' : 0 ≤ (y.ofLp 0 - x.ofLp 0) * ((g₁ y).ofLp 0 - (g₁ x).ofLp 0) := by
      change (y.ofLp 0 - x.ofLp 0) * (g₁ x).ofLp 0 ≤ (y.ofLp 0 - x.ofLp 0) * (g₁ y).ofLp 0 at h1
      linarith
    by_cases hxy : x.ofLp 0 = y.ofLp 0
    · have hxeq : x = y := by ext i; fin_cases i; exact hxy
      rw [hxeq, sub_self, zero_mul]
    · have hsq_pos : 0 < (y.ofLp 0 - x.ofLp 0) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hxy))
      have hprod : 0 ≤ (y.ofLp 0 - x.ofLp 0) ^ 2 *
          (((g₀ x).ofLp 0 - (g₀ y).ofLp 0) * ((g₁ x).ofLp 0 - (g₁ y).ofLp 0)) := by
        linarith [mul_nonneg h0' h1']
      nlinarith
  have hS_comono : ∀ a ∈ S, ∀ b ∈ S,
      0 ≤ (a.1.ofLp 0 - b.1.ofLp 0) * (a.2.ofLp 0 - b.2.ofLp 0) := by
    let φ : (Euc 1 × Euc 1) × (Euc 1 × Euc 1) → ℝ :=
      fun p ↦ (p.1.1.ofLp 0 - p.2.1.ofLp 0) * (p.1.2.ofLp 0 - p.2.2.ofLp 0)
    have hcoord : Continuous (fun v : Euc 1 ↦ v.ofLp 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hφ_cont : Continuous φ :=
      ((hcoord.comp (continuous_fst.comp continuous_fst)).sub
        (hcoord.comp (continuous_fst.comp continuous_snd))).mul
        ((hcoord.comp (continuous_snd.comp continuous_fst)).sub
        (hcoord.comp (continuous_snd.comp continuous_snd)))
    have hcl_sub : closure (S₀ ×ˢ S₀) ⊆ {p | 0 ≤ φ p} :=
      (isClosed_le continuous_const hφ_cont).closure_subset_iff.2
        fun p hp ↦ hS₀_comono p.1 hp.1 p.2 hp.2
    intro a ha b hb
    exact hcl_sub (show (a, b) ∈ closure (S₀ ×ˢ S₀) by rw [closure_prod_eq]; exact ⟨ha, hb⟩)
  have hS_cyc : TauCeti.IsCyclicallyMonotone (fun p : Euc 1 × Euc 1 ↦ ‖p.1 - p.2‖ ^ 2 / 2) S := by
    rw [TauCeti.isCyclicallyMonotone_norm_sub_sq_div_two_iff_forall_sum_inner_le]
    intro n x y hxy π
    simp_rw [euc1_inner_eq]
    exact rearrangement_sum_mul_le (fun i j ↦ hS_comono (x i, y i) (hxy i) (x j, y j) (hxy j)) π
  have hS_ae : ∀ᵐ z ∂γ.snd, z ∈ S := by
    rw [hγ_snd_eq]
    exact (ae_map_iff (hg₀_meas.prodMk hg₁_meas).aemeasurable isClosed_closure.measurableSet).2
      (hSpre_ae.mono fun x hx ↦ subset_closure ⟨x, hx, rfl⟩)
  have hγ_snd_opt := hγ.isCoupling_snd.isOptimalCoupling_of_isCyclicallyMonotone_norm_sub_sq_div_two
    ν₀.hasFiniteMoment.memLp_id ν₁.hasFiniteMoment.memLp_id hS_cyc hS_ae
  obtain ⟨f, hf_conv, _, hf_bot, hf_diff, hγ_snd_graph⟩ :=
    hγ_snd_opt.exists_eq_graphPlan_gradient hν₀_ac
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top ν₀ ν₁)
  rw [TauCeti.convexAlongGeneralizedGeodesicPlan_def]
  intro t ht ν hν
  let gf : Euc 1 → Euc 1 := ∇ fun x ↦ (f x).toReal
  have hgf_meas : Measurable gf := TauCeti.measurable_gradient _
  have hν_map : (ν : Measure (Euc 1)) =
      (ν₀ : Measure (Euc 1)).map (fun x ↦ (1 - t) • x + t • gf x) := by
    rw [hν, TauCeti.generalizedGeodesic_def]
    have h1 : γ.map (fun w : Euc 1 × Euc 1 × Euc 1 ↦ (1 - t) • w.2.1 + t • w.2.2) =
        γ.snd.map (fun z : Euc 1 × Euc 1 ↦ (1 - t) • z.1 + t • z.2) := by
      rw [Measure.snd, Measure.map_map (by fun_prop) measurable_snd]; rfl
    rw [h1, hγ_snd_graph, TauCeti.graphPlan_def,
      Measure.map_map (by fun_prop) (measurable_id'.prodMk hgf_meas)]; rfl
  have hν₁_map : (ν₀ : Measure (Euc 1)).map gf = (ν₁ : Measure (Euc 1)) := by
    have hsnd := hγ.isCoupling_snd.snd_eq
    rw [hγ_snd_graph, TauCeti.graphPlan_def, Measure.snd,
      Measure.map_map measurable_snd (measurable_id'.prodMk hgf_meas)] at hsnd
    exact hsnd
  have hU_eq : Set.EqOn (fun s : ℝ ↦ s ^ Module.finrank ℝ (Euc 1) *
      ((s ^ Module.finrank ℝ (Euc 1))⁻¹ * Real.log (s ^ Module.finrank ℝ (Euc 1))⁻¹))
      (fun s : ℝ ↦ -Real.log s) (Set.Ioi 0) := fun s hs ↦ by
    dsimp only
    rw [finrank_euclideanSpace_fin, pow_one, mul_inv_cancel_left₀ (ne_of_gt hs), Real.log_inv]
  have hc := (strictConcaveOn_log_Ioi.concaveOn.neg).congr hU_eq.symm
  have ha : AntitoneOn (fun s : ℝ ↦ s ^ Module.finrank ℝ (Euc 1) *
      ((s ^ Module.finrank ℝ (Euc 1))⁻¹ * Real.log (s ^ Module.finrank ℝ (Euc 1))⁻¹))
      (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    rw [hU_eq hx, hU_eq hy]; exact Real.strictMonoOn_log.monotoneOn.neg hx hy hxy
  have h0_ne_bot : TauCeti.internalEnergy (fun r ↦ r * Real.log r) MeasureTheory.volume
      (ν₀ : Measure (Euc 1)) ≠ ⊥ := by
    simpa only [← TauCeti.boltzmannEntropy_def, ← negEntropyP2_def] using negEntropyP2_ne_bot ν₀
  have h1_ne_bot : TauCeti.internalEnergy (fun r ↦ r * Real.log r) MeasureTheory.volume
      ((ν₀ : Measure (Euc 1)).map gf) ≠ ⊥ := by
    rw [hν₁_map]
    simpa only [← TauCeti.boltzmannEntropy_def, ← negEntropyP2_def] using negEntropyP2_ne_bot ν₁
  have hle := TauCeti.internalEnergy_map_smul_add_smul_gradient_le MeasureTheory.volume
    (U := fun r ↦ r * Real.log r) (by simp) hc ha hf_conv hf_bot hν₀_ac
    (hf_diff.mono fun x hx ↦ mem_interior_iff_mem_nhds.2 hx.1) h0_ne_bot h1_ne_bot ht
  rw [negEntropyP2_def, negEntropyP2_def, negEntropyP2_def,
    TauCeti.boltzmannEntropy_def, TauCeti.boltzmannEntropy_def, TauCeti.boltzmannEntropy_def,
    hν_map, ← hν₁_map]
  simpa using hle

private def e1 : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private noncomputable def gaussLogDens (a : ℝ) (x : Euc 1) : ℝ :=
  -(1 / 2 : ℝ) * ‖x - a • e1‖ ^ 2

private lemma continuous_gaussLogDens (a : ℝ) : Continuous (gaussLogDens a) := by
  unfold gaussLogDens; fun_prop

private lemma integrable_exp_gaussLogDens (a : ℝ) :
    Integrable (fun x : Euc 1 ↦ Real.exp (gaussLogDens a x)) MeasureTheory.volume :=
  (integrable_exp_neg_mul_norm_sq (d := 1) (b := 1 / 2) (by norm_num)).comp_sub_right (a • e1)

private noncomputable def gaussMeasure (a : ℝ) : Measure (Euc 1) :=
  MeasureTheory.volume.tilted (gaussLogDens a)

private lemma isProbabilityMeasure_gaussMeasure (a : ℝ) :
    IsProbabilityMeasure (gaussMeasure a) :=
  isProbabilityMeasure_tilted (integrable_exp_gaussLogDens a)

private lemma integrable_sq_norm_gaussMeasure (a : ℝ) :
    Integrable (fun x : Euc 1 ↦ ‖x‖ ^ 2) (gaussMeasure a) := by
  rw [gaussMeasure, integrable_tilted_iff (integrable_exp_gaussLogDens a)]
  have hdom : Integrable
      (fun x : Euc 1 ↦ (8 + 2 * ‖a • e1‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖x - a • e1‖ ^ 2))
      MeasureTheory.volume :=
    ((integrable_exp_neg_mul_norm_sq (d := 1) (b := 1 / 4) (by norm_num)).comp_sub_right
      (a • e1)).const_mul _
  have hmeas : Continuous (fun x : Euc 1 ↦ Real.exp (gaussLogDens a x) • ‖x‖ ^ 2) :=
    (Real.continuous_exp.comp (continuous_gaussLogDens a)).smul (continuous_norm.pow 2)
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  let u : ℝ := ‖x - a • e1‖ ^ 2
  have htri : ‖x‖ ^ 2 ≤ 2 * u + 2 * ‖a • e1‖ ^ 2 := by
    have h1 : ‖x‖ ≤ ‖x - a • e1‖ + ‖a • e1‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - a • e1) (a • e1)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖x - a • e1‖ - ‖a • e1‖)]
  have hexp_split : Real.exp (gaussLogDens a x) = Real.exp (-u / 4) * Real.exp (-u / 4) := by
    rw [← Real.exp_add, gaussLogDens]; congr 1; dsimp only [u]; ring
  have hbound_u : u * Real.exp (-u / 4) ≤ 4 := by
    have h2 : u * Real.exp (-u / 4) ≤ 4 * Real.exp (u / 4) * Real.exp (-u / 4) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u / 4)]) (Real.exp_pos _).le
    have h0 : u / 4 + -u / 4 = 0 := by ring
    rwa [mul_assoc, ← Real.exp_add, h0, Real.exp_zero, mul_one] at h2
  have hexp_le1 : Real.exp (-u / 4) ≤ 1 :=
    Real.exp_le_one_iff.2 (by dsimp only [u]; nlinarith [sq_nonneg ‖x - a • e1‖])
  have hneg : -(1 / 4 : ℝ) * ‖x - a • e1‖ ^ 2 = -u / 4 := by dsimp only [u]; ring
  rw [hexp_split, hneg]
  have hp : 0 ≤ Real.exp (-u / 4) := (Real.exp_pos _).le
  nlinarith [mul_nonneg hp hp, mul_nonneg (sq_nonneg ‖a • e1‖) hp]

private lemma hasFiniteMoment_gaussMeasure (a : ℝ) :
    TauCeti.HasFiniteMoment 2 (gaussMeasure a) := by
  have : IsProbabilityMeasure (gaussMeasure a) := isProbabilityMeasure_gaussMeasure a
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : Euc 1))
    (continuous_const.edist continuous_id).aestronglyMeasurable]
  have hmem : MemLp (id : Euc 1 → Euc 1) 2 (gaussMeasure a) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 (integrable_sq_norm_gaussMeasure a)
  exact (memLp_congr_eNorm aestronglyMeasurable_id
    (continuous_const.edist continuous_id).aestronglyMeasurable
    (.of_forall fun x ↦ by simp [edist_zero_left, eNorm_eq_self, eNorm_eq_nnNorm])).1 hmem

private noncomputable def gaussP2 (a : ℝ) : P2 1 :=
  TauCeti.WassersteinSpace.mk (⟨gaussMeasure a, isProbabilityMeasure_gaussMeasure a⟩ :
    ProbabilityMeasure (Euc 1)) (hasFiniteMoment_gaussMeasure a)

private lemma coe_gaussP2 (a : ℝ) :
    ((gaussP2 a : ProbabilityMeasure (Euc 1)) : Measure (Euc 1)) = gaussMeasure a :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

private lemma gaussMeasure_map_sub (a c : ℝ) :
    (gaussMeasure a).map (fun x : Euc 1 ↦ x - c • e1) = gaussMeasure (a - c) := by
  have hcomp : gaussLogDens a = gaussLogDens (a - c) ∘ (fun x : Euc 1 ↦ x - c • e1) := by
    funext x; simp only [Function.comp_apply, gaussLogDens]
    congr 2; rw [sub_smul, sub_sub_sub_cancel_right]
  rw [gaussMeasure, gaussMeasure, hcomp,
    Measure.map_tilted MeasureTheory.volume (by fun_prop) (continuous_gaussLogDens _).measurable,
    (measurePreserving_sub_right MeasureTheory.volume (c • e1)).map_eq]

private lemma gaussP2_ne_of_ne {a b : ℝ} (hab : a ≠ b) : gaussP2 a ≠ gaussP2 b := by
  intro heq
  have hmeas : gaussMeasure a = gaussMeasure b := by rw [← coe_gaussP2 a, ← coe_gaussP2 b, heq]
  have hcoord : Continuous (fun v : Euc 1 ↦ v.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hmean : ∀ c : ℝ, ∫ x : Euc 1, x.ofLp 0 ∂(gaussMeasure c) = c := fun c ↦ by
    have : IsProbabilityMeasure (gaussMeasure 0) := isProbabilityMeasure_gaussMeasure 0
    have : IsProbabilityMeasure (gaussMeasure c) := isProbabilityMeasure_gaussMeasure c
    have hneg_map : (gaussMeasure 0).map (fun x : Euc 1 ↦ -x) = gaussMeasure 0 := by
      have heven : gaussLogDens 0 = gaussLogDens 0 ∘ (fun x : Euc 1 ↦ -x) := by
        funext x; simp [gaussLogDens]
      conv_lhs => rw [gaussMeasure, heven]
      rw [Measure.map_tilted MeasureTheory.volume measurable_neg
          (continuous_gaussLogDens 0).measurable, Measure.map_neg_eq_self MeasureTheory.volume]
      rfl
    have h0 : ∫ x : Euc 1, x.ofLp 0 ∂(gaussMeasure 0) = 0 := by
      have h1 : ∫ x : Euc 1, x.ofLp 0 ∂(gaussMeasure 0) =
          ∫ x : Euc 1, (-x).ofLp 0 ∂(gaussMeasure 0) := by
        conv_lhs => rw [← hneg_map]
        exact integral_map measurable_neg.aemeasurable hcoord.aestronglyMeasurable
      have h2 : ∫ x : Euc 1, (-x).ofLp 0 ∂(gaussMeasure 0) =
          -(∫ x : Euc 1, x.ofLp 0 ∂(gaussMeasure 0)) := by
        simpa using integral_neg (fun x : Euc 1 ↦ x.ofLp 0) (μ := gaussMeasure 0)
      linarith
    have hint_c : Integrable (fun x : Euc 1 ↦ x.ofLp 0) (gaussMeasure c) := by
      refine ((integrable_const (1 : ℝ)).add (integrable_sq_norm_gaussMeasure c)).mono'
        hcoord.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      nlinarith [show |x.ofLp 0| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0,
        sq_nonneg (‖x‖ - 1), norm_nonneg x]
    have hshift : (gaussMeasure c).map (fun x : Euc 1 ↦ x - c • e1) = gaussMeasure 0 := by
      simpa only [sub_self] using gaussMeasure_map_sub c c
    have hshift_int : ∫ x : Euc 1, (x - c • e1).ofLp 0 ∂(gaussMeasure c) = 0 := by
      rw [← h0, ← hshift, integral_map (by fun_prop) hcoord.aestronglyMeasurable]
    have hsub_eq : ∫ x : Euc 1, (x - c • e1).ofLp 0 ∂(gaussMeasure c) =
        (∫ x : Euc 1, x.ofLp 0 ∂(gaussMeasure c)) - c := by
      rw [show (fun x : Euc 1 ↦ (x - c • e1).ofLp 0) = fun x ↦ x.ofLp 0 - c from
          funext fun x ↦ by change x.ofLp 0 - c * 1 = x.ofLp 0 - c; ring,
        integral_sub hint_c (integrable_const c), integral_const, probReal_univ, one_smul]
    linarith
  exact hab (by rw [← hmean a, ← hmean b, hmeas])

private lemma integrable_gaussLogDens (a : ℝ) (ν : P2 1) :
    Integrable (gaussLogDens a) (ν : Measure (Euc 1)) := by
  refine ((integrable_sq_norm_of_P2 ν).add (integrable_const (‖a • e1‖ ^ 2))).mono'
    (continuous_gaussLogDens a).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [gaussLogDens, Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0),
    neg_neg, abs_of_nonneg (sq_nonneg _)]
  change (1 / 2 : ℝ) * ‖x - a • e1‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖a • e1‖ ^ 2
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x (a • e1)) 2,
    sq_nonneg (‖x‖ - ‖a • e1‖)]

private lemma halfSecondMoment_eq_integral (ν : P2 1) :
    halfSecondMoment ν = (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂(ν : Measure (Euc 1)) := by
  have hid : ∫ x, ‖(idLp ν : Euc 1 → Euc 1) x‖ ^ 2 ∂(ν : Measure (Euc 1)) =
      ∫ x, ‖x‖ ^ 2 ∂(ν : Measure (Euc 1)) :=
    integral_congr_ae ((idLp_ae_eq ν).mono fun x hx ↦ by dsimp only; rw [hx, id_eq])
  simpa only [pushforwardP2_idLp, norm_Lp_sq_eq_integral, hid] using
    halfSecondMoment_pushforwardP2 ν (idLp ν)

private lemma ereal_add_sub_coe (a : EReal) (r s : ℝ) :
    (a + (r : EReal)) - (s : EReal) = a + ((r - s : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => simp
  | coe x => rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add]; norm_cast; ring
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_add_coe]

private lemma ereal_sub_add_add_coe (a : EReal) (u v w : ℝ) :
    (a - (u : EReal) + (v : EReal)) + (w : EReal) = a + ((-u + v + w : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => simp
  | coe x =>
    rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]; norm_cast; ring
  | top => rw [EReal.top_sub_coe, EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]

/-- **Intended-domain non-vacuity witness for `prop_cv_generalized_geodesics_of_lip`**:
on $\mathbb{R}^1$, with $\mathcal{F}^+(\mu) = \mathcal{H}(\mu) + \int \|x\|^2\,\mathrm{d}\mu$
(real Boltzmann entropy plus $2$-strongly convex potential) and
$\mathcal{F}^-(\mu) = \frac{1}{2}\int \|x\|^2\,\mathrm{d}\mu$ ($1$-strongly convex,
$1$-Lipschitz gradient), the moving Gaussian sequence $\mu_k = \mathcal{N}(2^{-k}, 1)$ with
translation maps $T_k(x) = x - 2^{-(k+1)} e_1$ satisfies every hypothesis of
`prop_cv_generalized_geodesics_of_lip` with $\mu_0 \ne \mu_1$ and instantiates its convergence
rate for every $K \ge 1$. -/
theorem nonvacuous_cv_generalized_geodesics :
    let Vm : Euc 1 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let G : P2 1 → ℝ := fun μ ↦ 2 * halfSecondMoment μ
    let Fp : P2 1 → EReal := fun μ ↦ negEntropyP2 μ + ((G μ : ℝ) : EReal)
    let Fm : P2 1 → ℝ := potentialEnergyP2 Vm
    ∃ (μSeq : ℕ → P2 1) (TSeq : (k : ℕ) → Lp (Euc 1) 2 (μSeq k : Measure (Euc 1))),
      μSeq 0 ≠ μSeq 1 ∧
      ContDiff ℝ 1 Vm ∧
      (∀ x y : Euc 1, ‖∇ Vm x - ∇ Vm y‖ ≤ (1 : ℝ) * ‖x - y‖) ∧
      StrongConvexOn Set.univ (1 : ℝ) Vm ∧
      IsConvexAlongGeneralizedGeodesics (2 : ℝ) Fp ∧
      IsWCCCPSeqEReal Fp Fm μSeq TSeq ∧
      Fp (μSeq 0) ≠ ⊤ ∧
      ∀ (K : ℕ) (hK : 1 ≤ K),
        let F : P2 1 → ℝ := fun μ ↦ (Fp μ).toReal - Fm μ
        (∀ k : ℕ, Fp (μSeq k) ≠ ⊤ ∧ Fp (μSeq k) ≠ ⊥ ∧ μSeq k ∈ P2Ac 1) ∧
        finMin hK (fun k ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) ≤
          finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ∧
        finMin hK (fun k ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ≤
          (2 / ((2 : ℝ) + 1)) * ((F (μSeq 0) - F (μSeq K)) / K) := by
  intro Vm G Fp Fm
  let proj0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hproj0 : ∀ x : Euc 1, proj0 x = x.ofLp 0 := fun _ ↦ rfl
  have hVm_eq : Vm = fun x : Euc 1 ↦ (1 / 2 : ℝ) * (proj0 x) ^ 2 := funext fun x ↦ by
    simp only [Vm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, hproj0]
  have hVm_cd : ContDiff ℝ 1 Vm := hVm_eq ▸ contDiff_const.mul (proj0.contDiff.pow 2)
  have hVm_grad : ∀ x : Euc 1, ∇ Vm x = x := fun x ↦ by
    have h1 := ((proj0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
    rw [← hVm_eq] at h1
    exact (hasGradientAt_iff_hasFDerivAt.2 (h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [smul_apply, hproj0, InnerProductSpace.toDual_apply_apply, euc1_inner_eq,
        smul_eq_mul]; ring))).gradient
  have hVm_lip : ∀ x y : Euc 1, ‖∇ Vm x - ∇ Vm y‖ ≤ (1 : ℝ) * ‖x - y‖ := fun x y ↦ by
    rw [hVm_grad x, hVm_grad y, one_mul]
  have hnorm_sq_sc : StrongConvexOn Set.univ (2 : ℝ) (fun x : Euc 1 ↦ ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 : ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
    have h3 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (2 / 2) * (a * b) * ‖x - y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 =
        (1 - (a + b)) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) := by rw [h1, norm_sub_sq_real x y]; ring
    rw [hab, sub_self, zero_mul] at h3; simp only [smul_eq_mul]; linarith
  have hVm_sc : StrongConvexOn Set.univ (1 : ℝ) Vm :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have h := hnorm_sq_sc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [Vm, smul_eq_mul] at h ⊢; linarith⟩
  have hG_gg : IsConvexAlongGeneralizedGeodesics (2 : ℝ) (fun μ : P2 1 ↦ ((G μ : ℝ) : EReal)) := by
    rw [isConvexAlongGeneralizedGeodesics_iff]
    intro σ _
    have hpot := hnorm_sq_sc.convexAlongGeneralizedGeodesics_potentialEnergy
      (by fun_prop) (A := 0) (B := 0) (fun x ↦ by simp) σ
    have hfun : (fun ν : P2 1 ↦
        TauCeti.potentialEnergy (fun x : Euc 1 ↦ ‖x‖ ^ 2) (ν : Measure (Euc 1))) =
        fun ν : P2 1 ↦ ((G ν : ℝ) : EReal) := funext fun ν ↦ by
      rw [TauCeti.potentialEnergy_of_integrable (integrable_sq_norm_of_P2 ν)]
      congr 1; dsimp only [G]; linarith [halfSecondMoment_eq_integral ν]
    rwa [hfun] at hpot
  have hFp_gg : IsConvexAlongGeneralizedGeodesics (2 : ℝ) Fp := by
    rw [isConvexAlongGeneralizedGeodesics_iff]
    intro σ hσ
    have hadd := ((isConvexAlongGeneralizedGeodesics_iff.mp
      negEntropyP2_isConvexAlongGeneralizedGeodesics_one) σ hσ).add
      ((isConvexAlongGeneralizedGeodesics_iff.mp hG_gg) σ hσ)
      negEntropyP2_ne_bot (fun ν ↦ EReal.coe_ne_bot (G ν))
    rw [zero_add] at hadd; exact hadd
  have hFm_eq_half : Fm = halfSecondMoment := funext fun μ ↦ by
    rw [show Fm μ = potentialEnergyP2 Vm μ from rfl, potentialEnergyP2_def,
      halfSecondMoment_eq_integral μ, ← integral_const_mul]
  let m : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
  let μSeq : ℕ → P2 1 := fun k ↦ gaussP2 (m k)
  let cLp : (k : ℕ) → Lp (Euc 1) 2 (μSeq k : Measure (Euc 1)) := fun k ↦
    (memLp_const (m (k + 1) • e1)).toLp (fun _ ↦ m (k + 1) • e1)
  let TSeq : (k : ℕ) → Lp (Euc 1) 2 (μSeq k : Measure (Euc 1)) := fun k ↦ idLp (μSeq k) - cLp k
  have hne01 : μSeq 0 ≠ μSeq 1 := gaussP2_ne_of_ne (by dsimp only [m]; norm_num)
  have hm_sub : ∀ k : ℕ, m k - m (k + 1) = m (k + 1) := fun k ↦ by
    dsimp only [m]; rw [pow_succ]; ring
  have hpush_step : ∀ k : ℕ, pushforwardP2 (μSeq k) (TSeq k) = μSeq (k + 1) := fun k ↦ by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [coe_pushforwardP2]
    have hae : (TSeq k : Euc 1 → Euc 1) =ᵐ[(μSeq k : Measure (Euc 1))]
        fun x ↦ x - m (k + 1) • e1 := by
      filter_upwards [Lp.coeFn_sub (idLp (μSeq k)) (cLp k), idLp_ae_eq (μSeq k),
        (memLp_const (μ := (μSeq k : Measure (Euc 1))) (m (k + 1) • e1)).coeFn_toLp]
        with x hsub h1 h2
      dsimp only [TSeq]; rw [hsub, Pi.sub_apply, h1, id_eq]; exact congrArg (x - ·) h2
    rw [Measure.map_congr hae, coe_gaussP2, coe_gaussP2, gaussMeasure_map_sub, hm_sub k]
  have hseq : IsWCCCPSeqEReal Fp Fm μSeq TSeq := by
    refine isWCCCPSeqEReal_of_forall fun k ↦ isWCCCPStepEReal_iff.2 ⟨?_, (hpush_step k).symm⟩
    have : IsProbabilityMeasure (gaussMeasure (m (k + 1))) :=
      isProbabilityMeasure_gaussMeasure (m (k + 1))
    let c : Euc 1 := m (k + 1) • e1
    let Z : ℝ := ∫ x : Euc 1, Real.exp (gaussLogDens (m (k + 1)) x) ∂MeasureTheory.volume
    let Ck : ℝ := -Real.log Z + (1 / 2 : ℝ) * ‖idLp (μSeq k)‖ ^ 2 +
      inner ℝ (idLp (μSeq k)) (cLp k) - ‖c‖ ^ 2
    have hdecomp : ∀ T : Lp (Euc 1) 2 (μSeq k : Measure (Euc 1)),
        wcccpSubObjEReal Fp Fm (μSeq k) T =
          (InformationTheory.klDiv (pushforwardP2 (μSeq k) T : Measure (Euc 1))
            (gaussMeasure (m (k + 1))) : EReal) +
          (((1 / 2 : ℝ) * ‖T - TSeq k‖ ^ 2 + Ck : ℝ) : EReal) := fun T ↦ by
      let ν : P2 1 := pushforwardP2 (μSeq k) T
      have hkl := TauCeti.klDiv_tilted_eq_boltzmannEntropy (μ := (ν : Measure (Euc 1)))
        (integrable_exp_gaussLogDens (m (k + 1))) (integrable_gaussLogDens (m (k + 1)) ν)
      rw [probReal_univ, one_mul, EReal.coe_one, ← EReal.coe_one, ereal_add_sub_coe, sub_self,
        EReal.coe_zero, add_zero] at hkl
      have hint_f : ∫ x, gaussLogDens (m (k + 1)) x ∂(ν : Measure (Euc 1)) =
          -(1 / 2 : ℝ) * ‖T - cLp k‖ ^ 2 := by
        rw [show (ν : Measure (Euc 1)) = (μSeq k : Measure (Euc 1)).map T from
            coe_pushforwardP2 (μSeq k) T,
          integral_map (Lp.aestronglyMeasurable T).aemeasurable
            (continuous_gaussLogDens _).aestronglyMeasurable,
          norm_Lp_sq_eq_integral, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub T (cLp k),
          (memLp_const (μ := (μSeq k : Measure (Euc 1))) (m (k + 1) • e1)).coeFn_toLp]
          with x hsub hc
        rw [gaussLogDens, hsub, Pi.sub_apply]
        exact congrArg (fun v ↦ -(1 / 2 : ℝ) * ‖(T : Euc 1 → Euc 1) x - v‖ ^ 2) hc.symm
      have hc_norm : ‖cLp k‖ ^ 2 = ‖c‖ ^ 2 := by
        rw [norm_Lp_sq_eq_integral]
        calc ∫ x, ‖(cLp k : Euc 1 → Euc 1) x‖ ^ 2 ∂(μSeq k : Measure (Euc 1))
            = ∫ _x, ‖c‖ ^ 2 ∂(μSeq k : Measure (Euc 1)) :=
              integral_congr_ae ((memLp_const (m (k + 1) • e1)).coeFn_toLp.mono fun x hx ↦ by
                change ‖(cLp k : Euc 1 → Euc 1) x‖ ^ 2 = ‖m (k + 1) • e1‖ ^ 2; rw [hx])
          _ = ‖c‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      have halg : G ν - inner ℝ (idLp (μSeq k)) (T - idLp (μSeq k)) =
          -∫ x, gaussLogDens (m (k + 1)) x ∂(ν : Measure (Euc 1)) + Real.log Z +
            ((1 / 2 : ℝ) * ‖T - TSeq k‖ ^ 2 + Ck) := by
        have hG_eq : G ν = ‖T‖ ^ 2 := by
          dsimp only [G, ν]; rw [halfSecondMoment_pushforwardP2]; ring
        have hTSeq_eq : T - TSeq k = (T - idLp (μSeq k)) + cLp k := by dsimp only [TSeq]; abel
        rw [hG_eq, hint_f, hTSeq_eq, norm_add_sq_real, norm_sub_sq_real, norm_sub_sq_real,
          inner_sub_right, inner_sub_left, real_inner_self_eq_norm_sq, hc_norm]
        dsimp only [Ck]; rw [real_inner_comm (idLp (μSeq k)) T]; ring
      rw [wcccpSubObjEReal_def, show wassersteinGrad Fm (μSeq k) = idLp (μSeq k) from by
        rw [hFm_eq_half, wassersteinGrad_halfSecondMoment], gaussMeasure, hkl]
      dsimp only [Fp]
      rw [negEntropyP2_def, ereal_add_sub_coe, ereal_sub_add_add_coe, halg]
    intro T _
    change wcccpSubObjEReal Fp Fm (μSeq k) (TSeq k) ≤ wcccpSubObjEReal Fp Fm (μSeq k) T
    rw [hdecomp (TSeq k), hdecomp T, hpush_step k, coe_gaussP2, InformationTheory.klDiv_self,
      EReal.coe_ennreal_zero, zero_add, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      zero_add]
    have h2 : (Ck : EReal) ≤ (((1 / 2 : ℝ) * ‖T - TSeq k‖ ^ 2 + Ck : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]; linarith [sq_nonneg ‖T - TSeq k‖]
    simpa only [zero_add] using add_le_add (EReal.coe_ennreal_nonneg _) h2
  have hFp_fin0 : Fp (μSeq 0) ≠ ⊤ := by
    have : IsProbabilityMeasure (gaussMeasure (m 0)) := isProbabilityMeasure_gaussMeasure (m 0)
    have hkl := TauCeti.klDiv_tilted_eq_boltzmannEntropy (μ := (μSeq 0 : Measure (Euc 1)))
      (integrable_exp_gaussLogDens (m 0)) (integrable_gaussLogDens (m 0) (μSeq 0))
    rw [coe_gaussP2, show MeasureTheory.volume.tilted (gaussLogDens (m 0)) = gaussMeasure (m 0)
      from rfl, InformationTheory.klDiv_self, EReal.coe_ennreal_zero] at hkl
    have hent_top : negEntropyP2 (μSeq 0) ≠ ⊤ := fun htop ↦ by
      rw [negEntropyP2_def, coe_gaussP2] at htop
      rw [htop, EReal.top_sub_coe, EReal.top_add_coe, ← EReal.coe_one, EReal.top_add_coe,
        EReal.top_sub_coe] at hkl
      exact EReal.zero_ne_top hkl
    intro htop; dsimp only [Fp] at htop
    rcases EReal.add_eq_top_iff.1 htop with h1 | h2
    · exact hent_top h1.1
    · exact EReal.coe_ne_top _ h2.2
  refine ⟨μSeq, TSeq, hne01, hVm_cd, hVm_lip, hVm_sc, hFp_gg, hseq, hFp_fin0, fun K hK ↦ ?_⟩
  exact prop_cv_generalized_geodesics_of_lip (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hVm_cd hVm_lip hVm_sc hFp_gg hseq hFp_fin0 hK

end NonVacuity

end Papers.arxiv_2606_27767
