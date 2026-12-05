module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v1),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.MMDDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Strong

/-!
# Curve-Based Total Convexity, Squared MMD, and Luu et al. DC Decomposition

This module formalizes curve-based total convexity for potential and interaction energies, the
squared MMD decomposition into interaction and potential energies (Section 4, Eqs. (23)–(24)),
and the Luu et al. $L$-smooth kernel DC decomposition (Eq. (25) / Eq. (38)) from Clément Bonet,
Pierre-Cyril Aubin-Frankowski, and Youssef Mroueh, *Difference of Convex Programming in the
Wasserstein Space with Applications to MMD Optimization* (`arXiv:2606.27767v1`).

## Main declarations

- **Curve-based total convexity for potential and interaction energies**:
  `Papers.arxiv_2606_27767.convexOn_quadratic_lower_bound`,
  `Papers.arxiv_2606_27767.isTotallyConvexCurve_potentialEnergyP2`,
  `Papers.arxiv_2606_27767.isTotallyConvexCurveOn_potentialEnergyP2`,
  `Papers.arxiv_2606_27767.isTotallyConvexCurve_interactionEnergyP2`,
  `Papers.arxiv_2606_27767.isTotallyConvexCurveOn_interactionEnergyP2`,
  `Papers.arxiv_2606_27767.isTotallyConvexOn_potentialEnergyP2_strong`,
  `Papers.arxiv_2606_27767.isTotallyConvexOn_interactionEnergyP2_convex`.
- **Squared MMD and Luu et al. $L$-smooth decomposition** (Eqs. (23)–(25), Eq. (38)):
  `Papers.arxiv_2606_27767.mmdPotential`, `Papers.arxiv_2606_27767.mmdConst`,
  `Papers.arxiv_2606_27767.mmdHalfSq`, `Papers.arxiv_2606_27767.mmdHalfSq_nonneg`,
  `Papers.arxiv_2606_27767.luuMmdFp`, `Papers.arxiv_2606_27767.luuMmdFm`,
  `Papers.arxiv_2606_27767.luuMmd_isTotallyConvex`.

## Source correspondence

From `neurips_2026.tex` and `appendix.tex`:
- Section 4 (`\label{sec:mmd}`, Eqs. (23)–(25)), Appendix C.1 (Eq. (38)),
  and Appendix E.3 (lines 860–880).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_27767

/-! ### 1. Curve-Based Total Convexity for Potential and Interaction Energies -/

section CurveTotalConvexity

/-- Every convex function $V : \mathbb{R}^d \to \mathbb{R}$ with full domain admits a continuous
affine minorant and hence a negative quadratic lower bound $V(x) \ge -a - b\|x\|_2^2$
(Appendix E.3, lines 863–867). -/
theorem convexOn_quadratic_lower_bound {d : ℕ} {V : Euc d → ℝ}
    (hV_cvx : ConvexOn ℝ Set.univ V) :
    ∃ a b : ℝ, ∀ x : Euc d, -a - b * ‖x‖ ^ 2 ≤ V x := by
  have hV_cont : Continuous V :=
    continuousOn_univ.1 (by simpa using hV_cvx.continuousOn_interior)
  let f : Euc d → EReal := fun x ↦ (V x : EReal)
  have hf_epi : Convex ℝ {p : Euc d × ℝ | f p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, f, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
    have hcvx := hV_cvx.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hcvx
    exact hcvx.trans (by nlinarith)
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp hV_cont).lowerSemicontinuous
  obtain ⟨ℓ, c, hminor, _⟩ := TauCeti.exists_affine_le_of_lt hf_epi hf_lsc
    (fun x ↦ EReal.coe_ne_bot (V x)) (x₀ := 0) (t := V 0 - 1)
    (EReal.coe_lt_coe_iff.2 (by linarith))
  refine ⟨‖ℓ‖ + |c|, ‖ℓ‖, fun x ↦ ?_⟩
  have h1 : ℓ x + c ≤ V x := EReal.coe_le_coe_iff.1 (hminor x)
  have hℓ : |ℓ x| ≤ ‖ℓ‖ * ‖x‖ := Real.norm_eq_abs (ℓ x) ▸ ℓ.le_opNorm x
  have hx : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have hmul : ‖ℓ‖ * ‖x‖ ≤ ‖ℓ‖ * (1 + ‖x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hx (norm_nonneg ℓ)
  linarith [(abs_le.mp hℓ).1, neg_abs_le c]

private lemma integrable_comp_of_integrable_pushforwardP2 {d : ℕ} {V : Euc d → ℝ}
    (hV_meas : Measurable V) {μ : P2 d} (U : Lp (Euc d) 2 (μ : Measure (Euc d)))
    (hint : Integrable V (pushforwardP2 μ U : Measure (Euc d))) :
    Integrable (fun ω ↦ V (U ω)) (μ : Measure (Euc d)) := by
  let U_mk := (Lp.aestronglyMeasurable U).mk U
  have hU_ae : (U : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] U_mk :=
    (Lp.aestronglyMeasurable U).ae_eq_mk
  have hU_meas : Measurable U_mk := (Lp.aestronglyMeasurable U).measurable_mk
  rw [coe_pushforwardP2, Measure.map_congr hU_ae] at hint
  have hcomp := (integrable_map_measure hV_meas.aestronglyMeasurable hU_meas.aemeasurable).mp hint
  refine hcomp.congr ?_
  filter_upwards [hU_ae] with ω hω
  simp only [Function.comp_apply, hω]

/-- Integrability of a measurable function with quadratic growth $|V(x)| \le C(1 + \|x\|_2^2)$
against any $\eta \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem integrable_of_quad_growth_P2 {d : ℕ} (η : P2 d) {V : Euc d → ℝ}
    (hV_meas : Measurable V) {C : ℝ} (hC : ∀ x : Euc d, |V x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable V (η : Measure (Euc d)) := by
  have hsq : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) (η : Measure (Euc d)) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp η.hasFiniteMoment.memLp_id
  have hdom : Integrable (fun x : Euc d ↦ max C 0 * (1 + ‖x‖ ^ 2)) (η : Measure (Euc d)) :=
    ((integrable_const (1 : ℝ)).add hsq).const_mul (max C 0)
  refine hdom.mono' hV_meas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))

/-- Product-measure integrability of $(x, y) \mapsto W(x - y)$ for a measurable kernel profile
$W$ with quadratic growth $|W(z)| \le C(1 + \|z\|_2^2)$ and $\mu, \nu \in \mathcal{P}_2$. -/
theorem integrable_prod_of_quad_growth_P2 {d : ℕ} (μ ν : P2 d) {W : Euc d → ℝ}
    (hW_meas : Measurable W) {C : ℝ} (hC : ∀ z : Euc d, |W z| ≤ C * (1 + ‖z‖ ^ 2)) :
    Integrable (uncurry fun x y : Euc d ↦ W (x - y))
      ((μ : Measure (Euc d)).prod (ν : Measure (Euc d))) := by
  have hsq1 : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) (μ : Measure (Euc d)) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp μ.hasFiniteMoment.memLp_id
  have hsq2 : Integrable (fun y : Euc d ↦ ‖y‖ ^ 2) (ν : Measure (Euc d)) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp ν.hasFiniteMoment.memLp_id
  have hdom : Integrable (fun p : Euc d × Euc d ↦
      max C 0 * (1 + 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2))
      ((μ : Measure (Euc d)).prod (ν : Measure (Euc d))) := by
    have h1 : Integrable (fun p : Euc d × Euc d ↦ 1 + 2 * ‖p.1‖ ^ 2)
        ((μ : Measure (Euc d)).prod (ν : Measure (Euc d))) :=
      ((integrable_const (1 : ℝ)).add (hsq1.const_mul 2)).comp_fst
        (ν := (ν : Measure (Euc d)))
    have h2 : Integrable (fun p : Euc d × Euc d ↦ 2 * ‖p.2‖ ^ 2)
        ((μ : Measure (Euc d)).prod (ν : Measure (Euc d))) :=
      (hsq2.const_mul 2).comp_snd (μ := (μ : Measure (Euc d)))
    exact ((h1.add h2).const_mul (max C 0)).congr (.of_forall fun p ↦ by
      simp only [Pi.add_apply])
  refine hdom.mono' (hW_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  dsimp only [uncurry]
  rw [Real.norm_eq_abs]
  have hsq_le : 1 + ‖p.1 - p.2‖ ^ 2 ≤ 1 + 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
    have htri := norm_sub_le p.1 p.2
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖), sq_nonneg ‖p.1 - p.2‖, norm_nonneg p.1, norm_nonneg p.2,
      norm_nonneg (p.1 - p.2)]
  calc |W (p.1 - p.2)| ≤ C * (1 + ‖p.1 - p.2‖ ^ 2) := hC (p.1 - p.2)
    _ ≤ max C 0 * (1 + ‖p.1 - p.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ ≤ max C 0 * (1 + 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (le_max_right C 0)

private lemma ae_mem_of_pushforwardP2_mem_P2Supported {d : ℕ} {Ω : Set (Euc d)}
    (hΩ_closed : IsClosed Ω) {μ : P2 d} {T : Lp (Euc d) 2 (μ : Measure (Euc d))}
    (hTΩ : pushforwardP2 μ T ∈ P2Supported Ω) :
    ∀ᵐ ω ∂(μ : Measure (Euc d)), T ω ∈ Ω := by
  let T_mk := (Lp.aestronglyMeasurable T).mk T
  have hT_ae : (T : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] T_mk :=
    (Lp.aestronglyMeasurable T).ae_eq_mk
  have hT_meas : Measurable T_mk := (Lp.aestronglyMeasurable T).measurable_mk
  have hnull : ((μ : Measure (Euc d)).map T_mk) Ωᶜ = 0 := by
    have h0 : ((pushforwardP2 μ T : ProbabilityMeasure (Euc d)) : Measure (Euc d)) Ωᶜ = 0 :=
      mem_P2Supported_iff.1 hTΩ
    rwa [coe_pushforwardP2, Measure.map_congr hT_ae] at h0
  rw [Measure.map_apply hT_meas hΩ_closed.measurableSet.compl] at hnull
  have hae_mk : ∀ᵐ ω ∂(μ : Measure (Euc d)), T_mk ω ∈ Ω := ae_iff.2 hnull
  filter_upwards [hae_mk, hT_ae] with ω h1 h2
  rwa [h2]

private lemma measurable_indicator_of_continuousOn {d : ℕ} {Ω : Set (Euc d)}
    (hΩ_comp : IsCompact Ω) {V : Euc d → ℝ} (hV_cont : ContinuousOn V Ω) :
    Measurable (Ω.indicator V) := by
  have hemb : MeasurableEmbedding (Subtype.val : Ω → Euc d) :=
    MeasurableEmbedding.subtype_coe hΩ_comp.isClosed.measurableSet
  have hext : Function.extend (Subtype.val : Ω → Euc d) (Ω.domRestrict V) 0 = Ω.indicator V := by
    ext x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, ← Subtype.coe_mk x hx,
        Subtype.val_injective.extend_apply, Set.domRestrict_apply]
    · rw [Set.indicator_of_notMem hx,
        Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2))]
      rfl
  rw [← hext]
  exact hemb.measurable_extend hV_cont.domRestrict.measurable measurable_const

/-- Curve-based $\alpha$-total convexity (Eq. (4)) of the potential energy
$\mathcal{V}(\mu) = \int V\,d\mu$ for a measurable $\alpha$-strongly convex potential
$V : \mathbb{R}^d \to \mathbb{R}$ integrable against every $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
theorem isTotallyConvexCurve_potentialEnergyP2 {d : ℕ} {V : Euc d → ℝ} {α : ℝ}
    (hV_meas : Measurable V) (hV_sc : StrongConvexOn Set.univ α V)
    (hint : ∀ η : P2 d, Integrable V (η : Measure (Euc d))) :
    IsTotallyConvexCurve α (potentialEnergyP2 V) := by
  rw [isTotallyConvexCurve_iff]
  intro μ T S t ht
  have hT_int := integrable_comp_of_integrable_pushforwardP2 hV_meas T (hint (pushforwardP2 μ T))
  have hS_int := integrable_comp_of_integrable_pushforwardP2 hV_meas S (hint (pushforwardP2 μ S))
  let U : Lp (Euc d) 2 (μ : Measure (Euc d)) := (1 - t) • T + t • S
  have hU_int := integrable_comp_of_integrable_pushforwardP2 hV_meas U (hint (pushforwardP2 μ U))
  have hsq_int : Integrable (fun ω ↦ (α * (t * (1 - t) / 2)) * ‖T ω - S ω‖ ^ 2)
      (μ : Measure (Euc d)) := by
    have hTS := (Lp.memLp T).sub (Lp.memLp S)
    exact ((memLp_two_iff_integrable_sq_norm hTS.aestronglyMeasurable).mp hTS).const_mul _
  have hnorm_sq : ∫ ω, ‖T ω - S ω‖ ^ 2 ∂(μ : Measure (Euc d)) = ‖T - S‖ ^ 2 := by
    rw [norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub T S] with ω hω
    rw [hω, Pi.sub_apply]
  have hae : (fun ω ↦ V (U ω)) ≤ᵐ[(μ : Measure (Euc d))]
      fun ω ↦ (1 - t) * V (T ω) + t * V (S ω) - (α * (t * (1 - t) / 2)) * ‖T ω - S ω‖ ^ 2 := by
    filter_upwards [Lp.coeFn_add ((1 - t) • T) (t • S), Lp.coeFn_smul (1 - t) T,
      Lp.coeFn_smul t S] with ω hadd hsm1 hsm2
    have hUω : U ω = (1 - t) • T ω + t • S ω := by
      dsimp only [U]
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
    rw [hUω]
    have hpt := hV_sc.2 (Set.mem_univ (T ω)) (Set.mem_univ (S ω))
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hpt
    linarith
  rw [potentialEnergyP2_def, potentialEnergyP2_def, potentialEnergyP2_def,
    coe_pushforwardP2, coe_pushforwardP2, coe_pushforwardP2]
  have hmap_eq : ∀ W : Lp (Euc d) 2 (μ : Measure (Euc d)),
      ∫ x, V x ∂((μ : Measure (Euc d)).map W) = ∫ ω, V (W ω) ∂(μ : Measure (Euc d)) := fun W ↦ by
    let W_mk := (Lp.aestronglyMeasurable W).mk W
    have hW_ae : (W : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] W_mk :=
      (Lp.aestronglyMeasurable W).ae_eq_mk
    have hW_meas : Measurable W_mk := (Lp.aestronglyMeasurable W).measurable_mk
    rw [Measure.map_congr hW_ae, integral_map hW_meas.aemeasurable hV_meas.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hW_ae] with ω hω
    simp only [hω]
  rw [hmap_eq U, hmap_eq T, hmap_eq S]
  have h1 := MeasureTheory.integral_sub
    ((hT_int.const_mul (1 - t)).add (hS_int.const_mul t)) hsq_int
  have h2 := MeasureTheory.integral_add (hT_int.const_mul (1 - t)) (hS_int.const_mul t)
  rw [integral_const_mul, integral_const_mul] at h2
  have h3 : ∫ a : Euc d, (α * (t * (1 - t) / 2)) * ‖T a - S a‖ ^ 2 ∂(μ : Measure (Euc d)) =
      α * (t * (1 - t) / 2) * ‖T - S‖ ^ 2 := by
    rw [integral_const_mul, hnorm_sq]
  have hmono := integral_mono_ae hU_int
    (((hT_int.const_mul (1 - t)).add (hS_int.const_mul t)).sub hsq_int) hae
  dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2 hmono
  linarith

/-- Curve-based $\alpha$-total convexity of $\mathcal{V}(\mu) = \int V\,d\mu$ when $V$ is
measurable, $\alpha$-strongly convex, and has quadratic growth $|V(x)| \le C(1 + \|x\|_2^2)$. -/
theorem isTotallyConvexCurve_potentialEnergyP2_of_quad_growth {d : ℕ} {V : Euc d → ℝ} {α C : ℝ}
    (hV_meas : Measurable V) (hV_sc : StrongConvexOn Set.univ α V)
    (hC : ∀ x : Euc d, |V x| ≤ C * (1 + ‖x‖ ^ 2)) :
    IsTotallyConvexCurve α (potentialEnergyP2 V) :=
  isTotallyConvexCurve_potentialEnergyP2 hV_meas hV_sc fun η ↦
    integrable_of_quad_growth_P2 η hV_meas hC

/-- Curve-based $\alpha$-total convexity on $\mathcal{P}_2(\Omega)$ of the potential energy
$\mathcal{V}(\mu) = \int V\,d\mu$ for a continuous $\alpha$-strongly convex potential $V$ on a
compact convex set $\Omega \subseteq \mathbb{R}^d$. -/
theorem isTotallyConvexCurveOn_potentialEnergyP2 {d : ℕ} {Ω : Set (Euc d)} {V : Euc d → ℝ}
    {α : ℝ} (hΩ_comp : IsCompact Ω) (hV_cont : ContinuousOn V Ω)
    (hV_sc : StrongConvexOn Ω α V) :
    IsTotallyConvexCurveOn (P2Supported Ω) α (potentialEnergyP2 V) := by
  rw [isTotallyConvexCurveOn_iff]
  intro μ T S t _ hTΩ hSΩ ht
  let V_ind : Euc d → ℝ := Ω.indicator V
  have hV_meas : Measurable V_ind := measurable_indicator_of_continuousOn hΩ_comp hV_cont
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ Ω, |V x| ≤ M := by
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp⟩
    · obtain ⟨M, hM⟩ := (hΩ_comp.image_of_continuousOn hV_cont).isBounded.subset_closedBall 0
      refine ⟨max M 0, fun x hx ↦ ?_⟩
      have h1 := hM (Set.mem_image_of_mem V hx)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left M 0)
  let U : Lp (Euc d) 2 (μ : Measure (Euc d)) := (1 - t) • T + t • S
  have hT_mem := ae_mem_of_pushforwardP2_mem_P2Supported hΩ_comp.isClosed hTΩ
  have hS_mem := ae_mem_of_pushforwardP2_mem_P2Supported hΩ_comp.isClosed hSΩ
  have hU_mem : ∀ᵐ ω ∂(μ : Measure (Euc d)), U ω ∈ Ω := by
    filter_upwards [hT_mem, hS_mem, Lp.coeFn_add ((1 - t) • T) (t • S),
      Lp.coeFn_smul (1 - t) T, Lp.coeFn_smul t S] with ω hTω hSω hadd hsm1 hsm2
    have hUω : U ω = (1 - t) • T ω + t • S ω := by
      dsimp only [U]
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
    rw [hUω]
    exact hV_sc.1 hTω hSω (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hmap_ind : ∀ W : Lp (Euc d) 2 (μ : Measure (Euc d)),
      (∀ᵐ ω ∂(μ : Measure (Euc d)), W ω ∈ Ω) →
      Integrable (fun ω ↦ V_ind (W ω)) (μ : Measure (Euc d)) ∧
        ∫ x, V x ∂((μ : Measure (Euc d)).map W) = ∫ ω, V_ind (W ω) ∂(μ : Measure (Euc d)) := by
    intro W hWΩ
    let W_mk := (Lp.aestronglyMeasurable W).mk W
    have hW_ae : (W : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] W_mk :=
      (Lp.aestronglyMeasurable W).ae_eq_mk
    have hW_meas : Measurable W_mk := (Lp.aestronglyMeasurable W).measurable_mk
    have hW_int : Integrable (fun ω ↦ V_ind (W ω)) (μ : Measure (Euc d)) := by
      refine (integrable_const M).mono'
        (hV_meas.comp_aemeasurable (Lp.aestronglyMeasurable W).aemeasurable).aestronglyMeasurable ?_
      filter_upwards [hWΩ] with ω hω
      rw [Real.norm_eq_abs]
      simp only [V_ind, Set.indicator_of_mem hω]
      exact hM (W ω) hω
    have hnull : ((μ : Measure (Euc d)).map W) Ωᶜ = 0 := by
      rw [Measure.map_congr hW_ae, Measure.map_apply hW_meas hΩ_comp.isClosed.measurableSet.compl]
      refine ae_iff.1 ?_
      filter_upwards [hWΩ, hW_ae] with ω h1 h2
      rwa [← h2]
    have heq_map : ∫ x, V x ∂((μ : Measure (Euc d)).map W) =
        ∫ x, V_ind x ∂((μ : Measure (Euc d)).map W) := by
      refine integral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      by_contra hmem
      exact hx (by simp only [V_ind, Set.indicator_of_mem (Set.notMem_compl_iff.mp hmem)])
    refine ⟨hW_int, heq_map.trans ?_⟩
    rw [Measure.map_congr hW_ae, integral_map hW_meas.aemeasurable hV_meas.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hW_ae] with ω hω
    simp only [hω]
  obtain ⟨hT_int, hT_eq⟩ := hmap_ind T hT_mem
  obtain ⟨hS_int, hS_eq⟩ := hmap_ind S hS_mem
  obtain ⟨hU_int, hU_eq⟩ := hmap_ind U hU_mem
  have hsq_int : Integrable (fun ω ↦ (α * (t * (1 - t) / 2)) * ‖T ω - S ω‖ ^ 2)
      (μ : Measure (Euc d)) := by
    have hTS := (Lp.memLp T).sub (Lp.memLp S)
    exact ((memLp_two_iff_integrable_sq_norm hTS.aestronglyMeasurable).mp hTS).const_mul _
  have hnorm_sq : ∫ ω, ‖T ω - S ω‖ ^ 2 ∂(μ : Measure (Euc d)) = ‖T - S‖ ^ 2 := by
    rw [norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub T S] with ω hω
    rw [hω, Pi.sub_apply]
  have hae : (fun ω ↦ V_ind (U ω)) ≤ᵐ[(μ : Measure (Euc d))]
      fun ω ↦ (1 - t) * V_ind (T ω) + t * V_ind (S ω) -
        (α * (t * (1 - t) / 2)) * ‖T ω - S ω‖ ^ 2 := by
    filter_upwards [hT_mem, hS_mem, hU_mem, Lp.coeFn_add ((1 - t) • T) (t • S),
      Lp.coeFn_smul (1 - t) T, Lp.coeFn_smul t S] with ω hTω hSω hUω hadd hsm1 hsm2
    simp only [V_ind, Set.indicator_of_mem hUω, Set.indicator_of_mem hTω, Set.indicator_of_mem hSω]
    have hU_pt : U ω = (1 - t) • T ω + t • S ω := by
      dsimp only [U]
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
    rw [hU_pt]
    have hpt := hV_sc.2 hTω hSω (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hpt
    linarith
  rw [potentialEnergyP2_def, potentialEnergyP2_def, potentialEnergyP2_def,
    coe_pushforwardP2, coe_pushforwardP2, coe_pushforwardP2]
  rw [hU_eq, hT_eq, hS_eq]
  have h1 := MeasureTheory.integral_sub
    ((hT_int.const_mul (1 - t)).add (hS_int.const_mul t)) hsq_int
  have h2 := MeasureTheory.integral_add (hT_int.const_mul (1 - t)) (hS_int.const_mul t)
  rw [integral_const_mul, integral_const_mul] at h2
  have h3 : ∫ a : Euc d, (α * (t * (1 - t) / 2)) * ‖T a - S a‖ ^ 2 ∂(μ : Measure (Euc d)) =
      α * (t * (1 - t) / 2) * ‖T - S‖ ^ 2 := by
    rw [integral_const_mul, hnorm_sq]
  have hmono := integral_mono_ae hU_int
    (((hT_int.const_mul (1 - t)).add (hS_int.const_mul t)).sub hsq_int) hae
  dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2 hmono
  linarith

/-- Curve-based $0$-total convexity (Eq. (4)) of the interaction energy
$\mathcal{W}(\mu) = \frac{1}{2}\iint W(x - y)\,d\mu(x)\,d\mu(y)$ for a convex kernel
$W : \mathbb{R}^d \to \mathbb{R}$ integrable against $\eta \otimes \eta$ for all
$\eta \in \mathcal{P}_2(\mathbb{R}^d)$ (Appendix E.3, line 871). -/
theorem isTotallyConvexCurve_interactionEnergyP2 {d : ℕ} {W : Euc d → ℝ}
    (hW_cvx : ConvexOn ℝ Set.univ W)
    (hint : ∀ η : P2 d, Integrable (uncurry fun x y : Euc d ↦ W (x - y))
      ((η : Measure (Euc d)).prod (η : Measure (Euc d)))) :
    IsTotallyConvexCurve 0 (interactionEnergyP2 W) := by
  have hW_meas : Measurable W :=
    (continuousOn_univ.1 (by simpa using hW_cvx.continuousOn_interior)).measurable
  rw [isTotallyConvexCurve_iff]
  intro μ T S t ht
  rw [zero_mul, zero_mul, sub_zero]
  let U : Lp (Euc d) 2 (μ : Measure (Euc d)) := (1 - t) • T + t • S
  have hint_prod : ∀ V : Lp (Euc d) 2 (μ : Measure (Euc d)),
      Integrable (uncurry fun ω₁ ω₂ : Euc d ↦ W (V ω₁ - V ω₂))
        ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) ∧
      interactionEnergyP2 W (pushforwardP2 μ V) =
        (1 / 2 : ℝ) * ∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦ W (V ω₁ - V ω₂)) p
          ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) := fun V ↦ by
    let V_mk := (Lp.aestronglyMeasurable V).mk V
    have hV_ae : (V : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] V_mk :=
      (Lp.aestronglyMeasurable V).ae_eq_mk
    have hV_meas : Measurable V_mk := (Lp.aestronglyMeasurable V).measurable_mk
    have hmap1 : (pushforwardP2 μ V : Measure (Euc d)) = (μ : Measure (Euc d)).map V_mk := by
      rw [coe_pushforwardP2, Measure.map_congr hV_ae]
    have hmap2 : ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))).map (Prod.map V_mk V_mk) =
        ((pushforwardP2 μ V : Measure (Euc d)).prod (pushforwardP2 μ V : Measure (Euc d))) := by
      rw [hmap1, Measure.map_prod_map _ _ hV_meas hV_meas]
    have hW_prod_meas : Measurable (uncurry fun x y : Euc d ↦ W (x - y)) :=
      hW_meas.comp (measurable_fst.sub measurable_snd)
    have hW_int := hint (pushforwardP2 μ V)
    rw [← hmap2] at hW_int
    have hcomp_int := (integrable_map_measure hW_prod_meas.aestronglyMeasurable
      (hV_meas.prodMap hV_meas).aemeasurable).mp hW_int
    have hae_prod : (uncurry (fun x y : Euc d ↦ W (x - y)) ∘ Prod.map V_mk V_mk) =ᵐ[
        (μ : Measure (Euc d)).prod (μ : Measure (Euc d))]
        uncurry fun ω₁ ω₂ : Euc d ↦ W (V ω₁ - V ω₂) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hV_ae,
        Measure.quasiMeasurePreserving_snd.ae hV_ae] with p h1 h2
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, uncurry, h1, h2]
    refine ⟨hcomp_int.congr hae_prod, ?_⟩
    rw [interactionEnergyP2_def]
    change (1 / 2 : ℝ) * ∫ x, ∫ y, (uncurry fun x y : Euc d ↦ W (x - y)) (x, y)
      ∂(pushforwardP2 μ V : Measure (Euc d)) ∂(pushforwardP2 μ V : Measure (Euc d)) = _
    rw [← integral_prod (uncurry fun x y : Euc d ↦ W (x - y)) (hint (pushforwardP2 μ V)),
      ← hmap2,
      integral_map (hV_meas.prodMap hV_meas).aemeasurable hW_prod_meas.aestronglyMeasurable]
    change (1 / 2 : ℝ) * ∫ p, ((uncurry fun x y : Euc d ↦ W (x - y)) ∘ Prod.map V_mk V_mk) p
      ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) = _
    rw [integral_congr_ae hae_prod]
  obtain ⟨hT_int, hT_eq⟩ := hint_prod T
  obtain ⟨hS_int, hS_eq⟩ := hint_prod S
  obtain ⟨hU_int, hU_eq⟩ := hint_prod U
  rw [hU_eq, hT_eq, hS_eq]
  have hae : (uncurry fun ω₁ ω₂ : Euc d ↦ W (U ω₁ - U ω₂)) ≤ᵐ[
      (μ : Measure (Euc d)).prod (μ : Measure (Euc d))]
      fun p ↦ (1 - t) * uncurry (fun ω₁ ω₂ : Euc d ↦ W (T ω₁ - T ω₂)) p +
        t * uncurry (fun ω₁ ω₂ : Euc d ↦ W (S ω₁ - S ω₂)) p := by
    have hU_ae : (U : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))]
        fun ω ↦ (1 - t) • T ω + t • S ω := by
      filter_upwards [Lp.coeFn_add ((1 - t) • T) (t • S), Lp.coeFn_smul (1 - t) T,
        Lp.coeFn_smul t S] with ω hadd hsm1 hsm2
      dsimp only [U]
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hU_ae,
      Measure.quasiMeasurePreserving_snd.ae hU_ae] with p h1 h2
    simp only [uncurry, h1, h2]
    have hlin : ((1 - t) • T p.1 + t • S p.1) - ((1 - t) • T p.2 + t • S p.2) =
        (1 - t) • (T p.1 - T p.2) + t • (S p.1 - S p.2) := by module
    rw [hlin]
    have hpt := hW_cvx.2 (Set.mem_univ (T p.1 - T p.2)) (Set.mem_univ (S p.1 - S p.2))
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [smul_eq_mul] using hpt
  have hint_le := integral_mono_ae hU_int
    ((hT_int.const_mul (1 - t)).add (hS_int.const_mul t)) hae
  have h1 := MeasureTheory.integral_add (hT_int.const_mul (1 - t)) (hS_int.const_mul t)
  rw [integral_const_mul, integral_const_mul] at h1
  dsimp only [Pi.add_apply] at hint_le
  have hmul_le : (1 / 2 : ℝ) * ∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦ W (U ω₁ - U ω₂)) p
      ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) ≤
      (1 / 2 : ℝ) * ((1 - t) * ∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦ W (T ω₁ - T ω₂)) p
        ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) +
      t * ∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦ W (S ω₁ - S ω₂)) p
        ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d)))) := by
    linarith
  linarith

/-- Curve-based $0$-total convexity of $\mathcal{W}(\mu) = \frac{1}{2}\iint W(x - y)\,d\mu\,d\mu$
when $W$ is convex with quadratic growth $|W(z)| \le C(1 + \|z\|_2^2)$. -/
theorem isTotallyConvexCurve_interactionEnergyP2_of_quad_growth {d : ℕ} {W : Euc d → ℝ} {C : ℝ}
    (hW_cvx : ConvexOn ℝ Set.univ W) (hC : ∀ z : Euc d, |W z| ≤ C * (1 + ‖z‖ ^ 2)) :
    IsTotallyConvexCurve 0 (interactionEnergyP2 W) :=
  isTotallyConvexCurve_interactionEnergyP2 hW_cvx fun η ↦
    integrable_prod_of_quad_growth_P2 η η
      (continuousOn_univ.1 (by simpa using hW_cvx.continuousOn_interior)).measurable hC

/-- Curve-based $0$-total convexity on $\mathcal{P}_2(\Omega)$ of the interaction energy
$\mathcal{W}(\mu) = \frac{1}{2}\iint W(x - y)\,d\mu(x)\,d\mu(y)$ when $W$ is continuous and
convex on $\Omega - \Omega$ for a compact convex set $\Omega \subseteq \mathbb{R}^d$. -/
theorem isTotallyConvexCurveOn_interactionEnergyP2 {d : ℕ} {Ω : Set (Euc d)} {W : Euc d → ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hW_cont : ContinuousOn W (Ω - Ω))
    (hW_cvx : ConvexOn ℝ (Ω - Ω) W) :
    IsTotallyConvexCurveOn (P2Supported Ω) 0 (interactionEnergyP2 W) := by
  rw [isTotallyConvexCurveOn_iff]
  intro μ T S t _ hTΩ hSΩ ht
  rw [zero_mul, zero_mul, sub_zero]
  let D : Set (Euc d) := Ω - Ω
  have hD_eq : D = (fun p : Euc d × Euc d ↦ p.1 - p.2) '' (Ω ×ˢ Ω) := by
    ext z
    simp [D, Set.mem_sub, eq_comm]
  have hD_comp : IsCompact D := by
    rw [hD_eq]
    exact (hΩ_comp.prod hΩ_comp).image (continuous_fst.sub continuous_snd)
  let W_ind : Euc d → ℝ := D.indicator W
  have hW_meas : Measurable W_ind := measurable_indicator_of_continuousOn hD_comp hW_cont
  have hW_prod_meas : Measurable (uncurry fun x y : Euc d ↦ W_ind (x - y)) :=
    hW_meas.comp (measurable_fst.sub measurable_snd)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ D, |W z| ≤ M := by
    rcases D.eq_empty_or_nonempty with hD_empty | hne
    · refine ⟨0, fun z hz ↦ ?_⟩
      rw [hD_empty] at hz
      exact False.elim hz
    · obtain ⟨M, hM⟩ := (hD_comp.image_of_continuousOn hW_cont).isBounded.subset_closedBall 0
      refine ⟨max M 0, fun z hz ↦ ?_⟩
      have h1 := hM (Set.mem_image_of_mem W hz)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left M 0)
  let U : Lp (Euc d) 2 (μ : Measure (Euc d)) := (1 - t) • T + t • S
  have hT_mem := ae_mem_of_pushforwardP2_mem_P2Supported hΩ_comp.isClosed hTΩ
  have hS_mem := ae_mem_of_pushforwardP2_mem_P2Supported hΩ_comp.isClosed hSΩ
  have hU_mem : ∀ᵐ ω ∂(μ : Measure (Euc d)), U ω ∈ Ω := by
    filter_upwards [hT_mem, hS_mem, Lp.coeFn_add ((1 - t) • T) (t • S),
      Lp.coeFn_smul (1 - t) T, Lp.coeFn_smul t S] with ω hTω hSω hadd hsm1 hsm2
    have hUω : U ω = (1 - t) • T ω + t • S ω := by
      dsimp only [U]
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
    rw [hUω]
    exact hΩ_conv hTω hSω (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hint_prod : ∀ V : Lp (Euc d) 2 (μ : Measure (Euc d)),
      (∀ᵐ ω ∂(μ : Measure (Euc d)), V ω ∈ Ω) →
      Integrable (uncurry fun ω₁ ω₂ : Euc d ↦ W_ind (V ω₁ - V ω₂))
        ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) ∧
      interactionEnergyP2 W (pushforwardP2 μ V) =
        (1 / 2 : ℝ) * ∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦ W_ind (V ω₁ - V ω₂)) p
          ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) := fun V hVΩ ↦ by
    let V_mk := (Lp.aestronglyMeasurable V).mk V
    have hV_ae : (V : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] V_mk :=
      (Lp.aestronglyMeasurable V).ae_eq_mk
    have hV_meas : Measurable V_mk := (Lp.aestronglyMeasurable V).measurable_mk
    have hV_int : Integrable (uncurry fun ω₁ ω₂ : Euc d ↦ W_ind (V ω₁ - V ω₂))
        ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) := by
      refine (integrable_const M).mono' (hW_prod_meas.comp_aemeasurable
        ((Lp.aestronglyMeasurable V).aemeasurable.prodMap
          (Lp.aestronglyMeasurable V).aemeasurable)).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hVΩ,
        Measure.quasiMeasurePreserving_snd.ae hVΩ] with p h1 h2
      have hsub : V p.1 - V p.2 ∈ D := Set.sub_mem_sub h1 h2
      simp only [uncurry, W_ind, Set.indicator_of_mem hsub, Real.norm_eq_abs]
      exact hM _ hsub
    have hmap1 : (pushforwardP2 μ V : Measure (Euc d)) = (μ : Measure (Euc d)).map V_mk := by
      rw [coe_pushforwardP2, Measure.map_congr hV_ae]
    have hmap2 : ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))).map (Prod.map V_mk V_mk) =
        ((pushforwardP2 μ V : Measure (Euc d)).prod (pushforwardP2 μ V : Measure (Euc d))) := by
      rw [hmap1, Measure.map_prod_map _ _ hV_meas hV_meas]
    have hae_prod : (uncurry (fun x y : Euc d ↦ W_ind (x - y)) ∘ Prod.map V_mk V_mk) =ᵐ[
        (μ : Measure (Euc d)).prod (μ : Measure (Euc d))]
        uncurry fun ω₁ ω₂ : Euc d ↦ W_ind (V ω₁ - V ω₂) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hV_ae,
        Measure.quasiMeasurePreserving_snd.ae hV_ae] with p h1 h2
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, uncurry, h1, h2]
    have hW_ind_prod : Integrable (uncurry fun x y : Euc d ↦ W_ind (x - y))
        ((pushforwardP2 μ V : Measure (Euc d)).prod (pushforwardP2 μ V : Measure (Euc d))) := by
      rw [← hmap2]
      exact (integrable_map_measure hW_prod_meas.aestronglyMeasurable
        (hV_meas.prodMap hV_meas).aemeasurable).mpr (hV_int.congr hae_prod.symm)
    have hnull : ((pushforwardP2 μ V : Measure (Euc d))) Ωᶜ = 0 := by
      rw [hmap1, Measure.map_apply hV_meas hΩ_comp.isClosed.measurableSet.compl]
      refine ae_iff.1 ?_
      filter_upwards [hVΩ, hV_ae] with ω h1 h2
      rwa [← h2]
    have houter : ∀ x ∈ Ω, ∫ y, W (x - y) ∂(pushforwardP2 μ V : Measure (Euc d)) =
        ∫ y, W_ind (x - y) ∂(pushforwardP2 μ V : Measure (Euc d)) := fun x hx ↦ by
      refine integral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy ↦ ?_) hnull
      by_contra hmem
      exact hy (Set.indicator_of_mem (Set.sub_mem_sub hx (Set.notMem_compl_iff.mp hmem)) W).symm
    have heq_double : ∫ x, ∫ y, W (x - y) ∂(pushforwardP2 μ V : Measure (Euc d))
        ∂(pushforwardP2 μ V : Measure (Euc d)) =
        ∫ x, ∫ y, W_ind (x - y) ∂(pushforwardP2 μ V : Measure (Euc d))
        ∂(pushforwardP2 μ V : Measure (Euc d)) := by
      refine integral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      by_contra hmem
      exact hx (houter x (Set.notMem_compl_iff.mp hmem))
    refine ⟨hV_int, ?_⟩
    rw [interactionEnergyP2_def, heq_double]
    change (1 / 2 : ℝ) * ∫ x, ∫ y, (uncurry fun x y : Euc d ↦ W_ind (x - y)) (x, y)
      ∂(pushforwardP2 μ V : Measure (Euc d)) ∂(pushforwardP2 μ V : Measure (Euc d)) = _
    rw [← integral_prod (uncurry fun x y : Euc d ↦ W_ind (x - y)) hW_ind_prod, ← hmap2,
      integral_map (hV_meas.prodMap hV_meas).aemeasurable hW_prod_meas.aestronglyMeasurable]
    change (1 / 2 : ℝ) * ∫ p, ((uncurry fun x y : Euc d ↦ W_ind (x - y)) ∘ Prod.map V_mk V_mk) p
      ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) = _
    rw [integral_congr_ae hae_prod]
  obtain ⟨hT_int, hT_eq⟩ := hint_prod T hT_mem
  obtain ⟨hS_int, hS_eq⟩ := hint_prod S hS_mem
  obtain ⟨hU_int, hU_eq⟩ := hint_prod U hU_mem
  rw [hU_eq, hT_eq, hS_eq]
  have hae : (uncurry fun ω₁ ω₂ : Euc d ↦ W_ind (U ω₁ - U ω₂)) ≤ᵐ[
      (μ : Measure (Euc d)).prod (μ : Measure (Euc d))]
      fun p ↦ (1 - t) * uncurry (fun ω₁ ω₂ : Euc d ↦ W_ind (T ω₁ - T ω₂)) p +
        t * uncurry (fun ω₁ ω₂ : Euc d ↦ W_ind (S ω₁ - S ω₂)) p := by
    have hU_ae : (U : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))]
        fun ω ↦ (1 - t) • T ω + t • S ω := by
      filter_upwards [Lp.coeFn_add ((1 - t) • T) (t • S), Lp.coeFn_smul (1 - t) T,
        Lp.coeFn_smul t S] with ω hadd hsm1 hsm2
      dsimp only [U]
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hT_mem,
      Measure.quasiMeasurePreserving_snd.ae hT_mem,
      Measure.quasiMeasurePreserving_fst.ae hS_mem,
      Measure.quasiMeasurePreserving_snd.ae hS_mem,
      Measure.quasiMeasurePreserving_fst.ae hU_mem,
      Measure.quasiMeasurePreserving_snd.ae hU_mem,
      Measure.quasiMeasurePreserving_fst.ae hU_ae,
      Measure.quasiMeasurePreserving_snd.ae hU_ae] with p hT1 hT2 hS1 hS2 hU1 hU2 h1 h2
    have hTD : T p.1 - T p.2 ∈ D := Set.sub_mem_sub hT1 hT2
    have hSD : S p.1 - S p.2 ∈ D := Set.sub_mem_sub hS1 hS2
    have hUD : U p.1 - U p.2 ∈ D := Set.sub_mem_sub hU1 hU2
    simp only [uncurry, W_ind, Set.indicator_of_mem hUD, Set.indicator_of_mem hTD,
      Set.indicator_of_mem hSD]
    rw [h1, h2]
    have hlin : ((1 - t) • T p.1 + t • S p.1) - ((1 - t) • T p.2 + t • S p.2) =
        (1 - t) • (T p.1 - T p.2) + t • (S p.1 - S p.2) := by module
    rw [hlin]
    have hpt := hW_cvx.2 hTD hSD (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [smul_eq_mul] using hpt
  have hint_le := integral_mono_ae hU_int
    ((hT_int.const_mul (1 - t)).add (hS_int.const_mul t)) hae
  have h1 := MeasureTheory.integral_add (hT_int.const_mul (1 - t)) (hS_int.const_mul t)
  rw [integral_const_mul, integral_const_mul] at h1
  dsimp only [Pi.add_apply] at hint_le
  have hmul_le : (1 / 2 : ℝ) * ∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦ W_ind (U ω₁ - U ω₂)) p
      ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) ≤
      (1 / 2 : ℝ) * ((1 - t) * ∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦ W_ind (T ω₁ - T ω₂)) p
        ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d))) +
      t * ∫ p, uncurry (fun ω₁ ω₂ : Euc d ↦ W_ind (S ω₁ - S ω₂)) p
        ∂((μ : Measure (Euc d)).prod (μ : Measure (Euc d)))) := by
    linarith
  linarith

/-- Bregman $\alpha$-total convexity on $\mathcal{P}_2(\Omega)$ of a $C^{1,1}$ potential energy
whose potential $V$ satisfies `StrongConvexOn Ω α V`. -/
theorem isTotallyConvexOn_potentialEnergyP2_strong {d : ℕ} {Ω : Set (Euc d)} {V : Euc d → ℝ}
    {α : ℝ} (hV_cd : ContDiff ℝ 1 V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖)
    (hV_sc : StrongConvexOn Ω α V) :
    IsTotallyConvexOn (P2Supported Ω) α (potentialEnergyP2 V) := by
  refine isTotallyConvexOn_potentialEnergyP2 hV_cd hL hV_lip fun x hx y hy ↦ ?_
  have hfd := ((hV_cd.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt).hasFDerivWithinAt
    (s := Ω)
  have htan := hV_sc.add_add_le_of_hasFDerivWithinAt hy hx hfd
  simp only [InnerProductSpace.toDual_apply_apply] at htan
  linarith

/-- Bregman $0$-total convexity on $\mathcal{P}_2(\Omega)$ of an even $C^{1,1}$ interaction energy
whose kernel $W$ satisfies `ConvexOn ℝ (Ω - Ω) W`. -/
theorem isTotallyConvexOn_interactionEnergyP2_convex {d : ℕ} {Ω : Set (Euc d)} {W : Euc d → ℝ}
    (hW_cd : ContDiff ℝ 1 W) (hW_even : ∀ z : Euc d, W (-z) = W z) {L : ℝ} (hL : 0 ≤ L)
    (hW_lip : ∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ L * ‖x - y‖)
    (hW_cvx : ConvexOn ℝ (Ω - Ω) W) :
    IsTotallyConvexOn (P2Supported Ω) 0 (interactionEnergyP2 W) := by
  refine isTotallyConvexOn_interactionEnergyP2 hW_cd hW_even hL hW_lip fun x hx y hy ↦ ?_
  have hfd := ((hW_cd.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt).hasFDerivWithinAt
    (s := Ω - Ω)
  have hsc : StrongConvexOn (Ω - Ω) 0 W := by
    refine ⟨hW_cvx.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simpa using hW_cvx.2 hu hv ha hb hab
  have htan := hsc.add_add_le_of_hasFDerivWithinAt hy hx hfd
  simp only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at htan
  linarith

end CurveTotalConvexity

/-! ### 2. Squared MMD and Luu et al. $L$-Smooth Decomposition (Eqs. (23)–(25), Eq. (38)) -/

section SquaredMMDAndLuu

/-- The MMD potential $V(x) = -\int k(x, y)\,d\nu(y)$ (Section 4, Eq. (24)). -/
noncomputable def mmdPotential {d : ℕ} (k : Euc d → Euc d → ℝ) (ν : P2 d) (x : Euc d) : ℝ :=
  -∫ y, k x y ∂(ν : Measure (Euc d))

@[simp]
theorem mmdPotential_def {d : ℕ} (k : Euc d → Euc d → ℝ) (ν : P2 d) (x : Euc d) :
    mmdPotential k ν x = -∫ y, k x y ∂(ν : Measure (Euc d)) := by
  rw [mmdPotential]

/-- The MMD constant $c(\nu) = \frac{1}{2}\iint k(x, y)\,d\nu(x)\,d\nu(y)$
(Section 4, Eq. (24)). -/
noncomputable def mmdConst {d : ℕ} (k : Euc d → Euc d → ℝ) (ν : P2 d) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ∫ y, k x y ∂(ν : Measure (Euc d)) ∂(ν : Measure (Euc d))

@[simp]
theorem mmdConst_def {d : ℕ} (k : Euc d → Euc d → ℝ) (ν : P2 d) :
    mmdConst k ν =
      (1 / 2 : ℝ) * ∫ x, ∫ y, k x y ∂(ν : Measure (Euc d)) ∂(ν : Measure (Euc d)) := by
  rw [mmdConst]

/-- Half squared Maximum Mean Discrepancy $\mathcal{F}(\mu) = \frac{1}{2}\mathrm{MMD}_k^2(\mu, \nu)
= \frac{1}{2}\iint k(x, y)\,d\mu(x)\,d\mu(y) + \int V(x)\,d\mu(x) + c(\nu)$
(Section 4, Eqs. (23)–(24)). -/
noncomputable def mmdHalfSq {d : ℕ} (k : Euc d → Euc d → ℝ) (ν μ : P2 d) : ℝ :=
  kernelInteractionP2 k μ + potentialEnergyP2 (mmdPotential k ν) μ + mmdConst k ν

@[simp]
theorem mmdHalfSq_def {d : ℕ} (k : Euc d → Euc d → ℝ) (ν μ : P2 d) :
    mmdHalfSq k ν μ =
      kernelInteractionP2 k μ + potentialEnergyP2 (mmdPotential k ν) μ + mmdConst k ν := by
  rw [mmdHalfSq]

/-- Expansion of $\frac{1}{2}\mathrm{MMD}_k^2(\mu, \nu)$ as
$\frac{1}{2}\bigl(\iint k\,d\mu\,d\mu - 2\iint k\,d\nu\,d\mu + \iint k\,d\nu\,d\nu\bigr)$
for a symmetric integrable kernel $k$. -/
theorem mmdHalfSq_eq_double_integral_sub {d : ℕ} {k : Euc d → Euc d → ℝ}
    (hk_symm : ∀ x y : Euc d, k x y = k y x) (ν μ : P2 d)
    (hint_μν : Integrable (uncurry k) ((μ : Measure (Euc d)).prod (ν : Measure (Euc d)))) :
    mmdHalfSq k ν μ =
      (1 / 2 : ℝ) * (∫ x, ∫ y, k x y ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) -
        2 * ∫ x, ∫ y, k x y ∂(ν : Measure (Euc d)) ∂(μ : Measure (Euc d)) +
        ∫ x, ∫ y, k x y ∂(ν : Measure (Euc d)) ∂(ν : Measure (Euc d))) := by
  have hswap : ∫ x, ∫ y, k x y ∂(ν : Measure (Euc d)) ∂(μ : Measure (Euc d)) =
      ∫ y, ∫ x, k x y ∂(μ : Measure (Euc d)) ∂(ν : Measure (Euc d)) :=
    integral_integral_swap (f := fun x y ↦ k x y) hint_μν
  have hsymm_eq : ∫ y, ∫ x, k x y ∂(μ : Measure (Euc d)) ∂(ν : Measure (Euc d)) =
      ∫ y, ∫ x, k y x ∂(μ : Measure (Euc d)) ∂(ν : Measure (Euc d)) :=
    integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ hk_symm x y))
  rw [mmdHalfSq, kernelInteractionP2_def, potentialEnergyP2_def, mmdConst]
  simp only [mmdPotential, integral_neg]
  rw [hswap, hsymm_eq]
  ring

/-- Nonnegativity of $\frac{1}{2}\mathrm{MMD}_k^2(\mu, \nu)$ for any positive semidefinite kernel
$k$ (`Matrix.PosSemidef k`) via the RKHS kernel mean embedding in `TauCeti`. -/
theorem mmdHalfSq_nonneg {d : ℕ} {k : Euc d → Euc d → ℝ} (hk : Matrix.PosSemidef k)
    (ν μ : P2 d) (hμ : Integrable hk.kolmogorovFeature (μ : Measure (Euc d)))
    (hν : Integrable hk.kolmogorovFeature (ν : Measure (Euc d)))
    (hint_μν : Integrable (uncurry k) ((μ : Measure (Euc d)).prod (ν : Measure (Euc d)))) :
    0 ≤ mmdHalfSq k ν μ := by
  have hk_symm : ∀ x y : Euc d, k x y = k y x := fun x y ↦ by
    simpa using hk.isHermitian.apply y x
  have hnorm := hk.norm_kernelMeanEmbedding_sub_sq hμ hν
  have hswap : ∫ x, ∫ y, k x y ∂(ν : Measure (Euc d)) ∂(μ : Measure (Euc d)) =
      ∫ y, ∫ x, k x y ∂(μ : Measure (Euc d)) ∂(ν : Measure (Euc d)) :=
    integral_integral_swap (f := fun x y ↦ k x y) hint_μν
  have hsymm1 : ∫ y, ∫ x, k x y ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) =
      ∫ x, ∫ y, k x y ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) :=
    integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ hk_symm x y))
  have hsymm2 : ∫ y, ∫ x, k x y ∂(ν : Measure (Euc d)) ∂(ν : Measure (Euc d)) =
      ∫ x, ∫ y, k x y ∂(ν : Measure (Euc d)) ∂(ν : Measure (Euc d)) :=
    integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ hk_symm x y))
  rw [mmdHalfSq_eq_double_integral_sub hk_symm ν μ hint_μν, hswap, ← hsymm1, ← hsymm2, ← hnorm]
  positivity

private lemma halfSecondMoment_eq {d : ℕ} (μ : P2 d) :
    halfSecondMoment μ = (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂(μ : Measure (Euc d)) := by
  have h1 := halfSecondMoment_pushforwardP2 μ (idLp μ)
  rw [pushforwardP2_idLp, norm_Lp_sq_eq_integral] at h1
  rw [h1]
  refine congrArg (fun r : ℝ ↦ (1 / 2 : ℝ) * r) (integral_congr_ae ?_)
  filter_upwards [idLp_ae_eq μ] with x hx
  exact congrArg (fun z : Euc d ↦ ‖z‖ ^ 2) hx

/-- Convex part $\mathcal{F}^+(\mu) = \alpha \int \|x\|_2^2\,d\mu(x) +
\frac{1}{2}\iint k(x, y)\,d\mu(x)\,d\mu(y) + c(\nu)$ in the Luu et al. decomposition
(Eq. (25) / Eq. (38)). -/
noncomputable def luuMmdFp {d : ℕ} (k : Euc d → Euc d → ℝ) (ν : P2 d) (α : ℝ) (μ : P2 d) : ℝ :=
  2 * α * halfSecondMoment μ + kernelInteractionP2 k μ + mmdConst k ν

/-- Concave-subtracted convex part $\mathcal{F}^-(\mu) = \int \bigl(\alpha \|x\|_2^2 -
V(x)\bigr)\,d\mu(x)$ in the Luu et al. decomposition (Eq. (25) / Eq. (38)). -/
noncomputable def luuMmdFm {d : ℕ} (k : Euc d → Euc d → ℝ) (ν : P2 d) (α : ℝ) (μ : P2 d) : ℝ :=
  potentialEnergyP2 (fun x ↦ α * ‖x‖ ^ 2 - mmdPotential k ν x) μ

theorem luuMmdFp_sub_luuMmdFm {d : ℕ} (k : Euc d → Euc d → ℝ) (ν : P2 d) (α : ℝ) (μ : P2 d)
    (hint : Integrable (mmdPotential k ν) (μ : Measure (Euc d))) :
    luuMmdFp k ν α μ - luuMmdFm k ν α μ = mmdHalfSq k ν μ := by
  have hsq : Integrable (fun x : Euc d ↦ α * ‖x‖ ^ 2) (μ : Measure (Euc d)) :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      μ.hasFiniteMoment.memLp_id).const_mul α
  rw [luuMmdFp, luuMmdFm, mmdHalfSq, potentialEnergyP2_def, potentialEnergyP2_def,
    halfSecondMoment_eq, integral_sub hsq hint, integral_const_mul]
  ring

/-- Bregman lower bound $V(x) - V(y) - \langle \nabla V(y), x - y \rangle \ge
-\frac{L}{2}\|x - y\|_2^2$ for a differentiable function $V$ with $L$-Lipschitz gradient. -/
theorem bregman_lower_bound_of_lip {d : ℕ} {V : Euc d → ℝ}
    (hV_diff : Differentiable ℝ V) {L : ℝ} (hL : 0 ≤ L)
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) (x y : Euc d) :
    -(L / 2) * ‖x - y‖ ^ 2 ≤ V x - V y - ⟪∇ V y, x - y⟫ := by
  let g : ℝ → ℝ := fun t ↦ V (y + t • (x - y)) - V y - t * ⟪∇ V y, x - y⟫
  let g' : ℝ → ℝ := fun t ↦ ⟪∇ V (y + t • (x - y)) - ∇ V y, x - y⟫
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have hV_t : HasDerivAt (fun s : ℝ ↦ V (y + s • (x - y)))
        ⟪∇ V (y + t • (x - y)), x - y⟫ t := by
      have hcomp :=
        ((hV_diff (y + t • (x - y))).hasGradientAt.hasFDerivAt).comp_hasDerivAt t hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm]
        using hcomp
    have hlin_t : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ V y, x - y⟫) ⟪∇ V y, x - y⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ V y, x - y⟫
    convert (hV_t.sub_const (V y)).sub hlin_t using 1
    dsimp only [g']; rw [inner_sub_left]
  have hg'_cont : Continuous g' := by
    have hgrad_cont : Continuous (∇ V) := by
      rw [continuous_iff_continuousAt]
      intro u
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      refine Filter.eventually_of_mem
        (Metric.ball_mem_nhds u (div_pos hε (by positivity : (0 : ℝ) < L + 1)))
        fun v hv ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hv
      rw [dist_eq_norm]
      calc ‖∇ V v - ∇ V u‖ ≤ L * ‖v - u‖ := hV_lip v u
        _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
        _ = ε := by field_simp
    exact ((hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (hg'_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(L * ‖x - y‖ ^ 2 * t) ≤ g' t := fun t ht ↦ by
    have hcs := abs_real_inner_le_norm (∇ V (y + t • (x - y)) - ∇ V y) (x - y)
    have hlip := hV_lip (y + t • (x - y)) y
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    have habs : |g' t| ≤ L * ‖x - y‖ ^ 2 * t := by
      calc |g' t| ≤ ‖∇ V (y + t • (x - y)) - ∇ V y‖ * ‖x - y‖ := hcs
        _ ≤ (L * (t * ‖x - y‖)) * ‖x - y‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L * ‖x - y‖ ^ 2 * t := by ring
    exact (abs_le.mp habs).1
  have hint_le : ∫ t in (0 : ℝ)..1, -(L * ‖x - y‖ ^ 2 * t) ≤ ∫ t in (0 : ℝ)..1, g' t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul continuous_id).neg.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (hg'_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hbound
  have hint_lhs : ∫ t in (0 : ℝ)..1, -(L * ‖x - y‖ ^ 2 * t) = -(L / 2) * ‖x - y‖ ^ 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(L / 2) * ‖x - y‖ ^ 2 * s ^ 2)
          (-(L * ‖x - y‖ ^ 2 * t)) t := fun t _ ↦ by
      have hmul := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (-(L / 2) * ‖x - y‖ ^ 2)
      convert hmul using 1
      · ext s; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).neg.intervalIntegrable
        (μ := MeasureTheory.volume) 0 1)]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = V x - V y - ⟪∇ V y, x - y⟫ := by simp [g]
  linarith [hftc, hint_le, hint_lhs]

/-- Total convexity of the Luu et al. DC decomposition (Eq. (25) / Eq. (38)) for a
translation-invariant kernel $k(x, y) = \psi(x - y)$ with even $C^{1,1}$ profile $\psi$ having
$L_\psi$-Lipschitz gradient: for any $\alpha \ge L_\psi$, both $\mathcal{F}^+$ and
$\mathcal{F}^-$ are $2(\alpha - L_\psi)$-totally convex (and $\mathcal{F}^-$ is
$(2\alpha - L_\psi)$-totally convex for all $\alpha \ge L_\psi / 2$). -/
theorem luuMmd_isTotallyConvex {d : ℕ} {ψ : Euc d → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_even : ∀ z : Euc d, ψ (-z) = ψ z) {Lψ α : ℝ} (hLψ : 0 ≤ Lψ)
    (hψ_lip : ∀ x y : Euc d, ‖∇ ψ x - ∇ ψ y‖ ≤ Lψ * ‖x - y‖) (ν : P2 d) :
    IsTotallyConvex (2 * (α - Lψ)) (luuMmdFp (fun x y ↦ ψ (x - y)) ν α) ∧
      IsTotallyConvex (2 * α - Lψ) (luuMmdFm (fun x y ↦ ψ (x - y)) ν α) := by
  let k : Euc d → Euc d → ℝ := fun x y ↦ ψ (x - y)
  have hW_eq : kernelInteractionP2 k = interactionEnergyP2 ψ :=
    funext fun μ ↦ (interactionEnergyP2_eq_kernelInteractionP2 ψ μ).symm
  have hFp_eq : luuMmdFp k ν α =
      fun μ ↦ (2 * α) * halfSecondMoment μ + interactionEnergyP2 ψ μ + mmdConst k ν := by
    ext μ; rw [luuMmdFp, hW_eq]
  have hW_diff := isWDifferentiable_interactionEnergyP2 hψ_cd hψ_even hLψ hψ_lip
  have hM_diff : IsWDifferentiable (fun μ : P2 d ↦ (2 * α) * halfSecondMoment μ) :=
    isWDifferentiable_iff.2 fun μ ↦
      isWDifferentiableAt_iff.2 ⟨_, (isWassersteinGradAt_halfSecondMoment μ).const_mul (2 * α)⟩
  have hFp_tc : IsTotallyConvex (2 * (α - Lψ)) (luuMmdFp k ν α) := by
    rw [isTotallyConvex_iff, hFp_eq]
    intro μ T S
    rw [wassersteinBregmanDiv_const_add,
      wassersteinBregmanDiv_add (isWDifferentiable_iff.1 hM_diff _)
        (isWDifferentiable_iff.1 hW_diff _),
      wassersteinBregmanDiv_const_mul (2 * α)
        (isWDifferentiableAt_iff.2 ⟨_, isWassersteinGradAt_halfSecondMoment _⟩),
      wassersteinBregmanDiv_halfSecondMoment]
    have hbreg_W := interactionEnergyP2_bregman_abs_le hψ_cd hψ_even hLψ hψ_lip μ T S
    have h1 := (abs_le.mp hbreg_W).1
    have hquad_eq : 2 * α * (1 / 2 * ‖T - S‖ ^ 2) = α * ‖T - S‖ ^ 2 := by ring
    have hrhs_eq : 2 * (α - Lψ) / 2 * ‖T - S‖ ^ 2 = α * ‖T - S‖ ^ 2 - Lψ * ‖T - S‖ ^ 2 := by
      ring
    linarith
  let Vconv : Euc d → ℝ := fun x ↦ ∫ y, ψ (x - y) ∂(ν : Measure (Euc d))
  have hVconv_cd : ContDiff ℝ 1 Vconv := contDiff_convolution_P2 hψ_cd hLψ hψ_lip ν
  have hVconv_grad : ∀ x : Euc d, ∇ Vconv x = interactionGradVec ψ ν x := fun x ↦
    (hasGradientAt_convolution_P2 hψ_cd hLψ hψ_lip ν x).gradient
  have hVconv_lip : ∀ x y : Euc d, ‖∇ Vconv x - ∇ Vconv y‖ ≤ Lψ * ‖x - y‖ := fun x y ↦ by
    rw [hVconv_grad x, hVconv_grad y]
    exact interactionGradVec_lip hψ_cd hLψ hψ_lip ν x y
  let Vm : Euc d → ℝ := fun x ↦ α * ‖x‖ ^ 2 + Vconv x
  have hVm_eq : (fun x : Euc d ↦ α * ‖x‖ ^ 2 - mmdPotential k ν x) = Vm := by
    ext x; simp [Vm, Vconv, mmdPotential, k, sub_neg_eq_add]
  have hquad_grad :
      ∀ x : Euc d, HasGradientAt (fun z : Euc d ↦ α * ‖z‖ ^ 2) ((2 * α) • x) x := fun x ↦ by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add (2 * α) 0 x
  have hVm_hasGrad : ∀ x : Euc d, HasGradientAt Vm ((2 * α) • x + ∇ Vconv x) x := fun x ↦ by
    have hsum := (hquad_grad x).add (hVconv_cd.differentiable one_ne_zero x).hasGradientAt
    rwa [← map_add] at hsum
  have hVm_grad : ∀ x : Euc d, ∇ Vm x = (2 * α) • x + ∇ Vconv x := fun x ↦
    (hVm_hasGrad x).gradient
  have hVm_cd : ContDiff ℝ 1 Vm := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hVm_hasGrad x).differentiableAt, ?_⟩
    have hg_cont : Continuous (fun z : Euc d ↦ (2 * α) • z + ∇ Vconv z) :=
      ((continuous_const (y := 2 * α)).smul continuous_id).add
        ((hVconv_cd.gradient_right (m := 0) (by simp)).continuous)
    refine ((InnerProductSpace.toDual ℝ (Euc d)).continuous.comp hg_cont).congr fun x ↦ ?_
    exact ((hVm_hasGrad x).hasFDerivAt.fderiv).symm
  have hVm_lip : ∀ x y : Euc d, ‖∇ Vm x - ∇ Vm y‖ ≤ (2 * |α| + Lψ) * ‖x - y‖ := fun x y ↦ by
    rw [hVm_grad x, hVm_grad y]
    have hsplit : ((2 * α) • x + ∇ Vconv x) - ((2 * α) • y + ∇ Vconv y) =
        (2 * α) • (x - y) + (∇ Vconv x - ∇ Vconv y) := by module
    rw [hsplit]
    calc ‖(2 * α) • (x - y) + (∇ Vconv x - ∇ Vconv y)‖
        ≤ ‖(2 * α) • (x - y)‖ + ‖∇ Vconv x - ∇ Vconv y‖ := norm_add_le _ _
      _ ≤ (2 * |α|) * ‖x - y‖ + Lψ * ‖x - y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
          exact add_le_add_right (hVconv_lip x y) _
      _ = (2 * |α| + Lψ) * ‖x - y‖ := by ring
  have hVm_sc : ∀ x y : Euc d, ((2 * α - Lψ) / 2) * ‖x - y‖ ^ 2 ≤
      Vm x - Vm y - ⟪∇ Vm y, x - y⟫ := fun x y ↦ by
    have hquad_id : α * ‖x‖ ^ 2 - α * ‖y‖ ^ 2 - ⟪(2 * α) • y, x - y⟫ = α * ‖x - y‖ ^ 2 := by
      have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm x y, hnorm]
      ring
    have hconv_breg := bregman_lower_bound_of_lip
      (hVconv_cd.differentiable one_ne_zero) hLψ hVconv_lip x y
    have hVm_split : Vm x - Vm y - ⟪∇ Vm y, x - y⟫ =
        (α * ‖x‖ ^ 2 - α * ‖y‖ ^ 2 - ⟪(2 * α) • y, x - y⟫) +
          (Vconv x - Vconv y - ⟪∇ Vconv y, x - y⟫) := by
      dsimp only [Vm]
      rw [hVm_grad y, inner_add_left]
      ring
    rw [hVm_split, hquad_id]
    nlinarith
  have hFm_tc : IsTotallyConvex (2 * α - Lψ) (luuMmdFm k ν α) := by
    have hFm_eq : luuMmdFm k ν α = potentialEnergyP2 Vm := by
      ext μ; simp only [luuMmdFm, hVm_eq]
    rw [hFm_eq]
    exact isTotallyConvex_potentialEnergyP2 hVm_cd (by positivity) hVm_lip hVm_sc
  exact ⟨hFp_tc, hFm_tc⟩

end SquaredMMDAndLuu

end Papers.arxiv_2606_27767
