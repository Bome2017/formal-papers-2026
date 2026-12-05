module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongseok Namkoong, "Local Sensitivity Under
   Transport Restrictions", arXiv:2606.04276, https://arxiv.org/abs/2606.04276. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04276.CausalSlope
public import Papers.arxiv_2606_04276.Confounding

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Overlap Amplification, Structural Outcome Rigidity, and Variance Decoupling

This module completes the formalization of Subsection 3.2 (`sec:confounding`) of
`causal.tex` under standard Lean axioms:

1. **Overlap heterogeneity amplification (`eq:conf-amp`)**: `evenConfounderLp` models the
   constant-on-treated confounder with sensitivity $1/\sqrt{P_0(A = 1)}$,
   `confounding_amplification_eq` establishes the amplification ratio
   $\sqrt{\mathbb{E}[1/\pi_0]\,\mathbb{E}[\pi_0]}$, `confounding_amplification_ge_one` proves the
   lower bound $\ge 1$, and `confounding_amplification_gt_one_iff` proves strict inequality $> 1$
   if and only if $\pi_0(X)$ is nonconstant $P_0$-a.e.
2. **Structural outcome rigidity (`eq:conf-rigid`)**: `liftTreatedSubspace P₀ V` embeds any
   closed treated-arm subspace $V \le L^2(P_0^{(1)})$ into `confoundingSubspace P₀`,
   `localSensitivity_liftTreatedSubspace` proves
   $\mathsf{S}(\theta; \mathcal{T}_{\mathrm{conf}} \cap V) = \|\Pi_V(1/\pi_0)\|_{L^2(P_0^{(1)})}
   \le \sqrt{\mathbb{E}[1/\pi_0]}$, and on $E_1 \times E_2$ `restCoordSigma` and
   `directionalInvarianceSubspace` specialize both the exact projection identity and the upper
   bound to outcome distortions $v_y(x_1, x_2, y)$ invariant along $x_1 \in E_1$
   ($\partial_{x_1} v_y = 0$).
3. **Variance-vs-confounding decoupling**: `exists_confounding_variance_decoupling` exhibits
   continuous-covariate models showing that efficient variance and confounding sensitivity vary
   independently.

## Main declarations

- `Papers.arxiv_2606_04276.evenConfounderLp`,
  `Papers.arxiv_2606_04276.confounding_amplification_eq`,
  `Papers.arxiv_2606_04276.confounding_amplification_ge_one`,
  `Papers.arxiv_2606_04276.confounding_amplification_gt_one_iff`.
- `Papers.arxiv_2606_04276.invPropensityTreatedLp`,
  `Papers.arxiv_2606_04276.liftTreatedSubspace`,
  `Papers.arxiv_2606_04276.localSensitivity_liftTreatedSubspace`,
  `Papers.arxiv_2606_04276.localSensitivity_liftTreatedSubspace_le`.
- `Papers.arxiv_2606_04276.restCoordSigma`,
  `Papers.arxiv_2606_04276.directionalInvarianceSubspace`,
  `Papers.arxiv_2606_04276.mem_directionalInvarianceSubspace_iff`,
  `Papers.arxiv_2606_04276.smooth_zero_fderiv_mem_directionalInvarianceSubspace`,
  `Papers.arxiv_2606_04276.localSensitivity_confounding_inter_directional`.
- `Papers.arxiv_2606_04276.exists_confounding_variance_decoupling`.

## Source correspondence

Source: `causal.tex`.

- `\label{eq:conf-amp}`: `evenConfounderLp`, `confounding_amplification_eq`,
  `confounding_amplification_ge_one`, `confounding_amplification_gt_one_iff`.
- `\label{eq:conf-rigid}`: `invPropensityTreatedLp`, `liftTreatedSubspace`,
  `localSensitivity_liftTreatedSubspace`, `localSensitivity_liftTreatedSubspace_le`,
  `restCoordSigma`, `directionalInvarianceSubspace`,
  `mem_directionalInvarianceSubspace_iff`,
  `smooth_zero_fderiv_mem_directionalInvarianceSubspace`,
  `localSensitivity_confounding_inter_directional`.
- Variance vs. confounding remarks (Subsection 3.2):
  `exists_confounding_variance_decoupling`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal Gradient InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2606_04276


private lemma integrable_propensity_local {E : Type*} [MeasurableSpace E]
    {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    Integrable (fun o : E × Bool × ℝ ↦ π₀ o.1) P₀ := by
  refine (integrable_const (1 : ℝ)).mono'
    (h.measurable_propensity.comp measurable_fst).aestronglyMeasurable ?_
  filter_upwards [h.ae_propensity_pos, h.ae_propensity_le_one] with o hpos hle
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  exact hle

section OverlapAmplification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Normalized evenly spread confounder $v_{\mathrm{even}}(o) = (0, \mathbf{1}_{\{a = 1\}} /
\sqrt{P_0(A = 1)})$ in `confoundingSubspace P₀` (`eq:conf-amp`). -/
def evenConfounderLp {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀] :
    Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
  let c : ℝ := (Real.sqrt ((treatedSubMeasure P₀).real Set.univ))⁻¹
  have hm : MemLp (fun o : E × Bool × ℝ ↦
      WithLp.toLp 2 ((0 : E), c * MeasureTheory.trtInd o)) 2 P₀ := by
    have hsm : Measurable (fun o : E × Bool × ℝ ↦
        WithLp.toLp 2 ((0 : E), c * MeasureTheory.trtInd o)) :=
      (WithLp.measurable_toLp 2 (E × ℝ)).comp
        (measurable_const.prodMk (measurable_const.mul measurable_trtInd_obs))
    refine MemLp.of_bound hsm.aestronglyMeasurable |c| ?_
    refine Eventually.of_forall fun o ↦ ?_
    have hsq : ‖WithLp.toLp 2 ((0 : E), c * MeasureTheory.trtInd o)‖ ^ 2 ≤ |c| ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : E)‖ ^ 2 + ‖c * MeasureTheory.trtInd o‖ ^ 2 ≤ |c| ^ 2
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs, mul_pow]
      have h1 : MeasureTheory.trtInd o ^ 2 ≤ 1 := by
        have hle := MeasureTheory.trtInd_le_one o
        have hnn := MeasureTheory.trtInd_nonneg o
        calc MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o * MeasureTheory.trtInd o := sq _
          _ ≤ 1 * 1 := mul_le_mul hle hle hnn zero_le_one
          _ = 1 := one_mul 1
      rw [sq_abs]
      calc c ^ 2 * MeasureTheory.trtInd o ^ 2 ≤ c ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
        _ = c ^ 2 := mul_one _
    exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  hm.toLp _

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem coeFn_evenConfounderLp {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀] :
    (evenConfounderLp (P₀ := P₀) : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀]
      fun o ↦ WithLp.toLp 2 ((0 : E),
        (Real.sqrt ((treatedSubMeasure P₀).real Set.univ))⁻¹ * MeasureTheory.trtInd o) := by
  dsimp only [evenConfounderLp]
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] in
theorem evenConfounderLp_mem {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀] :
    evenConfounderLp (P₀ := P₀) ∈ confoundingSubspace P₀ := by
  rw [mem_confoundingSubspace_iff]
  filter_upwards [coeFn_evenConfounderLp] with o ho
  rw [ho]
  exact ⟨rfl, fun hfalse ↦ by simp [MeasureTheory.trtInd_def, hfalse]⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] in
theorem treatedSubMeasure_real_univ_eq_integral_propensity {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    (treatedSubMeasure P₀).real Set.univ = ∫ o, π₀ o.1 ∂P₀ := by
  have htr : (MeasureTheory.trtInd (𝒲 := E)) = (treatedSet E).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨x, b, y⟩
    cases b <;> simp [treatedSet_def, MeasureTheory.trtInd_def]
  have h1 : (treatedSubMeasure P₀).real Set.univ = ∫ o, MeasureTheory.trtInd o ∂P₀ := by
    rw [htr, integral_indicator measurableSet_treatedSet, setIntegral_const, smul_eq_mul, mul_one,
      treatedSubMeasure_def, Measure.real, Measure.real, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  rw [h1, ← integral_condExp covarSigma_le_prod, integral_congr_ae h.condExp_trtInd]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] in
theorem treatedSubMeasure_real_univ_pos {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    0 < (treatedSubMeasure P₀).real Set.univ := by
  rw [treatedSubMeasure_real_univ_eq_integral_propensity h]
  have hge : η ≤ ∫ o, π₀ o.1 ∂P₀ := by
    have h1 : η = ∫ _, η ∂P₀ := by simp
    rw [h1]
    exact integral_mono_ae (integrable_const η) (integrable_propensity_local h) h.ae_overlap
  linarith [h.overlap_pos]

omit [CompleteSpace E] in
theorem norm_evenConfounderLp {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ‖evenConfounderLp (P₀ := P₀)‖ = 1 := by
  have hp_pos : 0 < (treatedSubMeasure P₀).real Set.univ := treatedSubMeasure_real_univ_pos h
  have hsq : ‖evenConfounderLp (P₀ := P₀)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun o ↦ inner ℝ ((evenConfounderLp (P₀ := P₀) : E × Bool × ℝ → _) o)
        ((evenConfounderLp (P₀ := P₀) : E × Bool × ℝ → _) o)) =ᵐ[P₀]
        fun o ↦ ((treatedSubMeasure P₀).real Set.univ)⁻¹ * MeasureTheory.trtInd o := by
      filter_upwards [coeFn_evenConfounderLp] with o ho
      rw [ho, real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : E)‖ ^ 2 +
          ‖(Real.sqrt ((treatedSubMeasure P₀).real Set.univ))⁻¹ *
            MeasureTheory.trtInd o‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt hp_pos.le]
      have htrt_sq : MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o := by
        rw [sq, MeasureTheory.trtInd_mul_self]
      rw [htrt_sq]
    rw [integral_congr_ae hae, integral_const_mul]
    have htr_int : ∫ o, MeasureTheory.trtInd o ∂P₀ = (treatedSubMeasure P₀).real Set.univ := by
      have htr : (MeasureTheory.trtInd (𝒲 := E)) = (treatedSet E).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ⟨x, b, y⟩
        cases b <;> simp [treatedSet_def, MeasureTheory.trtInd_def]
      rw [htr, integral_indicator measurableSet_treatedSet, setIntegral_const, smul_eq_mul,
        mul_one, treatedSubMeasure_def, Measure.real, Measure.real,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [htr_int, inv_mul_cancel₀ hp_pos.ne']
  have hnorm_nn : 0 ≤ ‖evenConfounderLp (P₀ := P₀)‖ := norm_nonneg _
  nlinarith

theorem inner_causalEIFGradLp_evenConfounderLp {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ) (evenConfounderLp (P₀ := P₀)) =
      (Real.sqrt ((treatedSubMeasure P₀).real Set.univ))⁻¹ := by
  have h1 := (pairing_causalEIFGradLp_confounding h hdiff hgradμ hgradπ evenConfounderLp_mem).1
  rw [h1]
  have hae : (fun o ↦ (MeasureTheory.trtInd o / π₀ o.1) *
      (WithLp.ofLp (evenConfounderLp (P₀ := P₀) o)).2) =ᵐ[P₀]
      fun o ↦ (Real.sqrt ((treatedSubMeasure P₀).real Set.univ))⁻¹ *
        (MeasureTheory.trtInd o / π₀ o.1) := by
    filter_upwards [coeFn_evenConfounderLp] with o ho
    rw [ho]
    have htrt_sq : MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o := by
      rw [sq, MeasureTheory.trtInd_mul_self]
    change (MeasureTheory.trtInd o / π₀ o.1) *
        ((Real.sqrt ((treatedSubMeasure P₀).real Set.univ))⁻¹ * MeasureTheory.trtInd o) = _
    calc (MeasureTheory.trtInd o / π₀ o.1) *
          ((Real.sqrt ((treatedSubMeasure P₀).real Set.univ))⁻¹ * MeasureTheory.trtInd o)
        = (Real.sqrt ((treatedSubMeasure P₀).real Set.univ))⁻¹ *
            (MeasureTheory.trtInd o ^ 2 / π₀ o.1) := by ring
      _ = (Real.sqrt ((treatedSubMeasure P₀).real Set.univ))⁻¹ *
            (MeasureTheory.trtInd o / π₀ o.1) := by rw [htrt_sq]
  rw [integral_congr_ae hae, integral_const_mul]
  have hce : P₀[fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o / π₀ o.1 |
      MeasureTheory.covarSigma E] =ᵐ[P₀] fun _ ↦ (1 : ℝ) := by
    have hrew : (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o / π₀ o.1) =
        fun o ↦ (1 / π₀ o.1) * MeasureTheory.trtInd o := by ext o; ring
    rw [hrew]
    have hbd_inv : ∀ᵐ o ∂P₀, ‖1 / π₀ o.1‖ ≤ η⁻¹ := by
      filter_upwards [h.ae_overlap] with o ho
      rw [Real.norm_eq_abs, one_div, abs_inv, abs_of_pos (h.overlap_pos.trans_le ho)]
      exact inv_anti₀ h.overlap_pos ho
    have hint_div : Integrable
        (fun o : E × Bool × ℝ ↦ (1 / π₀ o.1) * MeasureTheory.trtInd o) P₀ :=
      (integrable_trtInd_obs P₀).bdd_mul
        (measurable_const.div (h.measurable_propensity.comp measurable_fst)).aestronglyMeasurable
        hbd_inv
    have hsm_inv : StronglyMeasurable[MeasureTheory.covarSigma E]
        (fun o : E × Bool × ℝ ↦ 1 / π₀ o.1) :=
      ((measurable_const.div h.measurable_propensity).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hsm_inv hint_div
        (integrable_trtInd_obs P₀),
      h.condExp_trtInd, h.ae_propensity_ne_zero] with o hmul hpi hne
    change P₀[fun o' ↦ (1 / π₀ o'.1) * MeasureTheory.trtInd o' | MeasureTheory.covarSigma E] o =
      (1 / π₀ o.1) * P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] o at hmul
    rw [hmul, hpi, one_div, inv_mul_cancel₀ hne]
  have hint_one : ∫ o, MeasureTheory.trtInd o / π₀ o.1 ∂P₀ = 1 := by
    rw [← integral_condExp covarSigma_le_prod, integral_congr_ae hce, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  rw [hint_one, mul_one]

/-- **Amplification ratio identity** (`eq:conf-amp`): the ratio of the worst-case confounding
sensitivity $\sqrt{\mathbb{E}_{P_0}[1/\pi_0]}$ to the evenly spread confounder sensitivity
$1/\sqrt{P_0(A=1)}$ equals $\sqrt{\mathbb{E}_{P_0}[1/\pi_0]\,\mathbb{E}_{P_0}[\pi_0]}$. -/
theorem confounding_amplification_eq {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    localSensitivity (confoundingSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) /
      inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ) (evenConfounderLp (P₀ := P₀)) =
      Real.sqrt ((∫ o, 1 / π₀ o.1 ∂P₀) * (∫ o, π₀ o.1 ∂P₀)) := by
  have hsens_sq := localSensitivity_confoundingSubspace_sq h hdiff hgradμ hgradπ
  have hsens : localSensitivity (confoundingSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
      (causalEIFGradLp h hdiff hgradμ hgradπ) = Real.sqrt (∫ o, 1 / π₀ o.1 ∂P₀) := by
    have hnn := localSensitivity_nonneg (confoundingSubspace P₀).zero_mem
      (causalEIFGradLp h hdiff hgradμ hgradπ)
    rw [← Real.sqrt_sq hnn, hsens_sq]
  rw [hsens, inner_causalEIFGradLp_evenConfounderLp h hdiff hgradμ hgradπ,
    treatedSubMeasure_real_univ_eq_integral_propensity h, div_inv_eq_mul,
    ← Real.sqrt_mul (integral_nonneg_of_ae (h.ae_propensity_pos.mono fun _ hp ↦ by positivity))]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] in
/-- **Overlap heterogeneity amplification lower bound** (`eq:conf-amp`):
$\sqrt{\mathbb{E}_{P_0}[1/\pi_0]\,\mathbb{E}_{P_0}[\pi_0]} \ge 1$. -/
theorem confounding_amplification_ge_one {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    1 ≤ Real.sqrt ((∫ o, 1 / π₀ o.1 ∂P₀) * (∫ o, π₀ o.1 ∂P₀)) := by
  let a : ℝ := ∫ o, π₀ o.1 ∂P₀
  let b : ℝ := ∫ o, 1 / π₀ o.1 ∂P₀
  have ha_pos : 0 < a := by
    change 0 < ∫ o, π₀ o.1 ∂P₀
    rw [← treatedSubMeasure_real_univ_eq_integral_propensity h]
    exact treatedSubMeasure_real_univ_pos h
  have hpi_int : Integrable (fun o : E × Bool × ℝ ↦ π₀ o.1) P₀ := integrable_propensity_local h
  have hinv_int : Integrable (fun o : E × Bool × ℝ ↦ 1 / π₀ o.1) P₀ := h.integrable_inv_propensity
  have hgap_eq : ∫ o, (π₀ o.1 / a - 1) ^ 2 / π₀ o.1 ∂P₀ = b - a⁻¹ := by
    have hpt : (fun o : E × Bool × ℝ ↦ (π₀ o.1 / a - 1) ^ 2 / π₀ o.1) =ᵐ[P₀]
        fun o ↦ a ^ (-2 : ℤ) * π₀ o.1 - 2 / a + 1 / π₀ o.1 := by
      filter_upwards [h.ae_propensity_ne_zero] with o hne
      have ha_ne : a ≠ 0 := ha_pos.ne'
      rw [zpow_neg, zpow_two]
      field_simp [hne, ha_ne]
      ring
    have hi1 : Integrable (fun o : E × Bool × ℝ ↦ a ^ (-2 : ℤ) * π₀ o.1 - 2 / a) P₀ :=
      (hpi_int.const_mul _).sub (integrable_const _)
    rw [integral_congr_ae hpt, integral_add hi1 hinv_int,
      integral_sub (hpi_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change a ^ (-2 : ℤ) * a - 2 / a + b = b - a⁻¹
    have ha_ne : a ≠ 0 := ha_pos.ne'
    rw [zpow_neg, zpow_two]
    field_simp [ha_ne]
    ring
  have hgap_nn : 0 ≤ ∫ o, (π₀ o.1 / a - 1) ^ 2 / π₀ o.1 ∂P₀ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.ae_propensity_pos] with o hpos
    exact div_nonneg (sq_nonneg _) hpos.le
  have hmul_ge : 1 ≤ b * a := by
    have h0 : a⁻¹ ≤ b := by linarith [hgap_eq, hgap_nn]
    calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha_pos.ne').symm
      _ ≤ b * a := mul_le_mul_of_nonneg_right h0 ha_pos.le
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (b * a) := Real.sqrt_le_sqrt hmul_ge

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] in
/-- **Strict amplification iff nonconstant propensity**: the overlap heterogeneity amplification
factor $\sqrt{\mathbb{E}_{P_0}[1/\pi_0]\,\mathbb{E}_{P_0}[\pi_0]}$ is strictly greater than $1$
if and only if $\pi_0(X)$ is not $P_0$-almost everywhere constant. -/
theorem confounding_amplification_gt_one_iff {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    1 < Real.sqrt ((∫ o, 1 / π₀ o.1 ∂P₀) * (∫ o, π₀ o.1 ∂P₀)) ↔
      ¬ ∃ c : ℝ, ∀ᵐ o ∂P₀, π₀ o.1 = c := by
  let a : ℝ := ∫ o, π₀ o.1 ∂P₀
  let b : ℝ := ∫ o, 1 / π₀ o.1 ∂P₀
  have ha_pos : 0 < a := by
    change 0 < ∫ o, π₀ o.1 ∂P₀
    rw [← treatedSubMeasure_real_univ_eq_integral_propensity h]
    exact treatedSubMeasure_real_univ_pos h
  have hpi_int : Integrable (fun o : E × Bool × ℝ ↦ π₀ o.1) P₀ := integrable_propensity_local h
  have hinv_int : Integrable (fun o : E × Bool × ℝ ↦ 1 / π₀ o.1) P₀ := h.integrable_inv_propensity
  let g : E × Bool × ℝ → ℝ := fun o ↦ (π₀ o.1 / a - 1) ^ 2 / π₀ o.1
  have hg_nn : 0 ≤ᵐ[P₀] g := by
    filter_upwards [h.ae_propensity_pos] with o hpos
    exact div_nonneg (sq_nonneg _) hpos.le
  have hpt : g =ᵐ[P₀] fun o ↦ a ^ (-2 : ℤ) * π₀ o.1 - 2 / a + 1 / π₀ o.1 := by
    filter_upwards [h.ae_propensity_ne_zero] with o hne
    have ha_ne : a ≠ 0 := ha_pos.ne'
    rw [zpow_neg, zpow_two]
    simp only [g]
    field_simp [hne, ha_ne]
    ring
  have hg_int : Integrable g P₀ :=
    (((hpi_int.const_mul _).sub (integrable_const _)).add hinv_int).congr hpt.symm
  have hgap_eq : ∫ o, g o ∂P₀ = b - a⁻¹ := by
    have hi1 : Integrable (fun o : E × Bool × ℝ ↦ a ^ (-2 : ℤ) * π₀ o.1 - 2 / a) P₀ :=
      (hpi_int.const_mul _).sub (integrable_const _)
    have hi_sub : ∫ o : E × Bool × ℝ, a ^ (-2 : ℤ) * π₀ o.1 - 2 / a ∂P₀ =
        a ^ (-2 : ℤ) * a - 2 / a := by
      rw [integral_sub (hpi_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_congr_ae hpt, integral_add hi1 hinv_int, hi_sub]
    change a ^ (-2 : ℤ) * a - 2 / a + b = b - a⁻¹
    have ha_ne : a ≠ 0 := ha_pos.ne'
    rw [zpow_neg, zpow_two]
    field_simp [ha_ne]
    ring
  have hlt_iff : 1 < Real.sqrt (b * a) ↔ 0 < ∫ o, g o ∂P₀ := by
    have heq_mul : b * a - 1 = (∫ o, g o ∂P₀) * a := by
      rw [hgap_eq, sub_mul, inv_mul_cancel₀ ha_pos.ne']
    constructor
    · intro hlt
      have h1 : 1 < b * a := by
        simpa only [one_pow] using (Real.lt_sqrt zero_le_one).mp hlt
      nlinarith
    · intro hpos
      have h1 : 1 < b * a := by nlinarith
      exact (Real.lt_sqrt zero_le_one).mpr (by simpa only [one_pow] using h1)
  change 1 < Real.sqrt (b * a) ↔ _
  rw [hlt_iff]
  have hpos_iff : 0 < ∫ o, g o ∂P₀ ↔ ¬ ∀ᵐ o ∂P₀, g o = 0 := by
    have hint_nn : 0 ≤ ∫ o, g o ∂P₀ := integral_nonneg_of_ae hg_nn
    constructor
    · intro hlt hae
      rw [integral_congr_ae hae, integral_zero] at hlt
      exact lt_irrefl 0 hlt
    · intro hne
      refine lt_of_le_of_ne hint_nn ?_
      intro heq0
      exact hne ((integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp heq0.symm)
  rw [hpos_iff, not_iff_not]
  constructor
  · intro hae
    refine ⟨a, ?_⟩
    filter_upwards [hae, h.ae_propensity_pos] with o ho hpos
    simp only [g, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at ho
    rcases ho with hdiv | h0
    · exact (div_eq_one_iff_eq ha_pos.ne').mp hdiv
    · exact absurd h0 hpos.ne'
  · rintro ⟨c, hc⟩
    have hc_eq : c = a := by
      have h1 : ∫ o, π₀ o.1 ∂P₀ = ∫ _, c ∂P₀ := integral_congr_ae hc
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      exact h1.symm
    filter_upwards [hc] with o ho
    simp [g, ho, hc_eq, div_self ha_pos.ne']

end OverlapAmplification

section OutcomeRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Treated-arm inverse propensity $1 / \pi_0(X) \in L^2(P_0^{(1)})$ (`eq:conf-rigid`). -/
def invPropensityTreatedLp {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    Lp ℝ 2 (treatedSubMeasure P₀) :=
  have hmem : MemLp (fun o : E × Bool × ℝ ↦ 1 / π₀ o.1) 2 (treatedSubMeasure P₀) := by
    refine MemLp.of_bound
      (measurable_const.div (h.measurable_propensity.comp measurable_fst)).aestronglyMeasurable
      η⁻¹ ?_
    rw [treatedSubMeasure_def]
    refine ae_restrict_of_ae ?_
    filter_upwards [h.ae_overlap] with o ho
    rw [Real.norm_eq_abs, one_div, abs_inv, abs_of_pos (h.overlap_pos.trans_le ho)]
    exact inv_anti₀ h.overlap_pos ho
  hmem.toLp _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem coeFn_invPropensityTreatedLp {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    (invPropensityTreatedLp h : E × Bool × ℝ → ℝ) =ᵐ[treatedSubMeasure P₀]
      fun o ↦ 1 / π₀ o.1 := by
  dsimp only [invPropensityTreatedLp]
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] in
theorem norm_invPropensityTreatedLp_sq {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    ‖invPropensityTreatedLp h‖ ^ 2 = ∫ o, 1 / π₀ o.1 ∂P₀ := by
  have h1 : treatedScalarToConfounding P₀ (invPropensityTreatedLp h) = worstConfounderLp h := by
    rw [Lp.ext_iff]
    have hcoe_ae : ∀ᵐ o ∂P₀, o ∈ treatedSet E →
        (invPropensityTreatedLp h : E × Bool × ℝ → ℝ) o = 1 / π₀ o.1 :=
      (ae_restrict_iff' measurableSet_treatedSet).mp (coeFn_invPropensityTreatedLp h)
    filter_upwards [coeFn_treatedScalarToConfounding P₀ (invPropensityTreatedLp h),
      coeFn_worstConfounderLp h, hcoe_ae] with o ho1 ho2 htr
    rw [ho1, ho2]
    apply WithLp.ofLp_injective
    ext
    · rfl
    · by_cases hmem : o ∈ treatedSet E
      · have ht : o.2.1 = true := hmem
        simp [ht, htr hmem, MeasureTheory.trtInd_def]
      · have hf : o.2.1 ≠ true := hmem
        simp [hf, MeasureTheory.trtInd_def]
  rw [← norm_treatedScalarToConfounding P₀ (invPropensityTreatedLp h), h1,
    norm_worstConfounderLp_sq h]

/-- Lift of a treated-arm subspace $V \le L^2(P_0^{(1)})$ into `confoundingSubspace P₀`:
velocities $(0, \mathbf{1}_{\{a = 1\}} f)$ with $f \in V$. -/
def liftTreatedSubspace (P₀ : Measure (E × Bool × ℝ))
    (V : Submodule ℝ (Lp ℝ 2 (treatedSubMeasure P₀))) :
    Submodule ℝ (Lp (WithLp 2 (E × ℝ)) 2 P₀) :=
  V.map ((Submodule.subtype (confoundingSubspace P₀)).comp
    (confoundingSubspaceLinearEquiv P₀).symm.toLinearMap)

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem mem_liftTreatedSubspace_iff {P₀ : Measure (E × Bool × ℝ)}
    {V : Submodule ℝ (Lp ℝ 2 (treatedSubMeasure P₀))}
    {v : Lp (WithLp 2 (E × ℝ)) 2 P₀} :
    v ∈ liftTreatedSubspace P₀ V ↔
      ∃ f ∈ V, treatedScalarToConfounding P₀ f = v := by
  simp only [liftTreatedSubspace, Submodule.mem_map, LinearMap.comp_apply,
    Submodule.coe_subtype, LinearIsometryEquiv.toLinearEquiv_symm,
    LinearEquiv.coe_toLinearMap]
  rfl

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem isClosed_liftTreatedSubspace {P₀ : Measure (E × Bool × ℝ)}
    {V : Submodule ℝ (Lp ℝ 2 (treatedSubMeasure P₀))}
    (hV : IsClosed (V : Set (Lp ℝ 2 (treatedSubMeasure P₀)))) :
    IsClosed (liftTreatedSubspace P₀ V : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) := by
  have : CompleteSpace V := hV.completeSpace_coe
  have hrange : Set.range (fun f : V ↦ treatedScalarToConfounding P₀ f.1) =
      (liftTreatedSubspace P₀ V : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) := by
    ext v
    simp only [Set.mem_range, SetLike.mem_coe, mem_liftTreatedSubspace_iff, Subtype.exists,
      exists_prop]
  have hisom : Isometry (fun f : V ↦ treatedScalarToConfounding P₀ f.1) := by
    intro f g
    rw [edist_dist, edist_dist, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsub : treatedScalarToConfounding P₀ f.1 - treatedScalarToConfounding P₀ g.1 =
        treatedScalarToConfounding P₀ (f.1 - g.1) := by
      have hval : ((confoundingSubspaceLinearEquiv P₀).symm f.1 -
          (confoundingSubspaceLinearEquiv P₀).symm g.1 : confoundingSubspace P₀).1 =
          ((confoundingSubspaceLinearEquiv P₀).symm (f.1 - g.1) : confoundingSubspace P₀).1 :=
        congrArg Subtype.val ((confoundingSubspaceLinearEquiv P₀).symm.map_sub f.1 g.1).symm
      exact hval
    rw [hsub, norm_treatedScalarToConfounding]
  rw [← hrange]
  exact hisom.isUniformInducing.isComplete_range.isClosed

/-- **Structural outcome rigidity (`eq:conf-rigid`)**: restricting confounding distortions to a
closed subspace $V \le L^2(P_0^{(1)})$ reduces the sensitivity to the $L^2(P_0^{(1)})$ norm of
the orthogonal projection $\Pi_V(1/\pi_0)$:
$$\mathsf{S}(\theta; \mathcal{T}_{\mathrm{conf}} \cap V) =
\bigl\|\Pi_V(1/\pi_0)\bigr\|_{L^2(P_0^{(1)})} \le \sqrt{\mathbb{E}_{P_0}[1/\pi_0]}.$$ -/
theorem localSensitivity_liftTreatedSubspace {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀)
    {V : Submodule ℝ (Lp ℝ 2 (treatedSubMeasure P₀))}
    (hV : IsClosed (V : Set (Lp ℝ 2 (treatedSubMeasure P₀)))) :
    have : CompleteSpace V := hV.completeSpace_coe
    localSensitivity (liftTreatedSubspace P₀ V : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) =
      ‖V.starProjection (invPropensityTreatedLp h)‖ := by
  have : CompleteSpace V := hV.completeSpace_coe
  have hproj : (confoundingSubspace P₀).starProjection
      (causalEIFGradLp h hdiff hgradμ hgradπ) =
      treatedScalarToConfounding P₀ (invPropensityTreatedLp h) := by
    rw [starProjection_confoundingSubspace_causalEIFGradLp, Lp.ext_iff]
    have hcoe_ae : ∀ᵐ o ∂P₀, o ∈ treatedSet E →
        (invPropensityTreatedLp h : E × Bool × ℝ → ℝ) o = 1 / π₀ o.1 :=
      (ae_restrict_iff' measurableSet_treatedSet).mp (coeFn_invPropensityTreatedLp h)
    filter_upwards [coeFn_worstConfounderLp h,
      coeFn_treatedScalarToConfounding P₀ (invPropensityTreatedLp h), hcoe_ae] with o
      ho1 ho2 htr
    rw [ho1, ho2]
    apply WithLp.ofLp_injective
    ext
    · rfl
    · by_cases hmem : o ∈ treatedSet E
      · have ht : o.2.1 = true := hmem
        simp [ht, htr hmem, MeasureTheory.trtInd_def]
      · have hf : o.2.1 ≠ true := hmem
        simp [hf, MeasureTheory.trtInd_def]
  have hpair_eq (f : Lp ℝ 2 (treatedSubMeasure P₀)) :
      inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ) (treatedScalarToConfounding P₀ f) =
        inner ℝ (invPropensityTreatedLp h) f := by
    have horth := (confoundingSubspace P₀).sub_starProjection_mem_orthogonal
      (causalEIFGradLp h hdiff hgradμ hgradπ)
    have hin0 : inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ -
        treatedScalarToConfounding P₀ (invPropensityTreatedLp h))
        (treatedScalarToConfounding P₀ f) = 0 := by
      rw [← hproj, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp horth _ (treatedScalarToConfounding_mem P₀ f)
    rw [inner_sub_left, sub_eq_zero] at hin0
    rw [hin0]
    exact (confoundingSubspaceLinearEquiv P₀).symm.inner_map_map (invPropensityTreatedLp h) f
  have h1 : localSensitivity (liftTreatedSubspace P₀ V : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) =
      localSensitivity (V : Set (Lp ℝ 2 (treatedSubMeasure P₀)))
        (invPropensityTreatedLp h) := by
    have him : (fun v ↦ inner ℝ (causalEIFGradLp h hdiff hgradμ hgradπ) v) ''
        ((liftTreatedSubspace P₀ V : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) ∩ {v | ‖v‖ ≤ 1}) =
        (fun f ↦ inner ℝ (invPropensityTreatedLp h) f) ''
          ((V : Set (Lp ℝ 2 (treatedSubMeasure P₀))) ∩ {f | ‖f‖ ≤ 1}) := by
      ext r
      constructor
      · rintro ⟨v, ⟨hv_mem, hv_ball⟩, rfl⟩
        obtain ⟨f, hfV, rfl⟩ := mem_liftTreatedSubspace_iff.mp hv_mem
        refine ⟨f, ⟨hfV, ?_⟩, (hpair_eq f).symm⟩
        simpa only [Set.mem_ofPred_eq, norm_treatedScalarToConfounding] using hv_ball
      · rintro ⟨f, ⟨hfV, hf_ball⟩, rfl⟩
        refine ⟨treatedScalarToConfounding P₀ f,
          ⟨mem_liftTreatedSubspace_iff.mpr ⟨f, hfV, rfl⟩, ?_⟩, hpair_eq f⟩
        simpa only [Set.mem_ofPred_eq, norm_treatedScalarToConfounding] using hf_ball
    simp only [localSensitivity_def]
    rw [him]
  rw [h1, localSensitivity_closedSubmodule_eq_norm_starProjection V hV]

theorem localSensitivity_liftTreatedSubspace_le {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀)
    {V : Submodule ℝ (Lp ℝ 2 (treatedSubMeasure P₀))}
    (hV : IsClosed (V : Set (Lp ℝ 2 (treatedSubMeasure P₀)))) :
    localSensitivity (liftTreatedSubspace P₀ V : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) ≤
      Real.sqrt (∫ o, 1 / π₀ o.1 ∂P₀) := by
  have : CompleteSpace V := hV.completeSpace_coe
  rw [localSensitivity_liftTreatedSubspace h hdiff hgradμ hgradπ hV,
    ← Real.sqrt_sq (norm_nonneg _), ← norm_invPropensityTreatedLp_sq h]
  refine Real.sqrt_le_sqrt ?_
  have hle : ‖V.starProjection (invPropensityTreatedLp h)‖ ≤ ‖invPropensityTreatedLp h‖ :=
    V.norm_starProjection_apply_le (invPropensityTreatedLp h)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end OutcomeRigidity

section DirectionalInvariance

/-- Coordinate-invariance $\sigma$-algebra on $(E_1 \times E_2) \times \mathrm{Bool} \times
\mathbb{R}$ generated by $(x_2, y) \in E_2 \times \mathbb{R}$ (invariance along $x_1 \in E_1$). -/
@[instance_reducible]
def restCoordSigma (E₁ E₂ : Type*) [MeasurableSpace E₂] :
    MeasurableSpace ((WithLp 2 (E₁ × E₂)) × Bool × ℝ) :=
  MeasurableSpace.comap
    (fun o : (WithLp 2 (E₁ × E₂)) × Bool × ℝ ↦ ((WithLp.ofLp o.1).2, o.2.2))
    inferInstance

/-- Definitional unfolding of `restCoordSigma`. -/
lemma restCoordSigma_def (E₁ E₂ : Type*) [MeasurableSpace E₂] :
    restCoordSigma E₁ E₂ = MeasurableSpace.comap
      (fun o : (WithLp 2 (E₁ × E₂)) × Bool × ℝ ↦ ((WithLp.ofLp o.1).2, o.2.2))
      inferInstance :=
  rfl

lemma restCoordSigma_le {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂] :
    restCoordSigma E₁ E₂ ≤ (inferInstance : MeasurableSpace _) :=
  ((measurable_snd.comp (WithLp.measurable_ofLp 2 (E₁ × E₂) |>.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_snd)).comap_le

variable {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]

/-- Closed subspace $V_e \le L^2(P_0^{(1)})$ of confounding outcome distortions
$v_y(x_1, x_2, y)$ invariant along the first covariate coordinate $x_1 \in E_1$. -/
def directionalInvarianceSubspace (P₀ : Measure ((WithLp 2 (E₁ × E₂)) × Bool × ℝ)) :
    Submodule ℝ (Lp ℝ 2 (treatedSubMeasure P₀)) :=
  lpMeas ℝ ℝ (restCoordSigma E₁ E₂) 2 (treatedSubMeasure P₀)

/-- Definitional unfolding of `directionalInvarianceSubspace`. -/
lemma directionalInvarianceSubspace_def (P₀ : Measure ((WithLp 2 (E₁ × E₂)) × Bool × ℝ)) :
    directionalInvarianceSubspace P₀ =
      lpMeas ℝ ℝ (restCoordSigma E₁ E₂) 2 (treatedSubMeasure P₀) :=
  rfl

/-- Membership in `directionalInvarianceSubspace` is a.e.-strong measurability with respect to
`restCoordSigma E₁ E₂` under `treatedSubMeasure P₀`. -/
@[simp, grind =]
theorem mem_directionalInvarianceSubspace_iff
    {P₀ : Measure ((WithLp 2 (E₁ × E₂)) × Bool × ℝ)} {f : Lp ℝ 2 (treatedSubMeasure P₀)} :
    f ∈ directionalInvarianceSubspace P₀ ↔
      AEStronglyMeasurable[restCoordSigma E₁ E₂] f (treatedSubMeasure P₀) :=
  mem_lpMeas_iff_aestronglyMeasurable

theorem isClosed_directionalInvarianceSubspace
    (P₀ : Measure ((WithLp 2 (E₁ × E₂)) × Bool × ℝ)) :
    IsClosed (directionalInvarianceSubspace P₀ : Set (Lp ℝ 2 (treatedSubMeasure P₀))) :=
  isClosed_aestronglyMeasurable (restCoordSigma_le (E₁ := E₁) (E₂ := E₂))

instance instCompleteSpaceDirectionalInvarianceSubspace
    (P₀ : Measure ((WithLp 2 (E₁ × E₂)) × Bool × ℝ)) :
    CompleteSpace (directionalInvarianceSubspace P₀) :=
  (isClosed_directionalInvarianceSubspace P₀).completeSpace_coe

variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [BorelSpace E₁] [SecondCountableTopology E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [BorelSpace E₂] [SecondCountableTopology E₂]

omit [CompleteSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
  [CompleteSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂] in
/-- Every jointly measurable treated outcome distortion
$g : (E_1 \times E_2) \to \mathbb{R} \to \mathbb{R}$ differentiable in the covariate with
vanishing partial Fréchet derivative along $E_1$ ($\partial_{x_1} g(x_1, x_2, y) = 0$) is
independent of $x_1$ and therefore belongs to `directionalInvarianceSubspace P₀`. -/
theorem smooth_zero_fderiv_mem_directionalInvarianceSubspace
    (P₀ : Measure ((WithLp 2 (E₁ × E₂)) × Bool × ℝ))
    (g : WithLp 2 (E₁ × E₂) → ℝ → ℝ)
    (hg_meas : Measurable (Function.uncurry g))
    (hg_diff : ∀ y : ℝ, Differentiable ℝ (fun x ↦ g x y))
    (hg_zero : ∀ x₁ : E₁, ∀ x₂ : E₂, ∀ y : ℝ,
      fderiv ℝ (fun u : E₁ ↦ g (WithLp.toLp 2 (u, x₂)) y) x₁ = 0)
    (hg_lp : MemLp (fun o : (WithLp 2 (E₁ × E₂)) × Bool × ℝ ↦ g o.1 o.2.2)
      2 (treatedSubMeasure P₀)) :
    hg_lp.toLp _ ∈ directionalInvarianceSubspace P₀ := by
  have hconst : ∀ x₁ : E₁, ∀ x₂ : E₂, ∀ y : ℝ,
      g (WithLp.toLp 2 (x₁, x₂)) y = g (WithLp.toLp 2 ((0 : E₁), x₂)) y :=
    fun x₁ x₂ y ↦ by
      have hdiff_slice : Differentiable ℝ (fun u : E₁ ↦ g (WithLp.toLp 2 (u, x₂)) y) :=
        (hg_diff y).comp (Differentiable.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.differentiable)
          (differentiable_id.prodMk (differentiable_const x₂)))
      exact is_const_of_fderiv_eq_zero hdiff_slice (fun u ↦ hg_zero u x₂ y) x₁ 0
  have hsm : StronglyMeasurable[restCoordSigma E₁ E₂]
      (fun o : (WithLp 2 (E₁ × E₂)) × Bool × ℝ ↦ g o.1 o.2.2) := by
    have h_eq : (fun o : (WithLp 2 (E₁ × E₂)) × Bool × ℝ ↦ g o.1 o.2.2) =
        fun o ↦ g (WithLp.toLp 2 ((0 : E₁), (WithLp.ofLp o.1).2)) o.2.2 := by
      ext ⟨z, b, y⟩
      rcases z with ⟨x₁, x₂⟩
      exact hconst x₁ x₂ y
    rw [h_eq]
    have hmeas_slice : Measurable (fun p : E₂ × ℝ ↦ g (WithLp.toLp 2 ((0 : E₁), p.1)) p.2) :=
      hg_meas.comp (((WithLp.measurable_toLp 2 (E₁ × E₂)).comp
        (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    exact hmeas_slice.stronglyMeasurable.comp_measurable (comap_measurable _)
  rw [mem_directionalInvarianceSubspace_iff]
  exact hsm.aestronglyMeasurable.congr hg_lp.coeFn_toLp.symm

/-- Specialized structural outcome rigidity for coordinate invariance
$V_e = \{v_y : \partial_{x_1} v_y = 0\}$: exact projection equality and upper bound
$\mathsf{S}(\theta; \mathcal{T}_{\mathrm{conf}} \cap V_e) =
\|\Pi_{V_e}(1/\pi_0)\|_{L^2(P_0^{(1)})} \le \sqrt{\mathbb{E}_{P_0}[1/\pi_0]}$. -/
theorem localSensitivity_confounding_inter_directional
    {P₀ : Measure ((WithLp 2 (E₁ × E₂)) × Bool × ℝ)} [IsProbabilityMeasure P₀]
    {π₀ μ₁ σ₁Sq : WithLp 2 (E₁ × E₂) → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : (WithLp 2 (E₁ × E₂)) × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : (WithLp 2 (E₁ × E₂)) × Bool × ℝ ↦
        MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1) 2 P₀) :
    localSensitivity (liftTreatedSubspace P₀ (directionalInvarianceSubspace P₀) :
          Set (Lp (WithLp 2 ((WithLp 2 (E₁ × E₂)) × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) =
      ‖(directionalInvarianceSubspace P₀).starProjection (invPropensityTreatedLp h)‖ ∧
    ‖(directionalInvarianceSubspace P₀).starProjection (invPropensityTreatedLp h)‖ ≤
      Real.sqrt (∫ o, 1 / π₀ o.1 ∂P₀) := by
  have heq := localSensitivity_liftTreatedSubspace h hdiff hgradμ hgradπ
    (isClosed_directionalInvarianceSubspace P₀)
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact localSensitivity_liftTreatedSubspace_le h hdiff hgradμ hgradπ
    (isClosed_directionalInvarianceSubspace P₀)

end DirectionalInvariance

section ConfoundingVarianceDecoupling

private lemma unif_symmetric_hasCausalNuisances (p s : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ (P₀ : Measure (ℝ × Bool × ℝ)) (_ : IsProbabilityMeasure P₀),
      HasCausalNuisances P₀ (fun _ ↦ p) (fun _ ↦ 0) (fun _ ↦ s ^ 2) p ∧
      semiparametricEfficiencyBound P₀ (fun _ ↦ p) (fun _ ↦ 0) (fun _ ↦ s ^ 2) =
        s ^ 2 / p ∧
      Real.sqrt (∫ _, 1 / p ∂P₀) = Real.sqrt (1 / p) := by
  let f₁ : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, true, s)
  let f₂ : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, true, -s)
  let f₃ : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, false, 0)
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  have hf₃ : Measurable f₃ := by fun_prop
  let c₁ : ℝ≥0∞ := ENNReal.ofReal (p / 2)
  let c₃ : ℝ≥0∞ := ENNReal.ofReal (1 - p)
  let P₀ : Measure (ℝ × Bool × ℝ) :=
    c₁ • unifIoo.map f₁ + c₁ • unifIoo.map f₂ + c₃ • unifIoo.map f₃
  have hc₁_ne : c₁ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc₃_ne : c₃ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    simp only [P₀, add_apply, smul_apply,
      Measure.map_apply hf₁ MeasurableSet.univ,
      Measure.map_apply hf₂ MeasurableSet.univ,
      Measure.map_apply hf₃ MeasurableSet.univ,
      Set.preimage_univ, measure_univ, smul_eq_mul, mul_one, c₁, c₃]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr hp1)]
    have hsum : p / 2 + p / 2 + (1 - p) = 1 := by ring
    rw [hsum, ENNReal.ofReal_one]
  have hmap_int : ∀ {g : ℝ × Bool × ℝ → ℝ} (B : ℝ),
      Measurable g →
      (∀ x, |g (f₁ x)| ≤ B ∧ |g (f₂ x)| ≤ B ∧ |g (f₃ x)| ≤ B) →
      Integrable g P₀ ∧
        ∫ o, g o ∂P₀ = (p / 2) * (∫ x, g (f₁ x) ∂unifIoo) +
          (p / 2) * (∫ x, g (f₂ x) ∂unifIoo) +
          (1 - p) * (∫ x, g (f₃ x) ∂unifIoo) := by
    intro g B hg hbd
    have hi₁ : Integrable g (unifIoo.map f₁) :=
      (integrable_map_measure hg.aestronglyMeasurable hf₁.aemeasurable).mpr
        (Integrable.of_bound (hg.comp hf₁).aestronglyMeasurable B
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (hbd x).1))
    have hi₂ : Integrable g (unifIoo.map f₂) :=
      (integrable_map_measure hg.aestronglyMeasurable hf₂.aemeasurable).mpr
        (Integrable.of_bound (hg.comp hf₂).aestronglyMeasurable B
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (hbd x).2.1))
    have hi₃ : Integrable g (unifIoo.map f₃) :=
      (integrable_map_measure hg.aestronglyMeasurable hf₃.aemeasurable).mpr
        (Integrable.of_bound (hg.comp hf₃).aestronglyMeasurable B
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (hbd x).2.2))
    refine ⟨((hi₁.smul_measure hc₁_ne).add_measure (hi₂.smul_measure hc₁_ne)).add_measure
        (hi₃.smul_measure hc₃_ne), ?_⟩
    rw [integral_add_measure ((hi₁.smul_measure hc₁_ne).add_measure (hi₂.smul_measure hc₁_ne))
        (hi₃.smul_measure hc₃_ne),
      integral_add_measure (hi₁.smul_measure hc₁_ne) (hi₂.smul_measure hc₁_ne),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_map hf₁.aemeasurable hg.aestronglyMeasurable,
      integral_map hf₂.aemeasurable hg.aestronglyMeasurable,
      integral_map hf₃.aemeasurable hg.aestronglyMeasurable]
    simp only [c₁, c₃, smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ p / 2),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  have hP_ae : ∀ᵐ o ∂P₀, |o.2.2| ≤ |s| := by
    rw [ae_iff]
    have hS : MeasurableSet {o : ℝ × Bool × ℝ | |o.2.2| ≤ |s|}ᶜ :=
      ((continuous_abs.comp (continuous_snd.comp continuous_snd)).measurable
        measurableSet_Iic).compl
    have hm₁ : (unifIoo.map f₁) {o : ℝ × Bool × ℝ | |o.2.2| ≤ |s|}ᶜ = 0 := by
      rw [Measure.map_apply hf₁ hS]
      convert measure_empty (μ := unifIoo)
      ext x; simp [f₁]
    have hm₂ : (unifIoo.map f₂) {o : ℝ × Bool × ℝ | |o.2.2| ≤ |s|}ᶜ = 0 := by
      rw [Measure.map_apply hf₂ hS]
      convert measure_empty (μ := unifIoo)
      ext x; simp [f₂]
    have hm₃ : (unifIoo.map f₃) {o : ℝ × Bool × ℝ | |o.2.2| ≤ |s|}ᶜ = 0 := by
      rw [Measure.map_apply hf₃ hS]
      convert measure_empty (μ := unifIoo)
      ext x; simp [f₃]
    change P₀ {o : ℝ × Bool × ℝ | |o.2.2| ≤ |s|}ᶜ = 0
    simp only [P₀, add_apply, smul_apply, hm₁, hm₂, hm₃, smul_zero, add_zero]
  have hY_lp : MemLp (fun o : ℝ × Bool × ℝ ↦ o.2.2) 2 P₀ :=
    MemLp.of_bound (measurable_snd.comp measurable_snd).aestronglyMeasurable |s|
      (hP_ae.mono fun _ ho ↦ by rw [Real.norm_eq_abs]; exact ho)
  have hce_helper : ∀ {g : ℝ × Bool × ℝ → ℝ} {q : ℝ} (B : ℝ),
      Measurable g → (∀ x, |g (f₁ x)| ≤ B ∧ |g (f₂ x)| ≤ B ∧ |g (f₃ x)| ≤ B) →
      (∀ x, (p / 2) * g (f₁ x) + (p / 2) * g (f₂ x) + (1 - p) * g (f₃ x) = q) →
      P₀[g | MeasureTheory.covarSigma ℝ] =ᵐ[P₀] fun _ ↦ q := by
    intro g q B hg hbd hrel
    have hg_int := (hmap_int B hg hbd).1
    have hB_nn : 0 ≤ B := (abs_nonneg (g (f₁ 0))).trans (hbd 0).1
    have hq_bd : |q| ≤ B := by
      rw [← hrel 0]
      calc |(p / 2) * g (f₁ 0) + (p / 2) * g (f₂ 0) + (1 - p) * g (f₃ 0)|
          ≤ |(p / 2) * g (f₁ 0) + (p / 2) * g (f₂ 0)| + |(1 - p) * g (f₃ 0)| := abs_add_le _ _
        _ ≤ |(p / 2) * g (f₁ 0)| + |(p / 2) * g (f₂ 0)| + |(1 - p) * g (f₃ 0)| := by
            linarith [abs_add_le ((p / 2) * g (f₁ 0)) ((p / 2) * g (f₂ 0))]
        _ = (p / 2) * |g (f₁ 0)| + (p / 2) * |g (f₂ 0)| + (1 - p) * |g (f₃ 0)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith [hp0]),
              abs_of_nonneg (sub_nonneg.mpr hp1)]
        _ ≤ (p / 2) * B + (p / 2) * B + (1 - p) * B := by
            have h1 := (hbd 0).1
            have h2 := (hbd 0).2.1
            have h3 := (hbd 0).2.2
            gcongr
        _ = B := by ring
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le_prod hg_int
      (fun _ _ _ ↦ (integrable_const q).integrableOn) (fun S hS _ ↦ ?_)
      aestronglyMeasurable_const
    rcases hS with ⟨C, hC, rfl⟩
    have hPC : MeasurableSet (Prod.fst ⁻¹' C : Set (ℝ × Bool × ℝ)) := measurable_fst hC
    rw [← integral_indicator hPC, ← integral_indicator hPC]
    have hi1 := (hmap_int B ((measurable_const : Measurable (fun _ : ℝ × Bool × ℝ ↦ q)).indicator
      hPC) fun x ↦
        ⟨by by_cases hx : x ∈ C
            · rw [Set.indicator_of_mem (show f₁ x ∈ Prod.fst ⁻¹' C from hx)]
              exact hq_bd
            · rw [Set.indicator_of_notMem (show f₁ x ∉ Prod.fst ⁻¹' C from hx), abs_zero]
              exact hB_nn,
         by by_cases hx : x ∈ C
            · rw [Set.indicator_of_mem (show f₂ x ∈ Prod.fst ⁻¹' C from hx)]
              exact hq_bd
            · rw [Set.indicator_of_notMem (show f₂ x ∉ Prod.fst ⁻¹' C from hx), abs_zero]
              exact hB_nn,
         by by_cases hx : x ∈ C
            · rw [Set.indicator_of_mem (show f₃ x ∈ Prod.fst ⁻¹' C from hx)]
              exact hq_bd
            · rw [Set.indicator_of_notMem (show f₃ x ∉ Prod.fst ⁻¹' C from hx), abs_zero]
              exact hB_nn⟩).2
    have hi2 := (hmap_int B (hg.indicator hPC) fun x ↦
      ⟨by by_cases hx : x ∈ C
          · rw [Set.indicator_of_mem (show f₁ x ∈ Prod.fst ⁻¹' C from hx)]
            exact (hbd x).1
          · rw [Set.indicator_of_notMem (show f₁ x ∉ Prod.fst ⁻¹' C from hx), abs_zero]
            exact hB_nn,
       by by_cases hx : x ∈ C
          · rw [Set.indicator_of_mem (show f₂ x ∈ Prod.fst ⁻¹' C from hx)]
            exact (hbd x).2.1
          · rw [Set.indicator_of_notMem (show f₂ x ∉ Prod.fst ⁻¹' C from hx), abs_zero]
            exact hB_nn,
       by by_cases hx : x ∈ C
          · rw [Set.indicator_of_mem (show f₃ x ∈ Prod.fst ⁻¹' C from hx)]
            exact (hbd x).2.2
          · rw [Set.indicator_of_notMem (show f₃ x ∉ Prod.fst ⁻¹' C from hx), abs_zero]
            exact hB_nn⟩).2
    rw [hi1, hi2]
    have hL : ∀ (f : ℝ → ℝ × Bool × ℝ), Measurable f → (∀ x, (f x).1 = x) →
        Integrable (fun x ↦ C.indicator (fun _ ↦ q) x) unifIoo ∧
        ∫ x, (Prod.fst ⁻¹' C).indicator (fun _ : ℝ × Bool × ℝ ↦ q) (f x) ∂unifIoo =
          ∫ x, C.indicator (fun _ ↦ q) x ∂unifIoo := fun f hf hfst ↦ by
      refine ⟨(integrable_const q).indicator hC, ?_⟩
      congr 1; ext x
      by_cases hx : x ∈ C
      · have hfx : f x ∈ Prod.fst ⁻¹' C := by simpa [hfst x] using hx
        rw [Set.indicator_of_mem hfx, Set.indicator_of_mem hx]
      · have hfx : f x ∉ Prod.fst ⁻¹' C := by simpa [hfst x] using hx
        rw [Set.indicator_of_notMem hfx, Set.indicator_of_notMem hx]
    have hR1 : Integrable (fun x ↦ (p / 2) * (Prod.fst ⁻¹' C).indicator g (f₁ x)) unifIoo :=
      ((Integrable.of_bound ((hg.indicator hPC).comp hf₁).aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Function.comp_apply]
          by_cases hx : x ∈ C
          · rw [Set.indicator_of_mem (show f₁ x ∈ Prod.fst ⁻¹' C from hx)]; exact (hbd x).1
          · rw [Set.indicator_of_notMem (show f₁ x ∉ Prod.fst ⁻¹' C from hx), abs_zero]
            exact hB_nn)).const_mul _)
    have hR2 : Integrable (fun x ↦ (p / 2) * (Prod.fst ⁻¹' C).indicator g (f₂ x)) unifIoo :=
      ((Integrable.of_bound ((hg.indicator hPC).comp hf₂).aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Function.comp_apply]
          by_cases hx : x ∈ C
          · rw [Set.indicator_of_mem (show f₂ x ∈ Prod.fst ⁻¹' C from hx)]; exact (hbd x).2.1
          · rw [Set.indicator_of_notMem (show f₂ x ∉ Prod.fst ⁻¹' C from hx), abs_zero]
            exact hB_nn)).const_mul _)
    have hR3 : Integrable (fun x ↦ (1 - p) * (Prod.fst ⁻¹' C).indicator g (f₃ x)) unifIoo :=
      ((Integrable.of_bound ((hg.indicator hPC).comp hf₃).aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Function.comp_apply]
          by_cases hx : x ∈ C
          · rw [Set.indicator_of_mem (show f₃ x ∈ Prod.fst ⁻¹' C from hx)]; exact (hbd x).2.2
          · rw [Set.indicator_of_notMem (show f₃ x ∉ Prod.fst ⁻¹' C from hx), abs_zero]
            exact hB_nn)).const_mul _)
    rw [(hL f₁ hf₁ (fun _ ↦ rfl)).2, (hL f₂ hf₂ (fun _ ↦ rfl)).2,
      (hL f₃ hf₃ (fun _ ↦ rfl)).2, ← add_mul, ← add_mul]
    have hp1_eq : p / 2 + p / 2 + (1 - p) = 1 := by ring
    rw [hp1_eq, one_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    have hadd12 : (∫ x, (p / 2) * (Prod.fst ⁻¹' C).indicator g (f₁ x) ∂unifIoo) +
        (∫ x, (p / 2) * (Prod.fst ⁻¹' C).indicator g (f₂ x) ∂unifIoo) =
        ∫ x, (p / 2) * (Prod.fst ⁻¹' C).indicator g (f₁ x) +
          (p / 2) * (Prod.fst ⁻¹' C).indicator g (f₂ x) ∂unifIoo :=
      (integral_add hR1 hR2).symm
    have hadd123 :
        (∫ x, (p / 2) * (Prod.fst ⁻¹' C).indicator g (f₁ x) +
            (p / 2) * (Prod.fst ⁻¹' C).indicator g (f₂ x) ∂unifIoo) +
          (∫ x, (1 - p) * (Prod.fst ⁻¹' C).indicator g (f₃ x) ∂unifIoo) =
        ∫ x, ((p / 2) * (Prod.fst ⁻¹' C).indicator g (f₁ x) +
            (p / 2) * (Prod.fst ⁻¹' C).indicator g (f₂ x)) +
          (1 - p) * (Prod.fst ⁻¹' C).indicator g (f₃ x) ∂unifIoo :=
      (integral_add (hR1.add hR2) hR3).symm
    rw [hadd12, hadd123]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ C
    · have hf1 : f₁ x ∈ Prod.fst ⁻¹' C := hx
      have hf2 : f₂ x ∈ Prod.fst ⁻¹' C := hx
      have hf3 : f₃ x ∈ Prod.fst ⁻¹' C := hx
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hf1, Set.indicator_of_mem hf2,
        Set.indicator_of_mem hf3]
      exact (hrel x).symm
    · have hf1 : f₁ x ∉ Prod.fst ⁻¹' C := hx
      have hf2 : f₂ x ∉ Prod.fst ⁻¹' C := hx
      have hf3 : f₃ x ∉ Prod.fst ⁻¹' C := hx
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hf1,
        Set.indicator_of_notMem hf2, Set.indicator_of_notMem hf3, mul_zero, add_zero]
  have hceA : P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma ℝ] =ᵐ[P₀] fun _ ↦ p :=
    hce_helper 1 measurable_trtInd_obs (fun _ ↦ by norm_num [f₁, f₂, f₃])
      (fun _ ↦ by simp [f₁, f₂, f₃])
  have hceAY : P₀[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma ℝ] =ᵐ[P₀]
      fun _ ↦ p * 0 :=
    hce_helper (|s| + 1) (measurable_trtInd_obs.mul (measurable_snd.comp measurable_snd))
      (fun _ ↦ by
        refine ⟨by simp [f₁], by simp [f₂], by simp [f₃]; linarith [abs_nonneg s]⟩)
      (fun _ ↦ by simp [f₁, f₂, f₃])
  have hceAR2 : P₀[fun o ↦ MeasureTheory.trtInd o * (o.2.2 - 0) ^ 2 | MeasureTheory.covarSigma ℝ]
      =ᵐ[P₀] fun _ ↦ p * s ^ 2 :=
    hce_helper (s ^ 2 + 1)
      (measurable_trtInd_obs.mul ((measurable_snd.comp measurable_snd).sub_const 0 |>.pow_const 2))
      (fun _ ↦ by
        refine ⟨by simp [f₁], by simp [f₂], by simp [f₃]; linarith [sq_nonneg s]⟩)
      (fun _ ↦ by simp [f₁, f₂, f₃]; ring)
  have hnuis : HasCausalNuisances P₀ (fun _ ↦ p) (fun _ ↦ 0) (fun _ ↦ s ^ 2) p :=
    ⟨measurable_const, measurable_const, measurable_const, hp0,
      Eventually.of_forall fun _ ↦ le_rfl, hY_lp, memLp_const 0, integrable_const (s ^ 2),
      hceA, hceAY, hceAR2⟩
  refine ⟨P₀, hprob, hnuis, ?_, ?_⟩
  · rw [semiparametricEfficiencyBound_def, show (fun _ : ℝ × Bool × ℝ ↦ (0 : ℝ)) = 0 from rfl,
      ProbabilityTheory.variance_zero]
    simp [integral_const, probReal_univ]
  · simp [integral_const, probReal_univ]

/-- **Variance-vs-confounding decoupling** (`causal.tex` lines 325–331):
1. A thin-overlap noiseless regime with propensity $\pi_0 = \varepsilon$ and $\sigma_1^2 = 0$
   achieves efficient variance $V_{\mathrm{eff}} = 0 \le 1$ while its confounding sensitivity
   $\sqrt{\mathbb{E}[1/\pi_0]} = \varepsilon^{-1/2}$ exceeds $M$.
2. A well-covered noisy regime with propensity $\pi_0 = 1/2$ and large outcome noise
   $\sigma_1^2 = N$ achieves bounded confounding sensitivity $\sqrt{\mathbb{E}[1/\pi_0]} =
   \sqrt{2}$ while its efficient variance $V_{\mathrm{eff}} = 2 N$ exceeds $M$. -/
theorem exists_confounding_variance_decoupling (M : ℝ) :
    (∃ (P₀ : Measure (ℝ × Bool × ℝ)) (_ : IsProbabilityMeasure P₀)
        (π₀ μ₁ σ₁Sq : ℝ → ℝ) (η : ℝ),
        HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η ∧
        semiparametricEfficiencyBound P₀ π₀ μ₁ σ₁Sq ≤ 1 ∧
        M < Real.sqrt (∫ o, 1 / π₀ o.1 ∂P₀)) ∧
    (∃ (P₀ : Measure (ℝ × Bool × ℝ)) (_ : IsProbabilityMeasure P₀)
        (π₀ μ₁ σ₁Sq : ℝ → ℝ) (η : ℝ),
        HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η ∧
        Real.sqrt (∫ o, 1 / π₀ o.1 ∂P₀) = Real.sqrt 2 ∧
        M < semiparametricEfficiencyBound P₀ π₀ μ₁ σ₁Sq) := by
  constructor
  · let eps : ℝ := min (1 / 2) ((max M 0 + 1) ^ 2)⁻¹
    have heps_pos : 0 < eps := lt_min (by norm_num) (inv_pos.mpr (by positivity))
    have heps_le1 : eps ≤ 1 := (min_le_left _ _).trans (by norm_num)
    obtain ⟨P₀, hP₀, hnuis, hveff, hsens⟩ :=
      unif_symmetric_hasCausalNuisances eps 0 heps_pos heps_le1
    refine ⟨P₀, hP₀, fun _ ↦ eps, fun _ ↦ 0, fun _ ↦ 0 ^ 2, eps, hnuis, ?_, ?_⟩
    · rw [hveff]; norm_num
    · rw [hsens]
      have hM : max M 0 + 1 ≤ Real.sqrt (1 / eps) := by
        rw [Real.le_sqrt (by positivity) (by positivity), one_div]
        have heps_le : eps ≤ ((max M 0 + 1) ^ 2)⁻¹ := min_le_right _ _
        exact le_inv_of_le_inv₀ heps_pos heps_le
      linarith [le_max_left M 0, le_max_right M 0]
  · let s : ℝ := Real.sqrt (max M 0 + 1)
    obtain ⟨P₀, hP₀, hnuis, hveff, hsens⟩ :=
      unif_symmetric_hasCausalNuisances (1 / 2) s (by norm_num) (by norm_num)
    refine ⟨P₀, hP₀, fun _ ↦ 1 / 2, fun _ ↦ 0, fun _ ↦ s ^ 2, 1 / 2, hnuis, ?_, ?_⟩
    · rw [hsens]; norm_num
    · rw [hveff]
      have hs2 : s ^ 2 = max M 0 + 1 := Real.sq_sqrt (by positivity)
      rw [hs2]
      have hdiv : (max M 0 + 1) / (1 / 2 : ℝ) = 2 * (max M 0 + 1) := by ring
      rw [hdiv]
      linarith [le_max_left M 0, le_max_right M 0]

end ConfoundingVarianceDecoupling

end Papers.arxiv_2606_04276
