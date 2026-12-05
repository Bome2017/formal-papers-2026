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

public import Papers.arxiv_2601_00151.PolicyEvaluationDrift

import Papers.arxiv_2601_00151.StochasticApproxMain

/-!
# TD(0) Policy Evaluation Convergence, Error Bounds, and Concrete Witness

Formalizes Theorem 1 (`main_thm`, almost-sure convergence of TD(0) under `IsPoissonErgodic`),
Propositions 3 and 4 (`l2_bound_prop`, `uni_bound`), and the concrete two-state MDP witness from
Sections 2.4–2.5 of `arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Sections
  2.4–2.5 (`\label{pol_eval_conv_sec}`, `\label{main_thm}`, `\label{err_anal_sec}`,
  `\label{l2_bound_prop}`, `\label{near_lin}`, `\label{uni_bound}`).

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Section 2.5: $L^2$ and Uniform Policy Evaluation Error Bounds -/

section PolicyEvaluationErrorBounds

private lemma statPolicyBellmanLp_mdpPolicyValue_eq {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    (hcons : IsStationaryPolicyConsistent π γ)
    {M : ℝ} (hM_cost : ∀ s u, |statStageCost π s u| ≤ M)
    (hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M') {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    let J := mdpPolicyValue (statStageCost π) (statTransKernel π) γ β
    let hJ : MemLp J 2 (statStateMarginal π) :=
      memLp_two_mdpPolicyValue (stronglyMeasurable_statStageCost π).measurable hM_cost hβ₀ hβ₁ _
    statPolicyBellmanLp hcons hc_bdd β (hJ.toLp J) = hJ.toLp J := by
  intro J hJ
  have hT_fix : policyBellmanFun (statStageCost π) (statTransKernel π) γ β J = J :=
    policyBellmanFun_mdpPolicyValue_eq (stronglyMeasurable_statStageCost π).measurable
      hM_cost hβ₀ hβ₁
  have hJ_ae_su : ∀ᵐ su ∂((statStateMarginal π) ⊗ₘ γ),
      ∫ s₁, (hJ.toLp J) s₁ ∂(statTransKernel π su) = ∫ s₁, J s₁ ∂(statTransKernel π su) := by
    have hae : ((hJ.toLp J : S → ℝ)) =ᵐ[statTransKernel π ∘ₘ ((statStateMarginal π) ⊗ₘ γ)] J := by
      rw [statTransKernel_comp_compProd_eq hcons]; exact hJ.coeFn_toLp
    filter_upwards [Measure.ae_ae_of_ae_comp hae] with su hsu; exact integral_congr_ae hsu
  refine Lp.ext ?_
  filter_upwards [statPolicyBellmanLp_coeFn hcons hc_bdd β (hJ.toLp J), hJ.coeFn_toLp,
    Measure.ae_ae_of_ae_compProd hJ_ae_su] with s hTs hJs hsu
  rw [hTs, hJs, policyBellmanFun_apply]
  have hu_eq : ∫ u, (statStageCost π s u + β * ∫ s₁, (hJ.toLp J) s₁ ∂(statTransKernel π (s, u)))
      ∂(γ s) =
      ∫ u, (statStageCost π s u + β * ∫ s₁, J s₁ ∂(statTransKernel π (s, u))) ∂(γ s) :=
    integral_congr_ae (hsu.mono fun u hu ↦ by dsimp only; rw [hu])
  rw [hu_eq, ← policyBellmanFun_apply, hT_fix]

/-- **Proposition 3 (`\label{l2_bound_prop}`)**: $L^2(\pi_S)$ distance between the stationary
regime MDP value function $J_\beta^\pi$ and the projected Bellman fixed point
$\theta^{*\intercal}\Phi$ is bounded by $(1 - \beta)^{-1}$ times the projection error
$\|J_\beta^\pi - \Pi J_\beta^\pi\|_{L^2(\pi_S)}$. -/
theorem l2_bound_prop {S U : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    {M : ℝ} (hM_cost : ∀ s u, |statStageCost π s u| ≤ M)
    (hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M')
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hfix : projectedPolicyBellmanLp hφ hcons hc_bdd β
      (featureToLp (statStateMarginal π) hφ θStar) =
        featureToLp (statStateMarginal π) hφ θStar) :
    let J := mdpPolicyValue (statStageCost π) (statTransKernel π) γ β
    let hJ : MemLp J 2 (statStateMarginal π) :=
      memLp_two_mdpPolicyValue (stronglyMeasurable_statStageCost π).measurable hM_cost hβ₀ hβ₁ _
    let J_Lp := hJ.toLp J
    ‖J_Lp - featureToLp (statStateMarginal π) hφ θStar‖ ≤
      (1 / (1 - β)) * ‖J_Lp - featureProj (statStateMarginal π) hφ J_Lp‖ := by
  intro J hJ J_Lp
  let VStar := featureToLp (statStateMarginal π) hφ θStar
  let P_T := projectedPolicyBellmanLp hφ hcons hc_bdd β
  have hTJ : statPolicyBellmanLp hcons hc_bdd β J_Lp = J_Lp :=
    statPolicyBellmanLp_mdpPolicyValue_eq hcons hM_cost hc_bdd hβ₀ hβ₁
  have hP_TJ : P_T J_Lp = featureProj (statStateMarginal π) hφ J_Lp := by
    dsimp only [P_T]
    rw [projectedPolicyBellmanLp_apply, hTJ]
  have hcontr : ContractingWith ⟨β, hβ₀⟩ (projectedPolicyBellmanLp hφ hcons hc_bdd β) :=
    (comp_contr hφ hcons hc_bdd hβ₀ hβ₁).1
  have hlip : ‖P_T J_Lp - VStar‖ ≤ β * ‖J_Lp - VStar‖ := by
    have h := lipschitzWith_iff_norm_sub_le.mp hcontr.toLipschitzWith J_Lp VStar
    change ‖P_T J_Lp - P_T VStar‖ ≤ β * ‖J_Lp - VStar‖ at h
    simpa only [VStar, P_T, hfix] using h
  have htri : ‖J_Lp - VStar‖ ≤ ‖J_Lp - P_T J_Lp‖ + ‖P_T J_Lp - VStar‖ := by
    have hsub : J_Lp - VStar = (J_Lp - P_T J_Lp) + (P_T J_Lp - VStar) := by abel
    rw [hsub]; exact norm_add_le _ _
  have hle : (1 - β) * ‖J_Lp - VStar‖ ≤ ‖J_Lp - featureProj (statStateMarginal π) hφ J_Lp‖ := by
    rw [← hP_TJ]; linarith
  have hpos : 0 < 1 - β := sub_pos.mpr hβ₁
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]; exact hle

/-- **Assumption 5 (`\label{near_lin}`)**: near-linearity of the stationary regime MDP value
function in the supremum norm, i.e., $\exists \hat{\theta} \in \mathbb{R}^d$ with
$|J_\beta^\pi(s, \gamma) - \hat{\theta}^\intercal \Phi(s)| \le \lambda$ for all $s \in S$. -/
def IsNearLinearValue {S U : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace U] {d : ℕ} (π : Measure (S × S × ℝ × U)) [IsFiniteMeasure π]
    (γ : Kernel S U) (φ : Fin d → S → ℝ) (β lam : ℝ) : Prop :=
  ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ s : S,
    |mdpPolicyValue (statStageCost π) (statTransKernel π) γ β s - linearApprox φ θHat s| ≤ lam

theorem isNearLinearValue_def {S U : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] [MeasurableSpace U] {d : ℕ} (π : Measure (S × S × ℝ × U)) [IsFiniteMeasure π]
    (γ : Kernel S U) (φ : Fin d → S → ℝ) (β lam : ℝ) :
    IsNearLinearValue π γ φ β lam =
      ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ s : S,
        |mdpPolicyValue (statStageCost π) (statTransKernel π) γ β s - linearApprox φ θHat s| ≤
          lam := by rfl

@[simp]
theorem isNearLinearValue_iff {S U : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] [MeasurableSpace U] {d : ℕ} {π : Measure (S × S × ℝ × U)} [IsFiniteMeasure π]
    {γ : Kernel S U} {φ : Fin d → S → ℝ} {β lam : ℝ} :
    IsNearLinearValue π γ φ β lam ↔
      ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ s : S,
        |mdpPolicyValue (statStageCost π) (statTransKernel π) γ β s - linearApprox φ θHat s| ≤
          lam := by rfl

/-- **Proposition 4 (`\label{uni_bound}`)**: uniform-norm error bound for the TD(0) limit
approximation under near-linear value functions (`IsNearLinearValue`):
$$|J_\beta^\pi(s, \gamma) - \theta^{*\intercal}\Phi(s)| \le
\lambda \left(1 + \frac{2 - \beta}{1 - \beta} \sqrt{\frac{d}{\sigma_{\min}}}\right)$$
for every state $s \in S$. -/
theorem uni_bound {S U : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace U] {d : ℕ} [NeZero d]
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π] {γ : Kernel S U} [IsMarkovKernel γ]
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ)
    (hind : IsBasisL2Independent (statStateMarginal π) φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    {M : ℝ} (hM_cost : ∀ s u, |statStageCost π s u| ≤ M)
    (hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M')
    {β lam : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hlam : 0 ≤ lam)
    (hnear : IsNearLinearValue π γ φ β lam)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hfix : projectedPolicyBellmanLp hφ hcons hc_bdd β
      (featureToLp (statStateMarginal π) hφ θStar) =
        featureToLp (statStateMarginal π) hφ θStar) (s : S) :
    |mdpPolicyValue (statStageCost π) (statTransKernel π) γ β s - linearApprox φ θStar s| ≤
      lam * (1 + ((2 - β) / (1 - β)) *
        √((d : ℝ) / minEigenvalue (isHermitian_featureGramMatrix (statStateMarginal π) φ))) := by
  obtain ⟨θHat, hθHat⟩ := isNearLinearValue_iff.mp hnear
  let μS := statStateMarginal π
  let J := mdpPolicyValue (statStageCost π) (statTransKernel π) γ β
  let hJ : MemLp J 2 μS :=
    memLp_two_mdpPolicyValue (stronglyMeasurable_statStageCost π).measurable hM_cost hβ₀ hβ₁ μS
  let J_Lp := hJ.toLp J
  let emb := featureToLp μS hφ
  have hJ_hat_L2 : ‖J_Lp - emb θHat‖ ≤ lam := by
    have hsq : ‖J_Lp - emb θHat‖ ^ 2 ≤ lam ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine (integral_mono_ae (L2.integrable_inner _ _) (integrable_const (lam ^ 2)) ?_).trans_eq
        (by simp)
      filter_upwards [Lp.coeFn_sub J_Lp (emb θHat), hJ.coeFn_toLp,
        (memLp_two_linearApprox (μ := μS) hφ θHat).coeFn_toLp] with x hsub hxJ hxH
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hsub, Pi.sub_apply, hxJ,
        featureToLp_apply, hxH]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hθHat x) 2
    exact le_of_sq_le_sq hsq hlam
  have hproj_opt : ‖J_Lp - featureProj μS hφ J_Lp‖ ≤ ‖J_Lp - emb θHat‖ := by
    rw [featureProj_def, Submodule.starProjection_minimal]
    have hbdd : BddBelow (Set.range fun x : featureSubspace μS hφ ↦ ‖J_Lp - (x : Lp ℝ 2 μS)‖) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hbdd ⟨emb θHat, by rw [featureSubspace_def]; exact ⟨θHat, rfl⟩⟩
  have hl2 := l2_bound_prop hφ hcons hM_cost hc_bdd hβ₀ hβ₁ hfix
  have hdiff_L2 : ‖emb (θStar - θHat)‖ ≤ ((2 - β) / (1 - β)) * lam := by
    rw [map_sub]
    have htri : ‖emb θStar - emb θHat‖ ≤ ‖J_Lp - emb θHat‖ + ‖J_Lp - emb θStar‖ := by
      have h1 : emb θStar - emb θHat = (J_Lp - emb θHat) - (J_Lp - emb θStar) := by abel
      rw [h1]; exact norm_sub_le _ _
    have h1mβ : 0 < 1 - β := sub_pos.mpr hβ₁
    have hproj_le : (1 / (1 - β)) * ‖J_Lp - featureProj μS hφ J_Lp‖ ≤ (1 / (1 - β)) * lam :=
      mul_le_mul_of_nonneg_left (hproj_opt.trans hJ_hat_L2) (by positivity)
    have hsum_le : ‖emb θStar - emb θHat‖ ≤ lam + (1 / (1 - β)) * lam := by linarith
    refine hsum_le.trans_eq ?_; field_simp; ring
  let hHerm := isHermitian_featureGramMatrix μS φ
  have hσ_pos : 0 < minEigenvalue hHerm :=
    minEigenvalue_pos_of_posDef (posDef_featureGramMatrix hφ hind)
  have hray := minEigenvalue_mul_norm_sq_le hφ hHerm (θStar - θHat)
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ₁
  have h2mβ : 0 ≤ 2 - β := by linarith
  have hparam_le : ‖θStar - θHat‖ ≤ ((2 - β) / (1 - β)) * lam / √(minEigenvalue hHerm) := by
    have hsq_le : ‖θStar - θHat‖ ^ 2 ≤
        (((2 - β) / (1 - β)) * lam / √(minEigenvalue hHerm)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hσ_pos.le, le_div_iff₀ hσ_pos, mul_comm]
      exact hray.trans (by nlinarith [norm_nonneg (emb (θStar - θHat)),
        show 0 ≤ ((2 - β) / (1 - β)) * lam by positivity])
    have hrhs_nn : 0 ≤ ((2 - β) / (1 - β)) * lam / √(minEigenvalue hHerm) := by positivity
    nlinarith [norm_nonneg (θStar - θHat)]
  have hpt : |linearApprox φ θHat s - linearApprox φ θStar s| ≤
      ‖θStar - θHat‖ * ‖featureVec φ s‖ := by
    rw [linearApprox_apply, linearApprox_apply, ← inner_sub_left, ← neg_sub θStar θHat,
      inner_neg_left, abs_neg]
    exact abs_real_inner_le_norm (θStar - θHat) (featureVec φ s)
  have hmul_le : ‖θStar - θHat‖ * ‖featureVec φ s‖ ≤
      (((2 - β) / (1 - β)) * lam / √(minEigenvalue hHerm)) * √(d : ℝ) :=
    mul_le_mul hparam_le (norm_featureVec_le hφ s) (norm_nonneg _) (by positivity)
  have hsplit : |J s - linearApprox φ θStar s| ≤
      |J s - linearApprox φ θHat s| + |linearApprox φ θHat s - linearApprox φ θStar s| := by
    have h : J s - linearApprox φ θStar s =
        (J s - linearApprox φ θHat s) + (linearApprox φ θHat s - linearApprox φ θStar s) := by ring
    rw [h]; exact abs_add_le _ _
  have hfinal : |J s - linearApprox φ θStar s| ≤
      lam + (((2 - β) / (1 - β)) * lam / √(minEigenvalue hHerm)) * √(d : ℝ) := by
    linarith [hθHat s]
  refine hfinal.trans_eq ?_
  rw [Real.sqrt_div (Nat.cast_nonneg d)]; ring

end PolicyEvaluationErrorBounds

/-! ### Non-Degenerate Two-State MDP Joint Witness -/

section ConcreteWitness

/-- Non-degenerate intended-domain two-state MDP witness ($S = \mathrm{Fin}\,2$,
$U = \mathrm{Unit}$, $d = 2$, $\beta = 1/2$, uniform stationary marginal with mixing transition
$0 \leftrightarrow 1$ and distinct stage costs $c(0) = 0, c(1) = 1$) jointly instantiating
`comp_contr`, `helpful_lem`, `isCoerciveMatrix_tdMeanMatrix`, `l2_bound_prop`, and `uni_bound`. -/
theorem exists_twoState_policyEvaluation_witness :
    ∃ (π : Measure (Fin 2 × Fin 2 × ℝ × Unit)) (_ : IsProbabilityMeasure π)
      (γ : Kernel (Fin 2) Unit) (_ : IsMarkovKernel γ)
      (φ : Fin 2 → Fin 2 → ℝ) (hφ : IsUnitBoundedBasis φ)
      (_hind : IsBasisL2Independent (statStateMarginal π) φ)
      (hcons : IsStationaryPolicyConsistent π γ)
      (hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M)
      (θStar : EuclideanSpace ℝ (Fin 2)),
      projectedPolicyBellmanLp hφ hcons hc_bdd (1 / 2)
        (featureToLp (statStateMarginal π) hφ θStar) =
          featureToLp (statStateMarginal π) hφ θStar ∧
      IsCoerciveMatrix (statMeanMatrix π (tdMatrixFn φ (1 / 2))) ∧
      (∀ θ ≠ θStar,
        ⟪θ - θStar, ∫ z, (z.2.2.1 + (1 / 2 : ℝ) * linearApprox φ θ z.1 -
          linearApprox φ θ z.2.1) • featureVec φ z.2.1 ∂π⟫ < 0) ∧
      (∀ s : Fin 2, |mdpPolicyValue (statStageCost π) (statTransKernel π) γ (1 / 2) s -
        linearApprox φ θStar s| = 0) := by
  let z₀ : Fin 2 × Fin 2 × ℝ × Unit := (1, 0, 0, ())
  let z₁ : Fin 2 × Fin 2 × ℝ × Unit := (0, 1, 1, ())
  let π : Measure (Fin 2 × Fin 2 × ℝ × Unit) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac z₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac z₁
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let γ : Kernel (Fin 2) Unit := Kernel.deterministic (fun _ ↦ ()) measurable_const
  have hγ_markov : IsMarkovKernel γ := inferInstance
  let φ : Fin 2 → Fin 2 → ℝ := fun i s ↦ if i = s then 1 else 0
  have hφ : IsUnitBoundedBasis φ := isUnitBoundedBasis_iff.mpr <|
    ⟨fun i ↦ measurable_of_finite _, fun i s ↦ by by_cases h : i = s <;> simp [φ, h]⟩
  have hμS : statStateMarginal π =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2) := by
    have hm : Measurable (fun z : Fin 2 × Fin 2 × ℝ × Unit ↦ z.2.1) :=
      measurable_fst.comp measurable_snd
    rw [statStateMarginal_def]; ext A hA
    simp only [π, Measure.map_apply hm hA, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA,
      Measure.dirac_apply' _ (hm hA), z₀, z₁]
    by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
      simp [Set.mem_preimage, h0, h1]
  have hμS_next : statNextStateMarginal π = statStateMarginal π := by
    rw [statNextStateMarginal_def, hμS]; ext A hA
    simp only [π, Measure.map_apply measurable_fst hA, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA,
      Measure.dirac_apply' _ (measurable_fst hA), z₀, z₁]
    by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
      simp [Set.mem_preimage, h0, h1, add_comm]
  have hcons : IsStationaryPolicyConsistent π γ := by
    refine isStationaryPolicyConsistent_iff.mpr ⟨?_, hμS_next⟩
    rw [statStateActionMarginal_def, hμS]; ext B hB
    have hpair : Measurable (fun z : Fin 2 × Fin 2 × ℝ × Unit ↦ (z.2.1, z.2.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
    rw [Measure.compProd_apply hB, Measure.map_apply hpair hB]
    simp only [π, γ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      Kernel.deterministic_apply, Measure.dirac_apply' _ (hpair hB),
      Measure.dirac_apply' _ (measurable_prodMk_left hB), z₀, z₁]
    by_cases h0 : ((0 : Fin 2), ()) ∈ B <;> by_cases h1 : ((1 : Fin 2), ()) ∈ B <;>
      simp [Set.mem_preimage, h0, h1]
  have hGram : featureGramMatrix (statStateMarginal π) φ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    have hint_dir : ∀ x : Fin 2, Integrable (fun s ↦ φ i s * φ j s) (Measure.dirac x) := fun x ↦
      Integrable.of_finite
    rw [featureGramMatrix_apply, hμS, integral_add_measure
      ((hint_dir 0).smul_measure (by simp))
      ((hint_dir 1).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    fin_cases i <;> fin_cases j <;> simp [φ]
  have hind : IsBasisL2Independent (statStateMarginal π) φ := by
    rw [isBasisL2Independent_iff, hGram, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin]
    norm_num
  have hc_bdd : ∃ M : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M := ⟨1, by
    rw [ae_iff]
    simp only [π, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, not_le]
    have hms : MeasurableSet {a : Fin 2 × Fin 2 × ℝ × Unit | 1 < |a.2.2.1|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    rw [Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hms]
    simp [z₀, z₁]⟩
  have hβ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨θStar, hfix, _⟩ := existsUnique_tdFixedPointParam hφ hind hcons hc_bdd hβ₀ hβ₁
  have hcoerc := isCoerciveMatrix_tdMeanMatrix hφ hind hcons hc_bdd hβ₀ hβ₁
  have hdrift : ∀ θ ≠ θStar,
      ⟪θ - θStar, ∫ z, (z.2.2.1 + (1 / 2 : ℝ) * linearApprox φ θ z.1 -
        linearApprox φ θ z.2.1) • featureVec φ z.2.1 ∂π⟫ < 0 :=
    fun θ hne ↦ (helpful_lem hφ hind hcons hc_bdd hβ₀ hβ₁ hfix).2 hne
  have hM_cost : ∀ s u, |statStageCost π s u| ≤ 1 := by
    intro s u
    have hu : u = () := Subsingleton.elim u ()
    subst hu
    have hc_eq : statStageCost π s () = if s = 0 then 0 else 1 := by
      let X : Fin 2 × Fin 2 × ℝ × Unit → Fin 2 × Unit := fun z ↦ (z.2.1, z.2.2.2)
      let Y : Fin 2 × Fin 2 × ℝ × Unit → ℝ := fun z ↦ z.2.2.1
      have hX : Measurable X :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hY : Measurable Y := measurable_fst.comp (measurable_snd.comp measurable_snd)
      have hne0 : π.map X {(s, ())} ≠ 0 := by
        rw [Measure.map_apply hX (measurableSet_singleton _)]
        fin_cases s <;>
          simp [π, X, z₀, z₁, Measure.dirac_apply' _ (hX (measurableSet_singleton _))]
      have hcd : condDistrib Y X π (s, ()) = Measure.dirac (if s = 0 then 0 else 1) := by
        ext A hA
        rw [condDistrib_apply_of_ne_zero hX hY (s, ()) hne0 A,
          Measure.map_apply hX (measurableSet_singleton _),
          Measure.map_apply (hX.prodMk hY) ((measurableSet_singleton _).prod hA)]
        fin_cases s
        · simp [π, X, Y, z₀, z₁, Measure.dirac_apply' _ (hX (measurableSet_singleton _)),
            Measure.dirac_apply' _ ((hX.prodMk hY) ((measurableSet_singleton _).prod hA))]
          by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]
          norm_num [ENNReal.mul_inv_cancel]
        · simp [π, X, Y, z₀, z₁, Measure.dirac_apply' _ (hX (measurableSet_singleton _)),
            Measure.dirac_apply' _ ((hX.prodMk hY) ((measurableSet_singleton _).prod hA))]
          by_cases h1 : (1 : ℝ) ∈ A <;> simp [h1]
          norm_num [ENNReal.mul_inv_cancel]
      rw [statStageCost_def, hcd, integral_dirac]
    rw [hc_eq]; split_ifs <;> norm_num
  have hnear : IsNearLinearValue π γ φ (1 / 2) 0 := by
    let J := mdpPolicyValue (statStageCost π) (statTransKernel π) γ (1 / 2)
    refine ⟨WithLp.toLp 2 J, fun s ↦ ?_⟩
    have heq : linearApprox φ (WithLp.toLp 2 J) s = J s := by
      rw [linearApprox_apply, EuclideanSpace.inner_eq_star_dotProduct]
      fin_cases s <;> simp [dotProduct, φ]
    rw [heq, sub_self, abs_zero]
  refine ⟨π, hπ_prob, γ, hγ_markov, φ, hφ, hind, hcons, hc_bdd, θStar, hfix, hcoerc, hdrift,
    fun s ↦ le_antisymm ?_ (abs_nonneg _)⟩
  simpa only [zero_mul] using
    uni_bound hφ hind hcons hM_cost hc_bdd hβ₀ hβ₁ le_rfl hnear hfix s

end ConcreteWitness

/-! ### Section 2.4: TD(0) Policy Evaluation Convergence (`main_thm`) -/

section PolicyEvaluationMainTheorem

/-- Clipped vector-valued TD(0) linear stochastic approximation kernel
$b_M(z) := \max(-M, \min(M, C_0)) \Phi(S_0)$ on $z = (S_1, S_0, C_0, U_0)$, agreeing with
`tdVecFn` whenever $|C_0| \le M$ while ensuring uniform boundedness on
$S \times S \times \mathbb{R} \times U$ in `IsPoissonErgodic.uniform_bdd`. -/
def tdClippedVecFn {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ) (M : ℝ)
    (z : S × S × ℝ × U) : EuclideanSpace ℝ (Fin d) :=
  max (-M) (min M z.2.2.1) • featureVec φ z.2.1

theorem tdClippedVecFn_def {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ) (M : ℝ) :
    tdClippedVecFn (U := U) φ M =
      fun z ↦ max (-M) (min M z.2.2.1) • featureVec φ z.2.1 := by rfl

@[simp]
theorem tdClippedVecFn_apply {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ) (M : ℝ)
    (z : S × S × ℝ × U) :
    tdClippedVecFn φ M z = max (-M) (min M z.2.2.1) • featureVec φ z.2.1 := by rfl

theorem tdClippedVecFn_eq_tdVecFn {S U : Type*} {d : ℕ} (φ : Fin d → S → ℝ) {M : ℝ}
    {z : S × S × ℝ × U} (hz : |z.2.2.1| ≤ M) :
    tdClippedVecFn φ M z = tdVecFn φ z := by
  obtain ⟨h1, h2⟩ := abs_le.mp hz
  rw [tdClippedVecFn_apply, tdVecFn_apply, min_eq_right h2, max_eq_right h1]

theorem norm_tdClippedVecFn_le {S U : Type*} [MeasurableSpace S] {d : ℕ}
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ) {M : ℝ} (hM : 0 ≤ M)
    (z : S × S × ℝ × U) :
    ‖tdClippedVecFn φ M z‖ ≤ M * √(d : ℝ) := by
  rw [tdClippedVecFn_apply, norm_smul, Real.norm_eq_abs]
  have hcl : |max (-M) (min M z.2.2.1)| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  exact mul_le_mul hcl (norm_featureVec_le hφ z.2.1) (norm_nonneg _) hM

theorem spectralNorm_tdMatrixFn_le {S U : Type*} [MeasurableSpace S] {d : ℕ}
    {φ : Fin d → S → ℝ} (hφ : IsUnitBoundedBasis φ) (β : ℝ) (z : S × S × ℝ × U) :
    spectralNorm (tdMatrixFn φ β z) ≤ (1 + |β|) * (d : ℝ) := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(tdMatrixFn φ β z).toEuclideanLin v‖ ≤ (1 + |β|) * (d : ℝ) * ‖v‖
  rw [tdMatrixFn_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_outerProd, toEuclideanLin_outerProd]
  have hv0 := norm_featureVec_le hφ z.2.1
  have hv1 := norm_featureVec_le hφ z.1
  have h1 : ‖⟪featureVec φ z.2.1, v⟫ • featureVec φ z.2.1‖ ≤ (d : ℝ) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪featureVec φ z.2.1, v⟫| * ‖featureVec φ z.2.1‖
        ≤ (‖featureVec φ z.2.1‖ * ‖v‖) * ‖featureVec φ z.2.1‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ (√(d : ℝ) * ‖v‖) * √(d : ℝ) := by gcongr
      _ = (d : ℝ) * ‖v‖ := by
          rw [mul_assoc, mul_comm ‖v‖, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have h2 : ‖β • (⟪featureVec φ z.1, v⟫ • featureVec φ z.2.1)‖ ≤ |β| * (d : ℝ) * ‖v‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (abs_real_inner_le_norm _ _) hv0
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (abs_nonneg β)).trans ?_
    calc |β| * (‖featureVec φ z.1‖ * ‖v‖ * √(d : ℝ))
        ≤ |β| * (√(d : ℝ) * ‖v‖ * √(d : ℝ)) := by gcongr
      _ = |β| * ((d : ℝ) * ‖v‖) := by
          rw [mul_right_comm (√(d : ℝ)) ‖v‖ (√(d : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg d)]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- From Cesàro averaging of the joint trajectory `(S_{t+1}, S_t, C_t, U_t)` under `π` and
uniform trajectory cost bounds $|C_t(\omega)| \le M$, the stationary cost coordinate satisfies
$|C| \le M$ $\pi$-almost everywhere. -/
theorem ae_abs_cost_le_of_cesaro {Ω S U : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace U] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π]
    {A_fn : S × S × ℝ × U → Matrix (Fin d) (Fin d) ℝ}
    {b_fn : S × S × ℝ × U → EuclideanSpace ℝ (Fin d)}
    {sProc : ℕ → Ω → S} {cProc : ℕ → Ω → ℝ} {uProc : ℕ → Ω → U} {M : ℝ}
    (hErg : IsPoissonErgodic P ℱ π A_fn b_fn (jointProcess sProc cProc uProc))
    (hc_proc : ∀ t ω, |cProc t ω| ≤ M) :
    ∀ᵐ z ∂π, |z.2.2.1| ≤ M := by
  let S₀ : Set (S × S × ℝ × U) := {z | M < |z.2.2.1|}
  have hS₀ : MeasurableSet S₀ := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  let f : S × S × ℝ × U → ℝ := S₀.indicator 1
  have hf_m : Measurable f := measurable_const.indicator hS₀
  have hf_bdd : ∀ z, |f z| ≤ 1 := fun z ↦ by by_cases hz : z ∈ S₀ <;> simp [f, hz]
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hω⟩ := (hErg.ae_cesaro f hf_m ⟨1, hf_bdd⟩).exists
  have hzero : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      f (jointProcess sProc cProc uProc (t + 1) ω)) = fun _ ↦ 0 := funext fun N ↦ by
    have hsum0 : ∑ t ∈ Finset.range N,
        f (jointProcess sProc cProc uProc (t + 1) ω) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Set.indicator_of_notMem (by
        simp only [S₀, Set.mem_ofPred_eq, jointProcess_apply, not_lt]
        exact hc_proc (t + 1) ω) (1 : S × S × ℝ × U → ℝ)
    rw [hsum0, mul_zero]
  rw [hzero] at hω
  have hint0 : ∫ z, f z ∂π = 0 := tendsto_nhds_unique hω tendsto_const_nhds
  rw [show f = S₀.indicator (1 : S × S × ℝ × U → ℝ) from rfl,
    integral_indicator_one hS₀] at hint0
  have hS₀_eq : {a : S × S × ℝ × U | ¬|a.2.2.1| ≤ M} = S₀ := by ext z; simp [S₀, not_le]
  rw [ae_iff, hS₀_eq]
  change π S₀ = 0
  rw [← ENNReal.ofReal_toReal (measure_ne_top π S₀)]
  change ENNReal.ofReal (π.real S₀) = 0
  rw [hint0, ENNReal.ofReal_zero]

private lemma statMeanVec_tdClippedVecFn_eq {S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] {d : ℕ} {π : Measure (S × S × ℝ × U)} {φ : Fin d → S → ℝ}
    {M : ℝ} (hc_pi : ∀ᵐ z ∂π, |z.2.2.1| ≤ M) :
    statMeanVec π (tdClippedVecFn φ M) = statMeanVec π (tdVecFn φ) := by
  rw [statMeanVec_def, statMeanVec_def]
  exact integral_congr_ae (hc_pi.mono fun z hz ↦ tdClippedVecFn_eq_tdVecFn φ hz)

private lemma linearSAIter_tdClippedVecFn_eq_tdZeroIter {Ω S U : Type*} {d : ℕ}
    (φ : Fin d → S → ℝ) (β : ℝ) (αSeq : ℕ → ℝ) (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (sProc : ℕ → Ω → S) (cProc : ℕ → Ω → ℝ) (uProc : ℕ → Ω → U) {M : ℝ}
    (hc_proc : ∀ t ω, |cProc t ω| ≤ M) :
    linearSAIter (tdMatrixFn φ β) (tdClippedVecFn φ M) αSeq θ₀
      (jointProcess sProc cProc uProc) = tdZeroIter φ β αSeq θ₀ sProc cProc := by
  rw [tdZeroIter_eq_linearSAIter (uProc := uProc)]
  funext t ω; induction t with
  | zero => simp only [linearSAIter_zero]
  | succ k ih =>
    rw [linearSAIter_succ, linearSAIter_succ, ih]
    have hclip : tdClippedVecFn φ M (jointProcess sProc cProc uProc k ω) =
        tdVecFn φ (jointProcess sProc cProc uProc k ω) :=
      tdClippedVecFn_eq_tdVecFn φ (by simpa [jointProcess_apply] using hc_proc k ω)
    rw [hclip]

/-- **Theorem 1 (`\label{main_thm}`)**: Under `IsPoissonErgodic` on the joint process
`(S_{t+1}, S_t, C_t, U_t)` (with uniformly bounded trajectories $|C_t(\omega)| \le M$ ensuring
non-vacuous uniform boundedness of `tdClippedVecFn φ M`), `IsBasisL2Independent`,
`IsStationaryPolicyConsistent`, $0 \le \beta < 1$, and nonincreasing Robbins–Monro step sizes,
the TD(0) recursion `tdZeroIter` converges $P$-almost surely to the unique parameter $\theta^*$
whose linear approximation $\theta^{*\intercal}\Phi$ is the fixed point of $\Pi T^\gamma$. -/
theorem main_thm {Ω S U : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] [MeasurableSpace U] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure (S × S × ℝ × U)} [IsProbabilityMeasure π]
    {γ : Kernel S U} [IsMarkovKernel γ] {φ : Fin d → S → ℝ}
    (hφ : IsUnitBoundedBasis φ) (hind : IsBasisL2Independent (statStateMarginal π) φ)
    (hcons : IsStationaryPolicyConsistent π γ)
    {β M : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {αSeq : ℕ → ℝ} (hα : IsDecreasingRobbinsMonro αSeq)
    {θ₀ : Ω → EuclideanSpace ℝ (Fin d)} (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀)
    {sProc : ℕ → Ω → S} {cProc : ℕ → Ω → ℝ} {uProc : ℕ → Ω → U}
    (hc_proc : ∀ t ω, |cProc t ω| ≤ M)
    (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (jointProcess sProc cProc uProc t))
    (hErg : IsPoissonErgodic P ℱ π (tdMatrixFn φ β) (tdClippedVecFn φ M)
      (jointProcess sProc cProc uProc)) :
    ∃! θStar : EuclideanSpace ℝ (Fin d),
      projectedPolicyBellmanLp hφ hcons ⟨M, ae_abs_cost_le_of_cesaro hErg hc_proc⟩ β
        (featureToLp (statStateMarginal π) hφ θStar) =
          featureToLp (statStateMarginal π) hφ θStar ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ tdZeroIter φ β αSeq θ₀ sProc cProc t ω)
        atTop (𝓝 θStar) := by
  have hc_pi : ∀ᵐ z ∂π, |z.2.2.1| ≤ M := ae_abs_cost_le_of_cesaro hErg hc_proc
  have hc_bdd : ∃ M' : ℝ, ∀ᵐ z ∂π, |z.2.2.1| ≤ M' := ⟨M, hc_pi⟩
  obtain ⟨θStar, hfix, huniq⟩ := existsUnique_tdFixedPointParam hφ hind hcons hc_bdd hβ₀ hβ₁
  have hA : IsCoerciveMatrix (statMeanMatrix π (tdMatrixFn φ β)) :=
    isCoerciveMatrix_tdMeanMatrix hφ hind hcons hc_bdd hβ₀ hβ₁
  have hθStar : (statMeanMatrix π (tdMatrixFn φ β)).toEuclideanLin θStar =
      statMeanVec π (tdClippedVecFn φ M) := by
    rw [statMeanVec_tdClippedVecFn_eq hc_pi]
    exact (tdMeanMatrix_mul_eq_tdMeanVec_iff hφ hcons hc_bdd β θStar).mpr hfix
  have hconv := key_prop_at hErg hZ_meas hθ₀_meas hα hA hθStar
  rw [linearSAIter_tdClippedVecFn_eq_tdZeroIter φ β αSeq θ₀ sProc cProc uProc hc_proc] at hconv
  exact ⟨θStar, ⟨hfix, hconv⟩, fun θ' ⟨hfix', _⟩ ↦ huniq θ' hfix'⟩

end PolicyEvaluationMainTheorem

end Papers.arxiv_2601_00151
