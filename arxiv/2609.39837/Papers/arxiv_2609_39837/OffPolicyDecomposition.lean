module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39837.ExactTDPMD
public import Papers.arxiv_2609_39837.OffPolicyBias

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Off-Policy Value-Gap Reduction, Critic Propagation, Five-Term Decomposition, and Drift Bounds

Noise-free behavior-weighted exact TD--PMD corollary,
weighted value-gap reduction, critic propagation
operator and contraction, five-term signed critic error decomposition, and true-$Q$ / policy
drift bounds for Chen, Li, Sun, and Wei
(`arXiv:2609.39837v1`).

## Main declarations

- Behavior-weighted exact benchmark: `isDiagWeight_behaviorWeight`,
  `diagWeightMin_behaviorWeight`, `diagWeightMax_behaviorWeight`,
  `behavior_weighted_exact_value_gap`.
- Weighted value-gap reduction: `optDiscountedVisitation`, `signedCriticError`,
  `stochSignedCriticError`, `uniform_stochCritic_error_norm_le`, `one_step_weighted_value_gap`,
  `integrable_stochSignedCriticError`, `weighted_value_gap_reduction`.
- Critic propagation & contraction: `abs_dotProduct_le_l1VecNorm_mul_norm`,
  `dotProduct_transpose_mulVec`, `stateSelectVec`, `dotProduct_stateSelectVec`,
  `stateSelectVec_add`, `l1VecNorm_stateSelectVec_eq`, `l1VecNorm_stateSelectVec_le_two`,
  `criticContraction`, `criticContraction_nonneg`, `criticContraction_lt_one`,
  `sum_pow_criticContraction_le`, `sum_Icc_pow_criticContraction_le`,
  `sum_Icc_rev_pow_criticContraction_le`, `criticPropOp`, `criticPropOp_nonneg`,
  `criticPropOp_mulVec_ones`, `norm_criticPropOp_mulVec_le`, `norm_pow_criticPropOp_mulVec_le`,
  `critic_error_propagation`.
- Five-term decomposition: `termB`, `termC`, `termD`, `termE`, `termF`,
  `termB_self_eq_signedCriticError`, `termB_succ_eq`, `five_term_pathwise_decomposition`,
  `integrable_termB`, `integrable_termC`, `integrable_termD`, `integrable_termE`,
  `integrable_termF`, `five_term_expectation_bound`.
- Drift bounds: `abs_termC_le`, `sum_abs_termC_le`, `abs_termD_le`, `sum_abs_termD_le`.

## Source correspondence

Corresponds to `off-policy-TD-PMD.tex` and `appendix.tex` §B.3
(, ,
, ,
, ,
, --,
, ,
).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Noise-Free Behavior-Weighted Exact TD--PMD (`cor:behavior-weighted-exact`) -/

section BehaviorWeightedExact
variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]

/-- For $0 < \alpha$ with $\alpha \overline{\sigma}_b \le 1$, the stationary behavior weight
$w(s, a) = \alpha \sigma^{\pi_b}(s, a)$ satisfies `IsDiagWeight`. -/
theorem isDiagWeight_behaviorWeight (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {α : ℝ} (hα : 0 < α)
    (hα_max : α * behaviorSigmaMax P π_b hErg ≤ 1) :
    IsDiagWeight (fun sa ↦ α * behaviorStatSA P π_b hErg sa) :=
  isDiagWeight_iff.mpr fun sa ↦ ⟨mul_pos hα (behaviorStatSA_pos P π_b hErg sa),
    (mul_le_mul_of_nonneg_left (le_behaviorSigmaMax P π_b hErg sa) hα.le).trans hα_max⟩

/-- Minimum coordinate weight $\underline{w} = \alpha \widetilde{\sigma}_b$ for
$W = \alpha \Sigma_b$. -/
theorem diagWeightMin_behaviorWeight (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {α : ℝ} (hα : 0 ≤ α) :
    diagWeightMin (fun sa ↦ α * behaviorStatSA P π_b hErg sa) =
      α * behaviorSigmaMin P π_b hErg := by
  refine le_antisymm ?_ (by
    rw [diagWeightMin_def, Finset.le_inf'_iff]
    exact fun sa _ ↦ mul_le_mul_of_nonneg_left (behaviorSigmaMin_le P π_b hErg sa) hα)
  obtain ⟨sa, -, hsa⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (behaviorStatSA P π_b hErg)
  rw [behaviorSigmaMin_def, hsa]
  exact diagWeightMin_le (fun x ↦ α * behaviorStatSA P π_b hErg x) sa

/-- Maximum coordinate weight $\overline{w} = \alpha \overline{\sigma}_b$ for
$W = \alpha \Sigma_b$. -/
theorem diagWeightMax_behaviorWeight (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {α : ℝ} (hα : 0 ≤ α) :
    diagWeightMax (fun sa ↦ α * behaviorStatSA P π_b hErg sa) =
      α * behaviorSigmaMax P π_b hErg := by
  refine le_antisymm (by
    rw [diagWeightMax_def, Finset.sup'_le_iff]
    exact fun sa _ ↦ mul_le_mul_of_nonneg_left (le_behaviorSigmaMax P π_b hErg sa) hα) ?_
  obtain ⟨sa, -, hsa⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (behaviorStatSA P π_b hErg)
  rw [behaviorSigmaMax_def, hsa]
  exact le_diagWeightMax (fun x ↦ α * behaviorStatSA P π_b hErg x) sa

/-- **Noise-free behavior-weighted value convergence**:
exact diagonal TD--PMD with $W = \alpha \Sigma_b$ achieves linear value convergence at the
optimal stationary distribution $\nu^*$. -/
theorem behavior_weighted_exact_value_gap (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) {α : ℝ} (hα : 0 < α)
    (hα_max : α * behaviorSigmaMax P π_b hErg ≤ 1) {νStar : PMF S}
    (hνStar : IsStationaryMeasure (stateTransitionMatrix P (regOptPolicy P r hh hτ hγ₀ hγ₁))
      νStar.toProbDist)
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η)
      (fun sa ↦ α * behaviorStatSA P π_b hErg sa) QSeq πSeq) (k : ℕ) :
    0 ≤ regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) νStar -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) νStar ∧
      regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) νStar -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) νStar ≤
        diagIteratedConst P r h τ γ η γ (fun sa ↦ α * behaviorStatSA P π_b hErg sa) νStar
          (regOptPolicy P r hh hτ hγ₀ hγ₁) (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq k :=
  value_gap_le_diagIteratedConst_stationary P r hh hτ hγ₀ hγ₁ hη
    (isDiagWeight_behaviorWeight P π_b hErg hα hα_max) hνStar hInit halg k

end BehaviorWeightedExact

/-! ### 2. Weighted Value-Gap Reduction (`lem:weighted-value-gap-reduction`) -/

section WeightedValueGapReduction
variable {S A : Type*} [Fintype A]

/-- Signed critic error $\langle \pi^*(\cdot \mid s) - \pi(\cdot \mid s),
Q^\pi(s, \cdot) - Q(s, \cdot) \rangle$. -/
def signedCriticError (πStar π : S → PMF A) (Qπ Q : S × A → ℝ) (s : S) : ℝ :=
  ∑ a : A, ((πStar s a).toReal - (π s a).toReal) * (Qπ (s, a) - Q (s, a))

lemma signedCriticError_def (πStar π : S → PMF A) (Qπ Q : S × A → ℝ) :
    signedCriticError πStar π Qπ Q = fun s ↦
      ∑ a : A, ((πStar s a).toReal - (π s a).toReal) * (Qπ (s, a) - Q (s, a)) := by
  unfold signedCriticError; rfl

@[simp, grind =] lemma signedCriticError_apply (πStar π : S → PMF A) (Qπ Q : S × A → ℝ) (s : S) :
    signedCriticError πStar π Qπ Q s =
      ∑ a : A, ((πStar s a).toReal - (π s a).toReal) * (Qπ (s, a) - Q (s, a)) := by
  unfold signedCriticError; rfl

section WithFintypeS
variable [Fintype S] [Nonempty A]

/-- Discounted state-visitation distribution $d_\mu^* := d_\mu^{\pi_\tau^*}$ as a `PMF S`. -/
def optDiscountedVisitation (P : S → A → PMF S) (r : S → A → ℝ) {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) : PMF S :=
  (isProbDist_discountedVisitation P hγ₀ hγ₁ μ (regOptPolicy P r hh hτ hγ₀ hγ₁)).toPMF

lemma optDiscountedVisitation_def (P : S → A → PMF S) (r : S → A → ℝ) {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : PMF S) :
    optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ =
      (isProbDist_discountedVisitation P hγ₀ hγ₁ μ (regOptPolicy P r hh hτ hγ₀ hγ₁)).toPMF := by
  unfold optDiscountedVisitation; rfl

@[simp, grind =] lemma optDiscountedVisitation_toReal_apply (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (μ : PMF S) (s : S) :
    (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ s).toReal =
      discountedVisitation P hγ₀ hγ₁ μ (regOptPolicy P r hh hτ hγ₀ hγ₁) s := by
  rw [optDiscountedVisitation_def, IsProbDist.toReal_toPMF_apply]

/-- Stochastic signed critic error $B_k^{(k)}(s)$ along the Algorithm 2 iterates. -/
def stochSignedCriticError (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)
    (k : ℕ) (ω : BehaviorPath A S) (s : S) : ℝ :=
  signedCriticError (regOptPolicy P r hh hτ hγ₀ hγ₁)
    (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω)
    (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω))
    (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) s

lemma stochSignedCriticError_def (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)
    (k : ℕ) (ω : BehaviorPath A S) :
    stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω =
      signedCriticError (regOptPolicy P r hh hτ hγ₀ hγ₁)
        (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω)
        (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω))
        (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) := by
  unfold stochSignedCriticError; rfl

@[simp, grind =] lemma stochSignedCriticError_apply (P : S → A → PMF S) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)
    (k : ℕ) (ω : BehaviorPath A S) (s : S) :
    stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s =
      signedCriticError (regOptPolicy P r hh hτ hγ₀ hγ₁)
        (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω)
        (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω))
        (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) s := by
  unfold stochSignedCriticError; rfl

/-- Uniform critic error bound $\|Q_\tau^k - Q_\tau^{\pi_k}\|_\infty \le
\frac{2(1 + \tau\gamma H_h)}{1 - \gamma}$. -/
theorem uniform_stochCritic_error_norm_le {P : S → A → PMF S} {r : S → A → ℝ}
    {h : (A → ℝ) → EReal} (hr : IsNormalizedReward r) (hh : IsSimplexMirror h)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A)
    {η : ℝ} (hη : 0 < η) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ}
    (hB : IsOffPolicyBatchParams B c α) (k : ℕ) (ω : BehaviorPath A S) :
    ‖stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω -
        regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω)‖ ≤
      2 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hH := hh.mirrorBound_nonneg
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun sa ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h1 := stochCritic_abs_le (P := P) hr hh hτ hγ₀ hγ₁ π₀ hη hB k ω sa
  have h2 := abs_regPolicyQValue_le (P := P) hr hh hτ hγ₀ hγ₁
    (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω) sa
  exact (abs_sub _ _).trans <| (add_le_add h1 h2).trans_eq (by ring)

private lemma young_l1_linf {a b lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    a * b - lam / (2 * η) * a ^ 2 ≤ η / (2 * lam) * b ^ 2 := by
  have hsq : 0 ≤ (lam * a - η * b) ^ 2 / (2 * η * lam) := by positivity
  have hid : (lam * a - η * b) ^ 2 / (2 * η * lam) =
      lam / (2 * η) * a ^ 2 - a * b + η / (2 * lam) * b ^ 2 := by
    field_simp [hlam.ne', hη.ne']; ring
  linarith

/-- Pathwise one-step weighted value-gap inequality. -/
theorem one_step_weighted_value_gap (P : S → A → PMF S) (r : S → A → ℝ) {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {lam : ℝ} (hsc : IsSimplexStrongConvex h lam)
    {π₀ : S → PMF A} (hπ₀ : IsPolicyInteriorDom h π₀) {τ γ : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {η : ℝ} (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)
    (μ : PMF S) (k : ℕ) (ω : BehaviorPath A S) :
    regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) μ -
        regPolicyDistValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω) μ ≤
      (bregmanDistDiv h (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω)
          (regOptPolicy P r hh hτ hγ₀ hγ₁) (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ) -
        (pmdContraction η τ)⁻¹ *
          bregmanDistDiv h (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω)
            (regOptPolicy P r hh hτ hγ₀ hγ₁) (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ)) /
        (η * (1 - γ)) +
      (regPolicyDistValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω)
          (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ) -
        regPolicyDistValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω)
          (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ)) / (1 - γ) +
      η / (2 * lam * (1 - γ) ^ 2) *
        ‖stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω -
          regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω)‖ ^ 2 +
      (∑ s : S, (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ s).toReal *
        stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s) / (1 - γ) := by
  let πStar := regOptPolicy P r hh hτ hγ₀ hγ₁
  let dStar := optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ
  let π_k := stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω
  let π' := stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω
  let Q_k := stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω
  let Qπ := regPolicyQValue P r h τ hγ₀ hγ₁ π_k; let E : ℝ := ‖Q_k - Qπ‖
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hπ_k : IsPolicyInteriorDom h π_k :=
    isPolicyInteriorDom_stochPolicy (P := P) (r := r) (γ := γ) hh hτ hπ₀ hη B c α k ω
  have hπ' : IsPolicyInteriorDom h π' :=
    isPolicyInteriorDom_stochPolicy (P := P) (r := r) (γ := γ) hh hτ hπ₀ hη B c α (k + 1) ω
  have hstep : ∀ s, IsPMDStep h Q_k τ η π_k π' s :=
    isPMDStep_stochPolicy P r h hh τ γ hτ π₀ η hη B c α k ω
  have hlin_err (s : S) : ∑ a : A, ((π' s a).toReal - (π_k s a).toReal) *
        (Q_k (s, a) - Qπ (s, a)) ≤ l1VecNorm ((π' s).toProbDist - (π_k s).toProbDist) * E :=
    (le_abs_self _).trans <|
      (abs_sum_sub_mul_le_l1VecNorm_mul_norm (π' s).toProbDist (π_k s).toProbDist
        (fun a ↦ Q_k (s, a) - Qπ (s, a))).trans <|
      mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ by
        simpa only [Pi.sub_apply] using norm_le_pi_norm (G := fun _ ↦ ℝ) (Q_k - Qπ) (s, a))
        (l1VecNorm_nonneg _)
  have hsc_step (s : S) : lam / (2 * η) * l1VecNorm ((π' s).toProbDist - (π_k s).toProbDist) ^ 2 ≤
      η⁻¹ * bregmanStateDiv h π_k π' s :=
    (mul_le_mul_of_nonneg_left (bregmanStateDiv_ge_of_isSimplexStrongConvex hsc hh hπ_k π' s)
      (inv_nonneg.mpr hη.le)).trans_eq' (by field_simp [hη.ne'])
  have hthree_star (s : S) : (∑ a : A, ((πStar s a).toReal - (π_k s a).toReal) * Q_k (s, a)) -
        τ * (regPolicyVal h πStar s - regPolicyVal h π_k s) ≤
      (bregmanStateDiv h π_k πStar s - (pmdContraction η τ)⁻¹ * bregmanStateDiv h π' πStar s) / η +
        η / (2 * lam) * E ^ 2 +
        ((∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Qπ (s, a)) -
          τ * (regPolicyVal h π' s - regPolicyVal h π_k s)) := by
    have h3 := (hstep s).three_point_policy_le hh hτ hη hπ_k πStar
    have hsplit : ∑ a : A, ((πStar s a).toReal - (π_k s a).toReal) * Q_k (s, a) =
        -(∑ a : A, ((π' s a).toReal - (πStar s a).toReal) * Q_k (s, a)) +
          (∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * (Q_k (s, a) - Qπ (s, a))) +
          (∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Qπ (s, a)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hy := young_l1_linf (a := l1VecNorm ((π' s).toProbDist - (π_k s).toProbDist)) (b := E)
      hlam hη
    rw [inv_pmdContraction, div_eq_inv_mul, hsplit]
    have h3' : η⁻¹ * (bregmanStateDiv h π_k π' s + (1 + η * τ) * bregmanStateDiv h π' πStar s -
        bregmanStateDiv h π_k πStar s) = η⁻¹ * bregmanStateDiv h π_k π' s -
        η⁻¹ * (bregmanStateDiv h π_k πStar s - (1 + η * τ) * bregmanStateDiv h π' πStar s) := by
      ring
    linarith [h3, h3', hlin_err s, hsc_step s, hy]
  have hshift_nn (s : S) : 0 ≤ (∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Qπ (s, a)) -
      τ * (regPolicyVal h π' s - regPolicyVal h π_k s) + η / (2 * lam) * E ^ 2 := by
    have h3 := (hstep s).three_point_policy_le hh hτ hη hπ_k π_k
    rw [bregmanStateDiv_self, sub_zero, mul_add] at h3
    have hD2 : 0 ≤ η⁻¹ * ((1 + η * τ) * bregmanStateDiv h π' π_k s) :=
      mul_nonneg (inv_nonneg.mpr hη.le)
        (mul_nonneg (by positivity) (bregmanStateDiv_nonneg hh hπ' π_k s))
    have hsplit : ∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Q_k (s, a) =
        (∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Qπ (s, a)) +
          (∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * (Q_k (s, a) - Qπ (s, a))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hy := young_l1_linf (a := l1VecNorm ((π' s).toProbDist - (π_k s).toProbDist)) (b := E)
      hlam hη
    rw [hsplit] at h3; linarith [h3, hD2, hlin_err s, hsc_step s, hy]
  have htransfer : ∑ s : S, (dStar s).toReal *
        ((∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Qπ (s, a)) -
          τ * (regPolicyVal h π' s - regPolicyVal h π_k s)) ≤
      (regPolicyDistValue P r h τ hγ₀ hγ₁ π' dStar - regPolicyDistValue P r h τ hγ₀ hγ₁ π_k dStar) +
      γ * η / (2 * lam * (1 - γ)) * E ^ 2 := by
    let g : S → ℝ := fun s ↦ (∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Qπ (s, a)) -
      τ * (regPolicyVal h π' s - regPolicyVal h π_k s)
    have hle : (1 - γ) * ∑ s : S, (dStar s).toReal * (g s + η / (2 * lam) * E ^ 2) ≤
        ∑ s : S, discountedVisitation P hγ₀ hγ₁ dStar π' s * (g s + η / (2 * lam) * E ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (discountedVisitation_ge_one_sub_mul P hγ₀ hγ₁ dStar π' s)
        (hshift_nn s)
    have hdiv := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1γ.le)
    rw [← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul] at hdiv
    have hlhs : ∑ s : S, (dStar s).toReal * (g s + η / (2 * lam) * E ^ 2) =
        (∑ s : S, (dStar s).toReal * g s) + η / (2 * lam) * E ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hrhs : (1 - γ)⁻¹ * ∑ s : S, discountedVisitation P hγ₀ hγ₁ dStar π' s *
          (g s + η / (2 * lam) * E ^ 2) =
        (regPolicyDistValue P r h τ hγ₀ hγ₁ π' dStar -
          regPolicyDistValue P r h τ hγ₀ hγ₁ π_k dStar) +
        (1 - γ)⁻¹ * (η / (2 * lam) * E ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        discountedVisitation_sum_eq_one, one_mul, mul_add]
      rw [← performance_difference_eq_q P r h τ hγ₀ hγ₁ π' π_k dStar]
    rw [hlhs, hrhs] at hdiv
    have hcoef : (1 - γ)⁻¹ * (η / (2 * lam) * E ^ 2) - η / (2 * lam) * E ^ 2 =
        γ * η / (2 * lam * (1 - γ)) * E ^ 2 := by field_simp [h1γ.ne', hlam.ne']; ring
    linarith
  have hpdl : regPolicyDistValue P r h τ hγ₀ hγ₁ πStar μ -
        regPolicyDistValue P r h τ hγ₀ hγ₁ π_k μ =
      (1 - γ)⁻¹ * ∑ s : S, (dStar s).toReal *
        (((∑ a : A, ((πStar s a).toReal - (π_k s a).toReal) * Q_k (s, a)) -
          τ * (regPolicyVal h πStar s - regPolicyVal h π_k s)) +
        stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s) := by
    rw [performance_difference_eq_q P r h τ hγ₀ hγ₁ πStar π_k μ]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← optDiscountedVisitation_toReal_apply P r hh hτ hγ₀ hγ₁ μ s]; congr 1
    rw [stochSignedCriticError_apply, signedCriticError_apply]
    have hadd : ∑ a : A, ((πStar s a).toReal - (π_k s a).toReal) * Qπ (s, a) =
        (∑ a : A, ((πStar s a).toReal - (π_k s a).toReal) * Q_k (s, a)) +
          ∑ a : A, ((πStar s a).toReal - (π_k s a).toReal) * (Qπ (s, a) - Q_k (s, a)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hadd]; ring
  have hsum_three : ∑ s : S, (dStar s).toReal *
        ((∑ a : A, ((πStar s a).toReal - (π_k s a).toReal) * Q_k (s, a)) -
          τ * (regPolicyVal h πStar s - regPolicyVal h π_k s)) ≤
      (bregmanDistDiv h π_k πStar dStar -
        (pmdContraction η τ)⁻¹ * bregmanDistDiv h π' πStar dStar) / η +
      η / (2 * lam) * E ^ 2 +
      ∑ s : S, (dStar s).toReal * ((∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Qπ (s, a)) -
        τ * (regPolicyVal h π' s - regPolicyVal h π_k s)) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun s _ ↦
      mul_le_mul_of_nonneg_left (hthree_star s) (ENNReal.toReal_nonneg (a := dStar s))).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
      mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, bregmanDistDiv_apply]
    congr 2; congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpdl]
  have hcomb : ∑ s : S, (dStar s).toReal *
        (((∑ a : A, ((πStar s a).toReal - (π_k s a).toReal) * Q_k (s, a)) -
          τ * (regPolicyVal h πStar s - regPolicyVal h π_k s)) +
        stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s) ≤
      (bregmanDistDiv h π_k πStar dStar -
        (pmdContraction η τ)⁻¹ * bregmanDistDiv h π' πStar dStar) / η +
      (regPolicyDistValue P r h τ hγ₀ hγ₁ π' dStar - regPolicyDistValue P r h τ hγ₀ hγ₁ π_k dStar) +
      η / (2 * lam * (1 - γ)) * E ^ 2 +
      ∑ s : S, (dStar s).toReal *
        stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hcoef : η / (2 * lam) * E ^ 2 + γ * η / (2 * lam * (1 - γ)) * E ^ 2 =
        η / (2 * lam * (1 - γ)) * E ^ 2 := by field_simp [h1γ.ne', hlam.ne']; ring
    linarith [hsum_three, htransfer, hcoef]
  exact (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr h1γ.le)).trans_eq
    (by field_simp [h1γ.ne', hη.ne', hlam.ne']; ring)

private lemma weighted_sum_sub_le {r M : ℝ} (hr : 1 ≤ r) {v : ℕ → ℝ}
    (hv₀ : ∀ k, 0 ≤ v k) (hvM : ∀ k, v k ≤ M) {K : ℕ} (hK : 0 < K) :
    ∑ k ∈ Finset.range K, r ^ k * (v k - v (k + 1)) ≤ r ^ (K - 1) * M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hK; rw [Nat.add_sub_cancel]
  have hid : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), r ^ k * (v k - v (k + 1)) +
      r ^ n * v (n + 1) = v 0 + ∑ k ∈ Finset.range n, (r ^ (k + 1) - r ^ k) * v (k + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ (fun k ↦ r ^ k * (v k - v (k + 1))) (n + 1),
        Finset.sum_range_succ (fun k ↦ (r ^ (k + 1) - r ^ k) * v (k + 1)) n]
      linarith
  have h1 : ∑ k ∈ Finset.range m, (r ^ (k + 1) - r ^ k) * v (k + 1) ≤
      ∑ k ∈ Finset.range m, (r ^ (k + 1) - r ^ k) * M :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hvM (k + 1))
      (by rw [pow_succ]; nlinarith [pow_nonneg (zero_le_one.trans hr) k])
  rw [← Finset.sum_mul, Finset.sum_range_sub (fun k ↦ r ^ k) m, pow_zero] at h1
  linarith [hid m, hvM 0, mul_nonneg (pow_nonneg (zero_le_one.trans hr) m) (hv₀ (m + 1))]

/-- Integrability of `stochSignedCriticError k · s` under any finite measure on path space. -/
theorem integrable_stochSignedCriticError (μm : Measure (BehaviorPath A S)) [IsFiniteMeasure μm]
    (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal) (hh : IsSimplexMirror h)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η)
    (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ) (k : ℕ) (s : S) :
    Integrable (fun ω ↦ stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s) μm :=
  let ⟨FQ, hFQ⟩ := stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  let ⟨Fπ, hFπ⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
  integrable_of_factors_prefix μm (batchOffset B k)
    ⟨fun w ↦ signedCriticError (regOptPolicy P r hh hτ hγ₀ hγ₁) (Fπ w)
        (regPolicyQValue P r h τ hγ₀ hγ₁ (Fπ w)) (FQ w) s,
      fun ω ↦ by rw [stochSignedCriticError_apply, hFQ ω, hFπ ω]⟩

/-- **Weighted value-gap reduction**: reduces the expected value gap at the
exponentially weighted output index $\widehat{K}$ to initial Bregman divergence, policy-variation
error, and weighted expected signed critic errors. -/
theorem weighted_value_gap_reduction {P : S → A → PMF S} {π_b : S → PMF A} (s₀ : S)
    {r : S → A → ℝ} (hr : IsNormalizedReward r) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {lam : ℝ} (hsc : IsSimplexStrongConvex h lam) {π₀ : S → PMF A}
    (hπ₀ : IsPolicyInteriorDom h π₀) {τ γ : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {η : ℝ} (hη : 0 < η) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ}
    (hB : IsOffPolicyBatchParams B c α) (μ : PMF S) {K : ℕ} (hK : 0 < K) :
    ∫ p : BehaviorPath A S × Fin K,
        (regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ.le hγ₀ hγ₁) μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁
            (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α p.2.1 p.1) μ)
        ∂(offPolicyProdMeasure P π_b s₀ K hK hη hτ) ≤
      τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) /
          ((1 - γ) * ((pmdContraction η τ)⁻¹ ^ K - 1)) +
        2 * ((pmdContraction η τ)⁻¹ - 1) * (pmdContraction η τ)⁻¹ ^ (K - 1) *
          (1 + τ * simplexMirrorBound h) / ((1 - γ) ^ 2 * ((pmdContraction η τ)⁻¹ ^ K - 1)) +
        2 * η * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4) +
        (((pmdContraction η τ)⁻¹ - 1) / ((1 - γ) * ((pmdContraction η τ)⁻¹ ^ K - 1))) *
          ∑ k ∈ Finset.range K, (pmdContraction η τ)⁻¹ ^ k *
            ∫ ω, (∑ s : S, (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ s).toReal *
              stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s)
              ∂(behaviorPathMeasure P π_b s₀) := by
  let μp := behaviorPathMeasure P π_b s₀
  let πStar := regOptPolicy P r hh hτ.le hγ₀ hγ₁
  let dStar := optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ
  let rInv := (pmdContraction η τ)⁻¹
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hH := hh.mirrorBound_nonneg
  have hrInv_gt : 1 < rInv := by dsimp only [rInv]; rw [inv_pmdContraction]; nlinarith
  have hrInv_sub : rInv - 1 = η * τ := inv_pmdContraction_sub_one η τ
  have hrInv_sub_pos : 0 < rInv - 1 := sub_pos.mpr hrInv_gt
  have hrInvK_sub_pos : 0 < rInv ^ K - 1 := sub_pos.mpr (one_lt_pow₀ hrInv_gt hK.ne')
  have hgap_int (k : ℕ) : Integrable (fun ω ↦ regPolicyDistValue P r h τ hγ₀ hγ₁ πStar μ -
      regPolicyDistValue P r h τ hγ₀ hγ₁
        (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) μ) μp :=
    let ⟨Fπ, hFπ⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ.le π₀ η hη B c α k
    integrable_of_factors_prefix μp (batchOffset B k)
      ⟨fun w ↦ regPolicyDistValue P r h τ hγ₀ hγ₁ πStar μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (Fπ w) μ, fun ω ↦ by dsimp only; rw [hFπ ω]⟩
  have hB_int (k : ℕ) : Integrable (fun ω ↦ ∑ s : S, (dStar s).toReal *
      stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s) μp :=
    integrable_finsetSum Finset.univ fun s _ ↦
      (integrable_stochSignedCriticError μp P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k s).const_mul _
  let C : ℝ := bregmanDistDiv h π₀ πStar dStar / (η * (1 - γ)) +
    rInv ^ (K - 1) * (2 * (1 + τ * simplexMirrorBound h) / (1 - γ)) / (1 - γ) +
    ((rInv ^ K - 1) / (rInv - 1)) *
      (2 * η * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4))
  have hpath (ω : BehaviorPath A S) :
      ∑ k ∈ Finset.range K, rInv ^ k * (regPolicyDistValue P r h τ hγ₀ hγ₁ πStar μ -
        regPolicyDistValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) μ) ≤
      C + (1 - γ)⁻¹ * ∑ k ∈ Finset.range K, rInv ^ k * ∑ s : S, (dStar s).toReal *
        stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s := by
    have hstep_sum := Finset.sum_le_sum (s := Finset.range K) fun k _ ↦
      mul_le_mul_of_nonneg_left
        (one_step_weighted_value_gap P r hh hsc hπ₀ hτ.le hγ₀ hγ₁ hη B c α μ k ω)
        (pow_nonneg (zero_le_one.trans hrInv_gt.le) k)
    simp_rw [mul_add, Finset.sum_add_distrib] at hstep_sum
    have h1 : ∑ k ∈ Finset.range K, rInv ^ k *
          ((bregmanDistDiv h (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) πStar dStar -
            rInv * bregmanDistDiv h (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω)
              πStar dStar) / (η * (1 - γ))) ≤ bregmanDistDiv h π₀ πStar dStar / (η * (1 - γ)) := by
      simp_rw [mul_div_assoc', ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hterm (k : ℕ) : rInv ^ k *
          (bregmanDistDiv h (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) πStar dStar -
            rInv * bregmanDistDiv h (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω)
              πStar dStar) =
          rInv ^ k * bregmanDistDiv h (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω)
            πStar dStar - rInv ^ (k + 1) * bregmanDistDiv h
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω) πStar dStar := by
        rw [pow_succ']; ring
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_range_sub']
      simp only [pow_zero, one_mul, stochPolicy_zero]
      have hDK := bregmanDistDiv_nonneg hh
        (isPolicyInteriorDom_stochPolicy (P := P) (r := r) (γ := γ) hh hτ.le hπ₀ hη B c α K ω)
        πStar dStar
      nlinarith [pow_nonneg (zero_le_one.trans hrInv_gt.le) K]
    have h2 : ∑ k ∈ Finset.range K, rInv ^ k *
          ((regPolicyDistValue P r h τ hγ₀ hγ₁
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω) dStar -
            regPolicyDistValue P r h τ hγ₀ hγ₁
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) dStar) / (1 - γ)) ≤
        rInv ^ (K - 1) * (2 * (1 + τ * simplexMirrorBound h) / (1 - γ)) / (1 - γ) := by
      simp_rw [mul_div_assoc', ← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ h1γ.le
      let v : ℕ → ℝ := fun k ↦ regPolicyDistValue P r h τ hγ₀ hγ₁ πStar dStar -
        regPolicyDistValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) dStar
      have hv₀ (k : ℕ) : 0 ≤ v k := by
        dsimp only [v]; rw [regPolicyDistValue_regOptPolicy, regPolicyDistValue_apply,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_nonneg fun s _ ↦ by
          rw [← mul_sub]; exact mul_nonneg ENNReal.toReal_nonneg
            (sub_nonneg.mpr (regPolicyValue_le_regOptValue P r hh hτ.le hγ₀ hγ₁ _ s))
      have hvM (k : ℕ) : v k ≤ 2 * (1 + τ * simplexMirrorBound h) / (1 - γ) := by
        dsimp only [v]; rw [regPolicyDistValue_regOptPolicy, regPolicyDistValue_apply,
          ← Finset.sum_sub_distrib]
        calc ∑ s : S, ((dStar s).toReal * regOptValue P r hh hτ.le hγ₀ hγ₁ s -
              (dStar s).toReal * regPolicyValue P r h τ hγ₀ hγ₁
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) s)
            = ∑ s : S, (dStar s).toReal * (regOptValue P r hh hτ.le hγ₀ hγ₁ s -
                regPolicyValue P r h τ hγ₀ hγ₁
                  (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) s) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ s : S, (dStar s).toReal * (2 * (1 + τ * simplexMirrorBound h) / (1 - γ)) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans <|
                (abs_sub _ _).trans <| (add_le_add
                  (abs_regOptValue_le (P := P) hr hh hτ.le hγ₀ hγ₁ s)
                  (abs_regPolicyValue_le (P := P) hr hh hτ.le hγ₀ hγ₁ _ s)).trans_eq (by ring))
                ENNReal.toReal_nonneg
          _ = 2 * (1 + τ * simplexMirrorBound h) / (1 - γ) := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [Finset.sum_congr rfl fun k _ ↦ show rInv ^ k * (regPolicyDistValue P r h τ hγ₀ hγ₁
          (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω) dStar -
          regPolicyDistValue P r h τ hγ₀ hγ₁
            (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) dStar) =
        rInv ^ k * (v k - v (k + 1)) by dsimp only [v]; ring]
      exact (weighted_sum_sub_le hrInv_gt.le hv₀ hvM hK).trans_eq (by ring)
    have h3 : ∑ k ∈ Finset.range K, rInv ^ k * (η / (2 * lam * (1 - γ) ^ 2) *
          ‖stochCritic P r h hh τ γ hτ.le π₀ η hη B c α k ω -
            regPolicyQValue P r h τ hγ₀ hγ₁
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω)‖ ^ 2) ≤
        ((rInv ^ K - 1) / (rInv - 1)) *
          (2 * η * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4)) := by
      have hterm (k : ℕ) : η / (2 * lam * (1 - γ) ^ 2) *
            ‖stochCritic P r h hh τ γ hτ.le π₀ η hη B c α k ω -
              regPolicyQValue P r h τ hγ₀ hγ₁
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω)‖ ^ 2 ≤
          2 * η * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (uniform_stochCritic_error_norm_le (P := P) hr hh hτ.le hγ₀ hγ₁ π₀ hη hB k ω) 2
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
          (by field_simp [hlam.ne', h1γ.ne'])
      calc ∑ k ∈ Finset.range K, rInv ^ k * (η / (2 * lam * (1 - γ) ^ 2) *
              ‖stochCritic P r h hh τ γ hτ.le π₀ η hη B c α k ω -
                regPolicyQValue P r h τ hγ₀ hγ₁
                  (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω)‖ ^ 2)
          ≤ ∑ k ∈ Finset.range K, rInv ^ k *
              (2 * η * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4)) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k)
              (pow_nonneg (zero_le_one.trans hrInv_gt.le) k)
        _ = ((rInv ^ K - 1) / (rInv - 1)) *
              (2 * η * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4)) := by
            rw [← Finset.sum_mul, geom_sum_eq hrInv_gt.ne']
    have h4 : ∑ k ∈ Finset.range K, rInv ^ k * ((∑ s : S, (dStar s).toReal *
          stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s) / (1 - γ)) =
        (1 - γ)⁻¹ * ∑ k ∈ Finset.range K, rInv ^ k * ∑ s : S, (dStar s).toReal *
          stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact hstep_sum.trans (h4 ▸ add_le_add (add_le_add (add_le_add h1 h2) h3) le_rfl)
  rw [(integral_offPolicyProdMeasure P π_b s₀ K hK hη hτ
    (f := fun ω (k : Fin K) ↦ regPolicyDistValue P r h τ hγ₀ hγ₁ πStar μ -
      regPolicyDistValue P r h τ hγ₀ hγ₁
        (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k.1 ω) μ)
    (fun k ↦ hgap_int k.1)).2]
  have hlhs_eq : ∑ k : Fin K, (kHatPMF K hK hη hτ k).toReal *
        ∫ ω, (regPolicyDistValue P r h τ hγ₀ hγ₁ πStar μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁
            (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k.1 ω) μ) ∂μp =
      ((rInv - 1) / (rInv ^ K - 1)) * ∫ ω, ∑ k ∈ Finset.range K, rInv ^ k *
        (regPolicyDistValue P r h τ hγ₀ hγ₁ πStar μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁
            (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) μ) ∂μp := by
    simp_rw [kHatPMF_toReal_eq_inv_pow K hK hη hτ, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ rInv ^ k * ∫ ω, (regPolicyDistValue P r h τ hγ₀ hγ₁
        πStar μ - regPolicyDistValue P r h τ hγ₀ hγ₁
          (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) μ) ∂μp) K,
      integral_finsetSum _ fun k _ ↦ (hgap_int k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
  rw [hlhs_eq]
  have hint_path : ∫ ω, ∑ k ∈ Finset.range K, rInv ^ k *
        (regPolicyDistValue P r h τ hγ₀ hγ₁ πStar μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁
            (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) μ) ∂μp ≤
      C + (1 - γ)⁻¹ * ∑ k ∈ Finset.range K, rInv ^ k * ∫ ω, ∑ s : S, (dStar s).toReal *
        stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s ∂μp := by
    have hiR : Integrable (fun ω ↦ (1 - γ)⁻¹ * ∑ k ∈ Finset.range K, rInv ^ k * ∑ s : S,
        (dStar s).toReal * stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s) μp :=
      (integrable_finsetSum _ fun k _ ↦ (hB_int k).const_mul _).const_mul _
    refine (integral_mono (integrable_finsetSum _ fun k _ ↦ (hgap_int k).const_mul _)
      ((integrable_const C).add hiR) hpath).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const C) hiR, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_finsetSum _ fun k _ ↦ (hB_int k).const_mul _]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  refine (mul_le_mul_of_nonneg_left hint_path
    (div_nonneg hrInv_sub_pos.le hrInvK_sub_pos.le)).trans_eq ?_
  dsimp only [C]
  have ht1 : (rInv - 1) / (rInv ^ K - 1) * (bregmanDistDiv h π₀ πStar dStar / (η * (1 - γ))) =
      τ * bregmanDistDiv h π₀ πStar dStar / ((1 - γ) * (rInv ^ K - 1)) := by
    rw [hrInv_sub]; field_simp [hη.ne', h1γ.ne', hrInvK_sub_pos.ne']
  have ht2 : (rInv - 1) / (rInv ^ K - 1) *
        (rInv ^ (K - 1) * (2 * (1 + τ * simplexMirrorBound h) / (1 - γ)) / (1 - γ)) =
      2 * (rInv - 1) * rInv ^ (K - 1) * (1 + τ * simplexMirrorBound h) /
        ((1 - γ) ^ 2 * (rInv ^ K - 1)) := by field_simp [h1γ.ne', hrInvK_sub_pos.ne']
  have ht3 : (rInv - 1) / (rInv ^ K - 1) *
        (((rInv ^ K - 1) / (rInv - 1)) *
          (2 * η * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4))) =
      2 * η * (1 + τ * γ * simplexMirrorBound h) ^ 2 / (lam * (1 - γ) ^ 4) := by
    field_simp [hrInv_sub_pos.ne', hrInvK_sub_pos.ne']
  have ht4 : (rInv - 1) / (rInv ^ K - 1) * ((1 - γ)⁻¹ *
        ∑ k ∈ Finset.range K, rInv ^ k * ∫ ω, ∑ s : S, (dStar s).toReal *
          stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s ∂μp) =
      ((rInv - 1) / ((1 - γ) * (rInv ^ K - 1))) *
        ∑ k ∈ Finset.range K, rInv ^ k * ∫ ω, ∑ s : S, (dStar s).toReal *
          stochSignedCriticError P r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k ω s ∂μp := by
    field_simp [h1γ.ne', hrInvK_sub_pos.ne']
  rw [mul_add, mul_add, mul_add, ht1, ht2, ht3, ht4]

end WithFintypeS
end WeightedValueGapReduction

/-! ### 3. Critic Propagation Operator and Contraction -/

section CriticPropagation
variable {S A : Type*}

/-- $\ell_1$--$\ell_\infty$ duality for `dotProduct` on a finite index type. -/
lemma abs_dotProduct_le_l1VecNorm_mul_norm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |dotProduct u v| ≤ l1VecNorm u * ‖v‖ := abs_sum_mul_le_l1VecNorm_mul_norm u v

/-- Transpose adjoint identity $(M^\top u) \cdot v = u \cdot (M v)$. -/
lemma dotProduct_transpose_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    dotProduct (Mᵀ *ᵥ u) v = dotProduct u (M *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

section StateSelect
variable [DecidableEq S]

/-- State-selection policy difference vector $J_s(\pi_1 - \pi_2) \in \mathbb{R}^{S \times A}$. -/
def stateSelectVec (s : S) (π₁ π₂ : S → PMF A) : S × A → ℝ :=
  fun sa ↦ if sa.1 = s then (π₁ s sa.2).toReal - (π₂ s sa.2).toReal else 0

lemma stateSelectVec_def (s : S) (π₁ π₂ : S → PMF A) :
    stateSelectVec s π₁ π₂ =
      fun sa ↦ if sa.1 = s then (π₁ s sa.2).toReal - (π₂ s sa.2).toReal else 0 := by
  unfold stateSelectVec; rfl

@[simp, grind =] lemma stateSelectVec_apply (s : S) (π₁ π₂ : S → PMF A) (sa : S × A) :
    stateSelectVec s π₁ π₂ sa =
      if sa.1 = s then (π₁ s sa.2).toReal - (π₂ s sa.2).toReal else 0 := by
  unfold stateSelectVec; rfl

lemma stateSelectVec_add (s : S) (π₁ π₂ π₃ : S → PMF A) :
    stateSelectVec s π₁ π₃ = stateSelectVec s π₁ π₂ + stateSelectVec s π₂ π₃ := by
  ext sa; simp only [Pi.add_apply, stateSelectVec_apply]; split_ifs <;> ring

section
variable [Fintype S] [Fintype A]

lemma dotProduct_stateSelectVec (s : S) (π₁ π₂ : S → PMF A) (v : S × A → ℝ) :
    dotProduct (stateSelectVec s π₁ π₂) v =
      ∑ a : A, ((π₁ s a).toReal - (π₂ s a).toReal) * v (s, a) := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp [stateSelectVec_apply]
  · intro s' _ hs'; exact Finset.sum_eq_zero fun a _ ↦ by simp [stateSelectVec_apply, hs']
  · simp

lemma l1VecNorm_stateSelectVec_eq (s : S) (π₁ π₂ : S → PMF A) :
    l1VecNorm (stateSelectVec s π₁ π₂) = l1VecNorm ((π₁ s).toProbDist - (π₂ s).toProbDist) := by
  rw [l1VecNorm_def, l1VecNorm_def, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [stateSelectVec_apply]
  · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [stateSelectVec_apply, hs']
  · simp

lemma l1VecNorm_stateSelectVec_le_two (s : S) (π₁ π₂ : S → PMF A) :
    l1VecNorm (stateSelectVec s π₁ π₂) ≤ 2 := by
  rw [l1VecNorm_stateSelectVec_eq, sub_eq_add_neg]
  refine (l1VecNorm_add_le _ _).trans_eq ?_
  rw [l1VecNorm_neg, l1VecNorm_of_isProbDist (π₁ s).isProbDist_toProbDist,
    l1VecNorm_of_isProbDist (π₂ s).isProbDist_toProbDist]; norm_num
end
end StateSelect

section ContractionScalar
variable [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]

/-- Critic contraction factor $q_b := 1 - \alpha (1 - \gamma) \widetilde{\sigma}_b$. -/
def criticContraction (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (γ α : ℝ) : ℝ := 1 - α * (1 - γ) * behaviorSigmaMin P π_b hErg

lemma criticContraction_def (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) (γ α : ℝ) :
    criticContraction P π_b hErg γ α = 1 - α * (1 - γ) * behaviorSigmaMin P π_b hErg := by
  unfold criticContraction; rfl

lemma criticContraction_nonneg (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₁ : α ≤ 1) :
    0 ≤ criticContraction P π_b hErg γ α := by
  rw [criticContraction_def]
  have hσ₀ := (behaviorSigmaMin_pos P π_b hErg).le
  have hσ₁ := behaviorSigmaMin_le_one P π_b hErg
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ₁).le
  have hmul : α * (1 - γ) ≤ 1 := (mul_le_mul_of_nonneg_right hα₁ h1γ).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hmul hσ₀]

lemma criticContraction_lt_one (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {γ α : ℝ} (hγ₁ : γ < 1) (hα : 0 < α) :
    criticContraction P π_b hErg γ α < 1 := by
  rw [criticContraction_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hσ := behaviorSigmaMin_pos P π_b hErg
  linarith [show 0 < α * (1 - γ) * behaviorSigmaMin P π_b hErg by positivity]

/-- Partial geometric sum bound $\sum_{\ell = 0}^{n - 1} q_b^\ell \le
[\alpha (1 - \gamma) \widetilde{\sigma}_b]^{-1}$. -/
theorem sum_pow_criticContraction_le (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (n : ℕ) :
    ∑ ℓ ∈ Finset.range n, criticContraction P π_b hErg γ α ^ ℓ ≤
      (α * (1 - γ) * behaviorSigmaMin P π_b hErg)⁻¹ := by
  let q := criticContraction P π_b hErg γ α
  have hq₀ : 0 ≤ q := criticContraction_nonneg P π_b hErg hγ₀ hγ₁ hα₁
  have hq₁ : q < 1 := criticContraction_lt_one P π_b hErg hγ₁ hα₀
  have h1q : 1 - q = α * (1 - γ) * behaviorSigmaMin P π_b hErg := by
    dsimp only [q]; rw [criticContraction_def]; ring
  rw [show ∑ ℓ ∈ Finset.range n, q ^ ℓ = (1 - q ^ n) / (1 - q) by
      rw [geom_sum_eq hq₁.ne]; field_simp [sub_ne_zero.mpr hq₁.ne', sub_ne_zero.mpr hq₁.ne]; ring,
    ← h1q, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq₀ n]) (sub_pos.mpr hq₁).le

/-- Geometric tail bound $\sum_{\ell = 1}^k q_b^\ell \le
[\alpha (1 - \gamma) \widetilde{\sigma}_b]^{-1}$. -/
theorem sum_Icc_pow_criticContraction_le (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (k : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 k, criticContraction P π_b hErg γ α ^ ℓ ≤
      (α * (1 - γ) * behaviorSigmaMin P π_b hErg)⁻¹ :=
  (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hℓ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hℓ).2))
    fun _ _ _ ↦ pow_nonneg (criticContraction_nonneg P π_b hErg hγ₀ hγ₁ hα₁) _).trans
    (sum_pow_criticContraction_le P π_b hErg hγ₀ hγ₁ hα₀ hα₁ (k + 1))

/-- Reversed-index geometric sum $\sum_{j = 1}^k q_b^{k - j + 1} \le
[\alpha (1 - \gamma) \widetilde{\sigma}_b]^{-1}$. -/
theorem sum_Icc_rev_pow_criticContraction_le (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, criticContraction P π_b hErg γ α ^ (k - j + 1) ≤
      (α * (1 - γ) * behaviorSigmaMin P π_b hErg)⁻¹ := by
  have heq : ∑ j ∈ Finset.Icc 1 k, criticContraction P π_b hErg γ α ^ (k - j + 1) =
      ∑ ℓ ∈ Finset.Icc 1 k, criticContraction P π_b hErg γ α ^ ℓ :=
    Finset.sum_bij (fun j _ ↦ k - j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun ℓ hℓ ↦ ⟨k - ℓ + 1,
        Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Icc.mp hℓ; omega⟩,
        by have := Finset.mem_Icc.mp hℓ; omega⟩) (fun _ _ ↦ rfl)
  rw [heq]; exact sum_Icc_pow_criticContraction_le P π_b hErg hγ₀ hγ₁ hα₀ hα₁ k
end ContractionScalar

section PropagationOp
variable [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [DecidableEq A]

/-- Critic error propagation operator
$A^\pi := I - \alpha \Sigma_b (I - \gamma P_{\mathcal{S} \times \mathcal{A}}^\pi)$. -/
def criticPropOp (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (γ α : ℝ) (π : S → PMF A) : Matrix (S × A) (S × A) ℝ :=
  1 - Matrix.diagonal (fun sa ↦ α * behaviorStatSA P π_b hErg sa) *
    (1 - γ • stateActionTransitionMatrix P π)

lemma criticPropOp_def (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (γ α : ℝ) (π : S → PMF A) :
    criticPropOp P π_b hErg γ α π =
      1 - Matrix.diagonal (fun sa ↦ α * behaviorStatSA P π_b hErg sa) *
        (1 - γ • stateActionTransitionMatrix P π) := by unfold criticPropOp; rfl

lemma criticPropOp_apply (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (γ α : ℝ) (π : S → PMF A) (sa sa' : S × A) :
    criticPropOp P π_b hErg γ α π sa sa' =
      (if sa = sa' then 1 - α * behaviorStatSA P π_b hErg sa else 0) +
        α * behaviorStatSA P π_b hErg sa * γ * stateActionTransitionMatrix P π sa sa' := by
  rw [criticPropOp_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma criticPropOp_nonneg (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (π : S → PMF A) (sa sa' : S × A) :
    0 ≤ criticPropOp P π_b hErg γ α π sa sa' := by
  rw [criticPropOp_apply]
  have hσ₀ : 0 ≤ behaviorStatSA P π_b hErg sa := (behaviorStatSA_pos P π_b hErg sa).le
  have hσ₁ : behaviorStatSA P π_b hErg sa ≤ 1 := behaviorStatSA_le_one P π_b hErg sa
  have hM : 0 ≤ stateActionTransitionMatrix P π sa sa' :=
    (isStochasticMatrix_stateActionTransitionMatrix P π).nonneg sa sa'
  have h1 : 0 ≤ if sa = sa' then 1 - α * behaviorStatSA P π_b hErg sa else 0 := by
    split_ifs
    · nlinarith [mul_le_mul hα₁ hσ₁ hσ₀ zero_le_one]
    · exact le_rfl
  exact add_nonneg h1 (by positivity)

lemma criticPropOp_mulVec_ones (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) (γ α : ℝ) (π : S → PMF A) (sa : S × A) :
    (criticPropOp P π_b hErg γ α π *ᵥ (1 : S × A → ℝ)) sa =
      1 - α * (1 - γ) * behaviorStatSA P π_b hErg sa := by
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, criticPropOp_apply,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    (isStochasticMatrix_stateActionTransitionMatrix P π).row_sum sa]; ring

section WithNonemptyA
variable [Nonempty A]

/-- One-step $\ell_\infty$ contraction $\|A^\pi x\|_\infty \le q_b \|x\|_\infty$. -/
theorem norm_criticPropOp_mulVec_le (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (π : S → PMF A) (x : S × A → ℝ) :
    ‖criticPropOp P π_b hErg γ α π *ᵥ x‖ ≤ criticContraction P π_b hErg γ α * ‖x‖ := by
  have hq₀ := criticContraction_nonneg P π_b hErg hγ₀ hγ₁ hα₁
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hq₀ (norm_nonneg x))).mpr fun sa ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ sa' : S × A, criticPropOp P π_b hErg γ α π sa sa' * x sa'|
      ≤ ∑ sa' : S × A, |criticPropOp P π_b hErg γ α π sa sa' * x sa'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ sa' : S × A, criticPropOp P π_b hErg γ α π sa sa' * ‖x‖ := Finset.sum_le_sum fun sa' _ ↦
        by
          have hnn := criticPropOp_nonneg P π_b hErg hγ₀ hα₀ hα₁ π sa sa'
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ norm_le_pi_norm x sa') hnn
    _ = (criticPropOp P π_b hErg γ α π *ᵥ (1 : S × A → ℝ)) sa * ‖x‖ := by
        rw [← Finset.sum_mul]; simp [Matrix.mulVec, dotProduct]
    _ = (1 - α * (1 - γ) * behaviorStatSA P π_b hErg sa) * ‖x‖ := by rw [criticPropOp_mulVec_ones]
    _ ≤ criticContraction P π_b hErg γ α * ‖x‖ := by
        rw [criticContraction_def]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        linarith [mul_le_mul_of_nonneg_left (behaviorSigmaMin_le P π_b hErg sa)
          (mul_nonneg hα₀ (sub_pos.mpr hγ₁).le)]

/-- Multi-step $\ell_\infty$ contraction $\|(A^\pi)^\ell x\|_\infty \le q_b^\ell \|x\|_\infty$. -/
theorem norm_pow_criticPropOp_mulVec_le (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (π : S → PMF A) (ℓ : ℕ) (x : S × A → ℝ) :
    ‖(criticPropOp P π_b hErg γ α π ^ ℓ) *ᵥ x‖ ≤ criticContraction P π_b hErg γ α ^ ℓ * ‖x‖ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
    exact (norm_criticPropOp_mulVec_le P π_b hErg hγ₀ hγ₁ hα₀ hα₁ π _).trans
      (mul_le_mul_of_nonneg_left ih (criticContraction_nonneg P π_b hErg hγ₀ hγ₁ hα₁))

/-- One-step critic error propagation:
$Q_\tau^{\pi_{j+1}} - Q_\tau^{j+1} =
A^{\pi_{j+1}} (Q_\tau^{\pi_{j+1}} - Q_\tau^j) - \alpha \bar{\omega}_j$. -/
theorem critic_error_propagation (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (hh : IsSimplexMirror h) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ}
    (hB : IsOffPolicyBatchParams B c α) (j : ℕ) (ω : BehaviorPath A S) :
    regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j + 1) ω) -
        stochCritic P r h hh τ γ hτ π₀ η hη B c α (j + 1) ω =
      criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j + 1) ω) *ᵥ
        (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j + 1) ω) -
          stochCritic P r h hh τ γ hτ π₀ η hη B c α j ω) -
      α • stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ j ω := by
  let π' := stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j + 1) ω
  let Q_j := stochCritic P r h hh τ γ hτ π₀ η hη B c α j ω
  let Qπ' := regPolicyQValue P r h τ hγ₀ hγ₁ π'
  ext sa
  rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    stochCritic_succ_eq_centered P π_b hErg r h τ γ hB π₀ hη hh hτ j ω sa]
  have hdiff : regQBellmanOp P r h τ γ π' Q_j sa - Q_j sa =
      ((1 - γ • stateActionTransitionMatrix P π') *ᵥ (Qπ' - Q_j)) sa := by
    have hfix : Qπ' sa = regQBellmanOp P r h τ γ π' Qπ' sa :=
      (congr_fun (regQBellmanOp_regPolicyQValue P r h τ hγ₀ hγ₁ π') sa).symm
    have hlin : regQBellmanOp P r h τ γ π' Qπ' sa - regQBellmanOp P r h τ γ π' Q_j sa =
        γ * (stateActionTransitionMatrix P π' *ᵥ (Qπ' - Q_j)) sa := by
      rw [regQBellmanOp_eq_saTransitionOp, regQBellmanOp_eq_saTransitionOp,
        stateActionTransitionMatrix_mulVec_eq_saTransitionOp, map_sub, Pi.sub_apply]; ring
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply]; linarith
  have hmul : (criticPropOp P π_b hErg γ α π' *ᵥ (Qπ' - Q_j)) sa =
      (Qπ' sa - Q_j sa) - α * behaviorStatSA P π_b hErg sa *
        ((1 - γ • stateActionTransitionMatrix P π') *ᵥ (Qπ' - Q_j)) sa := by
    rw [criticPropOp_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Pi.sub_apply, Pi.sub_apply, Matrix.mulVec_diagonal]
  rw [hmul, ← hdiff]; ring
end WithNonemptyA
end PropagationOp
end CriticPropagation

/-! ### 4. Five-Term Decomposition (`lem:five-term-signed-critic-decomposition`) -/

section FiveTermDecomposition
variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Nonempty A]

section Definitions
variable (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
  (r : S → A → ℝ) (h : (A → ℝ) → EReal) (hh : IsSimplexMirror h)
  {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
  (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)

/-- Propagated signed critic error $B_j^{(k)}(s)$. -/
def termB (k j : ℕ) (ω : BehaviorPath A S) (s : S) : ℝ :=
  dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁)
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω))
    ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^ (k - j)) *ᵥ
      (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) -
        stochCritic P r h hh τ γ hτ π₀ η hη B c α j ω))

/-- True-$Q$ drift term $C_j^{(k)}(s)$. -/
def termC (k j : ℕ) (ω : BehaviorPath A S) (s : S) : ℝ :=
  dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁)
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω))
    ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^ (k - j + 1)) *ᵥ
      (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) -
        regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω)))

/-- Policy drift term $D_j^{(k)}(s)$. -/
def termD (k j : ℕ) (ω : BehaviorPath A S) (s : S) : ℝ :=
  dotProduct (stateSelectVec s (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω)
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω))
    ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^ (k - j + 1)) *ᵥ
      (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω) -
        stochCritic P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω))

/-- Operator drift term $E_j^{(k)}(s)$. -/
def termE (k j : ℕ) (ω : BehaviorPath A S) (s : S) : ℝ :=
  dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁)
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω))
    (((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^
          (k - j + 1)) -
        (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω) ^
          (k - j + 1))) *ᵥ
      (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω) -
        stochCritic P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω))

/-- Markov-noise contribution $F_j^{(k)}(s)$. -/
def termF (k j : ℕ) (ω : BehaviorPath A S) (s : S) : ℝ :=
  -(dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁)
      (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω))
    ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^ (k - j)) *ᵥ
      (α • stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ (j - 1) ω)))

lemma termB_def (k j : ℕ) (ω : BehaviorPath A S) (s : S) :
    termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s =
      dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁)
          (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω))
        ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^
            (k - j)) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) -
            stochCritic P r h hh τ γ hτ π₀ η hη B c α j ω)) := by unfold termB; rfl

lemma termC_def (k j : ℕ) (ω : BehaviorPath A S) (s : S) :
    termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s =
      dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁)
          (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω))
        ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^
            (k - j + 1)) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) -
            regPolicyQValue P r h τ hγ₀ hγ₁
              (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω))) := by unfold termC; rfl

lemma termD_def (k j : ℕ) (ω : BehaviorPath A S) (s : S) :
    termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s =
      dotProduct (stateSelectVec s (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω)
          (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω))
        ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^
            (k - j + 1)) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω) -
            stochCritic P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω)) := by unfold termD; rfl

lemma termE_def (k j : ℕ) (ω : BehaviorPath A S) (s : S) :
    termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s =
      dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁)
          (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω))
        (((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^
              (k - j + 1)) -
            (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω) ^
              (k - j + 1))) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω) -
            stochCritic P r h hh τ γ hτ π₀ η hη B c α (j - 1) ω)) := by unfold termE; rfl

lemma termF_def (k j : ℕ) (ω : BehaviorPath A S) (s : S) :
    termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s =
      -(dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁)
          (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω))
        ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ π₀ η hη B c α j ω) ^
            (k - j)) *ᵥ
          (α • stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ (j - 1) ω))) := by
  unfold termF; rfl

/-- Boundary identity $B_k^{(k)}(s) = \langle \pi_\tau^*(\cdot \mid s) - \pi_k(\cdot \mid s),
Q_\tau^{\pi_k}(s, \cdot) - Q_\tau^k(s, \cdot) \rangle$. -/
theorem termB_self_eq_signedCriticError (k : ℕ) (ω : BehaviorPath A S) (s : S) :
    termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k k ω s =
      stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s := by
  rw [termB_def, Nat.sub_self, pow_zero, Matrix.one_mulVec, dotProduct_stateSelectVec,
    stochSignedCriticError_apply, signedCriticError_apply]; rfl

/-- One-step increment identity $B_j^{(k)}(s) = B_{j-1}^{(k)}(s) + C_j^{(k)}(s) + D_j^{(k)}(s) +
E_j^{(k)}(s) + F_j^{(k)}(s)$ for $1 \le j \le k$. -/
theorem termB_succ_eq {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ}
    (hB : IsOffPolicyBatchParams B c α) {k j : ℕ} (hj₁ : 1 ≤ j) (hjk : j ≤ k)
    (ω : BehaviorPath A S) (s : S) :
    termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s =
      termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k (j - 1) ω s +
        termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s +
        termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s +
        termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s +
        termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hj₁
  have hexp : k - (m + 1) + 1 = k - m := by omega
  let πStar := regOptPolicy P r hh hτ hγ₀ hγ₁
  let π_j := stochPolicy P r h hh τ γ hτ π₀ η hη B c α (m + 1) ω
  let π_m := stochPolicy P r h hh τ γ hτ π₀ η hη B c α m ω
  let Qπ_j := regPolicyQValue P r h τ hγ₀ hγ₁ π_j
  let Qπ_m := regPolicyQValue P r h τ hγ₀ hγ₁ π_m
  let Q_m := stochCritic P r h hh τ γ hτ π₀ η hη B c α m ω
  let A_j := criticPropOp P π_b hErg γ α π_j; let A_m := criticPropOp P π_b hErg γ α π_m
  have hprop := critic_error_propagation P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη hB m ω
  rw [termB_def, termB_def, termC_def, termD_def, termE_def, termF_def]
  simp only [Nat.add_sub_cancel, hexp]
  change dotProduct (stateSelectVec s πStar π_j)
      ((A_j ^ (k - (m + 1))) *ᵥ (Qπ_j - stochCritic P r h hh τ γ hτ π₀ η hη B c α (m + 1) ω)) = _
  rw [hprop, Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_mulVec, ← pow_succ, hexp]
  have hQsplit : Qπ_j - Q_m = (Qπ_j - Qπ_m) + (Qπ_m - Q_m) := by ext sa; simp
  have hvsplit : stateSelectVec s πStar π_j =
      stateSelectVec s πStar π_m + stateSelectVec s π_m π_j := stateSelectVec_add s πStar π_m π_j
  have hMsplit : A_j ^ (k - m) = A_m ^ (k - m) + (A_j ^ (k - m) - A_m ^ (k - m)) := by abel
  rw [hQsplit, Matrix.mulVec_add, dotProduct_add]
  conv_lhs => arg 1; arg 2; rw [hvsplit, add_dotProduct]
  conv_lhs => arg 1; arg 2; arg 1; rw [hMsplit, Matrix.add_mulVec, dotProduct_add]
  ring

/-- **Pathwise five-term decomposition**:
$B_k^{(k)}(s) = B_0^{(k)}(s) + \sum_{j = 1}^k (C_j^{(k)}(s) + D_j^{(k)}(s) + E_j^{(k)}(s) +
F_j^{(k)}(s))$. -/
theorem five_term_pathwise_decomposition {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ}
    (hB : IsOffPolicyBatchParams B c α) (k : ℕ) (ω : BehaviorPath A S) (s : S) :
    stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s =
      termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k 0 ω s +
        ∑ j ∈ Finset.Icc 1 k,
          (termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s +
            termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s +
            termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s +
            termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s) := by
  let b : ℕ → ℝ := fun j ↦ termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s
  have htele : ∀ n ≤ k, b n = b 0 + ∑ j ∈ Finset.Icc 1 n, (b j - b (j - 1)) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), Nat.add_sub_cancel]
      linarith [ih (Nat.le_of_succ_le hn)]
  rw [← termB_self_eq_signedCriticError P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s]
  change b k = _; rw [htele k le_rfl]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_Icc.mp hj
  have hinc := termB_succ_eq P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη hB hj'.1 hj'.2 ω s
  change b j = b (j - 1) + _ + _ + _ + _ at hinc; linarith

section Integrability
variable (μm : Measure (BehaviorPath A S)) [IsFiniteMeasure μm]

theorem integrable_termB (k j : ℕ) (s : S) :
    Integrable (fun ω ↦ termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s) μm :=
  let ⟨FQ, hFQ⟩ := stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α j
  let ⟨Fπ, hFπ⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ π₀ η hη B c α j
  integrable_of_factors_prefix μm (batchOffset B j)
    ⟨fun w ↦ dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁) (Fπ w))
        ((criticPropOp P π_b hErg γ α (Fπ w) ^ (k - j)) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁ (Fπ w) - FQ w)),
      fun ω ↦ by rw [termB_def, hFQ ω, hFπ ω]⟩

theorem integrable_termC (k j : ℕ) (s : S) :
    Integrable (fun ω ↦ termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s) μm :=
  let ⟨Fπ, hFπ⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ π₀ η hη B c α j
  let ⟨Fπp, hFπp⟩ := factors_prefix_of_le (batchOffset_mono B (Nat.sub_le j 1))
    (stochPolicy_factors_prefix P r h hh τ γ hτ π₀ η hη B c α (j - 1))
  integrable_of_factors_prefix μm (batchOffset B j)
    ⟨fun w ↦ dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁) (Fπ w))
        ((criticPropOp P π_b hErg γ α (Fπ w) ^ (k - j + 1)) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁ (Fπ w) - regPolicyQValue P r h τ hγ₀ hγ₁ (Fπp w))),
      fun ω ↦ by rw [termC_def, hFπ ω, hFπp ω]⟩

theorem integrable_termD (k j : ℕ) (s : S) :
    Integrable (fun ω ↦ termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s) μm :=
  let ⟨Fπ, hFπ⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ π₀ η hη B c α j
  let ⟨Fπp, hFπp⟩ := factors_prefix_of_le (batchOffset_mono B (Nat.sub_le j 1))
    (stochPolicy_factors_prefix P r h hh τ γ hτ π₀ η hη B c α (j - 1))
  let ⟨FQp, hFQp⟩ := factors_prefix_of_le (batchOffset_mono B (Nat.sub_le j 1))
    (stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α (j - 1))
  integrable_of_factors_prefix μm (batchOffset B j)
    ⟨fun w ↦ dotProduct (stateSelectVec s (Fπp w) (Fπ w))
        ((criticPropOp P π_b hErg γ α (Fπ w) ^ (k - j + 1)) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁ (Fπp w) - FQp w)),
      fun ω ↦ by rw [termD_def, hFπ ω, hFπp ω, hFQp ω]⟩

theorem integrable_termE (k j : ℕ) (s : S) :
    Integrable (fun ω ↦ termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s) μm :=
  let ⟨Fπ, hFπ⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ π₀ η hη B c α j
  let ⟨Fπp, hFπp⟩ := factors_prefix_of_le (batchOffset_mono B (Nat.sub_le j 1))
    (stochPolicy_factors_prefix P r h hh τ γ hτ π₀ η hη B c α (j - 1))
  let ⟨FQp, hFQp⟩ := factors_prefix_of_le (batchOffset_mono B (Nat.sub_le j 1))
    (stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α (j - 1))
  integrable_of_factors_prefix μm (batchOffset B j)
    ⟨fun w ↦ dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁) (Fπp w))
        (((criticPropOp P π_b hErg γ α (Fπ w) ^ (k - j + 1)) -
            (criticPropOp P π_b hErg γ α (Fπp w) ^ (k - j + 1))) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁ (Fπp w) - FQp w)),
      fun ω ↦ by rw [termE_def, hFπ ω, hFπp ω, hFQp ω]⟩

theorem integrable_termF (k j : ℕ) (s : S) :
    Integrable (fun ω ↦ termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s) μm :=
  let n := batchOffset B (j - 1 + 1)
  let ⟨Fπ, hFπ⟩ := factors_prefix_of_le (batchOffset_mono B (by omega : j ≤ j - 1 + 1))
    (stochPolicy_factors_prefix P r h hh τ γ hτ π₀ η hη B c α j)
  let ⟨Fω, hFω⟩ := stochAvgError_factors_prefix P π_b hErg r h τ γ B c α π₀ hη hh hτ (j - 1)
  integrable_of_factors_prefix μm n
    ⟨fun w ↦ -(dotProduct (stateSelectVec s (regOptPolicy P r hh hτ hγ₀ hγ₁) (Fπ w))
        ((criticPropOp P π_b hErg γ α (Fπ w) ^ (k - j)) *ᵥ (α • Fω w))),
      fun ω ↦ by rw [termF_def, hFπ ω, hFω ω]⟩
end Integrability

/-- **Expectation five-term bound**:
$\mathbb{E}[B_k^{(k)}(s)] \le \mathbb{E}[|B_0^{(k)}(s)|] +
\sum_{j = 1}^k \mathbb{E}[|C_j^{(k)}(s)| + |D_j^{(k)}(s)|] +
\left|\mathbb{E}[\sum_{j = 1}^k E_j^{(k)}(s)]\right| +
\left|\mathbb{E}[\sum_{j = 1}^k F_j^{(k)}(s)]\right|$. -/
theorem five_term_expectation_bound (s₀ : S) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ}
    (hB : IsOffPolicyBatchParams B c α) (k : ℕ) (s : S) :
    ∫ ω, stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s
        ∂(behaviorPathMeasure P π_b s₀) ≤
      (∫ ω, |termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k 0 ω s|
        ∂(behaviorPathMeasure P π_b s₀)) +
      (∑ j ∈ Finset.Icc 1 k, ∫ ω,
        (|termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s| +
          |termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s|)
        ∂(behaviorPathMeasure P π_b s₀)) +
      |∫ ω, (∑ j ∈ Finset.Icc 1 k, termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s)
        ∂(behaviorPathMeasure P π_b s₀)| +
      |∫ ω, (∑ j ∈ Finset.Icc 1 k, termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s)
        ∂(behaviorPathMeasure P π_b s₀)| := by
  let μp := behaviorPathMeasure P π_b s₀
  let fB := fun ω ↦ termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k 0 ω s
  let fC := fun j ω ↦ termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s
  let fD := fun j ω ↦ termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s
  let fE := fun j ω ↦ termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s
  let fF := fun j ω ↦ termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α k j ω s
  have hiB : Integrable fB μp := integrable_termB P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k 0 s
  have hiC j : Integrable (fC j) μp :=
    integrable_termC P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s
  have hiD j : Integrable (fD j) μp :=
    integrable_termD P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s
  have hiE j : Integrable (fE j) μp :=
    integrable_termE P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s
  have hiF j : Integrable (fF j) μp :=
    integrable_termF P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη B c α μp k j s
  have hiCD : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 k, (fC j ω + fD j ω)) μp :=
    integrable_finsetSum _ fun j _ ↦ (hiC j).add (hiD j)
  have hiES : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 k, fE j ω) μp :=
    integrable_finsetSum _ fun j _ ↦ hiE j
  have hiFS : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 k, fF j ω) μp :=
    integrable_finsetSum _ fun j _ ↦ hiF j
  have hfun : (fun ω ↦ stochSignedCriticError P r h hh hτ hγ₀ hγ₁ π₀ hη B c α k ω s) =
      fun ω ↦ fB ω + (∑ j ∈ Finset.Icc 1 k, (fC j ω + fD j ω)) +
        (∑ j ∈ Finset.Icc 1 k, fE j ω) + (∑ j ∈ Finset.Icc 1 k, fF j ω) := by
    ext ω; rw [five_term_pathwise_decomposition P π_b hErg r h hh hτ hγ₀ hγ₁ π₀ hη hB k ω s]
    simp only [fB, fC, fD, fE, fF, Finset.sum_add_distrib]; ring
  have hiCDj (j : ℕ) : Integrable (fun ω ↦ fC j ω + fD j ω) μp := (hiC j).add (hiD j)
  have h12 : Integrable (fun ω ↦ fB ω + ∑ j ∈ Finset.Icc 1 k, (fC j ω + fD j ω)) μp :=
    hiB.add hiCD
  have h123 : Integrable (fun ω ↦ fB ω + (∑ j ∈ Finset.Icc 1 k, (fC j ω + fD j ω)) +
      ∑ j ∈ Finset.Icc 1 k, fE j ω) μp := h12.add hiES
  rw [hfun, integral_add h123 hiFS, integral_add h12 hiES, integral_add hiB hiCD,
    integral_finsetSum _ fun j _ ↦ hiCDj j]
  have h1 : ∫ ω, fB ω ∂μp ≤ ∫ ω, |fB ω| ∂μp := integral_mono hiB hiB.abs fun _ ↦ le_abs_self _
  have h2 : ∑ j ∈ Finset.Icc 1 k, ∫ ω, (fC j ω + fD j ω) ∂μp ≤
      ∑ j ∈ Finset.Icc 1 k, ∫ ω, (|fC j ω| + |fD j ω|) ∂μp :=
    Finset.sum_le_sum fun j _ ↦ integral_mono ((hiC j).add (hiD j))
      ((hiC j).abs.add (hiD j).abs) fun _ ↦ add_le_add (le_abs_self _) (le_abs_self _)
  linarith [h1, h2, le_abs_self (∫ ω, ∑ j ∈ Finset.Icc 1 k, fE j ω ∂μp),
    le_abs_self (∫ ω, ∑ j ∈ Finset.Icc 1 k, fF j ω ∂μp)]

end Definitions
end FiveTermDecomposition

/-! ### 5. True-$Q$ and Policy Drift Bounds (`lem:C-drift-bound`, `lem:D-drift-bound`) -/

section DriftBounds
variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Nonempty A]
  {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b)
  {r : S → A → ℝ} (hr : IsNormalizedReward r) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
  {lam : ℝ} (hsc : IsSimplexStrongConvex h lam) {π₀ : S → PMF A}
  (hπ₀ : IsPolicyInteriorDom h π₀) {τ γ : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
  {η : ℝ} (hη : 0 < η) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ}
  (hB : IsOffPolicyBatchParams B c α)
include hr hsc hπ₀ hγ₀ hγ₁ hB

/-- One-step true-$Q$ drift bound. -/
theorem abs_termC_le (k : ℕ) {j : ℕ} (hj : 1 ≤ j) (ω : BehaviorPath A S) (s : S) :
    |termC P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s| ≤
      (2 * γ * η / (lam * (1 - γ))) * criticContraction P π_b hErg γ α ^ (k - j + 1) *
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hj
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hH := hh.mirrorBound_nonneg; have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  have hq₀ := criticContraction_nonneg P π_b hErg hγ₀ hγ₁ hB.alpha_le_one
  let πStar := regOptPolicy P r hh hτ.le hγ₀ hγ₁
  let π_j := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (m + 1) ω
  let π_m := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω
  let M : ℝ := (1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  rw [termC_def]; simp only [Nat.add_sub_cancel]
  have hq_lip : ‖regPolicyQValue P r h τ hγ₀ hγ₁ π_j - regPolicyQValue P r h τ hγ₀ hγ₁ π_m‖ ≤
      (γ * η / (lam * (1 - γ))) * M ^ 2 :=
    (regPolicyQValue_sub_norm_le hr hh hπ₀ hτ hγ₀ hγ₁ hη hB m ω).trans <|
      (mul_le_mul_of_nonneg_left (policy_l1_inf_sub_le hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB m ω)
        (by positivity)).trans_eq (by dsimp only [M]; field_simp [h1γ.ne', hlam.ne'])
  calc |dotProduct (stateSelectVec s πStar π_j)
          ((criticPropOp P π_b hErg γ α π_j ^ (k - (m + 1) + 1)) *ᵥ
            (regPolicyQValue P r h τ hγ₀ hγ₁ π_j - regPolicyQValue P r h τ hγ₀ hγ₁ π_m))|
      ≤ l1VecNorm (stateSelectVec s πStar π_j) *
          ‖(criticPropOp P π_b hErg γ α π_j ^ (k - (m + 1) + 1)) *ᵥ
            (regPolicyQValue P r h τ hγ₀ hγ₁ π_j - regPolicyQValue P r h τ hγ₀ hγ₁ π_m)‖ :=
        abs_dotProduct_le_l1VecNorm_mul_norm _ _
    _ ≤ 2 * (criticContraction P π_b hErg γ α ^ (k - (m + 1) + 1) *
          ‖regPolicyQValue P r h τ hγ₀ hγ₁ π_j - regPolicyQValue P r h τ hγ₀ hγ₁ π_m‖) :=
        mul_le_mul (l1VecNorm_stateSelectVec_le_two s πStar π_j)
          (norm_pow_criticPropOp_mulVec_le P π_b hErg hγ₀ hγ₁ hB.alpha_pos.le hB.alpha_le_one
            π_j _ _) (norm_nonneg _) zero_le_two
    _ ≤ 2 * (criticContraction P π_b hErg γ α ^ (k - (m + 1) + 1) *
          ((γ * η / (lam * (1 - γ))) * M ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_lip (pow_nonneg hq₀ _)) zero_le_two
    _ = (2 * γ * η / (lam * (1 - γ))) * criticContraction P π_b hErg γ α ^ (k - (m + 1) + 1) *
          M ^ 2 := by ring

/-- **Bound for the true-$Q$ drift**:
$\sum_{j = 1}^k |C_j^{(k)}(s)| \le \frac{2\gamma\eta}{\lambda\alpha (1 - \gamma)^2
\widetilde{\sigma}_b}\left(\frac{1 + \tau\gamma H_h}{1 - \gamma} + \tau L_h\right)^2$. -/
theorem sum_abs_termC_le (k : ℕ) (ω : BehaviorPath A S) (s : S) :
    ∑ j ∈ Finset.Icc 1 k, |termC P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s| ≤
      (2 * γ * η / (lam * α * (1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg)) *
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hσ := behaviorSigmaMin_pos P π_b hErg
  let M : ℝ := (1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ
  calc ∑ j ∈ Finset.Icc 1 k, |termC P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s|
      ≤ ∑ j ∈ Finset.Icc 1 k, ((2 * γ * η / (lam * (1 - γ))) * M ^ 2) *
          criticContraction P π_b hErg γ α ^ (k - j + 1) := Finset.sum_le_sum fun j hj ↦
        (abs_termC_le hErg hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB k (Finset.mem_Icc.mp hj).1 ω s).trans_eq
          (by ring)
    _ = ((2 * γ * η / (lam * (1 - γ))) * M ^ 2) *
          ∑ j ∈ Finset.Icc 1 k, criticContraction P π_b hErg γ α ^ (k - j + 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * γ * η / (lam * (1 - γ))) * M ^ 2) *
          (α * (1 - γ) * behaviorSigmaMin P π_b hErg)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (sum_Icc_rev_pow_criticContraction_le P π_b hErg hγ₀ hγ₁ hB.alpha_pos hB.alpha_le_one k)
          (by positivity)
    _ = (2 * γ * η / (lam * α * (1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg)) * M ^ 2 := by
        field_simp [hlam.ne', hB.alpha_pos.ne', h1γ.ne', hσ.ne']

/-- One-step policy drift bound. -/
theorem abs_termD_le (k : ℕ) {j : ℕ} (hj : 1 ≤ j) (ω : BehaviorPath A S) (s : S) :
    |termD P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s| ≤
      (2 * η * (1 + τ * γ * simplexMirrorBound h) / (lam * (1 - γ))) *
        criticContraction P π_b hErg γ α ^ (k - j + 1) *
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hj
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hH := hh.mirrorBound_nonneg; have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  have hq₀ := criticContraction_nonneg P π_b hErg hγ₀ hγ₁ hB.alpha_le_one
  let π_j := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (m + 1) ω
  let π_m := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω
  let Q_m := stochCritic P r h hh τ γ hτ.le π₀ η hη B c α m ω
  let M : ℝ := (1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ
  rw [termD_def]; simp only [Nat.add_sub_cancel]
  have hpol : l1VecNorm (stateSelectVec s π_m π_j) ≤ (η / lam) * M := by
    rw [l1VecNorm_stateSelectVec_eq, l1VecNorm_sub_comm]
    exact (l1VecNorm_le_policyL1InfDist π_j π_m s).trans
      (policy_l1_inf_sub_le hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB m ω)
  have hcrit : ‖regPolicyQValue P r h τ hγ₀ hγ₁ π_m - Q_m‖ ≤
      2 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) := by
    rw [norm_sub_rev]; exact uniform_stochCritic_error_norm_le hr hh hτ.le hγ₀ hγ₁ π₀ hη hB m ω
  calc |dotProduct (stateSelectVec s π_m π_j)
          ((criticPropOp P π_b hErg γ α π_j ^ (k - (m + 1) + 1)) *ᵥ
            (regPolicyQValue P r h τ hγ₀ hγ₁ π_m - Q_m))|
      ≤ l1VecNorm (stateSelectVec s π_m π_j) *
          ‖(criticPropOp P π_b hErg γ α π_j ^ (k - (m + 1) + 1)) *ᵥ
            (regPolicyQValue P r h τ hγ₀ hγ₁ π_m - Q_m)‖ :=
        abs_dotProduct_le_l1VecNorm_mul_norm _ _
    _ ≤ ((η / lam) * M) * (criticContraction P π_b hErg γ α ^ (k - (m + 1) + 1) *
          (2 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ))) :=
        mul_le_mul hpol
          ((norm_pow_criticPropOp_mulVec_le P π_b hErg hγ₀ hγ₁ hB.alpha_pos.le hB.alpha_le_one
            π_j _ _).trans (mul_le_mul_of_nonneg_left hcrit (pow_nonneg hq₀ _)))
          (norm_nonneg _) (by dsimp only [M]; positivity)
    _ = (2 * η * (1 + τ * γ * simplexMirrorBound h) / (lam * (1 - γ))) *
          criticContraction P π_b hErg γ α ^ (k - (m + 1) + 1) * M := by
        field_simp [hlam.ne', h1γ.ne']

/-- **Bound for the policy drift**:
$\sum_{j = 1}^k |D_j^{(k)}(s)| \le \frac{2\eta (1 + \tau\gamma H_h)}{\lambda\alpha (1 - \gamma)^2
\widetilde{\sigma}_b}\left(\frac{1 + \tau\gamma H_h}{1 - \gamma} + \tau L_h\right)$. -/
theorem sum_abs_termD_le (k : ℕ) (ω : BehaviorPath A S) (s : S) :
    ∑ j ∈ Finset.Icc 1 k, |termD P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s| ≤
      (2 * η * (1 + τ * γ * simplexMirrorBound h) /
          (lam * α * (1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg)) *
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hH := hh.mirrorBound_nonneg; have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  let M : ℝ := (1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  calc ∑ j ∈ Finset.Icc 1 k, |termD P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s|
      ≤ ∑ j ∈ Finset.Icc 1 k, ((2 * η * (1 + τ * γ * simplexMirrorBound h) /
            (lam * (1 - γ))) * M) * criticContraction P π_b hErg γ α ^ (k - j + 1) :=
        Finset.sum_le_sum fun j hj ↦
          (abs_termD_le hErg hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB k (Finset.mem_Icc.mp hj).1 ω s).trans_eq
            (by ring)
    _ = ((2 * η * (1 + τ * γ * simplexMirrorBound h) / (lam * (1 - γ))) * M) *
          ∑ j ∈ Finset.Icc 1 k, criticContraction P π_b hErg γ α ^ (k - j + 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * η * (1 + τ * γ * simplexMirrorBound h) / (lam * (1 - γ))) * M) *
          (α * (1 - γ) * behaviorSigmaMin P π_b hErg)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (sum_Icc_rev_pow_criticContraction_le P π_b hErg hγ₀ hγ₁ hB.alpha_pos hB.alpha_le_one k)
          (by positivity)
    _ = (2 * η * (1 + τ * γ * simplexMirrorBound h) /
          (lam * α * (1 - γ) ^ 2 * behaviorSigmaMin P π_b hErg)) * M := by
        field_simp [hlam.ne', hB.alpha_pos.ne', h1γ.ne', hσ.ne']

end DriftBounds

end Papers.arxiv_2609_39837

end
end
