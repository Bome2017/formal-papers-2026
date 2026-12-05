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

public import Papers.arxiv_2609_39837.OffPolicyIterates

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Off-Policy Trajectory Regularity and Conditional Bias of the Stochastic Critic Error

Trajectory-local regularity along the stochastic PMD iterates
and conditional expectation / bias bounds on the centered stochastic critic error for Chen, Li,
Sun, and Wei (`arXiv:2609.39837v1`).

## Main declarations

- Trajectory regularity: `trajLipschitz`, `trajLipschitz_nonneg`, `policyL1InfDist`,
  `bregmanDivergence_vertex_stochPolicy_le`, `h_abs_sub_le_trajLipschitz`,
  `l1VecNorm_stochPolicy_succ_sub_le`, `policy_l1_inf_sub_le`, `regPolicyValue_sub_norm_le`,
  `regPolicyQValue_sub_norm_le`.
- Conditional bias: `condExp_stochTDInc_eq`, `condExp_stochError_eq`,
  `ae_abs_condExp_stochError_le`, `ae_abs_condExp_stochAvgError_le`,
  `ae_norm_condExp_stochAvgError_le`, `abs_integral_stochAvgError_le`.

## Source correspondence

Corresponds to `off-policy-TD-PMD.tex` and `appendix.tex` §B.1--B.2.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Trajectory Regularity Along PMD Iterates (`lem:trajectory-regularity`) -/

section TrajectoryRegularity
variable {S A : Type*} [Fintype S] [Fintype A]

section
variable [Nonempty S] [Nonempty A]

/-- Trajectory-local Lipschitz constant $L_h$ for the policy regularizer. -/
def trajLipschitz (h : (A → ℝ) → EReal) (π₀ : S → PMF A) (τ γ : ℝ) : ℝ :=
  simplexMirrorBound h + (1 / 2 : ℝ) * max (Finset.univ.sup' Finset.univ_nonempty fun sa : S × A ↦
    bregmanDivergence (fun z ↦ (h z).toReal) (simplexUnitVec sa.2) (π₀ sa.1).toProbDist)
    (2 * (1 + τ * simplexMirrorBound h) / (τ * (1 - γ)))

lemma trajLipschitz_def (h : (A → ℝ) → EReal) (π₀ : S → PMF A) (τ γ : ℝ) :
    trajLipschitz h π₀ τ γ = simplexMirrorBound h + (1 / 2 : ℝ) * max (Finset.univ.sup'
      Finset.univ_nonempty fun sa : S × A ↦ bregmanDivergence (fun z ↦ (h z).toReal)
        (simplexUnitVec sa.2) (π₀ sa.1).toProbDist)
      (2 * (1 + τ * simplexMirrorBound h) / (τ * (1 - γ))) := by unfold trajLipschitz; rfl

theorem trajLipschitz_nonneg {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A)
    {τ γ : ℝ} (hτ : 0 < τ) (hγ₁ : γ < 1) : 0 ≤ trajLipschitz h π₀ τ γ := by
  rw [trajLipschitz_def]; have hH := hh.mirrorBound_nonneg; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  exact add_nonneg hH (mul_nonneg (by norm_num)
    ((by positivity : 0 ≤ 2 * (1 + τ * simplexMirrorBound h) / (τ * (1 - γ))).trans
      (le_max_right _ _)))
end

section
variable [Nonempty S]

/-- Policy $\ell_{1,\infty}$ distance $\|\pi_1 - \pi_2\|_{1,\infty} :=
\max_{s \in \mathcal{S}} \|\pi_1(\cdot \mid s) - \pi_2(\cdot \mid s)\|_1$. -/
def policyL1InfDist (π₁ π₂ : S → PMF A) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
  l1VecNorm ((π₁ s).toProbDist - (π₂ s).toProbDist)

lemma policyL1InfDist_def (π₁ π₂ : S → PMF A) : policyL1InfDist π₁ π₂ = Finset.univ.sup'
    Finset.univ_nonempty fun s : S ↦ l1VecNorm ((π₁ s).toProbDist - (π₂ s).toProbDist) := by
  unfold policyL1InfDist; rfl

lemma policyL1InfDist_nonneg (π₁ π₂ : S → PMF A) : 0 ≤ policyL1InfDist π₁ π₂ := by
  let ⟨s₀⟩ := ‹Nonempty S›; rw [policyL1InfDist_def]
  exact (l1VecNorm_nonneg _).trans
    (Finset.le_sup' (fun s : S ↦ l1VecNorm ((π₁ s).toProbDist - (π₂ s).toProbDist))
      (Finset.mem_univ s₀))

lemma l1VecNorm_le_policyL1InfDist (π₁ π₂ : S → PMF A) (s : S) :
    l1VecNorm ((π₁ s).toProbDist - (π₂ s).toProbDist) ≤ policyL1InfDist π₁ π₂ := by
  rw [policyL1InfDist_def]
  exact Finset.le_sup' (fun s : S ↦ l1VecNorm ((π₁ s).toProbDist - (π₂ s).toProbDist))
    (Finset.mem_univ s)

lemma policyL1InfDist_le_iff {π₁ π₂ : S → PMF A} {C : ℝ} : policyL1InfDist π₁ π₂ ≤ C ↔
    ∀ s : S, l1VecNorm ((π₁ s).toProbDist - (π₂ s).toProbDist) ≤ C := by
  rw [policyL1InfDist_def, Finset.sup'_le_iff]
  exact ⟨fun h s ↦ h s (Finset.mem_univ s), fun h s _ ↦ h s⟩

lemma policyL1InfDist_comm (π₁ π₂ : S → PMF A) :
    policyL1InfDist π₁ π₂ = policyL1InfDist π₂ π₁ := by
  simp only [policyL1InfDist_def]; exact congrArg _ (funext fun s ↦ l1VecNorm_sub_comm _ _)
end

private lemma sum_sub_pmf_mul_le (p q Q : A → ℝ) {C : ℝ} (hQ : ∀ a, |Q a| ≤ C) (hC : 0 ≤ C) :
    |∑ a : A, (p a - q a) * Q a| ≤ C * l1VecNorm (p - q) :=
  (abs_sum_sub_mul_le_l1VecNorm_mul_norm p q Q).trans
    ((mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hC).mpr fun a ↦ by
      simpa only [Real.norm_eq_abs] using hQ a) (l1VecNorm_nonneg _)).trans_eq (mul_comm _ _))

section RegularityProofs
variable [Nonempty S] [Nonempty A]

section
variable {P : S → A → PMF S} {r : S → A → ℝ} {h : (A → ℝ) → EReal}
  (hr : IsNormalizedReward r) (hh : IsSimplexMirror h) {π₀ : S → PMF A}
  (hπ₀ : IsPolicyInteriorDom h π₀) {τ γ : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
  {η : ℝ} (hη : 0 < η) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ} (hB : IsOffPolicyBatchParams B c α)
include hr hπ₀ hγ₀ hγ₁ hB

/-- Step 1 of `lem:trajectory-regularity`: uniform bound on vertex Bregman divergences
$D_h(e_a \,\|\, \pi_k(\cdot \mid s))$ along the stochastic PMD iterates. -/
theorem bregmanDivergence_vertex_stochPolicy_le (k : ℕ) (ω : BehaviorPath A S) (s : S) (a : A) :
    bregmanDivergence (fun z ↦ (h z).toReal) (simplexUnitVec a)
        (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω s).toProbDist ≤
      max (Finset.univ.sup' Finset.univ_nonempty fun sa : S × A ↦ bregmanDivergence
          (fun z ↦ (h z).toReal) (simplexUnitVec sa.2) (π₀ sa.1).toProbDist)
        (2 * (1 + τ * simplexMirrorBound h) / (τ * (1 - γ))) := by
  let M_D : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fun sa : S × A ↦ bregmanDivergence
    (fun z ↦ (h z).toReal) (simplexUnitVec sa.2) (π₀ sa.1).toProbDist)
    (2 * (1 + τ * simplexMirrorBound h) / (τ * (1 - γ)))
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hH := hh.mirrorBound_nonneg
  have htau_M : 2 * (1 + τ * simplexMirrorBound h) / (1 - γ) ≤ τ * M_D := by
    have hmul := mul_le_mul_of_nonneg_left (le_max_right _ _ : _ ≤ M_D) hτ.le
    rwa [show τ * (2 * (1 + τ * simplexMirrorBound h) / (τ * (1 - γ))) =
      2 * (1 + τ * simplexMirrorBound h) / (1 - γ) by field_simp [hτ.ne', h1γ.ne']] at hmul
  induction k with
  | zero => rw [stochPolicy_zero]; exact (Finset.le_sup' (fun sa : S × A ↦ bregmanDivergence
      (fun z ↦ (h z).toReal) (simplexUnitVec sa.2) (π₀ sa.1).toProbDist)
      (Finset.mem_univ (s, a))).trans (le_max_left _ _)
  | succ k ih =>
    let Q_k := stochCritic P r h hh τ γ hτ.le π₀ η hη B c α k ω
    let π_k := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω
    let π' := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω
    have hπ_k := isPolicyInteriorDom_stochPolicy (P := P) (r := r) (γ := γ) hh hτ.le hπ₀ hη B c α
      k ω
    have h3 := (isPMDStep_stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω s).three_point_le
      hh hτ.le hη (isPolicyInteriorDom_iff.mp hπ_k s) (isProbDist_simplexUnitVec a)
    have hD_nn := bregmanStateDiv_nonneg hh hπ_k π' s
    have hl1 : l1VecNorm ((π' s).toProbDist - simplexUnitVec a) ≤ 2 := by
      rw [sub_eq_add_neg]; refine (l1VecNorm_add_le _ _).trans_eq ?_
      rw [l1VecNorm_neg, l1VecNorm_of_isProbDist (π' s).isProbDist_toProbDist,
        l1VecNorm_of_isProbDist (isProbDist_simplexUnitVec a)]; norm_num
    have hlin : ∑ b : A, ((π' s b).toReal - simplexUnitVec a b) * Q_k (s, b) ≤
        2 * ((1 + τ * γ * simplexMirrorBound h) / (1 - γ)) := (le_abs_self _).trans
      ((sum_sub_pmf_mul_le (π' s).toProbDist (simplexUnitVec a) (fun b ↦ Q_k (s, b))
        (fun b ↦ stochCritic_abs_le hr hh hτ.le hγ₀ hγ₁ π₀ hη hB k ω (s, b))
        (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hl1 (by positivity)).trans_eq (mul_comm _ 2)))
    have hreg_next : -(regPolicyVal h π' s) ≤ simplexMirrorBound h := by
      rw [regPolicyVal_apply]
      exact neg_le.mp (abs_le.mp (hh.abs_toReal_le_mirrorBound (π' s).isProbDist_toProbDist)).1
    have hreg_vert : (h (simplexUnitVec a)).toReal ≤ simplexMirrorBound h :=
      (le_abs_self _).trans (hh.abs_toReal_le_mirrorBound (isProbDist_simplexUnitVec a))
    have hid : 2 * ((1 + τ * γ * simplexMirrorBound h) / (1 - γ)) + 2 * τ * simplexMirrorBound h =
        2 * (1 + τ * simplexMirrorBound h) / (1 - γ) := by field_simp [h1γ.ne']; ring
    have hrhs : (∑ b : A, ((π' s b).toReal - simplexUnitVec a b) * Q_k (s, b)) -
        τ * (regPolicyVal h π' s - (h (simplexUnitVec a)).toReal) ≤
        2 * (1 + τ * simplexMirrorBound h) / (1 - γ) := by nlinarith [hlin, hreg_next, hreg_vert]
    have h3_mul := mul_le_mul_of_nonneg_left h3 hη.le
    rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at h3_mul
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < 1 + η * τ)).mp (by
      nlinarith [mul_le_mul_of_nonneg_left hrhs hη.le, ih, mul_le_mul_of_nonneg_left htau_M hη.le])

/-- Step 2 of `lem:trajectory-regularity`: local Lipschitz bound for $h^{\pi_k}(s)$ along the
stochastic PMD trajectory. -/
theorem h_abs_sub_le_trajLipschitz (j k : ℕ) (ω : BehaviorPath A S) (s : S) :
    |regPolicyVal h (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω) s -
        regPolicyVal h (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) s| ≤
      trajLipschitz h π₀ τ γ * l1VecNorm (
        (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω s).toProbDist -
        (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω s).toProbDist) := by
  let π := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α
  have hbd := hh.abs_sub_le_of_bregmanDivergence_vertex_le (π k ω s).isProbDist_toProbDist
    (isPolicyInteriorDom_iff.mp (isPolicyInteriorDom_stochPolicy hh hτ.le hπ₀ hη B c α k ω) s)
    (π j ω s).isProbDist_toProbDist
    (isPolicyInteriorDom_iff.mp (isPolicyInteriorDom_stochPolicy hh hτ.le hπ₀ hη B c α j ω) s)
    (bregmanDivergence_vertex_stochPolicy_le hr hh hπ₀ hτ hγ₀ hγ₁ hη hB k ω s)
    (bregmanDivergence_vertex_stochPolicy_le hr hh hπ₀ hτ hγ₀ hγ₁ hη hB j ω s)
  rw [regPolicyVal_apply, regPolicyVal_apply, trajLipschitz_def]; exact hbd.trans_eq (by ring)
end

section
variable {P : S → A → PMF S} {r : S → A → ℝ} {h : (A → ℝ) → EReal}
  (hr : IsNormalizedReward r) (hh : IsSimplexMirror h) {lam : ℝ}
  (hsc : IsSimplexStrongConvex h lam) {π₀ : S → PMF A} (hπ₀ : IsPolicyInteriorDom h π₀)
  {τ γ : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {η : ℝ} (hη : 0 < η) {B : ℕ → ℕ}
  {c : ℕ → ℕ → ℝ} {α : ℝ} (hB : IsOffPolicyBatchParams B c α)
include hr hsc hπ₀ hγ₀ hγ₁ hB

/-- Step 3 of `lem:trajectory-regularity` (statewise):
$\|\pi_{k+1}(\cdot \mid s) - \pi_k(\cdot \mid s)\|_1 \le
\frac{\eta}{\lambda}\left(\frac{1 + \tau\gamma H_h}{1 - \gamma} + \tau L_h\right)$. -/
theorem l1VecNorm_stochPolicy_succ_sub_le (k : ℕ) (ω : BehaviorPath A S) (s : S) :
    l1VecNorm ((stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω s).toProbDist -
        (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω s).toProbDist) ≤
      (η / lam) * ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) := by
  let Q_k := stochCritic P r h hh τ γ hτ.le π₀ η hη B c α k ω
  let π_k := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω
  let π' := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω
  let d : ℝ := l1VecNorm ((π' s).toProbDist - (π_k s).toProbDist)
  let C : ℝ := (1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hH := hh.mirrorBound_nonneg; have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
  by_cases hd0 : d = 0
  · change d ≤ (η / lam) * C; rw [hd0]; positivity
  · have hd_pos : 0 < d := lt_of_le_of_ne (l1VecNorm_nonneg _) (Ne.symm hd0)
    have hπ_k := isPolicyInteriorDom_stochPolicy (P := P) (r := r) (γ := γ) hh hτ.le hπ₀ hη B c α
      k ω
    have hπ' := isPolicyInteriorDom_stochPolicy (P := P) (r := r) (γ := γ) hh hτ.le hπ₀ hη B c α
      (k + 1) ω
    have h3 := (isPMDStep_stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω s).three_point_policy_le
      hh hτ.le hη hπ_k π_k
    rw [bregmanStateDiv_self, sub_zero] at h3
    have hsc₁ := bregmanStateDiv_ge_of_isSimplexStrongConvex hsc hh hπ_k π' s
    have hsc₂ := bregmanStateDiv_ge_of_isSimplexStrongConvex hsc hh hπ' π_k s
    rw [l1VecNorm_sub_comm (π_k s).toProbDist (π' s).toProbDist] at hsc₂
    have h1τ : bregmanStateDiv h π' π_k s ≤ (1 + η * τ) * bregmanStateDiv h π' π_k s :=
      le_mul_of_one_le_left (bregmanStateDiv_nonneg hh hπ' π_k s) (by nlinarith [hη.le, hτ.le])
    have hlhs : η⁻¹ * (lam * d ^ 2) ≤
        η⁻¹ * (bregmanStateDiv h π_k π' s + (1 + η * τ) * bregmanStateDiv h π' π_k s) :=
      mul_le_mul_of_nonneg_left (by linarith [hsc₁, hsc₂, h1τ]) (inv_nonneg.mpr hη.le)
    have hlin : ∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Q_k (s, a) ≤
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ)) * d := (le_abs_self _).trans
      (sum_sub_pmf_mul_le (π' s).toProbDist (π_k s).toProbDist (fun a ↦ Q_k (s, a))
        (fun a ↦ stochCritic_abs_le hr hh hτ.le hγ₀ hγ₁ π₀ hη hB k ω (s, a)) (by positivity))
    have hlip := h_abs_sub_le_trajLipschitz (P := P) hr hh hπ₀ hτ hγ₀ hγ₁ hη hB (k + 1) k ω s
    have hreg : -(τ * (regPolicyVal h π' s - regPolicyVal h π_k s)) ≤
        τ * trajLipschitz h π₀ τ γ * d := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_le.mp (abs_le.mp hlip).1) hτ.le]
    have hpow : d * (η⁻¹ * lam * d) ≤ d * C := by
      have hrhs : ∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Q_k (s, a) -
          τ * (regPolicyVal h π' s - regPolicyVal h π_k s) ≤ C * d := by dsimp only [C]; linarith
      linarith [hlhs.trans (h3.trans hrhs),
        show d * (η⁻¹ * lam * d) = η⁻¹ * (lam * d ^ 2) by ring, show d * C = C * d by ring]
    have hfin := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hpow hd_pos)
      (div_nonneg hη.le hlam.le)
    rwa [show (η / lam) * (η⁻¹ * lam * d) = d by field_simp [hη.ne', hlam.ne']] at hfin

/-- Step 3 of `lem:trajectory-regularity`:
$\|\pi_{k+1} - \pi_k\|_{1,\infty} \le
\frac{\eta}{\lambda}\left(\frac{1 + \tau\gamma H_h}{1 - \gamma} + \tau L_h\right)$. -/
theorem policy_l1_inf_sub_le (k : ℕ) (ω : BehaviorPath A S) :
    policyL1InfDist (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω)
        (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) ≤
      (η / lam) * ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) :=
  policyL1InfDist_le_iff.mpr fun s ↦
    l1VecNorm_stochPolicy_succ_sub_le hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB k ω s
end

section
variable {P : S → A → PMF S} {r : S → A → ℝ} {h : (A → ℝ) → EReal}
  (hr : IsNormalizedReward r) (hh : IsSimplexMirror h) {π₀ : S → PMF A}
  (hπ₀ : IsPolicyInteriorDom h π₀) {τ γ : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
  {η : ℝ} (hη : 0 < η) {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ} (hB : IsOffPolicyBatchParams B c α)
include hr hπ₀ hB

/-- Auxiliary state-value variation bound along the stochastic PMD iterates. -/
theorem regPolicyValue_sub_norm_le (k : ℕ) (ω : BehaviorPath A S) :
    ‖regPolicyValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω) -
        regPolicyValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω)‖ ≤
      ‖regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω) -
          regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω)‖ +
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) *
          policyL1InfDist (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω)
            (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) := by
  let π_k := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω
  let π' := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω
  let Q_k := regPolicyQValue P r h τ hγ₀ hγ₁ π_k; let Q' := regPolicyQValue P r h τ hγ₀ hγ₁ π'
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hH := hh.mirrorBound_nonneg
  have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁; have hD := policyL1InfDist_nonneg π' π_k
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, regPolicyValue_eq_sum_regPolicyQValue P r h τ hγ₀ hγ₁ π' s,
    regPolicyValue_eq_sum_regPolicyQValue P r h τ hγ₀ hγ₁ π_k s,
    show ((∑ a : A, (π' s a).toReal * Q' (s, a)) - τ * regPolicyVal h π' s) -
        ((∑ a : A, (π_k s a).toReal * Q_k (s, a)) - τ * regPolicyVal h π_k s) =
      (∑ a : A, (π' s a).toReal * (Q' (s, a) - Q_k (s, a))) +
        (∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Q_k (s, a)) -
        τ * (regPolicyVal h π' s - regPolicyVal h π_k s) by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]; ring]
  have h1 : |∑ a : A, (π' s a).toReal * (Q' (s, a) - Q_k (s, a))| ≤ ‖Q' - Q_k‖ :=
    abs_sum_pmf_mul_le (π' s) _ fun a ↦ by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (G := fun _ ↦ ℝ) (Q' - Q_k) (s, a)
  have h2 : |∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Q_k (s, a)| ≤
      ((1 + τ * γ * simplexMirrorBound h) / (1 - γ)) * policyL1InfDist π' π_k :=
    (sum_sub_pmf_mul_le (π' s).toProbDist (π_k s).toProbDist (fun a ↦ Q_k (s, a))
      (fun a ↦ abs_regPolicyQValue_le hr hh hτ.le hγ₀ hγ₁ π_k (s, a)) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (l1VecNorm_le_policyL1InfDist π' π_k s) (by positivity))
  have h3 : |τ * (regPolicyVal h π' s - regPolicyVal h π_k s)| ≤
      τ * trajLipschitz h π₀ τ γ * policyL1InfDist π' π_k := by
    rw [abs_mul, abs_of_nonneg hτ.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h_abs_sub_le_trajLipschitz hr hh hπ₀ hτ hγ₀ hγ₁ hη hB
      (k + 1) k ω s).trans (mul_le_mul_of_nonneg_left (l1VecNorm_le_policyL1InfDist π' π_k s) hL))
      hτ.le
  have hadd := abs_add_le (∑ a : A, (π' s a).toReal * (Q' (s, a) - Q_k (s, a)))
    (∑ a : A, ((π' s a).toReal - (π_k s a).toReal) * Q_k (s, a))
  exact (abs_sub _ _).trans (by linarith [hadd, h1, h2, h3])

/-- Step 4 of `lem:trajectory-regularity`:
$\|Q_\tau^{\pi_{k+1}} - Q_\tau^{\pi_k}\|_\infty \le
\frac{\gamma}{1 - \gamma}\left(\frac{1 + \tau\gamma H_h}{1 - \gamma} + \tau L_h\right)
\|\pi_{k+1} - \pi_k\|_{1,\infty}$. -/
theorem regPolicyQValue_sub_norm_le (k : ℕ) (ω : BehaviorPath A S) :
    ‖regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω) -
        regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω)‖ ≤
      (γ / (1 - γ)) * ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) *
        policyL1InfDist (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω)
          (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω) := by
  let π_k := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α k ω
  let π' := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (k + 1) ω
  let V_k := regPolicyValue P r h τ hγ₀ hγ₁ π_k; let V' := regPolicyValue P r h τ hγ₀ hγ₁ π'
  let Q_k := regPolicyQValue P r h τ hγ₀ hγ₁ π_k; let Q' := regPolicyQValue P r h τ hγ₀ hγ₁ π'
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hQ_le_V : ‖Q' - Q_k‖ ≤ γ * ‖V' - V_k‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun sa ↦ ?_
    dsimp only [Q', Q_k]
    rw [Pi.sub_apply, Real.norm_eq_abs, regPolicyQValue_eq_bellmanActionVal P r h τ hγ₀ hγ₁ π' sa,
      regPolicyQValue_eq_bellmanActionVal P r h τ hγ₀ hγ₁ π_k sa, bellmanActionVal_def,
      bellmanActionVal_def, show (r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * V' s') -
        (r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * V_k s') =
        γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * (V' s' - V_k s') by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring, abs_mul, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (P sa.1 sa.2) (fun s' ↦ V' s' - V_k s')
      fun s' ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (G := fun _ ↦ ℝ) (V' - V_k) s') hγ₀
  have hV := regPolicyValue_sub_norm_le (P := P) hr hh hπ₀ hτ hγ₀ hγ₁ hη hB k ω
  have hmul : (1 - γ) * ‖Q' - Q_k‖ ≤ γ * (((1 + τ * γ * simplexMirrorBound h) / (1 - γ) +
      τ * trajLipschitz h π₀ τ γ) * policyL1InfDist π' π_k) := by
    nlinarith [mul_le_mul_of_nonneg_left hV hγ₀]
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1γ.le)
  rw [← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul] at hdiv
  simpa only [div_eq_inv_mul, mul_assoc] using hdiv
end
end RegularityProofs
end TrajectoryRegularity

/-! ### 2. Conditional Bias of the Stochastic Critic Error (`lem:stochastic-error-bound`) -/

section StochasticErrorBound
variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Conditional expectation of one sampled TD increment $\delta_t^k(s, a)$ given $\mathcal{H}_k$. -/
theorem condExp_stochTDInc_eq (P : S → A → PMF S) (π_b : S → PMF A) (s₀ : S) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (hh : IsSimplexMirror h) (τ γ : ℝ) (hτ : 0 ≤ τ) (π₀ : S → PMF A)
    {η : ℝ} (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ) (k t : ℕ) (sa : S × A) :
    (behaviorPathMeasure P π_b s₀)[fun ω ↦ stochTDInc r h τ γ B
        (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω)
        (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω) k t ω sa | histFiltration A S B k] =ᵐ[
      behaviorPathMeasure P π_b s₀] fun ω ↦
        (stateTransitionMatrix P π_b ^ t) (sampleState B k 0 ω) sa.1 * (π_b sa.1 sa.2).toReal *
          (regQBellmanOp P r h τ γ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω)
            (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) sa -
           stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa) := by
  classical
  let μ := behaviorPathMeasure P π_b s₀; let N := batchOffset B k; let m := N + t
  let Q_k := stochCritic P r h hh τ γ hτ π₀ η hη B c α k
  let π' := stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1)
  have hmc := isMarkovChain_behaviorPathMeasure P π_b s₀; have hNm : N ≤ m := Nat.le_add_right N t
  have htower : μ[fun ω ↦ stochTDInc r h τ γ B (Q_k ω) (π' ω) k t ω sa | Filtration.piLE N] =ᵐ[μ]
      μ[μ[fun ω ↦ stochTDInc r h τ γ B (Q_k ω) (π' ω) k t ω sa | Filtration.piLE m] |
        Filtration.piLE N] :=
    (condExp_condExp_of_le (Filtration.piLE.mono hNm) (Filtration.piLE.le m)).symm
  let G : S → BehaviorPath A S → ℝ := fun s' ω ↦ if (ω m).state = sa.1 then
    r sa.1 sa.2 + γ * (∑ a' : A, (π' ω s' a').toReal * Q_k ω (s', a')) -
      τ * γ * regPolicyVal h (π' ω) s' - Q_k ω sa else 0
  let φ : S → BehaviorStep A S → ℝ := fun s' y ↦
    if y.prevAction.getD (Classical.arbitrary A) = sa.2 ∧ y.state = s' then 1 else 0
  have hdecomp : (fun ω ↦ stochTDInc r h τ γ B (Q_k ω) (π' ω) k t ω sa) =
      ∑ s' : S, fun ω ↦ G s' ω * φ s' (ω (m + 1)) := by
    ext ω; rw [stochTDInc_def, Finset.sum_apply]
    simp only [sampleState_apply, sampleAction_apply, sampleNextState_apply]
    by_cases hs : (ω m).state = sa.1 ∧ (ω (m + 1)).prevAction.getD (Classical.arbitrary A) = sa.2
    · rw [ite_eq_left hs, hs.1, hs.2, Finset.sum_eq_single (ω (m + 1)).state]
      · dsimp only [G, φ]; rw [ite_eq_left hs.1, ite_eq_left ⟨hs.2, rfl⟩, mul_one]
      · intro s' _ hs'; simp [φ, hs'.symm]
      · simp
    · rw [ite_eq_right hs]; symm; refine Finset.sum_eq_zero fun s' _ ↦ ?_
      by_cases hs1 : (ω m).state = sa.1
      · simp [φ, show (ω (m + 1)).prevAction.getD (Classical.arbitrary A) ≠ sa.2 from
          fun h2 ↦ hs ⟨hs1, h2⟩]
      · simp [G, hs1]
  obtain ⟨FQ, hFQ⟩ := factors_prefix_of_le hNm
    (stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k)
  obtain ⟨Fπ, hFπ⟩ := factors_prefix_of_le hNm
    (stochPolicy_succ_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k)
  have hG_pref (s' : S) : ∃ F : (Fin (m + 1) → BehaviorStep A S) → ℝ,
      ∀ ω, G s' ω = F (pathPrefix m ω) :=
    ⟨fun w ↦ if (w (Fin.last m)).state = sa.1 then r sa.1 sa.2 + γ * (∑ a' : A,
      (Fπ w s' a').toReal * FQ w (s', a')) - τ * γ * regPolicyVal h (Fπ w) s' - FQ w sa else 0,
      fun ω ↦ by dsimp only [G, Q_k, π']; rw [hFQ ω, hFπ ω]; simp [pathPrefix_apply]⟩
  have hφ_int (s' : S) : Integrable (fun ω ↦ φ s' (ω (m + 1))) μ :=
    integrable_of_factors_prefix μ (m + 1)
      ⟨fun w ↦ φ s' (w (Fin.last (m + 1))), fun ω ↦ by simp [pathPrefix_apply]⟩
  have hprod_int (s' : S) : Integrable (fun ω ↦ G s' ω * φ s' (ω (m + 1))) μ :=
    let ⟨FG, hFG⟩ := factors_prefix_of_le (Nat.le_succ m) (hG_pref s')
    integrable_of_factors_prefix μ (m + 1)
      ⟨fun w ↦ FG w * φ s' (w (Fin.last (m + 1))), fun ω ↦ by simp [hFG ω, pathPrefix_apply]⟩
  have hcond_step (s' : S) : μ[fun ω ↦ φ s' (ω (m + 1)) | Filtration.piLE m] =ᵐ[μ]
      fun ω ↦ (π_b (ω m).state sa.2).toReal * (P (ω m).state sa.2 s').toReal := by
    have hmc1 := hmc.condExp_add m 1 (measurable_of_finite (φ s')) ⟨1, fun y ↦ by
      dsimp only [φ]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num⟩
    filter_upwards [hmc1] with ω hω
    rw [hω, pow_one, integral_behaviorStepKernel, Finset.sum_eq_single sa.2]
    · rw [Finset.sum_eq_single s'] <;> simp +contextual [φ]
    · intro a' _ ha'; rw [Finset.sum_eq_zero (fun _ _ ↦ by simp [φ, ha']), mul_zero]
    · simp
  have hm_eq : μ[fun ω ↦ stochTDInc r h τ γ B (Q_k ω) (π' ω) k t ω sa | Filtration.piLE m] =ᵐ[μ]
      fun ω ↦ (if (ω m).state = sa.1 then (1 : ℝ) else 0) * ((π_b sa.1 sa.2).toReal *
        (regQBellmanOp P r h τ γ (π' ω) (Q_k ω) sa - Q_k ω sa)) := by
    rw [hdecomp]
    have hpull (s' : S) : μ[fun ω ↦ G s' ω * φ s' (ω (m + 1)) | Filtration.piLE m] =ᵐ[μ]
        fun ω ↦ G s' ω * ((π_b (ω m).state sa.2).toReal * (P (ω m).state sa.2 s').toReal) := by
      have hp := condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_piLE_of_factors_prefix m (hG_pref s')) (hprod_int s') (hφ_int s')
      change μ[fun ω ↦ G s' ω * φ s' (ω (m + 1)) | Filtration.piLE m] =ᵐ[μ]
        fun ω ↦ G s' ω * μ[fun ω' ↦ φ s' (ω' (m + 1)) | Filtration.piLE m] ω at hp
      filter_upwards [hp, hcond_step s'] with ω h1 h2; rw [h1, h2]
    filter_upwards [condExp_finsetSum (μ := μ) (s := Finset.univ) (fun s' _ ↦ hprod_int s')
      (Filtration.piLE m), ae_all_iff.mpr hpull] with ω hsumω hpullω
    rw [hsumω, Finset.sum_apply]; simp_rw [hpullω]
    by_cases hs1 : (ω m).state = sa.1
    · rw [ite_eq_left hs1, one_mul]; simp only [G, hs1, ite_true, regQBellmanOp_apply,
        bellmanActionVal_def]
      rw [show r sa.1 sa.2 + γ * (∑ s' : S, (P sa.1 sa.2 s').toReal * ((∑ a' : A,
            (π' ω s' a').toReal * Q_k ω (s', a')) - τ * regPolicyVal h (π' ω) s')) - Q_k ω sa =
          (∑ s' : S, (P sa.1 sa.2 s').toReal * (r sa.1 sa.2 - Q_k ω sa)) + γ * ∑ s' : S,
            (P sa.1 sa.2 s').toReal * ((∑ a' : A, (π' ω s' a').toReal * Q_k ω (s', a')) -
              τ * regPolicyVal h (π' ω) s') by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]; ring]
      simp_rw [mul_add, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s' _ ↦ by simp_rw [← Finset.mul_sum]; ring
    · rw [ite_eq_right hs1, zero_mul]; exact Finset.sum_eq_zero fun s' _ ↦ by simp [G, hs1]
  let H_fac : BehaviorPath A S → ℝ := fun ω ↦
    (π_b sa.1 sa.2).toReal * (regQBellmanOp P r h τ γ (π' ω) (Q_k ω) sa - Q_k ω sa)
  have hH_pref : ∃ F : (Fin (N + 1) → BehaviorStep A S) → ℝ, ∀ ω, H_fac ω = F (pathPrefix N ω) :=
    let ⟨FQ0, hFQ0⟩ := stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
    let ⟨Fπ0, hFπ0⟩ := stochPolicy_succ_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
    ⟨fun w ↦ (π_b sa.1 sa.2).toReal * (regQBellmanOp P r h τ γ (Fπ0 w) (FQ0 w) sa - FQ0 w sa),
      fun ω ↦ by dsimp only [H_fac, Q_k, π']; rw [hFQ0 ω, hFπ0 ω]⟩
  let ψ₀ : S → ℝ := fun s ↦ if s = sa.1 then 1 else 0
  have hprod2_int : Integrable (fun ω ↦ ψ₀ (ω m).state * H_fac ω) μ :=
    let ⟨FH, hFH⟩ := hH_pref; integrable_of_factors_prefix μ m
      ⟨fun w ↦ ψ₀ (w (Fin.last m)).state * FH (prefixLift hNm w),
        fun ω ↦ by simp [hFH ω, pathPrefix_apply]⟩
  have hpull2 := condExp_mul_of_stronglyMeasurable_right
    (stronglyMeasurable_piLE_of_factors_prefix N hH_pref) hprod2_int
    (integrable_of_factors_prefix μ m
      ⟨fun w ↦ ψ₀ (w (Fin.last m)).state, fun ω ↦ by simp [pathPrefix_apply]⟩)
  have hψ_ce : μ[fun ω ↦ ψ₀ (ω m).state | Filtration.piLE N] =ᵐ[μ]
      fun ω ↦ (stateTransitionMatrix P π_b ^ t) (sampleState B k 0 ω) sa.1 := by
    have hmct := hmc.condExp_add N t (measurable_of_finite fun y : BehaviorStep A S ↦ ψ₀ y.state)
      ⟨1, fun y ↦ by dsimp only [ψ₀]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num⟩
    filter_upwards [hmct] with ω hω
    change μ[fun ω' ↦ ψ₀ (ω' m).state | Filtration.piLE N] ω = _
    rw [hω, integral_pow_behaviorStepKernel_state P π_b t (ω N) ψ₀, Finset.sum_eq_single sa.1]
    · simp [ψ₀, sampleState_apply, N]
    · intro s' _ hs'; simp [ψ₀, hs']
    · simp
  rw [histFiltration_def]
  filter_upwards [htower.trans (condExp_congr_ae hm_eq), hpull2, hψ_ce] with ω h1 h2 h3
  have h12 : μ[fun ω' ↦ stochTDInc r h τ γ B (Q_k ω') (π' ω') k t ω' sa | Filtration.piLE N] ω =
      (μ[fun ω' ↦ ψ₀ (ω' m).state | Filtration.piLE N] ω) * H_fac ω := by
    simpa only [Pi.mul_apply, ψ₀] using h1.trans h2
  rw [h12, h3]; dsimp only [H_fac, Q_k, π']; ring

variable [Nonempty S]

/-- Exact conditional-expectation identity for the centered one-sample error $\omega_t^k(s, a)$. -/
theorem condExp_stochError_eq (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) (s₀ : S) (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ γ : ℝ)
    (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ) (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η)
    (hh : IsSimplexMirror h) (hτ : 0 ≤ τ) (k t : ℕ) (sa : S × A) :
    (behaviorPathMeasure P π_b s₀)[
        fun ω ↦ stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω sa
        | histFiltration A S B k] =ᵐ[behaviorPathMeasure P π_b s₀]
      fun ω ↦ ((stateTransitionMatrix P π_b ^ t) (sampleState B k 0 ω) sa.1 -
          behaviorStatState P π_b hErg sa.1) * (π_b sa.1 sa.2).toReal *
          (regQBellmanOp P r h τ γ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω)
            (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) sa -
           stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa) := by
  let μ := behaviorPathMeasure P π_b s₀; let Q_k := stochCritic P r h hh τ γ hτ π₀ η hη B c α k
  let π' := stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1)
  let G : BehaviorPath A S → ℝ := fun ω ↦
    behaviorStatSA P π_b hErg sa * (regQBellmanOp P r h τ γ (π' ω) (Q_k ω) sa - Q_k ω sa)
  have hG_pref : ∃ F : (Fin (batchOffset B k + 1) → BehaviorStep A S) → ℝ,
      ∀ ω, G ω = F (pathPrefix (batchOffset B k) ω) :=
    let ⟨FQ, hFQ⟩ := stochCritic_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
    let ⟨Fπ, hFπ⟩ := stochPolicy_succ_factors_prefix P r h hh τ γ hτ π₀ η hη B c α k
    ⟨fun w ↦ behaviorStatSA P π_b hErg sa * (regQBellmanOp P r h τ γ (Fπ w) (FQ w) sa - FQ w sa),
      fun ω ↦ by dsimp only [G, Q_k, π']; rw [hFQ ω, hFπ ω]⟩
  have hG_int := integrable_of_factors_prefix μ (batchOffset B k) hG_pref
  have hce_G := condExp_of_stronglyMeasurable (histFiltration_le A S B k)
    (stronglyMeasurable_histFiltration_of_factors_prefix B k hG_pref) hG_int
  have hsub := condExp_sub (integrable_stochTDInc μ P r h hh τ γ hτ π₀ η hη B c α k t sa)
    hG_int (histFiltration A S B k)
  rw [show (fun ω ↦ stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω sa) =
      (fun ω ↦ stochTDInc r h τ γ B (Q_k ω) (π' ω) k t ω sa) - G from
    funext fun ω ↦ by rw [stochError_def]; rfl]
  filter_upwards [hsub, condExp_stochTDInc_eq P π_b s₀ r h hh τ γ hτ π₀ hη B c α k t sa] with
    ω hsubω htdω
  rw [hsubω, Pi.sub_apply, htdω, hce_G]; dsimp only [G, Q_k, π']; rw [behaviorStatSA_apply]; ring

section
variable {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b) (s₀ : S)
  {r : S → A → ℝ} (hr : IsNormalizedReward r) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
  {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) {η : ℝ} (hη : 0 < η)
  {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ} (hB : IsOffPolicyBatchParams B c α) {m_b κ_b : ℝ}
  (hmix : ∀ (t : ℕ) (s : S), tvDistVec (fun s' ↦ (stateTransitionMatrix P π_b ^ t) s s')
    (behaviorStatState P π_b hErg) ≤ m_b * κ_b ^ t)
include hr hγ₀ hγ₁ hB hmix

/-- Conditional bias bound for a single sample error $\omega_t^k(s, a)$. -/
theorem ae_abs_condExp_stochError_le (k t : ℕ) (sa : S × A) :
    ∀ᵐ ω ∂(behaviorPathMeasure P π_b s₀), |(behaviorPathMeasure P π_b s₀)[
        fun ω' ↦ stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω' sa
        | histFiltration A S B k] ω| ≤
      (2 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) * κ_b ^ t := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hH := hh.mirrorBound_nonneg
  let M : ℝ := (1 + τ * γ * simplexMirrorBound h) / (1 - γ)
  filter_upwards [condExp_stochError_eq P π_b hErg s₀ r h τ γ B c α π₀ hη hh hτ k t sa] with ω hω
  rw [hω, abs_mul, abs_mul]
  have hmix_pt := abs_pow_stateTransitionMatrix_sub_behaviorStatState_le hErg hmix t
    (sampleState B k 0 ω) sa.1
  have hπ_bd : |(π_b sa.1 sa.2).toReal| ≤ 1 :=
    (abs_of_nonneg ENNReal.toReal_nonneg).trans_le ((π_b sa.1).isProbDist_toProbDist.le_one sa.2)
  have hQ_diff : |regQBellmanOp P r h τ γ (stochPolicy P r h hh τ γ hτ π₀ η hη B c α (k + 1) ω)
      (stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω) sa -
      stochCritic P r h hh τ γ hτ π₀ η hη B c α k ω sa| ≤ 2 * M := (abs_sub _ _).trans <| by
    linarith [abs_regQBellmanOp_stochCritic_le (P := P) hr hh hτ hγ₀ hγ₁ π₀ hη hB k ω sa,
      stochCritic_abs_le (P := P) hr hh hτ hγ₀ hγ₁ π₀ hη hB k ω sa]
  have hκt : 0 ≤ m_b * κ_b ^ t := (abs_nonneg _).trans hmix_pt
  exact (mul_le_mul (mul_le_mul hmix_pt hπ_bd (abs_nonneg _) hκt) hQ_diff (abs_nonneg _)
    (mul_nonneg hκt zero_le_one)).trans_eq (by dsimp only [M]; ring)

/-- **Conditional bias of the stochastic critic error**:
almost surely, $\left|\mathbb{E}[\bar{\omega}_k(s, a) \mid \mathcal{H}_k]\right| \le
\frac{2 m_b (1 + \tau\gamma H_h)}{1 - \gamma} \sum_{t=0}^{B_k - 1} c_t^k \kappa_b^t$. -/
theorem ae_abs_condExp_stochAvgError_le (k : ℕ) (sa : S × A) :
    ∀ᵐ ω ∂(behaviorPathMeasure P π_b s₀), |(behaviorPathMeasure P π_b s₀)[
        fun ω' ↦ stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω' sa
        | histFiltration A S B k] ω| ≤
      (2 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) *
        ∑ t ∈ Finset.range (B k), c k t * κ_b ^ t := by
  let μ := behaviorPathMeasure P π_b s₀
  let C : ℝ := 2 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)
  have hsum_ce := condExp_finsetSum (μ := μ) (s := Finset.range (B k)) (fun t _ ↦
    (integrable_stochError μ P π_b hErg r h τ γ B c α π₀ hη hh hτ k t sa).const_mul (c k t))
    (histFiltration A S B k)
  have hae_smul : ∀ᵐ ω ∂μ, ∀ t : ℕ, μ[fun ω' ↦ c k t *
      stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω' sa | histFiltration A S B k] ω =
      c k t * μ[fun ω' ↦ stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω' sa
        | histFiltration A S B k] ω := ae_all_iff.mpr fun t ↦
    (condExp_smul (μ := μ) (c k t) (fun ω' ↦ stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t
      ω' sa) (histFiltration A S B k)).mono fun _ hω ↦ by simpa only [Pi.smul_def, smul_eq_mul]
  rw [show (fun ω' ↦ stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω' sa) =
      ∑ t ∈ Finset.range (B k), fun ω' ↦ c k t *
        stochError P π_b hErg r h τ γ B c α π₀ hη hh hτ k t ω' sa from
    funext fun ω' ↦ by simp only [stochAvgError_apply, Finset.sum_apply]]
  filter_upwards [hsum_ce, hae_smul, ae_all_iff.mpr fun t ↦
    ae_abs_condExp_stochError_le hErg s₀ hr hh hτ hγ₀ hγ₁ π₀ hη hB hmix k t sa] with
    ω hsumω hsmulω hbdω
  rw [hsumω, Finset.sum_apply, Finset.sum_congr rfl fun t _ ↦ hsmulω t]
  calc |∑ t ∈ Finset.range (B k), c k t * μ[fun ω' ↦ stochError P π_b hErg r h τ γ B c α π₀ hη
          hh hτ k t ω' sa | histFiltration A S B k] ω|
      ≤ ∑ t ∈ Finset.range (B k), |c k t * μ[fun ω' ↦ stochError P π_b hErg r h τ γ B c α π₀ hη
          hh hτ k t ω' sa | histFiltration A S B k] ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range (B k), c k t * (C * κ_b ^ t) := Finset.sum_le_sum fun t ht ↦ by
        have hct := hB.weight_nonneg (Finset.mem_range.mp ht)
        rw [abs_mul, abs_of_nonneg hct]; exact mul_le_mul_of_nonneg_left (hbdω t) hct
    _ = C * ∑ t ∈ Finset.range (B k), c k t * κ_b ^ t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Uniform supremum-norm conditional bias bound
$\|\mathbb{E}[\bar{\omega}_k \mid \mathcal{H}_k]\|_\infty \le
\frac{2 m_b (1 + \tau\gamma H_h)}{1 - \gamma} \sum_{t=0}^{B_k - 1} c_t^k \kappa_b^t$. -/
theorem ae_norm_condExp_stochAvgError_le (k : ℕ) :
    ∀ᵐ ω ∂(behaviorPathMeasure P π_b s₀), ‖fun sa : S × A ↦ (behaviorPathMeasure P π_b s₀)[
        fun ω' ↦ stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω' sa
        | histFiltration A S B k] ω‖ ≤
      (2 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) *
        ∑ t ∈ Finset.range (B k), c k t * κ_b ^ t := by
  filter_upwards [ae_all_iff.mpr fun sa : S × A ↦ ae_abs_condExp_stochAvgError_le hErg s₀ hr hh hτ
    hγ₀ hγ₁ π₀ hη hB hmix k sa] with ω hω
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hω (s₀, a₀)))).mpr fun sa ↦
    by simpa only [Real.norm_eq_abs] using hω sa

/-- Unconditional expectation bound $|\mathbb{E}[\bar{\omega}_k(s, a)]| \le
\frac{2 m_b (1 + \tau\gamma H_h)}{1 - \gamma} \sum_{t=0}^{B_k - 1} c_t^k \kappa_b^t$. -/
theorem abs_integral_stochAvgError_le (k : ℕ) (sa : S × A) :
    |∫ ω, stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω sa
        ∂(behaviorPathMeasure P π_b s₀)| ≤
      (2 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) *
        ∑ t ∈ Finset.range (B k), c k t * κ_b ^ t := by
  let μ := behaviorPathMeasure P π_b s₀
  let f : BehaviorPath A S → ℝ := fun ω ↦ stochAvgError P π_b hErg r h τ γ B c α π₀ hη hh hτ k ω sa
  let C : ℝ := (2 * m_b * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) *
    ∑ t ∈ Finset.range (B k), c k t * κ_b ^ t
  calc |∫ ω, f ω ∂μ|
      = |∫ ω, μ[f | histFiltration A S B k] ω ∂μ| :=
        congrArg abs (integral_condExp (histFiltration_le A S B k)).symm
    _ ≤ ∫ ω, |μ[f | histFiltration A S B k] ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ω : BehaviorPath A S, C ∂μ := integral_mono_ae integrable_condExp.abs
        (integrable_const C) (ae_abs_condExp_stochAvgError_le hErg s₀ hr hh hτ hγ₀ hγ₁ π₀ hη hB
          hmix k sa)
    _ = C := by simp [integral_const]
end
end StochasticErrorBound
end Papers.arxiv_2609_39837
end
end
