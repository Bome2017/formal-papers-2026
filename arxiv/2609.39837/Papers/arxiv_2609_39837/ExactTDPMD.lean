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

public import Papers.arxiv_2609_39837.ExactTDPMDResolvent

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact Diagonal TD–PMD: Global Linear Convergence, Pointwise Q, Policy, and Unregularized Rates

Formalization of the main convergence theorems and corollaries in Section 3 and Appendix A of
Qipei Chen, Wenye Li, Yule Sun, and Ke Wei,
*Fast Regularized Policy Mirror Descent with One-Step TD Updates* (`arXiv:2609.39837v1`).

## Main declarations

- Weighted potential recursion & main theorem: `diagPotential_succ_le`,
  `diagPotential_le_diagIteratedConst`, `value_gap_le_diagIteratedConst`,
  `value_gap_le_diagIteratedConst_stationary`, `value_gap_le_pow_mul_diagPotential_of_weight_one`,
  `value_gap_le_pow_mul_diagPotential_stationary_of_weight_one`,
  `value_gap_le_diagIteratedConst_midpoint`.
- Corollaries: `q_value_gap_le_diagIteratedConst`, `policy_l1_sq_le_diagIteratedConst`,
  `unregularized_constant_stepsize_avg_rate`, `unregularized_increasing_stepsize_rate`.

## Source correspondence

Corresponds to `exact-TD-PMD.tex` and `appendix.tex`:
, ,
, ,
, and .

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Weighted Potential Recursion and Global Linear Convergence -/

section Convergence
variable {S A : Type*} [Fintype S] [Fintype A]

private lemma max_mul_inv_add_eq (γEff : ℝ) {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) :
    max γEff (1 + η * τ)⁻¹ * (η⁻¹ + τ) = max (γEff * (η⁻¹ + τ)) η⁻¹ := by
  have hden : 0 < 1 + η * τ := by positivity
  rw [max_mul_of_nonneg _ _ (by positivity)]; congr 1; field_simp [hη.ne', hden.ne']

private lemma sum_prob_mul_add {X : Type*} [Fintype X] (ν : PMF X) (f : X → ℝ) (c : ℝ) :
    ∑ x : X, (ν x).toReal * (f x + c) = (∑ x : X, (ν x).toReal * f x) + c := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma sum_sa_prob_mul_add (ν : PMF S) (π : S → PMF A) (f : S × A → ℝ) (c : ℝ) :
    ∑ s : S, ∑ a : A, (ν s).toReal * (π s a).toReal * (f (s, a) + c) =
      (∑ s : S, ∑ a : A, (ν s).toReal * (π s a).toReal * f (s, a)) + c := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one, one_mul]

section WithNonempty
variable [Nonempty S] [Nonempty A]

private lemma diagWeight_mul_diagCriticTerm_bounds {w : S × A → ℝ} (hw : IsDiagWeight w)
    (ν : PMF S) (π : S → PMF A) {QStar Q : S × A → ℝ} {δ : ℝ}
    (hle : ∀ sa, 0 ≤ QStar sa - Q sa + δ) :
    diagWeightMin w * diagCriticTerm w ν π QStar Q δ ≤
        (∑ s : S, ∑ a : A, (ν s).toReal * (π s a).toReal * (QStar (s, a) - Q (s, a))) + δ ∧
      (∑ s : S, ∑ a : A, (ν s).toReal * (π s a).toReal * (QStar (s, a) - Q (s, a))) + δ ≤
        diagWeightMax w * diagCriticTerm w ν π QStar Q δ := by
  rw [← sum_sa_prob_mul_add ν π (fun sa ↦ QStar sa - Q sa) δ, diagCriticTerm_def,
    Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun s _ ↦ ?_, Finset.sum_le_sum fun s _ ↦ ?_⟩ <;>
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
      have hnn : 0 ≤ (ν s).toReal * (π s a).toReal * (QStar (s, a) - Q (s, a) + δ) :=
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hle (s, a))
      first
      | linarith [mul_le_mul_of_nonneg_left ((div_le_one (hw.pos (s, a))).mpr
          (diagWeightMin_le w (s, a))) hnn, show diagWeightMin w * ((ν s).toReal *
            (π s a).toReal / w (s, a) * (QStar (s, a) - Q (s, a) + δ)) = (ν s).toReal *
            (π s a).toReal * (QStar (s, a) - Q (s, a) + δ) * (diagWeightMin w / w (s, a)) by ring]
      | linarith [mul_le_mul_of_nonneg_left ((one_le_div (hw.pos (s, a))).mpr
          (le_diagWeightMax w (s, a))) hnn, show diagWeightMax w * ((ν s).toReal *
            (π s a).toReal / w (s, a) * (QStar (s, a) - Q (s, a) + δ)) = (ν s).toReal *
            (π s a).toReal * (QStar (s, a) - Q (s, a) + δ) * (diagWeightMax w / w (s, a)) by ring]

omit [Nonempty S] in
private lemma three_point_value_est (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) {πStar : S → PMF A}
    (hπStar : regPolicyValue P r h τ hγ₀ hγ₁ πStar = regOptValue P r hh hτ hγ₀ hγ₁)
    {Q : S × A → ℝ} {πCur πNext : S → PMF A} (hCur : IsPolicyInteriorDom h πCur)
    (hstep : ∀ s, IsPMDStep h Q τ η πCur πNext s) (ν₀ : PMF S) :
    ∑ s : S, (ν₀ s).toReal * (regOptValue P r hh hτ hγ₀ hγ₁ s -
        ((∑ a : A, (πNext s a).toReal * Q (s, a)) - τ * regPolicyVal h πNext s)) +
        (η⁻¹ + τ) * bregmanDistDiv h πNext πStar ν₀ ≤
      (∑ s : S, ∑ a : A, (ν₀ s).toReal * (πStar s a).toReal *
        (regOptQValue P r hh hτ hγ₀ hγ₁ (s, a) - Q (s, a))) +
        η⁻¹ * bregmanDistDiv h πCur πStar ν₀ := by
  have hQStar s a : regPolicyQValue P r h τ hγ₀ hγ₁ πStar (s, a) =
      regOptQValue P r hh hτ hγ₀ hγ₁ (s, a) := by
    rw [regPolicyQValue_eq_bellmanActionVal, hπStar, regOptQValue_eq_bellmanActionVal]
  have hpt s : regOptValue P r hh hτ hγ₀ hγ₁ s -
        ((∑ a : A, (πNext s a).toReal * Q (s, a)) - τ * regPolicyVal h πNext s) +
        (η⁻¹ + τ) * bregmanStateDiv h πNext πStar s ≤
      (∑ a : A, (πStar s a).toReal * (regOptQValue P r hh hτ hγ₀ hγ₁ (s, a) - Q (s, a))) +
        η⁻¹ * bregmanStateDiv h πCur πStar s := by
    have hVStar : regOptValue P r hh hτ hγ₀ hγ₁ s = (∑ a : A, (πStar s a).toReal *
        regOptQValue P r hh hτ hγ₀ hγ₁ (s, a)) - τ * regPolicyVal h πStar s := by
      rw [← hπStar, regPolicyValue_eq_sum_regPolicyQValue]; simp_rw [hQStar]
    have h3 := (hstep s).three_point_policy_le hh hτ hη hCur πStar
    have hDnn := mul_nonneg (inv_pos.mpr hη).le (bregmanStateDiv_nonneg hh hCur πNext s)
    rw [mul_sub, mul_add, ← mul_assoc, show η⁻¹ * (1 + η * τ) = η⁻¹ + τ by
      rw [mul_add, mul_one, inv_mul_cancel_left₀ hη.ne']] at h3
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib] at h3 ⊢; rw [hVStar]; linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦
    mul_le_mul_of_nonneg_left (hpt s) (ENNReal.toReal_nonneg (a := ν₀ s))
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, bregmanDistDiv_apply] at hsum ⊢
  have h1 s : (ν₀ s).toReal * ((η⁻¹ + τ) * bregmanStateDiv h πNext πStar s) =
      (η⁻¹ + τ) * ((ν₀ s).toReal * bregmanStateDiv h πNext πStar s) := by ring
  have h2 s : (ν₀ s).toReal * (η⁻¹ * bregmanStateDiv h πCur πStar s) =
      η⁻¹ * ((ν₀ s).toReal * bregmanStateDiv h πCur πStar s) := by ring
  have h3 s a : (ν₀ s).toReal * ((πStar s a).toReal * (regOptQValue P r hh hτ hγ₀ hγ₁ (s, a) -
      Q (s, a))) = (ν₀ s).toReal * (πStar s a).toReal *
        (regOptQValue P r hh hτ hγ₀ hγ₁ (s, a) - Q (s, a)) := by ring
  simp_rw [h1, h2, h3] at hsum; exact hsum

private lemma next_policy_value_ge_sub_violation (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (τ : ℝ) {γ η : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w)
    {Q : S × A → ℝ} {πCur πNext : S → PMF A} (hCur : IsPolicyInteriorDom h πCur)
    (hstep : ∀ s, IsPMDStep h Q τ η πCur πNext s) (s : S) :
    ((∑ a : A, (πNext s a).toReal * Q (s, a)) - τ * regPolicyVal h πNext s) -
        bellmanViolation P r h τ γ w Q πCur ≤ regPolicyValue P r h τ hγ₀ hγ₁ πNext s := by
  have hsum : (∑ a : A, (πNext s a).toReal * Q (s, a)) -
      bellmanViolation P r h τ γ w Q πCur ≤
      ∑ a : A, (πNext s a).toReal * regPolicyQValue P r h τ hγ₀ hγ₁ πNext (s, a) := by
    rw [sub_eq_add_neg, ← sum_prob_mul_add (πNext s)]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (critic_sub_violation_le_next_regPolicyQValue P r hh τ hγ₀ hγ₁ hη hw hCur hstep (s, a))
      ENNReal.toReal_nonneg
  rw [regPolicyValue_eq_sum_regPolicyQValue]; linarith

private lemma general_corrected_critic_recursion (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w)
    (μ : PMF S) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo γ 1) {πStar : S → PMF A}
    (hπStar : regPolicyValue P r h τ hγ₀ hγ₁ πStar = regOptValue P r hh hτ hγ₀ hγ₁)
    {Q QNext : S × A → ℝ} {πCur πNext : S → PMF A} (hCur : IsPolicyInteriorDom h πCur)
    (hstep : ∀ s, IsPMDStep h Q τ η πCur πNext s)
    (hQNext : ∀ sa, QNext sa = Q sa + w sa * (regQBellmanOp P r h τ γ πNext Q sa - Q sa))
    {δNext : ℝ}
    (hδNext : δNext ≤ (1 - diagWeightMin w * (1 - γ)) * bellmanViolation P r h τ γ w Q πCur)
    {β : ℝ} (hβ₀ : resolventEffectiveDiscount P πStar μ hγ₀ hξ ≤ β) (hβ₁ : β ≤ 1) :
    diagCriticTerm w (resolventVisitation P πStar μ hγ₀ hξ) πStar
        (regOptQValue P r hh hτ hγ₀ hγ₁) QNext δNext ≤
      (1 - diagWeightMin w * (1 - β)) * diagCriticTerm w (resolventVisitation P πStar μ hγ₀ hξ)
          πStar (regOptQValue P r hh hτ hγ₀ hγ₁) Q (bellmanViolation P r h τ γ w Q πCur) +
        β * η⁻¹ * bregmanDistDiv h πCur πStar (resolventVisitation P πStar μ hγ₀ hξ) -
        β * (η⁻¹ + τ) * bregmanDistDiv h πNext πStar (resolventVisitation P πStar μ hγ₀ hξ) +
        (1 - γ) * diagWeightVar w (resolventVisitation P πStar μ hγ₀ hξ) πStar *
          bellmanViolation P r h τ γ w Q πCur := by
  let ν := resolventVisitation P πStar μ hγ₀ hξ
  let γEff := resolventEffectiveDiscount P πStar μ hγ₀ hξ
  let δ := bellmanViolation P r h τ γ w Q πCur
  let QStar := regOptQValue P r hh hτ hγ₀ hγ₁; let VStar := regOptValue P r hh hτ hγ₀ hγ₁
  let VNext s := (∑ a : A, (πNext s a).toReal * Q (s, a)) - τ * regPolicyVal h πNext s
  have hβ_nn := hγ₀.trans ((resolventEffectiveDiscount_mem_Icc P πStar μ hγ₀ hξ).1.trans hβ₀)
  have h3pt := three_point_value_est P r hh hτ hγ₀ hγ₁ hη hπStar hCur hstep ν
  have hVgap_nn s : 0 ≤ VStar s - VNext s + δ := by
    linarith [next_policy_value_ge_sub_violation P r hh τ hγ₀ hγ₁ hη hw hCur hstep s,
      regPolicyValue_le_regOptValue P r hh hτ hγ₀ hγ₁ πNext s]
  have hdist_cmp : (ξ - β) * ∑ s : S, (ν s).toReal * (VStar s - VNext s) - (β - γ) * δ ≤
      (ξ - γ) * ∑ s : S, (μ s).toReal * (VStar s - VNext s) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by linarith : ξ - β ≤ ξ - γEff) ENNReal.toReal_nonneg).trans
        (resolvent_weight_comparison P πStar μ hγ₀ hξ s)) (hVgap_nn s)
    simp only [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] at hsum; linarith
  have hbell s a : QStar (s, a) - regQBellmanOp P r h τ γ πNext Q (s, a) =
      γ * ∑ s' : S, (P s a s').toReal * (VStar s' - VNext s') := by
    dsimp only [QStar, VStar, VNext]; rw [regOptQValue_eq_bellmanActionVal, regQBellmanOp_apply,
      bellmanActionVal_def, bellmanActionVal_def]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hdiff_sum : ∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal *
        (QStar (s, a) - regQBellmanOp P r h τ γ πNext Q (s, a)) =
      ξ * (∑ s : S, (ν s).toReal * (VStar s - VNext s)) -
        (ξ - γ) * ∑ s : S, (μ s).toReal * (VStar s - VNext s) := by
    simp_rw [hbell, mul_assoc, Finset.mul_sum]
    rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have htr := resolvent_transition_eq P πStar μ hγ₀ hξ s'
    rw [vecMul_stateTransitionMatrix] at htr; simp only [PMF.toProbDist_apply] at htr
    have hfac : ∑ s : S, ∑ a : A, (ν s).toReal * ((πStar s a).toReal *
          (γ * ((P s a s').toReal * (VStar s' - VNext s')))) = (γ * ∑ s : S, (ν s).toReal *
          ∑ a : A, (πStar s a).toReal * (P s a s').toReal) * (VStar s' - VNext s') := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac, htr]; ring
  have hlhs_id : ∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal *
        (regQBellmanOp P r h τ γ πNext Q (s, a) - Q (s, a)) =
      (∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal * (QStar (s, a) - Q (s, a))) -
        ξ * (∑ s : S, (ν s).toReal * (VStar s - VNext s)) +
        (ξ - γ) * ∑ s : S, (μ s).toReal * (VStar s - VNext s) := by
    have hsub : ∀ s a, (ν s).toReal * (πStar s a).toReal * (regQBellmanOp P r h τ γ πNext Q
        (s, a) - Q (s, a)) = (ν s).toReal * (πStar s a).toReal * (QStar (s, a) - Q (s, a)) -
        (ν s).toReal * (πStar s a).toReal * (QStar (s, a) - regQBellmanOp P r h τ γ πNext Q
          (s, a)) := fun _ _ ↦ by ring
    simp_rw [hsub, Finset.sum_sub_distrib, hdiff_sum]; ring
  have hB_upd : diagCriticTerm w ν πStar QStar QNext δNext = diagCriticTerm w ν πStar QStar Q δ -
      (∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal *
        (regQBellmanOp P r h τ γ πNext Q (s, a) - Q (s, a))) +
      (δNext - δ) * ∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal / w (s, a) := by
    have hterm s a : (ν s).toReal * (πStar s a).toReal / w (s, a) *
        (QStar (s, a) - QNext (s, a) + δNext) = (ν s).toReal * (πStar s a).toReal / w (s, a) *
        (QStar (s, a) - Q (s, a) + δ) - (ν s).toReal * (πStar s a).toReal *
        (regQBellmanOp P r h τ γ πNext Q (s, a) - Q (s, a)) + (δNext - δ) * ((ν s).toReal *
        (πStar s a).toReal / w (s, a)) := by
      rw [hQNext (s, a)]; field_simp [(hw.pos (s, a)).ne']; ring
    simp only [diagCriticTerm_def, Finset.mul_sum]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hq_nn sa : 0 ≤ QStar sa - Q sa + δ := by
    linarith [critic_sub_violation_le_regOptQValue P r hh hτ hγ₀ hγ₁ hw Q πCur sa]
  have hS_nn : 0 ≤ ∑ s : S, ∑ a : A, (ν s).toReal * (πStar s a).toReal / w (s, a) :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hw.pos (s, a)).le
  have hlhs_ge := mul_le_mul_of_nonneg_left h3pt hβ_nn
  have h1β := mul_le_mul_of_nonneg_left (diagWeight_mul_diagCriticTerm_bounds hw ν πStar hq_nn).1
    (sub_nonneg.mpr hβ₁)
  have hδ_term := mul_le_mul_of_nonneg_right
    (by linarith : δNext - δ ≤ -(diagWeightMin w * (1 - γ)) * δ) hS_nn
  rw [diagWeightVar_def]; linarith

/-- One-step weighted potential recursion. -/
theorem diagPotential_succ_le (P : S → A → PMF S) (r : S → A → ℝ) {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w) (μ : PMF S) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo γ 1) {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A}
    (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η) w QSeq πSeq) (k : ℕ) :
    diagPotential h τ η (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
        w (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
        (regOptPolicy P r hh hτ hγ₀ hγ₁) (πSeq (k + 1)) (regOptQValue P r hh hτ hγ₀ hγ₁)
        (QSeq (k + 1)) (bellmanViolation P r h τ γ w (QSeq (k + 1)) (πSeq (k + 1))) ≤
      diagContraction w (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
          τ η * diagPotential h τ η
          (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ) w
          (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
          (regOptPolicy P r hh hτ hγ₀ hγ₁) (πSeq k) (regOptQValue P r hh hτ hγ₀ hγ₁)
          (QSeq k) (bellmanViolation P r h τ γ w (QSeq k) (πSeq k)) +
        (1 - γ) * diagWeightVar w
          (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
          (regOptPolicy P r hh hτ hγ₀ hγ₁) * bellmanViolation P r h τ γ w (QSeq k) (πSeq k) := by
  let πStar := regOptPolicy P r hh hτ hγ₀ hγ₁; let ν := resolventVisitation P πStar μ hγ₀ hξ
  let γEff := resolventEffectiveDiscount P πStar μ hγ₀ hξ; let β := max γEff (1 + η * τ)⁻¹
  have hγEff := resolventEffectiveDiscount_mem_Icc P πStar μ hγ₀ hξ
  have hden : 0 < 1 + η * τ := by positivity
  have hβ₁ : β ≤ 1 := max_le (hγEff.2.trans_lt hξ.2).le
    (inv_le_one_of_one_le₀ (by linarith [mul_nonneg hη.le hτ]))
  have hCur := halg.isPolicyInteriorDom hh hτ (fun _ ↦ hη) hInit k
  have hrec := general_corrected_critic_recursion P r hh hτ hγ₀ hγ₁ hη hw μ hξ
    (regPolicyValue_regOptPolicy P r hh hτ hγ₀ hγ₁) hCur (halg.pmdStep k) (halg.critic_update k)
    (bellmanViolation_succ_le P r hh τ hγ₀ hγ₁ (fun _ ↦ hη) hw hInit halg hτ k)
    (le_max_left _ _) hβ₁
  have hρ_eq := (diagContraction_eq_one_sub_mul_one_sub_max w γEff hτ hη).symm
  have hβ_eq := max_mul_inv_add_eq γEff hτ hη
  have hcoeff : β * η⁻¹ ≤ diagContraction w γEff τ η * (β * (η⁻¹ + τ)) := by
    rw [show β * η⁻¹ = (1 + η * τ)⁻¹ * (β * (η⁻¹ + τ)) by field_simp [hη.ne', hden.ne']]
    exact mul_le_mul_of_nonneg_right
      (inv_one_add_mul_le_diagContraction hw (hγEff.2.trans_lt hξ.2).le hτ hη)
      (mul_nonneg (hγ₀.trans (hγEff.1.trans (le_max_left _ _))) (by positivity))
  have hD_le := mul_le_mul_of_nonneg_right hcoeff (bregmanDistDiv_nonneg hh hCur πStar ν)
  dsimp only [πStar, ν, γEff, β] at hrec hρ_eq hβ_eq hD_le
  rw [hβ_eq, mul_assoc] at hD_le
  rw [diagPotential_def, diagPotential_def]; rw [hβ_eq, hρ_eq] at hrec; linarith

theorem diagPotential_le_diagIteratedConst (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w)
    (μ : PMF S) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo γ 1) {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A}
    (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η) w QSeq πSeq) (k : ℕ) :
    diagPotential h τ η (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
        w (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
        (regOptPolicy P r hh hτ hγ₀ hγ₁) (πSeq k) (regOptQValue P r hh hτ hγ₀ hγ₁)
        (QSeq k) (bellmanViolation P r h τ γ w (QSeq k) (πSeq k)) ≤
      diagIteratedConst P r h τ γ η
        (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ) w
        (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
        (regOptPolicy P r hh hτ hγ₀ hγ₁) (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq k := by
  induction k with
  | zero => rw [diagIteratedConst_zero]
  | succ k ih =>
    rw [diagIteratedConst_succ]
    exact (diagPotential_succ_le P r hh hτ hγ₀ hγ₁ hη hw μ hξ hInit halg k).trans
      (add_le_add (mul_le_mul_of_nonneg_left ih (diagContraction_nonneg hw hτ hη)) le_rfl)

omit [Nonempty S] in
lemma regPolicyDistValue_regOptPolicy (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : PMF S) :
    regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) μ =
      ∑ s : S, (μ s).toReal * regOptValue P r hh hτ hγ₀ hγ₁ s := by
  simp [regPolicyDistValue_apply, regPolicyValue_regOptPolicy]

/-- **Main global linear convergence theorem**
for an arbitrary evaluation distribution $\mu \in \Delta(\mathcal{S})$. -/
theorem value_gap_le_diagIteratedConst (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w)
    (μ : PMF S) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo γ 1) {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A}
    (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η) w QSeq πSeq) (k : ℕ) :
    0 ≤ regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) μ ∧
      regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) μ ≤
        densityRatioInfNorm μ
            (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ) *
          diagIteratedConst P r h τ γ η
            (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ) w
            (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
            (regOptPolicy P r hh hτ hγ₀ hγ₁) (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq k := by
  let πStar := regOptPolicy P r hh hτ hγ₀ hγ₁
  let ν := resolventVisitation P πStar μ hγ₀ hξ
  let γEff := resolventEffectiveDiscount P πStar μ hγ₀ hξ
  let δ := bellmanViolation P r h τ γ w (QSeq k) (πSeq k)
  let VStar := regOptValue P r hh hτ hγ₀ hγ₁
  let QStar := regOptQValue P r hh hτ hγ₀ hγ₁
  have hgap_nn s : 0 ≤ VStar s - regPolicyValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) s :=
    sub_nonneg.mpr (regPolicyValue_le_regOptValue P r hh hτ hγ₀ hγ₁ (πSeq (k + 1)) s)
  refine ⟨?_, ?_⟩
  · rw [regPolicyDistValue_regOptPolicy, regPolicyDistValue_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun s _ ↦ by
      rw [← mul_sub]; exact mul_nonneg ENNReal.toReal_nonneg (hgap_nn s)
  · have hμ_le_ν : regPolicyDistValue P r h τ hγ₀ hγ₁ πStar μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) μ ≤ densityRatioInfNorm μ ν *
        ∑ s : S, (ν s).toReal * (VStar s - regPolicyValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) s) := by
      rw [regPolicyDistValue_regOptPolicy, regPolicyDistValue_apply, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      exact sum_toReal_mul_le_densityRatioInfNorm_mul_sum
        (fun s hs ↦ resolventVisitation_supp_subset P πStar μ hγ₀ hξ hs) hgap_nn
    have hCur := halg.isPolicyInteriorDom hh hτ (fun _ ↦ hη) hInit k
    have h3pt := three_point_value_est P r hh hτ hγ₀ hγ₁ hη
      (regPolicyValue_regOptPolicy P r hh hτ hγ₀ hγ₁) hCur (halg.pmdStep k) ν
    have hV_le : ∑ s : S, (ν s).toReal *
          (VStar s - regPolicyValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) s) ≤
        (∑ s : S, (ν s).toReal * (VStar s - ((∑ a : A, (πSeq (k + 1) s a).toReal * QSeq k (s, a)) -
          τ * regPolicyVal h (πSeq (k + 1)) s))) + δ := by
      rw [← sum_prob_mul_add ν]
      exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (by
        linarith [next_policy_value_ge_sub_violation P r hh τ hγ₀ hγ₁ hη hw hCur (halg.pmdStep k)
          s]) ENNReal.toReal_nonneg
    have hq_nn sa : 0 ≤ QStar sa - QSeq k sa + δ := by
      linarith [critic_sub_violation_le_regOptQValue P r hh hτ hγ₀ hγ₁ hw (QSeq k) (πSeq k) sa]
    have hν_le_L : ∑ s : S, (ν s).toReal *
          (VStar s - regPolicyValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) s) ≤
        diagPotential h τ η γEff w ν πStar (πSeq k) QStar (QSeq k) δ := by
      rw [diagPotential_def]
      linarith [(diagWeight_mul_diagCriticTerm_bounds hw ν πStar hq_nn).2,
        mul_le_of_le_one_left (diagCriticTerm_nonneg hw ν πStar (QStar := QStar) (Q := QSeq k)
          (δ := δ) fun sa ↦ by linarith [hq_nn sa]) hw.diagWeightMax_le_one,
        mul_nonneg (show 0 ≤ η⁻¹ + τ by positivity) (bregmanDistDiv_nonneg hh
          (halg.isPolicyInteriorDom hh hτ (fun _ ↦ hη) hInit (k + 1)) πStar ν),
        mul_le_mul_of_nonneg_right (le_max_right (γEff * (η⁻¹ + τ)) η⁻¹)
          (bregmanDistDiv_nonneg hh hCur πStar ν)]
    exact hμ_le_ν.trans (mul_le_mul_of_nonneg_left (hν_le_L.trans
      (diagPotential_le_diagIteratedConst P r hh hτ hγ₀ hγ₁ hη hw μ hξ hInit halg k))
      (densityRatioInfNorm_nonneg μ ν))

lemma diagIteratedConst_nonneg (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    {τ γ η γEff : ℝ} (hτ : 0 ≤ τ) (hγ₁ : γ < 1) (hη : 0 < η)
    {w : S × A → ℝ} (hw : IsDiagWeight w) (ν : PMF S) (πStar : S → PMF A) (QStar : S × A → ℝ)
    (QSeq : ℕ → S × A → ℝ) (πSeq : ℕ → S → PMF A)
    (hPot : 0 ≤ diagPotential h τ η γEff w ν πStar (πSeq 0) QStar (QSeq 0)
      (bellmanViolation P r h τ γ w (QSeq 0) (πSeq 0))) (k : ℕ) :
    0 ≤ diagIteratedConst P r h τ γ η γEff w ν πStar QStar QSeq πSeq k := by
  rw [diagIteratedConst_def]
  refine add_nonneg (mul_nonneg (pow_nonneg (diagContraction_nonneg hw hτ hη) k) hPot)
    (mul_nonneg (mul_nonneg (sub_pos.mpr hγ₁).le (diagWeightVar_nonneg hw ν πStar))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (diagContraction_nonneg hw hτ hη) _)
        (bellmanViolation_nonneg P r h τ hγ₁ hw _ _)))

/-- Midpoint choice $\xi = (1 + \gamma) / 2$ specialization of
 and . -/
theorem value_gap_le_diagIteratedConst_midpoint (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w)
    (μ : PMF S) {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A}
    (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η) w QSeq πSeq) (k : ℕ) :
    0 ≤ regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) μ ∧
      regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) μ ≤
        ((1 + γ) / (1 - γ)) * diagIteratedConst P r h τ γ η
          (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀
            (midpoint_mem_Ioo hγ₁)) w
          (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀
            (midpoint_mem_Ioo hγ₁))
          (regOptPolicy P r hh hτ hγ₀ hγ₁) (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq k ∧
      resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀
        (midpoint_mem_Ioo hγ₁) ≤ (1 + γ) / 2 ∧
      diagContraction w (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀
        (midpoint_mem_Ioo hγ₁)) τ η ≤
        1 - diagWeightMin w * min ((1 - γ) / 2) (η * τ / (1 + η * τ)) := by
  let πStar := regOptPolicy P r hh hτ hγ₀ hγ₁
  let hξ := midpoint_mem_Ioo hγ₁
  let ν := resolventVisitation P πStar μ hγ₀ hξ
  let γEff := resolventEffectiveDiscount P πStar μ hγ₀ hξ
  have hmain := value_gap_le_diagIteratedConst P r hh hτ hγ₀ hγ₁ hη hw μ hξ hInit halg k
  have hPot : 0 ≤ diagPotential h τ η γEff w ν πStar (πSeq 0)
      (regOptQValue P r hh hτ hγ₀ hγ₁) (QSeq 0)
      (bellmanViolation P r h τ γ w (QSeq 0) (πSeq 0)) :=
    diagPotential_nonneg hh γEff hη hw ν πStar hInit fun sa ↦ by
      linarith [critic_sub_violation_le_regOptQValue P r hh hτ hγ₀ hγ₁ hw (QSeq 0) (πSeq 0) sa]
  have hC := diagIteratedConst_nonneg P r h hτ hγ₁ hη hw ν πStar
    (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq hPot k
  have hratio := densityRatioInfNorm_resolventVisitation_midpoint_le P πStar μ hγ₀ hγ₁
  exact ⟨hmain.1, hmain.2.trans (mul_le_mul_of_nonneg_right hratio hC),
    resolventEffectiveDiscount_midpoint_le P πStar μ hγ₀ hγ₁,
    diagContraction_midpoint_le P πStar μ hγ₀ hγ₁ hw τ η⟩

lemma diagIteratedConst_stationary (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {νStar : PMF S}
    (hνStar : IsStationaryMeasure (stateTransitionMatrix P (regOptPolicy P r hh hτ hγ₀ hγ₁))
      νStar.toProbDist) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo γ 1) (w : S × A → ℝ) (QSeq : ℕ → S × A → ℝ)
    (πSeq : ℕ → S → PMF A) (k : ℕ) :
    diagIteratedConst P r h τ γ η
        (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) νStar hγ₀ hξ) w
        (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) νStar hγ₀ hξ)
        (regOptPolicy P r hh hτ hγ₀ hγ₁) (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq k =
      diagIteratedConst P r h τ γ η γ w νStar (regOptPolicy P r hh hτ hγ₀ hγ₁)
        (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq k := by
  rw [resolventEffectiveDiscount_stationary_eq P _ hνStar hγ₀ hξ,
    resolventVisitation_stationary_eq P _ hνStar hγ₀ hξ]

/-- Stationary specialization of . -/
theorem value_gap_le_diagIteratedConst_stationary (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w)
    {νStar : PMF S}
    (hνStar : IsStationaryMeasure (stateTransitionMatrix P (regOptPolicy P r hh hτ hγ₀ hγ₁))
      νStar.toProbDist)
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η) w QSeq πSeq) (k : ℕ) :
    0 ≤ regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) νStar -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) νStar ∧
      regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) νStar -
          regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) νStar ≤
        diagIteratedConst P r h τ γ η γ w νStar (regOptPolicy P r hh hτ hγ₀ hγ₁)
          (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq k := by
  have hmain := value_gap_le_diagIteratedConst P r hh hτ hγ₀ hγ₁ hη hw νStar
    (midpoint_mem_Ioo hγ₁) hInit halg k
  rwa [diagIteratedConst_stationary P r hh hτ hγ₀ hγ₁ hνStar (midpoint_mem_Ioo hγ₁),
    resolventVisitation_stationary_eq P _ hνStar hγ₀ (midpoint_mem_Ioo hγ₁),
    densityRatioInfNorm_self, one_mul] at hmain

theorem value_gap_le_pow_mul_diagPotential_of_weight_one (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) (μ : PMF S) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo γ 1)
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η) (fun _ ↦ (1 : ℝ)) QSeq πSeq) (k : ℕ) :
    regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) μ -
        regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) μ ≤
      densityRatioInfNorm μ (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ) *
        max (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
          (1 + η * τ)⁻¹ ^ k * diagPotential h τ η
          (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ) (fun _ ↦ (1 : ℝ))
          (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
          (regOptPolicy P r hh hτ hγ₀ hγ₁) (πSeq 0) (regOptQValue P r hh hτ hγ₀ hγ₁) (QSeq 0)
          (bellmanViolation P r h τ γ (fun _ ↦ (1 : ℝ)) (QSeq 0) (πSeq 0)) := by
  have hmain := (value_gap_le_diagIteratedConst P r hh hτ hγ₀ hγ₁ hη
    isDiagWeight_const_one μ hξ hInit halg k).2
  rwa [diagIteratedConst_const_one P r h hτ γ hη, ← mul_assoc] at hmain

theorem value_gap_le_pow_mul_diagPotential_stationary_of_weight_one (P : S → A → PMF S)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ}
    (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) {νStar : PMF S}
    (hνStar : IsStationaryMeasure (stateTransitionMatrix P (regOptPolicy P r hh hτ hγ₀ hγ₁))
      νStar.toProbDist)
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η) (fun _ ↦ (1 : ℝ)) QSeq πSeq) (k : ℕ) :
    regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) νStar -
        regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) νStar ≤
      max γ (1 + η * τ)⁻¹ ^ k *
        diagPotential h τ η γ (fun _ ↦ (1 : ℝ)) νStar (regOptPolicy P r hh hτ hγ₀ hγ₁)
          (πSeq 0) (regOptQValue P r hh hτ hγ₀ hγ₁) (QSeq 0)
          (bellmanViolation P r h τ γ (fun _ ↦ (1 : ℝ)) (QSeq 0) (πSeq 0)) := by
  have hmain := (value_gap_le_diagIteratedConst_stationary P r hh hτ hγ₀ hγ₁ hη
    isDiagWeight_const_one hνStar hInit halg k).2
  rwa [diagIteratedConst_const_one P r h hτ γ hη] at hmain

end WithNonempty

end Convergence

/-! ### 2. Action-Value, Policy-Distance, and Unregularized Corollaries -/

section Corollaries
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Pointwise action-value convergence. -/
theorem q_value_gap_le_diagIteratedConst (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo γ 1) {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A}
    (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η) w QSeq πSeq) (s : S) (a : A) (k : ℕ) :
    0 ≤ regOptQValue P r hh hτ hγ₀ hγ₁ (s, a) -
          regPolicyQValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) (s, a) ∧
      regOptQValue P r hh hτ hγ₀ hγ₁ (s, a) -
          regPolicyQValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) (s, a) ≤
        γ * densityRatioInfNorm (P s a)
            (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) (P s a) hγ₀ hξ) *
          diagIteratedConst P r h τ γ η
            (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) (P s a) hγ₀ hξ) w
            (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) (P s a) hγ₀ hξ)
            (regOptPolicy P r hh hτ hγ₀ hγ₁) (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq k := by
  have hgap : regOptQValue P r hh hτ hγ₀ hγ₁ (s, a) -
        regPolicyQValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) (s, a) =
      γ * (regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ hγ₀ hγ₁) (P s a) -
        regPolicyDistValue P r h τ hγ₀ hγ₁ (πSeq (k + 1)) (P s a)) := by
    rw [regOptQValue_eq_bellmanActionVal, regPolicyQValue_eq_bellmanActionVal, bellmanActionVal_def,
      bellmanActionVal_def, regPolicyDistValue_regOptPolicy, regPolicyDistValue_apply]; ring
  have hval := value_gap_le_diagIteratedConst P r hh hτ hγ₀ hγ₁ hη hw (P s a) hξ hInit halg k
  rw [hgap]; refine ⟨mul_nonneg hγ₀ hval.1, ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hval.2 hγ₀

/-- Expected squared $\ell_1$ policy convergence under strong convexity. -/
theorem policy_l1_sq_le_diagIteratedConst (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {lam : ℝ} (hsc : IsSimplexStrongConvex h lam)
    {τ γ η : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η)
    {w : S × A → ℝ} (hw : IsDiagWeight w) (μ : PMF S) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo γ 1)
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ (fun _ ↦ η) w QSeq πSeq) (k : ℕ) :
    ∑ s : S, (μ s).toReal *
        l1VecNorm ((πSeq k s).toProbDist - (regOptPolicy P r hh hτ hγ₀ hγ₁ s).toProbDist) ^ 2 ≤
      2 * η / (lam * max (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁)
          μ hγ₀ hξ * (1 + η * τ)) 1) *
        densityRatioInfNorm μ
          (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ) *
        diagIteratedConst P r h τ γ η
          (resolventEffectiveDiscount P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ) w
          (resolventVisitation P (regOptPolicy P r hh hτ hγ₀ hγ₁) μ hγ₀ hξ)
          (regOptPolicy P r hh hτ hγ₀ hγ₁) (regOptQValue P r hh hτ hγ₀ hγ₁) QSeq πSeq k := by
  let πStar := regOptPolicy P r hh hτ hγ₀ hγ₁; let ν := resolventVisitation P πStar μ hγ₀ hξ
  let γEff := resolventEffectiveDiscount P πStar μ hγ₀ hξ
  let QStar := regOptQValue P r hh hτ hγ₀ hγ₁; let M := max (γEff * (1 + η * τ)) 1
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hμν : ∑ s : S, (μ s).toReal * l1VecNorm ((πSeq k s).toProbDist - (πStar s).toProbDist) ^ 2 ≤
      densityRatioInfNorm μ ν * ∑ s : S, (ν s).toReal *
        l1VecNorm ((πSeq k s).toProbDist - (πStar s).toProbDist) ^ 2 :=
    sum_toReal_mul_le_densityRatioInfNorm_mul_sum
      (fun s hs ↦ resolventVisitation_supp_subset P πStar μ hγ₀ hξ hs) fun _ ↦ sq_nonneg _
  have hsc_breg : lam / 2 * ∑ s : S, (ν s).toReal *
        l1VecNorm ((πSeq k s).toProbDist - (πStar s).toProbDist) ^ 2 ≤
      bregmanDistDiv h (πSeq k) πStar ν := by
    simpa only [l1VecNorm_sub_comm] using bregmanDistDiv_ge_of_isSimplexStrongConvex hsc hh
      (halg.isPolicyInteriorDom hh hτ (fun _ ↦ hη) hInit k) πStar ν
  have hB_nn := diagCriticTerm_nonneg hw ν πStar
    (critic_sub_violation_le_regOptQValue P r hh hτ hγ₀ hγ₁ hw (QSeq k) (πSeq k))
  have hL_le := diagPotential_le_diagIteratedConst P r hh hτ hγ₀ hγ₁ hη hw μ hξ hInit halg k
  have hmax_eq : η⁻¹ * M = max (γEff * (η⁻¹ + τ)) η⁻¹ := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hη.le), mul_one]; congr 1; field_simp [hη.ne']
  have hD_le : η⁻¹ * M * bregmanDistDiv h (πSeq k) πStar ν ≤
      diagIteratedConst P r h τ γ η γEff w ν πStar QStar QSeq πSeq k := by
    rw [hmax_eq]; rw [diagPotential_def] at hL_le; linarith
  have hE_le : ∑ s : S, (ν s).toReal *
        l1VecNorm ((πSeq k s).toProbDist - (πStar s).toProbDist) ^ 2 ≤
      2 * η / (lam * M) * diagIteratedConst P r h τ γ η γEff w ν πStar QStar QSeq πSeq k := by
    have hmul := (mul_le_mul_of_nonneg_left hsc_breg (by positivity : 0 ≤ η⁻¹ * M)).trans hD_le
    rw [show η⁻¹ * M * (lam / 2 * ∑ s : S, (ν s).toReal *
          l1VecNorm ((πSeq k s).toProbDist - (πStar s).toProbDist) ^ 2) = (lam * M / (2 * η)) *
        ∑ s : S, (ν s).toReal * l1VecNorm ((πSeq k s).toProbDist - (πStar s).toProbDist) ^ 2 by
      field_simp [hη.ne'], ← le_div_iff₀' (show 0 < lam * M / (2 * η) by positivity)] at hmul
    exact hmul.trans_eq (by field_simp)
  exact (hμν.trans (mul_le_mul_of_nonneg_left hE_le (densityRatioInfNorm_nonneg μ ν))).trans_eq
    (by ring)

private lemma unregularized_one_step (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A}
    (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h 0 γ ηSeq (fun _ ↦ (1 : ℝ)) QSeq πSeq)
    {πStar : S → PMF A} (hπStar : randPolicyValue P r hγ₀ hγ₁ πStar = optValue P r hγ₀ hγ₁)
    {νStar : PMF S} (hνStar : IsStationaryMeasure (stateTransitionMatrix P πStar) νStar.toProbDist)
    (k : ℕ) :
    (∑ s : S, ∑ a : A, (νStar s).toReal * (πStar s a).toReal * (optQValue P r hγ₀ hγ₁ (s, a) -
          QSeq (k + 1) (s, a) + bellmanViolation P r h 0 γ (fun _ ↦ (1 : ℝ)) (QSeq (k + 1))
            (πSeq (k + 1)))) + (γ * (ηSeq k)⁻¹) * bregmanDistDiv h (πSeq (k + 1)) πStar νStar ≤
        γ * ((∑ s : S, ∑ a : A, (νStar s).toReal * (πStar s a).toReal * (optQValue P r hγ₀ hγ₁
            (s, a) - QSeq k (s, a) + bellmanViolation P r h 0 γ (fun _ ↦ (1 : ℝ)) (QSeq k)
            (πSeq k))) + (ηSeq k)⁻¹ * bregmanDistDiv h (πSeq k) πStar νStar) ∧
      ((∑ s : S, (νStar s).toReal * optValue P r hγ₀ hγ₁ s) -
          ∑ s : S, (νStar s).toReal * randPolicyValue P r hγ₀ hγ₁ (πSeq (k + 1)) s) +
          (ηSeq k)⁻¹ * bregmanDistDiv h (πSeq (k + 1)) πStar νStar ≤
        (∑ s : S, ∑ a : A, (νStar s).toReal * (πStar s a).toReal * (optQValue P r hγ₀ hγ₁ (s, a) -
            QSeq k (s, a) + bellmanViolation P r h 0 γ (fun _ ↦ (1 : ℝ)) (QSeq k) (πSeq k))) +
          (ηSeq k)⁻¹ * bregmanDistDiv h (πSeq k) πStar νStar := by
  have hπStar' : regPolicyValue P r h 0 hγ₀ hγ₁ πStar = regOptValue P r hh le_rfl hγ₀ hγ₁ := by
    rw [regPolicyValue_zero, regOptValue_zero, hπStar]
  have hCur := halg.isPolicyInteriorDom hh le_rfl hη hInit k
  have hrec := general_corrected_critic_recursion P r hh le_rfl hγ₀ hγ₁ (hη k)
    isDiagWeight_const_one νStar (midpoint_mem_Ioo hγ₁) hπStar' hCur (halg.pmdStep k)
    (halg.critic_update k)
    (bellmanViolation_succ_le P r hh 0 hγ₀ hγ₁ hη isDiagWeight_const_one hInit halg le_rfl k)
    (resolventEffectiveDiscount_stationary_eq P πStar hνStar hγ₀ (midpoint_mem_Ioo hγ₁)).le hγ₁.le
  simp only [resolventVisitation_stationary_eq P πStar hνStar hγ₀ (midpoint_mem_Ioo hγ₁),
    diagWeightMin_const, diagWeightVar_const_one, diagCriticTerm_const_one,
    regOptQValue_zero P r hh hγ₀ hγ₁, add_zero, mul_zero, zero_mul] at hrec
  have h3pt :=
    three_point_value_est P r hh le_rfl hγ₀ hγ₁ (hη k) hπStar' hCur (halg.pmdStep k) νStar
  simp only [regOptValue_zero P r hh hγ₀ hγ₁, regOptQValue_zero P r hh hγ₀ hγ₁, zero_mul, sub_zero,
    add_zero] at h3pt
  have hV_le : (∑ s : S, (νStar s).toReal * optValue P r hγ₀ hγ₁ s) -
        ∑ s : S, (νStar s).toReal * randPolicyValue P r hγ₀ hγ₁ (πSeq (k + 1)) s ≤
      (∑ s : S, (νStar s).toReal * (optValue P r hγ₀ hγ₁ s -
        ∑ a : A, (πSeq (k + 1) s a).toReal * QSeq k (s, a))) +
        bellmanViolation P r h 0 γ (fun _ ↦ (1 : ℝ)) (QSeq k) (πSeq k) := by
    rw [← Finset.sum_sub_distrib, ← sum_prob_mul_add νStar]
    refine Finset.sum_le_sum fun s _ ↦ by
      rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hns := next_policy_value_ge_sub_violation P r hh 0 hγ₀ hγ₁ (hη k)
        isDiagWeight_const_one hCur (halg.pmdStep k) s
      rw [regPolicyValue_zero, zero_mul, sub_zero] at hns; linarith
  have hsum_add := sum_sa_prob_mul_add νStar πStar (fun sa ↦ optQValue P r hγ₀ hγ₁ sa - QSeq k sa)
    (bellmanViolation P r h 0 γ (fun _ ↦ (1 : ℝ)) (QSeq k) (πSeq k))
  exact ⟨by linarith, by linarith⟩

/-- Constant-stepsize averaged convergence for unregularized exact TD–PMD ($\tau = 0$, $W = I$,
). -/
theorem unregularized_constant_stepsize_avg_rate (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {γ η : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hη : 0 < η) {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A}
    (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h 0 γ (fun _ ↦ η) (fun _ ↦ (1 : ℝ)) QSeq πSeq)
    {πStar : S → PMF A} (hπStar : randPolicyValue P r hγ₀ hγ₁ πStar = optValue P r hγ₀ hγ₁)
    {νStar : PMF S} (hνStar : IsStationaryMeasure (stateTransitionMatrix P πStar) νStar.toProbDist)
    {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ((∑ s : S, (νStar s).toReal * optValue P r hγ₀ hγ₁ s) -
        ∑ s : S, (νStar s).toReal * randPolicyValue P r hγ₀ hγ₁ (πSeq (k + 1)) s) ≤
      (∑ s : S, ∑ a : A, (νStar s).toReal * (πStar s a).toReal * (optQValue P r hγ₀ hγ₁ (s, a) -
          QSeq 0 (s, a) + bellmanViolation P r h 0 γ (fun _ ↦ (1 : ℝ)) (QSeq 0) (πSeq 0)) +
        η⁻¹ * bregmanDistDiv h (πSeq 0) πStar νStar) / ((1 - γ) * K) := by
  let B k := ∑ s : S, ∑ a : A, (νStar s).toReal * (πStar s a).toReal *
    (optQValue P r hγ₀ hγ₁ (s, a) - QSeq k (s, a) +
      bellmanViolation P r h 0 γ (fun _ ↦ (1 : ℝ)) (QSeq k) (πSeq k))
  let D k := bregmanDistDiv h (πSeq k) πStar νStar
  let gap k := (∑ s : S, (νStar s).toReal * optValue P r hγ₀ hγ₁ s) -
    ∑ s : S, (νStar s).toReal * randPolicyValue P r hγ₀ hγ₁ (πSeq (k + 1)) s
  have hstep k : (1 - γ) * gap k ≤ (B k - B (k + 1)) + η⁻¹ * (D k - D (k + 1)) := by
    obtain ⟨hB, hV⟩ := unregularized_one_step P r hh hγ₀ hγ₁ (fun _ ↦ hη) hInit halg hπStar hνStar k
    change B (k + 1) + γ * η⁻¹ * D (k + 1) ≤ γ * (B k + η⁻¹ * D k) at hB
    change gap k + η⁻¹ * D (k + 1) ≤ B k + η⁻¹ * D k at hV
    have hV1 := mul_le_mul_of_nonneg_left hV (sub_pos.mpr hγ₁).le
    have h1 : (1 - γ) * (gap k + η⁻¹ * D (k + 1)) =
        (1 - γ) * gap k + η⁻¹ * D (k + 1) - γ * η⁻¹ * D (k + 1) := by ring
    have h2 : (1 - γ) * (B k + η⁻¹ * D k) = B k - γ * B k + η⁻¹ * D k - γ * (η⁻¹ * D k) := by ring
    have h3 : γ * (B k + η⁻¹ * D k) = γ * B k + γ * (η⁻¹ * D k) := by ring
    linarith
  have hsum : (1 - γ) * ∑ k ∈ Finset.range K, gap k ≤ (B 0 - B K) + η⁻¹ * (D 0 - D K) := by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub', Finset.sum_range_sub']
  have hBK_nn : 0 ≤ B K := by
    have hq := critic_sub_violation_le_regOptQValue P r hh le_rfl hγ₀ hγ₁ isDiagWeight_const_one
      (QSeq K) (πSeq K)
    rw [regOptQValue_zero P r hh hγ₀ hγ₁] at hq
    simpa only [diagCriticTerm_const_one] using
      diagCriticTerm_nonneg isDiagWeight_const_one νStar πStar hq
  have hDK_nn := bregmanDistDiv_nonneg hh (halg.isPolicyInteriorDom hh le_rfl (fun _ ↦ hη) hInit K)
    πStar νStar
  have htotal : (1 - γ) * ∑ k ∈ Finset.range K, gap k ≤ B 0 + η⁻¹ * D 0 := by
    nlinarith [inv_pos.mpr hη]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK)
  rw [inv_mul_eq_div, div_le_div_iff₀ hK_pos (mul_pos (sub_pos.mpr hγ₁) hK_pos)]; nlinarith

/-- Increasing-stepsize last-iterate linear convergence for unregularized exact TD–PMD ($\tau = 0$,
$W = I$, ). Assumes $0 < \gamma$ explicitly for
$\eta_{k+1} \ge \eta_k / \gamma$. -/
theorem unregularized_increasing_stepsize_rate (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {γ : ℝ} (hγ_pos : 0 < γ) (hγ₁ : γ < 1)
    {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) (hη_inc : ∀ k, ηSeq k / γ ≤ ηSeq (k + 1))
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h 0 γ ηSeq (fun _ ↦ (1 : ℝ)) QSeq πSeq)
    {πStar : S → PMF A}
    (hπStar : randPolicyValue P r hγ_pos.le hγ₁ πStar = optValue P r hγ_pos.le hγ₁)
    {νStar : PMF S} (hνStar : IsStationaryMeasure (stateTransitionMatrix P πStar) νStar.toProbDist)
    (k : ℕ) :
    (∑ s : S, (νStar s).toReal * optValue P r hγ_pos.le hγ₁ s) -
        ∑ s : S, (νStar s).toReal * randPolicyValue P r hγ_pos.le hγ₁ (πSeq (k + 1)) s ≤
      γ ^ k * (∑ s : S, ∑ a : A, (νStar s).toReal * (πStar s a).toReal *
          (optQValue P r hγ_pos.le hγ₁ (s, a) - QSeq 0 (s, a) +
            bellmanViolation P r h 0 γ (fun _ ↦ (1 : ℝ)) (QSeq 0) (πSeq 0)) +
        (ηSeq 0)⁻¹ * bregmanDistDiv h (πSeq 0) πStar νStar) := by
  let B j := ∑ s : S, ∑ a : A, (νStar s).toReal * (πStar s a).toReal *
    (optQValue P r hγ_pos.le hγ₁ (s, a) - QSeq j (s, a) +
      bellmanViolation P r h 0 γ (fun _ ↦ (1 : ℝ)) (QSeq j) (πSeq j))
  let D j := bregmanDistDiv h (πSeq j) πStar νStar; let Φ j := B j + (ηSeq j)⁻¹ * D j
  have hΦ_le j : Φ j ≤ γ ^ j * Φ 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hB := (unregularized_one_step P r hh hγ_pos.le hγ₁ hη hInit halg hπStar hνStar j).1
      have hinv : (ηSeq (j + 1))⁻¹ ≤ γ * (ηSeq j)⁻¹ := by
        have h1 := inv_anti₀ (div_pos (hη j) hγ_pos) (hη_inc j); rwa [inv_div, div_eq_mul_inv] at h1
      have hD_nn := bregmanDistDiv_nonneg hh (halg.isPolicyInteriorDom hh le_rfl hη hInit (j + 1))
        πStar νStar
      have hΦ_step : Φ (j + 1) ≤ γ * Φ j := by
        dsimp only [Φ]; nlinarith [mul_le_mul_of_nonneg_right hinv hD_nn]
      rw [pow_succ', mul_assoc]; exact hΦ_step.trans (mul_le_mul_of_nonneg_left ih hγ_pos.le)
  have hV := (unregularized_one_step P r hh hγ_pos.le hγ₁ hη hInit halg hπStar hνStar k).2
  have hD_nn := mul_nonneg (inv_nonneg.mpr (hη k).le) (bregmanDistDiv_nonneg hh
    (halg.isPolicyInteriorDom hh le_rfl hη hInit (k + 1)) πStar νStar)
  exact (by linarith : _ ≤ Φ k).trans (hΦ_le k)

end Corollaries

end Papers.arxiv_2609_39837

end
end
