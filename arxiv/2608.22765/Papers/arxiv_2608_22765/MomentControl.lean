module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Aliasghar Pourghani, Mahsa
   Ghasemi, Vijay Gupta, Abolfazl Hashemi, "Learning to Control Coupled-Dynamics Environments
   with Joint Markov Decision Processes", arXiv:2608.22765 (v1),
   https://arxiv.org/abs/2608.22765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22765.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Joint Moment Control under Optimal Tie Indistinguishability

Formalization of Section 5.1 of `arXiv:2608.22765v1`, establishing convergence of greedy
first- and second-moment value iteration under the common second-moment fixed-point condition across
optimal action selectors.

## Main declarations

- `Papers.arxiv_2608_22765.MDP.optimalActions`: the set
  $\mathcal{A}^*(s) = \arg\max_{a} Q^*(s, a)$ of mean-optimal actions at state $s$.
- `Papers.arxiv_2608_22765.MDP.IsOptimalSelector`: predicate $\sigma(s) \in \mathcal{A}^*(s)$ for
  all $s \in \mathcal{S}$.
- `Papers.arxiv_2608_22765.JMDP.optimalSelectorMomentOp`: the second-moment Bellman operator
  $\mathcal{B}^*_\sigma$ associated with an optimal selector $\sigma$.
- `Papers.arxiv_2608_22765.JMDP.contractingWith_optimalSelectorMomentOp`: $\mathcal{B}^*_\sigma$
  is a $\gamma^2$-contraction in the sup-norm, with unique fixed point $M^\sigma$.
- `JMDP.HasCommonOptimalSecondMoment`: Condition 2, requiring $M^\sigma = M^{\sigma'} =: M^*$
  for every pair of optimal
  selectors $\sigma, \sigma'$.
- `JMDP.tendsto_moment_iteration`: Proposition 2, proving $q_k \to Q^*$ and $M_k \to M^*$ for
  arbitrary greedy
  selectors $\sigma_k(s) \in \arg\max_c q_k(s, c)$.

## Source correspondence

Corresponds to `tmlr.tex` (`arXiv:2608.22765v1`, Section 5.1):
- `tmlr.tex:287`: `MDP.optimalActions`, `MDP.IsOptimalSelector`.
- `\label{eq:optimal-2ndmoment}` (`tmlr.tex:288-295`): `JMDP.optimalSelectorMomentOp`,
  `JMDP.contractingWith_optimalSelectorMomentOp`, `JMDP.optimalSelectorMoment`.
- `\label{cond:weaker}` (`tmlr.tex:296-301`): `JMDP.HasCommonOptimalSecondMoment`,
  `JMDP.commonOptimalSecondMoment`.
- `\label{prop:2nd-indistin}` (`tmlr.tex:302-343`): `JMDP.tendsto_moment_iteration`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2608_22765

/-! ### Mean-Optimal Actions and Optimal Selectors -/

namespace MDP

section OptimalSelectors

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

/-- The set of mean-optimal actions $\mathcal{A}^*(s) = \arg\max_{a \in \mathcal{A}} Q^*(s, a)$
at state $s$. -/
@[expose] def optimalActions (M : MDP S A) (s : S) : Set A :=
  {a : A | ∀ b : A, M.qOpt (s, b) ≤ M.qOpt (s, a)}

/-- Membership characterization of `MDP.optimalActions`. -/
@[simp] lemma mem_optimalActions_iff (M : MDP S A) (s : S) (a : A) :
    a ∈ M.optimalActions s ↔ ∀ b : A, M.qOpt (s, b) ≤ M.qOpt (s, a) :=
  Iff.rfl

/-- An action is optimal at $s$ if and only if its $Q^*$-value equals the state maximum. -/
lemma mem_optimalActions_iff_eq_sup' (M : MDP S A) (s : S) (a : A) :
    a ∈ M.optimalActions s ↔
      M.qOpt (s, a) = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ M.qOpt (s, b)) := by
  rw [mem_optimalActions_iff]
  constructor
  · intro h
    refine le_antisymm
      (Finset.le_sup' (fun b ↦ M.qOpt (s, b)) (Finset.mem_univ a))
      (by rw [Finset.sup'_le_iff]; intro b _; exact h b)
  · intro h b
    rw [h]
    exact Finset.le_sup' (fun c ↦ M.qOpt (s, c)) (Finset.mem_univ b)

/-- A deterministic policy $\sigma : \mathcal{S} \to \mathcal{A}$ is an optimal selector if
$\sigma(s) \in \mathcal{A}^*(s)$ for every state $s \in \mathcal{S}$. -/
@[expose] def IsOptimalSelector (M : MDP S A) (σ : S → A) : Prop :=
  ∀ s : S, σ s ∈ M.optimalActions s

/-- Every finite discounted MDP admits at least one optimal selector. -/
lemma exists_isOptimalSelector (M : MDP S A) :
    ∃ σ : S → A, M.IsOptimalSelector σ := by
  have h : ∀ s : S, ∃ a : A, a ∈ M.optimalActions s := by
    intro s
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b ↦ M.qOpt (s, b))
    exact ⟨a, (M.mem_optimalActions_iff_eq_sup' s a).mpr ha.symm⟩
  exact ⟨fun s ↦ Classical.choose (h s), fun s ↦ Classical.choose_spec (h s)⟩

/-- Every optimal selector $\sigma$ attains the optimal action-value function:
$Q^\sigma = Q^*$. -/
lemma policyQVal_eq_qOpt_of_isOptimalSelector (M : MDP S A) {σ : S → A}
    (hσ : M.IsOptimalSelector σ) :
    M.policyQVal σ = M.qOpt := by
  symm
  refine M.policyQVal_unique σ ?_
  calc M.policyQOp σ M.qOpt
    _ = M.bellmanQOp M.qOpt := by
        ext sa
        rw [policyQOp_def, bellmanQOp_def]
        congr 2
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        exact (M.mem_optimalActions_iff_eq_sup' x.2 (σ x.2)).mp (hσ x.2)
    _ = M.qOpt := M.bellmanQOp_qOpt

/-- A selector $\sigma : \mathcal{S} \to \mathcal{A}$ is greedy with respect to an action-value
table $q : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$ if
$\sigma(s) \in \arg\max_{c \in \mathcal{A}} q(s, c)$ for all $s \in \mathcal{S}$. -/
def IsGreedySelector (q : S × A → ℝ) (σ : S → A) : Prop :=
  ∀ s : S, ∀ b : A, q (s, b) ≤ q (s, σ s)

/-- Value iteration converges to $Q^*$ in sup-norm (`tmlr.tex:322`). -/
lemma tendsto_bellmanQOp_iterate (M : MDP S A) (q₀ : S × A → ℝ) :
    Filter.Tendsto (fun k ↦ M.bellmanQOp^[k] q₀) Filter.atTop (nhds M.qOpt) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (M.dist_iterate_bellmanQOp_qOpt_le q₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
    M.discount_lt_one).mul_const (dist q₀ M.qOpt)

/-- After finitely many value-iteration steps, every greedy selector $\sigma_k$ selects only
optimal actions $\sigma_k(s) \in \mathcal{A}^*(s)$ (`tmlr.tex:322-326`). -/
lemma exists_step_isOptimalSelector (M : MDP S A) (q₀ : S × A → ℝ)
    (σ : ℕ → S → A)
    (hσ : ∀ k : ℕ, IsGreedySelector (M.bellmanQOp^[k] q₀) (σ k)) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M.IsOptimalSelector (σ k) := by
  classical
  let subSet : Finset (S × A) :=
    Finset.univ.filter (fun sa : S × A ↦ sa.2 ∉ M.optimalActions sa.1)
  by_cases hsub : subSet.Nonempty
  · obtain ⟨σOpt, hσOpt⟩ := M.exists_isOptimalSelector
    let gap : S × A → ℝ := fun sa ↦ M.qOpt (sa.1, σOpt sa.1) - M.qOpt sa
    have hgap_pos : ∀ sa ∈ subSet, 0 < gap sa := by
      intro sa hsa
      have hnot : ¬ ∀ b : A, M.qOpt (sa.1, b) ≤ M.qOpt sa := by
        simpa [subSet] using hsa
      push Not at hnot
      obtain ⟨b, hb⟩ := hnot
      have hmax : M.qOpt (sa.1, b) ≤ M.qOpt (sa.1, σOpt sa.1) := hσOpt sa.1 b
      dsimp [gap]
      linarith
    let Δ : ℝ := subSet.inf' hsub gap
    have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff hsub).mpr hgap_pos
    have hlim : Filter.Tendsto (fun k ↦ dist (M.bellmanQOp^[k] q₀) M.qOpt)
        Filter.atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp (M.tendsto_bellmanQOp_iterate q₀)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (Δ / 2) (half_pos hΔ_pos)
    refine ⟨K, fun k hk s ↦ ?_⟩
    by_contra hnot_opt
    have hmem : (s, σ k s) ∈ subSet := by
      simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hnot_opt
    have hΔ_le : Δ ≤ gap (s, σ k s) := Finset.inf'_le gap hmem
    have hdist_lt : dist (M.bellmanQOp^[k] q₀) M.qOpt < Δ / 2 := by
      have hk' := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk'
      exact hk'
    have h1 : |(M.bellmanQOp^[k] q₀) (s, σOpt s) - M.qOpt (s, σOpt s)| ≤
        dist (M.bellmanQOp^[k] q₀) M.qOpt := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ (s, σOpt s)
    have h2 : |(M.bellmanQOp^[k] q₀) (s, σ k s) - M.qOpt (s, σ k s)| ≤
        dist (M.bellmanQOp^[k] q₀) M.qOpt := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ (s, σ k s)
    have hgreedy : (M.bellmanQOp^[k] q₀) (s, σOpt s) ≤ (M.bellmanQOp^[k] q₀) (s, σ k s) :=
      hσ k s (σOpt s)
    rw [abs_le] at h1 h2
    dsimp [gap] at hΔ_le
    linarith
  · refine ⟨0, fun k _ s ↦ ?_⟩
    by_contra hnot_opt
    refine hsub ⟨(s, σ k s), ?_⟩
    simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnot_opt

end OptimalSelectors

end MDP

/-! ### Optimal-Selector Second-Moment Operators and Condition 2 -/

namespace JMDP

section MomentControl

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

/-- Second-moment Bellman operator $\mathcal{B}^*_\sigma$ associated with a selector
$\sigma : \mathcal{S} \to \mathcal{A}$ (`eq:optimal-2ndmoment`):
$$[\mathcal{B}^*_\sigma M](s, a, \tilde{s}, \tilde{a}) = \mathbb{E}\bigl[
R^a \tilde{R}^{\tilde{a}} + \gamma R^a Q^*(\tilde{S}'^{\tilde{a}}, \sigma(\tilde{S}'^{\tilde{a}}))
+ \gamma \tilde{R}^{\tilde{a}} Q^*(S'^a, \sigma(S'^a))
+ \gamma^2 M(S'^a, \sigma(S'^a), \tilde{S}'^{\tilde{a}}, \sigma(\tilde{S}'^{\tilde{a}}))
\mid S = s, \tilde{S} = \tilde{s}\bigr].$$ -/
@[expose] def optimalSelectorMomentOp (J : JMDP S A) (σ : S → A)
    (M : (S × A) × (S × A) → ℝ) (p : (S × A) × (S × A)) : ℝ :=
  let q := J.toMDP.qOpt
  ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
    ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
      J.discount * (z.1.1 : ℝ) * q (z.2.2, σ z.2.2) +
      J.discount * (z.2.1 : ℝ) * q (z.1.2, σ z.1.2) +
      J.discount ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2)))
    ∂(J.coupledPairKernel p.1 p.2 :
      Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S)))

/-- Definitional unfolding of `JMDP.optimalSelectorMomentOp`. -/
lemma optimalSelectorMomentOp_def (J : JMDP S A) (σ : S → A)
    (M : (S × A) × (S × A) → ℝ) (p : (S × A) × (S × A)) :
    J.optimalSelectorMomentOp σ M p =
      ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
        ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
          J.discount * (z.1.1 : ℝ) * J.toMDP.qOpt (z.2.2, σ z.2.2) +
          J.discount * (z.2.1 : ℝ) * J.toMDP.qOpt (z.1.2, σ z.1.2) +
          J.discount ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2)))
        ∂(J.coupledPairKernel p.1 p.2 :
          Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))) :=
  rfl

/-- For an optimal selector $\sigma$, $\mathcal{B}^*_\sigma$ coincides with the fixed-policy
second-moment operator $\mathcal{B}^\sigma$. -/
lemma optimalSelectorMomentOp_eq_policySecondMomentOp (J : JMDP S A) {σ : S → A}
    (hσ : J.toMDP.IsOptimalSelector σ) :
    J.optimalSelectorMomentOp σ = J.policySecondMomentOp σ := by
  ext M p
  rw [optimalSelectorMomentOp_def, policySecondMomentOp_def,
    J.toMDP.policyQVal_eq_qOpt_of_isOptimalSelector hσ]

/-- Sup-norm $\gamma^2$-Lipschitz bound for `J.optimalSelectorMomentOp σ`. -/
lemma dist_optimalSelectorMomentOp_le (J : JMDP S A) (σ : S → A)
    (M₁ M₂ : (S × A) × (S × A) → ℝ) :
    dist (J.optimalSelectorMomentOp σ M₁) (J.optimalSelectorMomentOp σ M₂) ≤
      J.discount ^ 2 * dist M₁ M₂ := by
  rw [dist_pi_le_iff (mul_nonneg (sq_nonneg J.discount) dist_nonneg)]
  intro p
  rw [optimalSelectorMomentOp_def, optimalSelectorMomentOp_def, Real.dist_eq]
  rw [← integral_sub
    (J.integrable_secondMomentIntegrand p.1 p.2
      (fun s ↦ J.toMDP.qOpt (s, σ s)) (fun s ↦ J.toMDP.qOpt (s, σ s))
      (fun ss ↦ M₁ ((ss.1, σ ss.1), (ss.2, σ ss.2))))
    (J.integrable_secondMomentIntegrand p.1 p.2
      (fun s ↦ J.toMDP.qOpt (s, σ s)) (fun s ↦ J.toMDP.qOpt (s, σ s))
      (fun ss ↦ M₂ ((ss.1, σ ss.1), (ss.2, σ ss.2))))]
  have hpoint : ∀ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
      ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
        J.discount * (z.1.1 : ℝ) * J.toMDP.qOpt (z.2.2, σ z.2.2) +
        J.discount * (z.2.1 : ℝ) * J.toMDP.qOpt (z.1.2, σ z.1.2) +
        J.discount ^ 2 * M₁ ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))) -
      ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
        J.discount * (z.1.1 : ℝ) * J.toMDP.qOpt (z.2.2, σ z.2.2) +
        J.discount * (z.2.1 : ℝ) * J.toMDP.qOpt (z.1.2, σ z.1.2) +
        J.discount ^ 2 * M₂ ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))) =
      J.discount ^ 2 * (M₁ ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2)) -
        M₂ ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))) := fun z ↦ by ring
  simp_rw [hpoint, integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg J.discount)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg J.discount)
  calc |∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
          (M₁ ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2)) -
            M₂ ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2)))
          ∂(J.coupledPairKernel p.1 p.2 : Measure _)|
    _ ≤ ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
          |M₁ ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2)) -
            M₂ ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))|
          ∂(J.coupledPairKernel p.1 p.2 : Measure _) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S), dist M₁ M₂
          ∂(J.coupledPairKernel p.1 p.2 : Measure _) := by
        refine integral_mono ?_ (integrable_const _) fun z ↦ ?_
        · exact J.integrable_coupledPair_succ p.1 p.2
            (fun ss ↦ |M₁ ((ss.1, σ ss.1), (ss.2, σ ss.2)) -
              M₂ ((ss.1, σ ss.1), (ss.2, σ ss.2))|)
        · rw [← Real.dist_eq]
          exact dist_le_pi_dist M₁ M₂ ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))
    _ = dist M₁ M₂ := by simp

/-- Each $\mathcal{B}^*_\sigma$ is a $\gamma^2$-contraction in the sup-norm. -/
lemma contractingWith_optimalSelectorMomentOp (J : JMDP S A) (σ : S → A) :
    ContractingWith ⟨J.discount ^ 2, sq_nonneg J.discount⟩ (J.optimalSelectorMomentOp σ) :=
  ⟨by change J.discount ^ 2 < 1; nlinarith [J.discount_pos, J.discount_lt_one],
    LipschitzWith.of_dist_le_mul (J.dist_optimalSelectorMomentOp_le σ)⟩

/-- Unique second-moment fixed point $M^\sigma$ of $\mathcal{B}^*_\sigma$. -/
def optimalSelectorMoment (J : JMDP S A) (σ : S → A) : (S × A) × (S × A) → ℝ :=
  (J.contractingWith_optimalSelectorMomentOp σ).fixedPoint (J.optimalSelectorMomentOp σ)

/-- `optimalSelectorMoment` is a fixed point of `optimalSelectorMomentOp`. -/
@[simp] lemma optimalSelectorMomentOp_optimalSelectorMoment (J : JMDP S A) (σ : S → A) :
    J.optimalSelectorMomentOp σ (J.optimalSelectorMoment σ) = J.optimalSelectorMoment σ :=
  (J.contractingWith_optimalSelectorMomentOp σ).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point $M^\sigma$ of $\mathcal{B}^*_\sigma$. -/
lemma optimalSelectorMoment_unique (J : JMDP S A) (σ : S → A)
    {M : (S × A) × (S × A) → ℝ} (hM : J.optimalSelectorMomentOp σ M = M) :
    M = J.optimalSelectorMoment σ :=
  (J.contractingWith_optimalSelectorMomentOp σ).fixedPoint_unique hM

/-- Condition 2: Common second-moment fixed point across optimal selectors.
For every pair of optimal selectors $\sigma$ and $\sigma'$, $M^\sigma = M^{\sigma'}$. -/
@[expose] def HasCommonOptimalSecondMoment (J : JMDP S A) : Prop :=
  ∀ σ σ' : S → A, J.toMDP.IsOptimalSelector σ → J.toMDP.IsOptimalSelector σ' →
    J.optimalSelectorMoment σ = J.optimalSelectorMoment σ'

/-- The canonical common second-moment fixed point $M^*$ under Condition 2, obtained by evaluating
`optimalSelectorMoment` at an optimal selector. -/
def commonOptimalSecondMoment (J : JMDP S A) : (S × A) × (S × A) → ℝ :=
  J.optimalSelectorMoment (Classical.choose J.toMDP.exists_isOptimalSelector)

/-- Under Condition 2 (`HasCommonOptimalSecondMoment`), every optimal selector $\sigma$ has
$M^\sigma = M^*$. -/
lemma optimalSelectorMoment_eq_common (J : JMDP S A)
    (hcommon : J.HasCommonOptimalSecondMoment) {σ : S → A}
    (hσ : J.toMDP.IsOptimalSelector σ) :
    J.optimalSelectorMoment σ = J.commonOptimalSecondMoment :=
  hcommon σ _ hσ (Classical.choose_spec J.toMDP.exists_isOptimalSelector)

/-! ### Greedy Second-Moment Iteration (Proposition 2) -/

/-- One-step greedy second-moment backup (`prop:2nd-indistin`, `tmlr.tex:312-318`):
$$M_{k+1}(s, a, \tilde{s}, \tilde{a}) = \mathbb{E}\bigl[
R^a \tilde{R}^{\tilde{a}} + \gamma R^a q_k(\tilde{S}'^{\tilde{a}}, \sigma_k(\tilde{S}'^{\tilde{a}}))
+ \gamma \tilde{R}^{\tilde{a}} q_k(S'^a, \sigma_k(S'^a))
+ \gamma^2 M_k(S'^a, \sigma_k(S'^a), \tilde{S}'^{\tilde{a}}, \sigma_k(\tilde{S}'^{\tilde{a}}))
\mid S = s, \tilde{S} = \tilde{s}\bigr].$$ -/
@[expose] def momentControlStep (J : JMDP S A) (q : S × A → ℝ) (σ : S → A)
    (M : (S × A) × (S × A) → ℝ) (p : (S × A) × (S × A)) : ℝ :=
  ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
    ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
      J.discount * (z.1.1 : ℝ) * q (z.2.2, σ z.2.2) +
      J.discount * (z.2.1 : ℝ) * q (z.1.2, σ z.1.2) +
      J.discount ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2)))
    ∂(J.coupledPairKernel p.1 p.2 :
      Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S)))

/-- Perturbation bound between the greedy second-moment step with $q$ and the optimal-selector
operator $\mathcal{B}^*_\sigma$ (`tmlr.tex:327-328`):
$\|\mathcal{B}_{q,\sigma} M - \mathcal{B}^*_\sigma M\|_\infty \le 2\gamma \|q - Q^*\|_\infty$. -/
lemma dist_momentControlStep_optimalSelectorMomentOp_le (J : JMDP S A)
    (q : S × A → ℝ) (σ : S → A) (M : (S × A) × (S × A) → ℝ) :
    dist (J.momentControlStep q σ M) (J.optimalSelectorMomentOp σ M) ≤
      2 * J.discount * dist q J.toMDP.qOpt := by
  have h2g : 0 ≤ 2 * J.discount := by linarith [J.discount_nonneg]
  rw [dist_pi_le_iff (mul_nonneg h2g dist_nonneg)]
  intro p
  rw [momentControlStep, optimalSelectorMomentOp_def, Real.dist_eq]
  rw [← integral_sub
    (J.integrable_secondMomentIntegrand p.1 p.2
      (fun s ↦ q (s, σ s)) (fun s ↦ q (s, σ s))
      (fun ss ↦ M ((ss.1, σ ss.1), (ss.2, σ ss.2))))
    (J.integrable_secondMomentIntegrand p.1 p.2
      (fun s ↦ J.toMDP.qOpt (s, σ s)) (fun s ↦ J.toMDP.qOpt (s, σ s))
      (fun ss ↦ M ((ss.1, σ ss.1), (ss.2, σ ss.2))))]
  calc |∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
          (((z.1.1 : ℝ) * (z.2.1 : ℝ) +
              J.discount * (z.1.1 : ℝ) * q (z.2.2, σ z.2.2) +
              J.discount * (z.2.1 : ℝ) * q (z.1.2, σ z.1.2) +
              J.discount ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))) -
            ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
              J.discount * (z.1.1 : ℝ) * J.toMDP.qOpt (z.2.2, σ z.2.2) +
              J.discount * (z.2.1 : ℝ) * J.toMDP.qOpt (z.1.2, σ z.1.2) +
              J.discount ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))))
          ∂(J.coupledPairKernel p.1 p.2 : Measure _)|
    _ ≤ ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
          |((z.1.1 : ℝ) * (z.2.1 : ℝ) +
              J.discount * (z.1.1 : ℝ) * q (z.2.2, σ z.2.2) +
              J.discount * (z.2.1 : ℝ) * q (z.1.2, σ z.1.2) +
              J.discount ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))) -
            ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
              J.discount * (z.1.1 : ℝ) * J.toMDP.qOpt (z.2.2, σ z.2.2) +
              J.discount * (z.2.1 : ℝ) * J.toMDP.qOpt (z.1.2, σ z.1.2) +
              J.discount ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2)))|
          ∂(J.coupledPairKernel p.1 p.2 : Measure _) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
          2 * J.discount * dist q J.toMDP.qOpt
          ∂(J.coupledPairKernel p.1 p.2 : Measure _) := by
        refine integral_mono ?_ (integrable_const _) fun z ↦ ?_
        · exact ((J.integrable_secondMomentIntegrand p.1 p.2
              (fun s ↦ q (s, σ s)) (fun s ↦ q (s, σ s))
              (fun ss ↦ M ((ss.1, σ ss.1), (ss.2, σ ss.2)))).sub
            (J.integrable_secondMomentIntegrand p.1 p.2
              (fun s ↦ J.toMDP.qOpt (s, σ s)) (fun s ↦ J.toMDP.qOpt (s, σ s))
              (fun ss ↦ M ((ss.1, σ ss.1), (ss.2, σ ss.2))))).abs
        · have hid : ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
              J.discount * (z.1.1 : ℝ) * q (z.2.2, σ z.2.2) +
              J.discount * (z.2.1 : ℝ) * q (z.1.2, σ z.1.2) +
              J.discount ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))) -
            ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
              J.discount * (z.1.1 : ℝ) * J.toMDP.qOpt (z.2.2, σ z.2.2) +
              J.discount * (z.2.1 : ℝ) * J.toMDP.qOpt (z.1.2, σ z.1.2) +
              J.discount ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))) =
            J.discount * (z.1.1 : ℝ) * (q (z.2.2, σ z.2.2) - J.toMDP.qOpt (z.2.2, σ z.2.2)) +
            J.discount * (z.2.1 : ℝ) * (q (z.1.2, σ z.1.2) - J.toMDP.qOpt (z.1.2, σ z.1.2)) := by
            ring
          rw [hid]
          have hd₁ : |q (z.2.2, σ z.2.2) - J.toMDP.qOpt (z.2.2, σ z.2.2)| ≤
              dist q J.toMDP.qOpt := by
            rw [← Real.dist_eq]; exact dist_le_pi_dist q J.toMDP.qOpt (z.2.2, σ z.2.2)
          have hd₂ : |q (z.1.2, σ z.1.2) - J.toMDP.qOpt (z.1.2, σ z.1.2)| ≤
              dist q J.toMDP.qOpt := by
            rw [← Real.dist_eq]; exact dist_le_pi_dist q J.toMDP.qOpt (z.1.2, σ z.1.2)
          have ht₁ : |J.discount * (z.1.1 : ℝ) *
              (q (z.2.2, σ z.2.2) - J.toMDP.qOpt (z.2.2, σ z.2.2))| ≤
              J.discount * dist q J.toMDP.qOpt := by
            rw [abs_mul, abs_mul, abs_of_nonneg J.discount_nonneg,
              abs_of_nonneg z.1.1.2.1]
            calc J.discount * (z.1.1 : ℝ) *
                  |q (z.2.2, σ z.2.2) - J.toMDP.qOpt (z.2.2, σ z.2.2)|
              _ ≤ J.discount * 1 * dist q J.toMDP.qOpt := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left z.1.1.2.2 J.discount_nonneg)
                    hd₁ (abs_nonneg _) (mul_nonneg J.discount_nonneg zero_le_one)
              _ = J.discount * dist q J.toMDP.qOpt := by ring
          have ht₂ : |J.discount * (z.2.1 : ℝ) *
              (q (z.1.2, σ z.1.2) - J.toMDP.qOpt (z.1.2, σ z.1.2))| ≤
              J.discount * dist q J.toMDP.qOpt := by
            rw [abs_mul, abs_mul, abs_of_nonneg J.discount_nonneg,
              abs_of_nonneg z.2.1.2.1]
            calc J.discount * (z.2.1 : ℝ) *
                  |q (z.1.2, σ z.1.2) - J.toMDP.qOpt (z.1.2, σ z.1.2)|
              _ ≤ J.discount * 1 * dist q J.toMDP.qOpt := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left z.2.1.2.2 J.discount_nonneg)
                    hd₂ (abs_nonneg _) (mul_nonneg J.discount_nonneg zero_le_one)
              _ = J.discount * dist q J.toMDP.qOpt := by ring
          calc |J.discount * (z.1.1 : ℝ) * (q (z.2.2, σ z.2.2) - J.toMDP.qOpt (z.2.2, σ z.2.2)) +
                  J.discount * (z.2.1 : ℝ) * (q (z.1.2, σ z.1.2) - J.toMDP.qOpt (z.1.2, σ z.1.2))|
            _ ≤ |J.discount * (z.1.1 : ℝ) * (q (z.2.2, σ z.2.2) - J.toMDP.qOpt (z.2.2, σ z.2.2))| +
                |J.discount * (z.2.1 : ℝ) * (q (z.1.2, σ z.1.2) - J.toMDP.qOpt (z.1.2, σ z.1.2))| :=
                abs_add_le _ _
            _ ≤ J.discount * dist q J.toMDP.qOpt + J.discount * dist q J.toMDP.qOpt :=
                add_le_add ht₁ ht₂
            _ = 2 * J.discount * dist q J.toMDP.qOpt := by ring
    _ = 2 * J.discount * dist q J.toMDP.qOpt := by simp

/-- Contractive recurrence with vanishing perturbation: if $0 \le d_n$, $0 \le r < 1$,
$d_{n+1} \le r d_n + e_n$, and $e_n \to 0$, then $d_n \to 0$. -/
private lemma tendsto_zero_of_contractive_perturbation {d e : ℕ → ℝ} {r : ℝ}
    (hd : ∀ n, 0 ≤ d n) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ n, d (n + 1) ≤ r * d n + e n)
    (he : Filter.Tendsto e Filter.atTop (nhds 0)) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hδ : 0 < ε * (1 - r) / 2 := div_pos (mul_pos hε h1r) zero_lt_two
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp he (ε * (1 - r) / 2) hδ
  have hbound : ∀ m : ℕ, d (N₁ + m) ≤ r ^ m * d N₁ + (ε / 2) * (1 - r ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have he_m : e (N₁ + m) ≤ ε * (1 - r) / 2 := by
        have h1 := hN₁ (N₁ + m) (Nat.le_add_right N₁ m)
        rw [Real.dist_eq, sub_zero] at h1
        exact le_trans (le_abs_self _) (le_of_lt h1)
      have hmul : r * d (N₁ + m) ≤ r * (r ^ m * d N₁ + (ε / 2) * (1 - r ^ m)) :=
        mul_le_mul_of_nonneg_left ih hr0
      calc d (N₁ + (m + 1))
        _ = d ((N₁ + m) + 1) := by ring_nf
        _ ≤ r * d (N₁ + m) + e (N₁ + m) := hstep (N₁ + m)
        _ ≤ r * (r ^ m * d N₁ + (ε / 2) * (1 - r ^ m)) + ε * (1 - r) / 2 :=
            add_le_add hmul he_m
        _ = r ^ (m + 1) * d N₁ + (ε / 2) * (1 - r ^ (m + 1)) := by ring
  have hpow : Filter.Tendsto (fun m : ℕ ↦ r ^ m * d N₁) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (d N₁)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd _)]
  have hm_ge : N₂ ≤ N₂ + m := Nat.le_add_right N₂ m
  have hp_lt : r ^ (N₂ + m) * d N₁ < ε / 2 := by
    have h1 := hN₂ (N₂ + m) hm_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (hd N₁))] at h1
    exact h1
  have hrpow_nonneg : 0 ≤ r ^ (N₂ + m) := pow_nonneg hr0 _
  have htail : (ε / 2) * (1 - r ^ (N₂ + m)) ≤ ε / 2 := by nlinarith
  have hsplit : N₁ + (N₂ + m) = N₁ + N₂ + m := by ring
  rw [← hsplit]
  linarith [hbound (N₂ + m)]

/-- Proposition 2 (`\label{prop:2nd-indistin}`, `tmlr.tex:302-320`):
Assume Condition 2 (`HasCommonOptimalSecondMoment`). Starting from any
$q_0 \in \mathbb{R}^{\mathcal{S} \times \mathcal{A}}$ and
$M_0 \in \mathbb{R}^{(\mathcal{S} \times \mathcal{A})^2}$, let $q_{k+1} = T q_k$ be ordinary
value iteration and let $M_{k+1}$ follow the greedy second-moment update with any greedy selector
$\sigma_k(s) \in \arg\max_{c \in \mathcal{A}} q_k(s, c)$. Then $q_k \to Q^*$ and $M_k \to M^*$ as
$k \to \infty$. -/
theorem tendsto_moment_iteration (J : JMDP S A)
    (hcommon : J.HasCommonOptimalSecondMoment)
    (q₀ : S × A → ℝ) (M₀ : (S × A) × (S × A) → ℝ)
    (σ : ℕ → S → A)
    (hσ : ∀ k : ℕ, MDP.IsGreedySelector (J.toMDP.bellmanQOp^[k] q₀) (σ k)) :
    let q : ℕ → S × A → ℝ := fun k ↦ J.toMDP.bellmanQOp^[k] q₀
    let M : ℕ → (S × A) × (S × A) → ℝ :=
      Nat.rec M₀ (fun k Mk ↦ J.momentControlStep (q k) (σ k) Mk)
    Filter.Tendsto q Filter.atTop (nhds J.toMDP.qOpt) ∧
      Filter.Tendsto M Filter.atTop (nhds J.commonOptimalSecondMoment) := by
  dsimp only
  refine ⟨J.toMDP.tendsto_bellmanQOp_iterate q₀, ?_⟩
  set q : ℕ → S × A → ℝ := fun k ↦ J.toMDP.bellmanQOp^[k] q₀
  set M : ℕ → (S × A) × (S × A) → ℝ :=
    Nat.rec M₀ (fun k Mk ↦ J.momentControlStep (q k) (σ k) Mk)
  set MOpt : (S × A) × (S × A) → ℝ := J.commonOptimalSecondMoment
  obtain ⟨K, hK⟩ := J.toMDP.exists_step_isOptimalSelector q₀ σ hσ
  have hstep_K : ∀ n : ℕ,
      dist (M (K + n + 1)) MOpt ≤
        J.discount ^ 2 * dist (M (K + n)) MOpt +
          2 * J.discount * dist (q (K + n)) J.toMDP.qOpt := by
    intro n
    have hopt_n : J.toMDP.IsOptimalSelector (σ (K + n)) := hK (K + n) (Nat.le_add_right K n)
    have hfix : J.optimalSelectorMomentOp (σ (K + n)) MOpt = MOpt := by
      dsimp [MOpt]
      rw [← J.optimalSelectorMoment_eq_common hcommon hopt_n]
      exact J.optimalSelectorMomentOp_optimalSelectorMoment (σ (K + n))
    have hM_succ : M (K + n + 1) = J.momentControlStep (q (K + n)) (σ (K + n)) (M (K + n)) := rfl
    calc dist (M (K + n + 1)) MOpt
      _ ≤ dist (J.momentControlStep (q (K + n)) (σ (K + n)) (M (K + n)))
            (J.optimalSelectorMomentOp (σ (K + n)) (M (K + n))) +
          dist (J.optimalSelectorMomentOp (σ (K + n)) (M (K + n)))
            (J.optimalSelectorMomentOp (σ (K + n)) MOpt) := by
          rw [hM_succ, hfix]
          exact dist_triangle _ _ _
      _ ≤ 2 * J.discount * dist (q (K + n)) J.toMDP.qOpt +
            J.discount ^ 2 * dist (M (K + n)) MOpt :=
          add_le_add
            (J.dist_momentControlStep_optimalSelectorMomentOp_le (q (K + n)) (σ (K + n))
              (M (K + n)))
            (J.dist_optimalSelectorMomentOp_le (σ (K + n)) (M (K + n)) MOpt)
      _ = J.discount ^ 2 * dist (M (K + n)) MOpt +
            2 * J.discount * dist (q (K + n)) J.toMDP.qOpt := add_comm _ _
  have he_lim : Filter.Tendsto
      (fun n : ℕ ↦ 2 * J.discount * dist (q (K + n)) J.toMDP.qOpt)
      Filter.atTop (nhds 0) := by
    have hq_lim : Filter.Tendsto (fun n : ℕ ↦ dist (q (K + n)) J.toMDP.qOpt)
        Filter.atTop (nhds 0) :=
      ((tendsto_iff_dist_tendsto_zero.mp (J.toMDP.tendsto_bellmanQOp_iterate q₀)).comp
        (Filter.tendsto_add_atTop_nat K)).congr fun n ↦ by dsimp [Function.comp]; rw [Nat.add_comm]
    simpa using hq_lim.const_mul (2 * J.discount)
  have hd_lim : Filter.Tendsto (fun n : ℕ ↦ dist (M (K + n)) MOpt)
      Filter.atTop (nhds 0) :=
    tendsto_zero_of_contractive_perturbation
      (fun _ ↦ dist_nonneg)
      (sq_nonneg J.discount)
      (by nlinarith [J.discount_pos, J.discount_lt_one])
      hstep_K
      he_lim
  rw [tendsto_iff_dist_tendsto_zero]
  exact (Filter.tendsto_add_atTop_iff_nat K).mp (hd_lim.congr fun n ↦ by simp [Nat.add_comm])

end MomentControl

end JMDP

end Papers.arxiv_2608_22765
