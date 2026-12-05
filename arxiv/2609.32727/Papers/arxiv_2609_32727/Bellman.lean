module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyu Lu, Zijun Chen, Nian Si,
   "Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees
   under Weak Communication", arXiv:2609.32727 (v1), https://arxiv.org/abs/2609.32727v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2609_32727.Defs

/-!
# Robust Bellman Operators, Contraction Fixed Points, Generative Model, and DR-ARL

This module formalizes the robust Bellman operators, SA-rectangular reductions, Banach contraction
fixed points, generative sampling model, good concentration event, and Algorithm 1 (`DR-ARL`) from
Sections 2.2–2.3, Section 3.2, Appendix A, and Appendix B of Chenyu Lu, Zijun Chen, and Nian Si,
*Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees under Weak
Communication* (`arXiv:2609.32727v1`):

- Well-formed statewise uncertainty sets `IsStateUncertaintySet` and verification on all eight
  KL, `f_k`, TV, and `W_ℓ` SA- and S-rectangular uncertainty sets.
- Stage payoff `stagePayoff`, fixed-policy discounted Bellman operators `sPolicyBellmanOp` and
  `saPolicyBellmanOp`, optimal discounted and average-reward Bellman operators `optDiscBellmanOp`
  (`T_γ^*`) and `optAvgBellmanOp` (`T^*`, Definition `\ref{defn:bellman-operators}`), inf-sup
  operators `infSupDiscOp` and `infSupAvgOp` (Lemma `\ref{lem:inf-sup-constant-gain-existence}`),
  and constant-gain Bellman equation `IsConstantGainSolution` (`\eqref{eq:constant-gain-bellman}`).
- Monotonicity, constant-shift homogeneity, SA-rectangular operator reductions, `γ`-contraction,
  and unique discounted fixed points `optDiscValue` (`v_γ^*`).
- Generative model `SampleSpace`, `generativePMF`, `generativeProb`, empirical transition kernel
  `empiricalKernel` (`\eqref{equ:empirical_kernel}`), good relative-error event `goodEvent`
  (`Ω_{n,η}`, Definition `\ref{def:good-event}`), radius `goodEventRadius`, and Algorithm 1
  (`discountSchedule`, `drArlValueEst`, `IsGreedyEmpiricalPolicy`, `drArlSAPolicy`).

## Main declarations

- `Papers.arxiv_2609_32727.IsStateUncertaintySet`
- `Papers.arxiv_2609_32727.stagePayoff`, `Papers.arxiv_2609_32727.sPolicyBellmanOp`,
  `Papers.arxiv_2609_32727.saPolicyBellmanOp`, `Papers.arxiv_2609_32727.optDiscBellmanOp`,
  `Papers.arxiv_2609_32727.optAvgBellmanOp`, `Papers.arxiv_2609_32727.infSupDiscOp`,
  `Papers.arxiv_2609_32727.infSupAvgOp`
- `Papers.arxiv_2609_32727.optDiscValue`, `Papers.arxiv_2609_32727.IsConstantGainSolution`
- `Papers.arxiv_2609_32727.SampleSpace`, `Papers.arxiv_2609_32727.generativePMF`,
  `Papers.arxiv_2609_32727.generativeProb`, `Papers.arxiv_2609_32727.empiricalKernel`,
  `Papers.arxiv_2609_32727.goodEvent`, `Papers.arxiv_2609_32727.goodEventRadius`
- `Papers.arxiv_2609_32727.discountSchedule`, `Papers.arxiv_2609_32727.drArlValueEst`,
  `Papers.arxiv_2609_32727.IsGreedyEmpiricalPolicy`, `Papers.arxiv_2609_32727.drArlSAPolicy`

## Source correspondence

- `sections/PreliminariesAndProblemFormulation.tex` (`arXiv:2609.32727v1`, lines 97–145):
  - `\label{defn:bellman-operators}` (`\eqref{eq:discounted-bellman-operator}`,
    `\eqref{eq:average-bellman-operator}`): `optDiscBellmanOp`, `optAvgBellmanOp`, `optDiscValue`.
  - `\eqref{eq:constant-gain-bellman}`: `IsConstantGainSolution`.
- `sections/SRectangularAndSARectangularDR_AMDP.tex` (`arXiv:2609.32727v1`, lines 133–164):
  - `\eqref{equ:empirical_kernel}`: `SampleSpace`, `generativePMF`, `generativeProb`,
    `empiricalKernel`.
  - `\label{alg:dr-amdp-reduction}`
    (`\eqref{equ:empirical_robust_discounted_bellman_equation_sa_rect}`,
    `\eqref{equ:empirial_robust_discounted_bellman_equation_s_rect}`): `discountSchedule`,
    `drArlValueEst`, `IsGreedyEmpiricalPolicy`, `drArlSAPolicy`.
- `appendices/NotationsAndDualForms.tex` (`arXiv:2609.32727v1`, lines 118–189):
  - `\eqref{eq:sa-discount-policy-bellman-operator}`,
    `\eqref{eq:s-discount-policy-bellman-operator}`: `saPolicyBellmanOp`, `sPolicyBellmanOp`.
  - `\label{def:good-event}`: `goodEvent`, `goodEventRadius`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Statewise Uncertainty Set Regularity and Center Membership -/

section StateUncertaintySet

variable {S A : Type*}

/-- A statewise uncertainty family `P_set : S → Set (A → S → ℝ)` is nonempty at each state and
consists of action-indexed probability distributions `q_s a ∈ Δ(S)`. -/
def IsStateUncertaintySet [Fintype S] (P_set : S → Set (A → S → ℝ)) : Prop :=
  (∀ s, (P_set s).Nonempty) ∧ ∀ s, ∀ q_s ∈ P_set s, ∀ a, IsProbDist (q_s a)

lemma isStateUncertaintySet_iff [Fintype S] {P_set : S → Set (A → S → ℝ)} :
    IsStateUncertaintySet P_set ↔
      (∀ s, (P_set s).Nonempty) ∧ ∀ s, ∀ q_s ∈ P_set s, ∀ a, IsProbDist (q_s a) :=
  Iff.rfl

lemma IsStateUncertaintySet.nonempty [Fintype S] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (s : S) : (P_set s).Nonempty :=
  hP.1 s

lemma IsStateUncertaintySet.isProbDist [Fintype S] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) {s : S} {q_s : A → S → ℝ} (hq : q_s ∈ P_set s) (a : A) :
    IsProbDist (q_s a) :=
  hP.2 s q_s hq a

lemma IsStateUncertaintySet.exists_inUncertaintySet [Fintype S] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) :
    ∃ Q : S → A → S → ℝ, inUncertaintySet P_set Q ∧ IsTransitionKernel Q := by
  refine ⟨fun s ↦ (hP.nonempty s).some, fun s ↦ (hP.nonempty s).some_mem, fun s a ↦ ?_⟩
  exact hP.isProbDist (hP.nonempty s).some_mem a

lemma wassersteinDist_self [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {p : S → ℝ} (hp : IsProbDist p) : wassersteinDist ℓ p p = 0 := by
  classical
  have hℓpos : 0 < ℓ := by linarith
  have h1ℓ : 1 / ℓ ≠ 0 := one_div_ne_zero hℓpos.ne'
  let ξ₀ : S → S → ℝ := fun x y ↦ if x = y then p x else 0
  have hξ₀ : IsDiscreteCoupling p p ξ₀ := by
    rw [isDiscreteCoupling_iff]
    refine ⟨fun x y ↦ by dsimp [ξ₀]; split_ifs with h <;> [exact hp.nonneg x; exact le_rfl],
      fun x ↦ by simp [ξ₀], fun y ↦ by simp [ξ₀]⟩
  have hsum₀ : (∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ₀ x y) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rcases eq_or_ne x y with rfl | hne
    · simp [ξ₀, Real.zero_rpow hℓpos.ne']
    · simp [ξ₀, hne]
  have h0 : sInf {c : ℝ | ∃ ξ : S → S → ℝ, IsDiscreteCoupling p p ξ ∧
      c = ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y} = 0 := by
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ ⟨ξ₀, hξ₀, hsum₀.symm⟩
      rintro _ ⟨ξ, hξ, rfl⟩
      exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg x y)
    · refine le_csInf ⟨0, ⟨ξ₀, hξ₀, hsum₀.symm⟩⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg x y)
  rw [wassersteinDist_def, h0, Real.zero_rpow h1ℓ]

lemma center_mem_klLocalSet [Fintype S] {p : S → ℝ} (hp : IsProbDist p) {δ : ℝ} (hδ : 0 ≤ δ) :
    p ∈ klLocalSet p δ :=
  ⟨hp, absCont_refl p, by simp [hδ]⟩

lemma center_mem_fkLocalSet [Fintype S] (k : ℝ) {p : S → ℝ} (hp : IsProbDist p) {δ : ℝ}
    (hδ : 0 ≤ δ) : p ∈ fkLocalSet k p δ :=
  ⟨hp, absCont_refl p, by simp [hδ]⟩

lemma center_mem_tvLocalSet [Fintype S] {p : S → ℝ} (hp : IsProbDist p) {δ : ℝ} (hδ : 0 ≤ δ) :
    p ∈ tvLocalSet p δ :=
  ⟨hp, by rw [finTvDist_self]; exact hδ⟩

lemma center_mem_wassersteinLocalSet [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {p : S → ℝ} (hp : IsProbDist p) {δ : ℝ} (hδ : 0 ≤ δ) : p ∈ wassersteinLocalSet ℓ p δ :=
  ⟨hp, by rw [wassersteinDist_self hℓ hp]; exact hδ⟩

lemma isStateUncertaintySet_klSASet [Fintype S] {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsStateUncertaintySet (klSASet P δ) :=
  ⟨fun s ↦ ⟨P s, fun a ↦ center_mem_klLocalSet (hP s a) hδ⟩, fun _ _ hq a ↦ (hq a).1⟩

lemma isStateUncertaintySet_klSSet [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 ≤ δ) : IsStateUncertaintySet (klSSet P δ) :=
  ⟨fun s ↦ ⟨P s, ⟨fun a ↦ ⟨hP s a, absCont_refl _⟩, by
    simp only [klDivDist_self, Finset.sum_const_zero]; positivity⟩⟩, fun _ _ hq a ↦ (hq.1 a).1⟩

lemma isStateUncertaintySet_fkSASet [Fintype S] (k : ℝ) {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 ≤ δ) : IsStateUncertaintySet (fkSASet k P δ) :=
  ⟨fun s ↦ ⟨P s, fun a ↦ center_mem_fkLocalSet k (hP s a) hδ⟩, fun _ _ hq a ↦ (hq a).1⟩

lemma isStateUncertaintySet_fkSSet [Fintype S] [Fintype A] (k : ℝ) {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 ≤ δ) : IsStateUncertaintySet (fkSSet k P δ) :=
  ⟨fun s ↦ ⟨P s, ⟨fun a ↦ ⟨hP s a, absCont_refl _⟩, by
    simp only [fkDivDist_self, Finset.sum_const_zero]; positivity⟩⟩, fun _ _ hq a ↦ (hq.1 a).1⟩

lemma isStateUncertaintySet_tvSASet [Fintype S] {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsStateUncertaintySet (tvSASet P δ) :=
  ⟨fun s ↦ ⟨P s, fun a ↦ center_mem_tvLocalSet (hP s a) hδ⟩, fun _ _ hq a ↦ (hq a).1⟩

lemma isStateUncertaintySet_tvSSet [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 ≤ δ) : IsStateUncertaintySet (tvSSet P δ) :=
  ⟨fun s ↦ ⟨P s, ⟨fun a ↦ hP s a, by
    simp only [finTvDist_self, Finset.sum_const_zero]; positivity⟩⟩, fun _ _ hq a ↦ hq.1 a⟩

lemma isStateUncertaintySet_wassersteinSASet [Fintype S] [PseudoMetricSpace S] {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsStateUncertaintySet (wassersteinSASet ℓ P δ) :=
  ⟨fun s ↦ ⟨P s, fun a ↦ center_mem_wassersteinLocalSet hℓ (hP s a) hδ⟩,
    fun _ _ hq a ↦ (hq a).1⟩

lemma isStateUncertaintySet_wassersteinSSet [Fintype S] [Fintype A] [PseudoMetricSpace S] {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsStateUncertaintySet (wassersteinSSet ℓ P δ) :=
  ⟨fun s ↦ ⟨P s, ⟨fun a ↦ hP s a, by
    have h0 : ∑ a : A, wassersteinDist ℓ (P s a) (P s a) ^ ℓ = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [wassersteinDist_self hℓ (hP s a), Real.zero_rpow (by linarith)]
    rw [h0]; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hδ _)⟩⟩,
    fun _ _ hq a ↦ hq.1 a⟩

lemma isStateUncertaintySet_of_divergence_or_metric [Fintype S] [Fintype A]
    {P P' : S → A → S → ℝ} {hP : IsTransitionKernel P} (hP' : IsTransitionKernel P')
    {δ : ℝ} {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)}
    (hU : IsDivergenceUncertainty P hP δ U_map ∨ IsMetricUncertainty δ U_map) :
    IsStateUncertaintySet (U_map P') := by
  rw [isDivergenceUncertainty_iff, isMetricUncertainty_iff] at hU
  rcases hU with ⟨-, hδ, hcases⟩ | ⟨hδ, hcases⟩
  · rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, -, rfl, -⟩ | ⟨k, -, rfl, -⟩
    · exact isStateUncertaintySet_klSASet hP' hδ
    · exact isStateUncertaintySet_klSSet hP' hδ
    · exact isStateUncertaintySet_fkSASet k hP' hδ
    · exact isStateUncertaintySet_fkSSet k hP' hδ
  · rcases hcases with rfl | rfl | ⟨ms, ℓ, hℓ, rfl | rfl⟩
    · exact isStateUncertaintySet_tvSASet hP' hδ.le
    · exact isStateUncertaintySet_tvSSet hP' hδ.le
    · exact @isStateUncertaintySet_wassersteinSASet S A _ ms.toPseudoMetricSpace ℓ hℓ P' hP' δ hδ.le
    · exact @isStateUncertaintySet_wassersteinSSet S A _ _ ms.toPseudoMetricSpace ℓ hℓ P' hP' δ
        hδ.le

end StateUncertaintySet

/-! ### 2. Robust Bellman Operators, SA-Rectangular Reductions, and Fixed Points -/

section BellmanOperators

/-- Stage payoff vector `z_{s,a}(x) := r(s, a, x) + γ v(x)`
(`NotationsAndDualForms.tex`, line 199). -/
def stagePayoff {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) (a : A)
    (x : S) : ℝ :=
  r s a x + γ * v x

@[simp]
lemma stagePayoff_apply {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) (a : A)
    (x : S) : stagePayoff r γ v s a x = r s a x + γ * v x :=
  rfl

lemma spanNorm_stagePayoff_le {S A : Type*} [Fintype S] [Nonempty S] {r : S → A → S → ℝ}
    (hr : IsRewardBounded r) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (v : S → ℝ) (s : S) (a : A) :
    spanNorm (stagePayoff r γ v s a) ≤ 1 + spanNorm v := by
  have h1 : stagePayoff r γ v s a = r s a + γ • v := rfl
  rw [h1]
  calc
    spanNorm (r s a + γ • v) ≤ spanNorm (r s a) + spanNorm (γ • v) := spanNorm_add_le _ _
    _ = spanNorm (r s a) + γ * spanNorm v := by rw [spanNorm_smul_of_nonneg hγ₀]
    _ ≤ 1 + 1 * spanNorm v :=
        add_le_add (hr.spanNorm_le_one s a)
          (mul_le_mul_of_nonneg_right hγ₁ (spanNorm_nonneg v))
    _ = 1 + spanNorm v := by ring

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Fixed-policy S-rectangular discounted Bellman operator
`T_γ^π(v)(s) := inf_{q_s ∈ P_s} ∑_{a, s'} π(a | s) q_{s,a}(s') (r(s, a, s') + γ v(s'))`
(`\eqref{eq:s-discount-policy-bellman-operator}`). -/
def sPolicyBellmanOp (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) (s : S) : ℝ :=
  sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s)

lemma sPolicyBellmanOp_apply (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    sPolicyBellmanOp P_set r γ π v s =
      sInf ((fun q_s : A → S → ℝ ↦
        ∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s) :=
  rfl

/-- Fixed-policy SA-rectangular discounted Bellman operator
`T_γ^π(v)(s) := ∑_{a ∈ A} π(a | s) inf_{q ∈ P_{s,a}} q[r(s, a, ·) + γ v]`
(`\eqref{eq:sa-discount-policy-bellman-operator}`). -/
def saPolicyBellmanOp (P_sa : S → A → Set (S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) (s : S) : ℝ :=
  ∑ a : A, π s a * sInf ((fun q : S → ℝ ↦ expect q (stagePayoff r γ v s a)) '' P_sa s a)

lemma saPolicyBellmanOp_apply (P_sa : S → A → Set (S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    saPolicyBellmanOp P_sa r γ π v s =
      ∑ a : A, π s a * sInf ((fun q : S → ℝ ↦ expect q (stagePayoff r γ v s a)) '' P_sa s a) :=
  rfl

private lemma bddBelow_localExpect {U : Set (S → ℝ)} (hU : ∀ q ∈ U, IsProbDist q) (f : S → ℝ) :
    BddBelow ((fun q : S → ℝ ↦ expect q f) '' U) :=
  ⟨-‖f‖, by
    rintro _ ⟨q, hq, rfl⟩
    exact neg_le.mp ((neg_le_abs _).trans (abs_expect_le_norm (hU q hq) f))⟩

private lemma bddBelow_stateExpect {P_set : S → Set (A → S → ℝ)} (hP : IsStateUncertaintySet P_set)
    (r : S → A → S → ℝ) (γ : ℝ) (φ : A → ℝ) (hφ : IsProbDist φ) (v : S → ℝ) (s : S) :
    BddBelow ((fun q_s : A → S → ℝ ↦
      ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s) := by
  refine ⟨-∑ a : A, φ a * ‖stagePayoff r γ v s a‖, ?_⟩
  rintro _ ⟨q_s, hq, rfl⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have habs := abs_expect_le_norm (hP.isProbDist hq a) (stagePayoff r γ v s a)
  have hlow : -‖stagePayoff r γ v s a‖ ≤ expect (q_s a) (stagePayoff r γ v s a) :=
    neg_le.mp ((neg_le_abs _).trans habs)
  linarith [mul_le_mul_of_nonneg_left hlow (hφ.nonneg a)]

/-- Under SA-rectangularity `P_s = ∏_{a ∈ A} P_{s,a}`, the S-rectangular fixed-policy Bellman
operator reduces identically to `saPolicyBellmanOp`. -/
lemma sPolicyBellmanOp_saLift {P_sa : S → A → Set (S → ℝ)}
    (hne : ∀ s a, (P_sa s a).Nonempty) (hprob : ∀ s a, ∀ q ∈ P_sa s a, IsProbDist q)
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) :
    sPolicyBellmanOp (saLift P_sa) r γ π v = saPolicyBellmanOp P_sa r γ π v := by
  ext s
  have hState : IsStateUncertaintySet (saLift P_sa) :=
    ⟨fun s' ↦ ⟨fun a ↦ (hne s' a).some, fun a ↦ (hne s' a).some_mem⟩,
      fun s' q_s hq a ↦ hprob s' a (q_s a) (hq a)⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hA : Nonempty A
    · have hcard : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hεA : 0 < ε / (Fintype.card A : ℝ) := div_pos hε hcard
      have hex : ∀ a : A, ∃ q ∈ P_sa s a,
          π s a * expect q (stagePayoff r γ v s a) ≤
            π s a * sInf ((fun q ↦ expect q (stagePayoff r γ v s a)) '' P_sa s a) +
              ε / (Fintype.card A : ℝ) := fun a ↦ by
        rcases eq_or_lt_of_le ((hπ s).nonneg a) with ha0 | hapos
        · refine ⟨(hne s a).some, (hne s a).some_mem, ?_⟩
          rw [← ha0]; linarith
        · have hlt : sInf ((fun q ↦ expect q (stagePayoff r γ v s a)) '' P_sa s a) <
              sInf ((fun q ↦ expect q (stagePayoff r γ v s a)) '' P_sa s a) +
                ε / (Fintype.card A : ℝ) / π s a :=
            lt_add_of_pos_right _ (div_pos hεA hapos)
          obtain ⟨_, ⟨q, hq, rfl⟩, hqlt⟩ :=
            (csInf_lt_iff (bddBelow_localExpect (hprob s a) _) ((hne s a).image _)).mp hlt
          refine ⟨q, hq, ?_⟩
          have hmul := mul_lt_mul_of_pos_left hqlt hapos
          rw [mul_add, mul_div_cancel₀ _ hapos.ne'] at hmul
          exact hmul.le
      choose q_s hq_mem hq_le using hex
      calc
        sPolicyBellmanOp (saLift P_sa) r γ π v s
          ≤ ∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a) :=
            csInf_le (bddBelow_stateExpect hState r γ (π s) (hπ s) v s) ⟨q_s, hq_mem, rfl⟩
        _ ≤ ∑ a : A, (π s a * sInf ((fun q ↦ expect q (stagePayoff r γ v s a)) '' P_sa s a) +
              ε / (Fintype.card A : ℝ)) := Finset.sum_le_sum fun a _ ↦ hq_le a
        _ = saPolicyBellmanOp P_sa r γ π v s + ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_div_cancel₀ _ hcard.ne']
            rfl
    · rw [not_nonempty_iff] at hA
      have h0s : sPolicyBellmanOp (saLift P_sa) r γ π v s = 0 := by
        unfold sPolicyBellmanOp
        have himg : ((fun q_s : A → S → ℝ ↦
            ∑ a : A, π s a * expect (q_s a) (stagePayoff r γ v s a)) '' saLift P_sa s) = {0} := by
          ext y
          simp only [Set.mem_image, Set.mem_singleton_iff, Finset.univ_eq_empty, Finset.sum_empty]
          exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨IsEmpty.elim hA, fun a ↦ hA.elim a, hy.symm⟩⟩
        rw [himg, csInf_singleton]
      have h0sa : saPolicyBellmanOp P_sa r γ π v s = 0 := by
        simp [saPolicyBellmanOp]
      linarith
  · refine le_csInf ((hState.nonempty s).image _) ?_
    rintro _ ⟨q_s, hq, rfl⟩
    refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ((hπ s).nonneg a)
    exact csInf_le (bddBelow_localExpect (hprob s a) _) ⟨q_s a, hq a, rfl⟩

/-- Optimal discounted Bellman operator `T_γ^* : (S → ℝ) → (S → ℝ)`
(Definition `\ref{defn:bellman-operators}`, `\eqref{eq:discounted-bellman-operator}`). -/
def optDiscBellmanOp (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) : ℝ :=
  sSup ((fun φ : A → ℝ ↦
    sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) ''
      P_set s)) '' {φ | IsProbDist φ})

lemma optDiscBellmanOp_apply (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) :
    optDiscBellmanOp P_set r γ v s =
      sSup ((fun φ : A → ℝ ↦
        sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) ''
          P_set s)) '' {φ | IsProbDist φ}) :=
  rfl

/-- Optimal average-reward Bellman operator `T^* : (S → ℝ) → (S → ℝ)`
(Definition `\ref{defn:bellman-operators}`, `\eqref{eq:average-bellman-operator}`). -/
def optAvgBellmanOp (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (v : S → ℝ) (s : S) :
    ℝ :=
  sSup ((fun φ : A → ℝ ↦
    sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (fun x ↦ r s a x + v x)) ''
      P_set s)) '' {φ | IsProbDist φ})

lemma optAvgBellmanOp_apply (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (v : S → ℝ)
    (s : S) :
    optAvgBellmanOp P_set r v s =
      sSup ((fun φ : A → ℝ ↦
        sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (fun x ↦ r s a x + v x)) ''
          P_set s)) '' {φ | IsProbDist φ}) :=
  rfl

lemma optAvgBellmanOp_eq_optDiscBellmanOp_one (P_set : S → Set (A → S → ℝ))
    (r : S → A → S → ℝ) (v : S → ℝ) :
    optAvgBellmanOp P_set r v = optDiscBellmanOp P_set r 1 v := by
  ext s
  have hpay : ∀ a : A, (fun x ↦ r s a x + v x) = stagePayoff r 1 v s a := fun a ↦ by
    ext x; simp [stagePayoff]
  simp_rw [optAvgBellmanOp, optDiscBellmanOp, hpay]

/-- Inf-sup discounted operator (`\eqref{eq:inf-sup-discounted}` in Lemma 1). -/
def infSupDiscOp (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) : ℝ :=
  sInf ((fun q_s : A → S → ℝ ↦
    sSup ((fun φ : A → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) ''
      {φ | IsProbDist φ})) '' P_set s)

lemma infSupDiscOp_apply (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) :
    infSupDiscOp P_set r γ v s =
      sInf ((fun q_s : A → S → ℝ ↦
        sSup ((fun φ : A → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) ''
          {φ | IsProbDist φ})) '' P_set s) :=
  rfl

/-- Inf-sup average-reward operator (`\eqref{eq:inf-sup-constant-gain}` in Lemma 1). -/
def infSupAvgOp (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (α : ℝ)
    (u : S → ℝ) (s : S) : ℝ :=
  sInf ((fun q_s : A → S → ℝ ↦
    sSup ((fun φ : A → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (fun x ↦ r s a x - α + u x)) ''
      {φ | IsProbDist φ})) '' P_set s)

lemma infSupAvgOp_apply (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (α : ℝ)
    (u : S → ℝ) (s : S) :
    infSupAvgOp P_set r α u s =
      sInf ((fun q_s : A → S → ℝ ↦
        sSup ((fun φ : A → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (fun x ↦ r s a x - α + u x)) ''
          {φ | IsProbDist φ})) '' P_set s) :=
  rfl

private lemma bddAbove_actionSup [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    BddAbove ((fun φ : A → ℝ ↦
      sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) ''
        P_set s)) '' {φ | IsProbDist φ}) := by
  obtain ⟨q₀, hq₀⟩ := hP.nonempty s
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ‖stagePayoff r γ v s a‖), ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  calc
    sInf ((fun q_s : A → S → ℝ ↦ ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s)
      ≤ ∑ a : A, φ a * expect (q₀ a) (stagePayoff r γ v s a) :=
        csInf_le (bddBelow_stateExpect hP r γ φ hφ v s) ⟨q₀, hq₀, rfl⟩
    _ ≤ ∑ a : A, φ a * Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ‖stagePayoff r γ v s b‖) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (((le_abs_self _).trans (abs_expect_le_norm (hP.isProbDist hq₀ a) _)).trans
            (Finset.le_sup' (fun b ↦ ‖stagePayoff r γ v s b‖) (Finset.mem_univ a))) (hφ.nonneg a)
    _ = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ‖stagePayoff r γ v s b‖) := by
        rw [← Finset.sum_mul, hφ.sum_eq_one, one_mul]

private lemma probDist_set_nonempty [Nonempty A] : ({φ : A → ℝ | IsProbDist φ}).Nonempty := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact ⟨_, isProbDist_ite_eq a₀⟩

lemma sPolicyBellmanOp_le_optDiscBellmanOp [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) (γ : ℝ)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) :
    sPolicyBellmanOp P_set r γ π v ≤ optDiscBellmanOp P_set r γ v := fun s ↦
  le_csSup (bddAbove_actionSup hP r γ v s) ⟨π s, hπ s, rfl⟩

/-- Under SA-rectangularity `P_s = ∏_{a ∈ A} P_{s,a}`, `optDiscBellmanOp` reduces to
`max_{a ∈ A} inf_{q ∈ P_{s,a}} q[r(s, a, ·) + γ v]` (Definition `\ref{defn:bellman-operators}`). -/
lemma optDiscBellmanOp_saLift [Nonempty A] {P_sa : S → A → Set (S → ℝ)}
    (hne : ∀ s a, (P_sa s a).Nonempty) (hprob : ∀ s a, ∀ q ∈ P_sa s a, IsProbDist q)
    (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    optDiscBellmanOp (saLift P_sa) r γ v s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ sInf ((fun q : S → ℝ ↦ expect q (stagePayoff r γ v s a)) '' P_sa s a)) := by
  classical
  have hState : IsStateUncertaintySet (saLift P_sa) :=
    ⟨fun s' ↦ ⟨fun a ↦ (hne s' a).some, fun a ↦ (hne s' a).some_mem⟩,
      fun s' q_s hq a ↦ hprob s' a (q_s a) (hq a)⟩
  apply le_antisymm
  · refine csSup_le (probDist_set_nonempty.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hπ : IsStationaryPolicy (fun _ : S ↦ φ) := fun _ ↦ hφ
    change sPolicyBellmanOp (saLift P_sa) r γ (fun _ ↦ φ) v s ≤ _
    rw [sPolicyBellmanOp_saLift hne hprob r γ hπ v]
    unfold saPolicyBellmanOp
    calc
      ∑ a : A, φ a * sInf ((fun q ↦ expect q (stagePayoff r γ v s a)) '' P_sa s a)
        ≤ ∑ a : A, φ a * Finset.univ.sup' Finset.univ_nonempty
            (fun b ↦ sInf ((fun q ↦ expect q (stagePayoff r γ v s b)) '' P_sa s b)) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup'
              (fun b ↦ sInf ((fun q ↦ expect q (stagePayoff r γ v s b)) '' P_sa s b))
              (Finset.mem_univ a)) (hφ.nonneg a)
      _ = _ := by rw [← Finset.sum_mul, hφ.sum_eq_one, one_mul]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    have hπ : IsStationaryPolicy (detPolicy (fun _ : S ↦ a)) := isStationaryPolicy_detPolicy _
    have hle := sPolicyBellmanOp_le_optDiscBellmanOp hState r γ hπ v s
    rw [sPolicyBellmanOp_saLift hne hprob r γ hπ v] at hle
    simpa [saPolicyBellmanOp, detPolicy_apply] using hle

lemma optAvgBellmanOp_saLift [Nonempty A] {P_sa : S → A → Set (S → ℝ)}
    (hne : ∀ s a, (P_sa s a).Nonempty) (hprob : ∀ s a, ∀ q ∈ P_sa s a, IsProbDist q)
    (r : S → A → S → ℝ) (v : S → ℝ) (s : S) :
    optAvgBellmanOp (saLift P_sa) r v s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ sInf ((fun q : S → ℝ ↦ expect q (fun x ↦ r s a x + v x)) '' P_sa s a)) := by
  have hpay : ∀ a : A, (fun x ↦ r s a x + v x) = stagePayoff r 1 v s a := fun a ↦ by
    ext x; simp [stagePayoff]
  rw [optAvgBellmanOp_eq_optDiscBellmanOp_one, optDiscBellmanOp_saLift hne hprob r 1 v s]
  simp_rw [hpay]

lemma optDiscBellmanOp_mono [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {u v : S → ℝ} (huv : u ≤ v) :
    optDiscBellmanOp P_set r γ u ≤ optDiscBellmanOp P_set r γ v := fun s ↦ by
  refine csSup_le (probDist_set_nonempty.image _) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  refine le_trans ?_ (le_csSup (bddAbove_actionSup hP r γ v s) ⟨φ, hφ, rfl⟩)
  refine le_csInf ((hP.nonempty s).image _) ?_
  rintro _ ⟨q_s, hq, rfl⟩
  refine le_trans (csInf_le (bddBelow_stateExpect hP r γ φ hφ u s) ⟨q_s, hq, rfl⟩) ?_
  refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hφ.nonneg a)
  refine expect_mono (hP.isProbDist hq a).nonneg fun x ↦ ?_
  simp only [stagePayoff_apply]
  linarith [mul_le_mul_of_nonneg_left (huv x) hγ]

lemma optAvgBellmanOp_mono [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) {u v : S → ℝ} (huv : u ≤ v) :
    optAvgBellmanOp P_set r u ≤ optAvgBellmanOp P_set r v := by
  rw [optAvgBellmanOp_eq_optDiscBellmanOp_one, optAvgBellmanOp_eq_optDiscBellmanOp_one]
  exact optDiscBellmanOp_mono hP r zero_le_one huv

lemma optDiscBellmanOp_add_const [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) (γ : ℝ) (v : S → ℝ) (c : ℝ) :
    optDiscBellmanOp P_set r γ (v + Function.const S c) =
      optDiscBellmanOp P_set r γ v + Function.const S (γ * c) := by
  ext s
  have hshift : ∀ φ : A → ℝ, IsProbDist φ →
      sInf ((fun q_s : A → S → ℝ ↦
        ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ (v + Function.const S c) s a)) '' P_set s) =
      sInf ((fun q_s : A → S → ℝ ↦
        ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s) + γ * c := by
    intro φ hφ
    have hfun : ∀ q_s ∈ P_set s,
        ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ (v + Function.const S c) s a) =
        (∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) + γ * c := by
      intro q_s hq
      have hexp : ∀ a : A, expect (q_s a) (stagePayoff r γ (v + Function.const S c) s a) =
          expect (q_s a) (stagePayoff r γ v s a) + γ * c := fun a ↦ by
        have hpay : stagePayoff r γ (v + Function.const S c) s a =
            stagePayoff r γ v s a + Function.const S (γ * c) := by
          ext x; simp [stagePayoff, mul_add]; ring
        rw [hpay, expect_add, expect_const (hP.isProbDist hq a)]
      calc
        ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ (v + Function.const S c) s a)
          = ∑ a : A, (φ a * expect (q_s a) (stagePayoff r γ v s a) + φ a * (γ * c)) := by
              refine Finset.sum_congr rfl fun a _ ↦ by rw [hexp a, mul_add]
        _ = (∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) + γ * c := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hφ.sum_eq_one, one_mul]
    have himg : ((fun q_s : A → S → ℝ ↦
        ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ (v + Function.const S c) s a)) '' P_set s) =
        (· + γ * c) '' ((fun q_s : A → S → ℝ ↦
          ∑ a : A, φ a * expect (q_s a) (stagePayoff r γ v s a)) '' P_set s) := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨q_s, hq, rfl⟩
        exact ⟨_, ⟨q_s, hq, rfl⟩, (hfun q_s hq).symm⟩
      · rintro ⟨_, ⟨q_s, hq, rfl⟩, rfl⟩
        exact ⟨q_s, hq, hfun q_s hq⟩
    rw [himg]
    exact csInf_image_add_const (γ * c) ((hP.nonempty s).image _)
      (bddBelow_stateExpect hP r γ φ hφ v s)
  simp only [Pi.add_apply, Function.const_apply]
  apply le_antisymm
  · refine csSup_le (probDist_set_nonempty.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    dsimp only
    rw [hshift φ hφ]
    have hle := le_csSup (bddAbove_actionSup hP r γ v s) ⟨φ, hφ, rfl⟩
    dsimp only at hle
    exact add_le_add_left hle (γ * c)
  · rw [← le_sub_iff_add_le]
    refine csSup_le (probDist_set_nonempty.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    dsimp only
    rw [le_sub_iff_add_le, ← hshift φ hφ]
    exact le_csSup (bddAbove_actionSup hP r γ (v + Function.const S c) s) ⟨φ, hφ, rfl⟩
where
  csInf_image_add_const (d : ℝ) {T : Set ℝ} (hne : T.Nonempty) (hbdd : BddBelow T) :
      sInf ((· + d) '' T) = sInf T + d := by
    have hbdd' : BddBelow ((· + d) '' T) := by
      obtain ⟨m, hm⟩ := hbdd
      exact ⟨m + d, by rintro _ ⟨x, hx, rfl⟩; linarith [hm hx]⟩
    apply le_antisymm
    · rw [← sub_le_iff_le_add]
      refine le_csInf hne fun x hx ↦ ?_
      linarith [csInf_le hbdd' ⟨x, hx, rfl⟩]
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [csInf_le hbdd hx]

lemma optAvgBellmanOp_add_const [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) (v : S → ℝ) (c : ℝ) :
    optAvgBellmanOp P_set r (v + Function.const S c) =
      optAvgBellmanOp P_set r v + Function.const S c := by
  simpa [optAvgBellmanOp_eq_optDiscBellmanOp_one] using
    optDiscBellmanOp_add_const hP r 1 v c

lemma norm_optDiscBellmanOp_sub_le [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (u v : S → ℝ) :
    ‖optDiscBellmanOp P_set r γ u - optDiscBellmanOp P_set r γ v‖ ≤ γ * ‖u - v‖ := by
  have huv : u ≤ v + Function.const S ‖u - v‖ := fun s ↦ by
    have h : u s - v s ≤ ‖u - v‖ := (le_abs_self (u s - v s)).trans (norm_le_pi_norm (u - v) s)
    change u s ≤ v s + ‖u - v‖
    linarith
  have hvu : v ≤ u + Function.const S ‖u - v‖ := fun s ↦ by
    have h : -(u s - v s) ≤ ‖u - v‖ := (neg_le_abs (u s - v s)).trans (norm_le_pi_norm (u - v) s)
    change v s ≤ u s + ‖u - v‖
    linarith
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ (norm_nonneg _))]
  intro s
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_le_iff]
  constructor
  · have h1 := optDiscBellmanOp_mono hP r hγ huv s
    rw [optDiscBellmanOp_add_const hP r γ v ‖u - v‖] at h1
    simpa using sub_le_iff_le_add'.mpr h1
  · have h2 := optDiscBellmanOp_mono hP r hγ hvu s
    rw [optDiscBellmanOp_add_const hP r γ u ‖u - v‖] at h2
    simpa using sub_le_iff_le_add'.mpr h2

lemma contractingWith_optDiscBellmanOp [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (optDiscBellmanOp P_set r γ) :=
  ⟨hγ₁, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_optDiscBellmanOp_sub_le hP r hγ₀ u v⟩

/-- Unique fixed point `v_γ^*` of `optDiscBellmanOp P_set r γ` for `γ ∈ [0, 1)`
(`PreliminariesAndProblemFormulation.tex`, line 108). -/
def optDiscValue (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ) (γ : ℝ) : S → ℝ :=
  @dite (S → ℝ) (Nonempty A ∧ IsStateUncertaintySet P_set ∧ 0 ≤ γ ∧ γ < 1)
    (Classical.propDecidable _)
    (fun h ↦ (@contractingWith_optDiscBellmanOp S A _ _ h.1 P_set h.2.1 r γ h.2.2.1
      h.2.2.2).fixedPoint (optDiscBellmanOp P_set r γ))
    (fun _ ↦ 0)

private lemma optDiscValue_eq_fixedPoint [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    optDiscValue P_set r γ =
      (contractingWith_optDiscBellmanOp hP r hγ₀ hγ₁).fixedPoint (optDiscBellmanOp P_set r γ) := by
  have hcond : Nonempty A ∧ IsStateUncertaintySet P_set ∧ 0 ≤ γ ∧ γ < 1 :=
    ⟨‹Nonempty A›, hP, hγ₀, hγ₁⟩
  unfold optDiscValue
  exact dite_eq_left_of_eq_true (eq_true hcond)

lemma optDiscBellmanOp_optDiscValue [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    optDiscBellmanOp P_set r γ (optDiscValue P_set r γ) = optDiscValue P_set r γ := by
  rw [optDiscValue_eq_fixedPoint hP r hγ₀ hγ₁]
  exact (contractingWith_optDiscBellmanOp hP r hγ₀ hγ₁).fixedPoint_isFixedPt

lemma optDiscValue_unique [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {v : S → ℝ} (hv : optDiscBellmanOp P_set r γ v = v) :
    v = optDiscValue P_set r γ := by
  rw [optDiscValue_eq_fixedPoint hP r hγ₀ hγ₁]
  exact (contractingWith_optDiscBellmanOp hP r hγ₀ hγ₁).fixedPoint_unique hv

lemma optDiscValue_le_of_optDiscBellmanOp_le [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {v : S → ℝ} (hv : optDiscBellmanOp P_set r γ v ≤ v) :
    optDiscValue P_set r γ ≤ v := by
  have hiter : ∀ k : ℕ, (optDiscBellmanOp P_set r γ)^[k] v ≤ v := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (optDiscBellmanOp_mono hP r hγ₀ ih).trans hv
  have hconv := (contractingWith_optDiscBellmanOp hP r hγ₀ hγ₁).tendsto_iterate_fixedPoint v
  rw [← optDiscValue_eq_fixedPoint hP r hγ₀ hγ₁] at hconv
  intro s
  exact le_of_tendsto ((continuous_apply s).tendsto _ |>.comp hconv)
    (Eventually.of_forall fun k ↦ hiter k s)

lemma le_optDiscValue_of_le_optDiscBellmanOp [Nonempty A] {P_set : S → Set (A → S → ℝ)}
    (hP : IsStateUncertaintySet P_set) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {v : S → ℝ} (hv : v ≤ optDiscBellmanOp P_set r γ v) :
    v ≤ optDiscValue P_set r γ := by
  have hiter : ∀ k : ℕ, v ≤ (optDiscBellmanOp P_set r γ)^[k] v := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hv.trans (optDiscBellmanOp_mono hP r hγ₀ ih)
  have hconv := (contractingWith_optDiscBellmanOp hP r hγ₀ hγ₁).tendsto_iterate_fixedPoint v
  rw [← optDiscValue_eq_fixedPoint hP r hγ₀ hγ₁] at hconv
  intro s
  exact ge_of_tendsto ((continuous_apply s).tendsto _ |>.comp hconv)
    (Eventually.of_forall fun k ↦ hiter k s)

/-- Constant-gain optimal average-reward Bellman equation `T^*(u) = u + g 1`
(`\eqref{eq:constant-gain-bellman}`). -/
def IsConstantGainSolution (P_set : S → Set (A → S → ℝ)) (r : S → A → S → ℝ)
    (u : S → ℝ) (g : ℝ) : Prop :=
  optAvgBellmanOp P_set r u = u + Function.const S g

@[simp]
lemma isConstantGainSolution_iff {P_set : S → Set (A → S → ℝ)} {r : S → A → S → ℝ}
    {u : S → ℝ} {g : ℝ} :
    IsConstantGainSolution P_set r u g ↔ optAvgBellmanOp P_set r u = u + Function.const S g :=
  Iff.rfl

end BellmanOperators

/-! ### 3. Generative Model, Empirical Kernel, Good Event, and Algorithm 1 (`DR-ARL`) -/

section GenerativeModelAndAlgorithm

variable {S A : Type*}

/-- Sample space `(S × A) → Fin n → S` of `n` independent generative-model draws per state-action
pair (`SRectangularAndSARectangularDR_AMDP.tex`, line 133). -/
abbrev SampleSpace (S A : Type*) (n : ℕ) : Type _ :=
  (S × A) → Fin n → S

/-- Product probability weight `∏_{(s,a)} ∏_{i=1}^n p_{s,a}(ω (s, a) i)` of a sample outcome `ω`. -/
def sampleWeight [Fintype S] [Fintype A] (P : S → A → S → ℝ) {n : ℕ}
    (ω : SampleSpace S A n) : ℝ :=
  ∏ sa : S × A, ∏ i : Fin n, P sa.1 sa.2 (ω sa i)

lemma sampleWeight_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) {n : ℕ}
    (ω : SampleSpace S A n) :
    sampleWeight P ω = ∏ sa : S × A, ∏ i : Fin n, P sa.1 sa.2 (ω sa i) :=
  rfl

lemma isProbDist_sampleWeight [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (n : ℕ) :
    IsProbDist (sampleWeight P (n := n)) := by
  rw [isProbDist_iff]
  refine ⟨fun ω ↦ Finset.prod_nonneg fun sa _ ↦ Finset.prod_nonneg fun i _ ↦
    (hP sa.1 sa.2).nonneg _, ?_⟩
  unfold sampleWeight
  rw [← Fintype.prod_sum (f := fun (sa : S × A) (y : Fin n → S) ↦ ∏ i : Fin n, P sa.1 sa.2 (y i))]
  refine Finset.prod_eq_one fun sa _ ↦ ?_
  rw [← Fintype.prod_sum (f := fun (_ : Fin n) (s' : S) ↦ P sa.1 sa.2 s')]
  exact Finset.prod_eq_one fun _ _ ↦ (hP sa.1 sa.2).sum_eq_one

/-- Canonical product probability mass function on `SampleSpace S A n` under which
`(ω (s, a) i)_{s,a,i}` are mutually independent with `ω (s, a) i ~ p_{s,a}`. -/
def generativePMF [Fintype S] [Fintype A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P)
    (n : ℕ) : PMF (SampleSpace S A n) :=
  @IsProbDist.toPMF (SampleSpace S A n)
    (@Pi.instFintype (S × A) (fun _ ↦ Fin n → S)
      (@instDecidableEqProd S A (Classical.decEq S) (Classical.decEq A)) _ (fun _ ↦ inferInstance))
    (sampleWeight P)
    (@isProbDist_sampleWeight S A _ (Classical.decEq S) _ (Classical.decEq A) P hP n)

/-- Real-valued probability `P(E) ∈ [0, 1]` of an event `E ⊆ SampleSpace S A n` under the
canonical `n`-sample generative model (`Measure.real` of `(generativePMF P hP n).toMeasure` on the
discrete measurable space). -/
def generativeProb [Fintype S] [Fintype A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P)
    (n : ℕ) (E : Set (SampleSpace S A n)) : ℝ :=
  @Measure.real (SampleSpace S A n) ⊤ (@PMF.toMeasure (SampleSpace S A n) ⊤
    (generativePMF P hP n)) E

lemma generativeProb_eq_sum_filter [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (n : ℕ) (E : Set (SampleSpace S A n))
    [DecidablePred (· ∈ E)] :
    generativeProb P hP n E = ∑ ω ∈ Finset.univ.filter (· ∈ E), sampleWeight P ω := by
  let ms : MeasurableSpace (SampleSpace S A n) := ⊤
  have hfin : @IsFiniteMeasure (SampleSpace S A n) ⊤
      (@PMF.toMeasure (SampleSpace S A n) ⊤ (generativePMF P hP n)) :=
    inferInstance
  unfold generativeProb Measure.real
  rw [PMF.toMeasure_apply_fintype]
  have hpmf : ∀ ω : SampleSpace S A n, (generativePMF P hP n) ω =
      ENNReal.ofReal (sampleWeight P ω) := fun ω ↦ by
    unfold generativePMF
    exact @IsProbDist.toPMF_apply (SampleSpace S A n)
      (@Pi.instFintype (S × A) (fun _ ↦ Fin n → S)
        (@instDecidableEqProd S A (Classical.decEq S) (Classical.decEq A)) _
        (fun _ ↦ inferInstance))
      (sampleWeight P)
      (@isProbDist_sampleWeight S A _ (Classical.decEq S) _ (Classical.decEq A) P hP n) ω
  simp_rw [Set.indicator_apply, hpmf]
  have hnonneg : ∀ ω : SampleSpace S A n, 0 ≤ (if ω ∈ E then sampleWeight P ω else 0) := fun ω ↦ by
    split_ifs
    · exact (isProbDist_sampleWeight hP n).nonneg ω
    · exact le_rfl
  have h1 : (∑ x : SampleSpace S A n,
      if x ∈ E then ENNReal.ofReal (sampleWeight P x) else 0) =
      ENNReal.ofReal (∑ x : SampleSpace S A n, if x ∈ E then sampleWeight P x else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnonneg x]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [h1, ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ hnonneg x), Finset.sum_filter]

lemma generativeProb_mono [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (n : ℕ) {E₁ E₂ : Set (SampleSpace S A n)} (hsub : E₁ ⊆ E₂) :
    generativeProb P hP n E₁ ≤ generativeProb P hP n E₂ := by
  classical
  rw [generativeProb_eq_sum_filter, generativeProb_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hω).2⟩)
    (fun ω _ _ ↦ (isProbDist_sampleWeight hP n).nonneg ω)

lemma generativeProb_compl [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (n : ℕ) (E : Set (SampleSpace S A n)) :
    generativeProb P hP n Eᶜ = 1 - generativeProb P hP n E := by
  classical
  rw [generativeProb_eq_sum_filter, generativeProb_eq_sum_filter]
  have htot := (isProbDist_sampleWeight hP n).sum_eq_one
  have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SampleSpace S A n))
    (· ∈ E) (sampleWeight P)
  have hcompl : Finset.univ.filter (fun x ↦ x ∈ Eᶜ) = Finset.univ.filter (fun x ↦ x ∉ E) := rfl
  rw [hcompl]
  linarith

/-- Empirical transition kernel `p̂_{s,a}^ω(s') := n⁻¹ ∑_{i=1}^n 1{S_{s,a}^{(i)}(ω) = s'}`
(`\eqref{equ:empirical_kernel}`). -/
def empiricalKernel {n : ℕ} (ω : SampleSpace S A n) (s : S) (a : A) (s' : S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ({s'} : Set S).indicator 1 (ω (s, a) i)

lemma empiricalKernel_def {n : ℕ} (ω : SampleSpace S A n) (s : S) (a : A) (s' : S) :
    empiricalKernel ω s a s' =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ({s'} : Set S).indicator 1 (ω (s, a) i) :=
  rfl

lemma empiricalKernel_apply [DecidableEq S] {n : ℕ} (ω : SampleSpace S A n) (s : S) (a : A)
    (s' : S) :
    empiricalKernel ω s a s' = (n : ℝ)⁻¹ * ∑ i : Fin n, if ω (s, a) i = s' then 1 else 0 := by
  rw [empiricalKernel_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Set.indicator_apply]

lemma isTransitionKernel_empiricalKernel [Fintype S] {n : ℕ} (hn : 1 ≤ n)
    (ω : SampleSpace S A n) : IsTransitionKernel (empiricalKernel ω) := fun s a ↦ by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isProbDist_iff]
  refine ⟨fun s' ↦ by
    rw [empiricalKernel_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), ?_⟩
  simp_rw [empiricalKernel_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∑ x : Fin n, ∑ y : S, (if ω (s, a) x = y then (1 : ℝ) else 0) = (n : ℝ) := by
    simp
  rw [hsum, inv_mul_cancel₀ hn0]

/-- Good relative-error event `Ω_{n,η}` (Definition `\ref{def:good-event}` and almost-sure support
containment `supp(p̂_{s,a}^ω) ⊆ supp(p_{s,a})` from `NotationsAndDualForms.tex`, lines 24 and
145–168): `|p̂_{s,a}^ω(s') - p_{s,a}(s')| ≤ η p_{s,a}(s')` for all `(s, a, s')`. -/
def goodEvent (P : S → A → S → ℝ) (n : ℕ) (η : ℝ) : Set (SampleSpace S A n) :=
  {ω | ∀ s a s', |empiricalKernel ω s a s' - P s a s'| ≤ η * P s a s'}

@[simp]
lemma mem_goodEvent_iff {P : S → A → S → ℝ} {n : ℕ} {η : ℝ} {ω : SampleSpace S A n} :
    ω ∈ goodEvent P n η ↔ ∀ s a s', |empiricalKernel ω s a s' - P s a s'| ≤ η * P s a s' :=
  Iff.rfl

lemma absCont_empiricalKernel_of_mem_goodEvent {P : S → A → S → ℝ} {n : ℕ} {η : ℝ}
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η) (s : S) (a : A) :
    AbsCont (empiricalKernel ω s a) (P s a) := by
  intro s' hs'
  have h := hω s a s'
  rw [hs', mul_zero, sub_zero, abs_nonpos_iff] at h
  exact h

lemma finTvDist_empiricalKernel_le_of_mem_goodEvent [Fintype S]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {n : ℕ} {η : ℝ}
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η) (s : S) (a : A) :
    finTvDist (empiricalKernel ω s a) (P s a) ≤ η / 2 := by
  rw [finTvDist_def]
  calc
    (1 / 2 : ℝ) * ∑ s' : S, |empiricalKernel ω s a s' - P s a s'|
      ≤ (1 / 2 : ℝ) * ∑ s' : S, η * P s a s' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦ hω s a s') (by norm_num)
    _ = (1 / 2 : ℝ) * (η * ∑ s' : S, P s a s') := by rw [← Finset.mul_sum]
    _ = η / 2 := by rw [(hP s a).sum_eq_one]; ring

/-- Relative-error radius
`η := (3 n p_∧)⁻¹ log(2 |S|² |A| / β) + √(2 (n p_∧)⁻¹ log(2 |S|² |A| / β))`
from Proposition `\ref{prop:good-event-concentration}`. -/
def goodEventRadius [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  let L := Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β)
  L / (3 * (n : ℝ) * minSupport P) + Real.sqrt (2 * L / ((n : ℝ) * minSupport P))

lemma goodEventRadius_def [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (n : ℕ) (β : ℝ) :
    goodEventRadius P n β =
      let L := Real.log (2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) / β)
      L / (3 * (n : ℝ) * minSupport P) + Real.sqrt (2 * L / ((n : ℝ) * minSupport P)) :=
  rfl

/-- Discount schedule `γ_n := 1 - n^{-1/2}` in Algorithm `\ref{alg:dr-amdp-reduction}`. -/
def discountSchedule (n : ℕ) : ℝ :=
  1 - (Real.sqrt (n : ℝ))⁻¹

lemma discountSchedule_def (n : ℕ) :
    discountSchedule n = 1 - (Real.sqrt (n : ℝ))⁻¹ :=
  rfl

/-- Gain-vector estimator `v̂_{γ_n}^* / √n` returned by Algorithm `\ref{alg:dr-amdp-reduction}`. -/
def drArlValueEst [Fintype S] [Fintype A]
    (U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)) (r : S → A → S → ℝ)
    (n : ℕ) (ω : SampleSpace S A n) : S → ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ • optDiscValue (U_map (empiricalKernel ω)) r (discountSchedule n)

lemma drArlValueEst_def [Fintype S] [Fintype A]
    (U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)) (r : S → A → S → ℝ)
    (n : ℕ) (ω : SampleSpace S A n) :
    drArlValueEst U_map r n ω =
      (Real.sqrt (n : ℝ))⁻¹ • optDiscValue (U_map (empiricalKernel ω)) r (discountSchedule n) :=
  rfl

@[simp]
lemma drArlValueEst_apply [Fintype S] [Fintype A]
    (U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)) (r : S → A → S → ℝ)
    (n : ℕ) (ω : SampleSpace S A n) (s : S) :
    drArlValueEst U_map r n ω s =
      (Real.sqrt (n : ℝ))⁻¹ * optDiscValue (U_map (empiricalKernel ω)) r (discountSchedule n) s :=
  rfl

/-- Predicate stating that `π ∈ Π_SR` is a greedy empirical optimal policy returned by
Algorithm `\ref{alg:dr-amdp-reduction}` at sample outcome `ω` (satisfying
`T̂_{γ_n}^π(v̂_{γ_n}^*) = v̂_{γ_n}^*`, covering both SA-rectangular via `detPolicy` and
S-rectangular empirical discounted Bellman equations). -/
def IsGreedyEmpiricalPolicy [Fintype S] [Fintype A]
    (U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)) (r : S → A → S → ℝ)
    (n : ℕ) (ω : SampleSpace S A n) (π : S → A → ℝ) : Prop :=
  IsStationaryPolicy π ∧
    sPolicyBellmanOp (U_map (empiricalKernel ω)) r (discountSchedule n) π
      (optDiscValue (U_map (empiricalKernel ω)) r (discountSchedule n)) =
    optDiscValue (U_map (empiricalKernel ω)) r (discountSchedule n)

lemma isGreedyEmpiricalPolicy_iff [Fintype S] [Fintype A]
    {U_map : (S → A → S → ℝ) → S → Set (A → S → ℝ)} {r : S → A → S → ℝ}
    {n : ℕ} {ω : SampleSpace S A n} {π : S → A → ℝ} :
    IsGreedyEmpiricalPolicy U_map r n ω π ↔
      IsStationaryPolicy π ∧
        sPolicyBellmanOp (U_map (empiricalKernel ω)) r (discountSchedule n) π
          (optDiscValue (U_map (empiricalKernel ω)) r (discountSchedule n)) =
        optDiscValue (U_map (empiricalKernel ω)) r (discountSchedule n) :=
  Iff.rfl

/-- Canonical deterministic greedy action selector `π̂^* ∈ Π_SD` for SA-rectangular Algorithm 1
(`\eqref{equ:empirical_robust_discounted_bellman_equation_sa_rect}`). -/
def drArlSAPolicy [Fintype S] [Fintype A] [Nonempty A]
    (P_sa_map : (S → A → S → ℝ) → S → A → Set (S → ℝ)) (r : S → A → S → ℝ)
    (n : ℕ) (ω : SampleSpace S A n) (s : S) : A :=
  let v_hat := optDiscValue (saLift (P_sa_map (empiricalKernel ω))) r (discountSchedule n)
  let f : A → ℝ := fun a ↦
    sInf ((fun q : S → ℝ ↦ expect q (stagePayoff r (discountSchedule n) v_hat s a)) ''
      P_sa_map (empiricalKernel ω) s a)
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty f).choose

lemma isGreedyEmpiricalPolicy_drArlSAPolicy [Fintype S] [Fintype A] [Nonempty A]
    {P_sa_map : (S → A → S → ℝ) → S → A → Set (S → ℝ)} (r : S → A → S → ℝ)
    {n : ℕ} (hn : 2 ≤ n) (ω : SampleSpace S A n)
    (hne : ∀ s a, (P_sa_map (empiricalKernel ω) s a).Nonempty)
    (hprob : ∀ s a, ∀ q ∈ P_sa_map (empiricalKernel ω) s a, IsProbDist q) :
    IsGreedyEmpiricalPolicy (fun P' ↦ saLift (P_sa_map P')) r n ω
      (detPolicy (drArlSAPolicy P_sa_map r n ω)) := by
  have hπ : IsStationaryPolicy (detPolicy (drArlSAPolicy P_sa_map r n ω)) :=
    isStationaryPolicy_detPolicy _
  refine ⟨hπ, ?_⟩
  have hsqrt : 1 < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hn)
  have hγ₀ : 0 ≤ discountSchedule n := by
    unfold discountSchedule
    have : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt.le
    linarith
  have hγ₁ : discountSchedule n < 1 := by
    unfold discountSchedule
    have : 0 < (Real.sqrt (n : ℝ))⁻¹ := inv_pos.mpr (zero_lt_one.trans hsqrt)
    linarith
  have hState : IsStateUncertaintySet (saLift (P_sa_map (empiricalKernel ω))) :=
    ⟨fun s ↦ ⟨fun a ↦ (hne s a).some, fun a ↦ (hne s a).some_mem⟩,
      fun s q_s hq a ↦ hprob s a (q_s a) (hq a)⟩
  set v_hat := optDiscValue (saLift (P_sa_map (empiricalKernel ω))) r (discountSchedule n)
  rw [sPolicyBellmanOp_saLift hne hprob r (discountSchedule n) hπ v_hat]
  ext s
  classical
  have hspec := (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦
    sInf ((fun q : S → ℝ ↦ expect q (stagePayoff r (discountSchedule n) v_hat s a)) ''
      P_sa_map (empiricalKernel ω) s a))).choose_spec.2
  have hdet : saPolicyBellmanOp (P_sa_map (empiricalKernel ω)) r (discountSchedule n)
      (detPolicy (drArlSAPolicy P_sa_map r n ω)) v_hat s =
      sInf ((fun q : S → ℝ ↦ expect q (stagePayoff r (discountSchedule n) v_hat s
        (drArlSAPolicy P_sa_map r n ω s))) ''
        P_sa_map (empiricalKernel ω) s (drArlSAPolicy P_sa_map r n ω s)) := by
    simp [saPolicyBellmanOp, detPolicy_apply]
  rw [hdet]
  unfold drArlSAPolicy
  dsimp only
  rw [← hspec, ← optDiscBellmanOp_saLift hne hprob r (discountSchedule n) v_hat s]
  exact congr_fun (optDiscBellmanOp_optDiscValue hState r hγ₀ hγ₁) s

end GenerativeModelAndAlgorithm

end Papers.arxiv_2609_32727
