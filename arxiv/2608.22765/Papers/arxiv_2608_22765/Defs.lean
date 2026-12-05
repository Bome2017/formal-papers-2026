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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Finite Discounted MDPs, Joint MDPs, and Moment Bellman Operators

Core definitions and contraction results for finite discounted Markov decision processes (MDPs) and
Joint Markov decision processes (JMDPs), including the induced marginal MDP, the coupled
pair-outcome kernel, the expected Bellman optimality operator, and the fixed-policy second-moment
Bellman operator.

## Main declarations

- `Papers.arxiv_2608_22765.MDP`: finite discounted MDP
  $\mathcal{M} = (\mathcal{S}, \mathcal{A}, P, \gamma)$.
- `Papers.arxiv_2608_22765.JMDP`: finite joint MDP
  $\mathcal{J} = (\mathcal{S}, \mathcal{A}, \gamma, J)$ over full counterfactual outcome tables
  in $([0, 1] \times \mathcal{S})^{\mathcal{A}}$.
- `Papers.arxiv_2608_22765.JMDP.toMDP`: the induced marginal MDP $\mathcal{M}_{\mathcal{J}}$.
- `Papers.arxiv_2608_22765.MDP.bellmanQOp`, `Papers.arxiv_2608_22765.MDP.qOpt`: expected
  Bellman optimality operator $T$ on $\mathbb{R}^{\mathcal{S} \times \mathcal{A}}$, its
  $\gamma$-contraction property, and its unique fixed point $Q^*$.
- `Papers.arxiv_2608_22765.JMDP.coupledPairKernel`: the coupled one-step pair-outcome kernel
  $\mathsf{K}_J(\cdot \mid s, a, \tilde{s}, \tilde{a})$ using one shared table when $s = \tilde{s}$
  and independent tables when $s \neq \tilde{s}$.
- `Papers.arxiv_2608_22765.JMDP.policySecondMomentOp`,
  `Papers.arxiv_2608_22765.JMDP.policySecondMoment`,
  `Papers.arxiv_2608_22765.JMDP.randPolicySecondMomentOp`: fixed-policy second-moment Bellman
  operators, $\gamma^2$-contraction, and unique fixed points for deterministic and randomized
  policies.

## Source correspondence

Corresponds to `tmlr.tex` (`arXiv:2608.22765v1`, Sections 3–4):
- `\label{defn:mdp}` (`tmlr.tex:110-112`): `MDP`.
- `tmlr.tex:120-125`: `MDP.bellmanQOp`, `MDP.contractingWith_bellmanQOp`, `MDP.qOpt`.
- `tmlr.tex:135-147`: `JMDP`, `JMDP.toMDP`.
- `\label{eq:2ndmoment}` (`tmlr.tex:150-166`): `JMDP.coupledPairKernel`,
  `JMDP.policySecondMomentOp`, `JMDP.policySecondMoment`, `JMDP.randPolicySecondMomentOp`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2608_22765

/-! ### Finite Discounted MDPs and Expected Bellman Operators -/

/-- A finite discounted Markov decision process
$\mathcal{M} = (\mathcal{S}, \mathcal{A}, P, \gamma)$ with joint reward-transition kernel
$P : \mathcal{S} \times \mathcal{A} \to \mathcal{P}([0, 1] \times \mathcal{S})$ and discount factor
$\gamma \in (0, 1)$. -/
structure MDP (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  /-- Joint reward-transition probability kernel
  $P(\cdot \mid s, a) \in \mathcal{P}([0, 1] \times \mathcal{S})$. -/
  kernel : S → A → ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × S)
  /-- Discount factor $\gamma \in (0, 1)$. -/
  discount : ℝ
  /-- Positivity of the discount factor: $0 < \gamma$. -/
  discount_pos : 0 < discount
  /-- Strict contractivity bound on the discount factor: $\gamma < 1$. -/
  discount_lt_one : discount < 1

namespace MDP

section Basic

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Nonnegativity of the discount factor $\gamma$. -/
lemma discount_nonneg (M : MDP S A) : 0 ≤ M.discount :=
  le_of_lt M.discount_pos

/-- Expected immediate reward $r(s, a) = \mathbb{E}[R \mid s, a]$. -/
@[expose] def meanReward (M : MDP S A) (s : S) (a : A) : ℝ :=
  ∫ x, (x.1 : ℝ) ∂(M.kernel s a : Measure (Set.Icc (0 : ℝ) 1 × S))

/-- Definitional unfolding of `MDP.meanReward`. -/
lemma meanReward_def (M : MDP S A) (s : S) (a : A) :
    M.meanReward s a = ∫ x, (x.1 : ℝ) ∂(M.kernel s a : Measure (Set.Icc (0 : ℝ) 1 × S)) :=
  rfl

/-- State marginal transition probability $P_S(\{s'\} \mid s, a)$. -/
@[expose] def stateProb (M : MDP S A) (s : S) (a : A) (s' : S) : ℝ :=
  ((M.kernel s a : Measure (Set.Icc (0 : ℝ) 1 × S)).map Prod.snd).real {s'}

/-- Definitional unfolding of `MDP.stateProb`. -/
lemma stateProb_def (M : MDP S A) (s : S) (a : A) (s' : S) :
    M.stateProb s a s' =
      ((M.kernel s a : Measure (Set.Icc (0 : ℝ) 1 × S)).map Prod.snd).real {s'} :=
  rfl

/-- Integrability of any bounded measurable function against `M.kernel s a`. -/
lemma integrable_of_bounded (M : MDP S A) (s : S) (a : A)
    {f : Set.Icc (0 : ℝ) 1 × S → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f (M.kernel s a : Measure (Set.Icc (0 : ℝ) 1 × S)) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Any function on a finite state space is integrable under `M.kernel s a`
when composed with `Prod.snd`. -/
lemma integrable_comp_snd [Finite S] [Nonempty S] [DiscreteMeasurableSpace S]
    (M : MDP S A) (s : S) (a : A) (g : S → ℝ) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 × S ↦ g x.2)
      (M.kernel s a : Measure (Set.Icc (0 : ℝ) 1 × S)) := by
  have hfinS : Fintype S := Fintype.ofFinite S
  have hg : Measurable (fun x : Set.Icc (0 : ℝ) 1 × S ↦ g x.2) :=
    (measurable_of_countable g).comp measurable_snd
  exact M.integrable_of_bounded s a hg (Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ ‖g s'‖))
    (fun x ↦ Finset.le_sup' (fun s' ↦ ‖g s'‖) (Finset.mem_univ x.2))

/-- The expected immediate reward lies in $[0, 1]$. -/
lemma meanReward_mem_Icc (M : MDP S A) (s : S) (a : A) :
    M.meanReward s a ∈ Set.Icc (0 : ℝ) 1 := by
  have hmeas : Measurable (fun x : Set.Icc (0 : ℝ) 1 × S ↦ (x.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  constructor
  · exact integral_nonneg fun x ↦ x.1.2.1
  · calc M.meanReward s a
      _ ≤ ∫ _ : Set.Icc (0 : ℝ) 1 × S, (1 : ℝ)
            ∂(M.kernel s a : Measure (Set.Icc (0 : ℝ) 1 × S)) := by
          refine integral_mono ?_ (integrable_const 1) (fun x ↦ x.1.2.2)
          exact M.integrable_of_bounded s a hmeas 1 fun x ↦ by
            rw [Real.norm_of_nonneg x.1.2.1]
            exact x.1.2.2
      _ = 1 := by simp

end Basic

section PolicyOps

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- State-action Bellman evaluation for a deterministic stationary policy
$\pi : \mathcal{S} \to \mathcal{A}$. -/
@[expose] def policyQOp (M : MDP S A) (π : S → A) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  M.meanReward sa.1 sa.2 +
    M.discount * ∫ x : Set.Icc (0 : ℝ) 1 × S, Q (x.2, π x.2)
      ∂(M.kernel sa.1 sa.2 : Measure (Set.Icc (0 : ℝ) 1 × S))

/-- Definitional unfolding of `MDP.policyQOp`. -/
lemma policyQOp_def (M : MDP S A) (π : S → A) (Q : S × A → ℝ) (sa : S × A) :
    M.policyQOp π Q sa = M.meanReward sa.1 sa.2 +
      M.discount * ∫ x : Set.Icc (0 : ℝ) 1 × S, Q (x.2, π x.2)
        ∂(M.kernel sa.1 sa.2 : Measure (Set.Icc (0 : ℝ) 1 × S)) :=
  rfl

end PolicyOps

section PolicyContraction

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A]
  [Fintype S] [Nonempty S] [Fintype A]

/-- Sup-norm Lipschitz bound for `M.policyQOp π`. -/
lemma dist_policyQOp_le (M : MDP S A) (π : S → A) (Q₁ Q₂ : S × A → ℝ) :
    dist (M.policyQOp π Q₁) (M.policyQOp π Q₂) ≤ M.discount * dist Q₁ Q₂ := by
  rw [dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro sa
  rw [policyQOp_def, policyQOp_def, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg M.discount_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.discount_nonneg
  rw [← integral_sub (M.integrable_comp_snd sa.1 sa.2 (fun s' ↦ Q₁ (s', π s')))
    (M.integrable_comp_snd sa.1 sa.2 (fun s' ↦ Q₂ (s', π s')))]
  calc |∫ x : Set.Icc (0 : ℝ) 1 × S, (Q₁ (x.2, π x.2) - Q₂ (x.2, π x.2))
          ∂(M.kernel sa.1 sa.2 : Measure _)|
    _ ≤ ∫ x : Set.Icc (0 : ℝ) 1 × S, |Q₁ (x.2, π x.2) - Q₂ (x.2, π x.2)|
          ∂(M.kernel sa.1 sa.2 : Measure _) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Set.Icc (0 : ℝ) 1 × S, dist Q₁ Q₂ ∂(M.kernel sa.1 sa.2 : Measure _) := by
        refine integral_mono ?_ (integrable_const _) fun x ↦ ?_
        · exact ((M.integrable_comp_snd sa.1 sa.2 (fun s' ↦ Q₁ (s', π s'))).sub
            (M.integrable_comp_snd sa.1 sa.2 (fun s' ↦ Q₂ (s', π s')))).abs
        · rw [← Real.dist_eq]
          exact dist_le_pi_dist Q₁ Q₂ (x.2, π x.2)
    _ = dist Q₁ Q₂ := by simp

/-- `M.policyQOp π` is a $\gamma$-contraction on `S × A → ℝ`. -/
lemma contractingWith_policyQOp (M : MDP S A) (π : S → A) :
    ContractingWith ⟨M.discount, M.discount_nonneg⟩ (M.policyQOp π) :=
  ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul (M.dist_policyQOp_le π)⟩

/-- Fixed-policy action-value function $Q^\pi(s, a) = \mathbb{E}[Z^\pi(s, a)]$. -/
def policyQVal (M : MDP S A) (π : S → A) : S × A → ℝ :=
  (M.contractingWith_policyQOp π).fixedPoint (M.policyQOp π)

/-- `policyQVal` is a fixed point of `policyQOp`. -/
@[simp] lemma policyQOp_policyQVal (M : MDP S A) (π : S → A) :
    M.policyQOp π (M.policyQVal π) = M.policyQVal π :=
  (M.contractingWith_policyQOp π).fixedPoint_isFixedPt

/-- Uniqueness of the fixed-policy action-value function $Q^\pi$. -/
lemma policyQVal_unique (M : MDP S A) (π : S → A) {Q : S × A → ℝ} (hQ : M.policyQOp π Q = Q) :
    Q = M.policyQVal π :=
  (M.contractingWith_policyQOp π).fixedPoint_unique hQ

end PolicyContraction

section OptimalBellmanDef

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A]

/-- Expected Bellman optimality operator
$(TQ)(s, a) = r(s, a) + \gamma \mathbb{E}_{S' \sim P_S(\cdot \mid s, a)}
[\max_{b \in \mathcal{A}} Q(S', b)]$. -/
@[expose] def bellmanQOp (M : MDP S A) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  M.meanReward sa.1 sa.2 +
    M.discount * ∫ x : Set.Icc (0 : ℝ) 1 × S,
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (x.2, b))
      ∂(M.kernel sa.1 sa.2 : Measure (Set.Icc (0 : ℝ) 1 × S))

/-- Definitional unfolding of `MDP.bellmanQOp`. -/
lemma bellmanQOp_def (M : MDP S A) (Q : S × A → ℝ) (sa : S × A) :
    M.bellmanQOp Q sa = M.meanReward sa.1 sa.2 +
      M.discount * ∫ x : Set.Icc (0 : ℝ) 1 × S,
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (x.2, b))
        ∂(M.kernel sa.1 sa.2 : Measure (Set.Icc (0 : ℝ) 1 × S)) :=
  rfl

end OptimalBellmanDef

section SupBound

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Sup-norm difference of action maxima is bounded by sup-norm difference of $Q$. -/
lemma abs_sup'_sub_sup'_le (Q₁ Q₂ : S × A → ℝ) (s : S) :
    |Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₁ (s, b)) -
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₂ (s, b))| ≤ dist Q₁ Q₂ := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro b _
    have hdiff : Q₁ (s, b) - Q₂ (s, b) ≤ dist Q₁ Q₂ :=
      le_trans (le_abs_self _) (by rw [← Real.dist_eq]; exact dist_le_pi_dist Q₁ Q₂ (s, b))
    have hsup : Q₂ (s, b) ≤ Finset.univ.sup' Finset.univ_nonempty (fun b' ↦ Q₂ (s, b')) :=
      Finset.le_sup' (fun b' ↦ Q₂ (s, b')) (Finset.mem_univ b)
    linarith
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro b _
    have hdiff : Q₂ (s, b) - Q₁ (s, b) ≤ dist Q₁ Q₂ :=
      le_trans (le_abs_self _) (by
        rw [← Real.dist_eq, dist_comm]; exact dist_le_pi_dist Q₁ Q₂ (s, b))
    have hsup : Q₁ (s, b) ≤ Finset.univ.sup' Finset.univ_nonempty (fun b' ↦ Q₁ (s, b')) :=
      Finset.le_sup' (fun b' ↦ Q₁ (s, b')) (Finset.mem_univ b)
    linarith

end SupBound

section OptimalBellmanContraction

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A]
  [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

/-- Sup-norm Lipschitz bound for `M.bellmanQOp`. -/
lemma dist_bellmanQOp_le (M : MDP S A) (Q₁ Q₂ : S × A → ℝ) :
    dist (M.bellmanQOp Q₁) (M.bellmanQOp Q₂) ≤ M.discount * dist Q₁ Q₂ := by
  rw [dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro sa
  rw [bellmanQOp_def, bellmanQOp_def, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg M.discount_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.discount_nonneg
  rw [← integral_sub
    (M.integrable_comp_snd sa.1 sa.2
      (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₁ (s', b))))
    (M.integrable_comp_snd sa.1 sa.2
      (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₂ (s', b))))]
  calc |∫ x : Set.Icc (0 : ℝ) 1 × S,
          (Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₁ (x.2, b)) -
            Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₂ (x.2, b)))
          ∂(M.kernel sa.1 sa.2 : Measure _)|
    _ ≤ ∫ x : Set.Icc (0 : ℝ) 1 × S,
          |Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₁ (x.2, b)) -
            Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₂ (x.2, b))|
          ∂(M.kernel sa.1 sa.2 : Measure _) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Set.Icc (0 : ℝ) 1 × S, dist Q₁ Q₂ ∂(M.kernel sa.1 sa.2 : Measure _) := by
        refine integral_mono ?_ (integrable_const _) fun x ↦ abs_sup'_sub_sup'_le Q₁ Q₂ x.2
        exact ((M.integrable_comp_snd sa.1 sa.2
          (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₁ (s', b)))).sub
          (M.integrable_comp_snd sa.1 sa.2
            (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q₂ (s', b))))).abs
    _ = dist Q₁ Q₂ := by simp

/-- `M.bellmanQOp` is a $\gamma$-contraction on `S × A → ℝ`. -/
lemma contractingWith_bellmanQOp (M : MDP S A) :
    ContractingWith ⟨M.discount, M.discount_nonneg⟩ M.bellmanQOp :=
  ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul M.dist_bellmanQOp_le⟩

/-- Optimal action-value function $Q^*$, the unique fixed point of `M.bellmanQOp`. -/
def qOpt (M : MDP S A) : S × A → ℝ :=
  M.contractingWith_bellmanQOp.fixedPoint M.bellmanQOp

/-- `qOpt` satisfies the expected Bellman optimality equation $T Q^* = Q^*$. -/
@[simp] lemma bellmanQOp_qOpt (M : MDP S A) :
    M.bellmanQOp M.qOpt = M.qOpt :=
  M.contractingWith_bellmanQOp.fixedPoint_isFixedPt

/-- Uniqueness of the optimal action-value function $Q^*$. -/
lemma qOpt_unique (M : MDP S A) {Q : S × A → ℝ} (hQ : M.bellmanQOp Q = Q) :
    Q = M.qOpt :=
  M.contractingWith_bellmanQOp.fixedPoint_unique hQ

/-- Geometric convergence of value iteration $q_{k+1} = T q_k$ to $Q^*$ in sup-norm. -/
lemma dist_iterate_bellmanQOp_qOpt_le (M : MDP S A) (q₀ : S × A → ℝ) (k : ℕ) :
    dist (M.bellmanQOp^[k] q₀) M.qOpt ≤ M.discount ^ k * dist q₀ M.qOpt := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc dist (M.bellmanQOp^[k + 1] q₀) M.qOpt
      _ = dist (M.bellmanQOp (M.bellmanQOp^[k] q₀)) (M.bellmanQOp M.qOpt) := by
          rw [Function.iterate_succ_apply', bellmanQOp_qOpt]
      _ ≤ M.discount * dist (M.bellmanQOp^[k] q₀) M.qOpt := M.dist_bellmanQOp_le _ _
      _ ≤ M.discount * (M.discount ^ k * dist q₀ M.qOpt) :=
          mul_le_mul_of_nonneg_left ih M.discount_nonneg
      _ = M.discount ^ (k + 1) * dist q₀ M.qOpt := by ring

/-- Bound on the optimal action-value function $0 \le Q^*(s, a) \le \frac{1}{1 - \gamma}$. -/
lemma qOpt_mem_Icc (M : MDP S A) (sa : S × A) :
    M.qOpt sa ∈ Set.Icc (0 : ℝ) (1 / (1 - M.discount)) := by
  have h1g : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  set B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × A ↦ |M.qOpt p|)
  have hstep : ∀ q : S × A, |M.qOpt q| ≤ 1 + M.discount * B := by
    intro q
    have hq := congr_fun M.bellmanQOp_qOpt q
    rw [bellmanQOp_def] at hq
    have hrq := M.meanReward_mem_Icc q.1 q.2
    have hintq : |∫ x : Set.Icc (0 : ℝ) 1 × S,
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ M.qOpt (x.2, b))
        ∂(M.kernel q.1 q.2 : Measure _)| ≤ B := by
      calc |∫ x : Set.Icc (0 : ℝ) 1 × S,
              Finset.univ.sup' Finset.univ_nonempty (fun b ↦ M.qOpt (x.2, b))
              ∂(M.kernel q.1 q.2 : Measure _)|
        _ ≤ ∫ x : Set.Icc (0 : ℝ) 1 × S,
              |Finset.univ.sup' Finset.univ_nonempty (fun b ↦ M.qOpt (x.2, b))|
              ∂(M.kernel q.1 q.2 : Measure _) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Set.Icc (0 : ℝ) 1 × S, B ∂(M.kernel q.1 q.2 : Measure _) := by
            refine integral_mono ?_ (integrable_const B) fun x ↦ ?_
            · exact (M.integrable_comp_snd q.1 q.2
                (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ M.qOpt (s', b)))).abs
            · rw [abs_le]
              constructor
              · obtain ⟨b₀, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
                  (fun b ↦ M.qOpt (x.2, b))
                rw [hmax]
                have := neg_abs_le (M.qOpt (x.2, b₀))
                have := Finset.le_sup' (fun r ↦ |M.qOpt r|) (Finset.mem_univ (x.2, b₀))
                linarith
              · rw [Finset.sup'_le_iff]
                intro b _
                exact le_trans (le_abs_self _)
                  (Finset.le_sup' (fun r ↦ |M.qOpt r|) (Finset.mem_univ (x.2, b)))
        _ = B := by simp
    calc |M.qOpt q|
      _ = |M.meanReward q.1 q.2 + M.discount *
            ∫ x : Set.Icc (0 : ℝ) 1 × S,
              Finset.univ.sup' Finset.univ_nonempty (fun b ↦ M.qOpt (x.2, b))
              ∂(M.kernel q.1 q.2 : Measure _)| := by rw [hq]
      _ ≤ |M.meanReward q.1 q.2| + |M.discount *
            ∫ x : Set.Icc (0 : ℝ) 1 × S,
              Finset.univ.sup' Finset.univ_nonempty (fun b ↦ M.qOpt (x.2, b))
              ∂(M.kernel q.1 q.2 : Measure _)| := abs_add_le _ _
      _ ≤ 1 + M.discount * B := by
          rw [abs_of_nonneg hrq.1, abs_mul, abs_of_nonneg M.discount_nonneg]
          have := mul_le_mul_of_nonneg_left hintq M.discount_nonneg
          linarith [hrq.2]
  have hB_le : B ≤ 1 / (1 - M.discount) := by
    have hB1 : B ≤ 1 + M.discount * B := by
      rw [Finset.sup'_le_iff]
      intro q _
      exact hstep q
    rw [le_div_iff₀ h1g]
    nlinarith
  have hnonneg : ∀ p : S × A, 0 ≤ M.qOpt p := by
    have hlim : Filter.Tendsto (fun k ↦ M.bellmanQOp^[k] (0 : S × A → ℝ))
        Filter.atTop (nhds M.qOpt) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ M.dist_iterate_bellmanQOp_qOpt_le 0 k) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
        M.discount_lt_one).mul_const (dist (0 : S × A → ℝ) M.qOpt)
    intro p
    refine isClosed_le continuous_const (continuous_apply p) |>.mem_of_tendsto hlim ?_
    refine Filter.Eventually.of_forall fun k ↦ ?_
    change 0 ≤ (M.bellmanQOp^[k] 0) p
    induction k generalizing p with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', bellmanQOp_def]
      refine add_nonneg (M.meanReward_mem_Icc p.1 p.2).1 (mul_nonneg M.discount_nonneg ?_)
      refine integral_nonneg fun x ↦ ?_
      obtain ⟨b₀, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun b ↦ (M.bellmanQOp^[k] 0) (x.2, b))
      rw [hmax]
      exact ih (x.2, b₀)
  exact ⟨hnonneg sa, le_trans (le_abs_self _)
    (le_trans (Finset.le_sup' (fun p ↦ |M.qOpt p|) (Finset.mem_univ sa)) hB_le)⟩

end OptimalBellmanContraction

section RandomizedOperators

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [Fintype S] [Nonempty S] [Fintype A]

/-- Randomized-policy action-value Bellman operator for
$\pi : \mathcal{S} \to \mathrm{PMF}\;\mathcal{A}$. -/
@[expose] def randPolicyQOp (M : MDP S A) (π : S → PMF A) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  M.meanReward sa.1 sa.2 +
    M.discount * ∫ x : Set.Icc (0 : ℝ) 1 × S, ∑ a' : A, (π x.2 a').toReal * Q (x.2, a')
      ∂(M.kernel sa.1 sa.2 : Measure (Set.Icc (0 : ℝ) 1 × S))

/-- Sup-norm $\gamma$-Lipschitz bound for `M.randPolicyQOp π`. -/
lemma dist_randPolicyQOp_le (M : MDP S A) (π : S → PMF A) (Q₁ Q₂ : S × A → ℝ) :
    dist (M.randPolicyQOp π Q₁) (M.randPolicyQOp π Q₂) ≤ M.discount * dist Q₁ Q₂ := by
  rw [dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro sa
  rw [randPolicyQOp, randPolicyQOp, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg M.discount_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.discount_nonneg
  rw [← integral_sub
    (M.integrable_comp_snd sa.1 sa.2 (fun s' ↦ ∑ a' : A, (π s' a').toReal * Q₁ (s', a')))
    (M.integrable_comp_snd sa.1 sa.2 (fun s' ↦ ∑ a' : A, (π s' a').toReal * Q₂ (s', a')))]
  calc |∫ x : Set.Icc (0 : ℝ) 1 × S,
          (∑ a' : A, (π x.2 a').toReal * Q₁ (x.2, a') -
            ∑ a' : A, (π x.2 a').toReal * Q₂ (x.2, a'))
          ∂(M.kernel sa.1 sa.2 : Measure _)|
    _ ≤ ∫ x : Set.Icc (0 : ℝ) 1 × S,
          |∑ a' : A, (π x.2 a').toReal * Q₁ (x.2, a') -
            ∑ a' : A, (π x.2 a').toReal * Q₂ (x.2, a')|
          ∂(M.kernel sa.1 sa.2 : Measure _) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Set.Icc (0 : ℝ) 1 × S, dist Q₁ Q₂ ∂(M.kernel sa.1 sa.2 : Measure _) := by
        refine integral_mono ?_ (integrable_const _) fun x ↦ ?_
        · exact ((M.integrable_comp_snd sa.1 sa.2
              (fun s' ↦ ∑ a' : A, (π s' a').toReal * Q₁ (s', a'))).sub
            (M.integrable_comp_snd sa.1 sa.2
              (fun s' ↦ ∑ a' : A, (π s' a').toReal * Q₂ (s', a')))).abs
        · rw [← Finset.sum_sub_distrib]
          calc |∑ a' : A, ((π x.2 a').toReal * Q₁ (x.2, a') -
                  (π x.2 a').toReal * Q₂ (x.2, a'))|
            _ ≤ ∑ a' : A, |(π x.2 a').toReal * (Q₁ (x.2, a') - Q₂ (x.2, a'))| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a' _ ↦ ?_)
                rw [← mul_sub]
            _ ≤ ∑ a' : A, (π x.2 a').toReal * dist Q₁ Q₂ := by
                refine Finset.sum_le_sum fun a' _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← Real.dist_eq]
                exact mul_le_mul_of_nonneg_left (dist_le_pi_dist Q₁ Q₂ (x.2, a'))
                  ENNReal.toReal_nonneg
            _ = (∑ a' : A, (π x.2 a').toReal) * dist Q₁ Q₂ := (Finset.sum_mul _ _ _).symm
            _ = dist Q₁ Q₂ := by
                have hsum : ∑ a' : A, (π x.2 a').toReal = 1 := by
                  have htsum : ∑' a' : A, (π x.2) a' = 1 := (π x.2).tsum_coe
                  rw [tsum_eq_sum (fun a' ha' ↦ absurd (Finset.mem_univ a') ha')] at htsum
                  rw [← ENNReal.toReal_sum (fun a' _ ↦ (π x.2).apply_ne_top a'), htsum]
                  simp
                rw [hsum, one_mul]
    _ = dist Q₁ Q₂ := by simp

/-- `M.randPolicyQOp π` is a $\gamma$-contraction on `S × A → ℝ`. -/
lemma contractingWith_randPolicyQOp (M : MDP S A) (π : S → PMF A) :
    ContractingWith ⟨M.discount, M.discount_nonneg⟩ (M.randPolicyQOp π) :=
  ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul (M.dist_randPolicyQOp_le π)⟩

/-- Randomized-policy action-value function $\mu^\pi(s, a) = Q^\pi(s, a)$. -/
def randPolicyQVal (M : MDP S A) (π : S → PMF A) : S × A → ℝ :=
  (M.contractingWith_randPolicyQOp π).fixedPoint (M.randPolicyQOp π)

/-- For a pure deterministic policy $\pi(s) = \mathrm{PMF.pure}\;(d\;s)$,
`randPolicyQVal` agrees with `policyQVal`. -/
lemma randPolicyQVal_pure (M : MDP S A) (d : S → A) :
    M.randPolicyQVal (fun s ↦ PMF.pure (d s)) = M.policyQVal d := by
  classical
  symm
  refine (M.contractingWith_randPolicyQOp (fun s ↦ PMF.pure (d s))).fixedPoint_unique ?_
  ext sa
  simp only [randPolicyQOp, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
    ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact congr_fun (M.policyQOp_policyQVal d) sa

end RandomizedOperators

end MDP

/-! ### Finite Joint MDPs, Marginalization, and Second-Moment Bellman Operators -/

/-- A finite Joint Markov Decision Process $\mathcal{J} = (\mathcal{S}, \mathcal{A}, \gamma, J)$,
where $J(\cdot \mid s) \in \mathcal{P}(([0, 1] \times \mathcal{S})^{\mathcal{A}})$ specifies the
joint distribution of counterfactual one-step reward-successor pairs across all actions at state
$s$. -/
structure JMDP (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  /-- Joint one-step counterfactual outcome table kernel $J(\cdot \mid s)$. -/
  jointKernel : S → ProbabilityMeasure (A → Set.Icc (0 : ℝ) 1 × S)
  /-- Discount factor $\gamma \in (0, 1)$. -/
  discount : ℝ
  /-- Positivity of the discount factor: $0 < \gamma$. -/
  discount_pos : 0 < discount
  /-- Strict contractivity bound on the discount factor: $\gamma < 1$. -/
  discount_lt_one : discount < 1

namespace JMDP

section Marginalization

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Nonnegativity of the discount factor $\gamma$. -/
lemma discount_nonneg (J : JMDP S A) : 0 ≤ J.discount :=
  le_of_lt J.discount_pos

/-- Induced marginal MDP $\mathcal{M}_{\mathcal{J}}$ whose kernel $P_{\mathcal{J}}(\cdot \mid s, a)$
is the $(R^a, S'^a)$ coordinate marginal of $J(\cdot \mid s)$. -/
@[expose] def toMDP (J : JMDP S A) : MDP S A where
  kernel s a := ((J.jointKernel s : Measure (A → Set.Icc (0 : ℝ) 1 × S)).map
    (fun ω ↦ ω a)).toProbabilityMeasure
  discount := J.discount
  discount_pos := J.discount_pos
  discount_lt_one := J.discount_lt_one

/-- Unfolding of the induced marginal MDP kernel at `(s, a)`. -/
@[simp] lemma toMDP_kernel_coe (J : JMDP S A) (s : S) (a : A) :
    ((J.toMDP.kernel s a : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × S)) :
      Measure (Set.Icc (0 : ℝ) 1 × S)) =
      (J.jointKernel s : Measure (A → Set.Icc (0 : ℝ) 1 × S)).map (fun ω ↦ ω a) :=
  rfl

/-- Unfolding of the induced marginal MDP discount factor. -/
@[simp] lemma toMDP_discount (J : JMDP S A) : J.toMDP.discount = J.discount :=
  rfl

/-- Coupled one-step pair-outcome kernel $\mathsf{K}_J(\cdot \mid s, a, \tilde{s}, \tilde{a})$:
draws $(R^a, S'^a, \tilde{R}^{\tilde{a}}, \tilde{S}'^{\tilde{a}})$ from a single shared outcome
table $J(\cdot \mid s)$ when $s = \tilde{s}$, and from independent outcome tables
$J(\cdot \mid s) \otimes J(\cdot \mid \tilde{s})$ when $s \neq \tilde{s}$. -/
def coupledPairKernel (J : JMDP S A) (sa₁ sa₂ : S × A) :
    ProbabilityMeasure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S)) := by
  classical
  exact if sa₁.1 = sa₂.1 then
    ((J.jointKernel sa₁.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S)).map
      (fun ω ↦ (ω sa₁.2, ω sa₂.2))).toProbabilityMeasure
  else
    (((J.jointKernel sa₁.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S)).prod
      (J.jointKernel sa₂.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S))).map
      (fun p ↦ (p.1 sa₁.2, p.2 sa₂.2))).toProbabilityMeasure

/-- Definitional unfolding of `coupledPairKernel` when $s = \tilde{s}$. -/
lemma coupledPairKernel_eq_of_eq (J : JMDP S A) {sa₁ sa₂ : S × A} (h : sa₁.1 = sa₂.1) :
    (J.coupledPairKernel sa₁ sa₂ :
      Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))) =
      (J.jointKernel sa₁.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S)).map
        (fun ω ↦ (ω sa₁.2, ω sa₂.2)) := by
  classical
  simp [coupledPairKernel, h]

/-- Definitional unfolding of `coupledPairKernel` when $s \neq \tilde{s}$. -/
lemma coupledPairKernel_eq_of_ne (J : JMDP S A) {sa₁ sa₂ : S × A} (h : sa₁.1 ≠ sa₂.1) :
    (J.coupledPairKernel sa₁ sa₂ :
      Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))) =
      ((J.jointKernel sa₁.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S)).prod
        (J.jointKernel sa₂.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S))).map
        (fun p ↦ (p.1 sa₁.2, p.2 sa₂.2)) := by
  classical
  simp [coupledPairKernel, h]

/-- The first marginal of `coupledPairKernel sa₁ sa₂` is `J.toMDP.kernel sa₁.1 sa₁.2`. -/
@[simp] lemma coupledPairKernel_fst (J : JMDP S A) (sa₁ sa₂ : S × A) :
    (J.coupledPairKernel sa₁ sa₂ :
      Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))).fst =
      (J.toMDP.kernel sa₁.1 sa₁.2 : Measure (Set.Icc (0 : ℝ) 1 × S)) := by
  classical
  by_cases h : sa₁.1 = sa₂.1
  · rw [Measure.fst, J.coupledPairKernel_eq_of_eq h, toMDP_kernel_coe,
      Measure.map_map measurable_fst (by fun_prop)]
    rfl
  · rw [Measure.fst, J.coupledPairKernel_eq_of_ne h, toMDP_kernel_coe,
      Measure.map_map measurable_fst (by fun_prop)]
    have hcomp : Prod.fst ∘ (fun p : (A → Set.Icc (0 : ℝ) 1 × S) ×
        (A → Set.Icc (0 : ℝ) 1 × S) ↦ (p.1 sa₁.2, p.2 sa₂.2)) =
        (fun ω ↦ ω sa₁.2) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply sa₁.2) measurable_fst]
    simp [Measure.map_fst_prod]

/-- The second marginal of `coupledPairKernel sa₁ sa₂` is `J.toMDP.kernel sa₂.1 sa₂.2`. -/
@[simp] lemma coupledPairKernel_snd (J : JMDP S A) (sa₁ sa₂ : S × A) :
    (J.coupledPairKernel sa₁ sa₂ :
      Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))).snd =
      (J.toMDP.kernel sa₂.1 sa₂.2 : Measure (Set.Icc (0 : ℝ) 1 × S)) := by
  classical
  by_cases h : sa₁.1 = sa₂.1
  · rw [Measure.snd, J.coupledPairKernel_eq_of_eq h, toMDP_kernel_coe,
      Measure.map_map measurable_snd (by fun_prop), h]
    rfl
  · rw [Measure.snd, J.coupledPairKernel_eq_of_ne h, toMDP_kernel_coe,
      Measure.map_map measurable_snd (by fun_prop)]
    have hcomp : Prod.snd ∘ (fun p : (A → Set.Icc (0 : ℝ) 1 × S) ×
        (A → Set.Icc (0 : ℝ) 1 × S) ↦ (p.1 sa₁.2, p.2 sa₂.2)) =
        (fun ω ↦ ω sa₂.2) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply sa₂.2) measurable_snd]
    simp [Measure.map_snd_prod]

/-- Any bounded measurable function on pairs of outcomes is integrable
against `coupledPairKernel`. -/
lemma integrable_coupledPairKernel_of_bounded (J : JMDP S A) (sa₁ sa₂ : S × A)
    {f : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    Integrable f (J.coupledPairKernel sa₁ sa₂ :
      Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Integrability of any function of successor state pairs against `coupledPairKernel`. -/
lemma integrable_coupledPair_succ [Finite S] [Nonempty S] [DiscreteMeasurableSpace S]
    (J : JMDP S A) (sa₁ sa₂ : S × A) (g : S × S → ℝ) :
    Integrable (fun z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) ↦ g (z.1.2, z.2.2))
      (J.coupledPairKernel sa₁ sa₂ :
        Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))) := by
  have hfinS : Fintype S := Fintype.ofFinite S
  have hm : Measurable
      (fun z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) ↦ g (z.1.2, z.2.2)) :=
    (measurable_of_countable g).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  exact J.integrable_coupledPairKernel_of_bounded sa₁ sa₂ hm
    (Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ ‖g p‖))
    (fun z ↦ Finset.le_sup' (fun p : S × S ↦ ‖g p‖) (Finset.mem_univ (z.1.2, z.2.2)))

/-- Integrability of the second-moment Bellman integrand against `coupledPairKernel`. -/
lemma integrable_secondMomentIntegrand [Finite S] [Nonempty S] [DiscreteMeasurableSpace S]
    (J : JMDP S A) (sa₁ sa₂ : S × A) (q₁ q₂ : S → ℝ) (M : S × S → ℝ) :
    Integrable
      (fun z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) ↦
        (z.1.1 : ℝ) * (z.2.1 : ℝ) +
          J.discount * (z.1.1 : ℝ) * q₂ z.2.2 +
          J.discount * (z.2.1 : ℝ) * q₁ z.1.2 +
          J.discount ^ 2 * M (z.1.2, z.2.2))
      (J.coupledPairKernel sa₁ sa₂ :
        Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))) := by
  have hfinS : Fintype S := Fintype.ofFinite S
  have hr₁ : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) ↦
      (z.1.1 : ℝ)) := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hr₂ : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) ↦
      (z.2.1 : ℝ)) := measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hs₁ : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) ↦
      z.1.2) := measurable_snd.comp measurable_fst
  have hs₂ : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) ↦
      z.2.2) := measurable_snd.comp measurable_snd
  have hm : Measurable
      (fun z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) ↦
        (z.1.1 : ℝ) * (z.2.1 : ℝ) +
          J.discount * (z.1.1 : ℝ) * q₂ z.2.2 +
          J.discount * (z.2.1 : ℝ) * q₁ z.1.2 +
          J.discount ^ 2 * M (z.1.2, z.2.2)) :=
    (((hr₁.mul hr₂).add ((measurable_const.mul hr₁).mul
      ((measurable_of_countable q₂).comp hs₂))).add ((measurable_const.mul hr₂).mul
      ((measurable_of_countable q₁).comp hs₁))).add (measurable_const.mul
      ((measurable_of_countable M).comp (hs₁.prodMk hs₂)))
  let C₁ := Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ ‖q₁ s‖)
  let C₂ := Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ ‖q₂ s‖)
  let CM := Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ ‖M p‖)
  refine J.integrable_coupledPairKernel_of_bounded sa₁ sa₂ hm
    (1 + J.discount * C₂ + J.discount * C₁ + J.discount ^ 2 * CM) fun z ↦ ?_
  have h1 : ‖(z.1.1 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg z.1.1.2.1]; exact z.1.1.2.2
  have h2 : ‖(z.2.1 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg z.2.1.2.1]; exact z.2.1.2.2
  have hq₂ : ‖q₂ z.2.2‖ ≤ C₂ := Finset.le_sup' (fun s : S ↦ ‖q₂ s‖) (Finset.mem_univ z.2.2)
  have hq₁ : ‖q₁ z.1.2‖ ≤ C₁ := Finset.le_sup' (fun s : S ↦ ‖q₁ s‖) (Finset.mem_univ z.1.2)
  have hM : ‖M (z.1.2, z.2.2)‖ ≤ CM :=
    Finset.le_sup' (fun p : S × S ↦ ‖M p‖) (Finset.mem_univ (z.1.2, z.2.2))
  have ht1 : ‖(z.1.1 : ℝ) * (z.2.1 : ℝ)‖ ≤ 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg (z.1.1 : ℝ), norm_nonneg (z.2.1 : ℝ)]
  have ht2 : ‖J.discount * (z.1.1 : ℝ) * q₂ z.2.2‖ ≤ J.discount * C₂ := by
    simp only [norm_mul, Real.norm_of_nonneg J.discount_nonneg]
    have : ‖(z.1.1 : ℝ)‖ * ‖q₂ z.2.2‖ ≤ 1 * C₂ :=
      mul_le_mul h1 hq₂ (norm_nonneg _) zero_le_one
    nlinarith [J.discount_nonneg]
  have ht3 : ‖J.discount * (z.2.1 : ℝ) * q₁ z.1.2‖ ≤ J.discount * C₁ := by
    simp only [norm_mul, Real.norm_of_nonneg J.discount_nonneg]
    have : ‖(z.2.1 : ℝ)‖ * ‖q₁ z.1.2‖ ≤ 1 * C₁ :=
      mul_le_mul h2 hq₁ (norm_nonneg _) zero_le_one
    nlinarith [J.discount_nonneg]
  have ht4 : ‖J.discount ^ 2 * M (z.1.2, z.2.2)‖ ≤ J.discount ^ 2 * CM := by
    simp only [norm_mul, Real.norm_of_nonneg (sq_nonneg J.discount)]
    exact mul_le_mul_of_nonneg_left hM (sq_nonneg J.discount)
  calc ‖(z.1.1 : ℝ) * (z.2.1 : ℝ) +
          J.discount * (z.1.1 : ℝ) * q₂ z.2.2 +
          J.discount * (z.2.1 : ℝ) * q₁ z.1.2 +
          J.discount ^ 2 * M (z.1.2, z.2.2)‖
    _ ≤ ‖(z.1.1 : ℝ) * (z.2.1 : ℝ) +
          J.discount * (z.1.1 : ℝ) * q₂ z.2.2 +
          J.discount * (z.2.1 : ℝ) * q₁ z.1.2‖ +
        ‖J.discount ^ 2 * M (z.1.2, z.2.2)‖ := norm_add_le _ _
    _ ≤ ‖(z.1.1 : ℝ) * (z.2.1 : ℝ) + J.discount * (z.1.1 : ℝ) * q₂ z.2.2‖ +
        ‖J.discount * (z.2.1 : ℝ) * q₁ z.1.2‖ +
        ‖J.discount ^ 2 * M (z.1.2, z.2.2)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(z.1.1 : ℝ) * (z.2.1 : ℝ)‖ + ‖J.discount * (z.1.1 : ℝ) * q₂ z.2.2‖ +
        ‖J.discount * (z.2.1 : ℝ) * q₁ z.1.2‖ +
        ‖J.discount ^ 2 * M (z.1.2, z.2.2)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 1 + J.discount * C₂ + J.discount * C₁ + J.discount ^ 2 * CM := by linarith

end Marginalization

section SecondMomentDef

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [Fintype S] [Nonempty S] [Fintype A]

/-- Fixed-policy second-moment Bellman operator for a deterministic stationary policy
$\pi : \mathcal{S} \to \mathcal{A}$:
$$(\mathcal{B}^\pi M)(s, a, \tilde{s}, \tilde{a}) = \mathbb{E}\bigl[R^a \tilde{R}^{\tilde{a}} +
\gamma R^a \mu^\pi(\tilde{S}'^{\tilde{a}}, \pi(\tilde{S}'^{\tilde{a}})) +
\gamma \tilde{R}^{\tilde{a}} \mu^\pi(S'^a, \pi(S'^a)) +
\gamma^2 M(S'^a, \pi(S'^a), \tilde{S}'^{\tilde{a}}, \pi(\tilde{S}'^{\tilde{a}}))\bigr].$$ -/
@[expose] def policySecondMomentOp (J : JMDP S A) (π : S → A)
    (M : (S × A) × (S × A) → ℝ) (p : (S × A) × (S × A)) : ℝ :=
  let μ := J.toMDP.policyQVal π
  ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
    ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
      J.discount * (z.1.1 : ℝ) * μ (z.2.2, π z.2.2) +
      J.discount * (z.2.1 : ℝ) * μ (z.1.2, π z.1.2) +
      J.discount ^ 2 * M ((z.1.2, π z.1.2), (z.2.2, π z.2.2)))
    ∂(J.coupledPairKernel p.1 p.2 :
      Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S)))

/-- Definitional unfolding of `JMDP.policySecondMomentOp`. -/
lemma policySecondMomentOp_def (J : JMDP S A) (π : S → A)
    (M : (S × A) × (S × A) → ℝ) (p : (S × A) × (S × A)) :
    J.policySecondMomentOp π M p =
      ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
        ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
          J.discount * (z.1.1 : ℝ) * J.toMDP.policyQVal π (z.2.2, π z.2.2) +
          J.discount * (z.2.1 : ℝ) * J.toMDP.policyQVal π (z.1.2, π z.1.2) +
          J.discount ^ 2 * M ((z.1.2, π z.1.2), (z.2.2, π z.2.2)))
        ∂(J.coupledPairKernel p.1 p.2 :
          Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))) :=
  rfl

/-- Sup-norm $\gamma^2$-Lipschitz bound for `J.policySecondMomentOp π`. -/
lemma dist_policySecondMomentOp_le (J : JMDP S A) (π : S → A)
    (M₁ M₂ : (S × A) × (S × A) → ℝ) :
    dist (J.policySecondMomentOp π M₁) (J.policySecondMomentOp π M₂) ≤
      J.discount ^ 2 * dist M₁ M₂ := by
  rw [dist_pi_le_iff (mul_nonneg (sq_nonneg J.discount) dist_nonneg)]
  intro p
  rw [policySecondMomentOp_def, policySecondMomentOp_def, Real.dist_eq]
  rw [← integral_sub
    (J.integrable_secondMomentIntegrand p.1 p.2
      (fun s ↦ J.toMDP.policyQVal π (s, π s)) (fun s ↦ J.toMDP.policyQVal π (s, π s))
      (fun ss ↦ M₁ ((ss.1, π ss.1), (ss.2, π ss.2))))
    (J.integrable_secondMomentIntegrand p.1 p.2
      (fun s ↦ J.toMDP.policyQVal π (s, π s)) (fun s ↦ J.toMDP.policyQVal π (s, π s))
      (fun ss ↦ M₂ ((ss.1, π ss.1), (ss.2, π ss.2))))]
  have hpoint : ∀ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
      ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
        J.discount * (z.1.1 : ℝ) * J.toMDP.policyQVal π (z.2.2, π z.2.2) +
        J.discount * (z.2.1 : ℝ) * J.toMDP.policyQVal π (z.1.2, π z.1.2) +
        J.discount ^ 2 * M₁ ((z.1.2, π z.1.2), (z.2.2, π z.2.2))) -
      ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
        J.discount * (z.1.1 : ℝ) * J.toMDP.policyQVal π (z.2.2, π z.2.2) +
        J.discount * (z.2.1 : ℝ) * J.toMDP.policyQVal π (z.1.2, π z.1.2) +
        J.discount ^ 2 * M₂ ((z.1.2, π z.1.2), (z.2.2, π z.2.2))) =
      J.discount ^ 2 * (M₁ ((z.1.2, π z.1.2), (z.2.2, π z.2.2)) -
        M₂ ((z.1.2, π z.1.2), (z.2.2, π z.2.2))) := fun z ↦ by ring
  simp_rw [hpoint, integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg J.discount)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg J.discount)
  calc |∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
          (M₁ ((z.1.2, π z.1.2), (z.2.2, π z.2.2)) -
            M₂ ((z.1.2, π z.1.2), (z.2.2, π z.2.2)))
          ∂(J.coupledPairKernel p.1 p.2 : Measure _)|
    _ ≤ ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
          |M₁ ((z.1.2, π z.1.2), (z.2.2, π z.2.2)) -
            M₂ ((z.1.2, π z.1.2), (z.2.2, π z.2.2))|
          ∂(J.coupledPairKernel p.1 p.2 : Measure _) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S), dist M₁ M₂
          ∂(J.coupledPairKernel p.1 p.2 : Measure _) := by
        refine integral_mono ?_ (integrable_const _) fun z ↦ ?_
        · exact J.integrable_coupledPair_succ p.1 p.2
            (fun ss ↦ |M₁ ((ss.1, π ss.1), (ss.2, π ss.2)) -
              M₂ ((ss.1, π ss.1), (ss.2, π ss.2))|)
        · rw [← Real.dist_eq]
          exact dist_le_pi_dist M₁ M₂ ((z.1.2, π z.1.2), (z.2.2, π z.2.2))
    _ = dist M₁ M₂ := by simp

/-- `J.policySecondMomentOp π` is a $\gamma^2$-contraction on `(S × A) × (S × A) → ℝ`. -/
lemma contractingWith_policySecondMomentOp (J : JMDP S A) (π : S → A) :
    ContractingWith ⟨J.discount ^ 2, sq_nonneg J.discount⟩ (J.policySecondMomentOp π) :=
  ⟨by change J.discount ^ 2 < 1; nlinarith [J.discount_pos, J.discount_lt_one],
    LipschitzWith.of_dist_le_mul (J.dist_policySecondMomentOp_le π)⟩

/-- Fixed-policy uncentered second-moment function
$M^\pi(s, a, \tilde{s}, \tilde{a}) = \mathbb{E}[Z^\pi(s, a) Z^\pi(\tilde{s}, \tilde{a})]$. -/
def policySecondMoment (J : JMDP S A) (π : S → A) : (S × A) × (S × A) → ℝ :=
  (J.contractingWith_policySecondMomentOp π).fixedPoint (J.policySecondMomentOp π)

/-- `policySecondMoment` is a fixed point of `policySecondMomentOp`. -/
@[simp] lemma policySecondMomentOp_policySecondMoment (J : JMDP S A) (π : S → A) :
    J.policySecondMomentOp π (J.policySecondMoment π) = J.policySecondMoment π :=
  (J.contractingWith_policySecondMomentOp π).fixedPoint_isFixedPt

/-- Uniqueness of the fixed-policy second-moment function $M^\pi$. -/
lemma policySecondMoment_unique (J : JMDP S A) (π : S → A)
    {M : (S × A) × (S × A) → ℝ} (hM : J.policySecondMomentOp π M = M) :
    M = J.policySecondMoment π :=
  (J.contractingWith_policySecondMomentOp π).fixedPoint_unique hM

end SecondMomentDef

section SecondMoment

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [Fintype S] [Nonempty S] [Fintype A]

/-- Fixed-policy second-moment Bellman operator for a stochastic stationary policy
$\pi : \mathcal{S} \to \mathrm{PMF}\;\mathcal{A}$: shares the successor action draw
$A' = \tilde{A}' \sim \pi(\cdot \mid S'^a)$ on the diagonal $(s, a) = (\tilde{s}, \tilde{a})$
and draws $A', \tilde{A}'$ conditionally independently for distinct branches. -/
@[expose] def randPolicySecondMomentOp (J : JMDP S A) (π : S → PMF A)
    (M : (S × A) × (S × A) → ℝ) (p : (S × A) × (S × A)) : ℝ := by
  classical
  exact
    let μ := J.toMDP.randPolicyQVal π
  ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
    ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
      J.discount * (z.1.1 : ℝ) * (∑ b' : A, (π z.2.2 b').toReal * μ (z.2.2, b')) +
      J.discount * (z.2.1 : ℝ) * (∑ a' : A, (π z.1.2 a').toReal * μ (z.1.2, a')) +
      J.discount ^ 2 *
        if p.1 = p.2 then
          ∑ a' : A, (π z.1.2 a').toReal * M ((z.1.2, a'), (z.1.2, a'))
        else
          ∑ a' : A, ∑ b' : A, (π z.1.2 a').toReal * (π z.2.2 b').toReal *
            M ((z.1.2, a'), (z.2.2, b')))
    ∂(J.coupledPairKernel p.1 p.2 :
      Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S)))

/-- For a pure deterministic policy $\pi(s) = \mathrm{PMF.pure}\;(d\;s)$,
`randPolicySecondMomentOp` agrees with `policySecondMomentOp`. -/
lemma randPolicySecondMomentOp_pure (J : JMDP S A) (d : S → A) (M : (S × A) × (S × A) → ℝ) :
    J.randPolicySecondMomentOp (fun s ↦ PMF.pure (d s)) M = J.policySecondMomentOp d M := by
  classical
  ext p
  rw [randPolicySecondMomentOp, policySecondMomentOp_def]
  simp only [J.toMDP.randPolicyQVal_pure d]
  by_cases hp : p.1 = p.2
  · have hdiag : ∀ᵐ z ∂(J.coupledPairKernel p.1 p.2 :
        Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))), z.1 = z.2 := by
      have hm_diag : MeasurableSet
          {z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) | z.1 = z.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      have hf : Measurable (fun ω : A → Set.Icc (0 : ℝ) 1 × S ↦ (ω p.2.2, ω p.2.2)) :=
        (measurable_pi_apply p.2.2).prodMk (measurable_pi_apply p.2.2)
      rw [hp, ae_iff, J.coupledPairKernel_eq_of_eq rfl]
      change (Measure.map (fun ω : A → Set.Icc (0 : ℝ) 1 × S ↦ (ω p.2.2, ω p.2.2))
        (J.jointKernel p.2.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S)))
        {z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) | z.1 = z.2}ᶜ = 0
      rw [Measure.map_apply hf hm_diag.compl]
      have hempty : ((fun ω : A → Set.Icc (0 : ℝ) 1 × S ↦ (ω p.2.2, ω p.2.2)) ⁻¹'
          {z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S) | z.1 = z.2}ᶜ) = ∅ := by
        ext ω
        simp
      rw [hempty, measure_empty]
    refine integral_congr_ae (hdiag.mono fun z hz ↦ ?_)
    simp [hp, hz, PMF.pure_apply, apply_ite ENNReal.toReal]
  · simp [hp, PMF.pure_apply, apply_ite ENNReal.toReal]

end SecondMoment

end JMDP

end Papers.arxiv_2608_22765
