module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.UniformLLN

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# History-Dependent Policies and Finite-Horizon Cylinder Expectations

Formalization of admissible history-dependent policies $u_t = \pi_t(x_t, \eta_{[t]}, \xi_{[t-1]})$
(`\eqref{soc-inf-b}`), closed-loop state trajectories, discounted returns (`\eqref{soc-inf}`), and
finite-horizon cylinder expectation disintegration under the true Markov-modulated process law
$\mathbb{P}^*$ in Section 2 of Johannes Milz, Alexander Shapiro, and Enlu Zhou, *Stochastic Optimal
Control with Side Information and Bayesian Learning* (`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.HistPolicy`, `Papers.arxiv_2602_22047.IsMeasurableHistPolicy`,
  `Papers.arxiv_2602_22047.toHistPolicy`: admissible history-dependent policies
  (`\eqref{soc-inf-b}`), measurability predicate, and embedding of stationary Markov policies
  $u_t = \pi(x_t, \eta_t)$.
* `Papers.arxiv_2602_22047.histClosedLoopState`,
  `Papers.arxiv_2602_22047.histDiscountedReturn`,
  `Papers.arxiv_2602_22047.histPolicyValue`: closed-loop state trajectory, infinite-horizon
  discounted return, and expected return $J(\pi; x_0, \eta_0)$ under $\mathbb{P}^*$
  (`\eqref{soc-inf}`).
* `Papers.arxiv_2602_22047.integral_finiteHorizon_trueProcessLaw`: disintegration of any
  bounded finite-horizon functional under $\mathbb{P}^*$ into context-chain cylinder weights and
  product conditional densities.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* `\label{soc-inf}` (line 145), `\label{soc-inf-b}` (line 152): `HistPolicy`,
  `IsMeasurableHistPolicy`, `toHistPolicy`, `histClosedLoopState`, `histDiscountedReturn`,
  `histPolicyValue`, `integral_finiteHorizon_trueProcessLaw`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators BoundedContinuousFunction ENNReal Matrix NNReal

namespace Papers.arxiv_2602_22047

/-! ### 1. History-Dependent Policies and Closed-Loop Trajectories (`\eqref{soc-inf-b}`) -/

section HistoryPolicyDefs

variable {dX dU dXi : ℕ} {H : Type*}
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- An admissible history-dependent policy $\pi = (\pi_0, \pi_1, \ldots)$ choosing actions
$u_t = \pi_t(x_t, \eta_{[t]}, \xi_{[t-1]}) \in \mathcal{U}$ (`\eqref{soc-inf-b}`). -/
abbrev HistPolicy (X : Set (EuclideanSpace ℝ (Fin dX)))
    (U : Set (EuclideanSpace ℝ (Fin dU))) (dXi : ℕ) (H : Type*) :=
  ∀ t : ℕ, X → (Fin (t + 1) → H) → (Fin t → EuclideanSpace ℝ (Fin dXi)) → U

/-- Measurability predicate for a history-dependent policy: at each stage $t$ and for every
context history $\eta_{[t]}$, the decision map $(x_t, \xi_{[t-1]}) \mapsto \pi_t(x_t, \eta_{[t]},
\xi_{[t-1]})$ is measurable. -/
def IsMeasurableHistPolicy (pi : HistPolicy X U dXi H) : Prop :=
  ∀ (t : ℕ) (η_hist : Fin (t + 1) → H),
    Measurable fun p : X × (Fin t → EuclideanSpace ℝ (Fin dXi)) ↦ (pi t p.1 η_hist p.2).1

/-- Definitional unfolding of `IsMeasurableHistPolicy`. -/
lemma isMeasurableHistPolicy_def (pi : HistPolicy X U dXi H) :
    IsMeasurableHistPolicy pi =
      ∀ (t : ℕ) (η_hist : Fin (t + 1) → H),
        Measurable fun p : X × (Fin t → EuclideanSpace ℝ (Fin dXi)) ↦
          (pi t p.1 η_hist p.2).1 := rfl

/-- Embed a stationary Markov policy $\pi : \mathcal{X} \times \mathcal{H} \to \mathcal{U}$ into
`HistPolicy` via $\tilde{\pi}_t(x_t, \eta_{[t]}, \xi_{[t-1]}) = \pi(x_t, \eta_t)$. -/
def toHistPolicy (pi : X → H → U) : HistPolicy X U dXi H :=
  fun t x η_hist _ ↦ pi x (η_hist (Fin.last t))

/-- Definitional unfolding of `toHistPolicy`. -/
lemma toHistPolicy_def (pi : X → H → U) :
    toHistPolicy (dXi := dXi) pi = fun t x η_hist _ ↦ pi x (η_hist (Fin.last t)) := rfl

/-- Pointwise evaluation of `toHistPolicy`. -/
@[simp, grind =]
lemma toHistPolicy_apply (pi : X → H → U) (t : ℕ) (x : X) (η_hist : Fin (t + 1) → H)
    (ξ_hist : Fin t → EuclideanSpace ℝ (Fin dXi)) :
    toHistPolicy (dXi := dXi) pi t x η_hist ξ_hist = pi x (η_hist (Fin.last t)) := rfl

/-- Any measurable stationary Markov policy defines a measurable history-dependent policy. -/
lemma isMeasurableHistPolicy_toHistPolicy {pi : X → H → U}
    (hpi : ∀ h : H, Measurable fun x : X ↦ (pi x h).1) :
    IsMeasurableHistPolicy (toHistPolicy (dXi := dXi) pi) := by
  intro t η_hist
  exact (hpi (η_hist (Fin.last t))).comp measurable_fst

/-- Closed-loop state trajectory $x_0 = x_{\mathrm{init}}$,
$x_{t+1} = F(x_t, \pi_t(x_t, \eta_{[t]}, \xi_{[t-1]}), \xi_t)$ under a history-dependent policy
$\pi$ along sample path $\omega = \{(\xi_t, \eta_t)\}_{t \ge 0}$ (`\eqref{soc-inf-b}`). -/
def histClosedLoopState
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (x₀ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) : ℕ → X
  | 0 => x₀
  | t + 1 =>
    let xt := histClosedLoopState F hF pi x₀ ω t
    let ut := pi t xt (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1)
    nextState (Xi := Xi) F hF xt ut (ω t).1

/-- Initial value of `histClosedLoopState`. -/
@[simp]
lemma histClosedLoopState_zero
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (x₀ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    histClosedLoopState (Xi := Xi) F hF pi x₀ ω 0 = x₀ := rfl

/-- One-step recursion of `histClosedLoopState`. -/
@[simp]
lemma histClosedLoopState_succ
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (x₀ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) (t : ℕ) :
    histClosedLoopState (Xi := Xi) F hF pi x₀ ω (t + 1) =
      nextState (Xi := Xi) F hF
        (histClosedLoopState (Xi := Xi) F hF pi x₀ ω t)
        (pi t (histClosedLoopState (Xi := Xi) F hF pi x₀ ω t)
          (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1))
        (ω t).1 := rfl

/-- Infinite-horizon discounted return $\sum_{t=0}^\infty \gamma^t c(x_t, u_t, \xi_t)$
under a history-dependent policy $\pi$ (`\eqref{soc-inf}`). -/
def histDiscountedReturn
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (γ : ℝ) (x₀ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) : ℝ :=
  ∑' t : ℕ,
    γ ^ t *
      let xt := histClosedLoopState (Xi := Xi) F hF pi x₀ ω t
      let ut := pi t xt (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1)
      c xt.1 ut.1 (ω t).1

/-- Definitional unfolding of `histDiscountedReturn`. -/
lemma histDiscountedReturn_def
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (γ : ℝ) (x₀ : X)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    histDiscountedReturn (Xi := Xi) c F hF pi γ x₀ ω =
      ∑' t : ℕ,
        γ ^ t *
          let xt := histClosedLoopState (Xi := Xi) F hF pi x₀ ω t
          let ut := pi t xt (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1)
          c xt.1 ut.1 (ω t).1 := rfl

/-- Expected infinite-horizon discounted return
$J(\pi; x_0, \eta_0) = \mathbb{E}_{\mathbb{P}^*}[\sum_{t=0}^\infty \gamma^t c(x_t, u_t, \xi_t)]$
under the true Markov-modulated process law $\mathbb{P}^*$ (`\eqref{soc-inf}`). -/
def histPolicyValue [Fintype H] [DecidableEq H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (pi : HistPolicy X U dXi H) (γ : ℝ) (x₀ : X) (η₀ : H) : ℝ :=
  let _ : MeasurableSpace H := ⊤
  ∫ ω, histDiscountedReturn (Xi := Xi) c F hF pi γ x₀ ω ∂(trueProcessLaw Xi q hw η₀)

/-- Definitional unfolding of `histPolicyValue`. -/
lemma histPolicyValue_def [Fintype H] [DecidableEq H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (pi : HistPolicy X U dXi H) (γ : ℝ) (x₀ : X) (η₀ : H) :
    histPolicyValue (Xi := Xi) c F hF varpi hw q pi γ x₀ η₀ =
      let _ : MeasurableSpace H := ⊤
      ∫ ω, histDiscountedReturn (Xi := Xi) c F hF pi γ x₀ ω
        ∂(trueProcessLaw Xi q hw η₀) := rfl

end HistoryPolicyDefs

/-! ### 2. Finite-Horizon Expansion and Measurability under $\mathbb{P}^*$ -/

section FiniteHorizonHelpers

variable {dX dU dXi : ℕ} {H : Type*}
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- One-step shifted history-dependent policy conditioned on initial observation $(\eta_0, \xi_0)$.
-/
def shiftHistPolicy (pi : HistPolicy X U dXi H) (η₀ : H)
    (ξ₀ : EuclideanSpace ℝ (Fin dXi)) : HistPolicy X U dXi H :=
  fun t x η_hist ξ_hist ↦ pi (t + 1) x (Fin.cons η₀ η_hist) (Fin.cons ξ₀ ξ_hist)

/-- Definitional unfolding of `shiftHistPolicy`. -/
lemma shiftHistPolicy_def (pi : HistPolicy X U dXi H) (η₀ : H)
    (ξ₀ : EuclideanSpace ℝ (Fin dXi)) :
    shiftHistPolicy pi η₀ ξ₀ =
      fun t x η_hist ξ_hist ↦ pi (t + 1) x (Fin.cons η₀ η_hist) (Fin.cons ξ₀ ξ_hist) := rfl

/-- Shifting an embedded stationary Markov policy leaves it unchanged. -/
lemma shiftHistPolicy_toHistPolicy (pi : X → H → U) (η₀ : H)
    (ξ₀ : EuclideanSpace ℝ (Fin dXi)) :
    shiftHistPolicy (toHistPolicy (dXi := dXi) pi) η₀ ξ₀ = toHistPolicy (dXi := dXi) pi := rfl

/-- Measurability is preserved under `shiftHistPolicy`. -/
lemma isMeasurableHistPolicy_shiftHistPolicy {pi : HistPolicy X U dXi H}
    (hpi : IsMeasurableHistPolicy pi) (η₀ : H) (ξ₀ : EuclideanSpace ℝ (Fin dXi)) :
    IsMeasurableHistPolicy (shiftHistPolicy pi η₀ ξ₀) := by
  intro t η_hist
  have hcons : Measurable fun p : X × (Fin t → EuclideanSpace ℝ (Fin dXi)) ↦
      (p.1, Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin dXi)) ξ₀ p.2) :=
    measurable_fst.prodMk (Measurable.of_eval fun i : Fin (t + 1) ↦
      Fin.cases (motive := fun j ↦ Measurable fun p : X × (Fin t → EuclideanSpace ℝ (Fin dXi)) ↦
        Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin dXi)) ξ₀ p.2 j)
        measurable_const
        (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
  exact (hpi (t + 1) (Fin.cons η₀ η_hist)).comp hcons

/-- Measurability of composition with the projected next-state map `nextState`. -/
lemma measurable_nextState_comp {α : Type*} [MeasurableSpace α]
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) {gx : α → X} (hgx : Measurable gx)
    {gu : α → U} (hgu : Measurable gu) {gξ : α → EuclideanSpace ℝ (Fin dXi)} (hgξ : Measurable gξ) :
    Measurable (fun a ↦ nextState (Xi := Xi) F hF (gx a) (gu a) (gξ a)) := by
  classical
  have hm : Measurable (fun a ↦ (⟨if gξ a ∈ Xi then F (gx a).1 (gu a).1 (gξ a) else (gx a).1,
      by split_ifs with hξ
         · exact hF _ (gx a).2 _ (gu a).2 _ hξ
         · exact (gx a).2⟩ : X)) :=
    (Measurable.ite (hgξ hXi)
      (hF_joint.comp ((measurable_subtype_coe.comp hgx).prodMk
        ((measurable_subtype_coe.comp hgu).prodMk hgξ)))
      (measurable_subtype_coe.comp hgx)).subtype_mk
  convert hm using 1; ext a; simp only [nextState_def]; split_ifs <;> rfl

/-- Finite-horizon closed-loop state trajectory along finite arrays `xi : Fin T → ℝ^{dXi}` and
`eta : Fin T → H`. -/
def finiteHistClosedLoopState
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (x₀ : X) {T : ℕ}
    (xi : Fin T → EuclideanSpace ℝ (Fin dXi)) (eta : Fin T → H) : ∀ t : ℕ, t ≤ T → X
  | 0, _ => x₀
  | t + 1, ht =>
    have ht' : t < T := Nat.lt_of_succ_le ht
    let xt := finiteHistClosedLoopState F hF pi x₀ xi eta t ht'.le
    nextState (Xi := Xi) F hF xt
      (pi t xt (fun i : Fin (t + 1) ↦ eta ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩)
        (fun i : Fin t ↦ xi ⟨i.1, Nat.lt_trans i.2 ht'⟩))
      (xi ⟨t, ht'⟩)

/-- Initial value of `finiteHistClosedLoopState`. -/
@[simp]
lemma finiteHistClosedLoopState_zero
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (x₀ : X) {T : ℕ}
    (xi : Fin T → EuclideanSpace ℝ (Fin dXi)) (eta : Fin T → H) :
    finiteHistClosedLoopState (Xi := Xi) F hF pi x₀ xi eta 0 (Nat.zero_le T) = x₀ := rfl

/-- One-step recursion of `finiteHistClosedLoopState`. -/
@[simp]
lemma finiteHistClosedLoopState_succ
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (x₀ : X) {T : ℕ}
    (xi : Fin T → EuclideanSpace ℝ (Fin dXi)) (eta : Fin T → H) (t : ℕ) (ht : t + 1 ≤ T) :
    finiteHistClosedLoopState (Xi := Xi) F hF pi x₀ xi eta (t + 1) ht =
      nextState (Xi := Xi) F hF
        (finiteHistClosedLoopState (Xi := Xi) F hF pi x₀ xi eta t (Nat.lt_of_succ_le ht).le)
        (pi t (finiteHistClosedLoopState (Xi := Xi) F hF pi x₀ xi eta t (Nat.lt_of_succ_le ht).le)
          (fun i : Fin (t + 1) ↦ eta ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩)
          (fun i : Fin t ↦ xi ⟨i.1, Nat.lt_trans i.2 (Nat.lt_of_succ_le ht)⟩))
        (xi ⟨t, Nat.lt_of_succ_le ht⟩) := rfl

/-- Agreement between `histClosedLoopState` and `finiteHistClosedLoopState` up to horizon $T$. -/
lemma histClosedLoopState_eq_finite
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : HistPolicy X U dXi H) (x₀ : X) (T : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) :
    ∀ (t : ℕ) (ht : t ≤ T),
      histClosedLoopState (Xi := Xi) F hF pi x₀ ω t =
        finiteHistClosedLoopState (Xi := Xi) F hF pi x₀
          (fun i : Fin T ↦ (ω i.1).1) (fun i : Fin T ↦ (ω i.1).2) t ht
  | 0, _ => rfl
  | t + 1, ht => by
    simp only [histClosedLoopState_succ, finiteHistClosedLoopState_succ]
    rw [histClosedLoopState_eq_finite F hF pi x₀ T ω t (Nat.lt_of_succ_le ht).le]

/-- Measurability of `finiteHistClosedLoopState` in the finite randomness vector `xi`. -/
lemma measurable_finiteHistClosedLoopState
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (x₀ : X) {T : ℕ} (eta : Fin T → H) :
    ∀ (t : ℕ) (ht : t ≤ T),
      Measurable fun xi : Fin T → EuclideanSpace ℝ (Fin dXi) ↦
        finiteHistClosedLoopState (Xi := Xi) F hF pi x₀ xi eta t ht
  | 0, _ => measurable_const
  | t + 1, ht => by
    have ht' : t < T := Nat.lt_of_succ_le ht
    have ih := measurable_finiteHistClosedLoopState F hF hF_joint hXi pi hpi x₀ eta t ht'.le
    exact measurable_nextState_comp F hF hF_joint hXi ih
      (((hpi t _).comp (ih.prodMk (Measurable.of_eval fun i : Fin t ↦
        measurable_pi_apply ⟨i.1, Nat.lt_trans i.2 ht'⟩))).subtype_mk)
      (measurable_pi_apply ⟨t, ht'⟩)

/-- Measurability of stage-$t$ cost along `finiteHistClosedLoopState`. -/
lemma measurable_histStageCost_finite
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (x₀ : X) {T : ℕ} (eta : Fin T → H) (t : Fin T) :
    Measurable fun xi : Fin T → EuclideanSpace ℝ (Fin dXi) ↦
      let xt := finiteHistClosedLoopState (Xi := Xi) F hF pi x₀ xi eta t.1 t.2.le
      let ut := pi t.1 xt
        (fun i : Fin (t.1 + 1) ↦ eta ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt t.2)⟩)
        (fun i : Fin t.1 ↦ xi ⟨i.1, Nat.lt_trans i.2 t.2⟩)
      c xt.1 ut.1 (xi t) := by
  have hx := measurable_finiteHistClosedLoopState F hF hF_joint hXi pi hpi x₀ eta t.1 t.2.le
  exact hc_joint.comp ((measurable_subtype_coe.comp hx).prodMk
    (((hpi t.1 _).comp (hx.prodMk (Measurable.of_eval fun i : Fin t.1 ↦
      measurable_pi_apply ⟨i.1, Nat.lt_trans i.2 t.2⟩))).prodMk (measurable_pi_apply t)))

/-- Joint measurability on $X \times H$ of a `BoundedContextFun`. -/
lemma measurable_discreteSpace_fun [Finite H] [MeasurableSpace H]
    [MeasurableSingletonClass H] (V : BoundedContextFun X H) :
    Measurable fun p : X × H ↦ V.1 (DiscreteSpace.mk p) := by
  classical
  have _ : Fintype H := Fintype.ofFinite H
  have heq : (fun p : X × H ↦ V.1 (DiscreteSpace.mk p)) =
      fun p ↦ ∑ h : H, if p.2 = h then V.1 (DiscreteSpace.mk (p.1, h)) else 0 := by ext p; simp
  rw [heq]
  exact Finset.measurable_sum _ fun h _ ↦
    Measurable.ite (measurable_snd (measurableSet_singleton h))
      ((V.2 h).comp measurable_fst) measurable_const

/-- Measurability of evaluating a measurable history-dependent policy on measurable arguments. -/
lemma measurable_histPolicy_eval [Finite H] [MeasurableSpace H]
    [MeasurableSingletonClass H]
    (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    {α : Type*} [MeasurableSpace α] (t : ℕ)
    {gx : α → X} (hgx : Measurable gx)
    {gη : α → Fin (t + 1) → H} (hgη : Measurable gη)
    {gξ : α → Fin t → EuclideanSpace ℝ (Fin dXi)} (hgξ : Measurable gξ) :
    Measurable fun a ↦ (pi t (gx a) (gη a) (gξ a)).1 := by
  classical
  have _ : Fintype H := Fintype.ofFinite H
  have heq : (fun a ↦ (pi t (gx a) (gη a) (gξ a)).1) =
      fun a ↦ ∑ η_h : Fin (t + 1) → H,
        if gη a = η_h then (pi t (gx a) η_h (gξ a)).1 else 0 := by ext a; simp
  rw [heq]
  exact Finset.measurable_sum _ fun η_h _ ↦
    Measurable.ite (hgη (measurableSet_singleton η_h))
      ((hpi t η_h).comp (hgx.prodMk hgξ)) measurable_const

/-- Measurability of `histClosedLoopState` on the infinite sample-path space. -/
lemma measurable_histClosedLoopState [Finite H] [MeasurableSpace H]
    [MeasurableSingletonClass H]
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (x₀ : X) :
    ∀ t : ℕ, Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      histClosedLoopState (Xi := Xi) F hF pi x₀ ω t
  | 0 => measurable_const
  | t + 1 => by
    have ih := measurable_histClosedLoopState F hF hF_joint hXi pi hpi x₀ t
    have hu := measurable_histPolicy_eval pi hpi t ih
      (Measurable.of_eval fun i : Fin (t + 1) ↦ measurable_snd.comp (measurable_pi_apply i.1))
      (Measurable.of_eval fun i : Fin t ↦ measurable_fst.comp (measurable_pi_apply i.1))
    exact measurable_nextState_comp F hF hF_joint hXi ih hu.subtype_mk
      (measurable_fst.comp (measurable_pi_apply t))

/-- Measurability of the stage-$t$ cost on the infinite sample-path space. -/
lemma measurable_histStageCost [Finite H] [MeasurableSpace H]
    [MeasurableSingletonClass H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (x₀ : X) (t : ℕ) :
    Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      let xt := histClosedLoopState (Xi := Xi) F hF pi x₀ ω t
      let ut := pi t xt (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1)
      c xt.1 ut.1 (ω t).1 := by
  have hx := measurable_histClosedLoopState F hF hF_joint hXi pi hpi x₀ t
  have hu := measurable_histPolicy_eval pi hpi t hx
    (Measurable.of_eval fun i : Fin (t + 1) ↦ measurable_snd.comp (measurable_pi_apply i.1))
    (Measurable.of_eval fun i : Fin t ↦ measurable_fst.comp (measurable_pi_apply i.1))
  exact hc_joint.comp
    ((measurable_subtype_coe.comp hx).prodMk
      (hu.prodMk (measurable_fst.comp (measurable_pi_apply t))))

/-- Measurability of the $T$-stage Bellman-truncated return integrand on path space. -/
lemma measurable_histTrunc_integrand [Finite H] [MeasurableSpace H]
    [MeasurableSingletonClass H]
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) (pi : HistPolicy X U dXi H) (hpi : IsMeasurableHistPolicy pi)
    (γ : ℝ) (V : BoundedContextFun X H) (T : ℕ) (x₀ : X) :
    Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      (∑ t ∈ Finset.range T,
        γ ^ t *
          let xt := histClosedLoopState (Xi := Xi) F hF pi x₀ ω t
          let ut := pi t xt (fun i : Fin (t + 1) ↦ (ω i.1).2) (fun i : Fin t ↦ (ω i.1).1)
          c xt.1 ut.1 (ω t).1) +
      γ ^ T * V.1 (DiscreteSpace.mk (histClosedLoopState (Xi := Xi) F hF pi x₀ ω T, (ω T).2)) :=
  (Finset.measurable_sum _ fun t _ ↦ measurable_const.mul
    (measurable_histStageCost c hc_joint F hF hF_joint hXi pi hpi x₀ t)).add
    (measurable_const.mul ((measurable_discreteSpace_fun V).comp
      ((measurable_histClosedLoopState F hF hF_joint hXi pi hpi x₀ T).prodMk
        (measurable_snd.comp (measurable_pi_apply T)))))

/-- Markov-chain cylinder probability weight of context prefix `eta : Fin (T + 1) → H` starting at
`eta_init`. -/
def trueCylinderWeight [DecidableEq H] (varpi : Matrix H H ℝ) (eta_init : H) (T : ℕ)
    (eta : Fin (T + 1) → H) : ℝ :=
  if eta 0 = eta_init then ∏ t : Fin T, varpi (eta t.castSucc) (eta t.succ) else 0

/-- Definitional unfolding of `trueCylinderWeight`. -/
lemma trueCylinderWeight_def [DecidableEq H] (varpi : Matrix H H ℝ) (eta_init : H) (T : ℕ)
    (eta : Fin (T + 1) → H) :
    trueCylinderWeight varpi eta_init T eta =
      if eta 0 = eta_init then ∏ t : Fin T, varpi (eta t.castSucc) (eta t.succ) else 0 := rfl

/-- The true path-space process law $\mathbb{P}^*$ is a probability measure. -/
lemma isProbabilityMeasure_trueProcessLaw [Fintype H] [DecidableEq H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (eta_init : H) :
    let _ : MeasurableSpace H := ⊤
    IsProbabilityMeasure (trueProcessLaw Xi q hw eta_init) := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by rw [contextKernel_def]; infer_instance
  have _ : ∀ idx : H × ℕ, IsProbabilityMeasure (condRandMeasure Xi q idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq idx.1
  have _ : AEMeasurable (realizePath (dXi := dXi) (H := H))
      ((markovChainLaw (Measure.dirac eta_init) (contextKernel hw)).prod
        (Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1))) :=
    measurable_realizePath.aemeasurable
  rw [trueProcessLaw_def]; infer_instance

/-- Almost surely under the product of restricted Lebesgue measures, every coordinate lies in `Xi`.
-/
lemma ae_mem_Xi_pi (hXi : MeasurableSet Xi) (m : ℕ) :
    ∀ᵐ xi ∂(Measure.pi fun _ : Fin m ↦ volume.restrict Xi), ∀ s : Fin m, xi s ∈ Xi := by
  rw [ae_all_iff]; intro s; rw [ae_iff]
  let S : Fin m → Set (EuclideanSpace ℝ (Fin dXi)) := fun r ↦ if r = s then Xiᶜ else Set.univ
  have h_eq_pi : {xi : Fin m → EuclideanSpace ℝ (Fin dXi) | ¬ xi s ∈ Xi} = Set.univ.pi S := by
    ext xi; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, S]
    refine ⟨fun hs r ↦ ?_, fun hall ↦ by simpa [S] using hall s⟩
    by_cases hrs : r = s
    · subst hrs; simp [hs]
    · simp [hrs]
  rw [h_eq_pi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [S, Measure.restrict_apply hXi.compl])

/-- Almost surely under $\mathbb{P}^*$, every exogenous noise coordinate $(\omega_t)_1$ lies in
`Xi`. -/
lemma ae_mem_Xi_trueProcessLaw [Fintype H] [DecidableEq H]
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (eta_init : H) :
    let _ : MeasurableSpace H := ⊤
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init), ∀ t : ℕ, (ω t).1 ∈ Xi := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by rw [contextKernel_def]; infer_instance
  have _ : ∀ idx : H × ℕ, IsProbabilityMeasure (condRandMeasure Xi q idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq idx.1
  generalize hP_H : markovChainLaw (Measure.dirac eta_init) (contextKernel hw) = P_H
  generalize hP_grid : Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1) = P_grid
  have _ : IsProbabilityMeasure P_H := by rw [← hP_H]; infer_instance
  have _ : IsProbabilityMeasure P_grid := by rw [← hP_grid]; infer_instance
  have hlaw_eq : trueProcessLaw Xi q hw eta_init = (P_H.prod P_grid).map realizePath := by
    rw [← hP_H, ← hP_grid]; rfl
  rw [ae_all_iff]; intro i
  have hmeas_i : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ (ω i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  rw [hlaw_eq, ae_map_iff measurable_realizePath.aemeasurable (hXi.preimage hmeas_i)]
  have hae_grid_mem : ∀ᵐ ξ_grid ∂P_grid, ∀ idx : H × ℕ, ξ_grid idx ∈ Xi := by
    rw [ae_all_iff]; rintro ⟨h, k⟩
    have hev : HasLaw (fun ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin dXi) ↦ ξ_grid (h, k))
        (condRandMeasure Xi q h) P_grid :=
      ⟨(measurable_pi_apply (h, k)).aemeasurable, hP_grid ▸ Measure.infinitePi_map_eval _ (h, k)⟩
    have hae_map : ∀ᵐ ξ ∂(condRandMeasure Xi q h), ξ ∈ Xi := by
      rw [condRandMeasure_def, ae_withDensity_iff (hq.1 h).ennreal_ofReal]
      filter_upwards [ae_restrict_mem hXi] with ξ hξ _ using hξ
    exact (ae_map_iff (measurable_pi_apply (h, k)).aemeasurable hXi).mp (hev.map_eq.symm ▸ hae_map)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P_H) (ν := P_grid)).ae hae_grid_mem]
    with p hp using hp (p.1 i, visitCount p.1 (p.1 i) i)

private lemma visitCount_mono (η : ℕ → H) (h : H) :
    ∀ {a b : ℕ}, a ≤ b → visitCount η h a ≤ visitCount η h b
  | a, b, hab => by
    classical
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => rw [visitCount_succ]; split_ifs <;> omega

private lemma visitCount_lt_of_lt (η : ℕ → H) {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (heq : η t₁ = η t₂) :
    visitCount η (η t₁) t₁ < visitCount η (η t₂) t₂ := by
  classical
  conv_rhs => rw [← heq]
  have h1 : visitCount η (η t₁) t₁ + 1 ≤ visitCount η (η t₁) (t₁ + 1) := by
    rw [visitCount_succ]; simp
  exact lt_of_lt_of_le (Nat.lt_succ_of_le le_rfl) (h1.trans (visitCount_mono η (η t₁) hlt))

private lemma markovChainLaw_prefix_real_eq [Fintype H] [DecidableEq H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (eta_init : H) (T : ℕ)
    (eta : Fin (T + 1) → H) :
    let _ : MeasurableSpace H := ⊤
    have _ : IsMarkovKernel (contextKernel hw) := by rw [contextKernel_def]; infer_instance
    ((markovChainLaw (Measure.dirac eta_init) (contextKernel hw)).map
      (fun h_seq : ℕ → H ↦ fun i : Fin (T + 1) ↦ h_seq i.1)).real {eta} =
      trueCylinderWeight varpi eta_init T eta := by
  dsimp only
  let _ : MeasurableSpace H := ⊤
  have instMSC : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by rw [contextKernel_def]; infer_instance
  rw [Measure.real_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  by_cases h0 : eta 0 = eta_init
  · simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, trueCylinderWeight, h0, ↓reduceIte, one_mul,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [contextKernel_def, Matrix.rowStochastic.toKernel_apply_singleton]
    exact ENNReal.toReal_ofReal (hw.1 _ _)
  · have h0' : ¬ eta_init = eta 0 := Ne.symm h0
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, trueCylinderWeight, h0, h0', ↓reduceIte, zero_mul,
      ENNReal.toReal_zero]

private lemma piFinSuccAbove_density_split {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} {k : ℕ}
    (eta : Fin (k + 1) → H)
    (p : EuclideanSpace ℝ (Fin dXi) × (Fin k → EuclideanSpace ℝ (Fin dXi))) :
    (∏ t : Fin (k + 1), q (eta t)
      ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm p t)) =
      q (eta 0) p.1 * ∏ j : Fin k, q (eta j.succ) (p.2 j) := by
  rw [Fin.prod_univ_succ]; simp

/-- Integrability of the finite product of conditional densities over `Xi^k`. -/
lemma integrable_pi_trueDensity
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q) :
    ∀ {k : ℕ} (eta : Fin k → H),
      Integrable (fun xi : Fin k → EuclideanSpace ℝ (Fin dXi) ↦ ∏ t : Fin k, q (eta t) (xi t))
        (Measure.pi fun _ : Fin k ↦ volume.restrict Xi)
  | 0, _ => by simp
  | k + 1, eta => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ volume.restrict Xi) 0
    rw [← hmp.symm.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm.measurableEmbedding]
    change Integrable (fun p ↦ ∏ t : Fin (k + 1), q (eta t)
      ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm p t)) _
    have hsplit : ∀ p, (∏ t : Fin (k + 1), q (eta t)
        ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm p t)) =
        q (eta 0) p.1 * ∏ j : Fin k, q (eta j.succ) (p.2 j) :=
      fun p ↦ piFinSuccAbove_density_split eta p
    simp_rw [hsplit]
    exact (integrable_of_integral_eq_one (hq.2.2 (eta 0))).mul_prod
      (integrable_pi_trueDensity hq fun j ↦ eta j.succ)

/-- Unit integral of the finite product of conditional densities over `Xi^k`. -/
lemma integral_pi_trueDensity_eq_one
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q) :
    ∀ {k : ℕ} (eta : Fin k → H),
      (∫ xi : Fin k → EuclideanSpace ℝ (Fin dXi), ∏ t : Fin k, q (eta t) (xi t)
        ∂(Measure.pi fun _ : Fin k ↦ volume.restrict Xi)) = 1
  | 0, _ => by rw [Measure.pi_of_empty]; simp
  | k + 1, eta => by
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ volume.restrict Xi) 0
      ).symm.integral_comp']
    have hsplit : ∀ p, (∏ t : Fin (k + 1), q (eta t)
        ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0).symm p t)) =
        q (eta 0) p.1 * ∏ j : Fin k, q (eta j.succ) (p.2 j) :=
      fun p ↦ piFinSuccAbove_density_split eta p
    simp_rw [hsplit]
    rw [integral_prod _ ((integrable_of_integral_eq_one (hq.2.2 (eta 0))).mul_prod
      (integrable_pi_trueDensity hq fun j ↦ eta j.succ))]
    simp_rw [integral_const_mul, integral_mul_const, hq.2.2 _,
      integral_pi_trueDensity_eq_one hq _, mul_one]

private lemma integral_pi_condRandMeasure_true (hXi : MeasurableSet Xi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q) :
    ∀ {m : ℕ} (eta : Fin m → H) (Ψ : (Fin m → EuclideanSpace ℝ (Fin dXi)) → ℝ),
      Measurable Ψ → (∃ B : ℝ, ∀ xi, |Ψ xi| ≤ B) →
      (∫ xi, Ψ xi ∂(Measure.pi fun t : Fin m ↦ condRandMeasure Xi q (eta t))) =
        ∫ xi, (∏ t : Fin m, q (eta t) (xi t)) * Ψ xi
          ∂(Measure.pi fun _ : Fin m ↦ volume.restrict Xi)
  | 0, _, Ψ, _, _ => by rw [Measure.pi_of_empty, Measure.pi_of_empty]; simp
  | m + 1, eta, Ψ, hΨ_meas, ⟨B, hB⟩ => by
    have instPM : ∀ t : Fin (m + 1), IsProbabilityMeasure (condRandMeasure Xi q (eta t)) :=
      fun t ↦ isProbabilityMeasure_condRandMeasure hq (eta t)
    have instSF : SigmaFinite (volume.restrict Xi) := inferInstance
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0
    rw [← (measurePreserving_piFinSuccAbove
          (fun t : Fin (m + 1) ↦ condRandMeasure Xi q (eta t)) 0).symm.integral_comp' (g := Ψ),
        ← (measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ volume.restrict Xi) 0).symm.integral_comp'
          (g := fun xi ↦ (∏ t : Fin (m + 1), q (eta t) (xi t)) * Ψ xi)]
    have h_int1 : Integrable (fun p : EuclideanSpace ℝ (Fin dXi) ×
        (Fin m → EuclideanSpace ℝ (Fin dXi)) ↦ Ψ (e.symm p))
        ((condRandMeasure Xi q (eta 0)).prod
          (Measure.pi fun j : Fin m ↦ condRandMeasure Xi q (eta j.succ))) :=
      Integrable.of_bound (hΨ_meas.comp e.symm.measurable).aestronglyMeasurable (max B 0)
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact (hB _).trans (le_max_left _ _))
    have h_int2 : Integrable (fun p : EuclideanSpace ℝ (Fin dXi) ×
        (Fin m → EuclideanSpace ℝ (Fin dXi)) ↦
          (∏ t : Fin (m + 1), q (eta t) (e.symm p t)) * Ψ (e.symm p))
        ((volume.restrict Xi).prod (Measure.pi fun _ : Fin m ↦ volume.restrict Xi)) := by
      have hsplit : ∀ p, (∏ t : Fin (m + 1), q (eta t) (e.symm p t)) =
          q (eta 0) p.1 * ∏ j : Fin m, q (eta j.succ) (p.2 j) :=
        fun p ↦ piFinSuccAbove_density_split eta p
      simp_rw [hsplit]
      have h_prod_m := (integrable_of_integral_eq_one (hq.2.2 (eta 0))).mul_prod
        (integrable_pi_trueDensity hq fun j ↦ eta j.succ)
      refine (h_prod_m.mul_const (max B 0)).mono'
        (h_prod_m.aestronglyMeasurable.mul (hΨ_meas.comp e.symm.measurable).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      have hnn : 0 ≤ q (eta 0) p.1 * ∏ j : Fin m, q (eta j.succ) (p.2 j) :=
        mul_nonneg (hq.2.1 _ _) (Finset.prod_nonneg fun j _ ↦ hq.2.1 _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left _ _)) hnn
    change (∫ p, Ψ (e.symm p)
      ∂((condRandMeasure Xi q (eta 0)).prod
        (Measure.pi fun j : Fin m ↦ condRandMeasure Xi q (eta j.succ)))) =
      ∫ p, (∏ t : Fin (m + 1), q (eta t) (e.symm p t)) * Ψ (e.symm p)
        ∂((volume.restrict Xi).prod (Measure.pi fun _ : Fin m ↦ volume.restrict Xi))
    rw [integral_prod _ h_int1, integral_prod _ h_int2]
    have h_outer : (fun ξ₀ : EuclideanSpace ℝ (Fin dXi) ↦
        ∫ xi_rest : Fin m → EuclideanSpace ℝ (Fin dXi), Ψ (e.symm (ξ₀, xi_rest))
          ∂(Measure.pi fun j : Fin m ↦ condRandMeasure Xi q (eta j.succ))) =
        fun ξ₀ ↦ ∫ xi_rest : Fin m → EuclideanSpace ℝ (Fin dXi),
          (∏ j : Fin m, q (eta j.succ) (xi_rest j)) * Ψ (e.symm (ξ₀, xi_rest))
            ∂(Measure.pi fun _ : Fin m ↦ volume.restrict Xi) := by
      ext ξ₀
      exact integral_pi_condRandMeasure_true hXi hq (fun j ↦ eta j.succ)
        (fun xi_rest ↦ Ψ (e.symm (ξ₀, xi_rest)))
        (hΨ_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        ⟨B, fun xi_rest ↦ hB _⟩
    rw [h_outer, condRandMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (hq.1 (eta 0)).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun hXi fun ξ₀ _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hq.2.1 (eta 0) ξ₀), smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun xi_rest ↦ ?_)
    dsimp only; rw [Fin.prod_univ_succ, mul_assoc]; simp [e]

/-- Disintegration of any bounded finite-horizon functional under $\mathbb{P}^*$ into context
cylinder weights and product conditional densities. -/
lemma integral_finiteHorizon_trueProcessLaw [Fintype H] [DecidableEq H]
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (eta_init : H) (T : ℕ)
    (Φ : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) → ℝ)
    (hΦ_meas : ∀ eta, Measurable fun xi ↦ Φ xi eta)
    (hΦ_bdd : ∃ B : ℝ, ∀ xi eta, (∀ s : Fin (T + 1), xi s ∈ Xi) → |Φ xi eta| ≤ B) :
    let _ : MeasurableSpace H := ⊤
    (∫ ω, Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)
      ∂(trueProcessLaw Xi q hw eta_init)) =
      ∑ eta : Fin (T + 1) → H,
        trueCylinderWeight varpi eta_init T eta *
          ∫ xi, (∏ t : Fin (T + 1), q (eta t) (xi t)) * Φ xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
  classical
  let _ : MeasurableSpace H := ⊤
  have instMSC : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have instMK : IsMarkovKernel (contextKernel hw) := by rw [contextKernel_def]; infer_instance
  have instPM : ∀ idx : H × ℕ, IsProbabilityMeasure (condRandMeasure Xi q idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq idx.1
  obtain ⟨B, hB0⟩ := hΦ_bdd
  let Φ' : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) → ℝ :=
    fun xi eta ↦ if ∀ s : Fin (T + 1), xi s ∈ Xi then Φ xi eta else 0
  have hΦ'_meas : ∀ eta, Measurable fun xi ↦ Φ' xi eta := fun eta ↦ by
    have hm : Measurable fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
        if xi ∈ Set.univ.pi (fun _ : Fin (T + 1) ↦ Xi) then Φ xi eta else 0 :=
      Measurable.ite (MeasurableSet.univ_pi fun _ ↦ hXi) (hΦ_meas eta) measurable_const
    convert hm using 1
    ext xi
    simp only [Φ', Set.mem_univ_pi]
  have hB : ∀ xi eta, |Φ' xi eta| ≤ max B 0 := fun xi eta ↦ by
    dsimp only [Φ']; split_ifs with h
    · exact (hB0 xi eta h).trans (le_max_left B 0)
    · simp
  have h_lhs_eq : (∫ ω, Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)
      ∂(trueProcessLaw Xi q hw eta_init)) =
      ∫ ω, Φ' (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)
        ∂(trueProcessLaw Xi q hw eta_init) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Xi_trueProcessLaw hXi hq hw eta_init] with ω hω
    simp [Φ', fun s : Fin (T + 1) ↦ hω s.1]
  have h_rhs_eq : ∀ eta : Fin (T + 1) → H,
      (∫ xi, (∏ t : Fin (T + 1), q (eta t) (xi t)) * Φ xi eta
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) =
      ∫ xi, (∏ t : Fin (T + 1), q (eta t) (xi t)) * Φ' xi eta
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := fun eta ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Xi_pi hXi (T + 1)] with xi hxi; simp [Φ', hxi]
  rw [h_lhs_eq]; simp_rw [h_rhs_eq]
  have h_meas_ω : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      Φ' (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)) := by
    have h_eq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        Φ' (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)) =
        fun ω ↦ ∑ eta : Fin (T + 1) → H,
          if (fun i : Fin (T + 1) ↦ (ω i.1).2) = eta then
            Φ' (fun i : Fin (T + 1) ↦ (ω i.1).1) eta
          else 0 := by ext ω; simp
    rw [h_eq]
    refine Finset.measurable_sum _ fun eta _ ↦ Measurable.ite
      ((Measurable.of_eval fun i : Fin (T + 1) ↦
        measurable_snd.comp (measurable_pi_apply i.1)) (measurableSet_singleton eta))
      ((hΦ'_meas eta).comp
        (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)))
      measurable_const
  generalize hP_H : markovChainLaw (Measure.dirac eta_init) (contextKernel hw) = P_H
  generalize hP_grid : Measure.infinitePi
    (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1) = P_grid
  have instPH : IsProbabilityMeasure P_H := by rw [← hP_H]; infer_instance
  have instPG : IsProbabilityMeasure P_grid := by rw [← hP_grid]; infer_instance
  have hlaw_eq : trueProcessLaw Xi q hw eta_init = (P_H.prod P_grid).map realizePath := by
    rw [← hP_H, ← hP_grid]; rfl
  rw [hlaw_eq, integral_map measurable_realizePath.aemeasurable h_meas_ω.aestronglyMeasurable,
    integral_prod
      (fun p ↦ Φ' (fun i : Fin (T + 1) ↦ (realizePath p i.1).1)
        (fun i : Fin (T + 1) ↦ (realizePath p i.1).2))
      (Integrable.of_bound
        (h_meas_ω.comp measurable_realizePath).aestronglyMeasurable (max B 0)
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hB _ _))]
  let pref : (ℕ → H) → (Fin (T + 1) → H) := fun h_seq i ↦ h_seq i.1
  have hpref_meas : Measurable pref := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have h_fib : ∀ h_seq : ℕ → H,
      (∫ ξ_grid, Φ' (fun i : Fin (T + 1) ↦ (realizePath (h_seq, ξ_grid) i.1).1)
        (fun i : Fin (T + 1) ↦ (realizePath (h_seq, ξ_grid) i.1).2) ∂P_grid) =
      ∫ xi, (∏ t : Fin (T + 1), q (pref h_seq t) (xi t)) * Φ' xi (pref h_seq)
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
    intro h_seq
    let idx : Fin (T + 1) → H × ℕ := fun i ↦ (h_seq i.1, visitCount h_seq (h_seq i.1) i.1)
    have hidx_inj : Function.Injective idx := by
      intro i₁ i₂ h_eq
      rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
      · exact absurd (Prod.mk.inj h_eq).2 (visitCount_lt_of_lt h_seq hlt (Prod.mk.inj h_eq).1).ne
      · exact Fin.ext heq
      · exact absurd (Prod.mk.inj h_eq).2.symm
          (visitCount_lt_of_lt h_seq hgt (Prod.mk.inj h_eq).1.symm).ne
    let proj : (H × ℕ → EuclideanSpace ℝ (Fin dXi)) →
        (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) := fun ξ_grid i ↦ ξ_grid (idx i)
    have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply (idx i)
    have hmap_pi : P_grid.map proj =
        Measure.pi fun i : Fin (T + 1) ↦ condRandMeasure Xi q (pref h_seq i) := by
      have _ : ∀ i : Fin (T + 1), IsProbabilityMeasure (condRandMeasure Xi q (pref h_seq i)) :=
        fun i ↦ isProbabilityMeasure_condRandMeasure hq (pref h_seq i)
      symm
      refine Measure.pi_eq (μ := fun i : Fin (T + 1) ↦ condRandMeasure Xi q (pref h_seq i))
        (μ' := P_grid.map proj) fun s hs ↦ ?_
      rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
      let S_fin : Finset (H × ℕ) := Finset.univ.image idx
      have h_dite : ∀ i : Fin (T + 1),
          (if hj : ∃ i' : Fin (T + 1), idx i' = idx i then s hj.choose else Set.univ) = s i := by
        intro i
        have hex : ∃ i' : Fin (T + 1), idx i' = idx i := ⟨i, rfl⟩
        simp only [hex, ↓reduceDIte, hidx_inj hex.choose_spec]
      have hpre_pi : proj ⁻¹' (Set.univ.pi s) =
          (S_fin : Set (H × ℕ)).pi (fun j ↦
            if hj : ∃ i : Fin (T + 1), idx i = j then s hj.choose else Set.univ) := by
        ext ξ_grid
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
          Finset.mem_coe, S_fin, Finset.mem_image, forall_exists_index, and_imp]
        refine ⟨fun h_in j i _ hij ↦ hij ▸ (h_dite i).symm ▸ h_in i, fun h_in i ↦ ?_⟩
        have h1 := h_in (idx i) i (Finset.mem_univ i) rfl
        rwa [h_dite i] at h1
      rw [hpre_pi, ← hP_grid, Measure.infinitePi_pi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1)]
      · rw [Finset.prod_image hidx_inj.injOn]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [h_dite i]
      · intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        rw [h_dite i]; exact hs i
    have h_rew : (fun ξ_grid ↦ Φ' (fun i : Fin (T + 1) ↦ (realizePath (h_seq, ξ_grid) i.1).1)
        (fun i : Fin (T + 1) ↦ (realizePath (h_seq, ξ_grid) i.1).2)) =
        fun ξ_grid ↦ Φ' (proj ξ_grid) (pref h_seq) := rfl
    rw [h_rew, ← integral_map hproj_meas.aemeasurable (hΦ'_meas (pref h_seq)).aestronglyMeasurable,
      hmap_pi]
    exact integral_pi_condRandMeasure_true hXi hq (pref h_seq)
      (fun xi ↦ Φ' xi (pref h_seq)) (hΦ'_meas (pref h_seq)) ⟨max B 0, fun xi ↦ hB xi (pref h_seq)⟩
  simp_rw [h_fib]
  let G : (Fin (T + 1) → H) → ℝ := fun eta ↦
    ∫ xi, (∏ t : Fin (T + 1), q (eta t) (xi t)) * Φ' xi eta
      ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)
  have _ : IsFiniteMeasure (P_H.map pref) := inferInstance
  have _ : MeasurableSingletonClass (Fin (T + 1) → H) := inferInstance
  rw [← integral_map hpref_meas.aemeasurable (Measurable.of_discrete (f := G)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun eta _ ↦ ?_
  rw [← hP_H, markovChainLaw_prefix_real_eq hw eta_init T eta, smul_eq_mul]

end FiniteHorizonHelpers

end Papers.arxiv_2602_22047
