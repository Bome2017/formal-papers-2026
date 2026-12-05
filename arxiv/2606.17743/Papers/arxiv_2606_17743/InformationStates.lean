module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Stelios Louka,
   Photios A. Stavrou, "Information-Theoretic Meta Dynamic Programming for Signalling and
   Control of POMDPs", arXiv:2606.17743 (v1), https://arxiv.org/abs/2606.17743. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17743.Defs

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information States, Meta-Belief Filtering, and Equivalent Payoff and Cost

This module formalizes Section III (Steps #1–#3) of arXiv:2606.17743v1 in Lean with standard
axioms:
- **Step #1 (First-Order Information State Recursion)**: belief observation kernel `beliefObsPMF`,
  unnormalized and normalized first-order Bayes operators `unnormBeliefOp` and `beliefUpdateOp`,
  recursive belief state `beliefState`, marginal observation likelihood `envObsLikelihood`, and
  strategy-independence and Markov transition of the first-order posterior
  (`posteriorState_eq_beliefState`, `obsCondProb_given_act_eq_beliefObsPMF`,
  `beliefState_markov_transition`).
- **Step #2 (A Posteriori Distributions on the Space of A Posteriori Distributions)**:
  belief-observation strategies `BeliefObsStrategy`, meta-observation kernel `metaObsPMF`,
  unnormalized and normalized meta-filtering operators `unnormMetaBeliefOp` and
  `metaBeliefUpdateOp`, recursive meta-belief state `metaBeliefState`, strategy projection
  `RandStrategy.toBeliefObsStrategy`, and the meta-belief posterior and observation marginal
  characterizations (`posteriorBelief_eq_metaBeliefState`, `obsCondProb_eq_metaObsPMF`).
- **Step #3 (Equivalent Payoff, Average Cost, and Capacity)**: equivalence of step and horizon
  directed information under projection to belief-observation strategies, explicit log-ratio
  representation (`directedInfoStep_eq_sum_log_ratio`), equivalent expected total and average cost
  formulas, and equivalence of finite-horizon information-theoretic control-coding capacity
  (`infoCCCapacityFinite_eq_infoCCCapacityBeliefObs`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2606_17743

/-! ## Private Pushforward and Marginal Helpers -/

section MarginalHelpers
variable {Ω α β γ : Type*}
/-- Construct a `PMF` from a function with `HasSum f 1`. -/
def mkPMF (f : α → ℝ≥0∞) (hf : HasSum f 1) : PMF α := ⟨f, hf⟩
@[simp] lemma mkPMF_apply (f : α → ℝ≥0∞) (hf : HasSum f 1) (a : α) : mkPMF f hf a = f a := rfl
private lemma pmf_sum_coe [Fintype α] (p : PMF α) : (∑ a : α, p a) = 1 := by
  rw [← p.tsum_coe, tsum_fintype]
private lemma ennreal_tsum_finsetSum (s : Finset β) (f : β → α → ℝ≥0∞) :
    (∑' a : α, ∑ b ∈ s, f b a) = ∑ b ∈ s, ∑' a : α, f b a :=
  Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
private lemma pmf_map_equiv_apply {E₁ E₂ : Type*} (p : PMF E₁) (e : E₁ ≃ E₂) (y : E₂) :
    p.map e y = p (e.symm y) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp
  · intro x hx; have hne : y ≠ e x := fun h ↦ hx (by rw [h, e.symm_apply_apply]); simp [hne]
private lemma pmf_map_congr_apply {E₁ E₂ : Type*} (μ : PMF Ω) {u : Ω → E₁} (v : Ω → E₂)
    (x : E₁) (y : E₂) (h : ∀ ω, x = u ω ↔ y = v ω) : μ.map u x = μ.map v y := by
  classical
  rw [PMF.map_apply, PMF.map_apply]; exact tsum_congr fun ω ↦ if_congr (h ω) rfl rfl
private lemma pmf_map_dep_fst [Fintype α] [DecidableEq γ] (μ : PMF Ω) (f : Ω → α) (g : Ω → β)
    (k : α → β → γ) (c : γ) (b : β) : (μ.map (fun ω ↦ (k (f ω) (g ω), g ω))) (c, b) =
      ∑ a : α, if c = k a b then (μ.map (fun ω ↦ (f ω, g ω))) (a, b) else 0 := by
  set ν := μ.map (fun ω ↦ (f ω, g ω))
  have hcomp : μ.map (fun ω ↦ (k (f ω) (g ω), g ω)) =
      ν.map (fun p : α × β ↦ (k p.1 p.2, p.2)) := by rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_prod', tsum_fintype]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [tsum_eq_single b]
  · simp [Prod.mk.injEq]
  · intro b' hb'; simp [Prod.mk.injEq, Ne.symm hb']
private lemma pmf_map_snd_of_prod [Fintype α] (μ : PMF Ω) (f : Ω → α) (g : Ω → β) (b : β) :
    (μ.map g) b = ∑ a : α, (μ.map (fun ω ↦ (f ω, g ω))) (a, b) := by
  have hcomp : μ.map g = (μ.map (fun ω ↦ (f ω, g ω))).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_snd_apply, tsum_fintype]
private lemma pmf_map_snd_of_prod_tsum (μ : PMF Ω) (f : Ω → α) (g : Ω → β) (b : β) :
    (μ.map g) b = ∑' a : α, (μ.map (fun ω ↦ (f ω, g ω))) (a, b) := by
  have hcomp : μ.map g = (μ.map (fun ω ↦ (f ω, g ω))).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_snd_apply]
private lemma pmf_map_fst_of_prod [Fintype β] (μ : PMF Ω) (f : Ω → α) (g : Ω → β) (a : α) :
    (μ.map f) a = ∑ b : β, (μ.map (fun ω ↦ (f ω, g ω))) (a, b) := by
  have hcomp : μ.map f = (μ.map (fun ω ↦ (f ω, g ω))).map Prod.fst := by rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_fst_apply, tsum_fintype]
private lemma sum_pmf_toReal_mul_comp [Fintype Ω] [Fintype α] (μ : PMF Ω) (f : Ω → α)
    (g : α → ℝ) : (∑ ω : Ω, (μ ω).toReal * g (f ω)) = ∑ a : α, (μ.map f a).toReal * g a := by
  classical
  have hmap : ∀ a : α, (μ.map f a).toReal =
      ∑ ω : Ω, if a = f ω then (μ ω).toReal else 0 := fun a ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun ω _ ↦ by
      by_cases h : a = f ω <;> simp [h, μ.apply_ne_top]]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : a = f ω <;> simp [h]
  simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ by simp
end MarginalHelpers

/-! ## Section III, Step #1: Recursion of the First-Order A Posteriori Distribution -/

section FirstOrderBelief

variable {X A Y : Type*}

/-- Belief observation distribution $\mathbf{P}_t(dy_t \mid a_t, \xi_t) = \int_{\mathbb{X}_t}
Q_t(dy_t \mid x_t, a_t)\,\xi_t(dx_t)$. -/
def beliefObsPMF (M : POMDP X A Y) (t : ℕ) (a_t : A) (ξ : PMF X) : PMF Y :=
  ξ.bind fun x_t ↦ M.obsKernel t x_t a_t
/-- Definitional unfolding of `beliefObsPMF`. -/
lemma beliefObsPMF_def (M : POMDP X A Y) (t : ℕ) (a_t : A) (ξ : PMF X) :
    beliefObsPMF M t a_t ξ = ξ.bind fun x_t ↦ M.obsKernel t x_t a_t := rfl
/-- Finite-sum formula for `beliefObsPMF M t a_t ξ y_t`. -/
@[simp, grind =] theorem beliefObsPMF_apply [Fintype X] (M : POMDP X A Y) (t : ℕ)
    (a_t : A) (ξ : PMF X) (y_t : Y) :
    beliefObsPMF M t a_t ξ y_t = ∑ x_t : X, ξ x_t * M.obsKernel t x_t a_t y_t := by
  rw [beliefObsPMF, PMF.bind_apply, tsum_fintype]
/-- Real-valued evaluation of `beliefObsPMF M t a_t ξ y_t`. -/
theorem toReal_beliefObsPMF_apply [Fintype X] (M : POMDP X A Y) (t : ℕ)
    (a_t : A) (ξ : PMF X) (y_t : Y) : (beliefObsPMF M t a_t ξ y_t).toReal =
      ∑ x_t : X, (ξ x_t).toReal * (M.obsKernel t x_t a_t y_t).toReal := by
  rw [beliefObsPMF_apply, ENNReal.toReal_sum fun x_t _ ↦
    ENNReal.mul_ne_top (ξ.apply_ne_top x_t) ((M.obsKernel t x_t a_t).apply_ne_top y_t)]
  exact Finset.sum_congr rfl fun x_t _ ↦ ENNReal.toReal_mul
/-- Unnormalized first-order Bayes operator $\mathbf{T}_{t+1}^{\mathrm{un}}(y_t, a_t,
\xi)(x_{t+1}) = \sum_{x_t} S_{t+1}(x_{t+1} \mid x_t, a_t)\,Q_t(y_t \mid x_t, a_t)\,\xi(x_t)$. -/
def unnormBeliefOp [Fintype X] (M : POMDP X A Y) (t : ℕ) (y_t : Y) (a_t : A)
    (ξ : PMF X) (x_next : X) : ℝ≥0∞ :=
  ∑ x_t : X, M.transKernel t x_t a_t x_next * M.obsKernel t x_t a_t y_t * ξ x_t
/-- Definitional unfolding of `unnormBeliefOp`. -/
lemma unnormBeliefOp_def [Fintype X] (M : POMDP X A Y) (t : ℕ) (y_t : Y) (a_t : A)
    (ξ : PMF X) (x_next : X) : unnormBeliefOp M t y_t a_t ξ x_next =
      ∑ x_t : X, M.transKernel t x_t a_t x_next * M.obsKernel t x_t a_t y_t * ξ x_t := rfl
/-- The total mass of `unnormBeliefOp M t y_t a_t ξ` over $x_{t+1} \in X$ equals `beliefObsPMF M t
a_t ξ y_t`. -/
@[simp] theorem sum_unnormBeliefOp [Fintype X] (M : POMDP X A Y) (t : ℕ) (y_t : Y)
    (a_t : A) (ξ : PMF X) :
    (∑ x_next : X, unnormBeliefOp M t y_t a_t ξ x_next) = beliefObsPMF M t a_t ξ y_t := by
  unfold unnormBeliefOp; rw [Finset.sum_comm, beliefObsPMF_apply]
  refine Finset.sum_congr rfl fun x_t _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.sum_mul]; rw [pmf_sum_coe, one_mul, mul_comm]
theorem unnormBeliefOp_eq_zero_of_beliefObsPMF_eq_zero [Fintype X] {M : POMDP X A Y} {t : ℕ}
    {y_t : Y} {a_t : A} {ξ : PMF X} (h : beliefObsPMF M t a_t ξ y_t = 0) (x_next : X) :
    unnormBeliefOp M t y_t a_t ξ x_next = 0 := by
  have hsum : ∑ x' : X, unnormBeliefOp M t y_t a_t ξ x' = 0 := by rw [sum_unnormBeliefOp, h]
  exact Finset.sum_eq_zero_iff.1 hsum x_next (Finset.mem_univ x_next)
/-- Normalized first-order Bayes belief update operator $\mathbf{T}_{t+1}(y_t, a_t, \xi)$. -/
def beliefUpdateOp [Fintype X] (M : POMDP X A Y) (t : ℕ) (y_t : Y) (a_t : A) (ξ : PMF X) : PMF X :=
  let _ := Classical.propDecidable (beliefObsPMF M t a_t ξ y_t ≠ 0)
  if h : beliefObsPMF M t a_t ξ y_t ≠ 0 then PMF.ofFintype
      (fun x_next ↦ unnormBeliefOp M t y_t a_t ξ x_next / beliefObsPMF M t a_t ξ y_t) (by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_unnormBeliefOp]
        exact ENNReal.mul_inv_cancel h ((beliefObsPMF M t a_t ξ).apply_ne_top y_t))
  else ξ
/-- Ratio formula for `beliefUpdateOp` when `beliefObsPMF M t a_t ξ y_t ≠ 0`. -/
theorem beliefUpdateOp_apply_of_ne_zero [Fintype X] {M : POMDP X A Y} {t : ℕ}
    {y_t : Y} {a_t : A} {ξ : PMF X} (h : beliefObsPMF M t a_t ξ y_t ≠ 0) (x_next : X) :
    beliefUpdateOp M t y_t a_t ξ x_next =
      unnormBeliefOp M t y_t a_t ξ x_next / beliefObsPMF M t a_t ξ y_t := by
  dsimp only [beliefUpdateOp]; rw [dite_eq_left h, PMF.ofFintype_apply]
/-- Real-valued Bayes ratio formula for `beliefUpdateOp` when `beliefObsPMF M t a_t ξ y_t ≠ 0`. -/
theorem toReal_beliefUpdateOp_apply_of_ne_zero [Fintype X] {M : POMDP X A Y} {t : ℕ}
    {y_t : Y} {a_t : A} {ξ : PMF X} (h : beliefObsPMF M t a_t ξ y_t ≠ 0) (x_next : X) :
    (beliefUpdateOp M t y_t a_t ξ x_next).toReal =
      (unnormBeliefOp M t y_t a_t ξ x_next).toReal / (beliefObsPMF M t a_t ξ y_t).toReal := by
  rw [beliefUpdateOp_apply_of_ne_zero h, ENNReal.toReal_div]
/-- Fallback value of `beliefUpdateOp` when `beliefObsPMF M t a_t ξ y_t = 0`. -/
@[simp] theorem beliefUpdateOp_of_eq_zero [Fintype X] {M : POMDP X A Y} {t : ℕ}
    {y_t : Y} {a_t : A} {ξ : PMF X} (h : beliefObsPMF M t a_t ξ y_t = 0) :
    beliefUpdateOp M t y_t a_t ξ = ξ := by
  dsimp only [beliefUpdateOp]; exact dite_eq_right (not_not.2 h)
/-- **Unconditional first-order Bayes product identity**: $\mathbf{P}_t(y_t \mid a_t,
\xi)\,\mathbf{T}_{t+1}(y_t, a_t, \xi)(x_{t+1}) = \mathbf{T}_{t+1}^{\mathrm{un}}(y_t, a_t,
\xi)(x_{t+1})$ for all $(y_t, a_t, \xi, x_{t+1})$. -/
theorem beliefObsPMF_mul_beliefUpdateOp [Fintype X] (M : POMDP X A Y) (t : ℕ)
    (y_t : Y) (a_t : A) (ξ : PMF X) (x_next : X) :
    beliefObsPMF M t a_t ξ y_t * beliefUpdateOp M t y_t a_t ξ x_next =
      unnormBeliefOp M t y_t a_t ξ x_next := by
  by_cases h : beliefObsPMF M t a_t ξ y_t = 0
  · rw [h, zero_mul, unnormBeliefOp_eq_zero_of_beliefObsPMF_eq_zero h]
  · rw [beliefUpdateOp_apply_of_ne_zero h, mul_comm,
      ENNReal.div_mul_cancel h ((beliefObsPMF M t a_t ξ).apply_ne_top y_t)]
/-- Recursive first-order a posteriori belief state $\xi_t[a^{t-1}, y^{t-1}] \in \mathrm{PMF}\,X$
associated with action-observation history prefix $(a^{k-1}, y^{k-1})$. -/
def beliefState [Fintype X] (M : POMDP X A Y) : ∀ (k : ℕ), (Fin k → A) → (Fin k → Y) → PMF X
  | 0, _, _ => M.initLaw
  | k + 1, a, y => beliefUpdateOp M k (y (Fin.last k)) (a (Fin.last k))
      (beliefState M k (Fin.init a) (Fin.init y))
/-- Initial belief state $\xi_1 = \mathbf{P}_{X_1}$ at $k = 0$. -/
@[simp, grind =] theorem beliefState_zero [Fintype X] (M : POMDP X A Y)
    (a : Fin 0 → A) (y : Fin 0 → Y) : beliefState M 0 a y = M.initLaw := rfl
/-- One-step recursion $\xi_{k+1}[a^k, y^k] = \mathbf{T}_{k+1}(y_k, a_k, \xi_k[a^{k-1},
y^{k-1}])$. -/
@[simp, grind =] theorem beliefState_succ [Fintype X] (M : POMDP X A Y) (k : ℕ)
    (a : Fin (k + 1) → A) (y : Fin (k + 1) → Y) : beliefState M (k + 1) a y =
      beliefUpdateOp M k (y (Fin.last k)) (a (Fin.last k))
        (beliefState M k (Fin.init a) (Fin.init y)) := rfl
/-- Strategy-independent marginal environment observation likelihood $\sum_{x^k \in X^k}
\mathrm{envLikelihood}\,M\,k\,x^k\,a^k\,y^k$. -/
def envObsLikelihood [Fintype X] (M : POMDP X A Y) (k : ℕ)
    (a : Fin k → A) (y : Fin k → Y) : ℝ≥0∞ :=
  ∑ x : Fin k → X, envLikelihood M k x a y
/-- Definitional unfolding of `envObsLikelihood`. -/
lemma envObsLikelihood_def [Fintype X] (M : POMDP X A Y) (k : ℕ) (a : Fin k → A) (y : Fin k → Y) :
    envObsLikelihood M k a y = ∑ x : Fin k → X, envLikelihood M k x a y := rfl
/-- At horizon $0$, `envObsLikelihood` equals $1$. -/
@[simp] theorem envObsLikelihood_zero [Fintype X] (M : POMDP X A Y)
    (a : Fin 0 → A) (y : Fin 0 → Y) : envObsLikelihood M 0 a y = 1 := by simp [envObsLikelihood]
private lemma sum_pi_fin_succ_apply [Fintype X] {k : ℕ} (f : (Fin (k + 1) → X) → ℝ≥0∞) :
    (∑ x : Fin (k + 1) → X, f x) =
      ∑ x_last : X, ∑ x_init : Fin k → X, f (Fin.snoc x_init x_last) := by
  let e : X × (Fin k → X) ≃ (Fin (k + 1) → X) := Fin.snocEquiv fun _ ↦ X
  rw [← e.sum_comp, Fintype.sum_prod_type]; rfl
/-- **Fundamental filtering factorization of `envLikelihoodWithNext`** and one-step recursion for
`envObsLikelihood`. -/
theorem sum_envLikelihoodWithNext_eq_and_envObsLikelihood_succ [Fintype X] (M : POMDP X A Y) :
    ∀ (k : ℕ), (∀ (a : Fin k → A) (y : Fin k → Y) (x_next : X),
        (∑ x : Fin k → X, envLikelihoodWithNext M k x a y x_next) =
          envObsLikelihood M k a y * beliefState M k a y x_next) ∧
      (∀ (a : Fin (k + 1) → A) (y : Fin (k + 1) → Y), envObsLikelihood M (k + 1) a y =
          envObsLikelihood M k (Fin.init a) (Fin.init y) * beliefObsPMF M k (a (Fin.last k))
              (beliefState M k (Fin.init a) (Fin.init y)) (y (Fin.last k))) := by
  intro k; induction k with
  | zero =>
    have h0 : ∀ (a : Fin 0 → A) (y : Fin 0 → Y) (x_next : X),
        (∑ x : Fin 0 → X, envLikelihoodWithNext M 0 x a y x_next) =
          envObsLikelihood M 0 a y * beliefState M 0 a y x_next := fun a y x_next ↦ by
      simp
    refine ⟨h0, fun a y ↦ ?_⟩
    rw [envObsLikelihood, sum_pi_fin_succ_apply]
    simp_rw [envLikelihood_succ, Fin.init_snoc, Fin.snoc_last, ← Finset.sum_mul,
      h0 (Fin.init a) (Fin.init y), envObsLikelihood_zero, one_mul, beliefState_zero,
      ← beliefObsPMF_apply]
  | succ m ih =>
    have hsucc : ∀ (a : Fin (m + 1) → A) (y : Fin (m + 1) → Y) (x_next : X),
        (∑ x : Fin (m + 1) → X, envLikelihoodWithNext M (m + 1) x a y x_next) =
          envObsLikelihood M (m + 1) a y * beliefState M (m + 1) a y x_next := by
      intro a y x_next; rw [sum_pi_fin_succ_apply]
      have hinner : ∀ x_last : X, (∑ x_init : Fin m → X,
              envLikelihoodWithNext M (m + 1) (Fin.snoc x_init x_last) a y x_next) =
            envObsLikelihood M m (Fin.init a) (Fin.init y) *
              (M.transKernel m x_last (a (Fin.last m)) x_next *
                M.obsKernel m x_last (a (Fin.last m)) (y (Fin.last m)) *
                beliefState M m (Fin.init a) (Fin.init y) x_last) := fun x_last ↦ by
        simp_rw [envLikelihoodWithNext_succ, Fin.init_snoc, Fin.snoc_last, ← Finset.sum_mul,
          ih.1 (Fin.init a) (Fin.init y) x_last]; ring
      simp_rw [hinner, ← Finset.mul_sum]
      rw [← unnormBeliefOp_def, ← beliefObsPMF_mul_beliefUpdateOp, ← mul_assoc, ← ih.2 a y,
        beliefState_succ]
    refine ⟨hsucc, fun a y ↦ ?_⟩
    rw [envObsLikelihood, sum_pi_fin_succ_apply]
    simp_rw [envLikelihood_succ, Fin.init_snoc, Fin.snoc_last, ← Finset.sum_mul,
      hsucc (Fin.init a) (Fin.init y), mul_assoc, ← Finset.mul_sum, ← beliefObsPMF_apply]
/-- Sum of `envLikelihoodWithNext` over prefix state trajectories $x^k \in X^k$. -/
theorem sum_envLikelihoodWithNext_eq [Fintype X] (M : POMDP X A Y) (k : ℕ)
    (a : Fin k → A) (y : Fin k → Y) (x_next : X) :
    (∑ x : Fin k → X, envLikelihoodWithNext M k x a y x_next) =
      envObsLikelihood M k a y * beliefState M k a y x_next :=
  (sum_envLikelihoodWithNext_eq_and_envObsLikelihood_succ M k).1 a y x_next
/-- One-step product recursion for `envObsLikelihood`. -/
theorem envObsLikelihood_succ [Fintype X] (M : POMDP X A Y) (k : ℕ)
    (a : Fin (k + 1) → A) (y : Fin (k + 1) → Y) : envObsLikelihood M (k + 1) a y =
      envObsLikelihood M k (Fin.init a) (Fin.init y) * beliefObsPMF M k (a (Fin.last k))
          (beliefState M k (Fin.init a) (Fin.init y)) (y (Fin.last k)) :=
  (sum_envLikelihoodWithNext_eq_and_envObsLikelihood_succ M k).2 a y
/-- Action-observation marginal of `trajPMF` factors into `strategyWeight` and `envObsLikelihood`.
-/
theorem trajPMF_map_snd_apply [Fintype X] (M : POMDP X A Y) (n : ℕ)
    (P : RandStrategy A Y n) (a : Fin n → A) (y : Fin n → Y) :
    (trajPMF M n P).map Prod.snd (a, y) = strategyWeight P a y * envObsLikelihood M n a y := by
  rw [PMF.map_snd_apply, tsum_fintype]
  simp_rw [trajPMF_apply, ← Finset.mul_sum, ← envObsLikelihood_def]
/-- Prefix action-observation marginal `(A^{t-1}, Y^{t-1})` under `trajPMF M n P`. -/
theorem trajPMF_map_histBefore_apply [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) :
    (trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf) =
      strategyWeight (prefixRandStrategy t.2.le P) a_bf y_bf *
        envObsLikelihood M t.1 a_bf y_bf := by
  have hcomp : (trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) =
      ((trajPMF M n P).map (takePrefixTraj t.1 t.2.le)).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, trajPMF_map_takePrefixTraj, trajPMF_map_snd_apply]
/-- Joint distribution of `(X_t, A_t, Y_t, A^{t-1}, Y^{t-1})` at step `t` under `trajPMF M n P`.
-/
theorem trajPMF_map_step_full_apply [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (x_t : X) (a_t : A) (y_t : Y)
    (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) : (trajPMF M n P).map
        (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (x_t, a_t, y_t, a_bf, y_bf) =
      (trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf) *
        beliefState M t.1 a_bf y_bf x_t * P t a_bf y_bf a_t * M.obsKernel t.1 x_t a_t y_t := by
  have hcomp : (trajPMF M n P).map
        (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t, histBefore t ω.2.1, histBefore t ω.2.2)) =
      ((trajPMF M n P).map (takePrefixTraj (t.1 + 1) t.2)).map (fun ω : Traj X A Y (t.1 + 1) ↦
          (ω.1 (Fin.last t.1), ω.2.1 (Fin.last t.1), ω.2.2 (Fin.last t.1),
            Fin.init ω.2.1, Fin.init ω.2.2)) := by rw [PMF.map_comp]; rfl
  rw [hcomp, trajPMF_map_takePrefixTraj]
  let P' := prefixRandStrategy t.2 P
  let e : (Fin t.1 → X) × X × A × Y × (Fin t.1 → A) × (Fin t.1 → Y) ≃ Traj X A Y (t.1 + 1) :=
    { toFun := fun q ↦ (Fin.snoc q.1 q.2.1, Fin.snoc q.2.2.2.2.1 q.2.2.1,
        Fin.snoc q.2.2.2.2.2 q.2.2.2.1)
      invFun := fun ω ↦ (Fin.init ω.1, ω.1 (Fin.last t.1), ω.2.1 (Fin.last t.1),
        ω.2.2 (Fin.last t.1), Fin.init ω.2.1, Fin.init ω.2.2)
      left_inv := fun q ↦ by rcases q with ⟨x_bf, x_c, a_c, y_c, a_b, y_b⟩; simp
      right_inv := fun ω ↦ by rcases ω with ⟨x, a, y⟩; simp }
  have hmap : (trajPMF M (t.1 + 1) P').map (fun ω : Traj X A Y (t.1 + 1) ↦
          (ω.1 (Fin.last t.1), ω.2.1 (Fin.last t.1), ω.2.2 (Fin.last t.1),
            Fin.init ω.2.1, Fin.init ω.2.2)) =
      ((trajPMF M (t.1 + 1) P').map e.symm).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [hmap, PMF.map_snd_apply, tsum_fintype]
  have hterm : ∀ x_bf : Fin t.1 → X,
      (trajPMF M (t.1 + 1) P').map e.symm (x_bf, x_t, a_t, y_t, a_bf, y_bf) =
        strategyWeight (prefixRandStrategy t.2.le P) a_bf y_bf *
          envLikelihoodWithNext M t.1 x_bf a_bf y_bf x_t *
          P t a_bf y_bf a_t * M.obsKernel t.1 x_t a_t y_t := fun x_bf ↦ by
    rw [pmf_map_equiv_apply, Equiv.symm_symm]
    change trajPMF M (t.1 + 1) P' (Fin.snoc x_bf x_t, Fin.snoc a_bf a_t, Fin.snoc y_bf y_t) = _
    rw [trajPMF_apply, strategyWeight_succ, envLikelihood_succ]
    simp only [Fin.init_snoc, Fin.snoc_last]
    change strategyWeight (prefixRandStrategy t.2.le P) a_bf y_bf * P t a_bf y_bf a_t * _ = _; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_envLikelihoodWithNext_eq,
    trajPMF_map_histBefore_apply]; ring
/-- Joint distribution of `(X_t, A_t, A^{t-1}, Y^{t-1})` at step `t` under `trajPMF M n P`. -/
theorem trajPMF_map_state_act_histBefore_apply [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (x_t : X) (a_t : A)
    (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) : (trajPMF M n P).map
        (fun ω ↦ (ω.1 t, ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (x_t, a_t, a_bf, y_bf) =
      (trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf) *
        beliefState M t.1 a_bf y_bf x_t * P t a_bf y_bf a_t := by
  rw [pmf_map_snd_of_prod_tsum (trajPMF M n P) (fun ω ↦ ω.2.2 t)
    (fun ω ↦ (ω.1 t, ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (x_t, a_t, a_bf, y_bf)]
  have hterm : ∀ y_t : Y, (trajPMF M n P).map
        (fun ω ↦ (ω.2.2 t, ω.1 t, ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (y_t, x_t, a_t, a_bf, y_bf) =
      ((trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf) *
        beliefState M t.1 a_bf y_bf x_t * P t a_bf y_bf a_t) *
        M.obsKernel t.1 x_t a_t y_t := fun y_t ↦ by
    rw [pmf_map_congr_apply (trajPMF M n P)
      (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t, histBefore t ω.2.1, histBefore t ω.2.2))
      (y_t, x_t, a_t, a_bf, y_bf) (x_t, a_t, y_t, a_bf, y_bf)
      (fun ω ↦ by simp only [Prod.mk.injEq]; tauto)]
    exact trajPMF_map_step_full_apply M P t x_t a_t y_t a_bf y_bf
  simp_rw [hterm, ENNReal.tsum_mul_left, (M.obsKernel t.1 x_t a_t).tsum_coe, mul_one]
/-- Joint distribution of `(A_t, A^{t-1}, Y^{t-1})` at step `t` under `trajPMF M n P`. -/
theorem trajPMF_map_act_histBefore_apply [Finite X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (a_t : A) (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) :
    (trajPMF M n P).map
        (fun ω ↦ (ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (a_t, a_bf, y_bf) =
      (trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf) *
        P t a_bf y_bf a_t := by
  let _ := Fintype.ofFinite X
  rw [pmf_map_snd_of_prod (trajPMF M n P) (fun ω ↦ ω.1 t)
    (fun ω ↦ (ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (a_t, a_bf, y_bf)]
  simp_rw [trajPMF_map_state_act_histBefore_apply, ← Finset.sum_mul, ← Finset.mul_sum,
    pmf_sum_coe, mul_one]
/-- Joint distribution of `(A^t, Y^{t-1})` at step `t` under `trajPMF M n P`. -/
theorem trajPMF_map_histThrough_act_histBefore_obs_apply [Finite X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (a_th : Fin (t.1 + 1) → A) (y_bf : Fin t.1 → Y) :
    (trajPMF M n P).map (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf) =
      (trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2))
          (Fin.init a_th, y_bf) * P t (Fin.init a_th) y_bf (a_th (Fin.last t.1)) := by
  rw [pmf_map_congr_apply (trajPMF M n P)
    (fun ω ↦ (ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
    (a_th, y_bf) (a_th (Fin.last t.1), Fin.init a_th, y_bf) (fun ω ↦ by
      simp only [Prod.mk.injEq]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [h1]; rfl, by rw [h1, init_histThrough], h2⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by rw [← Fin.snoc_init_self a_th, h1, h2, ← histThrough_eq_snoc], h3⟩⟩)]
  exact trajPMF_map_act_histBefore_apply M P t (a_th (Fin.last t.1)) (Fin.init a_th) y_bf
/-- **First-order posterior recursion and strategy independence (Part 1, product form)**: Under
any randomized strategy $P$, the joint probability of $(X_t = x_t, A^{t-1} = a_{\mathrm{bf}},
Y^{t-1} = y_{\mathrm{bf}})$ factors as $\mathbf{P}^P(A^{t-1} = a_{\mathrm{bf}}, Y^{t-1} =
y_{\mathrm{bf}})\,\xi_t[a_{\mathrm{bf}}, y_{\mathrm{bf}}](x_t)$. -/
theorem posteriorState_mul_eq_beliefState [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) (x_t : X) :
    (trajPMF M n P).map
        (fun ω ↦ (ω.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (x_t, a_bf, y_bf) =
      (trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf) *
        beliefState M t.1 a_bf y_bf x_t := by
  rw [pmf_map_snd_of_prod_tsum (trajPMF M n P) (fun ω ↦ ω.2.1 t)
    (fun ω ↦ (ω.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (x_t, a_bf, y_bf)]
  have hterm : ∀ a_t : A, (trajPMF M n P).map
        (fun ω ↦ (ω.2.1 t, ω.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (a_t, x_t, a_bf, y_bf) =
      ((trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf) *
        beliefState M t.1 a_bf y_bf x_t) * P t a_bf y_bf a_t := fun a_t ↦ by
    rw [pmf_map_congr_apply (trajPMF M n P)
      (fun ω ↦ (ω.1 t, ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
      (a_t, x_t, a_bf, y_bf) (x_t, a_t, a_bf, y_bf) (fun ω ↦ by simp only [Prod.mk.injEq]; tauto)]
    exact trajPMF_map_state_act_histBefore_apply M P t x_t a_t a_bf y_bf
  simp_rw [hterm, ENNReal.tsum_mul_left, (P t a_bf y_bf).tsum_coe, mul_one]
/-- **First-order posterior recursion and strategy independence (Part 1, conditional ratio
form)**: When $\mathbf{P}^P(A^{t-1} = a_{\mathrm{bf}}, Y^{t-1} = y_{\mathrm{bf}}) \neq 0$, the
conditional probability $\mathbf{P}^P(X_t = x_t \mid A^{t-1} = a_{\mathrm{bf}}, Y^{t-1} =
y_{\mathrm{bf}})$ equals $\xi_t[a_{\mathrm{bf}}, y_{\mathrm{bf}}](x_t)$, independent of the
strategy $P$. -/
theorem posteriorState_eq_beliefState [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) (x_t : X)
    (h : (trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf) ≠ 0) :
    ((trajPMF M n P).map
        (fun ω ↦ (ω.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (x_t, a_bf, y_bf)).toReal /
      ((trajPMF M n P).map
        (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf)).toReal =
      (beliefState M t.1 a_bf y_bf x_t).toReal := by
  have hreal : ((trajPMF M n P).map
      (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨h, PMF.apply_ne_top _ _⟩
  rw [posteriorState_mul_eq_beliefState, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hreal]
/-- Joint distribution of `(Y_t, A_t, A^{t-1}, Y^{t-1})` at step `t` under `trajPMF M n P`. -/
theorem trajPMF_map_obs_act_histBefore_apply [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (y_t : Y) (a_t : A)
    (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) : (trajPMF M n P).map
        (fun ω ↦ (ω.2.2 t, ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (y_t, a_t, a_bf, y_bf) =
      (trajPMF M n P).map (fun ω ↦ (ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
          (a_t, a_bf, y_bf) * beliefObsPMF M t.1 a_t (beliefState M t.1 a_bf y_bf) y_t := by
  rw [pmf_map_snd_of_prod (trajPMF M n P) (fun ω ↦ ω.1 t)
    (fun ω ↦ (ω.2.2 t, ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (y_t, a_t, a_bf, y_bf)]
  have hterm : ∀ x_t : X, (trajPMF M n P).map
        (fun ω ↦ (ω.1 t, ω.2.2 t, ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (x_t, y_t, a_t, a_bf, y_bf) =
      ((trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (a_bf, y_bf) *
        P t a_bf y_bf a_t) *
        (beliefState M t.1 a_bf y_bf x_t * M.obsKernel t.1 x_t a_t y_t) := fun x_t ↦ by
    rw [pmf_map_congr_apply (trajPMF M n P)
      (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t, histBefore t ω.2.1, histBefore t ω.2.2))
      (x_t, y_t, a_t, a_bf, y_bf) (x_t, a_t, y_t, a_bf, y_bf)
      (fun ω ↦ by simp only [Prod.mk.injEq]; tauto), trajPMF_map_step_full_apply]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← beliefObsPMF_apply, ← trajPMF_map_act_histBefore_apply]
/-- **Observation conditional distribution given action-observation history (Part 3, product
form)**: $\mathbf{P}^P(Y_t = y_t, A^t = a^t, Y^{t-1} = y^{t-1}) = \mathbf{P}^P(A^t = a^t, Y^{t-1}
= y^{t-1})\,\mathbf{P}_t(y_t \mid a_t, \xi_t[a^{t-1}, y^{t-1}])$. -/
theorem obsCondProb_given_act_mul_eq_beliefObsPMF [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n)
    (a_th : Fin (t.1 + 1) → A) (y_bf : Fin t.1 → Y) (y_t : Y) : (trajPMF M n P).map
        (fun ω ↦ (ω.2.2 t, histThrough t ω.2.1, histBefore t ω.2.2)) (y_t, a_th, y_bf) =
      (trajPMF M n P).map (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf) *
        beliefObsPMF M t.1 (a_th (Fin.last t.1)) (beliefState M t.1 (Fin.init a_th) y_bf) y_t := by
  rw [pmf_map_congr_apply (trajPMF M n P)
    (fun ω ↦ (ω.2.2 t, ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
    (y_t, a_th, y_bf) (y_t, a_th (Fin.last t.1), Fin.init a_th, y_bf) (fun ω ↦ by
      simp only [Prod.mk.injEq]
      refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, by rw [h1]; rfl, by rw [h1, init_histThrough], h2⟩,
        fun ⟨h0, h1, h2, h3⟩ ↦
          ⟨h0, by rw [← Fin.snoc_init_self a_th, h1, h2, ← histThrough_eq_snoc], h3⟩⟩),
    trajPMF_map_obs_act_histBefore_apply, trajPMF_map_histThrough_act_histBefore_obs_apply,
    trajPMF_map_act_histBefore_apply]
/-- **Observation conditional distribution given action-observation history (Part 3, ratio
form)**: when $\mathbf{P}^P(A^t = a^t, Y^{t-1} = y^{t-1}) \neq 0$, $\mathbf{P}^P(Y_t = y_t \mid
A^t = a^t, Y^{t-1} = y^{t-1}) = \mathbf{P}_t(y_t \mid a_t, \xi_t[a^{t-1}, y^{t-1}])$, independent
of $P$. -/
theorem obsCondProb_given_act_eq_beliefObsPMF [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (a_th : Fin (t.1 + 1) → A) (y_bf : Fin t.1 → Y) (y_t : Y)
    (h : (trajPMF M n P).map (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf) ≠ 0) :
    ((trajPMF M n P).map
        (fun ω ↦ (ω.2.2 t, histThrough t ω.2.1, histBefore t ω.2.2)) (y_t, a_th, y_bf)).toReal /
      ((trajPMF M n P).map
        (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf)).toReal =
      (beliefObsPMF M t.1 (a_th (Fin.last t.1))
        (beliefState M t.1 (Fin.init a_th) y_bf) y_t).toReal := by
  have hreal : ((trajPMF M n P).map
      (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨h, PMF.apply_ne_top _ _⟩
  rw [obsCondProb_given_act_mul_eq_beliefObsPMF, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hreal]
/-- One-step belief transition distribution $\mathbf{P}(\Xi_{t+1} \in \cdot \mid \Xi_t = \xi, A_t
= a_t)$ pushing forward $\mathbf{P}_t(\cdot \mid a_t, \xi)$ along $y_t \mapsto
\mathbf{T}_{t+1}(y_t, a_t, \xi)$. -/
def beliefTransitionPMF [Fintype X] (M : POMDP X A Y) (t : ℕ) (a_t : A) (ξ : PMF X) : PMF (PMF X) :=
  (beliefObsPMF M t a_t ξ).map fun y_t ↦ beliefUpdateOp M t y_t a_t ξ
/-- Definitional unfolding of `beliefTransitionPMF`. -/
lemma beliefTransitionPMF_def [Fintype X] (M : POMDP X A Y) (t : ℕ) (a_t : A) (ξ : PMF X) :
    beliefTransitionPMF M t a_t ξ =
      (beliefObsPMF M t a_t ξ).map fun y_t ↦ beliefUpdateOp M t y_t a_t ξ := rfl
/-- **Markov property of the first-order belief process (Part 2)**: Conditioned on $(A^t = a^t,
Y^{t-1} = y^{t-1})$ (which determines the entire belief-action history $(\Xi^t, A^t)$), the
conditional distribution of $\Xi_{t+1} = \xi_{t+1}[A^t, Y^t]$ equals `beliefTransitionPMF M t.1
(a_th (Fin.last t.1)) (beliefState M t.1 (Fin.init a_th) y_bf)`, depending only on $(\Xi_t, A_t)$
and independent of the strategy $P$. -/
theorem beliefState_markov_transition [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n)
    (a_th : Fin (t.1 + 1) → A) (y_bf : Fin t.1 → Y) (ξ_next : PMF X) : (trajPMF M n P).map
        (fun ω ↦ (beliefState M (t.1 + 1) (histThrough t ω.2.1) (histThrough t ω.2.2),
          histThrough t ω.2.1, histBefore t ω.2.2)) (ξ_next, a_th, y_bf) =
      (trajPMF M n P).map (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf) *
        beliefTransitionPMF M t.1 (a_th (Fin.last t.1))
          (beliefState M t.1 (Fin.init a_th) y_bf) ξ_next := by
  classical
  have hcomp : (trajPMF M n P).map
        (fun ω ↦ (beliefState M (t.1 + 1) (histThrough t ω.2.1) (histThrough t ω.2.2),
          histThrough t ω.2.1, histBefore t ω.2.2)) =
      ((trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histThrough t ω.2.1, histBefore t ω.2.2))).map
        (fun q : Y × (Fin (t.1 + 1) → A) × (Fin t.1 → Y) ↦
          (beliefUpdateOp M t.1 q.1 (q.2.1 (Fin.last t.1))
            (beliefState M t.1 (Fin.init q.2.1) q.2.2), q.2.1, q.2.2)) := by rw [PMF.map_comp]; rfl
  have hrhs : beliefTransitionPMF M t.1 (a_th (Fin.last t.1))
        (beliefState M t.1 (Fin.init a_th) y_bf) ξ_next =
      ∑' y_t : Y, if ξ_next = beliefUpdateOp M t.1 y_t (a_th (Fin.last t.1))
            (beliefState M t.1 (Fin.init a_th) y_bf) then
          beliefObsPMF M t.1 (a_th (Fin.last t.1))
            (beliefState M t.1 (Fin.init a_th) y_bf) y_t else 0 := PMF.map_apply _ _ _
  rw [hrhs, ← ENNReal.tsum_mul_left, hcomp, PMF.map_apply, tsum_prod']
  refine tsum_congr fun y_t ↦ ?_; rw [tsum_eq_single (a_th, y_bf)]
  · dsimp only
    by_cases h : ξ_next = beliefUpdateOp M t.1 y_t (a_th (Fin.last t.1))
        (beliefState M t.1 (Fin.init a_th) y_bf)
    · rw [← h, ite_eq_left rfl, ite_eq_left rfl, obsCondProb_given_act_mul_eq_beliefObsPMF]
    · rw [ite_eq_right (fun h' ↦ h (Prod.ext_iff.1 h').1), ite_eq_right h, mul_zero]
  · intro b' hb'
    exact ite_eq_right fun h ↦ hb' (Prod.ext_iff.1 h).2.symm
end FirstOrderBelief
/-! ## Section III, Step #2: Meta-Belief Recursion on the Space of A Posteriori Distributions -/
section MetaBelief
variable {X A Y : Type*}

/-- Horizon-$n$ belief-observation control strategy $\Pi = \{\Pi_t(\cdot \mid \xi_t,
y^{t-1})\}_{t=1}^n$. -/
abbrev BeliefObsStrategy (X A Y : Type*) (n : ℕ) : Type _ :=
  ∀ t : Fin n, PMF X → (Fin t.1 → Y) → PMF A
/-- Induced randomized control strategy $P^\Pi_t(\cdot \mid a^{t-1}, y^{t-1}) = \Pi_t(\cdot \mid
\xi_t[a^{t-1}, y^{t-1}], y^{t-1})$. -/
def BeliefObsStrategy.toRandStrategy [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (π : BeliefObsStrategy X A Y n) : RandStrategy A Y n :=
  fun t a_bf y_bf ↦ π t (beliefState M t.1 a_bf y_bf) y_bf
/-- Definitional unfolding of `BeliefObsStrategy.toRandStrategy`. -/
lemma BeliefObsStrategy.toRandStrategy_def [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (π : BeliefObsStrategy X A Y n) : BeliefObsStrategy.toRandStrategy M π =
      fun t a_bf y_bf ↦ π t (beliefState M t.1 a_bf y_bf) y_bf := rfl
/-- Pointwise evaluation of `BeliefObsStrategy.toRandStrategy`. -/
@[simp, grind =] lemma BeliefObsStrategy.toRandStrategy_apply [Fintype X] (M : POMDP X A Y)
    {n : ℕ} (π : BeliefObsStrategy X A Y n) (t : Fin n) (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) :
    BeliefObsStrategy.toRandStrategy M π t a_bf y_bf =
      π t (beliefState M t.1 a_bf y_bf) y_bf := rfl
/-- Restrict a horizon-$n$ belief-observation strategy to its prefix of length $k \le n$. -/
def prefixBeliefObsStrategy {k n : ℕ} (hk : k ≤ n)
    (π : BeliefObsStrategy X A Y n) : BeliefObsStrategy X A Y k :=
  fun t ξ y_bf ↦ π ⟨t.1, t.2.trans_le hk⟩ ξ y_bf
/-- Restrict a horizon-$(n+1)$ belief-observation strategy to the first $n$ steps. -/
def initBeliefObsStrategy {n : ℕ}
    (π : BeliefObsStrategy X A Y (n + 1)) : BeliefObsStrategy X A Y n :=
  fun t ξ y_bf ↦ π t.castSucc ξ y_bf
@[simp] lemma prefixBeliefObsStrategy_self {n : ℕ} (π : BeliefObsStrategy X A Y n) :
    prefixBeliefObsStrategy le_rfl π = π := rfl
@[simp] lemma prefixBeliefObsStrategy_initBeliefObsStrategy {k n : ℕ} (hk : k ≤ n)
    (π : BeliefObsStrategy X A Y (n + 1)) : prefixBeliefObsStrategy hk (initBeliefObsStrategy π) =
      prefixBeliefObsStrategy (Nat.le_succ_of_le hk) π := rfl
@[simp] lemma prefixRandStrategy_toRandStrategy [Fintype X] (M : POMDP X A Y) {k n : ℕ}
    (hk : k ≤ n) (π : BeliefObsStrategy X A Y n) :
    prefixRandStrategy hk (BeliefObsStrategy.toRandStrategy M π) =
      BeliefObsStrategy.toRandStrategy M (prefixBeliefObsStrategy hk π) := rfl
@[simp] lemma initRandStrategy_toRandStrategy [Fintype X] (M : POMDP X A Y) {n : ℕ}
    (π : BeliefObsStrategy X A Y (n + 1)) :
    initRandStrategy (BeliefObsStrategy.toRandStrategy M π) =
      BeliefObsStrategy.toRandStrategy M (initBeliefObsStrategy π) := rfl
/-- Meta-belief observation distribution $\mathbf{P}_t^\pi(dy_t \mid y^{t-1}) =
\int_{\mathcal{M}(\mathbb{X}_t)} \int_{\mathbb{A}_t} \mathbf{P}_t(dy_t \mid a_t, \xi_t)\,
\pi_t(da_t \mid \xi_t, y^{t-1})\,\widehat{\xi}_t(d\xi_t)$. -/
def metaObsPMF (M : POMDP X A Y) (t : ℕ) (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) : PMF Y :=
  ξ_hat.bind fun ξ ↦ (K ξ).bind fun a_t ↦ beliefObsPMF M t a_t ξ
/-- Definitional unfolding of `metaObsPMF`. -/
lemma metaObsPMF_def (M : POMDP X A Y) (t : ℕ) (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) :
    metaObsPMF M t K ξ_hat = ξ_hat.bind fun ξ ↦ (K ξ).bind fun a_t ↦ beliefObsPMF M t a_t ξ := rfl
/-- Series expansion of `metaObsPMF M t K ξ_hat y_t` over $\xi \in \mathrm{PMF}\,X$ and $a_t \in
A$. -/
theorem metaObsPMF_apply [Fintype A] (M : POMDP X A Y) (t : ℕ)
    (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) (y_t : Y) : metaObsPMF M t K ξ_hat y_t =
      ∑' ξ : PMF X, ξ_hat ξ * ∑ a_t : A, K ξ a_t * beliefObsPMF M t a_t ξ y_t := by
  rw [metaObsPMF, PMF.bind_apply]; refine tsum_congr fun ξ ↦ ?_; rw [PMF.bind_apply, tsum_fintype]
/-- Expansion of `metaObsPMF` over $\mathcal{M}(\mathbb{X}_t) \times \mathbb{A}_t \times
\mathbb{X}_t$ averaging against $\xi_t(dx_t)$. -/
theorem metaObsPMF_apply_with_state [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ)
    (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) (y_t : Y) : metaObsPMF M t K ξ_hat y_t =
      ∑' ξ : PMF X, ξ_hat ξ *
        ∑ a_t : A, ∑ x_t : X, M.obsKernel t x_t a_t y_t * K ξ a_t * ξ x_t := by
  rw [metaObsPMF_apply]
  refine tsum_congr fun ξ ↦ congrArg (ξ_hat ξ * ·) (Finset.sum_congr rfl fun a_t _ ↦ ?_)
  rw [beliefObsPMF_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun x_t _ ↦ by ring
/-- Unnormalized meta-belief filtering operator $\widehat{\mathbf{T}}_{t+1}^{\mathrm{un}}(y_t, K,
\widehat{\xi})(\xi_{t+1})$. -/
def unnormMetaBeliefOp [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ) (y_t : Y)
    (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) (ξ_next : PMF X) : ℝ≥0∞ :=
  let _ := Classical.propDecidable
  ∑' ξ : PMF X, ξ_hat ξ * ∑ a_t : A, (if beliefUpdateOp M t y_t a_t ξ = ξ_next then 1 else 0) *
      beliefObsPMF M t a_t ξ y_t * K ξ a_t
/-- Definitional unfolding of `unnormMetaBeliefOp`. -/
lemma unnormMetaBeliefOp_def [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ) (y_t : Y)
    (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) (ξ_next : PMF X) : let _ := Classical.propDecidable
    unnormMetaBeliefOp M t y_t K ξ_hat ξ_next =
      ∑' ξ : PMF X, ξ_hat ξ * ∑ a_t : A, (if beliefUpdateOp M t y_t a_t ξ = ξ_next then 1 else 0) *
          beliefObsPMF M t a_t ξ y_t * K ξ a_t := rfl
/-- The total mass of `unnormMetaBeliefOp M t y_t K ξ_hat` over $\xi_{t+1} \in \mathrm{PMF}\,X$
equals `metaObsPMF M t K ξ_hat y_t`. -/
@[simp] theorem tsum_unnormMetaBeliefOp [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ)
    (y_t : Y) (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) :
    (∑' ξ_next : PMF X, unnormMetaBeliefOp M t y_t K ξ_hat ξ_next) =
      metaObsPMF M t K ξ_hat y_t := by
  classical
  have hdef : (fun ξ_next : PMF X ↦ unnormMetaBeliefOp M t y_t K ξ_hat ξ_next) =
      fun ξ_next ↦ ∑' ξ : PMF X, ξ_hat ξ * ∑ a_t : A,
        (if ξ_next = beliefUpdateOp M t y_t a_t ξ then 1 else 0) *
          beliefObsPMF M t a_t ξ y_t * K ξ a_t := by
    funext ξ_next; unfold unnormMetaBeliefOp
    refine tsum_congr fun ξ ↦ congrArg (ξ_hat ξ * ·) (Finset.sum_congr rfl fun a_t _ ↦ ?_)
    by_cases h : beliefUpdateOp M t y_t a_t ξ = ξ_next <;> simp [h, Ne.symm]
  rw [hdef, tsum_comm, metaObsPMF_apply]; refine tsum_congr fun ξ ↦ ?_
  rw [ENNReal.tsum_mul_left, ennreal_tsum_finsetSum]
  congr 1; refine Finset.sum_congr rfl fun a_t _ ↦ ?_
  simp_rw [mul_assoc]; rw [ENNReal.tsum_mul_right, tsum_ite_eq, one_mul, mul_comm]
theorem unnormMetaBeliefOp_eq_zero_of_metaObsPMF_eq_zero [Fintype X] [Fintype A]
    {M : POMDP X A Y} {t : ℕ} {y_t : Y} {K : PMF X → PMF A} {ξ_hat : PMF (PMF X)}
    (h : metaObsPMF M t K ξ_hat y_t = 0) (ξ_next : PMF X) :
    unnormMetaBeliefOp M t y_t K ξ_hat ξ_next = 0 := by
  have hsum : (∑' ξ' : PMF X, unnormMetaBeliefOp M t y_t K ξ_hat ξ') = 0 := by
    rw [tsum_unnormMetaBeliefOp, h]
  exact tsum_eq_zero_iff.1 hsum ξ_next
/-- Normalized meta-belief filtering operator $\widehat{\mathbf{T}}_{t+1}(y_t, K, \widehat{\xi})$.
-/
def metaBeliefUpdateOp [Fintype X] [Fintype A] (M : POMDP X A Y) (t : ℕ) (y_t : Y)
    (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) : PMF (PMF X) :=
  let _ := Classical.propDecidable (metaObsPMF M t K ξ_hat y_t ≠ 0)
  if h : metaObsPMF M t K ξ_hat y_t ≠ 0 then
    mkPMF (fun ξ_next ↦ unnormMetaBeliefOp M t y_t K ξ_hat ξ_next / metaObsPMF M t K ξ_hat y_t) (by
      have hsum : (∑' ξ_next : PMF X,
          unnormMetaBeliefOp M t y_t K ξ_hat ξ_next / metaObsPMF M t K ξ_hat y_t) = 1 := by
        simp_rw [div_eq_mul_inv]; rw [ENNReal.tsum_mul_right, tsum_unnormMetaBeliefOp]
        exact ENNReal.mul_inv_cancel h ((metaObsPMF M t K ξ_hat).apply_ne_top y_t)
      exact hsum ▸ CompleteLattice.summable.hasSum)
  else ξ_hat
/-- Ratio formula for `metaBeliefUpdateOp` when `metaObsPMF M t K ξ_hat y_t ≠ 0`. -/
theorem metaBeliefUpdateOp_apply_of_ne_zero [Fintype X] [Fintype A] {M : POMDP X A Y} {t : ℕ}
    {y_t : Y} {K : PMF X → PMF A} {ξ_hat : PMF (PMF X)}
    (h : metaObsPMF M t K ξ_hat y_t ≠ 0) (ξ_next : PMF X) :
    metaBeliefUpdateOp M t y_t K ξ_hat ξ_next =
      unnormMetaBeliefOp M t y_t K ξ_hat ξ_next / metaObsPMF M t K ξ_hat y_t := by
  dsimp only [metaBeliefUpdateOp]; rw [dite_eq_left h, mkPMF_apply]
/-- Fallback value of `metaBeliefUpdateOp` when `metaObsPMF M t K ξ_hat y_t = 0`. -/
@[simp] theorem metaBeliefUpdateOp_of_eq_zero [Fintype X] [Fintype A] {M : POMDP X A Y} {t : ℕ}
    {y_t : Y} {K : PMF X → PMF A} {ξ_hat : PMF (PMF X)} (h : metaObsPMF M t K ξ_hat y_t = 0) :
    metaBeliefUpdateOp M t y_t K ξ_hat = ξ_hat := by
  dsimp only [metaBeliefUpdateOp]; exact dite_eq_right (not_not.2 h)
/-- **Unconditional meta-belief Bayes product identity**: $\mathbf{P}_t^\pi(y_t \mid
y^{t-1})\,\widehat{\mathbf{T}}_{t+1}(y_t, K, \widehat{\xi})(\xi_{t+1}) =
\widehat{\mathbf{T}}_{t+1}^{\mathrm{un}}(y_t, K, \widehat{\xi})(\xi_{t+1})$. -/
@[simp] theorem metaObsPMF_mul_metaBeliefUpdateOp [Fintype X] [Fintype A] (M : POMDP X A Y)
    (t : ℕ) (y_t : Y) (K : PMF X → PMF A) (ξ_hat : PMF (PMF X)) (ξ_next : PMF X) :
    metaObsPMF M t K ξ_hat y_t * metaBeliefUpdateOp M t y_t K ξ_hat ξ_next =
      unnormMetaBeliefOp M t y_t K ξ_hat ξ_next := by
  by_cases h : metaObsPMF M t K ξ_hat y_t = 0
  · rw [h, zero_mul, unnormMetaBeliefOp_eq_zero_of_metaObsPMF_eq_zero h]
  · rw [metaBeliefUpdateOp_apply_of_ne_zero h, mul_comm,
      ENNReal.div_mul_cancel h ((metaObsPMF M t K ξ_hat).apply_ne_top y_t)]
/-- Recursive meta-belief state $\widehat{\xi}_t^\Pi[y^{t-1}] \in \mathrm{PMF}(\mathrm{PMF}\,X)$
on the space of first-order belief distributions. -/
def metaBeliefState [Fintype X] [Fintype A] (M : POMDP X A Y) :
    ∀ (k : ℕ), BeliefObsStrategy X A Y k → (Fin k → Y) → PMF (PMF X)
  | 0, _, _ => PMF.pure M.initLaw
  | k + 1, π, y => metaBeliefUpdateOp M k (y (Fin.last k)) (fun ξ ↦ π (Fin.last k) ξ (Fin.init y))
      (metaBeliefState M k (initBeliefObsStrategy π) (Fin.init y))
/-- Initial meta-belief state $\widehat{\xi}_1^\Pi = \delta_{\mathbf{P}_{X_1}}$ at $k = 0$. -/
@[simp, grind =] theorem metaBeliefState_zero [Fintype X] [Fintype A] (M : POMDP X A Y)
    (π : BeliefObsStrategy X A Y 0) (y : Fin 0 → Y) :
    metaBeliefState M 0 π y = PMF.pure M.initLaw := rfl
/-- One-step recursion for `metaBeliefState`. -/
@[simp, grind =] theorem metaBeliefState_succ [Fintype X] [Fintype A] (M : POMDP X A Y) (k : ℕ)
    (π : BeliefObsStrategy X A Y (k + 1)) (y : Fin (k + 1) → Y) : metaBeliefState M (k + 1) π y =
      metaBeliefUpdateOp M k (y (Fin.last k)) (fun ξ ↦ π (Fin.last k) ξ (Fin.init y))
        (metaBeliefState M k (initBeliefObsStrategy π) (Fin.init y)) := rfl
/-- Recursive observation prefix marginal likelihood $\mathbf{P}^\Pi(Y^{k-1} = y^{k-1})$
determined solely by a belief-observation strategy $\Pi$. -/
def metaObsLikelihood [Fintype X] [Fintype A] (M : POMDP X A Y) :
    ∀ (k : ℕ), BeliefObsStrategy X A Y k → (Fin k → Y) → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, π, y => metaObsLikelihood M k (initBeliefObsStrategy π) (Fin.init y) *
      metaObsPMF M k (fun ξ ↦ π (Fin.last k) ξ (Fin.init y))
        (metaBeliefState M k (initBeliefObsStrategy π) (Fin.init y)) (y (Fin.last k))
@[simp] theorem metaObsLikelihood_zero [Fintype X] [Fintype A] (M : POMDP X A Y)
    (π : BeliefObsStrategy X A Y 0) (y : Fin 0 → Y) : metaObsLikelihood M 0 π y = 1 := rfl
@[simp] theorem metaObsLikelihood_succ [Fintype X] [Fintype A] (M : POMDP X A Y) (k : ℕ)
    (π : BeliefObsStrategy X A Y (k + 1)) (y : Fin (k + 1) → Y) : metaObsLikelihood M (k + 1) π y =
      metaObsLikelihood M k (initBeliefObsStrategy π) (Fin.init y) *
        metaObsPMF M k (fun ξ ↦ π (Fin.last k) ξ (Fin.init y))
          (metaBeliefState M k (initBeliefObsStrategy π) (Fin.init y)) (y (Fin.last k)) := rfl
/-- Conditional belief-observation strategy $\Pi^P_t(da_t \mid \xi_t, y^{t-1}) = \mathbf{P}^P(A_t
\in da_t \mid \Xi_t = \xi_t, Y^{t-1} = y^{t-1})$ induced by any randomized strategy $P \in
\mathcal{P}_n$. -/
def RandStrategy.toBeliefObsStrategy [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) : BeliefObsStrategy X A Y n :=
  fun t ξ y_bf ↦
    let denom := (trajPMF M n P).map
      (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
        histBefore t ω.2.2)) (ξ, y_bf)
    let _ := Classical.propDecidable (denom ≠ 0)
    if h : denom ≠ 0 then PMF.ofFintype
        (fun a_t ↦ (trajPMF M n P).map
          (fun ω ↦ (ω.2.1 t, beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
            histBefore t ω.2.2)) (a_t, ξ, y_bf) / denom) (by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul,
            ← pmf_map_snd_of_prod (trajPMF M n P) (fun ω ↦ ω.2.1 t)
              (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
                histBefore t ω.2.2)) (ξ, y_bf)]
          exact ENNReal.mul_inv_cancel h (PMF.apply_ne_top _ _))
    else PMF.uniformFintype A
/-- Ratio formula for `RandStrategy.toBeliefObsStrategy M P` when $\mathbf{P}^P(\Xi_t = \xi,
Y^{t-1} = y_{\mathrm{bf}}) \neq 0$. -/
theorem RandStrategy.toBeliefObsStrategy_apply_of_ne_zero [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) (t : Fin n)
    (ξ : PMF X) (y_bf : Fin t.1 → Y) (a_t : A) (h : (trajPMF M n P).map
      (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
        histBefore t ω.2.2)) (ξ, y_bf) ≠ 0) : RandStrategy.toBeliefObsStrategy M P t ξ y_bf a_t =
      (trajPMF M n P).map
        (fun ω ↦ (ω.2.1 t, beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (a_t, ξ, y_bf) / (trajPMF M n P).map
        (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (ξ, y_bf) := by
  dsimp only [RandStrategy.toBeliefObsStrategy]; rw [dite_eq_left h, PMF.ofFintype_apply]
/-- Consistency relation $\mathbf{P}^P(A_t = a_t, \Xi_t = \xi, Y^{t-1} = y^{t-1}) =
\mathbf{P}^P(\Xi_t = \xi, Y^{t-1} = y^{t-1})\,\Pi_t(a_t \mid \xi, y^{t-1})$ linking a randomized
strategy $P$ and a belief-observation strategy $\Pi$. -/
def IsConsistentBeliefObs [Fintype X] (M : POMDP X A Y) (n : ℕ)
    (P : RandStrategy A Y n) (π : BeliefObsStrategy X A Y n) : Prop :=
  ∀ (t : Fin n) (a_t : A) (ξ : PMF X) (y_bf : Fin t.1 → Y), (trajPMF M n P).map
        (fun ω ↦ (ω.2.1 t, beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (a_t, ξ, y_bf) =
      (trajPMF M n P).map (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (ξ, y_bf) * π t ξ y_bf a_t
/-- Every randomized strategy $P$ is consistent with its conditional belief-observation projection
`RandStrategy.toBeliefObsStrategy M P`. -/
theorem isConsistentBeliefObs_toBeliefObsStrategy [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) :
    IsConsistentBeliefObs M n P (RandStrategy.toBeliefObsStrategy M P) := by
  intro t a_t ξ y_bf
  by_cases h : (trajPMF M n P).map
      (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
        histBefore t ω.2.2)) (ξ, y_bf) = 0
  · have hsum : ∑ a' : A, (trajPMF M n P).map
        (fun ω ↦ (ω.2.1 t, beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (a', ξ, y_bf) = 0 := by
      rw [← pmf_map_snd_of_prod (trajPMF M n P) (fun ω ↦ ω.2.1 t)
        (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (ξ, y_bf), h]
    rw [Finset.sum_eq_zero_iff.1 hsum a_t (Finset.mem_univ a_t), h, zero_mul]
  · rw [RandStrategy.toBeliefObsStrategy_apply_of_ne_zero M P t ξ y_bf a_t h, mul_comm,
      ENNReal.div_mul_cancel h (PMF.apply_ne_top _ _)]
/-- Every belief-observation strategy $\Pi$ is consistent with its induced randomized strategy
`BeliefObsStrategy.toRandStrategy M π`. -/
theorem isConsistentBeliefObs_toRandStrategy [Fintype X] [Finite A]
    (M : POMDP X A Y) {n : ℕ} (π : BeliefObsStrategy X A Y n) :
    IsConsistentBeliefObs M n (BeliefObsStrategy.toRandStrategy M π) π := by
  classical
  let _ := Fintype.ofFinite A
  intro t a_t ξ y_bf
  let P := BeliefObsStrategy.toRandStrategy M π
  rw [pmf_map_congr_apply (trajPMF M n P)
      (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
        ω.2.1 t, histBefore t ω.2.2))
      (a_t, ξ, y_bf) (ξ, a_t, y_bf) (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
    pmf_map_dep_fst (trajPMF M n P)
      (fun ω ↦ histBefore t ω.2.1) (fun ω ↦ (ω.2.1 t, histBefore t ω.2.2))
      (fun a_bf q ↦ beliefState M t.1 a_bf q.2) ξ (a_t, y_bf),
    pmf_map_dep_fst (trajPMF M n P) (fun ω ↦ histBefore t ω.2.1) (fun ω ↦ histBefore t ω.2.2)
      (fun a_bf y_b ↦ beliefState M t.1 a_bf y_b) ξ y_bf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a_bf _ ↦ ?_
  by_cases hξ : ξ = beliefState M t.1 a_bf y_bf
  · rw [ite_eq_left hξ, ite_eq_left hξ, pmf_map_congr_apply (trajPMF M n P)
        (fun ω ↦ (ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (a_bf, a_t, y_bf) (a_t, a_bf, y_bf) (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
      trajPMF_map_act_histBefore_apply]
    dsimp only [P]; rw [BeliefObsStrategy.toRandStrategy_apply, ← hξ]
  · rw [ite_eq_right hξ, ite_eq_right hξ, zero_mul]

private lemma trajPMF_map_obs_act_belief_histBefore_of_consistent [Fintype X] [Finite A]
    {M : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n}
    (hPπ : IsConsistentBeliefObs M n P π) (t : Fin n)
    (y_t : Y) (a_t : A) (ξ : PMF X) (y_bf : Fin t.1 → Y) : (trajPMF M n P).map
        (fun ω ↦ (ω.2.2 t, ω.2.1 t, beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (y_t, a_t, ξ, y_bf) = (trajPMF M n P).map
        (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (ξ, y_bf) * π t ξ y_bf a_t * beliefObsPMF M t.1 a_t ξ y_t := by
  classical
  let _ := Fintype.ofFinite A
  rw [← hPπ t a_t ξ y_bf, pmf_map_congr_apply (trajPMF M n P)
      (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
        ω.2.2 t, ω.2.1 t, histBefore t ω.2.2))
      (y_t, a_t, ξ, y_bf) (ξ, y_t, a_t, y_bf) (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
    pmf_map_congr_apply (trajPMF M n P)
      (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
        ω.2.1 t, histBefore t ω.2.2))
      (a_t, ξ, y_bf) (ξ, a_t, y_bf) (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
    pmf_map_dep_fst (trajPMF M n P)
      (fun ω ↦ histBefore t ω.2.1) (fun ω ↦ (ω.2.2 t, ω.2.1 t, histBefore t ω.2.2))
      (fun a_bf q ↦ beliefState M t.1 a_bf q.2.2) ξ (y_t, a_t, y_bf),
    pmf_map_dep_fst (trajPMF M n P)
      (fun ω ↦ histBefore t ω.2.1) (fun ω ↦ (ω.2.1 t, histBefore t ω.2.2))
      (fun a_bf q ↦ beliefState M t.1 a_bf q.2) ξ (a_t, y_bf), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a_bf _ ↦ ?_
  by_cases hξ : ξ = beliefState M t.1 a_bf y_bf
  · rw [ite_eq_left hξ, ite_eq_left hξ, pmf_map_congr_apply (trajPMF M n P)
        (fun ω ↦ (ω.2.2 t, ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (a_bf, y_t, a_t, y_bf) (y_t, a_t, a_bf, y_bf)
        (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
      pmf_map_congr_apply (trajPMF M n P)
        (fun ω ↦ (ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (a_bf, a_t, y_bf) (a_t, a_bf, y_bf) (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
      trajPMF_map_obs_act_histBefore_apply, ← hξ]
  · rw [ite_eq_right hξ, ite_eq_right hξ, zero_mul]

/-- **Fundamental meta-filtering factorization for any consistent pair $(P, \Pi)$**: For every $k
\le n$, observation prefix $y_{\mathrm{bf}} \in Y^k$, and belief state $\xi \in \mathrm{PMF}\,X$,
$\mathbf{P}^P(\Xi_k = \xi, Y^{k-1} = y_{\mathrm{bf}}) =
\mathrm{metaObsLikelihood}\,M\,k\,\Pi\,y_{\mathrm{bf}} \cdot
\widehat{\xi}_k^\Pi[y_{\mathrm{bf}}](\xi)$. -/
theorem trajPMF_map_beliefState_takePrefix_of_consistent [Fintype X] [Fintype A]
    {M : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n}
    (hPπ : IsConsistentBeliefObs M n P π) :
    ∀ (k : ℕ) (hk : k ≤ n) (ξ : PMF X) (y_bf : Fin k → Y), (trajPMF M n P).map
          (fun ω ↦ (beliefState M k (takePrefix k hk ω.2.1) (takePrefix k hk ω.2.2),
            takePrefix k hk ω.2.2)) (ξ, y_bf) =
        metaObsLikelihood M k (prefixBeliefObsStrategy hk π) y_bf *
          metaBeliefState M k (prefixBeliefObsStrategy hk π) y_bf ξ := by
  classical
  intro k; induction k with
  | zero =>
    intro hk ξ y_bf
    have hy : ∀ ω : Traj X A Y n, takePrefix 0 hk ω.2.2 = y_bf := fun ω ↦
      funext fun i ↦ Fin.elim0 i
    simp_rw [beliefState_zero, hy, metaObsLikelihood_zero, one_mul, metaBeliefState_zero,
      PMF.pure_apply, PMF.map_apply]
    by_cases hξ : ξ = M.initLaw
    · subst hξ; simp [(trajPMF M n P).tsum_coe]
    · have hne : (ξ, y_bf) ≠ (M.initLaw, y_bf) := fun h ↦ hξ (Prod.ext_iff.1 h).1
      simp only [hne, hξ, ↓reduceIte, tsum_zero]
  | succ m ih =>
    intro hk ξ_next y
    let t : Fin n := ⟨m, hk⟩
    have hm : m ≤ n := Nat.le_of_succ_le hk
    have hcomp : (trajPMF M n P).map (fun ω ↦ (beliefState M (m + 1)
            (takePrefix (m + 1) hk ω.2.1) (takePrefix (m + 1) hk ω.2.2),
            takePrefix (m + 1) hk ω.2.2)) =
        ((trajPMF M n P).map
          (fun ω ↦ (ω.2.2 t, ω.2.1 t, beliefState M m (histBefore t ω.2.1) (histBefore t ω.2.2),
            histBefore t ω.2.2))).map
          (fun q : Y × A × PMF X × (Fin m → Y) ↦
            (beliefUpdateOp M m q.1 q.2.1 q.2.2.1, Fin.snoc q.2.2.2 q.1)) := by
      rw [PMF.map_comp]; congr 1; funext ω; dsimp only [Function.comp_def]
      have h1 : takePrefix (m + 1) hk ω.2.1 = histThrough t ω.2.1 := rfl
      have h2 : takePrefix (m + 1) hk ω.2.2 = histThrough t ω.2.2 := rfl
      rw [h1, h2, beliefState_succ, histThrough_apply_last, histThrough_apply_last,
        init_histThrough, init_histThrough, ← histThrough_eq_snoc]
    rw [hcomp, PMF.map_apply, tsum_prod', tsum_eq_single (y (Fin.last m))]
    · rw [tsum_prod', tsum_fintype]
      refine (Finset.sum_congr rfl fun a_t _ ↦ (by
          rw [tsum_prod']; refine tsum_congr fun ξ ↦ ?_
          rw [tsum_eq_single (Fin.init y)]
          · dsimp only
            rw [Fin.snoc_init_self, trajPMF_map_obs_act_belief_histBefore_of_consistent hPπ t
                (y (Fin.last m)) a_t ξ (Fin.init y)]
            have hih := ih hm ξ (Fin.init y)
            change (trajPMF M n P).map
                (fun ω ↦ (beliefState M m (histBefore t ω.2.1) (histBefore t ω.2.2),
                  histBefore t ω.2.2)) (ξ, Fin.init y) = _ at hih
            rw [hih]
            by_cases hbu : beliefUpdateOp M m (y (Fin.last m)) a_t ξ = ξ_next
            · rw [hbu, ite_eq_left rfl, ite_eq_left rfl]
              change metaObsLikelihood M m (prefixBeliefObsStrategy hm π) (Fin.init y) *
                  metaBeliefState M m (prefixBeliefObsStrategy hm π) (Fin.init y) ξ *
                  π t ξ (Fin.init y) a_t * beliefObsPMF M m a_t ξ (y (Fin.last m)) = _
              ring
            · have hne : (ξ_next, y) ≠ (beliefUpdateOp M m (y (Fin.last m)) a_t ξ, y) :=
                fun h ↦ hbu (Prod.ext_iff.1 h).1.symm
              rw [ite_eq_right hne, ite_eq_right hbu, zero_mul, zero_mul, mul_zero, mul_zero]
          · intro y_bf' hy_bf'
            have hne : (ξ_next, y) ≠
                (beliefUpdateOp M m (y (Fin.last m)) a_t ξ, Fin.snoc y_bf' (y (Fin.last m))) :=
              fun h ↦ hy_bf' (by simpa using congrArg Fin.init (Prod.ext_iff.1 h).2.symm)
            exact ite_eq_right hne :
          _ = ∑' ξ : PMF X, metaObsLikelihood M m (prefixBeliefObsStrategy hm π) (Fin.init y) *
              (metaBeliefState M m (prefixBeliefObsStrategy hm π) (Fin.init y) ξ *
                ((if beliefUpdateOp M m (y (Fin.last m)) a_t ξ = ξ_next then 1 else 0) *
                  beliefObsPMF M m a_t ξ (y (Fin.last m)) * π t ξ (Fin.init y) a_t)))).trans ?_
      rw [← ennreal_tsum_finsetSum]; simp_rw [← Finset.mul_sum]
      rw [ENNReal.tsum_mul_left, ← unnormMetaBeliefOp_def, ← metaObsPMF_mul_metaBeliefUpdateOp,
        ← mul_assoc]
      rfl
    · intro y_t' hy_t'
      rw [tsum_eq_zero_iff]; rintro ⟨a_t, ξ, y_bf'⟩
      have hne : (ξ_next, y) ≠ (beliefUpdateOp M m y_t' a_t ξ, Fin.snoc y_bf' y_t') := fun h ↦
        hy_t' (by
          simpa using
            congrArg (fun f : Fin (m + 1) → Y ↦ f (Fin.last m)) (Prod.ext_iff.1 h).2.symm)
      exact ite_eq_right hne
/-- For any consistent pair $(P, \Pi)$, the observation prefix marginal $\mathbf{P}^P(Y^{k-1} =
y_{\mathrm{bf}})$ equals `metaObsLikelihood M k (prefixBeliefObsStrategy hk π) y_bf`. -/
theorem trajPMF_map_takePrefix_obs_of_consistent [Fintype X] [Fintype A]
    {M : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n}
    (hPπ : IsConsistentBeliefObs M n P π) (k : ℕ) (hk : k ≤ n) (y_bf : Fin k → Y) :
    (trajPMF M n P).map (fun ω ↦ takePrefix k hk ω.2.2) y_bf =
      metaObsLikelihood M k (prefixBeliefObsStrategy hk π) y_bf := by
  rw [pmf_map_snd_of_prod_tsum (trajPMF M n P)
    (fun ω ↦ beliefState M k (takePrefix k hk ω.2.1) (takePrefix k hk ω.2.2))
    (fun ω ↦ takePrefix k hk ω.2.2) y_bf]
  simp_rw [trajPMF_map_beliefState_takePrefix_of_consistent hPπ k hk _ y_bf,
    ENNReal.tsum_mul_left, (metaBeliefState M k (prefixBeliefObsStrategy hk π) y_bf).tsum_coe,
    mul_one]
/-- **Meta-belief recursion and strategy projection (Part 1, product form)**: For any consistent
pair $(P, \Pi)$, $\mathbf{P}^P(\Xi_t = \xi, Y^{t-1} = y_{\mathrm{bf}}) = \mathbf{P}^P(Y^{t-1} =
y_{\mathrm{bf}})\,\widehat{\xi}_t^\Pi[y_{\mathrm{bf}}](\xi)$. -/
theorem posteriorBelief_mul_eq_metaBeliefState_of_consistent [Fintype X] [Fintype A]
    {M : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n}
    (hPπ : IsConsistentBeliefObs M n P π) (t : Fin n) (ξ : PMF X) (y_bf : Fin t.1 → Y) :
    (trajPMF M n P).map (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (ξ, y_bf) = (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf *
        metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ := by
  change (trajPMF M n P).map
      (fun ω ↦ (beliefState M t.1 (takePrefix t.1 t.2.le ω.2.1) (takePrefix t.1 t.2.le ω.2.2),
        takePrefix t.1 t.2.le ω.2.2)) (ξ, y_bf) =
    (trajPMF M n P).map (fun ω ↦ takePrefix t.1 t.2.le ω.2.2) y_bf * _
  rw [trajPMF_map_beliefState_takePrefix_of_consistent hPπ t.1 t.2.le ξ y_bf,
    trajPMF_map_takePrefix_obs_of_consistent hPπ t.1 t.2.le y_bf]
/-- **Meta-belief recursion for general randomized strategies (Part 1, product form)**: Under any
$P \in \mathcal{P}_n$, with $\Pi = \mathrm{RandStrategy.toBeliefObsStrategy}\,M\,P$,
$\mathbf{P}^P(\Xi_t = \xi, Y^{t-1} = y_{\mathrm{bf}}) = \mathbf{P}^P(Y^{t-1} =
y_{\mathrm{bf}})\,\widehat{\xi}_t^\Pi[y_{\mathrm{bf}}](\xi)$. -/
theorem posteriorBelief_mul_eq_metaBeliefState [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) (t : Fin n)
    (ξ : PMF X) (y_bf : Fin t.1 → Y) : (trajPMF M n P).map
        (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (ξ, y_bf) =
      (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf * metaBeliefState M t.1
          (prefixBeliefObsStrategy t.2.le (RandStrategy.toBeliefObsStrategy M P)) y_bf ξ :=
  posteriorBelief_mul_eq_metaBeliefState_of_consistent
    (isConsistentBeliefObs_toBeliefObsStrategy M P) t ξ y_bf
/-- **Meta-belief recursion for general randomized strategies (Part 1, conditional ratio form)**:
When $\mathbf{P}^P(Y^{t-1} = y_{\mathrm{bf}}) \neq 0$, the conditional distribution
$\widehat{\Xi}_t^P[y_{\mathrm{bf}}](\xi) = \mathbf{P}^P(\Xi_t = \xi \mid Y^{t-1} =
y_{\mathrm{bf}})$ equals $\widehat{\xi}_t^\Pi[y_{\mathrm{bf}}](\xi)$ where $\Pi =
\mathrm{RandStrategy.toBeliefObsStrategy}\,M\,P$. -/
theorem posteriorBelief_eq_metaBeliefState [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) (t : Fin n) (ξ : PMF X) (y_bf : Fin t.1 → Y)
    (h : (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf ≠ 0) : ((trajPMF M n P).map
        (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (ξ, y_bf)).toReal /
      ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal = (metaBeliefState M t.1
        (prefixBeliefObsStrategy t.2.le (RandStrategy.toBeliefObsStrategy M P)) y_bf ξ).toReal := by
  have hreal : ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨h, PMF.apply_ne_top _ _⟩
  rw [posteriorBelief_mul_eq_metaBeliefState, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hreal]
/-- **Observation conditional distribution via meta-belief state (Part 2, product form)** for any
consistent pair $(P, \Pi)$: $\mathbf{P}^P(Y_t = y_t, Y^{t-1} = y_{\mathrm{bf}}) =
\mathbf{P}^P(Y^{t-1} = y_{\mathrm{bf}})\,\mathbf{P}_t^\Pi(y_t \mid y_{\mathrm{bf}})$. -/
theorem obsCondProb_mul_eq_metaObsPMF_of_consistent [Fintype X] [Fintype A]
    {M : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n}
    (hPπ : IsConsistentBeliefObs M n P π) (t : Fin n) (y_bf : Fin t.1 → Y) (y_t : Y) :
    (trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) (y_t, y_bf) =
      (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf * metaObsPMF M t.1 (fun ξ ↦ π t ξ y_bf)
          (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf) y_t := by
  have h1 : (trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) (y_t, y_bf) =
      (trajPMF M n P).map (fun ω ↦ takePrefix (t.1 + 1) t.2 ω.2.2) (Fin.snoc y_bf y_t) := by
    refine pmf_map_congr_apply (trajPMF M n P)
      (fun ω ↦ takePrefix (t.1 + 1) t.2 ω.2.2) (y_t, y_bf) (Fin.snoc y_bf y_t) fun ω ↦ ?_
    change (y_t, y_bf) = (ω.2.2 t, histBefore t ω.2.2) ↔ Fin.snoc y_bf y_t = histThrough t ω.2.2
    rw [Prod.mk.injEq, histThrough_eq_snoc]; refine ⟨fun ⟨hy, hbf⟩ ↦ by rw [hy, hbf], fun h ↦ ?_⟩
    exact ⟨by simpa using congrArg (fun f : Fin (t.1 + 1) → Y ↦ f (Fin.last t.1)) h,
      by simpa using congrArg Fin.init h⟩
  have hbf := trajPMF_map_takePrefix_obs_of_consistent hPπ t.1 t.2.le y_bf
  change (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf = _ at hbf
  rw [h1, trajPMF_map_takePrefix_obs_of_consistent hPπ (t.1 + 1) t.2 (Fin.snoc y_bf y_t),
    metaObsLikelihood_succ, Fin.init_snoc, Fin.snoc_last, hbf]; rfl
/-- **Observation conditional distribution via meta-belief state (Part 2, product form)**: Under
any $P \in \mathcal{P}_n$, with $\Pi = \mathrm{RandStrategy.toBeliefObsStrategy}\,M\,P$,
$\mathbf{P}^P(Y_t = y_t, Y^{t-1} = y_{\mathrm{bf}}) = \mathbf{P}^P(Y^{t-1} =
y_{\mathrm{bf}})\,\mathbf{P}_t^\Pi(y_t \mid y_{\mathrm{bf}})$. -/
theorem obsCondProb_mul_eq_metaObsPMF [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) (t : Fin n) (y_bf : Fin t.1 → Y) (y_t : Y) :
    (trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) (y_t, y_bf) =
      (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf *
        metaObsPMF M t.1 (fun ξ ↦ RandStrategy.toBeliefObsStrategy M P t ξ y_bf)
          (metaBeliefState M t.1
            (prefixBeliefObsStrategy t.2.le (RandStrategy.toBeliefObsStrategy M P)) y_bf) y_t :=
  obsCondProb_mul_eq_metaObsPMF_of_consistent
    (isConsistentBeliefObs_toBeliefObsStrategy M P) t y_bf y_t
/-- **Observation conditional distribution via meta-belief state (Part 2, conditional ratio
form)**: when $\mathbf{P}^P(Y^{t-1} = y_{\mathrm{bf}}) \neq 0$, $\mathbf{P}^P(Y_t = y_t \mid
Y^{t-1} = y_{\mathrm{bf}}) = \mathbf{P}_t^\Pi(y_t \mid y_{\mathrm{bf}})$ where $\Pi =
\mathrm{RandStrategy.toBeliefObsStrategy}\,M\,P$. -/
theorem obsCondProb_eq_metaObsPMF [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) (t : Fin n) (y_bf : Fin t.1 → Y) (y_t : Y)
    (h : (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf ≠ 0) :
    ((trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) (y_t, y_bf)).toReal /
      ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal =
      (metaObsPMF M t.1 (fun ξ ↦ RandStrategy.toBeliefObsStrategy M P t ξ y_bf)
        (metaBeliefState M t.1
          (prefixBeliefObsStrategy t.2.le (RandStrategy.toBeliefObsStrategy M P)) y_bf)
        y_t).toReal := by
  have hreal : ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨h, PMF.apply_ne_top _ _⟩
  rw [obsCondProb_mul_eq_metaObsPMF, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hreal]
/-- Joint distribution of `(X_t, A_t, Y_t, Ξ_t, Y^{t-1})` at step `t` for any consistent pair `(P,
π)` depends only on `π`. -/
theorem trajPMF_map_step_meta_full_of_consistent [Fintype X] [Fintype A]
    {M : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n}
    (hPπ : IsConsistentBeliefObs M n P π) (t : Fin n)
    (x_t : X) (a_t : A) (y_t : Y) (ξ : PMF X) (y_bf : Fin t.1 → Y) : (trajPMF M n P).map
        (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t,
          beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (x_t, a_t, y_t, ξ, y_bf) =
      metaObsLikelihood M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf *
        metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ *
        π t ξ y_bf a_t * ξ x_t * M.obsKernel t.1 x_t a_t y_t := by
  classical
  have h3 := trajPMF_map_beliefState_takePrefix_of_consistent hPπ t.1 t.2.le ξ y_bf
  change (trajPMF M n P).map (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
        histBefore t ω.2.2)) (ξ, y_bf) = _ at h3
  rw [← h3, ← hPπ t a_t ξ y_bf, pmf_map_congr_apply (trajPMF M n P)
      (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
        ω.1 t, ω.2.1 t, ω.2.2 t, histBefore t ω.2.2))
      (x_t, a_t, y_t, ξ, y_bf) (ξ, x_t, a_t, y_t, y_bf)
      (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
    pmf_map_congr_apply (trajPMF M n P)
      (fun ω ↦ (beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
        ω.2.1 t, histBefore t ω.2.2))
      (a_t, ξ, y_bf) (ξ, a_t, y_bf) (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
    pmf_map_dep_fst (trajPMF M n P)
      (fun ω ↦ histBefore t ω.2.1) (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t, histBefore t ω.2.2))
      (fun a_bf q ↦ beliefState M t.1 a_bf q.2.2.2) ξ (x_t, a_t, y_t, y_bf),
    pmf_map_dep_fst (trajPMF M n P)
      (fun ω ↦ histBefore t ω.2.1) (fun ω ↦ (ω.2.1 t, histBefore t ω.2.2))
      (fun a_bf q ↦ beliefState M t.1 a_bf q.2) ξ (a_t, y_bf),
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a_bf _ ↦ ?_
  by_cases hξ : ξ = beliefState M t.1 a_bf y_bf
  · rw [ite_eq_left hξ, ite_eq_left hξ, pmf_map_congr_apply (trajPMF M n P)
        (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (a_bf, x_t, a_t, y_t, y_bf) (x_t, a_t, y_t, a_bf, y_bf)
        (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
      pmf_map_congr_apply (trajPMF M n P)
        (fun ω ↦ (ω.2.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (a_bf, a_t, y_bf) (a_t, a_bf, y_bf) (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
      trajPMF_map_step_full_apply, trajPMF_map_act_histBefore_apply, ← hξ]; ring
  · rw [ite_eq_right hξ, ite_eq_right hξ, zero_mul, zero_mul]
/-- **Invariance of the step-$t$ joint distribution of $(X_t, A_t, Y_t, \Xi_t, Y^{t-1})$** when
replacing $P$ by `BeliefObsStrategy.toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)`. -/
theorem trajPMF_map_step_meta_full_toRandStrategy_toBeliefObsStrategy
    [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) (t : Fin n) :
    (trajPMF M n (BeliefObsStrategy.toRandStrategy M (RandStrategy.toBeliefObsStrategy M P))).map
        (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t,
          beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2), histBefore t ω.2.2)) =
      (trajPMF M n P).map (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t,
          beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2), histBefore t ω.2.2)) := by
  ext ⟨x_t, a_t, y_t, ξ, y_bf⟩
  rw [trajPMF_map_step_meta_full_of_consistent
      (isConsistentBeliefObs_toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)),
    trajPMF_map_step_meta_full_of_consistent (isConsistentBeliefObs_toBeliefObsStrategy M P)]
/-- Replacing $P$ by `BeliefObsStrategy.toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)`
preserves the full observation trajectory distribution $\mathbf{P}^P_{Y^n}$. -/
theorem trajPMF_map_obs_toRandStrategy_toBeliefObsStrategy [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) :
    (trajPMF M n (BeliefObsStrategy.toRandStrategy M
        (RandStrategy.toBeliefObsStrategy M P))).map (fun ω ↦ ω.2.2) =
      (trajPMF M n P).map (fun ω ↦ ω.2.2) := by
  ext y
  change (trajPMF M n (BeliefObsStrategy.toRandStrategy M
      (RandStrategy.toBeliefObsStrategy M P))).map (fun ω ↦ takePrefix n le_rfl ω.2.2) y =
    (trajPMF M n P).map (fun ω ↦ takePrefix n le_rfl ω.2.2) y
  rw [trajPMF_map_takePrefix_obs_of_consistent
      (isConsistentBeliefObs_toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)) n le_rfl y,
    trajPMF_map_takePrefix_obs_of_consistent
      (isConsistentBeliefObs_toBeliefObsStrategy M P) n le_rfl y]

end MetaBelief

/-! ## Section III, Step #3: Equivalent Payoff, Average Cost, and Control-Coding Capacity -/

section EquivalentPayoffAndCost

variable {X A Y : Type*}

/-- Finite subtype of reachable first-order belief distributions $\xi_k[a^{k-1}, y^{k-1}]$ at step
$k$. -/
abbrev ReachableBelief [Fintype X] (M : POMDP X A Y) (k : ℕ) : Type _ :=
  Set.range (fun p : (Fin k → A) × (Fin k → Y) ↦ beliefState M k p.1 p.2)

instance [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (k : ℕ) :
    Fintype (ReachableBelief M k) := Fintype.ofFinite _
/-- The belief state $\xi_k[a^{k-1}, y^{k-1}]$ packaged in `ReachableBelief M k`. -/
def reachableBeliefState [Fintype X] (M : POMDP X A Y) (k : ℕ)
    (a_bf : Fin k → A) (y_bf : Fin k → Y) : ReachableBelief M k :=
  ⟨beliefState M k a_bf y_bf, ⟨(a_bf, y_bf), rfl⟩⟩

@[simp] lemma coe_reachableBeliefState [Fintype X] (M : POMDP X A Y) (k : ℕ)
    (a_bf : Fin k → A) (y_bf : Fin k → Y) :
    (reachableBeliefState M k a_bf y_bf).1 = beliefState M k a_bf y_bf := rfl

/-- Markov chain $A^t \leftrightarrow (A_t, \Xi_t, Y^{t-1}) \leftrightarrow Y_t$ under `trajPMF M
n P`. -/
theorem isCondIndep_actHist_obs_given_act_beliefState [Fintype X] [Finite A] [Finite Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) :
    IsCondIndep (trajPMF M n P) (fun ω ↦ histThrough t ω.2.1) (fun ω ↦ ω.2.2 t)
      (fun ω ↦ ((ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
        histBefore t ω.2.2)) := by
  classical
  refine isCondIndep_of_factor (trajPMF M n P) (fun ω ↦ histThrough t ω.2.1) (fun ω ↦ ω.2.2 t)
    (fun ω ↦ ((ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
      histBefore t ω.2.2))
    (fun a_th c ↦
      if (a_th (Fin.last t.1), reachableBeliefState M t.1 (Fin.init a_th) c.2) = c.1 then
        ((trajPMF M n P).map (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2))
          (a_th, c.2)).toReal
      else 0)
    (fun y_t c ↦ (beliefObsPMF M t.1 c.1.1 c.1.2.1 y_t).toReal) ?_
  intro a_th y_t ⟨⟨a_t, ξ_sub⟩, y_bf⟩
  have hcomp : (trajPMF M n P).map (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t),
          ((ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
            histBefore t ω.2.2))) =
      ((trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histThrough t ω.2.1, histBefore t ω.2.2))).map
        (fun q : Y × (Fin (t.1 + 1) → A) × (Fin t.1 → Y) ↦ ((q.2.1, q.1),
            ((q.2.1 (Fin.last t.1), reachableBeliefState M t.1 (Fin.init q.2.1) q.2.2),
              q.2.2))) := by rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_eq_single (y_t, a_th, y_bf)]
  · dsimp only
    by_cases h : (a_th (Fin.last t.1), reachableBeliefState M t.1 (Fin.init a_th) y_bf) =
        (a_t, ξ_sub)
    · have heq : ((a_th, y_t), ((a_t, ξ_sub), y_bf)) = ((a_th, y_t),
            ((a_th (Fin.last t.1), reachableBeliefState M t.1 (Fin.init a_th) y_bf), y_bf)) := by
        rw [h]
      rw [ite_eq_left heq, ite_eq_left h, obsCondProb_given_act_mul_eq_beliefObsPMF,
        ENNReal.toReal_mul]
      have h1 : a_th (Fin.last t.1) = a_t := (Prod.ext_iff.1 h).1
      have h2 : beliefState M t.1 (Fin.init a_th) y_bf = ξ_sub.1 :=
        congrArg Subtype.val (Prod.ext_iff.1 h).2
      rw [h1, h2]
    · have hne : ((a_th, y_t), ((a_t, ξ_sub), y_bf)) ≠ ((a_th, y_t),
            ((a_th (Fin.last t.1), reachableBeliefState M t.1 (Fin.init a_th) y_bf), y_bf)) :=
        fun h' ↦ h (Prod.ext_iff.1 (Prod.ext_iff.1 h').2).1.symm
      rw [ite_eq_right hne, ite_eq_right h, ENNReal.toReal_zero, zero_mul]
  · rintro ⟨y_t', a_th', y_bf'⟩ hne
    have hne' : ((a_th, y_t), ((a_t, ξ_sub), y_bf)) ≠ ((a_th', y_t'),
          ((a_th' (Fin.last t.1), reachableBeliefState M t.1 (Fin.init a_th') y_bf'),
            y_bf')) := fun h ↦ by
      simp only [Prod.mk.injEq] at h; exact hne (Prod.ext h.1.2 (Prod.ext h.1.1 h.2.2)).symm
    simp [hne']
/-- **Information state sufficiency for directed information**: $I^P(A^t; Y_t \mid Y^{t-1}) =
I^P(A_t, \Xi_t; Y_t \mid Y^{t-1})$ for every step $t \in \mathrm{Fin}\,n$. -/
theorem directedInfoStep_eq_rvCondMutualInfo_beliefState [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) : directedInfoStep M n P t =
      rvCondMutualInfo (trajPMF M n P)
        (fun ω ↦ (ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)))
        (fun ω ↦ ω.2.2 t) (fun ω ↦ histBefore t ω.2.2) := by
  rw [directedInfoStep_def]
  let f : (Fin (t.1 + 1) → A) × (Fin t.1 → Y) → A × ReachableBelief M t.1 :=
    fun p ↦ (p.1 (Fin.last t.1), reachableBeliefState M t.1 (Fin.init p.1) p.2)
  rw [← rvCondMutualInfo_fun_left_eq (trajPMF M n P)
    (fun ω ↦ histThrough t ω.2.1) (fun ω ↦ ω.2.2 t) (fun ω ↦ histBefore t ω.2.2) f]
  exact rvCondMutualInfo_prod_eq_of_isCondIndep
    (isCondIndep_actHist_obs_given_act_beliefState M n P t)
/-- Joint distribution of `((A_t, Ξ_t), Y_t, Y^{t-1})` in `ReachableBelief` is invariant under
projection to `RandStrategy.toBeliefObsStrategy M P`. -/
theorem trajPMF_map_step_reachableBelief_toRandStrategy_toBeliefObsStrategy
    [Fintype X] [Fintype A] [Nonempty A]
    (M : POMDP X A Y) {n : ℕ} (P : RandStrategy A Y n) (t : Fin n) :
    (trajPMF M n (BeliefObsStrategy.toRandStrategy M (RandStrategy.toBeliefObsStrategy M P))).map
        (fun ω ↦ ((ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
          ω.2.2 t, histBefore t ω.2.2)) = (trajPMF M n P).map
        (fun ω ↦ ((ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
          ω.2.2 t, histBefore t ω.2.2)) := by
  ext ⟨⟨a_t, ξ_sub⟩, y_t, y_bf⟩
  have h1 : ∀ P₀ : RandStrategy A Y n, (trajPMF M n P₀).map
        (fun ω ↦ ((ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
          ω.2.2 t, histBefore t ω.2.2)) ((a_t, ξ_sub), y_t, y_bf) =
      ((trajPMF M n P₀).map (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t,
          beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2))).map Prod.snd (a_t, y_t, ξ_sub.1, y_bf) := fun P₀ ↦ by
    rw [PMF.map_comp]
    exact pmf_map_congr_apply (trajPMF M n P₀) (fun ω ↦ (ω.2.1 t, ω.2.2 t,
        beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2), histBefore t ω.2.2))
      ((a_t, ξ_sub), y_t, y_bf) (a_t, y_t, ξ_sub.1, y_bf)
      (fun ω ↦ by simp only [Prod.mk.injEq, Subtype.ext_iff, coe_reachableBeliefState]; tauto)
  rw [h1, h1, trajPMF_map_step_meta_full_toRandStrategy_toBeliefObsStrategy]
private lemma pmf_map_comp_eq {Ω E₁ E₂ : Type*} {μ₁ μ₂ : PMF Ω} {f : Ω → E₁}
    (h : μ₁.map f = μ₂.map f) (g : E₁ → E₂) :
    μ₁.map (fun ω ↦ g (f ω)) = μ₂.map (fun ω ↦ g (f ω)) :=
  (PMF.map_comp f μ₁ g).symm.trans ((congrArg (fun p : PMF E₁ ↦ p.map g) h).trans
    (PMF.map_comp f μ₂ g))
/-- **Invariance of step-$t$ directed information under belief-observation projection**: $I^P(A^t;
Y_t \mid Y^{t-1}) = I^\Pi(A^t; Y_t \mid Y^{t-1})$ where $\Pi =
\mathrm{RandStrategy.toBeliefObsStrategy}\,M\,P$. -/
theorem directedInfoStep_toRandStrategy_toBeliefObsStrategy
    [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) : directedInfoStep M n
        (BeliefObsStrategy.toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)) t =
      directedInfoStep M n P t := by
  rw [directedInfoStep_eq_rvCondMutualInfo_beliefState,
    directedInfoStep_eq_rvCondMutualInfo_beliefState M n P t]
  have hjoint := trajPMF_map_step_reachableBelief_toRandStrategy_toBeliefObsStrategy M P t
  have h1 := pmf_map_comp_eq hjoint (fun q ↦ (q.1, q.2.2))
  have h2 := pmf_map_comp_eq hjoint (fun q ↦ q.2.2)
  have h3 := pmf_map_comp_eq hjoint (fun q ↦ q.2)
  dsimp only at h1 h2 h3
  simp only [rvCondMutualInfo_def, rvCondEntropy_def, rvEntropy_def, hjoint, h1, h2, h3]
/-- **Equivalent Payoff Theorem**: For any randomized strategy $P \in \mathcal{P}_n$, its directed
information $I^P(A^n \to Y^n)$ equals that of the induced belief-observation strategy
`BeliefObsStrategy.toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)`. -/
theorem directedInfo_toRandStrategy_toBeliefObsStrategy
    [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : directedInfo M n
        (BeliefObsStrategy.toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)) =
      directedInfo M n P := by
  rw [directedInfo_def, directedInfo_def]
  exact Finset.sum_congr rfl fun t _ ↦ directedInfoStep_toRandStrategy_toBeliefObsStrategy M n P t
/-- **Explicit log-ratio expectation formula for step-$t$ directed information** in terms of
$\mathbf{P}_t(y_t \mid a_t, \xi_t)$ and $\mathbf{P}_t^\Pi(y_t \mid y^{t-1})$. -/
theorem directedInfoStep_eq_sum_log_ratio_of_consistent [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n}
    (hPπ : IsConsistentBeliefObs M n P π) (t : Fin n) : directedInfoStep M n P t =
      ∑ u : A × ReachableBelief M t.1, ∑ y_t : Y, ∑ y_bf : Fin t.1 → Y, ((trajPMF M n P).map
          (fun ω ↦ (((ω.2.1 t,
            reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
            ω.2.2 t), histBefore t ω.2.2)) ((u, y_t), y_bf)).toReal *
        Real.log ((beliefObsPMF M t.1 u.1 u.2.1 y_t).toReal /
          (metaObsPMF M t.1 (fun ξ ↦ π t ξ y_bf)
            (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf) y_t).toReal) := by
  rw [directedInfoStep_eq_rvCondMutualInfo_beliefState, rvCondMutualInfo_eq_sum_log]
  refine Finset.sum_congr rfl fun ⟨a_t, ξ_sub⟩ _ ↦ Finset.sum_congr rfl fun y_t _ ↦
    Finset.sum_congr rfl fun y_bf _ ↦ ?_
  set p := (trajPMF M n P).map
    (fun ω ↦ (((ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
      ω.2.2 t), histBefore t ω.2.2)) (((a_t, ξ_sub), y_t), y_bf)
  set pUW := (trajPMF M n P).map
    (fun ω ↦ ((ω.2.1 t, reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
      histBefore t ω.2.2)) ((a_t, ξ_sub), y_bf)
  by_cases hp : p = 0
  · simp [hp]
  · have hp_eq : p = (trajPMF M n P).map
        (fun ω ↦ (ω.2.2 t, ω.2.1 t, beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (y_t, a_t, ξ_sub.1, y_bf) :=
      pmf_map_congr_apply (trajPMF M n P) _ (((a_t, ξ_sub), y_t), y_bf) (y_t, a_t, ξ_sub.1, y_bf)
        (fun ω ↦ by simp only [Prod.mk.injEq, Subtype.ext_iff, coe_reachableBeliefState]; tauto)
    have hUW_eq : pUW = (trajPMF M n P).map
        (fun ω ↦ (ω.2.1 t, beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2),
          histBefore t ω.2.2)) (a_t, ξ_sub.1, y_bf) :=
      pmf_map_congr_apply (trajPMF M n P) _ ((a_t, ξ_sub), y_bf) (a_t, ξ_sub.1, y_bf)
        (fun ω ↦ by simp only [Prod.mk.injEq, Subtype.ext_iff, coe_reachableBeliefState]; tauto)
    have hp_fac : p = pUW * beliefObsPMF M t.1 a_t ξ_sub.1 y_t := by
      rw [hp_eq, hUW_eq,
        trajPMF_map_obs_act_belief_histBefore_of_consistent hPπ t y_t a_t ξ_sub.1 y_bf,
        hPπ t a_t ξ_sub.1 y_bf]
    have hUW_ne : pUW ≠ 0 := fun h0 ↦ hp (by rw [hp_fac, h0, zero_mul])
    have hW_ne : (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf ≠ 0 := fun h0 ↦ hUW_ne (by
        rw [hUW_eq, hPπ, posteriorBelief_mul_eq_metaBeliefState_of_consistent hPπ, h0,
          zero_mul, zero_mul])
    have hUW_real : pUW.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hUW_ne, PMF.apply_ne_top _ _⟩
    have hW_real : ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨hW_ne, PMF.apply_ne_top _ _⟩
    have hnum : p.toReal / pUW.toReal = (beliefObsPMF M t.1 a_t ξ_sub.1 y_t).toReal := by
      rw [hp_fac, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hUW_real]
    have hden : ((trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) (y_t, y_bf)).toReal /
        ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal =
      (metaObsPMF M t.1 (fun ξ ↦ π t ξ y_bf)
        (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf) y_t).toReal := by
      rw [obsCondProb_mul_eq_metaObsPMF_of_consistent hPπ, ENNReal.toReal_mul,
        mul_div_cancel_left₀ _ hW_real]
    rw [hnum, hden]
/-- **Explicit log-ratio expectation formula for step-$t$ directed information** under any
randomized strategy $P \in \mathcal{P}_n$. -/
theorem directedInfoStep_eq_sum_log_ratio [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) : directedInfoStep M n P t =
      ∑ u : A × ReachableBelief M t.1, ∑ y_t : Y, ∑ y_bf : Fin t.1 → Y, ((trajPMF M n P).map
          (fun ω ↦ (((ω.2.1 t,
            reachableBeliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2)),
            ω.2.2 t), histBefore t ω.2.2)) ((u, y_t), y_bf)).toReal *
        Real.log ((beliefObsPMF M t.1 u.1 u.2.1 y_t).toReal /
          (metaObsPMF M t.1 (fun ξ ↦ RandStrategy.toBeliefObsStrategy M P t ξ y_bf)
            (metaBeliefState M t.1
              (prefixBeliefObsStrategy t.2.le (RandStrategy.toBeliefObsStrategy M P))
              y_bf) y_t).toReal) :=
  directedInfoStep_eq_sum_log_ratio_of_consistent (isConsistentBeliefObs_toBeliefObsStrategy M P) t
/-- **Equivalent Average Cost Representation**: For any consistent pair $(P, \Pi)$, the expected
total cost $\mathbf{E}^P\{c_n(A^n, X^n)\}$ is given by the meta-belief expectation of the stage
cost $\gamma_t(x_t, a_t)$ averaged against $\Pi_t(da_t \mid \xi_t,
y^{t-1})\,\xi_t(dx_t)\,\widehat{\xi}_t^\Pi[y^{t-1}](d\xi_t)$. -/
theorem expectedTotalCost_eq_metaBeliefState_of_consistent [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {n : ℕ} {P : RandStrategy A Y n} {π : BeliefObsStrategy X A Y n}
    (hPπ : IsConsistentBeliefObs M n P π) : expectedTotalCost M n P =
      ∑ t : Fin n, ∑ y_bf : Fin t.1 → Y, ∑' ξ : PMF X,
        (((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal *
          (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ).toReal) *
        ∑ x_t : X, ∑ a_t : A,
          M.stageCost t.1 x_t a_t * (π t ξ y_bf a_t).toReal * (ξ x_t).toReal := by
  rw [expectedTotalCost_def]; simp_rw [POMDP.totalCost_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sum_pmf_toReal_mul_comp (trajPMF M n P) (fun ω ↦ (ω.1 t, ω.2.1 t))
      (fun q ↦ M.stageCost t.1 q.1 q.2), Fintype.sum_prod_type]
  have hmarg : ∀ (x_t : X) (a_t : A),
      ((trajPMF M n P).map (fun ω ↦ (ω.1 t, ω.2.1 t)) (x_t, a_t)).toReal =
        ∑ y_bf : Fin t.1 → Y, ∑' ξ : PMF X,
          (((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal *
            (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ).toReal) *
            ((π t ξ y_bf a_t).toReal * (ξ x_t).toReal) := fun x_t a_t ↦ by
    have h1 : (trajPMF M n P).map (fun ω ↦ (ω.1 t, ω.2.1 t)) (x_t, a_t) =
        ∑ y_bf : Fin t.1 → Y, ∑' ξ : PMF X,
          ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf *
            metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ) *
            (π t ξ y_bf a_t * ξ x_t) := by
      rw [pmf_map_fst_of_prod (trajPMF M n P) (fun ω ↦ (ω.1 t, ω.2.1 t))
        (fun ω ↦ histBefore t ω.2.2) (x_t, a_t)]
      refine Finset.sum_congr rfl fun y_bf _ ↦ ?_
      rw [pmf_map_fst_of_prod (trajPMF M n P)
        (fun ω ↦ ((ω.1 t, ω.2.1 t), histBefore t ω.2.2)) (fun ω ↦ ω.2.2 t) ((x_t, a_t), y_bf)]
      have htsum : ∀ y_t : Y, (trajPMF M n P).map
            (fun ω ↦ (((ω.1 t, ω.2.1 t), histBefore t ω.2.2), ω.2.2 t)) (((x_t, a_t), y_bf), y_t) =
          ∑' ξ : PMF X, ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf *
              metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ) *
              (π t ξ y_bf a_t * ξ x_t) * M.obsKernel t.1 x_t a_t y_t := fun y_t ↦ by
        rw [pmf_map_snd_of_prod_tsum (trajPMF M n P)
          (fun ω ↦ beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2))
          (fun ω ↦ (((ω.1 t, ω.2.1 t), histBefore t ω.2.2), ω.2.2 t)) (((x_t, a_t), y_bf), y_t)]
        refine tsum_congr fun ξ ↦ ?_
        have hbf := trajPMF_map_takePrefix_obs_of_consistent hPπ t.1 t.2.le y_bf
        change (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf = _ at hbf
        rw [pmf_map_congr_apply (trajPMF M n P) (fun ω ↦ (ω.1 t, ω.2.1 t, ω.2.2 t,
            beliefState M t.1 (histBefore t ω.2.1) (histBefore t ω.2.2), histBefore t ω.2.2))
          (ξ, (((x_t, a_t), y_bf), y_t)) (x_t, a_t, y_t, ξ, y_bf)
          (fun ω ↦ by simp only [Prod.mk.injEq]; tauto),
          trajPMF_map_step_meta_full_of_consistent hPπ, ← hbf]; ring
      simp_rw [htsum]; rw [← ennreal_tsum_finsetSum]
      refine tsum_congr fun ξ ↦ ?_; rw [← Finset.mul_sum, pmf_sum_coe, mul_one]
    rw [h1]
    rw [ENNReal.toReal_sum fun y_bf _ ↦ by
      refine ne_top_of_le_ne_top
        (b := (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf) (PMF.apply_ne_top _ _) ?_
      calc (∑' ξ : PMF X, ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf *
            metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ) *
            (π t ξ y_bf a_t * ξ x_t))
        _ ≤ ∑' ξ : PMF X, ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf *
            metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ) * 1 := by
          refine tsum_le_tsum fun ξ ↦ mul_le_mul_right
            (mul_le_one' ((π t ξ y_bf).coe_le_one a_t) (ξ.coe_le_one x_t)) _
        _ = (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf := by
          simp_rw [mul_one, ENNReal.tsum_mul_left,
            (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf).tsum_coe, mul_one]]
    refine Finset.sum_congr rfl fun y_bf _ ↦ ?_
    rw [ENNReal.tsum_toReal_eq (fun ξ ↦ ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)))]
    refine tsum_congr fun ξ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp_rw [hmarg, Finset.sum_mul, ← tsum_mul_right]
  refine (Finset.sum_congr rfl fun x_t _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y_bf _ ↦ ?_
  let w (ξ : PMF X) : ℝ := ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal *
    (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ).toReal
  have hsumm : ∀ (x_t : X) (a_t : A), Summable fun ξ : PMF X ↦
      w ξ * ((π t ξ y_bf a_t).toReal * (ξ x_t).toReal) * M.stageCost t.1 x_t a_t := by
    intro x_t a_t
    have hbase : Summable fun ξ : PMF X ↦
        (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ).toReal :=
      ENNReal.summable_toReal (by simp [PMF.tsum_coe])
    refine Summable.of_nonneg_of_le (f := fun ξ : PMF X ↦
        ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal * M.stageCost t.1 x_t a_t *
          (metaBeliefState M t.1 (prefixBeliefObsStrategy t.2.le π) y_bf ξ).toReal)
      (fun ξ ↦ mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) (M.stageCost_nonneg t.1 x_t a_t))
      (fun ξ ↦ ?_) (hbase.mul_left _)
    have hle1 : (π t ξ y_bf a_t).toReal * (ξ x_t).toReal ≤ 1 := by
      have hπ : (π t ξ y_bf a_t).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((π t ξ y_bf).coe_le_one a_t)
      have hξ : (ξ x_t).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ξ.coe_le_one x_t)
      nlinarith [ENNReal.toReal_nonneg (a := π t ξ y_bf a_t), ENNReal.toReal_nonneg (a := ξ x_t)]
    have hnn : 0 ≤ w ξ * M.stageCost t.1 x_t a_t :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (M.stageCost_nonneg t.1 x_t a_t)
    dsimp only [w] at hnn ⊢; nlinarith
  have hswap_inner : ∀ x_t : X, (∑ a_t : A, ∑' ξ : PMF X,
        w ξ * ((π t ξ y_bf a_t).toReal * (ξ x_t).toReal) * M.stageCost t.1 x_t a_t) =
      ∑' ξ : PMF X, ∑ a_t : A,
        w ξ * ((π t ξ y_bf a_t).toReal * (ξ x_t).toReal) * M.stageCost t.1 x_t a_t :=
    fun x_t ↦ (Summable.tsum_finsetSum fun a_t _ ↦ hsumm x_t a_t).symm
  change (∑ x_t : X, ∑ a_t : A, ∑' ξ : PMF X,
      w ξ * ((π t ξ y_bf a_t).toReal * (ξ x_t).toReal) * M.stageCost t.1 x_t a_t) = _
  simp_rw [hswap_inner]
  rw [← Summable.tsum_finsetSum fun x_t _ ↦ summable_sum fun a_t _ ↦ hsumm x_t a_t]
  refine tsum_congr fun ξ ↦ ?_
  refine Finset.sum_congr rfl fun x_t _ ↦ Finset.sum_congr rfl fun a_t _ ↦ by dsimp only [w]; ring
/-- **Equivalent Average Cost Representation** for any randomized strategy $P \in \mathcal{P}_n$
in terms of $\Pi = \mathrm{RandStrategy.toBeliefObsStrategy}\,M\,P$. -/
theorem expectedTotalCost_eq_metaBeliefState [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : expectedTotalCost M n P =
      ∑ t : Fin n, ∑ y_bf : Fin t.1 → Y, ∑' ξ : PMF X,
        (((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal * (metaBeliefState M t.1
            (prefixBeliefObsStrategy t.2.le (RandStrategy.toBeliefObsStrategy M P))
            y_bf ξ).toReal) * ∑ x_t : X, ∑ a_t : A, M.stageCost t.1 x_t a_t *
            (RandStrategy.toBeliefObsStrategy M P t ξ y_bf a_t).toReal * (ξ x_t).toReal :=
  expectedTotalCost_eq_metaBeliefState_of_consistent
    (isConsistentBeliefObs_toBeliefObsStrategy M P)
/-- **Invariance of expected total cost under belief-observation projection**:
$\mathbf{E}^P\{c_n(A^n, X^n)\} = \mathbf{E}^\Pi\{c_n(A^n, X^n)\}$ where $\Pi =
\mathrm{RandStrategy.toBeliefObsStrategy}\,M\,P$. -/
theorem expectedTotalCost_toRandStrategy_toBeliefObsStrategy
    [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : expectedTotalCost M n
        (BeliefObsStrategy.toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)) =
      expectedTotalCost M n P := by
  rw [expectedTotalCost_eq_metaBeliefState_of_consistent
      (isConsistentBeliefObs_toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)),
    expectedTotalCost_eq_metaBeliefState_of_consistent
      (isConsistentBeliefObs_toBeliefObsStrategy M P)]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun y_bf _ ↦ ?_
  have hobs : (trajPMF M n (BeliefObsStrategy.toRandStrategy M
        (RandStrategy.toBeliefObsStrategy M P))).map (fun ω ↦ histBefore t ω.2.2) y_bf =
      (trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf := by
    change (trajPMF M n (BeliefObsStrategy.toRandStrategy M
        (RandStrategy.toBeliefObsStrategy M P))).map (fun ω ↦ takePrefix t.1 t.2.le ω.2.2) y_bf =
      (trajPMF M n P).map (fun ω ↦ takePrefix t.1 t.2.le ω.2.2) y_bf
    rw [trajPMF_map_takePrefix_obs_of_consistent
        (isConsistentBeliefObs_toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)),
      trajPMF_map_takePrefix_obs_of_consistent (isConsistentBeliefObs_toBeliefObsStrategy M P)]
  rw [hobs]
/-- **Invariance of expected time-averaged cost under belief-observation projection**. -/
theorem expectedAvgCost_toRandStrategy_toBeliefObsStrategy
    [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : expectedAvgCost M n
        (BeliefObsStrategy.toRandStrategy M (RandStrategy.toBeliefObsStrategy M P)) =
      expectedAvgCost M n P := by
  rw [expectedAvgCost_def, expectedAvgCost_def,
    expectedTotalCost_toRandStrategy_toBeliefObsStrategy]
/-- Set $\mathcal{P}_n^\Pi(\kappa)$ of admissible horizon-$n$ belief-observation control
strategies satisfying the average cost constraint $\le \kappa$. -/
def admissibleBeliefObsStrategies [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) : Set (BeliefObsStrategy X A Y n) :=
  {π | expectedAvgCost M n (BeliefObsStrategy.toRandStrategy M π) ≤ κ}
/-- Membership in `admissibleBeliefObsStrategies M n κ`. -/
@[simp, grind =] lemma mem_admissibleBeliefObsStrategies_iff [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) (π : BeliefObsStrategy X A Y n) :
    π ∈ admissibleBeliefObsStrategies M n κ ↔
      expectedAvgCost M n (BeliefObsStrategy.toRandStrategy M π) ≤ κ := Iff.rfl
/-- Finite-horizon information-theoretic control-coding capacity $C_{FB,n}^\Pi(\kappa)$ optimized
over belief-observation strategies $\Pi \in \mathcal{P}_n^\Pi(\kappa)$. -/
def infoCCCapacityBeliefObs [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) : ℝ :=
  sSup ((fun π : BeliefObsStrategy X A Y n ↦
    directedInfo M n (BeliefObsStrategy.toRandStrategy M π)) ''
      admissibleBeliefObsStrategies M n κ)
/-- Definitional unfolding of `infoCCCapacityBeliefObs`. -/
lemma infoCCCapacityBeliefObs_def [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) : infoCCCapacityBeliefObs M n κ =
      sSup ((fun π : BeliefObsStrategy X A Y n ↦
        directedInfo M n (BeliefObsStrategy.toRandStrategy M π)) ''
          admissibleBeliefObsStrategies M n κ) := rfl
/-- The set of achievable directed information payoffs over $\mathcal{P}_n(\kappa)$ coincides with
the set of achievable directed information payoffs over $\mathcal{P}_n^\Pi(\kappa)$. -/
theorem image_directedInfo_admissibleStrategies_eq [Fintype X] [Fintype A] [Nonempty A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) : directedInfo M n '' admissibleStrategies M n κ =
      (fun π : BeliefObsStrategy X A Y n ↦
        directedInfo M n (BeliefObsStrategy.toRandStrategy M π)) ''
          admissibleBeliefObsStrategies M n κ := by
  ext v
  simp only [Set.mem_image, mem_admissibleStrategies_iff, mem_admissibleBeliefObsStrategies_iff]
  refine ⟨fun ⟨P, hP, hv⟩ ↦ ⟨RandStrategy.toBeliefObsStrategy M P, ?_, ?_⟩,
    fun ⟨π, hπ, hv⟩ ↦ ⟨BeliefObsStrategy.toRandStrategy M π, hπ, hv⟩⟩
  · rwa [expectedAvgCost_toRandStrategy_toBeliefObsStrategy]
  · rwa [directedInfo_toRandStrategy_toBeliefObsStrategy]
/-- **Equivalent Control-Coding Capacity Optimization Problem**: $C_{FB,n}(\kappa) =
C_{FB,n}^\Pi(\kappa)$. -/
theorem infoCCCapacityFinite_eq_infoCCCapacityBeliefObs
    [Fintype X] [Fintype A] [Nonempty A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (κ : ℝ) :
    infoCCCapacityFinite M n κ = infoCCCapacityBeliefObs M n κ := by
  rw [infoCCCapacityFinite_def, infoCCCapacityBeliefObs, image_directedInfo_admissibleStrategies_eq]

end EquivalentPayoffAndCost

end Papers.arxiv_2606_17743

end
