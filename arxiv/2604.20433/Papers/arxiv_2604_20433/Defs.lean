module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baroncini, Bahman Gharesifard,
   Giuseppe Notarstefano, "On Reward-Balancing Methods for Reinforcement Learning",
   arXiv:2604.20433, https://arxiv.org/abs/2604.20433v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markov Decision Process Fiber Bundle Framework and Matrix Representations

Foundational definitions and preliminary structural results for Section 3 (`sec:framework`) of
Baroncini, Gharesifard, and Notarstefano (`arXiv:2604.20433`):

1. Action bundle `proj : U → X` with finite state space `X`, finite action space `U`, and
   nonempty action fibers `ActionFiber proj x`, deterministic stationary policies `Policy proj`
   as bundle sections, and comparable, reward-coupled, and model-coupled MDPs.
2. Pullbacks `pullbackReward` and `pullbackTransition`, Bellman operators `bellmanActionVal`,
   `policyBellmanOp`, and `optBellmanOp` on `X → ℝ`, unique Banach fixed points `policyValue` and
   `optValue`, discounted infinite-sum representation, advantage function `advantage`, action-value
   function `qValue`, existence and optimality of deterministic greedy policies `optPolicy`, and
   the fiber-maximum output map `hmax`.
3. Matrix representations `projMatrix`, `policyMatrix`, `transMatrix`, and `policyTransMatrix`,
   invertibility of `1 - γ • Π F` and `1 - γ • F Π` via diagonal dominance (`DiagDominant`),
   and algebraic identities linking `policyValue` and `qValue` to matrix inverses.

## Source correspondence

- `main_on_rb_methods.tex`, Section 3.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2604_20433

section FibersAndPolicies

variable {X U : Type*}

/-- The fiber of actions available at state `x : X` under the bundle projection `proj : U → X`. -/
abbrev ActionFiber (proj : U → X) (x : X) : Type _ := {u : U // proj u = x}

/-- A deterministic stationary policy (DSP) is a section `π : X → U` of `proj : U → X`. -/
@[ext]
structure Policy (proj : U → X) where
  /-- Action chosen at each state. -/
  toFun : X → U
  /-- Section condition `proj (toFun x) = x`. -/
  proj_apply : ∀ x : X, proj (toFun x) = x

instance (proj : U → X) : CoeFun (Policy proj) (fun _ ↦ X → U) where
  coe := Policy.toFun

lemma Policy.proj_coe {proj : U → X} (π : Policy proj) (x : X) : proj (π x) = x :=
  π.proj_apply x

/-- Equivalence between `Policy proj` and dependent sections `(x : X) → ActionFiber proj x`. -/
def policyEquivSection (proj : U → X) :
    Policy proj ≃ ((x : X) → ActionFiber proj x) where
  toFun π x := ⟨π x, π.proj_apply x⟩
  invFun s := ⟨fun x ↦ (s x).1, fun x ↦ (s x).2⟩
  left_inv π := by ext x; rfl
  right_inv s := by ext x; rfl

noncomputable instance instFintypePolicy [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) : Fintype (Policy proj) :=
  Fintype.ofEquiv ((x : X) → ActionFiber proj x) (policyEquivSection proj).symm

instance instNonemptyPolicy (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] :
    Nonempty (Policy proj) :=
  ⟨⟨fun x ↦ (Classical.arbitrary (ActionFiber proj x)).1,
    fun x ↦ (Classical.arbitrary (ActionFiber proj x)).2⟩⟩

/-- Canonical `Finset` of actions in the fiber of state `x`. -/
def fiberFinset [Fintype U] [DecidableEq X] (proj : U → X) (x : X) : Finset U :=
  Finset.univ.filter fun u ↦ proj u = x

lemma fiberFinset_def [Fintype U] [DecidableEq X] (proj : U → X) (x : X) :
    fiberFinset proj x = Finset.univ.filter fun u ↦ proj u = x := (rfl)

@[simp]
lemma mem_fiberFinset [Fintype U] [DecidableEq X] {proj : U → X} {x : X} {u : U} :
    u ∈ fiberFinset proj x ↔ proj u = x := by
  simp [fiberFinset]

lemma fiberFinset_nonempty [Fintype U] [DecidableEq X] (proj : U → X)
    [h : ∀ x, Nonempty (ActionFiber proj x)] (x : X) : (fiberFinset proj x).Nonempty := by
  obtain ⟨⟨u, hu⟩⟩ := h x
  exact ⟨u, mem_fiberFinset.mpr hu⟩

/-- A bijective bundle map between `proj₁ : U₁ → X₁` and `proj₂ : U₂ → X₂` consists of a
bijection `actEquiv : U₁ ≃ U₂` and a base map `stateMap : X₁ → X₂` with
`proj₂ ∘ actEquiv = stateMap ∘ proj₁`. -/
structure BundleIso {X₁ U₁ X₂ U₂ : Type*} (proj₁ : U₁ → X₁) (proj₂ : U₂ → X₂) where
  /-- Bijection between action spaces. -/
  actEquiv : U₁ ≃ U₂
  /-- Map between state spaces. -/
  stateMap : X₁ → X₂
  /-- Bundle projection compatibility. -/
  comm : ∀ u : U₁, proj₂ (actEquiv u) = stateMap (proj₁ u)

/-- Two MDPs with action bundles `proj₁` and `proj₂` are comparable iff there exists a bijective
bundle map between their action spaces. -/
def IsComparableMDP {X₁ U₁ X₂ U₂ : Type*} (proj₁ : U₁ → X₁) (proj₂ : U₂ → X₂) : Prop :=
  Nonempty (BundleIso proj₁ proj₂)

lemma isComparableMDP_def {X₁ U₁ X₂ U₂ : Type*} (proj₁ : U₁ → X₁) (proj₂ : U₂ → X₂) :
    IsComparableMDP proj₁ proj₂ = Nonempty (BundleIso proj₁ proj₂) := (rfl)

/-- Two comparable MDPs are reward-coupled iff their reward functions agree along a bijective
bundle map. -/
def IsRewardCoupled {X₁ U₁ X₂ U₂ : Type*} (proj₁ : U₁ → X₁) (r₁ : U₁ → ℝ)
    (proj₂ : U₂ → X₂) (r₂ : U₂ → ℝ) : Prop :=
  ∃ e : BundleIso proj₁ proj₂, ∀ u : U₁, r₂ (e.actEquiv u) = r₁ u

lemma isRewardCoupled_def {X₁ U₁ X₂ U₂ : Type*} (proj₁ : U₁ → X₁) (r₁ : U₁ → ℝ)
    (proj₂ : U₂ → X₂) (r₂ : U₂ → ℝ) :
    IsRewardCoupled proj₁ r₁ proj₂ r₂ =
      (∃ e : BundleIso proj₁ proj₂, ∀ u : U₁, r₂ (e.actEquiv u) = r₁ u) := (rfl)

/-- Two comparable MDPs are model-coupled iff they share the same discount factor and their
transition probabilities agree along a bijective bundle map with bijective state map. -/
def IsModelCoupled {X₁ U₁ X₂ U₂ : Type*} (proj₁ : U₁ → X₁) (γ₁ : ℝ) (f₁ : U₁ → PMF X₁)
    (proj₂ : U₂ → X₂) (γ₂ : ℝ) (f₂ : U₂ → PMF X₂) : Prop :=
  γ₁ = γ₂ ∧ ∃ e : BundleIso proj₁ proj₂, Function.Bijective e.stateMap ∧
    ∀ (x : X₁) (u : U₁), f₂ (e.actEquiv u) (e.stateMap x) = f₁ u x

lemma isModelCoupled_def {X₁ U₁ X₂ U₂ : Type*} (proj₁ : U₁ → X₁) (γ₁ : ℝ) (f₁ : U₁ → PMF X₁)
    (proj₂ : U₂ → X₂) (γ₂ : ℝ) (f₂ : U₂ → PMF X₂) :
    IsModelCoupled proj₁ γ₁ f₁ proj₂ γ₂ f₂ =
      (γ₁ = γ₂ ∧ ∃ e : BundleIso proj₁ proj₂, Function.Bijective e.stateMap ∧
        ∀ (x : X₁) (u : U₁), f₂ (e.actEquiv u) (e.stateMap x) = f₁ u x) := (rfl)

/-- Pullback of a reward function `r : U → ℝ` along a policy `π : Policy proj`. -/
def pullbackReward {proj : U → X} (r : U → ℝ) (π : Policy proj) : X → ℝ :=
  fun x ↦ r (π x)

lemma pullbackReward_def {proj : U → X} (r : U → ℝ) (π : Policy proj) :
    pullbackReward r π = fun x ↦ r (π x) := (rfl)

@[simp, grind =]
lemma pullbackReward_apply {proj : U → X} (r : U → ℝ) (π : Policy proj) (x : X) :
    pullbackReward r π x = r (π x) := (rfl)

/-- Pullback of a transition function `f : U → PMF X` along a policy `π : Policy proj`. -/
def pullbackTransition {proj : U → X} (f : U → PMF X) (π : Policy proj) : X → PMF X :=
  fun x ↦ f (π x)

lemma pullbackTransition_def {proj : U → X} (f : U → PMF X) (π : Policy proj) :
    pullbackTransition f π = fun x ↦ f (π x) := (rfl)

@[simp, grind =]
lemma pullbackTransition_apply {proj : U → X} (f : U → PMF X) (π : Policy proj) (x : X) :
    pullbackTransition f π x = f (π x) := (rfl)

end FibersAndPolicies

section BellmanDefs

variable {X U : Type*} [Fintype X]

/-- Action-level Bellman evaluation `r u + γ * ∑ z : X, (f u z).toReal * v z`. -/
def bellmanActionVal (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ) (u : U) : ℝ :=
  r u + γ * ∑ z : X, (f u z).toReal * v z

lemma bellmanActionVal_def (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ) (u : U) :
    bellmanActionVal f r γ v u = r u + γ * ∑ z : X, (f u z).toReal * v z := (rfl)

lemma bellmanActionVal_add_const (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ) (c : ℝ)
    (u : U) :
    bellmanActionVal f r γ (v + Function.const X c) u = bellmanActionVal f r γ v u + γ * c := by
  simp only [bellmanActionVal, Pi.add_apply, Function.const_apply, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  ring

lemma bellmanActionVal_mono (f : U → PMF X) (r : U → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {v w : X → ℝ} (hvw : v ≤ w) (u : U) :
    bellmanActionVal f r γ v u ≤ bellmanActionVal f r γ w u := by
  rw [bellmanActionVal_def, bellmanActionVal_def]
  gcongr with z
  exact hvw z

/-- Policy Bellman operator `(T_π v)(x) = r(π x) + γ * ∑ z, f(π x)(z) * v(z)`. -/
def policyBellmanOp (proj : U → X) (f : U → PMF X) (r : U → ℝ) (γ : ℝ)
    (π : Policy proj) (v : X → ℝ) : X → ℝ :=
  fun x ↦ bellmanActionVal f r γ v (π x)

lemma policyBellmanOp_def (proj : U → X) (f : U → PMF X) (r : U → ℝ) (γ : ℝ)
    (π : Policy proj) (v : X → ℝ) :
    policyBellmanOp proj f r γ π v = fun x ↦ bellmanActionVal f r γ v (π x) := (rfl)

@[simp, grind =]
lemma policyBellmanOp_apply (proj : U → X) (f : U → PMF X) (r : U → ℝ) (γ : ℝ)
    (π : Policy proj) (v : X → ℝ) (x : X) :
    policyBellmanOp proj f r γ π v x = bellmanActionVal f r γ v (π x) := (rfl)

lemma policyBellmanOp_mono (proj : U → X) (f : U → PMF X) (r : U → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : Policy proj) : Monotone (policyBellmanOp proj f r γ π) :=
  fun _ _ hvw x ↦ bellmanActionVal_mono f r hγ₀ hvw (π x)

lemma policyBellmanOp_add_const (proj : U → X) (f : U → PMF X) (r : U → ℝ) (γ : ℝ)
    (π : Policy proj) (v : X → ℝ) (c : ℝ) :
    policyBellmanOp proj f r γ π (v + Function.const X c) =
      policyBellmanOp proj f r γ π v + Function.const X (γ * c) :=
  funext fun x ↦ bellmanActionVal_add_const f r γ v c (π x)

end BellmanDefs

section BellmanOptAndContractions

variable {X U : Type*} [Fintype X] [Fintype U]

/-- Optimal Bellman operator `(T v)(x) = max_{u ∈ U_x} (r u + γ * ∑ z, f u z * v z)`. -/
def optBellmanOp [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ) : X → ℝ :=
  fun x ↦ (fiberFinset proj x).sup' (fiberFinset_nonempty proj x) (bellmanActionVal f r γ v)

lemma optBellmanOp_def [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ) :
    optBellmanOp proj f r γ v = fun x ↦
      (fiberFinset proj x).sup' (fiberFinset_nonempty proj x) (bellmanActionVal f r γ v) := (rfl)

@[simp, grind =]
lemma optBellmanOp_apply [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ) (x : X) :
    optBellmanOp proj f r γ v x =
      (fiberFinset proj x).sup' (fiberFinset_nonempty proj x) (bellmanActionVal f r γ v) := (rfl)

lemma bellmanActionVal_le_optBellmanOp [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ)
    {x : X} {u : U} (hu : proj u = x) :
    bellmanActionVal f r γ v u ≤ optBellmanOp proj f r γ v x :=
  Finset.le_sup' (bellmanActionVal f r γ v) (mem_fiberFinset.mpr hu)

lemma policyBellmanOp_le_optBellmanOp [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (r : U → ℝ) (γ : ℝ)
    (π : Policy proj) (v : X → ℝ) :
    policyBellmanOp proj f r γ π v ≤ optBellmanOp proj f r γ v :=
  fun x ↦ bellmanActionVal_le_optBellmanOp proj f r γ v (π.proj_apply x)

lemma optBellmanOp_mono [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (r : U → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (optBellmanOp proj f r γ) :=
  fun _ w hvw x ↦ Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦
    (bellmanActionVal_mono f r hγ₀ hvw u).trans
      (bellmanActionVal_le_optBellmanOp proj f r γ w (mem_fiberFinset.mp hu))

lemma optBellmanOp_add_const [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ) (c : ℝ) :
    optBellmanOp proj f r γ (v + Function.const X c) =
      optBellmanOp proj f r γ v + Function.const X (γ * c) := by
  ext x
  apply le_antisymm
  · refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
    rw [bellmanActionVal_add_const, Pi.add_apply, Function.const_apply]
    linarith [bellmanActionVal_le_optBellmanOp proj f r γ v (mem_fiberFinset.mp hu)]
  · obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x)
      (bellmanActionVal f r γ v)
    rw [Pi.add_apply, Function.const_apply, optBellmanOp_apply, hmax, ← bellmanActionVal_add_const]
    exact bellmanActionVal_le_optBellmanOp proj f r γ (v + Function.const X c)
      (mem_fiberFinset.mp hu)

private lemma norm_op_sub_le_of_mono_add_const {T : (X → ℝ) → (X → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : Monotone T)
    (hshift : ∀ (v : X → ℝ) (c : ℝ), T (v + Function.const X c) = T v + Function.const X (γ * c))
    (v w : X → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun x ↦ ?_
  have hvw : v ≤ w + Function.const X ‖v - w‖ := fun z ↦ by
    have hn : ‖(v - w) z‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) z
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (v z - w z)]
  have hwv : w ≤ v + Function.const X ‖v - w‖ := fun z ↦ by
    have hn : ‖(v - w) z‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) z
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (w z - v z)]
  have hup := hmono hvw x
  have hlo := hmono hwv x
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma contractingWith_of_norm_sub_le {T : (X → ℝ) → (X → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hnorm : ∀ v w : X → ℝ, ‖T v - T w‖ ≤ γ * ‖v - w‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (T v) (T w) ≤ γ * dist v w
  simpa only [dist_eq_norm] using hnorm v w

omit [Fintype U] in
theorem norm_policyBellmanOp_sub_le (proj : U → X) (f : U → PMF X) (r : U → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (π : Policy proj) (v w : X → ℝ) :
    ‖policyBellmanOp proj f r γ π v - policyBellmanOp proj f r γ π w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (policyBellmanOp_mono proj f r hγ₀ π)
    (policyBellmanOp_add_const proj f r γ π) v w

omit [Fintype U] in
theorem contractingWith_policyBellmanOp (proj : U → X) (f : U → PMF X) (r : U → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy proj) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (policyBellmanOp proj f r γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_policyBellmanOp_sub_le proj f r hγ₀ π)

theorem norm_optBellmanOp_sub_le [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (r : U → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (v w : X → ℝ) :
    ‖optBellmanOp proj f r γ v - optBellmanOp proj f r γ w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (optBellmanOp_mono proj f r hγ₀)
    (optBellmanOp_add_const proj f r γ) v w

theorem contractingWith_optBellmanOp [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (r : U → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (optBellmanOp proj f r γ) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_optBellmanOp_sub_le proj f r hγ₀)

end BellmanOptAndContractions

section ValueFunctions

variable {X U : Type*} [Fintype X]

/-- Value function `v_{π, r}` of a deterministic stationary policy `π`, defined as the unique
fixed point of `policyBellmanOp proj f r γ π`. -/
def policyValue (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) : X → ℝ :=
  (contractingWith_policyBellmanOp proj f r hγ₀ hγ₁ π).fixedPoint
    (policyBellmanOp proj f r γ π)

lemma policyValue_def (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) :
    policyValue proj f hγ₀ hγ₁ r π =
      (contractingWith_policyBellmanOp proj f r hγ₀ hγ₁ π).fixedPoint
        (policyBellmanOp proj f r γ π) := (rfl)

@[simp, grind =]
theorem policyBellmanOp_policyValue (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) :
    policyBellmanOp proj f r γ π (policyValue proj f hγ₀ hγ₁ r π) =
      policyValue proj f hγ₀ hγ₁ r π :=
  (contractingWith_policyBellmanOp proj f r hγ₀ hγ₁ π).fixedPoint_isFixedPt

theorem policyValue_eq_bellman (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) (x : X) :
    policyValue proj f hγ₀ hγ₁ r π x =
      r (π x) + γ * ∑ z : X, (f (π x) z).toReal * policyValue proj f hγ₀ hγ₁ r π z := by
  have h := congr_fun (policyBellmanOp_policyValue proj f hγ₀ hγ₁ r π) x
  simpa [policyBellmanOp_apply, bellmanActionVal_def] using h.symm

theorem policyValue_unique (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) {v : X → ℝ} (hv : policyBellmanOp proj f r γ π v = v) :
    v = policyValue proj f hγ₀ hγ₁ r π :=
  (contractingWith_policyBellmanOp proj f r hγ₀ hγ₁ π).fixedPoint_unique hv

theorem le_policyValue_of_le_policyBellmanOp (proj : U → X) (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) {v : X → ℝ}
    (hv : v ≤ policyBellmanOp proj f r γ π v) :
    v ≤ policyValue proj f hγ₀ hγ₁ r π := by
  have hiter : ∀ n : ℕ, v ≤ (policyBellmanOp proj f r γ π)^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hv.trans (policyBellmanOp_mono proj f r hγ₀ π ih)
  intro x
  exact ge_of_tendsto' ((continuous_apply x).tendsto _ |>.comp
    ((contractingWith_policyBellmanOp proj f r hγ₀ hγ₁ π).tendsto_iterate_fixedPoint v)) fun n ↦
    hiter n x

/-- Optimal value function `v^*_r`, defined as the unique fixed point of `optBellmanOp`. -/
def optValue [Fintype U] [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) : X → ℝ :=
  (contractingWith_optBellmanOp proj f r hγ₀ hγ₁).fixedPoint (optBellmanOp proj f r γ)

lemma optValue_def [Fintype U] [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    optValue proj f hγ₀ hγ₁ r =
      (contractingWith_optBellmanOp proj f r hγ₀ hγ₁).fixedPoint
        (optBellmanOp proj f r γ) := (rfl)

@[simp, grind =]
theorem optBellmanOp_optValue [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) :
    optBellmanOp proj f r γ (optValue proj f hγ₀ hγ₁ r) = optValue proj f hγ₀ hγ₁ r :=
  (contractingWith_optBellmanOp proj f r hγ₀ hγ₁).fixedPoint_isFixedPt

theorem optValue_unique [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) {v : X → ℝ} (hv : optBellmanOp proj f r γ v = v) :
    v = optValue proj f hγ₀ hγ₁ r :=
  (contractingWith_optBellmanOp proj f r hγ₀ hγ₁).fixedPoint_unique hv

theorem optValue_le_of_optBellmanOp_le [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) {v : X → ℝ} (hv : optBellmanOp proj f r γ v ≤ v) :
    optValue proj f hγ₀ hγ₁ r ≤ v := by
  have hiter : ∀ n : ℕ, (optBellmanOp proj f r γ)^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (optBellmanOp_mono proj f r hγ₀ ih).trans hv
  intro x
  exact le_of_tendsto' ((continuous_apply x).tendsto _ |>.comp
    ((contractingWith_optBellmanOp proj f r hγ₀ hγ₁).tendsto_iterate_fixedPoint v)) fun n ↦
    hiter n x

/-- Canonical greedy policy with respect to a value vector `v : X → ℝ`. -/
def greedyPolicy [Fintype U] [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ) : Policy proj where
  toFun x := (Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x)
    (bellmanActionVal f r γ v)).choose
  proj_apply x := mem_fiberFinset.mp (Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x)
    (bellmanActionVal f r γ v)).choose_spec.1

lemma greedyPolicy_apply_eq [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (r : U → ℝ) (γ : ℝ) (v : X → ℝ) :
    policyBellmanOp proj f r γ (greedyPolicy proj f r γ v) v = optBellmanOp proj f r γ v := by
  ext x
  exact (Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x)
    (bellmanActionVal f r γ v)).choose_spec.2.symm

/-- Canonical optimal deterministic stationary policy `π^*` maximizing expected return. -/
def optPolicy [Fintype U] [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) : Policy proj :=
  greedyPolicy proj f r γ (optValue proj f hγ₀ hγ₁ r)

theorem policyValue_optPolicy [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) :
    policyValue proj f hγ₀ hγ₁ r (optPolicy proj f hγ₀ hγ₁ r) = optValue proj f hγ₀ hγ₁ r := by
  symm
  apply policyValue_unique
  rw [optPolicy, greedyPolicy_apply_eq, optBellmanOp_optValue]

theorem policyValue_le_optValue [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) :
    policyValue proj f hγ₀ hγ₁ r π ≤ optValue proj f hγ₀ hγ₁ r := by
  have hle : policyValue proj f hγ₀ hγ₁ r π ≤
      optBellmanOp proj f r γ (policyValue proj f hγ₀ hγ₁ r π) := by
    calc policyValue proj f hγ₀ hγ₁ r π
        = policyBellmanOp proj f r γ π (policyValue proj f hγ₀ hγ₁ r π) :=
          (policyBellmanOp_policyValue proj f hγ₀ hγ₁ r π).symm
      _ ≤ optBellmanOp proj f r γ (policyValue proj f hγ₀ hγ₁ r π) :=
          policyBellmanOp_le_optBellmanOp proj f r γ π _
  have hiter : ∀ n : ℕ,
      policyValue proj f hγ₀ hγ₁ r π ≤ (optBellmanOp proj f r γ)^[n]
        (policyValue proj f hγ₀ hγ₁ r π) := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hle.trans (optBellmanOp_mono proj f r hγ₀ ih)
  intro x
  exact ge_of_tendsto' ((continuous_apply x).tendsto _ |>.comp
    ((contractingWith_optBellmanOp proj f r hγ₀ hγ₁).tendsto_iterate_fixedPoint
      (policyValue proj f hγ₀ hγ₁ r π))) fun n ↦ hiter n x

/-- Puterman Theorem 7.1.9: existence of an optimal deterministic stationary policy. -/
theorem exists_optPolicy [Finite U] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    ∃ π_star : Policy proj, ∀ (π : Policy proj) (x : X),
      policyValue proj f hγ₀ hγ₁ r π x ≤ policyValue proj f hγ₀ hγ₁ r π_star x := by
  classical
  have : Fintype U := Fintype.ofFinite U
  refine ⟨optPolicy proj f hγ₀ hγ₁ r, fun π x ↦ ?_⟩
  rw [policyValue_optPolicy]
  exact policyValue_le_optValue proj f hγ₀ hγ₁ r π x

theorem policyValue_le_of_policyBellmanOp_le (proj : U → X) (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) {v : X → ℝ}
    (hv : policyBellmanOp proj f r γ π v ≤ v) :
    policyValue proj f hγ₀ hγ₁ r π ≤ v := by
  have hiter : ∀ n : ℕ, (policyBellmanOp proj f r γ π)^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (policyBellmanOp_mono proj f r hγ₀ π ih).trans hv
  intro x
  exact le_of_tendsto' ((continuous_apply x).tendsto _ |>.comp
    ((contractingWith_policyBellmanOp proj f r hγ₀ hγ₁ π).tendsto_iterate_fixedPoint v))
    fun n ↦ hiter n x

theorem le_optValue_of_le_optBellmanOp [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) {v : X → ℝ} (hv : v ≤ optBellmanOp proj f r γ v) :
    v ≤ optValue proj f hγ₀ hγ₁ r := by
  have hiter : ∀ n : ℕ, v ≤ (optBellmanOp proj f r γ)^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hv.trans (optBellmanOp_mono proj f r hγ₀ ih)
  intro x
  exact ge_of_tendsto' ((continuous_apply x).tendsto _ |>.comp
    ((contractingWith_optBellmanOp proj f r hγ₀ hγ₁).tendsto_iterate_fixedPoint v))
    fun n ↦ hiter n x

theorem policyValue_mono_reward (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {r₁ r₂ : U → ℝ} (hr : r₁ ≤ r₂) (π : Policy proj) :
    policyValue proj f hγ₀ hγ₁ r₁ π ≤ policyValue proj f hγ₀ hγ₁ r₂ π := by
  refine le_policyValue_of_le_policyBellmanOp proj f hγ₀ hγ₁ r₂ π fun x ↦ ?_
  calc policyValue proj f hγ₀ hγ₁ r₁ π x
      = r₁ (π x) + γ * ∑ z : X, (f (π x) z).toReal * policyValue proj f hγ₀ hγ₁ r₁ π z :=
        policyValue_eq_bellman proj f hγ₀ hγ₁ r₁ π x
    _ ≤ r₂ (π x) + γ * ∑ z : X, (f (π x) z).toReal * policyValue proj f hγ₀ hγ₁ r₁ π z := by
        gcongr; exact hr (π x)
    _ = policyBellmanOp proj f r₂ γ π (policyValue proj f hγ₀ hγ₁ r₁ π) x := rfl

theorem optValue_mono_reward [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₁ r₂ : U → ℝ} (hr : r₁ ≤ r₂) :
    optValue proj f hγ₀ hγ₁ r₁ ≤ optValue proj f hγ₀ hγ₁ r₂ := by
  refine optValue_le_of_optBellmanOp_le proj f hγ₀ hγ₁ r₁ fun x ↦ ?_
  calc optBellmanOp proj f r₁ γ (optValue proj f hγ₀ hγ₁ r₂) x
      ≤ optBellmanOp proj f r₂ γ (optValue proj f hγ₀ hγ₁ r₂) x := by
        refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
        have hle : bellmanActionVal f r₁ γ (optValue proj f hγ₀ hγ₁ r₂) u ≤
            bellmanActionVal f r₂ γ (optValue proj f hγ₀ hγ₁ r₂) u := by
          rw [bellmanActionVal_def, bellmanActionVal_def]
          gcongr; exact hr u
        exact hle.trans (bellmanActionVal_le_optBellmanOp proj f r₂ γ _ (mem_fiberFinset.mp hu))
    _ = optValue proj f hγ₀ hγ₁ r₂ x :=
        congr_fun (optBellmanOp_optValue proj f hγ₀ hγ₁ r₂) x

theorem policyValue_nonpos_of_nonpos (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {r : U → ℝ} (hr : ∀ u, r u ≤ 0) (π : Policy proj) :
    policyValue proj f hγ₀ hγ₁ r π ≤ 0 := by
  refine policyValue_le_of_policyBellmanOp_le proj f hγ₀ hγ₁ r π fun x ↦ ?_
  simpa [policyBellmanOp_apply, bellmanActionVal_def] using hr (π x)

theorem policyValue_eq_zero_of_reward_eq_zero (proj : U → X) (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : Policy proj) :
    policyValue proj f hγ₀ hγ₁ 0 π = 0 := by
  symm
  refine policyValue_unique proj f hγ₀ hγ₁ 0 π ?_
  ext x
  simp [policyBellmanOp_apply, bellmanActionVal_def]

theorem norm_iterate_optBellmanOp_sub_optValue_le [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (v₀ : X → ℝ) (k : ℕ) :
    ‖(optBellmanOp proj f r γ)^[k] v₀ - optValue proj f hγ₀ hγ₁ r‖ ≤
      γ ^ k / (1 - γ) * ‖optBellmanOp proj f r γ v₀ - v₀‖ := by
  have h := (contractingWith_optBellmanOp proj f r hγ₀ hγ₁).apriori_dist_iterate_fixedPoint_le
    v₀ k
  change dist ((optBellmanOp proj f r γ)^[k] v₀) (optValue proj f hγ₀ hγ₁ r) ≤
    dist v₀ (optBellmanOp proj f r γ v₀) * γ ^ k / (1 - γ) at h
  rw [dist_eq_norm, dist_comm v₀, dist_eq_norm] at h
  exact h.trans_eq (by ring)

theorem norm_policyValue_sub_le [Fintype U] (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r₁ r₂ : U → ℝ) (π : Policy proj) :
    ‖policyValue proj f hγ₀ hγ₁ r₁ π - policyValue proj f hγ₀ hγ₁ r₂ π‖ ≤
      ‖r₁ - r₂‖ / (1 - γ) := by
  let v₂ := policyValue proj f hγ₀ hγ₁ r₂ π
  have h := (contractingWith_policyBellmanOp proj f r₁ hγ₀ hγ₁ π).apriori_dist_iterate_fixedPoint_le
    v₂ 0
  simp only [Function.iterate_zero, id_eq, pow_zero, mul_one] at h
  change dist v₂ (policyValue proj f hγ₀ hγ₁ r₁ π) ≤
    dist v₂ (policyBellmanOp proj f r₁ γ π v₂) / (1 - γ) at h
  rw [dist_comm v₂, dist_eq_norm, dist_comm v₂, dist_eq_norm] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hγ₁.le))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x ↦ ?_
  have hfix : policyBellmanOp proj f r₂ γ π v₂ x = v₂ x :=
    congr_fun (policyBellmanOp_policyValue proj f hγ₀ hγ₁ r₂ π) x
  rw [Pi.sub_apply, ← hfix, policyBellmanOp_apply, policyBellmanOp_apply,
    bellmanActionVal_def, bellmanActionVal_def]
  have hdiff : r₁ (π x) + γ * ∑ z : X, (f (π x) z).toReal * v₂ z -
      (r₂ (π x) + γ * ∑ z : X, (f (π x) z).toReal * v₂ z) = (r₁ - r₂) (π x) := by
    simp only [Pi.sub_apply]; ring
  rw [hdiff]
  exact norm_le_pi_norm (r₁ - r₂) (π x)

theorem norm_optValue_sub_le [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₁ r₂ : U → ℝ) :
    ‖optValue proj f hγ₀ hγ₁ r₁ - optValue proj f hγ₀ hγ₁ r₂‖ ≤ ‖r₁ - r₂‖ / (1 - γ) := by
  let v₂ := optValue proj f hγ₀ hγ₁ r₂
  have h := (contractingWith_optBellmanOp proj f r₁ hγ₀ hγ₁).apriori_dist_iterate_fixedPoint_le
    v₂ 0
  simp only [Function.iterate_zero, id_eq, pow_zero, mul_one] at h
  change dist v₂ (optValue proj f hγ₀ hγ₁ r₁) ≤
    dist v₂ (optBellmanOp proj f r₁ γ v₂) / (1 - γ) at h
  rw [dist_comm v₂, dist_eq_norm, dist_comm v₂, dist_eq_norm] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hγ₁.le))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x ↦ ?_
  have hfix : optBellmanOp proj f r₂ γ v₂ x = v₂ x :=
    congr_fun (optBellmanOp_optValue proj f hγ₀ hγ₁ r₂) x
  rw [Pi.sub_apply, ← hfix, Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · rw [optBellmanOp_apply, sub_le_iff_le_add]
    refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
    have hru : r₁ u - r₂ u ≤ ‖r₁ - r₂‖ := by
      have hn := norm_le_pi_norm (r₁ - r₂) u
      rw [Pi.sub_apply, Real.norm_eq_abs] at hn
      exact (le_abs_self _).trans hn
    have hbell : bellmanActionVal f r₁ γ v₂ u ≤ bellmanActionVal f r₂ γ v₂ u + ‖r₁ - r₂‖ := by
      rw [bellmanActionVal_def, bellmanActionVal_def]; linarith
    have hopt := bellmanActionVal_le_optBellmanOp proj f r₂ γ v₂ (mem_fiberFinset.mp hu)
    linarith
  · rw [optBellmanOp_apply, sub_le_iff_le_add]
    refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
    have hru : r₂ u - r₁ u ≤ ‖r₁ - r₂‖ := by
      have hn := norm_le_pi_norm (r₁ - r₂) u
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
      exact (le_abs_self _).trans hn
    have hbell : bellmanActionVal f r₂ γ v₂ u ≤ bellmanActionVal f r₁ γ v₂ u + ‖r₁ - r₂‖ := by
      rw [bellmanActionVal_def, bellmanActionVal_def]; linarith
    have hopt := bellmanActionVal_le_optBellmanOp proj f r₁ γ v₂ (mem_fiberFinset.mp hu)
    linarith

/-- Advantage function `adv_{π, r}(u) = r(u) + γ ∑_z f(u)(z) v_{π, r}(z) - v_{π, r}(proj u)`. -/
def advantage (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) (u : U) : ℝ :=
  bellmanActionVal f r γ (policyValue proj f hγ₀ hγ₁ r π) u -
    policyValue proj f hγ₀ hγ₁ r π (proj u)

lemma advantage_def (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) (u : U) :
    advantage proj f hγ₀ hγ₁ r π u =
      bellmanActionVal f r γ (policyValue proj f hγ₀ hγ₁ r π) u -
        policyValue proj f hγ₀ hγ₁ r π (proj u) := (rfl)

@[simp]
theorem advantage_comp_policy (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) (x : X) :
    advantage proj f hγ₀ hγ₁ r π (π x) = 0 := by
  rw [advantage_def, π.proj_coe, ← policyBellmanOp_apply proj f r γ π,
    policyBellmanOp_policyValue, sub_self]

/-- Action-value `Q`-function `q_{π, r} = adv_{π, r} + v_{π, r} ∘ proj`. -/
def qValue (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) (u : U) : ℝ :=
  advantage proj f hγ₀ hγ₁ r π u + policyValue proj f hγ₀ hγ₁ r π (proj u)

lemma qValue_def (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) (u : U) :
    qValue proj f hγ₀ hγ₁ r π u =
      advantage proj f hγ₀ hγ₁ r π u + policyValue proj f hγ₀ hγ₁ r π (proj u) := (rfl)

theorem qValue_eq_bellmanActionVal (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) (u : U) :
    qValue proj f hγ₀ hγ₁ r π u =
      bellmanActionVal f r γ (policyValue proj f hγ₀ hγ₁ r π) u := by
  rw [qValue_def, advantage_def, sub_add_cancel]

@[simp]
theorem qValue_comp_policy (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) (x : X) :
    qValue proj f hγ₀ hγ₁ r π (π x) = policyValue proj f hγ₀ hγ₁ r π x := by
  rw [qValue_def, advantage_comp_policy, zero_add, π.proj_coe]

theorem qValue_eq_bellman (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) (u : U) :
    qValue proj f hγ₀ hγ₁ r π u =
      r u + γ * ∑ z : X, (f u z).toReal * qValue proj f hγ₀ hγ₁ r π (π z) := by
  rw [qValue_eq_bellmanActionVal, bellmanActionVal_def]
  simp_rw [qValue_comp_policy]

end ValueFunctions

section HMax

variable {X U : Type*} [Fintype U] [DecidableEq X] (proj : U → X)
  [hinst : ∀ x, Nonempty (ActionFiber proj x)]

/-- Output map `h_max(r)(x) = max_{u ∈ U_x} r(u)`. -/
def hmax (r : U → ℝ) : X → ℝ :=
  fun x ↦ (fiberFinset proj x).sup' (fiberFinset_nonempty proj x) r

lemma hmax_def (r : U → ℝ) :
    hmax proj r = fun x ↦ (fiberFinset proj x).sup' (fiberFinset_nonempty proj x) r := (rfl)

@[simp, grind =]
lemma hmax_apply (r : U → ℝ) (x : X) :
    hmax proj r x = (fiberFinset proj x).sup' (fiberFinset_nonempty proj x) r := (rfl)

lemma apply_le_hmax (r : U → ℝ) {x : X} {u : U} (hu : proj u = x) : r u ≤ hmax proj r x :=
  Finset.le_sup' r (mem_fiberFinset.mpr hu)

lemma hmax_le_iff (r : U → ℝ) (v : X → ℝ) :
    hmax proj r ≤ v ↔ ∀ u : U, r u ≤ v (proj u) := by
  refine ⟨fun h u ↦ (apply_le_hmax proj r rfl).trans (h (proj u)), fun h x ↦ ?_⟩
  refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
  rw [← mem_fiberFinset.mp hu]
  exact h u

lemma hmax_nonpos_iff (r : U → ℝ) : hmax proj r ≤ 0 ↔ ∀ u : U, r u ≤ 0 := by
  simpa using hmax_le_iff proj r 0

lemma hmax_mono {r₁ r₂ : U → ℝ} (hr : r₁ ≤ r₂) : hmax proj r₁ ≤ hmax proj r₂ :=
  fun _ ↦ Finset.sup'_le (fiberFinset_nonempty proj _) _ fun u hu ↦
    (hr u).trans (apply_le_hmax proj r₂ (mem_fiberFinset.mp hu))

@[simp]
lemma hmax_zero : hmax proj (0 : U → ℝ) = 0 := by
  ext x
  apply le_antisymm
  · exact Finset.sup'_le (fiberFinset_nonempty proj x) _ fun _ _ ↦ le_rfl
  · obtain ⟨u, hu⟩ := hinst x
    exact apply_le_hmax proj 0 hu

lemma hmax_add_comp_proj (r : U → ℝ) (δ : X → ℝ) :
    hmax proj (fun u ↦ r u + δ (proj u)) = fun x ↦ hmax proj r x + δ x := by
  ext x
  apply le_antisymm
  · refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
    rw [mem_fiberFinset.mp hu]
    linarith [apply_le_hmax proj r (mem_fiberFinset.mp hu)]
  · obtain ⟨u, hu, hmaxu⟩ := Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x) r
    have hmem := mem_fiberFinset.mp hu
    rw [hmax_apply, hmaxu]
    simpa [hmem] using apply_le_hmax proj (fun u ↦ r u + δ (proj u)) hmem

lemma exists_policy_apply_eq_hmax (r : U → ℝ) :
    ∃ π : Policy proj, ∀ x : X, r (π x) = hmax proj r x := by
  refine ⟨⟨fun x ↦ (Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x) r).choose,
    fun x ↦ mem_fiberFinset.mp
      (Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x) r).choose_spec.1⟩, fun x ↦ ?_⟩
  exact (Finset.exists_mem_eq_sup' (fiberFinset_nonempty proj x) r).choose_spec.2.symm

lemma norm_hmax_sub_le [Fintype X] (r₁ r₂ : U → ℝ) :
    ‖hmax proj r₁ - hmax proj r₂‖ ≤ ‖r₁ - r₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (r₁ - r₂))).mpr fun x ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · rw [hmax_apply, sub_le_iff_le_add]
    refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
    have hru : r₁ u - r₂ u ≤ ‖r₁ - r₂‖ := by
      have hn := norm_le_pi_norm (r₁ - r₂) u
      rw [Pi.sub_apply, Real.norm_eq_abs] at hn
      exact (le_abs_self _).trans hn
    linarith [apply_le_hmax proj r₂ (mem_fiberFinset.mp hu)]
  · rw [hmax_apply, sub_le_iff_le_add]
    refine Finset.sup'_le (fiberFinset_nonempty proj x) _ fun u hu ↦ ?_
    have hru : r₂ u - r₁ u ≤ ‖r₁ - r₂‖ := by
      have hn := norm_le_pi_norm (r₁ - r₂) u
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
      exact (le_abs_self _).trans hn
    linarith [apply_le_hmax proj r₁ (mem_fiberFinset.mp hu)]

lemma lipschitzWith_hmax [Fintype X] : LipschitzWith 1 (hmax proj) :=
  LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using norm_hmax_sub_le proj r₁ r₂

private lemma continuous_finset_sup'_apply {U : Type*} (s : Finset U) :
    ∀ hs : s.Nonempty, Continuous fun r : U → ℝ ↦ s.sup' hs r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    intro _
    by_cases hs : s.Nonempty
    · have h : (fun r : U → ℝ ↦ (insert a s).sup' (Finset.insert_nonempty a s) r) =
          fun r ↦ max (r a) (s.sup' hs r) := by
        ext r; exact Finset.sup'_insert hs r
      rw [h]
      exact (continuous_apply a).max (ih hs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using continuous_apply a

lemma continuous_hmax : Continuous (hmax proj) :=
  continuous_pi fun x ↦ continuous_finset_sup'_apply (fiberFinset proj x)
    (fiberFinset_nonempty proj x)

end HMax

section HMaxValueBridge

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

lemma optBellmanOp_zero (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    (r : U → ℝ) (γ : ℝ) :
    optBellmanOp proj f r γ 0 = hmax proj r := by
  ext x
  simp [optBellmanOp_apply, hmax_apply, bellmanActionVal_def]

theorem hmax_le_optValue_of_nonneg (proj : U → X) [hinst : ∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (hr : 0 ≤ r) :
    hmax proj r ≤ optValue proj f hγ₀ hγ₁ r := by
  have hv₀ : (0 : X → ℝ) ≤ optValue proj f hγ₀ hγ₁ r := by
    refine le_optValue_of_le_optBellmanOp proj f hγ₀ hγ₁ r ?_
    rw [optBellmanOp_zero]
    exact fun x ↦ by
      obtain ⟨u, hu⟩ := hinst x
      exact (hr u).trans (apply_le_hmax proj r hu)
  rw [← optBellmanOp_zero proj f r γ, ← optBellmanOp_optValue proj f hγ₀ hγ₁ r]
  exact optBellmanOp_mono proj f r hγ₀ hv₀

theorem optValue_nonpos_of_nonpos (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : U → ℝ} (hr : ∀ u, r u ≤ 0) :
    optValue proj f hγ₀ hγ₁ r ≤ 0 := by
  refine optValue_le_of_optBellmanOp_le proj f hγ₀ hγ₁ r ?_
  rw [optBellmanOp_zero, hmax_nonpos_iff]
  exact hr

theorem norm_optValue_sub_hmax_le (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    ‖optValue proj f hγ₀ hγ₁ r - hmax proj r‖ ≤ γ * ‖optValue proj f hγ₀ hγ₁ r‖ := by
  have h := norm_optBellmanOp_sub_le proj f r hγ₀ (optValue proj f hγ₀ hγ₁ r) 0
  rwa [optBellmanOp_optValue, optBellmanOp_zero, sub_zero] at h

end HMaxValueBridge

section MatrixRepresentations

variable {X U : Type*}

/-- Projection matrix `S ∈ ℝ^{U × X}` with `S_{u, x} = 1` if `proj u = x` else `0`. -/
def projMatrix (proj : U → X) : Matrix U X ℝ :=
  Matrix.of fun u x ↦ by classical exact if proj u = x then 1 else 0

@[simp, grind =]
lemma projMatrix_apply [DecidableEq X] (proj : U → X) (u : U) (x : X) :
    projMatrix proj u x = if proj u = x then 1 else 0 := by
  classical
  simp [projMatrix]

lemma projMatrix_mulVec [Fintype X] (proj : U → X) (δ : X → ℝ) (u : U) :
    (projMatrix proj *ᵥ δ) u = δ (proj u) := by
  classical
  simp [Matrix.mulVec, dotProduct, projMatrix_apply]

lemma projMatrix_mulVec_fun [Fintype X] (proj : U → X) (δ : X → ℝ) :
    projMatrix proj *ᵥ δ = fun u ↦ δ (proj u) :=
  funext (projMatrix_mulVec proj δ)

/-- Policy indicator matrix `Π_π ∈ ℝ^{X × U}` with `Π_{x, u} = 1` if `π x = u` else `0`. -/
def policyMatrix {proj : U → X} (π : Policy proj) : Matrix X U ℝ :=
  Matrix.of fun x u ↦ by classical exact if π x = u then 1 else 0

@[simp, grind =]
lemma policyMatrix_apply [DecidableEq U] {proj : U → X} (π : Policy proj) (x : X) (u : U) :
    policyMatrix π x u = if π x = u then 1 else 0 := by
  classical
  simp [policyMatrix]

lemma policyMatrix_mulVec [Fintype U] {proj : U → X} (π : Policy proj) (v : U → ℝ) (x : X) :
    (policyMatrix π *ᵥ v) x = v (π x) := by
  classical
  simp [Matrix.mulVec, dotProduct, policyMatrix_apply]

lemma policyMatrix_mulVec_fun [Fintype U] {proj : U → X} (π : Policy proj) (v : U → ℝ) :
    policyMatrix π *ᵥ v = fun x ↦ v (π x) :=
  funext (policyMatrix_mulVec π v)

lemma policyMatrix_nonneg {proj : U → X} (π : Policy proj) (x : X) (u : U) :
    0 ≤ policyMatrix π x u := by
  classical
  simp only [policyMatrix_apply]; split_ifs <;> norm_num

lemma policyMatrix_row_sum [Fintype U] {proj : U → X} (π : Policy proj) (x : X) :
    ∑ u : U, policyMatrix π x u = 1 := by
  classical
  simp [policyMatrix_apply]

@[simp]
lemma policyMatrix_mul_projMatrix [Fintype U] [DecidableEq X] {proj : U → X} (π : Policy proj) :
    policyMatrix π * projMatrix proj = 1 := by
  classical
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (π x)]
  · simp [π.proj_coe]
  · intro u _ hu
    simp [policyMatrix_apply, hu.symm]
  · intro hmem
    exact absurd (Finset.mem_univ (π x)) hmem

/-- Transition matrix `F_f ∈ ℝ^{U × X}` with `(F_f)_{u, z} = (f u z).toReal`. -/
def transMatrix (f : U → PMF X) : Matrix U X ℝ :=
  Matrix.of fun u z ↦ (f u z).toReal

@[simp, grind =]
lemma transMatrix_apply (f : U → PMF X) (u : U) (z : X) :
    transMatrix f u z = (f u z).toReal := (rfl)

lemma transMatrix_nonneg (f : U → PMF X) (u : U) (z : X) : 0 ≤ transMatrix f u z :=
  ENNReal.toReal_nonneg

lemma transMatrix_row_sum [Fintype X] (f : U → PMF X) (u : U) :
    ∑ z : X, transMatrix f u z = 1 :=
  PMF.sum_toReal_eq_one (f u)

lemma transMatrix_mulVec_apply [Fintype X] (f : U → PMF X) (v : X → ℝ) (u : U) :
    (transMatrix f *ᵥ v) u = ∑ z : X, (f u z).toReal * v z := by
  simp [Matrix.mulVec, dotProduct]

/-- Policy transition matrix `F_π = Π_π * F_f ∈ ℝ^{X × X}`. -/
def policyTransMatrix [Fintype U] {proj : U → X} (f : U → PMF X) (π : Policy proj) :
    Matrix X X ℝ :=
  policyMatrix π * transMatrix f

lemma policyTransMatrix_apply [Fintype U] {proj : U → X} (f : U → PMF X) (π : Policy proj)
    (x z : X) :
    policyTransMatrix f π x z = (f (π x) z).toReal := by
  classical
  simp [policyTransMatrix, Matrix.mul_apply]

lemma policyTransMatrix_mem_rowStochastic [Fintype X] [Fintype U] [DecidableEq X] {proj : U → X}
    (f : U → PMF X) (π : Policy proj) :
    policyTransMatrix f π ∈ Matrix.rowStochastic ℝ X := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun x z ↦ ?_, ?_⟩
  · rw [policyTransMatrix_apply]; exact ENNReal.toReal_nonneg
  · ext x
    simp [Matrix.mulVec, dotProduct, policyTransMatrix_apply, PMF.sum_toReal_eq_one]

/-- Row-stochastic transition matrix induced on `U` by `f` and `π`: `F * Π_π ∈ ℝ^{U × U}`. -/
lemma transMatrix_mul_policyMatrix_mem_rowStochastic [Fintype X] [Fintype U] [DecidableEq U]
    {proj : U → X} (f : U → PMF X) (π : Policy proj) :
    transMatrix f * policyMatrix π ∈ Matrix.rowStochastic ℝ U := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun u v ↦ ?_, ?_⟩
  · classical
    simp only [Matrix.mul_apply, transMatrix_apply, policyMatrix_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  · ext u
    classical
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, transMatrix_apply, policyMatrix_apply,
      Pi.one_apply, mul_one]
    rw [Finset.sum_comm]
    simp [PMF.sum_toReal_eq_one]

lemma rowDomMargin_one_sub_smul_rowStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P ∈ Matrix.rowStochastic ℝ n) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (i : n) :
    1 - γ ≤ (1 - γ • P).rowDomMargin i := by
  have hnn : ∀ a b, 0 ≤ P a b := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP
  have hle1 : ∀ a b, P a b ≤ 1 := fun _ _ ↦ Matrix.le_one_of_mem_rowStochastic hP
  have hrow : ∑ j : n, P i j = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (Matrix.mem_rowStochastic.mp hP).2 i
  have hdiag : 0 ≤ 1 - γ * P i i := by nlinarith [hle1 i i]
  have hoff : (1 - γ • P).offDiagRowSum i = γ * (1 - P i i) := by
    rw [Matrix.offDiagRowSum_def]
    have hsub : ∀ j ∈ Finset.univ.erase i,
        ‖(1 - γ • P) i j‖ = γ * P i j := fun j hj ↦ by
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, Matrix.smul_apply, smul_eq_mul,
        zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hγ₀ (hnn i j))]
    rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hsum := Finset.add_sum_erase Finset.univ (fun j ↦ P i j) (Finset.mem_univ i)
    have herase : ∑ x ∈ Finset.univ.erase i, P i x = 1 - P i i := by linarith
    rw [herase]
  rw [Matrix.rowDomMargin_def, hoff]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, abs_of_nonneg hdiag]
  linarith

theorem isUnit_one_sub_smul_policyTransMatrix [Fintype X] [Fintype U] [DecidableEq X]
    {proj : U → X} (f : U → PMF X) (π : Policy proj) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit (1 - γ • policyTransMatrix f π) :=
  Matrix.isUnit_of_pos_le_rowDomMargin (sub_pos.mpr hγ₁)
    (rowDomMargin_one_sub_smul_rowStochastic (policyTransMatrix_mem_rowStochastic f π) hγ₀ hγ₁)

theorem isUnit_one_sub_smul_transMatrix_mul_policyMatrix [Fintype X] [Fintype U] [DecidableEq U]
    {proj : U → X} (f : U → PMF X) (π : Policy proj) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit (1 - γ • (transMatrix f * policyMatrix π)) :=
  Matrix.isUnit_of_pos_le_rowDomMargin (sub_pos.mpr hγ₁)
    (rowDomMargin_one_sub_smul_rowStochastic
      (transMatrix_mul_policyMatrix_mem_rowStochastic f π) hγ₀ hγ₁)

theorem one_sub_smul_policyTransMatrix_mulVec_policyValue [Fintype X] [Fintype U] [DecidableEq X]
    {proj : U → X} (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ)
    (π : Policy proj) :
    (1 - γ • policyTransMatrix f π) *ᵥ policyValue proj f hγ₀ hγ₁ r π =
      pullbackReward r π := by
  ext x
  have hbell := policyValue_eq_bellman proj f hγ₀ hγ₁ r π x
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, pullbackReward_apply]
  have hmul : (policyTransMatrix f π *ᵥ policyValue proj f hγ₀ hγ₁ r π) x =
      ∑ z : X, (f (π x) z).toReal * policyValue proj f hγ₀ hγ₁ r π z := by
    simp [Matrix.mulVec, dotProduct, policyTransMatrix_apply]
  rw [hmul]
  linarith

theorem policyValue_eq_inv_mulVec [Fintype X] [Fintype U] [DecidableEq X] {proj : U → X}
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) :
    policyValue proj f hγ₀ hγ₁ r π =
      (1 - γ • policyTransMatrix f π)⁻¹ *ᵥ pullbackReward r π := by
  have hunit := isUnit_one_sub_smul_policyTransMatrix f π hγ₀ hγ₁
  have hdet : IsUnit (1 - γ • policyTransMatrix f π).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul := congrArg ((1 - γ • policyTransMatrix f π)⁻¹ *ᵥ ·)
    (one_sub_smul_policyTransMatrix_mulVec_policyValue f hγ₀ hγ₁ r π)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul

theorem one_sub_smul_transMatrix_mul_policyMatrix_mulVec_qValue [Fintype X] [Fintype U]
    [DecidableEq U] {proj : U → X} (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) (π : Policy proj) :
    (1 - γ • (transMatrix f * policyMatrix π)) *ᵥ qValue proj f hγ₀ hγ₁ r π = r := by
  ext u
  have hbell := qValue_eq_bellman proj f hγ₀ hγ₁ r π u
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  have hmul : ((transMatrix f * policyMatrix π) *ᵥ qValue proj f hγ₀ hγ₁ r π) u =
      ∑ z : X, (f u z).toReal * qValue proj f hγ₀ hγ₁ r π (π z) := by
    rw [← Matrix.mulVec_mulVec, policyMatrix_mulVec_fun]
    simp [Matrix.mulVec, dotProduct]
  rw [hmul]
  linarith

theorem qValue_eq_inv_mulVec [Fintype X] [Fintype U] [DecidableEq U] {proj : U → X}
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) :
    qValue proj f hγ₀ hγ₁ r π = (1 - γ • (transMatrix f * policyMatrix π))⁻¹ *ᵥ r := by
  have hunit := isUnit_one_sub_smul_transMatrix_mul_policyMatrix f π hγ₀ hγ₁
  have hdet : IsUnit (1 - γ • (transMatrix f * policyMatrix π)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul := congrArg ((1 - γ • (transMatrix f * policyMatrix π))⁻¹ *ᵥ ·)
    (one_sub_smul_transMatrix_mul_policyMatrix_mulVec_qValue f hγ₀ hγ₁ r π)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul

theorem policyMatrix_mulVec_qValue [Fintype X] [Fintype U] {proj : U → X} (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) :
    policyMatrix π *ᵥ qValue proj f hγ₀ hγ₁ r π = policyValue proj f hγ₀ hγ₁ r π := by
  ext x
  rw [policyMatrix_mulVec, qValue_comp_policy]

/-- Infinite discounted series representation `v_{π, r}(x) = ∑' t, γ^t * (F_π^t r_π)(x)`. -/
theorem policyValue_eq_tsum [Fintype X] [Fintype U] [DecidableEq X] {proj : U → X}
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj)
    (x : X) :
    policyValue proj f hγ₀ hγ₁ r π x =
      ∑' t : ℕ, γ ^ t * ((policyTransMatrix f π ^ t) *ᵥ pullbackReward r π) x := by
  have hst := policyTransMatrix_mem_rowStochastic f π
  have hbound : ∀ t : ℕ, ‖(policyTransMatrix f π ^ t) *ᵥ pullbackReward r π‖ ≤
      ‖pullbackReward r π‖ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦ ?_
      rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
      calc |∑ z : X, policyTransMatrix f π s z * ((policyTransMatrix f π ^ t) *ᵥ
            pullbackReward r π) z|
          ≤ ∑ z : X, |policyTransMatrix f π s z * ((policyTransMatrix f π ^ t) *ᵥ
              pullbackReward r π) z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z : X, policyTransMatrix f π s z * ‖pullbackReward r π‖ := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hst)]
            exact mul_le_mul_of_nonneg_left
              (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ z)).trans ih)
              (Matrix.nonneg_of_mem_rowStochastic hst)
        _ = ‖pullbackReward r π‖ := by
            rw [← Finset.sum_mul]
            have hrow : ∑ z : X, policyTransMatrix f π s z = 1 := by
              simpa [Matrix.mulVec, dotProduct] using
                congr_fun (Matrix.mem_rowStochastic.mp hst).2 s
            rw [hrow, one_mul]
  have hsum : ∀ s : X,
      Summable (fun t : ℕ ↦ γ ^ t * ((policyTransMatrix f π ^ t) *ᵥ pullbackReward r π) s) :=
    fun s ↦ ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right
      ‖pullbackReward r π‖).of_norm_bounded fun t ↦ by
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ₀ t)]
        exact mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm _ s).trans (hbound t)) (pow_nonneg hγ₀ t)
  let v : X → ℝ :=
    fun s ↦ ∑' t : ℕ, γ ^ t * ((policyTransMatrix f π ^ t) *ᵥ pullbackReward r π) s
  have hfix : policyBellmanOp proj f r γ π v = v := by
    ext s
    rw [policyBellmanOp_apply, bellmanActionVal_def]
    have hstep : ∑ z : X, (f (π s) z).toReal * v z =
        ∑' t : ℕ, γ ^ t * ((policyTransMatrix f π ^ (t + 1)) *ᵥ pullbackReward r π) s := by
      simp_rw [v, ← tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun z _ ↦ (hsum z).mul_left _]
      refine tsum_congr fun t ↦ ?_
      calc ∑ z : X, (f (π s) z).toReal *
              (γ ^ t * ((policyTransMatrix f π ^ t) *ᵥ pullbackReward r π) z)
          = γ ^ t * ∑ z : X, policyTransMatrix f π s z *
              ((policyTransMatrix f π ^ t) *ᵥ pullbackReward r π) z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [policyTransMatrix_apply]; ring
        _ = γ ^ t * ((policyTransMatrix f π ^ (t + 1)) *ᵥ pullbackReward r π) s := by
            rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    rw [hstep, ← tsum_mul_left]
    symm
    dsimp only [v]
    rw [(hsum s).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, Matrix.one_mulVec, pullbackReward_apply]
    exact congrArg (r (π s) + ·) (tsum_congr fun t ↦ by rw [pow_succ']; ring)
  exact congr_fun (policyValue_unique proj f hγ₀ hγ₁ r π hfix).symm x

/-- Bridge to `PaperLib.Probability.Decision.MarkovDecisionProcess.Basic` when the action
space is a product `X × A` with `proj = Prod.fst`. -/
theorem policyValue_prod_eq_mdp [Fintype X] {A : Type*} (f : X × A → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : X × A → ℝ) (d : X → A) :
    policyValue Prod.fst f hγ₀ hγ₁ r ⟨fun x ↦ (x, d x), fun _ ↦ rfl⟩ =
      ProbabilityTheory.policyValue (fun x a ↦ f (x, a)) (fun x a ↦ r (x, a)) hγ₀ hγ₁ d := by
  symm
  apply policyValue_unique
  ext x
  rw [policyBellmanOp_apply, bellmanActionVal_def,
    ← ProbabilityTheory.bellmanActionVal_def (fun x a ↦ f (x, a)) (fun x a ↦ r (x, a)),
    ← ProbabilityTheory.policyBellmanOp_apply]
  exact congr_fun
    (ProbabilityTheory.policyBellmanOp_policyValue (fun x a ↦ f (x, a)) (fun x a ↦ r (x, a))
      hγ₀ hγ₁ d) x

end MatrixRepresentations

end Papers.arxiv_2604_20433

end
