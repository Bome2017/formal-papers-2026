module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Lucia Pezzetti, Niklas
   Schmid, Florian Dorfler, John Lygeros, "Bounded Linear Programs for Data-Driven Optimal
   Control via Moment-Matching", arXiv:2608.24709 (v1), https://arxiv.org/abs/2608.24709, DOI:
   https://doi.org/10.1109/LCSYS.2026.3706924. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact Bellman Operators and Linear Programming Reformulation for Optimal Control

This module formalizes Section II of Martinelli et al. (`arXiv:2608.24709v1`), establishing the
discounted infinite-horizon optimal control problem, stationary feedback policies, value and
$Q$-functions, the Bellman operator $\mathcal{F}$ on $Q$-functions, Banach contraction and unique
fixed point $q^\star$, greedy policy extraction, and the exact linear programming reformulation of
the Bellman inequality.

## Main declarations

- `policyTrajectory`, `policyValue`, `optimalValue`, `policyQValue`, `bellmanOp`.
- `bellmanOp_mono`, `le_bellmanOp_iff_forall_le`, `bellmanOpBounded`,
  `contractingWith_bellmanOpBounded`, `optimalQ`, `optimalQ_fixedPoint`,
  `le_optimalQ_of_le_bellmanOp`, `optimalValue_eq_sInf_optimalQ`, `greedyPolicy_isOptimal`.

## Source correspondence

In `L-CSS_Final_Version.tex` (Section II):
- Section II (lines 129–159): `policyTrajectory`, `policyValue`, `optimalValue`, `policyQValue`,
  `bellmanOp`, `contractingWith_bellmanOpBounded`, `optimalQ`, `optimalValue_eq_sInf_optimalQ`,
  and `\eqref{policy_extraction}` (`greedyPolicy_isOptimal`).
- Section II (lines 163–179), `\eqref{NonlinearProgramQfunctions}` and `\eqref{LPdeterministic}`:
  `le_optimalQ_of_le_bellmanOp` ($q \le \mathcal{F}q \implies q \le q^\star$) and
  `le_bellmanOp_iff_forall_le` (exact equivalence between the nonlinear Bellman inequality
  $q(z) \le \mathcal{F}q(z)$ and the relaxed linear constraint
  $q(z) \le \ell(z) + \gamma q(f(z), w)$ for all $(z, w) \in \mathbf{Z} \times \mathbf{U}$).
-/

@[expose] public section

open Filter BoundedContinuousFunction PaperLib
open scoped Topology NNReal

namespace Papers.arxiv_2608_24709

section CoreDefinitions

variable {X U : Type*}

/-- Closed-loop state trajectory `x_0 = x`, `x_{k+1} = f x_k (π x_k)` induced by a stationary
feedback policy `π : X → U` under discrete-time dynamics `f : X → U → X`. -/
def policyTrajectory (f : X → U → X) (π : X → U) (x : X) : ℕ → X
  | 0 => x
  | k + 1 => f (policyTrajectory f π x k) (π (policyTrajectory f π x k))

/-- Definitional recursion for `policyTrajectory`. -/
lemma policyTrajectory_def (f : X → U → X) (π : X → U) (x : X) :
    policyTrajectory f π x = Nat.rec x (fun _ xk ↦ f xk (π xk)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [policyTrajectory, ih]

@[simp, grind =]
lemma policyTrajectory_zero (f : X → U → X) (π : X → U) (x : X) :
    policyTrajectory f π x 0 = x := rfl

@[simp, grind =]
lemma policyTrajectory_succ (f : X → U → X) (π : X → U) (x : X) (k : ℕ) :
    policyTrajectory f π x (k + 1) =
      f (policyTrajectory f π x k) (π (policyTrajectory f π x k)) := rfl

/-- Connection between `policyTrajectory` and `Dynamics.stateRollout`. -/
theorem policyTrajectory_eq_stateRollout (f : X → U → X) (π : X → U) (x : X) :
    policyTrajectory f π x =
      Dynamics.stateRollout (fun _ s u ↦ f s u) x
        (fun k ↦ π (policyTrajectory f π x k)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [policyTrajectory_succ, Dynamics.stateRollout_succ, ih]

/-- Time-shift property of `policyTrajectory`: stepping once from `x` to `f x (π x)` shifts the
closed-loop trajectory by one time step. -/
theorem policyTrajectory_succ_zero (f : X → U → X) (π : X → U) (x : X) (k : ℕ) :
    policyTrajectory f π (f x (π x)) k = policyTrajectory f π x (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [policyTrajectory_succ, ih]

/-- Infinite-horizon discounted cost `v_π(x) = ∑_{k=0}^∞ γ^k ℓ(x_k, π(x_k))` associated to a
stationary feedback policy `π : X → U`. -/
noncomputable def policyValue (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    (π : X → U) (x : X) : ℝ :=
  ∑' k : ℕ, γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k))

/-- Definitional equation for `policyValue`. -/
lemma policyValue_def (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (π : X → U) (x : X) :
    policyValue f ℓ γ π x =
      ∑' k : ℕ, γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k)) := rfl

/-- Optimal value function `v⋆(x) = inf_π v_π(x)` over all stationary feedback policies. -/
noncomputable def optimalValue (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (x : X) : ℝ :=
  sInf (Set.range fun π : X → U ↦ policyValue f ℓ γ π x)

/-- Definitional equation for `optimalValue`. -/
lemma optimalValue_def (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (x : X) :
    optimalValue f ℓ γ x = sInf (Set.range fun π : X → U ↦ policyValue f ℓ γ π x) := rfl

/-- Policy $Q$-function `q_π(x, u) = ℓ(x, u) + γ v_π(f(x, u))` representing the discounted cost of
applying action `u` at state `x` and following `π` thereafter. -/
noncomputable def policyQValue (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    (π : X → U) (z : X × U) : ℝ :=
  ℓ z.1 z.2 + γ * policyValue f ℓ γ π (f z.1 z.2)

/-- Definitional equation for `policyQValue`. -/
lemma policyQValue_def (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (π : X → U) (z : X × U) :
    policyQValue f ℓ γ π z = ℓ z.1 z.2 + γ * policyValue f ℓ γ π (f z.1 z.2) := rfl

/-- Bellman operator `ℱ q (x, u) = ℓ(x, u) + γ inf_{w ∈ U} q(f(x, u), w)` for $Q$-functions. -/
noncomputable def bellmanOp (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    (q : X × U → ℝ) (z : X × U) : ℝ :=
  ℓ z.1 z.2 + γ * sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))

/-- Definitional equation for `bellmanOp`. -/
lemma bellmanOp_def (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) (q : X × U → ℝ) (z : X × U) :
    bellmanOp f ℓ γ q z = ℓ z.1 z.2 + γ * sInf (Set.range fun w : U ↦ q (f z.1 z.2, w)) := rfl

end CoreDefinitions

section ValueAndBellmanProperties

variable {X U : Type*}

/-- Uniform upper bound and summability of the discounted trajectory cost when `0 ≤ ℓ ≤ C` and
`0 ≤ γ < 1`. -/
theorem summable_policyTrajectory_cost (f : X → U → X) {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (x : X) :
    Summable fun k : ℕ ↦ γ ^ k * ℓ (policyTrajectory f π x k) (π (policyTrajectory f π x k)) := by
  have hC : 0 ≤ C := (hℓ_nonneg x (π x)).trans (hℓ_bdd x (π x))
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) (hℓ_nonneg _ _))
    (fun k ↦ mul_le_mul_of_nonneg_left (hℓ_bdd _ _) (pow_nonneg hγ₀ k))
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right C)

/-- Nonnegativity of `policyValue` when the stage cost is nonnegative. -/
theorem policyValue_nonneg (f : X → U → X) {ℓ : X → U → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (π : X → U) (x : X) :
    0 ≤ policyValue f ℓ γ π x :=
  tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) (hℓ_nonneg _ _)

/-- Uniform upper bound `v_π(x) ≤ C / (1 - γ)` when `0 ≤ ℓ ≤ C` and `0 ≤ γ < 1`. -/
theorem policyValue_le_div (f : X → U → X) {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (x : X) :
    policyValue f ℓ γ π x ≤ C / (1 - γ) := by
  have hsum := summable_policyTrajectory_cost f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π x
  have hgeom : Summable fun k : ℕ ↦ γ ^ k * C :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right C
  calc policyValue f ℓ γ π x
      ≤ ∑' k : ℕ, γ ^ k * C :=
        hsum.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hℓ_bdd _ _) (pow_nonneg hγ₀ k)) hgeom
    _ = (∑' k : ℕ, γ ^ k) * C := tsum_mul_right
    _ = (1 - γ)⁻¹ * C := by rw [tsum_geometric_of_lt_one hγ₀ hγ₁]
    _ = C / (1 - γ) := by rw [div_eq_inv_mul]

/-- One-step Bellman recursion for the policy value function:
`v_π(x) = ℓ(x, π(x)) + γ v_π(f(x, π(x)))`. -/
theorem policyValue_eq_add_succ (f : X → U → X) {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (x : X) :
    policyValue f ℓ γ π x = ℓ x (π x) + γ * policyValue f ℓ γ π (f x (π x)) := by
  have hsum := summable_policyTrajectory_cost f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π x
  rw [policyValue_def, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, policyTrajectory_zero]
  congr 1
  simp_rw [← policyTrajectory_succ_zero f π x, pow_succ', mul_assoc]
  rw [tsum_mul_left, ← policyValue_def]

/-- Policy $Q$-function recursion: `q_π(z) = ℓ(z) + γ q_π(f(z), π(f(z)))`. -/
theorem policyQValue_eq_add_policyQValue_apply (f : X → U → X) {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (z : X × U) :
    policyQValue f ℓ γ π z =
      ℓ z.1 z.2 + γ * policyQValue f ℓ γ π (f z.1 z.2, π (f z.1 z.2)) := by
  rw [policyQValue_def, policyValue_eq_add_succ f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π (f z.1 z.2),
    policyQValue_def]

/-- Monotonicity of the Bellman operator `ℱ`: if `q₁ ≤ q₂` pointwise, then `ℱ q₁ ≤ ℱ q₂`. -/
theorem bellmanOp_mono [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) {q₁ q₂ : X × U → ℝ}
    (hbdd : ∀ z : X × U, BddBelow (Set.range fun w : U ↦ q₁ (f z.1 z.2, w)))
    (hle : ∀ z : X × U, q₁ z ≤ q₂ z) (z : X × U) :
    bellmanOp f ℓ γ q₁ z ≤ bellmanOp f ℓ γ q₂ z := by
  simp only [bellmanOp_def]
  have hinf : sInf (Set.range fun w : U ↦ q₁ (f z.1 z.2, w)) ≤
      sInf (Set.range fun w : U ↦ q₂ (f z.1 z.2, w)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    exact (csInf_le (hbdd z) ⟨w, rfl⟩).trans (hle (f z.1 z.2, w))
  exact add_le_add_right (mul_le_mul_of_nonneg_left hinf hγ₀) (ℓ z.1 z.2)

/-- **Exact LP reformulation of the Bellman inequality** (`\eqref{NonlinearProgramQfunctions}` ↔
`\eqref{LPdeterministic}`): for any function `q` whose next-state action values are bounded below,
`q(z) ≤ ℱ q(z)` holds for all `z ∈ X × U` if and only if
`q(z) ≤ ℓ(z) + γ q(f(z), w)` holds for all `(z, w) ∈ (X × U) × U`. -/
theorem le_bellmanOp_iff_forall_le [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) {γ : ℝ}
    (hγ : 0 < γ) {q : X × U → ℝ}
    (hbdd : ∀ z : X × U, BddBelow (Set.range fun w : U ↦ q (f z.1 z.2, w))) :
    (∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z) ↔
      ∀ (z : X × U) (w : U), q z ≤ ℓ z.1 z.2 + γ * q (f z.1 z.2, w) := by
  constructor
  · intro hle z w
    have hinf : sInf (Set.range fun u : U ↦ q (f z.1 z.2, u)) ≤ q (f z.1 z.2, w) :=
      csInf_le (hbdd z) ⟨w, rfl⟩
    calc q z ≤ bellmanOp f ℓ γ q z := hle z
      _ = ℓ z.1 z.2 + γ * sInf (Set.range fun u : U ↦ q (f z.1 z.2, u)) := rfl
      _ ≤ ℓ z.1 z.2 + γ * q (f z.1 z.2, w) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hinf hγ.le) (ℓ z.1 z.2)
  · intro hforall z
    rw [bellmanOp_def, ← sub_le_iff_le_add', ← div_le_iff₀' hγ]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    rw [div_le_iff₀' hγ, sub_le_iff_le_add']
    exact hforall z w

end ValueAndBellmanProperties

section BellmanContractionAndFixedPoint

variable {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
  [DiscreteTopology X] [DiscreteTopology U]

omit [DiscreteTopology X] [DiscreteTopology U] in
/-- Sup-norm bound on `bellmanOp` applied to a bounded function `q : (X × U) →ᵇ ℝ`. -/
lemma bellmanOp_bounded_aux [Nonempty U]
    {f : X → U → X} {ℓ : X → U → ℝ} {γ C : ℝ}
    (hγ₀ : 0 ≤ γ) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) :
    ∃ B : ℝ, ∀ z₁ z₂ : X × U, dist (bellmanOp f ℓ γ q z₁) (bellmanOp f ℓ γ q z₂) ≤ B := by
  have hq_bdd : ∀ z : X × U, |q z| ≤ ‖q‖ := fun z ↦ by
    simpa [Real.norm_eq_abs] using norm_coe_le_norm q z
  have hF_bound : ∀ z : X × U, |bellmanOp f ℓ γ q z| ≤ C + γ * ‖q‖ := by
    intro z
    rw [bellmanOp_def]
    have hinf_le : |sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))| ≤ ‖q‖ := by
      rw [abs_le]
      constructor
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨w, rfl⟩
        exact (abs_le.mp (hq_bdd (f z.1 z.2, w))).1
      · obtain ⟨w₀⟩ := ‹Nonempty U›
        have hbdd : BddBelow (Set.range fun w : U ↦ q (f z.1 z.2, w)) :=
          ⟨-‖q‖, by rintro _ ⟨w, rfl⟩; exact (abs_le.mp (hq_bdd _)).1⟩
        exact (csInf_le hbdd ⟨w₀, rfl⟩).trans (abs_le.mp (hq_bdd _)).2
    calc |ℓ z.1 z.2 + γ * sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))|
        ≤ |ℓ z.1 z.2| + |γ * sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))| := abs_add_le _ _
      _ = ℓ z.1 z.2 + γ * |sInf (Set.range fun w : U ↦ q (f z.1 z.2, w))| := by
        rw [abs_of_nonneg (hℓ_nonneg z.1 z.2), abs_mul, abs_of_nonneg hγ₀]
      _ ≤ C + γ * ‖q‖ := add_le_add (hℓ_bdd z.1 z.2) (mul_le_mul_of_nonneg_left hinf_le hγ₀)
  refine ⟨2 * (C + γ * ‖q‖), fun z₁ z₂ ↦ ?_⟩
  rw [Real.dist_eq]
  calc |bellmanOp f ℓ γ q z₁ - bellmanOp f ℓ γ q z₂|
      ≤ |bellmanOp f ℓ γ q z₁| + |bellmanOp f ℓ γ q z₂| := abs_sub _ _
    _ ≤ (C + γ * ‖q‖) + (C + γ * ‖q‖) := add_le_add (hF_bound z₁) (hF_bound z₂)
    _ = 2 * (C + γ * ‖q‖) := by ring

/-- The Bellman operator acting on the Banach space `(X × U) →ᵇ ℝ` of bounded functions on
`X × U`. -/
noncomputable def bellmanOpBounded [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) : (X × U) →ᵇ ℝ :=
  mkOfBound ⟨bellmanOp f ℓ γ q, continuous_of_discreteTopology⟩ _
    (bellmanOp_bounded_aux hγ₀ hℓ_nonneg hℓ_bdd q).choose_spec

@[simp, grind =]
lemma bellmanOpBounded_apply [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) (z : X × U) :
    bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd q z = bellmanOp f ℓ γ q z := rfl

/-- **Contraction property of the Bellman operator**: for `0 ≤ γ < 1`, `bellmanOpBounded` is a
`γ`-contraction on `(X × U) →ᵇ ℝ`. -/
theorem contractingWith_bellmanOpBounded [Nonempty U]
    (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd) := by
  refine ⟨hγ₁, fun q₁ q₂ ↦ ?_⟩
  let g : ℝ≥0 := ⟨γ, hγ₀⟩
  have hγ_eq : (g : ENNReal) = ENNReal.ofReal γ := by
    simp only [g, ENNReal.ofReal, Real.toNNReal_of_nonneg hγ₀]
    rfl
  rw [edist_dist, edist_dist, hγ_eq, ← ENNReal.ofReal_mul hγ₀]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_le (mul_nonneg hγ₀ dist_nonneg)]
  intro z
  simp only [bellmanOpBounded_apply, bellmanOp_def, Real.dist_eq, add_sub_add_left_eq_sub,
    ← mul_sub, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  have hbdd₁ : BddBelow (Set.range fun w : U ↦ q₁ (f z.1 z.2, w)) :=
    ⟨-‖q₁‖, by rintro _ ⟨w, rfl⟩; exact (abs_le.mp (by simpa using norm_coe_le_norm q₁ _)).1⟩
  have hbdd₂ : BddBelow (Set.range fun w : U ↦ q₂ (f z.1 z.2, w)) :=
    ⟨-‖q₂‖, by rintro _ ⟨w, rfl⟩; exact (abs_le.mp (by simpa using norm_coe_le_norm q₂ _)).1⟩
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    have h1 : sInf (Set.range fun u : U ↦ q₂ (f z.1 z.2, u)) ≤ q₂ (f z.1 z.2, w) :=
      csInf_le hbdd₂ ⟨w, rfl⟩
    have h2 : q₂ (f z.1 z.2, w) - q₁ (f z.1 z.2, w) ≤ dist q₁ q₂ := by
      have hdist : dist (q₂ (f z.1 z.2, w)) (q₁ (f z.1 z.2, w)) ≤ dist q₂ q₁ :=
        dist_coe_le_dist (f z.1 z.2, w)
      rw [Real.dist_eq, dist_comm] at hdist
      exact (le_abs_self _).trans hdist
    linarith
  · rw [sub_le_comm]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    have h1 : sInf (Set.range fun u : U ↦ q₁ (f z.1 z.2, u)) ≤ q₁ (f z.1 z.2, w) :=
      csInf_le hbdd₁ ⟨w, rfl⟩
    have h2 : q₁ (f z.1 z.2, w) - q₂ (f z.1 z.2, w) ≤ dist q₁ q₂ := by
      have hdist : dist (q₁ (f z.1 z.2, w)) (q₂ (f z.1 z.2, w)) ≤ dist q₁ q₂ :=
        dist_coe_le_dist (f z.1 z.2, w)
      rw [Real.dist_eq] at hdist
      exact (le_abs_self _).trans hdist
    linarith

/-- Unique bounded fixed point `qOpt` of the Bellman operator `ℱ` obtained via Banach's
contraction mapping theorem. -/
noncomputable def optimalQ [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C) : (X × U) →ᵇ ℝ :=
  ContractingWith.efixedPoint (bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd)
    (contractingWith_bellmanOpBounded f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd) 0 (edist_ne_top 0 _)

/-- Fixed-point equation `ℱ qOpt = qOpt` for `optimalQ`. -/
theorem optimalQ_fixedPoint [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C) (z : X × U) :
    bellmanOp f ℓ γ (optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd) z =
      optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z := by
  have hCW := contractingWith_bellmanOpBounded f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hfp := ContractingWith.efixedPoint_isFixedPt hCW (x := (0 : (X × U) →ᵇ ℝ))
    (edist_ne_top 0 _)
  rw [← bellmanOpBounded_apply f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd]
  exact DFunLike.congr_fun hfp z

/-- Uniqueness of the bounded fixed point of the Bellman operator `ℱ`. -/
theorem eq_optimalQ_of_fixedPoint [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) (hq : ∀ z : X × U, bellmanOp f ℓ γ q z = q z) :
    q = optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd := by
  have hCW := contractingWith_bellmanOpBounded f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hfp : Function.IsFixedPt (bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd) q := by
    ext z
    exact hq z
  exact (hCW.eq_or_edist_eq_top_of_fixedPoints hfp
    (ContractingWith.efixedPoint_isFixedPt hCW (x := (0 : (X × U) →ᵇ ℝ))
      (edist_ne_top 0 _))).resolve_right (edist_ne_top q _)

/-- **Bellman sub-solution bound** (Section II, line 163): any bounded function `q` satisfying the
Bellman inequality `q ≤ ℱ q` is bounded above by the optimal $Q$-function `qOpt`. -/
theorem le_optimalQ_of_le_bellmanOp [Nonempty U] (f : X → U → X)
    (ℓ : X → U → ℝ) (γ : ℝ) {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) (hq : ∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z) :
    ∀ z : X × U, q z ≤ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z := by
  have hiter_mono : ∀ k : ℕ, ∀ z : X × U,
      q z ≤ ((bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd)^[k] q) z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', bellmanOpBounded_apply]
      refine (hq z).trans ?_
      have hbdd : ∀ w : X × U, BddBelow (Set.range fun u : U ↦ q (f w.1 w.2, u)) :=
        fun w ↦ ⟨-‖q‖, by
          rintro _ ⟨u, rfl⟩
          exact (abs_le.mp (by simpa [Real.norm_eq_abs] using norm_coe_le_norm q _)).1⟩
      exact bellmanOp_mono f ℓ hγ₀ hbdd ih z
  intro z
  have hCW := contractingWith_bellmanOpBounded f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hfp_eq : ContractingWith.efixedPoint (bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd)
      hCW q (edist_ne_top q _) = optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd :=
    ContractingWith.efixedPoint_eq_of_edist_lt_top hCW (edist_ne_top q _) (edist_ne_top 0 _)
      (edist_ne_top q 0)
  have htend := ContractingWith.tendsto_iterate_efixedPoint hCW (x := q) (edist_ne_top q _)
  rw [hfp_eq] at htend
  have htend_z : Tendsto (fun k : ℕ ↦ ((bellmanOpBounded f ℓ γ hγ₀ hℓ_nonneg hℓ_bdd)^[k] q) z)
      atTop (𝓝 (optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ dist_coe_le_dist z)
      (tendsto_iff_dist_tendsto_zero.mp htend)
  exact ge_of_tendsto htend_z (Eventually.of_forall fun k ↦ hiter_mono k z)

/-- Every policy $Q$-function `q_π` satisfies `qOpt ≤ q_π` pointwise. -/
theorem optimalQ_le_policyQValue [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (π : X → U) (z : X × U) :
    optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z ≤ policyQValue f ℓ γ π z := by
  let qOpt := optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hqOpt_bdd : ∀ w : X × U, |qOpt w| ≤ ‖qOpt‖ := fun w ↦ by
    simpa [Real.norm_eq_abs] using norm_coe_le_norm qOpt w
  have hstep : ∀ (k : ℕ) (x : X),
      sInf (Set.range fun u : U ↦ qOpt (x, u)) ≤
        (∑ i ∈ Finset.range k,
          γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
        γ ^ k * sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π x k, u)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      let xk := policyTrajectory f π x k
      have hbdd_xk : BddBelow (Set.range fun u : U ↦ qOpt (xk, u)) :=
        ⟨-‖qOpt‖, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hqOpt_bdd _)).1⟩
      have h1 : sInf (Set.range fun u : U ↦ qOpt (xk, u)) ≤ qOpt (xk, π xk) :=
        csInf_le hbdd_xk ⟨π xk, rfl⟩
      have h2 : qOpt (xk, π xk) =
          ℓ xk (π xk) + γ * sInf (Set.range fun u : U ↦ qOpt (f xk (π xk), u)) := by
        rw [← optimalQ_fixedPoint f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (xk, π xk), bellmanOp_def]
      calc sInf (Set.range fun u : U ↦ qOpt (x, u))
          ≤ (∑ i ∈ Finset.range k,
              γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
            γ ^ k * sInf (Set.range fun u : U ↦ qOpt (xk, u)) := ih x
        _ ≤ (∑ i ∈ Finset.range k,
              γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
            γ ^ k * (ℓ xk (π xk) + γ * sInf (Set.range fun u : U ↦ qOpt (f xk (π xk), u))) := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ k)) _
          linarith
        _ = (∑ i ∈ Finset.range (k + 1),
              γ ^ i * ℓ (policyTrajectory f π x i) (π (policyTrajectory f π x i))) +
            γ ^ (k + 1) *
              sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f π x (k + 1), u)) := by
          rw [Finset.sum_range_succ, policyTrajectory_succ, pow_succ']
          ring
  have htend_sum : Tendsto
      (fun k : ℕ ↦ ∑ i ∈ Finset.range k,
        γ ^ i * ℓ (policyTrajectory f π (f z.1 z.2) i)
          (π (policyTrajectory f π (f z.1 z.2) i)))
      atTop (𝓝 (policyValue f ℓ γ π (f z.1 z.2))) :=
    (summable_policyTrajectory_cost f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π (f z.1 z.2)).hasSum.tendsto_sum_nat
  have htend_rem : Tendsto
      (fun k : ℕ ↦ γ ^ k * sInf (Set.range fun u : U ↦
        qOpt (policyTrajectory f π (f z.1 z.2) k, u)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖qOpt‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ k)
    rw [abs_le]
    constructor
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      exact (abs_le.mp (hqOpt_bdd _)).1
    · obtain ⟨u₀⟩ := ‹Nonempty U›
      have hbdd : BddBelow (Set.range fun u : U ↦
          qOpt (policyTrajectory f π (f z.1 z.2) k, u)) :=
        ⟨-‖qOpt‖, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hqOpt_bdd _)).1⟩
      exact (csInf_le hbdd ⟨u₀, rfl⟩).trans (abs_le.mp (hqOpt_bdd _)).2
  have hlim : sInf (Set.range fun u : U ↦ qOpt (f z.1 z.2, u)) ≤
      policyValue f ℓ γ π (f z.1 z.2) := by
    have htot := htend_sum.add htend_rem
    rw [add_zero] at htot
    exact ge_of_tendsto' htot fun k ↦ hstep k (f z.1 z.2)
  calc qOpt z = bellmanOp f ℓ γ qOpt z :=
        (optimalQ_fixedPoint f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z).symm
    _ = ℓ z.1 z.2 + γ * sInf (Set.range fun u : U ↦ qOpt (f z.1 z.2, u)) := rfl
    _ ≤ ℓ z.1 z.2 + γ * policyValue f ℓ γ π (f z.1 z.2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hlim hγ₀) _
    _ = policyQValue f ℓ γ π z := rfl

/-- **Greedy policy optimality** (`\eqref{policy_extraction}`): if `πOpt : X → U` attains the
action minimum `qOpt(x, πOpt(x)) = inf_{u ∈ U} qOpt(x, u)` for every `x : X`, then
`q_{πOpt} = qOpt` and `v_{πOpt}(x) = inf_{u ∈ U} qOpt(x, u) = v⋆(x)`. -/
theorem greedyPolicy_isOptimal [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ)
    {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (πOpt : X → U)
    (hgreedy : ∀ x : X,
      optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, πOpt x) =
        sInf (Set.range fun u : U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, u))) :
    (∀ z : X × U, policyQValue f ℓ γ πOpt z = optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z) ∧
      (∀ x : X, policyValue f ℓ γ πOpt x =
        sInf (Set.range fun u : U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, u))) ∧
      (∀ x : X, policyValue f ℓ γ πOpt x = optimalValue f ℓ γ x) := by
  let qOpt := optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd
  have hqOpt_bdd : ∀ w : X × U, |qOpt w| ≤ ‖qOpt‖ := fun w ↦ by
    simpa [Real.norm_eq_abs] using norm_coe_le_norm qOpt w
  have hv_eq : ∀ x : X, policyValue f ℓ γ πOpt x = sInf (Set.range fun u : U ↦ qOpt (x, u)) := by
    intro x
    have hstep : ∀ (k : ℕ) (y : X),
        sInf (Set.range fun u : U ↦ qOpt (y, u)) =
          (∑ i ∈ Finset.range k,
            γ ^ i * ℓ (policyTrajectory f πOpt y i) (πOpt (policyTrajectory f πOpt y i))) +
          γ ^ k * sInf (Set.range fun u : U ↦ qOpt (policyTrajectory f πOpt y k, u)) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        let yk := policyTrajectory f πOpt y k
        have h1 : sInf (Set.range fun u : U ↦ qOpt (yk, u)) =
            ℓ yk (πOpt yk) + γ * sInf (Set.range fun u : U ↦ qOpt (f yk (πOpt yk), u)) := by
          rw [← hgreedy yk, ← optimalQ_fixedPoint f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (yk, πOpt yk),
            bellmanOp_def]
        rw [ih y, h1, Finset.sum_range_succ, policyTrajectory_succ, pow_succ']
        ring
    have htend_sum : Tendsto
        (fun k : ℕ ↦ ∑ i ∈ Finset.range k,
          γ ^ i * ℓ (policyTrajectory f πOpt x i) (πOpt (policyTrajectory f πOpt x i)))
        atTop (𝓝 (policyValue f ℓ γ πOpt x)) :=
      (summable_policyTrajectory_cost f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd πOpt x).hasSum.tendsto_sum_nat
    have htend_rem : Tendsto
        (fun k : ℕ ↦ γ ^ k * sInf (Set.range fun u : U ↦
          qOpt (policyTrajectory f πOpt x k, u)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖qOpt‖)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ k)
      rw [abs_le]
      constructor
      · refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩
        exact (abs_le.mp (hqOpt_bdd _)).1
      · obtain ⟨u₀⟩ := ‹Nonempty U›
        have hbdd : BddBelow (Set.range fun u : U ↦
            qOpt (policyTrajectory f πOpt x k, u)) :=
          ⟨-‖qOpt‖, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hqOpt_bdd _)).1⟩
        exact (csInf_le hbdd ⟨u₀, rfl⟩).trans (abs_le.mp (hqOpt_bdd _)).2
    have htot := htend_sum.add htend_rem
    rw [add_zero] at htot
    have hconst : Tendsto (fun _ : ℕ ↦ sInf (Set.range fun u : U ↦ qOpt (x, u))) atTop
        (𝓝 (sInf (Set.range fun u : U ↦ qOpt (x, u)))) := tendsto_const_nhds
    have hconst' := hconst.congr fun k ↦ hstep k x
    exact tendsto_nhds_unique htot hconst'
  have hq_eq : ∀ z : X × U, policyQValue f ℓ γ πOpt z = qOpt z := by
    intro z
    rw [policyQValue_def, hv_eq (f z.1 z.2), ← bellmanOp_def,
      optimalQ_fixedPoint f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z]
  refine ⟨hq_eq, hv_eq, fun x ↦ ?_⟩
  rw [optimalValue_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨π, rfl⟩
    rw [hv_eq x]
    have hbdd : BddBelow (Set.range fun u : U ↦ qOpt (x, u)) :=
      ⟨-‖qOpt‖, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hqOpt_bdd _)).1⟩
    calc sInf (Set.range fun u : U ↦ qOpt (x, u))
        ≤ qOpt (x, π x) := csInf_le hbdd ⟨π x, rfl⟩
      _ ≤ policyQValue f ℓ γ π (x, π x) :=
        optimalQ_le_policyQValue f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π (x, π x)
      _ = policyValue f ℓ γ π x :=
        (policyValue_eq_add_succ f hγ₀ hγ₁ hℓ_nonneg hℓ_bdd π x).symm
  · exact csInf_le ⟨0, by rintro _ ⟨π, rfl⟩; exact policyValue_nonneg f hγ₀ hℓ_nonneg π x⟩
      ⟨πOpt, rfl⟩

/-- **Link between optimal value function and optimal $Q$-function** (Section II, line 154):
whenever a greedy optimal policy exists, `v⋆(x) = inf_{u ∈ U} qOpt(x, u)`. -/
theorem optimalValue_eq_sInf_optimalQ [Nonempty U] (f : X → U → X) (ℓ : X → U → ℝ)
    (γ : ℝ) {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (πOpt : X → U)
    (hgreedy : ∀ x : X,
      optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, πOpt x) =
        sInf (Set.range fun u : U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, u)))
    (x : X) :
    optimalValue f ℓ γ x =
      sInf (Set.range fun u : U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd (x, u)) := by
  have ⟨_, hv1, hv2⟩ := greedyPolicy_isOptimal f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd πOpt hgreedy
  exact (hv2 x).symm.trans (hv1 x)

/-- **Almost-everywhere optimality of the exact LP solution** (Section II, line 172): if a
bounded sub-solution `q ≤ ℱ q` achieves an integral `∫ z, q(z) c(dz) ≥ ∫ z, qOpt(z) c(dz)` for a
measure `c` on `X × U`, then `q(z) = qOpt(z)` for `c`-almost all `z ∈ X × U`. -/
theorem ae_eq_optimalQ_of_le_bellmanOp_of_integral_ge [Nonempty U]
    [MeasurableSpace (X × U)] (c : MeasureTheory.Measure (X × U))
    (f : X → U → X) (ℓ : X → U → ℝ) (γ : ℝ) {C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hℓ_nonneg : ∀ x u, 0 ≤ ℓ x u) (hℓ_bdd : ∀ x u, ℓ x u ≤ C)
    (q : (X × U) →ᵇ ℝ) (hq : ∀ z : X × U, q z ≤ bellmanOp f ℓ γ q z)
    (hint_q : MeasureTheory.Integrable (fun z : X × U ↦ q z) c)
    (hint_opt : MeasureTheory.Integrable
      (fun z : X × U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z) c)
    (hint_ge : ∫ z : X × U, optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z ∂c ≤
      ∫ z : X × U, q z ∂c) :
    (fun z : X × U ↦ q z) =ᵐ[c]
      fun z : X × U ↦ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z := by
  have hle : ∀ z : X × U, q z ≤ optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z :=
    le_optimalQ_of_le_bellmanOp f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd q hq
  have hint_le : ∫ z : X × U, q z ∂c ≤
      ∫ z : X × U, optimalQ f ℓ γ hγ₀ hγ₁ hℓ_nonneg hℓ_bdd z ∂c :=
    MeasureTheory.integral_mono hint_q hint_opt hle
  exact (MeasureTheory.integral_eq_iff_of_ae_le hint_q hint_opt (Eventually.of_forall hle)).mp
    (le_antisymm hint_le hint_ge)

end BellmanContractionAndFixedPoint

end Papers.arxiv_2608_24709
