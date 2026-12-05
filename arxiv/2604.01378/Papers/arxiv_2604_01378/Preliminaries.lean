module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu and Xian Yu, "Residuals-based Offline Reinforcement Learning", arXiv:2604.01378 (v1),
https://arxiv.org/abs/2604.01378. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2604.01378/README.md. -/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Topology.Compactness.Compact

/-!
# Infinite-Horizon Discounted MDPs, Metric State Projection, and True Bellman Operator

This module formalizes the mathematical setup from Section 2 (`sec:pre`) of Qing Zhu and Xian Yu,
"Residuals-based Offline Reinforcement Learning" (`arXiv:2604.01378v1`):

1. **Orthogonal state projection**: for a nonempty complete convex state space `S` inside a real
   inner product space `E`, `Papers.«arxiv-2604.01378».stateProj` projects ambient points onto `S`
   with `1`-Lipschitz nonexpansiveness and invariance on `S`, and
   `Papers.«arxiv-2604.01378».extendValue` extends bounded continuous state-value functions `S →ᵇ ℝ`
   to `E →ᵇ ℝ` preserving both the supremum norm and uniform state-Lipschitz constants.
2. **Action-infimum state value functional**: over a nonempty compact action space `A`,
   `Papers.«arxiv-2604.01378».actionInfValue` assigns `s ↦ ⨅ a : A, Q (s, a)` in `S →ᵇ ℝ` with
   compact attainment, sup-norm nonexpansiveness, and preservation of uniform state-Lipschitz
   constants.
3. **True Bellman optimality operator**: `Papers.«arxiv-2604.01378».trueBellmanOp` defines
   `(T⋆ Q) (s, a) = c (s, a) + γ * ∫ s', V_Q (s') P(ds' | s, a)` on `(S × A) →ᵇ ℝ`, proves
   `γ`-contractivity (`0 ≤ γ < 1`), establishes its additive-noise representation
   `s' = f⋆(s, a) + ε`, and constructs the unique Banach fixed point
   `Papers.«arxiv-2604.01378».trueQ` and value function `Papers.«arxiv-2604.01378».trueV`.

## Main declarations

* `Papers.«arxiv-2604.01378».stateProj`, `Papers.«arxiv-2604.01378».extendValue`.
* `Papers.«arxiv-2604.01378».abs_iInf_sub_iInf_le`, `Papers.«arxiv-2604.01378».actionInfValue`,
  `Papers.«arxiv-2604.01378».exists_action_eq_actionInfValue`,
  `Papers.«arxiv-2604.01378».abs_actionInfValue_sub_le_norm`.
* `Papers.«arxiv-2604.01378».IsUnifStateLipCost`, `Papers.«arxiv-2604.01378».IsUnifStateLipMap`,
  `Papers.«arxiv-2604.01378».IsUnifStateLipQ`.
* `Papers.«arxiv-2604.01378».trueBellmanOp`,
  `Papers.«arxiv-2604.01378».trueBellmanOp_eq_additiveNoise`,
  `Papers.«arxiv-2604.01378».contractingWith_trueBellmanOp`, `Papers.«arxiv-2604.01378».trueQ`,
  `Papers.«arxiv-2604.01378».trueV`, `Papers.«arxiv-2604.01378».trueBellmanOp_trueQ`,
  `Papers.«arxiv-2604.01378».eq_trueQ_of_isFixedPt`.

## Source correspondence

* `main.tex` (`arXiv:2604.01378v1`):
  * `\label{sec:pre}`: state space projection, compact action infimum, true Bellman operator
    `\label{eq: true bellman operator}`, and fixed points `Q^\star` and `V^\star`.
  * `\label{ass:cost}`, `\label{ass:f star lip}`: `Papers.«arxiv-2604.01378».IsUnifStateLipCost` and
    `Papers.«arxiv-2604.01378».IsUnifStateLipMap`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2604_01378

/-! ### 1. Orthogonal projection onto the convex state space -/

section StateProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)

/-- Orthogonal metric projection `Π_S : E → S` onto a nonempty complete convex state space `S`
inside a real inner product space `E`. -/
noncomputable def stateProj (z : E) : S :=
  ⟨GameTheory.hilbertProjection S hSne hScomp hSconv z,
    GameTheory.hilbertProjection_mem S hSne hScomp hSconv z⟩

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».stateProj`. -/
theorem stateProj_def (z : E) :
    (stateProj S hSne hScomp hSconv z : E) =
      GameTheory.hilbertProjection S hSne hScomp hSconv z := rfl

/-- The orthogonal state projection `Π_S` is `1`-Lipschitz as a map into `E`. -/
theorem lipschitzWith_one_stateProj :
    LipschitzWith 1 (fun z : E ↦ (stateProj S hSne hScomp hSconv z : E)) :=
  GameTheory.lipschitzWith_one_hilbertProjection S hSne hScomp hSconv

/-- Nonexpansiveness of the orthogonal projection onto `S`:
`‖Π_S z₁ - Π_S z₂‖ ≤ ‖z₁ - z₂‖`. -/
theorem norm_stateProj_sub_le (z₁ z₂ : E) :
    ‖(stateProj S hSne hScomp hSconv z₁ : E) - stateProj S hSne hScomp hSconv z₂‖ ≤
      ‖z₁ - z₂‖ := by
  have h := (lipschitzWith_one_stateProj S hSne hScomp hSconv).dist_le_mul z₁ z₂
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using h

/-- Continuity of the orthogonal state projection `Π_S : E → S`. -/
theorem continuous_stateProj : Continuous (stateProj S hSne hScomp hSconv) :=
  (GameTheory.continuous_hilbertProjection S hSne hScomp hSconv).subtype_mk _

/-- The orthogonal state projection `Π_S` acts as the identity on points already in `S`. -/
@[simp, grind =]
theorem stateProj_coe (s : S) : stateProj S hSne hScomp hSconv (s : E) = s := by
  ext
  exact GameTheory.hilbertProjection_eq_self hSne hScomp hSconv s.2

/-- Distance from a projected point `Π_S z` to any state `s ∈ S` is bounded by `‖z - s‖`. -/
theorem norm_stateProj_sub_mem_le (z : E) (s : S) :
    ‖(stateProj S hSne hScomp hSconv z : E) - s‖ ≤ ‖z - s‖ := by
  calc
    ‖(stateProj S hSne hScomp hSconv z : E) - s‖
        = ‖(stateProj S hSne hScomp hSconv z : E) -
            stateProj S hSne hScomp hSconv (s : E)‖ := by
          rw [stateProj_coe]
    _ ≤ ‖z - s‖ := norm_stateProj_sub_le S hSne hScomp hSconv z s

/-- Canonical bounded continuous extension of a state-value function `V : S →ᵇ ℝ` to all of `E` via
composition with `stateProj S hSne hScomp hSconv`. -/
noncomputable def extendValue (V : S →ᵇ ℝ) : E →ᵇ ℝ :=
  V.compContinuous ⟨stateProj S hSne hScomp hSconv, continuous_stateProj S hSne hScomp hSconv⟩

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».extendValue`. -/
theorem extendValue_def (V : S →ᵇ ℝ) :
    extendValue S hSne hScomp hSconv V =
      V.compContinuous
        ⟨stateProj S hSne hScomp hSconv, continuous_stateProj S hSne hScomp hSconv⟩ := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2604.01378».extendValue`. -/
@[simp, grind =]
theorem extendValue_apply (V : S →ᵇ ℝ) (z : E) :
    extendValue S hSne hScomp hSconv V z = V (stateProj S hSne hScomp hSconv z) := rfl

/-- On states `s ∈ S`, `Papers.«arxiv-2604.01378».extendValue V s` agrees with `V s`. -/
@[grind =]
theorem extendValue_coe (V : S →ᵇ ℝ) (s : S) :
    extendValue S hSne hScomp hSconv V (s : E) = V s := by
  rw [extendValue_apply, stateProj_coe]

/-- The supremum norm of `Papers.«arxiv-2604.01378».extendValue V` is bounded by `‖V‖`. -/
theorem norm_extendValue_le (V : S →ᵇ ℝ) :
    ‖extendValue S hSne hScomp hSconv V‖ ≤ ‖V‖ :=
  BoundedContinuousFunction.norm_compContinuous_le V _

/-- Extending an `L`-Lipschitz bounded state-value function via `Π_S` yields a globally
`L`-Lipschitz function on `E`. -/
theorem lipschitzWith_extendValue {V : S →ᵇ ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hV : ∀ s₁ s₂ : S, |V s₁ - V s₂| ≤ L * ‖(s₁ : E) - s₂‖) :
    LipschitzWith L.toNNReal (extendValue S hSne hScomp hSconv V) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  rw [Real.dist_eq, extendValue_apply, extendValue_apply, Real.coe_toNNReal _ hL, dist_eq_norm]
  exact (hV _ _).trans
    (mul_le_mul_of_nonneg_left (norm_stateProj_sub_le S hSne hScomp hSconv z₁ z₂) hL)

end StateProjection

/-! ### 2. Action-infimum state value functional -/

section ActionInfimum

/-- Uniform difference bound between two infima over a nonempty index type `A`:
if `|f a - g a| ≤ M` for all `a : A`, then `|⨅ a, f a - ⨅ a, g a| ≤ M`. -/
theorem abs_iInf_sub_iInf_le {A : Type*} [Nonempty A] {f g : A → ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    {M : ℝ} (hM : ∀ a : A, |f a - g a| ≤ M) :
    |(⨅ a : A, f a) - ⨅ a : A, g a| ≤ M := by
  have h1 : (⨅ a : A, f a) - M ≤ ⨅ a : A, g a :=
    le_ciInf fun a ↦ sub_le_iff_le_add'.mpr
      ((ciInf_le hf a).trans (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (hM a)).1))
  have h2 : (⨅ a : A, g a) - M ≤ ⨅ a : A, f a :=
    le_ciInf fun a ↦ sub_le_iff_le_add'.mpr
      ((ciInf_le hg a).trans (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (hM a)).2))
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mp h1),
     sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mp h2)⟩

private lemma continuous_action_slice {S A : Type*} [TopologicalSpace S] [TopologicalSpace A]
    (Q : (S × A) →ᵇ ℝ) (s : S) : Continuous (fun a : A ↦ Q (s, a)) :=
  Q.continuous.comp (continuous_const.prodMk continuous_id)

/-- Lower bound characterization of `actionInfValue Q s` for a fixed state `s`. -/
lemma bddBelow_action_slice {S A : Type*} [TopologicalSpace S] [TopologicalSpace A]
    [CompactSpace A] (Q : (S × A) →ᵇ ℝ) (s : S) :
    BddBelow (Set.range fun a : A ↦ Q (s, a)) :=
  (isCompact_range (continuous_action_slice Q s)).bddBelow

private lemma exists_min_action_slice {S A : Type*} [TopologicalSpace S] [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] (Q : (S × A) →ᵇ ℝ) (s : S) :
    ∃ a₀ : A, ⨅ a : A, Q (s, a) = Q (s, a₀) := by
  obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_action_slice Q s).continuousOn
  exact ⟨a₀, le_antisymm (ciInf_le (bddBelow_action_slice Q s) a₀)
    (le_ciInf fun a ↦ ha₀ (Set.mem_univ a))⟩

/-- Continuity of the action-infimum map `s ↦ ⨅ a : A, Q (s, a)` for any bounded continuous
function `Q` over a compact nonempty action space `A`. -/
theorem continuous_actionInfValue {S A : Type*} [TopologicalSpace S] [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] (Q : (S × A) →ᵇ ℝ) :
    Continuous (fun s : S ↦ ⨅ a : A, Q (s, a)) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  dsimp only [ContinuousAt]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a₀, ha₀_eq⟩ := exists_min_action_slice Q s₀
  have hbd₀ : BddBelow (Set.range fun a : A ↦ Q (s₀, a)) := bddBelow_action_slice Q s₀
  have hQ₀ : ∀ᶠ s in 𝓝 s₀, Q (s, a₀) < Q (s₀, a₀) + ε :=
    (Q.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  have hcover : ∀ a : A, ∃ U ∈ 𝓝 s₀, ∃ W ∈ 𝓝 a, IsOpen W ∧
      ∀ s ∈ U, ∀ a' ∈ W, Q (s₀, a) - ε < Q (s, a') := by
    intro a
    have hP_mem : Q ⁻¹' Ioi (Q (s₀, a) - ε) ∈ 𝓝 (s₀, a) :=
      (Q.continuous.continuousAt (x := (s₀, a))) (Ioi_mem_nhds (sub_lt_self _ hε))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hP_mem
    obtain ⟨U, hU, W, hW, hUW⟩ := hP_mem
    obtain ⟨W', hW'_sub, hW'_open, haW'⟩ := mem_nhds_iff.mp hW
    exact ⟨U, hU, W', hW'_open.mem_nhds haW', hW'_open, fun s hs a' ha' ↦
      hUW ⟨hs, hW'_sub ha'⟩⟩
  choose U hU W hW hW_open hUW using hcover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW_open fun a _ ↦
    Set.mem_iUnion.mpr ⟨a, mem_of_mem_nhds (hW a)⟩
  filter_upwards [hQ₀, (Filter.biInter_finset_mem t).mpr fun a _ ↦ hU a] with s hs₀ hsU
  obtain ⟨a₁, ha₁_eq⟩ := exists_min_action_slice Q s
  have hbd : BddBelow (Set.range fun a : A ↦ Q (s, a)) := bddBelow_action_slice Q s
  have hupper : (⨅ a : A, Q (s, a)) - ⨅ a : A, Q (s₀, a) < ε := by
    rw [ha₀_eq]
    exact sub_lt_iff_lt_add'.mpr ((ciInf_le hbd a₀).trans_lt hs₀)
  obtain ⟨a_cov, ha_cov_t, ha₁W⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ a₁))
  rw [Set.mem_iInter₂] at hsU
  have hlower : -ε < (⨅ a : A, Q (s, a)) - ⨅ a : A, Q (s₀, a) := by
    rw [ha₁_eq]
    have hlt := (sub_le_sub_right (ciInf_le hbd₀ a_cov) ε).trans_lt
      (hUW a_cov s (hsU a_cov ha_cov_t) a₁ ha₁W)
    exact neg_lt_sub_iff_lt_add'.mpr (sub_lt_iff_lt_add.mp hlt)
  exact abs_lt.mpr ⟨hlower, hupper⟩

variable {S A : Type*} [TopologicalSpace S] [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- State value function `V_Q(s) = min_{a ∈ A} Q(s, a)` associated with a bounded continuous
state-action value function `Q : (S × A) →ᵇ ℝ`. -/
noncomputable def actionInfValue (Q : (S × A) →ᵇ ℝ) : S →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s : S ↦ ⨅ a : A, Q (s, a))
    (continuous_actionInfValue Q) ‖Q‖ fun s ↦ by
      obtain ⟨a₀, ha₀⟩ := exists_min_action_slice Q s
      rw [ha₀]
      exact Q.norm_coe_le_norm (s, a₀)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».actionInfValue`. -/
theorem actionInfValue_def (Q : (S × A) →ᵇ ℝ) :
    (actionInfValue Q : S → ℝ) = fun s : S ↦ ⨅ a : A, Q (s, a) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2604.01378».actionInfValue`. -/
@[simp, grind =]
theorem actionInfValue_apply (Q : (S × A) →ᵇ ℝ) (s : S) :
    actionInfValue Q s = ⨅ a : A, Q (s, a) := rfl

/-- The supremum norm of `Papers.«arxiv-2604.01378».actionInfValue Q` is bounded by `‖Q‖`. -/
theorem norm_actionInfValue_le (Q : (S × A) →ᵇ ℝ) :
    ‖actionInfValue Q‖ ≤ ‖Q‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg Q)]
  intro s
  obtain ⟨a₀, ha₀⟩ := exists_min_action_slice Q s
  rw [actionInfValue_apply, ha₀]
  exact Q.norm_coe_le_norm (s, a₀)

/-- For every state `s` and action `a`, `actionInfValue Q s ≤ Q (s, a)`. -/
theorem actionInfValue_le (Q : (S × A) →ᵇ ℝ) (s : S) (a : A) :
    actionInfValue Q s ≤ Q (s, a) :=
  ciInf_le (bddBelow_action_slice Q s) a

/-- Attainment of the minimum in `actionInfValue Q s` over the compact action space `A`. -/
theorem exists_action_eq_actionInfValue (Q : (S × A) →ᵇ ℝ) (s : S) :
    ∃ a : A, Q (s, a) = actionInfValue Q s := by
  obtain ⟨a₀, ha₀⟩ := exists_min_action_slice Q s
  exact ⟨a₀, ha₀.symm⟩

/-- Pointwise action-supremum bound `|V_{Q₁}(s) - V_{Q₂}(s)| ≤ ⨆ a, |Q₁(s, a) - Q₂(s, a)|`. -/
theorem abs_actionInfValue_sub_le_sup (Q₁ Q₂ : (S × A) →ᵇ ℝ) (s : S) :
    |actionInfValue Q₁ s - actionInfValue Q₂ s| ≤
      ⨆ a : A, |Q₁ (s, a) - Q₂ (s, a)| := by
  rw [actionInfValue_apply, actionInfValue_apply]
  refine abs_iInf_sub_iInf_le (bddBelow_action_slice Q₁ s) (bddBelow_action_slice Q₂ s) fun a ↦ ?_
  exact le_ciSup (isCompact_range (continuous_action_slice (Q₁ - Q₂) s).abs).bddAbove a

/-- Pointwise sup-norm nonexpansiveness of the action-infimum operator:
`|V_{Q₁}(s) - V_{Q₂}(s)| ≤ ‖Q₁ - Q₂‖`. -/
theorem abs_actionInfValue_sub_le_norm (Q₁ Q₂ : (S × A) →ᵇ ℝ) (s : S) :
    |actionInfValue Q₁ s - actionInfValue Q₂ s| ≤ ‖Q₁ - Q₂‖ := by
  rw [actionInfValue_apply, actionInfValue_apply]
  exact abs_iInf_sub_iInf_le (bddBelow_action_slice Q₁ s) (bddBelow_action_slice Q₂ s) fun a ↦
    (Q₁ - Q₂).norm_coe_le_norm (s, a)

/-- Supremum-norm nonexpansiveness of `Papers.«arxiv-2604.01378».actionInfValue`:
`‖actionInfValue Q₁ - actionInfValue Q₂‖ ≤ ‖Q₁ - Q₂‖`. -/
theorem norm_actionInfValue_sub_le (Q₁ Q₂ : (S × A) →ᵇ ℝ) :
    ‖actionInfValue Q₁ - actionInfValue Q₂‖ ≤ ‖Q₁ - Q₂‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg (Q₁ - Q₂))]
  intro s
  exact abs_actionInfValue_sub_le_norm Q₁ Q₂ s

end ActionInfimum

/-! ### 3. Uniform state-Lipschitz conditions -/

section LipschitzPredicates

variable {E : Type*} [NormedAddCommGroup E] (S : Set E) {A : Type*}

/-- Uniform state-Lipschitz continuity of the immediate cost function `c` (Assumption 1):
`|c(s₁, a) - c(s₂, a)| ≤ L_c ‖s₁ - s₂‖` for all `s₁, s₂ ∈ S` and `a ∈ A`. -/
def IsUnifStateLipCost [TopologicalSpace A] (c : (S × A) →ᵇ ℝ) (Lc : ℝ) : Prop :=
  ∀ s₁ s₂ : S, ∀ a : A, |c (s₁, a) - c (s₂, a)| ≤ Lc * ‖(s₁ : E) - s₂‖

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».IsUnifStateLipCost`. -/
theorem isUnifStateLipCost_def [TopologicalSpace A] (c : (S × A) →ᵇ ℝ) (Lc : ℝ) :
    IsUnifStateLipCost S c Lc =
      ∀ s₁ s₂ : S, ∀ a : A, |c (s₁, a) - c (s₂, a)| ≤ Lc * ‖(s₁ : E) - s₂‖ := rfl

/-- Characterization of `Papers.«arxiv-2604.01378».IsUnifStateLipCost`. -/
@[simp, grind =]
theorem isUnifStateLipCost_iff [TopologicalSpace A] {c : (S × A) →ᵇ ℝ} {Lc : ℝ} :
    IsUnifStateLipCost S c Lc ↔
      ∀ s₁ s₂ : S, ∀ a : A, |c (s₁, a) - c (s₂, a)| ≤ Lc * ‖(s₁ : E) - s₂‖ := Iff.rfl

/-- Uniform state-Lipschitz continuity of a deterministic transition map `f : S × A → E`
(Assumption 2): `‖f(s₁, a) - f(s₂, a)‖ ≤ L_f ‖s₁ - s₂‖` for all `s₁, s₂ ∈ S` and `a ∈ A`. -/
def IsUnifStateLipMap (f : S × A → E) (Lf : ℝ) : Prop :=
  ∀ s₁ s₂ : S, ∀ a : A, ‖f (s₁, a) - f (s₂, a)‖ ≤ Lf * ‖(s₁ : E) - s₂‖

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».IsUnifStateLipMap`. -/
theorem isUnifStateLipMap_def (f : S × A → E) (Lf : ℝ) :
    IsUnifStateLipMap S f Lf =
      ∀ s₁ s₂ : S, ∀ a : A, ‖f (s₁, a) - f (s₂, a)‖ ≤ Lf * ‖(s₁ : E) - s₂‖ := rfl

/-- Characterization of `Papers.«arxiv-2604.01378».IsUnifStateLipMap`. -/
@[simp, grind =]
theorem isUnifStateLipMap_iff {f : S × A → E} {Lf : ℝ} :
    IsUnifStateLipMap S f Lf ↔
      ∀ s₁ s₂ : S, ∀ a : A, ‖f (s₁, a) - f (s₂, a)‖ ≤ Lf * ‖(s₁ : E) - s₂‖ := Iff.rfl

/-- Uniform state-Lipschitz continuity of a state-action value function `Q : (S × A) →ᵇ ℝ`:
`|Q(s₁, a) - Q(s₂, a)| ≤ L ‖s₁ - s₂‖` for all `s₁, s₂ ∈ S` and `a ∈ A`. -/
def IsUnifStateLipQ [TopologicalSpace A] (Q : (S × A) →ᵇ ℝ) (L : ℝ) : Prop :=
  ∀ s₁ s₂ : S, ∀ a : A, |Q (s₁, a) - Q (s₂, a)| ≤ L * ‖(s₁ : E) - s₂‖

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».IsUnifStateLipQ`. -/
theorem isUnifStateLipQ_def [TopologicalSpace A] (Q : (S × A) →ᵇ ℝ) (L : ℝ) :
    IsUnifStateLipQ S Q L =
      ∀ s₁ s₂ : S, ∀ a : A, |Q (s₁, a) - Q (s₂, a)| ≤ L * ‖(s₁ : E) - s₂‖ := rfl

/-- Characterization of `Papers.«arxiv-2604.01378».IsUnifStateLipQ`. -/
@[simp, grind =]
theorem isUnifStateLipQ_iff [TopologicalSpace A] {Q : (S × A) →ᵇ ℝ} {L : ℝ} :
    IsUnifStateLipQ S Q L ↔
      ∀ s₁ s₂ : S, ∀ a : A, |Q (s₁, a) - Q (s₂, a)| ≤ L * ‖(s₁ : E) - s₂‖ := Iff.rfl

/-- Uniform state-Lipschitz continuity of `Q` transfers with the same constant `L` to
`actionInfValue Q`. -/
theorem abs_actionInfValue_sub_state_le [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {Q : (S × A) →ᵇ ℝ} {L : ℝ} (hQ : IsUnifStateLipQ S Q L) (s₁ s₂ : S) :
    |actionInfValue Q s₁ - actionInfValue Q s₂| ≤ L * ‖(s₁ : E) - s₂‖ := by
  rw [actionInfValue_apply, actionInfValue_apply]
  exact abs_iInf_sub_iInf_le (bddBelow_action_slice Q s₁) (bddBelow_action_slice Q s₂) fun a ↦
    hQ s₁ s₂ a

end LipschitzPredicates

/-! ### 4. True Bellman optimality operator and Banach fixed point -/

section TrueBellman

/-- Pointwise bound on expected value differences for bounded continuous functions under probability
measures: `|∫ z, u₁ z ∂μ - ∫ z, u₂ z ∂μ| ≤ ‖u₁ - u₂‖`. -/
theorem abs_integral_bcf_sub_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (u₁ u₂ : E →ᵇ ℝ) :
    |∫ z, u₁ z ∂μ - ∫ z, u₂ z ∂μ| ≤ ‖u₁ - u₂‖ := by
  have hint₁ : Integrable u₁ μ := u₁.integrable μ
  have hint₂ : Integrable u₂ μ := u₂.integrable μ
  rw [← integral_sub hint₁ hint₂]
  refine abs_integral_le_integral_abs.trans ?_
  have hle : (fun z ↦ |u₁ z - u₂ z|) ≤ fun _ ↦ ‖u₁ - u₂‖ := fun z ↦
    (u₁ - u₂).norm_coe_le_norm z
  calc
    ∫ z, |u₁ z - u₂ z| ∂μ ≤ ∫ _, ‖u₁ - u₂‖ ∂μ :=
      integral_mono_ae (hint₁.sub hint₂).abs (integrable_const _) (ae_of_all μ hle)
    _ = ‖u₁ - u₂‖ := by simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- True Bellman optimality operator `T⋆` on `(S × A) →ᵇ ℝ` (`\label{eq: true bellman operator}`):
`(T⋆ Q)(s, a) = c(s, a) + γ * ∫ s', V_Q(s') P(ds' | s, a)`. -/
noncomputable def trueBellmanOp (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (Q : (S × A) →ᵇ ℝ) : (S × A) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : S × A ↦
      c p + γ * ∫ z, extendValue S hSne hScomp hSconv (actionInfValue Q) z ∂(P p))
    (c.continuous.add (continuous_const.mul
      (hPcont (extendValue S hSne hScomp hSconv (actionInfValue Q)))))
    (‖c‖ + |γ| * ‖Q‖)
    fun p ↦ by
      have hint : Integrable (extendValue S hSne hScomp hSconv (actionInfValue Q)) (P p) :=
        (extendValue S hSne hScomp hSconv (actionInfValue Q)).integrable (P p)
      have hbd : |∫ z, extendValue S hSne hScomp hSconv (actionInfValue Q) z ∂(P p)| ≤ ‖Q‖ := by
        have hle : (fun z ↦ |extendValue S hSne hScomp hSconv (actionInfValue Q) z|) ≤
            fun _ ↦ ‖Q‖ := fun z ↦
          ((extendValue S hSne hScomp hSconv (actionInfValue Q)).norm_coe_le_norm z).trans
            ((norm_extendValue_le S hSne hScomp hSconv (actionInfValue Q)).trans
              (norm_actionInfValue_le Q))
        refine abs_integral_le_integral_abs.trans ?_
        calc
          ∫ z, |extendValue S hSne hScomp hSconv (actionInfValue Q) z| ∂(P p)
              ≤ ∫ _, ‖Q‖ ∂(P p) :=
                integral_mono_ae hint.abs (integrable_const _) (ae_of_all (P p) hle)
          _ = ‖Q‖ := by simp
      calc
        ‖c p + γ * ∫ z, extendValue S hSne hScomp hSconv (actionInfValue Q) z ∂(P p)‖
            ≤ ‖c p‖ + ‖γ * ∫ z, extendValue S hSne hScomp hSconv (actionInfValue Q) z ∂(P p)‖ :=
              norm_add_le _ _
        _ ≤ ‖c‖ + |γ| * ‖Q‖ := by
            rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact add_le_add (c.norm_coe_le_norm p)
              (mul_le_mul_of_nonneg_left hbd (abs_nonneg γ))

/-- Pointwise evaluation of `Papers.«arxiv-2604.01378».trueBellmanOp`. -/
@[simp, grind =]
theorem trueBellmanOp_apply (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (Q : (S × A) →ᵇ ℝ) (s : S) (a : A) :
    trueBellmanOp S hSne hScomp hSconv c γ P hPcont Q (s, a) =
      c (s, a) + γ * ∫ z, extendValue S hSne hScomp hSconv (actionInfValue Q) z ∂(P (s, a)) :=
  rfl

/-- Additive-noise representation of the true Bellman optimality operator: when
`P (s, a) = P_eps.map (fun eps ↦ f⋆(s, a) + eps)`, the transition integral equals the expectation
over the noise distribution `P_eps`. -/
theorem trueBellmanOp_eq_additiveNoise (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (fStar : S × A → E) (P_eps : Measure E)
    (hP_push : ∀ s a, P (s, a) = P_eps.map (fun eps : E ↦ fStar (s, a) + eps))
    (Q : (S × A) →ᵇ ℝ) (s : S) (a : A) :
    trueBellmanOp S hSne hScomp hSconv c γ P hPcont Q (s, a) =
      c (s, a) + γ * ∫ eps, extendValue S hSne hScomp hSconv (actionInfValue Q)
        (fStar (s, a) + eps) ∂P_eps := by
  have hmeas : AEMeasurable (fun eps : E ↦ fStar (s, a) + eps) P_eps :=
    (continuous_const.add continuous_id).aemeasurable
  have hint : AEStronglyMeasurable
      (extendValue S hSne hScomp hSconv (actionInfValue Q))
      (P_eps.map (fun eps : E ↦ fStar (s, a) + eps)) :=
    (extendValue S hSne hScomp hSconv (actionInfValue Q)).continuous.aestronglyMeasurable
  rw [trueBellmanOp_apply, hP_push s a, integral_map hmeas hint]

/-- Supremum-norm Lipschitz bound on `Papers.«arxiv-2604.01378».trueBellmanOp` with modulus `γ`:
`‖T⋆ Q₁ - T⋆ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖` for `0 ≤ γ`. -/
theorem norm_trueBellmanOp_sub_le (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (Q₁ Q₂ : (S × A) →ᵇ ℝ) :
    ‖trueBellmanOp S hSne hScomp hSconv c γ P hPcont Q₁ -
        trueBellmanOp S hSne hScomp hSconv c γ P hPcont Q₂‖ ≤
      γ * ‖Q₁ - Q₂‖ := by
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hγ0 (norm_nonneg (Q₁ - Q₂)))]
  intro ⟨s, a⟩
  rw [FunLike.coe_sub, Pi.sub_apply, trueBellmanOp_apply, trueBellmanOp_apply]
  have hsub :
      (c (s, a) +
        γ * ∫ z, extendValue S hSne hScomp hSconv (actionInfValue Q₁) z ∂(P (s, a))) -
      (c (s, a) +
        γ * ∫ z, extendValue S hSne hScomp hSconv (actionInfValue Q₂) z ∂(P (s, a))) =
      γ * (∫ z, extendValue S hSne hScomp hSconv (actionInfValue Q₁) z ∂(P (s, a)) -
        ∫ z, extendValue S hSne hScomp hSconv (actionInfValue Q₂) z ∂(P (s, a))) := by
    ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  refine (abs_integral_bcf_sub_le (P (s, a))
    (extendValue S hSne hScomp hSconv (actionInfValue Q₁))
    (extendValue S hSne hScomp hSconv (actionInfValue Q₂))).trans ?_
  rw [BoundedContinuousFunction.norm_le (norm_nonneg (Q₁ - Q₂))]
  intro z
  rw [FunLike.coe_sub, Pi.sub_apply, extendValue_apply, extendValue_apply,
    Real.norm_eq_abs]
  exact abs_actionInfValue_sub_le_norm Q₁ Q₂ _

/-- For `0 ≤ γ < 1`, the true Bellman optimality operator `T⋆` is a `γ`-contraction on
`(S × A) →ᵇ ℝ`. -/
theorem contractingWith_trueBellmanOp (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p))) :
    ContractingWith γ.toNNReal (trueBellmanOp S hSne hScomp hSconv c γ P hPcont) := by
  refine ⟨Real.toNNReal_lt_one.mpr hγ1, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ0]
  exact norm_trueBellmanOp_sub_le S hSne hScomp hSconv c hγ0 P hPcont Q₁ Q₂

/-- Unique Banach fixed point `Q^\star` of the true Bellman optimality operator `T⋆` for
`0 ≤ γ < 1`. -/
noncomputable def trueQ (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p))) :
    (S × A) →ᵇ ℝ :=
  (contractingWith_trueBellmanOp S hSne hScomp hSconv c hγ0 hγ1 P hPcont).fixedPoint
    (trueBellmanOp S hSne hScomp hSconv c γ P hPcont)

/-- Optimal state value function `V^\star(s) = min_{a ∈ A} Q^\star(s, a)`. -/
noncomputable def trueV (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p))) : S →ᵇ ℝ :=
  actionInfValue (trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont)

/-- Bellman optimality fixed-point equation `T⋆ Q^\star = Q^\star`. -/
theorem trueBellmanOp_trueQ (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p))) :
    trueBellmanOp S hSne hScomp hSconv c γ P hPcont
        (trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont) =
      trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont :=
  (contractingWith_trueBellmanOp S hSne hScomp hSconv c hγ0 hγ1 P hPcont).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point `Q^\star` of the true Bellman optimality operator `T⋆`. -/
theorem eq_trueQ_of_isFixedPt (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    {Q : (S × A) →ᵇ ℝ}
    (hQ : trueBellmanOp S hSne hScomp hSconv c γ P hPcont Q = Q) :
    Q = trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont :=
  (contractingWith_trueBellmanOp S hSne hScomp hSconv c hγ0 hγ1 P hPcont).fixedPoint_unique hQ

end TrueBellman

end Papers.arxiv_2604_01378
