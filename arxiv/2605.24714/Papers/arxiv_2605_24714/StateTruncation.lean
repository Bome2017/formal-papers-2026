module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zanni, Mohamad Assaad, Touraj
   Soleymani, "Age of Information Optimization for Status Updates in Integrated Sensing and
   Communication Systems", arXiv:2605.24714 (v1), https://arxiv.org/abs/2605.24714v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.BellmanDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_24714.BellmanOperators

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Integral.Pi

/-!
# State-Space Truncation, Discounted Occupancy, and Truncation Error Bound

This module formalizes Section 3.3 of the paper: truncation of the unbounded reachable AoI state
space `𝒮` to the finite set `𝒮_A = {(α^m, α^b) : 1 ≤ α^b ≤ α^m ≤ A}`, the finite truncated MDP
instantiated on `BellmanDuality` carriers, the discounted occupancy measure `d^π` and outer-region
bound (Lemma 11), the pathwise coupling proof of the truncation error bound (Theorem 2), and the
closed-form truncation criteria for target tolerances `ε` and `ε̂ = (1 - γ) * ε`.

## Main declarations

* `Papers.arxiv_2605_24714.TruncatedState`, `Papers.arxiv_2605_24714.clipState`:
  finite truncated state space `𝒮_A` and boundary projection `(min α^m A, min α^b A)`.
* `Papers.arxiv_2605_24714.truncStepState`, `Papers.arxiv_2605_24714.truncKernel`,
  `Papers.arxiv_2605_24714.truncCost`, `Papers.arxiv_2605_24714.truncOptVal`,
  `Papers.arxiv_2605_24714.truncOptPolicy`: finite truncated MDP via
  `ProbabilityTheory.IsMDPTransitionKernel`, `ProbabilityTheory.mdpOptimalValue`, and
  `ProbabilityTheory.mdpGreedyRule`.
* `Papers.arxiv_2605_24714.discountedOccupancy`,
  `Papers.arxiv_2605_24714.outerRegionOccupancy`,
  `Papers.arxiv_2605_24714.outerRegionOccupancy_le`: discounted occupancy measure and Lemma 11.
* `Papers.arxiv_2605_24714.extendTruncPolicy`,
  `Papers.arxiv_2605_24714.truncationError_le`: policy extension, pathwise coupling, and
  Theorem 2 (`V^*_∞(1,1) - V^*_A(1,1) ≤ γ^A / (1 - γ)^2`).
* `Papers.arxiv_2605_24714.truncationError_le_of_ceil_log`,
  `Papers.arxiv_2605_24714.truncationError_le_of_normalized_ceil_log`: closed-form truncation
  criteria and verification on the Section 5.1 numerical witness `sec51Params`.

## Source correspondence

* `Journal.tex` (`arXiv:2605.24714v1`):
  * Section 3.3 opening: `TruncatedState`, `clipState`, `truncKernel`, `truncCost`,
    `truncOptVal`, `truncOptPolicy`, `discountedOccupancy`, `outerRegionOccupancy`.
  * Lemma 11: `outerRegionOccupancy_le`.
  * Theorem 2: `truncationError_le`.
  * Criteria (`\eqref{eq:truncation-threshold}`, `\eqref{eq:truncation-threshold-2}`) and Table 1:
    `truncationError_le_of_ceil_log`, `truncationError_le_of_normalized_ceil_log`,
    `sec51_normalized_ceil_log_eq`, `sec51_truncationError_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2605_24714

/-! ### Truncated State Space `𝒮_A` and Boundary Clipping -/

/-- Finite truncated AoI state space `𝒮_A = {(α^m, α^b) ∈ 𝒮 : α^m ≤ A}`. -/
abbrev TruncatedState (A : ℕ) : Type :=
  { s : ReachableState // s.αm ≤ A }

namespace TruncatedState

/-- Extensionality for `TruncatedState A` in terms of `αm` and `αb`. -/
@[ext]
theorem ext {A : ℕ} {s t : TruncatedState A}
    (hm : s.1.αm = t.1.αm) (hb : s.1.αb = t.1.αb) : s = t :=
  Subtype.ext (ReachableState.ext hm hb)

/-- Finite enumeration of `TruncatedState A` via injection into `Fin (A + 1) × Fin (A + 1)`. -/
noncomputable instance instFintype (A : ℕ) : Fintype (TruncatedState A) :=
  Fintype.ofInjective
    (fun s : TruncatedState A ↦
      ((⟨s.1.αm, Nat.lt_succ_of_le s.2⟩ : Fin (A + 1)),
        (⟨s.1.αb, Nat.lt_succ_of_le (s.1.αb_le_αm.trans s.2)⟩ : Fin (A + 1))))
    fun _ _ h ↦ ext (congrArg (fun x ↦ x.1.1) h) (congrArg (fun x ↦ x.2.1) h)

/-- Initial state `(1, 1)` in the truncated state space `𝒮_A` for `1 ≤ A`. -/
def init (A : ℕ) (hA : 1 ≤ A) : TruncatedState A :=
  ⟨ReachableState.init, hA⟩

@[simp, grind =]
theorem coe_init (A : ℕ) (hA : 1 ≤ A) : (init A hA).1 = ReachableState.init := rfl

end TruncatedState

/-- Boundary projection `(α^m, α^b) ↦ (min α^m A, min α^b A)` into `TruncatedState A`. -/
def clipState (A : ℕ) (hA : 1 ≤ A) (s : ReachableState) : TruncatedState A :=
  ⟨ReachableState.mkState (min s.αm A) (min s.αb A)
    (le_min s.one_le_αb hA) (min_le_min s.αb_le_αm le_rfl),
    min_le_right _ _⟩

/-- Equational unfolding of `clipState`. -/
theorem clipState_def (A : ℕ) (hA : 1 ≤ A) (s : ReachableState) :
    clipState A hA s =
      ⟨ReachableState.mkState (min s.αm A) (min s.αb A)
        (le_min s.one_le_αb hA) (min_le_min s.αb_le_αm le_rfl),
        min_le_right _ _⟩ := rfl

@[simp, grind =]
theorem αm_clipState (A : ℕ) (hA : 1 ≤ A) (s : ReachableState) :
    (clipState A hA s).1.αm = min s.αm A := rfl

@[simp, grind =]
theorem αb_clipState (A : ℕ) (hA : 1 ≤ A) (s : ReachableState) :
    (clipState A hA s).1.αb = min s.αb A := rfl

@[simp, grind =]
theorem clipState_init (A : ℕ) (hA : 1 ≤ A) :
    clipState A hA ReachableState.init = ⟨ReachableState.init, hA⟩ := by
  ext <;> simp [hA]

@[simp]
theorem clipState_coe (A : ℕ) (hA : 1 ≤ A) (s : TruncatedState A) :
    clipState A hA s.1 = s := by
  ext <;> simp [s.2, s.1.αb_le_αm.trans s.2]

theorem clipState_coe_eq_self {A : ℕ} (hA : 1 ≤ A) {s : ReachableState} (hs : s.αm ≤ A) :
    (clipState A hA s).1 = s := by
  ext <;> simp [hs, s.αb_le_αm.trans hs]

theorem clipState_idem (A : ℕ) (hA : 1 ≤ A) (s : ReachableState) :
    clipState A hA (clipState A hA s).1 = clipState A hA s :=
  clipState_coe A hA (clipState A hA s)

/-! ### Finite Truncated MDP on `BellmanDuality` Carriers -/

/-- One-step transition of the truncated MDP obtained by applying `stepState` and clipping. -/
def truncStepState (A : ℕ) (hA : 1 ≤ A) (s : TruncatedState A) (u : ISACAction)
    (succ : Bool) : TruncatedState A :=
  clipState A hA (stepState s.1 u succ)

/-- Equational unfolding of `truncStepState`. -/
theorem truncStepState_def (A : ℕ) (hA : 1 ≤ A) (s : TruncatedState A) (u : ISACAction)
    (succ : Bool) :
    truncStepState A hA s u succ = clipState A hA (stepState s.1 u succ) := rfl

@[simp, grind =]
theorem αm_truncStepState (A : ℕ) (hA : 1 ≤ A) (s : TruncatedState A) (u : ISACAction)
    (succ : Bool) :
    (truncStepState A hA s u succ).1.αm = min (stepState s.1 u succ).αm A := rfl

@[simp, grind =]
theorem αb_truncStepState (A : ℕ) (hA : 1 ≤ A) (s : TruncatedState A) (u : ISACAction)
    (succ : Bool) :
    (truncStepState A hA s u succ).1.αb = min (stepState s.1 u succ).αb A := rfl

/-- Exact clipping commutation identity: stepping from a clipped state and clipping agrees with
stepping from the unclipped state and clipping. -/
theorem clipState_stepState_clipState (A : ℕ) (hA : 1 ≤ A) (s : ReachableState)
    (u : ISACAction) (succ : Bool) :
    clipState A hA (stepState (clipState A hA s).1 u succ) =
      clipState A hA (stepState s u succ) := by
  ext <;> cases succ <;> cases u <;> simp <;> omega

/-- Transition kernel `P_A(s, u, s')` of the truncated MDP on `TruncatedState A`. -/
def truncKernel (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (s : TruncatedState A) (u : ISACAction) (s' : TruncatedState A) : ℝ :=
  (if s' = truncStepState A hA s u true then p.actionProb u else 0) +
    (if s' = truncStepState A hA s u false then 1 - p.actionProb u else 0)

/-- Equational unfolding of `truncKernel`. -/
theorem truncKernel_def (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (s : TruncatedState A) (u : ISACAction) (s' : TruncatedState A) :
    truncKernel p A hA s u s' =
      (if s' = truncStepState A hA s u true then p.actionProb u else 0) +
        (if s' = truncStepState A hA s u false then 1 - p.actionProb u else 0) := rfl

@[simp, grind =]
theorem truncKernel_apply (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (s : TruncatedState A) (u : ISACAction) (s' : TruncatedState A) :
    truncKernel p A hA s u s' =
      (if s' = truncStepState A hA s u true then p.actionProb u else 0) +
        (if s' = truncStepState A hA s u false then 1 - p.actionProb u else 0) := rfl

/-- Weighted expectation over the truncated transition kernel `truncKernel`. -/
theorem sum_truncKernel_mul (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (s : TruncatedState A) (u : ISACAction) (f : TruncatedState A → ℝ) :
    (∑ s' : TruncatedState A, truncKernel p A hA s u s' * f s') =
      p.actionProb u * f (truncStepState A hA s u true) +
        (1 - p.actionProb u) * f (truncStepState A hA s u false) := by
  simp_rw [truncKernel_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp

/-- One-step integral identity over `slotProb` for `truncStepState`. -/
theorem integral_slotProb_truncStepState {p : ISACParams} (hp : IsOrderedISAC p)
    (A : ℕ) (hA : 1 ≤ A) (s : TruncatedState A) (u : ISACAction)
    (f : TruncatedState A → ℝ) :
    (∫ w : ℝ, f (truncStepState A hA s u (decide (w ≤ p.actionProb u))) ∂slotProb) =
      p.actionProb u * f (truncStepState A hA s u true) +
        (1 - p.actionProb u) * f (truncStepState A hA s u false) := by
  simpa using integral_slotProb_bernoulli (hp.actionProb_nonneg u) (hp.actionProb_le_one u)
    (fun b ↦ f (truncStepState A hA s u b))

/-- `truncKernel p A hA` is a valid row-stochastic `ProbabilityTheory.IsMDPTransitionKernel`. -/
theorem isMDPTransitionKernel_truncKernel {p : ISACParams} (hp : IsOrderedISAC p)
    (A : ℕ) (hA : 1 ≤ A) :
    ProbabilityTheory.IsMDPTransitionKernel (truncKernel p A hA) := by
  rw [ProbabilityTheory.isMDPTransitionKernel_iff]
  intro u
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [truncKernel_apply]
    refine add_nonneg ?_ ?_
    · split_ifs
      · exact hp.actionProb_nonneg u
      · exact le_rfl
    · split_ifs
      · exact hp.one_sub_actionProb_nonneg u
      · exact le_rfl
  · have hsum := sum_truncKernel_mul p A hA s u (fun _ ↦ 1)
    simpa only [mul_one, add_sub_cancel] using hsum

/-- One-step stage cost `c_A(s, u) = stageCost p s.1 u` on `TruncatedState A`. -/
def truncCost (p : ISACParams) (A : ℕ) (s : TruncatedState A) (u : ISACAction) : ℝ :=
  stageCost p s.1 u

/-- Equational unfolding of `truncCost`. -/
theorem truncCost_def (p : ISACParams) (A : ℕ) (s : TruncatedState A) (u : ISACAction) :
    truncCost p A s u = stageCost p s.1 u := rfl

@[simp, grind =]
theorem truncCost_apply (p : ISACParams) (A : ℕ) (s : TruncatedState A) (u : ISACAction) :
    truncCost p A s u = stageCost p s.1 u := rfl

/-- Nonnegativity of `truncCost` under `IsOrderedISAC p`. -/
theorem truncCost_nonneg {p : ISACParams} (hp : IsOrderedISAC p) (A : ℕ)
    (s : TruncatedState A) (u : ISACAction) : 0 ≤ truncCost p A s u :=
  stageCost_nonneg hp s.1 u

/-- Uniform upper bound `truncCost p A s u ≤ A + p.c₂` on `TruncatedState A`. -/
theorem truncCost_le {p : ISACParams} (hp : IsOrderedISAC p) (A : ℕ)
    (s : TruncatedState A) (u : ISACAction) : truncCost p A s u ≤ (A : ℝ) + p.c₂ := by
  have h1 := stageCost_le hp s.1 u
  have h2 : (s.1.αm : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr s.2
  rw [truncCost_apply]
  linarith

/-- Optimal discounted value function `V^A` of the finite truncated MDP on `TruncatedState A`. -/
noncomputable def truncOptVal (p : ISACParams) (A : ℕ) (hA : 1 ≤ A) :
    TruncatedState A → ℝ :=
  ProbabilityTheory.mdpOptimalValue (truncKernel p A hA) (truncCost p A) p.γ

/-- Equational unfolding of `truncOptVal`. -/
theorem truncOptVal_def (p : ISACParams) (A : ℕ) (hA : 1 ≤ A) :
    truncOptVal p A hA =
      ProbabilityTheory.mdpOptimalValue (truncKernel p A hA) (truncCost p A) p.γ := rfl

/-- Optimal stationary deterministic policy `π_A` of the finite truncated MDP. -/
noncomputable def truncOptPolicy (p : ISACParams) (A : ℕ) (hA : 1 ≤ A) :
    TruncatedState A → ISACAction :=
  ProbabilityTheory.mdpGreedyRule (truncKernel p A hA) (truncCost p A) p.γ

/-- Equational unfolding of `truncOptPolicy`. -/
theorem truncOptPolicy_def (p : ISACParams) (A : ℕ) (hA : 1 ≤ A) :
    truncOptPolicy p A hA =
      ProbabilityTheory.mdpGreedyRule (truncKernel p A hA) (truncCost p A) p.γ := rfl

/-- The finite-state greedy rule `truncOptPolicy` attains `truncOptVal`. -/
theorem truncPolicyValue_truncOptPolicy {p : ISACParams} (hp : IsOrderedISAC p)
    (A : ℕ) (hA : 1 ≤ A) :
    ProbabilityTheory.mdpPolicyValue (truncKernel p A hA) (truncCost p A) p.γ
      (ProbabilityTheory.deterministicPolicyMatrix (truncOptPolicy p A hA)) =
      truncOptVal p A hA :=
  ProbabilityTheory.mdpPolicyValue_mdpGreedyRule (isMDPTransitionKernel_truncKernel hp A hA)
    (truncCost p A) hp.γ_pos.le hp.γ_lt_one

/-! ### Discounted Occupancy Measure and Lemma 11 -/

/-- Normalized discounted occupancy measure `d^π(s)` starting from `s₀`. -/
noncomputable def discountedOccupancy (p : ISACParams) (π : CausalPolicy)
    (s₀ s : ReachableState) : ℝ :=
  (1 - p.γ) * ∑' k : ℕ, p.γ ^ k * unitIntervalProb.real {ω | rolloutState p π s₀ k ω = s}

/-- Equational unfolding of `discountedOccupancy`. -/
theorem discountedOccupancy_def (p : ISACParams) (π : CausalPolicy) (s₀ s : ReachableState) :
    discountedOccupancy p π s₀ s =
      (1 - p.γ) *
        ∑' k : ℕ, p.γ ^ k * unitIntervalProb.real {ω | rolloutState p π s₀ k ω = s} := rfl

/-- Normalized discounted occupancy `d^π(B_i)` of the outer region `B_i = {s : α^m ≥ A + i}`
starting from `(1, 1)`. -/
noncomputable def outerRegionOccupancy (p : ISACParams) (π : CausalPolicy) (A i : ℕ) : ℝ :=
  (1 - p.γ) *
    ∑' k : ℕ, p.γ ^ k *
      unitIntervalProb.real {ω | A + i ≤ (rolloutState p π ReachableState.init k ω).αm}

/-- Equational unfolding of `outerRegionOccupancy`. -/
theorem outerRegionOccupancy_def (p : ISACParams) (π : CausalPolicy) (A i : ℕ) :
    outerRegionOccupancy p π A i =
      (1 - p.γ) *
        ∑' k : ℕ, p.γ ^ k *
          unitIntervalProb.real
            {ω | A + i ≤ (rolloutState p π ReachableState.init k ω).αm} := rfl

private lemma unitIntervalProb_real_le_one (S : Set (ℕ → ℝ)) :
    unitIntervalProb.real S ≤ 1 :=
  (measureReal_mono (Set.subset_univ S)).trans_eq (by simp)

/-- Nonnegativity of `discountedOccupancy`. -/
theorem discountedOccupancy_nonneg {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s₀ s : ReachableState) : 0 ≤ discountedOccupancy p π s₀ s := by
  rw [discountedOccupancy_def]
  exact mul_nonneg hp.one_sub_γ_pos.le
    (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hp.γ_pos.le k) measureReal_nonneg)

/-- Summability of the discounted state-occupancy probability series for a fixed state `s`. -/
theorem summable_discountedStateProb {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s₀ s : ReachableState) :
    Summable (fun k : ℕ ↦ p.γ ^ k * unitIntervalProb.real {ω | rolloutState p π s₀ k ω = s}) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hp.γ_pos.le k) measureReal_nonneg)
    (fun k ↦ mul_le_of_le_one_right (pow_nonneg hp.γ_pos.le k) (unitIntervalProb_real_le_one _))
    (summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one)

/-- Summability of `discountedOccupancy p π s₀` across all reachable states `s : 𝒮`. -/
theorem summable_discountedOccupancy {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (s₀ : ReachableState) :
    Summable (discountedOccupancy p π s₀) := by
  refine summable_of_sum_le (c := 1) (discountedOccupancy_nonneg hp π s₀) fun F ↦ ?_
  have hsum :
      ∑ s ∈ F, discountedOccupancy p π s₀ s =
        (1 - p.γ) *
          ∑' k : ℕ, p.γ ^ k * ∑ s ∈ F, unitIntervalProb.real {ω | rolloutState p π s₀ k ω = s} := by
    simp only [discountedOccupancy_def, ← Finset.mul_sum]
    congr 1
    rw [← Summable.tsum_finsetSum (fun s _ ↦ summable_discountedStateProb hp π s₀ s)]
    refine tsum_congr fun k ↦ ?_
    rw [Finset.mul_sum]
  have hbound : ∀ k : ℕ,
      p.γ ^ k * ∑ s ∈ F, unitIntervalProb.real {ω | rolloutState p π s₀ k ω = s} ≤ p.γ ^ k := by
    intro k
    refine mul_le_of_le_one_right (pow_nonneg hp.γ_pos.le k) ?_
    have hdisj : (F : Set ReachableState).PairwiseDisjoint
        fun s ↦ {ω : ℕ → ℝ | rolloutState p π s₀ k ω = s} := fun s _ t _ hst ↦
      Set.disjoint_left.mpr fun ω hωs hωt ↦ hst (hωs.symm.trans hωt)
    have hmeas : ∀ s ∈ F, MeasurableSet {ω : ℕ → ℝ | rolloutState p π s₀ k ω = s} :=
      fun s _ ↦ (measurableSet_singleton s).preimage (measurable_rolloutState p π s₀ k)
    rw [← measureReal_biUnion_finset hdisj hmeas]
    exact unitIntervalProb_real_le_one _
  have hser : Summable (fun k : ℕ ↦
      p.γ ^ k * ∑ s ∈ F, unitIntervalProb.real {ω | rolloutState p π s₀ k ω = s}) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg hp.γ_pos.le k)
        (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))
      hbound (summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one)
  rw [hsum]
  calc
    (1 - p.γ) * ∑' k : ℕ, p.γ ^ k * ∑ s ∈ F, unitIntervalProb.real {ω | rolloutState p π s₀ k ω = s}
        ≤ (1 - p.γ) * ∑' k : ℕ, p.γ ^ k :=
      mul_le_mul_of_nonneg_left (hser.tsum_le_tsum hbound
        (summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one)) hp.one_sub_γ_pos.le
    _ = 1 := by
      rw [tsum_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one,
        mul_inv_cancel₀ hp.one_sub_γ_pos.ne']

/-- Nonnegativity of `outerRegionOccupancy`. -/
theorem outerRegionOccupancy_nonneg {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (A i : ℕ) : 0 ≤ outerRegionOccupancy p π A i := by
  rw [outerRegionOccupancy_def]
  exact mul_nonneg hp.one_sub_γ_pos.le
    (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hp.γ_pos.le k) measureReal_nonneg)

/-- Summability of the discounted outer-region probability series. -/
theorem summable_outerRegionProb {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (A i : ℕ) :
    Summable (fun k : ℕ ↦
      p.γ ^ k *
        unitIntervalProb.real {ω | A + i ≤ (rolloutState p π ReachableState.init k ω).αm}) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hp.γ_pos.le k) measureReal_nonneg)
    (fun k ↦ mul_le_of_le_one_right (pow_nonneg hp.γ_pos.le k) (unitIntervalProb_real_le_one _))
    (summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one)

/-- Lemma 11: For any causal policy `π` and
`A, i : ℕ`, the discounted occupancy of `B_i = {α^m ≥ A + i}` satisfies
`d^π(B_i) ≤ γ^(A + i - 1)`. -/
theorem outerRegionOccupancy_le {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (A i : ℕ) :
    outerRegionOccupancy p π A i ≤ p.γ ^ (A + i - 1) := by
  let f : ℕ → ℝ := fun k ↦
    p.γ ^ k * unitIntervalProb.real {ω | A + i ≤ (rolloutState p π ReachableState.init k ω).αm}
  have hf_sum : Summable f := summable_outerRegionProb hp π A i
  have hf_zero : ∀ k : ℕ, k < A + i - 1 → f k = 0 := by
    intro k hk
    have hempty : {ω | A + i ≤ (rolloutState p π ReachableState.init k ω).αm} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hα := αm_rolloutStatePrefix_le p π ReachableState.init k (fun j ↦ ω j.1)
      have hinit : ReachableState.init.αm = 1 := rfl
      change (rolloutState p π ReachableState.init k ω).αm ≤ ReachableState.init.αm + k at hα
      omega
    simp [f, hempty]
  have hsplit : ∑' k : ℕ, f k =
      (∑ k ∈ Finset.range (A + i - 1), f k) + ∑' k : ℕ, f (k + (A + i - 1)) :=
    (hf_sum.sum_add_tsum_nat_add (A + i - 1)).symm
  have hfin : ∑ k ∈ Finset.range (A + i - 1), f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hf_zero k (Finset.mem_range.mp hk)
  have htail_sum : Summable (fun k : ℕ ↦ f (k + (A + i - 1))) :=
    (summable_nat_add_iff (A + i - 1)).mpr hf_sum
  have hgeom_shift : Summable (fun k : ℕ ↦ p.γ ^ (k + (A + i - 1))) := by
    have h := (summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one).mul_left (p.γ ^ (A + i - 1))
    refine h.congr fun k ↦ ?_
    rw [pow_add, mul_comm]
  have htail_le : ∑' k : ℕ, f (k + (A + i - 1)) ≤ ∑' k : ℕ, p.γ ^ (k + (A + i - 1)) :=
    htail_sum.tsum_le_tsum
      (fun k ↦ mul_le_of_le_one_right (pow_nonneg hp.γ_pos.le _) (unitIntervalProb_real_le_one _))
      hgeom_shift
  have hgeom_val : (∑' k : ℕ, p.γ ^ (k + (A + i - 1))) = p.γ ^ (A + i - 1) * (1 - p.γ)⁻¹ := by
    have hmul : (fun k : ℕ ↦ p.γ ^ (k + (A + i - 1))) =
        fun k : ℕ ↦ p.γ ^ (A + i - 1) * p.γ ^ k := by
      ext k
      rw [pow_add, mul_comm]
    rw [hmul, tsum_mul_left, tsum_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one]
  rw [outerRegionOccupancy_def]
  change (1 - p.γ) * ∑' k : ℕ, f k ≤ p.γ ^ (A + i - 1)
  rw [hsplit, hfin, zero_add]
  have h1 : (1 - p.γ) * ∑' k : ℕ, f (k + (A + i - 1)) ≤
      (1 - p.γ) * (p.γ ^ (A + i - 1) * (1 - p.γ)⁻¹) :=
    mul_le_mul_of_nonneg_left (htail_le.trans_eq hgeom_val) hp.one_sub_γ_pos.le
  have h2 : (1 - p.γ) * (p.γ ^ (A + i - 1) * (1 - p.γ)⁻¹) = p.γ ^ (A + i - 1) := by
    rw [mul_left_comm, mul_inv_cancel₀ hp.one_sub_γ_pos.ne', mul_one]
  exact h1.trans_eq h2

private lemma ofReal_discount_mul_measureReal {p : ISACParams} (hp : IsOrderedISAC p) (k : ℕ)
    (S : Set (ℕ → ℝ)) :
    ENNReal.ofReal ((1 - p.γ) * p.γ ^ k) * unitIntervalProb S =
      ENNReal.ofReal ((1 - p.γ) * (p.γ ^ k * unitIntervalProb.real S)) := by
  rw [Measure.real_def, ← mul_assoc,
    ENNReal.ofReal_mul (mul_nonneg hp.one_sub_γ_pos.le (pow_nonneg hp.γ_pos.le k)),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Outer-region occupancy `d^π(B_i)` equals the countable sum of `discountedOccupancy` over
states in `B_i = {s : A + i ≤ s.αm}`. -/
theorem outerRegionOccupancy_eq_tsum_discountedOccupancy {p : ISACParams} (hp : IsOrderedISAC p)
    (π : CausalPolicy) (A i : ℕ) :
    outerRegionOccupancy p π A i =
      ∑' s : ReachableState,
        if A + i ≤ s.αm then discountedOccupancy p π ReachableState.init s else 0 := by
  let g : ℕ → ReachableState → ℝ≥0∞ := fun k s ↦
    ENNReal.ofReal ((1 - p.γ) * p.γ ^ k) *
      if A + i ≤ s.αm then
        unitIntervalProb {ω | rolloutState p π ReachableState.init k ω = s}
      else 0
  have hrow : ∀ k : ℕ,
      ∑' s : ReachableState, g k s =
        ENNReal.ofReal ((1 - p.γ) * p.γ ^ k) *
          unitIntervalProb {ω | A + i ≤ (rolloutState p π ReachableState.init k ω).αm} := by
    intro k
    rw [ENNReal.tsum_mul_left]
    congr 1
    let F : ReachableState → Set (ℕ → ℝ) := fun s ↦
      if A + i ≤ s.αm then {ω | rolloutState p π ReachableState.init k ω = s} else ∅
    have hdisj : Pairwise (fun s t ↦ Disjoint (F s) (F t)) := fun s t hst ↦
      Set.disjoint_left.mpr fun ω hωs hωt ↦ by
        dsimp only [F] at hωs hωt
        split_ifs at hωs hωt
        · exact hst (hωs.symm.trans hωt)
        · exact hωt
        · exact hωs
        · exact hωs
    have hmeas : ∀ s : ReachableState, MeasurableSet (F s) := fun s ↦ by
      by_cases hs : A + i ≤ s.αm
      · simp only [F, hs, ↓reduceIte]
        exact (measurableSet_singleton s).preimage
          (measurable_rolloutState p π ReachableState.init k)
      · simp [F, hs]
    have hunion : {ω | A + i ≤ (rolloutState p π ReachableState.init k ω).αm} = ⋃ s, F s := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨rolloutState p π ReachableState.init k ω, by simp [F, h]⟩
      · rintro ⟨s, hs⟩
        by_cases hsi : A + i ≤ s.αm
        · simp only [F, hsi, ↓reduceIte, Set.mem_ofPred_eq] at hs
          rwa [hs]
        · simp [F, hsi] at hs
    rw [hunion, measure_iUnion hdisj hmeas]
    refine tsum_congr fun s ↦ ?_
    by_cases hs : A + i ≤ s.αm <;> simp [F, hs]
  have hcol : ∀ s : ReachableState,
      ∑' k : ℕ, g k s =
        ENNReal.ofReal
          (if A + i ≤ s.αm then discountedOccupancy p π ReachableState.init s else 0) := by
    intro s
    by_cases hs : A + i ≤ s.αm
    · simp only [hs, ↓reduceIte, g]
      rw [discountedOccupancy_def, ← tsum_mul_left]
      simp_rw [ofReal_discount_mul_measureReal hp]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg hp.one_sub_γ_pos.le
          (mul_nonneg (pow_nonneg hp.γ_pos.le k) measureReal_nonneg))
        ((summable_discountedStateProb hp π ReachableState.init s).mul_left (1 - p.γ))).symm
    · simp [hs, g]
  have hLHS :
      ENNReal.ofReal (outerRegionOccupancy p π A i) = ∑' k : ℕ, ∑' s : ReachableState, g k s := by
    rw [outerRegionOccupancy_def, ← tsum_mul_left]
    simp_rw [hrow, ofReal_discount_mul_measureReal hp]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg hp.one_sub_γ_pos.le
        (mul_nonneg (pow_nonneg hp.γ_pos.le k) measureReal_nonneg))
      ((summable_outerRegionProb hp π A i).mul_left (1 - p.γ))
  have hRHS_nn : ∀ s : ReachableState,
      0 ≤ if A + i ≤ s.αm then discountedOccupancy p π ReachableState.init s else 0 := by
    intro s
    split_ifs
    · exact discountedOccupancy_nonneg hp π ReachableState.init s
    · exact le_rfl
  have hRHS_sum : Summable (fun s : ReachableState ↦
      if A + i ≤ s.αm then discountedOccupancy p π ReachableState.init s else 0) :=
    Summable.of_nonneg_of_le hRHS_nn (fun s ↦ by
      split_ifs
      · exact le_rfl
      · exact discountedOccupancy_nonneg hp π ReachableState.init s)
      (summable_discountedOccupancy hp π ReachableState.init)
  have hRHS :
      ENNReal.ofReal (∑' s : ReachableState,
        if A + i ≤ s.αm then discountedOccupancy p π ReachableState.init s else 0) =
      ∑' s : ReachableState, ∑' k : ℕ, g k s := by
    simp_rw [hcol]
    exact ENNReal.ofReal_tsum_of_nonneg hRHS_nn hRHS_sum
  have heq : ENNReal.ofReal (outerRegionOccupancy p π A i) =
      ENNReal.ofReal (∑' s : ReachableState,
        if A + i ≤ s.αm then discountedOccupancy p π ReachableState.init s else 0) :=
    hLHS.trans (tsum_comm.trans hRHS.symm)
  exact (ENNReal.ofReal_eq_ofReal_iff (outerRegionOccupancy_nonneg hp π A i)
    (tsum_nonneg hRHS_nn)).mp heq

/-! ### Truncated Rollouts, Policy-Value Bridge, Pathwise Coupling, and Theorem 2 -/

/-- Extension of a truncated policy `π_A : 𝒮_A → U` to the full state space `𝒮` via boundary
clipping: `π_A^{ext}(s) = π_A(clipState A hA s)`. -/
def extendTruncPolicy (A : ℕ) (hA : 1 ≤ A) (πA : TruncatedState A → ISACAction) :
    StationaryPolicy :=
  fun s ↦ πA (clipState A hA s)

/-- Equational unfolding of `extendTruncPolicy`. -/
theorem extendTruncPolicy_def (A : ℕ) (hA : 1 ≤ A) (πA : TruncatedState A → ISACAction) :
    extendTruncPolicy A hA πA = fun s ↦ πA (clipState A hA s) := rfl

@[simp, grind =]
theorem extendTruncPolicy_apply (A : ℕ) (hA : 1 ≤ A) (πA : TruncatedState A → ISACAction)
    (s : ReachableState) :
    extendTruncPolicy A hA πA s = πA (clipState A hA s) := rfl

/-- Finite-prefix state rollout of the truncated MDP driven by disturbance `v : Fin k → ℝ` under
stationary policy `d : 𝒮_A → U`. -/
noncomputable def truncRolloutStatePrefix (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) :
    ∀ k : ℕ, (Fin k → ℝ) → TruncatedState A
  | 0, _ => s₀
  | k + 1, v =>
    let sk := truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc)
    let uk := d sk
    truncStepState A hA sk uk (decide (v (Fin.last k) ≤ p.actionProb uk))

@[simp, grind =]
theorem truncRolloutStatePrefix_zero (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (v : Fin 0 → ℝ) :
    truncRolloutStatePrefix p A hA d s₀ 0 v = s₀ := rfl

theorem truncRolloutStatePrefix_succ (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ)
    (v : Fin (k + 1) → ℝ) :
    truncRolloutStatePrefix p A hA d s₀ (k + 1) v =
      truncStepState A hA
        (truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc))
        (d (truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc)))
        (decide (v (Fin.last k) ≤
          p.actionProb (d (truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc))))) :=
  rfl

/-- Finite-prefix shift identity for `truncRolloutStatePrefix` under `Fin.cons w₀ v`. -/
theorem truncRolloutStatePrefix_cons (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (w₀ : ℝ) :
    ∀ (k : ℕ) (v : Fin k → ℝ),
      truncRolloutStatePrefix p A hA d s₀ (k + 1) (Fin.cons w₀ v) =
        truncRolloutStatePrefix p A hA d
          (truncStepState A hA s₀ (d s₀) (decide (w₀ ≤ p.actionProb (d s₀)))) k v
  | 0, _ => rfl
  | k + 1, v => by
    have hinit :
        (fun i : Fin (k + 1) ↦ Fin.cons (α := fun _ ↦ ℝ) w₀ v i.castSucc) =
          Fin.cons (α := fun _ ↦ ℝ) w₀ fun i ↦ v i.castSucc := by
      funext i
      cases i using Fin.cases <;> rfl
    have hlast : Fin.cons (α := fun _ ↦ ℝ) w₀ v (Fin.last (k + 1)) = v (Fin.last k) := by
      rw [← Fin.succ_last]
      exact Fin.cons_succ (α := fun _ ↦ ℝ) w₀ v (Fin.last k)
    have ih := truncRolloutStatePrefix_cons p A hA d s₀ w₀ k (fun i ↦ v i.castSucc)
    rw [truncRolloutStatePrefix_succ, hinit, ih, hlast]
    rfl

private lemma measurable_decide_le_trunc {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ decide (f a ≤ g a)) := by
  have heq : (fun a ↦ decide (f a ≤ g a)) = fun a ↦ if f a ≤ g a then true else false := by
    ext a
    by_cases h : f a ≤ g a <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

private lemma measurable_of_countable_dom_trunc {α β : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) :
    Measurable f := by
  intro s _
  rw [← Set.biUnion_of_singleton (f ⁻¹' s)]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ ↦ measurableSet_singleton a

/-- Measurability of `truncRolloutStatePrefix p A hA d s₀ k`. -/
theorem measurable_truncRolloutStatePrefix (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) :
    ∀ k : ℕ, Measurable (truncRolloutStatePrefix p A hA d s₀ k)
  | 0 => measurable_const
  | k + 1 => by
    have hvInit : Measurable (fun v : Fin (k + 1) → ℝ ↦ fun i : Fin k ↦ v i.castSucc) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hsk : Measurable (fun v : Fin (k + 1) → ℝ ↦
        truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc)) :=
      (measurable_truncRolloutStatePrefix p A hA d s₀ k).comp hvInit
    have huk : Measurable (fun v : Fin (k + 1) → ℝ ↦
        d (truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc))) :=
      (measurable_of_countable_dom_trunc d).comp hsk
    have hsucc : Measurable (fun v : Fin (k + 1) → ℝ ↦
        decide (v (Fin.last k) ≤
          p.actionProb (d (truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc))))) :=
      measurable_decide_le_trunc (measurable_pi_apply (Fin.last k))
        ((measurable_of_countable_dom_trunc p.actionProb).comp huk)
    have hpair : Measurable (fun v : Fin (k + 1) → ℝ ↦
        ((truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc),
          d (truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc))),
          decide (v (Fin.last k) ≤
            p.actionProb
              (d (truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ v i.castSucc)))))) :=
      (hsk.prodMk huk).prodMk hsucc
    exact (measurable_of_countable_dom_trunc
      (fun x : (TruncatedState A × ISACAction) × Bool ↦
        truncStepState A hA x.1.1 x.1.2 x.2)).comp hpair

/-- Pathwise state `S^A_k(ω)` of the truncated MDP driven by `ω : ℕ → ℝ`. -/
noncomputable def truncRolloutState (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ)
    (ω : ℕ → ℝ) : TruncatedState A :=
  truncRolloutStatePrefix p A hA d s₀ k (fun i ↦ ω i.1)

/-- Measurability of `truncRolloutState p A hA d s₀ k`. -/
theorem measurable_truncRolloutState (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ) :
    Measurable (truncRolloutState p A hA d s₀ k) :=
  (measurable_truncRolloutStatePrefix p A hA d s₀ k).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

private lemma measurePreserving_unitIntervalProb_prefix_trunc (m : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ fun i : Fin m ↦ ω i.1)
      unitIntervalProb (Measure.pi (fun _ : Fin m ↦ slotProb)) :=
  ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1, by
    rw [unitIntervalProb_def, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]⟩

/-- Expected stage cost `𝔼[c_A(S^A_k, d(S^A_k))]` of the truncated MDP at slot `k`. -/
noncomputable def truncStepCost (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ) : ℝ :=
  ∫ ω : ℕ → ℝ,
    truncCost p A (truncRolloutState p A hA d s₀ k ω) (d (truncRolloutState p A hA d s₀ k ω))
    ∂unitIntervalProb

/-- Equational unfolding of `truncStepCost`. -/
theorem truncStepCost_def (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ) :
    truncStepCost p A hA d s₀ k =
      ∫ ω : ℕ → ℝ,
        truncCost p A (truncRolloutState p A hA d s₀ k ω) (d (truncRolloutState p A hA d s₀ k ω))
        ∂unitIntervalProb := rfl

/-- Finite-product integral representation of `truncStepCost` on `Fin k → ℝ`. -/
theorem truncStepCost_eq_integral_pi (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ) :
    truncStepCost p A hA d s₀ k =
      ∫ v : Fin k → ℝ,
        truncCost p A (truncRolloutStatePrefix p A hA d s₀ k v)
          (d (truncRolloutStatePrefix p A hA d s₀ k v))
        ∂(Measure.pi (fun _ : Fin k ↦ slotProb)) := by
  have mp := measurePreserving_unitIntervalProb_prefix_trunc k
  have hm : Measurable (fun v : Fin k → ℝ ↦
      truncCost p A (truncRolloutStatePrefix p A hA d s₀ k v)
        (d (truncRolloutStatePrefix p A hA d s₀ k v))) :=
    (measurable_of_countable_dom_trunc (fun s : TruncatedState A ↦ truncCost p A s (d s))).comp
      (measurable_truncRolloutStatePrefix p A hA d s₀ k)
  rw [truncStepCost_def, ← mp.map_eq]
  exact (integral_map mp.measurable.aemeasurable hm.aestronglyMeasurable).symm

/-- Integrability of the step-`k` truncated cost on `Fin k → ℝ`. -/
theorem integrable_truncStepCostPrefix {p : ISACParams} (hp : IsOrderedISAC p) (A : ℕ)
    (hA : 1 ≤ A) (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ) :
    Integrable (fun v : Fin k → ℝ ↦
      truncCost p A (truncRolloutStatePrefix p A hA d s₀ k v)
        (d (truncRolloutStatePrefix p A hA d s₀ k v)))
      (Measure.pi (fun _ : Fin k ↦ slotProb)) := by
  have hm : Measurable (fun v : Fin k → ℝ ↦
      truncCost p A (truncRolloutStatePrefix p A hA d s₀ k v)
        (d (truncRolloutStatePrefix p A hA d s₀ k v))) :=
    (measurable_of_countable_dom_trunc (fun s : TruncatedState A ↦ truncCost p A s (d s))).comp
      (measurable_truncRolloutStatePrefix p A hA d s₀ k)
  refine Integrable.of_bound hm.aestronglyMeasurable ((A : ℝ) + p.c₂)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hnn := truncCost_nonneg hp A (truncRolloutStatePrefix p A hA d s₀ k v)
    (d (truncRolloutStatePrefix p A hA d s₀ k v))
  have hle := truncCost_le hp A (truncRolloutStatePrefix p A hA d s₀ k v)
    (d (truncRolloutStatePrefix p A hA d s₀ k v))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

/-- Integrability of the step-`k` truncated cost on `unitIntervalProb`. -/
theorem integrable_truncStepCost {p : ISACParams} (hp : IsOrderedISAC p) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ) :
    Integrable (fun ω : ℕ → ℝ ↦
      truncCost p A (truncRolloutState p A hA d s₀ k ω) (d (truncRolloutState p A hA d s₀ k ω)))
      unitIntervalProb :=
  (measurePreserving_unitIntervalProb_prefix_trunc k).integrable_comp_of_integrable
    (integrable_truncStepCostPrefix hp A hA d s₀ k)

@[simp, grind =]
theorem truncStepCost_zero (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) :
    truncStepCost p A hA d s₀ 0 = truncCost p A s₀ (d s₀) := by
  rw [truncStepCost_eq_integral_pi]
  simp [truncRolloutStatePrefix_zero]

/-- One-step Markov disintegration of `truncStepCost` at `k + 1`. -/
theorem truncStepCost_succ {p : ISACParams} (hp : IsOrderedISAC p) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ) :
    truncStepCost p A hA d s₀ (k + 1) =
      ∫ w₀ : ℝ,
        truncStepCost p A hA d
          (truncStepState A hA s₀ (d s₀) (decide (w₀ ≤ p.actionProb (d s₀)))) k
        ∂slotProb := by
  rw [truncStepCost_eq_integral_pi]
  have hint := integrable_truncStepCostPrefix hp A hA d s₀ (k + 1)
  rw [TauCeti.integral_pi_succ (fun _ : Fin (k + 1) ↦ slotProb),
    integral_prod _ (TauCeti.integrable_pi_succ (fun _ : Fin (k + 1) ↦ slotProb) hint)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w₀ ↦ ?_)
  simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, truncRolloutStatePrefix_cons]
  exact (truncStepCost_eq_integral_pi p A hA d _ k).symm

/-- Uniform bounds `0 ≤ truncStepCost p A hA d s₀ k ≤ A + p.c₂`. -/
theorem truncStepCost_bounds {p : ISACParams} (hp : IsOrderedISAC p) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) (k : ℕ) :
    0 ≤ truncStepCost p A hA d s₀ k ∧ truncStepCost p A hA d s₀ k ≤ (A : ℝ) + p.c₂ := by
  rw [truncStepCost_eq_integral_pi]
  refine ⟨integral_nonneg fun v ↦ truncCost_nonneg hp A _ _, ?_⟩
  have hconst : (A : ℝ) + p.c₂ =
      ∫ _ : Fin k → ℝ, ((A : ℝ) + p.c₂) ∂(Measure.pi (fun _ : Fin k ↦ slotProb)) := by simp
  rw [hconst]
  exact integral_mono (integrable_truncStepCostPrefix hp A hA d s₀ k) (integrable_const _)
    fun v ↦ truncCost_le hp A _ _

/-- Summability of the discounted truncated stage-cost series. -/
theorem summable_truncStepCost {p : ISACParams} (hp : IsOrderedISAC p) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) :
    Summable (fun k : ℕ ↦ p.γ ^ k * truncStepCost p A hA d s₀ k) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hp.γ_pos.le k) (truncStepCost_bounds hp A hA d s₀ k).1)
    (fun k ↦ mul_le_mul_of_nonneg_left (truncStepCost_bounds hp A hA d s₀ k).2
      (pow_nonneg hp.γ_pos.le k))
    ((summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one).mul_right ((A : ℝ) + p.c₂))

/-- Infinite-horizon expected discounted cost of deterministic policy `d` on the truncated MDP. -/
noncomputable def truncExpectedCost (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) : ℝ :=
  ∑' k : ℕ, p.γ ^ k * truncStepCost p A hA d s₀ k

/-- Equational unfolding of `truncExpectedCost`. -/
theorem truncExpectedCost_def (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) :
    truncExpectedCost p A hA d s₀ = ∑' k : ℕ, p.γ ^ k * truncStepCost p A hA d s₀ k := rfl

private lemma measurable_decide_le_slot (q : ℝ) :
    Measurable (fun w : ℝ ↦ decide (w ≤ q)) :=
  measurable_decide_le_trunc measurable_id measurable_const

/-- One-step Bellman expectation equation for `truncExpectedCost`. -/
theorem truncExpectedCost_eq_bellman {p : ISACParams} (hp : IsOrderedISAC p) (A : ℕ)
    (hA : 1 ≤ A) (d : TruncatedState A → ISACAction) (s₀ : TruncatedState A) :
    truncExpectedCost p A hA d s₀ =
      truncCost p A s₀ (d s₀) +
        p.γ *
          (p.actionProb (d s₀) *
              truncExpectedCost p A hA d (truncStepState A hA s₀ (d s₀) true) +
            (1 - p.actionProb (d s₀)) *
              truncExpectedCost p A hA d (truncStepState A hA s₀ (d s₀) false)) := by
  set u₀ := d s₀
  set s₁ : ℝ → TruncatedState A :=
    fun w₀ ↦ truncStepState A hA s₀ u₀ (decide (w₀ ≤ p.actionProb u₀))
  have hsum := summable_truncStepCost hp A hA d s₀
  rw [truncExpectedCost_def, hsum.tsum_eq_zero_add, pow_zero, one_mul, truncStepCost_zero]
  congr 1
  have hterm : (fun k : ℕ ↦ p.γ ^ (k + 1) * truncStepCost p A hA d s₀ (k + 1)) =
      fun k : ℕ ↦ p.γ * (p.γ ^ k * ∫ w₀ : ℝ, truncStepCost p A hA d (s₁ w₀) k ∂slotProb) := by
    ext k
    rw [truncStepCost_succ hp A hA d s₀ k, pow_succ', mul_assoc]
  rw [hterm, tsum_mul_left]
  congr 1
  have hf_int : ∀ k : ℕ, Integrable
      (fun w₀ : ℝ ↦ p.γ ^ k * truncStepCost p A hA d (s₁ w₀) k) slotProb := by
    intro k
    have hm : Measurable (fun w₀ : ℝ ↦ p.γ ^ k * truncStepCost p A hA d (s₁ w₀) k) :=
      (measurable_of_countable_dom_trunc (fun b : Bool ↦
        p.γ ^ k * truncStepCost p A hA d (truncStepState A hA s₀ u₀ b) k)).comp
        (measurable_decide_le_slot (p.actionProb u₀))
    refine Integrable.of_bound hm.aestronglyMeasurable (p.γ ^ k * ((A : ℝ) + p.c₂))
      (Filter.Eventually.of_forall fun w₀ ↦ ?_)
    have hb := truncStepCost_bounds hp A hA d (s₁ w₀) k
    have hnn : 0 ≤ p.γ ^ k * truncStepCost p A hA d (s₁ w₀) k :=
      mul_nonneg (pow_nonneg hp.γ_pos.le k) hb.1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left hb.2 (pow_nonneg hp.γ_pos.le k)
  have hf_sum : Summable (fun k : ℕ ↦
      ∫ w₀ : ℝ, ‖p.γ ^ k * truncStepCost p A hA d (s₁ w₀) k‖ ∂slotProb) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one).mul_right ((A : ℝ) + p.c₂))
    have hconst : p.γ ^ k * ((A : ℝ) + p.c₂) =
        ∫ _ : ℝ, p.γ ^ k * ((A : ℝ) + p.c₂) ∂slotProb := by simp
    rw [hconst]
    refine integral_mono (hf_int k).norm (integrable_const _) fun w₀ ↦ ?_
    have hb := truncStepCost_bounds hp A hA d (s₁ w₀) k
    have hnn : 0 ≤ p.γ ^ k * truncStepCost p A hA d (s₁ w₀) k :=
      mul_nonneg (pow_nonneg hp.γ_pos.le k) hb.1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left hb.2 (pow_nonneg hp.γ_pos.le k)
  simp_rw [← integral_const_mul]
  rw [integral_tsum_of_summable_integral_norm hf_int hf_sum]
  exact integral_slotProb_truncStepState hp A hA s₀ u₀ (truncExpectedCost p A hA d)

/-- Bridge between the truncated rollout discounted cost and `ProbabilityTheory.mdpPolicyValue`
on `BellmanDuality` carriers, proved via `eq_mdpPolicyValue_of_fixedPt`. -/
theorem truncExpectedCost_eq_mdpPolicyValue {p : ISACParams} (hp : IsOrderedISAC p)
    (A : ℕ) (hA : 1 ≤ A) (d : TruncatedState A → ISACAction) :
    truncExpectedCost p A hA d =
      ProbabilityTheory.mdpPolicyValue (truncKernel p A hA) (truncCost p A) p.γ
        (ProbabilityTheory.deterministicPolicyMatrix d) := by
  refine ProbabilityTheory.eq_mdpPolicyValue_of_fixedPt
    (isMDPTransitionKernel_truncKernel hp A hA) (truncCost p A) hp.γ_pos.le hp.γ_lt_one
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d) ?_
  ext s
  rw [ProbabilityTheory.mdpPolicyBellmanOp_apply,
    ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix]
  simp only [ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  rw [sum_truncKernel_mul]
  exact (truncExpectedCost_eq_bellman hp A hA d s).symm

/-- `truncOptVal` coincides with the rollout discounted cost `truncExpectedCost` under
`truncOptPolicy`. -/
theorem truncOptVal_eq_truncExpectedCost {p : ISACParams} (hp : IsOrderedISAC p)
    (A : ℕ) (hA : 1 ≤ A) (s₀ : TruncatedState A) :
    truncOptVal p A hA s₀ = truncExpectedCost p A hA (truncOptPolicy p A hA) s₀ := by
  rw [← truncPolicyValue_truncOptPolicy hp A hA, ← truncExpectedCost_eq_mdpPolicyValue hp A hA]

/-- Pathwise finite-prefix coupling: the `k`-step truncated rollout under `πA` equals the clipped
`k`-step unbounded rollout under `extendTruncPolicy A hA πA`. -/
theorem truncRolloutStatePrefix_eq_clipState (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (πA : TruncatedState A → ISACAction) (s₀ : ReachableState) :
    ∀ (k : ℕ) (v : Fin k → ℝ),
      truncRolloutStatePrefix p A hA πA (clipState A hA s₀) k v =
        clipState A hA (rolloutStatePrefix p (extendTruncPolicy A hA πA).toCausal s₀ k v)
  | 0, _ => by simp [truncRolloutStatePrefix_zero, rolloutStatePrefix_zero]
  | k + 1, v => by
    have ih := truncRolloutStatePrefix_eq_clipState p A hA πA s₀ k (fun i ↦ v i.castSucc)
    have hact :
        rolloutActionPrefix p (extendTruncPolicy A hA πA).toCausal s₀ k (fun i ↦ v i.castSucc) =
          πA (truncRolloutStatePrefix p A hA πA (clipState A hA s₀) k (fun i ↦ v i.castSucc)) := by
      change (extendTruncPolicy A hA πA).toCausal k
          (rolloutPrefix p (extendTruncPolicy A hA πA).toCausal s₀ k (fun i ↦ v i.castSucc)) =
        πA (truncRolloutStatePrefix p A hA πA (clipState A hA s₀) k (fun i ↦ v i.castSucc))
      rw [StationaryPolicy.toCausal_apply, extendTruncPolicy_apply]
      exact congrArg πA ih.symm
    rw [truncRolloutStatePrefix_succ, rolloutStatePrefix_succ, hact]
    rw [truncStepState_def, ih, clipState_stepState_clipState]

/-- Pathwise coupling on `ℕ → ℝ`: `S^A_k(ω) = clipState A hA (S_k(ω))` for all `k` and `ω`. -/
theorem truncRolloutState_eq_clipState (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (πA : TruncatedState A → ISACAction) (s₀ : ReachableState) (k : ℕ) (ω : ℕ → ℝ) :
    truncRolloutState p A hA πA (clipState A hA s₀) k ω =
      clipState A hA (rolloutState p (extendTruncPolicy A hA πA).toCausal s₀ k ω) :=
  truncRolloutStatePrefix_eq_clipState p A hA πA s₀ k (fun i ↦ ω i.1)

/-- Action agreement along the coupled paths. -/
theorem rolloutAction_extendTruncPolicy (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (πA : TruncatedState A → ISACAction) (s₀ : ReachableState) (k : ℕ) (ω : ℕ → ℝ) :
    rolloutAction p (extendTruncPolicy A hA πA).toCausal s₀ k ω =
      πA (truncRolloutState p A hA πA (clipState A hA s₀) k ω) := by
  change (extendTruncPolicy A hA πA).toCausal k
      (rolloutPrefix p (extendTruncPolicy A hA πA).toCausal s₀ k (fun i ↦ ω i.1)) =
    πA (truncRolloutState p A hA πA (clipState A hA s₀) k ω)
  rw [StationaryPolicy.toCausal_apply, extendTruncPolicy_apply]
  exact congrArg πA (truncRolloutState_eq_clipState p A hA πA s₀ k ω).symm

/-- Exact slot-`k` stage-cost difference along the coupled paths: action costs cancel and the
difference is `S_k.αm - min S_k.αm A`. -/
theorem stageCost_sub_truncCost_coupled (p : ISACParams) (A : ℕ) (hA : 1 ≤ A)
    (πA : TruncatedState A → ISACAction) (s₀ : ReachableState) (k : ℕ) (ω : ℕ → ℝ) :
    stageCost p (rolloutState p (extendTruncPolicy A hA πA).toCausal s₀ k ω)
        (rolloutAction p (extendTruncPolicy A hA πA).toCausal s₀ k ω) -
      truncCost p A (truncRolloutState p A hA πA (clipState A hA s₀) k ω)
        (πA (truncRolloutState p A hA πA (clipState A hA s₀) k ω)) =
      ((rolloutState p (extendTruncPolicy A hA πA).toCausal s₀ k ω).αm : ℝ) -
        (min (rolloutState p (extendTruncPolicy A hA πA).toCausal s₀ k ω).αm A : ℝ) := by
  rw [truncRolloutState_eq_clipState, rolloutAction_extendTruncPolicy,
    truncRolloutState_eq_clipState, truncCost_apply, stageCost_apply, stageCost_apply,
    αm_clipState, Nat.cast_min]
  ring

/-- Tail-sum identity `(m : ℝ) - min m A = ∑ i ∈ range N, 1_{A + i + 1 ≤ m}` for `m ≤ N`. -/
theorem nat_sub_min_eq_sum_range (m A N : ℕ) (hN : m ≤ N) :
    (m : ℝ) - (min m A : ℝ) =
      ∑ i ∈ Finset.range N, if A + (i + 1) ≤ m then (1 : ℝ) else 0 := by
  have hfilter :
      (Finset.range N).filter (fun i ↦ A + (i + 1) ≤ m) = Finset.range (m - A) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  by_cases hmA : m ≤ A
  · have hle : (m : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hmA
    rw [min_eq_left hle, Nat.sub_eq_zero_of_le hmA, Nat.cast_zero, sub_self]
  · have hAm : A ≤ m := le_of_not_ge hmA
    have hge : (A : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hAm
    rw [min_eq_right hge, Nat.cast_sub hAm]

/-- Infinite-sum variant `(m : ℝ) - min m A = ∑' i : ℕ, 1_{A + i + 1 ≤ m}`. -/
theorem nat_sub_min_eq_tsum (m A : ℕ) :
    (m : ℝ) - (min m A : ℝ) =
      ∑' i : ℕ, if A + (i + 1) ≤ m then (1 : ℝ) else 0 := by
  rw [nat_sub_min_eq_sum_range m A m le_rfl]
  refine (tsum_eq_sum fun i hi ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hi
  simp [show ¬ A + (i + 1) ≤ m by omega]

private lemma integral_sum_range_unitIntervalProb (N : ℕ) (f : ℕ → (ℕ → ℝ) → ℝ)
    (hf : ∀ i, Integrable (f i) unitIntervalProb) :
    (∫ ω : ℕ → ℝ, ∑ i ∈ Finset.range N, f i ω ∂unitIntervalProb) =
      ∑ i ∈ Finset.range N, ∫ ω : ℕ → ℝ, f i ω ∂unitIntervalProb := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    have hint : Integrable (fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.range N, f i ω) unitIntervalProb := by
      clear ih
      induction N with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact ihm.add (hf m)
    rw [integral_add hint (hf N), ih]

private lemma indicator_ge_αm_eq (p : ISACParams) (π : CausalPolicy) (A k i : ℕ) :
    (fun ω : ℕ → ℝ ↦
      if A + (i + 1) ≤ (rolloutState p π ReachableState.init k ω).αm then (1 : ℝ) else 0) =
      {ω : ℕ → ℝ | A + (i + 1) ≤ (rolloutState p π ReachableState.init k ω).αm}.indicator
        (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases h : A + (i + 1) ≤ (rolloutState p π ReachableState.init k ω).αm <;> simp [h]

/-- Exact slot-`k` expected cost difference expressed via outer-region tail probabilities. -/
theorem expectedStepCost_sub_truncStepCost (p : ISACParams) (hp : IsOrderedISAC p) (A : ℕ)
    (hA : 1 ≤ A) (πA : TruncatedState A → ISACAction) (k : ℕ) :
    expectedStepCost p (extendTruncPolicy A hA πA).toCausal ReachableState.init k -
      truncStepCost p A hA πA ⟨ReachableState.init, hA⟩ k =
      ∑ i ∈ Finset.range (1 + k),
        unitIntervalProb.real
          {ω | A + (i + 1) ≤
            (rolloutState p (extendTruncPolicy A hA πA).toCausal ReachableState.init k ω).αm} := by
  set πExt := extendTruncPolicy A hA πA
  have h1 := integrable_stepCost hp πExt.toCausal ReachableState.init k
  have h2 := integrable_truncStepCost hp A hA πA ⟨ReachableState.init, hA⟩ k
  rw [expectedStepCost_def, truncStepCost_def, ← integral_sub h1 h2]
  have hfn :
      (fun ω : ℕ → ℝ ↦
        stageCost p (rolloutState p πExt.toCausal ReachableState.init k ω)
            (rolloutAction p πExt.toCausal ReachableState.init k ω) -
          truncCost p A (truncRolloutState p A hA πA ⟨ReachableState.init, hA⟩ k ω)
            (πA (truncRolloutState p A hA πA ⟨ReachableState.init, hA⟩ k ω))) =
      fun ω : ℕ → ℝ ↦
        ∑ i ∈ Finset.range (1 + k),
          if A + (i + 1) ≤
            (rolloutState p πExt.toCausal ReachableState.init k ω).αm
          then (1 : ℝ) else 0 := by
    ext ω
    have hdiff := stageCost_sub_truncCost_coupled p A hA πA ReachableState.init k ω
    rw [clipState_init] at hdiff
    rw [hdiff]
    have hα := αm_rolloutStatePrefix_le p πExt.toCausal ReachableState.init k (fun j ↦ ω j.1)
    exact nat_sub_min_eq_sum_range _ A (1 + k) hα
  have hmeas : ∀ i : ℕ, MeasurableSet
      {ω : ℕ → ℝ | A + (i + 1) ≤ (rolloutState p πExt.toCausal ReachableState.init k ω).αm} :=
    fun i ↦ MeasurableSet.preimage
      (by trivial : MeasurableSet {s : ReachableState | A + (i + 1) ≤ s.αm})
      (measurable_rolloutState p πExt.toCausal ReachableState.init k)
  have hint : ∀ i : ℕ, Integrable
      (fun ω : ℕ → ℝ ↦
        if A + (i + 1) ≤ (rolloutState p πExt.toCausal ReachableState.init k ω).αm
        then (1 : ℝ) else 0) unitIntervalProb := fun i ↦ by
    rw [indicator_ge_αm_eq]
    exact (integrable_const (1 : ℝ)).indicator (hmeas i)
  rw [hfn, integral_sum_range_unitIntervalProb (1 + k) _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [indicator_ge_αm_eq, integral_indicator (hmeas i), setIntegral_const, smul_eq_mul, mul_one]

/-- Theorem 2: The optimal-value gap between the unbounded MDP and
the `A`-truncated MDP at initial state `(1, 1)` satisfies
`V^*_∞(1, 1) - V^*_A(1, 1) ≤ γ^A / (1 - γ)^2`. -/
theorem truncationError_le {p : ISACParams} (hp : IsOrderedISAC p) (A : ℕ) (hA : 1 ≤ A) :
    optVal p ReachableState.init - truncOptVal p A hA ⟨ReachableState.init, hA⟩ ≤
      p.γ ^ A / (1 - p.γ) ^ 2 := by
  set πA := truncOptPolicy p A hA
  set πExt := extendTruncPolicy A hA πA
  have hopt_le : optVal p ReachableState.init ≤ stationaryExpectedCost p πExt ReachableState.init :=
    optVal_le_stationaryExpectedCost hp πExt ReachableState.init
  have htrunc_eq : truncOptVal p A hA ⟨ReachableState.init, hA⟩ =
      truncExpectedCost p A hA πA ⟨ReachableState.init, hA⟩ :=
    truncOptVal_eq_truncExpectedCost hp A hA ⟨ReachableState.init, hA⟩
  have hgap_le : optVal p ReachableState.init - truncOptVal p A hA ⟨ReachableState.init, hA⟩ ≤
      expectedDiscountedCost p πExt.toCausal ReachableState.init -
        truncExpectedCost p A hA πA ⟨ReachableState.init, hA⟩ := by
    rw [stationaryExpectedCost_def] at hopt_le
    linarith
  let a : ℕ → ℕ → ℝ := fun k i ↦
    p.γ ^ k *
      unitIntervalProb.real
        {ω | A + (i + 1) ≤ (rolloutState p πExt.toCausal ReachableState.init k ω).αm}
  have ha_nn : ∀ k i : ℕ, 0 ≤ a k i := fun k i ↦
    mul_nonneg (pow_nonneg hp.γ_pos.le k) measureReal_nonneg
  have ha_zero : ∀ k i : ℕ, i ∉ Finset.range (1 + k) → a k i = 0 := by
    intro k i hi
    rw [Finset.mem_range, not_lt] at hi
    have hempty :
        {ω | A + (i + 1) ≤ (rolloutState p πExt.toCausal ReachableState.init k ω).αm} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hα := αm_rolloutStatePrefix_le p πExt.toCausal ReachableState.init k (fun j ↦ ω j.1)
      have hinit : ReachableState.init.αm = 1 := rfl
      change (rolloutState p πExt.toCausal ReachableState.init k ω).αm ≤
        ReachableState.init.αm + k at hα
      omega
    simp [a, hempty]
  have ha_row_sum : ∀ k : ℕ, Summable (a k) := fun k ↦
    summable_of_ne_finset_zero (s := Finset.range (1 + k)) (ha_zero k)
  have hdiff_tsum :
      expectedDiscountedCost p πExt.toCausal ReachableState.init -
          truncExpectedCost p A hA πA ⟨ReachableState.init, hA⟩ =
        ∑' k : ℕ, ∑' i : ℕ, a k i := by
    rw [expectedDiscountedCost_def, truncExpectedCost_def,
      ← (summable_discount_expectedStepCost hp πExt.toCausal ReachableState.init).tsum_sub
        (summable_truncStepCost hp A hA πA ⟨ReachableState.init, hA⟩)]
    refine tsum_congr fun k ↦ ?_
    rw [← mul_sub, expectedStepCost_sub_truncStepCost p hp A hA πA k, Finset.mul_sum]
    exact (tsum_eq_sum (ha_zero k)).symm
  have houter_row : Summable (fun k : ℕ ↦ ∑' i : ℕ, a k i) := by
    refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg (ha_nn k)) (fun k ↦ ?_)
      (summable_geometric_add_nat hp.γ_pos.le hp.γ_lt_one 1 0)
    rw [tsum_eq_sum (ha_zero k)]
    calc
      ∑ i ∈ Finset.range (1 + k), a k i
          ≤ ∑ _i ∈ Finset.range (1 + k), p.γ ^ k :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_of_le_one_right (pow_nonneg hp.γ_pos.le k) (unitIntervalProb_real_le_one _)
      _ = p.γ ^ k * ((1 : ℝ) + (k : ℝ) + 0) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have ha_col_sum : ∀ i : ℕ, Summable (fun k : ℕ ↦ a k i) := fun i ↦
    summable_outerRegionProb hp πExt.toCausal A (i + 1)
  have hcol_bound : ∀ i : ℕ, ∑' k : ℕ, a k i ≤ (1 - p.γ)⁻¹ * p.γ ^ (A + i) := by
    intro i
    have hocc : outerRegionOccupancy p πExt.toCausal A (i + 1) =
        (1 - p.γ) * ∑' k : ℕ, a k i := rfl
    have hle := outerRegionOccupancy_le hp πExt.toCausal A (i + 1)
    rw [hocc, show A + (i + 1) - 1 = A + i by omega] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hp.one_sub_γ_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hp.one_sub_γ_pos.ne', one_mul] at hmul
  have hdom : Summable (fun i : ℕ ↦ (1 - p.γ)⁻¹ * p.γ ^ (A + i)) := by
    have h := (summable_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one).mul_left
      ((1 - p.γ)⁻¹ * p.γ ^ A)
    refine h.congr fun i ↦ ?_
    rw [pow_add, mul_assoc]
  have houter_col : Summable (fun i : ℕ ↦ ∑' k : ℕ, a k i) :=
    Summable.of_nonneg_of_le (fun i ↦ tsum_nonneg (ha_nn · i)) hcol_bound hdom
  have hcomm : ∑' k : ℕ, ∑' i : ℕ, a k i = ∑' i : ℕ, ∑' k : ℕ, a k i := by
    have h1 : ENNReal.ofReal (∑' k : ℕ, ∑' i : ℕ, a k i) =
        ∑' k : ℕ, ∑' i : ℕ, ENNReal.ofReal (a k i) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ tsum_nonneg (ha_nn k)) houter_row]
      exact tsum_congr fun k ↦ ENNReal.ofReal_tsum_of_nonneg (ha_nn k) (ha_row_sum k)
    have h2 : ENNReal.ofReal (∑' i : ℕ, ∑' k : ℕ, a k i) =
        ∑' i : ℕ, ∑' k : ℕ, ENNReal.ofReal (a k i) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ tsum_nonneg (ha_nn · i)) houter_col]
      exact tsum_congr fun i ↦ ENNReal.ofReal_tsum_of_nonneg (ha_nn · i) (ha_col_sum i)
    have heq : ENNReal.ofReal (∑' k : ℕ, ∑' i : ℕ, a k i) =
        ENNReal.ofReal (∑' i : ℕ, ∑' k : ℕ, a k i) :=
      h1.trans (tsum_comm.trans h2.symm)
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun k ↦ tsum_nonneg (ha_nn k))
      (tsum_nonneg fun i ↦ tsum_nonneg (ha_nn · i))).mp heq
  have hfinal_sum :
      ∑' i : ℕ, (1 - p.γ)⁻¹ * p.γ ^ (A + i) = p.γ ^ A / (1 - p.γ) ^ 2 := by
    have hfn : (fun i : ℕ ↦ (1 - p.γ)⁻¹ * p.γ ^ (A + i)) =
        fun i : ℕ ↦ (1 - p.γ)⁻¹ * p.γ ^ A * p.γ ^ i := by
      ext i
      rw [pow_add, mul_assoc]
    rw [hfn, tsum_mul_left, tsum_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one]
    field_simp [hp.one_sub_γ_pos.ne']
  calc
    optVal p ReachableState.init - truncOptVal p A hA ⟨ReachableState.init, hA⟩
        ≤ ∑' k : ℕ, ∑' i : ℕ, a k i := hgap_le.trans_eq hdiff_tsum
    _ = ∑' i : ℕ, ∑' k : ℕ, a k i := hcomm
    _ ≤ ∑' i : ℕ, (1 - p.γ)⁻¹ * p.γ ^ (A + i) := houter_col.tsum_le_tsum hcol_bound hdom
    _ = p.γ ^ A / (1 - p.γ) ^ 2 := hfinal_sum

/-! ### Truncation Level Criteria -/

/-- Closed-form truncation criterion `\eqref{eq:truncation-threshold}`: if
`A ≥ ⌈log(ε (1 - γ)^2) / log γ⌉`, then `γ^A / (1 - γ)^2 ≤ ε`. -/
theorem truncationError_le_of_ceil_log {p : ISACParams} (hp : IsOrderedISAC p)
    {ε : ℝ} (hε : 0 < ε) {A : ℕ}
    (hA : Nat.ceil (Real.log (ε * (1 - p.γ) ^ 2) / Real.log p.γ) ≤ A) :
    p.γ ^ A / (1 - p.γ) ^ 2 ≤ ε := by
  have h1γ2 : 0 < (1 - p.γ) ^ 2 := sq_pos_of_pos hp.one_sub_γ_pos
  have hx0 : 0 < ε * (1 - p.γ) ^ 2 := mul_pos hε h1γ2
  by_cases hε1 : ε * (1 - p.γ) ^ 2 ≤ 1
  · have hlogγ : Real.log p.γ < 0 := Real.log_neg hp.γ_pos hp.γ_lt_one
    have hnn : 0 ≤ Real.log (ε * (1 - p.γ) ^ 2) / Real.log p.γ :=
      div_nonneg_of_nonpos (Real.log_nonpos hx0.le hε1) hlogγ.le
    let q : NNReal := ⟨Real.log (ε * (1 - p.γ) ^ 2) / Real.log p.γ, hnn⟩
    have hceil : (q : ℝ) ≤ (A : ℝ) := Nat.ceil_le.mp hA
    have hlog_le : (A : ℝ) * Real.log p.γ ≤ Real.log (ε * (1 - p.γ) ^ 2) := by
      have hmul := mul_le_mul_of_nonpos_right hceil hlogγ.le
      have hq_coe : (q : ℝ) = Real.log (ε * (1 - p.γ) ^ 2) / Real.log p.γ := rfl
      rw [hq_coe, div_mul_cancel₀ _ hlogγ.ne] at hmul
      exact hmul
    rw [← Real.log_pow p.γ A, Real.log_le_log_iff (pow_pos hp.γ_pos A) hx0] at hlog_le
    exact (div_le_iff₀ h1γ2).mpr hlog_le
  · have hlt1 : (1 : ℝ) < ε * (1 - p.γ) ^ 2 := not_le.mp hε1
    have hpow : p.γ ^ A ≤ 1 := pow_le_one₀ hp.γ_pos.le hp.γ_lt_one.le
    exact (div_le_iff₀ h1γ2).mpr (hpow.trans hlt1.le)

/-- Combined truncation error bound under criterion `\eqref{eq:truncation-threshold}`. -/
theorem optVal_sub_truncOptVal_le_of_ceil_log {p : ISACParams} (hp : IsOrderedISAC p)
    {ε : ℝ} (hε : 0 < ε) {A : ℕ} (hA1 : 1 ≤ A)
    (hA : Nat.ceil (Real.log (ε * (1 - p.γ) ^ 2) / Real.log p.γ) ≤ A) :
    optVal p ReachableState.init - truncOptVal p A hA1 ⟨ReachableState.init, hA1⟩ ≤ ε :=
  (truncationError_le hp A hA1).trans (truncationError_le_of_ceil_log hp hε hA)

/-- Normalized truncation criterion `\eqref{eq:truncation-threshold-2}` for per-slot tolerance
`εhat = (1 - γ) * ε`: if `A ≥ ⌈log(εhat (1 - γ)) / log γ⌉`, then
`γ^A / (1 - γ)^2 ≤ εhat / (1 - γ)`. -/
theorem truncationError_le_of_normalized_ceil_log {p : ISACParams} (hp : IsOrderedISAC p)
    {εhat : ℝ} (hε : 0 < εhat) {A : ℕ}
    (hA : Nat.ceil (Real.log (εhat * (1 - p.γ)) / Real.log p.γ) ≤ A) :
    p.γ ^ A / (1 - p.γ) ^ 2 ≤ εhat / (1 - p.γ) := by
  have hε' : 0 < εhat / (1 - p.γ) := div_pos hε hp.one_sub_γ_pos
  have heq : (εhat / (1 - p.γ)) * (1 - p.γ) ^ 2 = εhat * (1 - p.γ) := by
    field_simp [hp.one_sub_γ_pos.ne']
  rw [← heq] at hA
  exact truncationError_le_of_ceil_log hp hε' hA

/-- Combined truncation error bound under normalized criterion `\eqref{eq:truncation-threshold-2}`.
-/
theorem optVal_sub_truncOptVal_le_of_normalized_ceil_log {p : ISACParams} (hp : IsOrderedISAC p)
    {εhat : ℝ} (hε : 0 < εhat) {A : ℕ} (hA1 : 1 ≤ A)
    (hA : Nat.ceil (Real.log (εhat * (1 - p.γ)) / Real.log p.γ) ≤ A) :
    optVal p ReachableState.init - truncOptVal p A hA1 ⟨ReachableState.init, hA1⟩ ≤
      εhat / (1 - p.γ) :=
  (truncationError_le hp A hA1).trans (truncationError_le_of_normalized_ceil_log hp hε hA)

/-! ### Non-Vacuity Check on Section 5.1 / Table 1 Numerical Witness (`sec51Params`) -/

/-- Exact Table 1 verification for `sec51Params` (`γ = 0.85`, `εhat = 10⁻¹`):
the minimal truncation threshold `⌈log(εhat (1 - γ)) / log γ⌉` equals `26`. -/
theorem sec51_normalized_ceil_log_eq :
    Nat.ceil (Real.log ((1 / 10 : ℝ) * (1 - sec51Params.γ)) / Real.log sec51Params.γ) = 26 := by
  have hp := isOrderedISAC_sec51Params
  have hγ : sec51Params.γ = 17 / 20 := rfl
  have hlogγ : Real.log sec51Params.γ < 0 := Real.log_neg hp.γ_pos hp.γ_lt_one
  have hx0 : 0 < (1 / 10 : ℝ) * (1 - sec51Params.γ) :=
    mul_pos (by norm_num) hp.one_sub_γ_pos
  have hupper : sec51Params.γ ^ 26 ≤ (1 / 10 : ℝ) * (1 - sec51Params.γ) := by
    rw [hγ]
    norm_num
  have hlower : (1 / 10 : ℝ) * (1 - sec51Params.γ) < sec51Params.γ ^ 25 := by
    rw [hγ]
    norm_num
  have hle26 :
      Real.log ((1 / 10 : ℝ) * (1 - sec51Params.γ)) / Real.log sec51Params.γ ≤ (26 : ℝ) := by
    rw [← Real.log_le_log_iff (pow_pos hp.γ_pos 26) hx0, Real.log_pow] at hupper
    rw [div_le_iff_of_neg hlogγ]
    exact hupper
  have hgt25 :
      (25 : ℝ) < Real.log ((1 / 10 : ℝ) * (1 - sec51Params.γ)) / Real.log sec51Params.γ := by
    rw [← Real.log_lt_log_iff hx0 (pow_pos hp.γ_pos 25), Real.log_pow] at hlower
    rw [lt_div_iff_of_neg hlogγ]
    exact hlower
  exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨hgt25, hle26⟩

/-- Non-vacuity check on `sec51Params` (`A = 50`, `εhat = 10⁻¹` from Section 5.1 and Table 1):
the truncation error for `sec51Params` at `A = 50` satisfies both Theorem 2 and the normalized
tolerance `εhat / (1 - γ)`. -/
theorem sec51_truncationError_le :
    optVal sec51Params ReachableState.init -
        truncOptVal sec51Params 50 (by decide) ⟨ReachableState.init, by decide⟩ ≤
      sec51Params.γ ^ 50 / (1 - sec51Params.γ) ^ 2 ∧
    optVal sec51Params ReachableState.init -
        truncOptVal sec51Params 50 (by decide) ⟨ReachableState.init, by decide⟩ ≤
      (1 / 10 : ℝ) / (1 - sec51Params.γ) := by
  have hp := isOrderedISAC_sec51Params
  refine ⟨truncationError_le hp 50 (by decide), ?_⟩
  refine optVal_sub_truncOptVal_le_of_normalized_ceil_log hp (by norm_num) (by decide) ?_
  rw [sec51_normalized_ceil_log_eq]
  decide

end Papers.arxiv_2605_24714
