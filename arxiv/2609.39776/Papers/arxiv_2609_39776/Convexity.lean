module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge,
   Qihui Wu, "Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power Allocation
   for Coordinating Heterogeneous Aircraft Swarms", arXiv:2609.39776 (v1),
   https://arxiv.org/abs/2609.39776. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_39776.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.OrderClosed

/-!
# Feasible-Region Compactness and Concave-Convex Structure of Adaptive Power Allocation

Formalization of Lemma 1 and Proposition 1 from Section III of Jiarui Zhang, Wei Feng, Chao Dong,
Ning Ge, and Qihui Wu, *"Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power
Allocation for Coordinating Heterogeneous Aircraft Swarms"* (`arXiv:2609.39776v1`), proved under
standard Lean axioms.

## Main declarations

- **Asymptotic coercivity, finite auxiliary upper bound, and compactness**:
  `Papers.arxiv_2609_39776.tendsto_subchannelRate_atTop`,
  `Papers.arxiv_2609_39776.auxUpperBound`,
  `Papers.arxiv_2609_39776.lt_auxUpperBound_of_subchannelRate_le`,
  `Papers.arxiv_2609_39776.le_auxUpperBound_of_subchannelRate_le`,
  `Papers.arxiv_2609_39776.isFeasibleP2_power_bounds`,
  `Papers.arxiv_2609_39776.lemma1_aux_finite_bounds`,
  `Papers.arxiv_2609_39776.isCompact_feasibleRegionP2`,
  `Papers.arxiv_2609_39776.isBounded_feasibleRegionP2`.
- **First and second partial derivatives and Hessian bounds**:
  `Papers.arxiv_2609_39776.subchannelRateDerivP`,
  `Papers.arxiv_2609_39776.subchannelRateDerivW`,
  `Papers.arxiv_2609_39776.subchannelRateHessPP`,
  `Papers.arxiv_2609_39776.subchannelRateHessWW`,
  `Papers.arxiv_2609_39776.subchannelRateMixed`,
  `Papers.arxiv_2609_39776.subchannelRateMixedAbs`,
  `Papers.arxiv_2609_39776.subchannelMixedBound`,
  `Papers.arxiv_2609_39776.hasDerivAt_subchannelRate_p`,
  `Papers.arxiv_2609_39776.hasDerivAt_subchannelRateDerivP`,
  `Papers.arxiv_2609_39776.subchannelRateHessPP_neg`,
  `Papers.arxiv_2609_39776.hasDerivAt_subchannelRate_w`,
  `Papers.arxiv_2609_39776.hasDerivAt_subchannelRateDerivW`,
  `Papers.arxiv_2609_39776.subchannelRateHessWW_pos`,
  `Papers.arxiv_2609_39776.hasDerivAt_subchannelRateDerivW_p`,
  `Papers.arxiv_2609_39776.hasDerivAt_subchannelRateDerivP_w`,
  `Papers.arxiv_2609_39776.abs_subchannelRateMixed`,
  `Papers.arxiv_2609_39776.subchannelRateMixedAbs_le_bound`.
- **Uniform strong concavity-convexity, subproblem decoupling, and OCE retention**:
  `Papers.arxiv_2609_39776.subchannelStrongConcaveModulus`,
  `Papers.arxiv_2609_39776.subchannelStrongConvexModulus`,
  `Papers.arxiv_2609_39776.totalStrongConcaveModulus`,
  `Papers.arxiv_2609_39776.totalStrongConvexModulus`,
  `Papers.arxiv_2609_39776.strictConcaveOn_subchannelRate_p`,
  `Papers.arxiv_2609_39776.strictConvexOn_subchannelRate_w_univ`,
  `Papers.arxiv_2609_39776.strictConvexOn_subchannelRate_w`,
  `Papers.arxiv_2609_39776.strongConcaveOn_subchannelRate_p`,
  `Papers.arxiv_2609_39776.strongConvexOn_subchannelRate_w`,
  `Papers.arxiv_2609_39776.strongConcaveOn_totalSubchannelRate_box_p`,
  `Papers.arxiv_2609_39776.strongConcaveOn_totalSubchannelRate_subproblemP3`,
  `Papers.arxiv_2609_39776.strongConvexOn_totalSubchannelRate_box_w`,
  `Papers.arxiv_2609_39776.isMinOn_totalSubchannelRate_w_iff_coord`,
  `Papers.arxiv_2609_39776.oce_preserved_of_coord_min_w`.

## Source correspondence

Read against `Manuscript.tex` (`arXiv:2609.39776v1`), lines
163–198: Lemma 1 and Proposition 1, where `σ = √(σ^2)` denotes the receiver noise standard
deviation.

## Formalization Notes

None in Lemma 1 or Proposition 1; equations `\label{mp}`, and `\label{lwp}` hold
identically with `σ = Real.sqrt C.σSq`.
-/

public section

namespace Papers.arxiv_2609_39776

open Filter Real Set
open scoped BigOperators Topology

section FeasibleRegionBounds

private lemma subchannelRate_coeff_pos {K : Type*} (C : SwarmDownlink K) (k : K) :
    0 < C.B k * C.T / Real.log 2 :=
  div_pos (mul_pos (C.hB_pos k) C.hT_pos) (Real.log_pos one_lt_two)

private lemma linear_lt_subchannelRate {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : 0 ≤ p) :
    (C.B k * C.T / Real.log 2) * (w - 1) < subchannelRate C k w p := by
  rw [subchannelRate_def]
  refine mul_lt_mul_of_pos_left ?_ (subchannelRate_coeff_pos C k)
  have hfrac : 0 ≤ p * (C.l k) ^ 2 / (Real.exp w * C.σSq) :=
    div_nonneg (mul_nonneg hp (sq_nonneg _)) (mul_pos (Real.exp_pos w) C.hσSq_pos).le
  have hlog : 0 ≤ Real.log (1 + p * (C.l k) ^ 2 / (Real.exp w * C.σSq)) :=
    Real.log_nonneg (by linarith)
  linarith [Real.exp_pos (-w)]

/-- For any fixed nonnegative transmit power `0 ≤ p`, the subchannel rate surrogate
`w ↦ subchannelRate C k w p` diverges to `+∞` as `w → +∞`. -/
theorem tendsto_subchannelRate_atTop {K : Type*} (C : SwarmDownlink K) (k : K) {p : ℝ}
    (hp : 0 ≤ p) :
    Tendsto (fun w ↦ subchannelRate C k w p) atTop atTop := by
  have hlin : Tendsto (fun w : ℝ ↦ (C.B k * C.T / Real.log 2) * (w - 1)) atTop atTop := by
    have hsub : Tendsto (fun w : ℝ ↦ w + (-1 : ℝ)) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    simpa [sub_eq_add_neg] using hsub.const_mul_atTop (subchannelRate_coeff_pos C k)
  exact tendsto_atTop_mono (fun w ↦ (linear_lt_subchannelRate C k hp).le) hlin

/-- Explicit finite upper bound `E_k ln 2 / (B_k T) + 1` on the auxiliary variable `w_k` whenever
`subchannelRate C k w_k p_k ≤ E_k` with `0 ≤ p_k`. -/
noncomputable def auxUpperBound {K : Type*} (C : SwarmDownlink K) (k : K) : ℝ :=
  C.E k * Real.log 2 / (C.B k * C.T) + 1

lemma auxUpperBound_def {K : Type*} (C : SwarmDownlink K) (k : K) :
    auxUpperBound C k = C.E k * Real.log 2 / (C.B k * C.T) + 1 := by rfl

@[simp, grind =]
lemma auxUpperBound_apply {K : Type*} (C : SwarmDownlink K) (k : K) :
    auxUpperBound C k = C.E k * Real.log 2 / (C.B k * C.T) + 1 := by rfl

/-- The auxiliary upper bound `auxUpperBound C k` is at least `1`. -/
theorem one_le_auxUpperBound {K : Type*} (C : SwarmDownlink K) (k : K) :
    1 ≤ auxUpperBound C k := by
  rw [auxUpperBound_def]
  have hdiv : 0 ≤ C.E k * Real.log 2 / (C.B k * C.T) :=
    div_nonneg (mul_nonneg (C.hE_nonneg k) (Real.log_pos one_lt_two).le)
      (mul_pos (C.hB_pos k) C.hT_pos).le
  linarith

/-- Strict positivity of `auxUpperBound C k`. -/
theorem auxUpperBound_pos {K : Type*} (C : SwarmDownlink K) (k : K) :
    0 < auxUpperBound C k :=
  lt_of_lt_of_le zero_lt_one (one_le_auxUpperBound C k)

/-- Strict upper bound `w < auxUpperBound C k` whenever `0 ≤ p` and
`subchannelRate C k w p ≤ C.E k`. -/
theorem lt_auxUpperBound_of_subchannelRate_le {K : Type*} (C : SwarmDownlink K) (k : K)
    {w p : ℝ} (hp : 0 ≤ p) (hE : subchannelRate C k w p ≤ C.E k) :
    w < auxUpperBound C k := by
  have hlt := (linear_lt_subchannelRate C k hp).trans_le hE
  rw [div_mul_eq_mul_div, div_lt_iff₀ (Real.log_pos one_lt_two)] at hlt
  have hw1 : w - 1 < C.E k * Real.log 2 / (C.B k * C.T) := by
    rw [lt_div_iff₀ (mul_pos (C.hB_pos k) C.hT_pos)]; linarith
  rw [auxUpperBound_def]; linarith

/-- Finite upper bound `w ≤ auxUpperBound C k` whenever `0 ≤ p` and
`subchannelRate C k w p ≤ C.E k`. -/
theorem le_auxUpperBound_of_subchannelRate_le {K : Type*} (C : SwarmDownlink K) (k : K)
    {w p : ℝ} (hp : 0 ≤ p) (hE : subchannelRate C k w p ≤ C.E k) :
    w ≤ auxUpperBound C k :=
  (lt_auxUpperBound_of_subchannelRate_le C k hp hE).le

/-- Every pair `(w, p)` feasible for problem (P2) satisfies `0 ≤ p k ≤ P_{\max}` on each
subchannel. -/
theorem isFeasibleP2_power_bounds {K : Type*} [Fintype K] {C : SwarmDownlink K} {w p : K → ℝ}
    (hfeas : IsFeasibleP2 C w p) (k : K) :
    0 ≤ p k ∧ p k ≤ C.Pmax := by
  rw [isFeasibleP2_iff] at hfeas
  rcases hfeas with ⟨_, hsum, hp, _⟩
  exact ⟨hp k, (Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ k)).trans hsum⟩

/-- On the feasible region of problem (P2), every auxiliary coordinate `w k` is strictly bounded
above by `auxUpperBound C k`. -/
theorem lemma1_aux_lt_upperBound {K : Type*} [Fintype K] {C : SwarmDownlink K} {w p : K → ℝ}
    (hfeas : IsFeasibleP2 C w p) (k : K) :
    w k < auxUpperBound C k := by
  rw [isFeasibleP2_iff] at hfeas
  exact lt_auxUpperBound_of_subchannelRate_le C k (hfeas.2.2.1 k) (hfeas.1 k)

/-- On the feasible region of problem (P2), every auxiliary coordinate `w k` lies in the finite
compact interval `[0, auxUpperBound C k]`. -/
theorem lemma1_aux_finite_bounds {K : Type*} [Fintype K] {C : SwarmDownlink K} {w p : K → ℝ}
    (hfeas : IsFeasibleP2 C w p) (k : K) :
    0 ≤ w k ∧ w k ≤ auxUpperBound C k := by
  have hlt := lemma1_aux_lt_upperBound hfeas k
  rw [isFeasibleP2_iff] at hfeas
  exact ⟨hfeas.2.2.2 k, hlt.le⟩

/-- Closedness of the joint feasible region `{z = (w, p) | IsFeasibleP2 C w p}` of problem
(P2). -/
theorem isClosed_feasibleRegionP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    IsClosed {z : (K → ℝ) × (K → ℝ) | IsFeasibleP2 C z.1 z.2} := by
  let Q : Set ((K → ℝ) × (K → ℝ)) := {z | (∀ k, 0 ≤ z.1 k) ∧ (∀ k, 0 ≤ z.2 k)}
  have hw_cont : ∀ k, Continuous fun z : (K → ℝ) × (K → ℝ) ↦ z.1 k := fun k ↦
    (continuous_apply k : Continuous fun f : K → ℝ ↦ f k).comp continuous_fst
  have hp_cont : ∀ k, Continuous fun z : (K → ℝ) × (K → ℝ) ↦ z.2 k := fun k ↦
    (continuous_apply k : Continuous fun f : K → ℝ ↦ f k).comp continuous_snd
  have hQ_closed : IsClosed Q := by
    have hQ_eq :
        Q = (⋂ k, {z : (K → ℝ) × (K → ℝ) | 0 ≤ z.1 k}) ∩
          (⋂ k, {z : (K → ℝ) × (K → ℝ) | 0 ≤ z.2 k}) := by ext z; simp [Q]
    rw [hQ_eq]
    exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (hw_cont k)).inter
      (isClosed_iInter fun k ↦ isClosed_le continuous_const (hp_cont k))
  have hrate_closed :
      ∀ k, IsClosed {z ∈ Q | subchannelRate C k (z.1 k) (z.2 k) ≤ C.E k} := by
    intro k
    refine hQ_closed.isClosed_le ?_ continuousOn_const
    have hinner_cont :
        Continuous fun z : (K → ℝ) × (K → ℝ) ↦
          1 + z.2 k * (C.l k) ^ 2 / (Real.exp (z.1 k) * C.σSq) :=
      continuous_const.add <|
        ((hp_cont k).mul continuous_const).div
          ((Real.continuous_exp.comp (hw_cont k)).mul continuous_const)
          fun z ↦ (mul_pos (Real.exp_pos _) C.hσSq_pos).ne'
    have hlog_cont :
        ContinuousOn (fun z : (K → ℝ) × (K → ℝ) ↦
          Real.log (1 + z.2 k * (C.l k) ^ 2 / (Real.exp (z.1 k) * C.σSq))) Q := by
      refine hinner_cont.continuousOn.log fun z hz ↦ ?_
      have hfrac : 0 ≤ z.2 k * (C.l k) ^ 2 / (Real.exp (z.1 k) * C.σSq) :=
        div_nonneg (mul_nonneg (hz.2 k) (sq_nonneg _))
          (mul_pos (Real.exp_pos _) C.hσSq_pos).le
      linarith
    have hrem_cont :
        ContinuousOn (fun z : (K → ℝ) × (K → ℝ) ↦ z.1 k + Real.exp (-z.1 k) - 1) Q :=
      (((hw_cont k).add (Real.continuous_exp.comp (hw_cont k).neg)).sub
        continuous_const).continuousOn
    exact (continuousOn_const (c := C.B k * C.T / Real.log 2).mul
      (hlog_cont.add hrem_cont)).congr fun z _ ↦ by simp [subchannelRate_def]
  have hsum_cont : Continuous fun z : (K → ℝ) × (K → ℝ) ↦ ∑ k, z.2 k := by
    classical
    suffices ∀ s : Finset K, Continuous fun z : (K → ℝ) × (K → ℝ) ↦ ∑ k ∈ s, z.2 k from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      exact (hp_cont k).add ih
  have hset_eq :
      {z : (K → ℝ) × (K → ℝ) | IsFeasibleP2 C z.1 z.2} =
        (⋂ k, {z ∈ Q | subchannelRate C k (z.1 k) (z.2 k) ≤ C.E k}) ∩
          (Q ∩ {z | ∑ k, z.2 k ≤ C.Pmax}) := by
    ext z
    simp only [mem_ofPred, mem_inter_iff, mem_iInter, isFeasibleP2_iff, Q]
    constructor
    · rintro ⟨hR, hS, hp, hw⟩
      exact ⟨fun i ↦ ⟨⟨hw, hp⟩, hR i⟩, ⟨hw, hp⟩, hS⟩
    · rintro ⟨hR, ⟨hw, hp⟩, hS⟩
      exact ⟨fun i ↦ (hR i).2, hS, hp, hw⟩
  rw [hset_eq]
  exact (isClosed_iInter hrate_closed).inter
    (hQ_closed.inter (isClosed_le hsum_cont continuous_const))

/-- Compactness of the joint feasible region `{z = (w, p) | IsFeasibleP2 C w p}` of problem
(P2). -/
theorem isCompact_feasibleRegionP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    IsCompact {z : (K → ℝ) × (K → ℝ) | IsFeasibleP2 C z.1 z.2} := by
  have hbox : IsCompact ({w : K → ℝ | ∀ k, w k ∈ Icc 0 (auxUpperBound C k)} ×ˢ
      {p : K → ℝ | ∀ k, p k ∈ Icc 0 C.Pmax}) :=
    (isCompact_pi_infinite fun _ ↦ isCompact_Icc).prod
      (isCompact_pi_infinite fun _ ↦ isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_feasibleRegionP2 C) ?_
  rintro ⟨w, p⟩ hfeas
  exact ⟨fun k ↦ lemma1_aux_finite_bounds hfeas k, fun k ↦ isFeasibleP2_power_bounds hfeas k⟩

/-- Boundedness of the joint feasible region `{z = (w, p) | IsFeasibleP2 C w p}` of problem
(P2). -/
theorem isBounded_feasibleRegionP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    Bornology.IsBounded {z : (K → ℝ) × (K → ℝ) | IsFeasibleP2 C z.1 z.2} :=
  (isCompact_feasibleRegionP2 C).isBounded

end FeasibleRegionBounds

section PartialDerivatives

/-- First partial derivative `∂R_k / ∂p_k` of `subchannelRate C k w p` with respect to transmit
power `p`. -/
noncomputable def subchannelRateDerivP {K : Type*} (C : SwarmDownlink K) (k : K)
    (w p : ℝ) : ℝ :=
  C.B k * C.T * (C.l k) ^ 2 * Real.exp (-w) * Real.logb 2 (Real.exp 1) /
    (C.σSq * (1 + p * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w)))

lemma subchannelRateDerivP_def {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateDerivP C k w p =
      C.B k * C.T * (C.l k) ^ 2 * Real.exp (-w) * Real.logb 2 (Real.exp 1) /
        (C.σSq * (1 + p * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w))) := by rfl

@[simp, grind =]
lemma subchannelRateDerivP_apply {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateDerivP C k w p =
      C.B k * C.T * (C.l k) ^ 2 * Real.exp (-w) * Real.logb 2 (Real.exp 1) /
        (C.σSq * (1 + p * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w))) := by rfl

/-- First partial derivative `∂R_k / ∂w_k` of `subchannelRate C k w p` with respect to the
auxiliary variable `w`. -/
noncomputable def subchannelRateDerivW {K : Type*} (C : SwarmDownlink K) (k : K)
    (w p : ℝ) : ℝ :=
  (C.B k * C.T / Real.log 2) *
    (-(C.l k) ^ 2 * p / (C.σSq * Real.exp w + (C.l k) ^ 2 * p) + (1 - Real.exp (-w)))

lemma subchannelRateDerivW_def {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateDerivW C k w p =
      (C.B k * C.T / Real.log 2) *
        (-(C.l k) ^ 2 * p / (C.σSq * Real.exp w + (C.l k) ^ 2 * p) + (1 - Real.exp (-w))) := by
  rfl

@[simp, grind =]
lemma subchannelRateDerivW_apply {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateDerivW C k w p =
      (C.B k * C.T / Real.log 2) *
        (-(C.l k) ^ 2 * p / (C.σSq * Real.exp w + (C.l k) ^ 2 * p) + (1 - Real.exp (-w))) := by
  rfl

/-- Second partial derivative `∂²R_k / ∂p_k²` of `subchannelRate C k w p` with respect to
transmit power `p`. -/
noncomputable def subchannelRateHessPP {K : Type*} (C : SwarmDownlink K) (k : K)
    (w p : ℝ) : ℝ :=
  -(C.B k * C.T * (C.l k) ^ 4 * Real.exp (-2 * w) * Real.logb 2 (Real.exp 1)) /
    (C.σSq ^ 2 * (1 + p * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w)) ^ 2)

lemma subchannelRateHessPP_def {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateHessPP C k w p =
      -(C.B k * C.T * (C.l k) ^ 4 * Real.exp (-2 * w) * Real.logb 2 (Real.exp 1)) /
        (C.σSq ^ 2 * (1 + p * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w)) ^ 2) := by rfl

@[simp, grind =]
lemma subchannelRateHessPP_apply {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateHessPP C k w p =
      -(C.B k * C.T * (C.l k) ^ 4 * Real.exp (-2 * w) * Real.logb 2 (Real.exp 1)) /
        (C.σSq ^ 2 * (1 + p * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w)) ^ 2) := by rfl

/-- Second partial derivative `∂²R_k / ∂w_k²` of `subchannelRate C k w p` with respect to the
auxiliary variable `w`, expressed in terms of noise standard deviation `σ = √(σ^2)`. -/
noncomputable def subchannelRateHessWW {K : Type*} (C : SwarmDownlink K) (k : K)
    (w p : ℝ) : ℝ :=
  C.B k * C.T * (C.l k) ^ 2 * p * Real.exp w /
      (Real.log 2 * (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2) +
    C.B k * C.T * Real.exp (-w) * Real.logb 2 (Real.exp 1)

lemma subchannelRateHessWW_def {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateHessWW C k w p =
      C.B k * C.T * (C.l k) ^ 2 * p * Real.exp w /
          (Real.log 2 * (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2) +
        C.B k * C.T * Real.exp (-w) * Real.logb 2 (Real.exp 1) := by rfl

@[simp, grind =]
lemma subchannelRateHessWW_apply {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateHessWW C k w p =
      C.B k * C.T * (C.l k) ^ 2 * p * Real.exp w /
          (Real.log 2 * (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2) +
        C.B k * C.T * Real.exp (-w) * Real.logb 2 (Real.exp 1) := by rfl

/-- Signed mixed second partial derivative `∂²R_k / (∂w_k ∂p_k)` of `subchannelRate C k w p`. -/
noncomputable def subchannelRateMixed {K : Type*} (C : SwarmDownlink K) (k : K)
    (w p : ℝ) : ℝ :=
  -(C.B k * C.T * (C.l k) ^ 2 * Real.exp w) /
    (Real.log 2 * (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2)

lemma subchannelRateMixed_def {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateMixed C k w p =
      -(C.B k * C.T * (C.l k) ^ 2 * Real.exp w) /
        (Real.log 2 *
          (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2) := by
  rfl

@[simp, grind =]
lemma subchannelRateMixed_apply {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateMixed C k w p =
      -(C.B k * C.T * (C.l k) ^ 2 * Real.exp w) /
        (Real.log 2 *
          (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2) := by
  rfl

/-- Magnitude `|∂²R_k / (∂w_k ∂p_k)|` of the mixed second partial derivative of
`subchannelRate C k w p`. -/
noncomputable def subchannelRateMixedAbs {K : Type*} (C : SwarmDownlink K) (k : K)
    (w p : ℝ) : ℝ :=
  C.B k * C.T * (C.l k) ^ 2 * Real.exp w /
    (Real.log 2 * (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2)

lemma subchannelRateMixedAbs_def {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateMixedAbs C k w p =
      C.B k * C.T * (C.l k) ^ 2 * Real.exp w /
        (Real.log 2 *
          (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2) := by
  rfl

@[simp, grind =]
lemma subchannelRateMixedAbs_apply {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRateMixedAbs C k w p =
      C.B k * C.T * (C.l k) ^ 2 * Real.exp w /
        (Real.log 2 *
          (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2) := by
  rfl

/-- Tight uniform upper bound `B_k T l_k^2 / (ln 2 σ^2)` on `subchannelRateMixedAbs C k w p` over
`w ≥ 0` and `p ≥ 0`. -/
noncomputable def subchannelMixedBound {K : Type*} (C : SwarmDownlink K) (k : K) : ℝ :=
  C.B k * C.T * (C.l k) ^ 2 / (Real.log 2 * C.σSq)

lemma subchannelMixedBound_def {K : Type*} (C : SwarmDownlink K) (k : K) :
    subchannelMixedBound C k = C.B k * C.T * (C.l k) ^ 2 / (Real.log 2 * C.σSq) := by rfl

@[simp, grind =]
lemma subchannelMixedBound_apply {K : Type*} (C : SwarmDownlink K) (k : K) :
    subchannelMixedBound C k = C.B k * C.T * (C.l k) ^ 2 / (Real.log 2 * C.σSq) := by rfl

/-- Strict positivity of `subchannelMixedBound C k`. -/
theorem subchannelMixedBound_pos {K : Type*} (C : SwarmDownlink K) (k : K) :
    0 < subchannelMixedBound C k := by
  rw [subchannelMixedBound_def]
  exact div_pos (mul_pos (mul_pos (C.hB_pos k) C.hT_pos) (sq_pos_of_pos (C.hl_pos k)))
    (mul_pos (Real.log_pos one_lt_two) C.hσSq_pos)

private lemma logb_two_exp_one : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
  rw [Real.logb, Real.log_exp]

private lemma snr_denom_pos {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    0 < C.σSq * Real.exp w + (C.l k) ^ 2 * p := by
  rw [div_lt_iff₀ (sq_pos_of_pos (C.hl_pos k))] at hp; linarith

private lemma neg_sigma_exp_div_lt_of_nonneg {K : Type*} (C : SwarmDownlink K) (k : K)
    (w : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    -C.σSq * Real.exp w / (C.l k) ^ 2 < p := by
  have hneg : -C.σSq * Real.exp w / (C.l k) ^ 2 < 0 := by
    rw [neg_mul, neg_div]
    exact neg_lt_zero.mpr <|
      div_pos (mul_pos C.hσSq_pos (Real.exp_pos w)) (sq_pos_of_pos (C.hl_pos k))
  exact hneg.trans_le hp

private lemma one_add_snr_pos {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    0 < 1 + p * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w) := by
  have hden := snr_denom_pos C k hp
  have heq : 1 + p * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w) =
      (C.σSq * Real.exp w + (C.l k) ^ 2 * p) / (C.σSq * Real.exp w) := by
    rw [Real.exp_neg]; field_simp [C.hσSq_pos.ne', (Real.exp_pos w).ne']
  rw [heq]
  exact div_pos hden (mul_pos C.hσSq_pos (Real.exp_pos w))

private lemma sqrt_denom_sq_eq {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2 =
      (C.σSq * Real.exp w + (C.l k) ^ 2 * p) ^ 2 / C.σSq := by
  have hs_ne : Real.sqrt C.σSq ≠ 0 := (Real.sqrt_pos.mpr C.hσSq_pos).ne'
  have hs_sq : Real.sqrt C.σSq ^ 2 = C.σSq := Real.sq_sqrt C.hσSq_pos.le
  have hlin : Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq =
      (C.σSq * Real.exp w + (C.l k) ^ 2 * p) / Real.sqrt C.σSq := by
    field_simp [hs_ne]; rw [hs_sq]; ring
  rw [hlin, div_pow, hs_sq]

/-- Exact first partial derivative of `p ↦ subchannelRate C k w p` on the domain
`-σ^2 e^w / l_k^2 < p` (which contains `[0, +∞)`). -/
theorem hasDerivAt_subchannelRate_p {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    HasDerivAt (fun p' ↦ subchannelRate C k w p') (subchannelRateDerivP C k w p) p := by
  simp_rw [subchannelRate_def]
  have hpos := one_add_snr_pos C k hp
  have hσ : C.σSq ≠ 0 := C.hσSq_pos.ne'
  have hexp : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
  have hinner : HasDerivAt (fun p' : ℝ ↦ 1 + p' * (C.l k) ^ 2 / (Real.exp w * C.σSq))
      ((C.l k) ^ 2 / (Real.exp w * C.σSq)) p := by
    have hd := ((hasDerivAt_id p).mul_const ((C.l k) ^ 2 / (Real.exp w * C.σSq))).const_add 1
    simpa [mul_div_assoc] using hd
  have hpos' : 1 + p * (C.l k) ^ 2 / (Real.exp w * C.σSq) ≠ 0 := by
    have heq : 1 + p * (C.l k) ^ 2 / (Real.exp w * C.σSq) =
        1 + p * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w) := by
      rw [Real.exp_neg]; field_simp [hσ, hexp]
    rw [heq]; exact hpos.ne'
  have hfull :=
    ((hinner.log hpos').add_const (w + Real.exp (-w) - 1)).const_mul (C.B k * C.T / Real.log 2)
  refine hfull.congr_deriv ?_
  rw [subchannelRateDerivP_def, logb_two_exp_one, Real.exp_neg]
  field_simp [hσ, hexp, (Real.log_pos one_lt_two).ne', hpos']

/-- Strict positivity of `subchannelRateDerivP C k w p` whenever `-σ^2 e^w / l_k^2 < p`
(in particular for all `p ≥ 0`). -/
theorem subchannelRateDerivP_pos {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    0 < subchannelRateDerivP C k w p := by
  rw [subchannelRateDerivP_def, logb_two_exp_one]
  refine div_pos ?_ (mul_pos C.hσSq_pos (one_add_snr_pos C k hp))
  exact mul_pos
    (mul_pos (mul_pos (mul_pos (C.hB_pos k) C.hT_pos) (sq_pos_of_pos (C.hl_pos k)))
      (Real.exp_pos (-w)))
    (div_pos one_pos (Real.log_pos one_lt_two))

/-- Exact second partial derivative `∂²R_k / ∂p_k² = subchannelRateHessPP C k w p` on
`-σ^2 e^w / l_k^2 < p`. -/
theorem hasDerivAt_subchannelRateDerivP {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    HasDerivAt (fun p' ↦ subchannelRateDerivP C k w p') (subchannelRateHessPP C k w p) p := by
  have hpos := one_add_snr_pos C k hp
  have hσ : C.σSq ≠ 0 := C.hσSq_pos.ne'
  have hlin : HasDerivAt (fun p' : ℝ ↦ 1 + p' * ((C.l k) ^ 2 / C.σSq) * Real.exp (-w))
      (((C.l k) ^ 2 / C.σSq) * Real.exp (-w)) p := by
    have hd := ((hasDerivAt_id p).mul_const (((C.l k) ^ 2 / C.σSq) * Real.exp (-w))).const_add 1
    simpa [mul_assoc] using hd
  have hquot :=
    (hasDerivAt_const p
      (C.B k * C.T * (C.l k) ^ 2 * Real.exp (-w) * Real.logb 2 (Real.exp 1))).div
      (hlin.const_mul C.σSq) (mul_pos C.hσSq_pos hpos).ne'
  refine (hquot.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p' ↦ by simp)).congr_deriv ?_
  have hexp2 : Real.exp (-2 * w) = Real.exp (-w) * Real.exp (-w) := by
    rw [← Real.exp_add]; ring_nf
  rw [subchannelRateHessPP_def, hexp2]
  field_simp [hσ, hpos.ne']
  ring

/-- Strict negativity `subchannelRateHessPP C k w p < 0` for `-σ^2 e^w / l_k^2 < p`
(in particular for all `p ≥ 0`). -/
theorem subchannelRateHessPP_neg {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    subchannelRateHessPP C k w p < 0 := by
  rw [subchannelRateHessPP_def, logb_two_exp_one, neg_div]
  refine neg_lt_zero.mpr (div_pos ?_ ?_)
  · exact mul_pos
      (mul_pos (mul_pos (mul_pos (C.hB_pos k) C.hT_pos) (pow_pos (C.hl_pos k) 4))
        (Real.exp_pos (-2 * w)))
      (div_pos one_pos (Real.log_pos one_lt_two))
  · exact mul_pos (sq_pos_of_pos C.hσSq_pos) (sq_pos_of_pos (one_add_snr_pos C k hp))

/-- Exact first partial derivative of `w ↦ subchannelRate C k w p` whenever
`-σ^2 e^w / l_k^2 < p` (hence for all `w : ℝ` when `0 ≤ p`). -/
theorem hasDerivAt_subchannelRate_w {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    HasDerivAt (fun w' ↦ subchannelRate C k w' p) (subchannelRateDerivW C k w p) w := by
  have hden := snr_denom_pos C k hp
  have hpos := one_add_snr_pos C k hp
  have hσ : C.σSq ≠ 0 := C.hσSq_pos.ne'
  have hexp : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
  have hexp_neg : HasDerivAt (fun w' : ℝ ↦ Real.exp (-w')) (-Real.exp (-w)) w := by
    simpa using (hasDerivAt_id w).neg.exp
  have hinner_eq : (fun w' : ℝ ↦ 1 + p * (C.l k) ^ 2 / (Real.exp w' * C.σSq)) =
      fun w' : ℝ ↦ 1 + (p * (C.l k) ^ 2 / C.σSq) * Real.exp (-w') := by
    ext w'; rw [Real.exp_neg]; field_simp [hσ, (Real.exp_pos w').ne']
  have hinner : HasDerivAt (fun w' : ℝ ↦ 1 + p * (C.l k) ^ 2 / (Real.exp w' * C.σSq))
      ((p * (C.l k) ^ 2 / C.σSq) * (-Real.exp (-w))) w := by
    rw [hinner_eq]; simpa using (hexp_neg.const_mul (p * (C.l k) ^ 2 / C.σSq)).const_add 1
  have hpos' : 1 + p * (C.l k) ^ 2 / (Real.exp w * C.σSq) ≠ 0 := by
    rw [congr_fun hinner_eq w]
    convert hpos.ne' using 2; ring
  have hrem : HasDerivAt (fun w' : ℝ ↦ w' + Real.exp (-w') - 1) (1 - Real.exp (-w)) w := by
    have hd := ((hasDerivAt_id w).add hexp_neg).sub_const 1
    exact (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hfull := ((hinner.log hpos').add hrem).const_mul (C.B k * C.T / Real.log 2)
  refine (hfull.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w' ↦ by simp [subchannelRate_def])).congr_deriv ?_
  rw [subchannelRateDerivW_def, Real.exp_neg]
  field_simp [hσ, hexp, hpos', hden.ne']

/-- Exact second partial derivative `∂²R_k / ∂w_k² = subchannelRateHessWW C k w p` whenever
`-σ^2 e^w / l_k^2 < p` (hence for all `w : ℝ` when `0 ≤ p`). -/
theorem hasDerivAt_subchannelRateDerivW {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    HasDerivAt (fun w' ↦ subchannelRateDerivW C k w' p) (subchannelRateHessWW C k w p) w := by
  have hden := snr_denom_pos C k hp
  have hσ : C.σSq ≠ 0 := C.hσSq_pos.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hden_deriv : HasDerivAt (fun w' : ℝ ↦ C.σSq * Real.exp w' + (C.l k) ^ 2 * p)
      (C.σSq * Real.exp w) w := by
    simpa using ((Real.hasDerivAt_exp w).const_mul C.σSq).add_const ((C.l k) ^ 2 * p)
  have hfrac := (hasDerivAt_const w (-(C.l k) ^ 2 * p)).div hden_deriv hden.ne'
  have hexp_neg : HasDerivAt (fun w' : ℝ ↦ Real.exp (-w')) (-Real.exp (-w)) w := by
    simpa using (hasDerivAt_id w).neg.exp
  have hrem : HasDerivAt (fun w' : ℝ ↦ 1 - Real.exp (-w')) (Real.exp (-w)) w := by
    simpa using hexp_neg.const_sub 1
  have hfull := (hfrac.add hrem).const_mul (C.B k * C.T / Real.log 2)
  refine (hfull.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w' ↦ by simp)).congr_deriv ?_
  rw [subchannelRateHessWW_def, sqrt_denom_sq_eq C k w p, logb_two_exp_one]
  field_simp [hσ, hlog2, hden.ne']
  ring

/-- Strict positivity `0 < subchannelRateHessWW C k w p` for all `w : ℝ` and `0 ≤ p`. -/
theorem subchannelRateHessWW_pos {K : Type*} (C : SwarmDownlink K) (k : K) (w : ℝ) {p : ℝ}
    (hp : 0 ≤ p) :
    0 < subchannelRateHessWW C k w p := by
  rw [subchannelRateHessWW_def, logb_two_exp_one]
  have hterm1 : 0 ≤ C.B k * C.T * (C.l k) ^ 2 * p * Real.exp w /
      (Real.log 2 * (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2) :=
    div_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (sq_nonneg (C.l k))) hp)
        (Real.exp_pos w).le)
      (mul_nonneg (Real.log_pos one_lt_two).le (sq_nonneg _))
  have hterm2 : 0 < C.B k * C.T * Real.exp (-w) * (1 / Real.log 2) :=
    mul_pos (mul_pos (mul_pos (C.hB_pos k) C.hT_pos) (Real.exp_pos (-w)))
      (div_pos one_pos (Real.log_pos one_lt_two))
  linarith

/-- Mixed partial derivative `∂/∂p (∂R_k / ∂w_k) = subchannelRateMixed C k w p` on
`-σ^2 e^w / l_k^2 < p`. -/
theorem hasDerivAt_subchannelRateDerivW_p {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    HasDerivAt (fun p' ↦ subchannelRateDerivW C k w p') (subchannelRateMixed C k w p) p := by
  have hden := snr_denom_pos C k hp
  have hnum : HasDerivAt (fun p' : ℝ ↦ -(C.l k) ^ 2 * p') (-(C.l k) ^ 2) p := by
    simpa using (hasDerivAt_id p).const_mul (-(C.l k) ^ 2)
  have hden_deriv : HasDerivAt (fun p' : ℝ ↦ C.σSq * Real.exp w + (C.l k) ^ 2 * p')
      ((C.l k) ^ 2) p := by
    simpa using ((hasDerivAt_id p).const_mul ((C.l k) ^ 2)).const_add (C.σSq * Real.exp w)
  have hfull :=
    ((hnum.div hden_deriv hden.ne').add_const (1 - Real.exp (-w))).const_mul
      (C.B k * C.T / Real.log 2)
  refine (hfull.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p' ↦ by simp)).congr_deriv ?_
  rw [subchannelRateMixed_def, sqrt_denom_sq_eq C k w p]
  field_simp [C.hσSq_pos.ne', (Real.log_pos one_lt_two).ne', hden.ne']
  ring

/-- Symmetry of mixed partial derivatives:
`∂/∂w (∂R_k / ∂p_k) = subchannelRateMixed C k w p` on `-σ^2 e^w / l_k^2 < p`. -/
theorem hasDerivAt_subchannelRateDerivP_w {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : -C.σSq * Real.exp w / (C.l k) ^ 2 < p) :
    HasDerivAt (fun w' ↦ subchannelRateDerivP C k w' p) (subchannelRateMixed C k w p) w := by
  have hden := snr_denom_pos C k hp
  have hσ : C.σSq ≠ 0 := C.hσSq_pos.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hden_deriv : HasDerivAt (fun w' : ℝ ↦ C.σSq * Real.exp w' + (C.l k) ^ 2 * p)
      (C.σSq * Real.exp w) w := by
    simpa using ((Real.hasDerivAt_exp w).const_mul C.σSq).add_const ((C.l k) ^ 2 * p)
  have hquot :=
    (hasDerivAt_const w (C.B k * C.T * (C.l k) ^ 2 / Real.log 2)).div hden_deriv hden.ne'
  refine (hquot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' ↦ ?_)).congr_deriv ?_
  · simp only [Pi.div_apply, subchannelRateDerivP_def, logb_two_exp_one, Real.exp_neg]
    field_simp [hσ, hlog2, (Real.exp_pos w').ne']
  · rw [subchannelRateMixed_def, sqrt_denom_sq_eq C k w p]
    field_simp [hσ, hlog2, hden.ne']
    ring

/-- Exact absolute-value formula `|subchannelRateMixed C k w p| = subchannelRateMixedAbs C k w
p`. -/
theorem abs_subchannelRateMixed {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    |subchannelRateMixed C k w p| = subchannelRateMixedAbs C k w p := by
  rw [subchannelRateMixed_def, subchannelRateMixedAbs_def, neg_div, abs_neg]
  refine abs_of_nonneg (div_nonneg ?_ (mul_nonneg (Real.log_pos one_lt_two).le (sq_nonneg _)))
  exact mul_nonneg (mul_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (sq_nonneg _))
    (Real.exp_pos w).le

/-- Evaluation of `subchannelRateMixedAbs` at `(w, p) = (0, 0)` attains `subchannelMixedBound`. -/
theorem subchannelRateMixedAbs_zero_zero {K : Type*} (C : SwarmDownlink K) (k : K) :
    subchannelRateMixedAbs C k 0 0 = subchannelMixedBound C k := by
  rw [subchannelRateMixedAbs_def, subchannelMixedBound_def, sqrt_denom_sq_eq C k 0 0]
  simp only [Real.exp_zero, mul_zero, add_zero, mul_one]
  field_simp [C.hσSq_pos.ne', (Real.log_pos one_lt_two).ne']

/-- Uniform finite bound `subchannelRateMixedAbs C k w p ≤ subchannelMixedBound C k` for all
`0 ≤ w` and `0 ≤ p`. -/
theorem subchannelRateMixedAbs_le_bound {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hw : 0 ≤ w) (hp : 0 ≤ p) :
    subchannelRateMixedAbs C k w p ≤ subchannelMixedBound C k := by
  rw [subchannelRateMixedAbs_def, sqrt_denom_sq_eq C k w p, subchannelMixedBound_def]
  have hσ : 0 < C.σSq := C.hσSq_pos
  have hexp_pos : 0 < Real.exp w := Real.exp_pos w
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq_le : (C.σSq * Real.exp w) ^ 2 ≤ (C.σSq * Real.exp w + (C.l k) ^ 2 * p) ^ 2 :=
    pow_le_pow_left₀ (mul_pos hσ hexp_pos).le
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hp)) 2
  have hstep1 :
      C.B k * C.T * (C.l k) ^ 2 * Real.exp w /
          (Real.log 2 * ((C.σSq * Real.exp w + (C.l k) ^ 2 * p) ^ 2 / C.σSq)) ≤
        C.B k * C.T * (C.l k) ^ 2 * Real.exp w /
          (Real.log 2 * ((C.σSq * Real.exp w) ^ 2 / C.σSq)) :=
    div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (sq_nonneg _)) hexp_pos.le)
      (mul_pos hlog2 (div_pos (sq_pos_of_pos (mul_pos hσ hexp_pos)) hσ))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq_le hσ.le) hlog2.le)
  have hsimp :
      C.B k * C.T * (C.l k) ^ 2 * Real.exp w /
          (Real.log 2 * ((C.σSq * Real.exp w) ^ 2 / C.σSq)) =
        C.B k * C.T * (C.l k) ^ 2 / (Real.log 2 * C.σSq * Real.exp w) := by
    field_simp [hσ.ne', hexp_pos.ne', hlog2.ne']
  rw [hsimp] at hstep1
  refine hstep1.trans (div_le_div_of_nonneg_left
    (mul_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (sq_nonneg _)) (mul_pos hlog2 hσ) ?_)
  simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp hw) (mul_pos hlog2 hσ).le

end PartialDerivatives

section StrongConcavityAndConvexity

/-- Tight strong-concavity modulus of `p ↦ subchannelRate C k w p` on `[0, P_{\max}]` when
`w ≤ W`: `B_k T l_k^4 / (ln 2 (σ^2 e^W + P_{\max} l_k^2)^2)`. -/
noncomputable def subchannelStrongConcaveModulus {K : Type*} (C : SwarmDownlink K) (k : K)
    (W : ℝ) : ℝ :=
  C.B k * C.T * (C.l k) ^ 4 /
    (Real.log 2 * (C.σSq * Real.exp W + C.Pmax * (C.l k) ^ 2) ^ 2)

lemma subchannelStrongConcaveModulus_def {K : Type*} (C : SwarmDownlink K) (k : K) (W : ℝ) :
    subchannelStrongConcaveModulus C k W =
      C.B k * C.T * (C.l k) ^ 4 /
        (Real.log 2 * (C.σSq * Real.exp W + C.Pmax * (C.l k) ^ 2) ^ 2) := by rfl

@[simp, grind =]
lemma subchannelStrongConcaveModulus_apply {K : Type*} (C : SwarmDownlink K) (k : K) (W : ℝ) :
    subchannelStrongConcaveModulus C k W =
      C.B k * C.T * (C.l k) ^ 4 /
        (Real.log 2 * (C.σSq * Real.exp W + C.Pmax * (C.l k) ^ 2) ^ 2) := by rfl

/-- Strict positivity of `subchannelStrongConcaveModulus C k W`. -/
theorem subchannelStrongConcaveModulus_pos {K : Type*} (C : SwarmDownlink K) (k : K) (W : ℝ) :
    0 < subchannelStrongConcaveModulus C k W := by
  rw [subchannelStrongConcaveModulus_def]
  have hbase : 0 < C.σSq * Real.exp W + C.Pmax * (C.l k) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos C.hσSq_pos (Real.exp_pos W))
      (mul_nonneg C.hPmax_nonneg (sq_nonneg _))
  exact div_pos (mul_pos (mul_pos (C.hB_pos k) C.hT_pos) (pow_pos (C.hl_pos k) 4))
    (mul_pos (Real.log_pos one_lt_two) (sq_pos_of_pos hbase))

/-- Tight strong-convexity modulus of `w ↦ subchannelRate C k w p` on `[0, W]` when `0 ≤ p`:
`B_k T e^{-W} / ln 2`. -/
noncomputable def subchannelStrongConvexModulus {K : Type*} (C : SwarmDownlink K) (k : K)
    (W : ℝ) : ℝ :=
  C.B k * C.T * Real.exp (-W) / Real.log 2

lemma subchannelStrongConvexModulus_def {K : Type*} (C : SwarmDownlink K) (k : K) (W : ℝ) :
    subchannelStrongConvexModulus C k W = C.B k * C.T * Real.exp (-W) / Real.log 2 := by rfl

@[simp, grind =]
lemma subchannelStrongConvexModulus_apply {K : Type*} (C : SwarmDownlink K) (k : K) (W : ℝ) :
    subchannelStrongConvexModulus C k W = C.B k * C.T * Real.exp (-W) / Real.log 2 := by rfl

/-- Strict positivity of `subchannelStrongConvexModulus C k W`. -/
theorem subchannelStrongConvexModulus_pos {K : Type*} (C : SwarmDownlink K) (k : K) (W : ℝ) :
    0 < subchannelStrongConvexModulus C k W := by
  rw [subchannelStrongConvexModulus_def]
  exact div_pos (mul_pos (mul_pos (C.hB_pos k) C.hT_pos) (Real.exp_pos (-W)))
    (Real.log_pos one_lt_two)

/-- Uniform vector strong-concavity modulus `min_k μ_{p,k}(W_k)` across all `K` subchannels. -/
noncomputable def totalStrongConcaveModulus {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (W : K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelStrongConcaveModulus C k (W k)

lemma totalStrongConcaveModulus_def {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (W : K → ℝ) :
    totalStrongConcaveModulus C W =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelStrongConcaveModulus C k (W k) := by
  rfl

/-- Strict positivity of `totalStrongConcaveModulus C W`. -/
theorem totalStrongConcaveModulus_pos {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (W : K → ℝ) :
    0 < totalStrongConcaveModulus C W := by
  rw [totalStrongConcaveModulus_def, Finset.lt_inf'_iff]
  exact fun k _ ↦ subchannelStrongConcaveModulus_pos C k (W k)

/-- Coordinatewise bound
`totalStrongConcaveModulus C W ≤ subchannelStrongConcaveModulus C k (W k)`. -/
theorem totalStrongConcaveModulus_le {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (W : K → ℝ) (k : K) :
    totalStrongConcaveModulus C W ≤ subchannelStrongConcaveModulus C k (W k) :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Uniform vector strong-convexity modulus `min_k μ_{w,k}(W_k)` across all `K` subchannels. -/
noncomputable def totalStrongConvexModulus {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (W : K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelStrongConvexModulus C k (W k)

lemma totalStrongConvexModulus_def {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (W : K → ℝ) :
    totalStrongConvexModulus C W =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelStrongConvexModulus C k (W k) := by
  rfl

/-- Strict positivity of `totalStrongConvexModulus C W`. -/
theorem totalStrongConvexModulus_pos {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (W : K → ℝ) :
    0 < totalStrongConvexModulus C W := by
  rw [totalStrongConvexModulus_def, Finset.lt_inf'_iff]
  exact fun k _ ↦ subchannelStrongConvexModulus_pos C k (W k)

/-- Coordinatewise bound
`totalStrongConvexModulus C W ≤ subchannelStrongConvexModulus C k (W k)`. -/
theorem totalStrongConvexModulus_le {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (W : K → ℝ) (k : K) :
    totalStrongConvexModulus C W ≤ subchannelStrongConvexModulus C k (W k) :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Uniform lower bound `subchannelStrongConcaveModulus C k W ≤ -subchannelRateHessPP C k w p`
whenever `w ≤ W` and `0 ≤ p ≤ C.Pmax`. -/
theorem le_neg_subchannelRateHessPP {K : Type*} (C : SwarmDownlink K) (k : K)
    {w W p : ℝ} (hw : w ≤ W) (hp₀ : 0 ≤ p) (hpM : p ≤ C.Pmax) :
    subchannelStrongConcaveModulus C k W ≤ -subchannelRateHessPP C k w p := by
  have hσ : 0 < C.σSq := C.hσSq_pos
  have hexp_pos : 0 < Real.exp w := Real.exp_pos w
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrewrite : -subchannelRateHessPP C k w p =
      C.B k * C.T * (C.l k) ^ 4 /
        (Real.log 2 * (C.σSq * Real.exp w + p * (C.l k) ^ 2) ^ 2) := by
    rw [subchannelRateHessPP_def, logb_two_exp_one, neg_div, neg_neg]
    have hexp2 : Real.exp (-2 * w) = (Real.exp w)⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
    rw [hexp2, Real.exp_neg]
    field_simp [hσ.ne', hexp_pos.ne', hlog2.ne']
  rw [hrewrite, subchannelStrongConcaveModulus_def]
  have hbase_pos : 0 < C.σSq * Real.exp w + p * (C.l k) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos hσ hexp_pos) (mul_nonneg hp₀ (sq_nonneg _))
  have hbase_le :
      C.σSq * Real.exp w + p * (C.l k) ^ 2 ≤ C.σSq * Real.exp W + C.Pmax * (C.l k) ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) hσ.le)
      (mul_le_mul_of_nonneg_right hpM (sq_nonneg _))
  exact div_le_div_of_nonneg_left
    (mul_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (pow_nonneg (C.hl_pos k).le 4))
    (mul_pos hlog2 (sq_pos_of_pos hbase_pos))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_pos.le hbase_le 2) hlog2.le)

/-- Uniform lower bound `subchannelStrongConvexModulus C k W ≤ subchannelRateHessWW C k w p`
whenever `w ≤ W` and `0 ≤ p`. -/
theorem le_subchannelRateHessWW {K : Type*} (C : SwarmDownlink K) (k : K)
    {w W p : ℝ} (hw : w ≤ W) (hp : 0 ≤ p) :
    subchannelStrongConvexModulus C k W ≤ subchannelRateHessWW C k w p := by
  rw [subchannelStrongConvexModulus_def, subchannelRateHessWW_def, logb_two_exp_one]
  have hterm1 : 0 ≤ C.B k * C.T * (C.l k) ^ 2 * p * Real.exp w /
      (Real.log 2 * (Real.sqrt C.σSq * Real.exp w + (C.l k) ^ 2 * p / Real.sqrt C.σSq) ^ 2) :=
    div_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (sq_nonneg (C.l k))) hp)
        (Real.exp_pos w).le)
      (mul_nonneg (Real.log_pos one_lt_two).le (sq_nonneg _))
  have hterm2 : C.B k * C.T * Real.exp (-W) / Real.log 2 ≤
      C.B k * C.T * Real.exp (-w) * (1 / Real.log 2) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hw))
        (mul_pos (C.hB_pos k) C.hT_pos).le)
      (Real.log_pos one_lt_two).le
  linarith

private lemma hasDerivAt_quad_term (m x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ m / (2 : ℝ) * ‖t‖ ^ 2) (m * x) x := by
  have hnorm : (fun t : ℝ ↦ m / (2 : ℝ) * ‖t‖ ^ 2) = fun t : ℝ ↦ m / (2 : ℝ) * t ^ 2 := by
    ext t; rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact ((hasDerivAt_pow 2 x).const_mul (m / (2 : ℝ))).congr_deriv (by ring)

private lemma strongConvexOn_of_open_hasDerivAt2_ge {D U : Set ℝ} (hD : Convex ℝ D)
    (hU : IsOpen U) (hDU : D ⊆ U) {m : ℝ} {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf'' : ∀ x ∈ U, HasDerivAt f' (f'' x) x)
    (hm : ∀ x ∈ D, m ≤ f'' x) : StrongConvexOn D m f := by
  rw [strongConvexOn_iff_convex]
  let g : ℝ → ℝ := fun x ↦ f x - m / (2 : ℝ) * ‖x‖ ^ 2
  have hg' : ∀ x ∈ U, HasDerivAt g (f' x - m * x) x := fun x hx ↦
    ((hf' x hx).sub (hasDerivAt_quad_term m x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg'' : ∀ x ∈ U, HasDerivAt (deriv g) (f'' x - m) x := by
    intro x hx
    have hev : deriv g =ᶠ[𝓝 x] fun y ↦ f' y - m * y := by
      filter_upwards [hU.mem_nhds hx] with y hy using (hg' y hy).deriv
    have hlin : HasDerivAt (fun y : ℝ ↦ m * y) m x := by simpa using (hasDerivAt_id x).const_mul m
    exact (((hf'' x hx).sub hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_of_eventuallyEq hev
  refine convexOn_of_deriv2_nonneg' hD
    (fun x hx ↦ (hg' x (hDU hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hg'' x (hDU hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, (hg'' x (hDU hx)).deriv]
  linarith [hm x hx]

private lemma strongConcaveOn_of_open_hasDerivAt2_le {D U : Set ℝ} (hD : Convex ℝ D)
    (hU : IsOpen U) (hDU : D ⊆ U) {m : ℝ} {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf'' : ∀ x ∈ U, HasDerivAt f' (f'' x) x)
    (hm : ∀ x ∈ D, m ≤ -f'' x) : StrongConcaveOn D m f := by
  rw [strongConcaveOn_iff_convex]
  let g : ℝ → ℝ := fun x ↦ f x + m / (2 : ℝ) * ‖x‖ ^ 2
  have hg' : ∀ x ∈ U, HasDerivAt g (f' x + m * x) x := fun x hx ↦
    ((hf' x hx).add (hasDerivAt_quad_term m x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg'' : ∀ x ∈ U, HasDerivAt (deriv g) (f'' x + m) x := by
    intro x hx
    have hev : deriv g =ᶠ[𝓝 x] fun y ↦ f' y + m * y := by
      filter_upwards [hU.mem_nhds hx] with y hy using (hg' y hy).deriv
    have hlin : HasDerivAt (fun y : ℝ ↦ m * y) m x := by simpa using (hasDerivAt_id x).const_mul m
    exact (((hf'' x hx).add hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_of_eventuallyEq hev
  refine concaveOn_of_deriv2_nonpos' hD
    (fun x hx ↦ (hg' x (hDU hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hg'' x (hDU hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, (hg'' x (hDU hx)).deriv]
  linarith [hm x hx]

/-- Strict monotonicity of `p ↦ subchannelRate C k w p` on `[0, +∞)`. -/
theorem strictMonoOn_subchannelRate_p {K : Type*} (C : SwarmDownlink K) (k : K) (w : ℝ) :
    StrictMonoOn (fun p ↦ subchannelRate C k w p) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun p hp ↦ (hasDerivAt_subchannelRate_p C k
      (neg_sigma_exp_div_lt_of_nonneg C k w hp)).continuousAt.continuousWithinAt)
    fun p hp ↦ ?_
  have hlt := neg_sigma_exp_div_lt_of_nonneg C k w (interior_subset hp)
  rw [(hasDerivAt_subchannelRate_p C k hlt).deriv]
  exact subchannelRateDerivP_pos C k hlt

/-- Global strict concavity of `p ↦ subchannelRate C k w p` on `[0, +∞)`. -/
theorem strictConcaveOn_subchannelRate_p {K : Type*} (C : SwarmDownlink K) (k : K) (w : ℝ) :
    StrictConcaveOn ℝ (Ici 0) (fun p ↦ subchannelRate C k w p) := by
  let U : Set ℝ := Ioi (-C.σSq * Real.exp w / (C.l k) ^ 2)
  have hsub : Ici (0 : ℝ) ⊆ U := fun p hp ↦ neg_sigma_exp_div_lt_of_nonneg C k w hp
  refine strictConcaveOn_of_deriv2_neg' (convex_Ici 0)
    (fun p hp ↦ (hasDerivAt_subchannelRate_p C k (hsub hp)).continuousAt.continuousWithinAt)
    fun p hp ↦ ?_
  have hev : deriv (fun p' ↦ subchannelRate C k w p') =ᶠ[𝓝 p]
      fun p' ↦ subchannelRateDerivP C k w p' := by
    filter_upwards [isOpen_Ioi.mem_nhds (hsub hp)] with y hy
    exact (hasDerivAt_subchannelRate_p C k hy).deriv
  have hd2 := (hasDerivAt_subchannelRateDerivP C k (hsub hp)).congr_of_eventuallyEq hev
  rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
  exact subchannelRateHessPP_neg C k (hsub hp)

/-- Global strict convexity of `w ↦ subchannelRate C k w p` on all of `ℝ` whenever `0 ≤ p`. -/
theorem strictConvexOn_subchannelRate_w_univ {K : Type*} (C : SwarmDownlink K) (k : K)
    {p : ℝ} (hp : 0 ≤ p) :
    StrictConvexOn ℝ univ (fun w ↦ subchannelRate C k w p) := by
  have hd1 : ∀ w,
      HasDerivAt (fun w' ↦ subchannelRate C k w' p) (subchannelRateDerivW C k w p) w :=
    fun w ↦ hasDerivAt_subchannelRate_w C k (neg_sigma_exp_div_lt_of_nonneg C k w hp)
  have hd2 : ∀ w,
      HasDerivAt (fun w' ↦ subchannelRateDerivW C k w' p) (subchannelRateHessWW C k w p) w :=
    fun w ↦ hasDerivAt_subchannelRateDerivW C k (neg_sigma_exp_div_lt_of_nonneg C k w hp)
  refine strictConvexOn_univ_of_deriv2_pos
    (continuous_iff_continuousAt.mpr fun w ↦ (hd1 w).continuousAt) fun w ↦ ?_
  have hderiv_eq :
      deriv (fun w' ↦ subchannelRate C k w' p) = fun w' ↦ subchannelRateDerivW C k w' p := by
    ext w'; exact (hd1 w').deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, hderiv_eq, (hd2 w).deriv]
  exact subchannelRateHessWW_pos C k w hp

/-- Global strict convexity of `w ↦ subchannelRate C k w p` on `[0, +∞)` whenever `0 ≤ p`. -/
theorem strictConvexOn_subchannelRate_w {K : Type*} (C : SwarmDownlink K) (k : K)
    {p : ℝ} (hp : 0 ≤ p) :
    StrictConvexOn ℝ (Ici 0) (fun w ↦ subchannelRate C k w p) :=
  (strictConvexOn_subchannelRate_w_univ C k hp).subset (subset_univ _) (convex_Ici 0)

/-- Uniform strong concavity of `p ↦ subchannelRate C k w p` on `[0, P_{\max}]` with positive
modulus `subchannelStrongConcaveModulus C k W` whenever `w ≤ W`. -/
theorem strongConcaveOn_subchannelRate_p {K : Type*} (C : SwarmDownlink K) (k : K)
    {w W : ℝ} (hw : w ≤ W) :
    StrongConcaveOn (Icc 0 C.Pmax) (subchannelStrongConcaveModulus C k W)
      (fun p ↦ subchannelRate C k w p) :=
  strongConcaveOn_of_open_hasDerivAt2_le (convex_Icc 0 C.Pmax) isOpen_Ioi
    (fun _ hp ↦ neg_sigma_exp_div_lt_of_nonneg C k w hp.1)
    (fun _ hp ↦ hasDerivAt_subchannelRate_p C k hp)
    (fun _ hp ↦ hasDerivAt_subchannelRateDerivP C k hp)
    fun _ hp ↦ le_neg_subchannelRateHessPP C k hw hp.1 hp.2

/-- Uniform strong convexity of `w ↦ subchannelRate C k w p` on `[0, W]` with positive modulus
`subchannelStrongConvexModulus C k W` whenever `0 ≤ p`. -/
theorem strongConvexOn_subchannelRate_w {K : Type*} (C : SwarmDownlink K) (k : K)
    (W : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    StrongConvexOn (Icc 0 W) (subchannelStrongConvexModulus C k W)
      (fun w ↦ subchannelRate C k w p) :=
  strongConvexOn_of_open_hasDerivAt2_ge (convex_Icc 0 W) isOpen_univ (subset_univ _)
    (fun w _ ↦ hasDerivAt_subchannelRate_w C k (neg_sigma_exp_div_lt_of_nonneg C k w hp))
    (fun w _ ↦ hasDerivAt_subchannelRateDerivW C k (neg_sigma_exp_div_lt_of_nonneg C k w hp))
    fun _ hw ↦ le_subchannelRateHessWW C k hw.2 hp

private lemma strongConvexOn_euclidean_sum {K : Type*} [Fintype K]
    {S : Set (EuclideanSpace ℝ K)} (hS : Convex ℝ S) {s : K → Set ℝ}
    (hs : ∀ x ∈ S, ∀ k, x k ∈ s k) {f : K → ℝ → ℝ} {m : K → ℝ} {μ : ℝ}
    (hμ : ∀ k, μ ≤ m k) (hf : ∀ k, StrongConvexOn (s k) (m k) (f k)) :
    StrongConvexOn S μ (fun x : EuclideanSpace ℝ K ↦ ∑ k, f k (x k)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsum : ∑ k : K, f k (a * x k + b * y k) ≤
      ∑ k : K, (a * f k (x k) + b * f k (y k) - a * b * (μ / 2 * (x k - y k) ^ 2)) :=
    Finset.sum_le_sum fun k _ ↦ by
      simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using
        ((hf k).mono (hμ k)).2 (hs x hx k) (hs y hy k) ha hb hab
  have hrhs :
      (∑ k : K, (a * f k (x k) + b * f k (y k) - a * b * (μ / 2 * (x k - y k) ^ 2))) =
        a • (∑ k, f k (x k)) + b • (∑ k, f k (y k)) - a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq (x - y)]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hsum.trans_eq hrhs

private lemma strongConcaveOn_euclidean_sum {K : Type*} [Fintype K]
    {S : Set (EuclideanSpace ℝ K)} (hS : Convex ℝ S) {s : K → Set ℝ}
    (hs : ∀ x ∈ S, ∀ k, x k ∈ s k) {f : K → ℝ → ℝ} {m : K → ℝ} {μ : ℝ}
    (hμ : ∀ k, μ ≤ m k) (hf : ∀ k, StrongConcaveOn (s k) (m k) (f k)) :
    StrongConcaveOn S μ (fun x : EuclideanSpace ℝ K ↦ ∑ k, f k (x k)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsum :
      ∑ k : K, (a * f k (x k) + b * f k (y k) + a * b * (μ / 2 * (x k - y k) ^ 2)) ≤
        ∑ k : K, f k (a * x k + b * y k) :=
    Finset.sum_le_sum fun k _ ↦ by
      simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using
        ((hf k).mono (hμ k)).2 (hs x hx k) (hs y hy k) ha hb hab
  have hlhs :
      (∑ k : K, (a * f k (x k) + b * f k (y k) + a * b * (μ / 2 * (x k - y k) ^ 2))) =
        a • (∑ k, f k (x k)) + b • (∑ k, f k (y k)) + a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq (x - y)]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hlhs.symm.trans_le hsum

private lemma convex_euclidean_box {K : Type*} (a b : K → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ K | ∀ k, x k ∈ Icc (a k) (b k)} :=
  fun _ hx _ hy _ _ hu hv huv k ↦ (convex_Icc (a k) (b k)) (hx k) (hy k) hu hv huv

/-- Uniform strong concavity of `p ↦ totalSubchannelRate C w p` on the Euclidean power box
`{p | ∀ k, p k ∈ [0, P_{\max}]}` whenever `∀ k, w k ≤ W k`. -/
theorem strongConcaveOn_totalSubchannelRate_box_p {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {w W : K → ℝ} (hw : ∀ k, w k ≤ W k) :
    StrongConcaveOn {p : EuclideanSpace ℝ K | ∀ k, p k ∈ Icc 0 C.Pmax}
      (totalStrongConcaveModulus C W)
      (fun p ↦ totalSubchannelRate C w (EuclideanSpace.equiv K ℝ p)) := by
  simpa [totalSubchannelRate_def] using
    strongConcaveOn_euclidean_sum (convex_euclidean_box (fun _ ↦ 0) (fun _ ↦ C.Pmax))
      (fun p hp k ↦ hp k) (totalStrongConcaveModulus_le C W)
      (fun k ↦ strongConcaveOn_subchannelRate_p C k (hw k))

/-- Convexity and uniform strong concavity of `p ↦ totalSubchannelRate C w p` on the exact
Euclidean feasible set of subproblem (P3). -/
theorem strongConcaveOn_totalSubchannelRate_subproblemP3 {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {w W : K → ℝ} (hw : ∀ k, w k ≤ W k) :
    StrongConcaveOn
      {p : EuclideanSpace ℝ K |
        (∑ k, p k ≤ C.Pmax) ∧ (∀ k, 0 ≤ p k) ∧
          (∀ k, subchannelRate C k (w k) (p k) ≤ C.E k)}
      (totalStrongConcaveModulus C W)
      (fun p ↦ totalSubchannelRate C w (EuclideanSpace.equiv K ℝ p)) := by
  have hconv : Convex ℝ {p : EuclideanSpace ℝ K |
      (∑ k, p k ≤ C.Pmax) ∧ (∀ k, 0 ≤ p k) ∧
        (∀ k, subchannelRate C k (w k) (p k) ≤ C.E k)} := by
    rintro x ⟨hx_sum, hx_nn, hx_oce⟩ y ⟨hy_sum, hy_nn, hy_oce⟩ a b ha hb hab
    refine ⟨?_,
      fun k ↦ add_nonneg (mul_nonneg ha (hx_nn k)) (mul_nonneg hb (hy_nn k)),
      fun k ↦ ?_⟩
    · calc
        ∑ k, (a • x + b • y) k = a * ∑ k, x k + b * ∑ k, y k := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ a * C.Pmax + b * C.Pmax :=
          add_le_add (mul_le_mul_of_nonneg_left hx_sum ha) (mul_le_mul_of_nonneg_left hy_sum hb)
        _ = C.Pmax := by linear_combination C.Pmax * hab
    · have hcomb_nn : 0 ≤ a * x k + b * y k :=
        add_nonneg (mul_nonneg ha (hx_nn k)) (mul_nonneg hb (hy_nn k))
      have hmax_nn : 0 ≤ max (x k) (y k) := (hx_nn k).trans (le_max_left _ _)
      have hcomb_le : a * x k + b * y k ≤ max (x k) (y k) := by
        calc
          a * x k + b * y k ≤ a * max (x k) (y k) + b * max (x k) (y k) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          _ = max (x k) (y k) := by linear_combination max (x k) (y k) * hab
      have hmax_oce : subchannelRate C k (w k) (max (x k) (y k)) ≤ C.E k := by
        rcases max_choice (x k) (y k) with hxy | hxy <;> rw [hxy]
        · exact hx_oce k
        · exact hy_oce k
      exact ((strictMonoOn_subchannelRate_p C k (w k)).monotoneOn
        hcomb_nn hmax_nn hcomb_le).trans hmax_oce
  have hsub : ∀ p : EuclideanSpace ℝ K,
      (∑ k, p k ≤ C.Pmax) ∧ (∀ k, 0 ≤ p k) ∧
          (∀ k, subchannelRate C k (w k) (p k) ≤ C.E k) →
        ∀ k, p k ∈ Icc 0 C.Pmax := by
    rintro p ⟨hsum, hnn, _⟩ k
    exact ⟨hnn k, (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)).trans hsum⟩
  simpa [totalSubchannelRate_def] using
    strongConcaveOn_euclidean_sum hconv hsub (totalStrongConcaveModulus_le C W)
      (fun k ↦ strongConcaveOn_subchannelRate_p C k (hw k))

/-- Uniform strong convexity of `w ↦ totalSubchannelRate C w p` on the Euclidean auxiliary box
`{w | ∀ k, w k ∈ [0, W k]}` whenever `∀ k, 0 ≤ p k`. -/
theorem strongConvexOn_totalSubchannelRate_box_w {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (W : K → ℝ) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) :
    StrongConvexOn {w : EuclideanSpace ℝ K | ∀ k, w k ∈ Icc 0 (W k)}
      (totalStrongConvexModulus C W)
      (fun w ↦ totalSubchannelRate C (EuclideanSpace.equiv K ℝ w) p) := by
  simpa [totalSubchannelRate_def] using
    strongConvexOn_euclidean_sum (convex_euclidean_box (fun _ ↦ 0) W)
      (fun w hw k ↦ hw k) (totalStrongConvexModulus_le C W)
      (fun k ↦ strongConvexOn_subchannelRate_w C k (W k) (hp k))

/-- Joint strong concavity in `p` and strong convexity in `w` of `totalSubchannelRate` on the
compact feasible bounding boxes `[0, auxUpperBound C k]` and `[0, P_{\max}]` enclosing all
feasible points of problem (P2). -/
theorem proposition1_strongConcave_strongConvex_on_feasibleBox {K : Type*} [Fintype K]
    [Nonempty K] (C : SwarmDownlink K) {w₀ p₀ : K → ℝ} (hfeas : IsFeasibleP2 C w₀ p₀) :
    StrongConcaveOn {p : EuclideanSpace ℝ K | ∀ k, p k ∈ Icc 0 C.Pmax}
        (totalStrongConcaveModulus C (auxUpperBound C))
        (fun p ↦ totalSubchannelRate C w₀ (EuclideanSpace.equiv K ℝ p)) ∧
      StrongConvexOn {w : EuclideanSpace ℝ K | ∀ k, w k ∈ Icc 0 (auxUpperBound C k)}
        (totalStrongConvexModulus C (auxUpperBound C))
        (fun w ↦ totalSubchannelRate C (EuclideanSpace.equiv K ℝ w) p₀) :=
  ⟨strongConcaveOn_totalSubchannelRate_box_p C fun k ↦ (lemma1_aux_finite_bounds hfeas k).2,
    strongConvexOn_totalSubchannelRate_box_w C (auxUpperBound C)
      fun k ↦ (isFeasibleP2_power_bounds hfeas k).1⟩

/-- Coordinatewise decoupling equivalence for subproblem (P4): a nonnegative vector `w*` minimizes
`w ↦ totalSubchannelRate C w p` over `{w | ∀ k, 0 ≤ w k}` if and only if each coordinate `w* k`
minimizes `wk ↦ subchannelRate C k wk (p k)` over `[0, +∞)`. -/
theorem isMinOn_totalSubchannelRate_w_iff_coord {K : Type*} [Fintype K]
    (C : SwarmDownlink K) (p : K → ℝ) {wstar : K → ℝ} (hwstar : ∀ k, 0 ≤ wstar k) :
    IsMinOn (fun w ↦ totalSubchannelRate C w p) {w : K → ℝ | ∀ k, 0 ≤ w k} wstar ↔
      ∀ k, IsMinOn (fun wk ↦ subchannelRate C k wk (p k)) (Ici 0) (wstar k) := by
  classical
  constructor
  · intro hmin k wk hwk
    change subchannelRate C k (wstar k) (p k) ≤ subchannelRate C k wk (p k)
    let w' : K → ℝ := Function.update wstar k wk
    have hw'_nonneg : ∀ j, 0 ≤ w' j := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa [w'] using hwk
      · simpa [w', hjk] using hwstar j
    have hle : totalSubchannelRate C wstar p ≤ totalSubchannelRate C w' p := hmin hw'_nonneg
    rw [totalSubchannelRate_def, totalSubchannelRate_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hle
    have hrest : ∑ j ∈ Finset.univ.erase k, subchannelRate C j (w' j) (p j) =
        ∑ j ∈ Finset.univ.erase k, subchannelRate C j (wstar j) (p j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [w', Finset.ne_of_mem_erase hj]
    have hwk_eq : w' k = wk := Function.update_self k wk wstar
    rw [hrest, hwk_eq] at hle
    linarith
  · intro hcoord w hw
    change totalSubchannelRate C wstar p ≤ totalSubchannelRate C w p
    rw [totalSubchannelRate_def, totalSubchannelRate_def]
    exact Finset.sum_le_sum fun k _ ↦ hcoord k (hw k)

/-- Automatic retention of the OCE constraints when omitting them in subproblem (P4): if `p`
satisfies `∀ k, subchannelRate C k (w₀ k) (p k) ≤ E_k` for some nonnegative `w₀`, then any
coordinatewise minimizer `w*` of `subchannelRate C k · (p k)` on `[0, +∞)` automatically
satisfies `∀ k, subchannelRate C k (w* k) (p k) ≤ E_k`. -/
theorem oce_preserved_of_coord_min_w {K : Type*} (C : SwarmDownlink K) {w₀ wstar p : K → ℝ}
    (hw₀ : ∀ k, 0 ≤ w₀ k) (hoce : ∀ k, subchannelRate C k (w₀ k) (p k) ≤ C.E k)
    (hmin : ∀ k, IsMinOn (fun wk ↦ subchannelRate C k wk (p k)) (Ici 0) (wstar k)) :
    ∀ k, subchannelRate C k (wstar k) (p k) ≤ C.E k := fun k ↦
  (hmin k (hw₀ k)).trans (hoce k)

/-- Full feasibility retention for problem (P2): if `(w₀, p)` is feasible for (P2) and `w*` with
`∀ k, 0 ≤ w* k` minimizes `totalSubchannelRate C · p` over `{w | ∀ k, 0 ≤ w k}` (subproblem
(P4) without the OCE constraint), then `(w*, p)` remains feasible for (P2). -/
theorem isFeasibleP2_of_isMinOn_totalSubchannelRate_w {K : Type*} [Fintype K]
    (C : SwarmDownlink K) {w₀ wstar p : K → ℝ} (hfeas : IsFeasibleP2 C w₀ p)
    (hwstar : ∀ k, 0 ≤ wstar k)
    (hmin : IsMinOn (fun w ↦ totalSubchannelRate C w p) {w : K → ℝ | ∀ k, 0 ≤ w k} wstar) :
    IsFeasibleP2 C wstar p := by
  have hcoord := (isMinOn_totalSubchannelRate_w_iff_coord C p hwstar).mp hmin
  rw [isFeasibleP2_iff] at hfeas ⊢
  exact ⟨oce_preserved_of_coord_min_w C hfeas.2.2.2 hfeas.1 hcoord,
    hfeas.2.1, hfeas.2.2.1, hwstar⟩

end StrongConcavityAndConvexity

end Papers.arxiv_2609_39776
