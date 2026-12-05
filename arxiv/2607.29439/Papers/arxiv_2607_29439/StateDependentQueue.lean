module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Daniel Stiebel, "When does
   admission control reduce congestion? A stochastic ordering approach", arXiv:2607.29439,
   https://arxiv.org/abs/2607.29439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29439.JoiningIndependence
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Basic
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# FCFS State-Dependent Impatient Queues and Eq. (5) Stability

Formalization of Section 5.3 Definition 4 (`fcfsPreArrivalQueueLength`, `ennrealImpatientJoinRule`,
`poissonArrivalLaw`, `StateDepImpatientQueue`, `homogImpatientBaselineModel`) and the expected
busy-period finiteness criterion in Equation (5) (`exists_linear_bound_lintegral_hitZero_of_drift`,
`lintegral_hitZero_homogImpatient_lt_top_of_drift`) for `arXiv:2607.29439` under standard Lean
axioms.

## Main declarations

- `fcfsPreArrivalQueueLength`, `measurable_fcfsPreArrivalQueueLength`,
  `fcfsPreArrivalQueueLength_truncateBefore_workloadPath`, `ennrealImpatientJoinRule`,
  `measurable_uncurry_ennrealImpatientJoinRule`, `poissonArrivalLaw`, `StateDepImpatientQueue`,
  `StateDepImpatientQueue.toControlledModel`, `homogImpatientBaselineModel`,
  `StateDepImpatientQueue.hasSameArrivalLaw`, `isTypeIndepKernel_const`,
  `tendsto_measure_Ioi_atTop_singleton_top`, `integral_max_sub_nnrealExpMeasure`,
  `exists_linear_bound_lintegral_hitZero_of_drift`,
  `lintegral_hitZero_homogImpatient_lt_top_of_drift`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439`):
- Section 5.3 Definition 4 (, `SyS.tex`, lines 1372–1406, 1415):
  `fcfsPreArrivalQueueLength`, `ennrealImpatientJoinRule`, `poissonArrivalLaw`,
  `StateDepImpatientQueue`, `homogImpatientBaselineModel`,
  `StateDepImpatientQueue.hasSameArrivalLaw`.
- Section 5.3 Equation (5) (, `SyS.tex`, lines 1408–1417):
  `tendsto_measure_Ioi_atTop_singleton_top`, `exists_linear_bound_lintegral_hitZero_of_drift`,
  `lintegral_hitZero_homogImpatient_lt_top_of_drift`.

## Formalization Notes

None in this module (see `Papers/arxiv_2607_29439/JoiningIndependence.lean` for Remark 3).
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Part 1: FCFS Pre-Arrival Queue Length (`SyS.tex`, Definition 4, lines 1372–1404) -/

/-- Exact FCFS pre-arrival queue length at the `n`-th arrival epoch computed from the initial
service requirement `x`, arrival sequence `τ`, and truncated workload path `w`: counts the initial
customer iff `(τ n : ℝ) < x`, plus every earlier joining customer `j < n` (`0 < w(τ_j) - w(τ_j-)`)
whose FCFS departure time `(τ j : ℝ) + w (τ j)` exceeds `(τ n : ℝ)`. -/
noncomputable def fcfsPreArrivalQueueLength (x : ℝ) (τ : ℕ → ℝ≥0)
    (w : SkorokhodSpace ℝ) (n : ℕ) : ℕ :=
  @ite ℕ ((τ n : ℝ) < x) (Classical.propDecidable _) 1 0 +
    (@Finset.filter ℕ (fun j ↦
      0 < recoverJumpFromTruncated τ w j ∧ (τ n : ℝ) < (τ j : ℝ) + w (τ j))
      (Classical.decPred _) (Finset.range n)).card

theorem fcfsPreArrivalQueueLength_def (x : ℝ) :
    fcfsPreArrivalQueueLength x = fun τ w n ↦
      @ite ℕ ((τ n : ℝ) < x) (Classical.propDecidable _) 1 0 +
        (@Finset.filter ℕ (fun j ↦
          0 < recoverJumpFromTruncated τ w j ∧ (τ n : ℝ) < (τ j : ℝ) + w (τ j))
          (Classical.decPred _) (Finset.range n)).card := by rfl

@[simp, grind =] theorem fcfsPreArrivalQueueLength_apply (x : ℝ) (τ : ℕ → ℝ≥0)
    (w : SkorokhodSpace ℝ) (n : ℕ) :
    fcfsPreArrivalQueueLength x τ w n =
      @ite ℕ ((τ n : ℝ) < x) (Classical.propDecidable _) 1 0 +
        (@Finset.filter ℕ (fun j ↦
          0 < recoverJumpFromTruncated τ w j ∧ (τ n : ℝ) < (τ j : ℝ) + w (τ j))
          (Classical.decPred _) (Finset.range n)).card := by rfl

/-- Joint Borel measurability of `fcfsPreArrivalQueueLength x · · n` on
`(ℕ → ℝ≥0) × SkorokhodSpace ℝ`. -/
@[fun_prop] theorem measurable_fcfsPreArrivalQueueLength (x : ℝ) (n : ℕ) :
    Measurable (fun p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ ↦
      fcfsPreArrivalQueueLength x p.1 p.2 n) := by
  classical
  let hτ : ∀ k, Measurable (fun p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ ↦ (p.1 k : ℝ)) := fun k ↦
    NNReal.continuous_coe.measurable.comp ((measurable_pi_apply k).comp measurable_fst)
  rw [show (fun p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ ↦ fcfsPreArrivalQueueLength x p.1 p.2 n) =
      fun p ↦ (if (p.1 n : ℝ) < x then 1 else 0) + ∑ j ∈ Finset.range n,
        if 0 < recoverJumpFromTruncated p.1 p.2 j ∧ (p.1 n : ℝ) < (p.1 j : ℝ) + p.2 (p.1 j)
        then 1 else 0 from by ext p; simp [Finset.sum_boole]]
  refine (Measurable.ite (measurableSet_lt (hτ n) measurable_const)
    measurable_const measurable_const).add (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hev : Measurable (fun p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ ↦ p.2 (p.1 j)) :=
    SkorokhodSpace.measurable_uncurry_eval.comp
      (Measurable.prodMk ((measurable_pi_apply j).comp measurable_fst) measurable_snd)
  exact Measurable.ite
    ((measurableSet_lt measurable_const (measurable_recoverJumpFromTruncated j)).inter
      (measurableSet_lt (hτ n) ((hτ j).add hev)))
    measurable_const measurable_const

/-- Exact equivalence between `fcfsPreArrivalQueueLength` evaluated on the truncated workload path
`truncateBefore (τ n) (workloadPath x τ u)` and the direct FCFS count computed from `(x, τ, u)`. -/
theorem fcfsPreArrivalQueueLength_truncateBefore_workloadPath {x : ℝ} (hx : 0 ≤ x)
    {τ : ℕ → ℝ≥0} (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (n : ℕ) :
    fcfsPreArrivalQueueLength x τ (truncateBefore (τ n) (workloadPath x τ u)) n =
      @ite ℕ ((τ n : ℝ) < x) (Classical.propDecidable _) 1 0 +
        (@Finset.filter ℕ (fun j ↦
          0 < u j ∧ (τ n : ℝ) < (τ j : ℝ) + postJumpWorkload x τ u j)
          (Classical.decPred _) (Finset.range n)).card := by
  classical
  rw [fcfsPreArrivalQueueLength_apply]; congr 2; ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hjn ↦ ?_
  rw [recoverJumpFromTruncated_apply, truncateBefore_workloadPath_jump_at_arrival hx hτ hu hjn,
    truncateBefore_apply_of_lt _ (hτ.strictMono hjn), workloadPath_at_arrival hx hτ hu j]

/-! ### Part 2: Impatient Joining on `[0, ∞]`, Poisson Arrivals, and `StateDepImpatientQueue` -/

/-- Impatient customer joining rule `Φ(y, w) = decide ((w : ℝ≥0∞) ≤ y)` for patience threshold
`y ∈ [0, ∞]` (`ℝ≥0∞`, supporting infinite-patience atoms `H {⊤} > 0` as in `SyS.tex`, line 1373).
-/
noncomputable def ennrealImpatientJoinRule (y : ℝ≥0∞) (w : ℝ≥0) : Bool :=
  decide ((w : ℝ≥0∞) ≤ y)

theorem ennrealImpatientJoinRule_def :
    ennrealImpatientJoinRule = fun (y : ℝ≥0∞) (w : ℝ≥0) ↦ decide ((w : ℝ≥0∞) ≤ y) := by rfl

@[simp, grind =] theorem ennrealImpatientJoinRule_apply (y : ℝ≥0∞) (w : ℝ≥0) :
    ennrealImpatientJoinRule y w = decide ((w : ℝ≥0∞) ≤ y) := by rfl

/-- Joint Borel measurability of `ennrealImpatientJoinRule` on `ℝ≥0∞ × ℝ≥0`. -/
@[fun_prop] theorem measurable_uncurry_ennrealImpatientJoinRule :
    Measurable (Function.uncurry ennrealImpatientJoinRule) := by
  classical
  have hset : MeasurableSet {p : ℝ≥0∞ × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ p.1} :=
    measurableSet_le (measurable_coe_nnreal_ennreal.comp measurable_snd) measurable_fst
  rw [show Function.uncurry ennrealImpatientJoinRule =
      {p : ℝ≥0∞ × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ p.1}.piecewise (fun _ ↦ true) (fun _ ↦ false) from by
    ext ⟨y, w⟩; by_cases h : (w : ℝ≥0∞) ≤ y <;> simp [Function.uncurry, h]]
  exact Measurable.piecewise hset measurable_const measurable_const

/-- Homogeneous Poisson arrival-epoch law on `ℕ → ℝ≥0` with rate `lam_h > 0`, defined as the
pushforward of `Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h` under
`Δ ↦ (fun n ↦ arrival (fun k ω ↦ ω k) (n + 1) Δ)`. -/
noncomputable def poissonArrivalLaw (lam_h : ℝ) : Measure (ℕ → ℝ≥0) :=
  (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure lam_h).map
    (fun (Δ : ℕ → ℝ≥0) n ↦ TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) (n + 1) Δ)

theorem poissonArrivalLaw_def (lam_h : ℝ) :
    poissonArrivalLaw lam_h =
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure lam_h).map
        (fun (Δ : ℕ → ℝ≥0) n ↦
          TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) (n + 1) Δ) := by rfl

theorem nnrealExpMeasure_singleton {r : ℝ} (c : ℝ≥0) :
    TauCeti.Probability.nnrealExpMeasure r {c} = 0 := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_apply measurable_real_toNNReal (MeasurableSet.singleton c)]
  by_cases hc : c = 0
  · subst hc
    rw [show Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) = Set.Iic (0 : ℝ) from by
      ext x; simp [Real.toNNReal_eq_zero]]
    simpa [Set.Iic] using ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r)
  · rw [show Real.toNNReal ⁻¹' ({c} : Set ℝ≥0) = ({(c : ℝ)} : Set ℝ) from by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Real.toNNReal_coe⟩
      by_cases hx : 0 ≤ x
      · exact ((congrArg NNReal.toReal h).symm.trans (Real.coe_toNNReal x hx)).symm
      · exact absurd ((Real.toNNReal_of_nonpos (le_of_not_ge hx)).symm.trans h) (Ne.symm hc),
      measure_singleton]

theorem isProbabilityMeasure_poissonArrivalLaw {lam_h : ℝ} (hlam : 0 < lam_h) :
    IsProbabilityMeasure (poissonArrivalLaw lam_h) := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  have hmeas : Measurable (fun (Δ : ℕ → ℝ≥0) n ↦
      TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) (n + 1) Δ) :=
    measurable_pi_iff.mpr fun n ↦
      TauCeti.Probability.measurable_arrival (fun k ↦ measurable_pi_apply k) (n + 1)
  rw [poissonArrivalLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

theorem ae_valid_poissonArrivalLaw {lam_h : ℝ} (hlam : 0 < lam_h) :
    ∀ᵐ τ ∂(poissonArrivalLaw lam_h), IsValidArrivalSeq τ := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  let μΔ : Measure (ℕ → ℝ≥0) :=
    Measure.infinitePi fun _ ↦ TauCeti.Probability.nnrealExpMeasure lam_h
  have hmeas : Measurable (fun (Δ : ℕ → ℝ≥0) n ↦
      TauCeti.Probability.arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) (n + 1) Δ) :=
    measurable_pi_iff.mpr fun n ↦
      TauCeti.Probability.measurable_arrival (fun k ↦ measurable_pi_apply k) (n + 1)
  rw [poissonArrivalLaw_def, ae_map_iff hmeas.aemeasurable measurableSet_isValidArrivalSeq]
  have hpos : ∀ᵐ Δ ∂μΔ, ∀ k, 0 < Δ k := ae_all_iff.mpr fun k ↦ by
    rw [ae_iff, show {Δ : ℕ → ℝ≥0 | ¬ 0 < Δ k} = (fun Δ : ℕ → ℝ≥0 ↦ Δ k) ⁻¹' {0} by ext Δ; simp,
      ← Measure.map_apply (measurable_pi_apply k) (MeasurableSet.singleton 0),
      Measure.infinitePi_map_eval, nnrealExpMeasure_singleton]
  have hzero : μΔ {Δ : ℕ → ℝ≥0 | Δ 0 = 0} < 1 := by
    rw [show {Δ : ℕ → ℝ≥0 | Δ 0 = 0} = (fun Δ : ℕ → ℝ≥0 ↦ Δ 0) ⁻¹' {0} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton 0),
      Measure.infinitePi_map_eval, nnrealExpMeasure_singleton]; exact zero_lt_one
  have htend := TauCeti.Probability.ae_tendsto_arrival_atTop
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun n ↦ Measure.identDistrib_eval_infinitePi _ n 0) hzero
  filter_upwards [hpos, htend] with Δ hΔ htop
  rw [isValidArrivalSeq_iff]
  refine ⟨fun n ↦ ?_, TauCeti.Probability.strictMono_arrival_succ
    (T := fun k (u : ℕ → ℝ≥0) ↦ u k) (ω := Δ) fun n ↦ hΔ (n + 1),
    htop.comp (tendsto_add_atTop_nat 1)⟩
  rw [TauCeti.Probability.arrival_def]
  exact Finset.sum_pos' (fun _ _ ↦ zero_le) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), hΔ 0⟩

/-- Canonical `BaselineModel` type for the homogeneous rate-`lam_h` `M/G/1+H` queue starting with
initial workload `x > 0`. -/
noncomputable def homogImpatientBaselineModel (lam_h : ℝ) (hlam : 0 < lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (H : Measure ℝ≥0∞) [IsProbabilityMeasure H] {x : ℝ} (hx : 0 < x) :
    BaselineModel ((ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ)) ℝ≥0∞ H
      (ProbabilityTheory.Kernel.const ℝ≥0∞ G) ennrealImpatientJoinRule x :=
  have : IsProbabilityMeasure (poissonArrivalLaw lam_h) :=
    isProbabilityMeasure_poissonArrivalLaw hlam
  BaselineModel.canonicalOfArrivalLaw (poissonArrivalLaw lam_h) hx (fun _ ↦ hG_pos)
    measurable_uncurry_ennrealImpatientJoinRule (ae_valid_poissonArrivalLaw hlam)

/-- Section 5.3 Definition 4 (`SyS.tex`, lines 1372–1406, 1415): state-dependent (and optionally
time-varying) `M_{ℓ,w}/G/1+H` queue constructed via Lewis–Shedler thinning of a rate-`lam_h`
homogeneous Poisson process, given initial post-first-join service `x > 0` and Borel arrival-rate
function `lam t ℓ w ∈ [0, lam_h]`. -/
structure StateDepImpatientQueue where
  /-- Uniform rate upper bound $\lambda_h > 0$. -/
  lam_h : ℝ
  hlam_pos : 0 < lam_h
  /-- State- and time-dependent arrival rate $\lambda_{\ell,w}(t) \in [0, \lambda_h]$. -/
  lam : ℝ≥0 → ℕ → ℝ≥0 → ℝ
  hlam_meas : Measurable (fun p : ℝ≥0 × ℕ × ℝ≥0 ↦ lam p.1 p.2.1 p.2.2)
  hlam_bounds : ∀ t l w, 0 ≤ lam t l w ∧ lam t l w ≤ lam_h
  /-- Positive service-time distribution $G$ on $(0, \infty)$. -/
  G : Measure ℝ
  hG_prob : IsProbabilityMeasure G
  hG_pos : G (Set.Iic 0) = 0
  /-- Patience distribution $H$ on $[0, \infty]$ (`ℝ≥0∞`). -/
  H : Measure ℝ≥0∞
  hH_prob : IsProbabilityMeasure H
  /-- Post-first-join initial service requirement $x > 0$. -/
  x : ℝ
  hx : 0 < x

namespace StateDepImpatientQueue

/-- Time-homogeneous constructor for `StateDepImpatientQueue` (`SyS.tex`, lines 1372–1405). -/
def ofHomogRate (lam_h : ℝ) (hlam_pos : 0 < lam_h) (lam : ℕ → ℝ≥0 → ℝ)
    (hlam_meas : Measurable (fun p : ℕ × ℝ≥0 ↦ lam p.1 p.2))
    (hlam_bounds : ∀ l w, 0 ≤ lam l w ∧ lam l w ≤ lam_h)
    (G : Measure ℝ) [hG_prob : IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (H : Measure ℝ≥0∞) [hH_prob : IsProbabilityMeasure H] (x : ℝ) (hx : 0 < x) :
    StateDepImpatientQueue where
  lam_h := lam_h; hlam_pos := hlam_pos; lam := fun _ l w ↦ lam l w
  hlam_meas := hlam_meas.comp measurable_snd; hlam_bounds := fun _ l w ↦ hlam_bounds l w
  G := G; hG_prob := hG_prob; hG_pos := hG_pos; H := H; hH_prob := hH_prob; x := x; hx := hx

theorem ofHomogRate_def (lam_h : ℝ) (hlam_pos : 0 < lam_h) (lam : ℕ → ℝ≥0 → ℝ)
    (hlam_meas : Measurable (fun p : ℕ × ℝ≥0 ↦ lam p.1 p.2))
    (hlam_bounds : ∀ l w, 0 ≤ lam l w ∧ lam l w ≤ lam_h) (G : Measure ℝ)
    [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0) (H : Measure ℝ≥0∞)
    [IsProbabilityMeasure H] (x : ℝ) (hx : 0 < x) :
    ofHomogRate lam_h hlam_pos lam hlam_meas hlam_bounds G hG_pos H x hx =
      ⟨lam_h, hlam_pos, (fun _ l w ↦ lam l w), hlam_meas.comp measurable_snd,
        (fun _ l w ↦ hlam_bounds l w), G, inferInstance, hG_pos, H, inferInstance, x, hx⟩ := by
  rfl

/-- Thinning admission policy function `g n (τ, wTrunc, z)` retaining arrival `n` iff
`z ≤ lam (τ n) (fcfsPreArrivalQueueLength x τ wTrunc n) (wTrunc.leftLim (τ n)).toNNReal / lam_h`.
-/
noncomputable def policyFun (Q : StateDepImpatientQueue) (n : ℕ)
    (p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) : Bool :=
  decide (p.2.2 ≤ Q.lam (p.1 n) (fcfsPreArrivalQueueLength Q.x p.1 p.2.1 n)
    (Real.toNNReal (p.2.1.leftLim (p.1 n))) / Q.lam_h)

@[fun_prop] theorem measurable_policyFun (Q : StateDepImpatientQueue) (n : ℕ) :
    Measurable (Q.policyFun n) := by
  classical
  let τn : (ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ → ℝ≥0 := fun p ↦ p.1 n
  let ℓn : (ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ → ℕ := fun p ↦ fcfsPreArrivalQueueLength Q.x p.1 p.2.1 n
  let wn : (ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ → ℝ≥0 := fun p ↦ Real.toNNReal (p.2.1.leftLim (p.1 n))
  have hτn : Measurable τn := (measurable_pi_apply n).comp measurable_fst
  have hℓn : Measurable ℓn := (measurable_fcfsPreArrivalQueueLength Q.x n).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hwn : Measurable wn := measurable_real_toNNReal.comp
    (measurable_uncurry_leftLim.comp (hτn.prodMk (measurable_fst.comp measurable_snd)))
  have hset : MeasurableSet {p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ |
      p.2.2 ≤ Q.lam (τn p) (ℓn p) (wn p) / Q.lam_h} :=
    measurableSet_le (measurable_snd.comp measurable_snd)
      ((Q.hlam_meas.comp (hτn.prodMk (hℓn.prodMk hwn))).div measurable_const)
  rw [show Q.policyFun n = {p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ |
      p.2.2 ≤ Q.lam (τn p) (ℓn p) (wn p) / Q.lam_h}.piecewise (fun _ ↦ true) (fun _ ↦ false)
      from by
    ext p; change decide (p.2.2 ≤ Q.lam (τn p) (ℓn p) (wn p) / Q.lam_h) = _
    by_cases h : p.2.2 ≤ Q.lam (τn p) (ℓn p) (wn p) / Q.lam_h <;> simp [Set.piecewise, h]]
  exact Measurable.piecewise hset measurable_const measurable_const

/-- Canonical `ControlledModel` realization of `Q : StateDepImpatientQueue`. -/
noncomputable def toControlledModel (Q : StateDepImpatientQueue) :
    ControlledModel ((ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) × (ℕ → ℝ)) ℝ≥0∞ Q.H
      (ProbabilityTheory.Kernel.const ℝ≥0∞ Q.G) ennrealImpatientJoinRule Q.x :=
  have := isProbabilityMeasure_poissonArrivalLaw Q.hlam_pos; have := Q.hH_prob; have := Q.hG_prob
  ControlledModel.canonicalOfPolicy (poissonArrivalLaw Q.lam_h) Q.hx (fun _ ↦ Q.hG_pos)
    measurable_uncurry_ennrealImpatientJoinRule Q.policyFun Q.measurable_policyFun
    (ae_valid_poissonArrivalLaw Q.hlam_pos)

/-- Homogeneous baseline `M/G/1+H` model corresponding to `Q : StateDepImpatientQueue`. -/
noncomputable def toBaselineModel (Q : StateDepImpatientQueue) :
    BaselineModel ((ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ)) ℝ≥0∞ Q.H
      (ProbabilityTheory.Kernel.const ℝ≥0∞ Q.G) ennrealImpatientJoinRule Q.x :=
  have := Q.hH_prob; have := Q.hG_prob
  homogImpatientBaselineModel Q.lam_h Q.hlam_pos Q.G Q.hG_pos Q.H Q.hx

theorem toBaselineModel_def (Q : StateDepImpatientQueue) :
    have := Q.hH_prob; have := Q.hG_prob
    Q.toBaselineModel = homogImpatientBaselineModel Q.lam_h Q.hlam_pos Q.G Q.hG_pos Q.H Q.hx := by
  rfl

theorem hasSameArrivalLaw (Q : StateDepImpatientQueue) :
    HasSameArrivalLaw Q.toBaselineModel Q.toControlledModel := by
  have := isProbabilityMeasure_poissonArrivalLaw Q.hlam_pos; have := Q.hH_prob; have := Q.hG_prob
  exact hasSameArrivalLaw_canonicalOfArrivalLaw_canonicalOfPolicy _ Q.hx (fun _ ↦ Q.hG_pos)
    measurable_uncurry_ennrealImpatientJoinRule Q.policyFun Q.measurable_policyFun
    (ae_valid_poissonArrivalLaw Q.hlam_pos)

end StateDepImpatientQueue

/-- Any constant service kernel `Kernel.const YType G` satisfies Property **(P2)**. -/
theorem isTypeIndepKernel_const {YType : Type*} [MeasurableSpace YType] (G : Measure ℝ) :
    IsTypeIndepKernel (ProbabilityTheory.Kernel.const YType G) :=
  isTypeIndepKernel_iff.mpr ⟨G, fun _ ↦ rfl⟩

/-! ### Part 3: Proof of Equation (5) — Expected Busy-Period Finiteness under Drift `< 1` -/

/-- Exact correspondence between the tail limit $\lim_{y \uparrow \infty} [1 - H(y)]$ in
eq. (5) (`SyS.tex`, line 1411) and $H(\{\infty\})$ on $\mathbb{R}_{\ge 0}^\infty$:
`Tendsto (fun y : ℝ≥0 ↦ H (Set.Ioi (y : ℝ≥0∞))) atTop (𝓝 (H {⊤}))`. -/
theorem tendsto_measure_Ioi_atTop_singleton_top (H : Measure ℝ≥0∞) [IsProbabilityMeasure H] :
    Tendsto (fun y : ℝ≥0 ↦ H (Set.Ioi (y : ℝ≥0∞))) atTop (𝓝 (H {⊤})) := by
  have hA_inter : (⋂ n : ℕ, Set.Ioi (n : ℝ≥0∞)) = ({⊤} : Set ℝ≥0∞) := by
    ext x; simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx n ↦ hx ▸ ENNReal.natCast_lt_top n⟩
    cases x with
    | top => rfl
    | coe r =>
      rcases exists_nat_gt (r : ℝ) with ⟨N, hN⟩
      exact absurd (lt_trans (by exact_mod_cast hx N) hN) (lt_irrefl _)
  have hnat : Tendsto (fun n : ℕ ↦ H (Set.Ioi (n : ℝ≥0∞))) atTop (𝓝 (H {⊤})) := by
    simpa only [hA_inter, Function.comp_def] using tendsto_measure_iInter_atTop (μ := H)
      (fun n ↦ measurableSet_Ioi.nullMeasurableSet)
      (fun m n hmn x hx ↦ lt_of_le_of_lt (Nat.cast_le.mpr hmn) (Set.mem_Ioi.mp hx))
      ⟨0, measure_ne_top H _⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ Filter.Eventually.of_forall fun y ↦ ha.trans_le
    (measure_mono fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ENNReal.coe_lt_top), fun b hb ↦ ?_⟩
  rcases ((tendsto_order.mp hnat).2 b hb).exists with ⟨N, hN⟩
  exact eventually_atTop.mpr ⟨(N : ℝ≥0), fun y hy ↦ (measure_mono fun x hx ↦
    lt_of_le_of_lt (by exact_mod_cast hy) (Set.mem_Ioi.mp hx)).trans_lt hN⟩

/-- Closed-form truncated-waiting expectation under rate-`lam_h` exponential inter-arrivals:
`∫ u : ℝ≥0, max (z - (u : ℝ)) 0 ∂(nnrealExpMeasure lam_h) = z - (1 - Real.exp (-lam_h * z)) / lam_h`
for all `z ≥ 0` and `lam_h > 0`. -/
theorem integral_max_sub_nnrealExpMeasure {lam_h : ℝ} (hlam : 0 < lam_h) {z : ℝ} (hz : 0 ≤ z) :
    ∫ u : ℝ≥0, max (z - (u : ℝ)) 0 ∂(TauCeti.Probability.nnrealExpMeasure lam_h) =
      z - (1 - Real.exp (-lam_h * z)) / lam_h := by
  have hmeas_g : Measurable (fun u : ℝ≥0 ↦ max (z - (u : ℝ)) 0) :=
    (measurable_const.sub NNReal.continuous_coe.measurable).max measurable_const
  have htoR : (fun x : ℝ ↦ max (z - (x.toNNReal : ℝ)) 0) =ᵐ[ProbabilityTheory.expMeasure lam_h]
      fun x ↦ max (z - x) 0 := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam_h] with x hx
    rw [Real.coe_toNNReal x hx.le]
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable hmeas_g.aestronglyMeasurable,
    integral_congr_ae htoR, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
  have hf_zero : Set.EqOn (fun x ↦ (lam_h * Real.exp (-(lam_h * x))) • max (z - x) 0) 0
      (Set.Ioi z) := fun x (hx : z < x) ↦ by simp [max_eq_right (sub_nonpos.mpr hx.le)]
  have hf_eq : Set.EqOn (fun x ↦ (lam_h * Real.exp (-(lam_h * x))) • max (z - x) 0)
      (fun x ↦ (lam_h * z - lam_h * x) * Real.exp (-(lam_h * x))) (Set.Ioc 0 z) :=
    fun x ⟨_, hxz⟩ ↦ by simp only [smul_eq_mul, max_eq_left (sub_nonneg.mpr hxz)]; ring
  have hsplit_union : Set.Ioi (0 : ℝ) = Set.Ioc 0 z ∪ Set.Ioi z := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hx ↦ (le_or_gt x z).imp (fun hxz ↦ ⟨hx, hxz⟩) id,
      fun h ↦ h.elim And.left fun hzx ↦ hz.trans_lt hzx⟩
  rw [show (∫ x in Set.Ioi (0 : ℝ), (lam_h * Real.exp (-(lam_h * x))) • max (z - x) 0) =
      ∫ x in (0 : ℝ)..z, (lam_h * z - lam_h * x) * Real.exp (-(lam_h * x)) from by
    rw [intervalIntegral.integral_of_le hz, hsplit_union,
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
        not_le_of_gt (Set.mem_Ioi.mp h2) (Set.mem_Ioc.mp h1).2) measurableSet_Ioi
        (((by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self)
        ((integrableOn_congr_fun hf_zero measurableSet_Ioi).mpr integrableOn_zero),
      setIntegral_congr_fun measurableSet_Ioi hf_zero,
      show (∫ x in Set.Ioi z, (0 : ℝ → ℝ) x) = 0 from integral_zero _ _, add_zero,
      setIntegral_congr_fun measurableSet_Ioc hf_eq]]
  let F : ℝ → ℝ := fun x ↦ (x - z + 1 / lam_h) * Real.exp (-(lam_h * x))
  have hderiv : ∀ x ∈ Set.uIcc 0 z,
      HasDerivAt F ((lam_h * z - lam_h * x) * Real.exp (-(lam_h * x))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - z + 1 / lam_h) 1 x :=
      ((hasDerivAt_id x).sub_const z).add_const (1 / lam_h)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam_h * x)))
        (Real.exp (-(lam_h * x)) * (-lam_h)) x :=
      (((hasDerivAt_id x).const_mul lam_h).neg.congr_deriv (by simp)).exp
    convert h1.mul h2 using 1; field_simp [hlam.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 z)]
  simp only [F, sub_self, zero_add, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_sub]
  field_simp [hlam.ne']; ring

private lemma measurableSet_hitZero_prefix {Ω YType : Type*} [MeasurableSpace YType]
    (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (T : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → YType) (S : ℕ → Ω → ℝ) (n : ℕ) :
    let uRec : ℕ → Ω → ℝ := fun j ω ↦ recoverJumpFromTruncated (fun k ↦ T k ω)
      (truncateBefore (T n ω) (workloadPath x (fun k ↦ T k ω)
        (baselineJumpRec x Φ (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)))) j
    MeasurableSet[baselineServicePastSigma x Φ T Y S n]
      ({ω | IsValidArrivalSeq (fun k ↦ T k ω)} ∩
        {ω | (T n ω : ℝ≥0∞) ≤ zeroHitTime (workloadPath x (fun k ↦ T k ω)
          (padJumpPrefix n (fun j : Fin n ↦ uRec j.1 ω)))}) := by
  intro uRec; rw [baselineServicePastSigma_def]
  let : MeasurableSpace Ω := arrivalSigma T ⊔
    MeasurableSpace.comap (fun ω ↦ truncateBefore (T n ω) (workloadPath x (fun k ↦ T k ω)
      (baselineJumpRec x Φ (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)))) inferInstance ⊔
    (⨆ j : Fin (n + 1), MeasurableSpace.comap (Y j.1) inferInstance)
  have hT_pi : Measurable (fun ω k ↦ T k ω) := measurable_pi_iff.mpr fun k ↦
    (measurable_apply_arrivalSigma T k).mono (le_sup_left.trans le_sup_left) le_rfl
  have hwTrunc : Measurable (fun ω ↦ truncateBefore (T n ω) (workloadPath x (fun k ↦ T k ω)
      (baselineJumpRec x Φ (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)))) :=
    Measurable.of_comap_le (le_sup_right.trans le_sup_left)
  have huPad : Measurable (fun ω ↦ padJumpPrefix n (fun j : Fin n ↦ uRec j.1 ω)) :=
    (measurable_padJumpPrefix n).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_recoverJumpFromTruncated j.1).comp (hT_pi.prodMk hwTrunc))
  exact ((le_sup_left.trans le_sup_left : arrivalSigma T ≤ _) _
      (measurableSet_isValidArrivalSeq_arrivalSigma T)).inter
    (measurableSet_le (measurable_coe_nnreal_ennreal.comp
        ((measurable_apply_arrivalSigma T n).mono (le_sup_left.trans le_sup_left) le_rfl))
      ((measurable_zeroHitTime_workloadPath x).comp (hT_pi.prodMk huPad)))

private lemma lintegral_hitZero_le_add_sum {Ω YType : Type*} [MeasurableSpace Ω]
    [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ} {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) :
    ∫⁻ ω, B.hitZero ω ∂B.P ≤
      ENNReal.ofReal x + (∫⁻ s, ENNReal.ofReal s ∂Ψ₀) *
        ∑' n : ℕ, B.P {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω} := by
  have := B.isProb; have := B.hH
  have hpath : ∀ᵐ ω ∂B.P, B.hitZero ω ≤ ENNReal.ofReal x +
      ∑' n : ℕ, Set.indicator {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω}
        (fun ω ↦ ENNReal.ofReal (B.S n ω)) ω := by
    refine (B.hT_valid.and B.ae_pos_S).mono fun ω ⟨hτ, hS⟩ ↦ ?_
    rw [BaselineModel.hitZero_apply, BaselineModel.workload_apply]
    refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
    have hw_pos : 0 < rawWorkload x (fun k ↦ B.T k ω) (fun k ↦ B.jump k ω) t := by
      rw [← workloadPath_apply_of_valid B.hx.le hτ (fun k ↦ B.jump_nonneg k ω)]
      exact pos_of_lt_zeroHitTime ht
    have hnet_pos : 0 < x + ∑ n ∈ Finset.range (arrivalCountSeq (fun k ↦ B.T k ω) t),
        B.jump n ω - t := by
      rw [← rawNetput_eq_sum_range hτ]
      cases hk : arrivalCountSeq (fun k ↦ B.T k ω) t with
      | zero =>
        rw [rawWorkload_of_lt_first B.hx.le hτ (fun k ↦ B.jump_nonneg k ω)
          ((arrivalCountSeq_eq_zero_iff hτ).mp hk)] at hw_pos
        rw [rawNetput_eq_sum_range hτ, hk]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact (lt_max_iff.mp hw_pos).elim id fun h0 ↦ absurd h0 (lt_irrefl 0)
      | succ m =>
        rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨hm1, hm2⟩
        rw [rawWorkload_of_mem_Ico B.hx.le hτ (fun k ↦ B.jump_nonneg k ω) hm1 hm2] at hw_pos
        have hpos_sub := (lt_max_iff.mp hw_pos).elim id fun h0 ↦ absurd h0 (lt_irrefl 0)
        have hpre := preJumpWorkload_eq_netput_of_le_zeroHitTime B.hx.le hτ
          (fun k ↦ B.jump_nonneg k ω) ((ENNReal.coe_le_coe.mpr hm1).trans ht.le)
        rw [postJumpWorkload_apply, hpre] at hpos_sub
        rw [rawNetput_eq_sum_range hτ, hk, Finset.sum_range_succ]; linarith
    let fω : ℕ → ℝ := fun n ↦ if (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω then B.S n ω else 0
    have hf_nn : ∀ n, 0 ≤ fω n := fun n ↦ by
      by_cases hn : (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω
      · simp only [fω, hn, ↓reduceIte]; exact (hS n).le
      · simp only [fω, hn, ↓reduceIte, le_rfl]
    have hsum_le : ∑ n ∈ Finset.range (arrivalCountSeq (fun k ↦ B.T k ω) t), B.jump n ω ≤
        ∑ n ∈ Finset.range (arrivalCountSeq (fun k ↦ B.T k ω) t), fω n :=
      Finset.sum_le_sum fun n hn ↦ by
        have hn_hit : (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω := by
          rw [BaselineModel.hitZero_apply, BaselineModel.workload_apply]
          exact ((ENNReal.coe_le_coe.mpr ((lt_arrivalCountSeq_iff hτ).mp
            (Finset.mem_range.mp hn))).trans_lt ht).le
        simp only [fω, hn_hit, ↓reduceIte, BaselineModel.jump_apply]
        by_cases hj : B.joinDec n ω = true
        · simp only [hj, ↓reduceIte, max_eq_left (hS n).le, le_rfl]
        · simp only [hj, Bool.false_eq_true, ↓reduceIte]; exact (hS n).le
    have ht_le_coe : (t : ℝ≥0∞) ≤ ENNReal.ofReal x +
        ENNReal.ofReal (∑ n ∈ Finset.range (arrivalCountSeq (fun k ↦ B.T k ω) t), fω n) := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add B.hx.le (Finset.sum_nonneg fun n _ ↦ hf_nn n)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine ht_le_coe.trans (add_le_add_right ?_ _)
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hf_nn n]
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_le_tsum _)
    by_cases hn : (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hn, ↓reduceIte, fω, le_rfl]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hn, ↓reduceIte, fω, ENNReal.ofReal_zero,
        le_rfl]
  have hterm : ∀ n : ℕ, ∫⁻ ω, Set.indicator {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω}
        (fun ω ↦ ENNReal.ofReal (B.S n ω)) ω ∂B.P =
      (∫⁻ s, ENNReal.ofReal s ∂Ψ₀) * B.P {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω} := fun n ↦ by
    let E_n : Set Ω := {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω}
    let uRec : ℕ → Ω → ℝ := fun j ω ↦ recoverJumpFromTruncated (fun k ↦ B.T k ω)
      (truncateBefore (B.T n ω) (workloadPath x (fun k ↦ B.T k ω)
        (baselineJumpRec x Φ (fun k ↦ B.T k ω) (fun k ↦ B.Y k ω) (fun k ↦ B.S k ω)))) j
    let E'_n : Set Ω := {ω | IsValidArrivalSeq (fun k ↦ B.T k ω)} ∩
      {ω | (B.T n ω : ℝ≥0∞) ≤ zeroHitTime (workloadPath x (fun k ↦ B.T k ω)
        (padJumpPrefix n (fun j : Fin n ↦ uRec j.1 ω)))}
    have hEn'_meas := measurableSet_hitZero_prefix x Φ B.T B.Y B.S n
    have hEn_ae : E_n =ᵐ[B.P] E'_n := B.hT_valid.mono fun ω hτ ↦ by
      have hu_eq : (fun k ↦ B.jump k ω) =
          baselineJumpRec x Φ (fun k ↦ B.T k ω) (fun k ↦ B.Y k ω) (fun k ↦ B.S k ω) :=
        funext fun k ↦ B.jump_def k ω
      have hpad : ∀ k, 0 ≤ padJumpPrefix n (fun j : Fin n ↦ uRec j.1 ω) k := fun k ↦ by
        by_cases hk : k < n
        · simp only [padJumpPrefix_apply, hk, ↓reduceDIte, uRec, recoverJumpFromTruncated_apply,
            ← hu_eq, truncateBefore_workloadPath_jump_at_arrival B.hx.le hτ
              (fun j ↦ B.jump_nonneg j ω) hk]
          exact B.jump_nonneg k ω
        · simp [padJumpPrefix_apply, hk]
      have hcongr := le_zeroHitTime_workloadPath_congr B.hx.le hτ
        (fun j ↦ B.jump_nonneg j ω) hpad (n := n) fun j hj ↦ by
          simp only [padJumpPrefix_apply, hj, ↓reduceDIte, uRec, recoverJumpFromTruncated_apply,
            ← hu_eq, truncateBefore_workloadPath_jump_at_arrival B.hx.le hτ
              (fun i ↦ B.jump_nonneg i ω) hj]
      simp only [E_n, E'_n, Set.mem_ofPred_eq, Set.mem_inter_iff, BaselineModel.hitZero_apply,
        BaselineModel.workload_apply]
      exact ⟨fun h ↦ ⟨hτ, hcongr.mp h⟩, fun h ↦ hcongr.mpr h.2⟩
    have h_ind_eq : (E_n.indicator fun ω ↦ ENNReal.ofReal (B.S n ω)) =ᵐ[B.P]
        (E'_n.indicator fun ω ↦ ENNReal.ofReal (B.S n ω)) :=
      hEn_ae.mono fun ω hω ↦ by
        by_cases h1 : ω ∈ E_n
        · simp [h1, hω.mp h1]
        · simp [h1, show ω ∉ E'_n from fun hm ↦ h1 (hω.mpr hm)]
    rw [lintegral_congr_ae h_ind_eq, lintegral_indicator
      (baselineServicePastSigma_le x B.hΦ B.hT_meas B.hY_meas B.hS_meas n _ hEn'_meas)]
    have hm_eq : (B.P.restrict E'_n).map (B.S n) = B.P E'_n • Ψ₀ := Measure.ext fun A hA ↦ by
      rw [Measure.map_apply (B.hS_meas n) hA, Measure.restrict_apply ((B.hS_meas n) hA),
        Set.inter_comm, B.hA3 n hEn'_meas hA]; simp_rw [hΨ₀]
      rw [setLIntegral_const, smul_apply, smul_eq_mul, mul_comm]
    rw [← lintegral_map ENNReal.measurable_ofReal (B.hS_meas n), hm_eq,
      lintegral_smul_measure, smul_eq_mul, mul_comm, measure_congr hEn_ae.symm]
  have hsum_tsum : ∫⁻ ω, (ENNReal.ofReal x + ∑' n : ℕ, Set.indicator
        {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω} (fun ω ↦ ENNReal.ofReal (B.S n ω)) ω) ∂B.P =
      ENNReal.ofReal x + ∑' n : ℕ, ∫⁻ ω, Set.indicator
        {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω} (fun ω ↦ ENNReal.ofReal (B.S n ω)) ω ∂B.P := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    congr 1; exact lintegral_tsum fun n ↦ ((ENNReal.measurable_ofReal.comp (B.hS_meas n)).indicator
      (measurableSet_le (measurable_coe_nnreal_ennreal.comp (B.hT_meas n))
        B.measurable_hitZero)).aemeasurable
  calc ∫⁻ ω, B.hitZero ω ∂B.P
      ≤ ∫⁻ ω, (ENNReal.ofReal x + ∑' n : ℕ, Set.indicator {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω}
          (fun ω ↦ ENNReal.ofReal (B.S n ω)) ω) ∂B.P := lintegral_mono_ae hpath
    _ = ENNReal.ofReal x + ∑' n : ℕ, ∫⁻ ω, Set.indicator {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω}
          (fun ω ↦ ENNReal.ofReal (B.S n ω)) ω ∂B.P := hsum_tsum
    _ = ENNReal.ofReal x + (∫⁻ s, ENNReal.ofReal s ∂Ψ₀) *
          ∑' n : ℕ, B.P {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω} := by
          simp_rw [hterm, ENNReal.tsum_mul_left]

private noncomputable def discreteChainU (x : ℝ) : ℕ →
    (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) → ℝ
  | 0, ω => max (x - (ω.1 0 : ℝ)) 0
  | n + 1, ω =>
    let u := discreteChainU x n ω
    if 0 < u then
      max (u + (if ((Real.toNNReal u : ℝ≥0∞) ≤ (ω.2 n).1) then max (ω.2 n).2 0 else 0) -
        (ω.1 (n + 1) : ℝ)) 0
    else 0

private lemma discreteChainU_nonneg {x : ℝ} (n : ℕ) (p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ)) :
    0 ≤ discreteChainU x n p := by
  cases n with
  | zero => exact le_max_right _ 0
  | succ m =>
    dsimp only [discreteChainU]
    by_cases h : 0 < discreteChainU x m p <;> simp [h]

private lemma measurable_discreteChainU (x : ℝ) (n : ℕ) : Measurable (discreteChainU x n) := by
  induction n with
  | zero => exact (measurable_const.sub (NNReal.continuous_coe.measurable.comp
      ((measurable_pi_apply 0).comp measurable_fst))).max measurable_const
  | succ m ih =>
    let P := (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ)
    have hΔ : Measurable (fun p : P ↦ (p.1 (m + 1) : ℝ)) :=
      NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (m + 1)).comp measurable_fst)
    have hjmp : Measurable (fun p : P ↦ if (Real.toNNReal (discreteChainU x m p) : ℝ≥0∞) ≤
        (p.2 m).1 then max (p.2 m).2 0 else 0) :=
      Measurable.ite (measurableSet_le (measurable_coe_nnreal_ennreal.comp
          (measurable_real_toNNReal.comp ih)) (measurable_fst.comp
          ((measurable_pi_apply m).comp measurable_snd)))
        ((measurable_snd.comp ((measurable_pi_apply m).comp measurable_snd)).max measurable_const)
        measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const ih)
      (((ih.add hjmp).sub hΔ).max measurable_const) measurable_const

private lemma discreteChainU_eq_preJumpWorkload {x : ℝ} (hx : 0 < x) {Δ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq
      (fun k ↦ TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) Δ))
    {y : ℕ → ℝ≥0∞} {s : ℕ → ℝ}
    (hnohit : (Δ 0 : ℝ) ≠ x ∧ ∀ j : ℕ, (Δ (j + 1) : ℝ) ≠
      postJumpWorkload x
        (fun k ↦ TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) Δ)
        (baselineJumpRec x ennrealImpatientJoinRule
          (fun k ↦ TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) Δ) y s) j) :
    let τ : ℕ → ℝ≥0 := fun k ↦ TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) Δ
    let u : ℕ → ℝ := baselineJumpRec x ennrealImpatientJoinRule τ y s
    ∀ n, (0 < discreteChainU x n (Δ, fun k ↦ (y k, s k)) ↔
        (τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u)) ∧
      (0 < discreteChainU x n (Δ, fun k ↦ (y k, s k)) →
        discreteChainU x n (Δ, fun k ↦ (y k, s k)) = preJumpWorkload x τ u n) := by
  intro τ u n
  have hu : ∀ k, 0 ≤ u k := fun k ↦ baselineJumpRec_nonneg x ennrealImpatientJoinRule τ y s k
  have hτ0 : (τ 0 : ℝ) = (Δ 0 : ℝ) := by simp [τ, TauCeti.Probability.arrival_def]
  have hgap : ∀ j : ℕ, (τ (j + 1) : ℝ) - (τ j : ℝ) = (Δ (j + 1) : ℝ) := fun j ↦ by
    simp only [τ, TauCeti.Probability.arrival_succ, NNReal.coe_add]; ring
  induction n with
  | zero =>
    have h0 : discreteChainU x 0 (Δ, fun k ↦ (y k, s k)) = max (x - (Δ 0 : ℝ)) 0 := rfl
    have hhit0 : (τ 0 : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u) ↔ (Δ 0 : ℝ) ≤ x := by
      rw [le_zeroHitTime_workloadPath_iff hx.le hτ hu 0, hτ0]
      exact ⟨And.left, fun h ↦ ⟨h, fun j ↦ j.elim0⟩⟩
    have hpos0 : 0 < max (x - (Δ 0 : ℝ)) 0 ↔ (Δ 0 : ℝ) < x :=
      ⟨fun h ↦ (lt_max_iff.mp h).elim (fun h' ↦ by linarith) (fun h' ↦ absurd h' (lt_irrefl 0)),
        fun h ↦ lt_max_of_lt_left (sub_pos.mpr h)⟩
    refine ⟨?_, fun _ ↦ by rw [h0, preJumpWorkload_zero, hτ0]⟩
    rw [h0, hpos0, hhit0]; exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hnohit.1⟩
  | succ m ih =>
    have hhit_succ : (τ (m + 1) : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u) ↔
        (τ m : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u) ∧
          (Δ (m + 1) : ℝ) ≤ postJumpWorkload x τ u m := by
      rw [le_zeroHitTime_workloadPath_iff hx.le hτ hu (m + 1),
        le_zeroHitTime_workloadPath_iff hx.le hτ hu m]
      refine ⟨fun ⟨h0, hj⟩ ↦ ⟨⟨h0, fun j ↦ hj ⟨j.1, Nat.lt_succ_of_lt j.2⟩⟩, ?_⟩,
        fun ⟨⟨h0, hj⟩, hm⟩ ↦ ⟨h0, fun j ↦ Fin.eq_castSucc_or_eq_last j |>.elim
          (fun ⟨k, hk⟩ ↦ hk ▸ hj k) (fun hk ↦ ?_)⟩⟩
      · have hlast := hj (Fin.last m); change (τ (m + 1) : ℝ) - (τ m : ℝ) ≤ _ at hlast
        rwa [hgap m] at hlast
      · subst hk; change (τ (m + 1) : ℝ) - (τ m : ℝ) ≤ _; rwa [hgap m]
    have hum : ∀ (hm_pos : 0 < discreteChainU x m (Δ, fun k ↦ (y k, s k))),
        (if ((Real.toNNReal (discreteChainU x m (Δ, fun k ↦ (y k, s k))) : ℝ≥0∞) ≤ y m)
          then max (s m) 0 else 0) = u m := fun hm_pos ↦ by
      simp only [u, baselineJumpRec_apply, baselineJoinRec_eq, ennrealImpatientJoinRule_apply,
        ih.2 hm_pos, decide_eq_true_eq]
    constructor
    · rw [hhit_succ]; dsimp [discreteChainU]; constructor
      · intro hpos
        by_cases hm : 0 < discreteChainU x m (Δ, fun k ↦ (y k, s k))
        · simp only [hm, ↓reduceIte, lt_max_iff] at hpos
          have hl := hpos.elim id fun h0 ↦ absurd h0 (lt_irrefl 0)
          rw [hum hm, ih.2 hm, ← postJumpWorkload_apply] at hl
          exact ⟨ih.1.mp hm, le_of_lt (sub_pos.mp hl)⟩
        · simp [hm] at hpos
      · intro ⟨hm_hit, hpost⟩
        have hm := ih.1.mpr hm_hit
        simp only [hm, ↓reduceIte, lt_max_iff]; rw [hum hm, ih.2 hm, ← postJumpWorkload_apply]
        exact Or.inl (sub_pos.mpr (lt_of_le_of_ne hpost (hnohit.2 m)))
    · intro hpos
      by_cases hm : 0 < discreteChainU x m (Δ, fun k ↦ (y k, s k))
      · change (if 0 < discreteChainU x m (Δ, fun k ↦ (y k, s k)) then _ else 0) = _
        simp only [hm, ↓reduceIte]; rw [hum hm, ih.2 hm, preJumpWorkload_succ, hgap m]
      · change 0 < if 0 < discreteChainU x m (Δ, fun k ↦ (y k, s k)) then _ else 0 at hpos
        simp [hm] at hpos

private lemma infinitePi_map_prefix_last {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun f ↦ (fun i : Fin n ↦ f i.1, f n)) =
      ((Measure.infinitePi fun _ : ℕ ↦ μ).map (fun f (i : Fin n) ↦ f i.1)).prod μ := by
  let e : Fin n → ℕ := fun i ↦ i.1; let g : Fin 1 → ℕ := fun _ ↦ n
  have hsp := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ μ) (e := e) (g := g)
    (fun a b _ ↦ Subsingleton.elim a b)
    (Set.disjoint_left.mpr fun z ⟨a, ha⟩ ⟨b, hb⟩ ↦ by have := a.2; dsimp [e, g] at *; omega)
  have hev : Measurable (fun f : Fin 1 → α ↦ f 0) := measurable_pi_apply 0
  have hπ : Measurable (fun f : ℕ → α ↦ (fun i ↦ f (e i), fun b ↦ f (g b))) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply _)
  rw [show (fun f : ℕ → α ↦ (fun i : Fin n ↦ f i.1, f n)) =
      Prod.map id (fun f : Fin 1 → α ↦ f 0) ∘
        (fun f : ℕ → α ↦ (fun i ↦ f (e i), fun b ↦ f (g b))) from rfl,
    ← Measure.map_map (measurable_id.prodMap hev) hπ, hsp,
    ← Measure.map_prod_map _ _ measurable_id hev, Measure.map_id, Measure.infinitePi_map_eval]

private lemma ae_arrival_ne_workload_for_nnrealExp {lam_h : ℝ} (hlam : 0 < lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (H : Measure ℝ≥0∞) [IsProbabilityMeasure H] (x : ℝ) :
    let μΔ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦
      TauCeti.Probability.nnrealExpMeasure lam_h
    let μYS : Measure (ℕ → ℝ≥0∞ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ H.prod G
    ∀ᵐ p ∂(μΔ.prod μYS),
      (p.1 0 : ℝ) ≠ x ∧ ∀ j : ℕ, (p.1 (j + 1) : ℝ) ≠
        postJumpWorkload x
          (fun k ↦ TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) p.1)
          (baselineJumpRec x ennrealImpatientJoinRule
            (fun k ↦ TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) p.1)
            (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2)) j := by
  intro μΔ μYS
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  have h0 : ∀ᵐ p ∂(μΔ.prod μYS), (p.1 0 : ℝ) ≠ x := by
    by_cases hx0 : 0 ≤ x
    · let c0 : ℝ≥0 := ⟨x, hx0⟩
      rw [ae_iff, show {p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) | ¬ ((p.1 0 : ℝ) ≠ x)} =
          ((fun Δ : ℕ → ℝ≥0 ↦ Δ 0) ⁻¹' {c0}) ×ˢ Set.univ by
        ext p; simp only [Set.mem_ofPred_eq, not_ne_iff, Set.mem_prod, Set.mem_preimage,
          Set.mem_singleton_iff, Set.mem_univ, and_true]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg NNReal.toReal h⟩,
        Measure.prod_prod, ← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton c0),
        Measure.infinitePi_map_eval, nnrealExpMeasure_singleton, zero_mul]
    · exact Filter.Eventually.of_forall fun p h ↦ hx0 (h ▸ NNReal.coe_nonneg _)
  refine h0.and (ae_all_iff.mpr fun j ↦ ?_)
  let F_post : (Fin (j + 1) → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) → ℝ := fun q ↦
    let τ : ℕ → ℝ≥0 := fun k ↦ ∑ i ∈ Finset.range (k + 1), if hi : i < j + 1 then q.1 ⟨i, hi⟩ else 0
    postJumpWorkload x τ (baselineJumpRec x ennrealImpatientJoinRule τ
      (fun k ↦ (q.2 k).1) (fun k ↦ (q.2 k).2)) j
  have hF_eq : ∀ p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ),
      postJumpWorkload x
        (fun k ↦ TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) p.1)
        (baselineJumpRec x ennrealImpatientJoinRule
          (fun k ↦ TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) p.1)
          (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2)) j =
      F_post (fun i : Fin (j + 1) ↦ p.1 i.1, p.2) := fun p ↦ by
    have hτ_eq : ∀ k ≤ j,
        TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) p.1 =
        ∑ i ∈ Finset.range (k + 1),
          if hi : i < j + 1 then (fun a : Fin (j + 1) ↦ p.1 a.1) ⟨i, hi⟩ else 0 := fun k hk ↦ by
      rw [TauCeti.Probability.arrival_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ hk)]
    exact postJumpWorkload_congr x hτ_eq fun k hk ↦ baselineJumpRec_congr x _
      (fun m hm ↦ hτ_eq m (hm.trans hk)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hF_meas : Measurable F_post := by
    have hτ : ∀ k, Measurable (fun q : (Fin (j + 1) → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) ↦
        ∑ i ∈ Finset.range (k + 1), if hi : i < j + 1 then q.1 ⟨i, hi⟩ else 0) :=
      fun k ↦ Finset.measurable_sum _ fun i _ ↦ by
        by_cases hi : i < j + 1
        · simp only [hi, ↓reduceDIte]
          exact (measurable_pi_apply (⟨i, hi⟩ : Fin (j + 1))).comp measurable_fst
        · simp only [hi, ↓reduceDIte, measurable_const]
    exact (measurable_postJumpWorkload x j).comp ((measurable_pi_iff.mpr hτ).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_baselineJumpRec_of_prefix x
        measurable_uncurry_ennrealImpatientJoinRule (fun m _ ↦ hτ m)
        (fun m _ ↦ measurable_fst.comp ((measurable_pi_apply m).comp measurable_snd))
        (fun m _ ↦ measurable_snd.comp ((measurable_pi_apply m).comp measurable_snd))))
  let B_bad : Set ((ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ)) :=
    {p | (p.1 (j + 1) : ℝ) = F_post (fun i ↦ p.1 i.1, p.2)}
  have hB_meas : MeasurableSet B_bad := measurableSet_eq_fun
    (NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (j + 1)).comp measurable_fst))
    (hF_meas.comp ((measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i.1).comp measurable_fst).prodMk measurable_snd))
  rw [ae_iff, show {p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) | ¬ ((p.1 (j + 1) : ℝ) ≠
      postJumpWorkload x _ _ j)} = B_bad by
    ext p; simp only [Set.mem_ofPred_eq, not_ne_iff, B_bad]; exact iff_of_eq (congrArg _ (hF_eq p)),
    Measure.prod_apply_symm hB_meas]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ys ↦ ?_)
  let φΔ : (ℕ → ℝ≥0) → (Fin (j + 1) → ℝ≥0) × ℝ≥0 := fun Δ ↦ (fun i ↦ Δ i.1, Δ (j + 1))
  have hφΔ_meas : Measurable φΔ :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (j + 1))
  let S_y : Set ((Fin (j + 1) → ℝ≥0) × ℝ≥0) := {q | (q.2 : ℝ) = F_post (q.1, ys)}
  have hSy_meas : MeasurableSet S_y := measurableSet_eq_fun
    (NNReal.continuous_coe.measurable.comp measurable_snd)
    (hF_meas.comp (measurable_fst.prodMk measurable_const))
  change μΔ ((fun Δ ↦ (Δ, ys)) ⁻¹' B_bad) = 0
  rw [show (fun Δ ↦ (Δ, ys)) ⁻¹' B_bad = φΔ ⁻¹' S_y from rfl,
    ← Measure.map_apply hφΔ_meas hSy_meas, infinitePi_map_prefix_last _ (j + 1),
    Measure.prod_apply hSy_meas]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun q1 ↦ ?_)
  change (TauCeti.Probability.nnrealExpMeasure lam_h) (Prod.mk q1 ⁻¹' S_y) = 0
  by_cases hnn : 0 ≤ F_post (q1, ys)
  · rw [show Prod.mk q1 ⁻¹' S_y = ({(⟨F_post (q1, ys), hnn⟩ : ℝ≥0)} : Set ℝ≥0) by
      ext r; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg NNReal.toReal h⟩]
    exact nnrealExpMeasure_singleton (r := lam_h) ⟨F_post (q1, ys), hnn⟩
  · rw [show Prod.mk q1 ⁻¹' S_y = ∅ by
      ext r; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hnn (h ▸ NNReal.coe_nonneg _), measure_empty]

private lemma homog_hitZero_prob_eq_discreteChainU {lam_h : ℝ} (hlam : 0 < lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (H : Measure ℝ≥0∞) [IsProbabilityMeasure H] {x : ℝ} (hx : 0 < x) (n : ℕ) :
    let B := homogImpatientBaselineModel lam_h hlam G hG_pos H hx
    let μΔ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦
      TauCeti.Probability.nnrealExpMeasure lam_h
    let μYS : Measure (ℕ → ℝ≥0∞ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ H.prod G
    B.P {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω} =
      (μΔ.prod μYS) {p | 0 < discreteChainU x n p} := by
  intro B μΔ μYS
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  have := isProbabilityMeasure_poissonArrivalLaw hlam
  let arr : (ℕ → ℝ≥0) → (ℕ → ℝ≥0) := fun Δ k ↦
    TauCeti.Probability.arrival (fun i (u : ℕ → ℝ≥0) ↦ u i) (k + 1) Δ
  have harr_meas : Measurable arr := measurable_pi_iff.mpr fun k ↦
    TauCeti.Probability.measurable_arrival (fun i ↦ measurable_pi_apply i) (k + 1)
  have hB_P : B.P = (μΔ.prod μYS).map (Prod.map arr id) := by
    rw [← Measure.map_prod_map μΔ μYS harr_meas measurable_id, Measure.map_id]
    change (homogImpatientBaselineModel lam_h hlam G hG_pos H hx).P = _
    unfold homogImpatientBaselineModel; dsimp only
    rw [BaselineModel.canonicalOfArrivalLaw_P (Ψ := ProbabilityTheory.Kernel.const ℝ≥0∞ G)
      (poissonArrivalLaw lam_h) hx (fun _ ↦ hG_pos) measurable_uncurry_ennrealImpatientJoinRule
      (ae_valid_poissonArrivalLaw hlam), poissonArrivalLaw_def]
    simp_rw [Measure.compProd_const]; rfl
  let S_B : Set ((ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ)) := {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω}
  have hSB_meas : MeasurableSet S_B :=
    measurableSet_le (measurable_coe_nnreal_ennreal.comp (B.hT_meas n)) B.measurable_hitZero
  have hvalid_prod : ∀ᵐ p ∂(μΔ.prod μYS), IsValidArrivalSeq (arr p.1) := by
    have hval := ae_valid_poissonArrivalLaw hlam
    rw [poissonArrivalLaw_def,
      ae_map_iff harr_meas.aemeasurable measurableSet_isValidArrivalSeq] at hval
    rw [ae_iff, show {p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) | ¬ IsValidArrivalSeq (arr p.1)} =
        {Δ : ℕ → ℝ≥0 | ¬ IsValidArrivalSeq (arr Δ)} ×ˢ Set.univ by ext p; simp,
      Measure.prod_prod, ae_iff.mp hval, zero_mul]
  have hS_eq : (Prod.map arr id) ⁻¹' S_B =ᵐ[μΔ.prod μYS]
      {p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) | 0 < discreteChainU x n p} := by
    filter_upwards [hvalid_prod, ae_arrival_ne_workload_for_nnrealExp hlam G H x] with p hτ hne
    have hT : ∀ k, B.T k (Prod.map arr id p) = arr p.1 k := fun k ↦
      BaselineModel.canonicalOfArrivalLaw_T (poissonArrivalLaw lam_h) hx (fun _ ↦ hG_pos)
        measurable_uncurry_ennrealImpatientJoinRule (ae_valid_poissonArrivalLaw hlam) k _
    have hY : ∀ k, B.Y k (Prod.map arr id p) = (p.2 k).1 := fun k ↦
      BaselineModel.canonicalOfArrivalLaw_Y (poissonArrivalLaw lam_h) hx (fun _ ↦ hG_pos)
        measurable_uncurry_ennrealImpatientJoinRule (ae_valid_poissonArrivalLaw hlam) k _
    have hS : ∀ k, B.S k (Prod.map arr id p) = (p.2 k).2 := fun k ↦
      BaselineModel.canonicalOfArrivalLaw_S (poissonArrivalLaw lam_h) hx (fun _ ↦ hG_pos)
        measurable_uncurry_ennrealImpatientJoinRule (ae_valid_poissonArrivalLaw hlam) k _
    have hJ : (fun k ↦ B.jump k (Prod.map arr id p)) =
        baselineJumpRec x ennrealImpatientJoinRule (arr p.1)
          (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) := by
      ext k; rw [B.jump_def]; simp_rw [hT, hY, hS]
    simp only [Set.mem_preimage, S_B, Set.mem_ofPred_eq, BaselineModel.hitZero_apply,
      BaselineModel.workload_apply]
    rw [hT n, show (fun k ↦ B.T k (Prod.map arr id p)) = arr p.1 from funext hT, hJ]
    exact (discreteChainU_eq_preJumpWorkload hx hτ hne n).1.symm
  rw [show {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω} = S_B from rfl, hB_P,
    Measure.map_apply (harr_meas.prodMap measurable_id) hSB_meas]
  exact measure_congr hS_eq

private noncomputable def discreteChainUPrefix (x : ℝ) :
    ∀ n : ℕ, (Fin (n + 1) → ℝ≥0) × (Fin n → ℝ≥0∞ × ℝ) → ℝ
  | 0, q => max (x - (q.1 0 : ℝ)) 0
  | n + 1, q =>
    let u := discreteChainUPrefix x n (fun i ↦ q.1 i.castSucc, fun j ↦ q.2 j.castSucc)
    if 0 < u then
      max (u + (if (Real.toNNReal u : ℝ≥0∞) ≤ (q.2 (Fin.last n)).1
        then max (q.2 (Fin.last n)).2 0 else 0) - (q.1 (Fin.last (n + 1)) : ℝ)) 0
    else 0

private lemma measurable_discreteChainUPrefix (x : ℝ) :
    ∀ n : ℕ, Measurable (discreteChainUPrefix x n)
  | 0 => (measurable_const.sub (NNReal.continuous_coe.measurable.comp
      ((measurable_pi_apply 0).comp measurable_fst))).max measurable_const
  | n + 1 => by
    let Q := (Fin (n + 2) → ℝ≥0) × (Fin (n + 1) → ℝ≥0∞ × ℝ)
    have hpre : Measurable (fun q : Q ↦
        discreteChainUPrefix x n (fun i ↦ q.1 i.castSucc, fun j ↦ q.2 j.castSucc)) :=
      (measurable_discreteChainUPrefix x n).comp
        ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_snd))
    exact Measurable.ite (measurableSet_lt measurable_const hpre)
      (((hpre.add (Measurable.ite (measurableSet_le (measurable_coe_nnreal_ennreal.comp
          (measurable_real_toNNReal.comp hpre))
        (measurable_fst.comp ((measurable_pi_apply (Fin.last n)).comp measurable_snd)))
        ((measurable_snd.comp ((measurable_pi_apply (Fin.last n)).comp measurable_snd)).max
          measurable_const) measurable_const)).sub
        (NNReal.continuous_coe.measurable.comp
          ((measurable_pi_apply (Fin.last (n + 1))).comp measurable_fst))).max measurable_const)
      measurable_const

private lemma discreteChainU_eq_prefix (x : ℝ) (n : ℕ) (p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ)) :
    discreteChainU x n p =
      discreteChainUPrefix x n (fun i : Fin (n + 1) ↦ p.1 i.1, fun j : Fin n ↦ p.2 j.1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change (if 0 < discreteChainU x m p then _ else 0) =
      if 0 < discreteChainUPrefix x m (fun i : Fin (m + 1) ↦ p.1 i.1, fun j : Fin m ↦ p.2 j.1)
      then _ else 0
    rw [ih]; rfl

private lemma integrable_discreteChainU {lam_h : ℝ} (hlam : 0 < lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂G < ⊤)
    (H : Measure ℝ≥0∞) [IsProbabilityMeasure H] {x : ℝ} (hx : 0 < x) :
    let μΔ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦
      TauCeti.Probability.nnrealExpMeasure lam_h
    let μYS : Measure (ℕ → ℝ≥0∞ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ H.prod G
    ∀ n : ℕ, Integrable (fun p ↦ discreteChainU x n p) (μΔ.prod μYS) := by
  intro μΔ μYS n
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  have hS_nn : ∀ᵐ s ∂G, 0 ≤ s := by
    rw [ae_iff]; exact measure_mono_null (fun s (hs : ¬ 0 ≤ s) ↦ le_of_not_ge hs) hG_pos
  have hS_int : Integrable id G :=
    ⟨aestronglyMeasurable_id, (hasFiniteIntegral_iff_ofReal hS_nn).mpr hG_fin⟩
  have hSm_int : ∀ m : ℕ, Integrable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) ↦
      max (p.2 m).2 0) (μΔ.prod μYS) := fun m ↦ by
    have hmapS : μYS.map (fun ys : ℕ → ℝ≥0∞ × ℝ ↦ (ys m).2) = G := by
      have h1 : μYS.map (fun ys : ℕ → ℝ≥0∞ × ℝ ↦ ys m) = H.prod G := Measure.infinitePi_map_eval _ m
      rw [show (fun ys : ℕ → ℝ≥0∞ × ℝ ↦ (ys m).2) = Prod.snd ∘ (fun ys ↦ ys m) from rfl,
        ← Measure.map_map measurable_snd (measurable_pi_apply m), h1]; exact Measure.snd_prod
    have hmax_int : Integrable (fun s : ℝ ↦ max s 0) G :=
      hS_int.congr (hS_nn.mono fun s hs ↦ (max_eq_left hs).symm)
    rw [← hmapS] at hmax_int
    exact (hmax_int.comp_measurable (measurable_snd.comp (measurable_pi_apply m))).comp_snd μΔ
  induction n with
  | zero =>
    exact integrable_of_le_of_le (measurable_discreteChainU x 0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ discreteChainU_nonneg 0 p)
      (Filter.Eventually.of_forall fun p ↦ max_le (sub_le_self x (NNReal.coe_nonneg _)) hx.le)
      (integrable_const 0) (integrable_const x)
  | succ m ih =>
    refine integrable_of_le_of_le (measurable_discreteChainU x (m + 1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ discreteChainU_nonneg (m + 1) p)
      (Filter.Eventually.of_forall fun p ↦ ?_) (integrable_const 0) (ih.add (hSm_int m))
    change (if 0 < discreteChainU x m p then _ else 0) ≤ discreteChainU x m p + max (p.2 m).2 0
    have hu_nn := discreteChainU_nonneg (x := x) m p
    have hs_nn : 0 ≤ max (p.2 m).2 0 := le_max_right _ 0
    by_cases hpos : 0 < discreteChainU x m p
    · simp only [hpos, ↓reduceIte, max_le_iff]
      refine ⟨sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (add_le_add_right ?_ _)
        (NNReal.coe_nonneg _)), add_nonneg hu_nn hs_nn⟩
      split_ifs <;> [exact le_rfl; exact hs_nn]
    · simp only [hpos, ↓reduceIte]; exact add_nonneg hu_nn hs_nn

private lemma map_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] :
    ((μ₁.prod μ₂).prod (μ₃.prod μ₄)).map
        (fun q : (α × β) × (γ × δ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μ₁.prod μ₃).prod (μ₂.prod μ₄) := by
  let swap4 : (α × β) × (γ × δ) → (α × γ) × (β × δ) := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hswap : Measurable swap4 :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hswap (hA.prod hB), ← setLIntegral_one (swap4 ⁻¹' (A ×ˢ B)),
    ← lintegral_indicator (hswap (hA.prod hB))]
  have hind : ∀ q, ((swap4 ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q) =
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1, q.2.1) *
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.2, q.2.2) := fun q ↦ by
    by_cases h1 : (q.1.1, q.2.1) ∈ A <;> by_cases h2 : (q.1.2, q.2.2) ∈ B <;> simp [swap4, h1, h2]
  simp_rw [hind]
  have hfA : Measurable (fun q : (α × β) × (γ × δ) ↦
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1, q.2.1)) :=
    (measurable_const.indicator hA).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hfB : Measurable (fun q : (α × β) × (γ × δ) ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.2, q.2.2)) :=
    (measurable_const.indicator hB).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have h_fub := lintegral_prod (μ := μ₁.prod μ₂) (ν := μ₃.prod μ₄)
    (fun q : (α × β) × (γ × δ) ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1, q.2.1) *
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.2, q.2.2)) (hfA.mul hfB).aemeasurable
  change ∫⁻ a, _ ∂((μ₁.prod μ₂).prod (μ₃.prod μ₄)) = _
  rw [h_fub]
  have h_in : ∀ a : α × β, ∫⁻ b : γ × δ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a.1, b.1) *
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a.2, b.2) ∂(μ₃.prod μ₄) =
      (∫⁻ b1 : γ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a.1, b1) ∂μ₃) *
        (∫⁻ b2 : δ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a.2, b2) ∂μ₄) := fun a ↦
    lintegral_prod_mul
      ((measurable_const.indicator hA).comp (measurable_const.prodMk measurable_id)).aemeasurable
      ((measurable_const.indicator hB).comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [h_in]
  have hIA : Measurable
      (fun x : α ↦ ∫⁻ b1 : γ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, b1) ∂μ₃) :=
    ((measurable_const.indicator hA).comp (measurable_fst.prodMk measurable_snd))
      |>.lintegral_prod_right'
  have hIB : Measurable
      (fun y : β ↦ ∫⁻ b2 : δ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, b2) ∂μ₄) :=
    ((measurable_const.indicator hB).comp (measurable_fst.prodMk measurable_snd))
      |>.lintegral_prod_right'
  rw [lintegral_prod_mul hIA.aemeasurable hIB.aemeasurable,
    ← lintegral_prod _ (measurable_const.indicator hA).aemeasurable,
    ← lintegral_prod _ (measurable_const.indicator hB).aemeasurable,
    lintegral_indicator hA, lintegral_indicator hB, setLIntegral_one, setLIntegral_one]

private lemma lyapunov_one_step_kernel {lam_h : ℝ} (hlam : 0 < lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hS_nn : ∀ᵐ s ∂G, 0 ≤ s) (hS_int : Integrable id G)
    (H : Measure ℝ≥0∞) [IsProbabilityMeasure H] {ε w₀ s₀ C u : ℝ} (_hε : 0 < ε) (hC_pos : 0 < C)
    (hw₀_tail : lam_h * ((H (Set.Ici (Real.toNNReal w₀ : ℝ≥0∞))).toReal * ∫ s, s ∂G) ≤ 1 - 2 * ε)
    (hw₀_exp : 1 - ε ≤ 1 - Real.exp (-lam_h * w₀)) (hw₀_nn : 0 ≤ w₀)
    (hs₀_half : 1 / 2 ≤ G.real (Set.Iic s₀))
    (hC_eq : C * ((1 / 2) * Real.exp (-lam_h * (w₀ + s₀))) = ∫ s, s ∂G + ε / lam_h)
    (hu_nn : 0 ≤ u) :
    let μExp := TauCeti.Probability.nnrealExpMeasure lam_h
    let V : ℝ → ℝ := fun v ↦ v + if 0 < v then C else 0
    let step : ℝ≥0 × (ℝ≥0∞ × ℝ) → ℝ := fun w ↦
      if 0 < u then
        max (u + (if (Real.toNNReal u : ℝ≥0∞) ≤ w.2.1 then max w.2.2 0 else 0) - (w.1 : ℝ)) 0
      else 0
    ∫ w : ℝ≥0 × (ℝ≥0∞ × ℝ), V (step w) ∂(μExp.prod (H.prod G)) +
      (if 0 < u then ε / lam_h else 0) ≤ V u := by
  intro μExp V step
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  by_cases hu_pos : 0 < u
  · simp only [hu_pos, ↓reduceIte]
    have hV_meas : Measurable V := measurable_id.add
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
    have hstep_meas : Measurable step :=
      Measurable.ite (measurableSet_lt measurable_const measurable_const)
        ((((measurable_const.add (Measurable.ite (measurableSet_le measurable_const
          (measurable_fst.comp measurable_snd)) ((measurable_snd.comp measurable_snd).max
          measurable_const) measurable_const)).sub (NNReal.continuous_coe.measurable.comp
          measurable_fst))).max measurable_const) measurable_const
    have h_int_w : Integrable (fun w : ℝ≥0 × (ℝ≥0∞ × ℝ) ↦ V (step w))
        (μExp.prod (H.prod G)) := by
      have hS_prod : Integrable (fun w : ℝ≥0 × (ℝ≥0∞ × ℝ) ↦ max w.2.2 0) (μExp.prod (H.prod G)) :=
        ((hS_int.congr (hS_nn.mono fun s hs ↦ (max_eq_left hs).symm)).comp_snd H).comp_snd μExp
      refine integrable_of_le_of_le (hV_meas.comp hstep_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ add_nonneg (by simp [step, hu_pos])
          (by split_ifs <;> [exact hC_pos.le; exact le_rfl]))
        (Filter.Eventually.of_forall fun w ↦ ?_) (integrable_const 0)
        ((integrable_const (u + C)).add hS_prod)
      have hgn_le : step w ≤ u + max w.2.2 0 := by
        dsimp [step]; simp only [hu_pos, ↓reduceIte, max_le_iff]
        refine ⟨sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (add_le_add_right ?_ _)
          (NNReal.coe_nonneg _)), add_nonneg hu_nn (le_max_right _ 0)⟩
        split_ifs <;> [exact le_rfl; exact le_max_right _ 0]
      have hC_le : (if 0 < step w then C else 0) ≤ C := by
        split_ifs <;> [exact le_rfl; exact hC_pos.le]
      change step w + (if 0 < step w then C else 0) ≤ u + C + max w.2.2 0; linarith
    have hExp_Ioi : ∀ z : ℝ, 0 ≤ z →
        μExp.real (Set.Ioi (Real.toNNReal z)) = Real.exp (-lam_h * z) := fun z hz ↦ by
      have hpre : Real.toNNReal ⁻¹' Set.Ioi (Real.toNNReal z) = Set.Ioi z := by
        ext s; simp [Real.lt_toNNReal_iff_coe_lt, Real.coe_toNNReal z hz]
      rw [MeasureTheory.measureReal_def,
        show μExp = TauCeti.Probability.nnrealExpMeasure lam_h from rfl,
        TauCeti.Probability.nnrealExpMeasure_def,
        Measure.map_apply measurable_real_toNNReal measurableSet_Ioi, hpre,
        ← MeasureTheory.measureReal_def, TauCeti.Probability.measureReal_Ioi_expMeasure hlam z]
      simp [hz, neg_mul]
    have h_z_eval : ∀ (y : ℝ≥0∞) (s : ℝ), 0 ≤ s →
        let jmp := if (Real.toNNReal u : ℝ≥0∞) ≤ y then s else 0
        ∫ δ : ℝ≥0, V (max (u + jmp - (δ : ℝ)) 0) ∂μExp =
          (u + jmp - (1 - Real.exp (-lam_h * (u + jmp))) / lam_h) +
            C * (1 - Real.exp (-lam_h * (u + jmp))) := by
      intro y s hs jmp
      have hz_nn : 0 ≤ u + jmp := add_nonneg hu_nn (by
        by_cases hy : (Real.toNNReal u : ℝ≥0∞) ≤ y <;> simp [jmp, hy, hs])
      let z : ℝ := u + jmp
      have hset_meas : MeasurableSet {δ : ℝ≥0 | (δ : ℝ) < z} :=
        measurableSet_lt NNReal.continuous_coe.measurable measurable_const
      have hset_ae : {δ : ℝ≥0 | (δ : ℝ) < z} =ᵐ[μExp] (Set.Ioi (Real.toNNReal z))ᶜ := by
        rw [Filter.eventuallyEqSet_iff, ae_iff]
        refine measure_mono_null (fun δ hδ ↦ ?_)
          (nnrealExpMeasure_singleton (r := lam_h) (Real.toNNReal z))
        simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt, Set.mem_singleton_iff] at hδ ⊢
        by_contra hne
        have hcoe_ne : (δ : ℝ) ≠ z :=
          fun heq ↦ hne (Subtype.ext (heq.trans (Real.coe_toNNReal z hz_nn).symm))
        exact hδ ((Real.le_toNNReal_iff_coe_le hz_nn).trans
          ⟨fun hle ↦ lt_of_le_of_ne hle hcoe_ne, le_of_lt⟩ |>.symm)
      have h_ind_split : (fun δ : ℝ≥0 ↦ V (max (z - (δ : ℝ)) 0)) =
          fun δ : ℝ≥0 ↦
            max (z - (δ : ℝ)) 0 + {δ : ℝ≥0 | (δ : ℝ) < z}.indicator (fun _ ↦ C) δ := by
        ext δ
        have hpos_iff : 0 < max (z - (δ : ℝ)) 0 ↔ (δ : ℝ) < z :=
          ⟨fun h ↦ (lt_max_iff.mp h).elim (fun h' ↦ by linarith) (fun h' ↦ absurd h' (lt_irrefl 0)),
            fun h ↦ lt_max_of_lt_left (sub_pos.mpr h)⟩
        simp only [V, Set.indicator_apply, Set.mem_ofPred_eq, hpos_iff]
      have h_int_max : Integrable (fun δ : ℝ≥0 ↦ max (z - (δ : ℝ)) 0) μExp :=
        integrable_of_le_of_le (((measurable_const.sub NNReal.continuous_coe.measurable).max
          measurable_const).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun _ ↦ le_max_right _ 0)
          (Filter.Eventually.of_forall fun _ ↦ max_le (sub_le_self _ (NNReal.coe_nonneg _)) hz_nn)
          (integrable_const 0) (integrable_const z)
      rw [h_ind_split, integral_add h_int_max ((integrable_const C).indicator hset_meas),
        integral_max_sub_nnrealExpMeasure hlam hz_nn, integral_indicator_const C hset_meas,
        smul_eq_mul, MeasureTheory.measureReal_def, measure_congr hset_ae,
        ← MeasureTheory.measureReal_def, measureReal_compl measurableSet_Ioi, probReal_univ,
        hExp_Ioi z hz_nn, mul_comm C]
    have hae_ys : ∀ᵐ ys ∂(H.prod G), 0 ≤ ys.2 := by
      rw [ae_iff, show {ys : ℝ≥0∞ × ℝ | ¬ 0 ≤ ys.2} = Set.univ ×ˢ {s : ℝ | ¬ 0 ≤ s} by ext; simp,
        Measure.prod_prod, measure_univ, one_mul]; exact ae_iff.mp hS_nn
    have h_eval_ys : ∀ ys : ℝ≥0∞ × ℝ, 0 ≤ ys.2 →
        (∫ δ : ℝ≥0, V (step (δ, ys)) ∂μExp) =
          let jmp := if (Real.toNNReal u : ℝ≥0∞) ≤ ys.1 then ys.2 else 0
          (u + jmp - (1 - Real.exp (-lam_h * (u + jmp))) / lam_h) +
            C * (1 - Real.exp (-lam_h * (u + jmp))) := fun ys hys ↦ by
      simp_rw [show ∀ δ : ℝ≥0, step (δ, ys) =
        max (u + (if (Real.toNNReal u : ℝ≥0∞) ≤ ys.1 then ys.2 else 0) - (δ : ℝ)) 0 from fun δ ↦ by
        simp only [step, hu_pos, ↓reduceIte, max_eq_left hys]]
      exact h_z_eval ys.1 ys.2 hys
    have h_fub_w := integral_prod_symm _ h_int_w
    have h_int_inner := h_int_w.integral_prod_right
    have hS_max : Integrable (fun s : ℝ ↦ max s 0) G :=
      hS_int.congr (hS_nn.mono fun s hs ↦ (max_eq_left hs).symm)
    rw [h_fub_w, show V u = u + C from by simp [V, hu_pos]]
    by_cases hu_w₀ : w₀ ≤ u
    · let jmpFn : ℝ≥0∞ × ℝ → ℝ := fun ys ↦ if (Real.toNNReal u : ℝ≥0∞) ≤ ys.1 then max ys.2 0 else 0
      let indY : ℝ≥0∞ → ℝ := (Set.Ici (Real.toNNReal u : ℝ≥0∞)).indicator (fun _ ↦ (1 : ℝ))
      have hjmpFn_int : Integrable jmpFn (H.prod G) :=
        (((integrable_const (1 : ℝ)).indicator (measurableSet_Ici :
          MeasurableSet (Set.Ici (Real.toNNReal u : ℝ≥0∞)))).mul_prod hS_max).congr
          (Filter.Eventually.of_forall fun ys ↦ by
            by_cases hy : (Real.toNNReal u : ℝ≥0∞) ≤ ys.1
            · simp only [jmpFn, hy, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ici.mpr hy), one_mul]
            · simp only [jmpFn, hy, ↓reduceIte,
                Set.indicator_of_notMem (Set.mem_Ici.not.mpr hy), zero_mul])
      have hEjmp : ∫ ys : ℝ≥0∞ × ℝ, jmpFn ys ∂(H.prod G) =
          H.real (Set.Ici (Real.toNNReal u : ℝ≥0∞)) * (∫ s, s ∂G) := by
        have heq_mul : jmpFn =ᶠ[ae (H.prod G)] fun ys ↦ indY ys.1 * ys.2 :=
          hae_ys.mono fun ys hys ↦ by
            by_cases hy : (Real.toNNReal u : ℝ≥0∞) ≤ ys.1
            · simp only [jmpFn, hy, ↓reduceIte, max_eq_left hys, indY,
                Set.indicator_of_mem (Set.mem_Ici.mpr hy), one_mul]
            · simp only [jmpFn, hy, ↓reduceIte, indY,
                Set.indicator_of_notMem (Set.mem_Ici.not.mpr hy), zero_mul]
        rw [integral_congr_ae heq_mul, integral_prod_mul indY (fun s : ℝ ↦ s),
          integral_indicator_const (1 : ℝ) measurableSet_Ici, smul_eq_mul, mul_one]
      have h_mono := integral_mono_ae h_int_inner ((integrable_const _).add hjmpFn_int)
        (hae_ys.mono fun ys hys ↦ by
          change (∫ δ : ℝ≥0, V (step (δ, ys)) ∂μExp) ≤ (u + C - (1 - ε) / lam_h) + jmpFn ys
          rw [h_eval_ys ys hys]
          let jmp := if (Real.toNNReal u : ℝ≥0∞) ≤ ys.1 then ys.2 else 0
          have hjmp_nn : 0 ≤ jmp := by
            by_cases hy : (Real.toNNReal u : ℝ≥0∞) ≤ ys.1 <;> simp [jmp, hy, hys]
          have hexp_le := Real.exp_le_exp.mpr (by nlinarith : -lam_h * (u + jmp) ≤ -lam_h * w₀)
          have hdiv_le : (1 - ε) / lam_h ≤ (1 - Real.exp (-lam_h * (u + jmp))) / lam_h :=
            div_le_div_of_nonneg_right (hw₀_exp.trans (sub_le_sub_left hexp_le 1)) hlam.le
          have hC_term : C * (1 - Real.exp (-lam_h * (u + jmp))) ≤ C :=
            mul_le_of_le_one_right hC_pos.le (sub_le_self 1 (Real.exp_pos _).le)
          have : jmp = jmpFn ys := by dsimp [jmp, jmpFn]; rw [max_eq_left hys]
          rw [← this]; linarith)
      have h_rhs1 : ∫ ys : ℝ≥0∞ × ℝ, ((u + C - (1 - ε) / lam_h) + jmpFn ys) ∂(H.prod G) =
          (u + C - (1 - ε) / lam_h) + H.real (Set.Ici (Real.toNNReal u : ℝ≥0∞)) * (∫ s, s ∂G) := by
        rw [integral_add (integrable_const _) hjmpFn_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul, hEjmp]
      change (∫ ys : ℝ≥0∞ × ℝ, ∫ δ : ℝ≥0, V (step (δ, ys)) ∂μExp ∂(H.prod G)) ≤
        ∫ ys : ℝ≥0∞ × ℝ, ((u + C - (1 - ε) / lam_h) + jmpFn ys) ∂(H.prod G) at h_mono
      rw [h_rhs1] at h_mono
      have hH_le : H.real (Set.Ici (Real.toNNReal u : ℝ≥0∞)) ≤
          H.real (Set.Ici (Real.toNNReal w₀ : ℝ≥0∞)) := by
        rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top H _) (measure_mono fun y hy ↦ le_trans
          (ENNReal.coe_le_coe.mpr ((Real.le_toNNReal_iff_coe_le hu_nn).mpr
            ((Real.coe_toNNReal w₀ hw₀_nn).symm ▸ hu_w₀))) hy)
      have hEjmp_le : H.real (Set.Ici (Real.toNNReal u : ℝ≥0∞)) * (∫ s, s ∂G) ≤
          (1 - 2 * ε) / lam_h :=
        (mul_le_mul_of_nonneg_right hH_le (integral_nonneg_of_ae hS_nn)).trans
          (by rw [MeasureTheory.measureReal_def]; exact (le_div_iff₀' hlam).mpr hw₀_tail)
      have h_sub_eps : (1 - 2 * ε) / lam_h - (1 - ε) / lam_h = -(ε / lam_h) := by ring
      linarith
    · have hu_lt_w₀ : u < w₀ := lt_of_not_ge hu_w₀
      let indS : ℝ → ℝ := (Set.Iic s₀).indicator (fun _ ↦ (1 : ℝ))
      let exp0 : ℝ := Real.exp (-lam_h * (w₀ + s₀))
      have hindS_int : Integrable indS G := (integrable_const (1 : ℝ)).indicator measurableSet_Iic
      have h_mono := integral_mono_ae h_int_inner
        (((integrable_const (u + C)).add (hS_int.comp_snd H)).sub
          ((hindS_int.const_mul (C * exp0)).comp_snd H))
        (hae_ys.mono fun ys hys ↦ by
          change (∫ δ : ℝ≥0, V (step (δ, ys)) ∂μExp) ≤ (u + C) + ys.2 - (C * exp0) * indS ys.2
          rw [h_eval_ys ys hys]
          let jmp := if (Real.toNNReal u : ℝ≥0∞) ≤ ys.1 then ys.2 else 0
          have hjmp_nn : 0 ≤ jmp := by
            by_cases hy : (Real.toNNReal u : ℝ≥0∞) ≤ ys.1 <;> simp [jmp, hy, hys]
          have hjmp_le_s : jmp ≤ ys.2 := by
            by_cases hy : (Real.toNNReal u : ℝ≥0∞) ≤ ys.1 <;> simp [jmp, hy, hys]
          have h_pos_frac : 0 ≤ (1 - Real.exp (-lam_h * (u + jmp))) / lam_h :=
            div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hlam.le
          have h_exp_lb : exp0 * indS ys.2 ≤ Real.exp (-lam_h * (u + jmp)) := by
            by_cases hs : ys.2 ≤ s₀
            · rw [show indS ys.2 = 1 from Set.indicator_of_mem (Set.mem_Iic.mpr hs) _, mul_one]
              exact Real.exp_le_exp.mpr (by nlinarith)
            · simp only [indS, Set.indicator_of_notMem (show ys.2 ∉ Set.Iic s₀ from hs), mul_zero]
              exact (Real.exp_pos _).le
          have hC_b : C * (1 - Real.exp (-lam_h * (u + jmp))) ≤ C - (C * exp0) * indS ys.2 := by
            have := mul_le_mul_of_nonneg_left (sub_le_sub_left h_exp_lb 1) hC_pos.le; linarith
          linarith)
      have h_int_s2 : ∫ ys : ℝ≥0∞ × ℝ, ys.2 ∂(H.prod G) = ∫ s, s ∂G := by
        change ∫ z : ℝ≥0∞ × ℝ, id z.2 ∂(H.prod G) = _
        rw [integral_prod_symm _ (hS_int.comp_snd H)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
      have h_int_ind2 : ∫ ys : ℝ≥0∞ × ℝ, (C * exp0) * indS ys.2 ∂(H.prod G) =
          C * (exp0 * G.real (Set.Iic s₀)) := by
        rw [integral_prod_symm _ ((hindS_int.const_mul (C * exp0)).comp_snd H)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
        rw [show indS = (Set.Iic s₀).indicator (fun _ ↦ (1 : ℝ)) from rfl,
          integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]; ring
      have h_rhs_eval : ∫ ys : ℝ≥0∞ × ℝ, ((u + C) + ys.2 - (C * exp0) * indS ys.2) ∂(H.prod G) =
          u + C + (∫ s, s ∂G) - C * (exp0 * G.real (Set.Iic s₀)) := by
        have hsub := integral_sub ((integrable_const (u + C)).add (hS_int.comp_snd H))
          ((hindS_int.const_mul (C * exp0)).comp_snd H)
        have hadd := integral_add (integrable_const (u + C)) (hS_int.comp_snd H)
        change ∫ ys : ℝ≥0∞ × ℝ, ((u + C) + ys.2 - (C * exp0) * indS ys.2) ∂(H.prod G) =
          (∫ ys : ℝ≥0∞ × ℝ, ((u + C) + ys.2) ∂(H.prod G)) -
          ∫ ys : ℝ≥0∞ × ℝ, (C * exp0) * indS ys.2 ∂(H.prod G) at hsub
        change (∫ ys : ℝ≥0∞ × ℝ, ((u + C) + ys.2) ∂(H.prod G)) =
          (∫ _ : ℝ≥0∞ × ℝ, u + C ∂(H.prod G)) + ∫ ys : ℝ≥0∞ × ℝ, ys.2 ∂(H.prod G) at hadd
        rw [hsub, hadd, integral_const, probReal_univ, smul_eq_mul, one_mul, h_int_s2, h_int_ind2]
      change (∫ ys : ℝ≥0∞ × ℝ, ∫ δ : ℝ≥0, V (step (δ, ys)) ∂μExp ∂(H.prod G)) ≤
        ∫ ys : ℝ≥0∞ × ℝ, ((u + C) + ys.2 - (C * exp0) * indS ys.2) ∂(H.prod G) at h_mono
      rw [h_rhs_eval] at h_mono
      have hC_lb : ∫ s, s ∂G + ε / lam_h ≤ C * (exp0 * G.real (Set.Iic s₀)) :=
        hC_eq.symm.trans_le (mul_le_mul_of_nonneg_left (by
          rw [mul_comm exp0]; exact mul_le_mul_of_nonneg_right hs₀_half (Real.exp_pos _).le)
          hC_pos.le)
      linarith
  · have hu0 : u = 0 := le_antisymm (not_lt.mp hu_pos) hu_nn
    simp [hu0, V, step]

private lemma lyapunov_one_step_drift {lam_h : ℝ} (hlam : 0 < lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂G < ⊤)
    (H : Measure ℝ≥0∞) [IsProbabilityMeasure H]
    (hdrift : lam_h * (∫ s, s ∂G) * (H {⊤}).toReal < 1) :
    ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧ ∀ {x : ℝ}, 0 < x → ∀ n : ℕ,
      let μΔ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦
        TauCeti.Probability.nnrealExpMeasure lam_h
      let μYS : Measure (ℕ → ℝ≥0∞ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ H.prod G
      let V : ℝ → ℝ := fun u ↦ u + if 0 < u then C else 0
      Integrable (fun p ↦ V (discreteChainU x n p)) (μΔ.prod μYS) ∧
        ∫ p, V (discreteChainU x (n + 1) p) ∂(μΔ.prod μYS) +
          (ε / lam_h) * (μΔ.prod μYS).real {p | 0 < discreteChainU x n p} ≤
        ∫ p, V (discreteChainU x n p) ∂(μΔ.prod μYS) := by
  have hS_nn : ∀ᵐ s ∂G, 0 ≤ s := by
    rw [ae_iff]; exact measure_mono_null (fun s (hs : ¬ 0 ≤ s) ↦ le_of_not_ge hs) hG_pos
  have hS_int : Integrable id G :=
    ⟨aestronglyMeasurable_id, (hasFiniteIntegral_iff_ofReal hS_nn).mpr hG_fin⟩
  let δ : ℝ := 1 - lam_h * (∫ s, s ∂G) * (H {⊤}).toReal
  let ε : ℝ := min (δ / 4) (1 / 4)
  have hε : 0 < ε := lt_min (by dsimp [δ]; linarith) (by norm_num)
  have htail_Ici : Tendsto (fun w : ℝ≥0 ↦ H (Set.Ici (w : ℝ≥0∞))) atTop (𝓝 (H {⊤})) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ Filter.Eventually.of_forall fun w ↦ ha.trans_le
      (measure_mono fun y hy ↦ Set.mem_Ici.mpr ((Set.mem_singleton_iff.mp hy) ▸ le_top)),
      fun b hb ↦ ?_⟩
    rcases ((tendsto_order.mp (tendsto_measure_Ioi_atTop_singleton_top H)).2 b hb).exists with
      ⟨w₀, hw₀⟩
    exact eventually_atTop.mpr ⟨w₀ + 1, fun w hw ↦ (measure_mono fun y hy ↦
      (ENNReal.coe_lt_coe.mpr (lt_of_lt_of_le (lt_add_one w₀) hw)).trans_le hy).trans_lt hw₀⟩
  have htail_real : Tendsto (fun w : ℝ≥0 ↦ (H (Set.Ici (w : ℝ≥0∞))).toReal * (∫ s, s ∂G))
      atTop (𝓝 ((H {⊤}).toReal * (∫ s, s ∂G))) :=
    ((ENNReal.tendsto_toReal (measure_ne_top H {⊤})).comp htail_Ici).mul_const _
  have h_ev1 : ∀ᶠ w : ℝ≥0 in atTop,
      lam_h * ((H (Set.Ici (w : ℝ≥0∞))).toReal * (∫ s, s ∂G)) ≤ 1 - 2 * ε := by
    have hbound : lam_h * ((H {⊤}).toReal * (∫ s, s ∂G)) < 1 - 2 * ε := by
      have := min_le_left (δ / 4) (1 / 4 : ℝ); dsimp [δ] at *; linarith
    exact ((tendsto_const_nhds.mul htail_real).eventually_lt_const hbound).mono fun _ hw ↦ hw.le
  have hexp_lim : Tendsto (fun w : ℝ≥0 ↦ 1 - Real.exp (-lam_h * (w : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
        (NNReal.tendsto_coe_atTop.mpr tendsto_id)))
  rcases (h_ev1.and ((hexp_lim.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))).mono
    fun _ hw ↦ hw.le)).exists with ⟨w₀, hw₀_tail, hw₀_exp⟩
  have hG_Iic : Tendsto (fun n : ℕ ↦ G (Set.Iic (n : ℝ))) atTop (𝓝 (G Set.univ)) := by
    rw [show Set.univ = ⋃ n : ℕ, Set.Iic (n : ℝ) from by ext s; simp [exists_nat_ge]]
    exact tendsto_measure_iUnion_atTop fun m n hmn s hs ↦ le_trans hs (Nat.cast_le.mpr hmn)
  have hhalf : (1 / 2 : ℝ≥0∞) < G Set.univ := by
    rw [measure_univ]; exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  rcases (hG_Iic.eventually (Ioi_mem_nhds hhalf)).exists with ⟨N₀, hN₀⟩
  let s₀ : ℝ := (N₀ + 1 : ℕ)
  have hs₀_half : (1 / 2 : ℝ) ≤ G.real (Set.Iic s₀) := by
    have hsub : G (Set.Iic (N₀ : ℝ)) ≤ G (Set.Iic s₀) := measure_mono fun s hs ↦
      Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hs) (Nat.cast_le.mpr (Nat.le_succ N₀)))
    have hreal := ENNReal.toReal_mono (measure_ne_top G _) (hN₀.le.trans hsub)
    rw [← MeasureTheory.measureReal_def] at hreal
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using hreal
  let α : ℝ := (1 / 2) * Real.exp (-lam_h * ((w₀ : ℝ) + s₀))
  have hα_pos : 0 < α := by positivity
  let C : ℝ := (∫ s, s ∂G + ε / lam_h) / α
  have hC_pos : 0 < C :=
    div_pos (add_pos_of_nonneg_of_pos (integral_nonneg_of_ae hS_nn) (div_pos hε hlam)) hα_pos
  have hC_eq : C * α = ∫ s, s ∂G + ε / lam_h := by dsimp [C]; field_simp [hα_pos.ne']
  have hV_int : ∀ {x : ℝ}, 0 < x → ∀ n : ℕ,
      Integrable (fun p ↦ discreteChainU x n p + if 0 < discreteChainU x n p then C else 0)
        ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure lam_h).prod
          (Measure.infinitePi fun _ : ℕ ↦ H.prod G)) := fun {x} hx n ↦ by
    have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
    have hset : MeasurableSet {p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) | 0 < discreteChainU x n p} :=
      measurableSet_lt measurable_const (measurable_discreteChainU x n)
    exact (integrable_discreteChainU hlam G hG_pos hG_fin H hx n).add
      (((integrable_const C).indicator hset).congr (Filter.Eventually.of_forall fun p ↦ by
        by_cases hp : 0 < discreteChainU x n p <;> simp [hp]))
  refine ⟨ε, C, hε, hC_pos, fun {x} hx n ↦ ?_⟩
  intro μΔ μYS V; refine ⟨hV_int hx n, ?_⟩
  let μExp := TauCeti.Probability.nnrealExpMeasure lam_h
  have : IsProbabilityMeasure μExp := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  let μprefΔ : Measure (Fin (n + 1) → ℝ≥0) := μΔ.map (fun Δ i ↦ Δ i.1)
  let μprefYS : Measure (Fin n → ℝ≥0∞ × ℝ) := μYS.map (fun ys j ↦ ys j.1)
  have : IsProbabilityMeasure μprefΔ := (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μprefYS := (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).aemeasurable).mpr inferInstance
  let ΦΔ : (ℕ → ℝ≥0) → (Fin (n + 1) → ℝ≥0) × ℝ≥0 := fun Δ ↦ (fun i ↦ Δ i.1, Δ (n + 1))
  let ΦYS : (ℕ → ℝ≥0∞ × ℝ) → (Fin n → ℝ≥0∞ × ℝ) × (ℝ≥0∞ × ℝ) := fun ys ↦ (fun j ↦ ys j.1, ys n)
  let swap4 : ((Fin (n + 1) → ℝ≥0) × ℝ≥0) × ((Fin n → ℝ≥0∞ × ℝ) × (ℝ≥0∞ × ℝ)) →
      ((Fin (n + 1) → ℝ≥0) × (Fin n → ℝ≥0∞ × ℝ)) × (ℝ≥0 × (ℝ≥0∞ × ℝ)) :=
    fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  let Ψ : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) →
      ((Fin (n + 1) → ℝ≥0) × (Fin n → ℝ≥0∞ × ℝ)) × (ℝ≥0 × (ℝ≥0∞ × ℝ)) := swap4 ∘ Prod.map ΦΔ ΦYS
  have hΦΔ : Measurable ΦΔ :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (n + 1))
  have hΦYS : Measurable ΦYS :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).prodMk (measurable_pi_apply n)
  have hswap : Measurable swap4 :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hΨ_meas : Measurable Ψ := hswap.comp (hΦΔ.prodMap hΦYS)
  have hmap_Ψ : (μΔ.prod μYS).map Ψ = (μprefΔ.prod μprefYS).prod (μExp.prod (H.prod G)) := by
    rw [← Measure.map_map hswap (hΦΔ.prodMap hΦYS), ← Measure.map_prod_map μΔ μYS hΦΔ hΦYS,
      infinitePi_map_prefix_last μExp (n + 1), infinitePi_map_prefix_last (H.prod G) n]
    exact map_prodProdProdComm μprefΔ μExp μprefYS (H.prod G)
  have hmap_fst : (μΔ.prod μYS).map (Prod.fst ∘ Ψ) = μprefΔ.prod μprefYS := by
    rw [← Measure.map_map measurable_fst hΨ_meas, hmap_Ψ]; exact Measure.fst_prod
  let gNext : ((Fin (n + 1) → ℝ≥0) × (Fin n → ℝ≥0∞ × ℝ)) × (ℝ≥0 × (ℝ≥0∞ × ℝ)) → ℝ := fun q ↦
    let u := discreteChainUPrefix x n q.1
    if 0 < u then max (u + (if (Real.toNNReal u : ℝ≥0∞) ≤ q.2.2.1 then max q.2.2.2 0 else 0) -
      (q.2.1 : ℝ)) 0 else 0
  have hgNext_meas : Measurable gNext := by
    let Q := ((Fin (n + 1) → ℝ≥0) × (Fin n → ℝ≥0∞ × ℝ)) × (ℝ≥0 × (ℝ≥0∞ × ℝ))
    have hu : Measurable (fun q : Q ↦ discreteChainUPrefix x n q.1) :=
      (measurable_discreteChainUPrefix x n).comp measurable_fst
    exact Measurable.ite (measurableSet_lt measurable_const hu) (((hu.add (Measurable.ite
      (measurableSet_le (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp hu))
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).max measurable_const)
      measurable_const)).sub (NNReal.continuous_coe.measurable.comp
      (measurable_fst.comp measurable_snd))).max measurable_const) measurable_const
  have hV_meas : Measurable V := measurable_id.add (Measurable.ite
    (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  have hgNext_eq : ∀ p, discreteChainU x (n + 1) p = gNext (Ψ p) := fun p ↦ by
    change (if 0 < discreteChainU x n p then _ else 0) = _
    rw [discreteChainU_eq_prefix x n p]; rfl
  have hVg_int : Integrable (fun q ↦ V (gNext q))
      ((μprefΔ.prod μprefYS).prod (μExp.prod (H.prod G))) := by
    rw [← hmap_Ψ]; refine (integrable_map_measure (hV_meas.comp hgNext_meas).aestronglyMeasurable
      hΨ_meas.aemeasurable).mpr ?_
    change Integrable (fun p ↦ V (gNext (Ψ p))) (μΔ.prod μYS)
    simp_rw [← hgNext_eq]; exact hV_int hx (n + 1)
  have hV_pref_int : Integrable (fun r ↦ V (discreteChainUPrefix x n r)) (μprefΔ.prod μprefYS) := by
    rw [← hmap_fst]; refine (integrable_map_measure
      (hV_meas.comp (measurable_discreteChainUPrefix x n)).aestronglyMeasurable
      (measurable_fst.comp hΨ_meas).aemeasurable).mpr ?_
    change Integrable (fun p ↦ V (discreteChainUPrefix x n (Ψ p).1)) (μΔ.prod μYS)
    have heq_V : ∀ p, V (discreteChainUPrefix x n (Ψ p).1) = V (discreteChainU x n p) := fun p ↦ by
      change V (discreteChainUPrefix x n (fun i : Fin (n + 1) ↦ p.1 i.1,
        fun j : Fin n ↦ p.2 j.1)) = _
      rw [← discreteChainU_eq_prefix x n p]
    simp_rw [heq_V]; exact hV_int hx n
  have hLHS_fub : ∫ p, V (discreteChainU x (n + 1) p) ∂(μΔ.prod μYS) =
      ∫ r : (Fin (n + 1) → ℝ≥0) × (Fin n → ℝ≥0∞ × ℝ),
        (∫ w : ℝ≥0 × (ℝ≥0∞ × ℝ), V (gNext (r, w)) ∂(μExp.prod (H.prod G)))
          ∂(μprefΔ.prod μprefYS) := by
    have hm : ∫ p, (V ∘ gNext) (Ψ p) ∂(μΔ.prod μYS) = ∫ q, (V ∘ gNext) q ∂((μΔ.prod μYS).map Ψ) :=
      (integral_map hΨ_meas.aemeasurable (hV_meas.comp hgNext_meas).aestronglyMeasurable).symm
    simp_rw [hgNext_eq]; change ∫ p, (V ∘ gNext) (Ψ p) ∂(μΔ.prod μYS) = _
    rw [hm, hmap_Ψ]; exact integral_prod _ hVg_int
  have hV_pref_eq : ∫ p, V (discreteChainU x n p) ∂(μΔ.prod μYS) =
      ∫ r : (Fin (n + 1) → ℝ≥0) × (Fin n → ℝ≥0∞ × ℝ),
        V (discreteChainUPrefix x n r) ∂(μprefΔ.prod μprefYS) := by
    have hm : ∫ p, (V ∘ discreteChainUPrefix x n) ((Prod.fst ∘ Ψ) p) ∂(μΔ.prod μYS) =
        ∫ r, (V ∘ discreteChainUPrefix x n) r ∂((μΔ.prod μYS).map (Prod.fst ∘ Ψ)) :=
      (integral_map (measurable_fst.comp hΨ_meas).aemeasurable
        (hV_meas.comp (measurable_discreteChainUPrefix x n)).aestronglyMeasurable).symm
    have heq_p : ∀ p, discreteChainU x n p = discreteChainUPrefix x n ((Prod.fst ∘ Ψ) p) := fun p ↦
      discreteChainU_eq_prefix x n p
    simp_rw [heq_p]
    change ∫ p, (V ∘ discreteChainUPrefix x n) ((Prod.fst ∘ Ψ) p) ∂(μΔ.prod μYS) = _
    rw [hm, hmap_fst]; rfl
  have hP_pref_eq : (μΔ.prod μYS).real {p | 0 < discreteChainU x n p} =
      (μprefΔ.prod μprefYS).real {r | 0 < discreteChainUPrefix x n r} := by
    rw [show {p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ) | 0 < discreteChainU x n p} =
        (Prod.fst ∘ Ψ) ⁻¹' {r | 0 < discreteChainUPrefix x n r} from by
      ext p; simp [discreteChainU_eq_prefix x n p]; rfl,
      MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      ← Measure.map_apply (measurable_fst.comp hΨ_meas)
        (measurableSet_lt measurable_const (measurable_discreteChainUPrefix x n)), hmap_fst]
  have hset_meas : MeasurableSet {r : (Fin (n + 1) → ℝ≥0) × (Fin n → ℝ≥0∞ × ℝ) |
      0 < discreteChainUPrefix x n r} :=
    measurableSet_lt measurable_const (measurable_discreteChainUPrefix x n)
  have hind_int : Integrable (fun r ↦ if 0 < discreteChainUPrefix x n r then ε / lam_h else 0)
      (μprefΔ.prod μprefYS) :=
    (integrable_const (ε / lam_h)).indicator hset_meas |>.congr
      (Filter.Eventually.of_forall fun r ↦ by simp [Set.indicator_apply])
  have houter := integral_mono hVg_int.integral_prod_left (hV_pref_int.sub hind_int) fun r ↦ by
    have hr_nn : 0 ≤ discreteChainUPrefix x n r := by
      have h1 := discreteChainU_nonneg (x := x) n
        (fun k ↦ if hk : k < n + 1 then r.1 ⟨k, hk⟩ else 0,
         fun k ↦ if hk : k < n then r.2 ⟨k, hk⟩ else (0, 0))
      rwa [discreteChainU_eq_prefix,
        show (fun i : Fin (n + 1) ↦ if hi : (i.1 : ℕ) < n + 1 then r.1 ⟨i.1, hi⟩ else 0) = r.1
          from funext fun i ↦ by simp only [Fin.isLt, ↓reduceDIte],
        show (fun j : Fin n ↦ if hj : (j.1 : ℕ) < n then r.2 ⟨j.1, hj⟩ else (0, 0)) = r.2
          from funext fun j ↦ by simp only [Fin.isLt, ↓reduceDIte]] at h1
    exact le_sub_iff_add_le.mpr (lyapunov_one_step_kernel hlam G hS_nn hS_int H hε hC_pos
      (by simpa [Real.toNNReal_coe] using hw₀_tail) hw₀_exp w₀.2 hs₀_half hC_eq hr_nn)
  have h_sub_eval : ∫ r, (V (discreteChainUPrefix x n r) -
        if 0 < discreteChainUPrefix x n r then ε / lam_h else 0) ∂(μprefΔ.prod μprefYS) =
      ∫ r, V (discreteChainUPrefix x n r) ∂(μprefΔ.prod μprefYS) -
        (ε / lam_h) * (μprefΔ.prod μprefYS).real {r | 0 < discreteChainUPrefix x n r} := by
    rw [integral_sub hV_pref_int hind_int,
      show (fun r ↦ if 0 < discreteChainUPrefix x n r then ε / lam_h else 0) =
        {r | 0 < discreteChainUPrefix x n r}.indicator (fun _ ↦ ε / lam_h) from by
        ext r; simp [Set.indicator_apply],
      integral_indicator_const (ε / lam_h) hset_meas, smul_eq_mul, mul_comm]
  change (∫ r, ∫ w, V (gNext (r, w)) ∂(μExp.prod (H.prod G)) ∂(μprefΔ.prod μprefYS)) ≤
    ∫ r, (V (discreteChainUPrefix x n r) -
      if 0 < discreteChainUPrefix x n r then ε / lam_h else 0) ∂(μprefΔ.prod μprefYS) at houter
  rw [h_sub_eval] at houter; rw [hLHS_fub, hV_pref_eq, hP_pref_eq]; linarith

/-- **Equation (5) linear-in-`x` busy-period bound (, `SyS.tex`,
lines 1408–1417)**: under the asymptotic drift condition
$\lambda_h \cdot \mathbb{E}[S] \cdot H(\{\infty\}) < 1$ and finite mean service
$\mathbb{E}[S] < \infty$, there exist constants $A, B_{\mathrm{const}} \ge 0$ independent of $x$
such that for every initial workload $x > 0$, the homogeneous `M/G/1+H` baseline model satisfies
$\mathbb{E}[T_0(x)] \le A x + B_{\mathrm{const}} < \infty$. -/
theorem exists_linear_bound_lintegral_hitZero_of_drift {lam_h : ℝ} (hlam : 0 < lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂G < ⊤) (H : Measure ℝ≥0∞) [IsProbabilityMeasure H]
    (hdrift : lam_h * (∫ s, s ∂G) * (H {⊤}).toReal < 1) :
    ∃ (A B_const : ℝ≥0), ∀ {x : ℝ} (hx : 0 < x),
      ∫⁻ ω, (homogImpatientBaselineModel lam_h hlam G hG_pos H hx).hitZero ω
          ∂(homogImpatientBaselineModel lam_h hlam G hG_pos H hx).P ≤
        ENNReal.ofReal ((A : ℝ) * x + B_const) := by
  rcases lyapunov_one_step_drift hlam G hG_pos hG_fin H hdrift with ⟨ε, C, hε, hC, hstep⟩
  have hS_nn : ∀ᵐ s ∂G, 0 ≤ s := by
    rw [ae_iff]; exact measure_mono_null (fun s (hs : ¬ 0 ≤ s) ↦ le_of_not_ge hs) hG_pos
  have hS_int : Integrable id G :=
    ⟨aestronglyMeasurable_id, (hasFiniteIntegral_iff_ofReal hS_nn).mpr hG_fin⟩
  have hES_nn : 0 ≤ ∫ s, s ∂G := integral_nonneg_of_ae hS_nn
  let A_r : ℝ := 1 + (∫ s, s ∂G) * (lam_h / ε); let B_r : ℝ := (∫ s, s ∂G) * (lam_h / ε) * C
  refine ⟨⟨A_r, by positivity⟩, ⟨B_r, by positivity⟩, fun {x} hx ↦ ?_⟩
  let B := homogImpatientBaselineModel lam_h hlam G hG_pos H hx
  let μΔ : Measure (ℕ → ℝ≥0) :=
    Measure.infinitePi fun _ ↦ TauCeti.Probability.nnrealExpMeasure lam_h
  let μYS : Measure (ℕ → ℝ≥0∞ × ℝ) := Measure.infinitePi fun _ ↦ H.prod G
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  let V : ℝ → ℝ := fun u ↦ u + if 0 < u then C else 0
  have hsum_real : ∀ N : ℕ, (ε / lam_h) * ∑ n ∈ Finset.range N,
      (μΔ.prod μYS).real {p | 0 < discreteChainU x n p} ≤ x + C := fun N ↦ by
    have htele : (ε / lam_h) * ∑ n ∈ Finset.range N,
        (μΔ.prod μYS).real {p | 0 < discreteChainU x n p} ≤
        ∫ p, V (discreteChainU x 0 p) ∂(μΔ.prod μYS) -
          ∫ p, V (discreteChainU x N p) ∂(μΔ.prod μYS) := by
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add]; linarith [(hstep hx m).2]
    have hV_N_nn : 0 ≤ ∫ p, V (discreteChainU x N p) ∂(μΔ.prod μYS) := integral_nonneg fun p ↦
      add_nonneg (discreteChainU_nonneg N p) (by split_ifs <;> [exact hC.le; exact le_rfl])
    have hV0_le : ∫ p, V (discreteChainU x 0 p) ∂(μΔ.prod μYS) ≤ x + C := by
      calc ∫ p, V (discreteChainU x 0 p) ∂(μΔ.prod μYS)
          ≤ ∫ _ : (ℕ → ℝ≥0) × (ℕ → ℝ≥0∞ × ℝ), (x + C) ∂(μΔ.prod μYS) :=
            integral_mono (hstep hx 0).1 (integrable_const _) fun p ↦ by
              have h0 : discreteChainU x 0 p ≤ x :=
                max_le (sub_le_self x (NNReal.coe_nonneg _)) hx.le
              have hc : (if 0 < discreteChainU x 0 p then C else 0) ≤ C := by
                split_ifs <;> [exact le_rfl; exact hC.le]
              dsimp [V]; linarith
        _ = x + C := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have htsum_le : ∑' n : ℕ, B.P {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω} ≤
      ENNReal.ofReal ((lam_h / ε) * (x + C)) := by
    refine le_of_tendsto ((ENNReal.hasSum_iff_tendsto_nat _).mp CompleteLattice.summable.hasSum)
      (Filter.Eventually.of_forall fun N ↦ ?_)
    have hprob : ∀ n, B.P {ω | (B.T n ω : ℝ≥0∞) ≤ B.hitZero ω} =
        ENNReal.ofReal ((μΔ.prod μYS).real {p | 0 < discreteChainU x n p}) := fun n ↦ by
      rw [homog_hitZero_prob_eq_discreteChainU hlam G hG_pos H hx n,
        MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hprob]; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal <| ((le_div_iff₀' (div_pos hε hlam)).mpr (hsum_real N)).trans_eq
      (by field_simp [hε.ne', hlam.ne'])
  refine (lintegral_hitZero_le_add_sum B (fun _ ↦ rfl)).trans ?_
  have hES_eq : ∫⁻ s, ENNReal.ofReal s ∂G = ENNReal.ofReal (∫ s, s ∂G) :=
    (ofReal_integral_eq_lintegral_ofReal hS_int hS_nn).symm
  rw [hES_eq]; refine (add_le_add_right (mul_le_mul_right htsum_le _) _).trans ?_
  rw [← ENNReal.ofReal_mul hES_nn, ← ENNReal.ofReal_add hx.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change x + (∫ s, s ∂G) * ((lam_h / ε) * (x + C)) ≤ A_r * x + B_r; dsimp [A_r, B_r]; linarith

/-- Finite expected busy period for `homogImpatientBaselineModel` under the eq. (5) drift condition
$\lambda_h \cdot \mathbb{E}[S] \cdot H(\{\infty\}) < 1$. -/
theorem lintegral_hitZero_homogImpatient_lt_top_of_drift {lam_h : ℝ} (hlam : 0 < lam_h)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG_pos : G (Set.Iic 0) = 0)
    (hG_fin : ∫⁻ s, ENNReal.ofReal s ∂G < ⊤) (H : Measure ℝ≥0∞) [IsProbabilityMeasure H]
    (hdrift : lam_h * (∫ s, s ∂G) * (H {⊤}).toReal < 1) {x : ℝ} (hx : 0 < x) :
    ∫⁻ ω, (homogImpatientBaselineModel lam_h hlam G hG_pos H hx).hitZero ω
        ∂(homogImpatientBaselineModel lam_h hlam G hG_pos H hx).P < ⊤ := by
  rcases exists_linear_bound_lintegral_hitZero_of_drift hlam G hG_pos hG_fin H hdrift with
    ⟨A, B_const, hbound⟩; exact (hbound hx).trans_lt ENNReal.ofReal_lt_top

end Papers.arxiv_2607_29439
