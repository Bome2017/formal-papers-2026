module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds",
   arXiv:2606.07459 (v1), https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07459.Delocalized
public import Papers.arxiv_2606_07459.RandomGraphDelocalization

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Random Graph Family Sparsification Corollaries and Joint Non-Vacuity

Finite-$n$ random-graph sparsification corollaries, the Erdős–Rényi and balanced Stochastic
Block Model rows of
`\label{prop:resolvent-families}`, and an intended-domain joint non-vacuity benchmark on
`rooksGraphEightFour` ($K_8 \square K_4$) of Joshua Steier, *Adjacency Spectral Radius Under
Laplacian Sparsification: Deterministic and Probabilistic Bounds* (`arXiv:2606.07459v1`),
formalized in Lean under standard Lean axioms.

## Main declarations
- **Two-stage joint random-graph + Spielman–Srivastava measure**: `JointSSOutcome`,
  `instMeasurableSpaceJointSSOutcome`, `instDiscreteMeasurableSpaceJointSSOutcome`,
  `jointSSKernel`, `jointSSKernel_def`, `jointSSKernel_of_connected`,
  `jointSSKernel_of_not_connected`, `instIsProbabilityMeasureJointSSKernel`,
  `jointSSMeasure`, `jointSSMeasure_def`, `instIsProbabilityMeasureJointSSMeasure`,
  `map_graph_jointSSMeasure`, `jointSSKernel_real_fiber`, `jointSSMeasure_real_ge_of_cond`.
- **Erdős–Rényi sparsification corollaries**:
  `er_delocalized_distortion_cond_probReal_ge`, `er_delocalized_distortion_joint_probReal_ge`,
  `er_delocalized_distortion_absorbed_joint_probReal_ge`.
- **Balanced SBM spectral $\Theta(n p)$ bounds and sparsification corollaries**:
  `sbm_theta_np_spectral_and_delocalized_probReal_ge`,
  `sbm_delocalized_distortion_joint_probReal_ge`,
  `sbm_delocalized_distortion_absorbed_joint_probReal_ge`,
  `tendsto_sbm_delocalized_distortion_joint_probReal`.
- **Resolvent condition rows for Erdős–Rényi and balanced SBM**:
  `er_resolventThreshold_probReal_ge`, `sbm_resolventThreshold_probReal_ge`,
  `sbm_two_community_resolventThreshold_probReal_ge`.
- **Joint intended-domain non-vacuity**:
  `rooksGraphEightFour_joint_sparsifier_and_distortion_nonvacuity`.

## Source correspondence
- `\label{cor:er}`: `er_delocalized_distortion_cond_probReal_ge`,
  `er_delocalized_distortion_joint_probReal_ge`,
  `er_delocalized_distortion_absorbed_joint_probReal_ge`.
- `\label{lem:sbm-spectral}` & `\label{cor:sbm}`:
  `sbm_theta_np_spectral_and_delocalized_probReal_ge`,
  `sbm_delocalized_distortion_joint_probReal_ge`,
  `sbm_delocalized_distortion_absorbed_joint_probReal_ge`,
  `tendsto_sbm_delocalized_distortion_joint_probReal`.
- `\label{prop:resolvent-families}` (Erdős–Rényi and balanced SBM rows):
  `er_resolventThreshold_probReal_ge`, `sbm_resolventThreshold_probReal_ge`,
  `sbm_two_community_resolventThreshold_probReal_ge`.

## Formalization Notes
None in `\label{cor:er}`, or in the Erdős–Rényi
and balanced SBM rows of `\label{prop:resolvent-families}`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_07459

/-! ### 1. Two-Stage Joint Probability Space (`G` Draw + Spielman–Srivastava Sampling) -/

section JointSSMeasure

/-- Joint outcome space for drawing a random graph `graph : SimpleGraph V` followed by `q` i.i.d.
Spielman–Srivastava edge draws (`sample = some ω` when `graph` is connected, `none` when
disconnected so every fiber is nonempty). Dedicated `structure` avoids polluting `Sigma` with a
global `⊤` `MeasurableSpace`. -/
@[ext] structure JointSSOutcome (V : Type*) [Fintype V] (q : ℕ) where
  /-- Drawn simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Optional tuple of `q` edge draws in `GraphEdge graph`. -/
  sample : Option (Fin q → GraphEdge graph)

/-- Discrete measurable space on the finite two-stage outcome space `JointSSOutcome V q`. -/
instance instMeasurableSpaceJointSSOutcome (V : Type*) [Fintype V] (q : ℕ) :
    MeasurableSpace (JointSSOutcome V q) := ⊤

/-- Every subset of `JointSSOutcome V q` is measurable. -/
instance instDiscreteMeasurableSpaceJointSSOutcome (V : Type*) [Fintype V] (q : ℕ) :
    DiscreteMeasurableSpace (JointSSOutcome V q) := ⟨fun _ ↦ trivial⟩

/-- Conditional Spielman–Srivastava transition kernel given a drawn graph `G : SimpleGraph V`:
pushes `ssSampleMeasure hG q` forward along `ω ↦ ⟨G, some ω⟩` when `hG : G.Connected`, and places
a point mass at `⟨G, none⟩` when `G` is disconnected. -/
noncomputable def jointSSKernel {V : Type*} [Fintype V] [Nontrivial V] (q : ℕ)
    (G : SimpleGraph V) : Measure (JointSSOutcome V q) :=
  let _ := Classical.propDecidable G.Connected
  if hG : G.Connected then
    (ssSampleMeasure hG q).map (fun ω ↦ (⟨G, some ω⟩ : JointSSOutcome V q))
  else
    Measure.dirac (⟨G, none⟩ : JointSSOutcome V q)

theorem jointSSKernel_def {V : Type*} [Fintype V] [Nontrivial V] (q : ℕ) (G : SimpleGraph V) :
    jointSSKernel q G =
      (let _ := Classical.propDecidable G.Connected
       if hG : G.Connected then
         (ssSampleMeasure hG q).map (fun ω ↦ (⟨G, some ω⟩ : JointSSOutcome V q))
       else
         Measure.dirac (⟨G, none⟩ : JointSSOutcome V q)) := by rfl

@[simp]
theorem jointSSKernel_of_connected {V : Type*} [Fintype V] [Nontrivial V] (q : ℕ)
    {G : SimpleGraph V} (hG : G.Connected) :
    jointSSKernel q G =
      (ssSampleMeasure hG q).map (fun ω ↦ (⟨G, some ω⟩ : JointSSOutcome V q)) := by
  dsimp [jointSSKernel]; split_ifs; rfl

@[simp]
theorem jointSSKernel_of_not_connected {V : Type*} [Fintype V] [Nontrivial V] (q : ℕ)
    {G : SimpleGraph V} (hG : ¬ G.Connected) :
    jointSSKernel q G = Measure.dirac (⟨G, none⟩ : JointSSOutcome V q) := by
  dsimp [jointSSKernel]; split_ifs; rfl

/-- `jointSSKernel q G` is a probability measure for every `G : SimpleGraph V`. -/
instance instIsProbabilityMeasureJointSSKernel {V : Type*} [Fintype V] [Nontrivial V] (q : ℕ)
    (G : SimpleGraph V) : IsProbabilityMeasure (jointSSKernel q G) := by
  by_cases hG : G.Connected
  · rw [jointSSKernel_of_connected q hG]
    exact ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  · rw [jointSSKernel_of_not_connected q hG]; infer_instance

/-- Two-stage joint probability measure on `JointSSOutcome V q` obtained by drawing `G` from `μG`
and conditionally drawing `q` Spielman–Srivastava edge samples via `jointSSKernel q G`. -/
noncomputable def jointSSMeasure {V : Type*} [Fintype V] [Nontrivial V]
    (μG : Measure (SimpleGraph V)) (q : ℕ) : Measure (JointSSOutcome V q) :=
  μG.bind (jointSSKernel q)

theorem jointSSMeasure_def {V : Type*} [Fintype V] [Nontrivial V]
    (μG : Measure (SimpleGraph V)) (q : ℕ) :
    jointSSMeasure μG q = μG.bind (jointSSKernel q) := by rfl

/-- `jointSSMeasure μG q` is a probability measure whenever `μG` is a probability measure. -/
instance instIsProbabilityMeasureJointSSMeasure {V : Type*} [Fintype V] [Nontrivial V]
    (μG : Measure (SimpleGraph V)) [IsProbabilityMeasure μG] (q : ℕ) :
    IsProbabilityMeasure (jointSSMeasure μG q) := by
  refine ⟨?_⟩
  rw [jointSSMeasure_def, Measure.bind_apply MeasurableSet.univ
    (Measurable.of_discrete.aemeasurable)]
  simp only [measure_univ, lintegral_const, one_mul]

/-- The first marginal of `jointSSMeasure μG q` under `JointSSOutcome.graph` recovers `μG`. -/
@[simp]
theorem map_graph_jointSSMeasure {V : Type*} [Fintype V] [Nontrivial V]
    (μG : Measure (SimpleGraph V)) (q : ℕ) :
    (jointSSMeasure μG q).map JointSSOutcome.graph = μG := by
  rw [jointSSMeasure_def, Measure.map_bind Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  have hker : (fun G : SimpleGraph V ↦
      (jointSSKernel q G).map JointSSOutcome.graph) = Measure.dirac := by
    ext G s hs
    by_cases hG : G.Connected
    · rw [jointSSKernel_of_connected q hG,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Function.comp_def, Measure.map_const, measure_univ, one_smul]
    · rw [jointSSKernel_of_not_connected q hG, Measure.map_apply Measurable.of_discrete hs,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Measure.dirac_apply' _ hs]
      rfl
  rw [hker, Measure.bind_dirac]

/-- Conditional fiber evaluation of `jointSSKernel q G` on a connected graph `G`. -/
theorem jointSSKernel_real_fiber {V : Type*} [Fintype V] [Nontrivial V] {q : ℕ}
    {G : SimpleGraph V} (hG : G.Connected)
    (P : ∀ G' : SimpleGraph V, G'.Connected → (Fin q → GraphEdge G') → Prop) :
    (jointSSKernel q G).real
        {x : JointSSOutcome V q |
          ∃ (hG' : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
            x.sample = some ω ∧ P x.graph hG' ω} =
      (ssSampleMeasure hG q).real {ω | P G hG ω} := by
  rw [jointSSKernel_of_connected q hG, measureReal_def, measureReal_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, _, hsome, hP⟩ ↦ by cases Option.some.inj hsome; exact hP,
    fun hP ↦ ⟨hG, ω, rfl, hP⟩⟩

/-- **General two-stage conditioning / Fubini composition bound**:
if `μG` assigns probability at least `1 - δ₁` to a good event `GoodGraph` of connected graphs, and
for every `G` with `hG : G.Connected` and `GoodGraph G` the Spielman–Srivastava measure
`ssSampleMeasure hG q` assigns probability at least `1 - δ₂` to `GoodSS G hG`, then for `0 ≤ δ₁`
and `0 ≤ δ₂` the joint measure `jointSSMeasure μG q` assigns probability at least `1 - δ₁ - δ₂` to
the joint event. -/
theorem jointSSMeasure_real_ge_of_cond {V : Type*} [Fintype V] [Nontrivial V]
    (μG : Measure (SimpleGraph V)) [IsProbabilityMeasure μG] {q : ℕ}
    {GoodGraph : SimpleGraph V → Prop}
    {GoodSS : ∀ G : SimpleGraph V, G.Connected → (Fin q → GraphEdge G) → Prop}
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hG_prob : 1 - δ₁ ≤ μG.real {G : SimpleGraph V | G.Connected ∧ GoodGraph G})
    (hSS_prob : ∀ (G : SimpleGraph V) (hG : G.Connected), GoodGraph G →
      1 - δ₂ ≤ (ssSampleMeasure hG q).real {ω | GoodSS G hG ω}) :
    1 - δ₁ - δ₂ ≤ (jointSSMeasure μG q).real
      {x : JointSSOutcome V q |
        ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
          x.sample = some ω ∧ GoodGraph x.graph ∧ GoodSS x.graph hG ω} := by
  by_cases hδ₂_gt : 1 < δ₂
  · exact (by linarith : 1 - δ₁ - δ₂ ≤ 0).trans measureReal_nonneg
  push Not at hδ₂_gt
  by_cases hδ₁_gt : 1 < δ₁
  · exact (by linarith : 1 - δ₁ - δ₂ ≤ 0).trans measureReal_nonneg
  push Not at hδ₁_gt
  set S_G : Set (SimpleGraph V) := {G | G.Connected ∧ GoodGraph G}
  set E : Set (JointSSOutcome V q) :=
    {x | ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
      x.sample = some ω ∧ GoodGraph x.graph ∧ GoodSS x.graph hG ω}
  have hfib_le : ∀ G ∈ S_G, ENNReal.ofReal (1 - δ₂) ≤ jointSSKernel q G E := by
    rintro G ⟨hG, hGood⟩
    have hcond : 1 - δ₂ ≤ (ssSampleMeasure hG q).real {ω | GoodGraph G ∧ GoodSS G hG ω} := by
      have heq : {ω : Fin q → GraphEdge G | GoodGraph G ∧ GoodSS G hG ω} =
          {ω | GoodSS G hG ω} := by ext ω; simp [hGood]
      rw [heq]; exact hSS_prob G hG hGood
    rw [← jointSSKernel_real_fiber (q := q) hG (fun G' hG' ω ↦ GoodGraph G' ∧ GoodSS G' hG' ω),
      measureReal_def] at hcond
    exact (ENNReal.ofReal_le_ofReal hcond).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hbind : ENNReal.ofReal (1 - δ₂) * ENNReal.ofReal (1 - δ₁) ≤ jointSSMeasure μG q E := by
    rw [jointSSMeasure_def, Measure.bind_apply MeasurableSet.of_discrete
      Measurable.of_discrete.aemeasurable]
    calc ENNReal.ofReal (1 - δ₂) * ENNReal.ofReal (1 - δ₁)
        ≤ ENNReal.ofReal (1 - δ₂) * μG S_G := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [measureReal_def] at hG_prob
          exact (ENNReal.ofReal_le_ofReal hG_prob).trans_eq
            (ENNReal.ofReal_toReal (measure_ne_top μG S_G))
      _ = ∫⁻ _G in S_G, ENNReal.ofReal (1 - δ₂) ∂μG :=
          (setLIntegral_const S_G (ENNReal.ofReal (1 - δ₂))).symm
      _ ≤ ∫⁻ G in S_G, jointSSKernel q G E ∂μG := setLIntegral_mono Measurable.of_discrete hfib_le
      _ ≤ ∫⁻ G, jointSSKernel q G E ∂μG := setLIntegral_le_lintegral S_G _
  have hprod : 1 - δ₁ - δ₂ ≤ (1 - δ₂) * (1 - δ₁) := by nlinarith
  rw [← ENNReal.ofReal_mul (by linarith)] at hbind
  rw [measureReal_def]
  exact hprod.trans ((ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hbind))

end JointSSMeasure

/-! ### 2. Erdős–Rényi Sparsification Corollaries -/

section ErdosRenyiCorollaries

theorem er_tau_le_np {n p : ℝ} (hn : 2 ≤ n) (hreg : 2500 * Real.log n ≤ n * p) :
    12.5 * (4 * Real.sqrt (n * p * Real.log n)) ≤ n * p := by
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hnp : 0 < n * p := by linarith
  have hsq : (12.5 * (4 * Real.sqrt (n * p * Real.log n))) ^ 2 ≤ (n * p) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hreg hnp.le]
  exact (sq_le_sq₀ (by positivity) hnp.le).mp hsq

private lemma three_le_of_four_log_le_mul {n : ℕ} {p : unitInterval} (hn2 : 2 ≤ n)
    (hreg : 4 * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ)) : 3 ≤ n := by
  by_contra hn_lt3
  have hn_eq2 : n = 2 := by omega
  have hlog2_gt : (11 / 20 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : (49 / 60 : ℝ) ≤ Real.exp (-(11 / 60 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(11 / 60 : ℝ))]
    have h3 : (49 / 60 : ℝ) ^ 3 ≤ Real.exp (-(11 / 20 : ℝ)) := by
      have hcb := pow_le_pow_left₀ (by norm_num) h1 3
      rwa [← Real.exp_nat_mul, show (3 : ℕ) * -(11 / 60 : ℝ) = -(11 / 20 : ℝ) by norm_num] at hcb
    rw [← neg_neg (11 / 20 : ℝ), Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [show (1 / 2 : ℝ) ≤ (49 / 60 : ℝ) ^ 3 by norm_num]
  have hreg2 : 4 * Real.log 2 ≤ 2 * (p : ℝ) := by simpa [hn_eq2] using hreg
  linarith [p.2.2]

private lemma er_distortion_algebra {n Δ δ p c ε : ℝ} (hn : 3 ≤ n) (hp_pos : 0 < p) (hp1 : p ≤ 1)
    (hc : 4 ≤ c) (hε0 : 0 < ε) (hΔ_lo : (23 / 25) * (n * p) - p ≤ Δ)
    (hΔ_hi : Δ ≤ (27 / 25) * (n * p)) (hδ_lo : (21 / 25) * (n * p) ≤ δ) :
    4 * 4 * ε * Δ * Real.sqrt (Real.log n) / Real.sqrt (c * n) +
        8 * ε ^ 2 * Δ ^ 2 / (c * δ) ≤
      (432 / 25) * (ε / Real.sqrt c) * Real.sqrt (n * p * Real.log n) +
        (1944 / 175) * (ε ^ 2 / c) * (n * p) ∧
    4 * 4 * ε * Δ * Real.sqrt (Real.log n) / Real.sqrt (c * n) +
        8 * ε ^ 2 * Δ ^ 2 / (c * δ) ≤
      26 * (ε / Real.sqrt c) * Real.sqrt (Δ * Real.log n) +
        (72 / 7) * (ε ^ 2 / c) * Δ := by
  have hn_pos : 0 < n := by linarith
  have hc_pos : 0 < c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hnp_pos : 0 < n * p := mul_pos hn_pos hp_pos
  have hδ_pos : 0 < δ := (by positivity : 0 < (21 / 25) * (n * p)).trans_le hδ_lo
  have hΔ_pos : 0 < Δ := by
    have h3p : 3 * p ≤ n * p := mul_le_mul_of_nonneg_right hn hp_pos.le
    linarith
  have hnp_div_sn : n * p / Real.sqrt n ≤ Real.sqrt (n * p) := by
    refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hnp_pos.le, div_le_iff₀ hn_pos]
    nlinarith [mul_le_mul_of_nonneg_left hp1 (mul_nonneg hn_pos.le hnp_pos.le)]
  have hfo_np : 4 * 4 * ε * Δ * Real.sqrt (Real.log n) / Real.sqrt (c * n) ≤
      (432 / 25) * (ε / Real.sqrt c) * Real.sqrt (n * p * Real.log n) := by
    rw [Real.sqrt_mul hc_pos.le n, Real.sqrt_mul hnp_pos.le]
    calc 4 * 4 * ε * Δ * Real.sqrt (Real.log n) / (Real.sqrt c * Real.sqrt n)
        ≤ 4 * 4 * ε * ((27 / 25) * (n * p)) * Real.sqrt (Real.log n) /
            (Real.sqrt c * Real.sqrt n) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΔ_hi (by positivity)) (Real.sqrt_nonneg _)) (by positivity)
      _ = (432 / 25) * (ε / Real.sqrt c) * (n * p / Real.sqrt n) * Real.sqrt (Real.log n) := by
          field_simp [hsc_pos.ne', hsn_pos.ne']; ring
      _ ≤ (432 / 25) * (ε / Real.sqrt c) * (Real.sqrt (n * p) * Real.sqrt (Real.log n)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnp_div_sn (by positivity))
            (Real.sqrt_nonneg _)
  have hrem_np : 8 * ε ^ 2 * Δ ^ 2 / (c * δ) ≤ (1944 / 175) * (ε ^ 2 / c) * (n * p) := by
    calc 8 * ε ^ 2 * Δ ^ 2 / (c * δ)
        ≤ 8 * ε ^ 2 * ((27 / 25) * (n * p)) ^ 2 / (c * ((21 / 25) * (n * p))) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hΔ_pos.le hΔ_hi 2) (by positivity)) (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hδ_lo hc_pos.le))
      _ = (1944 / 175) * (ε ^ 2 / c) * (n * p) := by field_simp [hc_pos.ne', hnp_pos.ne']; ring
  have hΔ_div_sn : Δ / Real.sqrt n ≤ (6 / 5) * Real.sqrt Δ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt hn_pos.le, mul_pow, Real.sq_sqrt hΔ_pos.le, div_le_iff₀ hn_pos]
    have hΔ_le : Δ ≤ (27 / 25) * n := hΔ_hi.trans (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hΔ_le hΔ_pos.le]
  have hfo_Δ : 4 * 4 * ε * Δ * Real.sqrt (Real.log n) / Real.sqrt (c * n) ≤
      26 * (ε / Real.sqrt c) * Real.sqrt (Δ * Real.log n) := by
    rw [Real.sqrt_mul hc_pos.le n, Real.sqrt_mul hΔ_pos.le]
    calc 4 * 4 * ε * Δ * Real.sqrt (Real.log n) / (Real.sqrt c * Real.sqrt n)
        = 16 * (ε / Real.sqrt c) * (Δ / Real.sqrt n) * Real.sqrt (Real.log n) := by
          field_simp [hsc_pos.ne', hsn_pos.ne']; ring
      _ ≤ 16 * (ε / Real.sqrt c) * ((6 / 5) * Real.sqrt Δ) * Real.sqrt (Real.log n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_div_sn (by positivity))
            (Real.sqrt_nonneg _)
      _ ≤ 26 * (ε / Real.sqrt c) * (Real.sqrt Δ * Real.sqrt (Real.log n)) := by
          nlinarith [show 0 ≤ (ε / Real.sqrt c) * (Real.sqrt Δ * Real.sqrt (Real.log n)) by
            positivity]
  have hrem_Δ : 8 * ε ^ 2 * Δ ^ 2 / (c * δ) ≤ (72 / 7) * (ε ^ 2 / c) * Δ := by
    calc 8 * ε ^ 2 * Δ ^ 2 / (c * δ)
        ≤ 8 * ε ^ 2 * Δ ^ 2 / (c * ((7 / 9) * Δ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith : (7 / 9) * Δ ≤ δ) hc_pos.le)
      _ = (72 / 7) * (ε ^ 2 / c) * Δ := by field_simp [hc_pos.ne', hΔ_pos.ne']; ring
  exact ⟨add_le_add hfo_np hrem_np, add_le_add hfo_Δ hrem_Δ⟩

/-- **Conditional fiberwise Erdős–Rényi distortion guarantee**:
for any connected graph `G` satisfying the high-probability Erdős–Rényi degree, spectral-gap, and
`4`-delocalization conditions (`Δ(G) ≤ (n - 1) p + τ`, `n p - 2 τ < adjSpectralGap G`,
`IsDelocalized G 4` where `τ = 4 √(n p log n)`), if `2500 * log n ≤ n * p`,
`delocSampleThreshold 4 c ≤ n`, and `8 * ε * ((n - 1) * p + τ) / √c ≤ n * p - 2 * τ`, then
`ssSampleMeasure` achieves both the `n p` and `Δ(G)` distortion bounds with probability at least
`1 - 4 * n ^ (-1 / 2)`. -/
theorem er_delocalized_distortion_cond_probReal_ge {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (p : unitInterval) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hn : delocSampleThreshold 4 c ≤ Fintype.card V)
    (hregime : 2500 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (p : ℝ))
    (hdeg : ∀ v : V,
      |(degreeNat G v : ℝ) - ((Fintype.card V : ℝ) - 1) * (p : ℝ)| <
        4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ)))
    (hmaxdeg : (maxDegreeNat G : ℝ) ≤ ((Fintype.card V : ℝ) - 1) * (p : ℝ) +
      4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ)))
    (hgap_er : (Fintype.card V : ℝ) * (p : ℝ) -
        2 * (4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ))) <
      adjSpectralGap G)
    (hdeloc : IsDelocalized G 4)
    (hmargin :
      8 * ε * (((Fintype.card V : ℝ) - 1) * (p : ℝ) +
          4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ))) /
        Real.sqrt c ≤
      (Fintype.card V : ℝ) * (p : ℝ) -
        2 * (4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ)))) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    1 - 4 * n_r ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
            (432 / 25) * (ε / Real.sqrt c) * Real.sqrt (n_r * (p : ℝ) * Real.log n_r) +
              (1944 / 175) * (ε ^ 2 / c) * (n_r * (p : ℝ)) ∧
          |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
            26 * (ε / Real.sqrt c) * Real.sqrt ((maxDegreeNat G : ℝ) * Real.log n_r) +
              (72 / 7) * (ε ^ 2 / c) * (maxDegreeNat G : ℝ)} := by
  set n_r : ℝ := (Fintype.card V : ℝ)
  set τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
  have hn2 : 2 ≤ n_r := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hnp_pos : 0 < n_r * (p : ℝ) := by linarith
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right hnp_pos (by linarith)
  have h125τ : 12.5 * τ ≤ n_r * (p : ℝ) := er_tau_le_np hn2 hregime
  have hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmaxdeg (by positivity))
      (Real.sqrt_nonneg c)).trans (hmargin.trans hgap_er.le)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hΔ_lo : (23 / 25) * (n_r * (p : ℝ)) - (p : ℝ) ≤ (maxDegreeNat G : ℝ) := by
    have hv0 : (n_r - 1) * (p : ℝ) - τ ≤ (degreeNat G v₀ : ℝ) := by
      linarith [(abs_lt.mp (hdeg v₀)).1]
    have hd_max : (degreeNat G v₀ : ℝ) ≤ (maxDegreeNat G : ℝ) :=
      Nat.cast_le.mpr (degreeNat_le_maxDegreeNat G v₀)
    linarith
  have hn_ge_3 : 3 ≤ n_r := Nat.ofNat_le_cast.mpr
    (three_le_of_four_log_le_mul Fintype.one_lt_card (by linarith))
  have hΔ_hi : (maxDegreeNat G : ℝ) ≤ (27 / 25) * (n_r * (p : ℝ)) := by linarith [p.2.1]
  have hδ_lo : (21 / 25) * (n_r * (p : ℝ)) ≤ adjSpectralGap G := by linarith
  have halg := er_distortion_algebra hn_ge_3 hp_pos p.2.2 hc hε0 hΔ_lo hΔ_hi hδ_lo
  refine (delocalized_adjSpectralRadius_distortion_probReal_ge_four hG hdeloc hc hε0 hε hgap
    hn).trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact ⟨hω.trans halg.1, hω.trans halg.2⟩

/-- **Finite-`n` joint Erdős–Rényi + Spielman–Srivastava sparsification bound**:
when `2500 * log n ≤ n * p`, `delocSampleThreshold 4 c ≤ n`, and
`8 * ε * ((n - 1) * p + τ) / √c ≤ n * p - 2 * τ`, with joint probability at least
`1 - 6 / n - 4 * n ^ (-1 / 2)` under
`jointSSMeasure (SimpleGraph.binomialRandom V p) (ssSampleBudget c (Fintype.card V) ε)`, the drawn
graph `G` is connected and its Spielman–Srivastava sparsifier `H = ssSparsifier hG ω` satisfies both
`|λ₁(A_H) - λ₁(A_G)| ≤ (432 / 25) * (ε / √c) * √(n p log n) + (1944 / 175) * (ε² / c) * (n p)` and
`|λ₁(A_H) - λ₁(A_G)| ≤ 26 * (ε / √c) * √(Δ(G) log n) + (72 / 7) * (ε² / c) * Δ(G)`. -/
theorem er_delocalized_distortion_joint_probReal_ge {V : Type*} [Fintype V] [Nontrivial V]
    (p : unitInterval) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hn : delocSampleThreshold 4 c ≤ Fintype.card V)
    (hregime : 2500 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (p : ℝ))
    (hmargin :
      8 * ε * (((Fintype.card V : ℝ) - 1) * (p : ℝ) +
          4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ))) /
        Real.sqrt c ≤
      (Fintype.card V : ℝ) * (p : ℝ) -
        2 * (4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ)))) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    let q : ℕ := ssSampleBudget c (Fintype.card V) ε
    1 - 6 / n_r - 4 * n_r ^ (-(1 / 2 : ℝ)) ≤
      (jointSSMeasure (SimpleGraph.binomialRandom V p) q).real
        {x : JointSSOutcome V q |
          ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
            x.sample = some ω ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              (432 / 25) * (ε / Real.sqrt c) * Real.sqrt (n_r * (p : ℝ) * Real.log n_r) +
                (1944 / 175) * (ε ^ 2 / c) * (n_r * (p : ℝ)) ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              26 * (ε / Real.sqrt c) * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) +
                (72 / 7) * (ε ^ 2 / c) * (maxDegreeNat x.graph : ℝ)} := by
  classical
  set n_r : ℝ := (Fintype.card V : ℝ)
  set τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
  set q : ℕ := ssSampleBudget c (Fintype.card V) ε
  let GoodGraph : SimpleGraph V → Prop := fun G ↦
    (∀ v : V, |(degreeNat G v : ℝ) - (n_r - 1) * (p : ℝ)| < τ) ∧
    (maxDegreeNat G : ℝ) ≤ (n_r - 1) * (p : ℝ) + τ ∧
    |(let _ := Classical.decRel G.Adj; G.adjSpectralRadius) - (n_r - 1) * (p : ℝ)| < τ ∧
    n_r * (p : ℝ) - 2 * τ < adjSpectralGap G ∧ IsDelocalized G 4
  let GoodSS : ∀ G : SimpleGraph V, G.Connected → (Fin q → GraphEdge G) → Prop :=
    fun G hG ω ↦
      |networkAdjSpectralRadius (ssSparsifier hG ω) -
          (let _ := Classical.decRel G.Adj; G.adjSpectralRadius)| ≤
        (432 / 25) * (ε / Real.sqrt c) * Real.sqrt (n_r * (p : ℝ) * Real.log n_r) +
          (1944 / 175) * (ε ^ 2 / c) * (n_r * (p : ℝ)) ∧
      |networkAdjSpectralRadius (ssSparsifier hG ω) -
          (let _ := Classical.decRel G.Adj; G.adjSpectralRadius)| ≤
        26 * (ε / Real.sqrt c) * Real.sqrt ((maxDegreeNat G : ℝ) * Real.log n_r) +
          (72 / 7) * (ε ^ 2 / c) * (maxDegreeNat G : ℝ)
  have hcomp := jointSSMeasure_real_ge_of_cond (μG := SimpleGraph.binomialRandom V p) (q := q)
    (GoodGraph := GoodGraph) (GoodSS := GoodSS) (δ₁ := 6 / n_r) (δ₂ := 4 * n_r ^ (-(1 / 2 : ℝ)))
    (by positivity) (by positivity)
    (er_spectral_and_delocalized_probReal_ge p Fintype.one_lt_card hregime)
    (fun G hG ⟨hdeg, hmaxdeg, _, hgap_er, hdeloc⟩ ↦ by
      simpa only [GoodSS] using
        er_delocalized_distortion_cond_probReal_ge hG p hc hε0 hε hn hregime hdeg hmaxdeg
          hgap_er hdeloc hmargin)
  exact hcomp.trans (measureReal_mono (fun x ⟨hG, ω, hsome, _, hSS⟩ ↦ ⟨hG, ω, hsome, hSS⟩)
    (measure_ne_top _ _))

/-- **Absorbed single-term Erdős–Rényi sparsification bound**:
when additionally `ε ≤ C_abs * √(log n / (n * p))` (`0 ≤ C_abs`), the second-order resolvent term
is absorbed into `O(ε √(n p log n))` and `O(ε √(Δ(G) log n))`. -/
theorem er_delocalized_distortion_absorbed_joint_probReal_ge {V : Type*} [Fintype V] [Nontrivial V]
    (p : unitInterval) {c ε C_abs : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hC_abs : 0 ≤ C_abs) (hn : delocSampleThreshold 4 c ≤ Fintype.card V)
    (hregime : 2500 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (p : ℝ))
    (hmargin :
      8 * ε * (((Fintype.card V : ℝ) - 1) * (p : ℝ) +
          4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ))) /
        Real.sqrt c ≤
      (Fintype.card V : ℝ) * (p : ℝ) -
        2 * (4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ))))
    (habs : ε ≤ C_abs * Real.sqrt (Real.log (Fintype.card V : ℝ) /
      ((Fintype.card V : ℝ) * (p : ℝ)))) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    let q : ℕ := ssSampleBudget c (Fintype.card V) ε
    1 - 6 / n_r - 4 * n_r ^ (-(1 / 2 : ℝ)) ≤
      (jointSSMeasure (SimpleGraph.binomialRandom V p) q).real
        {x : JointSSOutcome V q |
          ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
            x.sample = some ω ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              ((432 / 25) / Real.sqrt c + (1944 / 175) * C_abs / c) *
                ε * Real.sqrt (n_r * (p : ℝ) * Real.log n_r) ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              (26 / Real.sqrt c + (144 / 7) * C_abs / c) *
                ε * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r)} := by
  classical
  set n_r : ℝ := (Fintype.card V : ℝ)
  set τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
  set q : ℕ := ssSampleBudget c (Fintype.card V) ε
  have hn2 : 2 ≤ n_r := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hnp_pos : 0 < n_r * (p : ℝ) := by linarith
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right hnp_pos (by linarith)
  have h125τ : 12.5 * τ ≤ n_r * (p : ℝ) := er_tau_le_np hn2 hregime
  have hn_ge_3 : 3 ≤ n_r := Nat.ofNat_le_cast.mpr
    (three_le_of_four_log_le_mul Fintype.one_lt_card (by linarith))
  have h3p : 3 * (p : ℝ) ≤ n_r * (p : ℝ) := mul_le_mul_of_nonneg_right hn_ge_3 hp_pos.le
  have habs_np : ε * (n_r * (p : ℝ)) ≤ C_abs * Real.sqrt (n_r * (p : ℝ) * Real.log n_r) := by
    calc ε * (n_r * (p : ℝ))
        ≤ C_abs * Real.sqrt (Real.log n_r / (n_r * (p : ℝ))) * (n_r * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right habs hnp_pos.le
      _ = C_abs * Real.sqrt (n_r * (p : ℝ) * Real.log n_r) := by
          rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hnp_pos.le]
          have hs_pos : 0 < Real.sqrt (n_r * (p : ℝ)) := Real.sqrt_pos.mpr hnp_pos
          have hsq := Real.mul_self_sqrt hnp_pos.le
          field_simp [hs_pos.ne']; rw [sq, hsq]; ring
  let GoodGraph : SimpleGraph V → Prop := fun G ↦
    (∀ v : V, |(degreeNat G v : ℝ) - (n_r - 1) * (p : ℝ)| < τ) ∧
    (maxDegreeNat G : ℝ) ≤ (n_r - 1) * (p : ℝ) + τ ∧
    |(let _ := Classical.decRel G.Adj; G.adjSpectralRadius) - (n_r - 1) * (p : ℝ)| < τ ∧
    n_r * (p : ℝ) - 2 * τ < adjSpectralGap G ∧ IsDelocalized G 4
  let GoodSS : ∀ G : SimpleGraph V, G.Connected → (Fin q → GraphEdge G) → Prop :=
    fun G hG ω ↦
      |networkAdjSpectralRadius (ssSparsifier hG ω) -
          (let _ := Classical.decRel G.Adj; G.adjSpectralRadius)| ≤
        (432 / 25) * (ε / Real.sqrt c) * Real.sqrt (n_r * (p : ℝ) * Real.log n_r) +
          (1944 / 175) * (ε ^ 2 / c) * (n_r * (p : ℝ)) ∧
      |networkAdjSpectralRadius (ssSparsifier hG ω) -
          (let _ := Classical.decRel G.Adj; G.adjSpectralRadius)| ≤
        26 * (ε / Real.sqrt c) * Real.sqrt ((maxDegreeNat G : ℝ) * Real.log n_r) +
          (72 / 7) * (ε ^ 2 / c) * (maxDegreeNat G : ℝ)
  have hcomp := jointSSMeasure_real_ge_of_cond (μG := SimpleGraph.binomialRandom V p) (q := q)
    (GoodGraph := GoodGraph) (GoodSS := GoodSS) (δ₁ := 6 / n_r) (δ₂ := 4 * n_r ^ (-(1 / 2 : ℝ)))
    (by positivity) (by positivity)
    (er_spectral_and_delocalized_probReal_ge p Fintype.one_lt_card hregime)
    (fun G hG ⟨hdeg, hmaxdeg, _, hgap_er, hdeloc⟩ ↦ by
      simpa only [GoodSS] using
        er_delocalized_distortion_cond_probReal_ge hG p hc hε0 hε hn hregime hdeg hmaxdeg
          hgap_er hdeloc hmargin)
  refine hcomp.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro x ⟨hG, ω, hsome, ⟨hdeg, _, _, _, _⟩, ⟨hSS_np, hSS_Δ⟩⟩
  refine ⟨hG, ω, hsome, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left habs_np
      (show 0 ≤ (1944 / 175) * (ε / c) by positivity)
    have hcoeff1 : (1944 / 175) * (ε ^ 2 / c) * (n_r * (p : ℝ)) =
        (1944 / 175) * (ε / c) * (ε * (n_r * (p : ℝ))) := by ring
    have hrhs1 : (432 / 25) * (ε / Real.sqrt c) * Real.sqrt (n_r * (p : ℝ) * Real.log n_r) +
          (1944 / 175) * (ε / c) * (C_abs * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)) =
        ((432 / 25) / Real.sqrt c + (1944 / 175) * C_abs / c) *
          ε * Real.sqrt (n_r * (p : ℝ) * Real.log n_r) := by ring
    linarith
  · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv0 : (n_r - 1) * (p : ℝ) - τ ≤ (degreeNat x.graph v₀ : ℝ) := by
      linarith [(abs_lt.mp (hdeg v₀)).1]
    have hΔ_ge_half : (1 / 2) * (n_r * (p : ℝ)) ≤ (maxDegreeNat x.graph : ℝ) := by
      have hd_max : (degreeNat x.graph v₀ : ℝ) ≤ (maxDegreeNat x.graph : ℝ) :=
        Nat.cast_le.mpr (degreeNat_le_maxDegreeNat x.graph v₀)
      linarith
    have hΔ_pos : 0 < (maxDegreeNat x.graph : ℝ) := by linarith
    have habs_Δ : ε * (maxDegreeNat x.graph : ℝ) ≤
        2 * C_abs * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) := by
      have hdiv_le : Real.log n_r / (n_r * (p : ℝ)) ≤
          2 * Real.log n_r / (maxDegreeNat x.graph : ℝ) := by
        rw [div_le_div_iff₀ hnp_pos hΔ_pos]; nlinarith
      have hε_Δ := habs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hC_abs)
      calc ε * (maxDegreeNat x.graph : ℝ)
          ≤ C_abs * Real.sqrt (2 * Real.log n_r / (maxDegreeNat x.graph : ℝ)) *
              (maxDegreeNat x.graph : ℝ) := mul_le_mul_of_nonneg_right hε_Δ hΔ_pos.le
        _ = C_abs * Real.sqrt 2 * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.sqrt_mul hΔ_pos.le]
            have hs_pos : 0 < Real.sqrt (maxDegreeNat x.graph : ℝ) := Real.sqrt_pos.mpr hΔ_pos
            have hsq := Real.mul_self_sqrt hΔ_pos.le
            field_simp [hs_pos.ne']
            rw [sq, hsq]
        _ ≤ 2 * C_abs * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) := by
            have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
            nlinarith [mul_nonneg hC_abs
              (Real.sqrt_nonneg ((maxDegreeNat x.graph : ℝ) * Real.log n_r))]
    have h1 := mul_le_mul_of_nonneg_left habs_Δ (show 0 ≤ (72 / 7) * (ε / c) by positivity)
    have hcoeff2 : (72 / 7) * (ε ^ 2 / c) * (maxDegreeNat x.graph : ℝ) =
        (72 / 7) * (ε / c) * (ε * (maxDegreeNat x.graph : ℝ)) := by ring
    have hrhs2 : 26 * (ε / Real.sqrt c) * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) +
          (72 / 7) * (ε / c) *
            (2 * C_abs * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r)) =
        (26 / Real.sqrt c + (144 / 7) * C_abs / c) *
          ε * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) := by ring
    linarith

end ErdosRenyiCorollaries

/-! ### 3. Balanced Stochastic Block Model Spectral $\Theta(n p)$ Lemma and Sparsification
Corollaries (`\label{lem:sbm-spectral}` & `\label{cor:sbm}`) -/

section BalancedSBMCorollaries

private lemma adjSpectralGap_le_two_mul_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    adjSpectralGap G ≤ 2 * (let _ := Classical.decRel G.Adj; G.adjSpectralRadius) := by
  classical
  rw [adjSpectralGap_def]
  have hrad_nn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
  by_cases h2 : 2 ≤ Fintype.card V
  · rw [secondAdjEigenvalue_def]; split_ifs
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let j₁ : V := e ⟨1, by omega⟩
    have heq : G.adjEigenvalues ⟨1, by omega⟩ =
        (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues j₁ := by
      rw [SimpleGraph.adjEigenvalues_def]
      change G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨1, by omega⟩ =
        G.isHermitian_adjMatrix_real.eigenvalues₀ (e.symm (e ⟨1, by omega⟩))
      simp
    have habs : |(Matrix.isHermitian_iff_isSymm.mpr
        (G.isSymm_adjMatrix (α := ℝ))).eigenvalues j₁| ≤ G.adjSpectralRadius := by
      rw [SimpleGraph.adjSpectralRadius_def]
      exact (G.isSymm_adjMatrix (α := ℝ)).abs_eigenvalue_le_realSpectralRadius j₁
    rw [heq]; linarith [(abs_le.mp habs).1]
  · rw [secondAdjEigenvalue_def]; split_ifs; linarith

private lemma sbm_regime_probReal_ge {V κ : Type*} [Fintype V] [Fintype κ] [Nonempty κ]
    {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m) (hm3 : 3 ≤ m)
    (p r : unitInterval) {c_r : ℝ} (hc_r_pos : 0 < c_r)
    (hcr : c_r * (p : ℝ) ≤ (r : ℝ)) (hrp : (r : ℝ) ≤ (p : ℝ))
    (hregime : 144 ^ 2 * (Fintype.card κ : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) ≤
      c_r ^ 2 * ((Fintype.card V : ℝ) * (p : ℝ))) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    let τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
    let lam₁ : ℝ := sbmPopLambda1 (Fintype.card κ) m p r
    let lam₂ : ℝ := sbmPopLambda2 m p r
    (0 < n_r * (p : ℝ) ∧ c_r ≤ 1 ∧ 36 * (Fintype.card κ : ℝ) * τ ≤ c_r * (n_r * (p : ℝ)) ∧
      lam₁ - lam₂ = n_r * (r : ℝ) ∧
      (2 / 3) * ((m : ℝ) * (p : ℝ)) ≤ lam₁ ∧
      (2 / 3) * c_r * (n_r * (p : ℝ)) ≤ lam₁ ∧
      lam₁ ≤ n_r * (p : ℝ)) ∧
    1 - 8 / n_r ≤ (balancedSBMMeasure V comm p r).real {G : SimpleGraph V |
      G.Connected ∧
      (∀ v : V, |(degreeNat G v : ℝ) - lam₁| < τ) ∧
      (maxDegreeNat G : ℝ) ≤ lam₁ + τ ∧
      |(let _ := Classical.decRel G.Adj; G.adjSpectralRadius) - lam₁| < τ ∧
      (lam₁ - lam₂) - 2 * τ < adjSpectralGap G ∧
      IsDelocalized G ((16 / 9) * (n_r * (p : ℝ) / lam₁))} := by
  set n_r : ℝ := (Fintype.card V : ℝ)
  set k_r : ℝ := (Fintype.card κ : ℝ)
  set τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
  set τ_in : ℝ := 4 * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log n_r)
  set lam₁ : ℝ := sbmPopLambda1 (Fintype.card κ) m p r
  set lam₂ : ℝ := sbmPopLambda2 m p r
  have hmul_nat : Fintype.card V = Fintype.card κ * m := card_eq_mul_of_isBalancedPartition hbal
  have hk1_nat : 1 ≤ Fintype.card κ := Fintype.card_pos
  have hcard : 2 ≤ Fintype.card V := by
    have := Nat.mul_le_mul hk1_nat hm3; omega
  have hn_eq : n_r = k_r * (m : ℝ) := by dsimp [n_r, k_r]; exact_mod_cast hmul_nat
  have hk1 : 1 ≤ k_r := Nat.one_le_cast.mpr hk1_nat
  have hm3_r : 3 ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm3
  have hn3 : 3 ≤ n_r := by nlinarith
  have hn_pos : 0 < n_r := by linarith
  have hk_pos : 0 < k_r := by linarith
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hnp_pos : 0 < n_r * (p : ℝ) :=
    pos_of_mul_pos_right ((by positivity : 0 < 144 ^ 2 * k_r ^ 2 * Real.log n_r).trans_le hregime)
      (sq_nonneg c_r)
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right hnp_pos hn_pos.le
  have hc_r_le1 : c_r ≤ 1 :=
    le_of_mul_le_mul_right (by linarith : c_r * (p : ℝ) ≤ 1 * (p : ℝ)) hp_pos
  have hmp_eq : (m : ℝ) * (p : ℝ) = (n_r * (p : ℝ)) / k_r := by
    rw [hn_eq]; field_simp [hk_pos.ne']
  have h36kτ : 36 * k_r * τ ≤ c_r * (n_r * (p : ℝ)) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    dsimp [τ]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hregime hnp_pos.le]
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have h36τ_cr : 36 * τ ≤ c_r * (n_r * (p : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hk1 (by positivity : 0 ≤ 36 * τ)]
  have h36τ_mp : 36 * τ ≤ (m : ℝ) * (p : ℝ) := by
    rw [hmp_eq, le_div_iff₀ hk_pos]
    linarith [mul_le_mul_of_nonneg_right hc_r_le1 hnp_pos.le]
  have hτ_in_le_τ : τ_in ≤ τ := by
    dsimp [τ_in, τ]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hlog_pos.le))
      (by norm_num)
    rw [hn_eq]; nlinarith [mul_le_mul_of_nonneg_right hk1 (mul_nonneg hm_pos.le hp_pos.le)]
  have hreg_intra : 4 * Real.log n_r ≤ (m : ℝ) * (p : ℝ) := by
    rw [hmp_eq, le_div_iff₀ hk_pos]
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : c_r ^ 2 ≤ 1) hnp_pos.le,
      mul_le_mul_of_nonneg_right (by nlinarith : k_r ≤ k_r ^ 2) hlog_pos.le]
  have hgap_pop_eq : lam₁ - lam₂ = n_r * (r : ℝ) := by
    dsimp [lam₁, lam₂]
    rw [sbmPopLambda1_sub_sbmPopLambda2 hk1_nat p r, Nat.cast_mul, ← hn_eq]
    refine min_eq_right ?_
    rw [hn_eq]
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (r : ℝ) + (k_r - 1) * (r : ℝ) ≤
      (p : ℝ) + (k_r - 1) * (r : ℝ)) hm_pos.le
    linarith [show (m : ℝ) * ((r : ℝ) + (k_r - 1) * (r : ℝ)) = k_r * (m : ℝ) * (r : ℝ) by ring]
  have hnr_ge_cr : c_r * (n_r * (p : ℝ)) ≤ n_r * (r : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hcr hn_pos.le]
  have hlam1_ge_23mp : (2 / 3) * ((m : ℝ) * (p : ℝ)) ≤ lam₁ := by
    dsimp [lam₁]; rw [sbmPopLambda1_def]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ k_r - 1) hm_pos.le) r.2.1,
      mul_le_mul_of_nonneg_right (by linarith : (2 / 3) * (m : ℝ) ≤ (m : ℝ) - 1) hp_pos.le]
  have hlam1_ge_23cr : (2 / 3) * c_r * (n_r * (p : ℝ)) ≤ lam₁ := by
    dsimp [lam₁]; rw [sbmPopLambda1_def]
    have hm1 : (2 / 3) * (m : ℝ) * (c_r * (p : ℝ)) ≤ ((m : ℝ) - 1) * (p : ℝ) :=
      (mul_le_mul_of_nonneg_left (by nlinarith : c_r * (p : ℝ) ≤ (p : ℝ)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hp_pos.le)
    have hkr_nn : 0 ≤ (k_r - 1) * (m : ℝ) := mul_nonneg (by linarith) hm_pos.le
    have h2 : (2 / 3) * (k_r - 1) * (m : ℝ) * (c_r * (p : ℝ)) ≤ (k_r - 1) * (m : ℝ) * (r : ℝ) :=
      (by nlinarith [mul_nonneg hkr_nn (mul_pos hc_r_pos hp_pos).le] :
          (2 / 3) * (k_r - 1) * (m : ℝ) * (c_r * (p : ℝ)) ≤
            (k_r - 1) * (m : ℝ) * (c_r * (p : ℝ))).trans (mul_le_mul_of_nonneg_left hcr hkr_nn)
    linarith [show (2 / 3) * c_r * (n_r * (p : ℝ)) =
      (2 / 3) * (m : ℝ) * (c_r * (p : ℝ)) + (2 / 3) * (k_r - 1) * (m : ℝ) * (c_r * (p : ℝ)) by
        rw [hn_eq]; ring]
  have hlam1_hi : lam₁ ≤ n_r * (p : ℝ) := by
    dsimp [lam₁]; rw [sbmPopLambda1_def, hn_eq]
    linarith [mul_le_mul_of_nonneg_left hrp (mul_nonneg (by linarith : 0 ≤ k_r - 1) hm_pos.le)]
  have hconn_intra : τ_in + τ < ((m : ℝ) - 1) * (p : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (2 / 3) * (m : ℝ) ≤ (m : ℝ) - 1) hp_pos.le]
  have hconn_inter : Subsingleton κ ∨ τ < (m : ℝ) * (r : ℝ) := Or.inr (by
    have hmr_ge : c_r * ((m : ℝ) * (p : ℝ)) ≤ (m : ℝ) * (r : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hcr hm_pos.le]
    have h36_mr : 36 * τ ≤ c_r * ((m : ℝ) * (p : ℝ)) := by
      rw [hmp_eq, mul_div_assoc', le_div_iff₀ hk_pos]; linarith
    linarith)
  refine ⟨⟨hnp_pos, hc_r_le1, h36kτ, hgap_pop_eq, hlam1_ge_23mp, hlam1_ge_23cr, hlam1_hi⟩, ?_⟩
  exact sbm_spectral_and_delocalized_probReal_ge hbal (by omega : 1 ≤ m) p r hrp hcard
    hreg_intra (by linarith : 12 * τ ≤ lam₁ - lam₂) (by linarith : 4 * τ ≤ lam₁)
    hconn_intra hconn_inter

/-- **Explicit $\Theta(n p)$ spectral properties and Perron delocalization of the balanced SBM**:
for a balanced `k`-community partition `comm : V → κ` (`[Nonempty κ]`) of block size `m ≥ 3`
(`n = k * m`) with inter-community density `r ≤ p`, `c_r * p ≤ r` (`0 < c_r`), and
`144 ^ 2 * k ^ 2 * log n ≤ c_r ^ 2 * (n * p)`:
with probability at least `1 - 8 / n` under `balancedSBMMeasure V comm p r`, `G` is connected and
satisfies:
1. `max ((c_r / 2) * (n * p)) ((n * p) / (2 * k)) ≤ Δ(G) ≤ 2 * (n * p)` and
   `max ((c_r / 2) * (n * p)) ((n * p) / (2 * k)) ≤ G.adjSpectralRadius ≤ 2 * (n * p)`;
2. `(5 / 6) * c_r * (n * p) ≤ adjSpectralGap G ≤ 3 * (n * p)`;
3. `IsDelocalized G (min ((8 / 3) * k) ((8 / 3) / c_r))`. -/
theorem sbm_theta_np_spectral_and_delocalized_probReal_ge {V κ : Type*} [Fintype V] [Fintype κ]
    [Nonempty κ] {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m) (hm3 : 3 ≤ m)
    (p r : unitInterval) {c_r : ℝ} (hc_r_pos : 0 < c_r)
    (hcr : c_r * (p : ℝ) ≤ (r : ℝ)) (hrp : (r : ℝ) ≤ (p : ℝ))
    (hregime : 144 ^ 2 * (Fintype.card κ : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) ≤
      c_r ^ 2 * ((Fintype.card V : ℝ) * (p : ℝ))) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    let k_r : ℝ := (Fintype.card κ : ℝ)
    1 - 8 / n_r ≤ (balancedSBMMeasure V comm p r).real {G : SimpleGraph V |
      G.Connected ∧
      max ((c_r / 2) * (n_r * (p : ℝ))) ((n_r * (p : ℝ)) / (2 * k_r)) ≤ (maxDegreeNat G : ℝ) ∧
      (maxDegreeNat G : ℝ) ≤ 2 * (n_r * (p : ℝ)) ∧
      max ((c_r / 2) * (n_r * (p : ℝ))) ((n_r * (p : ℝ)) / (2 * k_r)) ≤
        (let _ := Classical.decRel G.Adj; G.adjSpectralRadius) ∧
      (let _ := Classical.decRel G.Adj; G.adjSpectralRadius) ≤ 2 * (n_r * (p : ℝ)) ∧
      (5 / 6) * c_r * (n_r * (p : ℝ)) ≤ adjSpectralGap G ∧
      adjSpectralGap G ≤ 3 * (n_r * (p : ℝ)) ∧
      IsDelocalized G (min ((8 / 3) * k_r) ((8 / 3) / c_r))} := by
  classical
  set n_r : ℝ := (Fintype.card V : ℝ)
  set k_r : ℝ := (Fintype.card κ : ℝ)
  set τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
  set lam₁ : ℝ := sbmPopLambda1 (Fintype.card κ) m p r
  obtain ⟨⟨hnp_pos, hc_r_le1, h36kτ, hgap_eq, hlam1_mp, hlam1_cr, hlam1_hi⟩, hsbm⟩ :=
    sbm_regime_probReal_ge hbal hm3 p r hc_r_pos hcr hrp hregime
  have hmul_nat : Fintype.card V = Fintype.card κ * m := card_eq_mul_of_isBalancedPartition hbal
  have hk1_nat : 1 ≤ Fintype.card κ := Fintype.card_pos
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by
    have : 1 * 3 ≤ Fintype.card κ * m := Nat.mul_le_mul hk1_nat hm3; omega)
  have hn_eq : n_r = k_r * (m : ℝ) := by dsimp [n_r, k_r]; exact_mod_cast hmul_nat
  have hk1 : 1 ≤ k_r := Nat.one_le_cast.mpr hk1_nat
  have hk_pos : 0 < k_r := by linarith
  have hmp_eq : (m : ℝ) * (p : ℝ) = (n_r * (p : ℝ)) / k_r := by
    rw [hn_eq]; field_simp [hk_pos.ne']
  have h36τ_cr : 36 * τ ≤ c_r * (n_r * (p : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hk1 (show 0 ≤ 36 * τ by dsimp [τ]; positivity)]
  have h36τ_mp : 36 * τ ≤ (m : ℝ) * (p : ℝ) := by
    rw [hmp_eq, le_div_iff₀ hk_pos]
    linarith [mul_le_mul_of_nonneg_right hc_r_le1 hnp_pos.le]
  have hτ_le_half : τ ≤ (1 / 2) * (n_r * (p : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_right hc_r_le1 hnp_pos.le]
  have hnr_ge_cr : c_r * (n_r * (p : ℝ)) ≤ n_r * (r : ℝ) := by
    have hn_pos : 0 < n_r := Nat.cast_pos.mpr Fintype.card_pos
    calc c_r * (n_r * (p : ℝ)) = n_r * (c_r * (p : ℝ)) := by ring
      _ ≤ n_r * (r : ℝ) := mul_le_mul_of_nonneg_left hcr hn_pos.le
  refine hsbm.trans (measureReal_mono fun G ⟨hconn, hdeg, hmaxdeg, hrad, hgap, hdeloc⟩ ↦ ?_)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hdeg_lo : lam₁ - τ ≤ (maxDegreeNat G : ℝ) :=
    (by linarith [(abs_lt.mp (hdeg v₀)).1] : lam₁ - τ ≤ (degreeNat G v₀ : ℝ)).trans
      (Nat.cast_le.mpr (degreeNat_le_maxDegreeNat G v₀))
  have hrad_lo : lam₁ - τ ≤ (let _ := Classical.decRel G.Adj; G.adjSpectralRadius) := by
    linarith [(abs_lt.mp hrad).1]
  have hrad_hi : (let _ := Classical.decRel G.Adj; G.adjSpectralRadius) ≤ lam₁ + τ := by
    linarith [(abs_lt.mp hrad).2]
  have hlo_max : max ((c_r / 2) * (n_r * (p : ℝ))) ((n_r * (p : ℝ)) / (2 * k_r)) ≤ lam₁ - τ := by
    refine max_le (by linarith) ?_
    have hhalf : (1 / 2) * ((m : ℝ) * (p : ℝ)) = (n_r * (p : ℝ)) / (2 * k_r) := by
      rw [hmp_eq]; ring
    linarith
  have hlam1_pos : 0 < lam₁ := by linarith [mul_pos hc_r_pos hnp_pos]
  have hK_le : (16 / 9) * (n_r * (p : ℝ) / lam₁) ≤ min ((8 / 3) * k_r) ((8 / 3) / c_r) := by
    refine le_min ?_ ?_
    · have hdiv1 : n_r * (p : ℝ) / lam₁ ≤ (3 / 2) * k_r := by
        rw [div_le_iff₀ hlam1_pos]
        have h1 := mul_le_mul_of_nonneg_left hlam1_mp (show 0 ≤ (3 / 2) * k_r by positivity)
        have h2 : (3 / 2) * k_r * ((2 / 3) * ((m : ℝ) * (p : ℝ))) = n_r * (p : ℝ) := by
          rw [hn_eq]; ring
        linarith
      linarith
    · have hdiv2 : n_r * (p : ℝ) / lam₁ ≤ (3 / 2) / c_r := by
        rw [div_le_div_iff₀ hlam1_pos hc_r_pos]; linarith
      calc (16 / 9) * (n_r * (p : ℝ) / lam₁)
          ≤ (16 / 9) * ((3 / 2) / c_r) := mul_le_mul_of_nonneg_left hdiv2 (by norm_num)
        _ = (8 / 3) / c_r := by ring
  have hdeloc_min : IsDelocalized G (min ((8 / 3) * k_r) ((8 / 3) / c_r)) := by
    rw [isDelocalized_iff] at hdeloc ⊢
    exact fun v ↦ (hdeloc v).trans (div_le_div_of_nonneg_right hK_le (Real.sqrt_nonneg _))
  exact ⟨hconn, hlo_max.trans hdeg_lo, hmaxdeg.trans (by linarith), hlo_max.trans hrad_lo,
    hrad_hi.trans (by linarith), by linarith,
    (adjSpectralGap_le_two_mul_adjSpectralRadius G).trans (by linarith), hdeloc_min⟩

private lemma sbm_distortion_algebra {n Δ δ K_sbm c_r c ε : ℝ}
    (hn_pos : 0 < n) (hc : 4 ≤ c) (hε0 : 0 < ε) (hc_r_pos : 0 < c_r) (hK_nn : 0 ≤ K_sbm)
    (hΔ_pos : 0 < Δ) (hΔ_le_2n : Δ ≤ 2 * n) (hδ_ge_Δ : (5 / 12) * c_r * Δ ≤ δ) :
    4 * K_sbm * ε * Δ * Real.sqrt (Real.log n) / Real.sqrt (c * n) +
        8 * ε ^ 2 * Δ ^ 2 / (c * δ) ≤
      (6 * K_sbm / Real.sqrt c) * ε * Real.sqrt (Δ * Real.log n) +
        (96 / (5 * c_r * c)) * ε ^ 2 * Δ := by
  have hc_pos : 0 < c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hΔ_div_sn : Δ / Real.sqrt n ≤ (3 / 2) * Real.sqrt Δ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt hn_pos.le, mul_pow, Real.sq_sqrt hΔ_pos.le, div_le_iff₀ hn_pos]
    nlinarith [mul_le_mul_of_nonneg_left hΔ_le_2n hΔ_pos.le]
  have hfo : 4 * K_sbm * ε * Δ * Real.sqrt (Real.log n) / Real.sqrt (c * n) ≤
      (6 * K_sbm / Real.sqrt c) * ε * Real.sqrt (Δ * Real.log n) := by
    rw [Real.sqrt_mul hc_pos.le n, Real.sqrt_mul hΔ_pos.le]
    calc 4 * K_sbm * ε * Δ * Real.sqrt (Real.log n) / (Real.sqrt c * Real.sqrt n)
        = (4 * K_sbm * ε / Real.sqrt c) * (Δ / Real.sqrt n) * Real.sqrt (Real.log n) := by
          field_simp [hsc_pos.ne', hsn_pos.ne']
      _ ≤ (4 * K_sbm * ε / Real.sqrt c) * ((3 / 2) * Real.sqrt Δ) * Real.sqrt (Real.log n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_div_sn (by positivity))
            (Real.sqrt_nonneg _)
      _ = (6 * K_sbm / Real.sqrt c) * ε * (Real.sqrt Δ * Real.sqrt (Real.log n)) := by ring
  have hrem : 8 * ε ^ 2 * Δ ^ 2 / (c * δ) ≤ (96 / (5 * c_r * c)) * ε ^ 2 * Δ := by
    calc 8 * ε ^ 2 * Δ ^ 2 / (c * δ)
        ≤ 8 * ε ^ 2 * Δ ^ 2 / (c * ((5 / 12) * c_r * Δ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hδ_ge_Δ hc_pos.le)
      _ = (96 / (5 * c_r * c)) * ε ^ 2 * Δ := by
          field_simp [hc_pos.ne', hc_r_pos.ne', hΔ_pos.ne']; ring
  exact add_le_add hfo hrem

/-- **Finite-`n` joint balanced SBM + Spielman–Srivastava sparsification bound**:
for a balanced `k`-community SBM (`comm : V → κ`, `[Nonempty κ]`, block size `m ≥ 3`) with
`c_r * p ≤ r ≤ p` (`0 < c_r`), `144 ^ 2 * k ^ 2 * log n ≤ c_r ^ 2 * (n * p)`,
`delocSampleThreshold K_sbm c ≤ n` (`K_sbm = min ((8 / 3) * k) ((8 / 3) / c_r)`), and the
spectral-gap margin `8 * ε / √c ≤ (5 / 12) * c_r`, with joint probability at least
`1 - 8 / n - 4 * n ^ (-1 / 2)` under
`jointSSMeasure (balancedSBMMeasure V comm p r) (ssSampleBudget c (Fintype.card V) ε)`, `G` is
connected, `(c_r / 2) * (n * p) ≤ Δ(G) ≤ 2 * (n * p)`, and the Spielman–Srivastava sparsifier
`H = ssSparsifier hG ω` satisfies
`|λ₁(A_H) - λ₁(A_G)| ≤ (6 * K_sbm / √c) * ε * √(Δ(G) log n) + (96 / (5 * c_r * c)) * ε² * Δ(G)`. -/
theorem sbm_delocalized_distortion_joint_probReal_ge {V κ : Type*} [Fintype V] [Fintype κ]
    [Nonempty κ] [Nontrivial V] {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m)
    (hm3 : 3 ≤ m) (p r : unitInterval) {c_r c ε : ℝ} (hc_r_pos : 0 < c_r)
    (hcr : c_r * (p : ℝ) ≤ (r : ℝ)) (hrp : (r : ℝ) ≤ (p : ℝ))
    (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hregime : 144 ^ 2 * (Fintype.card κ : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) ≤
      c_r ^ 2 * ((Fintype.card V : ℝ) * (p : ℝ)))
    (hn : delocSampleThreshold (min ((8 / 3) * (Fintype.card κ : ℝ)) ((8 / 3) / c_r)) c ≤
      Fintype.card V)
    (hmargin : 8 * ε / Real.sqrt c ≤ (5 / 12) * c_r) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    let K_sbm : ℝ := min ((8 / 3) * (Fintype.card κ : ℝ)) ((8 / 3) / c_r)
    let q : ℕ := ssSampleBudget c (Fintype.card V) ε
    1 - 8 / n_r - 4 * n_r ^ (-(1 / 2 : ℝ)) ≤
      (jointSSMeasure (balancedSBMMeasure V comm p r) q).real
        {x : JointSSOutcome V q |
          ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
            x.sample = some ω ∧
            (c_r / 2) * (n_r * (p : ℝ)) ≤ (maxDegreeNat x.graph : ℝ) ∧
            (maxDegreeNat x.graph : ℝ) ≤ 2 * (n_r * (p : ℝ)) ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              (6 * K_sbm / Real.sqrt c) * ε *
                  Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) +
                (96 / (5 * c_r * c)) * ε ^ 2 * (maxDegreeNat x.graph : ℝ)} := by
  classical
  set n_r : ℝ := (Fintype.card V : ℝ)
  set k_r : ℝ := (Fintype.card κ : ℝ)
  set K_sbm : ℝ := min ((8 / 3) * k_r) ((8 / 3) / c_r)
  set q : ℕ := ssSampleBudget c (Fintype.card V) ε
  have hn_pos : 0 < n_r := Nat.cast_pos.mpr Fintype.card_pos
  have hK_nn : 0 ≤ K_sbm := le_min (by positivity) (by positivity)
  let GoodGraph : SimpleGraph V → Prop := fun G ↦
    max ((c_r / 2) * (n_r * (p : ℝ))) ((n_r * (p : ℝ)) / (2 * k_r)) ≤ (maxDegreeNat G : ℝ) ∧
    (maxDegreeNat G : ℝ) ≤ 2 * (n_r * (p : ℝ)) ∧
    max ((c_r / 2) * (n_r * (p : ℝ))) ((n_r * (p : ℝ)) / (2 * k_r)) ≤
      (let _ := Classical.decRel G.Adj; G.adjSpectralRadius) ∧
    (let _ := Classical.decRel G.Adj; G.adjSpectralRadius) ≤ 2 * (n_r * (p : ℝ)) ∧
    (5 / 6) * c_r * (n_r * (p : ℝ)) ≤ adjSpectralGap G ∧
    adjSpectralGap G ≤ 3 * (n_r * (p : ℝ)) ∧ IsDelocalized G K_sbm
  let GoodSS : ∀ G : SimpleGraph V, G.Connected → (Fin q → GraphEdge G) → Prop :=
    fun G hG ω ↦
      |networkAdjSpectralRadius (ssSparsifier hG ω) -
          (let _ := Classical.decRel G.Adj; G.adjSpectralRadius)| ≤
        (6 * K_sbm / Real.sqrt c) * ε * Real.sqrt ((maxDegreeNat G : ℝ) * Real.log n_r) +
          (96 / (5 * c_r * c)) * ε ^ 2 * (maxDegreeNat G : ℝ)
  have hcomp := jointSSMeasure_real_ge_of_cond (μG := balancedSBMMeasure V comm p r) (q := q)
    (GoodGraph := GoodGraph) (GoodSS := GoodSS) (δ₁ := 8 / n_r) (δ₂ := 4 * n_r ^ (-(1 / 2 : ℝ)))
    (by positivity) (by positivity)
    (sbm_theta_np_spectral_and_delocalized_probReal_ge hbal hm3 p r hc_r_pos hcr hrp hregime)
    (fun G hG ⟨_, hΔ_hi, _, _, hδ_lo, _, hdeloc⟩ ↦ by
      have hΔ_pos : 0 < (maxDegreeNat G : ℝ) :=
        Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
      have hδ_ge_Δ : (5 / 12) * c_r * (maxDegreeNat G : ℝ) ≤ adjSpectralGap G := by
        have h1 := mul_le_mul_of_nonneg_left hΔ_hi (show 0 ≤ (5 / 12) * c_r by positivity)
        linarith
      have hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G := by
        calc 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c
            = (8 * ε / Real.sqrt c) * (maxDegreeNat G : ℝ) := by ring
          _ ≤ ((5 / 12) * c_r) * (maxDegreeNat G : ℝ) :=
              mul_le_mul_of_nonneg_right hmargin hΔ_pos.le
          _ ≤ adjSpectralGap G := hδ_ge_Δ
      have hΔ_le_2n : (maxDegreeNat G : ℝ) ≤ 2 * n_r :=
        hΔ_hi.trans (by nlinarith [mul_le_mul_of_nonneg_left p.2.2 hn_pos.le])
      have halg := sbm_distortion_algebra hn_pos hc hε0 hc_r_pos hK_nn hΔ_pos hΔ_le_2n hδ_ge_Δ
      have hd := (delocalized_adjSpectralRadius_distortion_probReal_ge_four hG hdeloc hc hε0 hε
        hgap hn).trans (measureReal_mono (s₂ := {ω | GoodSS G hG ω})
          (fun ω hω ↦ by
            rw [Set.mem_ofPred_eq] at hω ⊢
            dsimp only [GoodSS]
            exact hω.trans halg) (measure_ne_top _ _))
      exact hd)
  exact hcomp.trans (measureReal_mono
    (fun x ⟨hG, ω, hsome, ⟨hΔ_lo, hΔ_hi, _, _, _, _, _⟩, hSS⟩ ↦
      ⟨hG, ω, hsome, (le_max_left _ _).trans hΔ_lo, hΔ_hi, hSS⟩) (measure_ne_top _ _))

/-- **Absorbed single-term balanced SBM sparsification bound**:
when additionally `ε ≤ C_abs * √(log n / (2 * n * p))` (`0 ≤ C_abs`, so `ε = O(√(log n / Δ))`),
the quadratic term `O(ε² Δ)` is absorbed into `O(ε √(Δ(G) log n))`. -/
theorem sbm_delocalized_distortion_absorbed_joint_probReal_ge {V κ : Type*} [Fintype V] [Fintype κ]
    [Nonempty κ] [Nontrivial V] {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m)
    (hm3 : 3 ≤ m) (p r : unitInterval) {c_r c ε C_abs : ℝ} (hc_r_pos : 0 < c_r)
    (hcr : c_r * (p : ℝ) ≤ (r : ℝ)) (hrp : (r : ℝ) ≤ (p : ℝ))
    (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hC_abs : 0 ≤ C_abs)
    (hregime : 144 ^ 2 * (Fintype.card κ : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) ≤
      c_r ^ 2 * ((Fintype.card V : ℝ) * (p : ℝ)))
    (hn : delocSampleThreshold (min ((8 / 3) * (Fintype.card κ : ℝ)) ((8 / 3) / c_r)) c ≤
      Fintype.card V)
    (hmargin : 8 * ε / Real.sqrt c ≤ (5 / 12) * c_r)
    (habs : ε ≤ C_abs * Real.sqrt (Real.log (Fintype.card V : ℝ) /
      (2 * (Fintype.card V : ℝ) * (p : ℝ)))) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    let K_sbm : ℝ := min ((8 / 3) * (Fintype.card κ : ℝ)) ((8 / 3) / c_r)
    let q : ℕ := ssSampleBudget c (Fintype.card V) ε
    1 - 8 / n_r - 4 * n_r ^ (-(1 / 2 : ℝ)) ≤
      (jointSSMeasure (balancedSBMMeasure V comm p r) q).real
        {x : JointSSOutcome V q |
          ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
            x.sample = some ω ∧
            (c_r / 2) * (n_r * (p : ℝ)) ≤ (maxDegreeNat x.graph : ℝ) ∧
            (maxDegreeNat x.graph : ℝ) ≤ 2 * (n_r * (p : ℝ)) ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              (6 * K_sbm / Real.sqrt c + (96 / (5 * c_r * c)) * C_abs) *
                ε * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r)} := by
  set n_r : ℝ := (Fintype.card V : ℝ)
  set K_sbm : ℝ := min ((8 / 3) * (Fintype.card κ : ℝ)) ((8 / 3) / c_r)
  have hn2 : 2 ≤ n_r := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  refine (sbm_delocalized_distortion_joint_probReal_ge hbal hm3 p r hc_r_pos hcr hrp hc hε0 hε
    hregime hn hmargin).trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro x ⟨hG, ω, hsome, hΔ_lo, hΔ_hi, hSS⟩
  have hΔ_pos : 0 < (maxDegreeNat x.graph : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have habs_Δ : ε * (maxDegreeNat x.graph : ℝ) ≤
      C_abs * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) := by
    have hdiv_le : Real.log n_r / (2 * n_r * (p : ℝ)) ≤
        Real.log n_r / (maxDegreeNat x.graph : ℝ) :=
      div_le_div_of_nonneg_left hlog_pos.le hΔ_pos (by linarith)
    have hε_Δ := habs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hC_abs)
    calc ε * (maxDegreeNat x.graph : ℝ)
        ≤ C_abs * Real.sqrt (Real.log n_r / (maxDegreeNat x.graph : ℝ)) *
            (maxDegreeNat x.graph : ℝ) := mul_le_mul_of_nonneg_right hε_Δ hΔ_pos.le
      _ = C_abs * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) := by
          rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hΔ_pos.le]
          have hs_pos : 0 < Real.sqrt (maxDegreeNat x.graph : ℝ) := Real.sqrt_pos.mpr hΔ_pos
          have hsq := Real.mul_self_sqrt hΔ_pos.le
          field_simp [hs_pos.ne']
          rw [sq, hsq]
  refine ⟨hG, ω, hsome, hΔ_lo, hΔ_hi, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left habs_Δ (show 0 ≤ (96 / (5 * c_r * c)) * ε by positivity)
  have hcoeff : (96 / (5 * c_r * c)) * ε ^ 2 * (maxDegreeNat x.graph : ℝ) =
      (96 / (5 * c_r * c)) * ε * (ε * (maxDegreeNat x.graph : ℝ)) := by ring
  have hrhs : (6 * K_sbm / Real.sqrt c) * ε *
          Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) +
        (96 / (5 * c_r * c)) * ε *
          (C_abs * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r)) =
      (6 * K_sbm / Real.sqrt c + (96 / (5 * c_r * c)) * C_abs) *
        ε * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) := by ring
  change |networkAdjSpectralRadius (ssSparsifier hG ω) -
      (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
    (6 * K_sbm / Real.sqrt c) * ε * Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) +
      (96 / (5 * c_r * c)) * ε ^ 2 * (maxDegreeNat x.graph : ℝ) at hSS
  linarith

/-- **Asymptotic `1 - o(1)` balanced SBM sparsification corollary**:
for any fixed number of communities `k ≥ 1`, inter/intra ratio `0 < c_r` with
`c_r * p(m) ≤ r(m) ≤ p(m)` along block sizes `m + 3 → ∞` (`n = k * (m + 3)`), `4 ≤ c`,
`0 < ε ≤ 1 / 2`, and `n * p(m) / (k * log n) → ∞`, the joint probability under
`jointSSMeasure (balancedSBMFin k (m + 3) (p m) (r m)) q` that `G` is connected, `Δ = Θ(n p)`,
and `|λ₁(A_H) - λ₁(A_G)| ≤ O(ε √(Δ log n)) + O(ε² Δ)` converges to `1` as `m → ∞`. -/
theorem tendsto_sbm_delocalized_distortion_joint_probReal (k : ℕ) (hk : 1 ≤ k)
    (p r : ℕ → unitInterval) {c_r c ε : ℝ} (hc_r_pos : 0 < c_r)
    (hcr : ∀ m : ℕ, c_r * (p m : ℝ) ≤ (r m : ℝ))
    (hrp : ∀ m : ℕ, (r m : ℝ) ≤ (p m : ℝ))
    (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hregime : Tendsto (fun m : ℕ ↦
      ((k * (m + 3) : ℕ) : ℝ) * (p m : ℝ) /
        ((k : ℝ) * Real.log ((k * (m + 3) : ℕ) : ℝ))) atTop atTop) :
    Tendsto (fun m : ℕ ↦
      let _ : Nontrivial (Fin k × Fin (m + 3)) :=
        ⟨⟨(⟨0, hk⟩, ⟨0, by omega⟩), (⟨0, hk⟩, ⟨1, by omega⟩), fun h ↦ by cases h⟩⟩
      let q := ssSampleBudget c (Fintype.card (Fin k × Fin (m + 3))) ε
      let n_r : ℝ := (Fintype.card (Fin k × Fin (m + 3)) : ℝ)
      let K_sbm : ℝ := min ((8 / 3) * (k : ℝ)) ((8 / 3) / c_r)
      (jointSSMeasure (balancedSBMFin k (m + 3) (p m) (r m)) q).real
        {x : JointSSOutcome (Fin k × Fin (m + 3)) q |
          ∃ (hG : x.graph.Connected) (ω : Fin q → GraphEdge x.graph),
            x.sample = some ω ∧
            (c_r / 2) * (n_r * (p m : ℝ)) ≤ (maxDegreeNat x.graph : ℝ) ∧
            (maxDegreeNat x.graph : ℝ) ≤ 2 * (n_r * (p m : ℝ)) ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) -
                (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
              (6 * K_sbm / Real.sqrt c) * ε *
                  Real.sqrt ((maxDegreeNat x.graph : ℝ) * Real.log n_r) +
                (192 / (5 * c_r * c)) * ε ^ 2 * (maxDegreeNat x.graph : ℝ)})
      atTop (nhds 1) := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  set K_sbm : ℝ := min ((8 / 3) * (k : ℝ)) ((8 / 3) / c_r)
  set M : ℝ := 144 ^ 2 * (k : ℝ) / c_r ^ 2
  have hev_M := hregime.eventually (eventually_ge_atTop M)
  have hev_n0 : ∀ᶠ m : ℕ in atTop, delocSampleThreshold K_sbm c ≤ k * (m + 3) :=
    (eventually_ge_atTop (delocSampleThreshold K_sbm c)).mono fun m hm ↦ by
      calc delocSampleThreshold K_sbm c ≤ m + 3 := by omega
        _ = 1 * (m + 3) := (one_mul _).symm
        _ ≤ k * (m + 3) := Nat.mul_le_mul_right (m + 3) hk
  have ht_mul : Tendsto (fun m : ℕ ↦ k * (m + 3)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by
      calc m + 3 = 1 * (m + 3) := (one_mul _).symm
        _ ≤ k * (m + 3) := Nat.mul_le_mul_right (m + 3) hk) (tendsto_add_atTop_nat 3)
  have hcast : Tendsto (fun m : ℕ ↦ ((k * (m + 3) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht_mul
  have hlo : Tendsto (fun m : ℕ ↦
      1 - 8 / ((k * (m + 3) : ℕ) : ℝ) -
        4 * ((k * (m + 3) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 8 / ((k * (m + 3) : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [Function.comp_def, div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcast)
    have h2 : Tendsto (fun m : ℕ ↦ 4 * ((k * (m + 3) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
        atTop (nhds 0) := by
      simpa [Function.comp_def] using
        tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hcast)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun m ↦ by
      let _ : Nontrivial (Fin k × Fin (m + 3)) :=
        ⟨⟨(⟨0, hk⟩, ⟨0, by omega⟩), (⟨0, hk⟩, ⟨1, by omega⟩), fun h ↦ by cases h⟩⟩
      exact measureReal_le_one)
  refine (hev_M.and hev_n0).mono fun m ⟨hM, hn0⟩ ↦ ?_
  let _ : Nontrivial (Fin k × Fin (m + 3)) :=
    ⟨⟨(⟨0, hk⟩, ⟨0, by omega⟩), (⟨0, hk⟩, ⟨1, by omega⟩), fun h ↦ by cases h⟩⟩
  have hcard : Fintype.card (Fin k × Fin (m + 3)) = k * (m + 3) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hk_card : Fintype.card (Fin k) = k := Fintype.card_fin k
  set n_r : ℝ := ((k * (m + 3) : ℕ) : ℝ)
  have hn3 : 3 ≤ n_r := by
    dsimp [n_r]; exact_mod_cast (show 3 ≤ k * (m + 3) by
      calc 3 ≤ 1 * (m + 3) := by omega
        _ ≤ k * (m + 3) := Nat.mul_le_mul_right (m + 3) hk)
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hreg_m : 144 ^ 2 * (k : ℝ) ^ 2 * Real.log n_r ≤ c_r ^ 2 * (n_r * (p m : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (mul_pos hk_pos hlog_pos)).mp hM) (sq_nonneg c_r)
    have hsimpl : c_r ^ 2 * (M * ((k : ℝ) * Real.log n_r)) =
        144 ^ 2 * (k : ℝ) ^ 2 * Real.log n_r := by dsimp [M]; field_simp [hc_r_pos.ne']
    linarith
  have hc_pos : 0 < c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  by_cases hmargin : 8 * ε / Real.sqrt c ≤ (5 / 12) * c_r
  · have hres := sbm_delocalized_distortion_joint_probReal_ge
      (hbal := isBalancedPartition_prod_fst k (m + 3)) (by omega : 3 ≤ m + 3)
      (p m) (r m) hc_r_pos (hcr m) (hrp m) hc hε0 hε
      (by simpa only [hcard, hk_card] using hreg_m)
      (by simpa only [hcard, hk_card, K_sbm] using hn0) hmargin
    dsimp only at hres ⊢
    rw [balancedSBMFin_def]
    simp only [hcard, hk_card] at hres ⊢
    refine hres.trans (measureReal_mono ?_ (measure_ne_top _ _))
    rintro x ⟨hG, ω, hsome, hΔ_lo, hΔ_hi, hSS⟩
    refine ⟨hG, ω, hsome, hΔ_lo, hΔ_hi, hSS.trans ?_⟩
    have hnn : 0 ≤ (96 / (5 * c_r * c)) * ε ^ 2 * (maxDegreeNat x.graph : ℝ) := by positivity
    have hdbl : (192 / (5 * c_r * c)) * ε ^ 2 * (maxDegreeNat x.graph : ℝ) =
        2 * ((96 / (5 * c_r * c)) * ε ^ 2 * (maxDegreeNat x.graph : ℝ)) := by ring
    dsimp only [K_sbm] at *
    linarith
  · push Not at hmargin
    have hε_gt : (5 / 96) * c_r * Real.sqrt c < ε := by
      have h1 : (5 / 12) * c_r * Real.sqrt c < 8 * ε := (lt_div_iff₀ hsc_pos).mp hmargin
      linarith
    set q : ℕ := ssSampleBudget c (Fintype.card (Fin k × Fin (m + 3))) ε
    let GoodGraph : SimpleGraph (Fin k × Fin (m + 3)) → Prop := fun G ↦
      (c_r / 2) * (n_r * (p m : ℝ)) ≤ (maxDegreeNat G : ℝ) ∧
      (maxDegreeNat G : ℝ) ≤ 2 * (n_r * (p m : ℝ))
    let GoodSS : ∀ G : SimpleGraph (Fin k × Fin (m + 3)),
        G.Connected → (Fin q → GraphEdge G) → Prop :=
      fun G hG ω ↦
        |networkAdjSpectralRadius (ssSparsifier hG ω) -
            (let _ := Classical.decRel G.Adj; G.adjSpectralRadius)| ≤
          2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c
    have hG_prob : 1 - 8 / n_r ≤ (balancedSBMFin k (m + 3) (p m) (r m)).real
        {G : SimpleGraph (Fin k × Fin (m + 3)) | G.Connected ∧ GoodGraph G} := by
      rw [balancedSBMFin_def]
      dsimp only [n_r]; rw [← hcard]
      refine (sbm_theta_np_spectral_and_delocalized_probReal_ge
        (isBalancedPartition_prod_fst k (m + 3)) (by omega : 3 ≤ m + 3) (p m) (r m)
        hc_r_pos (hcr m) (hrp m) (by simpa only [hcard, hk_card] using hreg_m)).trans
        (measureReal_mono ?_ (measure_ne_top _ _))
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      obtain ⟨hconn, hΔ_lo, hΔ_hi, _, _, _, _, _⟩ := hG
      rw [hcard] at hΔ_lo hΔ_hi
      exact ⟨hconn, (le_max_left _ _).trans hΔ_lo, hΔ_hi⟩
    have hSS_prob : ∀ (G : SimpleGraph (Fin k × Fin (m + 3))) (hG : G.Connected), GoodGraph G →
        1 - 4 * n_r ^ (-(1 / 2 : ℝ)) ≤ (ssSampleMeasure hG q).real {ω | GoodSS G hG ω} := by
      intro G hG _
      classical
      have hweyl := ssSparsifier_abs_adjSpectralRadius_sub_probReal_ge hG hc hε0 hε
      have hle4 : 1 - 4 * n_r ^ (-(1 / 2 : ℝ)) ≤
          1 - 2 * (Fintype.card (Fin k × Fin (m + 3)) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hcard]; dsimp only [n_r]
        linarith [show 0 ≤ ((k * (m + 3) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]
      exact hle4.trans (by simpa only [GoodSS, q] using hweyl)
    have hcomp := jointSSMeasure_real_ge_of_cond
      (μG := balancedSBMFin k (m + 3) (p m) (r m)) (q := q)
      (GoodGraph := GoodGraph) (GoodSS := GoodSS) (δ₁ := 8 / n_r)
      (δ₂ := 4 * n_r ^ (-(1 / 2 : ℝ))) (by positivity) (by positivity) hG_prob hSS_prob
    dsimp only at hcomp ⊢; rw [hcard]
    refine hcomp.trans (measureReal_mono ?_ (measure_ne_top _ _))
    rintro x ⟨hG, ω, hsome, ⟨hΔ_lo, hΔ_hi⟩, hSS⟩
    have hcoef2 : 2 * ε / Real.sqrt c ≤ (192 / (5 * c_r * c)) * ε ^ 2 := by
      have hcoef : 2 / Real.sqrt c ≤ (192 / (5 * c_r * c)) * ε := by
        rw [div_le_iff₀ hsc_pos]
        have hsc2 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
        have hlt : 2 * c * c_r < (192 / 5) * (ε * Real.sqrt c) := by
          have hmul := mul_lt_mul_of_pos_right hε_gt hsc_pos
          rw [mul_assoc, hsc2] at hmul; linarith
        have heq : (192 / (5 * c_r * c)) * ε * Real.sqrt c =
            ((192 / 5) * (ε * Real.sqrt c)) / (c * c_r) := by
          field_simp [hc_pos.ne', hc_r_pos.ne']
        rw [heq, le_div_iff₀ (mul_pos hc_pos hc_r_pos)]; linarith
      calc 2 * ε / Real.sqrt c = (2 / Real.sqrt c) * ε := by ring
        _ ≤ ((192 / (5 * c_r * c)) * ε) * ε := mul_le_mul_of_nonneg_right hcoef hε0.le
        _ = (192 / (5 * c_r * c)) * ε ^ 2 := by ring
    have hSS' : |networkAdjSpectralRadius (ssSparsifier hG ω) -
        (let _ := Classical.decRel x.graph.Adj; x.graph.adjSpectralRadius)| ≤
        2 * ε * (maxDegreeNat x.graph : ℝ) / Real.sqrt c := by
      classical simpa only [GoodSS] using hSS
    have hweyl_inv : 2 * ε * (maxDegreeNat x.graph : ℝ) / Real.sqrt c ≤
        (192 / (5 * c_r * c)) * ε ^ 2 * (maxDegreeNat x.graph : ℝ) := by
      simpa only [mul_div_right_comm] using
        mul_le_mul_of_nonneg_right hcoef2 (Nat.cast_nonneg (maxDegreeNat x.graph))
    have hK_nn : 0 ≤ K_sbm := le_min (by positivity) (by positivity)
    exact ⟨hG, ω, hsome, hΔ_lo, hΔ_hi,
      (hSS'.trans hweyl_inv).trans (le_add_of_nonneg_left (by positivity))⟩

end BalancedSBMCorollaries

/-! ### 4. Resolvent Condition Rows for Erdős–Rényi and Balanced SBM -/

section RandomGraphResolventRows

/-- **Erdős–Rényi `c = 4` resolvent-condition threshold**:
when `2500 * log n ≤ n * p` (`2 ≤ n`), with probability at least `1 - 6 / n` under
`SimpleGraph.binomialRandom V p`, `G` is connected and the `c = 4` resolvent threshold satisfies
`adjSpectralGap G / (4 * Δ(G)) ≥ 1 / 4 - 3 * √(log n / (n * p))` (hence every
`ε ≤ 1 / 4 - 3 * √(log n / (n * p))` satisfies `8 * ε * Δ(G) / √4 ≤ adjSpectralGap G`). -/
theorem er_resolventThreshold_probReal_ge {V : Type*} [Fintype V] [Nontrivial V]
    (p : unitInterval)
    (hregime : 2500 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (p : ℝ)) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    1 - 6 / n_r ≤ (SimpleGraph.binomialRandom V p).real {G : SimpleGraph V |
      G.Connected ∧
      1 / 4 - 3 * Real.sqrt (Real.log n_r / (n_r * (p : ℝ))) ≤
        adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) ∧
      ∀ {ε : ℝ}, ε ≤ 1 / 4 - 3 * Real.sqrt (Real.log n_r / (n_r * (p : ℝ))) →
        8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt 4 ≤ adjSpectralGap G} := by
  set n_r : ℝ := (Fintype.card V : ℝ)
  set τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
  have hn2 : 2 ≤ n_r := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hnp_pos : 0 < n_r * (p : ℝ) := by linarith
  have h125τ : 12.5 * τ ≤ n_r * (p : ℝ) := er_tau_le_np hn2 hregime
  have hτ_eq : 3 * τ / (4 * (n_r * (p : ℝ))) = 3 * Real.sqrt (Real.log n_r / (n_r * (p : ℝ))) := by
    dsimp [τ]
    rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hnp_pos.le (Real.log n_r)]
    have hs_pos : 0 < Real.sqrt (n_r * (p : ℝ)) := Real.sqrt_pos.mpr hnp_pos
    have hsq := Real.mul_self_sqrt hnp_pos.le
    calc 3 * (4 * (Real.sqrt (n_r * (p : ℝ)) * Real.sqrt (Real.log n_r))) / (4 * (n_r * (p : ℝ)))
        = 3 * (Real.sqrt (n_r * (p : ℝ)) * Real.sqrt (Real.log n_r)) /
            (Real.sqrt (n_r * (p : ℝ)) * Real.sqrt (n_r * (p : ℝ))) := by rw [hsq]; ring
      _ = 3 * (Real.sqrt (Real.log n_r) / Real.sqrt (n_r * (p : ℝ))) := by
            field_simp [hs_pos.ne']
  refine (er_spectral_and_delocalized_probReal_ge p Fintype.one_lt_card hregime).trans
    (measureReal_mono fun G ⟨hconn, _, hmaxdeg, _, hgap, _⟩ ↦ ?_)
  have hΔ_pos : 0 < (maxDegreeNat G : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hconn))
  have hΔ_le : (maxDegreeNat G : ℝ) ≤ n_r * (p : ℝ) + τ := by linarith [p.2.1]
  have hthresh : 1 / 4 - 3 * Real.sqrt (Real.log n_r / (n_r * (p : ℝ))) ≤
      adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) := by
    have h1 : 1 / 4 - 3 * τ / (4 * (n_r * (p : ℝ))) ≤
        (n_r * (p : ℝ) - 2 * τ) / (4 * (n_r * (p : ℝ) + τ)) := by
      have hτ_nn : 0 ≤ τ := by dsimp [τ]; positivity
      rw [div_sub_div _ _ (by norm_num) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg τ]
    have h2 : (n_r * (p : ℝ) - 2 * τ) / (4 * (n_r * (p : ℝ) + τ)) ≤
        (n_r * (p : ℝ) - 2 * τ) / (4 * (maxDegreeNat G : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have h3 : (n_r * (p : ℝ) - 2 * τ) / (4 * (maxDegreeNat G : ℝ)) ≤
        adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) :=
      div_le_div_of_nonneg_right hgap.le (by positivity)
    rw [← hτ_eq]; exact (h1.trans h2).trans h3
  exact ⟨hconn, hthresh, fun hε ↦ (resolventCondition_four_iff hconn _).mpr (hε.trans hthresh)⟩

/-- **Balanced SBM `c = 4` resolvent-condition threshold**:
for a balanced `k`-community SBM (`[Nonempty κ]`, block size `m ≥ 3`, `n = k * m`) with
`c_r * p ≤ r ≤ p` (`0 < c_r`) and `144 ^ 2 * k ^ 2 * log n ≤ c_r ^ 2 * (n * p)`:
with probability at least `1 - 8 / n` under `balancedSBMMeasure V comm p r`, `G` is connected and
the `c = 4` resolvent threshold satisfies
`(1 - δ_err) * (k * r / (4 * (p + (k - 1) * r))) ≤ adjSpectralGap G / (4 * Δ(G))`, where
`δ_err = 12 * √(p * log n / (n * r ^ 2))`. -/
theorem sbm_resolventThreshold_probReal_ge {V κ : Type*} [Fintype V] [Fintype κ]
    [Nonempty κ] [Nontrivial V] {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m)
    (hm3 : 3 ≤ m) (p r : unitInterval) {c_r : ℝ} (hc_r_pos : 0 < c_r)
    (hcr : c_r * (p : ℝ) ≤ (r : ℝ)) (hrp : (r : ℝ) ≤ (p : ℝ))
    (hregime : 144 ^ 2 * (Fintype.card κ : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) ≤
      c_r ^ 2 * ((Fintype.card V : ℝ) * (p : ℝ))) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    let k_r : ℝ := (Fintype.card κ : ℝ)
    let δ_err : ℝ := 12 * Real.sqrt ((p : ℝ) * Real.log n_r / (n_r * (r : ℝ) ^ 2))
    1 - 8 / n_r ≤ (balancedSBMMeasure V comm p r).real {G : SimpleGraph V |
      G.Connected ∧
      (1 - δ_err) * (k_r * (r : ℝ) / (4 * ((p : ℝ) + (k_r - 1) * (r : ℝ)))) ≤
        adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) ∧
      (∀ {ε : ℝ},
        ε ≤ (1 - δ_err) * (k_r * (r : ℝ) / (4 * ((p : ℝ) + (k_r - 1) * (r : ℝ)))) →
          8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt 4 ≤ adjSpectralGap G)} := by
  set n_r : ℝ := (Fintype.card V : ℝ)
  set k_r : ℝ := (Fintype.card κ : ℝ)
  set τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
  set lam₁ : ℝ := sbmPopLambda1 (Fintype.card κ) m p r
  set δ_err : ℝ := 12 * Real.sqrt ((p : ℝ) * Real.log n_r / (n_r * (r : ℝ) ^ 2))
  obtain ⟨⟨hnp_pos, _, h36kτ, hgap_eq, _, _, _⟩, hsbm⟩ :=
    sbm_regime_probReal_ge hbal hm3 p r hc_r_pos hcr hrp hregime
  have hmul_nat : Fintype.card V = Fintype.card κ * m := card_eq_mul_of_isBalancedPartition hbal
  have hn_eq : n_r = k_r * (m : ℝ) := by dsimp [n_r, k_r]; exact_mod_cast hmul_nat
  have hk1 : 1 ≤ k_r := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : 0 < n_r := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by
    have : 2 ≤ n_r := Nat.ofNat_le_cast.mpr Fintype.one_lt_card; linarith)
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right hnp_pos hn_pos.le
  have hr_pos : 0 < (r : ℝ) := (mul_pos hc_r_pos hp_pos).trans_le hcr
  have hτ_nn : 0 ≤ τ := by dsimp [τ]; positivity
  have hnr_ge_cr : c_r * (n_r * (p : ℝ)) ≤ n_r * (r : ℝ) := by
    calc c_r * (n_r * (p : ℝ)) = n_r * (c_r * (p : ℝ)) := by ring
      _ ≤ n_r * (r : ℝ) := mul_le_mul_of_nonneg_left hcr hn_pos.le
  have h2τ_le_nr : 2 * τ ≤ n_r * (r : ℝ) := by
    have h36τ : 36 * τ ≤ c_r * (n_r * (p : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right hk1 (by positivity : 0 ≤ 36 * τ)]
    linarith
  set D_pop : ℝ := (m : ℝ) * ((p : ℝ) + (k_r - 1) * (r : ℝ))
  have hD_pop_ge : n_r * (r : ℝ) ≤ D_pop := by
    dsimp [D_pop]; rw [hn_eq]
    have h1 : (m : ℝ) * ((r : ℝ) + (k_r - 1) * (r : ℝ)) ≤
        (m : ℝ) * ((p : ℝ) + (k_r - 1) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    linarith [show (m : ℝ) * ((r : ℝ) + (k_r - 1) * (r : ℝ)) = k_r * (m : ℝ) * (r : ℝ) by ring]
  have hD_pop_pos : 0 < D_pop := (mul_pos hn_pos hr_pos).trans_le hD_pop_ge
  have hlam1_le_D : lam₁ ≤ D_pop := by
    dsimp [lam₁, D_pop]; rw [sbmPopLambda1_def]; linarith [p.2.1]
  have hδ_err_eq : δ_err = 3 * τ / (n_r * (r : ℝ)) := by
    dsimp [δ_err, τ]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hp_pos.le (Real.log n_r),
      Real.sqrt_mul hn_pos.le ((r : ℝ) ^ 2), Real.sqrt_sq hr_pos.le,
      Real.sqrt_mul (mul_nonneg hn_pos.le hp_pos.le) (Real.log n_r),
      Real.sqrt_mul hn_pos.le (p : ℝ)]
    have hsn_pos : 0 < Real.sqrt n_r := Real.sqrt_pos.mpr hn_pos
    have hsq := Real.mul_self_sqrt hn_pos.le
    field_simp [hsn_pos.ne', hn_pos.ne', hr_pos.ne']
    rw [sq, hsq]; ring
  have hratio_pop : k_r * (r : ℝ) / (4 * ((p : ℝ) + (k_r - 1) * (r : ℝ))) =
      (n_r * (r : ℝ)) / (4 * D_pop) := by
    dsimp [D_pop]; rw [hn_eq]
    have hpk_pos : 0 < (p : ℝ) + (k_r - 1) * (r : ℝ) :=
      add_pos_of_pos_of_nonneg hp_pos (mul_nonneg (by linarith) r.2.1)
    field_simp [hm_pos.ne', hpk_pos.ne']
  have h1 : (1 - δ_err) * (k_r * (r : ℝ) / (4 * ((p : ℝ) + (k_r - 1) * (r : ℝ)))) ≤
      (n_r * (r : ℝ) - 2 * τ) / (4 * (D_pop + τ)) := by
    rw [hratio_pop, hδ_err_eq]
    have hnr_pos : 0 < n_r * (r : ℝ) := mul_pos hn_pos hr_pos
    have hlhs_eq : (1 - 3 * τ / (n_r * (r : ℝ))) * ((n_r * (r : ℝ)) / (4 * D_pop)) =
        (n_r * (r : ℝ) - 3 * τ) / (4 * D_pop) := by field_simp [hnr_pos.ne', hD_pop_pos.ne']
    rw [hlhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hstep : 0 ≤ 4 * τ * (D_pop - n_r * (r : ℝ)) + 12 * τ ^ 2 :=
      add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hD_pop_ge)) (by positivity)
    linarith
  refine hsbm.trans (measureReal_mono fun G ⟨hconn, _, hmaxdeg, _, hgap, _⟩ ↦ ?_)
  have hΔ_pos : 0 < (maxDegreeNat G : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hconn))
  have hΔ_le_Dτ : (maxDegreeNat G : ℝ) ≤ D_pop + τ := by linarith
  have h2 : (n_r * (r : ℝ) - 2 * τ) / (4 * (D_pop + τ)) ≤
      (n_r * (r : ℝ) - 2 * τ) / (4 * (maxDegreeNat G : ℝ)) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr h2τ_le_nr) (by positivity) (by linarith)
  have hgap' : n_r * (r : ℝ) - 2 * τ ≤ adjSpectralGap G := by
    rw [← hgap_eq]; exact hgap.le
  have h3 : (n_r * (r : ℝ) - 2 * τ) / (4 * (maxDegreeNat G : ℝ)) ≤
      adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) :=
    div_le_div_of_nonneg_right hgap' (by positivity)
  have hthresh := (h1.trans h2).trans h3
  exact ⟨hconn, hthresh, fun hε ↦ (resolventCondition_four_iff hconn _).mpr (hε.trans hthresh)⟩

/-- **Two-community (`k = 2`) specialization of the balanced SBM resolvent threshold**:
for `balancedSBMFin 2 m p r` (`m ≥ 3`, `n = 2 * m`), `c_r * p ≤ r ≤ p` (`0 < c_r`), and
`4 * 144 ^ 2 * log n ≤ c_r ^ 2 * (n * p)`, with probability at least `1 - 8 / n`:
`(1 - δ_err) * (r / (2 * (p + r))) ≤ adjSpectralGap G / (4 * Δ(G))`, so every
`ε ≤ (1 - δ_err) * (r / (2 * (p + r)))` satisfies `8 * ε * Δ(G) / √4 ≤ adjSpectralGap G`. -/
theorem sbm_two_community_resolventThreshold_probReal_ge {m : ℕ} (hm3 : 3 ≤ m)
    (p r : unitInterval) {c_r : ℝ} (hc_r_pos : 0 < c_r)
    (hcr : c_r * (p : ℝ) ≤ (r : ℝ)) (hrp : (r : ℝ) ≤ (p : ℝ))
    (hregime : 4 * 144 ^ 2 * Real.log ((2 * m : ℕ) : ℝ) ≤
      c_r ^ 2 * (((2 * m : ℕ) : ℝ) * (p : ℝ))) :
    let n_r : ℝ := ((2 * m : ℕ) : ℝ)
    let δ_err : ℝ := 12 * Real.sqrt ((p : ℝ) * Real.log n_r / (n_r * (r : ℝ) ^ 2))
    1 - 8 / n_r ≤ (balancedSBMFin 2 m p r).real {G : SimpleGraph (Fin 2 × Fin m) |
      G.Connected ∧
      (1 - δ_err) * ((r : ℝ) / (2 * ((p : ℝ) + (r : ℝ)))) ≤
        adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) ∧
      (∀ {ε : ℝ}, ε ≤ (1 - δ_err) * ((r : ℝ) / (2 * ((p : ℝ) + (r : ℝ)))) →
        8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt 4 ≤ adjSpectralGap G)} := by
  let _ : Nontrivial (Fin 2 × Fin m) :=
    ⟨⟨(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩), fun h ↦ by cases h⟩⟩
  have hcard : Fintype.card (Fin 2 × Fin m) = 2 * m := by simp [Fintype.card_prod, Fintype.card_fin]
  have hk2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hreg' : 144 ^ 2 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
      Real.log (Fintype.card (Fin 2 × Fin m) : ℝ) ≤
      c_r ^ 2 * ((Fintype.card (Fin 2 × Fin m) : ℝ) * (p : ℝ)) := by
    rw [hcard, hk2, Nat.cast_ofNat]
    linarith [show 144 ^ 2 * (2 : ℝ) ^ 2 = 4 * 144 ^ 2 by norm_num]
  have hgen := sbm_resolventThreshold_probReal_ge (isBalancedPartition_prod_fst 2 m) hm3 p r
    hc_r_pos hcr hrp hreg'
  dsimp only at hgen ⊢
  rw [balancedSBMFin_def]
  have hsimpl : (Fintype.card (Fin 2) : ℝ) * (r : ℝ) /
      (4 * ((p : ℝ) + ((Fintype.card (Fin 2) : ℝ) - 1) * (r : ℝ))) =
      (r : ℝ) / (2 * ((p : ℝ) + (r : ℝ))) := by
    rw [hk2, Nat.cast_ofNat]
    have h4 : 4 * ((p : ℝ) + (2 - 1) * (r : ℝ)) = 2 * (2 * ((p : ℝ) + (r : ℝ))) := by ring
    rw [h4, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simpa only [hcard, hsimpl] using hgen

end RandomGraphResolventRows

/-! ### 5. Concrete Intended-Domain Joint Non-Vacuity Theorem -/

section JointNonVacuity

/-- **Joint intended-domain non-vacuity check on `rooksGraphEightFour` ($K_8 \square K_4$)**:
on the connected, non-complete, non-empty $32$-vertex $10$-regular Ramanujan Rook's graph
`G = rooksGraphEightFour`, at `c = 6` and `ε = 1 / 10`, the canonical sample budget
`q = ssSampleBudget 6 32 (1 / 10)` simultaneously satisfies both
`spielman_srivastava_probReal_ge_of_ge_six_mul` and
`delocalized_adjSpectralRadius_distortion_probReal_ge_four` with joint probability `> 1 / 5`. -/
theorem rooksGraphEightFour_joint_sparsifier_and_distortion_nonvacuity :
    let G := rooksGraphEightFour
    let hG := connected_rooksGraphEightFour
    let c : ℝ := 6
    let ε : ℝ := 1 / 10
    let n : ℕ := Fintype.card (Fin 8 × Fin 4)
    let q : ℕ := ssSampleBudget c n ε
    n = 32 ∧ G ≠ ⊥ ∧ G ≠ ⊤ ∧
      delocSampleThreshold 1 c ≤ n ∧
      8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G ∧
      (1 / 5 : ℝ) < 1 - 2 / (n : ℝ) - 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      1 - 2 / (n : ℝ) - 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (ssSampleMeasure hG q).real
          {ω : Fin q → GraphEdge G |
            IsLaplacianSparsifier G (ssSparsifier hG ω) ε ∧
            |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
              4 * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (n : ℝ)) /
                  Real.sqrt (c * (n : ℝ)) +
                8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G)} ∧
      ∃ ω : Fin q → GraphEdge G,
        IsLaplacianSparsifier G (ssSparsifier hG ω) ε ∧
        |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
          4 * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (n : ℝ)) /
              Real.sqrt (c * (n : ℝ)) +
            8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G) := by
  intro G hG c ε n q
  have hn : n = 32 := by decide
  have hne_bot : G ≠ ⊥ := by
    intro hbot
    have hadj : G.Adj (0, 0) (0, 1) := by
      rw [rooksGraphEightFour_adj]; exact Or.inr ⟨by decide, rfl⟩
    rw [hbot] at hadj; exact hadj
  have hne_top : G ≠ ⊤ := by
    intro htop
    have hadj : (⊤ : SimpleGraph (Fin 8 × Fin 4)).Adj (0, 0) (1, 1) := by decide
    rw [← htop, rooksGraphEightFour_adj] at hadj
    rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have hthresh : delocSampleThreshold 1 c ≤ n := by
    rw [delocSampleThreshold_one_eq_two (by dsimp [c]; norm_num), hn]; norm_num
  have hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G := by
    rw [maxDegreeNat_rooksGraphEightFour, adjSpectralGap_rooksGraphEightFour]; dsimp [c, ε]
    have hs6 : (2 : ℝ) ≤ Real.sqrt 6 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [div_le_iff₀ (by positivity)]; linarith
  have hprob_gt : (1 / 5 : ℝ) < 1 - 2 / (n : ℝ) - 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hn, Nat.cast_ofNat, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have hs32 : (11 / 2 : ℝ) < Real.sqrt 32 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hinv : 4 * (Real.sqrt 32)⁻¹ < 8 / 11 := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 11)]; linarith
    linarith
  have hss := spielman_srivastava_probReal_ge_of_ge_six_mul hG
    (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num) (le_ssSampleBudget 6 n ε)
  have hdeloc : IsDelocalized G 1 :=
    isDelocalized_one_of_isRegularOfDegree hG isRegularOfDegree_rooksGraphEightFour
  have hdist := delocalized_adjSpectralRadius_distortion_probReal_ge_four hG hdeloc
    (by dsimp [c]; norm_num) (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num) hgap hthresh
  set E_sp : Set (Fin q → GraphEdge G) :=
    {ω | IsLaplacianSparsifier G (ssSparsifier hG ω) ε}
  set E_dist : Set (Fin q → GraphEdge G) :=
    {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
      4 * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (c * (n : ℝ)) +
        8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G)}
  have hdist' : 1 - 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (ssSampleMeasure hG q).real E_dist := by
    simpa only [E_dist, mul_one] using hdist
  have hjoint : 1 - 2 / (n : ℝ) - 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real (E_sp ∩ E_dist) := by
    have hc_sp : (ssSampleMeasure hG q).real E_spᶜ ≤ 2 / (n : ℝ) := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
    have hc_dist : (ssSampleMeasure hG q).real E_distᶜ ≤ 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
    have hci : (ssSampleMeasure hG q).real (E_sp ∩ E_dist)ᶜ ≤
        2 / (n : ℝ) + 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Set.compl_inter E_sp E_dist ▸ (measureReal_union_le E_spᶜ E_distᶜ).trans
        (add_le_add hc_sp hc_dist)
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hci; linarith
  obtain ⟨ω₀, hω₀⟩ : (E_sp ∩ E_dist).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : (ssSampleMeasure hG q).real (E_sp ∩ E_dist) = 0 := by simp [hemp]
    linarith
  exact ⟨hn, hne_bot, hne_top, hthresh, hgap, hprob_gt, hjoint, ω₀, hω₀⟩

end JointNonVacuity

end Papers.arxiv_2606_07459
