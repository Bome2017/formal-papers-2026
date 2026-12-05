module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Alexandre Anahory
   Simoes, Leonardo Colombo, "Safety-Critical Control for Quadrotor UAVs via Decentralized
   Navigation Functions", arXiv:2608.13507 (v1), https://arxiv.org/abs/2608.13507. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13507.NavigationControl
public import Mathlib.Analysis.Convex.Function

/-!
# Robust Safety-Critical Control via GP-HOCBF-QP

Formalizes Section IV of Omayra Yago Nieto, Alexandre Anahory
Simoes, and Leonardo Colombo, *Safety-Critical Control for Quadrotor UAVs via Decentralized
Navigation Functions* (`arXiv:2608.13507v1`, `12ago26.tex`):

1. **GP uncertainty and robust HOCBF deviation (Assumption 4.1 & Lemma 4.2,
   )**:
   exact thrust-independent error formula `hocbfPhi2_sub_learnedHocbfPhi2`, deterministic
   robustness bound `abs_hocbfPhi2_sub_learnedHocbfPhi2_le` on the pairwise GP confidence event
   `Eᵢ ∩ Eⱼ`, pairwise probability lower bound `prob_pairwiseConfidenceEvent_ge`, and the full
   robust HOCBF deviation lemma `lemma_robust_hocbf_deviation`.
2. **Aggregated robust HOCBF-QP properties (Remark 4.3)**:
   affine structure of the pairwise HOCBF constraint in the thrust magnitudes `(fᵢ, fⱼ)`
   (`learnedHocbfPhi2_affine_in_thrust`), convexity and compactness of the feasible thrust set
   (`convex_aggQPFeasibleSet`, `isCompact_aggQPFeasibleSet`), continuity and strict convexity of
   the quadratic objective (`continuous_aggQPObjective`, `strictConvexOn_aggQPObjective`),
   existence and uniqueness of the QP minimizer whenever feasible (`aggQPMinimizer_unique`,
   `existsUnique_aggQPMinimizer`), and nominal-thrust preservation
   `aggQPMinimizer_eq_nominal_of_feasible`.
3. **Probabilistic safety guarantee (Theorem 4.5, ) and minimal
   intervention (Corollary 4.6, )**:
   joint GP confidence probability bound `prob_teamGPConfidenceEvent_ge`
   (`P(E_{GP}) ≥ 1 - ∑_{i ∈ V} δᵢ`), forward invariance of `Cᴴ` and pairwise collision avoidance
   `‖pᵢ(t) - pⱼ(t)‖ ≥ d_min` conditioned on `E_{GP}` and with probability at least
   `1 - ∑_{i ∈ V} δᵢ` (`theorem_probabilistic_safety`), and minimal intervention recovery of the
   nominal controller and Proposition 3.2 implementation dynamics (`corollary_minimal_intervention`,
   `corollary_minimal_intervention_navForce`).

## Main declarations

- `hocbfPhi2_sub_learnedHocbfPhi2`, `abs_hocbfPhi2_sub_learnedHocbfPhi2_le`,
  `prob_pairwiseConfidenceEvent_ge`, `lemma_robust_hocbf_deviation`.
- `learnedHocbfPhi2_affine_in_thrust`, `convex_aggQPFeasibleSet`, `isCompact_thrustBoxSet`,
  `isCompact_aggQPFeasibleSet`, `continuous_aggQPObjective`, `strictConvexOn_aggQPObjective`,
  `aggQPMinimizer_unique`, `existsUnique_aggQPMinimizer`,
  `aggQPMinimizer_eq_nominal_of_feasible`.
- `prob_teamGPConfidenceEvent_ge`, `theorem_probabilistic_safety`,
  `corollary_minimal_intervention`, `corollary_minimal_intervention_navForce`.

## Source correspondence

`12ago26.tex`, Section IV:
- Assumption 4.1 and Lemma 4.2 (,
  equations `\eqref{eq:learned_relative_acceleration}`–`\eqref{eq:robust_hocbf_bound}`):
  `lemma_robust_hocbf_deviation`.
- Aggregated QP `\eqref{eq:aggregated_qp}`–`\eqref{eq:safe_applied_input}` and Remark 4.3:
  `learnedHocbfPhi2_affine_in_thrust`, `convex_aggQPFeasibleSet`, `isCompact_aggQPFeasibleSet`,
  `aggQPMinimizer_unique`, `existsUnique_aggQPMinimizer`.
- Theorem 4.5: `theorem_probabilistic_safety`.
- Corollary 4.6: `corollary_minimal_intervention`,
  `corollary_minimal_intervention_navForce`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2608_13507

/-! ### 1. GP uncertainty and robust HOCBF deviation (Lemma 4.2) -/

section RobustHOCBFDeviation

/-- Exact identity for the difference `φ₂,ᵢⱼ(x, f) - φ̂₂,ᵢⱼ(x, f)`: all thrust terms cancel, so
the discrepancy depends solely on the position difference `pᵢ - pⱼ` and the GP force estimation
errors `Δ_{f,i} - μ_{f,i}` and `Δ_{f,j} - μ_{f,j}`, independently of `(fᵢ, fⱼ)`. -/
theorem hocbfPhi2_sub_learnedHocbfPhi2 (m₁ m₂ : ℝ) (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ)
    (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ)
    (Δf₁ Δf₂ μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) :
    hocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ Δf₁ Δf₂ -
        learnedHocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ μf₁ μf₂ =
      2 * inner ℝ (x₁.pos - x₂.pos)
        ((1 / m₁) • (Δf₁ - μf₁) - (1 / m₂) • (Δf₂ - μf₂)) := by
  simp only [hocbfPhi2_apply, learnedHocbfPhi2_apply, learnedPairwiseSafetyDDot_apply,
    pairwiseSafetyDDot_apply, learnedRelAccel_apply, relAcceleration_apply]
  have hvec :
      ((f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
          (1 / m₁) • Δf₁ - (1 / m₂) • Δf₂) -
        ((f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
          (1 / m₁) • μf₁ - (1 / m₂) • μf₂) =
        (1 / m₁) • (Δf₁ - μf₁) - (1 / m₂) • (Δf₂ - μf₂) := by
    simp only [smul_sub]
    abel
  calc (2 * ‖x₁.vel - x₂.vel‖ ^ 2 +
          2 * inner ℝ (x₁.pos - x₂.pos)
            ((f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
              (1 / m₁) • Δf₁ - (1 / m₂) • Δf₂) +
          α₁' (pairwiseSafety dMin x₁.pos x₂.pos) * pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel +
          α₂ (hocbfPhi1 α₁ dMin x₁ x₂)) -
        (2 * ‖x₁.vel - x₂.vel‖ ^ 2 +
          2 * inner ℝ (x₁.pos - x₂.pos)
            ((f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
              (1 / m₁) • μf₁ - (1 / m₂) • μf₂) +
          α₁' (pairwiseSafety dMin x₁.pos x₂.pos) * pairwiseSafetyDot x₁.pos x₁.vel x₂.pos x₂.vel +
          α₂ (hocbfPhi1 α₁ dMin x₁ x₂))
      = 2 * (inner ℝ (x₁.pos - x₂.pos)
            ((f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
              (1 / m₁) • Δf₁ - (1 / m₂) • Δf₂) -
          inner ℝ (x₁.pos - x₂.pos)
            ((f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
              (1 / m₁) • μf₁ - (1 / m₂) • μf₂)) := by ring
    _ = 2 * inner ℝ (x₁.pos - x₂.pos)
          (((f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
              (1 / m₁) • Δf₁ - (1 / m₂) • Δf₂) -
            ((f₁ / m₁) • rotAct x₁.attitude e3Vec - (f₂ / m₂) • rotAct x₂.attitude e3Vec +
              (1 / m₁) • μf₁ - (1 / m₂) • μf₂)) := by rw [← inner_sub_right]
    _ = 2 * inner ℝ (x₁.pos - x₂.pos)
          ((1 / m₁) • (Δf₁ - μf₁) - (1 / m₂) • (Δf₂ - μf₂)) := by rw [hvec]

/-- Deterministic discrepancy bound on the joint confidence event `Eᵢ ∩ Eⱼ`:
`|φ₂,ᵢⱼ(x, f) - φ̂₂,ᵢⱼ(x, f)| ≤ ρᵢⱼ(x)` for all `(f₁, f₂)`. -/
theorem abs_hocbfPhi2_sub_learnedHocbfPhi2_le {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ) {x₁ x₂ : QuadrotorState} (f₁ f₂ : ℝ)
    {Δf₁ Δf₂ μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)} {bound₁ bound₂ : ℝ}
    (hb₁ : ‖Δf₁ - μf₁‖ ≤ bound₁) (hb₂ : ‖Δf₂ - μf₂‖ ≤ bound₂) :
    |hocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ Δf₁ Δf₂ -
        learnedHocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ μf₁ μf₂| ≤
      hocbfRobustnessMargin m₁ m₂ x₁.pos x₂.pos bound₁ bound₂ := by
  rw [hocbfPhi2_sub_learnedHocbfPhi2, hocbfRobustnessMargin_apply, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcs : |inner ℝ (x₁.pos - x₂.pos) ((1 / m₁) • (Δf₁ - μf₁) - (1 / m₂) • (Δf₂ - μf₂))| ≤
      ‖x₁.pos - x₂.pos‖ * ‖(1 / m₁) • (Δf₁ - μf₁) - (1 / m₂) • (Δf₂ - μf₂)‖ :=
    abs_real_inner_le_norm _ _
  have htri : ‖(1 / m₁) • (Δf₁ - μf₁) - (1 / m₂) • (Δf₂ - μf₂)‖ ≤
      bound₁ / m₁ + bound₂ / m₂ := by
    calc ‖(1 / m₁) • (Δf₁ - μf₁) - (1 / m₂) • (Δf₂ - μf₂)‖
        ≤ ‖(1 / m₁) • (Δf₁ - μf₁)‖ + ‖(1 / m₂) • (Δf₂ - μf₂)‖ := norm_sub_le _ _
      _ = (1 / m₁) * ‖Δf₁ - μf₁‖ + (1 / m₂) * ‖Δf₂ - μf₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / m₁) * bound₁ + (1 / m₂) * bound₂ := by gcongr
      _ = bound₁ / m₁ + bound₂ / m₂ := by ring
  nlinarith [norm_nonneg (x₁.pos - x₂.pos)]

private lemma probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    P.real sᶜ = 1 - P.real s := by
  simp only [Measure.real, prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Pairwise union bound: under GP force confidence bounds, the joint confidence event `Eᵢ ∩ Eⱼ`
holds with probability at least `1 - δᵢ - δⱼ`. -/
theorem prob_pairwiseConfidenceEvent_ge {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {forceDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {domain : V → Set QuadrotorState} {δ : V → ℝ}
    (hgp : HasGPForceBound P forceDist meanForce forceBound domain δ) (i j : V) :
    1 - δ i - δ j ≤
      P.real (gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i) ∩
        gpConfidenceEvent (forceDist j) (meanForce j) (forceBound j) (domain j)) := by
  set Ei := gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i)
  set Ej := gpConfidenceEvent (forceDist j) (meanForce j) (forceBound j) (domain j)
  obtain ⟨_, _, _, hEi_meas, hEi_prob⟩ := hgp i
  obtain ⟨_, _, _, hEj_meas, hEj_prob⟩ := hgp j
  have hcompl_i : P.real Eiᶜ ≤ δ i := by
    rw [probReal_compl_eq P hEi_meas]
    linarith
  have hcompl_j : P.real Ejᶜ ≤ δ j := by
    rw [probReal_compl_eq P hEj_meas]
    linarith
  have hunion : P.real (Eiᶜ ∪ Ejᶜ) ≤ δ i + δ j :=
    (measureReal_union_le Eiᶜ Ejᶜ).trans (add_le_add hcompl_i hcompl_j)
  have hcompl_inter : P.real (Ei ∩ Ej)ᶜ ≤ δ i + δ j := by
    rw [Set.compl_inter]
    exact hunion
  rw [probReal_compl_eq P (hEi_meas.inter hEj_meas)] at hcompl_inter
  linarith

/-- Robust HOCBF deviation bound: under GP force confidence bounds, for any pair `(i, j)` with
`xᵢ ∈ Xᵢ` and `xⱼ ∈ Xⱼ`:
1. The difference `φ₂,ᵢⱼ(x, f) - φ̂₂,ᵢⱼ(x, f)` is independent of the thrust inputs `(fᵢ, fⱼ)`.
2. On the pairwise confidence event `Eᵢ ∩ Eⱼ`, for every `(f₁, f₂)`,
   `φ₂,ᵢⱼ(x, f) ≥ φ̂₂,ᵢⱼ(x, f) - ρᵢⱼ(x)`.
3. The event `Eᵢ ∩ Eⱼ` has probability `P(Eᵢ ∩ Eⱼ) ≥ 1 - δᵢ - δⱼ`. -/
theorem lemma_robust_hocbf_deviation {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {m : V → ℝ} (hm : ∀ k, 0 < m k)
    (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ)
    {forceDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {domain : V → Set QuadrotorState} {δ : V → ℝ}
    (hgp : HasGPForceBound P forceDist meanForce forceBound domain δ)
    {i j : V}
    {x : V → QuadrotorState} (hxi : x i ∈ domain i) (hxj : x j ∈ domain j) :
    (∀ ω f₁ f₂ f₁' f₂',
        hocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) f₁ f₂
            (forceDist i ω (x i)) (forceDist j ω (x j)) -
          learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) f₁ f₂
            (meanForce i (x i)) (meanForce j (x j)) =
        hocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) f₁' f₂'
            (forceDist i ω (x i)) (forceDist j ω (x j)) -
          learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) f₁' f₂'
            (meanForce i (x i)) (meanForce j (x j))) ∧
      (∀ ω ∈ gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i) ∩
          gpConfidenceEvent (forceDist j) (meanForce j) (forceBound j) (domain j),
        ∀ f₁ f₂ : ℝ,
          learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) f₁ f₂
              (meanForce i (x i)) (meanForce j (x j)) -
            hocbfRobustnessMargin (m i) (m j) (x i).pos (x j).pos
              (forceBound i (x i)) (forceBound j (x j)) ≤
          hocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) f₁ f₂
            (forceDist i ω (x i)) (forceDist j ω (x j))) ∧
      1 - δ i - δ j ≤
        P.real (gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i) ∩
          gpConfidenceEvent (forceDist j) (meanForce j) (forceBound j) (domain j)) := by
  refine ⟨fun ω f₁ f₂ f₁' f₂' ↦ ?_, fun ω hω f₁ f₂ ↦ ?_, prob_pairwiseConfidenceEvent_ge hgp i j⟩
  · rw [hocbfPhi2_sub_learnedHocbfPhi2, hocbfPhi2_sub_learnedHocbfPhi2]
  · have hbd := abs_hocbfPhi2_sub_learnedHocbfPhi2_le (hm i) (hm j) α₁ α₁' α₂ dMin
      (x₁ := x i) (x₂ := x j) f₁ f₂ (hω.1 (x i) hxi) (hω.2 (x j) hxj)
    linarith [(abs_le.mp hbd).1]

end RobustHOCBFDeviation

/-! ### 2. Aggregated QP convexity, compactness, uniqueness, and nominal-thrust preservation -/

section AggregatedQPProperties

/-- Affine decomposition of `φ̂₂,ᵢⱼ(x, f)` in the thrust magnitudes `(fᵢ, fⱼ)`:
`φ̂₂,ᵢⱼ(x, f) = φ̂₂,ᵢⱼ(x, 0) + (2/mᵢ)(pᵢⱼᵀ Rᵢ e₃) fᵢ - (2/mⱼ)(pᵢⱼᵀ Rⱼ e₃) fⱼ`. -/
theorem learnedHocbfPhi2_affine_in_thrust (m₁ m₂ : ℝ) (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ)
    (x₁ x₂ : QuadrotorState) (f₁ f₂ : ℝ) (μf₁ μf₂ : EuclideanSpace ℝ (Fin 3)) :
    learnedHocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ f₁ f₂ μf₁ μf₂ =
      learnedHocbfPhi2 m₁ m₂ α₁ α₁' α₂ dMin x₁ x₂ 0 0 μf₁ μf₂ +
        (2 / m₁ * inner ℝ (x₁.pos - x₂.pos) (rotAct x₁.attitude e3Vec)) * f₁ -
        (2 / m₂ * inner ℝ (x₁.pos - x₂.pos) (rotAct x₂.attitude e3Vec)) * f₂ := by
  simp only [learnedHocbfPhi2_apply, learnedPairwiseSafetyDDot_apply, learnedRelAccel_apply,
    zero_div, zero_smul, sub_zero, zero_add, inner_add_right, inner_sub_right, inner_smul_right]
  ring

/-- Convexity of the aggregated robust HOCBF-QP feasible thrust set. -/
theorem convex_aggQPFeasibleSet {V : Type*} (G : SimpleGraph V) (m : V → ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ) (fMin fMax : V → ℝ)
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (x : V → QuadrotorState) :
    Convex ℝ (aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hadj ↦ ?_⟩
  · calc fMin i = a * fMin i + b * fMin i := by rw [← add_mul, hab, one_mul]
      _ ≤ a * f i + b * g i :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 i).1 ha)
            (mul_le_mul_of_nonneg_left (hg.1 i).1 hb)
  · calc a * f i + b * g i ≤ a * fMax i + b * fMax i :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hg.1 i).2 hb)
      _ = fMax i := by rw [← add_mul, hab, one_mul]
  · set ρ := hocbfRobustnessMargin (m i) (m j) (x i).pos (x j).pos
      (forceBound i (x i)) (forceBound j (x j))
    have haff_c := learnedHocbfPhi2_affine_in_thrust (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j)
      ((a • f + b • g) i) ((a • f + b • g) j) (meanForce i (x i)) (meanForce j (x j))
    have haff_f := learnedHocbfPhi2_affine_in_thrust (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j)
      (f i) (f j) (meanForce i (x i)) (meanForce j (x j))
    have haff_g := learnedHocbfPhi2_affine_in_thrust (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j)
      (g i) (g j) (meanForce i (x i)) (meanForce j (x j))
    have hlin : learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j)
        ((a • f + b • g) i) ((a • f + b • g) j) (meanForce i (x i)) (meanForce j (x j)) =
        a * learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j)
          (f i) (f j) (meanForce i (x i)) (meanForce j (x j)) +
        b * learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j)
          (g i) (g j) (meanForce i (x i)) (meanForce j (x j)) := by
      rw [haff_c, haff_f, haff_g]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) 0 0
              (meanForce i (x i)) (meanForce j (x j)) +
            2 / m i * inner ℝ ((x i).pos - (x j).pos) (rotAct (x i).attitude e3Vec) *
              (a * f i + b * g i) -
            2 / m j * inner ℝ ((x i).pos - (x j).pos) (rotAct (x j).attitude e3Vec) *
              (a * f j + b * g j)
          = (a + b) * learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) 0 0
                (meanForce i (x i)) (meanForce j (x j)) +
              2 / m i * inner ℝ ((x i).pos - (x j).pos) (rotAct (x i).attitude e3Vec) *
                (a * f i + b * g i) -
              2 / m j * inner ℝ ((x i).pos - (x j).pos) (rotAct (x j).attitude e3Vec) *
                (a * f j + b * g j) := by rw [hab, one_mul]
        _ = _ := by ring
    rw [hlin]
    calc ρ = a * ρ + b * ρ := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hf.2 i j hadj) ha)
          (mul_le_mul_of_nonneg_left (hg.2 i j hadj) hb)

/-- Compactness of the product thrust box `F = ∏_{i ∈ V} [fᵢ^{min}, fᵢ^{max}]`. -/
theorem isCompact_thrustBoxSet {V : Type*} (fMin fMax : V → ℝ) :
    IsCompact (thrustBoxSet fMin fMax) := by
  have heq : thrustBoxSet fMin fMax = Set.pi Set.univ fun i ↦ Set.Icc (fMin i) (fMax i) := by
    ext f
    simp [Pi.le_def, forall_and]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Compactness of the aggregated robust HOCBF-QP feasible thrust set (closed affine
half-spaces intersected with the compact thrust box). -/
theorem isCompact_aggQPFeasibleSet {V : Type*} (G : SimpleGraph V) (m : V → ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ) (fMin fMax : V → ℝ)
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (x : V → QuadrotorState) :
    IsCompact (aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x) := by
  have hsub : aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x ⊆
      thrustBoxSet fMin fMax :=
    fun _ hf ↦ hf.1
  have hclosed :
      IsClosed (aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x) := by
    have heq : aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x =
        thrustBoxSet fMin fMax ∩
          ⋂ i : V, ⋂ j : V, ⋂ (_ : G.Adj i j),
            {f : V → ℝ |
              hocbfRobustnessMargin (m i) (m j) (x i).pos (x j).pos
                (forceBound i (x i)) (forceBound j (x j)) ≤
              learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) (f i) (f j)
                (meanForce i (x i)) (meanForce j (x j))} := by
      ext f
      simp
    rw [heq]
    refine (isCompact_thrustBoxSet fMin fMax).isClosed.inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_)
    have hcont : Continuous fun f : V → ℝ ↦
        learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) (f i) (f j)
          (meanForce i (x i)) (meanForce j (x j)) := by
      have hrewrite :
          (fun f : V → ℝ ↦
            learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) (f i) (f j)
              (meanForce i (x i)) (meanForce j (x j))) =
          fun f : V → ℝ ↦
            learnedHocbfPhi2 (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j) 0 0
              (meanForce i (x i)) (meanForce j (x j)) +
            (2 / m i * inner ℝ ((x i).pos - (x j).pos) (rotAct (x i).attitude e3Vec)) * f i -
            (2 / m j * inner ℝ ((x i).pos - (x j).pos) (rotAct (x j).attitude e3Vec)) * f j := by
        ext f
        exact learnedHocbfPhi2_affine_in_thrust (m i) (m j) α₁ α₁' α₂ dMin (x i) (x j)
          (f i) (f j) (meanForce i (x i)) (meanForce j (x j))
      rw [hrewrite]
      exact (continuous_const.add (continuous_const.mul (continuous_apply i))).sub
        (continuous_const.mul (continuous_apply j))
    exact isClosed_le continuous_const hcont
  exact (isCompact_thrustBoxSet fMin fMax).of_isClosed_subset hclosed hsub

/-- Continuity of the aggregated quadratic program objective. -/
theorem continuous_aggQPObjective {V : Type*} [Fintype V] (fNom : V → ℝ) :
    Continuous (aggQPObjective fNom) := by
  have heq : aggQPObjective fNom =
      fun f : V → ℝ ↦ (1 / 2 : ℝ) * ∑ i : V, (f i - fNom i) ^ 2 := by
    ext f
    exact aggQPObjective_apply fNom f
  rw [heq]
  fun_prop

/-- Strict convexity of the aggregated QP objective `(1/2) ∑_{i ∈ V} (fᵢ - fᵢ^{nom})²`. -/
theorem strictConvexOn_aggQPObjective {V : Type*} [Fintype V] (fNom : V → ℝ) :
    StrictConvexOn ℝ Set.univ (aggQPObjective fNom) := by
  refine ⟨convex_univ, fun f _ g _ hne a b ha hb hab ↦ ?_⟩
  simp only [aggQPObjective_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hex : ∃ i : V, f i ≠ g i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hterm_le : ∀ i : V,
      ((a * f i + b * g i) - fNom i) ^ 2 ≤
        a * (f i - fNom i) ^ 2 + b * (g i - fNom i) ^ 2 := fun i ↦ by
    have hdiff : (a * f i + b * g i) - fNom i = a * (f i - fNom i) + b * (g i - fNom i) := by
      calc (a * f i + b * g i) - fNom i = (a * f i + b * g i) - (a + b) * fNom i := by
              rw [hab, one_mul]
        _ = a * (f i - fNom i) + b * (g i - fNom i) := by ring
    rw [hdiff]
    have hiden : a * (f i - fNom i) ^ 2 + b * (g i - fNom i) ^ 2 -
        (a * (f i - fNom i) + b * (g i - fNom i)) ^ 2 =
        a * b * (f i - g i) ^ 2 := by
      calc a * (f i - fNom i) ^ 2 + b * (g i - fNom i) ^ 2 -
              (a * (f i - fNom i) + b * (g i - fNom i)) ^ 2
          = a * (1 - a) * (f i - fNom i) ^ 2 + b * (1 - b) * (g i - fNom i) ^ 2 -
              2 * a * b * (f i - fNom i) * (g i - fNom i) := by ring
        _ = a * b * (f i - fNom i) ^ 2 + b * a * (g i - fNom i) ^ 2 -
              2 * a * b * (f i - fNom i) * (g i - fNom i) := by
              have h1a : 1 - a = b := by linarith
              have h1b : 1 - b = a := by linarith
              rw [h1a, h1b]
        _ = a * b * (f i - g i) ^ 2 := by ring
    nlinarith [mul_pos ha hb, sq_nonneg (f i - g i)]
  have hterm_lt : ∃ i ∈ (Finset.univ : Finset V),
      ((a * f i + b * g i) - fNom i) ^ 2 <
        a * (f i - fNom i) ^ 2 + b * (g i - fNom i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hdiff : (a * f i₀ + b * g i₀) - fNom i₀ =
        a * (f i₀ - fNom i₀) + b * (g i₀ - fNom i₀) := by
      calc (a * f i₀ + b * g i₀) - fNom i₀ = (a * f i₀ + b * g i₀) - (a + b) * fNom i₀ := by
              rw [hab, one_mul]
        _ = a * (f i₀ - fNom i₀) + b * (g i₀ - fNom i₀) := by ring
    rw [hdiff]
    have hiden : a * (f i₀ - fNom i₀) ^ 2 + b * (g i₀ - fNom i₀) ^ 2 -
        (a * (f i₀ - fNom i₀) + b * (g i₀ - fNom i₀)) ^ 2 =
        a * b * (f i₀ - g i₀) ^ 2 := by
      calc a * (f i₀ - fNom i₀) ^ 2 + b * (g i₀ - fNom i₀) ^ 2 -
              (a * (f i₀ - fNom i₀) + b * (g i₀ - fNom i₀)) ^ 2
          = a * (1 - a) * (f i₀ - fNom i₀) ^ 2 + b * (1 - b) * (g i₀ - fNom i₀) ^ 2 -
              2 * a * b * (f i₀ - fNom i₀) * (g i₀ - fNom i₀) := by ring
        _ = a * b * (f i₀ - fNom i₀) ^ 2 + b * a * (g i₀ - fNom i₀) ^ 2 -
              2 * a * b * (f i₀ - fNom i₀) * (g i₀ - fNom i₀) := by
              have h1a : 1 - a = b := by linarith
              have h1b : 1 - b = a := by linarith
              rw [h1a, h1b]
        _ = a * b * (f i₀ - g i₀) ^ 2 := by ring
    have hpos : 0 < a * b * (f i₀ - g i₀) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))
    linarith
  have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hterm_le i) hterm_lt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  linarith

/-- At-most-one uniqueness of the aggregated robust HOCBF-QP minimizer. -/
theorem aggQPMinimizer_unique {V : Type*} [Fintype V] {G : SimpleGraph V} {m : V → ℝ}
    {α₁ α₁' α₂ : ℝ → ℝ} {dMin : ℝ} {fMin fMax : V → ℝ}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {x : V → QuadrotorState}
    {fNom f₁ f₂ : V → ℝ}
    (h₁ : IsAggregatedQPMinimizer G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x fNom f₁)
    (h₂ : IsAggregatedQPMinimizer G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x fNom f₂) :
    f₁ = f₂ := by
  by_contra hne
  have hconv := convex_aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x
  have hmid_mem :
      ((1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂) ∈
        aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x :=
    hconv h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_aggQPObjective fNom).2 (Set.mem_univ f₁) (Set.mem_univ f₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  linarith [h₁.2 _ hmid_mem, h₂.2 _ hmid_mem]

/-- Existence and uniqueness of the global minimizer whenever the aggregated robust HOCBF-QP
feasible set is nonempty. -/
theorem existsUnique_aggQPMinimizer {V : Type*} [Fintype V] (G : SimpleGraph V) (m : V → ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (dMin : ℝ) (fMin fMax : V → ℝ)
    (meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (forceBound : V → QuadrotorState → ℝ) (x : V → QuadrotorState) (fNom : V → ℝ)
    (hfeas : (aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x).Nonempty) :
    ∃! fStar,
      IsAggregatedQPMinimizer G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x fNom fStar := by
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ :=
    (isCompact_aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x).exists_isMinOn
      hfeas (continuous_aggQPObjective fNom).continuousOn
  refine ⟨fStar, ⟨hfStar_mem, fun f hf ↦ hfStar_min hf⟩, fun f' hf' ↦ ?_⟩
  exact aggQPMinimizer_unique hf' ⟨hfStar_mem, fun f hf ↦ hfStar_min hf⟩

/-- Minimal intervention at a single instant: if the nominal thrust vector `f^{nom}` is feasible
for the aggregated QP, then `f^{nom}` is the unique QP minimizer (`f⋆ = f^{nom}`). -/
theorem aggQPMinimizer_eq_nominal_of_feasible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : V → ℝ} {α₁ α₁' α₂ : ℝ → ℝ} {dMin : ℝ} {fMin fMax : V → ℝ}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {x : V → QuadrotorState}
    {fNom fStar : V → ℝ}
    (hnom_feas : fNom ∈ aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x)
    (hmin :
      IsAggregatedQPMinimizer G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x fNom fStar) :
    fStar = fNom := by
  have hnom_min :
      IsAggregatedQPMinimizer G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound x fNom fNom := by
    refine ⟨hnom_feas, fun f _ ↦ ?_⟩
    simp only [aggQPObjective_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact aggQPMinimizer_unique hmin hnom_min

end AggregatedQPProperties

/-! ### 3. Probabilistic safety guarantee (Theorem 4.5) and minimal intervention (Corollary 4.6) -/

section ProbabilisticSafetyAndMinimalIntervention

/-- Joint GP confidence event probability bound via the union bound:
`P(E_{GP}) ≥ 1 - ∑_{i ∈ V} δᵢ`. -/
theorem prob_teamGPConfidenceEvent_ge {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype V]
    {forceDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {domain : V → Set QuadrotorState} {δ : V → ℝ}
    (hgp : HasGPForceBound P forceDist meanForce forceBound domain δ) :
    1 - ∑ i : V, δ i ≤
      P.real (teamGPConfidenceEvent forceDist meanForce forceBound domain) := by
  let E : V → Set Ω := fun i ↦
    gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i)
  have hE_meas : ∀ i : V, MeasurableSet (E i) := fun i ↦ (hgp i).2.2.2.1
  have hcompl_le : ∀ i : V, P.real (E i)ᶜ ≤ δ i := fun i ↦ by
    rw [probReal_compl_eq P (hE_meas i)]
    linarith [(hgp i).2.2.2.2]
  have hunion_le : P.real (⋃ i : V, (E i)ᶜ) ≤ ∑ i : V, δ i :=
    (measureReal_iUnion_fintype_le fun i ↦ (E i)ᶜ).trans (Finset.sum_le_sum fun i _ ↦ hcompl_le i)
  have hinter_meas : MeasurableSet (⋂ i : V, E i) := MeasurableSet.iInter hE_meas
  have hcompl_inter : P.real (⋂ i : V, E i)ᶜ ≤ ∑ i : V, δ i := by
    rw [Set.compl_iInter]
    exact hunion_le
  rw [probReal_compl_eq P hinter_meas] at hcompl_inter
  change 1 - ∑ i : V, δ i ≤ P.real (⋂ i : V, E i)
  linarith

/-- Probabilistic safety guarantee for the aggregated robust HOCBF-QP:
Suppose GP force confidence bounds (`HasGPForceBound`) hold for all agents on their operating
domains `Xᵢ`, and conditioned on the joint confidence event `E_{GP}`, closed-loop trajectories
satisfy the quadrotor dynamics on `[0, ∞)`, remain in `Xᵢ`, start in `Cᴴ`, and apply QP-feasible
thrusts `(uᵢ(t)) ∈ aggQPFeasibleSet` for all `t ≥ 0`.
Then:
1. Conditioned on `E_{GP}`, `Cᴴ` is forward invariant and `‖pᵢ(t) - pⱼ(t)‖ ≥ d_min` for every
   `(i, j) ∈ E` and all `t ≥ 0`.
2. Consequently, forward invariance of `Cᴴ` and global pairwise collision avoidance
   `‖pᵢ(t) - pⱼ(t)‖ ≥ d_min` hold with probability at least `1 - ∑_{i ∈ V} δᵢ`. -/
theorem theorem_probabilistic_safety {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype V] (G : SimpleGraph V)
    {m : V → ℝ} (hm : ∀ i, 0 < m i) {J : V → Matrix (Fin 3) (Fin 3) ℝ}
    {g : EuclideanSpace ℝ (Fin 3)} {dMin : ℝ} {α₁ α₁' α₂ : ℝ → ℝ}
    (hα₁_ext : IsExtendedClassK α₁) (hα₂_ext : IsExtendedClassK α₂)
    (hα₁_deriv : ∀ r, HasDerivAt α₁ (α₁' r) r)
    {forceDist torqueDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {domain : V → Set QuadrotorState} {δ : V → ℝ}
    (hgp : HasGPForceBound P forceDist meanForce forceBound domain δ)
    {fMin fMax : V → ℝ}
    {x : Ω → ℝ → V → QuadrotorState} {u : Ω → ℝ → V → QuadrotorInput}
    (hd : ∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
      ∀ i, ∀ t ∈ Ici (0 : ℝ),
        HasQuadrotorDynamics ⟨m i, J i, g⟩ (forceDist i ω) (torqueDist i ω)
          (fun s ↦ x ω s i) (fun s ↦ u ω s i) t)
    (hdom : ∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
      ∀ i, ∀ t ∈ Ici (0 : ℝ), x ω t i ∈ domain i)
    (hinit : ∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
      x ω 0 ∈ TeamHighOrderSafeSet G α₁ dMin)
    (hqp_feas : ∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
      ∀ t ∈ Ici (0 : ℝ),
        (fun i ↦ (u ω t i).thrust) ∈
          aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound (x ω t)) :
    (∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
        ∀ t ∈ Ici (0 : ℝ),
          x ω t ∈ TeamHighOrderSafeSet G α₁ dMin ∧
            ∀ i j, G.Adj i j → dMin ≤ ‖(x ω t i).pos - (x ω t j).pos‖) ∧
      1 - ∑ i : V, δ i ≤
        P.real {ω | ∀ t ∈ Ici (0 : ℝ),
          x ω t ∈ TeamHighOrderSafeSet G α₁ dMin ∧
            ∀ i j, G.Adj i j → dMin ≤ ‖(x ω t i).pos - (x ω t j).pos‖} := by
  have hdet : ∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
      ∀ t ∈ Ici (0 : ℝ),
        x ω t ∈ TeamHighOrderSafeSet G α₁ dMin ∧
          ∀ i j, G.Adj i j → dMin ≤ ‖(x ω t i).pos - (x ω t j).pos‖ := by
    intro ω hω
    refine teamHighOrderSafeSet_forward_invariance G hα₁_ext hα₂_ext hα₁_deriv
      (hd ω hω) (hinit ω hω) fun i j hadj t ht ↦ ?_
    have hdev := (lemma_robust_hocbf_deviation hm α₁ α₁' α₂ dMin hgp
      (hdom ω hω i t ht) (hdom ω hω j t ht)).2.1 ω
      ⟨(mem_teamGPConfidenceEvent_iff.mp hω) i, (mem_teamGPConfidenceEvent_iff.mp hω) j⟩
      (u ω t i).thrust (u ω t j).thrust
    have hcons := (hqp_feas ω hω t ht).2 i j hadj
    linarith
  refine ⟨hdet, ?_⟩
  have hsub : teamGPConfidenceEvent forceDist meanForce forceBound domain ⊆
      {ω | ∀ t ∈ Ici (0 : ℝ),
        x ω t ∈ TeamHighOrderSafeSet G α₁ dMin ∧
          ∀ i j, G.Adj i j → dMin ≤ ‖(x ω t i).pos - (x ω t j).pos‖} :=
    fun ω hω ↦ hdet ω hω
  exact (prob_teamGPConfidenceEvent_ge hgp).trans (measureReal_mono hsub)

/-- Minimal intervention of the aggregated robust HOCBF-QP:
whenever on an interval `I ⊆ [0, ∞)` the nominal thrust vector `f^{nom}(x(t))` is feasible for
the aggregated QP while `f⋆(t)` is an aggregated QP minimizer and
`uᵢ⋆(t) = (fᵢ⋆(t), τᵢ^{nom}(t))`, then for every `t ∈ I`:
1. `f⋆(t) = f^{nom}(t)` and `uᵢ⋆(t) = uᵢ^{nom}(t)` for every agent `i ∈ V`.
2. Whenever `a_{d,i}(x(t)) ≠ 0` and `‖Rᵢ(t) e₃ - b_{3c,i}(x(t))‖ ≤ εᵢ`, the closed-loop
   translational dynamics coincide with the thrust–attitude implementation of
   `proposition_implementation_error` (including the exact `sin θᵢ` norm identity, the `εᵢ`
   upper bound, and recovery of `IsFullyActuatedRefDynamics` when `eᵢ^{GP} = 0` and
   `Rᵢ e₃ = b_{3c,i}`). -/
theorem corollary_minimal_intervention {Ω V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : V → ℝ} (hm : ∀ i, 0 < m i) {J : V → Matrix (Fin 3) (Fin 3) ℝ}
    {g : EuclideanSpace ℝ (Fin 3)} {dMin : ℝ} {α₁ α₁' α₂ : ℝ → ℝ}
    {forceDist torqueDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {fMin fMax : V → ℝ}
    {forceNav : V → (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3)}
    {tauNom : V → (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3)}
    {x : Ω → ℝ → V → QuadrotorState} {u : Ω → ℝ → V → QuadrotorInput}
    {fStar : Ω → ℝ → V → ℝ}
    (hd : ∀ ω i, ∀ t ∈ Ici (0 : ℝ),
      HasQuadrotorDynamics ⟨m i, J i, g⟩ (forceDist i ω) (torqueDist i ω)
        (fun s ↦ x ω s i) (fun s ↦ u ω s i) t)
    (hu_eq : ∀ ω t i, u ω t i = safeAppliedInput (fStar ω t i) (tauNom i (x ω t)))
    {I : Set ℝ} (hI : I ⊆ Ici (0 : ℝ))
    (hnom_feas : ∀ ω, ∀ t ∈ I,
      (fun i ↦ nominalThrust (m i)
        (desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t))
        (x ω t i).attitude) ∈
        aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound (x ω t))
    (hopt : ∀ ω, ∀ t ∈ I,
      IsAggregatedQPMinimizer G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound (x ω t)
        (fun i ↦ nominalThrust (m i)
          (desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t))
          (x ω t i).attitude)
        (fStar ω t)) :
    ∀ ω, ∀ t ∈ I,
      (fStar ω t = fun i ↦ nominalThrust (m i)
        (desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t))
        (x ω t i).attitude) ∧
      (∀ i, u ω t i = nominalInput
        (nominalThrust (m i)
          (desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t))
          (x ω t i).attitude)
        (tauNom i (x ω t))) ∧
      (∀ i {ε : ℝ},
        desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t) ≠ 0 →
        ‖rotAct (x ω t i).attitude e3Vec -
          desiredThrustDir (desiredAccel ⟨m i, J i, g⟩
            (forceNav i) (meanForce i) i (x ω t))‖ ≤ ε →
        (m i • deriv (fun s ↦ (x ω s i).vel) t =
            forceNav i (x ω t) +
              attitudeImplError (m i)
                (desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t))
                (x ω t i).attitude +
              gpForceError (forceDist i ω) (meanForce i) (x ω t i)) ∧
          (‖attitudeImplError (m i)
              (desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t))
              (x ω t i).attitude‖ =
            m i * ‖desiredAccel ⟨m i, J i, g⟩
              (forceNav i) (meanForce i) i (x ω t)‖ *
              Real.sin (InnerProductGeometry.angle (rotAct (x ω t i).attitude e3Vec)
                (desiredThrustDir (desiredAccel ⟨m i, J i, g⟩
                  (forceNav i) (meanForce i) i (x ω t)))) ∧
           ‖attitudeImplError (m i)
              (desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t))
              (x ω t i).attitude‖ ≤
            m i * ‖desiredAccel ⟨m i, J i, g⟩
              (forceNav i) (meanForce i) i (x ω t)‖ * ε) ∧
          (gpForceError (forceDist i ω) (meanForce i) (x ω t i) = 0 →
            rotAct (x ω t i).attitude e3Vec =
              desiredThrustDir (desiredAccel ⟨m i, J i, g⟩
                (forceNav i) (meanForce i) i (x ω t)) →
            IsFullyActuatedRefDynamics (m i) (forceNav i) i (x ω) t)) := by
  intro ω t ht
  have hf_eq : fStar ω t = fun i ↦ nominalThrust (m i)
      (desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t))
      (x ω t i).attitude :=
    aggQPMinimizer_eq_nominal_of_feasible (hnom_feas ω t ht) (hopt ω t ht)
  refine ⟨hf_eq, fun i ↦ ?_, fun i {ε} ha herr ↦ ?_⟩
  · rw [hu_eq ω t i, congrFun hf_eq i, safeAppliedInput_def, nominalInput_def]
  · have hthrust : (u ω t i).thrust = nominalThrust (m i)
        (desiredAccel ⟨m i, J i, g⟩ (forceNav i) (meanForce i) i (x ω t))
        (x ω t i).attitude := by
      rw [hu_eq ω t i, safeAppliedInput_thrust, congrFun hf_eq i]
    exact proposition_implementation_error (hm i) i (hd ω i t (hI ht)) hthrust ha herr

/-- Specialization of `corollary_minimal_intervention` to the decentralized navigation feedback
force `navForce kp kv gradPos`. -/
theorem corollary_minimal_intervention_navForce {Ω V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : V → ℝ} (hm : ∀ i, 0 < m i) {J : V → Matrix (Fin 3) (Fin 3) ℝ}
    {g : EuclideanSpace ℝ (Fin 3)} {dMin : ℝ} {α₁ α₁' α₂ : ℝ → ℝ} (kp kv : ℝ)
    (gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3))
    {forceDist torqueDist : V → Ω → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceBound : V → QuadrotorState → ℝ} {fMin fMax : V → ℝ}
    {tauNom : V → (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3)}
    {x : Ω → ℝ → V → QuadrotorState} {u : Ω → ℝ → V → QuadrotorInput}
    {fStar : Ω → ℝ → V → ℝ}
    (hd : ∀ ω i, ∀ t ∈ Ici (0 : ℝ),
      HasQuadrotorDynamics ⟨m i, J i, g⟩ (forceDist i ω) (torqueDist i ω)
        (fun s ↦ x ω s i) (fun s ↦ u ω s i) t)
    (hu_eq : ∀ ω t i, u ω t i = safeAppliedInput (fStar ω t i) (tauNom i (x ω t)))
    {I : Set ℝ} (hI : I ⊆ Ici (0 : ℝ))
    (hnom_feas : ∀ ω, ∀ t ∈ I,
      (fun i ↦ nominalThrust (m i)
        (desiredAccel ⟨m i, J i, g⟩ (navForce kp kv gradPos i) (meanForce i) i (x ω t))
        (x ω t i).attitude) ∈
        aggQPFeasibleSet G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound (x ω t))
    (hopt : ∀ ω, ∀ t ∈ I,
      IsAggregatedQPMinimizer G m α₁ α₁' α₂ dMin fMin fMax meanForce forceBound (x ω t)
        (fun i ↦ nominalThrust (m i)
          (desiredAccel ⟨m i, J i, g⟩ (navForce kp kv gradPos i) (meanForce i) i (x ω t))
          (x ω t i).attitude)
        (fStar ω t)) :
    ∀ ω, ∀ t ∈ I,
      (fStar ω t = fun i ↦ nominalThrust (m i)
        (desiredAccel ⟨m i, J i, g⟩ (navForce kp kv gradPos i) (meanForce i) i (x ω t))
        (x ω t i).attitude) ∧
      (∀ i, u ω t i = nominalInput
        (nominalThrust (m i)
          (desiredAccel ⟨m i, J i, g⟩ (navForce kp kv gradPos i) (meanForce i) i (x ω t))
          (x ω t i).attitude)
        (tauNom i (x ω t))) ∧
      (∀ i {ε : ℝ},
        desiredAccel ⟨m i, J i, g⟩ (navForce kp kv gradPos i) (meanForce i) i (x ω t) ≠ 0 →
        ‖rotAct (x ω t i).attitude e3Vec -
          desiredThrustDir (desiredAccel ⟨m i, J i, g⟩
            (navForce kp kv gradPos i) (meanForce i) i (x ω t))‖ ≤ ε →
        (m i • deriv (fun s ↦ (x ω s i).vel) t =
            navForce kp kv gradPos i (x ω t) +
              attitudeImplError (m i)
                (desiredAccel ⟨m i, J i, g⟩ (navForce kp kv gradPos i) (meanForce i) i (x ω t))
                (x ω t i).attitude +
              gpForceError (forceDist i ω) (meanForce i) (x ω t i)) ∧
          (‖attitudeImplError (m i)
              (desiredAccel ⟨m i, J i, g⟩ (navForce kp kv gradPos i) (meanForce i) i (x ω t))
              (x ω t i).attitude‖ =
            m i * ‖desiredAccel ⟨m i, J i, g⟩
              (navForce kp kv gradPos i) (meanForce i) i (x ω t)‖ *
              Real.sin (InnerProductGeometry.angle (rotAct (x ω t i).attitude e3Vec)
                (desiredThrustDir (desiredAccel ⟨m i, J i, g⟩
                  (navForce kp kv gradPos i) (meanForce i) i (x ω t)))) ∧
           ‖attitudeImplError (m i)
              (desiredAccel ⟨m i, J i, g⟩ (navForce kp kv gradPos i) (meanForce i) i (x ω t))
              (x ω t i).attitude‖ ≤
            m i * ‖desiredAccel ⟨m i, J i, g⟩
              (navForce kp kv gradPos i) (meanForce i) i (x ω t)‖ * ε) ∧
          (gpForceError (forceDist i ω) (meanForce i) (x ω t i) = 0 →
            rotAct (x ω t i).attitude e3Vec =
              desiredThrustDir (desiredAccel ⟨m i, J i, g⟩
                (navForce kp kv gradPos i) (meanForce i) i (x ω t)) →
            IsFullyActuatedRefDynamics (m i) (navForce kp kv gradPos i) i (x ω) t)) :=
  corollary_minimal_intervention G hm hd hu_eq hI hnom_feas hopt

end ProbabilisticSafetyAndMinimalIntervention

end Papers.arxiv_2608_13507
