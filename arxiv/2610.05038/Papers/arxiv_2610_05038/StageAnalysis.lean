module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Optimal Oracle Complexity for
   Finite-Sum Monotone Inclusions", arXiv:2610.05038, https://arxiv.org/abs/2610.05038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05038.VRContract
public import Papers.arxiv_2610_05038.CenteredContract

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Algorithm 1 Stage Recursion, Invariants, and Accumulated Regularizer

Formalization of Algorithm 1 (`alg:main`, Sections 3.1 and 3.3), Lemma 6 (`lem:invariants`,
Appendix B.2), and Lemma 7 (`lem:regularizer`, Appendix B.3) of `arXiv:2610.05038`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_05038.StageSample`, `Papers.arxiv_2610_05038.StageHist`,
  `Papers.arxiv_2610_05038.SRSample`, `Papers.arxiv_2610_05038.SRState`
- `Papers.arxiv_2610_05038.stageMeasure`, `Papers.arxiv_2610_05038.stageHistMeasure`,
  `Papers.arxiv_2610_05038.srMeasure`, `Papers.arxiv_2610_05038.stageProj`
- `Papers.arxiv_2610_05038.batchSum`, `Papers.arxiv_2610_05038.integral_norm_batchSum_sq`,
  `Papers.arxiv_2610_05038.trackUpdate`
- `Papers.arxiv_2610_05038.srStep`, `Papers.arxiv_2610_05038.srRun`,
  `Papers.arxiv_2610_05038.srX`, `Papers.arxiv_2610_05038.srB`,
  `Papers.arxiv_2610_05038.srV`, `Papers.arxiv_2610_05038.srErr`,
  `Papers.arxiv_2610_05038.srRoot`
- `Papers.arxiv_2610_05038.srStageCompCost`, `Papers.arxiv_2610_05038.srStageResCost`,
  `Papers.arxiv_2610_05038.srTotalStageCompCost`, `Papers.arxiv_2610_05038.srTotalStageResCost`
- `Papers.arxiv_2610_05038.sr_stage_invariants`, `Papers.arxiv_2610_05038.sr_final_err_le`,
  `Papers.arxiv_2610_05038.sr_step_diff_le`
- `Papers.arxiv_2610_05038.sr_regularizer_identity`,
  `Papers.arxiv_2610_05038.sr_tail_displacement_le`,
  `Papers.arxiv_2610_05038.sr_accumulated_regularizer_le`
-/

namespace Papers.arxiv_2610_05038

open MeasureTheory MonotoneOperator
open scoped BigOperators ENNReal RealInnerProductSpace

@[expose] public section

/-! ### Stage sample space, filtration history, and algorithm state -/

/-- Independent random draws available at stage `s`: the `VRContract` trajectory, the
`CenteredContract` trajectory, and the fresh estimator-tracking batch. Only the draws active in
stage `s` are queried by Algorithm 1 and counted in the oracle cost. -/
abbrev StageSample (n : ℕ) (L R eps : ℝ) (s : ℕ) : Type :=
  FinStep (VRStepSample n) (vrSteps n L (stageLam R eps s)) ×
  FinStep (Fin n) (centeredSteps L (stageLam R eps s)) ×
  FinStep (Fin n) (trackBatchSize L (stageLam R eps s))

/-- Complete sample history through the first `s` stages (`0, ..., s - 1`). -/
def StageHist (n : ℕ) (L R eps : ℝ) : ℕ → Type
  | 0 => PUnit
  | s + 1 => StageHist n L R eps s × StageSample n L R eps s

noncomputable instance instFintypeStageHist (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, Fintype (StageHist n L R eps s)
  | 0 => inferInstanceAs (Fintype PUnit)
  | s + 1 =>
    let _ := instFintypeStageHist n L R eps s
    inferInstanceAs (Fintype (StageHist n L R eps s × StageSample n L R eps s))

instance instFiniteStageHist (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, Finite (StageHist n L R eps s)
  | 0 => inferInstanceAs (Finite PUnit)
  | s + 1 =>
    have := instFiniteStageHist n L R eps s
    inferInstanceAs (Finite (StageHist n L R eps s × StageSample n L R eps s))

noncomputable instance instMeasurableSpaceStageHist (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, MeasurableSpace (StageHist n L R eps s)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | s + 1 =>
    let _ := instMeasurableSpaceStageHist n L R eps s
    inferInstanceAs (MeasurableSpace (StageHist n L R eps s × StageSample n L R eps s))

instance instMeasurableSingletonClassStageHist (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, MeasurableSingletonClass (StageHist n L R eps s)
  | 0 => inferInstanceAs (MeasurableSingletonClass PUnit)
  | s + 1 =>
    have := instMeasurableSingletonClassStageHist n L R eps s
    inferInstanceAs (MeasurableSingletonClass (StageHist n L R eps s × StageSample n L R eps s))

instance instDiscreteMeasurableSpaceStageHist (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, DiscreteMeasurableSpace (StageHist n L R eps s)
  | _ => ⟨fun s ↦ (Set.toFinite s).measurableSet⟩

/-- Full sample space for all `S + 1` stages `s = 0, ..., S` of Algorithm 1. -/
abbrev SRSample (n : ℕ) (L R eps : ℝ) : Type :=
  StageHist n L R eps (totalStages L R eps + 1)

/-- State `(x_s, b_s, v_s)` maintained across stages of Algorithm 1. -/
structure SRState (d : ℕ) where
  /-- Current stage iterate `x_s`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Accumulated regularizer offset `b_s`. -/
  b : EuclideanSpace ℝ (Fin d)
  /-- Stored operator estimate `v_s` (equals `F(x_s)` for `s ≤ K`). -/
  v : EuclideanSpace ℝ (Fin d)

end

public section

/-! ### Stage and history product probability measures and filtration projections -/

private theorem isProbabilityMeasure_prod_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (μ.prod ν) :=
  ⟨by rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]⟩

private noncomputable def stageSndMeasure (n : ℕ) (L R eps : ℝ) (s : ℕ) :
    Measure (FinStep (Fin n) (centeredSteps L (stageLam R eps s)) ×
      FinStep (Fin n) (trackBatchSize L (stageLam R eps s))) :=
  (centeredMeasure n (centeredSteps L (stageLam R eps s))).prod
    (centeredMeasure n (trackBatchSize L (stageLam R eps s)))

private theorem isProbabilityMeasure_stageSndMeasure {n : ℕ} (hn : 0 < n)
    (L R eps : ℝ) (s : ℕ) :
    IsProbabilityMeasure (stageSndMeasure n L R eps s) := by
  have := isProbabilityMeasure_centeredMeasure hn (centeredSteps L (stageLam R eps s))
  have := isProbabilityMeasure_centeredMeasure hn (trackBatchSize L (stageLam R eps s))
  exact isProbabilityMeasure_prod_of

/-- Product probability measure on `StageSample n L R eps s`. -/
noncomputable def stageMeasure (n : ℕ) (L R eps : ℝ) (s : ℕ) :
    Measure (StageSample n L R eps s) :=
  (vrMeasure n L (stageLam R eps s)).prod (stageSndMeasure n L R eps s)

theorem stageMeasure_def (n : ℕ) (L R eps : ℝ) (s : ℕ) :
    stageMeasure n L R eps s =
      (vrMeasure n L (stageLam R eps s)).prod
        ((centeredMeasure n (centeredSteps L (stageLam R eps s))).prod
          (centeredMeasure n (trackBatchSize L (stageLam R eps s)))) := by
  unfold stageMeasure stageSndMeasure
  rfl

theorem isProbabilityMeasure_stageMeasure {n : ℕ} (hn : 0 < n) (L R eps : ℝ) (s : ℕ) :
    IsProbabilityMeasure (stageMeasure n L R eps s) := by
  have := isProbabilityMeasure_vrMeasure n L (stageLam R eps s)
  have := isProbabilityMeasure_stageSndMeasure hn L R eps s
  exact isProbabilityMeasure_prod_of

theorem integral_stageMeasure_fst {n : ℕ} {L R eps : ℝ} {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hn : 0 < n)
    (f : FinStep (VRStepSample n) (vrSteps n L (stageLam R eps s)) → E) :
    ∫ samp, f samp.1 ∂stageMeasure n L R eps s =
      ∫ ω, f ω ∂vrMeasure n L (stageLam R eps s) := by
  have := isProbabilityMeasure_vrMeasure n L (stageLam R eps s)
  have := isProbabilityMeasure_stageSndMeasure hn L R eps s
  change ∫ samp, f samp.1
      ∂((vrMeasure n L (stageLam R eps s)).prod (stageSndMeasure n L R eps s)) = _
  rw [integral_prod (fun p ↦ f p.1) Integrable.of_finite]
  simp_rw [integral_const, probReal_univ, one_smul]

theorem integral_stageMeasure_snd {n : ℕ} {L R eps : ℝ} {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hn : 0 < n)
    (f : FinStep (Fin n) (centeredSteps L (stageLam R eps s)) →
      FinStep (Fin n) (trackBatchSize L (stageLam R eps s)) → E) :
    ∫ samp, f samp.2.1 samp.2.2 ∂stageMeasure n L R eps s =
      ∫ ωC, (∫ ωB, f ωC ωB ∂centeredMeasure n (trackBatchSize L (stageLam R eps s)))
        ∂centeredMeasure n (centeredSteps L (stageLam R eps s)) := by
  have := isProbabilityMeasure_vrMeasure n L (stageLam R eps s)
  have := isProbabilityMeasure_centeredMeasure hn (centeredSteps L (stageLam R eps s))
  have := isProbabilityMeasure_centeredMeasure hn (trackBatchSize L (stageLam R eps s))
  have := isProbabilityMeasure_stageSndMeasure hn L R eps s
  change ∫ samp : StageSample n L R eps s, f samp.2.1 samp.2.2
      ∂((vrMeasure n L (stageLam R eps s)).prod (stageSndMeasure n L R eps s)) = _
  rw [integral_prod (fun p : StageSample n L R eps s ↦ f p.2.1 p.2.2) Integrable.of_finite]
  dsimp only
  rw [integral_const, probReal_univ, one_smul]
  exact integral_prod (fun p ↦ f p.1 p.2) Integrable.of_finite

theorem integral_stageMeasure_snd_fst {n : ℕ} {L R eps : ℝ} {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hn : 0 < n)
    (f : FinStep (Fin n) (centeredSteps L (stageLam R eps s)) → E) :
    ∫ samp, f samp.2.1 ∂stageMeasure n L R eps s =
      ∫ ω, f ω ∂centeredMeasure n (centeredSteps L (stageLam R eps s)) := by
  have := isProbabilityMeasure_centeredMeasure hn (trackBatchSize L (stageLam R eps s))
  rw [integral_stageMeasure_snd hn (fun ωC _ ↦ f ωC)]
  simp_rw [integral_const, probReal_univ, one_smul]

/-- Recursive product probability measure on `StageHist n L R eps s`. -/
noncomputable def stageHistMeasure (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, Measure (StageHist n L R eps s)
  | 0 => Measure.dirac PUnit.unit
  | s + 1 => (stageHistMeasure n L R eps s).prod (stageMeasure n L R eps s)

theorem isProbabilityMeasure_stageHistMeasure {n : ℕ} (hn : 0 < n) (L R eps : ℝ) :
    ∀ s : ℕ, IsProbabilityMeasure (stageHistMeasure n L R eps s)
  | 0 => by
    change IsProbabilityMeasure (Measure.dirac PUnit.unit)
    exact ⟨by simp⟩
  | s + 1 => by
    have := isProbabilityMeasure_stageHistMeasure hn L R eps s
    have := isProbabilityMeasure_stageMeasure hn L R eps s
    exact isProbabilityMeasure_prod_of

theorem integral_stageHistMeasure_zero {n : ℕ} {L R eps : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : StageHist n L R eps 0 → E) :
    ∫ ω, f ω ∂stageHistMeasure n L R eps 0 = f PUnit.unit := by
  change ∫ ω : PUnit, f ω ∂Measure.dirac PUnit.unit = f PUnit.unit
  have hf : f = fun _ : PUnit ↦ f PUnit.unit := funext fun ⟨⟩ ↦ rfl
  rw [hf, integral_const]
  simp

theorem integral_stageHistMeasure_succ {n : ℕ} {L R eps : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hn : 0 < n) (s : ℕ)
    (f : StageHist n L R eps (s + 1) → E) :
    ∫ ω, f ω ∂stageHistMeasure n L R eps (s + 1) =
      ∫ ω', (∫ samp, f (ω', samp) ∂stageMeasure n L R eps s)
        ∂stageHistMeasure n L R eps s := by
  have := isProbabilityMeasure_stageHistMeasure hn L R eps s
  have := isProbabilityMeasure_stageMeasure hn L R eps s
  change ∫ ω : StageHist n L R eps s × StageSample n L R eps s, f ω
      ∂((stageHistMeasure n L R eps s).prod (stageMeasure n L R eps s)) = _
  exact integral_prod f Integrable.of_finite

/-- Full probability measure on `SRSample n L R eps`. -/
noncomputable def srMeasure (n : ℕ) (L R eps : ℝ) : Measure (SRSample n L R eps) :=
  stageHistMeasure n L R eps (totalStages L R eps + 1)

theorem srMeasure_def (n : ℕ) (L R eps : ℝ) :
    srMeasure n L R eps = stageHistMeasure n L R eps (totalStages L R eps + 1) := by
  unfold srMeasure; rfl

theorem isProbabilityMeasure_srMeasure {n : ℕ} (hn : 0 < n) (L R eps : ℝ) :
    IsProbabilityMeasure (srMeasure n L R eps) := by
  rw [srMeasure_def]
  exact isProbabilityMeasure_stageHistMeasure hn L R eps _

/-- Canonical filtration projection from stage history `t` to earlier stage history `s ≤ t`. -/
def stageProj {n : ℕ} {L R eps : ℝ} :
    ∀ {s t : ℕ}, s ≤ t → StageHist n L R eps t → StageHist n L R eps s
  | _, 0, h, ω => (Nat.eq_zero_of_le_zero h) ▸ ω
  | s, t + 1, h, ω =>
    if heq : s = t + 1 then heq ▸ ω
    else stageProj (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) ω.1

@[simp]
theorem stageProj_refl {n : ℕ} {L R eps : ℝ} {s : ℕ} (h : s ≤ s)
    (ω : StageHist n L R eps s) :
    stageProj h ω = ω := by
  cases s with
  | zero => rfl
  | succ t => simp [stageProj]

theorem stageProj_succ {n : ℕ} {L R eps : ℝ} {s t : ℕ} (h : s ≤ t)
    (ω : StageHist n L R eps (t + 1)) :
    stageProj (Nat.le_succ_of_le h) ω = stageProj h ω.1 := by
  have hne : s ≠ t + 1 := by omega
  simp [stageProj, hne]

@[simp]
theorem stageProj_le_succ {n : ℕ} {L R eps : ℝ} {s : ℕ} (ω : StageHist n L R eps (s + 1)) :
    stageProj (Nat.le_succ s) ω = ω.1 := by
  rw [stageProj_succ (le_refl s), stageProj_refl]

theorem stageProj_trans {n : ℕ} {L R eps : ℝ} :
    ∀ {r s t : ℕ} (h1 : r ≤ s) (h2 : s ≤ t) (ω : StageHist n L R eps t),
      stageProj h1 (stageProj h2 ω) = stageProj (h1.trans h2) ω
  | r, s, 0, h1, h2, ω => by
    have hs : s = 0 := Nat.eq_zero_of_le_zero h2
    have hr : r = 0 := Nat.eq_zero_of_le_zero (h1.trans h2)
    subst hs; subst hr; simp
  | r, s, t + 1, h1, h2, ω => by
    by_cases hst : s = t + 1
    · subst hst; simp
    · have hs_le : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 hst)
      rw [stageProj_succ hs_le, stageProj_succ (h1.trans hs_le)]
      exact stageProj_trans h1 hs_le ω.1

theorem integral_stageProj {n : ℕ} {L R eps : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hn : 0 < n) :
    ∀ {s t : ℕ} (h : s ≤ t) (f : StageHist n L R eps s → E),
      ∫ ω, f (stageProj h ω) ∂stageHistMeasure n L R eps t =
        ∫ ω, f ω ∂stageHistMeasure n L R eps s
  | s, 0, h, f => by
    have hs : s = 0 := Nat.eq_zero_of_le_zero h
    subst hs; simp
  | s, t + 1, h, f => by
    by_cases hst : s = t + 1
    · subst hst; simp
    · have hs_le : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hst)
      have := isProbabilityMeasure_stageMeasure hn L R eps t
      simp_rw [stageProj_succ hs_le]
      rw [integral_stageHistMeasure_succ hn t]
      simp_rw [integral_const, probReal_univ, one_smul]
      exact integral_stageProj hn hs_le f

theorem rmsNorm_stageProj {n : ℕ} {L R eps : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hn : 0 < n) {s t : ℕ} (h : s ≤ t) (X : StageHist n L R eps s → E) :
    rmsNorm (stageHistMeasure n L R eps t) (fun ω ↦ X (stageProj h ω)) =
      rmsNorm (stageHistMeasure n L R eps s) X := by
  rw [rmsNorm_def, rmsNorm_def, integral_stageProj hn h (fun ω ↦ ‖X ω‖ ^ 2)]

/-! ### Batch sum and estimator tracking update (eq. (8)) -/

/-- Sum of `g` evaluated at `k` i.i.d. uniform draws from `Fin n`. -/
def batchSum {n : ℕ} {E : Type*} [AddCommMonoid E] (g : Fin n → E) :
    ∀ k : ℕ, FinStep (Fin n) k → E
  | 0, _ => 0
  | k + 1, (h, i) => batchSum g k h + g i

@[simp]
theorem batchSum_zero {n : ℕ} {E : Type*} [AddCommMonoid E] (g : Fin n → E)
    (ω : FinStep (Fin n) 0) : batchSum g 0 ω = 0 := by rfl

@[simp]
theorem batchSum_succ {n : ℕ} {E : Type*} [AddCommMonoid E] (g : Fin n → E) (k : ℕ)
    (h : FinStep (Fin n) k) (i : Fin n) :
    batchSum g (k + 1) (h, i) = batchSum g k h + g i := by rfl

private theorem batchSum_sub_const {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (ω : FinStep (Fin n) k),
      batchSum (fun i ↦ a i - c) k ω = batchSum a k ω - (k : ℝ) • c
  | 0, _ => by simp
  | k + 1, (h, i) => by
    simp only [batchSum_succ, batchSum_sub_const a c k h, Nat.cast_add, Nat.cast_one, add_smul,
      one_smul]
    abel

/-- Variance identity for a sum of `k` i.i.d. zero-mean uniform draws in `ℝᵈ`. -/
theorem integral_norm_batchSum_sq {n d : ℕ} (hn : 0 < n)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (hsum : ∑ i : Fin n, g i = 0) :
    ∀ k : ℕ,
      ∫ ω, ‖batchSum g k ω‖ ^ 2 ∂centeredMeasure n k =
        (k : ℝ) * (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖g i‖ ^ 2)
  | 0 => by
    rw [centeredMeasure_def, integral_finStepMeasure_zero]
    let ω₀ : FinStep (Fin n) 0 := PUnit.unit
    change ‖batchSum g 0 ω₀‖ ^ 2 = _
    simp
  | k + 1 => by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have := isProbabilityMeasure_unifFinMeasure hn
    have := isProbabilityMeasure_centeredMeasure hn k
    rw [centeredMeasure_def, integral_finStepMeasure_succ, ← centeredMeasure_def]
    have hinner : ∀ h : FinStep (Fin n) k,
        ∫ i : Fin n, ‖batchSum g (k + 1) (h, i)‖ ^ 2 ∂unifFinMeasure n =
          ‖batchSum g k h‖ ^ 2 + ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖g i‖ ^ 2 := by
      intro h
      simp_rw [batchSum_succ, norm_add_sq_real]
      rw [integral_unifFinMeasure hn, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        ← inner_sum, hsum, inner_zero_right, mul_zero, add_zero, mul_add, ← mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', one_mul]
    simp_rw [hinner]
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_norm_batchSum_sq hn g hsum k]
    push_cast; ring

/-- Stored operator estimate update (eq. (8)):
`v_{s+1} = v_s + m⁻¹ ∑_{j=1}^m (F_{i_j}(xNext) - F_{i_j}(x))`. -/
noncomputable def trackUpdate {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (x xNext v : EuclideanSpace ℝ (Fin d))
    (batch : FinStep (Fin n) m) : EuclideanSpace ℝ (Fin d) :=
  v + ((m : ℝ)⁻¹) • batchSum (fun i ↦ F i xNext - F i x) m batch

theorem trackUpdate_def {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (x xNext v : EuclideanSpace ℝ (Fin d)) (batch : FinStep (Fin n) m) :
    trackUpdate F m x xNext v batch =
      v + ((m : ℝ)⁻¹) • batchSum (fun i ↦ F i xNext - F i x) m batch := by
  unfold trackUpdate; rfl

private theorem integral_trackUpdate_err_sq_le {n d : ℕ} {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) (hF_msl : IsMeanSquareLipschitz L F) {m : ℕ} (hm : 0 < m)
    (x xNext v : EuclideanSpace ℝ (Fin d)) :
    ∫ batch, ‖(trackUpdate F m x xNext v batch - meanOp F xNext) - (v - meanOp F x)‖ ^ 2
        ∂centeredMeasure n m ≤
      (L ^ 2 / (m : ℝ)) * ‖xNext - x‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set diffMean := meanOp F xNext - meanOp F x
  set g : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (F i xNext - F i x) - diffMean
  have hsum_zero : ∑ i : Fin n, g i = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hdm : diffMean = ((n : ℝ)⁻¹) • ∑ i : Fin n, (F i xNext - F i x) := by
      simp only [diffMean, meanOp_apply, ← smul_sub, Finset.sum_sub_distrib]
    rw [hdm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
  have hnorm_eq : ∀ batch : FinStep (Fin n) m,
      ‖(trackUpdate F m x xNext v batch - meanOp F xNext) - (v - meanOp F x)‖ ^ 2 =
        ((m : ℝ)⁻¹) ^ 2 * ‖batchSum g m batch‖ ^ 2 := by
    intro batch
    have herr : (trackUpdate F m x xNext v batch - meanOp F xNext) - (v - meanOp F x) =
        ((m : ℝ)⁻¹) • batchSum g m batch := by
      rw [trackUpdate_def, batchSum_sub_const (fun i ↦ F i xNext - F i x) diffMean m batch,
        smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
      simp only [diffMean]; abel
    rw [herr, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm_pos.le), mul_pow]
  simp_rw [hnorm_eq]
  rw [integral_const_mul, integral_norm_batchSum_sq hn g hsum_zero m]
  have hvar : ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖g i‖ ^ 2 ≤ L ^ 2 * ‖xNext - x‖ ^ 2 := by
    have hsum_sq : ∑ i : Fin n, ‖F i xNext - F i x‖ ^ 2 =
        (∑ i : Fin n, ‖g i‖ ^ 2) + (n : ℝ) * ‖diffMean‖ ^ 2 := by
      have hdecomp : ∀ i : Fin n,
          ‖F i xNext - F i x‖ ^ 2 = ‖g i‖ ^ 2 + 2 * ⟪g i, diffMean⟫ + ‖diffMean‖ ^ 2 := by
        intro i
        have hs : F i xNext - F i x = g i + diffMean := by
          change F i xNext - F i x = ((F i xNext - F i x) - diffMean) + diffMean; abel
        rw [hs, norm_add_sq_real]
      calc ∑ i : Fin n, ‖F i xNext - F i x‖ ^ 2
          = ∑ i : Fin n, (‖g i‖ ^ 2 + 2 * ⟪g i, diffMean⟫ + ‖diffMean‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ hdecomp i
        _ = (∑ i : Fin n, ‖g i‖ ^ 2) + 2 * ⟪∑ i : Fin n, g i, diffMean⟫ +
              (n : ℝ) * ‖diffMean‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (∑ i : Fin n, ‖g i‖ ^ 2) + (n : ℝ) * ‖diffMean‖ ^ 2 := by
            rw [hsum_zero, inner_zero_left, mul_zero, add_zero]
    have hle : ∑ i : Fin n, ‖g i‖ ^ 2 ≤ ∑ i : Fin n, ‖F i xNext - F i x‖ ^ 2 := by
      have : 0 ≤ (n : ℝ) * ‖diffMean‖ ^ 2 := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hn_pos.le)).trans
      ((isMeanSquareLipschitz_iff.1 hF_msl) xNext x)
  have hcancel : ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖g i‖ ^ 2)) =
      (m : ℝ)⁻¹ * (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖g i‖ ^ 2) := by
    field_simp [hm_pos.ne']
  rw [hcancel]
  calc (m : ℝ)⁻¹ * (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖g i‖ ^ 2)
      ≤ (m : ℝ)⁻¹ * (L ^ 2 * ‖xNext - x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hvar (inv_nonneg.2 hm_pos.le)
    _ = (L ^ 2 / (m : ℝ)) * ‖xNext - x‖ ^ 2 := by ring

/-! ### Algorithm 1 state recursion and oracle cost accounting -/

section Algorithm

variable {n d : ℕ}
variable (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
variable (L R eps : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))

/-- One stage transition `s → s + 1` of Algorithm 1 (`alg:main`). -/
noncomputable def srStep (s : ℕ) (st : SRState d)
    (samp : StageSample n L R eps s) : SRState d :=
  let lam := stageLam R eps s
  if s < switchStage n L R eps then
    let xNext := vrContract F G L lam st.b st.x samp.1
    let bNext := if s < totalStages L R eps then st.b + lam • xNext else st.b
    ⟨xNext, bNext, meanOp F xNext⟩
  else
    let vCurr := if s = switchStage n L R eps then meanOp F st.x else st.v
    let xNext := centeredContract F G L lam st.b st.x vCurr samp.2.1
    if s < totalStages L R eps then
      let bNext := st.b + lam • xNext
      let vNext := trackUpdate F (trackBatchSize L lam) st.x xNext vCurr samp.2.2
      ⟨xNext, bNext, vNext⟩
    else
      ⟨xNext, st.b, vCurr⟩

theorem srStep_def (s : ℕ) (st : SRState d) (samp : StageSample n L R eps s) :
    srStep F G L R eps s st samp =
      let lam := stageLam R eps s
      if s < switchStage n L R eps then
        let xNext := vrContract F G L lam st.b st.x samp.1
        let bNext := if s < totalStages L R eps then st.b + lam • xNext else st.b
        ⟨xNext, bNext, meanOp F xNext⟩
      else
        let vCurr := if s = switchStage n L R eps then meanOp F st.x else st.v
        let xNext := centeredContract F G L lam st.b st.x vCurr samp.2.1
        if s < totalStages L R eps then
          let bNext := st.b + lam • xNext
          let vNext := trackUpdate F (trackBatchSize L lam) st.x xNext vCurr samp.2.2
          ⟨xNext, bNext, vNext⟩
        else
          ⟨xNext, st.b, vCurr⟩ := by
  unfold srStep; rfl

/-- State `(x_s, b_s, v_s)` of Algorithm 1 at the start of stage `s`. -/
noncomputable def srRun : ∀ s : ℕ, StageHist n L R eps s → SRState d
  | 0, _ => ⟨u₀, muParam R eps • u₀, meanOp F u₀⟩
  | s + 1, (ω, samp) => srStep F G L R eps s (srRun s ω) samp

@[simp]
theorem srRun_zero (ω : StageHist n L R eps 0) :
    srRun F G L R eps u₀ 0 ω = ⟨u₀, muParam R eps • u₀, meanOp F u₀⟩ := by rfl

@[simp]
theorem srRun_succ (s : ℕ) (ω : StageHist n L R eps s) (samp : StageSample n L R eps s) :
    srRun F G L R eps u₀ (s + 1) (ω, samp) =
      srStep F G L R eps s (srRun F G L R eps u₀ s ω) samp := by rfl

/-- Stage iterate `x_s` of Algorithm 1. -/
noncomputable def srX (s : ℕ) (ω : StageHist n L R eps s) : EuclideanSpace ℝ (Fin d) :=
  (srRun F G L R eps u₀ s ω).x

theorem srX_def (s : ℕ) :
    srX F G L R eps u₀ s = fun ω ↦ (srRun F G L R eps u₀ s ω).x := by
  funext ω; unfold srX; rfl

theorem srX_apply (s : ℕ) (ω : StageHist n L R eps s) :
    srX F G L R eps u₀ s ω = (srRun F G L R eps u₀ s ω).x := by rfl

theorem srX_succ (s : ℕ) (ω : StageHist n L R eps s) (samp : StageSample n L R eps s) :
    srX F G L R eps u₀ (s + 1) (ω, samp) =
      (srStep F G L R eps s (srRun F G L R eps u₀ s ω) samp).x := by rfl

@[simp]
theorem srX_zero (ω : StageHist n L R eps 0) : srX F G L R eps u₀ 0 ω = u₀ := by rfl

/-- Accumulated regularizer offset `b_s` of Algorithm 1. -/
noncomputable def srB (s : ℕ) (ω : StageHist n L R eps s) : EuclideanSpace ℝ (Fin d) :=
  (srRun F G L R eps u₀ s ω).b

theorem srB_def (s : ℕ) :
    srB F G L R eps u₀ s = fun ω ↦ (srRun F G L R eps u₀ s ω).b := by
  funext ω; unfold srB; rfl

theorem srB_apply (s : ℕ) (ω : StageHist n L R eps s) :
    srB F G L R eps u₀ s ω = (srRun F G L R eps u₀ s ω).b := by rfl

theorem srB_succ (s : ℕ) (ω : StageHist n L R eps s) (samp : StageSample n L R eps s) :
    srB F G L R eps u₀ (s + 1) (ω, samp) =
      (srStep F G L R eps s (srRun F G L R eps u₀ s ω) samp).b := by rfl

@[simp]
theorem srB_zero (ω : StageHist n L R eps 0) :
    srB F G L R eps u₀ 0 ω = muParam R eps • u₀ := by rfl

/-- Stored operator estimate `v_s` of Algorithm 1 (equals `F(x_s)` for `s ≤ K`). -/
noncomputable def srV (s : ℕ) (ω : StageHist n L R eps s) : EuclideanSpace ℝ (Fin d) :=
  (srRun F G L R eps u₀ s ω).v

theorem srV_def (s : ℕ) :
    srV F G L R eps u₀ s = fun ω ↦ (srRun F G L R eps u₀ s ω).v := by
  funext ω; unfold srV; rfl

theorem srV_apply (s : ℕ) (ω : StageHist n L R eps s) :
    srV F G L R eps u₀ s ω = (srRun F G L R eps u₀ s ω).v := by rfl

theorem srV_succ (s : ℕ) (ω : StageHist n L R eps s) (samp : StageSample n L R eps s) :
    srV F G L R eps u₀ (s + 1) (ω, samp) =
      (srStep F G L R eps s (srRun F G L R eps u₀ s ω) samp).v := by rfl

/-- Persistent estimator error `e_s = v_s - F(x_s)` (vanishes for all `s ≤ K`). -/
noncomputable def srErr (s : ℕ) (ω : StageHist n L R eps s) : EuclideanSpace ℝ (Fin d) :=
  srV F G L R eps u₀ s ω - meanOp F (srX F G L R eps u₀ s ω)

theorem srErr_def (s : ℕ) :
    srErr F G L R eps u₀ s =
      fun ω ↦ srV F G L R eps u₀ s ω - meanOp F (srX F G L R eps u₀ s ω) := by
  funext ω; unfold srErr; rfl

theorem srErr_apply (s : ℕ) (ω : StageHist n L R eps s) :
    srErr F G L R eps u₀ s ω = srV F G L R eps u₀ s ω - meanOp F (srX F G L R eps u₀ s ω) := by
  rfl

theorem srErr_succ (s : ℕ) (ω : StageHist n L R eps s) (samp : StageSample n L R eps s) :
    srErr F G L R eps u₀ (s + 1) (ω, samp) =
      srV F G L R eps u₀ (s + 1) (ω, samp) -
        meanOp F (srX F G L R eps u₀ (s + 1) (ω, samp)) := by rfl

/-- Shifted regularized stage root `z_s ∈ zer(F + B_{λ_s, b_s} + e_s)`. -/
noncomputable def srRoot (s : ℕ) (ω : StageHist n L R eps s) : EuclideanSpace ℝ (Fin d) :=
  shiftedZero (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω)
    (srErr F G L R eps u₀ s ω)

theorem srRoot_def (s : ℕ) :
    srRoot F G L R eps u₀ s =
      fun ω ↦ shiftedZero (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω)
        (srErr F G L R eps u₀ s ω) := by
  funext ω; unfold srRoot; rfl

theorem srRoot_apply (s : ℕ) (ω : StageHist n L R eps s) :
    srRoot F G L R eps u₀ s ω =
      shiftedZero (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω)
        (srErr F G L R eps u₀ s ω) := by rfl

theorem srV_eq_meanOp_of_le_switchStage :
    ∀ {s : ℕ}, s ≤ switchStage n L R eps → ∀ ω : StageHist n L R eps s,
      srV F G L R eps u₀ s ω = meanOp F (srX F G L R eps u₀ s ω)
  | 0, _, _ => rfl
  | s + 1, hs, (ω, samp) => by
    have hlt : s < switchStage n L R eps := Nat.lt_of_succ_le hs
    rw [srV_succ, srX_succ, srStep_def]
    simp [hlt]

theorem srErr_eq_zero_of_le_switchStage {s : ℕ} (hs : s ≤ switchStage n L R eps)
    (ω : StageHist n L R eps s) :
    srErr F G L R eps u₀ s ω = 0 := by
  rw [srErr_apply, srV_eq_meanOp_of_le_switchStage F G L R eps u₀ hs ω, sub_self]

theorem srB_succ_of_lt_totalStages {s : ℕ} (hs : s < totalStages L R eps)
    (ω : StageHist n L R eps (s + 1)) :
    srB F G L R eps u₀ (s + 1) ω =
      srB F G L R eps u₀ s ω.1 + stageLam R eps s • srX F G L R eps u₀ (s + 1) ω := by
  rcases ω with ⟨ω', samp⟩
  rw [srB_succ, srX_succ, srStep_def]
  by_cases hK : s < switchStage n L R eps <;>
    simp [srB_apply, hK, hs]

end Algorithm

/-- Per-stage component oracle cost of Algorithm 1. -/
noncomputable def srStageCompCost (n : ℕ) (L R eps : ℝ) (s : ℕ)
    (samp : StageSample n L R eps s) : ℝ :=
  if s < switchStage n L R eps then
    vrCompCost n L (stageLam R eps s) samp.1
  else
    (if s = switchStage n L R eps then (n : ℝ) else 0) +
      (centeredCompCost L (stageLam R eps s) : ℝ) +
      (if s < totalStages L R eps then 2 * (trackBatchSize L (stageLam R eps s) : ℝ) else 0)

theorem srStageCompCost_def (n : ℕ) (L R eps : ℝ) (s : ℕ) (samp : StageSample n L R eps s) :
    srStageCompCost n L R eps s samp =
      if s < switchStage n L R eps then
        vrCompCost n L (stageLam R eps s) samp.1
      else
        (if s = switchStage n L R eps then (n : ℝ) else 0) +
          (centeredCompCost L (stageLam R eps s) : ℝ) +
          (if s < totalStages L R eps then
            2 * (trackBatchSize L (stageLam R eps s) : ℝ) else 0) := by
  unfold srStageCompCost; rfl

/-- Per-stage resolvent oracle cost of Algorithm 1. -/
noncomputable def srStageResCost (n : ℕ) (L R eps : ℝ) (s : ℕ) : ℝ :=
  if s < switchStage n L R eps then
    vrResCost n L (stageLam R eps s)
  else
    (centeredResCost L (stageLam R eps s) : ℝ)

theorem srStageResCost_def (n : ℕ) (L R eps : ℝ) (s : ℕ) :
    srStageResCost n L R eps s =
      if s < switchStage n L R eps then
        vrResCost n L (stageLam R eps s)
      else
        (centeredResCost L (stageLam R eps s) : ℝ) := by
  unfold srStageResCost; rfl

/-- Cumulative component oracle cost across the first `t` stages. -/
noncomputable def srStageCompCostRun (n : ℕ) (L R eps : ℝ) :
    ∀ t : ℕ, StageHist n L R eps t → ℝ
  | 0, _ => 0
  | t + 1, (ω, samp) => srStageCompCostRun n L R eps t ω + srStageCompCost n L R eps t samp

/-- Total component oracle cost over stages `s = 0, ..., S` (before the final correction). -/
noncomputable def srTotalStageCompCost (n : ℕ) (L R eps : ℝ) (ω : SRSample n L R eps) : ℝ :=
  srStageCompCostRun n L R eps (totalStages L R eps + 1) ω

theorem srTotalStageCompCost_def (n : ℕ) (L R eps : ℝ) (ω : SRSample n L R eps) :
    srTotalStageCompCost n L R eps ω =
      srStageCompCostRun n L R eps (totalStages L R eps + 1) ω := by
  unfold srTotalStageCompCost; rfl

/-- Total resolvent oracle cost over stages `s = 0, ..., S` (before the final correction). -/
noncomputable def srTotalStageResCost (n : ℕ) (L R eps : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (totalStages L R eps + 1), srStageResCost n L R eps s

theorem srTotalStageResCost_def (n : ℕ) (L R eps : ℝ) :
    srTotalStageResCost n L R eps =
      ∑ s ∈ Finset.range (totalStages L R eps + 1), srStageResCost n L R eps s := by
  unfold srTotalStageResCost; rfl

theorem integral_srStageCompCostRun {n : ℕ} (hn : 0 < n) (L R eps : ℝ) :
    ∀ t : ℕ,
      ∫ ω, srStageCompCostRun n L R eps t ω ∂stageHistMeasure n L R eps t =
        ∑ s ∈ Finset.range t,
          ∫ samp, srStageCompCost n L R eps s samp ∂stageMeasure n L R eps s
  | 0 => by
    rw [integral_stageHistMeasure_zero]; simp [srStageCompCostRun]
  | t + 1 => by
    have := isProbabilityMeasure_stageHistMeasure hn L R eps t
    have := isProbabilityMeasure_stageMeasure hn L R eps t
    rw [integral_stageHistMeasure_succ hn t]
    have hinner : ∀ ω : StageHist n L R eps t,
        ∫ samp, srStageCompCostRun n L R eps (t + 1) (ω, samp) ∂stageMeasure n L R eps t =
          srStageCompCostRun n L R eps t ω +
            ∫ samp, srStageCompCost n L R eps t samp ∂stageMeasure n L R eps t := by
      intro ω
      change ∫ samp, (srStageCompCostRun n L R eps t ω + srStageCompCost n L R eps t samp)
          ∂stageMeasure n L R eps t = _
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    simp_rw [hinner]
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_srStageCompCostRun hn L R eps t, Finset.sum_range_succ]

theorem integral_srTotalStageCompCost {n : ℕ} (hn : 0 < n) (L R eps : ℝ) :
    ∫ ω, srTotalStageCompCost n L R eps ω ∂srMeasure n L R eps =
      ∑ s ∈ Finset.range (totalStages L R eps + 1),
        ∫ samp, srStageCompCost n L R eps s samp ∂stageMeasure n L R eps s := by
  simp_rw [srTotalStageCompCost_def, srMeasure_def]
  exact integral_srStageCompCostRun hn L R eps (totalStages L R eps + 1)

/-! ### Stage contraction and Lemma 6 (`lem:invariants`, Appendix B.2) -/

section Analysis

variable {n d : ℕ} {L R eps : ℝ}
variable {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
variable {u₀ : EuclideanSpace ℝ (Fin d)}

/-- Early-phase RMS contraction (`s < K`): `δ_s ≤ D_s / 4`. -/
theorem sr_delta_le_of_lt_switchStage (h : MainAssumption L R F G u₀) (heps : 0 < eps)
    {s : ℕ} (hs : s < switchStage n L R eps) :
    rmsNorm (stageHistMeasure n L R eps (s + 1))
        (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1) ≤
      rmsNorm (stageHistMeasure n L R eps s)
        (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 4 := by
  have hlam : 0 < stageLam R eps s := stageLam_pos h.hR heps s
  have := isProbabilityMeasure_stageHistMeasure h.hn L R eps s
  have hD_nn : 0 ≤ rmsNorm (stageHistMeasure n L R eps s)
      (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 4 :=
    div_nonneg (rmsNorm_nonneg _ _) (by norm_num)
  apply rmsNorm_le_of_integral_sq_le hD_nn
  rw [integral_stageHistMeasure_succ h.hn s]
  have hinner : ∀ ω' : StageHist n L R eps s,
      ∫ samp, ‖srX F G L R eps u₀ (s + 1) (ω', samp) - srRoot F G L R eps u₀ s ω'‖ ^ 2
          ∂stageMeasure n L R eps s ≤
        (1 / 16 : ℝ) * ‖srX F G L R eps u₀ s ω' - srRoot F G L R eps u₀ s ω'‖ ^ 2 := by
    intro ω'
    have hx : ∀ samp : StageSample n L R eps s,
        srX F G L R eps u₀ (s + 1) (ω', samp) =
          vrContract F G L (stageLam R eps s) (srB F G L R eps u₀ s ω')
            (srX F G L R eps u₀ s ω') samp.1 := fun samp ↦ by
      rw [srX_succ, srStep_def]
      simp [srB_apply, srX_apply, hs]
    have hz : srRoot F G L R eps u₀ s ω' =
        shiftedZero (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω') 0 := by
      rw [srRoot_apply, srErr_eq_zero_of_le_switchStage F G L R eps u₀ hs.le ω']
    simp_rw [hx, hz]
    rw [integral_stageMeasure_fst h.hn (f := fun ω ↦
      ‖vrContract F G L (stageLam R eps s) (srB F G L R eps u₀ s ω')
          (srX F G L R eps u₀ s ω') ω -
        shiftedZero (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω') 0‖ ^ 2)]
    exact vrContract_contraction h.hn h.hL hlam h.hF_mono h.hG_max h.hF_msl
      (srB F G L R eps u₀ s ω') (srX F G L R eps u₀ s ω')
  have hmono := integral_mono (μ := stageHistMeasure n L R eps s)
    Integrable.of_finite Integrable.of_finite hinner
  rw [integral_const_mul, ← rmsNorm_sq] at hmono
  linarith

/-- Later-phase RMS contraction (`s ≥ K`): `δ_s ≤ D_s / 8`. -/
theorem sr_delta_le_of_switchStage_le (h : MainAssumption L R F G u₀) (heps : 0 < eps)
    {s : ℕ} (hs : switchStage n L R eps ≤ s) :
    rmsNorm (stageHistMeasure n L R eps (s + 1))
        (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1) ≤
      rmsNorm (stageHistMeasure n L R eps s)
        (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 8 := by
  have hlam : 0 < stageLam R eps s := stageLam_pos h.hR heps s
  have hnotlt : ¬ s < switchStage n L R eps := not_lt.2 hs
  have := isProbabilityMeasure_stageHistMeasure h.hn L R eps s
  have hD_nn : 0 ≤ rmsNorm (stageHistMeasure n L R eps s)
      (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 8 :=
    div_nonneg (rmsNorm_nonneg _ _) (by norm_num)
  apply rmsNorm_le_of_integral_sq_le hD_nn
  rw [integral_stageHistMeasure_succ h.hn s]
  have hinner : ∀ ω' : StageHist n L R eps s,
      ∫ samp, ‖srX F G L R eps u₀ (s + 1) (ω', samp) - srRoot F G L R eps u₀ s ω'‖ ^ 2
          ∂stageMeasure n L R eps s ≤
        (1 / 64 : ℝ) * ‖srX F G L R eps u₀ s ω' - srRoot F G L R eps u₀ s ω'‖ ^ 2 := by
    intro ω'
    have hv_curr :
        (if s = switchStage n L R eps then meanOp F (srX F G L R eps u₀ s ω')
          else srV F G L R eps u₀ s ω') = srV F G L R eps u₀ s ω' := by
      split_ifs with heq
      · exact (srV_eq_meanOp_of_le_switchStage F G L R eps u₀ heq.le ω').symm
      · rfl
    have hx : ∀ samp : StageSample n L R eps s,
        srX F G L R eps u₀ (s + 1) (ω', samp) =
          centeredContract F G L (stageLam R eps s) (srB F G L R eps u₀ s ω')
            (srX F G L R eps u₀ s ω') (srV F G L R eps u₀ s ω') samp.2.1 := fun samp ↦ by
      rw [srX_succ, srStep_def]
      by_cases hS : s < totalStages L R eps
      · simp only [hnotlt, ite_false, hS, ite_true, ← srX_apply, ← srB_apply, ← srV_apply]
        exact congrArg (fun v ↦ centeredContract F G L (stageLam R eps s)
          (srB F G L R eps u₀ s ω') (srX F G L R eps u₀ s ω') v samp.2.1) hv_curr
      · simp only [hnotlt, ite_false, hS, ← srX_apply, ← srB_apply, ← srV_apply]
        exact congrArg (fun v ↦ centeredContract F G L (stageLam R eps s)
          (srB F G L R eps u₀ s ω') (srX F G L R eps u₀ s ω') v samp.2.1) hv_curr
    have hz : srRoot F G L R eps u₀ s ω' =
        shiftedZero (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω')
          (srV F G L R eps u₀ s ω' - meanOp F (srX F G L R eps u₀ s ω')) := by
      rw [srRoot_apply, srErr_apply]
    simp_rw [hx, hz]
    rw [integral_stageMeasure_snd_fst h.hn (f := fun ω ↦
      ‖centeredContract F G L (stageLam R eps s) (srB F G L R eps u₀ s ω')
          (srX F G L R eps u₀ s ω') (srV F G L R eps u₀ s ω') ω -
        shiftedZero (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω')
          (srV F G L R eps u₀ s ω' - meanOp F (srX F G L R eps u₀ s ω'))‖ ^ 2)]
    exact centeredContract_contraction h.hn h.hL hlam h.hF_mono h.hG_max h.hF_msl
      (srB F G L R eps u₀ s ω') (srX F G L R eps u₀ s ω') (srV F G L R eps u₀ s ω')
  have hmono := integral_mono (μ := stageHistMeasure n L R eps s)
    Integrable.of_finite Integrable.of_finite hinner
  rw [integral_const_mul, ← rmsNorm_sq] at hmono
  linarith

private theorem sr_err_diff_rms_le (h : MainAssumption L R F G u₀) (heps : 0 < eps)
    {s : ℕ} (hK : switchStage n L R eps ≤ s) (hS : s < totalStages L R eps) :
    rmsNorm (stageHistMeasure n L R eps (s + 1))
        (fun ω ↦ srErr F G L R eps u₀ (s + 1) ω - srErr F G L R eps u₀ s ω.1) ≤
      stageLam R eps s *
        rmsNorm (stageHistMeasure n L R eps s)
          (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 8 := by
  have hlam : 0 < stageLam R eps s := stageLam_pos h.hR heps s
  have hnotlt : ¬ s < switchStage n L R eps := not_lt.2 hK
  have := isProbabilityMeasure_stageHistMeasure h.hn L R eps s
  have := isProbabilityMeasure_stageHistMeasure h.hn L R eps (s + 1)
  have := isProbabilityMeasure_centeredMeasure h.hn (centeredSteps L (stageLam R eps s))
  set lam := stageLam R eps s
  set m := trackBatchSize L lam
  have hm_pos : 0 < m := trackBatchSize_pos h.hL hlam
  have hm_real : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hLm_le : L ^ 2 / (m : ℝ) ≤ lam ^ 2 / 81 := by
    have hceil : 81 * L ^ 2 / lam ^ 2 ≤ (m : ℝ) := by
      change _ ≤ (trackBatchSize L lam : ℝ); rw [trackBatchSize_def]; exact Nat.le_ceil _
    have hmul : 81 * L ^ 2 ≤ (m : ℝ) * lam ^ 2 := by
      have := mul_le_mul_of_nonneg_right hceil (sq_nonneg lam)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hlam.ne')] at this
    rw [div_le_div_iff₀ hm_real (by norm_num : (0 : ℝ) < 81)]; linarith
  have hstep1 :
      rmsNorm (stageHistMeasure n L R eps (s + 1))
          (fun ω ↦ srErr F G L R eps u₀ (s + 1) ω - srErr F G L R eps u₀ s ω.1) ≤
        (lam / 9) * rmsNorm (stageHistMeasure n L R eps (s + 1))
          (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srX F G L R eps u₀ s ω.1) := by
    apply rmsNorm_le_of_integral_sq_le (mul_nonneg (by positivity) (rmsNorm_nonneg _ _))
    rw [mul_pow, rmsNorm_sq, integral_stageHistMeasure_succ h.hn s,
      integral_stageHistMeasure_succ h.hn s]
    have hinner : ∀ ω' : StageHist n L R eps s,
        ∫ samp, ‖srErr F G L R eps u₀ (s + 1) (ω', samp) - srErr F G L R eps u₀ s ω'‖ ^ 2
            ∂stageMeasure n L R eps s ≤
          (lam / 9) ^ 2 *
            ∫ samp, ‖srX F G L R eps u₀ (s + 1) (ω', samp) - srX F G L R eps u₀ s ω'‖ ^ 2
              ∂stageMeasure n L R eps s := by
      intro ω'
      have hv_curr :
          (if s = switchStage n L R eps then meanOp F (srX F G L R eps u₀ s ω')
            else srV F G L R eps u₀ s ω') = srV F G L R eps u₀ s ω' := by
        split_ifs with heq
        · exact (srV_eq_meanOp_of_le_switchStage F G L R eps u₀ heq.le ω').symm
        · rfl
      set xC : FinStep (Fin n) (centeredSteps L lam) → EuclideanSpace ℝ (Fin d) :=
        fun ωC ↦ centeredContract F G L lam (srB F G L R eps u₀ s ω')
          (srX F G L R eps u₀ s ω') (srV F G L R eps u₀ s ω') ωC
      have hx_eq : ∀ samp : StageSample n L R eps s,
          srX F G L R eps u₀ (s + 1) (ω', samp) = xC samp.2.1 := fun samp ↦ by
        rw [srX_succ, srStep_def]
        simp only [hnotlt, ite_false, hS, ite_true, ← srX_apply, ← srB_apply, ← srV_apply]
        exact congrArg (fun v ↦ centeredContract F G L lam (srB F G L R eps u₀ s ω')
          (srX F G L R eps u₀ s ω') v samp.2.1) hv_curr
      have hv_eq : ∀ samp : StageSample n L R eps s,
          srV F G L R eps u₀ (s + 1) (ω', samp) =
            trackUpdate F m (srX F G L R eps u₀ s ω') (xC samp.2.1)
              (srV F G L R eps u₀ s ω') samp.2.2 := fun samp ↦ by
        rw [srV_succ, srStep_def]
        simp only [hnotlt, ite_false, hS, ite_true, ← srX_apply, ← srB_apply, ← srV_apply]
        exact congrArg (fun v ↦ trackUpdate F m (srX F G L R eps u₀ s ω')
          (centeredContract F G L lam (srB F G L R eps u₀ s ω') (srX F G L R eps u₀ s ω')
            v samp.2.1) v samp.2.2) hv_curr
      have herr_eq : ∀ samp : StageSample n L R eps s,
          srErr F G L R eps u₀ (s + 1) (ω', samp) - srErr F G L R eps u₀ s ω' =
            (trackUpdate F m (srX F G L R eps u₀ s ω') (xC samp.2.1)
              (srV F G L R eps u₀ s ω') samp.2.2 - meanOp F (xC samp.2.1)) -
              (srV F G L R eps u₀ s ω' - meanOp F (srX F G L R eps u₀ s ω')) := fun samp ↦ by
        rw [srErr_succ, srErr_apply, hx_eq samp, hv_eq samp]
      simp_rw [herr_eq, hx_eq]
      rw [integral_stageMeasure_snd h.hn (f := fun ωC ωB ↦
            ‖(trackUpdate F m (srX F G L R eps u₀ s ω') (xC ωC)
                (srV F G L R eps u₀ s ω') ωB - meanOp F (xC ωC)) -
              (srV F G L R eps u₀ s ω' - meanOp F (srX F G L R eps u₀ s ω'))‖ ^ 2),
        integral_stageMeasure_snd_fst h.hn (f := fun ωC ↦
          ‖xC ωC - srX F G L R eps u₀ s ω'‖ ^ 2),
        ← integral_const_mul]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun ωC ↦ ?_
      calc ∫ ωB, ‖(trackUpdate F m (srX F G L R eps u₀ s ω') (xC ωC)
              (srV F G L R eps u₀ s ω') ωB - meanOp F (xC ωC)) -
              (srV F G L R eps u₀ s ω' - meanOp F (srX F G L R eps u₀ s ω'))‖ ^ 2
              ∂centeredMeasure n m
          ≤ (L ^ 2 / (m : ℝ)) * ‖xC ωC - srX F G L R eps u₀ s ω'‖ ^ 2 :=
            integral_trackUpdate_err_sq_le h.hn h.hF_msl hm_pos _ _ _
        _ ≤ (lam ^ 2 / 81) * ‖xC ωC - srX F G L R eps u₀ s ω'‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hLm_le (sq_nonneg _)
        _ = (lam / 9) ^ 2 * ‖xC ωC - srX F G L R eps u₀ s ω'‖ ^ 2 := by ring
    have hmono := integral_mono (μ := stageHistMeasure n L R eps s)
      Integrable.of_finite Integrable.of_finite hinner
    rwa [integral_const_mul] at hmono
  have hdiff : rmsNorm (stageHistMeasure n L R eps (s + 1))
      (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srX F G L R eps u₀ s ω.1) ≤
      (9 / 8 : ℝ) * rmsNorm (stageHistMeasure n L R eps s)
        (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) := by
    have hrew : (fun ω : StageHist n L R eps (s + 1) ↦
        srX F G L R eps u₀ (s + 1) ω - srX F G L R eps u₀ s ω.1) =
        fun ω ↦ (srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1) -
          (srX F G L R eps u₀ s ω.1 - srRoot F G L R eps u₀ s ω.1) := funext fun ω ↦ by abel
    rw [hrew]
    have htri := rmsNorm_sub_le_of_finite (stageHistMeasure n L R eps (s + 1))
      (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1)
      (fun ω ↦ srX F G L R eps u₀ s ω.1 - srRoot F G L R eps u₀ s ω.1)
    have hproj : rmsNorm (stageHistMeasure n L R eps (s + 1))
        (fun ω ↦ srX F G L R eps u₀ s ω.1 - srRoot F G L R eps u₀ s ω.1) =
        rmsNorm (stageHistMeasure n L R eps s)
          (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) := by
      have h1 : (fun ω : StageHist n L R eps (s + 1) ↦
          srX F G L R eps u₀ s ω.1 - srRoot F G L R eps u₀ s ω.1) =
          fun ω ↦ srX F G L R eps u₀ s (stageProj (Nat.le_succ s) ω) -
            srRoot F G L R eps u₀ s (stageProj (Nat.le_succ s) ω) := funext fun ω ↦ by simp
      rw [h1]
      exact rmsNorm_stageProj h.hn (Nat.le_succ s)
        (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω)
    have hδ := sr_delta_le_of_switchStage_le h heps hK
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ lam / 9)
  linarith

private theorem sr_D_zero_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    rmsNorm (stageHistMeasure n L R eps 0)
        (fun ω ↦ srX F G L R eps u₀ 0 ω - srRoot F G L R eps u₀ 0 ω) ≤ R := by
  have hmu : 0 < muParam R eps := muParam_pos h.hR heps
  rcases h.hexists_zero with ⟨uStar, huStar_mem, huStar_dist⟩
  have hmax : IsMaximalMonotone (opAdd (ofFun (meanOp F)) G) :=
    isMaximalMonotone_opAdd_meanOp h
  let ω₀ : StageHist n L R eps 0 := PUnit.unit
  have hpt : ‖srX F G L R eps u₀ 0 ω₀ - srRoot F G L R eps u₀ 0 ω₀‖ ≤ R := by
    have hz0 : srRoot F G L R eps u₀ 0 ω₀ =
        resolvent (opAdd (ofFun (meanOp F)) G) (muParam R eps)⁻¹ u₀ := by
      rw [srRoot_apply, stageLam_zero, srB_zero,
        srErr_eq_zero_of_le_switchStage F G L R eps u₀ (Nat.zero_le _) ω₀,
        shiftedZero_init_eq (meanOp F) G hmu.ne' u₀]
    rw [srX_zero, hz0]
    exact (norm_sub_resolvent_le_of_mem_zeroSet hmax (inv_pos.2 hmu) huStar_mem u₀).trans
      huStar_dist
  apply rmsNorm_le_of_integral_sq_le h.hR.le
  rw [integral_stageHistMeasure_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) hpt 2

private theorem sr_D_succ_le (h : MainAssumption L R F G u₀) (heps : 0 < eps)
    {s : ℕ} (hS : s < totalStages L R eps) :
    rmsNorm (stageHistMeasure n L R eps (s + 1))
        (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ (s + 1) ω) ≤
      rmsNorm (stageHistMeasure n L R eps s)
        (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 4 := by
  have hlam : 0 < stageLam R eps s := stageLam_pos h.hR heps s
  have hF_cont : Continuous (meanOp F) := continuous_meanOp h.hn h.hL.le h.hF_msl
  have := isProbabilityMeasure_stageHistMeasure h.hn L R eps (s + 1)
  let zbar : StageHist n L R eps (s + 1) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ shiftedZero (meanOp F) G (stageLam R eps (s + 1)) (srB F G L R eps u₀ (s + 1) ω)
      (srErr F G L R eps u₀ s ω.1)
  have hzbar_dist : ∀ ω : StageHist n L R eps (s + 1),
      ‖srX F G L R eps u₀ (s + 1) ω - zbar ω‖ ≤
        ‖srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1‖ := by
    intro ω
    have hH_max : IsMaximalMonotone
        (shiftedOp (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω.1)
          (srErr F G L R eps u₀ s ω.1)) :=
      isMaximalMonotone_shiftedOp h.hF_mono hF_cont h.hG_max hlam.le _ _
    have hz_mem : srRoot F G L R eps u₀ s ω.1 ∈
        zeroSet (shiftedOp (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω.1)
          (srErr F G L R eps u₀ s ω.1)) := by
      rw [srRoot_apply]
      exact shiftedZero_mem_zeroSet h.hF_mono hF_cont h.hG_max hlam _ _
    have hzbar_eq : zbar ω =
        resolvent (shiftedOp (meanOp F) G (stageLam R eps s) (srB F G L R eps u₀ s ω.1)
          (srErr F G L R eps u₀ s ω.1)) (stageLam R eps s)⁻¹ (srX F G L R eps u₀ (s + 1) ω) := by
      simp only [zbar, stageLam_succ, srB_succ_of_lt_totalStages F G L R eps u₀ hS ω]
      exact shiftedZero_doubling h.hF_mono hF_cont h.hG_max hlam _ _ _
    rw [hzbar_eq]
    exact norm_sub_resolvent_le_of_mem_zeroSet hH_max (inv_pos.2 hlam) hz_mem _
  by_cases hK : s < switchStage n L R eps
  · have hpt : ∀ ω : StageHist n L R eps (s + 1),
        ‖srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ (s + 1) ω‖ ≤
          ‖srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1‖ := fun ω ↦ by
      have hz_eq : srRoot F G L R eps u₀ (s + 1) ω = zbar ω := by
        simp only [zbar, srRoot_apply]
        rw [srErr_eq_zero_of_le_switchStage F G L R eps u₀ (Nat.succ_le_of_lt hK) ω,
          srErr_eq_zero_of_le_switchStage F G L R eps u₀ hK.le ω.1]
      rw [hz_eq]; exact hzbar_dist ω
    exact (rmsNorm_mono Integrable.of_finite Integrable.of_finite hpt).trans
      (sr_delta_le_of_lt_switchStage h heps hK)
  · have hK_le : switchStage n L R eps ≤ s := not_lt.1 hK
    have hpert : ∀ ω : StageHist n L R eps (s + 1),
        ‖zbar ω - srRoot F G L R eps u₀ (s + 1) ω‖ ≤
          ‖((2 * stageLam R eps s)⁻¹) •
            (srErr F G L R eps u₀ (s + 1) ω - srErr F G L R eps u₀ s ω.1)‖ := by
      intro ω
      set lam2 := 2 * stageLam R eps s
      have hlam2 : 0 < lam2 := by positivity
      have hstr := isSetStronglyMonotone_shiftedOp h.hF_mono h.hG_max.isSetMonotone
        lam2 (srB F G L R eps u₀ (s + 1) ω) (srErr F G L R eps u₀ s ω.1)
      have hz1 : (0 : EuclideanSpace ℝ (Fin d)) ∈
          shiftedOp (meanOp F) G lam2 (srB F G L R eps u₀ (s + 1) ω)
            (srErr F G L R eps u₀ s ω.1) (zbar ω) := by
        have hm := shiftedZero_mem_zeroSet h.hF_mono hF_cont h.hG_max hlam2
          (srB F G L R eps u₀ (s + 1) ω) (srErr F G L R eps u₀ s ω.1)
        rw [mem_zeroSet_iff] at hm
        simpa only [zbar, stageLam_succ] using hm
      have hz2 : -(srErr F G L R eps u₀ (s + 1) ω - srErr F G L R eps u₀ s ω.1) ∈
          shiftedOp (meanOp F) G lam2 (srB F G L R eps u₀ (s + 1) ω)
            (srErr F G L R eps u₀ s ω.1) (srRoot F G L R eps u₀ (s + 1) ω) := by
        have hm := shiftedZero_mem_zeroSet h.hF_mono hF_cont h.hG_max hlam2
          (srB F G L R eps u₀ (s + 1) ω) (srErr F G L R eps u₀ (s + 1) ω)
        rw [mem_zeroSet_iff, mem_shiftedOp_iff] at hm
        rcases hm with ⟨g, hg, hsum⟩
        rw [srRoot_apply, stageLam_succ, mem_shiftedOp_iff]
        refine ⟨g, hg, ?_⟩
        set z := shiftedZero (meanOp F) G lam2 (srB F G L R eps u₀ (s + 1) ω)
          (srErr F G L R eps u₀ (s + 1) ω)
        have hrew : meanOp F z + srErr F G L R eps u₀ s ω.1 +
              (g + (lam2 • z - srB F G L R eps u₀ (s + 1) ω)) =
            (meanOp F z + srErr F G L R eps u₀ (s + 1) ω +
              (g + (lam2 • z - srB F G L R eps u₀ (s + 1) ω))) -
            (srErr F G L R eps u₀ (s + 1) ω - srErr F G L R eps u₀ s ω.1) := by abel
        rw [hrew, hsum, zero_sub]
      have hbd := norm_sub_le_of_stronglyMonotone_perturbation hstr hlam2 hz1 hz2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam2.le), ← div_eq_inv_mul]
      exact hbd
    have hsplit : (fun ω : StageHist n L R eps (s + 1) ↦
        srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ (s + 1) ω) =
        fun ω ↦ (srX F G L R eps u₀ (s + 1) ω - zbar ω) +
          (zbar ω - srRoot F G L R eps u₀ (s + 1) ω) := funext fun ω ↦ by abel
    rw [hsplit]
    have htri := rmsNorm_add_le_of_finite (stageHistMeasure n L R eps (s + 1))
      (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - zbar ω)
      (fun ω ↦ zbar ω - srRoot F G L R eps u₀ (s + 1) ω)
    have h1 := (rmsNorm_mono (μ := stageHistMeasure n L R eps (s + 1))
      Integrable.of_finite Integrable.of_finite hzbar_dist).trans
        (sr_delta_le_of_switchStage_le h heps hK_le)
    have h2 : rmsNorm (stageHistMeasure n L R eps (s + 1))
        (fun ω ↦ zbar ω - srRoot F G L R eps u₀ (s + 1) ω) ≤
        rmsNorm (stageHistMeasure n L R eps s)
          (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 16 := by
      have h2a := rmsNorm_mono (μ := stageHistMeasure n L R eps (s + 1))
        Integrable.of_finite Integrable.of_finite hpert
      rw [rmsNorm_smul, abs_of_nonneg (inv_nonneg.2 (by positivity : 0 ≤ 2 * stageLam R eps s))]
        at h2a
      have hΔ := sr_err_diff_rms_le h heps hK_le hS
      have h2b := mul_le_mul_of_nonneg_left hΔ
        (inv_nonneg.2 (by positivity : 0 ≤ 2 * stageLam R eps s))
      have hsimp : (2 * stageLam R eps s)⁻¹ *
          (stageLam R eps s *
            rmsNorm (stageHistMeasure n L R eps s)
              (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 8) =
          rmsNorm (stageHistMeasure n L R eps s)
            (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 16 := by
        field_simp [hlam.ne']; ring
      linarith
    have hD_nn := rmsNorm_nonneg (stageHistMeasure n L R eps s)
      (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω)
    linarith

private theorem sr_D_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    ∀ {s : ℕ}, s ≤ totalStages L R eps →
      rmsNorm (stageHistMeasure n L R eps s)
          (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) ≤
        R * (4 : ℝ)⁻¹ ^ s
  | 0, _ => by simpa using sr_D_zero_le h heps
  | s + 1, hs => by
    have hs_lt : s < totalStages L R eps := Nat.lt_of_succ_le hs
    have ih := sr_D_le h heps hs_lt.le
    have hstep := sr_D_succ_le h heps hs_lt
    have hpow : R * (4 : ℝ)⁻¹ ^ (s + 1) = R * (4 : ℝ)⁻¹ ^ s / 4 := by rw [pow_succ]; ring
    linarith

/-- Lemma 6 (`lem:invariants`, Appendix B.2): for every stage `s ≤ S`, the root distance satisfies
`D_s ≤ R 4^{-s}` and the stage solve error satisfies `δ_s ≤ D_s / 4` (for `s < K`) and
`δ_s ≤ D_s / 8` (for `s ≥ K`). -/
theorem sr_stage_invariants (h : MainAssumption L R F G u₀) (heps : 0 < eps)
    {s : ℕ} (hs : s ≤ totalStages L R eps) :
    let D := rmsNorm (stageHistMeasure n L R eps s)
      (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω)
    let δ := rmsNorm (stageHistMeasure n L R eps (s + 1))
      (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1)
    D ≤ R * (4 : ℝ)⁻¹ ^ s ∧
      (s < switchStage n L R eps → δ ≤ D / 4) ∧
      (switchStage n L R eps ≤ s → δ ≤ D / 8) :=
  ⟨sr_D_le h heps hs,
    fun hlt ↦ sr_delta_le_of_lt_switchStage h heps hlt,
    fun hle ↦ sr_delta_le_of_switchStage_le h heps hle⟩

private theorem sum_inv_two_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ j ≤ 2 := by
  have hle : ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ j = 2 - 2 * (2 : ℝ)⁻¹ ^ m := by
    induction m with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hle]
  have hnn : 0 ≤ 2 * (2 : ℝ)⁻¹ ^ m := by positivity
  linarith

private theorem sr_err_rms_le_sum (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    ∀ {t : ℕ}, t ≤ totalStages L R eps →
      rmsNorm (stageHistMeasure n L R eps t) (srErr F G L R eps u₀ t) ≤
        (muParam R eps * R / 8) * ∑ s ∈ Finset.range t, (2 : ℝ)⁻¹ ^ s
  | 0, _ => by
    have hz : srErr F G L R eps u₀ 0 = fun _ ↦ 0 := funext fun ω ↦
      srErr_eq_zero_of_le_switchStage F G L R eps u₀ (Nat.zero_le _) ω
    rw [hz, rmsNorm_zero]; simp
  | t + 1, ht => by
    by_cases hle : t + 1 ≤ switchStage n L R eps
    · have hz : srErr F G L R eps u₀ (t + 1) = fun _ ↦ 0 := funext fun ω ↦
        srErr_eq_zero_of_le_switchStage F G L R eps u₀ hle ω
      rw [hz, rmsNorm_zero]
      have := muParam_pos h.hR heps; have := h.hR
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · have hK : switchStage n L R eps ≤ t := by omega
      have hS : t < totalStages L R eps := Nat.lt_of_succ_le ht
      have := isProbabilityMeasure_stageHistMeasure h.hn L R eps (t + 1)
      have hsplit : srErr F G L R eps u₀ (t + 1) =
          fun ω ↦ srErr F G L R eps u₀ t ω.1 +
            (srErr F G L R eps u₀ (t + 1) ω - srErr F G L R eps u₀ t ω.1) := funext fun ω ↦ by abel
      rw [hsplit]
      have htri := rmsNorm_add_le_of_finite (stageHistMeasure n L R eps (t + 1))
        (fun ω ↦ srErr F G L R eps u₀ t ω.1)
        (fun ω ↦ srErr F G L R eps u₀ (t + 1) ω - srErr F G L R eps u₀ t ω.1)
      have hproj : rmsNorm (stageHistMeasure n L R eps (t + 1))
          (fun ω ↦ srErr F G L R eps u₀ t ω.1) =
          rmsNorm (stageHistMeasure n L R eps t) (srErr F G L R eps u₀ t) := by
        have h1 : (fun ω : StageHist n L R eps (t + 1) ↦ srErr F G L R eps u₀ t ω.1) =
            fun ω ↦ srErr F G L R eps u₀ t (stageProj (Nat.le_succ t) ω) := funext fun ω ↦ by simp
        rw [h1]; exact rmsNorm_stageProj h.hn (Nat.le_succ t) (srErr F G L R eps u₀ t)
      have ih := sr_err_rms_le_sum h heps hS.le
      have hΔ := sr_err_diff_rms_le h heps hK hS
      have hD := sr_D_le h heps hS.le
      have hlam_pos : 0 < stageLam R eps t := stageLam_pos h.hR heps t
      have hterm : stageLam R eps t * (R * (4 : ℝ)⁻¹ ^ t) / 8 =
          (muParam R eps * R / 8) * (2 : ℝ)⁻¹ ^ t := by
        rw [stageLam_def]
        have hpow : (2 : ℝ) ^ t * (4 : ℝ)⁻¹ ^ t = (2 : ℝ)⁻¹ ^ t := by
          rw [← mul_pow]; congr 1; norm_num
        calc muParam R eps * (2 : ℝ) ^ t * (R * (4 : ℝ)⁻¹ ^ t) / 8
            = (muParam R eps * R / 8) * ((2 : ℝ) ^ t * (4 : ℝ)⁻¹ ^ t) := by ring
          _ = (muParam R eps * R / 8) * (2 : ℝ)⁻¹ ^ t := by rw [hpow]
      have hΔ_le : stageLam R eps t *
          rmsNorm (stageHistMeasure n L R eps t)
            (fun ω ↦ srX F G L R eps u₀ t ω - srRoot F G L R eps u₀ t ω) / 8 ≤
          (muParam R eps * R / 8) * (2 : ℝ)⁻¹ ^ t := by
        rw [← hterm]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hlam_pos.le) (by norm_num)
      rw [Finset.sum_range_succ, mul_add]
      linarith

/-- Lemma 6 (`lem:invariants`, second conclusion): the final stored-estimate error satisfies
`‖e_S‖_{L^2} ≤ μ R / 4`. -/
theorem sr_final_err_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    rmsNorm (stageHistMeasure n L R eps (totalStages L R eps))
        (srErr F G L R eps u₀ (totalStages L R eps)) ≤
      muParam R eps * R / 4 := by
  have h1 := sr_err_rms_le_sum h heps (le_refl (totalStages L R eps))
  have h2 := sum_inv_two_pow_le (totalStages L R eps)
  have hnn : 0 ≤ muParam R eps * R / 8 := by
    have := muParam_pos h.hR heps; have := h.hR; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hnn
  linarith

/-- One-stage iterate displacement bound (Appendix B.3): for every `s ≤ S`,
`‖x_{s+1} - x_s‖_{L^2} ≤ (5 / 4) R 4^{-s}`. -/
theorem sr_step_diff_le (h : MainAssumption L R F G u₀) (heps : 0 < eps)
    {s : ℕ} (hs : s ≤ totalStages L R eps) :
    rmsNorm (stageHistMeasure n L R eps (s + 1))
        (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srX F G L R eps u₀ s ω.1) ≤
      (5 / 4 : ℝ) * R * (4 : ℝ)⁻¹ ^ s := by
  have := isProbabilityMeasure_stageHistMeasure h.hn L R eps (s + 1)
  have hrew : (fun ω : StageHist n L R eps (s + 1) ↦
      srX F G L R eps u₀ (s + 1) ω - srX F G L R eps u₀ s ω.1) =
      fun ω ↦ (srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1) -
        (srX F G L R eps u₀ s ω.1 - srRoot F G L R eps u₀ s ω.1) := funext fun ω ↦ by abel
  rw [hrew]
  have htri := rmsNorm_sub_le_of_finite (stageHistMeasure n L R eps (s + 1))
    (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1)
    (fun ω ↦ srX F G L R eps u₀ s ω.1 - srRoot F G L R eps u₀ s ω.1)
  have hproj : rmsNorm (stageHistMeasure n L R eps (s + 1))
      (fun ω ↦ srX F G L R eps u₀ s ω.1 - srRoot F G L R eps u₀ s ω.1) =
      rmsNorm (stageHistMeasure n L R eps s)
        (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) := by
    have h1 : (fun ω : StageHist n L R eps (s + 1) ↦
        srX F G L R eps u₀ s ω.1 - srRoot F G L R eps u₀ s ω.1) =
        fun ω ↦ srX F G L R eps u₀ s (stageProj (Nat.le_succ s) ω) -
          srRoot F G L R eps u₀ s (stageProj (Nat.le_succ s) ω) := funext fun ω ↦ by simp
    rw [h1]
    exact rmsNorm_stageProj h.hn (Nat.le_succ s)
      (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω)
  have ⟨hD, hδ1, hδ2⟩ := sr_stage_invariants h heps hs
  have hδ : rmsNorm (stageHistMeasure n L R eps (s + 1))
      (fun ω ↦ srX F G L R eps u₀ (s + 1) ω - srRoot F G L R eps u₀ s ω.1) ≤
      rmsNorm (stageHistMeasure n L R eps s)
        (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω) / 4 := by
    by_cases hlt : s < switchStage n L R eps
    · exact hδ1 hlt
    · have h8 := hδ2 (not_lt.1 hlt)
      have hD_nn := rmsNorm_nonneg (stageHistMeasure n L R eps s)
        (fun ω ↦ srX F G L R eps u₀ s ω - srRoot F G L R eps u₀ s ω)
      linarith
  linarith

/-! ### Accumulated regularizer and Lemma 7 (`lem:regularizer`, Appendix B.3) -/

private theorem stageLam_eq_sum (R eps : ℝ) :
    ∀ t : ℕ, stageLam R eps t = muParam R eps + ∑ j : Fin t, stageLam R eps j.1
  | 0 => by simp
  | t + 1 => by
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← stageLam_eq_sum R eps t, stageLam_succ, two_mul]

private theorem srB_eq_sum
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L R eps : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ {t : ℕ}, t ≤ totalStages L R eps → ∀ ω : StageHist n L R eps t,
      srB F G L R eps u₀ t ω =
        muParam R eps • u₀ +
          ∑ j : Fin t, stageLam R eps j.1 • srX F G L R eps u₀ (j.1 + 1) (stageProj j.2 ω)
  | 0, _, ω => by simp
  | t + 1, ht, ω => by
    have ht_lt : t < totalStages L R eps := Nat.lt_of_succ_le ht
    rw [srB_succ_of_lt_totalStages F G L R eps u₀ ht_lt ω, srB_eq_sum F G L R eps u₀ ht_lt.le ω.1,
      Fin.sum_univ_castSucc, add_assoc]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change stageLam R eps j.1 • srX F G L R eps u₀ (j.1 + 1) (stageProj j.2 ω.1) =
        stageLam R eps j.1 • srX F G L R eps u₀ (j.1 + 1) (stageProj (Nat.le_succ_of_le j.2) ω)
      rw [stageProj_succ j.2 ω]
    · simp

/-- Exact algebraic decomposition of the accumulated regularizer term `λ_S x - b_S`
(Appendix B.3). -/
theorem sr_regularizer_identity
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L R eps : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (ω : SRSample n L R eps) :
    let S := totalStages L R eps
    let x := srX F G L R eps u₀ (S + 1) ω
    stageLam R eps S • x - srB F G L R eps u₀ S ω.1 =
      muParam R eps • (x - u₀) +
        ∑ j : Fin S,
          stageLam R eps j.1 •
            (x - srX F G L R eps u₀ (j.1 + 1) (stageProj (Nat.le_succ_of_le j.2) ω)) := by
  dsimp only
  set S := totalStages L R eps
  set x := srX F G L R eps u₀ (S + 1) ω
  rw [stageLam_eq_sum R eps S, add_smul, Finset.sum_smul,
    srB_eq_sum F G L R eps u₀ (le_refl S) ω.1]
  have hsum_eq :
      ∑ j : Fin S, stageLam R eps j.1 • srX F G L R eps u₀ (j.1 + 1) (stageProj j.2 ω.1) =
      ∑ j : Fin S, stageLam R eps j.1 •
        srX F G L R eps u₀ (j.1 + 1) (stageProj (Nat.le_succ_of_le j.2) ω) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [stageProj_succ j.2 ω]
  rw [hsum_eq]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

/-- Tail displacement bound (`eq:tail-displacements`, Appendix B.3): for `s ≤ S + 1`,
`‖x_{S+1} - x_s‖_{L^2} ≤ (5 / 3) R 4^{-s}`. -/
theorem sr_tail_displacement_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    ∀ {s : ℕ} (hs : s ≤ totalStages L R eps + 1),
      rmsNorm (srMeasure n L R eps)
          (fun ω ↦ srX F G L R eps u₀ (totalStages L R eps + 1) ω -
            srX F G L R eps u₀ s (stageProj hs ω)) ≤
        (5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ s := by
  set S := totalStages L R eps
  suffices haux : ∀ k : ℕ, ∀ {s : ℕ} (hs : s ≤ S + 1), S + 1 - s = k →
      rmsNorm (srMeasure n L R eps)
          (fun ω ↦ srX F G L R eps u₀ (S + 1) ω - srX F G L R eps u₀ s (stageProj hs ω)) ≤
        (5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ s from fun {s} hs ↦ haux (S + 1 - s) hs rfl
  intro k
  induction k with
  | zero =>
    intro s hs hk
    have hseq : s = S + 1 := by omega
    subst hseq
    have hzero : (fun ω : SRSample n L R eps ↦
        srX F G L R eps u₀ (S + 1) ω - srX F G L R eps u₀ (S + 1) (stageProj hs ω)) =
        fun _ ↦ 0 := funext fun ω ↦ by simp
    rw [hzero, rmsNorm_zero]
    have := h.hR; positivity
  | succ k ih =>
    intro s hs hk
    have hs_le : s ≤ S := by omega
    have hs1 : s + 1 ≤ S + 1 := Nat.succ_le_succ hs_le
    have := isProbabilityMeasure_srMeasure h.hn L R eps
    have hsplit : (fun ω : SRSample n L R eps ↦
        srX F G L R eps u₀ (S + 1) ω - srX F G L R eps u₀ s (stageProj hs ω)) =
        fun ω ↦ (srX F G L R eps u₀ (S + 1) ω - srX F G L R eps u₀ (s + 1) (stageProj hs1 ω)) +
          (srX F G L R eps u₀ (s + 1) (stageProj hs1 ω) -
            srX F G L R eps u₀ s (stageProj hs1 ω).1) := funext fun ω ↦ by
      have hproj_eq : (stageProj hs1 ω).1 = stageProj hs ω := by
        rw [← stageProj_le_succ (stageProj hs1 ω), stageProj_trans]
      rw [hproj_eq]; abel
    rw [hsplit]
    have htri := rmsNorm_add_le_of_finite (srMeasure n L R eps)
      (fun ω ↦ srX F G L R eps u₀ (S + 1) ω - srX F G L R eps u₀ (s + 1) (stageProj hs1 ω))
      (fun ω ↦ srX F G L R eps u₀ (s + 1) (stageProj hs1 ω) -
        srX F G L R eps u₀ s (stageProj hs1 ω).1)
    have h1 := ih hs1 (by omega)
    have h2 : rmsNorm (srMeasure n L R eps)
        (fun ω ↦ srX F G L R eps u₀ (s + 1) (stageProj hs1 ω) -
          srX F G L R eps u₀ s (stageProj hs1 ω).1) ≤
        (5 / 4 : ℝ) * R * (4 : ℝ)⁻¹ ^ s := by
      rw [srMeasure_def, rmsNorm_stageProj h.hn hs1
        (fun η ↦ srX F G L R eps u₀ (s + 1) η - srX F G L R eps u₀ s η.1)]
      exact sr_step_diff_le h heps hs_le
    have hsum : (5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ (s + 1) + (5 / 4 : ℝ) * R * (4 : ℝ)⁻¹ ^ s =
        (5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ s := by rw [pow_succ]; ring
    linarith

/-- Lemma 7 (`lem:regularizer`, Appendix B.3): for `x = x_{S+1}`,
`‖λ_S x - b_S‖_{L^2} ≤ (5 / 2) μ R`. -/
theorem sr_accumulated_regularizer_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    let S := totalStages L R eps
    rmsNorm (srMeasure n L R eps)
        (fun ω ↦ stageLam R eps S • srX F G L R eps u₀ (S + 1) ω -
          srB F G L R eps u₀ S ω.1) ≤
      (5 / 2 : ℝ) * muParam R eps * R := by
  dsimp only
  set S := totalStages L R eps
  have hmu : 0 < muParam R eps := muParam_pos h.hR heps
  have := isProbabilityMeasure_srMeasure h.hn L R eps
  have hid : (fun ω : SRSample n L R eps ↦
      stageLam R eps S • srX F G L R eps u₀ (S + 1) ω - srB F G L R eps u₀ S ω.1) =
      fun ω ↦ muParam R eps • (srX F G L R eps u₀ (S + 1) ω - u₀) +
        ∑ j : Fin S, stageLam R eps j.1 •
          (srX F G L R eps u₀ (S + 1) ω -
            srX F G L R eps u₀ (j.1 + 1) (stageProj (Nat.le_succ_of_le j.2) ω)) :=
    funext fun ω ↦ sr_regularizer_identity F G L R eps u₀ ω
  rw [hid]
  have htri := rmsNorm_add_le_of_finite (srMeasure n L R eps)
    (fun ω ↦ muParam R eps • (srX F G L R eps u₀ (S + 1) ω - u₀))
    (fun ω ↦ ∑ j : Fin S, stageLam R eps j.1 •
      (srX F G L R eps u₀ (S + 1) ω -
        srX F G L R eps u₀ (j.1 + 1) (stageProj (Nat.le_succ_of_le j.2) ω)))
  have hterm0 : rmsNorm (srMeasure n L R eps)
      (fun ω ↦ muParam R eps • (srX F G L R eps u₀ (S + 1) ω - u₀)) ≤
      (5 / 3 : ℝ) * muParam R eps * R := by
    rw [rmsNorm_smul, abs_of_pos hmu]
    have h0 := sr_tail_displacement_le h heps (Nat.zero_le (S + 1))
    have heq0 : (fun ω : SRSample n L R eps ↦ srX F G L R eps u₀ (S + 1) ω - u₀) =
        fun ω ↦ srX F G L R eps u₀ (S + 1) ω -
          srX F G L R eps u₀ 0 (stageProj (Nat.zero_le (S + 1)) ω) := funext fun ω ↦ by simp
    rw [heq0]
    simp only [pow_zero, mul_one] at h0
    have hmul := mul_le_mul_of_nonneg_left h0 hmu.le
    linarith
  have hsum_le : rmsNorm (srMeasure n L R eps)
      (fun ω ↦ ∑ j : Fin S, stageLam R eps j.1 •
        (srX F G L R eps u₀ (S + 1) ω -
          srX F G L R eps u₀ (j.1 + 1) (stageProj (Nat.le_succ_of_le j.2) ω))) ≤
      (5 / 6 : ℝ) * muParam R eps * R := by
    have hms := rmsNorm_sum_le_of_finite (srMeasure n L R eps) (Finset.univ : Finset (Fin S))
      (fun j ω ↦ stageLam R eps j.1 •
        (srX F G L R eps u₀ (S + 1) ω -
          srX F G L R eps u₀ (j.1 + 1) (stageProj (Nat.le_succ_of_le j.2) ω)))
    have hpt : ∀ j : Fin S,
        rmsNorm (srMeasure n L R eps)
            (fun ω ↦ stageLam R eps j.1 •
              (srX F G L R eps u₀ (S + 1) ω -
                srX F G L R eps u₀ (j.1 + 1) (stageProj (Nat.le_succ_of_le j.2) ω))) ≤
          ((5 / 12 : ℝ) * muParam R eps * R) * (2 : ℝ)⁻¹ ^ j.1 := by
      intro j
      have hlam_j : 0 < stageLam R eps j.1 := stageLam_pos h.hR heps j.1
      rw [rmsNorm_smul, abs_of_pos hlam_j]
      have htail := sr_tail_displacement_le h heps (s := j.1 + 1) (Nat.le_succ_of_le j.2)
      have hmul := mul_le_mul_of_nonneg_left htail hlam_j.le
      have hsimp : stageLam R eps j.1 * ((5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ (j.1 + 1)) =
          ((5 / 12 : ℝ) * muParam R eps * R) * (2 : ℝ)⁻¹ ^ j.1 := by
        rw [stageLam_def, pow_succ]
        have hpow : (2 : ℝ) ^ j.1 * (4 : ℝ)⁻¹ ^ j.1 = (2 : ℝ)⁻¹ ^ j.1 := by
          rw [← mul_pow]; congr 1; norm_num
        calc muParam R eps * (2 : ℝ) ^ j.1 * ((5 / 3 : ℝ) * R * ((4 : ℝ)⁻¹ ^ j.1 * (4 : ℝ)⁻¹))
            = ((5 / 12 : ℝ) * muParam R eps * R) * ((2 : ℝ) ^ j.1 * (4 : ℝ)⁻¹ ^ j.1) := by ring
          _ = ((5 / 12 : ℝ) * muParam R eps * R) * (2 : ℝ)⁻¹ ^ j.1 := by rw [hpow]
      linarith
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S))) fun j _ ↦ hpt j
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ (2 : ℝ)⁻¹ ^ j) S] at hsum1
    have hgeom := sum_inv_two_pow_le S
    have hnn : 0 ≤ (5 / 12 : ℝ) * muParam R eps * R := by have := h.hR; positivity
    have hsum2 := mul_le_mul_of_nonneg_left hgeom hnn
    linarith
  linarith

end Analysis

end

end Papers.arxiv_2610_05038
