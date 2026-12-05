module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anutam Srinivasan, Antoine Leeman, Glen
   Chou, "Safety Beyond the Training Data: Robust Out-of-Distribution MPC via Conformalized
   System Level Synthesis", arXiv:2602.12047 (v1), https://arxiv.org/abs/2602.12047. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12047.RolloutSafety

import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv

/-!
# Probabilistic Counterexamples and 4D/2D Joint Non-Vacuity Witnesses

Probabilistic counterexamples for both Section 4.2 statement discrepancies documented in
`Papers/arxiv_2602_12047/README.md` (`## Formalization Notes`), together with concrete 4D state /
2D control non-Dirac product-measure intended-domain joint non-vacuity witnesses for single-solve
closed-loop rollout safety (Theorem 1, Theorem 2(a), Theorem 3, Theorem 4) and receding-horizon
replanning safety (Theorem 2(b)) for `arXiv:2602.12047v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_12047.probabilistic_counterexample_concatenated_tightening`: probabilistic
  counterexample showing that the literal concatenated constraint tightening fails for coupled
  state-control constraints with $1 - \sum_k \sigma_k = 9 / 10 > 0$ yet $P_{\mathbb{R}} = 0$.
- `Papers.arxiv_2602_12047.probabilistic_counterexample_nonlinear_remainder`: probabilistic
  counterexample showing that uninflated $V_k = q_k L_k$ fails for nonlinear learned dynamics with
  $1 - \sum_k \sigma_k = 17 / 20 > 0$ yet $P_{\mathbb{R}} = 0$.
- `Papers.arxiv_2602_12047.exists_4d_cpsls_joint_witness`: concrete 4D state / 2D control
  7-coin product-measure joint non-vacuity witness simultaneously inhabiting Theorem 1,
  Theorem 2(a), Theorem 3, and Theorem 4 with positive safety lower bound $1 / 4$.
- `Papers.arxiv_2602_12047.exists_4d_nonlinear_rollout_joint_witness`: concrete 4D state /
  2D control 7-coin product-measure joint non-vacuity witness with genuinely nonlinear learned
  dynamics and nonzero Taylor remainder simultaneously inhabiting
  `rollout_constraint_prob_nonlinear` with positive safety lower bound $1 / 4$.
- `Papers.arxiv_2602_12047.exists_4d_replanning_joint_witness`: concrete 4D state / 2D control
  7-coin product-measure joint non-vacuity witness with genuinely nonlinear learned dynamics and
  nonzero control policy simultaneously inhabiting Theorem 2(b)
  (`replanning_rollout_constraint_prob`) with positive safety lower bound $1 / 4$.
-/

public section

noncomputable section

open Matrix MeasureTheory Metric ProbabilityTheory Real Set Statistics WithLp
open scoped ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2602_12047

/-! ### 1. Probabilistic counterexamples for Section 4.2 discrepancies -/

private lemma iIndepFun_dirac_unit {m : ℕ} (f : Fin m → Unit → ℝ) :
    ProbabilityTheory.iIndepFun f (Measure.dirac ()) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs; clear hs
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    by_cases hmem : f a () ∈ s a
    · have hpre : f a ⁻¹' s a = Set.univ := by ext ⟨⟩; simpa using hmem
      rw [hpre, Set.univ_inter, Measure.dirac_apply_of_mem (Set.mem_univ ()), one_mul, ih]
    · have hpre : f a ⁻¹' s a = ∅ := by ext ⟨⟩; simpa using hmem
      simp [hpre]

private lemma sum_calibNormWeight_one_fin20 (xCal : Fin 20 → StateVec 1)
    (uCal : Fin 20 → ControlVec 1) (z : StateVec 1) (v : ControlVec 1) :
    ∑ i : Fin 20, calibNormWeight 1 xCal uCal z v i = 20 / 21 := by
  simp only [calibNormWeight_def, rhoWeight_one, Statistics.conformalNormWeight_const_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma calibThresholdReal_unit_dirac_fin20 (fHat : StateVec 1 → ControlVec 1 → StateVec 1)
    (xCal : Fin 20 → StateVec 1) (uCal : Fin 20 → ControlVec 1) (z : StateVec 1)
    (v : ControlVec 1) :
    calibThresholdReal 1 (1 / 20) (1 : Matrix (Fin 1) (Fin 1) ℝ) fHat xCal uCal
      (fun i ↦ fHat (xCal i) (uCal i) + (toLp 2 ![1] : StateVec 1)) z v = 1 := by
  have hw := calibNormWeight_nonneg xCal uCal z v zero_le_one
  have hsum : (1 : ℝ) - 1 / 20 ≤ ∑ i : Fin 20, calibNormWeight 1 xCal uCal z v i := by
    rw [sum_calibNormWeight_one_fin20]; norm_num
  have hs : (fun i : Fin 20 ↦ ellipsoidalScore (1 : Matrix (Fin 1) (Fin 1) ℝ) fHat
      (xCal i) (uCal i) (fHat (xCal i) (uCal i) + (toLp 2 ![1] : StateVec 1))) = fun _ ↦ 1 := by
    ext i; rw [ellipsoidalScore_one, add_sub_cancel_left, PiLp.norm_eq_of_L2]; simp
  rw [calibThresholdReal_def, hs]
  let q := Statistics.weightedConformalQuantileReal (calibNormWeight 1 xCal uCal z v)
    (calibTestWeight 1 xCal uCal z v) (fun _ ↦ 1) (1 - 1 / 20)
  change q = 1
  refine le_antisymm ?_ ?_
  · rw [Statistics.weightedConformalQuantileReal_le_iff hw (calibTestWeight 1 xCal uCal z v)
      (fun _ ↦ 1) (by norm_num) hsum, Finset.filter_eq_self.mpr fun _ _ ↦ le_rfl]
    exact hsum
  · by_contra hlt
    have hle := (Statistics.weightedConformalQuantileReal_le_iff hw
      (calibTestWeight 1 xCal uCal z v) (fun _ ↦ 1) (x := q) (by norm_num) hsum).mp le_rfl
    have hemp : Finset.univ.filter (fun _ : Fin 20 ↦ (1 : ℝ) ≤ q) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ↦ hlt
    rw [hemp, Finset.sum_empty] at hle; linarith

private lemma stepTotalMiscoverage_unit_dirac_fin20
    (fStep : Unit → StateVec 1 → ControlVec 1 → StateVec 1)
    (fHat : StateVec 1 → ControlVec 1 → StateVec 1) (xCal : Fin 20 → StateVec 1)
    (uCal : Fin 20 → ControlVec 1) (z : StateVec 1) (v : ControlVec 1) (R_k : Set (JointVec 1 1))
    (hf : fStep () z v = fHat z v + (toLp 2 ![1] : StateVec 1)) :
    stepTotalMiscoverage (Measure.dirac ()) 1 (1 / 20) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
      fStep fHat xCal uCal (fun i _ ↦ fHat (xCal i) (uCal i) + (toLp 2 ![1] : StateVec 1)) z v
      R_k = 1 / 20 := by
  have heq : ∀ i : Fin 20,
      (fun _ : Unit ↦ ellipsoidalScore (1 : Matrix (Fin 1) (Fin 1) ℝ) fHat (xCal i) (uCal i)
        (fHat (xCal i) (uCal i) + (toLp 2 ![1] : StateVec 1))) =
      fun ω : Unit ↦ ellipsoidalScore (1 : Matrix (Fin 1) (Fin 1) ℝ) fHat z v (fStep ω z v) := by
    intro i; ext ⟨⟩; simp [ellipsoidalScore_one, hf]
  rw [stepTotalMiscoverage_def, tubePenalty_def]
  have hsum : ∑ i : Fin 20, calibNormWeight 1 xCal uCal z v i * ProbabilityTheory.probTvDist
      ((Measure.dirac ()).map (fun _ ↦ ellipsoidalScore 1 fHat (xCal i) (uCal i)
        (fHat (xCal i) (uCal i) + (toLp 2 ![1] : StateVec 1))))
      ((Measure.dirac ()).map (fun ω ↦ ellipsoidalScore 1 fHat z v (fStep ω z v))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [heq i, ProbabilityTheory.probTvDist_self, mul_zero]
  rw [hsum]; ring

/-- **Probabilistic Counterexample 1 (Formalization Note — Concatenated Tightening Discrepancy)**:
on `Ω = Unit` with `P = Measure.dirac ()`, $n = 20$ calibration points, $\rho = 1$,
$\alpha_k = 1 / 20$, and $\hat\varepsilon_k = 0$, every hypothesis of
`rollout_constraint_prob_ltv_separable` holds except separability ($g(x, u) = x_0 + u_0$), giving
$1 - \sum_k \sigma_k = 9 / 10 > 0$, yet the realized trajectory violates `feasibleSet g b` with
probability $1$ ($P_{\mathbb{R}} = 0 < 9 / 10$). -/
theorem probabilistic_counterexample_concatenated_tightening :
    let P : Measure Unit := Measure.dirac ()
    let e1 : StateVec 1 := toLp 2 ![1]
    let fHat : StateVec 1 → ControlVec 1 → StateVec 1 := fun x u ↦ x + u
    let fStep : Fin 2 → Unit → StateVec 1 → ControlVec 1 → StateVec 1 := fun _ _ x u ↦ x + u + e1
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let covSeq : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let hS : ∀ k : Fin 2, (covSeq k).PosDef := fun _ ↦ Matrix.PosDef.one
    let xCal : Fin 20 → StateVec 1 := fun i ↦ toLp 2 ![(i : ℝ) + 1]
    let uCal : Fin 20 → ControlVec 1 := 0
    let yCal : Fin 20 → Unit → StateVec 1 := fun i _ ↦ fHat (xCal i) (uCal i) + e1
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 20; let εHat : Fin 2 → ℝ := 0
    let x₀ : StateVec 1 := 0; let z : Fin 2 → StateVec 1 := 0; let v : Fin 2 → ControlVec 1 := 0
    let VCal := calibScaleSeq 1 α hS fHat xCal uCal yCal z v
    let Φu : Unit → Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ k j ↦ if k = 1 ∧ j = 0 then 1 else 0
    let Φx : Unit → Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun ω ↦ slsPropagatedStateMap A B (VCal ω) (Φu ω)
    let g : Fin 1 → StateVec 1 → ControlVec 1 → ℝ := fun _ x u ↦ x 0 + u 0
    let b : Fin 1 → ℝ := fun _ ↦ -√2; let gLin : Fin 1 → StateVec 1 → ControlVec 1 → ℝ := 0
    let gx : Fin 1 → Fin 2 → StateVec 1 := fun _ _ ↦ e1
    let gu : Fin 1 → Fin 2 → ControlVec 1 := fun _ _ ↦ e1
    let R_k : Fin 2 → Set (JointVec 1 1) := fun k ↦ slsJointTube z v (Φx ()) (Φu ()) k
    IsProbabilityMeasure P ∧
      (∀ k, 1 - α k ≤ ∑ i : Fin 20, calibNormWeight 1 xCal uCal (z k) (v k) i) ∧
      (∀ j x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0) ∧
      IsNominalTrajectory fHat x₀ z v ∧
      (∀ ω, SatisfiesSLSAffine A B (VCal ω) (Φx ω) (Φu ω)) ∧
      (∀ ω, SatisfiesConcatTightening g b gx gu gLin z v (Φx ω) (Φu ω)) ∧
      (∀ i k x u, g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤
        gLin i (z k) (v k)) ∧
      (∀ k, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ Unit → ℝ)
        (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
        (rolloutStepScore (covSeq k) fStep fHat A B VCal x₀ z v Φu k)) P) ∧
      1 - ∑ k : Fin 2, stepTotalMiscoverage P 1 (α k) (εHat k) (covSeq k) (fStep k) fHat
          xCal uCal yCal (z k) (v k) (R_k k) = 9 / 10 ∧
      P.real (⋂ k : Fin 2, {ω | (closedLoopState (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v
          (Φu ω) k, closedLoopControl (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v (Φu ω) k) ∈
        feasibleSet g b}) = 0 := by
  intro P e1 fHat fStep A B covSeq hS xCal uCal yCal α εHat x₀ z v VCal Φu Φx g b gLin gx gu R_k
  obtain ⟨hNom, _, hConcat0, hLin0, _, hNotFeas⟩ :=
    counterexample_concatenated_constraint_tightening
  have hV_eq : ∀ ω : Unit, VCal ω =
      fun _ ↦ errorScaleMatrix (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) 1 := by
    intro ⟨⟩; ext k i j
    have hq := calibThresholdReal_unit_dirac_fin20 fHat xCal uCal (z k) (v k)
    dsimp only [VCal, calibScaleSeq_def, α, covSeq, yCal, e1]; rw [hq]
  have hΦx_eq : ∀ ω : Unit, Φx ω = slsPropagatedStateMap A B
      (fun _ ↦ errorScaleMatrix (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) 1)
      (Φu ()) := fun ⟨⟩ ↦ by dsimp only [Φx]; rw [hV_eq]
  refine ⟨inferInstance, fun k ↦ by rw [sum_calibNormWeight_one_fin20]; norm_num [α],
    fun j x u ↦ by simp only [dynamicsLinRemainder_def, fHat, A, B, Matrix.toLpLin_one,
      LinearMap.id_apply]; abel, hNom,
    fun ω ↦ satisfiesSLSAffine_slsPropagatedStateMap A B (VCal ω) (Φu ω),
    fun ⟨⟩ ↦ by rw [hΦx_eq]; exact hConcat0, hLin0, fun _ ↦ iIndepFun_dirac_unit _, ?_, ?_⟩
  · have hσ : ∀ k : Fin 2, stepTotalMiscoverage P 1 (α k) (εHat k) (covSeq k) (fStep k) fHat
        xCal uCal yCal (z k) (v k) (R_k k) = 1 / 20 := fun k ↦
      stepTotalMiscoverage_unit_dirac_fin20 (fStep k) fHat xCal uCal (z k) (v k) (R_k k) rfl
    simp only [hσ, Fin.sum_univ_two]; norm_num
  · have hemp : (⋂ k : Fin 2, {ω : Unit | (closedLoopState (fun j ↦ fStep j ω) fHat A B (VCal ω)
        x₀ z v (Φu ω) k, closedLoopControl (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v (Φu ω) k) ∈
        feasibleSet g b}) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨⟩ hmem
      have h1 : (closedLoopState (fun j ↦ fStep j ()) fHat A B (VCal ()) x₀ z v (Φu ()) 1,
          closedLoopControl (fun j ↦ fStep j ()) fHat A B (VCal ()) x₀ z v (Φu ()) 1) ∈
          feasibleSet g b := Set.mem_iInter.mp hmem 1
      rw [hV_eq ()] at h1; exact hNotFeas h1
    rw [hemp, measureReal_empty]

/-- **Probabilistic Counterexample 2 (Formalization Note — Nonlinear Remainder Discrepancy)**: on
`Ω = Unit` with `P = Measure.dirac ()`, $n = 20$ calibration points, $\rho = 1$,
$\alpha_k = 1 / 20$, $\hat\varepsilon_k = 0$, quadratic $\hat f(x, u) = x_0^2$, and pure-state
constraint $x_0 - 3 / 2 \le 0$ ($g_u = 0$), both `SatisfiesConcatTightening` and
`SatisfiesSummedTightening` hold with $1 - \sum_k \sigma_k = 17 / 20 > 0$, yet uninflated
$V_k = q_k L_k$ violates `feasibleSet g b` at step $2$ with probability $1$
($P_{\mathbb{R}} = 0 < 17 / 20$). -/
theorem probabilistic_counterexample_nonlinear_remainder :
    let P : Measure Unit := Measure.dirac ()
    let e1 : StateVec 1 := toLp 2 ![1]
    let fHat : StateVec 1 → ControlVec 1 → StateVec 1 := fun x _ ↦ toLp 2 ![(x 0) ^ 2]
    let fStep : Fin 3 → Unit → StateVec 1 → ControlVec 1 → StateVec 1 := fun _ _ x u ↦ fHat x u + e1
    let A : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let covSeq : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let hS : ∀ k : Fin 3, (covSeq k).PosDef := fun _ ↦ Matrix.PosDef.one
    let xCal : Fin 20 → StateVec 1 := fun i ↦ toLp 2 ![(i : ℝ) + 1]
    let uCal : Fin 20 → ControlVec 1 := 0
    let yCal : Fin 20 → Unit → StateVec 1 := fun i _ ↦ fHat (xCal i) (uCal i) + e1
    let α : Fin 3 → ℝ := fun _ ↦ 1 / 20; let εHat : Fin 3 → ℝ := 0
    let x₀ : StateVec 1 := 0; let z : Fin 3 → StateVec 1 := 0; let v : Fin 3 → ControlVec 1 := 0
    let VCal := calibScaleSeq 1 α hS fHat xCal uCal yCal z v
    let Φu : Unit → Fin 3 → Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let Φx : Unit → Fin 3 → Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun ω ↦ slsPropagatedStateMap A B (VCal ω) (Φu ω)
    let g : Fin 1 → StateVec 1 → ControlVec 1 → ℝ := fun _ x _ ↦ x 0
    let b : Fin 1 → ℝ := fun _ ↦ -3 / 2; let gLin : Fin 1 → StateVec 1 → ControlVec 1 → ℝ := 0
    let gx : Fin 1 → Fin 3 → StateVec 1 := fun _ _ ↦ e1; let gu : Fin 1 → Fin 3 → ControlVec 1 := 0
    let R_k : Fin 3 → Set (JointVec 1 1) := fun k ↦ slsJointTube z v (Φx ()) (Φu ()) k
    IsProbabilityMeasure P ∧ HasDerivAt (fun r : ℝ ↦ r ^ 2) 0 0 ∧
      (∀ k, 1 - α k ≤ ∑ i : Fin 20, calibNormWeight 1 xCal uCal (z k) (v k) i) ∧
      IsNominalTrajectory fHat x₀ z v ∧
      (∀ ω, SatisfiesSLSAffine A B (VCal ω) (Φx ω) (Φu ω)) ∧
      (∀ ω, SatisfiesConcatTightening g b gx gu gLin z v (Φx ω) (Φu ω)) ∧
      (∀ ω, SatisfiesSummedTightening g b gx gu gLin z v (Φx ω) (Φu ω)) ∧
      (∀ i k x u, g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤
        gLin i (z k) (v k)) ∧
      (∀ k, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ Unit → ℝ)
        (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
        (rolloutStepScore (covSeq k) fStep fHat A B VCal x₀ z v Φu k)) P) ∧
      1 - ∑ k : Fin 3, stepTotalMiscoverage P 1 (α k) (εHat k) (covSeq k) (fStep k) fHat
          xCal uCal yCal (z k) (v k) (R_k k) = 17 / 20 ∧
      P.real (⋂ k : Fin 3, {ω | (closedLoopState (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v
          (Φu ω) k, closedLoopControl (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v (Φu ω) k) ∈
        feasibleSet g b}) = 0 := by
  intro P e1 fHat fStep A B covSeq hS xCal uCal yCal α εHat x₀ z v VCal Φu Φx g b gLin gx gu R_k
  obtain ⟨hDeriv, hNom, _, hConcat0, hSum0, hLin0, _, hNotFeas⟩ :=
    counterexample_uninflated_nonlinear_dynamics_remainder
  have hV_eq : ∀ ω : Unit, VCal ω =
      fun _ ↦ errorScaleMatrix (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) 1 := by
    intro ⟨⟩; ext k i j
    have hq := calibThresholdReal_unit_dirac_fin20 fHat xCal uCal (z k) (v k)
    dsimp only [VCal, calibScaleSeq_def, α, covSeq, yCal, e1]; rw [hq]
  have hΦx_eq : ∀ ω : Unit, Φx ω = slsPropagatedStateMap A B
      (fun _ ↦ errorScaleMatrix (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) 1) 0 :=
    fun ⟨⟩ ↦ by dsimp only [Φx, Φu, Pi.zero_apply]; rw [hV_eq]
  refine ⟨inferInstance, hDeriv, fun k ↦ by rw [sum_calibNormWeight_one_fin20]; norm_num [α], hNom,
    fun ω ↦ satisfiesSLSAffine_slsPropagatedStateMap A B (VCal ω) (Φu ω),
    fun ⟨⟩ ↦ by rw [hΦx_eq]; exact hConcat0, fun ⟨⟩ ↦ by rw [hΦx_eq]; exact hSum0,
    hLin0, fun _ ↦ iIndepFun_dirac_unit _, ?_, ?_⟩
  · have hσ : ∀ k : Fin 3, stepTotalMiscoverage P 1 (α k) (εHat k) (covSeq k) (fStep k) fHat
        xCal uCal yCal (z k) (v k) (R_k k) = 1 / 20 := fun k ↦
      stepTotalMiscoverage_unit_dirac_fin20 (fStep k) fHat xCal uCal (z k) (v k) (R_k k) rfl
    simp only [hσ, Fin.sum_univ_three]; norm_num
  · have hemp : (⋂ k : Fin 3, {ω : Unit | (closedLoopState (fun j ↦ fStep j ω) fHat A B (VCal ω)
        x₀ z v (Φu ω) k, closedLoopControl (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v (Φu ω) k) ∈
        feasibleSet g b}) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨⟩ hmem
      have h2 : (closedLoopState (fun j ↦ fStep j ()) fHat A B (VCal ()) x₀ z v (Φu ()) 2,
          closedLoopControl (fun j ↦ fStep j ()) fHat A B (VCal ()) x₀ z v (Φu ()) 2) ∈
          feasibleSet g b := Set.mem_iInter.mp hmem 2
      rw [hV_eq ()] at h2; exact hNotFeas h2
    rw [hemp, measureReal_empty]

/-! ### 2. Shared 4D/2D non-Dirac product-measure building blocks -/

private def witnessLowerChol4 : TauCeti.PosDiagLowerTriangular 4 :=
  ⟨fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0,
    fun i j hij ↦ by
      have hne : i ≠ j := ne_of_lt hij
      have h10 : ¬ (i = 1 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; exact absurd hij (by decide)
      simp [hne, h10],
    fun _ ↦ by simp⟩

private def witnessUnitE3 : StateVec 4 := toLp 2 ![0, 0, 0, 1]

private lemma norm_witnessUnitE3 : ‖witnessUnitE3‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]; simp [witnessUnitE3, Fin.sum_univ_four]

private lemma lowerChol4_apply_e3 :
    witnessLowerChol4.1.toEuclideanLin witnessUnitE3 = witnessUnitE3 := by
  rw [Matrix.toLpLin_apply]
  ext i; fin_cases i <;>
    simp [witnessLowerChol4, witnessUnitE3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma lowerChol4_transpose_apply_e3 :
    witnessLowerChol4.1ᵀ.toEuclideanLin witnessUnitE3 = witnessUnitE3 := by
  rw [Matrix.toLpLin_apply]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, witnessUnitE3] <;>
    simp [witnessLowerChol4]

private def coinFlipAmplitude (b : Bool) : ℝ := if b then 1 / 5 else 1 / 10

private lemma coinFlipAmplitude_bounds (b : Bool) :
    1 / 10 ≤ coinFlipAmplitude b ∧ coinFlipAmplitude b ≤ 1 / 5 := by
  cases b <;> norm_num [coinFlipAmplitude]

private def witnessCoordIdx (k : Fin 3) : Fin 5 → Fin 7 :=
  Fin.lastCases ⟨k.1 + 4, by omega⟩ (fun i : Fin 4 ↦ ⟨i.1, by omega⟩)

private lemma witnessCoordIdx_injective (k : Fin 3) : Function.Injective (witnessCoordIdx k) := by
  refine Fin.lastCases (Fin.lastCases (fun _ ↦ rfl) fun j h ↦ ?_) fun i ↦
    Fin.lastCases (fun h ↦ ?_) fun j h ↦ ?_
  · simp only [witnessCoordIdx, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.ext_iff] at h; omega
  · simp only [witnessCoordIdx, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.ext_iff] at h; omega
  · simp only [witnessCoordIdx, Fin.lastCases_castSucc, Fin.ext_iff] at h
    exact congrArg Fin.castSucc (Fin.ext h)

private def witnessBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_witnessBoolMeasure : IsProbabilityMeasure witnessBoolMeasure :=
  ⟨by
    simp only [witnessBoolMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩

private def witnessProb : Measure (Fin 7 → Bool) :=
  Measure.pi fun _ : Fin 7 ↦ witnessBoolMeasure

private lemma isProbabilityMeasure_witnessProb : IsProbabilityMeasure witnessProb := by
  have : IsProbabilityMeasure witnessBoolMeasure := isProbabilityMeasure_witnessBoolMeasure
  exact Measure.pi.instIsProbabilityMeasure _

private def witnessCov : Matrix (Fin 4) (Fin 4) ℝ :=
  (TauCeti.choleskyReconstruction witnessLowerChol4).1.1

private lemma witnessCov_posDef : witnessCov.PosDef :=
  (TauCeti.choleskyReconstruction witnessLowerChol4).2

private lemma choleskyFactorOfPosDef_witnessCov :
    choleskyFactorOfPosDef witnessCov_posDef = witnessLowerChol4.1 := by
  have hrec : (⟨⟨witnessCov, Matrix.isHermitian_iff_isSelfAdjoint.mp
      witnessCov_posDef.isHermitian⟩, witnessCov_posDef⟩ : TauCeti.PosDefMatrix 4) =
      TauCeti.choleskyReconstruction witnessLowerChol4 := by ext i j; rfl
  rw [choleskyFactorOfPosDef_def, hrec, TauCeti.cholesky_choleskyReconstruction]

private lemma witnessCov_01_ne_zero : witnessCov 0 1 ≠ 0 := by
  have hval : witnessCov 0 1 = 1 := by
    change (TauCeti.choleskyReconstruction witnessLowerChol4).1.1 0 1 = 1
    rw [TauCeti.choleskyReconstruction_coe, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply]
    simp [witnessLowerChol4]
  rw [hval]; exact one_ne_zero

private def witnessXCal : Fin 4 → StateVec 4 :=
  fun i ↦ (((i : ℕ) + 1 : ℝ) / 100) • witnessUnitE3

private lemma witness_ellipsoidalScore_eq (fHat : StateVec 4 → ControlVec 2 → StateVec 4)
    (x : StateVec 4) (u : ControlVec 2) (s : Bool) :
    ellipsoidalScore witnessCov fHat x u (fHat x u + coinFlipAmplitude s • witnessUnitE3) =
      coinFlipAmplitude s := by
  have hamp_nn : 0 ≤ coinFlipAmplitude s := by linarith [(coinFlipAmplitude_bounds s).1]
  rw [ellipsoidalScore_eq_mahalanobisDist_zero, add_sub_cancel_left]
  have hlin : coinFlipAmplitude s • witnessUnitE3 =
      (choleskyFactorOfPosDef witnessCov_posDef).toEuclideanLin
        (coinFlipAmplitude s • witnessUnitE3) := by
    rw [choleskyFactorOfPosDef_witnessCov, map_smul, lowerChol4_apply_e3]
  rw [hlin, mahalanobisDist_choleskyFactorOfPosDef witnessCov_posDef, norm_smul, norm_witnessUnitE3,
    mul_one, Real.norm_eq_abs, abs_of_nonneg hamp_nn]

private lemma witness_jointDist_zero (i : Fin 4) :
    jointDist (0 : StateVec 4) (0 : ControlVec 2) (witnessXCal i) 0 =
      ((i : ℕ) + 1 : ℝ) / 100 := by
  have hc : 0 ≤ ((i : ℕ) + 1 : ℝ) / 100 := by positivity
  rw [jointDist_eq_sqrt]; dsimp only [witnessXCal]
  rw [zero_sub, sub_zero, norm_neg, norm_smul, norm_witnessUnitE3, mul_one, norm_zero,
    Real.norm_eq_abs, abs_of_nonneg hc]
  simp [Real.sqrt_sq hc]

private lemma witness_cal_mass :
    (1 : ℝ) - 1 / 4 ≤ ∑ i : Fin 4,
      calibNormWeight (97 / 100) witnessXCal 0 (0 : StateVec 4) (0 : ControlVec 2) i := by
  let W := ∑ j : Fin 4, rhoWeight (97 / 100) (0 : StateVec 4) (0 : ControlVec 2) (witnessXCal j) 0
  have hW_ge : 97 / 25 ≤ W := by
    have hterm : ∀ j : Fin 4,
        97 / 100 ≤ rhoWeight (97 / 100) (0 : StateVec 4) (0 : ControlVec 2) (witnessXCal j) 0 :=
      fun j ↦ by
        rw [rhoWeight_def, witness_jointDist_zero j]
        have hj_le : ((j : ℕ) + 1 : ℝ) / 100 ≤ 1 := by fin_cases j <;> norm_num
        exact (Real.rpow_one (97 / 100 : ℝ)).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hj_le)
    have hsum4 : (∑ _ : Fin 4, (97 / 100 : ℝ)) ≤ W := Finset.sum_le_sum fun j _ ↦ hterm j
    norm_num at hsum4; exact hsum4
  have hsum_eq : ∑ i : Fin 4,
      calibNormWeight (97 / 100) witnessXCal 0 (0 : StateVec 4) (0 : ControlVec 2) i =
      W / (1 + W) := by
    simp only [calibNormWeight_eq_div, ← Finset.sum_div, W, Pi.zero_apply]
  rw [hsum_eq, le_div_iff₀ (by linarith)]; linarith

private lemma witness_calibThresholdReal_bounds (fHat : StateVec 4 → ControlVec 2 → StateVec 4)
    (ω : Fin 7 → Bool) :
    1 / 10 ≤ calibThresholdReal (97 / 100) (1 / 4) witnessCov fHat witnessXCal 0
        (fun i ↦ fHat (witnessXCal i) 0 + coinFlipAmplitude (ω ⟨i.1, by omega⟩) • witnessUnitE3)
        0 0 ∧
      calibThresholdReal (97 / 100) (1 / 4) witnessCov fHat witnessXCal 0
        (fun i ↦ fHat (witnessXCal i) 0 + coinFlipAmplitude (ω ⟨i.1, by omega⟩) • witnessUnitE3)
        0 0 ≤ 1 / 5 := by
  have hw := calibNormWeight_nonneg (ρ := (97 / 100 : ℝ)) witnessXCal 0
    (0 : StateVec 4) (0 : ControlVec 2) (by norm_num)
  have hs_eq : (fun i : Fin 4 ↦ ellipsoidalScore witnessCov fHat (witnessXCal i) 0
      (fHat (witnessXCal i) 0 + coinFlipAmplitude (ω ⟨i.1, by omega⟩) • witnessUnitE3)) =
      fun i ↦ coinFlipAmplitude (ω ⟨i.1, by omega⟩) :=
    funext fun i ↦ witness_ellipsoidalScore_eq fHat (witnessXCal i) 0 _
  rw [calibThresholdReal_def]
  simp only [Pi.zero_apply]
  rw [hs_eq]
  let q := Statistics.weightedConformalQuantileReal
    (calibNormWeight (97 / 100) witnessXCal 0 (0 : StateVec 4) (0 : ControlVec 2))
    (calibTestWeight (97 / 100) witnessXCal 0 (0 : StateVec 4) (0 : ControlVec 2))
    (fun i : Fin 4 ↦ coinFlipAmplitude (ω ⟨i.1, by omega⟩)) (1 - 1 / 4)
  change 1 / 10 ≤ q ∧ q ≤ 1 / 5
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hle := (Statistics.weightedConformalQuantileReal_le_iff hw _ _ (x := q)
      (by norm_num) witness_cal_mass).mp le_rfl
    have hemp : Finset.univ.filter
        (fun i : Fin 4 ↦ coinFlipAmplitude (ω ⟨i.1, by omega⟩) ≤ q) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
        linarith [(coinFlipAmplitude_bounds (ω ⟨i.1, by omega⟩)).1, not_le.mp hlt]
    rw [hemp, Finset.sum_empty] at hle; linarith
  · rw [Statistics.weightedConformalQuantileReal_le_iff hw _ _ (by norm_num) witness_cal_mass,
      Finset.filter_eq_self.mpr fun i _ ↦ (coinFlipAmplitude_bounds (ω ⟨i.1, by omega⟩)).2]
    exact witness_cal_mass

private lemma witness_iIndepFun_coins :
    ProbabilityTheory.iIndepFun
      (fun (m : Fin 7) (ω : Fin 7 → Bool) ↦ coinFlipAmplitude (ω m)) witnessProb := by
  have : IsProbabilityMeasure witnessBoolMeasure := isProbabilityMeasure_witnessBoolMeasure
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_finite _).aemeasurable

private lemma witness_map_coin (m : Fin 7) :
    witnessProb.map (fun ω : Fin 7 → Bool ↦ coinFlipAmplitude (ω m)) =
      witnessBoolMeasure.map coinFlipAmplitude := by
  have : IsProbabilityMeasure witnessBoolMeasure := isProbabilityMeasure_witnessBoolMeasure
  have heval : Measurable (Function.eval m : (Fin 7 → Bool) → Bool) := measurable_pi_apply m
  rw [← (MeasureTheory.measurePreserving_eval (fun _ : Fin 7 ↦ witnessBoolMeasure) m).map_eq,
    Measure.map_map (measurable_of_finite _) heval]
  rfl

private lemma witness_yCal_nonconst (fHat : StateVec 4 → ControlVec 2 → StateVec 4) :
    ∃ ω₁ ω₂ : Fin 7 → Bool,
      fHat (witnessXCal 0) 0 + coinFlipAmplitude (ω₁ 0) • witnessUnitE3 ≠
        fHat (witnessXCal 0) 0 + coinFlipAmplitude (ω₂ 0) • witnessUnitE3 := by
  refine ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ ?_⟩
  have h3 := congrArg (fun w : StateVec 4 ↦ (w - fHat (witnessXCal 0) 0) 3) h
  simp [coinFlipAmplitude, witnessUnitE3] at h3

private lemma witness_yCal_prob_half (fHat : StateVec 4 → ControlVec 2 → StateVec 4) :
    witnessProb.real {ω : Fin 7 → Bool |
      fHat (witnessXCal 0) 0 + coinFlipAmplitude (ω 0) • witnessUnitE3 =
        fHat (witnessXCal 0) 0 + coinFlipAmplitude false • witnessUnitE3} = 1 / 2 := by
  have : IsProbabilityMeasure witnessBoolMeasure := isProbabilityMeasure_witnessBoolMeasure
  have hev : {ω : Fin 7 → Bool |
      fHat (witnessXCal 0) 0 + coinFlipAmplitude (ω 0) • witnessUnitE3 =
        fHat (witnessXCal 0) 0 + coinFlipAmplitude false • witnessUnitE3} =
      (fun ω : Fin 7 → Bool ↦ ω 0) ⁻¹' {false} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra hne
    have ht : ω 0 = true := Bool.eq_true_of_not_eq_false hne
    have h3 := congrArg (fun w : StateVec 4 ↦ (w - fHat (witnessXCal 0) 0) 3) h
    simp [ht, coinFlipAmplitude, witnessUnitE3] at h3
  rw [hev, measureReal_def, witnessProb, ← Measure.map_apply (measurable_pi_apply 0)
    (MeasurableSet.singleton false),
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 7 ↦ witnessBoolMeasure) 0).map_eq]
  simp [witnessBoolMeasure]

/-! ### 3. 4D/2D non-Dirac joint non-vacuity witness for single-solve rollout safety -/

/-- **Concrete 4D Intended-Domain Joint Non-Vacuity Theorem (Single-Solve Rollout Safety)**: on
`Ω = Fin 7 → Bool` with the 7-coin uniform Bernoulli product measure `P`, constructs a
non-degenerate 4D state / 2D control (`nx = 4`, `nu = 2`, `T = 3`, `n = 4` calibration points)
CP-SLS-MPC instance with non-diagonal positive-definite covariance `S` (`S 0 1 ≠ 0`),
$\rho = 97 / 100 \in (0, 1)$, non-constant random calibration outcomes
(`P.real {ω | yCal 0 ω = yCal 0 (fun _ ↦ false)} = 1 / 2`), strictly increasing calibration
distances, nonzero factorized gain `Lu 1 0 ≠ 0`, and coupled constraint
`gx 0 1 ≠ 0 ∧ gu 0 1 ≠ 0`, simultaneously inhabiting the coverage-gap, tube, trajectory, and
closed-loop rollout safety hypotheses with $1 - \sum_{k=0}^2 \sigma_k = 1 / 4 > 0$ and
$1 / 4 \le P_{\mathbb{R}}(\bigcap_{k=0}^2 \{(x_k, u_k) \in \mathcal{F}\})$. -/
theorem exists_4d_cpsls_joint_witness :
    ∃ (P : Measure (Fin 7 → Bool)) (_ : IsProbabilityMeasure P)
      (S : Matrix (Fin 4) (Fin 4) ℝ) (hS : S.PosDef)
      (fStep : Fin 3 → (Fin 7 → Bool) → StateVec 4 → ControlVec 2 → StateVec 4)
      (fHat : StateVec 4 → ControlVec 2 → StateVec 4)
      (A : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ)
      (xCal : Fin 4 → StateVec 4) (uCal : Fin 4 → ControlVec 2)
      (yCal : Fin 4 → (Fin 7 → Bool) → StateVec 4) (x₀ : StateVec 4)
      (z : Fin 3 → StateVec 4) (v : Fin 3 → ControlVec 2)
      (Lu : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 4) ℝ)
      (Φx : (Fin 7 → Bool) → Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
      (Φu : (Fin 7 → Bool) → Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 4) ℝ)
      (g : Fin 1 → StateVec 4 → ControlVec 2 → ℝ) (b : Fin 1 → ℝ)
      (gx : Fin 1 → Fin 3 → StateVec 4) (gu : Fin 1 → Fin 3 → ControlVec 2)
      (gLin : Fin 1 → StateVec 4 → ControlVec 2 → ℝ) (R_k : Fin 3 → Set (JointVec 4 2)),
      let ρ : ℝ := 97 / 100; let α : Fin 3 → ℝ := fun _ ↦ 1 / 4; let εHat : Fin 3 → ℝ := 0
      let covSeq : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ S
      let VCal := calibScaleSeq ρ α (fun _ ↦ hS) fHat xCal uCal yCal z v
      let d : Fin 4 → ℝ := fun i ↦ jointDist (z 0) (v 0) (xCal i) (uCal i)
      S 0 1 ≠ 0 ∧ 0 < d 0 ∧ StrictMono d ∧ (∃ ω₁ ω₂, yCal 0 ω₁ ≠ yCal 0 ω₂) ∧
        P.real {ω | yCal 0 ω = yCal 0 (fun _ ↦ false)} = 1 / 2 ∧
        Lu 1 0 ≠ 0 ∧ (∀ ω k j, Φu ω k j = Lu k j * VCal ω j) ∧ gx 0 1 ≠ 0 ∧ gu 0 1 ≠ 0 ∧
        (∀ k : Fin 3, calibCoverageGap P (calibNormWeight ρ xCal uCal (z k) (v k))
            (calibAndTestScores S fHat xCal uCal yCal (z k) (v k)
              (fun ω ↦ fStep k ω (z k) (v k))) ≤
          interpretableCoverageGapBound ρ 1 (d 0) (minAdjDiff d) (maxAdjDiff d)) ∧
        (∀ k, 1 - α k ≤ ∑ i : Fin 4, calibNormWeight ρ xCal uCal (z k) (v k) i) ∧
        (∀ j x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0) ∧
        IsNominalTrajectory fHat x₀ z v ∧
        (∀ ω, SatisfiesSLSAffine A B (VCal ω) (Φx ω) (Φu ω)) ∧
        (∀ ω, SatisfiesSummedTightening g b gx gu gLin z v (Φx ω) (Φu ω)) ∧
        (∀ ω i k, ∀ x ∈ slsStateTube z (Φx ω) k, ∀ u ∈ slsControlTube v (Φu ω) k,
          g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤
            gLin i (z k) (v k)) ∧
        (∀ k ω, toJointVec
            (closedLoopState (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v (Φu ω) k)
            (closedLoopControl (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v (Φu ω) k) ∈ R_k k) ∧
        (∀ k, toJointVec (z k) (v k) ∈ R_k k) ∧ (∀ k, Bornology.IsBounded (R_k k)) ∧
        (∀ k, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ (Fin 7 → Bool) → ℝ)
          (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
          (rolloutStepScore (covSeq k) fStep fHat A B VCal x₀ z v Φu k)) P) ∧
        1 - ∑ k : Fin 3, stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
            xCal uCal yCal (z k) (v k) (R_k k) = 1 / 4 ∧
        0 < 1 - ∑ k : Fin 3, stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
            xCal uCal yCal (z k) (v k) (R_k k) ∧
        1 / 4 ≤ P.real (⋂ k : Fin 3, {ω | (closedLoopState (fun j ↦ fStep j ω) fHat A B (VCal ω)
            x₀ z v (Φu ω) k, closedLoopControl (fun j ↦ fStep j ω) fHat A B (VCal ω) x₀ z v
            (Φu ω) k) ∈ feasibleSet g b}) := by
  let P : Measure (Fin 7 → Bool) := witnessProb
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_witnessProb
  let S : Matrix (Fin 4) (Fin 4) ℝ := witnessCov
  have hS : S.PosDef := witnessCov_posDef
  let A₀ : Matrix (Fin 4) (Fin 4) ℝ := 1
  let B₀ : Matrix (Fin 4) (Fin 2) ℝ := fun i l ↦ if i = 0 ∧ l = 0 then 1 else 0
  let A : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ A₀
  let B : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ B₀
  let fHat : StateVec 4 → ControlVec 2 → StateVec 4 :=
    fun x u ↦ A₀.toEuclideanLin x + B₀.toEuclideanLin u
  let fStep : Fin 3 → (Fin 7 → Bool) → StateVec 4 → ControlVec 2 → StateVec 4 :=
    fun k ω x u ↦ fHat x u + coinFlipAmplitude (ω ⟨k.1 + 4, by omega⟩) • witnessUnitE3
  let xCal : Fin 4 → StateVec 4 := witnessXCal
  let uCal : Fin 4 → ControlVec 2 := 0
  let yCal : Fin 4 → (Fin 7 → Bool) → StateVec 4 :=
    fun i ω ↦ fHat (xCal i) (uCal i) + coinFlipAmplitude (ω ⟨i.1, by omega⟩) • witnessUnitE3
  let x₀ : StateVec 4 := 0; let z : Fin 3 → StateVec 4 := 0; let v : Fin 3 → ControlVec 2 := 0
  let ρ : ℝ := 97 / 100; let α : Fin 3 → ℝ := fun _ ↦ 1 / 4; let εHat : Fin 3 → ℝ := 0
  let VCal := calibScaleSeq ρ α (fun _ ↦ hS) fHat xCal uCal yCal z v
  let K₀ : Matrix (Fin 2) (Fin 4) ℝ := fun l m ↦ if l = 0 ∧ m = 3 then -1 else 0
  let Lu : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 4) ℝ := fun k j ↦ if k = 1 ∧ j = 0 then K₀ else 0
  let Φu : (Fin 7 → Bool) → Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 4) ℝ :=
    fun ω k j ↦ Lu k j * VCal ω j
  let Φx : (Fin 7 → Bool) → Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun ω ↦ slsPropagatedStateMap A B (VCal ω) (Φu ω)
  let gxVec : StateVec 4 := toLp 2 ![1, 0, 0, 0]; let guVec : ControlVec 2 := toLp 2 ![1, 0]
  let g : Fin 1 → StateVec 4 → ControlVec 2 → ℝ := fun _ x u ↦ ⟪gxVec, x⟫_ℝ + ⟪guVec, u⟫_ℝ
  let b : Fin 1 → ℝ := fun _ ↦ -10; let gLin : Fin 1 → StateVec 4 → ControlVec 2 → ℝ := 0
  let gx : Fin 1 → Fin 3 → StateVec 4 := fun _ _ ↦ gxVec
  let gu : Fin 1 → Fin 3 → ControlVec 2 := fun _ _ ↦ guVec
  let VMax : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ errorScaleMatrix hS (1 / 5)
  let ΦuMax : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 4) ℝ := fun k j ↦ Lu k j * VMax j
  let ΦxMax : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := slsPropagatedStateMap A B VMax ΦuMax
  let R_k : Fin 3 → Set (JointVec 4 2) := fun k ↦ slsJointTube z v ΦxMax ΦuMax k
  have hscore_amp : ∀ (x : StateVec 4) (u : ControlVec 2) (s : Bool),
      ellipsoidalScore S fHat x u (fHat x u + coinFlipAmplitude s • witnessUnitE3) =
        coinFlipAmplitude s := witness_ellipsoidalScore_eq fHat
  have hd_eq : ∀ (k : Fin 3) (i : Fin 4),
      jointDist (z k) (v k) (xCal i) (uCal i) = ((i : ℕ) + 1 : ℝ) / 100 :=
    fun _ i ↦ witness_jointDist_zero i
  have hcal_mass : ∀ k : Fin 3, 1 - α k ≤ ∑ i : Fin 4, calibNormWeight ρ xCal uCal (z k) (v k) i :=
    fun _ ↦ witness_cal_mass
  have hq_bounds : ∀ (ω : Fin 7 → Bool) (k : Fin 3),
      1 / 10 ≤ calibThresholdReal ρ (α k) S fHat xCal uCal (fun i ↦ yCal i ω) (z k) (v k) ∧
        calibThresholdReal ρ (α k) S fHat xCal uCal (fun i ↦ yCal i ω) (z k) (v k) ≤ 1 / 5 :=
    fun ω _ ↦ witness_calibThresholdReal_bounds fHat ω
  have hV_unit : ∀ ω (j : Fin 3), IsUnit (VCal ω j).det := fun ω j ↦
    isUnit_det_errorScaleMatrix hS (by linarith [(hq_bounds ω j).1])
  have hVMax_unit : ∀ j : Fin 3, IsUnit (VMax j).det := fun _ ↦
    isUnit_det_errorScaleMatrix hS (by norm_num)
  have hindep_roll : ∀ k : Fin 3, ProbabilityTheory.iIndepFun
      (Fin.snoc (α := fun _ ↦ (Fin 7 → Bool) → ℝ)
        (fun i ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω))
        (rolloutStepScore S fStep fHat A B VCal x₀ z v Φu k)) P := fun k ↦ by
    have heq : Fin.snoc (α := fun _ ↦ (Fin 7 → Bool) → ℝ)
        (fun i ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω))
        (rolloutStepScore S fStep fHat A B VCal x₀ z v Φu k) =
        fun j ω ↦ coinFlipAmplitude (ω (witnessCoordIdx k j)) := by
      ext j ω; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.snoc_last, witnessCoordIdx, Fin.lastCases_last, rolloutStepScore_def]
        exact hscore_amp _ _ _
      · simp only [Fin.snoc_castSucc, witnessCoordIdx, Fin.lastCases_castSucc]
        exact hscore_amp _ _ _
    rw [heq]; exact witness_iIndepFun_coins.precomp (witnessCoordIdx_injective k)
  have hindep_nom : ∀ k : Fin 3, ProbabilityTheory.iIndepFun
      (calibAndTestScores S fHat xCal uCal yCal (z k) (v k)
        (fun ω ↦ fStep k ω (z k) (v k))) P := fun k ↦ by
    have heq : calibAndTestScores S fHat xCal uCal yCal (z k) (v k)
        (fun ω ↦ fStep k ω (z k) (v k)) =
        fun j ω ↦ coinFlipAmplitude (ω (witnessCoordIdx k j)) := by
      ext j ω; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [calibAndTestScores_last, witnessCoordIdx, Fin.lastCases_last]
        exact hscore_amp _ _ _
      · simp only [calibAndTestScores_castSucc, witnessCoordIdx, Fin.lastCases_castSucc]
        exact hscore_amp _ _ _
    rw [heq]; exact witness_iIndepFun_coins.precomp (witnessCoordIdx_injective k)
  have hTight : ∀ ω, SatisfiesSummedTightening g b gx gu gLin z v (Φx ω) (Φu ω) := fun ω ↦ by
    rw [satisfiesSummedTightening_iff]; intro i k
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    let L := witnessLowerChol4.1
    let ΦuU : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 4) ℝ := fun r j ↦ Lu r j * L
    let ΦxU : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := slsPropagatedStateMap A B (fun _ ↦ L) ΦuU
    let qω : Fin 3 → ℝ := fun j ↦
      calibThresholdReal ρ (α j) S fHat xCal uCal (fun m ↦ yCal m ω) (z j) (v j)
    have hV_smul : ∀ j : Fin 3, VCal ω j = qω j • L := fun j ↦ by
      dsimp only [VCal, qω]; rw [calibScaleSeq_def, errorScaleMatrix_def,
        choleskyFactorOfPosDef_witnessCov]
    have hΦu_smul : ∀ r j : Fin 3, Φu ω r j = qω j • ΦuU r j := fun r j ↦ by
      dsimp only [Φu, ΦuU]; rw [hV_smul j, Matrix.mul_smul]
    have hSLS_ω := satisfiesSLSAffine_slsPropagatedStateMap A B (VCal ω) (Φu ω)
    have hSLS_U := satisfiesSLSAffine_slsPropagatedStateMap A B (fun _ ↦ L) ΦuU
    have hU10 : ΦxU 1 0 = L := hSLS_U.1 0 (by decide)
    have hU21 : ΦxU 2 1 = L := hSLS_U.1 1 (by decide)
    have hU20 : ΦxU 2 0 = A 1 * L + B 1 * ΦuU 1 0 := by
      have h20 : ΦxU 2 0 = A 1 * ΦxU 1 0 + B 1 * ΦuU 1 0 := hSLS_U.2 0 1 (by decide) (by decide)
      rw [h20, hU10]
    have hΦx_smul : ∀ r j : Fin 3, j < r → Φx ω r j = qω j • ΦxU r j := by
      intro r j hjr
      rcases (by fin_cases r <;> fin_cases j <;>
          first | exact absurd hjr (by decide) | decide :
          (r = 1 ∧ j = 0) ∨ (r = 2 ∧ j = 0) ∨ (r = 2 ∧ j = 1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hSLS_ω.1 0 (by decide)).trans ((hV_smul 0).trans (congrArg (qω 0 • ·) hU10.symm))
      · have h1 : Φx ω 2 0 = A 1 * Φx ω 1 0 + B 1 * Φu ω 1 0 :=
          hSLS_ω.2 0 1 (by decide) (by decide)
        have h10 : Φx ω 1 0 = qω 0 • L := (hSLS_ω.1 0 (by decide)).trans (hV_smul 0)
        rw [h1, hU20, h10, hΦu_smul 1 0, Matrix.mul_smul, Matrix.mul_smul, smul_add]
      · exact (hSLS_ω.1 1 (by decide)).trans ((hV_smul 1).trans (congrArg (qω 1 • ·) hU21.symm))
    have hKL : K₀ * L = K₀ := by
      ext l m; rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases l <;> fin_cases m <;> simp [K₀, L, witnessLowerChol4]
    have hBK : B₀ * K₀ = Matrix.of fun i m ↦ if i = 0 ∧ m = 3 then (-1 : ℝ) else 0 := by
      ext i m; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases m <;> simp [B₀, K₀]
    have hU_le : ∀ r j : Fin 3, j < r → summedTighteningNorm gxVec guVec (ΦxU r j) (ΦuU r j) ≤ 2 :=
      fun r j hjr ↦ by
      let w : StateVec 4 := ((ΦxU r j)ᵀ).toEuclideanLin gxVec + ((ΦuU r j)ᵀ).toEuclideanLin guVec
      change ‖w‖ ≤ 2
      have hsq : ‖w‖ ^ 2 ≤ 4 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
        dsimp only [w]
        rcases (by fin_cases r <;> fin_cases j <;>
            first | exact absurd hjr (by decide) | decide :
            (r = 1 ∧ j = 0) ∨ (r = 2 ∧ j = 0) ∨ (r = 2 ∧ j = 1)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hu10 : ΦuU 1 0 = K₀ := by dsimp only [ΦuU, Lu]; simp [hKL]
          rw [hU10, hu10]
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Fin.sum_univ_two, Matrix.transpose_apply, WithLp.ofLp_add, Pi.add_apply]
          norm_num [K₀, L, witnessLowerChol4, gxVec, guVec]
        · have hu10 : ΦuU 1 0 = K₀ := by dsimp only [ΦuU, Lu]; simp [hKL]
          have hu20 : ΦuU 2 0 = 0 := by simp [ΦuU, Lu]
          have hx20 : ΦxU 2 0 = L + Matrix.of fun i m ↦ if i = 0 ∧ m = 3 then (-1 : ℝ) else 0 := by
            rw [hU20, hu10]; dsimp only [A, B, A₀]; rw [one_mul, hBK]
          rw [hx20, hu20]
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Fin.sum_univ_two, Matrix.transpose_apply, Matrix.add_apply, Matrix.of_apply,
            Matrix.zero_apply, WithLp.ofLp_add, Pi.add_apply]
          norm_num [L, witnessLowerChol4, gxVec, guVec]
        · have hu21 : ΦuU 2 1 = 0 := by simp [ΦuU, Lu]
          rw [hU21, hu21]
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Fin.sum_univ_two, Matrix.transpose_apply, Matrix.zero_apply, WithLp.ofLp_add,
            Pi.add_apply]
          norm_num [L, witnessLowerChol4, gxVec, guVec]
      nlinarith [norm_nonneg w]
    have hsum_le : ∑ j ∈ Finset.univ.filter (· < k),
        summedTighteningNorm (gx 0 k) (gu 0 k) (Φx ω k j) (Φu ω k j) ≤ 6 / 5 := by
      have hterm : ∀ j ∈ Finset.univ.filter (· < k),
          summedTighteningNorm (gx 0 k) (gu 0 k) (Φx ω k j) (Φu ω k j) ≤ 2 / 5 := fun j hj ↦ by
        have hjk : j < k := (Finset.mem_filter.mp hj).2
        have hq0 : 0 ≤ qω j := by linarith [(hq_bounds ω j).1]
        dsimp only [gx, gu]
        rw [hΦx_smul k j hjk, hΦu_smul k j, summedTighteningNorm_def, Matrix.transpose_smul,
          Matrix.transpose_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
          ← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq0, ← summedTighteningNorm_def]
        nlinarith [(hq_bounds ω j).2, hU_le k j hjk,
          summedTighteningNorm_nonneg gxVec guVec (ΦxU k j) (ΦuU k j)]
      refine (Finset.sum_le_sum hterm).trans ?_
      have hc_real : ((Finset.univ.filter (· < k)).card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      rw [Finset.sum_const, nsmul_eq_mul]; nlinarith
    have hg0 : g 0 (z k) (v k) = 0 := by simp [g, z, v]
    have hgL0 : gLin 0 (z k) (v k) = 0 := rfl
    have hb0 : b 0 = -10 := rfl
    linarith
  have hNom : IsNominalTrajectory fHat x₀ z v :=
    isNominalTrajectory_iff.mpr ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [z, v, fHat]⟩
  have hRem : ∀ j x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u = 0 := fun j x u ↦ by
    simpa using
      dynamicsLinRemainder_affine (c := 0) (fun _ _ ↦ by simp [fHat, A, B]) (z j) (v j) x u
  have hLin : ∀ ω (i : Fin 1) (k : Fin 3), ∀ x ∈ slsStateTube z (Φx ω) k,
      ∀ u ∈ slsControlTube v (Φu ω) k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k) :=
    fun _ i k x _ u _ ↦ by fin_cases i; simp [g, gx, gu, gLin, z, v]
  have hσ_eq : ∀ k : Fin 3, stepTotalMiscoverage P ρ (α k) (εHat k) S (fStep k) fHat
      xCal uCal yCal (z k) (v k) (R_k k) = 1 / 4 := fun k ↦ by
    rw [stepTotalMiscoverage_def, tubePenalty_def]
    have hsum : ∑ i : Fin 4, calibNormWeight ρ xCal uCal (z k) (v k) i *
        ProbabilityTheory.probTvDist
          (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
          (P.map (fun ω ↦ ellipsoidalScore S fHat (z k) (v k) (fStep k ω (z k) (v k)))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)) =
            fun ω ↦ coinFlipAmplitude (ω ⟨i.1, by omega⟩) from funext fun _ ↦ hscore_amp _ _ _,
          show (fun ω ↦ ellipsoidalScore S fHat (z k) (v k) (fStep k ω (z k) (v k))) =
            fun ω ↦ coinFlipAmplitude (ω ⟨k.1 + 4, by omega⟩) from funext fun _ ↦ hscore_amp _ _ _,
          witness_map_coin ⟨i.1, by omega⟩, witness_map_coin ⟨k.1 + 4, by omega⟩,
          ProbabilityTheory.probTvDist_self, mul_zero]
    rw [hsum]; norm_num [α, εHat]
  have htube_tv : ∀ k : Fin 3, ProbabilityTheory.probTvDist
      (P.map (fun ω ↦ ellipsoidalScore S fHat (z k) (v k) (fStep k ω (z k) (v k))))
      (P.map (rolloutStepScore S fStep fHat A B VCal x₀ z v Φu k)) ≤
      εHat k * tubeMaxAxisLength (R_k k) := fun k ↦ by
    rw [show (fun ω ↦ ellipsoidalScore S fHat (z k) (v k) (fStep k ω (z k) (v k))) =
        fun ω ↦ coinFlipAmplitude (ω ⟨k.1 + 4, by omega⟩) from funext fun _ ↦ hscore_amp _ _ _,
      show rolloutStepScore S fStep fHat A B VCal x₀ z v Φu k =
        fun ω ↦ coinFlipAmplitude (ω ⟨k.1 + 4, by omega⟩) from
        funext fun ω ↦ by rw [rolloutStepScore_def]; exact hscore_amp _ _ _,
      ProbabilityTheory.probTvDist_self]
    simp [εHat]
  have hrollout_prob := rollout_constraint_prob_ltv P εHat ⟨by norm_num [ρ], by norm_num [ρ]⟩
    (fun _ ↦ ⟨by norm_num [α], by norm_num [α]⟩) (fun _ ↦ hS) fStep fHat A B xCal uCal yCal
    x₀ z v Φx Φu g b gx gu gLin R_k hcal_mass hRem hNom
    (fun ω ↦ satisfiesSLSAffine_slsPropagatedStateMap A B (VCal ω) (Φu ω)) hTight hLin
    (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ measurable_of_finite _) hindep_roll htube_tv
  have htot_eq : 1 - ∑ k : Fin 3, stepTotalMiscoverage P ρ (α k) (εHat k) S (fStep k) fHat
      xCal uCal yCal (z k) (v k) (R_k k) = 1 / 4 := by
    simp only [hσ_eq, Fin.sum_univ_three]; norm_num
  refine ⟨P, hP_prob, S, hS, fStep, fHat, A, B, xCal, uCal, yCal, x₀, z, v, Lu, Φx, Φu, g, b,
    gx, gu, gLin, R_k, witnessCov_01_ne_zero, by dsimp only; rw [hd_eq 0 0]; norm_num, ?_,
    witness_yCal_nonconst fHat, witness_yCal_prob_half fHat, ?_,
    fun _ _ _ ↦ rfl, ?_, ?_, ?_, hcal_mass, hRem, hNom,
    fun ω ↦ satisfiesSLSAffine_slsPropagatedStateMap A B (VCal ω) (Φu ω), hTight, hLin, ?_,
    fun k ↦ nominal_mem_slsJointTube z v ΦxMax ΦuMax k,
    fun k ↦ isBounded_slsJointTube z v ΦxMax ΦuMax k, hindep_roll, htot_eq,
    by linarith, htot_eq.symm.trans_le hrollout_prob⟩
  · intro i j hij; dsimp only; rw [hd_eq 0 i, hd_eq 0 j]
    have hij_real : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
    linarith
  · intro h0; have hval := congrFun (congrFun h0 0) 3; norm_num [Lu, K₀] at hval
  · intro h0; have hval := congrArg (fun w : StateVec 4 ↦ w 0) h0; norm_num [gx, gxVec] at hval
  · intro h0; have hval := congrArg (fun w : ControlVec 2 ↦ w 0) h0; norm_num [gu, guVec] at hval
  · intro k
    have hd_same : (fun i : Fin 4 ↦ jointDist (z k) (v k) (xCal i) (uCal i)) =
        fun i : Fin 4 ↦ jointDist (z 0) (v 0) (xCal i) (uCal i) := by
      ext i; rw [hd_eq k i, hd_eq 0 i]
    have hd0 : jointDist (z k) (v k) (xCal 0) (uCal 0) =
        jointDist (z 0) (v 0) (xCal 0) (uCal 0) := by
      rw [hd_eq k 0, hd_eq 0 0]
    have hsort_k : StrictMono (fun i : Fin 4 ↦ jointDist (z k) (v k) (xCal i) (uCal i)) := by
      intro i j hij; dsimp only; rw [hd_eq k i, hd_eq k j]
      have hij_real : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
      linarith
    have hcov3 := calibCoverageGap_le_interpretableCoverageGapBound (m := 2) (ρ := ρ) (ε := 1) P
      ⟨by norm_num [ρ], by norm_num [ρ]⟩ zero_le_one xCal uCal (z k) (v k)
      (calibAndTestScores S fHat xCal uCal yCal (z k) (v k) (fun ω ↦ fStep k ω (z k) (v k)))
      (hindep_nom k) (fun _ ↦ measurable_of_finite _)
      (fun i ↦ by
        have h1 : calibAndTestScores S fHat xCal uCal yCal (z k) (v k)
            (fun ω ↦ fStep k ω (z k) (v k)) i.castSucc =
            fun ω ↦ coinFlipAmplitude (ω ⟨i.1, by omega⟩) := by
          ext ω; rw [calibAndTestScores_castSucc]; exact hscore_amp _ _ _
        have h2 : calibAndTestScores S fHat xCal uCal yCal (z k) (v k)
            (fun ω ↦ fStep k ω (z k) (v k)) (Fin.last (2 + 2)) =
            fun ω ↦ coinFlipAmplitude (ω ⟨k.1 + 4, by omega⟩) := by
          ext ω; rw [calibAndTestScores_last]; exact hscore_amp _ _ _
        rw [h1, h2, witness_map_coin ⟨i.1, by omega⟩, witness_map_coin ⟨k.1 + 4, by omega⟩,
          ProbabilityTheory.probTvDist_self, one_mul]
        exact jointDist_nonneg _ _ _ _) hsort_k
    dsimp only; simpa only [hd_same, hd0] using hcov3
  · intro k ω
    obtain ⟨hx_cal, hu_cal⟩ := closedLoop_scale_invariance_of_isUnit (fun j ↦ fStep j ω) fHat
      A B (VCal ω) x₀ z v (Φu ω) Lu (fun _ _ _ _ ↦ rfl) (fun j _ ↦ hV_unit ω j) (k := k)
    obtain ⟨hx_max, hu_max⟩ := closedLoop_scale_invariance_of_isUnit (fun j ↦ fStep j ω) fHat
      A B VMax x₀ z v ΦuMax Lu (fun _ _ _ _ ↦ rfl) (fun j _ ↦ hVMax_unit j) (k := k)
    rw [hx_cal, hu_cal, ← hx_max, ← hu_max]
    exact (closedLoop_eq_slsResponse_of_mem_image_unitBall hNom
      (satisfiesSLSAffine_slsPropagatedStateMap A B VMax ΦuMax)
      (fun j _ ↦ Or.inl (hVMax_unit j)) fun j _ ↦ by
        rw [hRem j, add_zero]
        change dynamicsError (fStep j ω) fHat _ _ ∈ (errorScaleMatrix hS (1 / 5)).toEuclideanLin ''
          unitBall 4
        rw [← errorEllipsoid_coe_eq_image_unitBall hS (by norm_num),
          dynamicsError_mem_errorEllipsoid_iff, EReal.coe_le_coe_iff]
        exact (hscore_amp _ _ _).trans_le (coinFlipAmplitude_bounds _).2).2.2

/-- **Concrete 4D Intended-Domain Joint Non-Vacuity Theorem (Nonlinear Remainder-Inflated Rollout
Safety)**: on `Ω = Fin 7 → Bool` with the 7-coin uniform Bernoulli product measure `P`, constructs
a non-degenerate 4D state / 2D control (`nx = 4`, `nu = 2`, `T = 3`, `nc = 1`, `n = 4` calibration
points) instance with non-diagonal positive-definite covariance `S` (`S 0 1 ≠ 0`), genuinely
nonlinear learned dynamics (`∃ x u, fHat (2 • x) u ≠ 2 • fHat x u`), nonzero Taylor linearization
remainder (`∃ j x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u ≠ 0`), non-constant
random calibration outcomes (`P.real {ω | yCal 0 ω = yCal 0 (fun _ ↦ false)} = 1 / 2`), and
inflated disturbance scaling `V` enclosing `errorEllipsoid + dynamicsLinRemainder`, inhabiting
every hypothesis of `rollout_constraint_prob_nonlinear` with $1 - \sum_{k=0}^2 \sigma_k = 1 / 4 > 0$
and $1 / 4 \le P_{\mathbb{R}}(\bigcap_{k=0}^2 \{(x_k, u_k) \in \mathcal{F}\})$. -/
theorem exists_4d_nonlinear_rollout_joint_witness :
    ∃ (P : Measure (Fin 7 → Bool)) (_ : IsProbabilityMeasure P)
      (S : Matrix (Fin 4) (Fin 4) ℝ) (_ : S.PosDef)
      (fStep : Fin 3 → (Fin 7 → Bool) → StateVec 4 → ControlVec 2 → StateVec 4)
      (fHat : StateVec 4 → ControlVec 2 → StateVec 4)
      (A : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ)
      (V : (Fin 7 → Bool) → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
      (xCal : Fin 4 → StateVec 4) (uCal : Fin 4 → ControlVec 2)
      (yCal : Fin 4 → (Fin 7 → Bool) → StateVec 4) (x₀ : StateVec 4)
      (z : Fin 3 → StateVec 4) (v : Fin 3 → ControlVec 2)
      (Φx : (Fin 7 → Bool) → Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
      (Φu : (Fin 7 → Bool) → Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 4) ℝ)
      (g : Fin 1 → StateVec 4 → ControlVec 2 → ℝ) (b : Fin 1 → ℝ)
      (gx : Fin 1 → Fin 3 → StateVec 4) (gu : Fin 1 → Fin 3 → ControlVec 2)
      (gLin : Fin 1 → StateVec 4 → ControlVec 2 → ℝ) (R_k : Fin 3 → Set (JointVec 4 2)),
      let ρ : ℝ := 97 / 100; let α : Fin 3 → ℝ := fun _ ↦ 1 / 4; let εHat : Fin 3 → ℝ := 0
      let covSeq : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ S
      S 0 1 ≠ 0 ∧
        (∃ x u, fHat (2 • x) u ≠ 2 • fHat x u) ∧
        (∃ j x u, dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u ≠ 0) ∧
        (∃ ω₁ ω₂, yCal 0 ω₁ ≠ yCal 0 ω₂) ∧
        P.real {ω | yCal 0 ω = yCal 0 (fun _ ↦ false)} = 1 / 2 ∧
        (∀ ω j, errorEllipsoid (covSeq j)
            (calibThreshold ρ (α j) (covSeq j) fHat xCal uCal (fun i ↦ yCal i ω) (z j) (v j)) +
          {r | ∃ x u, toJointVec x u ∈ slsJointTube z v (Φx ω) (Φu ω) j ∧
            r = dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u} ⊆
          (V ω j).toEuclideanLin '' unitBall 4) ∧
        (∀ ω j, IsUnit (V ω j).det ∨ V ω j = 0) ∧
        IsNominalTrajectory fHat x₀ z v ∧
        (∀ ω, SatisfiesSLSAffine A B (V ω) (Φx ω) (Φu ω)) ∧
        (∀ ω, SatisfiesSummedTightening g b gx gu gLin z v (Φx ω) (Φu ω)) ∧
        (∀ ω i k, ∀ x ∈ slsStateTube z (Φx ω) k, ∀ u ∈ slsControlTube v (Φu ω) k,
          g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤
            gLin i (z k) (v k)) ∧
        (∀ k, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ (Fin 7 → Bool) → ℝ)
          (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
          (rolloutStepScore (covSeq k) fStep fHat A B V x₀ z v Φu k)) P) ∧
        1 - ∑ k : Fin 3, stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
            xCal uCal yCal (z k) (v k) (R_k k) = 1 / 4 ∧
        0 < 1 - ∑ k : Fin 3, stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
            xCal uCal yCal (z k) (v k) (R_k k) ∧
        1 / 4 ≤ P.real (⋂ k : Fin 3, {ω | (closedLoopState (fun j ↦ fStep j ω) fHat A B (V ω)
            x₀ z v (Φu ω) k, closedLoopControl (fun j ↦ fStep j ω) fHat A B (V ω) x₀ z v
            (Φu ω) k) ∈ feasibleSet g b}) := by
  let P : Measure (Fin 7 → Bool) := witnessProb
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_witnessProb
  let S : Matrix (Fin 4) (Fin 4) ℝ := witnessCov
  have hS : S.PosDef := witnessCov_posDef
  let fHat : StateVec 4 → ControlVec 2 → StateVec 4 :=
    fun x _ ↦ ((x 3) ^ 2) • witnessUnitE3
  let fStep : Fin 3 → (Fin 7 → Bool) → StateVec 4 → ControlVec 2 → StateVec 4 :=
    fun k ω x u ↦ fHat x u + coinFlipAmplitude (ω ⟨k.1 + 4, by omega⟩) • witnessUnitE3
  let A : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := 0
  let B : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ := 0
  let V : (Fin 7 → Bool) → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun _ _ ↦ errorScaleMatrix hS (1 / 2)
  let xCal : Fin 4 → StateVec 4 := witnessXCal
  let uCal : Fin 4 → ControlVec 2 := 0
  let yCal : Fin 4 → (Fin 7 → Bool) → StateVec 4 :=
    fun i ω ↦ fHat (xCal i) (uCal i) + coinFlipAmplitude (ω ⟨i.1, by omega⟩) • witnessUnitE3
  let x₀ : StateVec 4 := 0; let z : Fin 3 → StateVec 4 := 0; let v : Fin 3 → ControlVec 2 := 0
  let ρ : ℝ := 97 / 100; let α : Fin 3 → ℝ := fun _ ↦ 1 / 4; let εHat : Fin 3 → ℝ := 0
  let covSeq : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ S
  let Φu : (Fin 7 → Bool) → Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 4) ℝ := 0
  let Φx : (Fin 7 → Bool) → Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun ω ↦ slsPropagatedStateMap A B (V ω) (Φu ω)
  let g : Fin 1 → StateVec 4 → ControlVec 2 → ℝ := fun _ x _ ↦ x 3
  let b : Fin 1 → ℝ := fun _ ↦ -10
  let gx : Fin 1 → Fin 3 → StateVec 4 := fun _ _ ↦ witnessUnitE3
  let gu : Fin 1 → Fin 3 → ControlVec 2 := 0
  let gLin : Fin 1 → StateVec 4 → ControlVec 2 → ℝ := 0
  let R_k : Fin 3 → Set (JointVec 4 2) :=
    fun k ↦ slsJointTube z v (Φx (fun _ ↦ false)) (Φu (fun _ ↦ false)) k
  have hscore_amp : ∀ (x : StateVec 4) (u : ControlVec 2) (s : Bool),
      ellipsoidalScore S fHat x u (fHat x u + coinFlipAmplitude s • witnessUnitE3) =
        coinFlipAmplitude s := witness_ellipsoidalScore_eq fHat
  have hq_bounds : ∀ (ω : Fin 7 → Bool) (k : Fin 3),
      1 / 10 ≤ calibThresholdReal ρ (α k) S fHat xCal uCal (fun i ↦ yCal i ω) (z k) (v k) ∧
        calibThresholdReal ρ (α k) S fHat xCal uCal (fun i ↦ yCal i ω) (z k) (v k) ≤ 1 / 5 :=
    fun ω _ ↦ witness_calibThresholdReal_bounds fHat ω
  have hL_coord3 : ∀ w : StateVec 4, (witnessLowerChol4.1.toEuclideanLin w) 3 = w 3 := fun w ↦ by
    rw [Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct, witnessLowerChol4]
  have hx_tube_coord : ∀ ω k x, x ∈ slsStateTube z (Φx ω) k → |x 3| ≤ 1 / 2 := by
    intro ω k x hx
    obtain ⟨ξ, hξ, rfl⟩ := hx
    have hSLS := satisfiesSLSAffine_slsPropagatedStateMap A B (V ω) (Φu ω)
    have hV_eq : ∀ j : Fin 3, V ω j = (1 / 2 : ℝ) • witnessLowerChol4.1 := fun j ↦ by
      dsimp only [V]; rw [errorScaleMatrix_def, choleskyFactorOfPosDef_witnessCov]
    rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, slsStateResponse_zero]; simp [z]
    · have hflt1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by
        ext j; fin_cases j <;> decide
      have h10 : Φx ω 1 0 = (1 / 2 : ℝ) • witnessLowerChol4.1 :=
        (hSLS.1 0 (by decide)).trans (hV_eq 0)
      rw [slsStateResponse_def, hflt1, Finset.sum_singleton, h10]
      simp only [z, Pi.zero_apply, zero_add, map_smul, LinearMap.smul_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hL_coord3, abs_mul]
      have hnorm : |(ξ 0) 3| ≤ 1 :=
        (PiLp.norm_apply_le (ξ 0) 3).trans (mem_unitBall_iff.mp (hξ 0 (by decide)))
      nlinarith [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · have hflt2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by
        ext j; fin_cases j <;> decide
      have h20 : Φx ω 2 0 = 0 := by
        have hstep := hSLS.2 0 1 (by decide) (by decide)
        dsimp only [A, B] at hstep; simpa using hstep
      have h21 : Φx ω 2 1 = (1 / 2 : ℝ) • witnessLowerChol4.1 :=
        (hSLS.1 1 (by decide)).trans (hV_eq 1)
      rw [slsStateResponse_def, hflt2, Finset.sum_pair (by decide), h20, h21]
      simp only [z, Pi.zero_apply, zero_add, map_zero, LinearMap.zero_apply, map_smul,
        LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hL_coord3, abs_mul]
      have hnorm : |(ξ 1) 3| ≤ 1 :=
        (PiLp.norm_apply_le (ξ 1) 3).trans (mem_unitBall_iff.mp (hξ 1 (by decide)))
      nlinarith [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hInfl : ∀ ω j, errorEllipsoid (covSeq j)
        (calibThreshold ρ (α j) (covSeq j) fHat xCal uCal (fun i ↦ yCal i ω) (z j) (v j)) +
      {r | ∃ x u, toJointVec x u ∈ slsJointTube z v (Φx ω) (Φu ω) j ∧
        r = dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u} ⊆
      (V ω j).toEuclideanLin '' unitBall 4 := by
    intro ω j y hy
    rcases hy with ⟨e, he, r, ⟨x, u, hxu, rfl⟩, rfl⟩
    have hx3 : |x 3| ≤ 1 / 2 := hx_tube_coord ω j x hxu.1
    let q := calibThresholdReal ρ (α j) S fHat xCal uCal (fun i ↦ yCal i ω) (z j) (v j)
    have hq_lo : 1 / 10 ≤ q := (hq_bounds ω j).1
    have hq_hi : q ≤ 1 / 5 := (hq_bounds ω j).2
    have hq0 : 0 ≤ q := by linarith
    have hcal_j : 1 - α j ≤ ∑ i : Fin 4, calibNormWeight ρ xCal uCal (z j) (v j) i :=
      witness_cal_mass
    dsimp only [covSeq] at he
    rw [← coe_calibThresholdReal (by norm_num [ρ]) (by norm_num [α]) S fHat (fun i ↦ yCal i ω)
      hcal_j, errorEllipsoid_coe_eq_image_unitBall hS hq0] at he
    rcases he with ⟨ξe, hξe, rfl⟩
    let L := choleskyFactorOfPosDef witnessCov_posDef
    have hL_eq : L = witnessLowerChol4.1 := choleskyFactorOfPosDef_witnessCov
    have he_eq : (errorScaleMatrix hS q).toEuclideanLin ξe = L.toEuclideanLin (q • ξe) := by
      rw [errorScaleMatrix_def, map_smul, LinearMap.smul_apply, map_smul]
    have hrem_eq : dynamicsLinRemainder fHat (A j) (B j) (z j) (v j) x u =
        ((x 3) ^ 2) • witnessUnitE3 := by
      simp [dynamicsLinRemainder_def, fHat, A, B, z, v]
    have hr_eq : ((x 3) ^ 2) • witnessUnitE3 = L.toEuclideanLin (((x 3) ^ 2) • witnessUnitE3) := by
      rw [map_smul, hL_eq, lowerChol4_apply_e3]
    let η : StateVec 4 := (2 : ℝ) • (q • ξe) + (2 : ℝ) • (((x 3) ^ 2) • witnessUnitE3)
    refine ⟨η, ?_, ?_⟩
    · rw [mem_unitBall_iff]
      have h1 : ‖(2 : ℝ) • (q • ξe)‖ ≤ 2 / 5 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hq0]
        nlinarith [mem_unitBall_iff.mp hξe]
      have h2 : ‖(2 : ℝ) • (((x 3) ^ 2) • witnessUnitE3)‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _), norm_witnessUnitE3, mul_one]
        have hxsq : (x 3) ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]
          exact (sq_le_sq' (by linarith [abs_nonneg (x 3)]) hx3).trans_eq (by norm_num)
        linarith
      exact (norm_add_le _ _).trans (by linarith)
    · have hV_eq : (V ω j).toEuclideanLin η = (1 / 2 : ℝ) • L.toEuclideanLin η := by
        dsimp only [V]
        rw [errorScaleMatrix_def, map_smul, LinearMap.smul_apply]
      rw [hV_eq, he_eq, hrem_eq, hr_eq]
      dsimp only [η]
      simp only [map_add, map_smul]
      module
  have hV : ∀ ω j, IsUnit (V ω j).det ∨ V ω j = 0 := fun _ _ ↦
    isUnit_det_or_eq_zero_errorScaleMatrix hS (1 / 2)
  have hNom : IsNominalTrajectory fHat x₀ z v :=
    isNominalTrajectory_iff.mpr ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [z, v, fHat]⟩
  have hSLS : ∀ ω, SatisfiesSLSAffine A B (V ω) (Φx ω) (Φu ω) := fun ω ↦
    satisfiesSLSAffine_slsPropagatedStateMap A B (V ω) (Φu ω)
  have hTight : ∀ ω, SatisfiesSummedTightening g b gx gu gLin z v (Φx ω) (Φu ω) := fun ω ↦ by
    rw [satisfiesSummedTightening_iff]; intro i k
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hV_eq : ∀ j : Fin 3, V ω j = (1 / 2 : ℝ) • witnessLowerChol4.1 := fun j ↦ by
      dsimp only [V]; rw [errorScaleMatrix_def, choleskyFactorOfPosDef_witnessCov]
    have hnorm_half : summedTighteningNorm witnessUnitE3 (0 : ControlVec 2)
        ((1 / 2 : ℝ) • witnessLowerChol4.1) (0 : Matrix (Fin 2) (Fin 4) ℝ) = 1 / 2 := by
      rw [summedTighteningNorm_def, Matrix.transpose_zero, map_zero, add_zero,
        Matrix.transpose_smul, map_smul, LinearMap.smul_apply, lowerChol4_transpose_apply_e3,
        norm_smul, norm_witnessUnitE3, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hsum_le : ∑ j ∈ Finset.univ.filter (· < k),
        summedTighteningNorm (gx 0 k) (gu 0 k) (Φx ω k j) (Φu ω k j) ≤ 1 / 2 := by
      rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · have hemp : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by ext j; simp
        rw [hemp, Finset.sum_empty]; norm_num
      · have hflt1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by
          ext j; fin_cases j <;> decide
        have h10 : Φx ω 1 0 = (1 / 2 : ℝ) • witnessLowerChol4.1 :=
          ((hSLS ω).1 0 (by decide)).trans (hV_eq 0)
        rw [hflt1, Finset.sum_singleton]
        simp only [gx, gu, Φu, Pi.zero_apply, h10, hnorm_half, le_rfl]
      · have hflt2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by
          ext j; fin_cases j <;> decide
        have h20 : Φx ω 2 0 = 0 := by
          have hstep := (hSLS ω).2 0 1 (by decide) (by decide)
          dsimp only [A, B] at hstep; simpa using hstep
        have h21 : Φx ω 2 1 = (1 / 2 : ℝ) • witnessLowerChol4.1 :=
          ((hSLS ω).1 1 (by decide)).trans (hV_eq 1)
        have hnorm_zero : summedTighteningNorm witnessUnitE3 (0 : ControlVec 2)
            (0 : Matrix (Fin 4) (Fin 4) ℝ) (0 : Matrix (Fin 2) (Fin 4) ℝ) = 0 := by
          simp [summedTighteningNorm_def]
        rw [hflt2, Finset.sum_pair (by decide)]
        simp only [gx, gu, Φu, Pi.zero_apply, h20, h21, hnorm_zero, hnorm_half, zero_add, le_rfl]
    have hg0 : g 0 (z k) (v k) = 0 := by simp [g, z]
    have hgL0 : gLin 0 (z k) (v k) = 0 := rfl
    have hb0 : b 0 = -10 := rfl
    linarith
  have hLin : ∀ ω (i : Fin 1) (k : Fin 3), ∀ x ∈ slsStateTube z (Φx ω) k,
      ∀ u ∈ slsControlTube v (Φu ω) k,
      g i x u - g i (z k) (v k) - ⟪gx i k, x - z k⟫_ℝ - ⟪gu i k, u - v k⟫_ℝ ≤ gLin i (z k) (v k) :=
    fun _ i k x _ u _ ↦ by
      fin_cases i
      have hinner : ⟪witnessUnitE3, x⟫_ℝ = x 3 := by
        rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp [witnessUnitE3]
      simp [g, gx, gu, gLin, z, v, hinner]
  have hindep_roll : ∀ k : Fin 3, ProbabilityTheory.iIndepFun
      (Fin.snoc (α := fun _ ↦ (Fin 7 → Bool) → ℝ)
        (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
        (rolloutStepScore (covSeq k) fStep fHat A B V x₀ z v Φu k)) P := fun k ↦ by
    have heq : Fin.snoc (α := fun _ ↦ (Fin 7 → Bool) → ℝ)
        (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
        (rolloutStepScore (covSeq k) fStep fHat A B V x₀ z v Φu k) =
        fun j ω ↦ coinFlipAmplitude (ω (witnessCoordIdx k j)) := by
      ext j ω; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.snoc_last, witnessCoordIdx, Fin.lastCases_last, rolloutStepScore_def]
        exact hscore_amp _ _ _
      · simp only [Fin.snoc_castSucc, witnessCoordIdx, Fin.lastCases_castSucc]
        exact hscore_amp _ _ _
    rw [heq]; exact witness_iIndepFun_coins.precomp (witnessCoordIdx_injective k)
  have hσ_eq : ∀ k : Fin 3, stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
      xCal uCal yCal (z k) (v k) (R_k k) = 1 / 4 := fun k ↦ by
    rw [stepTotalMiscoverage_def, tubePenalty_def]
    have hsum : ∑ i : Fin 4, calibNormWeight ρ xCal uCal (z k) (v k) i *
        ProbabilityTheory.probTvDist
          (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω)))
          (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k)
            (fStep k ω (z k) (v k)))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show (fun ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω)) =
            fun ω ↦ coinFlipAmplitude (ω ⟨i.1, by omega⟩) from funext fun _ ↦ hscore_amp _ _ _,
          show (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k) (fStep k ω (z k) (v k))) =
            fun ω ↦ coinFlipAmplitude (ω ⟨k.1 + 4, by omega⟩) from
            funext fun _ ↦ hscore_amp _ _ _,
          witness_map_coin ⟨i.1, by omega⟩, witness_map_coin ⟨k.1 + 4, by omega⟩,
          ProbabilityTheory.probTvDist_self, mul_zero]
    rw [hsum]; norm_num [α, εHat]
  have htube_tv : ∀ k : Fin 3, ProbabilityTheory.probTvDist
      (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k) (fStep k ω (z k) (v k))))
      (P.map (rolloutStepScore (covSeq k) fStep fHat A B V x₀ z v Φu k)) ≤
      εHat k * tubeMaxAxisLength (R_k k) := fun k ↦ by
    rw [show (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k) (fStep k ω (z k) (v k))) =
        fun ω ↦ coinFlipAmplitude (ω ⟨k.1 + 4, by omega⟩) from funext fun _ ↦ hscore_amp _ _ _,
      show rolloutStepScore (covSeq k) fStep fHat A B V x₀ z v Φu k =
        fun ω ↦ coinFlipAmplitude (ω ⟨k.1 + 4, by omega⟩) from
        funext fun ω ↦ by rw [rolloutStepScore_def]; exact hscore_amp _ _ _,
      ProbabilityTheory.probTvDist_self]
    simp [εHat]
  have hrollout_prob := rollout_constraint_prob_nonlinear P εHat ⟨by norm_num [ρ], by norm_num [ρ]⟩
    (fun _ ↦ ⟨by norm_num [α], by norm_num [α]⟩) covSeq fStep fHat A B V xCal uCal yCal
    x₀ z v Φx Φu g b gx gu gLin R_k hInfl hV hNom hSLS hTight hLin
    (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ measurable_of_finite _) hindep_roll htube_tv
  have htot_eq : 1 - ∑ k : Fin 3, stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k)
      fHat xCal uCal yCal (z k) (v k) (R_k k) = 1 / 4 := by
    simp only [hσ_eq, Fin.sum_univ_three]; norm_num
  refine ⟨P, hP_prob, S, hS, fStep, fHat, A, B, V, xCal, uCal, yCal, x₀, z, v, Φx, Φu, g, b,
    gx, gu, gLin, R_k, witnessCov_01_ne_zero, ?_, ?_, witness_yCal_nonconst fHat,
    witness_yCal_prob_half fHat, hInfl, hV, hNom, hSLS, hTight, hLin, hindep_roll, htot_eq,
    by linarith, htot_eq.symm.trans_le hrollout_prob⟩
  · refine ⟨witnessUnitE3, 0, fun h ↦ ?_⟩
    have h3 := congrArg (fun w : StateVec 4 ↦ w 3) h
    norm_num [fHat, witnessUnitE3] at h3
  · refine ⟨0, witnessUnitE3, 0, fun h ↦ ?_⟩
    have h3 := congrArg (fun w : StateVec 4 ↦ w 3) h
    norm_num [dynamicsLinRemainder_def, fHat, A, B, z, v, witnessUnitE3] at h3

/-! ### 4. 4D/2D non-Dirac joint non-vacuity witness for receding-horizon replanning -/

/-- **Concrete 4D Intended-Domain Joint Non-Vacuity Theorem (Receding-Horizon Replanning Safety)**:
on `Ω = Fin 7 → Bool` with the 7-coin uniform Bernoulli product measure `P`, constructs a
non-degenerate 4D state / 2D control (`R = 3` MPC solves, `T = 2` horizon, `nx = 4`, `nu = 2`,
`nc = 1`, `n = 4` calibration points) receding-horizon CP-SLS-MPC instance with non-diagonal
positive-definite covariance `S` (`S 0 1 ≠ 0`), genuinely nonlinear learned dynamics
(`∃ x u, fHat (2 • x) u ≠ 2 • fHat x u`), non-constant random calibration outcomes
(`P.real {ω | yCal 0 ω = yCal 0 (fun _ ↦ false)} = 1 / 2`), and nonzero control policy
(`mpcPolicy 0 (fun _ ↦ false) 0 ≠ 0`), simultaneously inhabiting every hypothesis of
`replanning_rollout_constraint_prob` with $1 - \sum_{q=0}^2 \sigma_0^{(q)} = 1 / 4 > 0$ and
$1 / 4 \le P_{\mathbb{R}}(\bigcap_{q=0}^2 \{(x_0^{(q)}, u_0^{(q)}) \in \mathcal{F}\})$. -/
theorem exists_4d_replanning_joint_witness :
    ∃ (P : Measure (Fin 7 → Bool)) (_ : IsProbabilityMeasure P)
      (S : Matrix (Fin 4) (Fin 4) ℝ) (hS : S.PosDef)
      (fReplan : Fin 3 → (Fin 7 → Bool) → StateVec 4 → ControlVec 2 → StateVec 4)
      (fHat : StateVec 4 → ControlVec 2 → StateVec 4)
      (mpcPolicy : Fin 3 → (Fin 7 → Bool) → StateVec 4 → ControlVec 2)
      (xCal : Fin 4 → StateVec 4) (uCal : Fin 4 → ControlVec 2)
      (yCal : Fin 4 → (Fin 7 → Bool) → StateVec 4)
      (x₀ : StateVec 4) (z₀ : Fin 3 → StateVec 4) (v₀ : Fin 3 → ControlVec 2)
      (APlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
      (BPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → Matrix (Fin 4) (Fin 2) ℝ)
      (VPlan : (Fin 7 → Bool) → Fin 3 → StateVec 4 → ControlVec 2 → Matrix (Fin 4) (Fin 4) ℝ)
      (zPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → StateVec 4)
      (vPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → ControlVec 2)
      (ΦxPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
      (ΦuPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 4) ℝ)
      (g : Fin 1 → StateVec 4 → ControlVec 2 → ℝ) (b : Fin 1 → ℝ)
      (gxPlan : (Fin 7 → Bool) → Fin 3 → Fin 1 → Fin 2 → StateVec 4)
      (guPlan : (Fin 7 → Bool) → Fin 3 → Fin 1 → Fin 2 → ControlVec 2)
      (gLin : Fin 1 → StateVec 4 → ControlVec 2 → ℝ),
      let ρ : ℝ := 97 / 100
      let αReplan : Fin 3 → ℝ := fun _ ↦ 1 / 4
      let xReplan : Fin 3 → (Fin 7 → Bool) → StateVec 4 :=
        fun q ω ↦ replanningState (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q
      let uReplan : Fin 3 → (Fin 7 → Bool) → ControlVec 2 :=
        fun q ω ↦ replanningControl (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q
      S 0 1 ≠ 0 ∧
        (∃ x u, fHat (2 • x) u ≠ 2 • fHat x u) ∧
        (∃ ω₁ ω₂, yCal 0 ω₁ ≠ yCal 0 ω₂) ∧
        P.real {ω | yCal 0 ω = yCal 0 (fun _ ↦ false)} = 1 / 2 ∧
        mpcPolicy 0 (fun _ ↦ false) 0 ≠ 0 ∧
        (∀ q, 1 - αReplan q ≤ ∑ i : Fin 4, calibNormWeight ρ xCal uCal (z₀ q) (v₀ q) i) ∧
        (∀ ω q, vPlan ω q 0 = uReplan q ω) ∧
        (∀ ω q, VPlan ω q (zPlan ω q 0) (vPlan ω q 0) = errorScaleMatrix hS
          (calibThresholdReal ρ (αReplan q) S fHat xCal uCal (fun i ↦ yCal i ω) (z₀ q) (v₀ q))) ∧
        (∀ ω q i, 0 ≤ gLin i (zPlan ω q 0) (vPlan ω q 0)) ∧
        (∀ ω, SatisfiesNonlinearSLSMPC fHat (APlan ω 0) (BPlan ω 0) (VPlan ω 0)
          g b (gxPlan ω 0) (guPlan ω 0) gLin x₀
          (zPlan ω 0) (vPlan ω 0) (ΦxPlan ω 0) (ΦuPlan ω 0)) ∧
        (∀ ω (m : ℕ) (hm : m + 1 < 3),
          xReplan ⟨m + 1, hm⟩ ω ∈
            slsStateTube (zPlan ω ⟨m, Nat.lt_of_succ_lt hm⟩)
              (ΦxPlan ω ⟨m, Nat.lt_of_succ_lt hm⟩) 1 →
          SatisfiesNonlinearSLSMPC fHat (APlan ω ⟨m + 1, hm⟩) (BPlan ω ⟨m + 1, hm⟩)
            (VPlan ω ⟨m + 1, hm⟩) g b (gxPlan ω ⟨m + 1, hm⟩) (guPlan ω ⟨m + 1, hm⟩) gLin
            (xReplan ⟨m + 1, hm⟩ ω) (zPlan ω ⟨m + 1, hm⟩) (vPlan ω ⟨m + 1, hm⟩)
            (ΦxPlan ω ⟨m + 1, hm⟩) (ΦuPlan ω ⟨m + 1, hm⟩)) ∧
        (∀ q, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ (Fin 7 → Bool) → ℝ)
          (fun i ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω))
          (fun ω ↦ ellipsoidalScore S fHat (xReplan q ω) (uReplan q ω)
            (fReplan q ω (xReplan q ω) (uReplan q ω)))) P) ∧
        1 - ∑ q : Fin 3, replanningStepMiscoverage P ρ (αReplan q) S (fReplan q) fHat
            xCal uCal yCal (z₀ q) (v₀ q) (xReplan q) (uReplan q) = 1 / 4 ∧
        0 < 1 - ∑ q : Fin 3, replanningStepMiscoverage P ρ (αReplan q) S (fReplan q) fHat
            xCal uCal yCal (z₀ q) (v₀ q) (xReplan q) (uReplan q) ∧
        1 / 4 ≤ P.real (⋂ q : Fin 3, {ω | (xReplan q ω, uReplan q ω) ∈ feasibleSet g b}) := by
  let P : Measure (Fin 7 → Bool) := witnessProb
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_witnessProb
  let S : Matrix (Fin 4) (Fin 4) ℝ := witnessCov
  have hS : S.PosDef := witnessCov_posDef
  let fHat : StateVec 4 → ControlVec 2 → StateVec 4 :=
    fun x u ↦ toLp 2 ![x 0 + (x 1) ^ 2, x 1, x 2, x 3 + u 0]
  let fReplan : Fin 3 → (Fin 7 → Bool) → StateVec 4 → ControlVec 2 → StateVec 4 :=
    fun q ω x u ↦ fHat x u + coinFlipAmplitude (ω ⟨q.1 + 4, by omega⟩) • witnessUnitE3
  let uConst : ControlVec 2 := toLp 2 ![1 / 10, 0]
  let mpcPolicy : Fin 3 → (Fin 7 → Bool) → StateVec 4 → ControlVec 2 := fun _ _ _ ↦ uConst
  let xCal : Fin 4 → StateVec 4 := witnessXCal
  let uCal : Fin 4 → ControlVec 2 := 0
  let yCal : Fin 4 → (Fin 7 → Bool) → StateVec 4 :=
    fun i ω ↦ fHat (xCal i) (uCal i) + coinFlipAmplitude (ω ⟨i.1, by omega⟩) • witnessUnitE3
  let x₀ : StateVec 4 := 0; let z₀ : Fin 3 → StateVec 4 := 0; let v₀ : Fin 3 → ControlVec 2 := 0
  let ρ : ℝ := 97 / 100; let αReplan : Fin 3 → ℝ := fun _ ↦ 1 / 4
  let xReplan : Fin 3 → (Fin 7 → Bool) → StateVec 4 :=
    fun q ω ↦ replanningState (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q
  let uReplan : Fin 3 → (Fin 7 → Bool) → ControlVec 2 :=
    fun q ω ↦ replanningControl (fun r ↦ fReplan r ω) (fun r ↦ mpcPolicy r ω) x₀ q
  let APlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun _ _ _ ↦ 1
  let BPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → Matrix (Fin 4) (Fin 2) ℝ := fun _ _ _ ↦ 0
  let qPlan : (Fin 7 → Bool) → Fin 3 → ℝ := fun ω q ↦
    calibThresholdReal ρ (αReplan q) S fHat xCal uCal (fun i ↦ yCal i ω) (z₀ q) (v₀ q)
  let VPlan : (Fin 7 → Bool) → Fin 3 → StateVec 4 → ControlVec 2 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun ω q _ _ ↦ errorScaleMatrix hS (qPlan ω q)
  let zPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → StateVec 4 :=
    fun ω q ↦ ![xReplan q ω, fHat (xReplan q ω) (uReplan q ω)]
  let vPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → ControlVec 2 := fun ω q ↦ ![uReplan q ω, 0]
  let ΦuPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 4) ℝ := 0
  let ΦxPlan : (Fin 7 → Bool) → Fin 3 → Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun ω q ↦ slsPropagatedStateMap (APlan ω q) (BPlan ω q)
      (fun j ↦ VPlan ω q (zPlan ω q j) (vPlan ω q j)) (ΦuPlan ω q)
  let g : Fin 1 → StateVec 4 → ControlVec 2 → ℝ := fun _ x u ↦ x 3 + u 0
  let b : Fin 1 → ℝ := fun _ ↦ -10; let gLin : Fin 1 → StateVec 4 → ControlVec 2 → ℝ := 0
  let gxPlan : (Fin 7 → Bool) → Fin 3 → Fin 1 → Fin 2 → StateVec 4 := fun _ _ _ _ ↦ witnessUnitE3
  let guPlan : (Fin 7 → Bool) → Fin 3 → Fin 1 → Fin 2 → ControlVec 2 :=
    fun _ _ _ _ ↦ toLp 2 ![1, 0]
  have hscore_amp : ∀ (x : StateVec 4) (u : ControlVec 2) (s : Bool),
      ellipsoidalScore S fHat x u (fHat x u + coinFlipAmplitude s • witnessUnitE3) =
        coinFlipAmplitude s := witness_ellipsoidalScore_eq fHat
  have hcal_mass : ∀ q : Fin 3,
      1 - αReplan q ≤ ∑ i : Fin 4, calibNormWeight ρ xCal uCal (z₀ q) (v₀ q) i :=
    fun _ ↦ witness_cal_mass
  have hq_bounds : ∀ (ω : Fin 7 → Bool) (q : Fin 3), 1 / 10 ≤ qPlan ω q ∧ qPlan ω q ≤ 1 / 5 :=
    fun ω _ ↦ witness_calibThresholdReal_bounds fHat ω
  have hx3_step : ∀ (ω : Fin 7 → Bool) (m : ℕ) (hm : m < 3),
      (xReplan ⟨m, hm⟩ ω) 3 ≤ (3 / 10 : ℝ) * (m : ℝ) := by
    intro ω m
    induction m with
    | zero =>
      intro hm
      have h0 : xReplan ⟨0, hm⟩ ω = 0 := replanningState_zero _ _ _ hm
      rw [h0]; simp
    | succ r ih =>
      intro hm
      have hsucc : xReplan ⟨r + 1, hm⟩ ω =
          fReplan ⟨r, Nat.lt_of_succ_lt hm⟩ ω (xReplan ⟨r, Nat.lt_of_succ_lt hm⟩ ω) uConst :=
        replanningState_succ (fun s ↦ fReplan s ω) (fun s ↦ mpcPolicy s ω) x₀ r hm
      have hr := ih (Nat.lt_of_succ_lt hm)
      have hb := (coinFlipAmplitude_bounds (ω ⟨r + 4, by omega⟩)).2
      have h3 : (xReplan ⟨r + 1, hm⟩ ω) 3 =
          (xReplan ⟨r, Nat.lt_of_succ_lt hm⟩ ω) 3 + 1 / 10 +
            coinFlipAmplitude (ω ⟨r + 4, by omega⟩) := by
        rw [hsucc]; simp [fReplan, fHat, uConst, witnessUnitE3]
      rw [h3]; push_cast; linarith
  have hx3_le : ∀ (ω : Fin 7 → Bool) (q : Fin 3), (xReplan q ω) 3 ≤ 6 / 10 := fun ω q ↦ by
    have hq_nat : (q.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ q.2
    linarith [hx3_step ω q.1 q.2]
  have hMPC : ∀ (ω : Fin 7 → Bool) (q : Fin 3),
      SatisfiesNonlinearSLSMPC fHat (APlan ω q) (BPlan ω q) (VPlan ω q) g b
        (gxPlan ω q) (guPlan ω q) gLin (xReplan q ω)
        (zPlan ω q) (vPlan ω q) (ΦxPlan ω q) (ΦuPlan ω q) := fun ω q ↦ by
    rw [satisfiesNonlinearSLSMPC_iff]
    refine ⟨?_, satisfiesSLSAffine_slsPropagatedStateMap _ _ _ _, ?_⟩
    · rw [isNominalTrajectory_iff]
      refine ⟨fun _ ↦ rfl, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    · rw [satisfiesConcatTightening_iff]; intro i k
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl
      · have hemp : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext j; simp
        rw [hemp, Finset.sum_empty, zero_add]
        have hu0 : (uReplan q ω) 0 = 1 / 10 := by
          simp [uReplan, replanningControl_def, mpcPolicy, uConst]
        have hg0 : g 0 (zPlan ω q 0) (vPlan ω q 0) = (xReplan q ω) 3 + 1 / 10 := by
          simp [g, zPlan, vPlan, hu0]
        have hgL : gLin 0 (zPlan ω q 0) (vPlan ω q 0) = 0 := rfl
        have hb0 : b 0 = -10 := rfl
        linarith [hx3_le ω q]
      · have hflt1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by
          ext j; fin_cases j <;> decide
        rw [hflt1, Finset.sum_singleton]
        have hΦx10 : ΦxPlan ω q 1 0 = qPlan ω q • witnessLowerChol4.1 := by
          have h10 := (satisfiesSLSAffine_slsPropagatedStateMap (APlan ω q) (BPlan ω q)
            (fun j ↦ VPlan ω q (zPlan ω q j) (vPlan ω q j)) (ΦuPlan ω q)).1 0 (by decide)
          change ΦxPlan ω q 1 0 = VPlan ω q (zPlan ω q 0) (vPlan ω q 0) at h10
          rw [h10]; dsimp only [VPlan]
          rw [errorScaleMatrix_def, choleskyFactorOfPosDef_witnessCov]
        have hq0 : 0 ≤ qPlan ω q := by linarith [(hq_bounds ω q).1]
        have hnorm : concatTighteningNorm (gxPlan ω q 0 1) (guPlan ω q 0 1)
            (ΦxPlan ω q 1 0) (ΦuPlan ω q 1 0) = qPlan ω q := by
          rw [concatTighteningNorm_def, hΦx10]
          have hΦu0 : ΦuPlan ω q 1 0 = 0 := rfl
          have hgx : gxPlan ω q 0 1 = witnessUnitE3 := rfl
          rw [hΦu0, hgx, Matrix.transpose_zero, map_zero, LinearMap.zero_apply,
            norm_zero, zero_pow two_ne_zero, add_zero, Matrix.transpose_smul, map_smul,
            LinearMap.smul_apply, lowerChol4_transpose_apply_e3, norm_smul, norm_witnessUnitE3,
            mul_one, Real.norm_eq_abs, abs_of_nonneg hq0, Real.sqrt_sq hq0]
        have hu0 : (uReplan q ω) 0 = 1 / 10 := by
          simp [uReplan, replanningControl_def, mpcPolicy, uConst]
        have hg1 : g 0 (zPlan ω q 1) (vPlan ω q 1) = (xReplan q ω) 3 + 1 / 10 := by
          simp [g, zPlan, vPlan, fHat, hu0]
        have hgL : gLin 0 (zPlan ω q 1) (vPlan ω q 1) = 0 := rfl
        have hb0 : b 0 = -10 := rfl
        linarith [(hq_bounds ω q).2, hx3_le ω q]
  have hindep : ∀ q : Fin 3, ProbabilityTheory.iIndepFun (Fin.snoc (α := fun _ ↦ (Fin 7 → Bool) → ℝ)
      (fun i ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω))
      (fun ω ↦ ellipsoidalScore S fHat (xReplan q ω) (uReplan q ω)
        (fReplan q ω (xReplan q ω) (uReplan q ω)))) P := fun q ↦ by
    have heq : Fin.snoc (α := fun _ ↦ (Fin 7 → Bool) → ℝ)
        (fun i ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω))
        (fun ω ↦ ellipsoidalScore S fHat (xReplan q ω) (uReplan q ω)
          (fReplan q ω (xReplan q ω) (uReplan q ω))) =
        fun j ω ↦ coinFlipAmplitude (ω (witnessCoordIdx q j)) := by
      ext j ω; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.snoc_last, witnessCoordIdx, Fin.lastCases_last]
        exact hscore_amp _ _ _
      · simp only [Fin.snoc_castSucc, witnessCoordIdx, Fin.lastCases_castSucc]
        exact hscore_amp _ _ _
    rw [heq]; exact witness_iIndepFun_coins.precomp (witnessCoordIdx_injective q)
  have hσ_eq : ∀ q : Fin 3, replanningStepMiscoverage P ρ (αReplan q) S (fReplan q) fHat
      xCal uCal yCal (z₀ q) (v₀ q) (xReplan q) (uReplan q) = 1 / 4 := fun q ↦ by
    rw [replanningStepMiscoverage_def]
    have hsum : ∑ i : Fin 4, calibNormWeight ρ xCal uCal (z₀ q) (v₀ q) i *
        ProbabilityTheory.probTvDist
          (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
          (P.map (fun ω ↦ ellipsoidalScore S fHat (xReplan q ω) (uReplan q ω)
            (fReplan q ω (xReplan q ω) (uReplan q ω)))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [show (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)) =
            fun ω ↦ coinFlipAmplitude (ω ⟨i.1, by omega⟩) from funext fun _ ↦ hscore_amp _ _ _,
          show (fun ω ↦ ellipsoidalScore S fHat (xReplan q ω) (uReplan q ω)
              (fReplan q ω (xReplan q ω) (uReplan q ω))) =
            fun ω ↦ coinFlipAmplitude (ω ⟨q.1 + 4, by omega⟩) from funext fun _ ↦ hscore_amp _ _ _,
          witness_map_coin ⟨i.1, by omega⟩, witness_map_coin ⟨q.1 + 4, by omega⟩,
          ProbabilityTheory.probTvDist_self, mul_zero]
    rw [hsum]; norm_num [αReplan]
  have htot_eq : 1 - ∑ q : Fin 3, replanningStepMiscoverage P ρ (αReplan q) S (fReplan q) fHat
      xCal uCal yCal (z₀ q) (v₀ q) (xReplan q) (uReplan q) = 1 / 4 := by
    simp only [hσ_eq, Fin.sum_univ_three]; norm_num
  have hreplan_prob := replanning_rollout_constraint_prob P (by decide : 1 < 2)
    ⟨by norm_num [ρ], by norm_num [ρ]⟩
    (fun _ ↦ ⟨by norm_num [αReplan], by norm_num [αReplan]⟩)
    (fun _ ↦ hS) fReplan fHat mpcPolicy xCal uCal yCal x₀ z₀ v₀
    APlan BPlan VPlan zPlan vPlan ΦxPlan ΦuPlan g b gxPlan guPlan gLin
    hcal_mass (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ le_rfl)
    (fun ω _ ↦ by
      have h0 : xReplan 0 ω = x₀ := replanningState_zero _ _ _ (by decide)
      rw [← h0]; exact hMPC ω 0)
    (fun ω m hm _ ↦ hMPC ω ⟨m + 1, hm⟩)
    (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _) hindep
  refine ⟨P, hP_prob, S, hS, fReplan, fHat, mpcPolicy, xCal, uCal, yCal, x₀, z₀, v₀,
    APlan, BPlan, VPlan, zPlan, vPlan, ΦxPlan, ΦuPlan, g, b, gxPlan, guPlan, gLin,
    witnessCov_01_ne_zero, ?_, witness_yCal_nonconst fHat, witness_yCal_prob_half fHat, ?_,
    hcal_mass, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ le_rfl,
    fun ω ↦ by
      have h0 : xReplan 0 ω = x₀ := replanningState_zero _ _ _ (by decide)
      rw [← h0]; exact hMPC ω 0,
    fun ω m hm _ ↦ hMPC ω ⟨m + 1, hm⟩, hindep, htot_eq, by linarith,
    htot_eq.symm.trans_le hreplan_prob⟩
  · refine ⟨toLp 2 ![0, 1, 0, 0], 0, fun h ↦ ?_⟩
    have h0 := congrArg (fun w : StateVec 4 ↦ w 0) h
    norm_num [fHat] at h0
  · intro h0
    have hval := congrArg (fun w : ControlVec 2 ↦ w 0) h0
    norm_num [mpcPolicy, uConst] at hval

end Papers.arxiv_2602_12047
