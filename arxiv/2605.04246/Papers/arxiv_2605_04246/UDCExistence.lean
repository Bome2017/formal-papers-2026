module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04246.UDCLifted

/-!
# Coercivity, Existence of Minimizers, and Closed-Form Optimal Mass for Unbalanced Density Control

Formalizes the finite-dimensional product topology on lifted covariance-steering trajectories,
closedness and strict feasibility of the lifted SDP constraint set, lower semicontinuity and
compactness of sublevel sets of the extended-real lifted objective, existence of global minimizers
for the lifted SDP, reduced feedback problem, and full variational unbalanced density control
(UDC) problem, and the two-step SDP + closed-form mass synthesis with unique optimal mass under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04246.UDCLiftedTuple`,
  `Papers.arxiv_2605_04246.UDCLiftedTrajectory.equivTuple`,
  `Papers.arxiv_2605_04246.instTopologicalSpaceUDCLiftedTrajectory`,
  `Papers.arxiv_2605_04246.UDCLiftedTrajectory.homeomorphTuple`.
* `Papers.arxiv_2605_04246.isClosed_feasibleUDCLifted`,
  `Papers.arxiv_2605_04246.exists_posDefEndpointUDCLifted`,
  `Papers.arxiv_2605_04246.lowerSemicontinuous_udcLiftedExtendedCost`,
  `Papers.arxiv_2605_04246.posSemidef_two_smul_sub_cov_stepNextIdx`,
  `Papers.arxiv_2605_04246.trace_mul_psd_mul_transpose_le`,
  `Papers.arxiv_2605_04246.lmi_blocks_posSemidef_and_bound`,
  `Papers.arxiv_2605_04246.isCompact_matrixBox`,
  `Papers.arxiv_2605_04246.isCompact_sublevel_udcLifted`.
* `Papers.arxiv_2605_04246.exists_minimizer_udcLifted`,
  `Papers.arxiv_2605_04246.exists_minimizer_udcTotal`,
  `Papers.arxiv_2605_04246.udcAlgorithmMass`,
  `Papers.arxiv_2605_04246.udcAlgorithmInit`,
  `Papers.arxiv_2605_04246.udcAlgorithmPolicy`,
  `Papers.arxiv_2605_04246.udcAlgorithm_optimal`,
  `Papers.arxiv_2605_04246.exists_minimizer_udc`,
  `Papers.arxiv_2605_04246.totalMass_eq_optimalMassFormula_of_isOptimalUDC`.

## Source correspondence

* `\label{prop:existence-reduced-udc}`, `\label{alg:UDC}` in `sections/4-Glob_Sol_UDC.tex`
  (`arXiv:2605.04246`): `isClosed_feasibleUDCLifted`, `exists_posDefEndpointUDCLifted`,
  `lowerSemicontinuous_udcLiftedExtendedCost`, `isCompact_sublevel_udcLifted`,
  `exists_minimizer_udcLifted`, `exists_minimizer_udcTotal`, `exists_minimizer_udc`,
  `udcAlgorithmInit`, `udcAlgorithmPolicy`, `udcAlgorithm_optimal`,
  `totalMass_eq_optimalMassFormula_of_isOptimalUDC`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Matrix Real Set Topology
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2605_04246

section ExistenceAndSynthesis

variable {d d' T : ℕ}

/-- Product representation type underlying `UDCLiftedTrajectory`. -/
abbrev UDCLiftedTuple (d d' T : ℕ) :=
  (Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
    (Fin (T - 1) → EuclideanSpace ℝ (Fin d')) × (Fin (T - 1) → Matrix (Fin d') (Fin d) ℝ) ×
    (Fin (T - 1) → Matrix (Fin d') (Fin d') ℝ)

/-- Canonical bijection between `UDCLiftedTrajectory` and its finite-dimensional product tuple. -/
def UDCLiftedTrajectory.equivTuple :
    UDCLiftedTrajectory d d' T ≃ UDCLiftedTuple d d' T where
  toFun z := (z.m, z.cov, z.v, z.S, z.Y)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Product topology on `UDCLiftedTrajectory` induced via `UDCLiftedTrajectory.equivTuple`. -/
instance instTopologicalSpaceUDCLiftedTrajectory :
    TopologicalSpace (UDCLiftedTrajectory d d' T) :=
  TopologicalSpace.induced UDCLiftedTrajectory.equivTuple inferInstance

/-- Homeomorphism between `UDCLiftedTrajectory` and its finite-dimensional product tuple. -/
def UDCLiftedTrajectory.homeomorphTuple :
    UDCLiftedTrajectory d d' T ≃ₜ UDCLiftedTuple d d' T where
  toEquiv := UDCLiftedTrajectory.equivTuple
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    dsimp [UDCLiftedTrajectory.equivTuple]; fun_prop

/-- Continuity of the state-mean projection `UDCLiftedTrajectory.m`. -/
@[fun_prop]
theorem continuous_lifted_m :
    Continuous (UDCLiftedTrajectory.m : UDCLiftedTrajectory d d' T → _) :=
  continuous_fst.comp (continuous_induced_dom (f := UDCLiftedTrajectory.equivTuple))

/-- Continuity of the state-covariance projection `UDCLiftedTrajectory.cov`. -/
@[fun_prop]
theorem continuous_lifted_cov :
    Continuous (UDCLiftedTrajectory.cov : UDCLiftedTrajectory d d' T → _) :=
  continuous_fst.comp
    (continuous_snd.comp (continuous_induced_dom (f := UDCLiftedTrajectory.equivTuple)))

/-- Continuity of the control-mean projection `UDCLiftedTrajectory.v`. -/
@[fun_prop]
theorem continuous_lifted_v :
    Continuous (UDCLiftedTrajectory.v : UDCLiftedTrajectory d d' T → _) :=
  continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_induced_dom (f := UDCLiftedTrajectory.equivTuple))))

/-- Continuity of the lifted gain-covariance projection `UDCLiftedTrajectory.S`. -/
@[fun_prop]
theorem continuous_lifted_S :
    Continuous (UDCLiftedTrajectory.S : UDCLiftedTrajectory d d' T → _) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_induced_dom (f := UDCLiftedTrajectory.equivTuple)))))

/-- Continuity of the lifted control second-moment projection `UDCLiftedTrajectory.Y`. -/
@[fun_prop]
theorem continuous_lifted_Y :
    Continuous (UDCLiftedTrajectory.Y : UDCLiftedTrajectory d d' T → _) :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_induced_dom (f := UDCLiftedTrajectory.equivTuple)))))

/-- Closedness of the lifted SDP feasible set `{z | IsFeasibleUDCLifted sys z}`. -/
theorem isClosed_feasibleUDCLifted (sys : LinearControlSystem d d') :
    IsClosed {z : UDCLiftedTrajectory d d' T | IsFeasibleUDCLifted sys z} := by
  have heq : {z : UDCLiftedTrajectory d d' T | IsFeasibleUDCLifted sys z} =
      (⋂ s : Fin (T - 1), {z | z.m (stepNextIdx s) =
        sys.A.toEuclideanLin (z.m (stepCurrIdx s)) + sys.B.toEuclideanLin (z.v s)}) ∩
      (⋂ s : Fin (T - 1), {z | z.cov (stepNextIdx s) =
        sys.A * z.cov (stepCurrIdx s) * sys.Aᵀ + sys.B * z.S s * sys.Aᵀ +
          sys.A * (z.S s)ᵀ * sys.Bᵀ + sys.B * z.Y s * sys.Bᵀ}) ∩
      (⋂ s : Fin (T - 1), {z | (Matrix.fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ
        (z.cov (stepCurrIdx s))).PosSemidef}) := by
    ext z; simp [isFeasibleUDCLifted_iff, and_assoc]
  rw [heq]
  refine ((isClosed_iInter fun s ↦ ?_).inter (isClosed_iInter fun s ↦ ?_)).inter
    (isClosed_iInter fun s ↦ ?_)
  · exact isClosed_eq ((continuous_apply (stepNextIdx s)).comp continuous_lifted_m)
      ((sys.A.toEuclideanLin.toContinuousLinearMap.continuous.comp
        ((continuous_apply (stepCurrIdx s)).comp continuous_lifted_m)).add
        (sys.B.toEuclideanLin.toContinuousLinearMap.continuous.comp
          ((continuous_apply s).comp continuous_lifted_v)))
  · have hcC : Continuous fun z : UDCLiftedTrajectory d d' T ↦ z.cov (stepCurrIdx s) :=
      (continuous_apply (stepCurrIdx s)).comp continuous_lifted_cov
    have hcS : Continuous fun z : UDCLiftedTrajectory d d' T ↦ z.S s :=
      (continuous_apply s).comp continuous_lifted_S
    have hcY : Continuous fun z : UDCLiftedTrajectory d d' T ↦ z.Y s :=
      (continuous_apply s).comp continuous_lifted_Y
    exact isClosed_eq ((continuous_apply (stepNextIdx s)).comp continuous_lifted_cov)
      (by fun_prop)
  · have hblk_cont : Continuous fun z : UDCLiftedTrajectory d d' T ↦
        Matrix.fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ (z.cov (stepCurrIdx s)) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      rcases i with i | i <;> rcases j with j | j
      · exact (continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_apply s).comp continuous_lifted_Y))
      · exact (continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_apply s).comp continuous_lifted_S))
      · exact (continuous_apply i).comp ((continuous_apply j).comp
          ((continuous_apply s).comp continuous_lifted_S))
      · exact (continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_apply (stepCurrIdx s)).comp continuous_lifted_cov))
    exact IsClosed.preimage hblk_cont isClosed_setOfPred_posSemidef

/-- Strict feasibility of the lifted SDP subproblem via `m_t = 0, v_t = 0, Σ_t = A^t (A^t)ᵀ,
S_t = 0, Y_t = 0` using `sys.hA : IsUnit sys.A.det`. -/
theorem exists_posDefEndpointUDCLifted [NeZero T]
    (sys : LinearControlSystem d d') :
    ∃ z₀ : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z₀ := by
  let z₀ : UDCLiftedTrajectory d d' T :=
    ⟨0, fun t ↦ (sys.A ^ t.val) * (sys.A ^ t.val)ᵀ, 0, 0, 0⟩
  have hpd : ∀ t : Fin T, (z₀.cov t).PosDef := fun t ↦ by
    dsimp only [z₀]
    have hpsd : ((sys.A ^ t.val) * (sys.A ^ t.val)ᵀ).PosSemidef := by
      simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).mul_mul_conjTranspose_same (sys.A ^ t.val)
    rw [hpsd.posDef_iff_det_ne_zero, Matrix.det_mul, Matrix.det_transpose, Matrix.det_pow]
    exact mul_ne_zero (pow_ne_zero _ sys.hA.ne_zero) (pow_ne_zero _ sys.hA.ne_zero)
  refine ⟨z₀, ⟨fun _ ↦ by simp [z₀], fun s ↦ ?_, fun s ↦ ?_⟩,
    hpd (initialIdx T), hpd (terminalIdx T)⟩
  · dsimp only [z₀]; rw [val_stepNextIdx, val_stepCurrIdx, pow_succ', Matrix.transpose_mul]
    simp [Matrix.mul_assoc]
  · simp only [z₀, Pi.zero_apply, Matrix.transpose_zero]
    exact Matrix.posSemidef_fromBlocks_zero_iff.mpr
      ⟨Matrix.PosSemidef.zero, (hpd (stepCurrIdx s)).posSemidef⟩

/-- Lower semicontinuity of `udcLiftedExtendedCost ref γ` for `0 ≤ γ`. -/
theorem lowerSemicontinuous_udcLiftedExtendedCost [NeZero T]
    (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : 0 ≤ γ) :
    LowerSemicontinuous (udcLiftedExtendedCost ref γ : UDCLiftedTrajectory d d' T → EReal) := by
  have hv : Continuous fun z : UDCLiftedTrajectory d d' T ↦ z.v := continuous_lifted_v
  have hY : Continuous fun z : UDCLiftedTrajectory d d' T ↦ z.Y := continuous_lifted_Y
  have hm1 : Continuous fun z : UDCLiftedTrajectory d d' T ↦ z.m (initialIdx T) - ref.mα :=
    ((continuous_apply (initialIdx T)).comp continuous_lifted_m).sub continuous_const
  have hmT : Continuous fun z : UDCLiftedTrajectory d d' T ↦ z.m (terminalIdx T) - ref.mβ :=
    ((continuous_apply (terminalIdx T)).comp continuous_lifted_m).sub continuous_const
  have hmean_cont : Continuous fun z : UDCLiftedTrajectory d d' T ↦
      udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) := by
    simp only [udcEndpointMeanCost_def]
    exact (continuous_const.mul (hm1.inner
      (ref.covα⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp hm1))).add
      (continuous_const.mul (hmT.inner
        (ref.covβ⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp hmT)))
  have hcov1 : Continuous fun z : UDCLiftedTrajectory d d' T ↦ z.cov (initialIdx T) :=
    (continuous_apply (initialIdx T)).comp continuous_lifted_cov
  have hcovT : Continuous fun z : UDCLiftedTrajectory d d' T ↦ z.cov (terminalIdx T) :=
    (continuous_apply (terminalIdx T)).comp continuous_lifted_cov
  let g : UDCLiftedTrajectory d d' T → ℝ := fun z ↦
    (∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace)) +
      γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
      γ * 2⁻¹ * ((ref.covα⁻¹ * z.cov (initialIdx T)).trace +
        (ref.covβ⁻¹ * z.cov (terminalIdx T)).trace)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · have hzero : (udcLiftedExtendedCost ref 0 : UDCLiftedTrajectory d d' T → EReal) =
        fun z ↦ (g z : EReal) := funext fun z ↦ by
      dsimp only [g]; rw [udcLiftedExtendedCost_def]; norm_num
    rw [hzero]; exact (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  · have hc : 0 < γ * 2⁻¹ := by positivity
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y; induction y using EReal.rec with
    | bot =>
      have hemp : (udcLiftedExtendedCost ref γ : UDCLiftedTrajectory d d' T → EReal) ⁻¹'
          Set.Iic (⊥ : EReal) = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        by_cases hpd : (z.cov (initialIdx T)).PosDef ∧ (z.cov (terminalIdx T)).PosDef
        · rw [udcLiftedExtendedCost_of_posDef ref γ hpd.1 hpd.2]
          exact not_le_of_gt (EReal.bot_lt_coe _)
        · rw [udcLiftedExtendedCost_eq_top_of_not_posDef ref hγ_pos hpd]
          exact not_le_of_gt bot_lt_top
      rw [hemp]; exact isClosed_empty
    | top =>
      have huniv : (udcLiftedExtendedCost ref γ : UDCLiftedTrajectory d d' T → EReal) ⁻¹'
          Set.Iic (⊤ : EReal) = Set.univ := by ext z; simp
      rw [huniv]; exact isClosed_univ
    | coe r =>
      have hpre : (udcLiftedExtendedCost ref γ : UDCLiftedTrajectory d d' T → EReal) ⁻¹'
          Set.Iic (r : EReal) =
          {z : UDCLiftedTrajectory d d' T | (z.cov (initialIdx T)).PosSemidef} ∩
          {z : UDCLiftedTrajectory d d' T | (z.cov (terminalIdx T)).PosSemidef} ∩
          {z : UDCLiftedTrajectory d d' T |
            Real.exp ((g z - r) / (γ * 2⁻¹)) ≤
              (z.cov (initialIdx T)).det * (z.cov (terminalIdx T)).det} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hle
          have hpd : (z.cov (initialIdx T)).PosDef ∧ (z.cov (terminalIdx T)).PosDef := by
            by_contra hnot
            rw [udcLiftedExtendedCost_eq_top_of_not_posDef ref hγ_pos hnot] at hle
            exact (EReal.coe_lt_top r).not_ge hle
          rw [udcLiftedExtendedCost_of_posDef ref γ hpd.1 hpd.2, EReal.coe_le_coe_iff,
            udcLiftedCost_def, udcEndpointCovCost_def] at hle
          have hlog : (g z - r) / (γ * 2⁻¹) ≤
              Real.log ((z.cov (initialIdx T)).det * (z.cov (terminalIdx T)).det) := by
            rw [Real.log_mul hpd.1.det_pos.ne' hpd.2.det_pos.ne', div_le_iff₀' hc]
            dsimp only [g]; linarith
          refine ⟨⟨hpd.1.posSemidef, hpd.2.posSemidef⟩, ?_⟩
          rwa [← Real.le_log_iff_exp_le (mul_pos hpd.1.det_pos hpd.2.det_pos)]
        · rintro ⟨⟨hpsd₁, hpsdT⟩, hexp⟩
          have hdet_pos : 0 < (z.cov (initialIdx T)).det * (z.cov (terminalIdx T)).det :=
            lt_of_lt_of_le (Real.exp_pos _) hexp
          have hpd₁ : (z.cov (initialIdx T)).PosDef :=
            hpsd₁.posDef_iff_det_ne_zero.mpr (left_ne_zero_of_mul hdet_pos.ne')
          have hpdT : (z.cov (terminalIdx T)).PosDef :=
            hpsdT.posDef_iff_det_ne_zero.mpr (right_ne_zero_of_mul hdet_pos.ne')
          rw [← Real.le_log_iff_exp_le hdet_pos, Real.log_mul hpd₁.det_pos.ne' hpdT.det_pos.ne',
            div_le_iff₀' hc] at hexp
          rw [udcLiftedExtendedCost_of_posDef ref γ hpd₁ hpdT, EReal.coe_le_coe_iff,
            udcLiftedCost_def, udcEndpointCovCost_def]
          dsimp only [g] at hexp; linarith
      rw [hpre]
      exact ((IsClosed.preimage hcov1 isClosed_setOfPred_posSemidef).inter
        (IsClosed.preimage hcovT isClosed_setOfPred_posSemidef)).inter
        (isClosed_le (Real.continuous_exp.comp ((hg_cont.sub continuous_const).div_const _))
          ((hcov1.matrix_det).mul (hcovT.matrix_det)))

/-- Forward Loewner step inequality `Σ_{s+1} ≤ 2 • (A Σ_s Aᵀ + B Y_s Bᵀ)` along any
`IsFeasibleUDCLifted` trajectory, obtained by conjugating the step LMI with `rowPair B (-A)`. -/
theorem posSemidef_two_smul_sub_cov_stepNextIdx {sys : LinearControlSystem d d'}
    {z : UDCLiftedTrajectory d d' T} (hz : IsFeasibleUDCLifted sys z) (s : Fin (T - 1)) :
    (2 • (sys.A * z.cov (stepCurrIdx s) * sys.Aᵀ + sys.B * z.Y s * sys.Bᵀ) -
      z.cov (stepNextIdx s)).PosSemidef := by
  have hpsd := (hz.lmi s).mul_mul_conjTranspose_same (rowPair sys.B (-sys.A))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, rowPair_mul_fromBlocks_mul_transpose] at hpsd
  have heq : sys.B * z.Y s * sys.Bᵀ + -sys.A * (z.S s)ᵀ * sys.Bᵀ + sys.B * z.S s * (-sys.A)ᵀ +
      -sys.A * z.cov (stepCurrIdx s) * (-sys.A)ᵀ =
      2 • (sys.A * z.cov (stepCurrIdx s) * sys.Aᵀ + sys.B * z.Y s * sys.Bᵀ) -
        z.cov (stepNextIdx s) := by
    rw [hz.cov_step s, two_smul]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
  rwa [heq] at hpsd

/-- Upper bound on `(M * Q * Mᵀ).trace` in terms of `Q.trace` for a positive-semidefinite matrix
`Q`. -/
theorem trace_mul_psd_mul_transpose_le {p : ℕ} (M : Matrix (Fin d) (Fin p) ℝ)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosSemidef) :
    (M * Q * Mᵀ).trace ≤ (∑ i, ∑ l, ∑ k, |M i k| * |M i l|) * Q.trace := by
  have hQabs := (entry_abs_le_trace_of_posSemidef hQ).2.2
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  calc M i k * Q k l * M i l ≤ |M i k * Q k l * M i l| := le_abs_self _
    _ = |M i k| * |Q k l| * |M i l| := by rw [abs_mul, abs_mul]
    _ ≤ |M i k| * Q.trace * |M i l| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQabs k l) (abs_nonneg _))
          (abs_nonneg _)
    _ = |M i k| * |M i l| * Q.trace := by ring

/-- Positive-semidefiniteness of diagonal blocks `Y_s` and `Σ_s` together with entrywise off-block
bounds `|S_s i j| ≤ tr Y_s + tr Σ_s` along any `IsFeasibleUDCLifted` trajectory. -/
theorem lmi_blocks_posSemidef_and_bound {sys : LinearControlSystem d d'}
    {z : UDCLiftedTrajectory d d' T} (hz : IsFeasibleUDCLifted sys z) (s : Fin (T - 1)) :
    (z.Y s).PosSemidef ∧ (z.cov (stepCurrIdx s)).PosSemidef ∧
      ∀ i j, |z.S s i j| ≤ (z.Y s).trace + (z.cov (stepCurrIdx s)).trace := by
  have hS := (Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp (hz.lmi s)).1
  have hY : (z.Y s).PosSemidef := by
    have h := (hz.lmi s).mul_mul_conjTranspose_same (rowPair (1 : Matrix (Fin d') (Fin d') ℝ) 0)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, rowPair_mul_fromBlocks_mul_transpose] at h
    simpa using h
  refine ⟨hY, hS, fun i j ↦ ?_⟩
  have habs := (entry_abs_le_trace_of_posSemidef (hz.lmi s)).2.2 (Sum.inl i) (Sum.inr j)
  have htr : (Matrix.fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ (z.cov (stepCurrIdx s))).trace =
      (z.Y s).trace + (z.cov (stepCurrIdx s)).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rwa [htr] at habs

/-- Compactness of the entrywise closed cube `{M : Matrix (Fin p) (Fin q) ℝ | ∀ i j, M i j ∈
[-B, B]}`. -/
theorem isCompact_matrixBox {p q : ℕ} (B : ℝ) :
    IsCompact {M : Matrix (Fin p) (Fin q) ℝ | ∀ i j, M i j ∈ Set.Icc (-B) B} := by
  have heq : {M : Matrix (Fin p) (Fin q) ℝ | ∀ i j, M i j ∈ Set.Icc (-B) B} =
      Set.pi Set.univ fun _ : Fin p ↦ Set.pi Set.univ fun _ : Fin q ↦ Set.Icc (-B) B := by
    ext M; exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i trivial j trivial⟩
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- **Compactness of sublevel sets of the lifted SDP subproblem**: for `0 < γ` and every `C : ℝ`,
`{z | IsFeasibleUDCLifted sys z ∧ udcLiftedExtendedCost ref γ z ≤ C}` is compact. -/
theorem isCompact_sublevel_udcLifted [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {γ : ℝ} (hγ : 0 < γ) (C : ℝ) :
    IsCompact {z : UDCLiftedTrajectory d d' T |
      IsFeasibleUDCLifted sys z ∧ udcLiftedExtendedCost ref γ z ≤ (C : EReal)} := by
  have hclosed : IsClosed {z : UDCLiftedTrajectory d d' T |
      IsFeasibleUDCLifted sys z ∧ udcLiftedExtendedCost ref γ z ≤ (C : EReal)} :=
    (isClosed_feasibleUDCLifted sys).inter
      ((lowerSemicontinuous_udcLiftedExtendedCost ref hγ.le).isClosed_preimage (C : EReal))
  let Sα_low : ℝ := (d : ℝ) - Real.log ref.covα.det
  let Sβ_low : ℝ := (d : ℝ) - Real.log ref.covβ.det
  let S_low : ℝ := 2⁻¹ * (Sα_low + Sβ_low)
  let B_tot : ℝ := max (C - γ * S_low) 0
  let R_v : ℝ := Real.sqrt B_tot
  let B_M : ℝ := B_tot / γ
  let B_S : ℝ := C / γ
  let B_covα : ℝ := max (2 * ref.covα.trace *
    (2 * B_S - Sβ_low + Real.log ref.covα.det + (d : ℝ) * (Real.log 2 - 1))) 0
  let B_covβ : ℝ := max (2 * ref.covβ.trace *
    (2 * B_S - Sα_low + Real.log ref.covβ.det + (d : ℝ) * (Real.log 2 - 1))) 0
  let R_m0 : ℝ := ‖ref.mα‖ + Real.sqrt (max (2 * ref.covα.trace * B_M) 0)
  let nA : ℝ := ‖sys.A.toEuclideanLin.toContinuousLinearMap‖
  let nB : ℝ := ‖sys.B.toEuclideanLin.toContinuousLinearMap‖
  let R_m : ℕ → ℝ := Nat.rec R_m0 fun _ prev ↦ nA * prev + nB * R_v
  let cA : ℝ := ∑ i, ∑ l, ∑ k, |sys.A i k| * |sys.A i l|
  let cB : ℝ := ∑ i, ∑ l, ∑ k, |sys.B i k| * |sys.B i l|
  let R_cov : ℕ → ℝ :=
    Nat.rec (max B_covα B_covβ) fun _ prev ↦ max (2 * cA * prev + 2 * cB * B_tot) B_covβ
  let Box : Set (UDCLiftedTuple d d' T) :=
    (Set.pi Set.univ fun t : Fin T ↦ Metric.closedBall 0 (R_m t.val)) ×ˢ
    ((Set.pi Set.univ fun t : Fin T ↦
        {M : Matrix (Fin d) (Fin d) ℝ | ∀ i j, M i j ∈ Set.Icc (-R_cov t.val) (R_cov t.val)}) ×ˢ
      ((Set.pi Set.univ fun _ : Fin (T - 1) ↦ Metric.closedBall 0 R_v) ×ˢ
        ((Set.pi Set.univ fun s : Fin (T - 1) ↦
            {M : Matrix (Fin d') (Fin d) ℝ |
              ∀ i j, M i j ∈ Set.Icc (-(B_tot + R_cov s.val)) (B_tot + R_cov s.val)}) ×ˢ
          (Set.pi Set.univ fun _ : Fin (T - 1) ↦
            {M : Matrix (Fin d') (Fin d') ℝ | ∀ i j, M i j ∈ Set.Icc (-B_tot) B_tot}))))
  have hBox_comp : IsCompact Box :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod <|
    (isCompact_univ_pi fun _ ↦ isCompact_matrixBox _).prod <|
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod <|
    (isCompact_univ_pi fun _ ↦ isCompact_matrixBox _).prod <|
    (isCompact_univ_pi fun _ ↦ isCompact_matrixBox _)
  refine IsCompact.of_isClosed_subset
    (hBox_comp.image UDCLiftedTrajectory.homeomorphTuple.symm.continuous) hclosed fun z hz ↦ ?_
  obtain ⟨hzF, hz_le⟩ := hz
  have hpd : (z.cov (initialIdx T)).PosDef ∧ (z.cov (terminalIdx T)).PosDef := by
    by_contra hnot
    rw [udcLiftedExtendedCost_eq_top_of_not_posDef ref hγ hnot] at hz_le
    exact (EReal.coe_lt_top C).not_ge hz_le
  obtain ⟨hpd₁, hpdT⟩ := hpd
  have hcost_le : udcLiftedCost ref γ z ≤ C := by
    rwa [udcLiftedExtendedCost_of_posDef ref γ hpd₁ hpdT, EReal.coe_le_coe_iff] at hz_le
  have hα_bds := trace_inv_mul_sub_log_det_bounds ref.hcovα hpd₁
  have hβ_bds := trace_inv_mul_sub_log_det_bounds ref.hcovβ hpdT
  simp only [Fintype.card_fin] at hα_bds hβ_bds
  have hS_low : S_low ≤
      udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T)) := by
    rw [udcEndpointCovCost_def]; dsimp [S_low, Sα_low, Sβ_low]; linarith [hα_bds.1, hβ_bds.1]
  have hY_nn : ∀ s : Fin (T - 1), 0 ≤ (z.Y s).trace := fun s ↦
    (entry_abs_le_trace_of_posSemidef (lmi_blocks_posSemidef_and_bound hzF s).1).1
  have hterm_nn : ∀ s : Fin (T - 1), 0 ≤ ‖z.v s‖ ^ 2 + (z.Y s).trace := fun s ↦
    add_nonneg (sq_nonneg _) (hY_nn s)
  have hM_nn := udcEndpointMeanCost_nonneg ref (z.m (initialIdx T)) (z.m (terminalIdx T))
  have hsum_M_le : (∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace)) +
      γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) ≤ B_tot := by
    rw [udcLiftedCost_def] at hcost_le
    exact (by linarith [mul_le_mul_of_nonneg_left hS_low hγ.le] :
      _ ≤ C - γ * S_low).trans (le_max_left _ _)
  have hv_le : ∀ s : Fin (T - 1), ‖z.v s‖ ≤ R_v := fun s ↦ by
    have hs := Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ s)
    exact Real.le_sqrt_of_sq_le (by linarith [hY_nn s, mul_nonneg hγ.le hM_nn])
  have hY_tr_le : ∀ s : Fin (T - 1), (z.Y s).trace ≤ B_tot := fun s ↦ by
    have hs := Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ s)
    linarith [sq_nonneg ‖z.v s‖, mul_nonneg hγ.le hM_nn]
  have hM_le : udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) ≤ B_M := by
    have := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ hterm_nn s
    dsimp [B_M]; rw [le_div_iff₀' hγ]; linarith
  have hS_le : udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T)) ≤ B_S := by
    have := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ hterm_nn s
    rw [udcLiftedCost_def] at hcost_le
    dsimp [B_S]; rw [le_div_iff₀' hγ]; linarith [mul_nonneg hγ.le hM_nn]
  have hm0_le : ‖z.m (initialIdx T)‖ ≤ R_m0 := by
    have h1 := norm_sq_le_trace_mul_inv_inner ref.hcovα (z.m (initialIdx T) - ref.mα)
    have h2 := (norm_sq_le_trace_mul_inv_inner ref.hcovβ (z.m (terminalIdx T) - ref.mβ)).1
    rw [udcEndpointMeanCost_def] at hM_le
    have htr_le : ref.covα.trace * ⟪z.m (initialIdx T) - ref.mα,
        ref.covα⁻¹.toEuclideanLin (z.m (initialIdx T) - ref.mα)⟫ ≤ 2 * ref.covα.trace * B_M :=
      (mul_le_mul_of_nonneg_left
        (by linarith :
          ⟪z.m (initialIdx T) - ref.mα,
            ref.covα⁻¹.toEuclideanLin (z.m (initialIdx T) - ref.mα)⟫ ≤ 2 * B_M)
        (entry_abs_le_trace_of_posSemidef ref.hcovα.posSemidef).1).trans_eq (by ring)
    calc ‖z.m (initialIdx T)‖ = ‖ref.mα + (z.m (initialIdx T) - ref.mα)‖ := by abel_nf
      _ ≤ ‖ref.mα‖ + ‖z.m (initialIdx T) - ref.mα‖ := norm_add_le _ _
      _ ≤ R_m0 := add_le_add_right
          (Real.le_sqrt_of_sq_le ((h1.2.trans htr_le).trans (le_max_left _ _))) _
  have hm_le : ∀ t : Fin T, ‖z.m t‖ ≤ R_m t.val := by
    rintro ⟨n, hn⟩; induction n with
    | zero =>
      have h0 : (⟨0, hn⟩ : Fin T) = initialIdx T := Fin.ext (by simp)
      rw [h0]; exact hm0_le
    | succ n ih =>
      let s : Fin (T - 1) := ⟨n, by omega⟩
      have hcurr_eq : stepCurrIdx s = ⟨n, by omega⟩ := Fin.ext (by simp [s])
      have hnext_eq : (⟨n + 1, hn⟩ : Fin T) = stepNextIdx s := Fin.ext (by simp [s])
      have hstep_m : z.m ⟨n + 1, hn⟩ =
          sys.A.toEuclideanLin.toContinuousLinearMap (z.m ⟨n, by omega⟩) +
            sys.B.toEuclideanLin.toContinuousLinearMap (z.v s) := by
        rw [hnext_eq, ← hcurr_eq]; exact hzF.mean_step s
      rw [hstep_m]
      exact (norm_add_le _ _).trans <| add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ih (by omega)) (norm_nonneg _)))
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hv_le s) (norm_nonneg _)))
  have hcov_init_tr : (z.cov (initialIdx T)).trace ≤ B_covα := by
    have hα_up : (ref.covα⁻¹ * z.cov (initialIdx T)).trace -
        Real.log (z.cov (initialIdx T)).det ≤ 2 * B_S - Sβ_low := by
      rw [udcEndpointCovCost_def] at hS_le; dsimp [Sβ_low]; linarith [hβ_bds.1]
    exact ((hα_bds.2 (2 * B_S - Sβ_low) hα_up).2.2.1).trans (le_max_left _ _)
  have hcov_psd : ∀ t : Fin T, (z.cov t).PosSemidef := fun ⟨n, hn⟩ ↦ by
    by_cases hlt : n < T - 1
    · have hcurr_eq : (⟨n, hn⟩ : Fin T) = stepCurrIdx ⟨n, hlt⟩ := Fin.ext (by simp)
      rw [hcurr_eq]; exact (lmi_blocks_posSemidef_and_bound hzF ⟨n, hlt⟩).2.1
    · rw [show (⟨n, hn⟩ : Fin T) = terminalIdx T from Fin.ext (by simp; omega)]
      exact hpdT.posSemidef
  have hcov_tr_le : ∀ t : Fin T, (z.cov t).trace ≤ R_cov t.val := by
    rintro ⟨n, hn⟩; induction n with
    | zero =>
      have h0 : (⟨0, hn⟩ : Fin T) = initialIdx T := Fin.ext (by simp)
      rw [h0]; exact hcov_init_tr.trans (le_max_left _ _)
    | succ n ih =>
      let s : Fin (T - 1) := ⟨n, by omega⟩
      have hcurr_eq : stepCurrIdx s = ⟨n, by omega⟩ := Fin.ext (by simp [s])
      have hnext_eq : (⟨n + 1, hn⟩ : Fin T) = stepNextIdx s := Fin.ext (by simp [s])
      have hloew := (entry_abs_le_trace_of_posSemidef
        (posSemidef_two_smul_sub_cov_stepNextIdx hzF s)).1
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, nsmul_eq_mul,
        Nat.cast_ofNat] at hloew
      have hA_tr : (sys.A * z.cov (stepCurrIdx s) * sys.Aᵀ).trace ≤
          cA * (z.cov (stepCurrIdx s)).trace :=
        trace_mul_psd_mul_transpose_le sys.A (hcov_psd (stepCurrIdx s))
      have hB_tr : (sys.B * z.Y s * sys.Bᵀ).trace ≤ cB * (z.Y s).trace :=
        trace_mul_psd_mul_transpose_le sys.B (lmi_blocks_posSemidef_and_bound hzF s).1
      have hcA_nn : 0 ≤ cA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hcB_nn : 0 ≤ cB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hcurr_ih : (z.cov (stepCurrIdx s)).trace ≤ R_cov n := by
        rw [hcurr_eq]; exact ih (by omega)
      have h1 : cA * (z.cov (stepCurrIdx s)).trace ≤ cA * R_cov n :=
        mul_le_mul_of_nonneg_left hcurr_ih hcA_nn
      have h2 : cB * (z.Y s).trace ≤ cB * B_tot :=
        mul_le_mul_of_nonneg_left (hY_tr_le s) hcB_nn
      have hstep_le : (z.cov (stepNextIdx s)).trace ≤ 2 * cA * R_cov n + 2 * cB * B_tot := by
        linarith
      rw [hnext_eq]; exact hstep_le.trans (le_max_left _ _)
  refine ⟨UDCLiftedTrajectory.homeomorphTuple z, ?_,
    UDCLiftedTrajectory.homeomorphTuple.symm_apply_apply z⟩
  refine ⟨fun t _ ↦ ?_, fun t _ i j ↦ ?_, fun s _ ↦ ?_, fun s _ i j ↦ ?_, fun s _ i j ↦ ?_⟩
  · change z.m t ∈ Metric.closedBall 0 (R_m t.val)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hm_le t
  · exact abs_le.mp (((entry_abs_le_trace_of_posSemidef (hcov_psd t)).2.2 i j).trans
      (hcov_tr_le t))
  · change z.v s ∈ Metric.closedBall 0 R_v
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv_le s
  · have hcurr_tr : (z.cov (stepCurrIdx s)).trace ≤ R_cov s.val := by
      simpa using hcov_tr_le (stepCurrIdx s)
    exact abs_le.mp (((lmi_blocks_posSemidef_and_bound hzF s).2.2 i j).trans
      (add_le_add (hY_tr_le s) hcurr_tr))
  · exact abs_le.mp (((entry_abs_le_trace_of_posSemidef
      (lmi_blocks_posSemidef_and_bound hzF s).1).2.2 i j).trans (hY_tr_le s))

/-- **Existence of a minimizer for the lifted convex SDP subproblem**: for `[NeZero T]` and
`0 < γ`, `udcLiftedExtendedCost` attains its minimum over `IsFeasibleUDCLifted` at a strictly
endpoint-positive-definite trajectory `zStar`, which therefore minimizes `udcLiftedCost` over all
`IsPosDefEndpointUDCLifted` trajectories. -/
theorem exists_minimizer_udcLifted [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {γ : ℝ} (hγ : 0 < γ) :
    ∃ zStar : UDCLiftedTrajectory d d' T,
      IsPosDefEndpointUDCLifted sys zStar ∧
      (∀ z : UDCLiftedTrajectory d d' T, IsFeasibleUDCLifted sys z →
        udcLiftedExtendedCost ref γ zStar ≤ udcLiftedExtendedCost ref γ z) ∧
      (∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
        udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z) := by
  obtain ⟨z₀, hz₀⟩ := exists_posDefEndpointUDCLifted (T := T) sys
  let C₀ := udcLiftedCost ref γ z₀
  set S₀ := {z : UDCLiftedTrajectory d d' T |
    IsFeasibleUDCLifted sys z ∧ udcLiftedExtendedCost ref γ z ≤ (C₀ : EReal)}
  have hz₀_mem : z₀ ∈ S₀ :=
    ⟨hz₀.feasible, by rw [udcLiftedExtendedCost_of_posDef ref γ hz₀.posDef_cov_init
      hz₀.posDef_cov_term]⟩
  obtain ⟨zStar, ⟨hzStarF, hzStar_le⟩, hzStar_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨z₀, hz₀_mem⟩
      (isCompact_sublevel_udcLifted ref sys hγ C₀)
      ((lowerSemicontinuous_udcLiftedExtendedCost ref hγ.le).lowerSemicontinuousOn S₀)
  have hpd : (zStar.cov (initialIdx T)).PosDef ∧ (zStar.cov (terminalIdx T)).PosDef := by
    by_contra hnot
    rw [udcLiftedExtendedCost_eq_top_of_not_posDef ref hγ hnot] at hzStar_le
    exact (EReal.coe_lt_top C₀).not_ge hzStar_le
  have hext_min : ∀ z : UDCLiftedTrajectory d d' T, IsFeasibleUDCLifted sys z →
      udcLiftedExtendedCost ref γ zStar ≤ udcLiftedExtendedCost ref γ z := fun z hz ↦ by
    by_cases hle : udcLiftedExtendedCost ref γ z ≤ (C₀ : EReal)
    · exact hzStar_min ⟨hz, hle⟩
    · exact hzStar_le.trans (not_le.mp hle).le
  refine ⟨zStar, ⟨hzStarF, hpd.1, hpd.2⟩, hext_min, fun z hz ↦ ?_⟩
  have h := hext_min z hz.feasible
  rwa [udcLiftedExtendedCost_of_posDef ref γ hpd.1 hpd.2,
    udcLiftedExtendedCost_of_posDef ref γ hz.posDef_cov_init hz.posDef_cov_term,
    EReal.coe_le_coe_iff] at h

/-- **Existence of a joint minimizer `(cStar, zStar)` for the total lifted and reduced UDC
problems**: for `[NeZero T]` and `0 < γ`, `(cStar, zStar)` minimizes `udcLiftedTotalCost`, and
`(cStar, zStar.toFeedback)` minimizes `udcFeedbackTotalCost`. -/
theorem exists_minimizer_udcTotal [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {γ : ℝ} (hγ : 0 < γ) :
    ∃ (cStar : ℝ) (zStar : UDCLiftedTrajectory d d' T),
      0 < cStar ∧ IsPosDefEndpointUDCLifted sys zStar ∧
      cStar = optimalMassFormula ref γ (udcLiftedCost ref γ zStar) ∧
      (∀ c ≥ 0, ∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
        udcLiftedTotalCost ref γ cStar zStar ≤ udcLiftedTotalCost ref γ c z) ∧
      IsFeasibleUDCFeedback sys zStar.toFeedback ∧
      (∀ c ≥ 0, ∀ w : UDCFeedbackTrajectory d d' T, IsFeasibleUDCFeedback sys w →
        udcFeedbackTotalCost ref γ cStar zStar.toFeedback ≤ udcFeedbackTotalCost ref γ c w) := by
  obtain ⟨zStar, hzStar, _, hmin⟩ := exists_minimizer_udcLifted (T := T) ref sys hγ
  set pStar := udcLiftedCost ref γ zStar
  set cStar := optimalMassFormula ref γ pStar
  have htot : ∀ c ≥ 0, ∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
      udcLiftedTotalCost ref γ cStar zStar ≤ udcLiftedTotalCost ref γ c z := fun c hc z hz ↦ by
    rw [udcLiftedTotalCost_def, udcLiftedTotalCost_def]
    exact (optimalMass_le_mass_objective ref hγ pStar hc).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hmin z hz) hc) _)
  refine ⟨cStar, zStar, optimalMassFormula_pos ref γ pStar, hzStar, rfl, htot,
    hzStar.toFeedback, fun c hc w hw ↦ ?_⟩
  rw [udcFeedbackTotalCost_def, hzStar.feasible.udcFeedbackInnerCost_toFeedback,
    ← udcLiftedTotalCost_def, udcFeedbackTotalCost_def, ← udcLiftedCost_toLifted,
    ← udcLiftedTotalCost_def]
  exact htot c hc w.toLifted hw.toLifted

/-- Closed-form optimal mass output `c* = optimalMassFormula ref γ (udcLiftedCost ref γ zStar)`
computed from an SDP optimizer `zStar`. -/
noncomputable def udcAlgorithmMass [NeZero T] (ref : ReferenceGaussianPair d)
    (γ : ℝ) (zStar : UDCLiftedTrajectory d d' T) : ℝ :=
  optimalMassFormula ref γ (udcLiftedCost ref γ zStar)

/-- Definitional unfolding of `udcAlgorithmMass`. -/
theorem udcAlgorithmMass_def [NeZero T] (ref : ReferenceGaussianPair d) (γ : ℝ)
    (zStar : UDCLiftedTrajectory d d' T) :
    udcAlgorithmMass ref γ zStar = optimalMassFormula ref γ (udcLiftedCost ref γ zStar) := by rfl

/-- Globally optimal unbalanced Gaussian initial state measure synthesized from an SDP minimizer
`zStar`. -/
noncomputable def udcAlgorithmInit [NeZero T] (ref : ReferenceGaussianPair d)
    (γ : ℝ) (zStar : UDCLiftedTrajectory d d' T) : Measure (EuclideanSpace ℝ (Fin d)) :=
  zStar.toFeedback.initMeasure (udcAlgorithmMass ref γ zStar)

/-- Definitional unfolding of `udcAlgorithmInit`. -/
theorem udcAlgorithmInit_def [NeZero T] (ref : ReferenceGaussianPair d) (γ : ℝ)
    (zStar : UDCLiftedTrajectory d d' T) :
    udcAlgorithmInit ref γ zStar =
      zStar.toFeedback.initMeasure (udcAlgorithmMass ref γ zStar) := by rfl

/-- Globally optimal affine-Gaussian Markov feedback policy synthesized from an SDP minimizer
`zStar`. -/
noncomputable def udcAlgorithmPolicy
    (zStar : UDCLiftedTrajectory d d' T) : ControlPolicy d d' T :=
  zStar.toFeedback.policy

/-- Definitional unfolding of `udcAlgorithmPolicy`. -/
theorem udcAlgorithmPolicy_def (zStar : UDCLiftedTrajectory d d' T) :
    udcAlgorithmPolicy zStar = zStar.toFeedback.policy := by rfl

/-- Explicit step evaluation of `udcAlgorithmPolicy` at step `s`. -/
@[simp]
theorem udcAlgorithmPolicy_apply (zStar : UDCLiftedTrajectory d d' T)
    (s : Fin (T - 1)) :
    udcAlgorithmPolicy zStar s =
      affineGaussianKernel (zStar.m (stepCurrIdx s)) (zStar.v s)
        (zStar.S s * (zStar.cov (stepCurrIdx s)).hermitianPseudoInverse)
        (zStar.Y s - zStar.S s * (zStar.cov (stepCurrIdx s)).hermitianPseudoInverse *
          (zStar.S s)ᵀ) := by
  rw [udcAlgorithmPolicy_def, UDCFeedbackTrajectory.policy_apply]
  simp

private lemma udcObjective_udcGaussian_eq [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {γ : ℝ} (hγ : 0 < γ)
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hadm : IsAdmissibleUDC sys p1 U) (hc_pos : 0 < totalMass p1)
    (hfin : udcObjective ref sys γ p1 U ≠ ⊤) :
    udcObjective ref sys γ (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) =
      ENNReal.ofReal (udcFeedbackTotalCost ref γ (totalMass p1)
        (udcEmpiricalFeedbackTrajectory sys p1 U)) := by
  rw [← initMeasure_udcEmpiricalFeedbackTrajectory sys p1 U,
    ← policy_udcEmpiricalFeedbackTrajectory sys p1 U]
  exact udcObjective_feedbackTrajectory ref hγ.le hc_pos.le
    (isFeasibleUDCFeedback_empirical hγ hadm hc_pos hfin)

/-- **Global optimality of the two-step SDP + closed-form mass UDC synthesis**: for any minimizer
`zStar` of `udcLiftedCost` over `IsPosDefEndpointUDCLifted` (`0 < γ`), `(udcAlgorithmInit,
udcAlgorithmPolicy)` is admissible, has total mass `udcAlgorithmMass`, attains exact objective
value `ENNReal.ofReal (γ * (ref.cα + ref.cβ) - 2 * γ * c*)`, and globally minimizes `udcObjective`
over all admissible pairs `(p1, U)`. -/
theorem udcAlgorithm_optimal [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {γ : ℝ} (hγ : 0 < γ)
    {zStar : UDCLiftedTrajectory d d' T} (hzStar : IsPosDefEndpointUDCLifted sys zStar)
    (hmin : ∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
      udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z) :
    IsAdmissibleUDC sys (udcAlgorithmInit ref γ zStar) (udcAlgorithmPolicy zStar) ∧
      totalMass (udcAlgorithmInit ref γ zStar) = udcAlgorithmMass ref γ zStar ∧
      udcObjective ref sys γ (udcAlgorithmInit ref γ zStar) (udcAlgorithmPolicy zStar) =
        ENNReal.ofReal (γ * (ref.cα + ref.cβ) - 2 * γ * udcAlgorithmMass ref γ zStar) ∧
      ∀ (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T),
        IsAdmissibleUDC sys p1 U →
        udcObjective ref sys γ (udcAlgorithmInit ref γ zStar) (udcAlgorithmPolicy zStar) ≤
          udcObjective ref sys γ p1 U := by
  set pStar := udcLiftedCost ref γ zStar
  set cStar := udcAlgorithmMass ref γ zStar
  have hcStar_pos : 0 < cStar := optimalMassFormula_pos ref γ pStar
  have hwStar := hzStar.toFeedback
  have hval_real : udcFeedbackTotalCost ref γ cStar zStar.toFeedback =
      γ * (ref.cα + ref.cβ) - 2 * γ * cStar := by
    rw [udcFeedbackTotalCost_def, hzStar.feasible.udcFeedbackInnerCost_toFeedback]
    exact optimalMass_eval ref hγ pStar
  have hval : udcObjective ref sys γ (udcAlgorithmInit ref γ zStar) (udcAlgorithmPolicy zStar) =
      ENNReal.ofReal (γ * (ref.cα + ref.cβ) - 2 * γ * cStar) := by
    rw [udcAlgorithmInit_def, udcAlgorithmPolicy_def,
      udcObjective_feedbackTrajectory ref hγ.le hcStar_pos.le hwStar, hval_real]
  refine ⟨by rw [udcAlgorithmInit_def, udcAlgorithmPolicy_def]
             exact hwStar.isAdmissibleUDC cStar,
    by rw [udcAlgorithmInit_def, UDCFeedbackTrajectory.initMeasure_def]
       exact totalMass_unbalancedGaussian hcStar_pos.le _ _,
    hval, fun p1 U hadm ↦ ?_⟩
  by_cases hfin : udcObjective ref sys γ p1 U = ⊤
  · rw [hfin]; exact le_top
  · have hp1_fin : IsFiniteMeasure p1 := by
      simpa only [stateTrajectory_initialIdx] using
        (hadm.state_mem (initialIdx T)).isFiniteMeasure
    rcases (totalMass_nonneg p1).eq_or_lt with h0 | hc_pos
    · have hp0 : p1 = 0 := (totalMass_eq_zero_iff p1).mp h0.symm
      subst hp0; rw [hval, udcObjective_zero_init]
      exact ENNReal.ofReal_le_ofReal (by linarith [mul_pos hγ hcStar_pos])
    · have hw := isFeasibleUDCFeedback_empirical hγ hadm hc_pos hfin
      have hcost_le : γ * (ref.cα + ref.cβ) - 2 * γ * cStar ≤
          udcFeedbackTotalCost ref γ (totalMass p1)
            (udcEmpiricalFeedbackTrajectory sys p1 U) := by
        rw [← hval_real, udcFeedbackTotalCost_def,
          hzStar.feasible.udcFeedbackInnerCost_toFeedback, udcFeedbackTotalCost_def,
          ← udcLiftedCost_toLifted]
        exact (optimalMass_le_mass_objective ref hγ pStar hc_pos.le).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left (hmin _ hw.toLifted) hc_pos.le) _)
      exact (hval ▸ ENNReal.ofReal_le_ofReal hcost_le).trans
        ((udcObjective_udcGaussian_eq ref sys hγ hadm hc_pos hfin) ▸
          udcObjective_udcGaussian_le ref γ hadm)

/-- **Existence of a global minimizer for the variational UDC problem**: for `[NeZero T]` and
`0 < γ`, `udcObjective` attains its global minimum over all admissible pairs `(p1, U)`. -/
theorem exists_minimizer_udc [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {γ : ℝ} (hγ : 0 < γ) :
    ∃ (p1Star : Measure (EuclideanSpace ℝ (Fin d))) (UStar : ControlPolicy d d' T),
      IsAdmissibleUDC sys p1Star UStar ∧
      ∀ (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T),
        IsAdmissibleUDC sys p1 U →
        udcObjective ref sys γ p1Star UStar ≤ udcObjective ref sys γ p1 U := by
  obtain ⟨zStar, hzStar, _, hmin⟩ := exists_minimizer_udcLifted (T := T) ref sys hγ
  obtain ⟨hadm, _, _, hopt⟩ := udcAlgorithm_optimal ref sys hγ hzStar hmin
  exact ⟨udcAlgorithmInit ref γ zStar, udcAlgorithmPolicy zStar, hadm, hopt⟩

/-- **Unique optimal mass of any global UDC minimizer**: every admissible pair `(p1, U)` globally
minimizing `udcObjective` (`0 < γ`) necessarily has
`totalMass p1 = optimalMassFormula ref γ p*`. -/
theorem totalMass_eq_optimalMassFormula_of_isOptimalUDC [NeZero T]
    (ref : ReferenceGaussianPair d) (sys : LinearControlSystem d d') {γ : ℝ} (hγ : 0 < γ)
    {zStar : UDCLiftedTrajectory d d' T} (hzStar : IsPosDefEndpointUDCLifted sys zStar)
    (hmin : ∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
      udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z)
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hadm : IsAdmissibleUDC sys p1 U)
    (hopt : ∀ (p1' : Measure (EuclideanSpace ℝ (Fin d))) (U' : ControlPolicy d d' T),
      IsAdmissibleUDC sys p1' U' →
      udcObjective ref sys γ p1 U ≤ udcObjective ref sys γ p1' U') :
    totalMass p1 = optimalMassFormula ref γ (udcLiftedCost ref γ zStar) := by
  set pStar := udcLiftedCost ref γ zStar
  set cStar := optimalMassFormula ref γ pStar
  have hcStar_pos : 0 < cStar := optimalMassFormula_pos ref γ pStar
  obtain ⟨hadmStar, _, hvalStar, _⟩ := udcAlgorithm_optimal ref sys hγ hzStar hmin
  have hle_star := hopt _ _ hadmStar
  have hfin : udcObjective ref sys γ p1 U ≠ ⊤ :=
    (hle_star.trans_lt (by rw [hvalStar]; exact ENNReal.ofReal_lt_top)).ne
  have hval_nn : 0 ≤ γ * (ref.cα + ref.cβ) - 2 * γ * cStar := by
    have htr := toReal_udcObjective_feedbackTrajectory ref hγ.le hcStar_pos.le hzStar.toFeedback
    rw [udcFeedbackTotalCost_def, hzStar.feasible.udcFeedbackInnerCost_toFeedback,
      optimalMass_eval ref hγ pStar] at htr
    exact htr ▸ ENNReal.toReal_nonneg
  by_contra hne
  have hp1_fin : IsFiniteMeasure p1 := by
    simpa only [stateTrajectory_initialIdx] using (hadm.state_mem (initialIdx T)).isFiniteMeasure
  rcases (totalMass_nonneg p1).eq_or_lt with h0 | hc_pos
  · have hp0 : p1 = 0 := (totalMass_eq_zero_iff p1).mp h0.symm
    subst hp0; rw [udcObjective_zero_init, hvalStar, udcAlgorithmMass_def] at hle_star
    exact not_lt_of_ge hle_star <|
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγ (add_pos ref.hcα ref.hcβ))).mpr
        (by linarith [mul_pos hγ hcStar_pos])
  · have hw := isFeasibleUDCFeedback_empirical hγ hadm hc_pos hfin
    have hlt_real : γ * (ref.cα + ref.cβ) - 2 * γ * cStar <
        udcFeedbackTotalCost ref γ (totalMass p1) (udcEmpiricalFeedbackTrajectory sys p1 U) := by
      calc γ * (ref.cα + ref.cβ) - 2 * γ * cStar
          = cStar * pStar + uotPsi ref γ cStar := (optimalMass_eval ref hγ pStar).symm
        _ < totalMass p1 * pStar + uotPsi ref γ (totalMass p1) :=
            strict_min_mass_objective ref hγ pStar hc_pos.le hne
        _ ≤ totalMass p1 * udcFeedbackInnerCost ref γ
              (udcEmpiricalFeedbackTrajectory sys p1 U) + uotPsi ref γ (totalMass p1) := by
            rw [← udcLiftedCost_toLifted]
            exact add_le_add_left (mul_le_mul_of_nonneg_left (hmin _ hw.toLifted) hc_pos.le) _
        _ = udcFeedbackTotalCost ref γ (totalMass p1)
              (udcEmpiricalFeedbackTrajectory sys p1 U) :=
            (udcFeedbackTotalCost_def _ _ _ _).symm
    have hlt : udcObjective ref sys γ (udcAlgorithmInit ref γ zStar) (udcAlgorithmPolicy zStar) <
        udcObjective ref sys γ p1 U := by
      rw [hvalStar, udcAlgorithmMass_def]
      exact ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hval_nn hlt_real)).mpr
        hlt_real).trans_le ((udcObjective_udcGaussian_eq ref sys hγ hadm hc_pos hfin) ▸
          udcObjective_udcGaussian_le ref γ hadm)
    exact not_lt_of_ge hle_star hlt

end ExistenceAndSynthesis

end Papers.arxiv_2605_04246
