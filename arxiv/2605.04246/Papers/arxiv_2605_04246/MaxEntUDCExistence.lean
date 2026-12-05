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

public import Papers.arxiv_2605_04246.MaxEntUDC

/-!
# Existence of Minimizers, Tightness of Schur Relaxation, and Benchmark for MaxEnt UDC

Formalizes strict determinant monotonicity on the positive-definite cone, parameterized relaxed
objectives unifying the exact variational reduction and literal source formulas, product topology,
closedness, strict feasibility, lower semicontinuity, sublevel compactness, global minimizer
existence and rank-tightness for the convex Schur relaxation, global minimizer existence for
variational MaxEnt UDC, and the two-dimensional `T = 50` benchmark under standard Lean axioms.

## Main declarations
* `det_add_eq_det_mul_det_one_add_sqrt_inv_conj`, `one_lt_det_one_add_of_posSemidef_ne_zero`,
  `det_lt_det_add_of_posDef_posSemidef`, `maxEntRelaxedParamInnerCost`, `maxEntRelaxedInnerCost`,
  `maxEntRelaxedTotalCost`, `maxEntRelaxedParamExtendedCost`, `isClosed_feasibleMaxEntRelaxed`,
  `exists_posDefMaxEntRelaxed`, `lowerSemicontinuous_maxEntRelaxedParamExtendedCost`,
  `isCompact_sublevel_maxEntRelaxedParam`, `exists_minimizer_maxEntRelaxedParam`,
  `exists_minimizer_maxEntRelaxed`, `exists_minimizer_maxEntRelaxedPaper`, `maxEntTightenPerturb`,
  `maxEnt_relaxation_tightParam`, `maxEnt_relaxation_tight`, `maxEnt_relaxation_tight_paper`,
  `exists_minimizer_maxEntUDC`, `maxEntSimSys`, `maxEntSimRef`, `maxEntSim_nonvacuity`.

## Source correspondence
* `\label{subsec:existence:MaxEnt}`, and the unlabeled corollary
  (`sections/5-MaxEnt.tex:129-139`) in `sections/5-MaxEnt.tex` (`arXiv:2605.04246`).
* `\label{subsec:simulation-maxent}`,
  `\label{eq:sim:maxent:reference-measure}` in `sections/6-Numerics.tex` (`arXiv:2605.04246`).
-/
public section
open Filter MeasureTheory ProbabilityTheory InformationTheory Matrix Real Set Topology
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace
namespace Papers.arxiv_2605_04246
section StrictDeterminantMonotonicity
private lemma cfc_sqrt_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M :=
  (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian).eq
private lemma sqrt_mul_inv_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    CFC.sqrt A * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A = B := by
  let R := CFC.sqrt A
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h0 ↦
    hA.det_pos.ne' (by rw [← hRR, Matrix.det_mul, h0, zero_mul])
  have ha : R * (R⁻¹ * B * R⁻¹) * R = (R * R⁻¹) * B * (R⁻¹ * R) := by simp [Matrix.mul_assoc]
  rw [ha, Matrix.mul_nonsing_inv R hR_unit, Matrix.nonsing_inv_mul R hR_unit, Matrix.one_mul,
    Matrix.mul_one]
/-- Square-root congruence `(A + B).det = A.det * (1 + A^{-1/2} B A^{-1/2}).det`. -/
theorem det_add_eq_det_mul_det_one_add_sqrt_inv_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).det = A.det * (1 + (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).det := by
  let R := CFC.sqrt A
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hcong : R * (1 + R⁻¹ * B * R⁻¹) * R = A + B := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR, sqrt_mul_inv_conj hA B]
  rw [← hcong, Matrix.det_mul, Matrix.det_mul, show A.det = R.det * R.det by
    rw [← hRR, Matrix.det_mul]]; ring
/-- Strict determinant inequality `1 < (1 + C).det` for any nonzero positive-semidefinite `C`. -/
theorem one_lt_det_one_add_of_posSemidef_ne_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (hC0 : C ≠ 0) : 1 < (1 + C).det := by
  have h1C : (1 + C).PosDef := PosDef.one.add_posSemidef hC
  have hne : (1 : Matrix (Fin n) (Fin n) ℝ) + C ≠ 1 := fun h ↦
    hC0 (by rw [← add_sub_cancel_left (1 : Matrix (Fin n) (Fin n) ℝ) C, h, sub_self])
  have htan := Matrix.log_det_lt_add_trace_mul_sub h1C PosDef.one hne
  rw [Matrix.det_one, Real.log_one, show (1 : Matrix (Fin n) (Fin n) ℝ) - (1 + C) = -C by abel,
    Matrix.mul_neg, Matrix.trace_neg] at htan
  have htr_nn : 0 ≤ ((1 + C)⁻¹ * C).trace := by
    have hnn := (entry_abs_le_trace_of_posSemidef
      (h1C.inv.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt C))).1
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, cfc_sqrt_transpose C, Matrix.mul_assoc,
      Matrix.trace_mul_comm (CFC.sqrt C) ((1 + C)⁻¹ * CFC.sqrt C), Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self C hC.nonneg] at hnn
  simpa only [Real.exp_zero, Real.exp_log h1C.det_pos] using
    Real.exp_lt_exp.mpr (by linarith : 0 < Real.log (1 + C).det)
/-- **Strict determinant monotonicity**: `A.PosDef`, `B.PosSemidef`, `B ≠ 0` imply
`A.det < (A + B).det`. -/
theorem det_lt_det_add_of_posDef_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) (hB0 : B ≠ 0) : A.det < (A + B).det := by
  have hC : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      cfc_sqrt_transpose A] using hB.mul_mul_conjTranspose_same (CFC.sqrt A)⁻¹
  have hC0 : (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ ≠ 0 := fun hz ↦ hB0 <| by
    rw [← sqrt_mul_inv_conj hA B, hz, Matrix.mul_zero, Matrix.zero_mul]
  rw [det_add_eq_det_mul_det_one_add_sqrt_inv_conj hA B]
  exact lt_mul_of_one_lt_right hA.det_pos (one_lt_det_one_add_of_posSemidef_ne_zero hC hC0)
end StrictDeterminantMonotonicity
section RelaxedExistenceAndTightness
variable {d d' T : ℕ}
/-- Parameterized inner cost unifying exact and literal source MaxEnt UDC relaxations. -/
noncomputable def maxEntRelaxedParamInnerCost [NeZero T] (ref : ReferenceGaussianPair d)
    (α_ent const_ent γ : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) : ℝ :=
  (∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace -
      α_ent * Real.log (z.covU s).det - const_ent)) +
    γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
    γ * udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T))
/-- Unfolding of `maxEntRelaxedParamInnerCost`. -/
theorem maxEntRelaxedParamInnerCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (α_ent const_ent γ : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) :
    maxEntRelaxedParamInnerCost ref α_ent const_ent γ z = (∑ s : Fin (T - 1),
        (‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace -
          α_ent * Real.log (z.covU s).det - const_ent)) +
      γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
      γ * udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T)) := by rfl
/-- Exact Schur-relaxed inner cost matching `maxEntFeedbackInnerCost` on tight trajectories. -/
noncomputable def maxEntRelaxedInnerCost [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) : ℝ :=
  maxEntRelaxedParamInnerCost ref (ε / 2) ((ε / 2) * (d' : ℝ) * (1 + Real.log (2 * Real.pi))) γ z
/-- Unfolding of `maxEntRelaxedInnerCost`. -/
theorem maxEntRelaxedInnerCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) :
    maxEntRelaxedInnerCost ref ε γ z = maxEntRelaxedParamInnerCost ref (ε / 2)
      ((ε / 2) * (d' : ℝ) * (1 + Real.log (2 * Real.pi))) γ z := by rfl
/-- Exact Schur-relaxed total cost `c * maxEntRelaxedInnerCost + uotPsi`. -/
noncomputable def maxEntRelaxedTotalCost [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) : ℝ :=
  c * maxEntRelaxedInnerCost ref ε γ z + uotPsi ref γ c
/-- Unfolding of `maxEntRelaxedTotalCost`. -/
theorem maxEntRelaxedTotalCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) :
    maxEntRelaxedTotalCost ref ε γ c z =
      c * maxEntRelaxedInnerCost ref ε γ z + uotPsi ref γ c := by rfl
/-- Forward MaxEnt lifting preserves the exact inner cost identically. -/
@[simp] theorem maxEntRelaxedInnerCost_toMaxEntLifted [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    maxEntRelaxedInnerCost ref ε γ w.toMaxEntLifted = maxEntFeedbackInnerCost ref ε γ w := by
  rw [maxEntRelaxedInnerCost_def, maxEntRelaxedParamInnerCost_def, maxEntFeedbackInnerCost_def]
  simp only [UDCFeedbackTrajectory.toMaxEntLifted_v, UDCFeedbackTrajectory.toMaxEntLifted_Y,
    UDCFeedbackTrajectory.toMaxEntLifted_covU, UDCFeedbackTrajectory.toMaxEntLifted_m,
    UDCFeedbackTrajectory.toMaxEntLifted_cov]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Forward MaxEnt lifting preserves the exact total cost identically. -/
@[simp] theorem maxEntRelaxedTotalCost_toMaxEntLifted [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    maxEntRelaxedTotalCost ref ε γ c w.toMaxEntLifted = maxEntFeedbackTotalCost ref ε γ c w := by
  rw [maxEntRelaxedTotalCost_def, maxEntFeedbackTotalCost_def,
    maxEntRelaxedInnerCost_toMaxEntLifted]
/-- Inverse lifting preserves the exact inner cost on `IsFeasibleMaxEntReform` trajectories. -/
theorem IsFeasibleMaxEntReform.maxEntFeedbackInnerCost_toFeedback [NeZero T]
    (ref : ReferenceGaussianPair d) (ε γ : ℝ) {sys : LinearControlSystem d d'}
    {z : MaxEntUDCLiftedTrajectory d d' T} (hz : IsFeasibleMaxEntReform sys z) :
    maxEntFeedbackInnerCost ref ε γ z.toFeedback = maxEntRelaxedInnerCost ref ε γ z := by
  rw [← maxEntRelaxedInnerCost_toMaxEntLifted, hz.toFeedback_mem_and_right_inv.2]
/-- Identification of `maxEntReformPaperInnerCost` with `maxEntRelaxedParamInnerCost`. -/
theorem maxEntReformPaperInnerCost_eq_param [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) :
    maxEntReformPaperInnerCost ref ε γ z = maxEntRelaxedParamInnerCost ref ε 0 γ z := by
  rw [maxEntReformPaperInnerCost_def, maxEntRelaxedParamInnerCost_def]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Linearity identity `γ * uotPsi ref γ c = uotPsi ref (γ ^ 2) c`. -/
theorem mul_uotPsi_eq_uotPsi_sq (ref : ReferenceGaussianPair d) (γ c : ℝ) :
    γ * uotPsi ref γ c = uotPsi ref (γ ^ 2) c := by rw [uotPsi_def, uotPsi_def]; ring
/-- Product tuple underlying `MaxEntUDCLiftedTrajectory`. -/
abbrev MaxEntUDCLiftedTuple (d d' T : ℕ) :=
  (Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
    (Fin (T - 1) → Matrix (Fin d') (Fin d') ℝ) × (Fin (T - 1) → EuclideanSpace ℝ (Fin d')) ×
    (Fin (T - 1) → Matrix (Fin d') (Fin d) ℝ) × (Fin (T - 1) → Matrix (Fin d') (Fin d') ℝ)
/-- Canonical bijection between `MaxEntUDCLiftedTrajectory` and `MaxEntUDCLiftedTuple`. -/
def MaxEntUDCLiftedTrajectory.equivTuple :
    MaxEntUDCLiftedTrajectory d d' T ≃ MaxEntUDCLiftedTuple d d' T :=
  ⟨fun z ↦ (z.m, z.cov, z.covU, z.v, z.S, z.Y),
    fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Product topology on `MaxEntUDCLiftedTrajectory` induced via `equivTuple`. -/
instance instTopologicalSpaceMaxEntUDCLiftedTrajectory :
    TopologicalSpace (MaxEntUDCLiftedTrajectory d d' T) :=
  TopologicalSpace.induced MaxEntUDCLiftedTrajectory.equivTuple inferInstance
/-- Homeomorphism between `MaxEntUDCLiftedTrajectory` and `MaxEntUDCLiftedTuple`. -/
def MaxEntUDCLiftedTrajectory.homeomorphTuple :
    MaxEntUDCLiftedTrajectory d d' T ≃ₜ MaxEntUDCLiftedTuple d d' T :=
  ⟨MaxEntUDCLiftedTrajectory.equivTuple, continuous_induced_dom,
    continuous_induced_rng.mpr <| by dsimp [MaxEntUDCLiftedTrajectory.equivTuple]; fun_prop⟩
private lemma cont_equiv :
    Continuous (MaxEntUDCLiftedTrajectory.equivTuple : MaxEntUDCLiftedTrajectory d d' T → _) :=
  continuous_induced_dom
/-- Continuity of `MaxEntUDCLiftedTrajectory.m`. -/
@[fun_prop] theorem continuous_maxEntLifted_m :
    Continuous (MaxEntUDCLiftedTrajectory.m : MaxEntUDCLiftedTrajectory d d' T → _) :=
  continuous_fst.comp cont_equiv
/-- Continuity of `MaxEntUDCLiftedTrajectory.cov`. -/
@[fun_prop] theorem continuous_maxEntLifted_cov :
    Continuous (MaxEntUDCLiftedTrajectory.cov : MaxEntUDCLiftedTrajectory d d' T → _) :=
  continuous_fst.comp (continuous_snd.comp cont_equiv)
/-- Continuity of `MaxEntUDCLiftedTrajectory.covU`. -/
@[fun_prop] theorem continuous_maxEntLifted_covU :
    Continuous (MaxEntUDCLiftedTrajectory.covU : MaxEntUDCLiftedTrajectory d d' T → _) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp cont_equiv))
/-- Continuity of `MaxEntUDCLiftedTrajectory.v`. -/
@[fun_prop] theorem continuous_maxEntLifted_v :
    Continuous (MaxEntUDCLiftedTrajectory.v : MaxEntUDCLiftedTrajectory d d' T → _) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp cont_equiv)))
/-- Continuity of `MaxEntUDCLiftedTrajectory.S`. -/
@[fun_prop] theorem continuous_maxEntLifted_S :
    Continuous (MaxEntUDCLiftedTrajectory.S : MaxEntUDCLiftedTrajectory d d' T → _) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp cont_equiv))))
/-- Continuity of `MaxEntUDCLiftedTrajectory.Y`. -/
@[fun_prop] theorem continuous_maxEntLifted_Y :
    Continuous (MaxEntUDCLiftedTrajectory.Y : MaxEntUDCLiftedTrajectory d d' T → _) :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp cont_equiv))))
/-- Closedness of the relaxed feasible set `{z | IsFeasibleMaxEntRelaxed sys z}`. -/
theorem isClosed_feasibleMaxEntRelaxed (sys : LinearControlSystem d d') :
    IsClosed {z : MaxEntUDCLiftedTrajectory d d' T | IsFeasibleMaxEntRelaxed sys z} := by
  simp only [isFeasibleMaxEntRelaxed_iff, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun s ↦ ?_).inter ((isClosed_iInter fun s ↦ ?_).inter
    (isClosed_iInter fun s ↦ ?_))
  · exact isClosed_eq ((continuous_apply (stepNextIdx s)).comp continuous_maxEntLifted_m)
      ((sys.A.toEuclideanLin.toContinuousLinearMap.continuous.comp
        ((continuous_apply (stepCurrIdx s)).comp continuous_maxEntLifted_m)).add
        (sys.B.toEuclideanLin.toContinuousLinearMap.continuous.comp
          ((continuous_apply s).comp continuous_maxEntLifted_v)))
  · exact isClosed_eq ((continuous_apply (stepNextIdx s)).comp continuous_maxEntLifted_cov)
      (by fun_prop)
  · refine IsClosed.preimage (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
      isClosed_setOfPred_posSemidef
    rcases i with i | i <;> rcases j with j | j <;> simp only [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply] <;> fun_prop
/-- Strict feasibility of `IsPosDefMaxEntRelaxed` (`m = 0, v = 0, S = 0, Y = 0, covU = 1`). -/
theorem exists_posDefMaxEntRelaxed [NeZero T] (sys : LinearControlSystem d d') :
    ∃ z₀ : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z₀ := by
  let covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ :=
    Nat.rec 1 fun _ prev ↦ sys.A * prev * sys.Aᵀ + sys.B * sys.Bᵀ
  let z₀ : MaxEntUDCLiftedTrajectory d d' T := ⟨0, fun t ↦ covSeq t.val, fun _ ↦ 1, 0, 0, 0⟩
  have hpsd_seq : ∀ n : ℕ, (covSeq n).PosSemidef := Nat.rec PosDef.one.posSemidef fun n ih ↦
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ih.mul_mul_conjTranspose_same sys.A : (sys.A * covSeq n * sys.Aᵀ).PosSemidef).add
      (by simpa [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (PosSemidef.one (n := Fin d') (R := ℝ)).mul_mul_conjTranspose_same sys.B)
  have hfeas : IsFeasibleMaxEntRelaxed sys z₀ :=
    ⟨fun _ ↦ by simp [z₀], fun _ ↦ by simp [z₀, covSeq], fun _ ↦ by
      simp only [z₀, Pi.zero_apply, Matrix.transpose_zero]
      exact Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨PosSemidef.zero, hpsd_seq _⟩⟩
  have hU : ∀ s : Fin (T - 1), (z₀.covU s).PosDef := fun _ ↦ PosDef.one
  exact ⟨z₀, hfeas, PosDef.one, posDef_cov_of_feasibleMaxEntRelaxed hfeas PosDef.one hU _, hU⟩
/-- Extended-real parameterized relaxed cost using `Matrix.negLogDetEReal` barriers. -/
noncomputable def maxEntRelaxedParamExtendedCost [NeZero T] (ref : ReferenceGaussianPair d)
    (α_ent const_ent γ : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) : EReal :=
  (((∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace - const_ent)) +
      γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
      γ * 2⁻¹ * ((ref.covα⁻¹ * z.cov (initialIdx T)).trace +
        (ref.covβ⁻¹ * z.cov (terminalIdx T)).trace) : ℝ) : EReal) +
    ((γ * 2⁻¹ : ℝ) : EReal) * Matrix.negLogDetEReal (z.cov (initialIdx T)) +
    ((γ * 2⁻¹ : ℝ) : EReal) * Matrix.negLogDetEReal (z.cov (terminalIdx T)) +
    ∑ s : Fin (T - 1), (α_ent : EReal) * Matrix.negLogDetEReal (z.covU s)
/-- Unfolding of `maxEntRelaxedParamExtendedCost`. -/
theorem maxEntRelaxedParamExtendedCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (α_ent const_ent γ : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) :
    maxEntRelaxedParamExtendedCost ref α_ent const_ent γ z =
      (((∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace - const_ent)) +
          γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
          γ * 2⁻¹ * ((ref.covα⁻¹ * z.cov (initialIdx T)).trace +
            (ref.covβ⁻¹ * z.cov (terminalIdx T)).trace) : ℝ) : EReal) +
        ((γ * 2⁻¹ : ℝ) : EReal) * Matrix.negLogDetEReal (z.cov (initialIdx T)) +
        ((γ * 2⁻¹ : ℝ) : EReal) * Matrix.negLogDetEReal (z.cov (terminalIdx T)) +
        ∑ s : Fin (T - 1), (α_ent : EReal) * Matrix.negLogDetEReal (z.covU s) := by rfl
private lemma ereal_coe_sum_ex {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ((f i : ℝ) : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert, ← EReal.coe_add]
private lemma coe_mul_negLogDetEReal_ne_bot {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (M : Matrix (Fin n) (Fin n) ℝ) : (a : EReal) * Matrix.negLogDetEReal M ≠ ⊥ := by
  rcases ha.eq_or_lt with rfl | hpos; · simp
  by_cases hM : M.PosDef
  · rw [Matrix.negLogDetEReal_of_posDef hM, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  · rw [Matrix.negLogDetEReal_of_not_posDef hM, EReal.coe_mul_top_of_pos hpos]; exact top_ne_bot
private lemma ereal_sum_ne_bot_ex {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ne_eq, EReal.add_eq_bot_iff, not_or]
    exact ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩
/-- On `PosDef` barrier covariances, `maxEntRelaxedParamExtendedCost` equals inner cost. -/
@[simp] theorem maxEntRelaxedParamExtendedCost_of_posDef [NeZero T]
    (ref : ReferenceGaussianPair d) (α_ent const_ent γ : ℝ) {z : MaxEntUDCLiftedTrajectory d d' T}
    (h₁ : (z.cov (initialIdx T)).PosDef) (hT : (z.cov (terminalIdx T)).PosDef)
    (hU : ∀ s : Fin (T - 1), (z.covU s).PosDef) :
    maxEntRelaxedParamExtendedCost ref α_ent const_ent γ z =
      ((maxEntRelaxedParamInnerCost ref α_ent const_ent γ z : ℝ) : EReal) := by
  rw [maxEntRelaxedParamExtendedCost_def, Matrix.negLogDetEReal_of_posDef h₁,
    Matrix.negLogDetEReal_of_posDef hT, ← EReal.coe_mul, ← EReal.coe_mul,
    show (∑ s : Fin (T - 1), (α_ent : EReal) * Matrix.negLogDetEReal (z.covU s)) =
      ((∑ s : Fin (T - 1), α_ent * (-Real.log (z.covU s).det) : ℝ) : EReal) by
      rw [← ereal_coe_sum_ex]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.negLogDetEReal_of_posDef (hU s), ← EReal.coe_mul],
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]; congr 1
  rw [maxEntRelaxedParamInnerCost_def, udcEndpointCovCost_def]
  have hs : (∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace - const_ent)) +
      (∑ s : Fin (T - 1), α_ent * (-Real.log (z.covU s).det)) =
      ∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace -
        α_ent * Real.log (z.covU s).det - const_ent) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith
private lemma ereal_add_eq_top {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (h : a = ⊤ ∨ b = ⊤) :
    a + b = ⊤ := h.elim (· ▸ EReal.top_add_of_ne_bot hb) (· ▸ EReal.add_top_of_ne_bot ha)
/-- When `0 < α_ent`, `0 < γ`, and any barrier fails `PosDef`, extended cost equals `⊤`. -/
theorem maxEntRelaxedParamExtendedCost_eq_top_of_not_posDef [NeZero T]
    (ref : ReferenceGaussianPair d) {α_ent : ℝ} (hα : 0 < α_ent) (const_ent : ℝ) {γ : ℝ}
    (hγ : 0 < γ) {z : MaxEntUDCLiftedTrajectory d d' T}
    (hnot : ¬ ((z.cov (initialIdx T)).PosDef ∧ (z.cov (terminalIdx T)).PosDef ∧
      ∀ s : Fin (T - 1), (z.covU s).PosDef)) :
    maxEntRelaxedParamExtendedCost ref α_ent const_ent γ z = ⊤ := by
  have hc : 0 < γ * 2⁻¹ := by positivity
  have hnb1 := coe_mul_negLogDetEReal_ne_bot hc.le (z.cov (initialIdx T))
  have hnbT := coe_mul_negLogDetEReal_ne_bot hc.le (z.cov (terminalIdx T))
  have hnbU := ereal_sum_ne_bot_ex Finset.univ fun s : Fin (T - 1) ↦ fun _ ↦
    coe_mul_negLogDetEReal_ne_bot hα.le (z.covU s)
  have hadd_nb : ∀ {a b : EReal}, a ≠ ⊥ → b ≠ ⊥ → a + b ≠ ⊥ := fun ha hb h ↦
    (EReal.add_eq_bot_iff.mp h).elim ha hb
  rw [maxEntRelaxedParamExtendedCost_def]
  refine ereal_add_eq_top (hadd_nb (hadd_nb (EReal.coe_ne_bot _) hnb1) hnbT) hnbU ?_
  by_cases h₁ : (z.cov (initialIdx T)).PosDef
  · by_cases hT : (z.cov (terminalIdx T)).PosDef
    · right; push Not at hnot; obtain ⟨s₀, hs₀⟩ := hnot h₁ hT
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
        Matrix.negLogDetEReal_of_not_posDef hs₀, EReal.coe_mul_top_of_pos hα,
        EReal.top_add_of_ne_bot (ereal_sum_ne_bot_ex _ fun _ _ ↦
          coe_mul_negLogDetEReal_ne_bot hα.le _)]
    · left; refine ereal_add_eq_top (hadd_nb (EReal.coe_ne_bot _) hnb1) hnbT (Or.inr ?_)
      rw [Matrix.negLogDetEReal_of_not_posDef hT, EReal.coe_mul_top_of_pos hc]
  · left; refine ereal_add_eq_top (hadd_nb (EReal.coe_ne_bot _) hnb1) hnbT (Or.inl ?_)
    refine ereal_add_eq_top (EReal.coe_ne_bot _) hnb1 (Or.inr ?_)
    rw [Matrix.negLogDetEReal_of_not_posDef h₁, EReal.coe_mul_top_of_pos hc]
private lemma lsc_add_ne_bot {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf : LowerSemicontinuous f ∧ ∀ x, f x ≠ ⊥) (hg : LowerSemicontinuous g ∧ ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) ∧ ∀ x, f x + g x ≠ ⊥ :=
  ⟨hf.1.add' hg.1 fun x ↦ EReal.continuousAt_add (Or.inr (hg.2 x)) (Or.inl (hf.2 x)),
    fun x h ↦ (EReal.add_eq_bot_iff.mp h).elim (hf.2 x) (hg.2 x)⟩
private lemma lsc_coe_mul_negLogDetEReal {X : Type*} [TopologicalSpace X] {n : ℕ} {a : ℝ}
    (ha : 0 ≤ a) {φ : X → Matrix (Fin n) (Fin n) ℝ} (hφ : Continuous φ) :
    LowerSemicontinuous (fun x ↦ (a : EReal) * Matrix.negLogDetEReal (φ x)) ∧
      ∀ x, (a : EReal) * Matrix.negLogDetEReal (φ x) ≠ ⊥ := by
  refine ⟨?_, fun _ ↦ coe_mul_negLogDetEReal_ne_bot ha _⟩
  rcases ha.eq_or_lt with rfl | hpos
  · simp only [EReal.coe_zero, zero_mul]; exact lowerSemicontinuous_const
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y using EReal.rec with
    | bot => convert isClosed_empty; ext x; simp [coe_mul_negLogDetEReal_ne_bot hpos.le]
    | top => convert isClosed_univ; ext x; simp
    | coe r =>
      rw [show (fun x ↦ (a : EReal) * Matrix.negLogDetEReal (φ x)) ⁻¹' Set.Iic (r : EReal) =
          φ ⁻¹' (Matrix.negLogDetEReal ⁻¹' Set.Iic ((r / a : ℝ) : EReal)) by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic]; by_cases hpd : (φ x).PosDef
        · rw [Matrix.negLogDetEReal_of_posDef hpd, ← EReal.coe_mul, EReal.coe_le_coe_iff,
            EReal.coe_le_coe_iff, le_div_iff₀' hpos]
        · rw [Matrix.negLogDetEReal_of_not_posDef hpd, EReal.coe_mul_top_of_pos hpos]; simp]
      exact IsClosed.preimage hφ (Matrix.lowerSemicontinuous_negLogDetEReal.isClosed_preimage _)
/-- Lower semicontinuity of `maxEntRelaxedParamExtendedCost` for `0 ≤ α_ent` and `0 ≤ γ`. -/
theorem lowerSemicontinuous_maxEntRelaxedParamExtendedCost [NeZero T]
    (ref : ReferenceGaussianPair d) {α_ent : ℝ} (hα : 0 ≤ α_ent) (const_ent : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    LowerSemicontinuous (maxEntRelaxedParamExtendedCost ref α_ent const_ent γ :
      MaxEntUDCLiftedTrajectory d d' T → EReal) := by
  have hc : 0 ≤ γ * 2⁻¹ := by positivity
  have hm1 : Continuous fun z : MaxEntUDCLiftedTrajectory d d' T ↦ z.m (initialIdx T) - ref.mα :=
    ((continuous_apply (initialIdx T)).comp continuous_maxEntLifted_m).sub continuous_const
  have hmT : Continuous fun z : MaxEntUDCLiftedTrajectory d d' T ↦ z.m (terminalIdx T) - ref.mβ :=
    ((continuous_apply (terminalIdx T)).comp continuous_maxEntLifted_m).sub continuous_const
  have hmean : Continuous fun z : MaxEntUDCLiftedTrajectory d d' T ↦
      udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) := by
    simp only [udcEndpointMeanCost_def]
    exact (continuous_const.mul (hm1.inner
      (ref.covα⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp hm1))).add
      (continuous_const.mul (hmT.inner
        (ref.covβ⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp hmT)))
  have hlin_cont : Continuous fun z : MaxEntUDCLiftedTrajectory d d' T ↦
      (∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace - const_ent)) +
        γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
        γ * 2⁻¹ * ((ref.covα⁻¹ * z.cov (initialIdx T)).trace +
          (ref.covβ⁻¹ * z.cov (terminalIdx T)).trace) := by fun_prop
  have hsum_lsc : ∀ S : Finset (Fin (T - 1)),
      LowerSemicontinuous (fun z : MaxEntUDCLiftedTrajectory d d' T ↦
        ∑ s ∈ S, (α_ent : EReal) * Matrix.negLogDetEReal (z.covU s)) ∧
      ∀ z : MaxEntUDCLiftedTrajectory d d' T,
        (∑ s ∈ S, (α_ent : EReal) * Matrix.negLogDetEReal (z.covU s)) ≠ ⊥ := fun S ↦ by
    classical induction S using Finset.induction_on with
    | empty => simp [lowerSemicontinuous_const]
    | insert s S hs ih =>
      simp_rw [Finset.sum_insert hs]
      exact lsc_add_ne_bot (lsc_coe_mul_negLogDetEReal hα
        ((continuous_apply s).comp continuous_maxEntLifted_covU)) ih
  exact (lsc_add_ne_bot (lsc_add_ne_bot (lsc_add_ne_bot
    ⟨(continuous_coe_real_ereal.comp hlin_cont).lowerSemicontinuous, fun _ ↦ EReal.coe_ne_bot _⟩
    (lsc_coe_mul_negLogDetEReal hc ((continuous_apply (initialIdx T)).comp
      continuous_maxEntLifted_cov)))
    (lsc_coe_mul_negLogDetEReal hc ((continuous_apply (terminalIdx T)).comp
      continuous_maxEntLifted_cov))) (hsum_lsc Finset.univ)).1
/-- **Compactness of sublevel sets of the parameterized relaxed MaxEnt UDC objective**. -/
theorem isCompact_sublevel_maxEntRelaxedParam [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {α_ent : ℝ} (hα : 0 < α_ent) (const_ent : ℝ)
    {γ : ℝ} (hγ : 0 < γ) (C : ℝ) :
    IsCompact {z : MaxEntUDCLiftedTrajectory d d' T | IsFeasibleMaxEntRelaxed sys z ∧
      maxEntRelaxedParamExtendedCost ref α_ent const_ent γ z ≤ (C : EReal)} := by
  have hclosed : IsClosed {z : MaxEntUDCLiftedTrajectory d d' T | IsFeasibleMaxEntRelaxed sys z ∧
      maxEntRelaxedParamExtendedCost ref α_ent const_ent γ z ≤ (C : EReal)} :=
    (isClosed_feasibleMaxEntRelaxed sys).inter
      ((lowerSemicontinuous_maxEntRelaxedParamExtendedCost ref hα.le const_ent hγ.le
        ).isClosed_preimage (C : EReal))
  let Pu : Matrix (Fin d') (Fin d') ℝ := (2 * α_ent) • 1
  have hPu : Pu.PosDef := PosDef.one.smul (by positivity)
  have hPu_inv : Pu⁻¹ = (2 * α_ent)⁻¹ • (1 : Matrix (Fin d') (Fin d') ℝ) :=
    Matrix.inv_eq_right_inv <| by
      dsimp only [Pu]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        mul_inv_cancel₀ (by positivity), one_smul, Matrix.mul_one]
  let u_low : ℝ := α_ent * ((d' : ℝ) - Real.log Pu.det) - const_ent
  let C_udc : ℝ := 2 * (C - ((T - 1 : ℕ) : ℝ) * u_low)
  let S_low : ℝ := 2⁻¹ * (((d : ℝ) - Real.log ref.covα.det) + ((d : ℝ) - Real.log ref.covβ.det))
  let B_U : ℝ := max (C_udc - 2 * γ * S_low) 0
  let φ : UDCLiftedTrajectory d d' T × (Fin (T - 1) → Matrix (Fin d') (Fin d') ℝ) →
      MaxEntUDCLiftedTrajectory d d' T :=
    fun p ↦ ⟨p.1.m, p.1.cov, p.2, p.1.v, p.1.S, fun s ↦ p.1.Y s - p.2 s⟩
  have hφ_cont : Continuous φ := continuous_induced_rng.mpr <| by
    dsimp [MaxEntUDCLiftedTrajectory.equivTuple, φ]; fun_prop
  have hK := (isCompact_sublevel_udcLifted (T := T) ref sys (by positivity : 0 < 2 * γ)
    C_udc).prod (isCompact_univ_pi fun _ : Fin (T - 1) ↦
      isCompact_matrixBox (p := d') (q := d') B_U)
  refine IsCompact.of_isClosed_subset (hK.image hφ_cont) hclosed fun z ⟨hzF, hz_le⟩ ↦ ?_
  have hpd_all : (z.cov (initialIdx T)).PosDef ∧ (z.cov (terminalIdx T)).PosDef ∧
      ∀ s : Fin (T - 1), (z.covU s).PosDef := by
    by_contra hnot
    rw [maxEntRelaxedParamExtendedCost_eq_top_of_not_posDef ref hα const_ent hγ hnot] at hz_le
    exact (EReal.coe_lt_top C).not_ge hz_le
  obtain ⟨hpd₁, hpdT, hpdU⟩ := hpd_all
  have hcost_le : maxEntRelaxedParamInnerCost ref α_ent const_ent γ z ≤ C := by
    rwa [maxEntRelaxedParamExtendedCost_of_posDef ref α_ent const_ent γ hpd₁ hpdT hpdU,
      EReal.coe_le_coe_iff] at hz_le
  let u : UDCLiftedTrajectory d d' T := ⟨z.m, z.cov, z.v, z.S, fun s ↦ z.Y s + z.covU s⟩
  have huF : IsFeasibleUDCLifted sys u := ⟨hzF.mean_step, hzF.cov_step, fun s ↦ by
    have hblk : Matrix.fromBlocks (z.Y s + z.covU s) (z.S s) (z.S s)ᵀ (z.cov (stepCurrIdx s)) =
        Matrix.fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ (z.cov (stepCurrIdx s)) +
          Matrix.fromBlocks (z.covU s) 0 0 0 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
    rw [show u.Y s = z.Y s + z.covU s from rfl, show u.S s = z.S s from rfl,
      show u.cov (stepCurrIdx s) = z.cov (stepCurrIdx s) from rfl, hblk]
    exact (hzF.lmi s).add
      (Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨(hpdU s).posSemidef, PosSemidef.zero⟩)⟩
  have hY_nn : ∀ s : Fin (T - 1), 0 ≤ (z.Y s).trace := fun s ↦ by
    have h := (hzF.lmi s).mul_mul_conjTranspose_same (rowPair (1 : Matrix (Fin d') (Fin d') ℝ) 0)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, rowPair_mul_fromBlocks_mul_transpose] at h
    exact (entry_abs_le_trace_of_posSemidef (by simpa using h)).1
  have hstep_low : ∀ s : Fin (T - 1), 2⁻¹ * (‖z.v s‖ ^ 2 + (z.Y s + z.covU s).trace) + u_low ≤
      ‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace -
        α_ent * Real.log (z.covU s).det - const_ent := fun s ↦ by
    have hb := (trace_inv_mul_sub_log_det_bounds hPu (hpdU s)).1
    simp only [Fintype.card_fin, hPu_inv, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul] at hb
    have hmul := mul_le_mul_of_nonneg_left hb hα.le
    have hhalf : α_ent * ((2 * α_ent)⁻¹ * (z.covU s).trace) = 2⁻¹ * (z.covU s).trace := by
      field_simp [hα.ne']
    rw [Matrix.trace_add]; dsimp [u_low]; linarith [sq_nonneg ‖z.v s‖, hY_nn s]
  have hsum_low : 2⁻¹ * (∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s + z.covU s).trace)) +
      ((T - 1 : ℕ) : ℝ) * u_low ≤ ∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace +
        (z.covU s).trace - α_ent * Real.log (z.covU s).det - const_ent) := by
    have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hstep_low s
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
  have hu_cost : udcLiftedCost ref (2 * γ) u ≤ C_udc := by
    rw [udcLiftedCost_def, maxEntRelaxedParamInnerCost_def] at *; dsimp [u, C_udc]; linarith
  have hα_bds := (trace_inv_mul_sub_log_det_bounds ref.hcovα hpd₁).1
  have hβ_bds := (trace_inv_mul_sub_log_det_bounds ref.hcovβ hpdT).1
  simp only [Fintype.card_fin] at hα_bds hβ_bds
  have hS_low : S_low ≤
      udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T)) := by
    rw [udcEndpointCovCost_def]; dsimp [S_low]; linarith
  have hM_nn := udcEndpointMeanCost_nonneg ref (z.m (initialIdx T)) (z.m (terminalIdx T))
  refine ⟨(u, z.covU), ⟨⟨huF, ?_⟩, fun s _ i j ↦ ?_⟩,
    MaxEntUDCLiftedTrajectory.ext rfl rfl rfl rfl rfl
      (funext fun s ↦ add_sub_cancel_right (z.Y s) (z.covU s))⟩
  · rwa [udcLiftedExtendedCost_of_posDef ref (2 * γ) hpd₁ hpdT, EReal.coe_le_coe_iff]
  · have hs := Finset.single_le_sum (fun k _ ↦ by
        rw [Matrix.trace_add]; exact add_nonneg (sq_nonneg _)
          (add_nonneg (hY_nn k) (entry_abs_le_trace_of_posSemidef (hpdU k).posSemidef).1) :
        ∀ k ∈ Finset.univ, 0 ≤ ‖z.v k‖ ^ 2 + (z.Y k + z.covU k).trace) (Finset.mem_univ s)
    rw [udcLiftedCost_def] at hu_cost; dsimp [u] at hu_cost; rw [Matrix.trace_add] at hs
    have h2S := mul_le_mul_of_nonneg_left hS_low (by positivity : (0 : ℝ) ≤ 2 * γ)
    have htrU_sub : (z.covU s).trace ≤ C_udc - 2 * γ * S_low := by
      linarith [sq_nonneg ‖z.v s‖, hY_nn s, mul_nonneg hγ.le hM_nn]
    exact abs_le.mp (((entry_abs_le_trace_of_posSemidef (hpdU s).posSemidef).2.2 i j).trans
      (htrU_sub.trans (le_max_left _ _)))
/-- **Existence of an inner minimizer for the parameterized relaxed MaxEnt UDC subproblem**. -/
theorem exists_minimizer_maxEntRelaxedParam [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {α_ent : ℝ} (hα : 0 < α_ent) (const_ent : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ zStar : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys zStar ∧
      (∀ z : MaxEntUDCLiftedTrajectory d d' T, IsFeasibleMaxEntRelaxed sys z →
        maxEntRelaxedParamExtendedCost ref α_ent const_ent γ zStar ≤
          maxEntRelaxedParamExtendedCost ref α_ent const_ent γ z) ∧
      ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
        maxEntRelaxedParamInnerCost ref α_ent const_ent γ zStar ≤
          maxEntRelaxedParamInnerCost ref α_ent const_ent γ z := by
  obtain ⟨z₀, hz₀⟩ := exists_posDefMaxEntRelaxed (T := T) sys
  let C₀ := maxEntRelaxedParamInnerCost ref α_ent const_ent γ z₀
  set S₀ := {z : MaxEntUDCLiftedTrajectory d d' T | IsFeasibleMaxEntRelaxed sys z ∧
    maxEntRelaxedParamExtendedCost ref α_ent const_ent γ z ≤ (C₀ : EReal)}
  have hz₀_mem : z₀ ∈ S₀ := ⟨hz₀.feasible, by
    rw [maxEntRelaxedParamExtendedCost_of_posDef ref α_ent const_ent γ
      hz₀.posDef_cov_init hz₀.posDef_cov_term hz₀.posDef_covU]⟩
  obtain ⟨zStar, ⟨hzStarF, hzStar_le⟩, hzStar_min⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨z₀, hz₀_mem⟩ (isCompact_sublevel_maxEntRelaxedParam ref sys hα const_ent hγ C₀)
    ((lowerSemicontinuous_maxEntRelaxedParamExtendedCost ref hα.le const_ent
      hγ.le).lowerSemicontinuousOn S₀)
  have hpd : (zStar.cov (initialIdx T)).PosDef ∧ (zStar.cov (terminalIdx T)).PosDef ∧
      ∀ s : Fin (T - 1), (zStar.covU s).PosDef := by
    by_contra hnot; exact (EReal.coe_lt_top C₀).not_ge
      (maxEntRelaxedParamExtendedCost_eq_top_of_not_posDef ref hα const_ent hγ hnot ▸ hzStar_le)
  have hext_min : ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsFeasibleMaxEntRelaxed sys z →
      maxEntRelaxedParamExtendedCost ref α_ent const_ent γ zStar ≤
        maxEntRelaxedParamExtendedCost ref α_ent const_ent γ z := fun z hz ↦
    if hle : maxEntRelaxedParamExtendedCost ref α_ent const_ent γ z ≤ (C₀ : EReal) then
      hzStar_min ⟨hz, hle⟩ else hzStar_le.trans (not_le.mp hle).le
  refine ⟨zStar, ⟨hzStarF, hpd.1, hpd.2.1, hpd.2.2⟩, hext_min, fun z hz ↦ ?_⟩
  have h := hext_min z hz.feasible
  rwa [maxEntRelaxedParamExtendedCost_of_posDef ref α_ent const_ent γ hpd.1 hpd.2.1 hpd.2.2,
    maxEntRelaxedParamExtendedCost_of_posDef ref α_ent const_ent γ
      hz.posDef_cov_init hz.posDef_cov_term hz.posDef_covU, EReal.coe_le_coe_iff] at h
/-- **Existence of a joint minimizer `(cStar, zStar)` for exact relaxed MaxEnt UDC**. -/
theorem exists_minimizer_maxEntRelaxed [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ (cStar : ℝ) (zStar : MaxEntUDCLiftedTrajectory d d' T),
      0 < cStar ∧ IsPosDefMaxEntRelaxed sys zStar ∧
      cStar = optimalMassFormula ref γ (maxEntRelaxedInnerCost ref ε γ zStar) ∧
      (∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
        maxEntRelaxedInnerCost ref ε γ zStar ≤ maxEntRelaxedInnerCost ref ε γ z) ∧
      ∀ c ≥ 0, ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
        maxEntRelaxedTotalCost ref ε γ cStar zStar ≤ maxEntRelaxedTotalCost ref ε γ c z := by
  obtain ⟨zStar, hzStar, _, hmin⟩ := exists_minimizer_maxEntRelaxedParam (T := T) ref sys
    (half_pos hε) ((ε / 2) * (d' : ℝ) * (1 + Real.log (2 * Real.pi))) hγ
  have hmin' : ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
      maxEntRelaxedInnerCost ref ε γ zStar ≤ maxEntRelaxedInnerCost ref ε γ z := fun z hz ↦ by
    simp_rw [maxEntRelaxedInnerCost_def]; exact hmin z hz
  set pStar := maxEntRelaxedInnerCost ref ε γ zStar
  refine ⟨optimalMassFormula ref γ pStar, zStar, optimalMassFormula_pos ref γ pStar, hzStar, rfl,
    hmin', fun c hc z hz ↦ ?_⟩
  simp_rw [maxEntRelaxedTotalCost_def]
  exact (optimalMass_le_mass_objective ref hγ pStar hc).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hmin' z hz) hc) _)
/-- **Existence of a joint minimizer `(cStar, zStar)` for literal source relaxed MaxEnt UDC**. -/
theorem exists_minimizer_maxEntRelaxedPaper [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ (cStar : ℝ) (zStar : MaxEntUDCLiftedTrajectory d d' T),
      0 < cStar ∧ IsPosDefMaxEntRelaxed sys zStar ∧
      cStar = optimalMassFormula ref (γ ^ 2) (maxEntReformPaperInnerCost ref ε γ zStar) ∧
      (∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
        maxEntReformPaperInnerCost ref ε γ zStar ≤ maxEntReformPaperInnerCost ref ε γ z) ∧
      ∀ c ≥ 0, ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
        maxEntReformPaperTotalCost ref ε γ cStar zStar ≤
          maxEntReformPaperTotalCost ref ε γ c z := by
  obtain ⟨zStar, hzStar, _, hmin⟩ := exists_minimizer_maxEntRelaxedParam (T := T) ref sys hε 0 hγ
  have hmin' : ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
      maxEntReformPaperInnerCost ref ε γ zStar ≤ maxEntReformPaperInnerCost ref ε γ z :=
    fun z hz ↦ by simp_rw [maxEntReformPaperInnerCost_eq_param]; exact hmin z hz
  set pStar := maxEntReformPaperInnerCost ref ε γ zStar
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  refine ⟨optimalMassFormula ref (γ ^ 2) pStar, zStar, optimalMassFormula_pos ref (γ ^ 2) pStar,
    hzStar, rfl, hmin', fun c hc z hz ↦ ?_⟩
  simp_rw [maxEntReformPaperTotalCost_def, mul_uotPsi_eq_uotPsi_sq]
  exact (optimalMass_le_mass_objective ref hγ2 pStar hc).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hmin' z hz) hc) _)
/-- Single-step perturbation shifting `Δ_τ = Y_τ - S_τ Σ_τ⁻¹ S_τᵀ` from `Y_τ` into `covU_τ`. -/
noncomputable def maxEntTightenPerturb (z : MaxEntUDCLiftedTrajectory d d' T)
    (τ : Fin (T - 1)) : MaxEntUDCLiftedTrajectory d d' T :=
  let Δ := z.Y τ - z.S τ * (z.cov (stepCurrIdx τ))⁻¹ * (z.S τ)ᵀ
  ⟨z.m, z.cov, Function.update z.covU τ (z.covU τ + Δ), z.v, z.S,
    Function.update z.Y τ (z.Y τ - Δ)⟩
/-- Unfolding of `maxEntTightenPerturb`. -/
theorem maxEntTightenPerturb_def (z : MaxEntUDCLiftedTrajectory d d' T) (τ : Fin (T - 1)) :
    maxEntTightenPerturb z τ =
      let Δ := z.Y τ - z.S τ * (z.cov (stepCurrIdx τ))⁻¹ * (z.S τ)ᵀ
      ⟨z.m, z.cov, Function.update z.covU τ (z.covU τ + Δ), z.v, z.S,
        Function.update z.Y τ (z.Y τ - Δ)⟩ := by rfl
/-- **Parameterized Schur-relaxation tightness theorem**: for `0 < α_ent`, every minimizer `zStar`
of `maxEntRelaxedParamInnerCost` over `IsPosDefMaxEntRelaxed` satisfies
`∀ s, zStar.Y s = zStar.S s * (zStar.cov (stepCurrIdx s))⁻¹ * (zStar.S s)ᵀ`. -/
theorem maxEnt_relaxation_tightParam [NeZero T] (ref : ReferenceGaussianPair d)
    {sys : LinearControlSystem d d'} {α_ent : ℝ} (hα : 0 < α_ent) (const_ent γ : ℝ)
    {zStar : MaxEntUDCLiftedTrajectory d d' T} (hzStar : IsPosDefMaxEntRelaxed sys zStar)
    (hmin : ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
      maxEntRelaxedParamInnerCost ref α_ent const_ent γ zStar ≤
        maxEntRelaxedParamInnerCost ref α_ent const_ent γ z) :
    IsFeasibleMaxEntReform sys zStar := by
  refine ⟨hzStar, fun τ ↦ ?_⟩
  set Sc := zStar.cov (stepCurrIdx τ)
  have hSc : Sc.PosDef := hzStar.posDef_cov (stepCurrIdx τ)
  obtain ⟨_, _, hΔ_psd⟩ :=
    Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp (hzStar.feasible.lmi τ)
  rw [Matrix.hermitianPseudoInverse_of_posDef hSc] at hΔ_psd
  set Δ := zStar.Y τ - zStar.S τ * Sc⁻¹ * (zStar.S τ)ᵀ
  by_contra hne; have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hne
  set z' := maxEntTightenPerturb zStar τ
  have hYU_sum : ∀ s : Fin (T - 1), z'.Y s + z'.covU s = zStar.Y s + zStar.covU s := fun s ↦ by
    rcases eq_or_ne s τ with rfl | hs
    · simp [z', maxEntTightenPerturb]; abel
    · simp [z', maxEntTightenPerturb, Function.update_of_ne hs]
  have hz'_pd : IsPosDefMaxEntRelaxed sys z' := by
    refine ⟨⟨hzStar.feasible.mean_step, fun s ↦ ?_, fun s ↦ ?_⟩,
      hzStar.posDef_cov_init, hzStar.posDef_cov_term, fun s ↦ ?_⟩
    · have hsum := hYU_sum s; dsimp only [z', maxEntTightenPerturb] at hsum ⊢
      rw [hsum]; exact hzStar.feasible.cov_step s
    · rcases eq_or_ne τ s with rfl | hs
      · dsimp only [z', maxEntTightenPerturb]; rw [Function.update_self, sub_sub_cancel]
        refine Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mpr
          ⟨hSc.posSemidef, ?_, ?_⟩
        · rw [Matrix.one_sub_mul_hermitianPseudoInverse_of_posDef hSc, Matrix.mul_zero]
        · rw [Matrix.hermitianPseudoInverse_of_posDef hSc, sub_self]; exact PosSemidef.zero
      · dsimp only [z', maxEntTightenPerturb]; rw [Function.update_of_ne hs.symm]
        exact hzStar.feasible.lmi s
    · rcases eq_or_ne τ s with rfl | hs
      · dsimp only [z', maxEntTightenPerturb]; rw [Function.update_self]
        exact (hzStar.posDef_covU τ).add_posSemidef hΔ_psd
      · dsimp only [z', maxEntTightenPerturb]; rw [Function.update_of_ne hs.symm]
        exact hzStar.posDef_covU s
  have hdet_lt := det_lt_det_add_of_posDef_posSemidef (hzStar.posDef_covU τ) hΔ_psd hΔ_ne
  have hlog_lt : Real.log (zStar.covU τ).det < Real.log (z'.covU τ).det := by
    dsimp only [z', maxEntTightenPerturb]; rw [Function.update_self]
    exact Real.log_lt_log (hzStar.posDef_covU τ).det_pos hdet_lt
  have htr_eq : (z'.Y τ).trace + (z'.covU τ).trace =
      (zStar.Y τ).trace + (zStar.covU τ).trace := by
    rw [← Matrix.trace_add, hYU_sum τ, Matrix.trace_add]
  have hτ_lt : ‖z'.v τ‖ ^ 2 + (z'.Y τ).trace + (z'.covU τ).trace -
      α_ent * Real.log (z'.covU τ).det - const_ent <
      ‖zStar.v τ‖ ^ 2 + (zStar.Y τ).trace + (zStar.covU τ).trace -
        α_ent * Real.log (zStar.covU τ).det - const_ent := by
    rw [show z'.v τ = zStar.v τ from rfl]; linarith [htr_eq, mul_lt_mul_of_pos_left hlog_lt hα]
  have hcost_lt : maxEntRelaxedParamInnerCost ref α_ent const_ent γ z' <
      maxEntRelaxedParamInnerCost ref α_ent const_ent γ zStar := by
    rw [maxEntRelaxedParamInnerCost_def, maxEntRelaxedParamInnerCost_def]
    refine add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
      (Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨τ, Finset.mem_univ τ, hτ_lt⟩) le_rfl) le_rfl
    rcases eq_or_ne s τ with rfl | hs
    · exact hτ_lt.le
    · dsimp only [z', maxEntTightenPerturb]; simp [Function.update_of_ne hs]
  exact (not_lt_of_ge (hmin z' hz'_pd)) hcost_lt
private lemma tight_of_total_min [NeZero T] (ref : ReferenceGaussianPair d)
    {sys : LinearControlSystem d d'} {α_ent const_ent γ γ_psi cStar : ℝ}
    (hα : 0 < α_ent) (hγ_psi : 0 < γ_psi) (hcStar : 0 ≤ cStar)
    {zStar : MaxEntUDCLiftedTrajectory d d' T} (hzStar : IsPosDefMaxEntRelaxed sys zStar)
    (hmin : ∀ c ≥ 0, ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
      cStar * maxEntRelaxedParamInnerCost ref α_ent const_ent γ zStar + uotPsi ref γ_psi cStar ≤
        c * maxEntRelaxedParamInnerCost ref α_ent const_ent γ z + uotPsi ref γ_psi c) :
    cStar = optimalMassFormula ref γ_psi
      (maxEntRelaxedParamInnerCost ref α_ent const_ent γ zStar) ∧
      0 < cStar ∧ IsFeasibleMaxEntReform sys zStar := by
  set pStar := maxEntRelaxedParamInnerCost ref α_ent const_ent γ zStar
  set cOpt := optimalMassFormula ref γ_psi pStar
  have hcOpt : 0 < cOpt := optimalMassFormula_pos ref γ_psi pStar
  have hc_eq : cStar = cOpt := by
    by_contra hne
    linarith [strict_min_mass_objective ref hγ_psi pStar hcStar hne,
      hmin cOpt hcOpt.le zStar hzStar]
  have hc_pos : 0 < cStar := hc_eq ▸ hcOpt
  exact ⟨hc_eq, hc_pos, maxEnt_relaxation_tightParam ref hα const_ent γ hzStar fun z hz ↦
    le_of_mul_le_mul_left (by linarith [hmin cStar hc_pos.le z hz]) hc_pos⟩
/-- **Tightness of the exact MaxEnt UDC Schur relaxation**: every joint minimizer `(cStar, zStar)`
(`0 ≤ cStar`) has `cStar = optimalMassFormula > 0` and `IsFeasibleMaxEntReform sys zStar`. -/
theorem maxEnt_relaxation_tight [NeZero T] (ref : ReferenceGaussianPair d)
    {sys : LinearControlSystem d d'} {ε γ cStar : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (hcStar : 0 ≤ cStar) {zStar : MaxEntUDCLiftedTrajectory d d' T}
    (hzStar : IsPosDefMaxEntRelaxed sys zStar)
    (hmin : ∀ c ≥ 0, ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
      maxEntRelaxedTotalCost ref ε γ cStar zStar ≤ maxEntRelaxedTotalCost ref ε γ c z) :
    cStar = optimalMassFormula ref γ (maxEntRelaxedInnerCost ref ε γ zStar) ∧
      0 < cStar ∧ IsFeasibleMaxEntReform sys zStar := by
  rw [maxEntRelaxedInnerCost_def]
  refine tight_of_total_min ref (half_pos hε) hγ hcStar hzStar fun c hc z hz ↦ ?_
  simpa only [maxEntRelaxedTotalCost_def, maxEntRelaxedInnerCost_def] using hmin c hc z hz
/-- **Tightness of the literal source MaxEnt UDC Schur relaxation**: every joint minimizer
`(cStar, zStar)` (`0 ≤ cStar`) has `0 < cStar` and `IsFeasibleMaxEntReform sys zStar`. -/
theorem maxEnt_relaxation_tight_paper [NeZero T] (ref : ReferenceGaussianPair d)
    {sys : LinearControlSystem d d'} {ε γ cStar : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (hcStar : 0 ≤ cStar) {zStar : MaxEntUDCLiftedTrajectory d d' T}
    (hzStar : IsPosDefMaxEntRelaxed sys zStar)
    (hmin : ∀ c ≥ 0, ∀ z : MaxEntUDCLiftedTrajectory d d' T, IsPosDefMaxEntRelaxed sys z →
      maxEntReformPaperTotalCost ref ε γ cStar zStar ≤ maxEntReformPaperTotalCost ref ε γ c z) :
    cStar = optimalMassFormula ref (γ ^ 2) (maxEntReformPaperInnerCost ref ε γ zStar) ∧
      0 < cStar ∧ IsFeasibleMaxEntReform sys zStar := by
  rw [maxEntReformPaperInnerCost_eq_param]
  refine tight_of_total_min ref hε (sq_pos_of_pos hγ) hcStar hzStar fun c hc z hz ↦ ?_
  simpa only [maxEntReformPaperTotalCost_def, maxEntReformPaperInnerCost_eq_param,
    mul_uotPsi_eq_uotPsi_sq] using hmin c hc z hz
/-- **Existence of a global minimizer for variational MaxEnt UDC**: for `[NeZero T]`, `0 < ε`, and
`0 < γ`, `maxEntUDCObjective` attains its global minimum over all `IsAdmissibleUDC` pairs. -/
theorem exists_minimizer_maxEntUDC [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ (p1Star : Measure (EuclideanSpace ℝ (Fin d))) (UStar : ControlPolicy d d' T),
      IsAdmissibleUDC sys p1Star UStar ∧ 0 < totalMass p1Star ∧
      ∀ (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T),
        IsAdmissibleUDC sys p1 U →
        maxEntUDCObjective ref sys ε γ p1Star UStar ≤ maxEntUDCObjective ref sys ε γ p1 U := by
  obtain ⟨cStar, zStar, hcStar_pos, hzStar, hc_eq, _, hmin⟩ :=
    exists_minimizer_maxEntRelaxed (T := T) ref sys hε hγ
  obtain ⟨_, _, hzReform⟩ := maxEnt_relaxation_tight ref hε hγ hcStar_pos.le hzStar hmin
  obtain ⟨⟨hwStar, hwUStar⟩, hleft⟩ := hzReform.toFeedback_mem_and_right_inv
  let p1Star := zStar.toFeedback.initMeasure cStar
  let UStar := zStar.toFeedback.policy
  have hmassStar : totalMass p1Star = cStar := by
    rw [show p1Star = zStar.toFeedback.initMeasure cStar from rfl,
      UDCFeedbackTrajectory.initMeasure_def]
    exact totalMass_unbalancedGaussian hcStar_pos.le _ _
  have hval_real : maxEntFeedbackTotalCost ref ε γ cStar zStar.toFeedback =
      γ * (ref.cα + ref.cβ) - 2 * γ * cStar := by
    rw [← maxEntRelaxedTotalCost_toMaxEntLifted, hleft, maxEntRelaxedTotalCost_def, hc_eq]
    exact optimalMass_eval ref hγ _
  have hvalStar : maxEntUDCObjective ref sys ε γ p1Star UStar =
      ((maxEntFeedbackTotalCost ref ε γ cStar zStar.toFeedback : ℝ) : EReal) :=
    maxEntUDCObjective_feedbackTrajectory ref hε.le hγ.le hcStar_pos.le hwStar hwUStar
  refine ⟨p1Star, UStar, hwStar.isAdmissibleUDC cStar, hmassStar ▸ hcStar_pos, fun p1 U hadm ↦ ?_⟩
  by_cases hfin_udc : udcObjective ref sys γ p1 U = ⊤
  · rw [maxEntUDCObjective_eq_udcObjective_add ref sys hε.le γ hadm, hfin_udc,
      EReal.coe_ennreal_top]
    have hsum_nb : (∑ s : Fin (T - 1), expectedNegDiffEntropy
        (stateTrajectory sys p1 U (stepCurrIdx s)) (U s)) ≠ ⊥ :=
      ereal_sum_ne_bot_ex _ fun s _ ↦ by
        have := (hadm.state_mem (stepCurrIdx s)).isFiniteMeasure; have := hadm.markov s
        exact expectedNegDiffEntropy_ne_bot _ _ (hadm.control_integrable s)
    have hmul_nb : (ε : EReal) * (∑ s : Fin (T - 1), expectedNegDiffEntropy
        (stateTrajectory sys p1 U (stepCurrIdx s)) (U s)) ≠ ⊥ := fun h ↦ by
      rcases (EReal.mul_eq_bot _ _).mp h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [EReal.coe_ne_bot _ h1, hsum_nb h2, EReal.coe_ne_top _ h1,
        (EReal.coe_nonneg.mpr hε.le).not_gt h1]
    rw [EReal.top_add_of_ne_bot hmul_nb]; exact le_top
  · have hp1_fin : IsFiniteMeasure p1 := by
      simpa only [stateTrajectory_initialIdx] using
        (hadm.state_mem (initialIdx T)).isFiniteMeasure
    rcases (totalMass_nonneg p1).eq_or_lt with h0 | hc_pos
    · have hp0 : p1 = 0 := (totalMass_eq_zero_iff p1).mp h0.symm; subst hp0
      rw [hvalStar, hval_real, maxEntUDCObjective_zero_init, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hγ.le (add_pos ref.hcα ref.hcβ).le), EReal.coe_le_coe_iff]
      linarith [mul_pos hγ hcStar_pos]
    · set wE := udcEmpiricalFeedbackTrajectory sys p1 U
      have hw : IsFeasibleUDCFeedback sys wE :=
        isFeasibleUDCFeedback_empirical hγ hadm hc_pos hfin_udc
      have hgauss_le := maxEntUDCObjective_udcGaussian_le ref sys hε.le γ hadm
      rw [← initMeasure_udcEmpiricalFeedbackTrajectory sys p1 U,
        ← policy_udcEmpiricalFeedbackTrajectory sys p1 U] at hgauss_le
      by_cases hwU : ∀ s : Fin (T - 1), (wE.covU s).PosDef
      · rw [maxEntUDCObjective_feedbackTrajectory ref hε.le hγ.le hc_pos.le hw hwU] at hgauss_le
        have htot_le : maxEntFeedbackTotalCost ref ε γ cStar zStar.toFeedback ≤
            maxEntFeedbackTotalCost ref ε γ (totalMass p1) wE := by
          rw [← maxEntRelaxedTotalCost_toMaxEntLifted, hleft,
            ← maxEntRelaxedTotalCost_toMaxEntLifted]
          exact hmin (totalMass p1) hc_pos.le _ (hw.toMaxEntLifted_mem_and_left_inv hwU).1.relaxed
        exact (hvalStar ▸ EReal.coe_le_coe_iff.mpr htot_le).trans hgauss_le
      · rw [maxEntUDCObjective_feedbackTrajectory_eq_top_of_not_posDef ref hε γ hc_pos hw hwU]
          at hgauss_le
        exact le_top.trans hgauss_le
end RelaxedExistenceAndTightness
section NumericalBenchmark
/-- Two-dimensional benchmark control system (`A = [[0.9, 0.1], [0.05, 1.2]]`, `B = I_2`). -/
noncomputable def maxEntSimSys : LinearControlSystem 2 2 :=
  ⟨Matrix.of ![![(9 : ℝ) / 10, 1 / 10], ![1 / 20, 6 / 5]], 1,
    isUnit_iff_ne_zero.mpr <| by rw [Matrix.det_fin_two_of]; norm_num⟩
/-- Benchmark reference Gaussian pair (`cα = cβ = 1`, `mα = (0, 4)`, `mβ = (0, -4)`, `2 I_2`). -/
noncomputable def maxEntSimRef : ReferenceGaussianPair 2 :=
  ⟨1, 1, by norm_num, by norm_num, WithLp.toLp 2 ![0, (4 : ℝ)], WithLp.toLp 2 ![0, (-4 : ℝ)],
    (2 : ℝ) • 1, (2 : ℝ) • 1, PosDef.one.smul (by norm_num), PosDef.one.smul (by norm_num)⟩
/-- Non-vacuity and global existence/tightness certification on the two-dimensional `T = 50`
MaxEnt UDC numerical benchmark for all `0 < ε` and `0 < γ`. -/
theorem maxEntSim_nonvacuity {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    maxEntSimSys.A.det = 43 / 40 ∧
    (∃ (cStar : ℝ) (zStar : MaxEntUDCLiftedTrajectory 2 2 50),
      0 < cStar ∧ IsFeasibleMaxEntReform maxEntSimSys zStar ∧
      ∀ c ≥ 0, ∀ z : MaxEntUDCLiftedTrajectory 2 2 50, IsPosDefMaxEntRelaxed maxEntSimSys z →
        maxEntRelaxedTotalCost maxEntSimRef ε γ cStar zStar ≤
          maxEntRelaxedTotalCost maxEntSimRef ε γ c z) ∧
    (∃ (cPaper : ℝ) (zPaper : MaxEntUDCLiftedTrajectory 2 2 50),
      0 < cPaper ∧ IsFeasibleMaxEntReform maxEntSimSys zPaper ∧
      ∀ c ≥ 0, ∀ z : MaxEntUDCLiftedTrajectory 2 2 50, IsPosDefMaxEntRelaxed maxEntSimSys z →
        maxEntReformPaperTotalCost maxEntSimRef ε γ cPaper zPaper ≤
          maxEntReformPaperTotalCost maxEntSimRef ε γ c z) ∧
    ∃ (p1Star : Measure (EuclideanSpace ℝ (Fin 2))) (UStar : ControlPolicy 2 2 50),
      IsAdmissibleUDC maxEntSimSys p1Star UStar ∧ 0 < totalMass p1Star ∧
      ∀ (p1 : Measure (EuclideanSpace ℝ (Fin 2))) (U : ControlPolicy 2 2 50),
        IsAdmissibleUDC maxEntSimSys p1 U →
        maxEntUDCObjective maxEntSimRef maxEntSimSys ε γ p1Star UStar ≤
          maxEntUDCObjective maxEntSimRef maxEntSimSys ε γ p1 U := by
  obtain ⟨c1, z1, hc1, hz1, _, _, hmin1⟩ :=
    exists_minimizer_maxEntRelaxed (T := 50) maxEntSimRef maxEntSimSys hε hγ
  obtain ⟨_, _, htight1⟩ := maxEnt_relaxation_tight maxEntSimRef hε hγ hc1.le hz1 hmin1
  obtain ⟨c2, z2, hc2, hz2, _, _, hmin2⟩ :=
    exists_minimizer_maxEntRelaxedPaper (T := 50) maxEntSimRef maxEntSimSys hε hγ
  obtain ⟨_, _, htight2⟩ := maxEnt_relaxation_tight_paper maxEntSimRef hε hγ hc2.le hz2 hmin2
  exact ⟨by dsimp [maxEntSimSys]; rw [Matrix.det_fin_two_of]; norm_num,
    ⟨c1, z1, hc1, htight1, hmin1⟩, ⟨c2, z2, hc2, htight2, hmin2⟩,
    exists_minimizer_maxEntUDC (T := 50) maxEntSimRef maxEntSimSys hε hγ⟩
end NumericalBenchmark
end Papers.arxiv_2605_04246
