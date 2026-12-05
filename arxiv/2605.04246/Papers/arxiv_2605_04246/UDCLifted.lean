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

public import PaperLib.Analysis.Matrix.LogDet
public import Papers.arxiv_2605_04246.UDC

/-!
# Finite-Dimensional Feedback Reduction and Lifted Convex SDP for Unbalanced Density Control

Formalizes the endpoint mean and log-determinant covariance mismatch functionals, coercive matrix
trace-log-determinant bounds, finite-dimensional affine-Gaussian feedback trajectories, exact
objective evaluation, the source erratum counterexample for the extra outer `\gamma` factor on
`\psi(c)`, and the lossless covariance-steering lifting to a convex semidefinite program (SDP)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04246.udcEndpointMeanCost`, `Papers.arxiv_2605_04246.udcEndpointCovCost`,
  `Papers.arxiv_2605_04246.entry_abs_le_trace_of_posSemidef`,
  `Papers.arxiv_2605_04246.norm_sq_le_trace_mul_inv_inner`,
  `Papers.arxiv_2605_04246.trace_inv_mul_sub_log_det_bounds`.
* `Papers.arxiv_2605_04246.UDCFeedbackTrajectory`,
  `Papers.arxiv_2605_04246.IsFeasibleUDCFeedback`,
  `Papers.arxiv_2605_04246.udcFeedbackInnerCost`,
  `Papers.arxiv_2605_04246.udcFeedbackTotalCost`,
  `Papers.arxiv_2605_04246.toReal_udcObjective_feedbackTrajectory`,
  `Papers.arxiv_2605_04246.udcReducedPaperGammaPsi_discrepancy`,
  `Papers.arxiv_2605_04246.udcEmpiricalFeedbackTrajectory`,
  `Papers.arxiv_2605_04246.isFeasibleUDCFeedback_empirical`.
* `Papers.arxiv_2605_04246.UDCLiftedTrajectory`,
  `Papers.arxiv_2605_04246.IsFeasibleUDCLifted`,
  `Papers.arxiv_2605_04246.IsPosDefEndpointUDCLifted`,
  `Papers.arxiv_2605_04246.udcLiftedCost`, `Papers.arxiv_2605_04246.udcLiftedExtendedCost`,
  `Papers.arxiv_2605_04246.udcLiftedTotalCost`,
  `Papers.arxiv_2605_04246.UDCFeedbackTrajectory.toLifted`,
  `Papers.arxiv_2605_04246.UDCLiftedTrajectory.toFeedback`.

## Source correspondence

* `\label{eq:udc-gauss-reduced-problem}`,
  `\label{eq:udc:total:problem}` in `sections/4-Glob_Sol_UDC.tex` (`arXiv:2605.04246`):
  `UDCFeedbackTrajectory`, `IsFeasibleUDCFeedback`, `toReal_udcObjective_feedbackTrajectory`,
  `UDCLiftedTrajectory`, `IsFeasibleUDCLifted`, `UDCFeedbackTrajectory.toLifted`,
  `UDCLiftedTrajectory.toFeedback`.

## Formalization Notes

* In `\eqref{eq:udc_reduced}` of `sections/4-Glob_Sol_UDC.tex` (`arXiv:2605.04246`), the outer
  mass penalty is written `+ \gamma \psi(c)`, whereas `\eqref{eq:udc:total:problem}` writes the
  exact `+ \psi(c)`. Because `\psi(c)` in `\eqref{eq:uot-def-of-m-c-psi}` already includes
  `\gamma`, multiplying `\psi(c)` by an extra `\gamma` disagrees with the exact Gaussian
  evaluation of `J_2` whenever `\gamma \neq 1` and `\psi(c) \neq 0` (witnessed in
  `udcReducedPaperGammaPsi_discrepancy`).
-/
public section
open Filter MeasureTheory ProbabilityTheory InformationTheory Matrix Real Set Topology
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace
namespace Papers.arxiv_2605_04246
section ReducedAndLiftedSDP
variable {d d' T : ℕ}

/-- Endpoint quadratic mean mismatch functional. -/
noncomputable def udcEndpointMeanCost (ref : ReferenceGaussianPair d)
    (m1 mT : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2⁻¹ * ⟪m1 - ref.mα, ref.covα⁻¹.toEuclideanLin (m1 - ref.mα)⟫ +
    2⁻¹ * ⟪mT - ref.mβ, ref.covβ⁻¹.toEuclideanLin (mT - ref.mβ)⟫
theorem udcEndpointMeanCost_def (ref : ReferenceGaussianPair d)
    (m1 mT : EuclideanSpace ℝ (Fin d)) :
    udcEndpointMeanCost ref m1 mT =
      2⁻¹ * ⟪m1 - ref.mα, ref.covα⁻¹.toEuclideanLin (m1 - ref.mα)⟫ +
        2⁻¹ * ⟪mT - ref.mβ, ref.covβ⁻¹.toEuclideanLin (mT - ref.mβ)⟫ := by rfl
/-- Endpoint log-determinant covariance mismatch functional. -/
noncomputable def udcEndpointCovCost (ref : ReferenceGaussianPair d)
    (S1 ST : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  2⁻¹ * ((ref.covα⁻¹ * S1).trace + (ref.covβ⁻¹ * ST).trace - Real.log S1.det - Real.log ST.det)
theorem udcEndpointCovCost_def (ref : ReferenceGaussianPair d)
    (S1 ST : Matrix (Fin d) (Fin d) ℝ) :
    udcEndpointCovCost ref S1 ST = 2⁻¹ * ((ref.covα⁻¹ * S1).trace + (ref.covβ⁻¹ * ST).trace -
      Real.log S1.det - Real.log ST.det) := by rfl
private lemma posSemidef_trace_smul_inv_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : (P.trace • P⁻¹ - 1).PosSemidef := by
  let R := CFC.sqrt P
  have hR_sym : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h0 ↦
    hP.det_pos.ne' (by rw [← hRR, Matrix.det_mul, h0, zero_mul])
  have hPinv : P⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((hP.inv.isHermitian.smul (IsSelfAdjoint.all P.trace)).sub Matrix.isHermitian_one) fun x ↦ ?_
  let y := R⁻¹.mulVec x
  have hx : x = R.mulVec y := by
    rw [show R.mulVec y = (R * R⁻¹).mulVec x from Matrix.mulVec_mulVec x R R⁻¹,
      Matrix.mul_nonsing_inv R hR_unit, Matrix.one_mulVec]
  have hRRy : R⁻¹.mulVec (R.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hR_unit, Matrix.one_mulVec]
  have h1 : star x ⬝ᵥ x = R.mulVec y ⬝ᵥ R.mulVec y := by rw [hx, star_trivial]
  have h2 : star x ⬝ᵥ P⁻¹.mulVec x = y ⬝ᵥ y := by
    rw [hPinv, hx, ← Matrix.mulVec_mulVec, congrArg R⁻¹.mulVec hRRy, star_trivial,
      ← Matrix.vecMul_transpose, hR_sym, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv R hR_unit, Matrix.vecMul_one]
  have htr : ∑ i, ∑ j, R i j ^ 2 = P.trace := by
    rw [← hRR, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show R j i = R i j from congrFun (congrFun hR_sym i) j]
  have hR_norm_sq : R.mulVec y ⬝ᵥ R.mulVec y ≤ P.trace * (y ⬝ᵥ y) :=
    (show R.mulVec y ⬝ᵥ R.mulVec y = ∑ i, (∑ j, R i j * y j) ^ 2 by
      simp [dotProduct, Matrix.mulVec, sq]).trans_le <|
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R i) y).trans_eq
        (by rw [← Finset.sum_mul, htr]; simp [dotProduct, sq])
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, h1, h2]; linarith
/-- Entrywise and diagonal trace bounds for any real positive-semidefinite matrix `A`. -/
theorem entry_abs_le_trace_of_posSemidef {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) :
    0 ≤ A.trace ∧ (∀ i, 0 ≤ A i i ∧ A i i ≤ A.trace) ∧ ∀ i j, |A i j| ≤ A.trace := by
  classical
  have hdiag_nn : ∀ i, 0 ≤ A i i := fun i ↦ by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      hA.dotProduct_mulVec_nonneg (Pi.single i 1)
  have hdiag_le : ∀ i, A i i ≤ A.trace := fun i ↦
    Finset.single_le_sum (fun k _ ↦ hdiag_nn k) (Finset.mem_univ i)
  have htr_nn : 0 ≤ A.trace := Finset.sum_nonneg fun k _ ↦ hdiag_nn k
  refine ⟨htr_nn, fun i ↦ ⟨hdiag_nn i, hdiag_le i⟩, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg (hdiag_nn i)]; exact hdiag_le i
  · have hsym : A j i = A i j :=
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq i) j
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A i i + 2 * t * A i j + A j j := fun t ↦ by
      have h := hA.dotProduct_mulVec_nonneg (t • Pi.single i 1 + Pi.single j 1)
      have hu : star (t • Pi.single i 1 + Pi.single j 1) ⬝ᵥ
          A.mulVec (t • Pi.single i 1 + Pi.single j 1) =
          t ^ 2 * A i i + t * A i j + t * A j i + A j j := by
        simp only [star_trivial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
          Matrix.mulVec, Pi.single_apply, add_mul, mul_add, ite_mul, zero_mul, one_mul, mul_ite,
          mul_zero, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, sq]; ring
      rw [hu, hsym] at h; linarith
    have hsq : (A i j) ^ 2 ≤ A.trace ^ 2 := by
      by_cases hii : A i i = 0
      · have hij0 : A i j = 0 := by
          by_contra hne
          have hq := hquad (-(A j j + 1) / (2 * A i j)); rw [hii] at hq
          have : (-(A j j + 1) / (2 * A i j)) ^ 2 * 0 +
              2 * (-(A j j + 1) / (2 * A i j)) * A i j + A j j = -1 := by field_simp [hne]; ring
          linarith
        rw [hij0, sq, zero_mul]; exact sq_nonneg _
      · have hii_pos : 0 < A i i := lt_of_le_of_ne (hdiag_nn i) (Ne.symm hii)
        have hq := hquad (-A i j / A i i)
        have : (-A i j / A i i) ^ 2 * A i i + 2 * (-A i j / A i i) * A i j + A j j =
            (A i i * A j j - (A i j) ^ 2) / A i i := by field_simp [hii]; ring
        rw [this, div_nonneg_iff] at hq
        have hij_le : (A i j) ^ 2 ≤ A i i * A j j := by
          rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        exact hij_le.trans (by nlinarith [hdiag_le i, hdiag_le j, hdiag_nn i, hdiag_nn j])
    exact (abs_le_of_sq_le_sq' (by nlinarith [sq_abs (A i j)]) htr_nn).2

/-- Quadratic coercivity bound for a positive-definite precision matrix `P⁻¹`. -/
theorem norm_sq_le_trace_mul_inv_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, P⁻¹.toEuclideanLin x⟫ ∧ ‖x‖ ^ 2 ≤ P.trace * ⟪x, P⁻¹.toEuclideanLin x⟫ := by
  have heq : ⟪x, P⁻¹.toEuclideanLin x⟫ = star x.ofLp ⬝ᵥ P⁻¹.mulVec x.ofLp := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  have hdiff := (posSemidef_trace_smul_inv_sub_one hP).dotProduct_mulVec_nonneg x.ofLp
  have hnorm : star x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← heq, hnorm] at hdiff
  exact ⟨heq ▸ hP.inv.posSemidef.dotProduct_mulVec_nonneg x.ofLp, by linarith⟩

/-- Nonnegativity of `udcEndpointMeanCost`. -/
theorem udcEndpointMeanCost_nonneg (ref : ReferenceGaussianPair d)
    (m1 mT : EuclideanSpace ℝ (Fin d)) : 0 ≤ udcEndpointMeanCost ref m1 mT := by
  rw [udcEndpointMeanCost_def]
  linarith [(norm_sq_le_trace_mul_inv_inner ref.hcovα (m1 - ref.mα)).1,
    (norm_sq_le_trace_mul_inv_inner ref.hcovβ (mT - ref.mβ)).1]

/-- **Coercivity and lower-bound theorem for `tr(P⁻¹ * S) - log det S`** (`P, S` `PosDef`). -/
theorem trace_inv_mul_sub_log_det_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P S : Matrix ι ι ℝ} (hP : P.PosDef) (hS : S.PosDef) :
    (Fintype.card ι : ℝ) - Real.log P.det ≤ (P⁻¹ * S).trace - Real.log S.det ∧
      ∀ C : ℝ, (P⁻¹ * S).trace - Real.log S.det ≤ C →
        0 ≤ (P⁻¹ * S).trace ∧
          (P⁻¹ * S).trace ≤
            2 * (C + Real.log P.det + (Fintype.card ι : ℝ) * (Real.log 2 - 1)) ∧
          S.trace ≤ 2 * P.trace *
            (C + Real.log P.det + (Fintype.card ι : ℝ) * (Real.log 2 - 1)) ∧
          (∀ i j, |S i j| ≤ 2 * P.trace *
            (C + Real.log P.det + (Fintype.card ι : ℝ) * (Real.log 2 - 1))) ∧
          -Real.log S.det ≤ C := by
  have hlow : (Fintype.card ι : ℝ) - Real.log P.det ≤ (P⁻¹ * S).trace - Real.log S.det := by
    have h := Matrix.log_det_le_add_trace_mul_sub hP hS
    rw [Matrix.trace_inv_mul_sub_self hP.det_pos.ne'] at h; linarith
  refine ⟨hlow, fun C hC ↦ ?_⟩
  let R := CFC.sqrt S
  have hR_sym : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have htr_PinvS_nn : 0 ≤ (P⁻¹ * S).trace := by
    have hnn :=
      (entry_abs_le_trace_of_posSemidef (hP.inv.posSemidef.mul_mul_conjTranspose_same R)).1
    have htr_eq : (R * P⁻¹ * Rᴴ).trace = (P⁻¹ * S).trace := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hR_sym, Matrix.mul_assoc,
        Matrix.trace_mul_comm R (P⁻¹ * R), Matrix.mul_assoc, hRR]
    rwa [htr_eq] at hnn
  have hStr_le : S.trace ≤ P.trace * (P⁻¹ * S).trace := by
    have hnn := (entry_abs_le_trace_of_posSemidef
      ((posSemidef_trace_smul_inv_sub_one hP).mul_mul_conjTranspose_same R)).1
    have htr_eq : (R * (P.trace • P⁻¹ - 1) * Rᴴ).trace = P.trace * (P⁻¹ * S).trace - S.trace := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hR_sym, Matrix.mul_sub, sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc, Matrix.trace_mul_comm R (P⁻¹ * R),
        Matrix.mul_assoc, hRR]
    rw [htr_eq] at hnn; linarith
  have h2P : ((2 : ℝ) • P).PosDef := hP.smul (by norm_num)
  have htan2 := Matrix.log_det_le_add_trace_mul_sub h2P hS
  rw [Matrix.trace_inv_mul_sub_self h2P.det_pos.ne'] at htan2
  have hdet2 : Real.log ((2 : ℝ) • P).det =
      (Fintype.card ι : ℝ) * Real.log 2 + Real.log P.det := by
    rw [Matrix.det_smul, Real.log_mul (by positivity) hP.det_pos.ne', Real.log_pow]
  have hinv2 : (((2 : ℝ) • P)⁻¹ * S).trace = 2⁻¹ * (P⁻¹ * S).trace := by
    have hinv_smul : ((2 : ℝ) • P)⁻¹ = (2⁻¹ : ℝ) • P⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        mul_inv_cancel₀ (by norm_num), one_smul,
        Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')]
    rw [hinv_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hdet2, hinv2] at htan2
  have htr_bound : (P⁻¹ * S).trace ≤
      2 * (C + Real.log P.det + (Fintype.card ι : ℝ) * (Real.log 2 - 1)) := by linarith
  have hS_bound : S.trace ≤ 2 * P.trace *
      (C + Real.log P.det + (Fintype.card ι : ℝ) * (Real.log 2 - 1)) :=
    hStr_le.trans <| (mul_le_mul_of_nonneg_left htr_bound
      (entry_abs_le_trace_of_posSemidef hP.posSemidef).1).trans_eq (by ring)
  exact ⟨htr_PinvS_nn, htr_bound, hS_bound,
    fun i j ↦ ((entry_abs_le_trace_of_posSemidef hS.posSemidef).2.2 i j).trans hS_bound,
    by linarith⟩

/-- Finite-dimensional affine-Gaussian feedback trajectory tuple. -/
@[ext] structure UDCFeedbackTrajectory (d d' T : ℕ) where
  /-- State mean trajectory `{m_t}_{t : Fin T}`. -/
  m : Fin T → EuclideanSpace ℝ (Fin d)
  /-- State covariance trajectory `{Σ_t}_{t : Fin T}`. -/
  cov : Fin T → Matrix (Fin d) (Fin d) ℝ
  /-- Feedforward control mean trajectory `{v_t}_{t : Fin (T - 1)}`. -/
  v : Fin (T - 1) → EuclideanSpace ℝ (Fin d')
  /-- State-feedback gain trajectory `{K_t}_{t : Fin (T - 1)}`. -/
  K : Fin (T - 1) → Matrix (Fin d') (Fin d) ℝ
  /-- Conditional control innovation covariance trajectory `{Σ_t^u}_{t : Fin (T - 1)}`. -/
  covU : Fin (T - 1) → Matrix (Fin d') (Fin d') ℝ
/-- Initial unbalanced Gaussian state measure induced by `(c, w)`. -/
noncomputable def UDCFeedbackTrajectory.initMeasure [NeZero T]
    (w : UDCFeedbackTrajectory d d' T) (c : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  unbalancedGaussian c (w.m (initialIdx T)) (w.cov (initialIdx T))
theorem UDCFeedbackTrajectory.initMeasure_def [NeZero T]
    (w : UDCFeedbackTrajectory d d' T) (c : ℝ) :
    w.initMeasure c = unbalancedGaussian c (w.m (initialIdx T)) (w.cov (initialIdx T)) := by rfl
/-- Affine-Gaussian Markov control policy induced by `w`. -/
noncomputable def UDCFeedbackTrajectory.policy
    (w : UDCFeedbackTrajectory d d' T) : ControlPolicy d d' T :=
  fun s ↦ affineGaussianKernel (w.m (stepCurrIdx s)) (w.v s) (w.K s) (w.covU s)
theorem UDCFeedbackTrajectory.policy_def (w : UDCFeedbackTrajectory d d' T) :
    w.policy = fun s ↦ affineGaussianKernel (w.m (stepCurrIdx s)) (w.v s) (w.K s) (w.covU s) := by
  rfl
@[simp, grind =] theorem UDCFeedbackTrajectory.policy_apply (w : UDCFeedbackTrajectory d d' T)
    (s : Fin (T - 1)) :
    w.policy s = affineGaussianKernel (w.m (stepCurrIdx s)) (w.v s) (w.K s) (w.covU s) := by rfl

/-- Feasibility predicate for `UDCFeedbackTrajectory`. -/
structure IsFeasibleUDCFeedback [NeZero T] (sys : LinearControlSystem d d')
    (w : UDCFeedbackTrajectory d d' T) : Prop where
  /-- Mean recursion `m_{s+1} = A m_s + B v_s`. -/
  mean_step : ∀ s : Fin (T - 1), w.m (stepNextIdx s) =
    sys.A.toEuclideanLin (w.m (stepCurrIdx s)) + sys.B.toEuclideanLin (w.v s)
  /-- Covariance recursion `Σ_{s+1} = (A + B K_s) Σ_s (A + B K_s)ᵀ + B Σ_s^u Bᵀ`. -/
  cov_step : ∀ s : Fin (T - 1),
    w.cov (stepNextIdx s) =
      (sys.A + sys.B * w.K s) * w.cov (stepCurrIdx s) * (sys.A + sys.B * w.K s)ᵀ +
        sys.B * w.covU s * sys.Bᵀ
  /-- Positive-definiteness of the initial state covariance `Σ_1`. -/
  posDef_cov_init : (w.cov (initialIdx T)).PosDef
  /-- Positive-definiteness of the terminal state covariance `Σ_T`. -/
  posDef_cov_term : (w.cov (terminalIdx T)).PosDef
  /-- Positive-semidefiniteness of the conditional control covariance `Σ_s^u` at every step. -/
  posSemidef_covU : ∀ s : Fin (T - 1), (w.covU s).PosSemidef
theorem isFeasibleUDCFeedback_iff [NeZero T] (sys : LinearControlSystem d d')
    (w : UDCFeedbackTrajectory d d' T) :
    IsFeasibleUDCFeedback sys w ↔
      (∀ s : Fin (T - 1), w.m (stepNextIdx s) =
        sys.A.toEuclideanLin (w.m (stepCurrIdx s)) + sys.B.toEuclideanLin (w.v s)) ∧
      (∀ s : Fin (T - 1), w.cov (stepNextIdx s) =
        (sys.A + sys.B * w.K s) * w.cov (stepCurrIdx s) * (sys.A + sys.B * w.K s)ᵀ +
          sys.B * w.covU s * sys.Bᵀ) ∧
      (w.cov (initialIdx T)).PosDef ∧ (w.cov (terminalIdx T)).PosDef ∧
      ∀ s : Fin (T - 1), (w.covU s).PosSemidef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
/-- Along any feasible feedback trajectory, every state covariance `w.cov t` is PSD. -/
theorem IsFeasibleUDCFeedback.posSemidef_cov [NeZero T] {sys : LinearControlSystem d d'}
    {w : UDCFeedbackTrajectory d d' T} (hw : IsFeasibleUDCFeedback sys w) (t : Fin T) :
    (w.cov t).PosSemidef := by
  rcases t with ⟨n, hn⟩; induction n with
  | zero => rw [show (⟨0, hn⟩ : Fin T) = initialIdx T from Fin.ext (by simp)]
            exact hw.posDef_cov_init.posSemidef
  | succ n ih =>
    let s : Fin (T - 1) := ⟨n, by omega⟩
    have hcurr : (w.cov (stepCurrIdx s)).PosSemidef := by
      rw [show stepCurrIdx s = ⟨n, by omega⟩ from Fin.ext (by simp [s])]; exact ih (by omega)
    rw [show w.cov ⟨n + 1, hn⟩ = w.cov (stepNextIdx s) from
      congrArg w.cov (Fin.ext (by simp [s])), hw.cov_step s]
    have h1 : ((sys.A + sys.B * w.K s) * w.cov (stepCurrIdx s) *
        (sys.A + sys.B * w.K s)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hcurr.mul_mul_conjTranspose_same (sys.A + sys.B * w.K s)
    have h2 : (sys.B * w.covU s * sys.Bᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hw.posSemidef_covU s).mul_mul_conjTranspose_same sys.B
    exact h1.add h2
/-- Induced `stateTrajectory` of any feasible `UDCFeedbackTrajectory` at time `t : Fin T`. -/
theorem stateTrajectory_feedbackTrajectory [NeZero T] {sys : LinearControlSystem d d'}
    {w : UDCFeedbackTrajectory d d' T} (hw : IsFeasibleUDCFeedback sys w) (c : ℝ) (t : Fin T) :
    stateTrajectory sys (w.initMeasure c) w.policy t =
      unbalancedGaussian c (w.m t) (w.cov t) := by
  rcases t with ⟨n, hn⟩; induction n with
  | zero => rw [stateTrajectory_zero, UDCFeedbackTrajectory.initMeasure_def,
              show (⟨0, hn⟩ : Fin T) = initialIdx T from Fin.ext (by simp)]
  | succ n ih =>
    let s : Fin (T - 1) := ⟨n, by omega⟩
    have hcurr : stateTrajectory sys (w.initMeasure c) w.policy (stepCurrIdx s) =
        unbalancedGaussian c (w.m (stepCurrIdx s)) (w.cov (stepCurrIdx s)) := by
      rw [show stepCurrIdx s = ⟨n, by omega⟩ from Fin.ext (by simp [s])]; exact ih (by omega)
    rw [stateTrajectory_succ_mk sys (w.initMeasure c) w.policy s hn (by omega),
      show (⟨n + 1, hn⟩ : Fin T) = stepNextIdx s from Fin.ext (by simp [s])]
    change (stateTrajectory sys (w.initMeasure c) w.policy (stepCurrIdx s) ⊗ₘ
        w.policy s).map sys.stepMap =
      unbalancedGaussian c (w.m (stepNextIdx s)) (w.cov (stepNextIdx s))
    rw [hcurr, UDCFeedbackTrajectory.policy_apply,
      map_stepMap_compProd_affineGaussianKernel sys c _ _ _
        (hw.posSemidef_cov (stepCurrIdx s)) (hw.posSemidef_covU s),
      ← hw.mean_step s, ← hw.cov_step s]
/-- Every feasible `UDCFeedbackTrajectory` induces an admissible UDC pair. -/
theorem IsFeasibleUDCFeedback.isAdmissibleUDC [NeZero T] {sys : LinearControlSystem d d'}
    {w : UDCFeedbackTrajectory d d' T} (hw : IsFeasibleUDCFeedback sys w) (c : ℝ) :
    IsAdmissibleUDC sys (w.initMeasure c) w.policy := by
  refine IsAdmissibleUDC.of_init ?_
    (fun s ↦ by rw [UDCFeedbackTrajectory.policy_apply]; infer_instance) fun s ↦ ?_
  · rw [UDCFeedbackTrajectory.initMeasure_def]
    exact hasFiniteSecondMoment_unbalancedGaussian _ _ _
  · rw [stateTrajectory_feedbackTrajectory hw c (stepCurrIdx s),
      UDCFeedbackTrajectory.policy_apply]
    exact integrable_norm_snd_sq_compProd_affineGaussianKernel c _ _ _
      (hw.posSemidef_cov (stepCurrIdx s)) (hw.posSemidef_covU s)
/-- Mass-normalized inner cost of a `UDCFeedbackTrajectory`. -/
noncomputable def udcFeedbackInnerCost [NeZero T] (ref : ReferenceGaussianPair d)
    (γ : ℝ) (w : UDCFeedbackTrajectory d d' T) : ℝ :=
  (∑ s : Fin (T - 1),
      (‖w.v s‖ ^ 2 + (w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ).trace + (w.covU s).trace)) +
    γ * udcEndpointMeanCost ref (w.m (initialIdx T)) (w.m (terminalIdx T)) +
    γ * udcEndpointCovCost ref (w.cov (initialIdx T)) (w.cov (terminalIdx T))
theorem udcFeedbackInnerCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (γ : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    udcFeedbackInnerCost ref γ w =
      (∑ s : Fin (T - 1),
          (‖w.v s‖ ^ 2 + (w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ).trace + (w.covU s).trace)) +
        γ * udcEndpointMeanCost ref (w.m (initialIdx T)) (w.m (terminalIdx T)) +
        γ * udcEndpointCovCost ref (w.cov (initialIdx T)) (w.cov (terminalIdx T)) := by rfl
/-- Exact reduced finite-dimensional total objective `c * udcFeedbackInnerCost + uotPsi`. -/
noncomputable def udcFeedbackTotalCost [NeZero T] (ref : ReferenceGaussianPair d)
    (γ c : ℝ) (w : UDCFeedbackTrajectory d d' T) : ℝ :=
  c * udcFeedbackInnerCost ref γ w + uotPsi ref γ c
theorem udcFeedbackTotalCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (γ c : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    udcFeedbackTotalCost ref γ c w = c * udcFeedbackInnerCost ref γ w + uotPsi ref γ c := by rfl
private lemma inner_sub_swap (P : Matrix (Fin d) (Fin d) ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪a - b, P.toEuclideanLin (a - b)⟫ = ⟪b - a, P.toEuclideanLin (b - a)⟫ := by
  rw [show a - b = -(b - a) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]
private lemma udcObjective_feedbackTrajectory_ne_top [NeZero T]
    (ref : ReferenceGaussianPair d) {sys : LinearControlSystem d d'} (γ : ℝ) {c : ℝ}
    (hc : 0 ≤ c) {w : UDCFeedbackTrajectory d d' T} (hw : IsFeasibleUDCFeedback sys w) :
    udcObjective ref sys γ (w.initMeasure c) w.policy ≠ ⊤ := by
  rw [udcObjective_def]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (ENNReal.sum_lt_top.mpr fun s _ ↦
      ((hw.isAdmissibleUDC c).control_integrable s).lintegral_lt_top).ne
  · rw [UDCFeedbackTrajectory.initMeasure_def, ReferenceGaussianPair.α_def]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_unbalancedGaussian_ne_top hc ref.hcα hw.posDef_cov_init ref.hcovα)
  · rw [stateTrajectory_feedbackTrajectory hw c (terminalIdx T), ReferenceGaussianPair.β_def]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_unbalancedGaussian_ne_top hc ref.hcβ hw.posDef_cov_term ref.hcovβ)
/-- Exact real-valued evaluation `(udcObjective ...).toReal = udcFeedbackTotalCost ref γ c w`. -/
theorem toReal_udcObjective_feedbackTrajectory [NeZero T] (ref : ReferenceGaussianPair d)
    {sys : LinearControlSystem d d'} {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    {w : UDCFeedbackTrajectory d d' T} (hw : IsFeasibleUDCFeedback sys w) :
    (udcObjective ref sys γ (w.initMeasure c) w.policy).toReal =
      udcFeedbackTotalCost ref γ c w := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [UDCFeedbackTrajectory.initMeasure_def, unbalancedGaussian_zero, udcObjective_zero_init,
      udcFeedbackTotalCost_def, zero_mul, zero_add, uotPsi_zero,
      ENNReal.toReal_ofReal (mul_nonneg hγ (add_pos ref.hcα ref.hcβ).le)]
  · rw [toReal_udcObjective ref sys hγ (hw.isAdmissibleUDC c)
      (udcObjective_feedbackTrajectory_ne_top ref γ hc_pos.le hw)]
    have hctrl : (∑ s : Fin (T - 1),
          ∫ p, ‖p.2‖ ^ 2 ∂(stateTrajectory sys (w.initMeasure c) w.policy (stepCurrIdx s) ⊗ₘ
            w.policy s)) =
        c * ∑ s : Fin (T - 1), (‖w.v s‖ ^ 2 +
          (w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ).trace + (w.covU s).trace) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [stateTrajectory_feedbackTrajectory hw c (stepCurrIdx s),
        UDCFeedbackTrajectory.policy_apply]
      exact integral_norm_snd_sq_compProd_affineGaussianKernel hc_pos.le _ _ _
        (hw.posSemidef_cov (stepCurrIdx s)) (hw.posSemidef_covU s)
    have hkl₁ : (klDiv (w.initMeasure c) ref.α).toReal =
        c * (2⁻¹ * (Real.log ref.covα.det - Real.log (w.cov (initialIdx T)).det - (d : ℝ) +
          (ref.covα⁻¹ * w.cov (initialIdx T)).trace +
          ⟪w.m (initialIdx T) - ref.mα,
            ref.covα⁻¹.toEuclideanLin (w.m (initialIdx T) - ref.mα)⟫)) +
        massKLTerm ref.cα c := by
      rw [UDCFeedbackTrajectory.initMeasure_def, ReferenceGaussianPair.α_def,
        toReal_klDiv_unbalancedGaussian hc_pos ref.hcα _ _ hw.posDef_cov_init ref.hcovα,
        Real.log_div ref.hcovα.det_pos.ne' hw.posDef_cov_init.det_pos.ne', Fintype.card_fin,
        inner_sub_swap ref.covα⁻¹ ref.mα (w.m (initialIdx T))]
    have hklT : (klDiv (stateTrajectory sys (w.initMeasure c) w.policy (terminalIdx T))
        ref.β).toReal =
        c * (2⁻¹ * (Real.log ref.covβ.det - Real.log (w.cov (terminalIdx T)).det - (d : ℝ) +
          (ref.covβ⁻¹ * w.cov (terminalIdx T)).trace +
          ⟪w.m (terminalIdx T) - ref.mβ,
            ref.covβ⁻¹.toEuclideanLin (w.m (terminalIdx T) - ref.mβ)⟫)) +
        massKLTerm ref.cβ c := by
      rw [stateTrajectory_feedbackTrajectory hw c (terminalIdx T), ReferenceGaussianPair.β_def,
        toReal_klDiv_unbalancedGaussian hc_pos ref.hcβ _ _ hw.posDef_cov_term ref.hcovβ,
        Real.log_div ref.hcovβ.det_pos.ne' hw.posDef_cov_term.det_pos.ne', Fintype.card_fin,
        inner_sub_swap ref.covβ⁻¹ ref.mβ (w.m (terminalIdx T))]
    rw [hctrl, hkl₁, hklT, udcFeedbackTotalCost_def, udcFeedbackInnerCost_def,
      udcEndpointMeanCost_def, udcEndpointCovCost_def, uotPsi_def,
      ReferenceGaussianPair.logDetConst_def]; ring
/-- Exact `ℝ≥0∞` evaluation of `udcObjective` on any feasible `UDCFeedbackTrajectory`. -/
theorem udcObjective_feedbackTrajectory [NeZero T] (ref : ReferenceGaussianPair d)
    {sys : LinearControlSystem d d'} {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    {w : UDCFeedbackTrajectory d d' T} (hw : IsFeasibleUDCFeedback sys w) :
    udcObjective ref sys γ (w.initMeasure c) w.policy =
      ENNReal.ofReal (udcFeedbackTotalCost ref γ c w) := by
  rw [← toReal_udcObjective_feedbackTrajectory ref hγ hc hw,
    ENNReal.ofReal_toReal (udcObjective_feedbackTrajectory_ne_top ref γ hc hw)]
/-- Concrete witness on `d = d' = 1, T = 2, γ = 2, c = 1` confirming the extra-`γ` discrepancy. -/
theorem udcReducedPaperGammaPsi_discrepancy :
    let ref := ReferenceGaussianPair.std 1; let sys := LinearControlSystem.std 1 1
    let w : UDCFeedbackTrajectory 1 1 2 := ⟨0, fun _ ↦ 1, 0, 0, 0⟩
    IsFeasibleUDCFeedback sys w ∧
      (udcObjective ref sys 2 (w.initMeasure 1) w.policy).toReal = 0 ∧
      1 * udcFeedbackInnerCost ref 2 w + 2 * uotPsi ref 2 1 = -2 ∧
      (udcObjective ref sys 2 (w.initMeasure 1) w.policy).toReal ≠
        1 * udcFeedbackInnerCost ref 2 w + 2 * uotPsi ref 2 1 := by
  intro ref sys w
  have hA : sys.A = 1 := rfl; have hB : sys.B = 0 := rfl
  have hcα : ref.cα = 1 := rfl; have hcβ : ref.cβ = 1 := rfl
  have hmα : ref.mα = 0 := rfl; have hmβ : ref.mβ = 0 := rfl
  have hcovα : ref.covα = 1 := rfl; have hcovβ : ref.covβ = 1 := rfl
  have hw : IsFeasibleUDCFeedback sys w :=
    ⟨fun _ ↦ by dsimp [w]; simp [hA, hB], fun _ ↦ by dsimp [w]; simp [hA, hB],
     Matrix.PosDef.one, Matrix.PosDef.one, fun _ ↦ Matrix.PosSemidef.zero⟩
  have hcost0 : udcFeedbackTotalCost ref 2 1 w = 0 := by
    dsimp only [w]; simp [udcFeedbackTotalCost_def, udcFeedbackInnerCost_def,
      udcEndpointMeanCost_def, udcEndpointCovCost_def, uotPsi_def,
      ReferenceGaussianPair.logDetConst_def, hcα, hcβ, hmα, hmβ, hcovα, hcovβ]; norm_num
  have hpaper : 1 * udcFeedbackInnerCost ref 2 w + 2 * uotPsi ref 2 1 = -2 := by
    dsimp only [w]; simp [udcFeedbackInnerCost_def, udcEndpointMeanCost_def,
      udcEndpointCovCost_def, uotPsi_def, ReferenceGaussianPair.logDetConst_def,
      hcα, hcβ, hmα, hmβ, hcovα, hcovβ]; norm_num
  have hobj0 : (udcObjective ref sys 2 (w.initMeasure 1) w.policy).toReal = 0 := by
    rw [toReal_udcObjective_feedbackTrajectory ref (by norm_num) (by norm_num) hw, hcost0]
  exact ⟨hw, hobj0, hpaper, by rw [hobj0, hpaper]; norm_num⟩
/-- Empirical feedback trajectory extracted from any `(p1, U)`. -/
noncomputable def udcEmpiricalFeedbackTrajectory (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) :
    UDCFeedbackTrajectory d d' T :=
  ⟨udcStateMean sys p1 U, udcStateCov sys p1 U, udcControlMean sys p1 U,
    udcRegressionGain sys p1 U, udcCondControlCov sys p1 U⟩
theorem udcEmpiricalFeedbackTrajectory_def (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) :
    udcEmpiricalFeedbackTrajectory sys p1 U =
      ⟨udcStateMean sys p1 U, udcStateCov sys p1 U, udcControlMean sys p1 U,
        udcRegressionGain sys p1 U, udcCondControlCov sys p1 U⟩ := by rfl
@[simp] theorem initMeasure_udcEmpiricalFeedbackTrajectory [NeZero T]
    (sys : LinearControlSystem d d') (p1 : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ControlPolicy d d' T) :
    (udcEmpiricalFeedbackTrajectory sys p1 U).initMeasure (totalMass p1) =
      udcGaussianInit p1 := by
  rw [udcEmpiricalFeedbackTrajectory_def, UDCFeedbackTrajectory.initMeasure_def]; dsimp only
  rw [udcStateMean_def, udcStateCov_def, udcGaussianInit_def]; simp
@[simp] theorem policy_udcEmpiricalFeedbackTrajectory (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) :
    (udcEmpiricalFeedbackTrajectory sys p1 U).policy = udcGaussianPolicy sys p1 U := by
  ext s x
  rw [udcEmpiricalFeedbackTrajectory_def, UDCFeedbackTrajectory.policy_apply,
    udcGaussianPolicy_apply]
/-- Any admissible UDC pair with positive mass and finite `udcObjective` (`0 < γ`) yields a
feasible `udcEmpiricalFeedbackTrajectory`. -/
theorem isFeasibleUDCFeedback_empirical [NeZero T] {ref : ReferenceGaussianPair d}
    {sys : LinearControlSystem d d'} {γ : ℝ} (hγ : 0 < γ)
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hadm : IsAdmissibleUDC sys p1 U) (hc : 0 < totalMass p1)
    (hfin : udcObjective ref sys γ p1 U ≠ ⊤) :
    IsFeasibleUDCFeedback sys (udcEmpiricalFeedbackTrajectory sys p1 U) := by
  rw [udcObjective_def] at hfin
  obtain ⟨h12, h3⟩ := ENNReal.add_ne_top.mp hfin; obtain ⟨_, h2⟩ := ENNReal.add_ne_top.mp h12
  have hγ0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hp1_mem : HasFiniteSecondMoment p1 := by
    simpa only [stateTrajectory_initialIdx] using hadm.state_mem (initialIdx T)
  have hmassT : 0 < totalMass (stateTrajectory sys p1 U (terminalIdx T)) := by
    have := hp1_mem.isFiniteMeasure
    rwa [totalMass_stateTrajectory sys p1 U hadm.markov (terminalIdx T)]
  rw [udcEmpiricalFeedbackTrajectory_def]
  refine ⟨udcStateMean_stepNextIdx hadm, fun s ↦ (udcStateCov_stepNextIdx_feedback hadm s).symm,
    ?_, ?_, posSemidef_udcCondControlCov hadm⟩
  · simpa [udcStateCov_def] using
      posDef_covMatrix_normalizeMeasure_of_klDiv_ne_top hp1_mem hc ref.hcα ref.hcovα
        (fun ht ↦ h2 (by rw [← ReferenceGaussianPair.α_def] at ht; rw [ht, ENNReal.mul_top hγ0]))
  · simpa [udcStateCov_def] using
      posDef_covMatrix_normalizeMeasure_of_klDiv_ne_top (hadm.state_mem (terminalIdx T)) hmassT
        ref.hcβ ref.hcovβ
        (fun ht ↦ h3 (by rw [← ReferenceGaussianPair.β_def] at ht; rw [ht, ENNReal.mul_top hγ0]))
/-- Lifted covariance-steering trajectory tuple for the convex SDP subproblem. -/
@[ext] structure UDCLiftedTrajectory (d d' T : ℕ) where
  /-- State mean trajectory `{m_t}_{t : Fin T}`. -/
  m : Fin T → EuclideanSpace ℝ (Fin d)
  /-- State covariance trajectory `{Σ_t}_{t : Fin T}`. -/
  cov : Fin T → Matrix (Fin d) (Fin d) ℝ
  /-- Feedforward control mean trajectory `{v_t}_{t : Fin (T - 1)}`. -/
  v : Fin (T - 1) → EuclideanSpace ℝ (Fin d')
  /-- Lifted gain-covariance product `{S_t}_{t : Fin (T - 1)}` (`S_t = K_t Σ_t`). -/
  S : Fin (T - 1) → Matrix (Fin d') (Fin d) ℝ
  /-- Lifted control second-moment matrix `{Y_t}_{t : Fin (T - 1)}`. -/
  Y : Fin (T - 1) → Matrix (Fin d') (Fin d') ℝ
/-- Convex SDP feasibility set `ℱ` for `UDCLiftedTrajectory`. -/
structure IsFeasibleUDCLifted (sys : LinearControlSystem d d')
    (z : UDCLiftedTrajectory d d' T) : Prop where
  /-- Affine mean dynamics `m_{s+1} = A m_s + B v_s`. -/
  mean_step : ∀ s : Fin (T - 1), z.m (stepNextIdx s) =
    sys.A.toEuclideanLin (z.m (stepCurrIdx s)) + sys.B.toEuclideanLin (z.v s)
  /-- Affine covariance dynamics `Σ_{s+1} = A Σ_s Aᵀ + B S_s Aᵀ + A S_sᵀ Bᵀ + B Y_s Bᵀ`. -/
  cov_step : ∀ s : Fin (T - 1),
    z.cov (stepNextIdx s) =
      sys.A * z.cov (stepCurrIdx s) * sys.Aᵀ + sys.B * z.S s * sys.Aᵀ +
        sys.A * (z.S s)ᵀ * sys.Bᵀ + sys.B * z.Y s * sys.Bᵀ
  /-- Block positive-semidefinite LMI `fromBlocks Y_s S_s S_sᵀ Σ_s ≥ 0`. -/
  lmi : ∀ s : Fin (T - 1),
    (Matrix.fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ (z.cov (stepCurrIdx s))).PosSemidef
theorem isFeasibleUDCLifted_iff (sys : LinearControlSystem d d')
    (z : UDCLiftedTrajectory d d' T) :
    IsFeasibleUDCLifted sys z ↔
      (∀ s : Fin (T - 1), z.m (stepNextIdx s) =
        sys.A.toEuclideanLin (z.m (stepCurrIdx s)) + sys.B.toEuclideanLin (z.v s)) ∧
      (∀ s : Fin (T - 1), z.cov (stepNextIdx s) =
        sys.A * z.cov (stepCurrIdx s) * sys.Aᵀ + sys.B * z.S s * sys.Aᵀ +
          sys.A * (z.S s)ᵀ * sys.Bᵀ + sys.B * z.Y s * sys.Bᵀ) ∧
      ∀ s : Fin (T - 1),
        (Matrix.fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ (z.cov (stepCurrIdx s))).PosSemidef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
/-- Effective-domain lifted feasibility predicate with positive-definite endpoint covariances. -/
structure IsPosDefEndpointUDCLifted [NeZero T] (sys : LinearControlSystem d d')
    (z : UDCLiftedTrajectory d d' T) : Prop where
  /-- Membership in the closed convex feasible set `ℱ`. -/
  feasible : IsFeasibleUDCLifted sys z
  /-- Positive-definiteness of the initial covariance `Σ_1`. -/
  posDef_cov_init : (z.cov (initialIdx T)).PosDef
  /-- Positive-definiteness of the terminal covariance `Σ_T`. -/
  posDef_cov_term : (z.cov (terminalIdx T)).PosDef
theorem isPosDefEndpointUDCLifted_iff [NeZero T] (sys : LinearControlSystem d d')
    (z : UDCLiftedTrajectory d d' T) :
    IsPosDefEndpointUDCLifted sys z ↔
      IsFeasibleUDCLifted sys z ∧ (z.cov (initialIdx T)).PosDef ∧
        (z.cov (terminalIdx T)).PosDef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
/-- Real-valued lifted convex SDP objective `f(z) = ∑_s (‖v_s‖² + tr Y_s) + γ M + γ S`. -/
noncomputable def udcLiftedCost [NeZero T] (ref : ReferenceGaussianPair d)
    (γ : ℝ) (z : UDCLiftedTrajectory d d' T) : ℝ :=
  (∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace)) +
    γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
    γ * udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T))
theorem udcLiftedCost_def [NeZero T] (ref : ReferenceGaussianPair d) (γ : ℝ)
    (z : UDCLiftedTrajectory d d' T) :
    udcLiftedCost ref γ z =
      (∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace)) +
        γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
        γ * udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T)) := by rfl
/-- Extended-real lifted objective via `Matrix.negLogDetEReal`. -/
noncomputable def udcLiftedExtendedCost [NeZero T] (ref : ReferenceGaussianPair d)
    (γ : ℝ) (z : UDCLiftedTrajectory d d' T) : EReal :=
  (((∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace)) +
      γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
      γ * 2⁻¹ * ((ref.covα⁻¹ * z.cov (initialIdx T)).trace +
        (ref.covβ⁻¹ * z.cov (terminalIdx T)).trace) : ℝ) : EReal) +
    ((γ * 2⁻¹ : ℝ) : EReal) * Matrix.negLogDetEReal (z.cov (initialIdx T)) +
    ((γ * 2⁻¹ : ℝ) : EReal) * Matrix.negLogDetEReal (z.cov (terminalIdx T))
theorem udcLiftedExtendedCost_def [NeZero T] (ref : ReferenceGaussianPair d) (γ : ℝ)
    (z : UDCLiftedTrajectory d d' T) :
    udcLiftedExtendedCost ref γ z =
      (((∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace)) +
          γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
          γ * 2⁻¹ * ((ref.covα⁻¹ * z.cov (initialIdx T)).trace +
            (ref.covβ⁻¹ * z.cov (terminalIdx T)).trace) : ℝ) : EReal) +
        ((γ * 2⁻¹ : ℝ) : EReal) * Matrix.negLogDetEReal (z.cov (initialIdx T)) +
        ((γ * 2⁻¹ : ℝ) : EReal) * Matrix.negLogDetEReal (z.cov (terminalIdx T)) := by rfl
@[simp] theorem udcLiftedExtendedCost_of_posDef [NeZero T] (ref : ReferenceGaussianPair d)
    (γ : ℝ) {z : UDCLiftedTrajectory d d' T} (h₁ : (z.cov (initialIdx T)).PosDef)
    (hT : (z.cov (terminalIdx T)).PosDef) :
    udcLiftedExtendedCost ref γ z = ((udcLiftedCost ref γ z : ℝ) : EReal) := by
  rw [udcLiftedExtendedCost_def, Matrix.negLogDetEReal_of_posDef h₁,
    Matrix.negLogDetEReal_of_posDef hT, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_add, udcLiftedCost_def, udcEndpointCovCost_def]; congr 1; ring
/-- When `0 < γ` and an endpoint covariance is not `PosDef`, `udcLiftedExtendedCost` is `⊤`. -/
theorem udcLiftedExtendedCost_eq_top_of_not_posDef [NeZero T] (ref : ReferenceGaussianPair d)
    {γ : ℝ} (hγ : 0 < γ) {z : UDCLiftedTrajectory d d' T}
    (h : ¬ ((z.cov (initialIdx T)).PosDef ∧ (z.cov (terminalIdx T)).PosDef)) :
    udcLiftedExtendedCost ref γ z = ⊤ := by
  have hc : 0 < γ * 2⁻¹ := by positivity
  rw [udcLiftedExtendedCost_def]
  by_cases h₁ : (z.cov (initialIdx T)).PosDef
  · have hT : ¬ (z.cov (terminalIdx T)).PosDef := fun hT ↦ h ⟨h₁, hT⟩
    rw [Matrix.negLogDetEReal_of_posDef h₁, ← EReal.coe_mul, ← EReal.coe_add,
      Matrix.negLogDetEReal_of_not_posDef hT, EReal.coe_mul_top_of_pos hc,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · rw [Matrix.negLogDetEReal_of_not_posDef h₁, EReal.coe_mul_top_of_pos hc,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    by_cases hT : (z.cov (terminalIdx T)).PosDef
    · rw [Matrix.negLogDetEReal_of_posDef hT, ← EReal.coe_mul,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · rw [Matrix.negLogDetEReal_of_not_posDef hT, EReal.coe_mul_top_of_pos hc]; rfl
/-- Total lifted objective `c * f(z) + ψ(c)`. -/
noncomputable def udcLiftedTotalCost [NeZero T] (ref : ReferenceGaussianPair d)
    (γ c : ℝ) (z : UDCLiftedTrajectory d d' T) : ℝ :=
  c * udcLiftedCost ref γ z + uotPsi ref γ c
theorem udcLiftedTotalCost_def [NeZero T] (ref : ReferenceGaussianPair d) (γ c : ℝ)
    (z : UDCLiftedTrajectory d d' T) :
    udcLiftedTotalCost ref γ c z = c * udcLiftedCost ref γ z + uotPsi ref γ c := by rfl
/-- Forward covariance-steering lifting `(S_s = K_s Σ_s, Y_s = K_s Σ_s K_sᵀ + Σ_s^u)`. -/
noncomputable def UDCFeedbackTrajectory.toLifted
    (w : UDCFeedbackTrajectory d d' T) : UDCLiftedTrajectory d d' T :=
  ⟨w.m, w.cov, w.v, fun s ↦ w.K s * w.cov (stepCurrIdx s),
    fun s ↦ w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ + w.covU s⟩
theorem UDCFeedbackTrajectory.toLifted_def (w : UDCFeedbackTrajectory d d' T) :
    w.toLifted = ⟨w.m, w.cov, w.v, fun s ↦ w.K s * w.cov (stepCurrIdx s),
      fun s ↦ w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ + w.covU s⟩ := by rfl
@[simp, grind =] theorem UDCFeedbackTrajectory.toLifted_m (w : UDCFeedbackTrajectory d d' T) :
    w.toLifted.m = w.m := by rfl
@[simp, grind =] theorem UDCFeedbackTrajectory.toLifted_cov (w : UDCFeedbackTrajectory d d' T) :
    w.toLifted.cov = w.cov := by rfl
@[simp, grind =] theorem UDCFeedbackTrajectory.toLifted_v (w : UDCFeedbackTrajectory d d' T) :
    w.toLifted.v = w.v := by rfl
@[simp, grind =] theorem UDCFeedbackTrajectory.toLifted_S
    (w : UDCFeedbackTrajectory d d' T) (s : Fin (T - 1)) :
    w.toLifted.S s = w.K s * w.cov (stepCurrIdx s) := by rfl
@[simp, grind =] theorem UDCFeedbackTrajectory.toLifted_Y
    (w : UDCFeedbackTrajectory d d' T) (s : Fin (T - 1)) :
    w.toLifted.Y s = w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ + w.covU s := by rfl
/-- Inverse covariance-steering map `(K_s = S_s Σ_s⁺, Σ_s^u = Y_s - S_s Σ_s⁺ S_sᵀ)`. -/
noncomputable def UDCLiftedTrajectory.toFeedback
    (z : UDCLiftedTrajectory d d' T) : UDCFeedbackTrajectory d d' T :=
  ⟨z.m, z.cov, z.v, fun s ↦ z.S s * (z.cov (stepCurrIdx s)).hermitianPseudoInverse,
    fun s ↦ z.Y s - z.S s * (z.cov (stepCurrIdx s)).hermitianPseudoInverse * (z.S s)ᵀ⟩
theorem UDCLiftedTrajectory.toFeedback_def (z : UDCLiftedTrajectory d d' T) :
    z.toFeedback = ⟨z.m, z.cov, z.v,
      fun s ↦ z.S s * (z.cov (stepCurrIdx s)).hermitianPseudoInverse,
      fun s ↦ z.Y s - z.S s * (z.cov (stepCurrIdx s)).hermitianPseudoInverse * (z.S s)ᵀ⟩ := by rfl
@[simp, grind =] theorem UDCLiftedTrajectory.toFeedback_m (z : UDCLiftedTrajectory d d' T) :
    z.toFeedback.m = z.m := by rfl
@[simp, grind =] theorem UDCLiftedTrajectory.toFeedback_cov (z : UDCLiftedTrajectory d d' T) :
    z.toFeedback.cov = z.cov := by rfl
@[simp, grind =] theorem UDCLiftedTrajectory.toFeedback_v (z : UDCLiftedTrajectory d d' T) :
    z.toFeedback.v = z.v := by rfl
@[simp, grind =] theorem UDCLiftedTrajectory.toFeedback_K
    (z : UDCLiftedTrajectory d d' T) (s : Fin (T - 1)) :
    z.toFeedback.K s = z.S s * (z.cov (stepCurrIdx s)).hermitianPseudoInverse := by rfl
@[simp, grind =] theorem UDCLiftedTrajectory.toFeedback_covU
    (z : UDCLiftedTrajectory d d' T) (s : Fin (T - 1)) :
    z.toFeedback.covU s =
      z.Y s - z.S s * (z.cov (stepCurrIdx s)).hermitianPseudoInverse * (z.S s)ᵀ := by rfl
/-- Ordinary-inverse formula for `z.toFeedback.K s` when `z.cov (stepCurrIdx s)` is `PosDef`. -/
theorem UDCLiftedTrajectory.toFeedback_K_of_posDef
    (z : UDCLiftedTrajectory d d' T) {s : Fin (T - 1)} (h : (z.cov (stepCurrIdx s)).PosDef) :
    z.toFeedback.K s = z.S s * (z.cov (stepCurrIdx s))⁻¹ := by
  rw [UDCLiftedTrajectory.toFeedback_K, Matrix.hermitianPseudoInverse_of_posDef h]
/-- Ordinary-inverse Schur-complement formula for `z.toFeedback.covU s` when `PosDef`. -/
theorem UDCLiftedTrajectory.toFeedback_covU_of_posDef
    (z : UDCLiftedTrajectory d d' T) {s : Fin (T - 1)} (h : (z.cov (stepCurrIdx s)).PosDef) :
    z.toFeedback.covU s = z.Y s - z.S s * (z.cov (stepCurrIdx s))⁻¹ * (z.S s)ᵀ := by
  rw [UDCLiftedTrajectory.toFeedback_covU, Matrix.hermitianPseudoInverse_of_posDef h]
/-- Forward lifting preserves the inner objective identically. -/
@[simp] theorem udcLiftedCost_toLifted [NeZero T] (ref : ReferenceGaussianPair d) (γ : ℝ)
    (w : UDCFeedbackTrajectory d d' T) :
    udcLiftedCost ref γ w.toLifted = udcFeedbackInnerCost ref γ w := by
  rw [udcLiftedCost_def, udcFeedbackInnerCost_def]
  simp only [UDCFeedbackTrajectory.toLifted_v, UDCFeedbackTrajectory.toLifted_Y,
    UDCFeedbackTrajectory.toLifted_m, UDCFeedbackTrajectory.toLifted_cov]
  congr 2; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Matrix.trace_add, add_assoc]
/-- Forward lifting maps any `IsFeasibleUDCFeedback` trajectory to `IsPosDefEndpointUDCLifted`. -/
theorem IsFeasibleUDCFeedback.toLifted [NeZero T] {sys : LinearControlSystem d d'}
    {w : UDCFeedbackTrajectory d d' T} (hw : IsFeasibleUDCFeedback sys w) :
    IsPosDefEndpointUDCLifted sys w.toLifted := by
  refine ⟨⟨by simpa using hw.mean_step, fun s ↦ ?_, fun s ↦ ?_⟩,
    by simpa using hw.posDef_cov_init, by simpa using hw.posDef_cov_term⟩
  · have hsym := (Matrix.isHermitian_iff_isSymm.mp
      (hw.posSemidef_cov (stepCurrIdx s)).isHermitian).eq
    simp only [UDCFeedbackTrajectory.toLifted_cov, UDCFeedbackTrajectory.toLifted_S,
      UDCFeedbackTrajectory.toLifted_Y]
    rw [hw.cov_step s]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, hsym, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]; abel
  · have hS := hw.posSemidef_cov (stepCurrIdx s)
    have hsym := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
    let L : Matrix (Fin d' ⊕ Fin d) (Fin d' ⊕ Fin d) ℝ := Matrix.fromBlocks 1 (w.K s) 0 1
    have hcong : L * Matrix.fromBlocks (w.covU s) 0 0 (w.cov (stepCurrIdx s)) * Lᴴ =
        Matrix.fromBlocks (w.toLifted.Y s) (w.toLifted.S s) (w.toLifted.S s)ᵀ
          (w.toLifted.cov (stepCurrIdx s)) := by
      simp only [L, UDCFeedbackTrajectory.toLifted_Y, UDCFeedbackTrajectory.toLifted_S,
        UDCFeedbackTrajectory.toLifted_cov, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.transpose_mul, hsym, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc,
        add_comm (w.covU s)]
    exact hcong ▸ (Matrix.posSemidef_fromBlocks_zero_iff.mpr
      ⟨hw.posSemidef_covU s, hS⟩).mul_mul_conjTranspose_same L
/-- Right-inverse property `z.toFeedback.toLifted = z` on `IsFeasibleUDCLifted` trajectories. -/
theorem IsFeasibleUDCLifted.toLifted_toFeedback_and_posSemidef
    {sys : LinearControlSystem d d'} {z : UDCLiftedTrajectory d d' T}
    (hz : IsFeasibleUDCLifted sys z) :
    z.toFeedback.toLifted = z ∧ ∀ s : Fin (T - 1), (z.toFeedback.covU s).PosSemidef := by
  have hstep : ∀ s : Fin (T - 1),
      z.toFeedback.K s * z.cov (stepCurrIdx s) = z.S s ∧
      (z.toFeedback.covU s).PosSemidef := fun s ↦ by
    obtain ⟨_, hker, hschur⟩ :=
      Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp (hz.lmi s)
    rw [Matrix.mul_sub, Matrix.mul_one,
      (Matrix.commute_hermitianPseudoInverse (z.cov (stepCurrIdx s))).eq, sub_eq_zero] at hker
    rw [UDCLiftedTrajectory.toFeedback_K, UDCLiftedTrajectory.toFeedback_covU]
    exact ⟨by rw [Matrix.mul_assoc]; exact hker.symm, hschur⟩
  refine ⟨UDCLiftedTrajectory.ext (by simp) (by simp) (by simp)
    (funext fun s ↦ by
      rw [UDCFeedbackTrajectory.toLifted_S, UDCLiftedTrajectory.toFeedback_cov, (hstep s).1])
    (funext fun s ↦ ?_), fun s ↦ (hstep s).2⟩
  have habs := (hstep s).1
  have hsymP := (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_hermitianPseudoInverse (z.cov (stepCurrIdx s)))).eq
  rw [UDCFeedbackTrajectory.toLifted_Y, UDCLiftedTrajectory.toFeedback_cov, habs,
    UDCLiftedTrajectory.toFeedback_K, UDCLiftedTrajectory.toFeedback_covU, Matrix.transpose_mul,
    hsymP, Matrix.mul_assoc, add_sub_cancel]
/-- Right-inverse identity `z.toFeedback.toLifted = z` for `IsFeasibleUDCLifted` trajectories. -/
theorem IsFeasibleUDCLifted.toLifted_toFeedback {sys : LinearControlSystem d d'}
    {z : UDCLiftedTrajectory d d' T} (hz : IsFeasibleUDCLifted sys z) :
    z.toFeedback.toLifted = z :=
  (hz.toLifted_toFeedback_and_posSemidef).1
/-- Inverse lifting maps any `IsPosDefEndpointUDCLifted` trajectory to `IsFeasibleUDCFeedback`. -/
theorem IsPosDefEndpointUDCLifted.toFeedback [NeZero T] {sys : LinearControlSystem d d'}
    {z : UDCLiftedTrajectory d d' T} (hz : IsPosDefEndpointUDCLifted sys z) :
    IsFeasibleUDCFeedback sys z.toFeedback := by
  obtain ⟨hinv, hcovU⟩ := hz.feasible.toLifted_toFeedback_and_posSemidef
  refine ⟨by simpa using hz.feasible.mean_step, fun s ↦ ?_,
    by simpa using hz.posDef_cov_init, by simpa using hz.posDef_cov_term, hcovU⟩
  have hS : z.toFeedback.K s * z.cov (stepCurrIdx s) = z.S s := by
    simpa using congrFun (congrArg UDCLiftedTrajectory.S hinv) s
  have hY : z.toFeedback.K s * z.cov (stepCurrIdx s) * (z.toFeedback.K s)ᵀ +
      z.toFeedback.covU s = z.Y s := by
    simpa using congrFun (congrArg UDCLiftedTrajectory.Y hinv) s
  have hsymC : (z.cov (stepCurrIdx s))ᵀ = z.cov (stepCurrIdx s) :=
    (Matrix.isHermitian_iff_isSymm.mp
      (Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp
        (hz.feasible.lmi s)).1.isHermitian).eq
  simp only [UDCLiftedTrajectory.toFeedback_cov]
  rw [hz.feasible.cov_step s, ← hY, ← hS]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, hsymC, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]; abel
/-- Inverse lifting preserves the inner objective value on `IsFeasibleUDCLifted` trajectories. -/
theorem IsFeasibleUDCLifted.udcFeedbackInnerCost_toFeedback [NeZero T]
    (ref : ReferenceGaussianPair d) (γ : ℝ) {sys : LinearControlSystem d d'}
    {z : UDCLiftedTrajectory d d' T} (hz : IsFeasibleUDCLifted sys z) :
    udcFeedbackInnerCost ref γ z.toFeedback = udcLiftedCost ref γ z := by
  rw [← udcLiftedCost_toLifted, hz.toLifted_toFeedback]

end ReducedAndLiftedSDP
end Papers.arxiv_2605_04246
