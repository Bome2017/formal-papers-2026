module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

/-!
# Continuous-Time Matrix Lyapunov and Forward Filtering Riccati Equations

This module develops under standard Lean axioms the continuous-time matrix linear-algebraic and
differential-equation foundations for forward covariance and Kalman-Bucy filtering propagation:

1. Positive definite and positive semidefinite matrix utilities: invertibility and positivity of
   Gram matrices `H * Hᵀ` and `(H * Hᵀ)⁻¹`, nonnegativity and faithfulness of the weighted trace
   pairing `(Dᵀ * R * D * Σm).trace` for `R.PosDef` and `Σm.PosSemidef`, and entrywise / supremum
   norm bounds `|X i j| ≤ X.trace` and `‖X‖ ≤ X.trace` for positive semidefinite matrices.
2. Carathéodory and classical solutions of the forward matrix Lyapunov differential equation
   `X' = A X + X Aᵀ + Ω`, including global existence, uniqueness, continuous/classical
   differentiability, a.e. congruence, symmetry preservation, and positive semidefiniteness
   preservation via backward adjoint Carathéodory propagation.
3. Global non-blow-up Carathéodory and classical solutions of the forward Kalman-Bucy filtering
   matrix differential Riccati equation `P' = A P + P Aᵀ - P Ψ P + Ω` via radial retraction,
   Joseph-form Lyapunov positivity, and `L¹` trace Grönwall a priori bounds.

## Main declarations

* `Papers.«arxiv-2603.04994».posDef_mul_transpose_self_of_isUnit`,
  `Papers.«arxiv-2603.04994».posDef_inv_mul_transpose_self_of_isUnit`,
  `Papers.«arxiv-2603.04994».trace_transpose_mul_posDef_mul_posSemidef_nonneg`,
  `Papers.«arxiv-2603.04994».trace_transpose_mul_posDef_mul_posSemidef_eq_zero_iff`,
  `Papers.«arxiv-2603.04994».abs_apply_le_trace_of_posSemidef`,
  `Papers.«arxiv-2603.04994».norm_le_trace_of_posSemidef`.
* `Papers.«arxiv-2603.04994».lyapunovRHS`, `Papers.«arxiv-2603.04994».IsForwardLyapunovSolOn`,
  `Papers.«arxiv-2603.04994».forwardLyapunovSol`,
  `Papers.«arxiv-2603.04994».exists_isForwardLyapunovSolOn`,
  `Papers.«arxiv-2603.04994».IsForwardLyapunovSolOn.posSemidef`.
* `Papers.«arxiv-2603.04994».riccatiFilterRHS`, `Papers.«arxiv-2603.04994».IsForwardRiccatiSolOn`,
  `Papers.«arxiv-2603.04994».forwardRiccatiSol`,
  `Papers.«arxiv-2603.04994».exists_isForwardRiccatiSolOn`,
  `Papers.«arxiv-2603.04994».IsForwardRiccatiSolOn.posSemidef`.

## Source correspondence

* `draft_natcompsci.tex`:
  Kalman-Bucy filtering Riccati ODE `(eq:P)`, Lyapunov covariance propagation ODE, and positive
  semidefinite matrix trace coercivity lemmas used in the proof of the main theorem.

## Formalization notes

None in the differential equations and algebraic identities formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal Topology

/-- Scoped `ENormedAddCommMonoid` instance on finite matrices induced by the entrywise supremum
norm `Matrix.normedAddCommGroup`. -/
@[instance_reducible]
scoped instance instMatrixENormedAddCommMonoid {m n α : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup α] : ENormedAddCommMonoid (Matrix m n α) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix m n α) Matrix.normedAddCommGroup

/-- Scoped `PseudoMetrizableSpace` instance on finite matrices over a pseudometric space. -/
scoped instance instMatrixPseudoMetrizableSpace {m n α : Type*} [Finite m] [Finite n]
    [PseudoMetricSpace α] : TopologicalSpace.PseudoMetrizableSpace (Matrix m n α) := by
  have _ : Fintype m := Fintype.ofFinite m
  have _ : Fintype n := Fintype.ofFinite n
  exact inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (m → n → α))

/-! ### 1. Matrix Positivity, Trace, and Entrywise Supremum Norm Helpers -/

section MatrixUtilities

/-- For an invertible square real matrix `H`, the Gram matrix `H * Hᵀ` is positive definite. -/
theorem posDef_mul_transpose_self_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : IsUnit H) : (H * Hᵀ).PosDef := by
  have hpsd : (H * Hᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose H
  have hHT : IsUnit Hᵀ :=
    (isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp hH)
  exact hpsd.posDef_iff_isUnit.mpr (hH.mul hHT)

/-- For an invertible square real matrix `H`, the inverse Gram matrix `(H * Hᵀ)⁻¹` is positive
definite. -/
theorem posDef_inv_mul_transpose_self_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : IsUnit H) : (H * Hᵀ)⁻¹.PosDef :=
  (posDef_mul_transpose_self_of_isUnit hH).inv

/-- For an invertible square real matrix `H`, `(H * Hᵀ)⁻¹` is symmetric. -/
theorem isSymm_inv_mul_transpose_self_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : IsUnit H) : (H * Hᵀ)⁻¹.IsSymm :=
  (posDef_inv_mul_transpose_self_of_isUnit hH).isHermitian.isSymm

private lemma posSemidef_transpose_mul_mul {ι κ : Type*} [Finite ι] [Fintype κ]
    {A : Matrix κ κ ℝ} (hA : A.PosSemidef) (B : Matrix κ ι ℝ) :
    (Bᵀ * A * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same B

private lemma posSemidef_mul_mul_transpose {ι κ : Type*} [Fintype ι] [Finite κ]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (B : Matrix κ ι ℝ) :
    (B * A * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same B

/-- **Weighted trace nonnegativity:** for `R` positive semidefinite (in particular positive
definite), `M` positive semidefinite, and any rectangular matrix `D`, the trace of
`Dᵀ * R * D * M` is nonnegative. -/
theorem trace_transpose_mul_posSemidef_mul_posSemidef_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R : Matrix κ κ ℝ} (hR : R.PosSemidef) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (D : Matrix κ ι ℝ) : 0 ≤ (Dᵀ * R * D * M).trace := by
  classical
  obtain ⟨L, hL, -, rfl⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hM.isHermitian
      (QuasispectrumRestricts.nnreal_of_nonneg hM.nonneg)
  have hLsymm : Lᵀ = L := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hL.star_eq
  have hcycle : (Dᵀ * R * D * (L * L)).trace = ((D * L)ᵀ * R * (D * L)).trace := by
    rw [transpose_mul, hLsymm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm (Dᵀ * R * D * L) L]
    simp only [Matrix.mul_assoc]
  rw [hcycle]
  exact (posSemidef_transpose_mul_mul hR (D * L)).trace_nonneg

/-- **Weighted trace nonnegativity for positive definite `R`:** for `R.PosDef`, `M.PosSemidef`,
and any `D`, `0 ≤ (Dᵀ * R * D * M).trace`. -/
theorem trace_transpose_mul_posDef_mul_posSemidef_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R : Matrix κ κ ℝ} (hR : R.PosDef) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (D : Matrix κ ι ℝ) : 0 ≤ (Dᵀ * R * D * M).trace :=
  trace_transpose_mul_posSemidef_mul_posSemidef_nonneg hR.posSemidef hM D

/-- **Faithfulness of the `R`-weighted trace pairing against a positive semidefinite covariance:**
for `R.PosDef` and `M.PosSemidef`, `(Dᵀ * R * D * M).trace = 0` if and only if `D * M = 0`. -/
theorem trace_transpose_mul_posDef_mul_posSemidef_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R : Matrix κ κ ℝ} (hR : R.PosDef) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (D : Matrix κ ι ℝ) : (Dᵀ * R * D * M).trace = 0 ↔ D * M = 0 := by
  classical
  constructor
  · intro htr
    obtain ⟨L, hL, -, rfl⟩ :=
      CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hM.isHermitian
        (QuasispectrumRestricts.nnreal_of_nonneg hM.nonneg)
    have hLsymm : Lᵀ = L := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hL.star_eq
    have hcycle : ((D * L)ᵀ * R * (D * L)).trace = 0 := by
      rw [transpose_mul, hLsymm, ← htr, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        trace_mul_comm (Dᵀ * R * D * L) L]
      simp only [Matrix.mul_assoc]
    have hM0 : (D * L)ᵀ * R * (D * L) = 0 :=
      ((posSemidef_transpose_mul_mul hR.posSemidef (D * L)).trace_eq_zero_iff).mp hcycle
    have hDL : D * L = 0 := by
      ext k i
      have hcol : (D * L) *ᵥ Pi.single i 1 = 0 := by
        by_contra hne
        have hpos := hR.dotProduct_mulVec_pos hne
        have hzero : star ((D * L) *ᵥ Pi.single i 1) ⬝ᵥ (R *ᵥ ((D * L) *ᵥ Pi.single i 1)) = 0 := by
          have heq : Pi.single i (1 : ℝ) ⬝ᵥ (((D * L)ᵀ * R * (D * L)) *ᵥ Pi.single i 1) =
              star ((D * L) *ᵥ Pi.single i 1) ⬝ᵥ (R *ᵥ ((D * L) *ᵥ Pi.single i 1)) := by
            rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
              vecMul_transpose, dotProduct_mulVec]
          rw [← heq, hM0, zero_mulVec, dotProduct_zero]
        exact hpos.ne' hzero
      simpa using congrFun hcol k
    rw [← Matrix.mul_assoc, hDL, Matrix.zero_mul]
  · intro h0
    rw [Matrix.mul_assoc _ D M, h0, Matrix.mul_zero, trace_zero]

/-- Every entry of a real positive semidefinite matrix is bounded in absolute value by its trace. -/
theorem abs_apply_le_trace_of_posSemidef {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (i j : ι) : |X i j| ≤ X.trace := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hX.diag_nonneg (i := i))]
    exact Finset.single_le_sum (fun k _ ↦ hX.diag_nonneg (i := k)) (Finset.mem_univ i)
  · have hsymm : X.IsSymm := hX.isHermitian.isSymm
    let eᵢ : ι → ℝ := Pi.single i 1
    let eⱼ : ι → ℝ := Pi.single j 1
    have hii : eᵢ ⬝ᵥ (X *ᵥ eᵢ) = X i i := by simp [eᵢ]
    have hjj : eⱼ ⬝ᵥ (X *ᵥ eⱼ) = X j j := by simp [eⱼ]
    have hij_val : eᵢ ⬝ᵥ (X *ᵥ eⱼ) = X i j := by simp [eᵢ, eⱼ]
    have hplus : 0 ≤ X i i + X j j + 2 * X i j := by
      have h1 : 0 ≤ (eᵢ + eⱼ) ⬝ᵥ (X *ᵥ (eᵢ + eⱼ)) := by
        simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg (eᵢ + eⱼ)
      rwa [hsymm.add_dotProduct_mulVec_add, hii, hjj, hij_val] at h1
    have hminus : 0 ≤ X i i + X j j - 2 * X i j := by
      have h2 : 0 ≤ (eᵢ - eⱼ) ⬝ᵥ (X *ᵥ (eᵢ - eⱼ)) := by
        simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg (eᵢ - eⱼ)
      rwa [hsymm.sub_dotProduct_mulVec_sub, hii, hjj, hij_val] at h2
    have habs : 2 * |X i j| ≤ X i i + X j j := by
      rcases le_total 0 (X i j) with h0 | h0
      · rw [abs_of_nonneg h0]; linarith
      · rw [abs_of_nonpos h0]; linarith
    have hsum_pair : X i i + X j j ≤ X.trace := by
      have hpair : ({i, j} : Finset ι).sum (fun k ↦ X k k) = X i i + X j j :=
        Finset.sum_pair hij
      rw [← hpair, trace]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ ↦ hX.diag_nonneg (i := k)
    linarith [abs_nonneg (X i j)]

/-- Under the entrywise supremum norm (`Matrix.Norms.Elementwise`) on `Matrix ι ι ℝ`, every
positive semidefinite matrix satisfies `‖X‖ ≤ X.trace`. -/
theorem norm_le_trace_of_posSemidef {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) : ‖X‖ ≤ X.trace := by
  rw [Matrix.norm_le_iff hX.trace_nonneg]
  intro i j
  simpa only [Real.norm_eq_abs] using abs_apply_le_trace_of_posSemidef hX i j

private lemma norm_matrix_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    ‖A * B‖ ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i k
  rw [Matrix.mul_apply, Real.norm_eq_abs]
  calc |∑ j : n, A i j * B j k|
      ≤ ∑ j : n, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, ‖A‖ * ‖B‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma norm_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    ‖A *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ j : n, A i j * v j|
      ≤ ∑ j : n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, ‖A‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (Matrix.norm_apply_le_norm A) (norm_le_pi_norm v j)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖A‖ * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma continuous_matrix_mul {m n p : Type*} [Fintype n] :
    Continuous (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2) :=
  continuous_matrix fun i k ↦ by
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact Continuous.mul
      (f := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 i j)
      (g := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.2 j k)
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_snd))

private lemma contDiff_matrix_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] :
    ContDiff ℝ 1 (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun k ↦ ?_
  simp only [Matrix.mul_apply]
  refine ContDiff.sum fun j _ ↦ ContDiff.mul ?_ ?_
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ n → ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Matrix m n ℝ) (Matrix n p ℝ)))).contDiff
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p ↦ ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ p → ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (Matrix m n ℝ) (Matrix n p ℝ)))).contDiff

private lemma continuous_matrix_transpose {m n : Type*} :
    Continuous (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) :=
  continuous_matrix fun i j ↦
    (continuous_apply i).comp (continuous_apply j)

private def continuousLinearMap_transpose (m n : Type*) :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  { toLinearMap := (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap
    cont := continuous_matrix_transpose }

private def continuousLinearMap_apply {m n : Type*} (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    cont := (continuous_apply j).comp (continuous_apply i) }

private def continuousLinearMap_trace (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.traceLinearMap n ℝ ℝ
    cont := continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).comp (continuous_apply i) }

private lemma integrableOn_mul_continuousOn_real {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ((Integrable.norm hk).mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_matrix_mul_continuousOn {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {A : ℝ → Matrix m n ℝ} {P : ℝ → Matrix n p ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T)) (hP : ContinuousOn P (Icc 0 T)) :
    IntegrableOn (fun s ↦ A s * P s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  refine ((Integrable.norm hA).const_mul ((Fintype.card n : ℝ) * max M 0)).mono'
    (continuous_matrix_mul.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (hP.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
    (by positivity : 0 ≤ (Fintype.card n : ℝ) * ‖A s‖)
  exact (norm_matrix_mul_le _ _).trans (by linarith)

private lemma integrableOn_continuousOn_mul_matrix {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {P : ℝ → Matrix m n ℝ} {A : ℝ → Matrix n p ℝ} {T : ℝ}
    (hP : ContinuousOn P (Icc 0 T)) (hA : IntegrableOn A (Icc 0 T)) :
    IntegrableOn (fun s ↦ P s * A s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  refine ((Integrable.norm hA).const_mul ((Fintype.card n : ℝ) * max M 0)).mono'
    (continuous_matrix_mul.comp_aestronglyMeasurable
      ((hP.aestronglyMeasurable measurableSet_Icc).prodMk hA.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
      (Nat.cast_nonneg (Fintype.card n))) (norm_nonneg (A s))
  exact (norm_matrix_mul_le _ _).trans (by linarith)

end MatrixUtilities

/-! ### 2. Continuous-Time Forward Matrix Lyapunov Differential Equation -/

section ForwardLyapunov

variable {ι : Type*} [Fintype ι]

/-- Right-hand side `A * X + X * Aᵀ + Ω` of the continuous-time forward matrix Lyapunov
differential equation. -/
def lyapunovRHS (A Ω X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A * X + X * Aᵀ + Ω

/-- Definitional unfolding of `lyapunovRHS`. -/
theorem lyapunovRHS_def (A Ω X : Matrix ι ι ℝ) :
    lyapunovRHS A Ω X = A * X + X * Aᵀ + Ω := rfl

@[simp, grind =]
theorem lyapunovRHS_apply (A Ω X : Matrix ι ι ℝ) (i j : ι) :
    lyapunovRHS A Ω X i j = (A * X) i j + (X * Aᵀ) i j + Ω i j := rfl

/-- `lyapunovRHS A Ω X` is symmetric whenever `Ω` and `X` are symmetric. -/
theorem isSymm_lyapunovRHS {A Ω X : Matrix ι ι ℝ} (hΩ : Ω.IsSymm) (hX : X.IsSymm) :
    (lyapunovRHS A Ω X).IsSymm := by
  rw [lyapunovRHS_def, Matrix.IsSymm, transpose_add, transpose_add, transpose_mul,
    transpose_mul, transpose_transpose, hX.eq, hΩ.eq, add_comm (X * Aᵀ) (A * X)]

/-- Predicate asserting that `X : ℝ → Matrix ι ι ℝ` is a Carathéodory solution on `[0, T]` of the
forward matrix Lyapunov equation `X' = A X + X Aᵀ + Ω` with initial value `X 0 = X₀`. -/
def IsForwardLyapunovSolOn (A Ω : ℝ → Matrix ι ι ℝ) (X₀ : Matrix ι ι ℝ) (T : ℝ)
    (X : ℝ → Matrix ι ι ℝ) : Prop :=
  AbsolutelyContinuousOnInterval X 0 T ∧ X 0 = X₀ ∧
    ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t, lyapunovRHS (A s) (Ω s) (X s)

/-- Definitional unfolding of `IsForwardLyapunovSolOn`. -/
theorem isForwardLyapunovSolOn_def (A Ω : ℝ → Matrix ι ι ℝ) (X₀ : Matrix ι ι ℝ) (T : ℝ)
    (X : ℝ → Matrix ι ι ℝ) :
    IsForwardLyapunovSolOn A Ω X₀ T X =
      (AbsolutelyContinuousOnInterval X 0 T ∧ X 0 = X₀ ∧
        ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t, lyapunovRHS (A s) (Ω s) (X s)) := rfl

@[simp, grind =]
theorem isForwardLyapunovSolOn_iff (A Ω : ℝ → Matrix ι ι ℝ) (X₀ : Matrix ι ι ℝ) (T : ℝ)
    (X : ℝ → Matrix ι ι ℝ) :
    IsForwardLyapunovSolOn A Ω X₀ T X ↔
      AbsolutelyContinuousOnInterval X 0 T ∧ X 0 = X₀ ∧
        ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t, lyapunovRHS (A s) (Ω s) (X s) := Iff.rfl

/-- Carathéodory-Lipschitz regularity of `(t, X) ↦ lyapunovRHS (A t) (Ω t) X` on `[0, T]`. -/
theorem isCaratheodoryLipschitzOn_lyapunov {A Ω : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T)) (hΩ : IntegrableOn Ω (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (fun t X ↦ lyapunovRHS (A t) (Ω t) X) 0 T
      (fun t ↦ 2 * (Fintype.card ι : ℝ) * ‖A t‖) := by
  refine ⟨hT, (Integrable.norm hA).const_mul (2 * (Fintype.card ι : ℝ)),
    Eventually.of_forall fun t ↦ by positivity, ?_, ?_,
    Eventually.of_forall fun t X Y ↦ ?_⟩
  · intro X
    have hAX : AEStronglyMeasurable (fun t ↦ A t * X) (volume.restrict (Icc 0 T)) :=
      continuous_matrix_mul.comp_aestronglyMeasurable
        (hA.aestronglyMeasurable.prodMk aestronglyMeasurable_const)
    have hXAT : AEStronglyMeasurable (fun t ↦ X * (A t)ᵀ) (volume.restrict (Icc 0 T)) :=
      continuous_matrix_mul.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk
          (continuous_matrix_transpose.comp_aestronglyMeasurable hA.aestronglyMeasurable))
    exact (hAX.add hXAT).add hΩ.aestronglyMeasurable
  · have hzero : (fun t ↦ lyapunovRHS (A t) (Ω t) 0) = Ω := by
      ext t i j
      simp
    rw [hzero]
    exact hΩ
  · have hdiff : lyapunovRHS (A t) (Ω t) X - lyapunovRHS (A t) (Ω t) Y =
        A t * (X - Y) + (X - Y) * (A t)ᵀ := by
      simp only [lyapunovRHS_def, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hdiff]
    calc ‖A t * (X - Y) + (X - Y) * (A t)ᵀ‖
        ≤ ‖A t * (X - Y)‖ + ‖(X - Y) * (A t)ᵀ‖ := norm_add_le _ _
      _ ≤ (Fintype.card ι : ℝ) * ‖A t‖ * ‖X - Y‖ +
            (Fintype.card ι : ℝ) * ‖X - Y‖ * ‖(A t)ᵀ‖ :=
          add_le_add (norm_matrix_mul_le _ _) (norm_matrix_mul_le _ _)
      _ = (2 * (Fintype.card ι : ℝ) * ‖A t‖) * ‖X - Y‖ := by
          rw [Matrix.norm_transpose]; ring

/-- Named global Carathéodory solution of the forward matrix Lyapunov differential equation
`X' = A X + X Aᵀ + Ω`, `X(0) = X₀` on `[0, T]` when `0 ≤ T` and `A, Ω ∈ L¹([0, T])`. -/
noncomputable def forwardLyapunovSol (A Ω : ℝ → Matrix ι ι ℝ) (X₀ : Matrix ι ι ℝ) (T : ℝ) :
    ℝ → Matrix ι ι ℝ := by
  classical
  exact if h : 0 ≤ T ∧ IntegrableOn A (Icc 0 T) ∧ IntegrableOn Ω (Icc 0 T) then
    (isCaratheodoryLipschitzOn_lyapunov h.1 h.2.1 h.2.2).forwardSol X₀
  else
    fun _ ↦ X₀

/-- `forwardLyapunovSol A Ω X₀ T` solves `IsForwardLyapunovSolOn A Ω X₀ T` whenever `0 ≤ T` and
`A, Ω` are integrable on `[0, T]`. -/
theorem isForwardLyapunovSolOn_forwardLyapunovSol {A Ω : ℝ → Matrix ι ι ℝ}
    {X₀ : Matrix ι ι ℝ} {T : ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) :
    IsForwardLyapunovSolOn A Ω X₀ T (forwardLyapunovSol A Ω X₀ T) := by
  have hcond : 0 ≤ T ∧ IntegrableOn A (Icc 0 T) ∧ IntegrableOn Ω (Icc 0 T) := ⟨hT, hA, hΩ⟩
  have hsol_eq : forwardLyapunovSol A Ω X₀ T =
      (isCaratheodoryLipschitzOn_lyapunov hT hA hΩ).forwardSol X₀ := by
    simp only [forwardLyapunovSol, dite_eq_left hcond]
  rw [hsol_eq]
  have hf := isCaratheodoryLipschitzOn_lyapunov hT hA hΩ
  exact ⟨hf.absolutelyContinuousOnInterval_forwardSol X₀, hf.forwardSol_initial X₀,
    hf.forwardSol_eq_add_intervalIntegral X₀⟩

@[simp, grind =]
theorem forwardLyapunovSol_zero (A Ω : ℝ → Matrix ι ι ℝ) (X₀ : Matrix ι ι ℝ) (T : ℝ) :
    forwardLyapunovSol A Ω X₀ T 0 = X₀ := by
  classical
  by_cases h : 0 ≤ T ∧ IntegrableOn A (Icc 0 T) ∧ IntegrableOn Ω (Icc 0 T)
  · have hsol_eq : forwardLyapunovSol A Ω X₀ T =
        (isCaratheodoryLipschitzOn_lyapunov h.1 h.2.1 h.2.2).forwardSol X₀ := by
      simp only [forwardLyapunovSol, dite_eq_left h]
    rw [hsol_eq, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]
  · simp only [forwardLyapunovSol, dite_eq_right h]

/-- **Global existence for the continuous-time forward matrix Lyapunov equation.** -/
theorem exists_isForwardLyapunovSolOn {A Ω : ℝ → Matrix ι ι ℝ} (X₀ : Matrix ι ι ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T)) (hΩ : IntegrableOn Ω (Icc 0 T)) :
    ∃ X : ℝ → Matrix ι ι ℝ, IsForwardLyapunovSolOn A Ω X₀ T X :=
  ⟨forwardLyapunovSol A Ω X₀ T, isForwardLyapunovSolOn_forwardLyapunovSol hT hA hΩ⟩

/-- Continuity of any solution of `IsForwardLyapunovSolOn` on `[0, T]`. -/
theorem IsForwardLyapunovSolOn.continuousOn {A Ω : ℝ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ}
    {T : ℝ} {X : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hX : IsForwardLyapunovSolOn A Ω X₀ T X) :
    ContinuousOn X (Icc 0 T) := by
  have h := hX.1.continuousOn
  rw [uIcc_of_le hT] at h
  exact h

/-- **Uniqueness of continuous integral solutions of the forward matrix Lyapunov equation.** -/
theorem eqOn_of_lyapunov_integral {A Ω : ℝ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ} {T : ℝ}
    {X₁ X₂ : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) (hX₁ : ContinuousOn X₁ (Icc 0 T))
    (hX₂ : ContinuousOn X₂ (Icc 0 T))
    (h₁ : ∀ t ∈ Icc 0 T, X₁ t = X₀ + ∫ s in (0 : ℝ)..t, lyapunovRHS (A s) (Ω s) (X₁ s))
    (h₂ : ∀ t ∈ Icc 0 T, X₂ t = X₀ + ∫ s in (0 : ℝ)..t, lyapunovRHS (A s) (Ω s) (X₂ s)) :
    EqOn X₁ X₂ (Icc 0 T) := by
  have hf := isCaratheodoryLipschitzOn_lyapunov hT hA hΩ
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hX₁ h₁).trans
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hX₂ h₂).symm

/-- **Uniqueness for `IsForwardLyapunovSolOn` on `[0, T]`.** -/
theorem IsForwardLyapunovSolOn.eqOn {A Ω : ℝ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ} {T : ℝ}
    {X₁ X₂ : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) (h₁ : IsForwardLyapunovSolOn A Ω X₀ T X₁)
    (h₂ : IsForwardLyapunovSolOn A Ω X₀ T X₂) :
    EqOn X₁ X₂ (Icc 0 T) :=
  eqOn_of_lyapunov_integral hT hA hΩ (h₁.continuousOn hT) (h₂.continuousOn hT) h₁.2.2 h₂.2.2

/-- Almost-everywhere differentiability of a forward Lyapunov Carathéodory solution. -/
theorem IsForwardLyapunovSolOn.ae_hasDerivAt {A Ω : ℝ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ}
    {T : ℝ} {X : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) (hX : IsForwardLyapunovSolOn A Ω X₀ T X) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (lyapunovRHS (A t) (Ω t) (X t)) t := by
  have hf := isCaratheodoryLipschitzOn_lyapunov hT hA hΩ
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (hf.integrableOn_comp (hX.continuousOn hT))).mpr fun t ht ↦ by
      rw [hX.2.1]; exact hX.2.2 t ht).2

private lemma hasDerivWithinAt_integral_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ ∫ s in c..r, g s) (g t) (Icc a b) t := by
  have hint : IntervalIntegrable g volume c t :=
    (hg.mono (ordConnected_Icc.uIcc_subset hc ht)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Icc a b] t) volume :=
    hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hAux : [Fact (t ∈ Icc a b)] →
      HasDerivWithinAt (fun r ↦ ∫ s in c..r, g s) (g t) (Icc a b) t := by
    intro _
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) (t := Icc a b)
      hint hmeas (hg t ht)
  exact @hAux ⟨ht⟩

/-- Classical `HasDerivWithinAt` on `[0, T]` for `IsForwardLyapunovSolOn` when `A` and `Ω` are
continuous on `[0, T]`. -/
theorem IsForwardLyapunovSolOn.hasDerivWithinAt {A Ω : ℝ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ}
    {T : ℝ} {X : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hΩ : ContinuousOn Ω (Icc 0 T)) (hX : IsForwardLyapunovSolOn A Ω X₀ T X) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt X (lyapunovRHS (A t) (Ω t) (X t)) (Icc 0 T) t := by
  intro t ht
  have hXcont := hX.continuousOn hT
  have hRHS_cont : ContinuousOn (fun s ↦ lyapunovRHS (A s) (Ω s) (X s)) (Icc 0 T) :=
    ((continuous_matrix_mul.comp_continuousOn (hA.prodMk hXcont)).add
      (continuous_matrix_mul.comp_continuousOn
        (hXcont.prodMk (continuous_matrix_transpose.comp_continuousOn hA)))).add hΩ
  have hprim := hasDerivWithinAt_integral_of_continuousOn hRHS_cont (left_mem_Icc.mpr hT) ht
  exact (hprim.const_add X₀).congr (fun r hr ↦ hX.2.2 r hr) (hX.2.2 t ht)

/-- Almost-everywhere congruence of `IsForwardLyapunovSolOn` with respect to `A` and `Ω`. -/
theorem isForwardLyapunovSolOn_congr_ae {A₁ A₂ Ω₁ Ω₂ : ℝ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ}
    {T : ℝ} {X : ℝ → Matrix ι ι ℝ}
    (hA : A₁ =ᵐ[volume.restrict (Icc 0 T)] A₂)
    (hΩ : Ω₁ =ᵐ[volume.restrict (Icc 0 T)] Ω₂) :
    IsForwardLyapunovSolOn A₁ Ω₁ X₀ T X ↔ IsForwardLyapunovSolOn A₂ Ω₂ X₀ T X := by
  have hcongr : ∀ t ∈ Icc 0 T,
      (∫ s in (0 : ℝ)..t, lyapunovRHS (A₁ s) (Ω₁ s) (X s)) =
        ∫ s in (0 : ℝ)..t, lyapunovRHS (A₂ s) (Ω₂ s) (X s) := by
    intro t ht
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hA,
      (ae_restrict_iff' measurableSet_Icc).mp hΩ] with s hsA hsΩ hst
    rw [uIoc_of_le ht.1] at hst
    have hs : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    rw [hsA hs, hsΩ hs]
  exact ⟨fun ⟨hac, h0, hint⟩ ↦ ⟨hac, h0, fun t ht ↦ by rw [← hcongr t ht]; exact hint t ht⟩,
    fun ⟨hac, h0, hint⟩ ↦ ⟨hac, h0, fun t ht ↦ by rw [hcongr t ht]; exact hint t ht⟩⟩

private lemma intervalIntegral_matrix_apply {m n : Type*} [Fintype m] [Fintype n]
    {F : ℝ → Matrix m n ℝ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) (i : m) (j : n) :
    (∫ s in a..b, F s) i j = ∫ s in a..b, F s i j :=
  ((continuousLinearMap_apply i j).intervalIntegral_comp_comm hF).symm

private lemma intervalIntegral_matrix_transpose {m n : Type*} [Fintype m] [Fintype n]
    {F : ℝ → Matrix m n ℝ} {T t : ℝ} (hF : IntegrableOn F (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, F s)ᵀ = ∫ s in (0 : ℝ)..t, (F s)ᵀ := by
  have hi : IntervalIntegrable F volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hF.mono_set (Icc_subset_Icc_right ht.2))
  have hiT : IntervalIntegrable (fun s ↦ (F s)ᵀ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (Integrable.mono' (Integrable.norm (hF.mono_set (Icc_subset_Icc_right ht.2)))
        (continuous_matrix_transpose.comp_aestronglyMeasurable
          (hF.mono_set (Icc_subset_Icc_right ht.2)).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ by rw [Matrix.norm_transpose]))
  ext i j
  rw [transpose_apply, intervalIntegral_matrix_apply hi j i,
    intervalIntegral_matrix_apply hiT i j]
  rfl

/-- **Symmetry preservation for the forward matrix Lyapunov equation.** -/
theorem IsForwardLyapunovSolOn.isSymm {A Ω : ℝ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ} {T : ℝ}
    {X : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) (hX₀ : X₀.IsSymm)
    (hΩ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).IsSymm)
    (hX : IsForwardLyapunovSolOn A Ω X₀ T X) :
    ∀ t ∈ Icc 0 T, (X t).IsSymm := by
  have hf := isCaratheodoryLipschitzOn_lyapunov hT hA hΩ
  have hRHS_int : IntegrableOn (fun s ↦ lyapunovRHS (A s) (Ω s) (X s)) (Icc 0 T) :=
    hf.integrableOn_comp (hX.continuousOn hT)
  have hXT_cont : ContinuousOn (fun t ↦ (X t)ᵀ) (Icc 0 T) :=
    continuous_matrix_transpose.comp_continuousOn (hX.continuousOn hT)
  have hXT_sol : ∀ t ∈ Icc 0 T,
      (X t)ᵀ = X₀ + ∫ s in (0 : ℝ)..t, lyapunovRHS (A s) (Ω s) (X s)ᵀ := by
    intro t ht
    have hxt := congrArg Matrix.transpose (hX.2.2 t ht)
    rw [transpose_add, hX₀.eq, intervalIntegral_matrix_transpose hRHS_int ht] at hxt
    rw [hxt]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΩ_symm] with s hsΩ hst
    rw [uIoc_of_le ht.1] at hst
    have hs : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    simp only [lyapunovRHS_def, transpose_add, transpose_mul, transpose_transpose, (hsΩ hs).eq]
    abel
  have heq := eqOn_of_lyapunov_integral hT hA hΩ hXT_cont (hX.continuousOn hT) hXT_sol hX.2.2
  intro t ht
  exact heq ht

/-- **Positive semidefiniteness preservation for the forward matrix Lyapunov equation.**
If `X₀` is positive semidefinite and `Ω(t)` is a.e. positive semidefinite on `[0, T]`, then
`X(t)` is positive semidefinite for every `t ∈ [0, T]`. -/
theorem IsForwardLyapunovSolOn.posSemidef {A Ω : ℝ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ} {T : ℝ}
    {X : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) (hX₀ : X₀.PosSemidef)
    (hΩ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).PosSemidef)
    (hX : IsForwardLyapunovSolOn A Ω X₀ T X) :
    ∀ t ∈ Icc 0 T, (X t).PosSemidef := by
  have hX_symm : ∀ t ∈ Icc 0 T, (X t).IsSymm :=
    hX.isSymm hT hA hΩ hX₀.isHermitian.isSymm
      (hΩ_psd.mono fun _ ht ↦ ht.isHermitian.isSymm)
  intro t₁ ht₁
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hX_symm t₁ ht₁)) fun v ↦ ?_
  rw [star_trivial]
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
  have hA₁ : IntegrableOn A (Icc 0 t₁) := hA.mono_set hsub
  have hadj_lip : ODE.IsCaratheodoryLipschitzOn
      (fun s (z : ι → ℝ) ↦ -((A s)ᵀ *ᵥ z)) 0 t₁
      (fun s ↦ (Fintype.card ι : ℝ) * ‖A s‖) := by
    refine ⟨ht₁.1, (Integrable.norm hA₁).const_mul (Fintype.card ι : ℝ),
      Eventually.of_forall fun _ ↦ by positivity, ?_, ?_,
      Eventually.of_forall fun s z₁ z₂ ↦ ?_⟩
    · intro z
      have hcont_mv : Continuous (fun M : Matrix ι ι ℝ ↦ -(Mᵀ *ᵥ z)) := by
        refine continuous_neg.comp (continuous_pi fun i ↦ ?_)
        simp only [mulVec, dotProduct, transpose_apply]
        refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
        exact Continuous.mul
          (f := fun M : Matrix ι ι ℝ ↦ M j i)
          (g := fun _ : Matrix ι ι ℝ ↦ z j)
          ((continuous_apply i).comp (continuous_apply j)) continuous_const
      exact hcont_mv.comp_aestronglyMeasurable hA₁.aestronglyMeasurable
    · simpa only [mulVec_zero, neg_zero] using integrableOn_zero
    · rw [neg_sub_neg, ← mulVec_sub, norm_sub_rev]
      calc ‖(A s)ᵀ *ᵥ (z₂ - z₁)‖
          ≤ (Fintype.card ι : ℝ) * ‖(A s)ᵀ‖ * ‖z₂ - z₁‖ := norm_mulVec_le _ _
        _ = ((Fintype.card ι : ℝ) * ‖A s‖) * ‖z₂ - z₁‖ := by
            rw [Matrix.norm_transpose, mul_assoc]
  let z : ℝ → (ι → ℝ) := hadj_lip.backwardSol v
  have hz_ac : AbsolutelyContinuousOnInterval z 0 t₁ :=
    hadj_lip.absolutelyContinuousOnInterval_backwardSol v
  have hz_term : z t₁ = v := hadj_lip.backwardSol_terminal v
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t₁), HasDerivAt z (-((A s)ᵀ *ᵥ z s)) s :=
    hadj_lip.ae_hasDerivAt_backwardSol v
  have hX_ac₁ : AbsolutelyContinuousOnInterval X 0 t₁ :=
    hX.1.mono (by rw [uIcc_of_le ht₁.1, uIcc_of_le hT]; exact hsub)
  have hX_deriv₁ : ∀ᵐ s ∂volume.restrict (Icc 0 t₁),
      HasDerivAt X (lyapunovRHS (A s) (Ω s) (X s)) s :=
    ae_restrict_of_ae_restrict_of_subset hsub (hX.ae_hasDerivAt hT hA hΩ)
  let Qform : (ι → ℝ) × Matrix ι ι ℝ → ℝ := fun p ↦ p.1 ⬝ᵥ (p.2 *ᵥ p.1)
  have hQ_smooth : ContDiff ℝ 1 Qform := by
    simp only [Qform, dotProduct, mulVec]
    refine ContDiff.sum fun i _ ↦ ContDiff.mul ?_ (ContDiff.sum fun j _ ↦ ContDiff.mul ?_ ?_)
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (Matrix ι ι ℝ))).contDiff
    · exact ((continuousLinearMap_apply i j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (Matrix ι ι ℝ))).contDiff
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (Matrix ι ι ℝ))).contDiff
  let φ : ℝ → ℝ := fun s ↦ z s ⬝ᵥ (X s *ᵥ z s)
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 t₁ :=
    (hz_ac.prodMk hX_ac₁).comp_of_contDiffAt (φ := Qform) fun _ _ ↦ hQ_smooth.contDiffAt
  have hφ_deriv_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t₁),
      deriv φ s = z s ⬝ᵥ (Ω s *ᵥ z s) := by
    filter_upwards [hz_deriv, hX_deriv₁] with s hzs hXs
    have hz_coord (i : ι) : HasDerivAt (fun r ↦ z r i) ((-((A s)ᵀ *ᵥ z s)) i) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s hzs
    have hX_entry (i j : ι) : HasDerivAt (fun r ↦ X r i j) (lyapunovRHS (A s) (Ω s) (X s) i j) s :=
      (continuousLinearMap_apply i j).hasFDerivAt.comp_hasDerivAt s hXs
    have hφ_hd : HasDerivAt φ
        ((-((A s)ᵀ *ᵥ z s)) ⬝ᵥ (X s *ᵥ z s) +
          z s ⬝ᵥ (lyapunovRHS (A s) (Ω s) (X s) *ᵥ z s + X s *ᵥ (-((A s)ᵀ *ᵥ z s)))) s := by
      have hsum_hd : HasDerivAt (fun r ↦ ∑ i : ι, z r i * ∑ j : ι, X r i j * z r j)
          (∑ i : ι, (((-((A s)ᵀ *ᵥ z s)) i) * (∑ j : ι, X s i j * z s j) +
            z s i * ∑ j : ι, (lyapunovRHS (A s) (Ω s) (X s) i j * z s j +
              X s i j * (-((A s)ᵀ *ᵥ z s)) j))) s :=
        HasDerivAt.fun_sum fun i _ ↦ (hz_coord i).mul
          (HasDerivAt.fun_sum fun j _ ↦ (hX_entry i j).mul (hz_coord j))
      refine (hsum_hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [dotProduct, mulVec, Pi.add_apply, Finset.mul_sum, Finset.sum_add_distrib]
    have hcancel :
        (-((A s)ᵀ *ᵥ z s)) ⬝ᵥ (X s *ᵥ z s) +
          z s ⬝ᵥ (lyapunovRHS (A s) (Ω s) (X s) *ᵥ z s + X s *ᵥ (-((A s)ᵀ *ᵥ z s))) =
            z s ⬝ᵥ (Ω s *ᵥ z s) := by
      have h1 : (-((A s)ᵀ *ᵥ z s)) ⬝ᵥ (X s *ᵥ z s) = -(z s ⬝ᵥ ((A s * X s) *ᵥ z s)) := by
        rw [neg_dotProduct, mulVec_transpose (A s) (z s), ← dotProduct_mulVec, mulVec_mulVec]
      have h2 : z s ⬝ᵥ (X s *ᵥ (-((A s)ᵀ *ᵥ z s))) = -(z s ⬝ᵥ ((X s * (A s)ᵀ) *ᵥ z s)) := by
        rw [mulVec_neg, dotProduct_neg, mulVec_mulVec]
      rw [h1, dotProduct_add, h2, lyapunovRHS_def, add_mulVec, add_mulVec, dotProduct_add,
        dotProduct_add]; ring
    rw [hφ_hd.deriv, hcancel]
  have hΩ₁_psd := ae_restrict_of_ae_restrict_of_subset hsub hΩ_psd
  have hd_nonneg : ∀ᵐ s ∂volume.restrict (Icc 0 t₁), 0 ≤ deriv φ s := by
    filter_upwards [hφ_deriv_ae, hΩ₁_psd] with s hds hΩs
    rw [hds]; simpa only [star_trivial] using hΩs.dotProduct_mulVec_nonneg (z s)
  have hint_nonneg : 0 ≤ φ t₁ - φ 0 := by
    rw [← hφ_ac.integral_deriv_eq_sub]
    simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_ae_restrict
      ht₁.1 (intervalIntegrable_const (c := (0 : ℝ))) hφ_ac.intervalIntegrable_deriv hd_nonneg
  have hφ0_nonneg : 0 ≤ φ 0 := by
    dsimp only [φ]; rw [hX.2.1]; simpa only [star_trivial] using hX₀.dotProduct_mulVec_nonneg (z 0)
  have hφt₁ : φ t₁ = v ⬝ᵥ (X t₁ *ᵥ v) := by dsimp only [φ]; rw [hz_term]
  linarith

end ForwardLyapunov

/-! ### 3. Continuous-Time Forward Filtering Matrix Differential Riccati Equation -/

section ForwardRiccati

variable {ι : Type*} [Fintype ι]

/-- Right-hand side `A * P + P * Aᵀ - P * Ψ * P + Ω` of the continuous-time forward Kalman-Bucy
filtering matrix differential Riccati equation. -/
def riccatiFilterRHS (A Ψ Ω P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A * P + P * Aᵀ - P * Ψ * P + Ω

/-- Definitional unfolding of `riccatiFilterRHS`. -/
theorem riccatiFilterRHS_def (A Ψ Ω P : Matrix ι ι ℝ) :
    riccatiFilterRHS A Ψ Ω P = A * P + P * Aᵀ - P * Ψ * P + Ω := rfl

@[simp, grind =]
theorem riccatiFilterRHS_apply (A Ψ Ω P : Matrix ι ι ℝ) (i j : ι) :
    riccatiFilterRHS A Ψ Ω P i j = (A * P) i j + (P * Aᵀ) i j - (P * Ψ * P) i j + Ω i j := rfl

/-- `riccatiFilterRHS A Ψ Ω P` is symmetric whenever `Ψ`, `Ω`, and `P` are symmetric. -/
theorem isSymm_riccatiFilterRHS {A Ψ Ω P : Matrix ι ι ℝ}
    (hΨ : Ψ.IsSymm) (hΩ : Ω.IsSymm) (hP : P.IsSymm) :
    (riccatiFilterRHS A Ψ Ω P).IsSymm := by
  rw [riccatiFilterRHS_def, Matrix.IsSymm, transpose_add, transpose_sub, transpose_add,
    transpose_mul, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
    hP.eq, hΨ.eq, hΩ.eq, Matrix.mul_assoc, add_comm (P * Aᵀ) (A * P)]

/-- Feedback-damping identity rewriting `riccatiFilterRHS A Ψ Ω P` as a symmetric-forcing
Lyapunov right-hand side with drift `A - (1 / 2) • (P * Ψ)` and forcing `Ω`:
`A * P + P * Aᵀ - P * Ψ * P + Ω = (A - (1 / 2) • (P * Ψ)) * P + P * (A - (1 / 2) • (P * Ψ))ᵀ + Ω`
whenever `P` and `Ψ` are symmetric. -/
theorem riccatiFilterRHS_eq_lyapunovRHS_half {A Ψ Ω P : Matrix ι ι ℝ}
    (hΨ : Ψ.IsSymm) (hP : P.IsSymm) :
    riccatiFilterRHS A Ψ Ω P =
      lyapunovRHS (A - (2⁻¹ : ℝ) • (P * Ψ)) Ω P := by
  rw [riccatiFilterRHS_def, lyapunovRHS_def, Matrix.sub_mul, transpose_sub, Matrix.mul_sub,
    transpose_smul, transpose_mul, hΨ.eq, hP.eq, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc P Ψ P]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Joseph-form identity rewriting `riccatiFilterRHS A Ψ Ω P` as a positive-semidefinite-forcing
Lyapunov right-hand side with drift `A - P * Ψ` and forcing `P * Ψ * P + Ω` whenever `P` and `Ψ`
are symmetric. -/
theorem riccatiFilterRHS_eq_lyapunovRHS_joseph {A Ψ Ω P : Matrix ι ι ℝ}
    (hΨ : Ψ.IsSymm) (hP : P.IsSymm) :
    riccatiFilterRHS A Ψ Ω P =
      lyapunovRHS (A - P * Ψ) (P * Ψ * P + Ω) P := by
  rw [riccatiFilterRHS_def, lyapunovRHS_def, Matrix.sub_mul, transpose_sub, Matrix.mul_sub,
    transpose_mul, hΨ.eq, hP.eq, ← Matrix.mul_assoc P Ψ P]
  abel

/-- Predicate asserting that `P : ℝ → Matrix ι ι ℝ` is a Carathéodory solution on `[0, T]` of the
forward filtering matrix differential Riccati equation `P' = A P + P Aᵀ - P Ψ P + Ω` with initial
covariance `P 0 = P₀`. -/
def IsForwardRiccatiSolOn (A Ψ Ω : ℝ → Matrix ι ι ℝ) (P₀ : Matrix ι ι ℝ) (T : ℝ)
    (P : ℝ → Matrix ι ι ℝ) : Prop :=
  AbsolutelyContinuousOnInterval P 0 T ∧ P 0 = P₀ ∧
    ∀ t ∈ Icc 0 T, P t = P₀ + ∫ s in (0 : ℝ)..t, riccatiFilterRHS (A s) (Ψ s) (Ω s) (P s)

/-- Definitional unfolding of `IsForwardRiccatiSolOn`. -/
theorem isForwardRiccatiSolOn_def (A Ψ Ω : ℝ → Matrix ι ι ℝ) (P₀ : Matrix ι ι ℝ) (T : ℝ)
    (P : ℝ → Matrix ι ι ℝ) :
    IsForwardRiccatiSolOn A Ψ Ω P₀ T P =
      (AbsolutelyContinuousOnInterval P 0 T ∧ P 0 = P₀ ∧
        ∀ t ∈ Icc 0 T, P t = P₀ + ∫ s in (0 : ℝ)..t, riccatiFilterRHS (A s) (Ψ s) (Ω s) (P s)) :=
  rfl

@[simp, grind =]
theorem isForwardRiccatiSolOn_iff (A Ψ Ω : ℝ → Matrix ι ι ℝ) (P₀ : Matrix ι ι ℝ) (T : ℝ)
    (P : ℝ → Matrix ι ι ℝ) :
    IsForwardRiccatiSolOn A Ψ Ω P₀ T P ↔
      AbsolutelyContinuousOnInterval P 0 T ∧ P 0 = P₀ ∧
        ∀ t ∈ Icc 0 T, P t = P₀ + ∫ s in (0 : ℝ)..t, riccatiFilterRHS (A s) (Ψ s) (Ω s) (P s) :=
  Iff.rfl

/-- Continuity of any solution of `IsForwardRiccatiSolOn` on `[0, T]`. -/
theorem IsForwardRiccatiSolOn.continuousOn {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ}
    {T : ℝ} {P : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hP : IsForwardRiccatiSolOn A Ψ Ω P₀ T P) :
    ContinuousOn P (Icc 0 T) := by
  have h := hP.1.continuousOn
  rw [uIcc_of_le hT] at h
  exact h

private lemma integrableOn_riccatiFilterRHS_of_continuousOn {A Ψ Ω P : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T)) (hΨ : IntegrableOn Ψ (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) (hP : ContinuousOn P (Icc 0 T)) :
    IntegrableOn (fun s ↦ riccatiFilterRHS (A s) (Ψ s) (Ω s) (P s)) (Icc 0 T) := by
  have hAT : IntegrableOn (fun s ↦ (A s)ᵀ) (Icc 0 T) :=
    (Integrable.norm hA).mono'
      (continuous_matrix_transpose.comp_aestronglyMeasurable hA.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [Matrix.norm_transpose])
  have hPΨ : IntegrableOn (fun s ↦ P s * Ψ s) (Icc 0 T) :=
    integrableOn_continuousOn_mul_matrix hP hΨ
  have hPΨP : IntegrableOn (fun s ↦ P s * Ψ s * P s) (Icc 0 T) :=
    integrableOn_matrix_mul_continuousOn hPΨ hP
  exact (((integrableOn_matrix_mul_continuousOn hA hP).add
    (integrableOn_continuousOn_mul_matrix hP hAT)).sub hPΨP).add hΩ

/-- **Uniqueness of continuous integral solutions of the forward filtering Riccati equation.** -/
theorem eqOn_of_riccatiFilter_integral {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ} {T : ℝ}
    {P₁ P₂ : ℝ → Matrix ι ι ℝ} (_hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΨ : IntegrableOn Ψ (Icc 0 T)) (hΩ : IntegrableOn Ω (Icc 0 T))
    (hP₁ : ContinuousOn P₁ (Icc 0 T)) (hP₂ : ContinuousOn P₂ (Icc 0 T))
    (h₁ : ∀ t ∈ Icc 0 T, P₁ t = P₀ + ∫ s in (0 : ℝ)..t, riccatiFilterRHS (A s) (Ψ s) (Ω s) (P₁ s))
    (h₂ : ∀ t ∈ Icc 0 T, P₂ t = P₀ + ∫ s in (0 : ℝ)..t, riccatiFilterRHS (A s) (Ψ s) (Ω s) (P₂ s)) :
    EqOn P₁ P₂ (Icc 0 T) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hP₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hP₂
  let B : ℝ := max (max M₁ M₂) 0
  have hB : 0 ≤ B := le_max_right _ 0
  have hB₁ : ∀ s ∈ Icc 0 T, ‖P₁ s‖ ≤ B := fun s hs ↦
    (hM₁ s hs).trans ((le_max_left M₁ M₂).trans (le_max_left _ 0))
  have hB₂ : ∀ s ∈ Icc 0 T, ‖P₂ s‖ ≤ B := fun s hs ↦
    (hM₂ s hs).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))
  let k : ℝ → ℝ := fun s ↦
    2 * (Fintype.card ι : ℝ) * ‖A s‖ + 2 * (Fintype.card ι : ℝ) ^ 2 * B * ‖Ψ s‖
  have hk_int : IntegrableOn k (Icc 0 T) :=
    ((Integrable.norm hA).const_mul (2 * (Fintype.card ι : ℝ))).add
      ((Integrable.norm hΨ).const_mul (2 * (Fintype.card ι : ℝ) ^ 2 * B))
  have hk_nonneg : ∀ s, 0 ≤ k s := fun s ↦ by dsimp only [k]; positivity
  have hu_cont : ContinuousOn (fun t ↦ ‖P₁ t - P₂ t‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn (hP₁.sub hP₂)
  have hu_bound : ∀ t ∈ Icc 0 T,
      ‖P₁ t - P₂ t‖ ≤ (0 : ℝ) + ∫ s in (0 : ℝ)..t, k s * ‖P₁ s - P₂ s‖ := by
    intro t ht; rw [zero_add]
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_riccatiFilterRHS_of_continuousOn hA hΨ hΩ hP₁).mono_set hsub)
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_riccatiFilterRHS_of_continuousOn hA hΨ hΩ hP₂).mono_set hsub)
    have hdiff_eq : P₁ t - P₂ t = ∫ s in (0 : ℝ)..t,
        (riccatiFilterRHS (A s) (Ψ s) (Ω s) (P₁ s) -
          riccatiFilterRHS (A s) (Ψ s) (Ω s) (P₂ s)) := by
      rw [h₁ t ht, h₂ t ht, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hi₁ hi₂]
    rw [hdiff_eq]
    have hku_int : IntervalIntegrable (fun s ↦ k s * ‖P₁ s - P₂ s‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (integrableOn_mul_continuousOn_real (hk_int.mono_set hsub) (hu_cont.mono hsub))
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 (hi₁.sub hi₂).norm hku_int fun s hs ↦ ?_)
    have hsT : s ∈ Icc 0 T := hsub hs
    have halg : riccatiFilterRHS (A s) (Ψ s) (Ω s) (P₁ s) -
          riccatiFilterRHS (A s) (Ψ s) (Ω s) (P₂ s) =
        (A s * (P₁ s - P₂ s) + (P₁ s - P₂ s) * (A s)ᵀ) -
          ((P₁ s - P₂ s) * Ψ s * P₁ s + P₂ s * Ψ s * (P₁ s - P₂ s)) := by
      simp only [riccatiFilterRHS_def, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [halg]
    have hlin : ‖A s * (P₁ s - P₂ s) + (P₁ s - P₂ s) * (A s)ᵀ‖ ≤
        2 * (Fintype.card ι : ℝ) * ‖A s‖ * ‖P₁ s - P₂ s‖ := by
      calc ‖A s * (P₁ s - P₂ s) + (P₁ s - P₂ s) * (A s)ᵀ‖
          ≤ ‖A s * (P₁ s - P₂ s)‖ + ‖(P₁ s - P₂ s) * (A s)ᵀ‖ := norm_add_le _ _
        _ ≤ (Fintype.card ι : ℝ) * ‖A s‖ * ‖P₁ s - P₂ s‖ +
              (Fintype.card ι : ℝ) * ‖P₁ s - P₂ s‖ * ‖(A s)ᵀ‖ :=
            add_le_add (norm_matrix_mul_le _ _) (norm_matrix_mul_le _ _)
        _ = 2 * (Fintype.card ι : ℝ) * ‖A s‖ * ‖P₁ s - P₂ s‖ := by rw [Matrix.norm_transpose]; ring
    have hquad₁ : ‖(P₁ s - P₂ s) * Ψ s * P₁ s‖ ≤
        (Fintype.card ι : ℝ) ^ 2 * B * ‖Ψ s‖ * ‖P₁ s - P₂ s‖ := by
      have h1 := hB₁ s hsT
      calc ‖(P₁ s - P₂ s) * Ψ s * P₁ s‖
          ≤ (Fintype.card ι : ℝ) * ‖(P₁ s - P₂ s) * Ψ s‖ * ‖P₁ s‖ := norm_matrix_mul_le _ _
        _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ‖P₁ s - P₂ s‖ * ‖Ψ s‖) * B := by
            gcongr; exact norm_matrix_mul_le _ _
        _ = (Fintype.card ι : ℝ) ^ 2 * B * ‖Ψ s‖ * ‖P₁ s - P₂ s‖ := by ring
    have hquad₂ : ‖P₂ s * Ψ s * (P₁ s - P₂ s)‖ ≤
        (Fintype.card ι : ℝ) ^ 2 * B * ‖Ψ s‖ * ‖P₁ s - P₂ s‖ := by
      have h2 := hB₂ s hsT
      calc ‖P₂ s * Ψ s * (P₁ s - P₂ s)‖
          ≤ (Fintype.card ι : ℝ) * ‖P₂ s * Ψ s‖ * ‖P₁ s - P₂ s‖ := norm_matrix_mul_le _ _
        _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * B * ‖Ψ s‖) * ‖P₁ s - P₂ s‖ := by
            gcongr; exact (norm_matrix_mul_le _ _).trans (by gcongr)
        _ = (Fintype.card ι : ℝ) ^ 2 * B * ‖Ψ s‖ * ‖P₁ s - P₂ s‖ := by ring
    calc ‖(A s * (P₁ s - P₂ s) + (P₁ s - P₂ s) * (A s)ᵀ) -
            ((P₁ s - P₂ s) * Ψ s * P₁ s + P₂ s * Ψ s * (P₁ s - P₂ s))‖
        ≤ ‖A s * (P₁ s - P₂ s) + (P₁ s - P₂ s) * (A s)ᵀ‖ +
            (‖(P₁ s - P₂ s) * Ψ s * P₁ s‖ + ‖P₂ s * Ψ s * (P₁ s - P₂ s)‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ k s * ‖P₁ s - P₂ s‖ := by dsimp only [k]; linarith
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int
    (Eventually.of_forall hk_nonneg) hu_bound
  intro t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hgron t ht))

/-- **Uniqueness for `IsForwardRiccatiSolOn` on `[0, T]`.** -/
theorem IsForwardRiccatiSolOn.eqOn {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ} {T : ℝ}
    {P₁ P₂ : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΨ : IntegrableOn Ψ (Icc 0 T)) (hΩ : IntegrableOn Ω (Icc 0 T))
    (h₁ : IsForwardRiccatiSolOn A Ψ Ω P₀ T P₁) (h₂ : IsForwardRiccatiSolOn A Ψ Ω P₀ T P₂) :
    EqOn P₁ P₂ (Icc 0 T) :=
  eqOn_of_riccatiFilter_integral hT hA hΨ hΩ (h₁.continuousOn hT) (h₂.continuousOn hT)
    h₁.2.2 h₂.2.2

/-- Almost-everywhere differentiability of a forward Riccati Carathéodory solution. -/
theorem IsForwardRiccatiSolOn.ae_hasDerivAt {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ}
    {T : ℝ} {P : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΨ : IntegrableOn Ψ (Icc 0 T)) (hΩ : IntegrableOn Ω (Icc 0 T))
    (hP : IsForwardRiccatiSolOn A Ψ Ω P₀ T P) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt P (riccatiFilterRHS (A t) (Ψ t) (Ω t) (P t)) t := by
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (integrableOn_riccatiFilterRHS_of_continuousOn hA hΨ hΩ (hP.continuousOn hT))).mpr
      fun t ht ↦ by rw [hP.2.1]; exact hP.2.2 t ht).2

/-- Classical `HasDerivWithinAt` on `[0, T]` for `IsForwardRiccatiSolOn` when `A`, `Ψ`, and `Ω`
are continuous on `[0, T]`. -/
theorem IsForwardRiccatiSolOn.hasDerivWithinAt {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ}
    {T : ℝ} {P : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hΨ : ContinuousOn Ψ (Icc 0 T)) (hΩ : ContinuousOn Ω (Icc 0 T))
    (hP : IsForwardRiccatiSolOn A Ψ Ω P₀ T P) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt P (riccatiFilterRHS (A t) (Ψ t) (Ω t) (P t)) (Icc 0 T) t := by
  intro t ht
  have hPcont := hP.continuousOn hT
  have hRHS_cont : ContinuousOn (fun s ↦ riccatiFilterRHS (A s) (Ψ s) (Ω s) (P s)) (Icc 0 T) :=
    (((continuous_matrix_mul.comp_continuousOn (hA.prodMk hPcont)).add
      (continuous_matrix_mul.comp_continuousOn
        (hPcont.prodMk (continuous_matrix_transpose.comp_continuousOn hA)))).sub
      (continuous_matrix_mul.comp_continuousOn
        ((continuous_matrix_mul.comp_continuousOn (hPcont.prodMk hΨ)).prodMk hPcont))).add hΩ
  have hprim := hasDerivWithinAt_integral_of_continuousOn hRHS_cont (left_mem_Icc.mpr hT) ht
  exact (hprim.const_add P₀).congr (fun r hr ↦ hP.2.2 r hr) (hP.2.2 t ht)

/-- Almost-everywhere congruence of `IsForwardRiccatiSolOn` with respect to `A`, `Ψ`, and `Ω`. -/
theorem isForwardRiccatiSolOn_congr_ae {A₁ A₂ Ψ₁ Ψ₂ Ω₁ Ω₂ : ℝ → Matrix ι ι ℝ}
    {P₀ : Matrix ι ι ℝ} {T : ℝ} {P : ℝ → Matrix ι ι ℝ}
    (hA : A₁ =ᵐ[volume.restrict (Icc 0 T)] A₂)
    (hΨ : Ψ₁ =ᵐ[volume.restrict (Icc 0 T)] Ψ₂)
    (hΩ : Ω₁ =ᵐ[volume.restrict (Icc 0 T)] Ω₂) :
    IsForwardRiccatiSolOn A₁ Ψ₁ Ω₁ P₀ T P ↔ IsForwardRiccatiSolOn A₂ Ψ₂ Ω₂ P₀ T P := by
  have hcongr : ∀ t ∈ Icc 0 T,
      (∫ s in (0 : ℝ)..t, riccatiFilterRHS (A₁ s) (Ψ₁ s) (Ω₁ s) (P s)) =
        ∫ s in (0 : ℝ)..t, riccatiFilterRHS (A₂ s) (Ψ₂ s) (Ω₂ s) (P s) := by
    intro t ht
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hA,
      (ae_restrict_iff' measurableSet_Icc).mp hΨ,
      (ae_restrict_iff' measurableSet_Icc).mp hΩ] with s hsA hsΨ hsΩ hst
    rw [uIoc_of_le ht.1] at hst
    have hs : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    rw [hsA hs, hsΨ hs, hsΩ hs]
  exact ⟨fun ⟨hac, h0, hint⟩ ↦ ⟨hac, h0, fun t ht ↦ by rw [← hcongr t ht]; exact hint t ht⟩,
    fun ⟨hac, h0, hint⟩ ↦ ⟨hac, h0, fun t ht ↦ by rw [hcongr t ht]; exact hint t ht⟩⟩

/-- **Symmetry preservation for the forward filtering matrix Riccati equation.** -/
theorem IsForwardRiccatiSolOn.isSymm {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ} {T : ℝ}
    {P : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΨ : IntegrableOn Ψ (Icc 0 T)) (hΩ : IntegrableOn Ω (Icc 0 T)) (hP₀ : P₀.IsSymm)
    (hΨ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ψ t).IsSymm)
    (hΩ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).IsSymm)
    (hP : IsForwardRiccatiSolOn A Ψ Ω P₀ T P) :
    ∀ t ∈ Icc 0 T, (P t).IsSymm := by
  have hRHS_int := integrableOn_riccatiFilterRHS_of_continuousOn hA hΨ hΩ (hP.continuousOn hT)
  have hPT_cont : ContinuousOn (fun t ↦ (P t)ᵀ) (Icc 0 T) :=
    continuous_matrix_transpose.comp_continuousOn (hP.continuousOn hT)
  have hPT_sol : ∀ t ∈ Icc 0 T,
      (P t)ᵀ = P₀ + ∫ s in (0 : ℝ)..t, riccatiFilterRHS (A s) (Ψ s) (Ω s) (P s)ᵀ := by
    intro t ht; have hpt := congrArg Matrix.transpose (hP.2.2 t ht)
    rw [transpose_add, hP₀.eq, intervalIntegral_matrix_transpose hRHS_int ht] at hpt
    rw [hpt]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΨ_symm,
      (ae_restrict_iff' measurableSet_Icc).mp hΩ_symm] with s hsΨ hsΩ hst
    rw [uIoc_of_le ht.1] at hst
    have hs : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    simp only [riccatiFilterRHS_def, transpose_add, transpose_sub, transpose_mul,
      transpose_transpose, (hsΨ hs).eq, (hsΩ hs).eq, Matrix.mul_assoc]; abel
  exact fun t ht ↦ eqOn_of_riccatiFilter_integral hT hA hΨ hΩ hPT_cont (hP.continuousOn hT)
    hPT_sol hP.2.2 ht

/-- **Positive semidefiniteness preservation for the forward filtering matrix Riccati equation.**
Using the Joseph-form identity `P' = (A - P Ψ) P + P (A - P Ψ)ᵀ + (P Ψ P + Ω)`, every solution with
`P₀.PosSemidef` and a.e. positive semidefinite `Ψ(t)`, `Ω(t)` remains positive semidefinite on
`[0, T]`. -/
theorem IsForwardRiccatiSolOn.posSemidef {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ} {T : ℝ}
    {P : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΨ : IntegrableOn Ψ (Icc 0 T)) (hΩ : IntegrableOn Ω (Icc 0 T)) (hP₀ : P₀.PosSemidef)
    (hΨ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ψ t).PosSemidef)
    (hΩ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).PosSemidef)
    (hP : IsForwardRiccatiSolOn A Ψ Ω P₀ T P) :
    ∀ t ∈ Icc 0 T, (P t).PosSemidef := by
  have hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm :=
    hP.isSymm hT hA hΨ hΩ hP₀.isHermitian.isSymm
      (hΨ_psd.mono fun _ ht ↦ ht.isHermitian.isSymm)
      (hΩ_psd.mono fun _ ht ↦ ht.isHermitian.isSymm)
  have hPcont := hP.continuousOn hT
  have hPΨ_int := integrableOn_continuousOn_mul_matrix hPcont hΨ
  have hPΨP_int := integrableOn_matrix_mul_continuousOn hPΨ_int hPcont
  let A_jos : ℝ → Matrix ι ι ℝ := fun s ↦ A s - P s * Ψ s
  let Ω_jos : ℝ → Matrix ι ι ℝ := fun s ↦ P s * Ψ s * P s + Ω s
  have hP_lyap : IsForwardLyapunovSolOn A_jos Ω_jos P₀ T P := by
    refine ⟨hP.1, hP.2.1, fun t ht ↦ ?_⟩
    rw [hP.2.2 t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΨ_psd] with s hsΨ hst
    rw [uIoc_of_le ht.1] at hst
    have hs : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    exact riccatiFilterRHS_eq_lyapunovRHS_joseph (hsΨ hs).isHermitian.isSymm (hP_symm s hs)
  have hΩ_jos_psd : ∀ᵐ s ∂volume.restrict (Icc 0 T), (Ω_jos s).PosSemidef := by
    filter_upwards [hΨ_psd, hΩ_psd, ae_restrict_mem measurableSet_Icc] with s hsΨ hsΩ hs
    have hPΨP_psd : (P s * Ψ s * P s).PosSemidef := by
      have hsymm := hP_symm s hs; rw [← hsymm.eq]; nth_rw 2 [hsymm.eq]
      exact posSemidef_transpose_mul_mul hsΨ (P s)
    exact hPΨP_psd.add hsΩ
  exact hP_lyap.posSemidef hT (hA.sub hPΨ_int) (hPΨP_int.add hΩ) hP₀ hΩ_jos_psd

/-! #### Radial retraction and global non-blow-up existence for the forward Riccati equation -/

/-- Radial retraction of `Matrix ι ι ℝ` onto the closed `Matrix.Norms.Elementwise` ball of radius
`R`. -/
noncomputable def radialRetract (R : ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  if ‖X‖ ≤ R then X else (R / ‖X‖) • X

private lemma radialRetract_of_le {R : ℝ} {X : Matrix ι ι ℝ} (h : ‖X‖ ≤ R) :
    radialRetract R X = X := by
  simp only [radialRetract, ite_eq_left h]

private lemma norm_radialRetract_le {R : ℝ} (hR : 0 ≤ R) (X : Matrix ι ι ℝ) :
    ‖radialRetract R X‖ ≤ R := by
  dsimp only [radialRetract]
  split_ifs with h
  · exact h
  · push Not at h
    have hpos : 0 < ‖X‖ := hR.trans_lt h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hpos.le),
      div_mul_cancel₀ _ hpos.ne']

private lemma isSymm_radialRetract {R : ℝ} {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    (radialRetract R X).IsSymm := by
  dsimp only [radialRetract]
  split_ifs
  · exact hX
  · exact hX.smul _

private lemma radialRetract_transpose (R : ℝ) (X : Matrix ι ι ℝ) :
    (radialRetract R X)ᵀ = radialRetract R Xᵀ := by
  dsimp only [radialRetract]
  rw [Matrix.norm_transpose]
  split_ifs
  · rfl
  · rw [transpose_smul]

private lemma norm_radialRetract_sub_le {R : ℝ} (hR : 0 ≤ R) (X Y : Matrix ι ι ℝ) :
    ‖radialRetract R X - radialRetract R Y‖ ≤ 2 * ‖X - Y‖ := by
  wlog hXY : ‖X‖ ≤ ‖Y‖ generalizing X Y
  · push Not at hXY; rw [norm_sub_rev, norm_sub_rev X Y]; exact this Y X hXY.le
  dsimp only [radialRetract]
  split_ifs with hX hY hY
  · linarith [norm_nonneg (X - Y)]
  · push Not at hY; have hYpos : 0 < ‖Y‖ := hR.trans_lt hY
    have h1 : X - (R / ‖Y‖) • Y = (X - Y) + ((‖Y‖ - R) / ‖Y‖) • Y := by
      have hne : ‖Y‖ ≠ 0 := hYpos.ne'
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp; ring
    have h2 : ‖((‖Y‖ - R) / ‖Y‖) • Y‖ = ‖Y‖ - R := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hY.le) hYpos.le), div_mul_cancel₀ _ hYpos.ne']
    have htri : ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := by simpa only [norm_sub_rev] using norm_le_insert' Y X
    calc ‖X - (R / ‖Y‖) • Y‖ ≤ ‖X - Y‖ + ‖((‖Y‖ - R) / ‖Y‖) • Y‖ := h1 ▸ norm_add_le _ _
      _ ≤ 2 * ‖X - Y‖ := by linarith
  · linarith
  · push Not at hX hY; have hXpos : 0 < ‖X‖ := hR.trans_lt hX
    have hYpos : 0 < ‖Y‖ := hR.trans_lt hY
    have h1 : (R / ‖X‖) • X - (R / ‖Y‖) • Y =
        (R / ‖X‖) • (X - Y) + (R * (‖Y‖ - ‖X‖) / (‖X‖ * ‖Y‖)) • Y := by
      have hXne : ‖X‖ ≠ 0 := hXpos.ne'; have hYne : ‖Y‖ ≠ 0 := hYpos.ne'
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp; ring
    have hratio_le : R / ‖X‖ ≤ 1 := (div_le_one hXpos).mpr hX.le
    have hterm1 : ‖(R / ‖X‖) • (X - Y)‖ ≤ ‖X - Y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hXpos.le)]
      nlinarith [norm_nonneg (X - Y)]
    have hterm2 : ‖(R * (‖Y‖ - ‖X‖) / (‖X‖ * ‖Y‖)) • Y‖ ≤ ‖X - Y‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg hR (sub_nonneg.mpr hXY)) (by positivity))]
      have hsimp : R * (‖Y‖ - ‖X‖) / (‖X‖ * ‖Y‖) * ‖Y‖ = (R / ‖X‖) * (‖Y‖ - ‖X‖) := by
        have hYne : ‖Y‖ ≠ 0 := hYpos.ne'; field_simp
      have htri : ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := by simpa only [norm_sub_rev] using norm_le_insert' Y X
      rw [hsimp]; nlinarith [sub_nonneg.mpr hXY]
    calc ‖(R / ‖X‖) • X - (R / ‖Y‖) • Y‖
        ≤ ‖(R / ‖X‖) • (X - Y)‖ + ‖(R * (‖Y‖ - ‖X‖) / (‖X‖ * ‖Y‖)) • Y‖ := h1 ▸ norm_add_le _ _
      _ ≤ 2 * ‖X - Y‖ := by linarith

/-- Radially truncated forward Riccati right-hand side used for global non-blow-up existence. -/
noncomputable def truncatedRiccatiRHS (R : ℝ) (A Ψ Ω P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A * P + P * Aᵀ - radialRetract R P * Ψ * radialRetract R P + Ω

/-- Carathéodory-Lipschitz regularity of `truncatedRiccatiRHS R` on `[0, T]`. -/
theorem isCaratheodoryLipschitzOn_truncatedRiccati {R : ℝ} (hR : 0 ≤ R)
    {A Ψ Ω : ℝ → Matrix ι ι ℝ} {T : ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΨ : IntegrableOn Ψ (Icc 0 T)) (hΩ : IntegrableOn Ω (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (fun t P ↦ truncatedRiccatiRHS R (A t) (Ψ t) (Ω t) P) 0 T
      (fun t ↦ 2 * (Fintype.card ι : ℝ) * ‖A t‖ +
        4 * (Fintype.card ι : ℝ) ^ 2 * R * ‖Ψ t‖) := by
  refine ⟨hT, ((Integrable.norm hA).const_mul (2 * (Fintype.card ι : ℝ))).add
    ((Integrable.norm hΨ).const_mul (4 * (Fintype.card ι : ℝ) ^ 2 * R)),
    Eventually.of_forall fun t ↦ by positivity, ?_, ?_,
    Eventually.of_forall fun t X Y ↦ ?_⟩
  · intro P
    have hAP := continuous_matrix_mul.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (aestronglyMeasurable_const (b := P)))
    have hPAT := continuous_matrix_mul.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const (b := P)).prodMk
        (continuous_matrix_transpose.comp_aestronglyMeasurable hA.aestronglyMeasurable))
    have hPΨ := continuous_matrix_mul.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const (b := radialRetract R P)).prodMk hΨ.aestronglyMeasurable)
    have hPΨP := continuous_matrix_mul.comp_aestronglyMeasurable
      (hPΨ.prodMk (aestronglyMeasurable_const (b := radialRetract R P)))
    exact ((hAP.add hPAT).sub hPΨP).add hΩ.aestronglyMeasurable
  · have hr0 : radialRetract R (0 : Matrix ι ι ℝ) = 0 :=
      radialRetract_of_le (by simpa only [norm_zero] using hR)
    have hzero : (fun t ↦ truncatedRiccatiRHS R (A t) (Ψ t) (Ω t) 0) = Ω := by
      ext t i j; simp [truncatedRiccatiRHS, hr0]
    rw [hzero]; exact hΩ
  · set Xr := radialRetract R X; set Yr := radialRetract R Y
    have hXr : ‖Xr‖ ≤ R := norm_radialRetract_le hR X
    have hYr : ‖Yr‖ ≤ R := norm_radialRetract_le hR Y
    have hdiff_r : ‖Xr - Yr‖ ≤ 2 * ‖X - Y‖ := norm_radialRetract_sub_le hR X Y
    have halg : truncatedRiccatiRHS R (A t) (Ψ t) (Ω t) X -
          truncatedRiccatiRHS R (A t) (Ψ t) (Ω t) Y =
        (A t * (X - Y) + (X - Y) * (A t)ᵀ) -
          ((Xr - Yr) * Ψ t * Xr + Yr * Ψ t * (Xr - Yr)) := by
      simp only [truncatedRiccatiRHS, Xr, Yr, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [halg]
    have hlin : ‖A t * (X - Y) + (X - Y) * (A t)ᵀ‖ ≤
        2 * (Fintype.card ι : ℝ) * ‖A t‖ * ‖X - Y‖ := by
      calc ‖A t * (X - Y) + (X - Y) * (A t)ᵀ‖
          ≤ ‖A t * (X - Y)‖ + ‖(X - Y) * (A t)ᵀ‖ := norm_add_le _ _
        _ ≤ (Fintype.card ι : ℝ) * ‖A t‖ * ‖X - Y‖ +
              (Fintype.card ι : ℝ) * ‖X - Y‖ * ‖(A t)ᵀ‖ :=
            add_le_add (norm_matrix_mul_le _ _) (norm_matrix_mul_le _ _)
        _ = 2 * (Fintype.card ι : ℝ) * ‖A t‖ * ‖X - Y‖ := by rw [Matrix.norm_transpose]; ring
    have hq₁ : ‖(Xr - Yr) * Ψ t * Xr‖ ≤
        2 * (Fintype.card ι : ℝ) ^ 2 * R * ‖Ψ t‖ * ‖X - Y‖ := by
      calc ‖(Xr - Yr) * Ψ t * Xr‖
          ≤ (Fintype.card ι : ℝ) * ‖(Xr - Yr) * Ψ t‖ * ‖Xr‖ := norm_matrix_mul_le _ _
        _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * ‖X - Y‖) * ‖Ψ t‖) * R := by
            gcongr; exact (norm_matrix_mul_le _ _).trans (by gcongr)
        _ = 2 * (Fintype.card ι : ℝ) ^ 2 * R * ‖Ψ t‖ * ‖X - Y‖ := by ring
    have hq₂ : ‖Yr * Ψ t * (Xr - Yr)‖ ≤
        2 * (Fintype.card ι : ℝ) ^ 2 * R * ‖Ψ t‖ * ‖X - Y‖ := by
      calc ‖Yr * Ψ t * (Xr - Yr)‖
          ≤ (Fintype.card ι : ℝ) * ‖Yr * Ψ t‖ * ‖Xr - Yr‖ := norm_matrix_mul_le _ _
        _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * R * ‖Ψ t‖) * (2 * ‖X - Y‖) := by
            gcongr; exact (norm_matrix_mul_le _ _).trans (by gcongr)
        _ = 2 * (Fintype.card ι : ℝ) ^ 2 * R * ‖Ψ t‖ * ‖X - Y‖ := by ring
    calc ‖(A t * (X - Y) + (X - Y) * (A t)ᵀ) -
            ((Xr - Yr) * Ψ t * Xr + Yr * Ψ t * (Xr - Yr))‖
        ≤ ‖A t * (X - Y) + (X - Y) * (A t)ᵀ‖ +
            (‖(Xr - Yr) * Ψ t * Xr‖ + ‖Yr * Ψ t * (Xr - Yr)‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ (2 * (Fintype.card ι : ℝ) * ‖A t‖ +
            4 * (Fintype.card ι : ℝ) ^ 2 * R * ‖Ψ t‖) * ‖X - Y‖ := by linarith

/-- Explicit `L¹` Grönwall a priori trace bound for positive semidefinite solutions of the forward
filtering Riccati equation on `[0, T]`. -/
noncomputable def riccatiTraceBound (A Ω : ℝ → Matrix ι ι ℝ) (P₀ : Matrix ι ι ℝ) (T : ℝ) : ℝ :=
  (P₀.trace + ∫ s in (0 : ℝ)..T, (Ω s).trace) *
    Real.exp (∫ s in (0 : ℝ)..T, 2 * (Fintype.card ι : ℝ) ^ 2 * ‖A s‖) + 1

theorem riccatiTraceBound_nonneg (A : ℝ → Matrix ι ι ℝ) {Ω : ℝ → Matrix ι ι ℝ}
    {P₀ : Matrix ι ι ℝ} {T : ℝ} (hT : 0 ≤ T) (hΩ : IntegrableOn Ω (Icc 0 T))
    (hP₀ : P₀.PosSemidef) (hΩ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).PosSemidef) :
    0 ≤ riccatiTraceBound A Ω P₀ T := by
  have hΩtr_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, (Ω s).trace := by
    have hΩtr_int : IntervalIntegrable (fun s ↦ (Ω s).trace) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        ((continuousLinearMap_trace ι).integrable_comp hΩ)
    have h0 := intervalIntegral.integral_mono_ae_restrict hT
      (intervalIntegrable_const (c := (0 : ℝ))) hΩtr_int
      (hΩ_psd.mono fun s hs ↦ hs.trace_nonneg)
    simpa only [intervalIntegral.integral_zero] using h0
  have h1 : 0 ≤ P₀.trace + ∫ s in (0 : ℝ)..T, (Ω s).trace :=
    add_nonneg hP₀.trace_nonneg hΩtr_nonneg
  have hexp : 0 ≤ Real.exp (∫ s in (0 : ℝ)..T, 2 * (Fintype.card ι : ℝ) ^ 2 * ‖A s‖) :=
    (Real.exp_pos _).le
  dsimp only [riccatiTraceBound]
  positivity

private lemma exists_forwardRiccatiSol_aux {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T)) (hΨ : IntegrableOn Ψ (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) (hP₀ : P₀.PosSemidef)
    (hΨ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ψ t).PosSemidef)
    (hΩ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).PosSemidef) :
    IsForwardRiccatiSolOn A Ψ Ω P₀ T
      ((isCaratheodoryLipschitzOn_truncatedRiccati
        (riccatiTraceBound_nonneg A hT hΩ hP₀ hΩ_psd) hT hA hΨ hΩ).forwardSol P₀) := by
  have hΩtr_int_Icc : IntegrableOn (fun s ↦ (Ω s).trace) (Icc 0 T) :=
    (continuousLinearMap_trace ι).integrable_comp hΩ
  have hΩtr_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, (Ω s).trace := by
    have hΩtr_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hΩtr_int_Icc
    simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_ae_restrict
      hT (intervalIntegrable_const (c := (0 : ℝ))) hΩtr_int (hΩ_psd.mono fun _ hs ↦ hs.trace_nonneg)
  let R : ℝ := riccatiTraceBound A Ω P₀ T
  have hR_pos : 0 < R := by
    have h1 := add_nonneg hP₀.trace_nonneg hΩtr_nonneg
    have hexp := (Real.exp_pos (∫ s in (0 : ℝ)..T, 2 * (Fintype.card ι : ℝ) ^ 2 * ‖A s‖)).le
    dsimp only [R, riccatiTraceBound]; linarith [mul_nonneg h1 hexp]
  have hR : 0 ≤ R := riccatiTraceBound_nonneg A hT hΩ hP₀ hΩ_psd
  let hf := isCaratheodoryLipschitzOn_truncatedRiccati hR hT hA hΨ hΩ
  let P := hf.forwardSol P₀
  have hP_ac : AbsolutelyContinuousOnInterval P 0 T :=
    hf.absolutelyContinuousOnInterval_forwardSol P₀
  have hP_init : P 0 = P₀ := hf.forwardSol_initial P₀
  have hP_eq : ∀ t ∈ Icc 0 T,
      P t = P₀ + ∫ s in (0 : ℝ)..t, truncatedRiccatiRHS R (A s) (Ψ s) (Ω s) (P s) :=
    hf.forwardSol_eq_add_intervalIntegral P₀
  have hP_cont : ContinuousOn P (Icc 0 T) := by
    have h := hP_ac.continuousOn; rw [uIcc_of_le hT] at h; exact h
  have hRHS_int : IntegrableOn (fun s ↦ truncatedRiccatiRHS R (A s) (Ψ s) (Ω s) (P s)) (Icc 0 T) :=
    hf.integrableOn_comp hP_cont
  have hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm := by
    have hPT_cont : ContinuousOn (fun t ↦ (P t)ᵀ) (Icc 0 T) :=
      continuous_matrix_transpose.comp_continuousOn hP_cont
    have hPT_sol : ∀ t ∈ Icc 0 T,
        (P t)ᵀ = P₀ + ∫ s in (0 : ℝ)..t, truncatedRiccatiRHS R (A s) (Ψ s) (Ω s) (P s)ᵀ := by
      intro t ht
      have hpt := congrArg Matrix.transpose (hP_eq t ht)
      rw [transpose_add, hP₀.isHermitian.isSymm.eq,
        intervalIntegral_matrix_transpose hRHS_int ht] at hpt
      rw [hpt]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΨ_psd,
        (ae_restrict_iff' measurableSet_Icc).mp hΩ_psd] with s hsΨ hsΩ hst
      rw [uIoc_of_le ht.1] at hst
      have hs : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
      simp only [truncatedRiccatiRHS, transpose_add, transpose_sub, transpose_mul,
        transpose_transpose, radialRetract_transpose, (hsΨ hs).isHermitian.isSymm.eq,
        (hsΩ hs).isHermitian.isSymm.eq, Matrix.mul_assoc]; abel
    exact fun t ht ↦ hf.eqOn_forwardSol_of_eq_add_intervalIntegral hPT_cont hPT_sol ht
  have hP_psd : ∀ t ∈ Icc 0 T, (P t).PosSemidef := by
    let ρ : ℝ → ℝ := fun s ↦ if ‖P s‖ ≤ R then 1 else R / ‖P s‖
    have hρ_eq : ∀ s, radialRetract R (P s) = ρ s • P s := fun s ↦ by
      dsimp only [radialRetract, ρ]; split_ifs <;> simp
    have hρ_nonneg : ∀ s, 0 ≤ ρ s := fun s ↦ by
      dsimp only [ρ]; split_ifs with h
      · exact zero_le_one
      · push Not at h; exact div_nonneg hR (hR.trans_lt h).le
    have hρ_alt : ∀ s, ρ s = R / max ‖P s‖ R := fun s ↦ by
      dsimp only [ρ]; split_ifs with h
      · rw [max_eq_right h, div_self hR_pos.ne']
      · push Not at h; rw [max_eq_left h.le]
    have hρ_cont : ContinuousOn ρ (Icc 0 T) := by
      have hden_cont : ContinuousOn (fun s ↦ max ‖P s‖ R) (Icc 0 T) :=
        ContinuousOn.sup (continuous_norm.comp_continuousOn hP_cont) continuousOn_const
      have hden_ne : ∀ s ∈ Icc 0 T, max ‖P s‖ R ≠ 0 :=
        fun s _ ↦ (lt_of_lt_of_le hR_pos (le_max_right _ _)).ne'
      exact (continuousOn_const.div hden_cont hden_ne).congr fun s _ ↦ hρ_alt s
    have hρ_le_one : ∀ s, ρ s ≤ 1 := fun s ↦ by
      rw [hρ_alt s]
      exact (div_le_one (lt_of_lt_of_le hR_pos (le_max_right _ _))).mpr (le_max_right _ _)
    let Ψ_eff : ℝ → Matrix ι ι ℝ := fun s ↦ (ρ s ^ 2) • Ψ s
    have hΨ_eff_int : IntegrableOn Ψ_eff (Icc 0 T) := by
      refine (Integrable.norm hΨ).mono'
        (((hρ_cont.pow 2).aestronglyMeasurable measurableSet_Icc).smul hΨ.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsq_le : ρ s ^ 2 ≤ 1 := by nlinarith [hρ_nonneg s, hρ_le_one s]
      nlinarith [norm_nonneg (Ψ s)]
    have hPΨ_int : IntegrableOn (fun s ↦ P s * Ψ_eff s) (Icc 0 T) :=
      integrableOn_continuousOn_mul_matrix hP_cont hΨ_eff_int
    have hPΨP_int : IntegrableOn (fun s ↦ P s * Ψ_eff s * P s) (Icc 0 T) :=
      integrableOn_matrix_mul_continuousOn hPΨ_int hP_cont
    have htrunc_eq : ∀ s,
        truncatedRiccatiRHS R (A s) (Ψ s) (Ω s) (P s) =
          riccatiFilterRHS (A s) (Ψ_eff s) (Ω s) (P s) := by
      intro s
      simp only [truncatedRiccatiRHS, riccatiFilterRHS_def, hρ_eq s, Ψ_eff,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    have hP_lyap : IsForwardLyapunovSolOn (fun s ↦ A s - P s * Ψ_eff s)
        (fun s ↦ P s * Ψ_eff s * P s + Ω s) P₀ T P := by
      refine ⟨hP_ac, hP_init, fun t ht ↦ ?_⟩
      rw [hP_eq t ht]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΨ_psd] with s hsΨ hst
      rw [uIoc_of_le ht.1] at hst
      have hs : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
      rw [htrunc_eq s]
      exact riccatiFilterRHS_eq_lyapunovRHS_joseph
        ((hsΨ hs).isHermitian.isSymm.smul _) (hP_symm s hs)
    have hΩ_jos_psd : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        (P s * Ψ_eff s * P s + Ω s).PosSemidef := by
      filter_upwards [hΨ_psd, hΩ_psd, ae_restrict_mem measurableSet_Icc] with s hsΨ hsΩ hs
      have hΨeff_psd : (Ψ_eff s).PosSemidef := hsΨ.smul (sq_nonneg _)
      have hPΨP_psd : (P s * Ψ_eff s * P s).PosSemidef := by
        have hsymm := hP_symm s hs
        rw [← hsymm.eq]; nth_rw 2 [hsymm.eq]
        exact posSemidef_transpose_mul_mul hΨeff_psd (P s)
      exact hPΨP_psd.add hsΩ
    exact hP_lyap.posSemidef hT (hA.sub hPΨ_int) (hPΨP_int.add hΩ) hP₀ hΩ_jos_psd
  have hnorm_le_R : ∀ t ∈ Icc 0 T, ‖P t‖ ≤ R := by
    let trCLM := continuousLinearMap_trace ι
    let u : ℝ → ℝ := fun t ↦ (P t).trace
    have hu_cont : ContinuousOn u (Icc 0 T) := trCLM.continuous.comp_continuousOn hP_cont
    let k : ℝ → ℝ := fun s ↦ 2 * (Fintype.card ι : ℝ) ^ 2 * ‖A s‖
    have hk_int : IntegrableOn k (Icc 0 T) :=
      (Integrable.norm hA).const_mul (2 * (Fintype.card ι : ℝ) ^ 2)
    let C₀ : ℝ := P₀.trace + ∫ s in (0 : ℝ)..T, (Ω s).trace
    have hu_gron_ineq : ∀ t ∈ Icc 0 T, u t ≤ C₀ + ∫ s in (0 : ℝ)..t, k s * u s := by
      intro t ht; have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hRHS_int.mono_set hsub)
      have hut_eq : u t = P₀.trace +
          ∫ s in (0 : ℝ)..t, (truncatedRiccatiRHS R (A s) (Ψ s) (Ω s) (P s)).trace := by
        have h1 := congrArg Matrix.trace (hP_eq t ht)
        have hcomm : (∫ s in (0 : ℝ)..t, truncatedRiccatiRHS R (A s) (Ψ s) (Ω s) (P s)).trace =
            ∫ s in (0 : ℝ)..t, (truncatedRiccatiRHS R (A s) (Ψ s) (Ω s) (P s)).trace :=
          (trCLM.intervalIntegral_comp_comm hi).symm
        rwa [trace_add, hcomm] at h1
      have htr_rhs_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (trCLM.integrable_comp (hRHS_int.mono_set hsub))
      have hku_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (integrableOn_mul_continuousOn_real (hk_int.mono_set hsub) (hu_cont.mono hsub))
      have hΩ_t_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hΩtr_int_Icc.mono_set hsub)
      have hpw_le : ∀ᵐ s ∂volume.restrict (Icc 0 t),
          (truncatedRiccatiRHS R (A s) (Ψ s) (Ω s) (P s)).trace ≤ k s * u s + (Ω s).trace := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hΨ_psd,
          ae_restrict_mem measurableSet_Icc] with s hsΨ hs
        have hsT : s ∈ Icc 0 T := hsub hs
        have hPr_symm : (radialRetract R (P s)).IsSymm := isSymm_radialRetract (hP_symm s hsT)
        have hquad_nonneg : 0 ≤ (radialRetract R (P s) * Ψ s * radialRetract R (P s)).trace := by
          have hq_psd : (radialRetract R (P s) * Ψ s * radialRetract R (P s)).PosSemidef := by
            rw [← hPr_symm.eq]; nth_rw 2 [hPr_symm.eq]; exact posSemidef_transpose_mul_mul hsΨ _
          exact hq_psd.trace_nonneg
        have hlin_le : (A s * P s + P s * (A s)ᵀ).trace ≤ k s * u s := by
          have htr_eq : (P s * (A s)ᵀ).trace = (A s * P s).trace := by
            rw [← trace_transpose (P s * (A s)ᵀ), transpose_mul, transpose_transpose,
              (hP_symm s hsT).eq]
          rw [trace_add, htr_eq, ← two_mul]
          have htr_bound : (A s * P s).trace ≤ (Fintype.card ι : ℝ) ^ 2 * ‖A s‖ * u s := by
            calc (A s * P s).trace = ∑ i : ι, (A s * P s) i i := rfl
              _ ≤ ∑ _i : ι, ‖A s * P s‖ := Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans
                  (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (A s * P s))
              _ = (Fintype.card ι : ℝ) * ‖A s * P s‖ := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ‖A s‖ * u s) := by
                  gcongr; exact (norm_matrix_mul_le _ _).trans (mul_le_mul_of_nonneg_left
                    (norm_le_trace_of_posSemidef (hP_psd s hsT)) (by positivity))
              _ = (Fintype.card ι : ℝ) ^ 2 * ‖A s‖ * u s := by ring
          dsimp only [k]; linarith
        dsimp only [truncatedRiccatiRHS]; rw [trace_add, trace_sub]; linarith
      have hint_le : ∫ s in (0 : ℝ)..t, (truncatedRiccatiRHS R (A s) (Ψ s) (Ω s) (P s)).trace ≤
          (∫ s in (0 : ℝ)..t, k s * u s) + ∫ s in (0 : ℝ)..t, (Ω s).trace := by
        rw [← intervalIntegral.integral_add hku_int hΩ_t_int]
        exact intervalIntegral.integral_mono_ae_restrict ht.1 htr_rhs_int
          (hku_int.add hΩ_t_int) hpw_le
      have hΩ_mono : (∫ s in (0 : ℝ)..t, (Ω s).trace) ≤ ∫ s in (0 : ℝ)..T, (Ω s).trace := by
        have hrem_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (hΩtr_int_Icc.mono_set (Icc_subset_Icc_left ht.1))
        have hrem_nonneg : 0 ≤ ∫ s in t..T, (Ω s).trace := by
          have h0 := intervalIntegral.integral_mono_ae_restrict ht.2
            (intervalIntegrable_const (c := (0 : ℝ))) hrem_int
            ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) hΩ_psd).mono
              fun s hs ↦ hs.trace_nonneg)
          simpa only [intervalIntegral.integral_zero] using h0
        rw [← intervalIntegral.integral_add_adjacent_intervals hΩ_t_int hrem_int]; linarith
      rw [hut_eq]; dsimp only [C₀]; linarith
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int
      (Eventually.of_forall fun s ↦ by dsimp only [k]; positivity) hu_gron_ineq
    intro t ht
    have hk_mono : (∫ s in (0 : ℝ)..t, k s) ≤ ∫ s in (0 : ℝ)..T, k s := by
      have hkt_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hk_int.mono_set (Icc_subset_Icc_right ht.2))
      have hkrem_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hk_int.mono_set (Icc_subset_Icc_left ht.1))
      have hkrem_nonneg : 0 ≤ ∫ s in t..T, k s :=
        intervalIntegral.integral_nonneg ht.2 fun s _ ↦ by dsimp only [k]; positivity
      rw [← intervalIntegral.integral_add_adjacent_intervals hkt_int hkrem_int]; linarith
    have hC₀_nonneg : 0 ≤ C₀ := add_nonneg hP₀.trace_nonneg hΩtr_nonneg
    calc ‖P t‖ ≤ u t := norm_le_trace_of_posSemidef (hP_psd t ht)
      _ ≤ C₀ * Real.exp (∫ s in (0 : ℝ)..t, k s) := hgron t ht
      _ ≤ C₀ * Real.exp (∫ s in (0 : ℝ)..T, k s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_mono) hC₀_nonneg
      _ ≤ R := by dsimp only [R, riccatiTraceBound, C₀, k]; linarith
  refine ⟨hP_ac, hP_init, fun t ht ↦ ?_⟩
  change P t = P₀ + ∫ s in (0 : ℝ)..t, riccatiFilterRHS (A s) (Ψ s) (Ω s) (P s)
  rw [hP_eq t ht]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s hst
  rw [uIoc_of_le ht.1] at hst
  have hs : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
  simp only [truncatedRiccatiRHS, riccatiFilterRHS_def, radialRetract_of_le (hnorm_le_R s hs)]

/-- Named global Carathéodory solution of the forward filtering matrix differential Riccati
equation `P' = A P + P Aᵀ - P Ψ P + Ω`, `P(0) = P₀` on `[0, T]` when `0 ≤ T`, `A, Ψ, Ω ∈ L¹`,
`P₀.PosSemidef`, and `Ψ(t)`, `Ω(t)` are a.e. positive semidefinite. -/
noncomputable def forwardRiccatiSol (A Ψ Ω : ℝ → Matrix ι ι ℝ) (P₀ : Matrix ι ι ℝ) (T : ℝ) :
    ℝ → Matrix ι ι ℝ := by
  classical
  exact if h : 0 ≤ T ∧ IntegrableOn A (Icc 0 T) ∧ IntegrableOn Ψ (Icc 0 T) ∧
      IntegrableOn Ω (Icc 0 T) ∧ P₀.PosSemidef ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (Ψ t).PosSemidef) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).PosSemidef) then
    (isCaratheodoryLipschitzOn_truncatedRiccati
      (riccatiTraceBound_nonneg A h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1).forwardSol P₀
  else
    fun _ ↦ P₀

/-- `forwardRiccatiSol A Ψ Ω P₀ T` is a global non-blow-up Carathéodory solution of
`IsForwardRiccatiSolOn A Ψ Ω P₀ T` under the standard Kalman-Bucy positivity hypotheses. -/
theorem isForwardRiccatiSolOn_forwardRiccatiSol {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T)) (hΨ : IntegrableOn Ψ (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) (hP₀ : P₀.PosSemidef)
    (hΨ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ψ t).PosSemidef)
    (hΩ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).PosSemidef) :
    IsForwardRiccatiSolOn A Ψ Ω P₀ T (forwardRiccatiSol A Ψ Ω P₀ T) := by
  have hcond : 0 ≤ T ∧ IntegrableOn A (Icc 0 T) ∧ IntegrableOn Ψ (Icc 0 T) ∧
      IntegrableOn Ω (Icc 0 T) ∧ P₀.PosSemidef ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (Ψ t).PosSemidef) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).PosSemidef) :=
    ⟨hT, hA, hΨ, hΩ, hP₀, hΨ_psd, hΩ_psd⟩
  have hsol_eq : forwardRiccatiSol A Ψ Ω P₀ T =
      (isCaratheodoryLipschitzOn_truncatedRiccati
        (riccatiTraceBound_nonneg A hT hΩ hP₀ hΩ_psd) hT hA hΨ hΩ).forwardSol P₀ := by
    simp only [forwardRiccatiSol, dite_eq_left hcond]
  rw [hsol_eq]
  exact exists_forwardRiccatiSol_aux hT hA hΨ hΩ hP₀ hΨ_psd hΩ_psd

@[simp, grind =]
theorem forwardRiccatiSol_zero (A Ψ Ω : ℝ → Matrix ι ι ℝ) (P₀ : Matrix ι ι ℝ) (T : ℝ) :
    forwardRiccatiSol A Ψ Ω P₀ T 0 = P₀ := by
  classical
  by_cases h : 0 ≤ T ∧ IntegrableOn A (Icc 0 T) ∧ IntegrableOn Ψ (Icc 0 T) ∧
      IntegrableOn Ω (Icc 0 T) ∧ P₀.PosSemidef ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (Ψ t).PosSemidef) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).PosSemidef)
  · have hsol_eq : forwardRiccatiSol A Ψ Ω P₀ T =
        (isCaratheodoryLipschitzOn_truncatedRiccati
          (riccatiTraceBound_nonneg A h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2)
          h.1 h.2.1 h.2.2.1 h.2.2.2.1).forwardSol P₀ := by
      simp only [forwardRiccatiSol, dite_eq_left h]
    rw [hsol_eq, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]
  · simp only [forwardRiccatiSol, dite_eq_right h]

/-- **Global non-blow-up existence and positive semidefiniteness for the forward filtering matrix
differential Riccati equation on `[0, T]`.** -/
theorem exists_isForwardRiccatiSolOn {A Ψ Ω : ℝ → Matrix ι ι ℝ} {P₀ : Matrix ι ι ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T)) (hΨ : IntegrableOn Ψ (Icc 0 T))
    (hΩ : IntegrableOn Ω (Icc 0 T)) (hP₀ : P₀.PosSemidef)
    (hΨ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ψ t).PosSemidef)
    (hΩ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Ω t).PosSemidef) :
    ∃ P : ℝ → Matrix ι ι ℝ,
      IsForwardRiccatiSolOn A Ψ Ω P₀ T P ∧ ∀ t ∈ Icc 0 T, (P t).PosSemidef := by
  have hsol := isForwardRiccatiSolOn_forwardRiccatiSol hT hA hΨ hΩ hP₀ hΨ_psd hΩ_psd
  exact ⟨forwardRiccatiSol A Ψ Ω P₀ T, hsol, hsol.posSemidef hT hA hΨ hΩ hP₀ hΨ_psd hΩ_psd⟩

end ForwardRiccati

end Papers.arxiv_2603_04994
