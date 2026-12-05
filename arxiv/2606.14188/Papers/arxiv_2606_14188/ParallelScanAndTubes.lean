module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chen Li, Jeffrey Fang, Sasanka
   Polisetti, Yuexi Song, Glen Chou, "Robustness without Wrinkles: Parallel Simulation and
   Robust MPC for Certified Deformable Manipulation", arXiv:2606.14188 (v1),
   https://arxiv.org/abs/2606.14188v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.QParameterization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2606_14188.OutputFeedbackSLS

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# GPU-Parallel Associative Scans and Output-Feedback Reachable Tubes

Formalization of Section 3.2 (`method.tex`, Eqs. `(7)`–`(11)`) of `arXiv:2606.14188v1`:

1. **Row-wise Euclidean norm and robust tightening (`(7d)`–`(7e)`)**: `linAct`, `rowTwoNorm`,
   Cauchy–Schwarz bound `abs_linAct_apply_le_rowTwoNorm`, exact tightness
   `exists_linAct_apply_eq_rowTwoNorm`, `AffineSafeConstraint`, `ofOptimization_tightening1`,
   `ofOptimization_tightening1_sound`, exact necessity-and-sufficiency
   `ofOptimization_tightening1_iff`, `ofOptimization_tightening2`, and `stateReachableTube`.
2. **GPU-parallel associative scans for Kalman/Riccati and observer propagation (`(8)`–`(11)`)**:
   `kalmanGainStep`, `kalmanCovStep`, `KalmanScanElem`, `kalmanScanOp`, `kalmanScanInit0`,
   `kalmanScanStepElem`, exact Woodbury recovery `kalmanScanOp_step_Ptilde_eq_kalmanCovStep`,
   associativity `kalmanScanOp_assoc`, and forward observer propagation scan
   `observerPhiX_eq_observerScanProd`.
3. **Coupled non-degenerate witness (`exists_coupled_ofSls_fin_two_witness`)**: explicit
   `N = 2, nq = 2, nu = 1, ny = 1` output-feedback SLS realization with non-trivial state
   feedback, observer gain, and reachable tube certificates.
-/

namespace Papers.arxiv_2606_14188

@[expose] public section

open Matrix BigOperators

section RowTwoNorm

/-- Action of a real matrix `M : Matrix (Fin m) (Fin n) ℝ` on a vector in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linAct {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  fun i ↦ ∑ j : Fin n, M i j * v.ofLp j

/-- Definitional equality for `linAct`. -/
lemma linAct_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    linAct M v = fun i ↦ ∑ j : Fin n, M i j * v.ofLp j := rfl

/-- Evaluation formula for `linAct`. -/
@[simp, grind =] lemma linAct_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    linAct M v i = ∑ j : Fin n, M i j * v.ofLp j := rfl

/-- Row-wise `L²` norm `‖M‖_{2,r}` evaluated at row `i`. -/
noncomputable def rowTwoNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  √(∑ j : Fin n, (M i j) ^ 2)

/-- Definitional equality for `rowTwoNorm`. -/
lemma rowTwoNorm_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowTwoNorm M i = √(∑ j : Fin n, (M i j) ^ 2) := rfl

/-- Nonnegativity of `rowTwoNorm`. -/
lemma rowTwoNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    0 ≤ rowTwoNorm M i :=
  Real.sqrt_nonneg _

/-- Squared formula for `rowTwoNorm`. -/
lemma rowTwoNorm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rowTwoNorm M i) ^ 2 = ∑ j : Fin n, (M i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `rowTwoNorm M i = 0` iff every entry in row `i` vanishes. -/
lemma rowTwoNorm_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowTwoNorm M i = 0 ↔ ∀ j : Fin n, M i j = 0 := by
  rw [rowTwoNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

private noncomputable def rowVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ M i j)

private lemma norm_rowVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖rowVec M i‖ = rowTwoNorm M i := by
  rw [EuclideanSpace.norm_eq, rowTwoNorm_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [rowVec, Real.norm_eq_abs, sq_abs]

private lemma inner_rowVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (rowVec M i) v = linAct M v i := by
  rw [PiLp.inner_apply, linAct_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [rowVec, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Cauchy–Schwarz bound: for `‖v‖ ≤ 1`, `|(M v)_i| ≤ ‖M‖_{2,r,i}`. -/
theorem abs_linAct_apply_le_rowTwoNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) (i : Fin m) :
    |linAct M v i| ≤ rowTwoNorm M i := by
  rw [← inner_rowVec]
  calc |inner ℝ (rowVec M i) v|
      ≤ ‖rowVec M i‖ * ‖v‖ := abs_real_inner_le_norm (rowVec M i) v
    _ = rowTwoNorm M i * ‖v‖ := by rw [norm_rowVec]
    _ ≤ rowTwoNorm M i * 1 :=
        mul_le_mul_of_nonneg_left hv (rowTwoNorm_nonneg M i)
    _ = rowTwoNorm M i := mul_one _

/-- Sharpness of `rowTwoNorm`: there exists `v` in the unit `L²` ball achieving `rowTwoNorm M i`. -/
theorem exists_linAct_apply_eq_rowTwoNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 ∧ linAct M v i = rowTwoNorm M i := by
  by_cases h0 : rowTwoNorm M i = 0
  · refine ⟨0, by simp, ?_⟩
    rw [h0, linAct_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp
  · have hpos : 0 < rowTwoNorm M i :=
      lt_of_le_of_ne (rowTwoNorm_nonneg M i) (Ne.symm h0)
    refine ⟨(rowTwoNorm M i)⁻¹ • rowVec M i, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), norm_rowVec,
        inv_mul_cancel₀ h0]
    · rw [← inner_rowVec, inner_smul_right, real_inner_self_eq_norm_sq, norm_rowVec, sq,
        ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

end RowTwoNorm

section RobustTubes

/-- Affine safe-set half-space `c_qᵀ q + c_uᵀ u + b ≤ 0` (`\mathcal{S}` in Eq. `(6)`). -/
structure AffineSafeConstraint (nq nu : ℕ) where
  /-- State weight vector `c_{i,q}`. -/
  c_q : Fin nq → ℝ
  /-- Control weight vector `c_{i,u}`. -/
  c_u : Fin nu → ℝ
  /-- Affine offset `b_i`. -/
  b : ℝ

/-- Satisfaction predicate `c_qᵀ q + c_uᵀ u + b ≤ 0` for `AffineSafeConstraint`. -/
def AffineSafeConstraint.holds {nq nu : ℕ} (con : AffineSafeConstraint nq nu)
    (q : Fin nq → ℝ) (u : Fin nu → ℝ) : Prop :=
  (∑ i : Fin nq, con.c_q i * q i) + (∑ i : Fin nu, con.c_u i * u i) + con.b ≤ 0

/-- Joint row vector `[c_qᵀ Mx + c_uᵀ Mu]` (`1 × d` matrix). -/
def jointRowDot {nq nu d : ℕ} (c_q : Fin nq → ℝ) (c_u : Fin nu → ℝ)
    (Mx : Matrix (Fin nq) (Fin d) ℝ) (Mu : Matrix (Fin nu) (Fin d) ℝ) :
    Matrix (Fin 1) (Fin d) ℝ :=
  Matrix.of fun _ j ↦ (∑ i : Fin nq, c_q i * Mx i j) + (∑ i : Fin nu, c_u i * Mu i j)

private lemma dot_mulVec_comm {m d : ℕ} (c : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin d) ℝ) (v : Fin d → ℝ) :
    (∑ j : Fin d, (∑ i : Fin m, c i * M i j) * v j) =
      ∑ i : Fin m, c i * (M *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma linAct_jointRowDot {nq nu d : ℕ} (c_q : Fin nq → ℝ) (c_u : Fin nu → ℝ)
    (Mx : Matrix (Fin nq) (Fin d) ℝ) (Mu : Matrix (Fin nu) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    linAct (jointRowDot c_q c_u Mx Mu) v 0 =
      (∑ i : Fin nq, c_q i * (Mx *ᵥ v.ofLp) i) + (∑ i : Fin nu, c_u i * (Mu *ᵥ v.ofLp) i) := by
  simp only [linAct_apply, jointRowDot, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  rw [dot_mulVec_comm, dot_mulVec_comm]

/-- Output-feedback SLS tightened affine constraint (`(7d)`). -/
noncomputable def ofOptimization_tightening1 {N nq nu nw ne : ℕ}
    (Φxw : Matrix (Fin N × Fin nq) (Fin N × Fin nq) ℝ)
    (Φuw : Matrix (Fin N × Fin nu) (Fin N × Fin nq) ℝ)
    (Φxe : Matrix (Fin N × Fin nq) (Fin N × Fin ne) ℝ)
    (Φue : Matrix (Fin N × Fin nu) (Fin N × Fin ne) ℝ)
    (E : Fin N → Matrix (Fin nq) (Fin nw) ℝ)
    (F : Fin N → Matrix (Fin ne) (Fin ne) ℝ)
    (z : Fin N → Fin nq → ℝ) (v : Fin N → Fin nu → ℝ)
    (con : AffineSafeConstraint nq nu) (k : Fin N) : Prop :=
  (∑ j ∈ Finset.Iio k,
    (rowTwoNorm (jointRowDot con.c_q con.c_u (blockAt Φxw k j * E j) (blockAt Φuw k j * E j)) 0 +
     rowTwoNorm (jointRowDot con.c_q con.c_u (blockAt Φxe k j * F j) (blockAt Φue k j * F j)) 0)) +
    ((∑ i : Fin nq, con.c_q i * z k i) + (∑ i : Fin nu, con.c_u i * v k i)) ≤ -con.b

/-- Soundness of tightening `(7d)` under all unit-ball disturbances `w_j, e_j`. -/
theorem ofOptimization_tightening1_sound {N nq nu nw ne : ℕ}
    {Φxw : Matrix (Fin N × Fin nq) (Fin N × Fin nq) ℝ}
    {Φuw : Matrix (Fin N × Fin nu) (Fin N × Fin nq) ℝ}
    {Φxe : Matrix (Fin N × Fin nq) (Fin N × Fin ne) ℝ}
    {Φue : Matrix (Fin N × Fin nu) (Fin N × Fin ne) ℝ}
    {E : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {F : Fin N → Matrix (Fin ne) (Fin ne) ℝ}
    {z : Fin N → Fin nq → ℝ} {v : Fin N → Fin nu → ℝ}
    {con : AffineSafeConstraint nq nu} {k : Fin N}
    (ht : ofOptimization_tightening1 Φxw Φuw Φxe Φue E F z v con k)
    {w : Fin N → EuclideanSpace ℝ (Fin nw)} {e : Fin N → EuclideanSpace ℝ (Fin ne)}
    (hw : ∀ j, ‖w j‖ ≤ 1) (he : ∀ j, ‖e j‖ ≤ 1) :
    let δx : Fin nq → ℝ :=
      ∑ j ∈ Finset.Iio k,
        ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp + (blockAt Φxe k j * F j) *ᵥ (e j).ofLp)
    let δu : Fin nu → ℝ :=
      ∑ j ∈ Finset.Iio k,
        ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp + (blockAt Φue k j * F j) *ᵥ (e j).ofLp)
    con.holds (z k + δx) (v k + δu) := by
  intro δx δu
  simp only [AffineSafeConstraint.holds, Pi.add_apply, δx, δu, Finset.sum_apply,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hpert :
      (∑ i : Fin nq, ∑ j ∈ Finset.Iio k,
        (con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i +
         con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i)) +
      (∑ i : Fin nu, ∑ j ∈ Finset.Iio k,
        (con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i +
         con.c_u i * ((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i)) ≤
      ∑ j ∈ Finset.Iio k,
        (rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxw k j * E j) (blockAt Φuw k j * E j)) 0 +
         rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxe k j * F j) (blockAt Φue k j * F j)) 0) := by
    have hswap1 :
        (∑ i : Fin nq, ∑ j ∈ Finset.Iio k,
          (con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i +
           con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i)) =
        ∑ j ∈ Finset.Iio k,
          ((∑ i : Fin nq, con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i) +
           (∑ i : Fin nq, con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
    have hswap2 :
        (∑ i : Fin nu, ∑ j ∈ Finset.Iio k,
          (con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i +
           con.c_u i * ((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i)) =
        ∑ j ∈ Finset.Iio k,
          ((∑ i : Fin nu, con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i) +
           (∑ i : Fin nu, con.c_u i * ((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
    rw [hswap1, hswap2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw_j :
        (∑ i : Fin nq, con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i) +
        (∑ i : Fin nu, con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i) ≤
        rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxw k j * E j) (blockAt Φuw k j * E j)) 0 := by
      rw [← linAct_jointRowDot]
      exact le_trans (le_abs_self _) (abs_linAct_apply_le_rowTwoNorm _ (hw j) 0)
    have he_j :
        (∑ i : Fin nq, con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i) +
        (∑ i : Fin nu, con.c_u i * ((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i) ≤
        rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxe k j * F j) (blockAt Φue k j * F j)) 0 := by
      rw [← linAct_jointRowDot]
      exact le_trans (le_abs_self _) (abs_linAct_apply_le_rowTwoNorm _ (he j) 0)
    linarith
  rw [ofOptimization_tightening1] at ht
  have hpert' :
      (∑ i, ∑ j ∈ Finset.Iio k, con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i +
        ∑ i, ∑ j ∈ Finset.Iio k, con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i) +
      (∑ i, ∑ j ∈ Finset.Iio k, con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i +
        ∑ i, ∑ j ∈ Finset.Iio k, con.c_u i * ((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i) ≤
      ∑ j ∈ Finset.Iio k,
        (rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxw k j * E j) (blockAt Φuw k j * E j)) 0 +
         rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxe k j * F j) (blockAt Φue k j * F j)) 0) := by
    simp only [Finset.sum_add_distrib] at hpert ⊢
    exact hpert
  calc (∑ i, con.c_q i * z k i +
        ((∑ i, ∑ j ∈ Finset.Iio k, con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i) +
         (∑ i, ∑ j ∈ Finset.Iio k, con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i))) +
      (∑ i, con.c_u i * v k i +
        ((∑ i, ∑ j ∈ Finset.Iio k, con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i) +
         (∑ i, ∑ j ∈ Finset.Iio k, con.c_u i * ((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i))) +
      con.b
      = (((∑ i, ∑ j ∈ Finset.Iio k, con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i) +
          (∑ i, ∑ j ∈ Finset.Iio k, con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i)) +
         ((∑ i, ∑ j ∈ Finset.Iio k, con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i) +
          (∑ i, ∑ j ∈ Finset.Iio k, con.c_u i * ((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i))) +
        (∑ i, con.c_q i * z k i + ∑ i, con.c_u i * v k i) + con.b := by abel
    _ ≤ (∑ j ∈ Finset.Iio k,
          (rowTwoNorm (jointRowDot con.c_q con.c_u
            (blockAt Φxw k j * E j) (blockAt Φuw k j * E j)) 0 +
           rowTwoNorm (jointRowDot con.c_q con.c_u
            (blockAt Φxe k j * F j) (blockAt Φue k j * F j)) 0)) +
        (∑ i, con.c_q i * z k i + ∑ i, con.c_u i * v k i) + con.b := by gcongr
    _ ≤ -con.b + con.b := by gcongr
    _ = 0 := neg_add_cancel _

/-- Necessary and sufficient characterization of tightening `(7d)`. -/
theorem ofOptimization_tightening1_iff {N nq nu nw ne : ℕ}
    (Φxw : Matrix (Fin N × Fin nq) (Fin N × Fin nq) ℝ)
    (Φuw : Matrix (Fin N × Fin nu) (Fin N × Fin nq) ℝ)
    (Φxe : Matrix (Fin N × Fin nq) (Fin N × Fin ne) ℝ)
    (Φue : Matrix (Fin N × Fin nu) (Fin N × Fin ne) ℝ)
    (E : Fin N → Matrix (Fin nq) (Fin nw) ℝ)
    (F : Fin N → Matrix (Fin ne) (Fin ne) ℝ)
    (z : Fin N → Fin nq → ℝ) (v : Fin N → Fin nu → ℝ)
    (con : AffineSafeConstraint nq nu) (k : Fin N) :
    (∀ (w : Fin N → EuclideanSpace ℝ (Fin nw)) (e : Fin N → EuclideanSpace ℝ (Fin ne)),
      (∀ j, ‖w j‖ ≤ 1) → (∀ j, ‖e j‖ ≤ 1) →
      con.holds
        (z k + ∑ j ∈ Finset.Iio k,
          ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp + (blockAt Φxe k j * F j) *ᵥ (e j).ofLp))
        (v k + ∑ j ∈ Finset.Iio k,
          ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp + (blockAt Φue k j * F j) *ᵥ (e j).ofLp))) ↔
    ofOptimization_tightening1 Φxw Φuw Φxe Φue E F z v con k := by
  refine ⟨fun hall ↦ ?_, fun ht w e hw he ↦ ofOptimization_tightening1_sound ht hw he⟩
  choose wStar hwStar_norm hwStar_eq using fun j : Fin N ↦
    exists_linAct_apply_eq_rowTwoNorm
      (jointRowDot con.c_q con.c_u (blockAt Φxw k j * E j) (blockAt Φuw k j * E j)) 0
  choose eStar heStar_norm heStar_eq using fun j : Fin N ↦
    exists_linAct_apply_eq_rowTwoNorm
      (jointRowDot con.c_q con.c_u (blockAt Φxe k j * F j) (blockAt Φue k j * F j)) 0
  have hworst := hall wStar eStar hwStar_norm heStar_norm
  simp only [AffineSafeConstraint.holds, Pi.add_apply, Finset.sum_apply, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib] at hworst
  have hsum_eq :
      (∑ j ∈ Finset.Iio k,
        ((∑ i : Fin nq, con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (wStar j).ofLp) i) +
          (∑ i : Fin nq, con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (eStar j).ofLp) i))) +
      (∑ j ∈ Finset.Iio k,
        ((∑ i : Fin nu, con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (wStar j).ofLp) i) +
          (∑ i : Fin nu, con.c_u i * ((blockAt Φue k j * F j) *ᵥ (eStar j).ofLp) i))) =
      ∑ j ∈ Finset.Iio k,
        (rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxw k j * E j) (blockAt Φuw k j * E j)) 0 +
         rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxe k j * F j) (blockAt Φue k j * F j)) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw_eq := hwStar_eq j
    have he_eq := heStar_eq j
    rw [linAct_jointRowDot] at hw_eq he_eq
    linarith
  have hworst' :
      (∑ i, con.c_q i * z k i +
        ∑ j ∈ Finset.Iio k,
          ((∑ i, con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (wStar j).ofLp) i) +
           (∑ i, con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (eStar j).ofLp) i))) +
      (∑ i, con.c_u i * v k i +
        ∑ j ∈ Finset.Iio k,
          ((∑ i, con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (wStar j).ofLp) i) +
           (∑ i, con.c_u i * ((blockAt Φue k j * F j) *ᵥ (eStar j).ofLp) i))) +
      con.b ≤ 0 := by
    simpa only [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)] using hworst
  rw [ofOptimization_tightening1]
  calc (∑ j ∈ Finset.Iio k,
        (rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxw k j * E j) (blockAt Φuw k j * E j)) 0 +
         rowTwoNorm (jointRowDot con.c_q con.c_u
          (blockAt Φxe k j * F j) (blockAt Φue k j * F j)) 0)) +
      (∑ i, con.c_q i * z k i + ∑ i, con.c_u i * v k i)
      = ((∑ i, con.c_q i * z k i +
          ∑ j ∈ Finset.Iio k,
            ((∑ i, con.c_q i * ((blockAt Φxw k j * E j) *ᵥ (wStar j).ofLp) i) +
             (∑ i, con.c_q i * ((blockAt Φxe k j * F j) *ᵥ (eStar j).ofLp) i))) +
         (∑ i, con.c_u i * v k i +
          ∑ j ∈ Finset.Iio k,
            ((∑ i, con.c_u i * ((blockAt Φuw k j * E j) *ᵥ (wStar j).ofLp) i) +
             (∑ i, con.c_u i * ((blockAt Φue k j * F j) *ᵥ (eStar j).ofLp) i))) +
         con.b) - con.b := by rw [← hsum_eq]; abel
    _ ≤ 0 - con.b := by gcongr
    _ = -con.b := zero_sub _

/-- Reachable tube width bound `(7e)` for state and control channels at step `k`. -/
noncomputable def ofOptimization_tightening2 {N nq nu nw ne : ℕ}
    (Φxw : Matrix (Fin N × Fin nq) (Fin N × Fin nq) ℝ)
    (Φuw : Matrix (Fin N × Fin nu) (Fin N × Fin nq) ℝ)
    (Φxe : Matrix (Fin N × Fin nq) (Fin N × Fin ne) ℝ)
    (Φue : Matrix (Fin N × Fin nu) (Fin N × Fin ne) ℝ)
    (E : Fin N → Matrix (Fin nq) (Fin nw) ℝ)
    (F : Fin N → Matrix (Fin ne) (Fin ne) ℝ)
    (τx : Fin N → Fin nq → ℝ) (τu : Fin N → Fin nu → ℝ) (k : Fin N) : Prop :=
  (∀ i : Fin nq,
    (∑ j ∈ Finset.Iio k,
      (rowTwoNorm (blockAt Φxw k j * E j) i + rowTwoNorm (blockAt Φxe k j * F j) i)) ≤ τx k i) ∧
  (∀ i : Fin nu,
    (∑ j ∈ Finset.Iio k,
      (rowTwoNorm (blockAt Φuw k j * E j) i + rowTwoNorm (blockAt Φue k j * F j) i)) ≤ τu k i)

/-- Coordinate-wise hyperrectangular reachable tube `{ q | ∀ i, |q i - z i| ≤ τ i }`. -/
def stateReachableTube {nq : ℕ} (z : Fin nq → ℝ) (τ : Fin nq → ℝ) : Set (Fin nq → ℝ) :=
  { q | ∀ i : Fin nq, |q i - z i| ≤ τ i }

/-- Any realized state/control trajectory under unit-ball disturbances lies in the tube
certified by `(7e)`. -/
theorem mem_stateReachableTube_of_tightening2 {N nq nu nw ne : ℕ}
    {Φxw : Matrix (Fin N × Fin nq) (Fin N × Fin nq) ℝ}
    {Φuw : Matrix (Fin N × Fin nu) (Fin N × Fin nq) ℝ}
    {Φxe : Matrix (Fin N × Fin nq) (Fin N × Fin ne) ℝ}
    {Φue : Matrix (Fin N × Fin nu) (Fin N × Fin ne) ℝ}
    {E : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {F : Fin N → Matrix (Fin ne) (Fin ne) ℝ}
    {z : Fin N → Fin nq → ℝ} {v : Fin N → Fin nu → ℝ}
    {τx : Fin N → Fin nq → ℝ} {τu : Fin N → Fin nu → ℝ} {k : Fin N}
    (ht : ofOptimization_tightening2 Φxw Φuw Φxe Φue E F τx τu k)
    {w : Fin N → EuclideanSpace ℝ (Fin nw)} {e : Fin N → EuclideanSpace ℝ (Fin ne)}
    (hw : ∀ j, ‖w j‖ ≤ 1) (he : ∀ j, ‖e j‖ ≤ 1) :
    (z k + ∑ j ∈ Finset.Iio k,
      ((blockAt Φxw k j * E j) *ᵥ (w j).ofLp + (blockAt Φxe k j * F j) *ᵥ (e j).ofLp)) ∈
      stateReachableTube (z k) (τx k) ∧
    (v k + ∑ j ∈ Finset.Iio k,
      ((blockAt Φuw k j * E j) *ᵥ (w j).ofLp + (blockAt Φue k j * F j) *ᵥ (e j).ofLp)) ∈
      stateReachableTube (v k) (τu k) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, add_sub_cancel_left, Finset.sum_apply]
    calc |∑ j ∈ Finset.Iio k,
          (((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i +
           ((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i)|
        ≤ ∑ j ∈ Finset.Iio k,
          |((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i +
           ((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Iio k,
          (|((blockAt Φxw k j * E j) *ᵥ (w j).ofLp) i| +
           |((blockAt Φxe k j * F j) *ᵥ (e j).ofLp) i|) :=
          Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
      _ ≤ ∑ j ∈ Finset.Iio k,
          (rowTwoNorm (blockAt Φxw k j * E j) i + rowTwoNorm (blockAt Φxe k j * F j) i) :=
          Finset.sum_le_sum fun j _ ↦
            add_le_add (abs_linAct_apply_le_rowTwoNorm _ (hw j) i)
              (abs_linAct_apply_le_rowTwoNorm _ (he j) i)
      _ ≤ τx k i := ht.1 i
  · simp only [Pi.add_apply, add_sub_cancel_left, Finset.sum_apply]
    calc |∑ j ∈ Finset.Iio k,
          (((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i +
           ((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i)|
        ≤ ∑ j ∈ Finset.Iio k,
          |((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i +
           ((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Iio k,
          (|((blockAt Φuw k j * E j) *ᵥ (w j).ofLp) i| +
           |((blockAt Φue k j * F j) *ᵥ (e j).ofLp) i|) :=
          Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
      _ ≤ ∑ j ∈ Finset.Iio k,
          (rowTwoNorm (blockAt Φuw k j * E j) i + rowTwoNorm (blockAt Φue k j * F j) i) :=
          Finset.sum_le_sum fun j _ ↦
            add_le_add (abs_linAct_apply_le_rowTwoNorm _ (hw j) i)
              (abs_linAct_apply_le_rowTwoNorm _ (he j) i)
      _ ≤ τu k i := ht.2 i

/-- Strict block-lower-triangular operators `(Φxw, Φuw, Φxe, Φue)` act causally via sums
over `j < k` (`j ∈ Finset.Iio k`). -/
theorem mulVec_eq_sum_Iio_of_supported_lt {N m d : ℕ}
    {Φ : Matrix (Fin N × Fin m) (Fin N × Fin d) ℝ}
    (hstrict : Φ.IsStrictBlockLowerTriangular)
    (δ : Fin N → Fin d → ℝ) (k : Fin N) :
    (fun i : Fin m ↦ (Φ *ᵥ Matrix.stackVec δ) (k, i)) =
      ∑ j ∈ Finset.Iio k, blockAt Φ k j *ᵥ δ j := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
  have hrestrict :
      (∑ j : Fin N, ∑ r : Fin d, Φ (k, i) (j, r) * Matrix.stackVec δ (j, r)) =
      ∑ j ∈ Finset.Iio k, ∑ r : Fin d, Φ (k, i) (j, r) * Matrix.stackVec δ (j, r) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iio k))]
    intro j _ hj
    rw [Finset.mem_Iio, not_lt] at hj
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [hstrict k j i r hj, zero_mul]
  rw [hrestrict]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [blockAt_apply, Matrix.mulVec, dotProduct, Matrix.stackVec_apply]

end RobustTubes

section ParallelScan

/-- One-step Kalman filter gain `L_{k, j+1}` in Eq. `(8)`. -/
noncomputable def kalmanGainStep {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (P_cov : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  -((F * Fᵀ + C * P_cov * Cᵀ)⁻¹ * C * P_cov * Aᵀ)

/-- One-step Riccati covariance update `Π_{k, j+1}` in Eq. `(8)`. -/
noncomputable def kalmanCovStep {n m r p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin r) ℝ) (F : Matrix (Fin m) (Fin p) ℝ)
    (P_cov : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  E * Eᵀ + A * P_cov * Aᵀ + A * P_cov * Cᵀ * kalmanGainStep A C F P_cov

/-- Element `(Ã, P̃, D̃)` of the GPU-parallel associative Kalman/Riccati scan (`(10)`). -/
structure KalmanScanElem (n : ℕ) where
  /-- Propagated transition factor `Ã_{i,l}`. -/
  Atilde : Matrix (Fin n) (Fin n) ℝ
  /-- Propagated covariance factor `P̃_{i,l}`. -/
  Ptilde : Matrix (Fin n) (Fin n) ℝ
  /-- Propagated information factor `D̃_{i,l}`. -/
  Dtilde : Matrix (Fin n) (Fin n) ℝ

/-- Associative combination rule `(Ã_{i,m}, P̃_{i,m}, D̃_{i,m}) ⊗ (Ã_{m,l}, P̃_{m,l}, D̃_{m,l})`
defined in Eq. `(10)`. -/
noncomputable def kalmanScanOp {n : ℕ} (e₁ e₂ : KalmanScanElem n) : KalmanScanElem n where
  Atilde := e₂.Atilde * (1 + e₁.Dtilde * e₂.Ptilde)⁻¹ * e₁.Atilde
  Ptilde := e₁.Atildeᵀ * (1 + e₂.Ptilde * e₁.Dtilde)⁻¹ * e₂.Ptilde * e₁.Atilde + e₁.Ptilde
  Dtilde := e₂.Atilde * (1 + e₁.Dtilde * e₂.Ptilde)⁻¹ * e₁.Dtilde * e₂.Atildeᵀ + e₂.Dtilde

/-- Initial prior element `(0, Ξ Ξᵀ, 0)` in Eq. `(11)`. -/
def kalmanScanInit0 {n q : ℕ} (Ξ : Matrix (Fin n) (Fin q) ℝ) : KalmanScanElem n where
  Atilde := 0
  Ptilde := Ξ * Ξᵀ
  Dtilde := 0

/-- Per-stage scan element `(A_iᵀ, E_i E_iᵀ, C_iᵀ (F_i F_iᵀ)⁻¹ C_i)` in Eq. `(11)`. -/
noncomputable def kalmanScanStepElem {n m r p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin r) ℝ) (F : Matrix (Fin m) (Fin p) ℝ) :
    KalmanScanElem n where
  Atilde := Aᵀ
  Ptilde := E * Eᵀ
  Dtilde := Cᵀ * (F * Fᵀ)⁻¹ * C

private lemma isUnit_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : IsUnit M) :
    IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp h

private lemma woodbury_inv_mul {n m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P_cov : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ}
    (hR : IsUnit R) (hS : IsUnit (R + C * P_cov * Cᵀ))
    (hW : IsUnit (1 + P_cov * Cᵀ * R⁻¹ * C)) :
    (1 + P_cov * Cᵀ * R⁻¹ * C)⁻¹ * P_cov =
      P_cov - P_cov * Cᵀ * (R + C * P_cov * Cᵀ)⁻¹ * C * P_cov := by
  apply hW.mul_left_cancel
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det hW)]
  have hRS : R⁻¹ * (R + C * P_cov * Cᵀ) = 1 + R⁻¹ * C * P_cov * Cᵀ := by
    rw [mul_add, Matrix.nonsing_inv_mul _ (isUnit_det hR)]
    simp only [Matrix.mul_assoc]
  have hSinv : (R + C * P_cov * Cᵀ) * (R + C * P_cov * Cᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det hS)
  symm
  calc (1 + P_cov * Cᵀ * R⁻¹ * C) * (P_cov - P_cov * Cᵀ * (R + C * P_cov * Cᵀ)⁻¹ * C * P_cov)
      = P_cov + P_cov * Cᵀ * (R⁻¹ * C * P_cov - (R + C * P_cov * Cᵀ)⁻¹ * C * P_cov -
          R⁻¹ * C * P_cov * Cᵀ * (R + C * P_cov * Cᵀ)⁻¹ * C * P_cov) := by
        simp only [Matrix.add_mul, Matrix.mul_sub, one_mul, Matrix.mul_assoc]
        abel
    _ = P_cov + P_cov * Cᵀ * ((R⁻¹ - (1 + R⁻¹ * C * P_cov * Cᵀ) * (R + C * P_cov * Cᵀ)⁻¹) *
          C * P_cov) := by
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, one_mul,
          Matrix.mul_assoc]
        abel
    _ = P_cov + P_cov * Cᵀ * ((R⁻¹ - R⁻¹ * ((R + C * P_cov * Cᵀ) * (R + C * P_cov * Cᵀ)⁻¹)) *
          C * P_cov) := by
        rw [← hRS, Matrix.mul_assoc R⁻¹]
    _ = P_cov := by
        rw [hSinv, mul_one, sub_self]
        simp

/-- Combining a stage scan element with an accumulated covariance element via `kalmanScanOp`
recovers the exact Riccati update `kalmanCovStep` of Eq. `(8)`. -/
theorem kalmanScanOp_step_Ptilde_eq_kalmanCovStep {n m r p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin r) ℝ) (F : Matrix (Fin m) (Fin p) ℝ)
    (prev : KalmanScanElem n)
    (hR : IsUnit (F * Fᵀ)) (hS : IsUnit (F * Fᵀ + C * prev.Ptilde * Cᵀ))
    (hW : IsUnit (1 + prev.Ptilde * Cᵀ * (F * Fᵀ)⁻¹ * C)) :
    (kalmanScanOp (kalmanScanStepElem A C E F) prev).Ptilde =
      kalmanCovStep A C E F prev.Ptilde := by
  have hW_eq : 1 + prev.Ptilde * (Cᵀ * (F * Fᵀ)⁻¹ * C) =
      1 + prev.Ptilde * Cᵀ * (F * Fᵀ)⁻¹ * C := by
    simp only [Matrix.mul_assoc]
  simp only [kalmanScanOp, kalmanScanStepElem, transpose_transpose, kalmanCovStep,
    kalmanGainStep]
  rw [hW_eq, Matrix.mul_assoc A, woodbury_inv_mul hR hS hW]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

private lemma push_through_inv {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hXY : IsUnit (1 + X * Y)) (hYX : IsUnit (1 + Y * X)) :
    (1 + X * Y)⁻¹ * X = X * (1 + Y * X)⁻¹ := by
  apply hXY.mul_left_cancel
  apply hYX.mul_right_cancel
  rw [← Matrix.mul_assoc (1 + X * Y), Matrix.mul_nonsing_inv _ (isUnit_det hXY), one_mul,
    ← Matrix.mul_assoc (1 + X * Y) X (1 + Y * X)⁻¹,
    Matrix.mul_assoc ((1 + X * Y) * X), Matrix.nonsing_inv_mul _ (isUnit_det hYX), mul_one]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_assoc]

private lemma resolvent_sub_id_right {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hXY : IsUnit (1 + X * Y)) :
    (1 + X * Y)⁻¹ = 1 - X * Y * (1 + X * Y)⁻¹ := by
  apply hXY.mul_right_cancel
  rw [Matrix.nonsing_inv_mul _ (isUnit_det hXY), sub_mul, one_mul,
    Matrix.mul_assoc (X * Y), Matrix.nonsing_inv_mul _ (isUnit_det hXY), mul_one]
  abel

private def kalmanScanDual {n : ℕ} (e : KalmanScanElem n) : KalmanScanElem n where
  Atilde := e.Atildeᵀ
  Ptilde := e.Dtilde
  Dtilde := e.Ptilde

private lemma kalmanScanOp_dual {n : ℕ} (e₁ e₂ : KalmanScanElem n)
    (hD₁ : e₁.Dtildeᵀ = e₁.Dtilde) (hP₂ : e₂.Ptildeᵀ = e₂.Ptilde) :
    kalmanScanOp (kalmanScanDual e₂) (kalmanScanDual e₁) =
      kalmanScanDual (kalmanScanOp e₁ e₂) := by
  simp only [kalmanScanOp, kalmanScanDual, Matrix.transpose_mul, transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one, hD₁, hP₂,
    Matrix.mul_assoc]

private lemma kalmanScanOp_Atilde_and_Dtilde_assoc {n : ℕ} (e₁ e₂ e₃ : KalmanScanElem n)
    (hD₂ : e₂.Dtildeᵀ = e₂.Dtilde)
    (hP₃ : e₃.Ptildeᵀ = e₃.Ptilde)
    (h12_DP : IsUnit (1 + e₁.Dtilde * e₂.Ptilde))
    (h23_DP : IsUnit (1 + e₂.Dtilde * e₃.Ptilde))
    (h23_PD : IsUnit (1 + e₃.Ptilde * e₂.Dtilde))
    (h12_3_DP : IsUnit (1 + (kalmanScanOp e₁ e₂).Dtilde * e₃.Ptilde))
    (h1_23_DP : IsUnit (1 + e₁.Dtilde * (kalmanScanOp e₂ e₃).Ptilde)) :
    (kalmanScanOp (kalmanScanOp e₁ e₂) e₃).Atilde =
      (kalmanScanOp e₁ (kalmanScanOp e₂ e₃)).Atilde ∧
    (kalmanScanOp (kalmanScanOp e₁ e₂) e₃).Dtilde =
      (kalmanScanOp e₁ (kalmanScanOp e₂ e₃)).Dtilde := by
  set W₁ := (1 + e₁.Dtilde * e₂.Ptilde)⁻¹
  set W₂ := (1 + e₂.Dtilde * e₃.Ptilde)⁻¹
  set V₂ := (1 + e₃.Ptilde * e₂.Dtilde)⁻¹
  set W₁₂ := (1 + (kalmanScanOp e₁ e₂).Dtilde * e₃.Ptilde)⁻¹
  set W₂₃ := (1 + e₁.Dtilde * (kalmanScanOp e₂ e₃).Ptilde)⁻¹
  have hpush₂ : W₂ * e₂.Dtilde = e₂.Dtilde * V₂ := push_through_inv h23_DP h23_PD
  have hpush₂V : V₂ * e₃.Ptilde = e₃.Ptilde * W₂ := push_through_inv h23_PD h23_DP
  have hW₁_left : W₁ * (1 + e₁.Dtilde * e₂.Ptilde) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det h12_DP)
  have hW₂_right : (1 + e₂.Dtilde * e₃.Ptilde) * W₂ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det h23_DP)
  have hbridge : W₁₂ * e₂.Atilde * W₁ = W₂ * e₂.Atilde * W₂₃ := by
    apply h12_3_DP.mul_left_cancel
    apply h1_23_DP.mul_right_cancel
    have hL : (1 + (kalmanScanOp e₁ e₂).Dtilde * e₃.Ptilde) * (W₁₂ * e₂.Atilde * W₁) =
        e₂.Atilde * W₁ := by
      rw [← Matrix.mul_assoc _ _ W₁, ← Matrix.mul_assoc _ W₁₂,
        Matrix.mul_nonsing_inv _ (isUnit_det h12_3_DP), one_mul]
    have hR : (W₂ * e₂.Atilde * W₂₃) * (1 + e₁.Dtilde * (kalmanScanOp e₂ e₃).Ptilde) =
        W₂ * e₂.Atilde := by
      rw [Matrix.mul_assoc (W₂ * e₂.Atilde),
        Matrix.nonsing_inv_mul _ (isUnit_det h1_23_DP), mul_one]
    rw [hL, Matrix.mul_assoc _ (W₂ * e₂.Atilde * W₂₃), hR]
    have hD₁₂ : (kalmanScanOp e₁ e₂).Dtilde =
        e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ + e₂.Dtilde := rfl
    have hP₂₃ : (kalmanScanOp e₂ e₃).Ptilde =
        e₂.Atildeᵀ * V₂ * e₃.Ptilde * e₂.Atilde + e₂.Ptilde := rfl
    rw [hD₁₂, hP₂₃, Matrix.mul_assoc e₂.Atildeᵀ V₂ e₃.Ptilde, hpush₂V]
    calc e₂.Atilde * W₁ * (1 + e₁.Dtilde *
            (e₂.Atildeᵀ * (e₃.Ptilde * W₂) * e₂.Atilde + e₂.Ptilde))
        = e₂.Atilde * W₁ * (1 + e₁.Dtilde * e₂.Ptilde) +
          e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ * e₃.Ptilde * W₂ * e₂.Atilde := by
          simp only [mul_add, mul_one, Matrix.mul_assoc]; abel
      _ = e₂.Atilde +
          e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ * e₃.Ptilde * W₂ * e₂.Atilde := by
          rw [Matrix.mul_assoc e₂.Atilde W₁, hW₁_left, mul_one]
      _ = (1 + e₂.Dtilde * e₃.Ptilde) * W₂ * e₂.Atilde +
          e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ * e₃.Ptilde * W₂ * e₂.Atilde := by
          rw [hW₂_right, one_mul]
      _ = (1 + (e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ + e₂.Dtilde) * e₃.Ptilde) *
            (W₂ * e₂.Atilde) := by
          simp only [add_mul, one_mul, Matrix.mul_assoc]; abel
  refine ⟨?_, ?_⟩
  · simp only [kalmanScanOp]
    calc e₃.Atilde * W₁₂ * (e₂.Atilde * W₁ * e₁.Atilde)
        = e₃.Atilde * (W₁₂ * e₂.Atilde * W₁) * e₁.Atilde := by simp only [Matrix.mul_assoc]
      _ = e₃.Atilde * (W₂ * e₂.Atilde * W₂₃) * e₁.Atilde := by rw [hbridge]
      _ = (e₃.Atilde * W₂ * e₂.Atilde) * W₂₃ * e₁.Atilde := by simp only [Matrix.mul_assoc]
  · have hW₂_T : W₂ᵀ = V₂ := by
      simp only [W₂, V₂, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
        Matrix.transpose_one, Matrix.transpose_mul, hP₃, hD₂]
    have hsub12 :
        (1 + (kalmanScanOp e₁ e₂).Dtilde * e₃.Ptilde) - (1 + e₂.Dtilde * e₃.Ptilde) =
          (e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ) * e₃.Ptilde := by
      simp only [kalmanScanOp, add_mul]
      abel
    have hW₁₂_left : W₁₂ * (1 + (kalmanScanOp e₁ e₂).Dtilde * e₃.Ptilde) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_det h12_3_DP)
    have hdiffD : W₂ * e₂.Atilde * W₂₃ * e₁.Dtilde * e₂.Atildeᵀ * (1 - V₂) =
        W₂ * e₂.Dtilde - W₁₂ * e₂.Dtilde := by
      have h1mV₂ : 1 - V₂ = e₃.Ptilde * W₂ * e₂.Dtilde := by
        have hV₂ : V₂ = 1 - e₃.Ptilde * e₂.Dtilde * V₂ := resolvent_sub_id_right h23_PD
        rw [hV₂, sub_sub_cancel, Matrix.mul_assoc e₃.Ptilde e₂.Dtilde V₂, ← hpush₂,
          ← Matrix.mul_assoc]
      calc W₂ * e₂.Atilde * W₂₃ * e₁.Dtilde * e₂.Atildeᵀ * (1 - V₂)
          = (W₂ * e₂.Atilde * W₂₃) * e₁.Dtilde * e₂.Atildeᵀ * e₃.Ptilde * W₂ * e₂.Dtilde := by
            rw [h1mV₂]; simp only [Matrix.mul_assoc]
        _ = (W₁₂ * e₂.Atilde * W₁) * e₁.Dtilde * e₂.Atildeᵀ * e₃.Ptilde * W₂ * e₂.Dtilde := by
            rw [hbridge]
        _ = W₁₂ * ((e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ) * e₃.Ptilde) * W₂ * e₂.Dtilde := by
            simp only [Matrix.mul_assoc]
        _ = W₁₂ * ((1 + (kalmanScanOp e₁ e₂).Dtilde * e₃.Ptilde) - (1 + e₂.Dtilde * e₃.Ptilde)) *
              W₂ * e₂.Dtilde := by
            rw [hsub12]
        _ = (W₁₂ * (1 + (kalmanScanOp e₁ e₂).Dtilde * e₃.Ptilde)) * W₂ * e₂.Dtilde -
              W₁₂ * ((1 + e₂.Dtilde * e₃.Ptilde) * W₂) * e₂.Dtilde := by
            simp only [mul_sub, sub_mul, Matrix.mul_assoc]
        _ = W₂ * e₂.Dtilde - W₁₂ * e₂.Dtilde := by
            rw [hW₁₂_left, one_mul, hW₂_right, mul_one]
    have hinnerD :
        W₁₂ * e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ + W₁₂ * e₂.Dtilde =
          W₂ * e₂.Atilde * W₂₃ * e₁.Dtilde * e₂.Atildeᵀ * V₂ + W₂ * e₂.Dtilde := by
      calc W₁₂ * e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ + W₁₂ * e₂.Dtilde
          = (W₂ * e₂.Atilde * W₂₃) * e₁.Dtilde * e₂.Atildeᵀ + W₁₂ * e₂.Dtilde := by
              rw [hbridge]
        _ = W₂ * e₂.Atilde * W₂₃ * e₁.Dtilde * e₂.Atildeᵀ * V₂ +
              (W₂ * e₂.Atilde * W₂₃ * e₁.Dtilde * e₂.Atildeᵀ * (1 - V₂) + W₁₂ * e₂.Dtilde) := by
              simp only [mul_sub, mul_one]; abel
        _ = W₂ * e₂.Atilde * W₂₃ * e₁.Dtilde * e₂.Atildeᵀ * V₂ + W₂ * e₂.Dtilde := by
              rw [hdiffD]; abel
    simp only [kalmanScanOp, Matrix.transpose_mul]
    rw [hW₂_T]
    change e₃.Atilde * W₁₂ * (e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ + e₂.Dtilde) *
          e₃.Atildeᵀ + e₃.Dtilde =
        e₃.Atilde * W₂ * e₂.Atilde * W₂₃ * e₁.Dtilde * (e₂.Atildeᵀ * (V₂ * e₃.Atildeᵀ)) +
          (e₃.Atilde * W₂ * e₂.Dtilde * e₃.Atildeᵀ + e₃.Dtilde)
    calc e₃.Atilde * W₁₂ * (e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ + e₂.Dtilde) *
            e₃.Atildeᵀ + e₃.Dtilde
        = e₃.Atilde * (W₁₂ * e₂.Atilde * W₁ * e₁.Dtilde * e₂.Atildeᵀ + W₁₂ * e₂.Dtilde) *
            e₃.Atildeᵀ + e₃.Dtilde := by
          simp only [mul_add, Matrix.mul_assoc]
      _ = e₃.Atilde * (W₂ * e₂.Atilde * W₂₃ * e₁.Dtilde * e₂.Atildeᵀ * V₂ + W₂ * e₂.Dtilde) *
            e₃.Atildeᵀ + e₃.Dtilde := by
          rw [hinnerD]
      _ = e₃.Atilde * W₂ * e₂.Atilde * W₂₃ * e₁.Dtilde *
            (e₂.Atildeᵀ * (V₂ * e₃.Atildeᵀ)) +
          (e₃.Atilde * W₂ * e₂.Dtilde * e₃.Atildeᵀ + e₃.Dtilde) := by
          simp only [mul_add, add_mul, Matrix.mul_assoc]; abel

/-- Associativity of the Kalman/Riccati scan combination rule `kalmanScanOp` (`(10)`) under
symmetry of the covariance/information factors and resolvent invertibility conditions. -/
theorem kalmanScanOp_assoc {n : ℕ} (e₁ e₂ e₃ : KalmanScanElem n)
    (hD₁ : e₁.Dtildeᵀ = e₁.Dtilde)
    (hP₂ : e₂.Ptildeᵀ = e₂.Ptilde) (hD₂ : e₂.Dtildeᵀ = e₂.Dtilde)
    (hP₃ : e₃.Ptildeᵀ = e₃.Ptilde)
    (h12_DP : IsUnit (1 + e₁.Dtilde * e₂.Ptilde))
    (h12_PD : IsUnit (1 + e₂.Ptilde * e₁.Dtilde))
    (h23_DP : IsUnit (1 + e₂.Dtilde * e₃.Ptilde))
    (h23_PD : IsUnit (1 + e₃.Ptilde * e₂.Dtilde))
    (h12_3_DP : IsUnit (1 + (kalmanScanOp e₁ e₂).Dtilde * e₃.Ptilde))
    (h12_3_PD : IsUnit (1 + e₃.Ptilde * (kalmanScanOp e₁ e₂).Dtilde))
    (h1_23_DP : IsUnit (1 + e₁.Dtilde * (kalmanScanOp e₂ e₃).Ptilde))
    (h1_23_PD : IsUnit (1 + (kalmanScanOp e₂ e₃).Ptilde * e₁.Dtilde)) :
    kalmanScanOp (kalmanScanOp e₁ e₂) e₃ = kalmanScanOp e₁ (kalmanScanOp e₂ e₃) := by
  have hAD := kalmanScanOp_Atilde_and_Dtilde_assoc e₁ e₂ e₃ hD₂ hP₃
    h12_DP h23_DP h23_PD h12_3_DP h1_23_DP
  have hdual12 := kalmanScanOp_dual e₁ e₂ hD₁ hP₂
  have hdual23 := kalmanScanOp_dual e₂ e₃ hD₂ hP₃
  have hAD_dual := kalmanScanOp_Atilde_and_Dtilde_assoc
    (kalmanScanDual e₃) (kalmanScanDual e₂) (kalmanScanDual e₁)
    hP₂ hD₁
    h23_PD h12_PD h12_DP
    (by rw [hdual23]; exact h1_23_PD)
    (by rw [hdual12]; exact h12_3_PD)
  have hP : (kalmanScanOp (kalmanScanOp e₁ e₂) e₃).Ptilde =
      (kalmanScanOp e₁ (kalmanScanOp e₂ e₃)).Ptilde := by
    have hd := hAD_dual.2
    rw [hdual23, hdual12] at hd
    simpa only [kalmanScanOp, kalmanScanDual, Matrix.transpose_mul, transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
      hD₁, hP₂, hD₂, hP₃, Matrix.mul_assoc] using hd.symm
  cases h1 : kalmanScanOp (kalmanScanOp e₁ e₂) e₃
  cases h2 : kalmanScanOp e₁ (kalmanScanOp e₂ e₃)
  have hAeq := hAD.1; rw [h1, h2] at hAeq
  have hPeq := hP; rw [h1, h2] at hPeq
  have hDeq := hAD.2; rw [h1, h2] at hDeq
  congr 1

/-- Observer closed-loop step matrix `A_i + L_{k, i}ᵀ C_i` in Eq. `(9)`. -/
def observerStepMat {nq ny : ℕ}
    (A : Matrix (Fin nq) (Fin nq) ℝ) (C : Matrix (Fin ny) (Fin nq) ℝ)
    (L : Matrix (Fin ny) (Fin nq) ℝ) : Matrix (Fin nq) (Fin nq) ℝ :=
  A + Lᵀ * C

/-- Observer state response block `\hat{\Phi}^x_{k, j}` defined recursively in Eq. `(9)`. -/
def observerPhiX {N nq ny : ℕ}
    (A : Fin N → Matrix (Fin nq) (Fin nq) ℝ) (C : Fin N → Matrix (Fin ny) (Fin nq) ℝ)
    (L : Fin N → Fin N → Matrix (Fin ny) (Fin nq) ℝ) (k j : Fin N) :
    Matrix (Fin nq) (Fin nq) ℝ :=
  if h : j.val < k.val then
    observerPhiX A C L k ⟨j.val + 1, Nat.lt_of_le_of_lt h k.isLt⟩ *
      observerStepMat (A j) (C j) (L k j)
  else if j = k then 1
  else 0
termination_by k.val - j.val

/-- Observer measurement response block `\hat{\Phi}^y_{k, j} = \hat{\Phi}^x_{k, j} L_{k, j}ᵀ`
in Eq. `(9)`. -/
def observerPhiY {N nq ny : ℕ}
    (A : Fin N → Matrix (Fin nq) (Fin nq) ℝ) (C : Fin N → Matrix (Fin ny) (Fin nq) ℝ)
    (L : Fin N → Fin N → Matrix (Fin ny) (Fin nq) ℝ) (k j : Fin N) :
    Matrix (Fin nq) (Fin ny) ℝ :=
  observerPhiX A C L k j * (L k j)ᵀ

/-- Base case `\hat{\Phi}^x_{k, k} = I` of Eq. `(9)`. -/
@[simp] lemma observerPhiX_self {N nq ny : ℕ}
    (A : Fin N → Matrix (Fin nq) (Fin nq) ℝ) (C : Fin N → Matrix (Fin ny) (Fin nq) ℝ)
    (L : Fin N → Fin N → Matrix (Fin ny) (Fin nq) ℝ) (k : Fin N) :
    observerPhiX A C L k k = 1 := by
  rw [observerPhiX]
  simp

/-- Associative prefix-scan product representation of `\hat{\Phi}^x_{k, j}` (`j ≤ k`):
`observerPhiX` equals the ordered matrix product of `observerStepMat` over `m ∈ [j, k)`. -/
def observerScanProd {N nq ny : ℕ}
    (A : Fin N → Matrix (Fin nq) (Fin nq) ℝ) (C : Fin N → Matrix (Fin ny) (Fin nq) ℝ)
    (L : Fin N → Fin N → Matrix (Fin ny) (Fin nq) ℝ) (k : Fin N) :
    ℕ → Matrix (Fin nq) (Fin nq) ℝ
  | 0 => 1
  | d + 1 =>
    if _ : d < k.val then
      observerScanProd A C L k d *
        observerStepMat (A ⟨k.val - 1 - d, by omega⟩) (C ⟨k.val - 1 - d, by omega⟩)
          (L k ⟨k.val - 1 - d, by omega⟩)
    else 1

/-- Equivalence between the recursive backward propagation `(9)` and the associative prefix
scan product `observerScanProd` for every `j ≤ k`. -/
theorem observerPhiX_eq_observerScanProd {N nq ny : ℕ}
    (A : Fin N → Matrix (Fin nq) (Fin nq) ℝ) (C : Fin N → Matrix (Fin ny) (Fin nq) ℝ)
    (L : Fin N → Fin N → Matrix (Fin ny) (Fin nq) ℝ) (k j : Fin N) (hjk : j.val ≤ k.val) :
    observerPhiX A C L k j = observerScanProd A C L k (k.val - j.val) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
  induction d generalizing j with
  | zero =>
    have hjeq : j = k := Fin.ext (by omega)
    subst hjeq
    simp [observerScanProd]
  | succ d ih =>
    have hlt : j.val < k.val := by omega
    rw [observerPhiX]
    simp only [hlt, ↓reduceDIte]
    have hsucc_le : j.val + 1 ≤ k.val := by omega
    rw [ih ⟨j.val + 1, Nat.lt_of_le_of_lt hlt k.isLt⟩ hsucc_le (by dsimp only; omega)]
    have hdiff : k.val - j.val = (k.val - (j.val + 1)) + 1 := by omega
    have hd_lt : k.val - (j.val + 1) < k.val := by omega
    rw [hdiff, observerScanProd]
    simp only [hd_lt, ↓reduceDIte]
    have hidx : (⟨k.val - 1 - (k.val - (j.val + 1)), by omega⟩ : Fin N) = j :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]

/-- Helper assembling a block matrix `(Fin N × m) × (Fin N × d)` from per-horizon blocks. -/
def stackBlockMat {N : ℕ} {m d : Type*} (B : Fin N → Fin N → Matrix m d ℝ) :
    Matrix (Fin N × m) (Fin N × d) ℝ :=
  Matrix.of fun (k, i) (j, r) ↦ B k j i r

/-- Evaluation formula for `stackBlockMat`. -/
@[simp] lemma stackBlockMat_apply {N : ℕ} {m d : Type*}
    (B : Fin N → Fin N → Matrix m d ℝ) (k j : Fin N) (i : m) (r : d) :
    stackBlockMat B (k, i) (j, r) = B k j i r := rfl

/-- Helper assembling a block-subdiagonal shifted input/measurement matrix `Z * diag(B_j)`. -/
def shiftedBlockDiagMat {N : ℕ} {m d : Type*} (B : Fin N → Matrix m d ℝ) :
    Matrix (Fin N × m) (Fin N × d) ℝ :=
  Matrix.of fun (k, i) (j, r) ↦ if k.val = j.val + 1 then B j i r else 0

/-- Evaluation formula for `shiftedBlockDiagMat`. -/
@[simp] lemma shiftedBlockDiagMat_apply {N : ℕ} {m d : Type*}
    (B : Fin N → Matrix m d ℝ) (k j : Fin N) (i : m) (r : d) :
    shiftedBlockDiagMat B (k, i) (j, r) = if k.val = j.val + 1 then B j i r else 0 := rfl

/-- Non-degenerate coupled witness (`N = 2, nq = 2, nu = 1, ny = 1`) instantiating the
output-feedback SLS assembly (`assemblePhiXW`, `assemblePhiUW`, `assemblePhiXE`, `assemblePhiUE`),
`SlsPhiFeasible`, and the tightened safety and tube conditions `(7d)`–`(7e)`. -/
theorem exists_coupled_ofSls_fin_two_witness :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (C : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ)
      (Kbar : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ)
      (L : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ)
      (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (z : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → Fin 1 → ℝ)
      (con : AffineSafeConstraint 2 1)
      (τx : Fin 2 → Fin 2 → ℝ) (τu : Fin 2 → Fin 1 → ℝ),
      A 0 ≠ 0 ∧ B 0 ≠ 0 ∧ C 0 ≠ 0 ∧ C 1 ≠ 0 ∧ Kbar 1 0 ≠ 0 ∧ L 1 1 ≠ 0 ∧
      SlsPhiFeasible (slsStateMatrix A)
        (shiftedBlockDiagMat B)
        (shiftedBlockDiagMat C)
        (assemblePhiXW (slsStateMatrix A)
          (stackBlockMat (fun k j ↦ if k = j then 1 else
            if k = 1 ∧ j = 0 then !![1 / 2, 0; 0, 1 / 2] else 0))
          (stackBlockMat (observerPhiX A C L)))
        (assemblePhiXE (slsStateMatrix A)
          (stackBlockMat (fun k j ↦ if k = j then 1 else
            if k = 1 ∧ j = 0 then !![1 / 2, 0; 0, 1 / 2] else 0))
          (stackBlockMat (observerPhiY A C L)))
        (assemblePhiUW (slsStateMatrix A)
          (stackBlockMat Kbar)
          (stackBlockMat (observerPhiX A C L)))
        (assemblePhiUE (slsStateMatrix A)
          (stackBlockMat Kbar)
          (stackBlockMat (observerPhiY A C L))) ∧
      (∀ k : Fin 2,
        ofOptimization_tightening1
          (assemblePhiXW (slsStateMatrix A)
            (stackBlockMat (fun k j ↦ if k = j then 1 else
              if k = 1 ∧ j = 0 then !![1 / 2, 0; 0, 1 / 2] else 0))
            (stackBlockMat (observerPhiX A C L)))
          (assemblePhiUW (slsStateMatrix A)
            (stackBlockMat Kbar)
            (stackBlockMat (observerPhiX A C L)))
          (assemblePhiXE (slsStateMatrix A)
            (stackBlockMat (fun k j ↦ if k = j then 1 else
              if k = 1 ∧ j = 0 then !![1 / 2, 0; 0, 1 / 2] else 0))
            (stackBlockMat (observerPhiY A C L)))
          (assemblePhiUE (slsStateMatrix A)
            (stackBlockMat Kbar)
            (stackBlockMat (observerPhiY A C L)))
          E F z v con k) ∧
      (∀ k : Fin 2,
        ofOptimization_tightening2
          (assemblePhiXW (slsStateMatrix A)
            (stackBlockMat (fun k j ↦ if k = j then 1 else
              if k = 1 ∧ j = 0 then !![1 / 2, 0; 0, 1 / 2] else 0))
            (stackBlockMat (observerPhiX A C L)))
          (assemblePhiUW (slsStateMatrix A)
            (stackBlockMat Kbar)
            (stackBlockMat (observerPhiX A C L)))
          (assemblePhiXE (slsStateMatrix A)
            (stackBlockMat (fun k j ↦ if k = j then 1 else
              if k = 1 ∧ j = 0 then !![1 / 2, 0; 0, 1 / 2] else 0))
            (stackBlockMat (observerPhiY A C L)))
          (assemblePhiUE (slsStateMatrix A)
            (stackBlockMat Kbar)
            (stackBlockMat (observerPhiY A C L)))
          E F τx τu k) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![1; 0]
  let C : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ !![1, 0]
  let Kbar : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun k j ↦ if k = 1 ∧ j = 0 then !![-(1 / 4 : ℝ), 0] else 0
  let L : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun k _ ↦ if k = 1 then !![1 / 2, 0] else 0
  let ΦbarXBlocks : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k j ↦ if k = j then 1 else if k = 1 ∧ j = 0 then !![1 / 2, 0; 0, 1 / 2] else 0
  let E : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1 / 10]
  let z : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let v : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let con : AffineSafeConstraint 2 1 := ⟨![1, 0], ![1], -1⟩
  let τx : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let τu : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hPhiX10 : observerPhiX A C L 1 0 = !![1, 0; 0, 1 / 2] := by
    rw [observerPhiX.eq_def]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_lt_one, ↓reduceDIte, Nat.zero_add]
    have h11 : observerPhiX A C L 1 ⟨1, by decide⟩ = 1 := observerPhiX_self A C L 1
    rw [h11, one_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [observerStepMat, Matrix.mul_apply, A, C, L]; norm_num
  have hY10 : observerPhiY A C L 1 0 = !![1 / 2; 0] := by
    rw [observerPhiY, hPhiX10]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, L]
  have hY00 : observerPhiY A C L 0 0 = 0 := by
    ext i j; simp [observerPhiY, L]
  have hbar :
      slsStateMatrix A * stackBlockMat ΦbarXBlocks -
        shiftedBlockDiagMat B * stackBlockMat Kbar = 1 := by
    ext ⟨k, i⟩ ⟨j, r⟩
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      slsStateMatrix_def, blockDownshift_apply, blockDiagMat_apply, Matrix.one_apply,
      shiftedBlockDiagMat_apply, stackBlockMat_apply, Prod.mk.injEq]
    fin_cases k <;> fin_cases j <;> fin_cases i <;> fin_cases r <;>
      simp [ΦbarXBlocks, A, B, Kbar]
  have h01 : observerPhiX A C L 0 1 = 0 := by
    rw [observerPhiX]; simp
  have h00_id : observerPhiX A C L ⟨0, by decide⟩ 0 = 1 := observerPhiX_self A C L 0
  have h11_id : observerPhiX A C L ⟨1, by decide⟩ 1 = 1 := observerPhiX_self A C L 1
  have h01' : observerPhiX A C L ⟨0, by decide⟩ 1 = 0 := h01
  have hPhiX10' : observerPhiX A C L ⟨1, by decide⟩ 0 = !![1, 0; 0, 1 / 2] := hPhiX10
  have hhat :
      stackBlockMat (observerPhiX A C L) * slsStateMatrix A -
        stackBlockMat (observerPhiY A C L) * shiftedBlockDiagMat C = 1 := by
    ext ⟨k, i⟩ ⟨j, r⟩
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      slsStateMatrix_def, blockDownshift_apply, blockDiagMat_apply, Matrix.one_apply,
      shiftedBlockDiagMat_apply, stackBlockMat_apply, Prod.mk.injEq]
    fin_cases k <;> fin_cases j <;> fin_cases i <;> fin_cases r <;>
      (simp only [h00_id, h11_id, h01', hPhiX10'];
        norm_num [Matrix.one_apply, observerPhiY, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, A, C, L])
  have hXW10 :
      blockAt (assemblePhiXW (slsStateMatrix A) (stackBlockMat ΦbarXBlocks)
        (stackBlockMat (observerPhiX A C L))) ⟨1, by decide⟩ 0 * E 0 =
        !![1 / 20, 0; 0, 1 / 20] := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, blockAt_apply, assemblePhiXW_def,
      Matrix.add_apply, Matrix.sub_apply, Fintype.sum_prod_type, slsStateMatrix_def,
      blockDownshift_apply, blockDiagMat_apply, stackBlockMat_apply, Matrix.one_apply,
      Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> norm_num [ΦbarXBlocks, A, E]
  have hXE10 :
      blockAt (assemblePhiXE (slsStateMatrix A) (stackBlockMat ΦbarXBlocks)
        (stackBlockMat (observerPhiY A C L))) ⟨1, by decide⟩ 0 * F 0 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, blockAt_apply,
      assemblePhiXE_def, Matrix.sub_apply, Fintype.sum_prod_type, slsStateMatrix_def,
      blockDownshift_apply, blockDiagMat_apply, stackBlockMat_apply, Matrix.one_apply,
      Prod.mk.injEq, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;>
      simp [ΦbarXBlocks, A, F]
  have hUW10 :
      blockAt (assemblePhiUW (slsStateMatrix A) (stackBlockMat Kbar)
        (stackBlockMat (observerPhiX A C L))) ⟨1, by decide⟩ 0 * E 0 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, blockAt_apply, assemblePhiUW_def,
      Matrix.sub_apply, Fintype.sum_prod_type, slsStateMatrix_def, blockDownshift_apply,
      blockDiagMat_apply, stackBlockMat_apply, Matrix.one_apply, Prod.mk.injEq,
      Matrix.zero_apply]
    fin_cases i; fin_cases j <;>
      simp [A, E, Kbar]
  have hUE10 :
      blockAt (assemblePhiUE (slsStateMatrix A) (stackBlockMat Kbar)
        (stackBlockMat (observerPhiY A C L))) ⟨1, by decide⟩ 0 * F 0 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, blockAt_apply,
      assemblePhiUE_def, Matrix.neg_apply, Fintype.sum_prod_type, slsStateMatrix_def,
      stackBlockMat_apply, Matrix.zero_apply]
    fin_cases i; fin_cases j;
      simp [observerPhiY, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.of_apply, A, F, Kbar, L]
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hIio1 : Finset.Iio (⟨1, by decide⟩ : Fin 2) = {0} := by decide
  refine ⟨A, B, C, Kbar, L, E, F, z, v, con, τx, τu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [A] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [B] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [C] at h0
  · intro h; have h0 := congrFun (congrFun h 1) 0; norm_num [C] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [Kbar] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [L] at h0
  · exact slsPhiFeasible_assemble hbar hhat
  · intro k
    fin_cases k <;> dsimp only
    · simp [ofOptimization_tightening1, hIio0, z, v, con]
    · simp only [ofOptimization_tightening1, z, v, con]
      rw [hIio1, Finset.sum_singleton, hXW10, hXE10, hUW10, hUE10]
      have hw_le : rowTwoNorm
          (jointRowDot (![1, 0] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)
            !![1 / 20, 0; 0, 1 / 20] (0 : Matrix (Fin 1) (Fin 2) ℝ)) 0 ≤ 1 := by
        rw [rowTwoNorm_def]; refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        simp [jointRowDot, Fin.sum_univ_two]; norm_num
      have he_le : rowTwoNorm
          (jointRowDot (![1, 0] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)
            (0 : Matrix (Fin 2) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 ≤ 0 := by
        simp [jointRowDot, rowTwoNorm_def]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, mul_zero, add_zero, neg_neg]
      linarith
  · intro k
    fin_cases k <;> dsimp only
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp [hIio0, τx, τu]
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [τx]
        rw [hIio1, Finset.sum_singleton, hXW10, hXE10]
        have hx1 : rowTwoNorm (!![1 / 20, 0; 0, 1 / 20] : Matrix (Fin 2) (Fin 2) ℝ) i ≤ 1 := by
          rw [rowTwoNorm_def]; refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
          fin_cases i <;> (simp [Fin.sum_univ_two]; norm_num)
        have hx2 : rowTwoNorm (0 : Matrix (Fin 2) (Fin 1) ℝ) i ≤ 0 := by
          simp [rowTwoNorm_def]
        linarith
      · simp only [τu]
        rw [hIio1, Finset.sum_singleton, hUW10, hUE10]
        simp [rowTwoNorm_def]

end ParallelScan

end

end Papers.arxiv_2606_14188
