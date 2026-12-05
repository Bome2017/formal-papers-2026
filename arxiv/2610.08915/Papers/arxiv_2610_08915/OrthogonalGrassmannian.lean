module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswini Bala, Sachin Jain, Deep Mazumdar,
   "Cosmological Correlators from Generating Potentials and Projective Geometry",
   arXiv:2610.08915 (v1), https://arxiv.org/abs/2610.08915. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

/-!
# Orthogonal Grassmannian Gauge and Three-Point Generating Potential

This file formalizes the orthogonal Grassmannian setup and the three-point generating potential
construction (together with the two-point potential analysis) from Bala–Jain–Mazumdar,
*Cosmological Correlators from Generating Potentials and Projective Geometry*
(`arXiv:2610.08915v1`).

## Main Contents

- **Orthogonal Grassmannian gauge**: `kinematicMetric`, `rightBranchGauge`, the orthogonality
  characterization `C * Q * Cᵀ = 0 ↔ cᵀ = -c ↔ c ∈ skewAdjoint`,
  `neg_transpose_of_mem_skewAdjoint`, barred minor normalization, and explicit nonzero
  skew-symmetric witnesses in `n = 2`, `n = 3`, and `n = 4`.
- **Three-point generating potential**: `threePointKMatrix`, `threePointK`, `threePointPhi`,
  the normalized directional operator `threePointDeriv`, its iterated formula
  `(threePointDeriv^[s] threePointPhi) p = (s - 1)! * (threePointK p)⁻¹ ^ s`, the stripped and
  helicity-dressed correlators (`threePointStripped`, `threePointCorrelator`), and the canonical
  3-form identity `threePointOmega p = exp (threePointPhi p) • (dc₁₂ ∧ dc₂₃ ∧ dc₃₁)`.
- **Two-point potential and erratum**: `twoPointKMatrix`, `twoPointPhi`, `twoPointDeriv`,
  `twoPointOmega`, the exact iterated derivative `(2 : ℝ) ^ (s - 1) * (s - 1)! * x⁻¹ ^ (2 * s)`,
  the explicit counterexample at `s = 2, x = 1` to the missing `2 ^ (s - 1)` normalization factor,
  and the sharp repaired normalization `twoPointStripped` and `twoPointCorrelator`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2610_08915

open scoped Matrix

/-! ### Orthogonal Grassmannian Gauge -/

/-- The split-signature kinematic metric `Q = [[0, 1], [1, 0]]` on `Fin n ⊕ Fin n`. -/
noncomputable def kinematicMetric (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 1 0

/-- Definition of `kinematicMetric`. -/
theorem kinematicMetric_def :
    kinematicMetric = fun n ↦ Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 1 0 := by
  funext n; exact kinematicMetric.eq_def n

/-- Top-left block entry of `kinematicMetric`. -/
@[simp]
theorem kinematicMetric_apply_inl_inl (n : ℕ) (i j : Fin n) :
    kinematicMetric n (Sum.inl i) (Sum.inl j) = 0 := by rw [kinematicMetric_def]; simp

/-- Top-right block entry of `kinematicMetric`. -/
@[simp]
theorem kinematicMetric_apply_inl_inr (n : ℕ) (i j : Fin n) :
    kinematicMetric n (Sum.inl i) (Sum.inr j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [kinematicMetric_def]; simp

/-- Bottom-left block entry of `kinematicMetric`. -/
@[simp]
theorem kinematicMetric_apply_inr_inl (n : ℕ) (i j : Fin n) :
    kinematicMetric n (Sum.inr i) (Sum.inl j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [kinematicMetric_def]; simp

/-- Bottom-right block entry of `kinematicMetric`. -/
@[simp]
theorem kinematicMetric_apply_inr_inr (n : ℕ) (i j : Fin n) :
    kinematicMetric n (Sum.inr i) (Sum.inr j) = 0 := by rw [kinematicMetric_def]; simp

/-- The right-branch gauge matrix `C_n = (1_{n×n} | -c_{n×n})`. -/
noncomputable def rightBranchGauge {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromCols 1 (-c)

/-- Definition of `rightBranchGauge`. -/
theorem rightBranchGauge_def (n : ℕ) :
    (rightBranchGauge (n := n)) = fun c ↦ Matrix.fromCols 1 (-c) := by
  funext c; exact rightBranchGauge.eq_def c

/-- Left (barred) block entry of `rightBranchGauge`. -/
@[simp]
theorem rightBranchGauge_apply_inl {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rightBranchGauge c i (Sum.inl j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [rightBranchGauge.eq_def]; simp

/-- Right (unbarred) block entry of `rightBranchGauge`. -/
@[simp]
theorem rightBranchGauge_apply_inr {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rightBranchGauge c i (Sum.inr j) = -c i j := by
  rw [rightBranchGauge.eq_def]; simp

/-- Orthogonality pairing `C * Q * Cᵀ` in the right-branch gauge evaluates to `-(c + cᵀ)`. -/
theorem rightBranchGauge_mul_metric_mul_transpose {n : ℕ}
    (c : Matrix (Fin n) (Fin n) ℝ) :
    rightBranchGauge c * kinematicMetric n * (rightBranchGauge c)ᵀ = -(c + cᵀ) := by
  rw [rightBranchGauge.eq_def, kinematicMetric.eq_def, Matrix.transpose_fromCols,
    Matrix.transpose_one, Matrix.transpose_neg, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp; abel

/-- A real square matrix belongs to `skewAdjoint` iff its transpose equals its negation. -/
theorem mem_skewAdjoint_iff_transpose_eq_neg {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    c ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) ↔ cᵀ = -c := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
  have hct : cᴴ = cᵀ := by ext i j; simp
  rw [hct]

/-- The right-branch gauge matrix lies on `OGr(n, 2n)` iff `cᵀ = -c`. -/
theorem rightBranchGauge_orthogonal_iff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    rightBranchGauge c * kinematicMetric n * (rightBranchGauge c)ᵀ = 0 ↔ cᵀ = -c := by
  rw [rightBranchGauge_mul_metric_mul_transpose, neg_eq_zero, add_eq_zero_iff_eq_neg']

/-- The right-branch gauge matrix lies on `OGr(n, 2n)` iff `c ∈ skewAdjoint`. -/
theorem rightBranchGauge_orthogonal_iff_mem_skewAdjoint {n : ℕ}
    (c : Matrix (Fin n) (Fin n) ℝ) :
    rightBranchGauge c * kinematicMetric n * (rightBranchGauge c)ᵀ = 0 ↔
      c ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) := by
  rw [rightBranchGauge_orthogonal_iff, mem_skewAdjoint_iff_transpose_eq_neg]

/-- Any `c ∈ skewAdjoint` yields an orthogonal right-branch gauge matrix. -/
theorem rightBranchGauge_orthogonal_of_mem_skewAdjoint {n : ℕ}
    {c : Matrix (Fin n) (Fin n) ℝ} (hc : c ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    rightBranchGauge c * kinematicMetric n * (rightBranchGauge c)ᵀ = 0 :=
  (rightBranchGauge_orthogonal_iff_mem_skewAdjoint c).mpr hc

/-- Negated skew-adjoint matrices satisfy `(-c)ᵀ = c`. -/
theorem neg_transpose_of_mem_skewAdjoint {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : c ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) : (-c)ᵀ = c := by
  rw [Matrix.transpose_neg, (mem_skewAdjoint_iff_transpose_eq_neg c).mp hc, neg_neg]

/-- For `c ∈ skewAdjoint`, `(rightBranchGauge c)ᵀ = Matrix.fromRows 1 c`. -/
theorem rightBranchGauge_transpose_of_mem_skewAdjoint {n : ℕ}
    {c : Matrix (Fin n) (Fin n) ℝ} (hc : c ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (rightBranchGauge c)ᵀ = Matrix.fromRows 1 c := by
  rw [rightBranchGauge.eq_def, Matrix.transpose_fromCols, Matrix.transpose_one,
    neg_transpose_of_mem_skewAdjoint hc]

/-- Skew-symmetric real matrices have zero diagonal entries. -/
private lemma skew_diag_zero {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} (hc : cᵀ = -c)
    (i : Fin n) : c i i = 0 := by
  have h := congr_fun (congr_fun hc i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith

/-- Skew-symmetric real matrices satisfy `c j i = -c i j`. -/
private lemma skew_entry {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} (hc : cᵀ = -c)
    (i j : Fin n) : c j i = -c i j := by
  have h := congr_fun (congr_fun hc i) j
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h

/-- The `n × n` minor of an `n × 2n` matrix on the ordered column tuple `cols`. -/
noncomputable def minor {n : ℕ} (C : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ)
    (cols : Fin n → Fin n ⊕ Fin n) : ℝ :=
  (C.submatrix id cols).det

/-- Definition of `minor`. -/
theorem minor_def (n : ℕ) :
    (minor (n := n)) = fun C cols ↦ (C.submatrix id cols).det := by
  funext C cols; exact minor.eq_def C cols

/-- Evaluation formula for `minor`. -/
theorem minor_apply {n : ℕ} (C : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ)
    (cols : Fin n → Fin n ⊕ Fin n) : minor C cols = (C.submatrix id cols).det :=
  minor.eq_def C cols

/-- The barred minor `(bar 1 ... bar n)` equals `1` in the right-branch gauge. -/
@[simp]
theorem rightBranchGauge_barred_minor {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    minor (rightBranchGauge c) Sum.inl = 1 := by
  have hsub : (rightBranchGauge c).submatrix id Sum.inl = 1 := by ext i j; simp
  rw [minor_apply, hsub, Matrix.det_one]

/-- Non-vacuity witness: a nonzero skew-symmetric `2 × 2` matrix with `0 < c 0 1`. -/
theorem nonvacuity_ogr_two :
    ∃ c : Matrix (Fin 2) (Fin 2) ℝ,
      c ≠ 0 ∧ c ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ∧
        rightBranchGauge c * kinematicMetric 2 * (rightBranchGauge c)ᵀ = 0 ∧ 0 < c 0 1 := by
  refine ⟨!![0, 1; -1, 0], ?_, ?_, ?_, by norm_num⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; norm_num at h01
  · rw [mem_skewAdjoint_iff_transpose_eq_neg]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · rw [rightBranchGauge_orthogonal_iff]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Non-vacuity witness: a nonzero skew-symmetric `3 × 3` matrix with positive upper
off-diagonal entries `(c 0 1, c 1 2, c 2 0)` satisfying `C * Q * Cᵀ = 0`. -/
theorem nonvacuity_ogr_three :
    ∃ c : Matrix (Fin 3) (Fin 3) ℝ,
      c ≠ 0 ∧ c ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) ∧
        rightBranchGauge c * kinematicMetric 3 * (rightBranchGauge c)ᵀ = 0 ∧
          0 < c 0 1 ∧ 0 < c 1 2 ∧ 0 < c 2 0 := by
  refine ⟨!![0, 1, -1; -1, 0, 1; 1, -1, 0], ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; norm_num at h01
  · rw [mem_skewAdjoint_iff_transpose_eq_neg]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · rw [rightBranchGauge_orthogonal_iff]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Non-vacuity witness: a nonzero skew-symmetric `4 × 4` matrix satisfying `C * Q * Cᵀ = 0`. -/
theorem nonvacuity_ogr_four :
    ∃ c : Matrix (Fin 4) (Fin 4) ℝ,
      c ≠ 0 ∧ c ∈ skewAdjoint (Matrix (Fin 4) (Fin 4) ℝ) ∧
        rightBranchGauge c * kinematicMetric 4 * (rightBranchGauge c)ᵀ = 0 := by
  refine ⟨!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0], ?_, ?_, ?_⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; norm_num at h01
  · rw [mem_skewAdjoint_iff_transpose_eq_neg]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · rw [rightBranchGauge_orthogonal_iff]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-! ### Three-Point Generating Potential -/

/-- Barred column index `bar(i)` in `Fin 3 ⊕ Fin 3`. -/
def barCol (i : Fin 3) : Fin 3 ⊕ Fin 3 := Sum.inl i

/-- Definition of `barCol`. -/
theorem barCol_def : barCol = Sum.inl := by funext i; exact barCol.eq_def i

/-- Evaluation of `barCol`. -/
@[simp]
theorem barCol_apply (i : Fin 3) : barCol i = Sum.inl i := barCol.eq_def i

/-- Unbarred column index `i` in `Fin 3 ⊕ Fin 3`. -/
def unbarCol (i : Fin 3) : Fin 3 ⊕ Fin 3 := Sum.inr i

/-- Definition of `unbarCol`. -/
theorem unbarCol_def : unbarCol = Sum.inr := by funext i; exact unbarCol.eq_def i

/-- Evaluation of `unbarCol`. -/
@[simp]
theorem unbarCol_apply (i : Fin 3) : unbarCol i = Sum.inr i := unbarCol.eq_def i

/-- The little-group-neutral kinematic factor `K_3 = (1 bar 1 2)(bar 2 3 bar 3)` in the
right-branch gauge. -/
noncomputable def threePointKMatrix (c : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  minor (rightBranchGauge c) ![unbarCol 0, barCol 0, unbarCol 1] *
    minor (rightBranchGauge c) ![barCol 1, unbarCol 2, barCol 2]

/-- Definition of `threePointKMatrix`. -/
theorem threePointKMatrix_def :
    threePointKMatrix = fun c ↦
      minor (rightBranchGauge c) ![unbarCol 0, barCol 0, unbarCol 1] *
        minor (rightBranchGauge c) ![barCol 1, unbarCol 2, barCol 2] := by
  funext c; exact threePointKMatrix.eq_def c

/-- Evaluation formula for `threePointKMatrix`. -/
theorem threePointKMatrix_apply (c : Matrix (Fin 3) (Fin 3) ℝ) :
    threePointKMatrix c =
      minor (rightBranchGauge c) ![unbarCol 0, barCol 0, unbarCol 1] *
        minor (rightBranchGauge c) ![barCol 1, unbarCol 2, barCol 2] :=
  threePointKMatrix.eq_def c

/-- For skew-symmetric `c`, `K_3 = c_{12} c_{23} c_{31}`. -/
theorem threePointKMatrix_eq_of_skew {c : Matrix (Fin 3) (Fin 3) ℝ} (hc : cᵀ = -c) :
    threePointKMatrix c = c 0 1 * c 1 2 * c 2 0 := by
  rw [threePointKMatrix_apply, minor_apply, minor_apply, Matrix.det_fin_three,
    Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, barCol_apply, unbarCol_apply,
    rightBranchGauge_apply_inl, rightBranchGauge_apply_inr, Matrix.one_apply]
  rw [skew_diag_zero hc 0, skew_diag_zero hc 1, skew_diag_zero hc 2,
    skew_entry hc 0 1, skew_entry hc 1 2, skew_entry hc 2 0]
  norm_num

/-- For `c ∈ skewAdjoint`, `K_3 = c_{12} c_{23} c_{31}`. -/
theorem threePointKMatrix_eq_of_mem_skewAdjoint {c : Matrix (Fin 3) (Fin 3) ℝ}
    (hc : c ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ)) :
    threePointKMatrix c = c 0 1 * c 1 2 * c 2 0 :=
  threePointKMatrix_eq_of_skew ((mem_skewAdjoint_iff_transpose_eq_neg c).mp hc)

/-- In the right-branch gauge, the all-plus helicity minor `(bar 1 bar 2 bar 3)` equals `1`. -/
theorem threePointHelicityMinor_gauge (c : Matrix (Fin 3) (Fin 3) ℝ) :
    minor (rightBranchGauge c) ![barCol 0, barCol 1, barCol 2] = 1 := by
  have hcols : ![barCol 0, barCol 1, barCol 2] = Sum.inl := by ext i; fin_cases i <;> rfl
  rw [hcols, rightBranchGauge_barred_minor]

/-- The three-point kinematic product `K_3(p) = p_0 * p_1 * p_2` on `(c_{12}, c_{23}, c_{31})`. -/
def threePointK (p : Fin 3 → ℝ) : ℝ := p 0 * p 1 * p 2

/-- Definition of `threePointK`. -/
theorem threePointK_def : threePointK = fun p ↦ p 0 * p 1 * p 2 := by
  funext p; exact threePointK.eq_def p

/-- Evaluation formula for `threePointK`. -/
@[simp]
theorem threePointK_apply (p : Fin 3 → ℝ) : threePointK p = p 0 * p 1 * p 2 :=
  threePointK.eq_def p

/-- Bridge identifying `threePointKMatrix c` with `threePointK ![c 0 1, c 1 2, c 2 0]` for
skew-symmetric `c`. -/
theorem threePointKMatrix_eq_threePointK {c : Matrix (Fin 3) (Fin 3) ℝ} (hc : cᵀ = -c) :
    threePointKMatrix c = threePointK ![c 0 1, c 1 2, c 2 0] := by
  rw [threePointKMatrix_eq_of_skew hc, threePointK_apply]; simp

/-- The three-point scalar generating potential `Phi_3 = -log(K_3)`. -/
noncomputable def threePointPhi (p : Fin 3 → ℝ) : ℝ := -Real.log (threePointK p)

/-- Definition of `threePointPhi`. -/
theorem threePointPhi_def : threePointPhi = fun p ↦ -Real.log (threePointK p) := by
  funext p; exact threePointPhi.eq_def p

/-- Evaluation formula for `threePointPhi`. -/
theorem threePointPhi_apply (p : Fin 3 → ℝ) : threePointPhi p = -Real.log (threePointK p) :=
  threePointPhi.eq_def p

/-- The normalized three-point directional derivative `D_3 = -(p_1 p_2)⁻¹ ∂_{p_0}`. -/
noncomputable def threePointDeriv (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  -(p 1 * p 2)⁻¹ * lineDeriv ℝ f p (Pi.single 0 1)

/-- Definition of `threePointDeriv`. -/
theorem threePointDeriv_def :
    threePointDeriv = fun f p ↦ -(p 1 * p 2)⁻¹ * lineDeriv ℝ f p (Pi.single 0 1) := by
  funext f p; exact threePointDeriv.eq_def f p

/-- Evaluation formula for `threePointDeriv`. -/
theorem threePointDeriv_apply (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    threePointDeriv f p = -(p 1 * p 2)⁻¹ * lineDeriv ℝ f p (Pi.single 0 1) :=
  threePointDeriv.eq_def f p

private lemma add_smul_single_zero_eval_zero (p : Fin 3 → ℝ) (t : ℝ) :
    (p + t • (Pi.single 0 1 : Fin 3 → ℝ)) 0 = p 0 + t := by simp

private lemma add_smul_single_zero_eval_one (p : Fin 3 → ℝ) (t : ℝ) :
    (p + t • (Pi.single 0 1 : Fin 3 → ℝ)) 1 = p 1 := by simp

private lemma add_smul_single_zero_eval_two (p : Fin 3 → ℝ) (t : ℝ) :
    (p + t • (Pi.single 0 1 : Fin 3 → ℝ)) 2 = p 2 := by simp

/-- Action of the normalized derivative on the kinematic product: `D_3 K_3 = -1`. -/
theorem threePointDeriv_K {p : Fin 3 → ℝ} (hp1 : p 1 ≠ 0) (hp2 : p 2 ≠ 0) :
    threePointDeriv threePointK p = -1 := by
  have hline : HasLineDerivAt ℝ threePointK (p 1 * p 2) p (Pi.single 0 1) := by
    rw [HasLineDerivAt]
    have hfun : (fun t : ℝ ↦ threePointK (p + t • (Pi.single 0 1 : Fin 3 → ℝ))) =
        fun t ↦ (p 0 + t) * (p 1 * p 2) := by
      ext t; simp [threePointK_apply, mul_assoc]
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (p 1 * p 2)
  rw [threePointDeriv_apply, hline.lineDeriv, neg_mul, inv_mul_cancel₀ (mul_ne_zero hp1 hp2)]

/-- Iterated normalized derivatives of `threePointPhi` on the positive orthant:
`(D_3^s Phi_3)(p) = (s - 1)! * K_3(p)⁻¹ ^ s` for `1 ≤ s`. -/
theorem threePointDeriv_iterate_phi {s : ℕ} (hs : 1 ≤ s) :
    ∀ {p : Fin 3 → ℝ}, 0 < p 0 → 0 < p 1 → 0 < p 2 →
      (threePointDeriv^[s] threePointPhi) p =
        ((s - 1).factorial : ℝ) * (threePointK p)⁻¹ ^ s := by
  induction s, hs using Nat.le_induction with
  | base =>
    intro p hp0 hp1 hp2
    simp only [Function.iterate_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul,
      pow_one]
    have hp0' : p 0 ≠ 0 := hp0.ne'
    have hp1' : p 1 ≠ 0 := hp1.ne'
    have hp2' : p 2 ≠ 0 := hp2.ne'
    have hk_ne : p 0 * p 1 * p 2 ≠ 0 := by positivity
    have hline : HasLineDerivAt ℝ threePointPhi (-(p 0)⁻¹) p (Pi.single 0 1) := by
      rw [HasLineDerivAt]
      have hfun : (fun t : ℝ ↦ threePointPhi (p + t • (Pi.single 0 1 : Fin 3 → ℝ))) =
          fun t ↦ -Real.log ((p 0 + t) * (p 1 * p 2)) := by
        ext t; simp [threePointPhi_apply, threePointK_apply, mul_assoc]
      rw [hfun]
      have hinner : HasDerivAt (fun t : ℝ ↦ (p 0 + t) * (p 1 * p 2)) (p 1 * p 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (p 1 * p 2)
      have hlog := (hinner.log (by simpa [mul_assoc] using hk_ne)).fun_neg
      have hdiv : -(p 1 * p 2 / ((p 0 + 0) * (p 1 * p 2))) = -(p 0)⁻¹ := by
        have hp12 : p 1 * p 2 ≠ 0 := mul_ne_zero hp1' hp2'
        simp only [add_zero]; field_simp [hp0', hp12]
      rwa [hdiv] at hlog
    rw [threePointDeriv_apply, hline.lineDeriv, threePointK_apply]
    field_simp [hp0', hp1', hp2']
  | succ k hk ih =>
    intro p hp0 hp1 hp2
    rw [Function.iterate_succ_apply', threePointDeriv_apply]
    have hev : (fun t : ℝ ↦ (threePointDeriv^[k] threePointPhi)
          (p + t • (Pi.single 0 1 : Fin 3 → ℝ))) =ᶠ[nhds (0 : ℝ)]
        fun t ↦ ((k - 1).factorial : ℝ) * (p 1 * p 2)⁻¹ ^ k * ((p 0 + t)⁻¹) ^ k := by
      have hpos : ∀ᶠ t : ℝ in nhds 0, 0 < p 0 + t :=
        (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by simpa using hp0))
      filter_upwards [hpos] with t ht
      rw [ih (by simpa using ht) (by simpa using hp1) (by simpa using hp2), threePointK_apply,
        add_smul_single_zero_eval_zero, add_smul_single_zero_eval_one,
        add_smul_single_zero_eval_two, mul_assoc, mul_inv, mul_pow]
      ring
    have hinv_pow : HasDerivAt (fun t : ℝ ↦ ((p 0 + t)⁻¹) ^ k)
        (-(k : ℝ) * (p 0)⁻¹ ^ (k + 1)) 0 := by
      have hpow := (((hasDerivAt_id (0 : ℝ)).const_add (p 0)).fun_inv
        (by simpa using hp0.ne')).fun_pow k
      have hsimp : (k : ℝ) * (p 0 + 0)⁻¹ ^ (k - 1) * (-1 / (p 0 + 0) ^ 2) =
          -(k : ℝ) * (p 0)⁻¹ ^ (k + 1) := by
        have hexp : k - 1 + 2 = k + 1 := by omega
        calc
          (k : ℝ) * (p 0 + 0)⁻¹ ^ (k - 1) * (-1 / (p 0 + 0) ^ 2)
              = -(k : ℝ) * ((p 0)⁻¹ ^ (k - 1) * (p 0)⁻¹ ^ 2) := by
                  simp only [add_zero, inv_pow]; ring
          _ = -(k : ℝ) * (p 0)⁻¹ ^ (k + 1) := by rw [← pow_add, hexp]
      simpa only [id_eq, hsimp] using hpow
    have hline : HasLineDerivAt ℝ (threePointDeriv^[k] threePointPhi)
        (((k - 1).factorial : ℝ) * (p 1 * p 2)⁻¹ ^ k * (-(k : ℝ) * (p 0)⁻¹ ^ (k + 1)))
        p (Pi.single 0 1) :=
      (hinv_pow.const_mul _).congr_of_eventuallyEq hev
    rw [hline.lineDeriv, threePointK_apply]
    have hfac : ((k - 1).factorial : ℝ) * (k : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast (mul_comm _ k ▸ Nat.mul_factorial_pred (by omega) :
        (k - 1).factorial * k = k.factorial)
    simp only [Nat.add_sub_cancel]
    calc
      -(p 1 * p 2)⁻¹ *
          (((k - 1).factorial : ℝ) * (p 1 * p 2)⁻¹ ^ k * (-(k : ℝ) * (p 0)⁻¹ ^ (k + 1)))
          = (((k - 1).factorial : ℝ) * (k : ℝ)) *
              ((p 0)⁻¹ ^ (k + 1) * ((p 1 * p 2)⁻¹ * (p 1 * p 2)⁻¹ ^ k)) := by ring
      _ = (k.factorial : ℝ) * (p 0 * p 1 * p 2)⁻¹ ^ (k + 1) := by
            rw [hfac, ← pow_succ', ← mul_pow]
            simp only [mul_inv_rev, mul_comm, mul_assoc]

/-- The helicity-stripped three-point correlator `f_3^(s) = (1 / (s - 1)!) * D_3^s Phi_3`. -/
noncomputable def threePointStripped (s : ℕ) (p : Fin 3 → ℝ) : ℝ :=
  (((s - 1).factorial : ℝ))⁻¹ * (threePointDeriv^[s] threePointPhi) p

/-- Definition of `threePointStripped`. -/
theorem threePointStripped_def :
    threePointStripped = fun s p ↦
      (((s - 1).factorial : ℝ))⁻¹ * (threePointDeriv^[s] threePointPhi) p := by
  funext s p; exact threePointStripped.eq_def s p

/-- Evaluation formula for `threePointStripped`. -/
theorem threePointStripped_apply (s : ℕ) (p : Fin 3 → ℝ) :
    threePointStripped s p =
      (((s - 1).factorial : ℝ))⁻¹ * (threePointDeriv^[s] threePointPhi) p :=
  threePointStripped.eq_def s p

/-- Closed form for the helicity-stripped three-point correlator: `f_3^(s) = K_3⁻¹ ^ s`. -/
theorem threePointStripped_eq {s : ℕ} {p : Fin 3 → ℝ} (hs : 1 ≤ s)
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp2 : 0 < p 2) :
    threePointStripped s p = (threePointK p)⁻¹ ^ s := by
  rw [threePointStripped_apply, threePointDeriv_iterate_phi hs hp0 hp1 hp2, ← mul_assoc]
  have hfac : ((s - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hfac, one_mul]

/-- The helicity-dressed equal-spin three-point correlator `F_3^(s) = H_3^s * f_3^(s)`. -/
noncomputable def threePointCorrelator (s : ℕ) (H3 : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  H3 ^ s * threePointStripped s p

/-- Definition of `threePointCorrelator`. -/
theorem threePointCorrelator_def :
    threePointCorrelator = fun s H3 p ↦ H3 ^ s * threePointStripped s p := by
  funext s H3 p; exact threePointCorrelator.eq_def s H3 p

/-- Evaluation formula for `threePointCorrelator`. -/
theorem threePointCorrelator_apply (s : ℕ) (H3 : ℝ) (p : Fin 3 → ℝ) :
    threePointCorrelator s H3 p = H3 ^ s * threePointStripped s p :=
  threePointCorrelator.eq_def s H3 p

/-- Closed form for `threePointCorrelator` on the positive orthant. -/
theorem threePointCorrelator_eq {s : ℕ} {H3 : ℝ} {p : Fin 3 → ℝ} (hs : 1 ≤ s)
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp2 : 0 < p 2) :
    threePointCorrelator s H3 p = H3 ^ s * (threePointK p)⁻¹ ^ s := by
  rw [threePointCorrelator_apply, threePointStripped_eq hs hp0 hp1 hp2]

/-- All-plus Yang–Mills three-point correlator `F_3^{YM,+++} = (H_3^{+++})^2 / K_3`. -/
theorem threePointYMAllPlus_eq {H3plus : ℝ} {p : Fin 3 → ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp2 : 0 < p 2) :
    threePointCorrelator 1 (H3plus ^ 2) p = H3plus ^ 2 / threePointK p := by
  rw [threePointCorrelator_eq le_rfl hp0 hp1 hp2, pow_one, pow_one, div_eq_mul_inv]

/-- All-plus Yang–Mills three-point correlator evaluated in the right-branch gauge. -/
theorem threePointYMAllPlus_gauge {c : Matrix (Fin 3) (Fin 3) ℝ} (hc : cᵀ = -c)
    (h01 : 0 < c 0 1) (h12 : 0 < c 1 2) (h20 : 0 < c 2 0) :
    threePointCorrelator 1
        ((minor (rightBranchGauge c) ![barCol 0, barCol 1, barCol 2]) ^ 2)
        ![c 0 1, c 1 2, c 2 0] =
      (threePointKMatrix c)⁻¹ := by
  rw [threePointHelicityMinor_gauge,
    threePointYMAllPlus_eq (by simpa using h01) (by simpa using h12) (by simpa using h20),
    threePointKMatrix_eq_threePointK hc, one_pow, one_div]

/-! ### Canonical 3-Form of the Positive Orthant -/

/-- The coordinate differential 1-form `d(p_i)` on `Fin 3 → ℝ`. -/
noncomputable def coordOneForm3 (i : Fin 3) (_ : Fin 3 → ℝ) :
    (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj i)

/-- Definition of `coordOneForm3`. -/
theorem coordOneForm3_def :
    coordOneForm3 = fun i _ ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj i) := by
  funext i p; exact coordOneForm3.eq_def i p

/-- Evaluation of `coordOneForm3` on a 1-tuple of tangent vectors. -/
@[simp]
theorem coordOneForm3_apply (i : Fin 3) (p : Fin 3 → ℝ) (v : Fin 1 → Fin 3 → ℝ) :
    coordOneForm3 i p v = v 0 i := by rw [coordOneForm3.eq_def]; rfl

/-- The logarithmic differential 1-form `d log(p_i) = (p_i)⁻¹ • d(p_i)`. -/
noncomputable def dlogCoord3 (i : Fin 3) (p : Fin 3 → ℝ) :
    (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  (p i)⁻¹ • coordOneForm3 i p

/-- Definition of `dlogCoord3`. -/
theorem dlogCoord3_def : dlogCoord3 = fun i p ↦ (p i)⁻¹ • coordOneForm3 i p := by
  funext i p; exact dlogCoord3.eq_def i p

/-- Evaluation of `dlogCoord3` on a 1-tuple of tangent vectors. -/
@[simp]
theorem dlogCoord3_apply (i : Fin 3) (p : Fin 3 → ℝ) (v : Fin 1 → Fin 3 → ℝ) :
    dlogCoord3 i p v = (p i)⁻¹ * v 0 i := by rw [dlogCoord3.eq_def]; simp [smul_eq_mul]

/-- For `0 < p i`, `dlogCoord3 i p` is the exterior derivative of the 0-form `log (q i)`. -/
theorem dlogCoord3_eq_extDeriv_log (i : Fin 3) {p : Fin 3 → ℝ} (hp : 0 < p i) :
    dlogCoord3 i p =
      extDeriv (fun q : Fin 3 → ℝ ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 3 → ℝ) (Fin 0) (Real.log (q i))) p := by
  rw [extDeriv_constOfIsEmpty]
  have hfderiv : fderiv ℝ (fun q : Fin 3 → ℝ ↦ Real.log (q i)) p =
      (p i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.log
      hp.ne').fderiv
  rw [hfderiv]; ext v; simp [smul_eq_mul]

/-- The canonical logarithmic 3-form `Omega_3 = d log c_{12} ∧ d log c_{23} ∧ d log c_{31}`. -/
noncomputable def threePointOmega (p : Fin 3 → ℝ) :
    (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ :=
  ((dlogCoord3 0 p).wedge (dlogCoord3 1 p)).wedge (dlogCoord3 2 p)

/-- Definition of `threePointOmega`. -/
theorem threePointOmega_def :
    threePointOmega = fun p ↦
      ((dlogCoord3 0 p).wedge (dlogCoord3 1 p)).wedge (dlogCoord3 2 p) := by
  funext p; exact threePointOmega.eq_def p

/-- Evaluation formula for `threePointOmega`. -/
theorem threePointOmega_apply (p : Fin 3 → ℝ) :
    threePointOmega p = ((dlogCoord3 0 p).wedge (dlogCoord3 1 p)).wedge (dlogCoord3 2 p) :=
  threePointOmega.eq_def p

/-- On the positive orthant, `Omega_3 = exp(Phi_3) • (dc_{12} ∧ dc_{23} ∧ dc_{31})`. -/
theorem threePointOmega_eq_exp_phi3 {p : Fin 3 → ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp2 : 0 < p 2) :
    threePointOmega p =
      Real.exp (threePointPhi p) •
        (((coordOneForm3 0 p).wedge (coordOneForm3 1 p)).wedge (coordOneForm3 2 p)) := by
  simp only [threePointOmega_apply, dlogCoord3.eq_def, ContinuousAlternatingMap.wedge_smul_left,
    ContinuousAlternatingMap.wedge_smul_right, smul_smul]
  rw [threePointPhi_apply, threePointK_apply, Real.exp_neg,
    Real.exp_log (by positivity : 0 < p 0 * p 1 * p 2)]
  congr 1
  have hp0' : p 0 ≠ 0 := hp0.ne'
  have hp1' : p 1 ≠ 0 := hp1.ne'
  have hp2' : p 2 ≠ 0 := hp2.ne'
  field_simp [hp0', hp1', hp2']

/-- The coordinate volume 3-form evaluates to `1` on the standard basis of `Fin 3 → ℝ`. -/
theorem coordOneForm3_wedge_basis (p : Fin 3 → ℝ) :
    (((coordOneForm3 0 p).wedge (coordOneForm3 1 p)).wedge (coordOneForm3 2 p))
      ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] = 1 := by
  have h1 : (((coordOneForm3 0 p).wedge (coordOneForm3 1 p)).wedge (coordOneForm3 2 p))
      ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] =
      ((((coordOneForm3 0 p).wedge (coordOneForm3 1 p)).wedge
        (coordOneForm3 2 p)).curryLeft (Pi.single 0 1))
        ![Pi.single 1 1, Pi.single 2 1] := rfl
  rw [h1, ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.curryLeft_pairedWedge]
  simp [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply_one_one,
    coordOneForm3_apply]

/-- On the positive orthant, `Omega_3` evaluates to `K_3(p)⁻¹` on the standard basis. -/
theorem threePointOmega_basis {p : Fin 3 → ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp2 : 0 < p 2) :
    threePointOmega p ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] = (threePointK p)⁻¹ := by
  rw [threePointOmega_eq_exp_phi3 hp0 hp1 hp2, ContinuousAlternatingMap.smul_apply,
    coordOneForm3_wedge_basis, smul_eq_mul, mul_one, threePointPhi_apply, Real.exp_neg,
    Real.exp_log (by rw [threePointK_apply]; positivity)]

/-! ### Two-Point Potential and Normalization Analysis -/

/-- The two-point kinematic minor `(bar 1 1)` in the right-branch gauge. -/
noncomputable def twoPointKMatrix (c : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  minor (rightBranchGauge c) ![Sum.inl 0, Sum.inr 0]

/-- Definition of `twoPointKMatrix`. -/
theorem twoPointKMatrix_def :
    twoPointKMatrix = fun c ↦ minor (rightBranchGauge c) ![Sum.inl 0, Sum.inr 0] := by
  funext c; exact twoPointKMatrix.eq_def c

/-- Evaluation formula for `twoPointKMatrix`. -/
theorem twoPointKMatrix_apply (c : Matrix (Fin 2) (Fin 2) ℝ) :
    twoPointKMatrix c = minor (rightBranchGauge c) ![Sum.inl 0, Sum.inr 0] :=
  twoPointKMatrix.eq_def c

/-- For skew-symmetric `c`, `(bar 1 1) = c 0 1`. -/
theorem twoPointKMatrix_eq_of_skew {c : Matrix (Fin 2) (Fin 2) ℝ} (hc : cᵀ = -c) :
    twoPointKMatrix c = c 0 1 := by
  rw [twoPointKMatrix_apply, minor_apply, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    rightBranchGauge_apply_inl, rightBranchGauge_apply_inr, Matrix.one_apply]
  rw [skew_entry hc 0 1]; norm_num

/-- Reversing the column order to `(1 bar 1)` yields `-c 0 1` for skew-symmetric `c`. -/
theorem twoPointKMatrix_swap_eq_of_skew {c : Matrix (Fin 2) (Fin 2) ℝ} (hc : cᵀ = -c) :
    minor (rightBranchGauge c) ![Sum.inr 0, Sum.inl 0] = -c 0 1 := by
  rw [minor_apply, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    rightBranchGauge_apply_inl, rightBranchGauge_apply_inr, Matrix.one_apply]
  rw [skew_entry hc 0 1]; norm_num

/-- In the two-point right-branch gauge, `(bar 1 bar 2) = 1`. -/
theorem twoPointHelicityMinor_gauge (c : Matrix (Fin 2) (Fin 2) ℝ) :
    minor (rightBranchGauge c) ![Sum.inl 0, Sum.inl 1] = 1 := by
  have hcols : ![Sum.inl 0, Sum.inl 1] = (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) := by
    ext i; fin_cases i <;> rfl
  rw [hcols, rightBranchGauge_barred_minor]

/-- The two-point scalar generating potential `Phi_2(x) = -log x`. -/
noncomputable def twoPointPhi (x : ℝ) : ℝ := -Real.log x

/-- Definition of `twoPointPhi`. -/
theorem twoPointPhi_def : twoPointPhi = fun x ↦ -Real.log x := by
  funext x; exact twoPointPhi.eq_def x

/-- Evaluation formula for `twoPointPhi`. -/
theorem twoPointPhi_apply (x : ℝ) : twoPointPhi x = -Real.log x := twoPointPhi.eq_def x

/-- The normalized two-point derivative operator `D_2 = -x⁻¹ ∂_x`. -/
noncomputable def twoPointDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ := -x⁻¹ * deriv f x

/-- Definition of `twoPointDeriv`. -/
theorem twoPointDeriv_def : twoPointDeriv = fun f x ↦ -x⁻¹ * deriv f x := by
  funext f x; exact twoPointDeriv.eq_def f x

/-- Evaluation formula for `twoPointDeriv`. -/
theorem twoPointDeriv_apply (f : ℝ → ℝ) (x : ℝ) : twoPointDeriv f x = -x⁻¹ * deriv f x :=
  twoPointDeriv.eq_def f x

/-- The canonical two-point 1-form `Omega_2 = exp(Phi_2) dx`. -/
noncomputable def twoPointOmega (x : ℝ) : ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  Real.exp (twoPointPhi x) •
    ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)

/-- Definition of `twoPointOmega`. -/
theorem twoPointOmega_def :
    twoPointOmega = fun x ↦ Real.exp (twoPointPhi x) •
      ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ) := by
  funext x; exact twoPointOmega.eq_def x

/-- Evaluation of `twoPointOmega` on a 1-tuple of tangent scalars. -/
@[simp]
theorem twoPointOmega_apply (x : ℝ) (v : Fin 1 → ℝ) :
    twoPointOmega x v = Real.exp (twoPointPhi x) * v 0 := by
  rw [twoPointOmega.eq_def]; simp [smul_eq_mul]

/-- For `0 < x`, `Omega_2` agrees with the logarithmic 1-form `d log x`. -/
theorem twoPointOmega_eq_dlog {x : ℝ} (hx : 0 < x) :
    twoPointOmega x =
      extDeriv (fun y : ℝ ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (Real.log y)) x := by
  rw [extDeriv_constOfIsEmpty]
  have hfderiv : fderiv ℝ Real.log x = x⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [Real.deriv_log]
  rw [hfderiv]; ext; simp [twoPointPhi_apply, Real.exp_neg, Real.exp_log hx, smul_eq_mul]

/-- Exact iterated normalized derivatives of `Phi_2` for `1 ≤ s` and `0 < x`:
`(D_2^s Phi_2)(x) = 2^(s - 1) * (s - 1)! * x⁻¹ ^ (2 * s)`. -/
theorem twoPointDeriv_iterate_phi {s : ℕ} (hs : 1 ≤ s) :
    ∀ {x : ℝ}, 0 < x →
      (twoPointDeriv^[s] twoPointPhi) x =
        (2 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ) * x⁻¹ ^ (2 * s) := by
  induction s, hs using Nat.le_induction with
  | base =>
    intro x hx
    simp only [Function.iterate_one, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, one_mul, twoPointDeriv_apply]
    have hd : deriv twoPointPhi x = -x⁻¹ :=
      (by simpa only [twoPointPhi_def] using (Real.hasDerivAt_log hx.ne').fun_neg :
        HasDerivAt twoPointPhi (-x⁻¹) x).deriv
    rw [hd]; ring
  | succ k hk ih =>
    intro x hx
    rw [Function.iterate_succ_apply', twoPointDeriv_apply]
    have hev : (twoPointDeriv^[k] twoPointPhi) =ᶠ[nhds x]
        fun y : ℝ ↦ (2 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * y⁻¹ ^ (2 * k) := by
      filter_upwards [eventually_gt_nhds hx] with y hy; exact ih hy
    have hinv_pow : HasDerivAt (fun y : ℝ ↦ y⁻¹ ^ (2 * k))
        (-(2 * (k : ℝ)) * x⁻¹ ^ (2 * k + 1)) x := by
      have hpow := ((hasDerivAt_id x).fun_inv hx.ne').fun_pow (2 * k)
      have hsimp : ((2 * k : ℕ) : ℝ) * x⁻¹ ^ (2 * k - 1) * (-1 / x ^ 2) =
          -(2 * (k : ℝ)) * x⁻¹ ^ (2 * k + 1) := by
        have hexp : 2 * k - 1 + 2 = 2 * k + 1 := by omega
        calc
          ((2 * k : ℕ) : ℝ) * x⁻¹ ^ (2 * k - 1) * (-1 / x ^ 2)
              = -(2 * (k : ℝ)) * (x⁻¹ ^ (2 * k - 1) * x⁻¹ ^ 2) := by
                  push_cast; simp only [inv_pow]; ring
          _ = -(2 * (k : ℝ)) * x⁻¹ ^ (2 * k + 1) := by rw [← pow_add, hexp]
      simpa only [id_eq, hsimp] using hpow
    have hderiv : HasDerivAt (twoPointDeriv^[k] twoPointPhi)
        ((2 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) *
          (-(2 * (k : ℝ)) * x⁻¹ ^ (2 * k + 1))) x :=
      (hinv_pow.const_mul _).congr_of_eventuallyEq hev
    rw [hderiv.deriv]
    have hfac : ((k - 1).factorial : ℝ) * (k : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast (mul_comm _ k ▸ Nat.mul_factorial_pred (by omega) :
        (k - 1).factorial * k = k.factorial)
    have htwo : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    simp only [Nat.add_sub_cancel]
    calc
      -x⁻¹ *
          ((2 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) *
            (-(2 * (k : ℝ)) * x⁻¹ ^ (2 * k + 1)))
          = ((2 : ℝ) ^ (k - 1) * 2) * (((k - 1).factorial : ℝ) * (k : ℝ)) *
              (x⁻¹ * x⁻¹ ^ (2 * k + 1)) := by ring
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * x⁻¹ ^ (2 * (k + 1)) := by
            rw [htwo, hfac, ← pow_succ']; ring_nf

/-- Explicit counterexample at `s = 2, x = 1` showing that omitting the `2^(s - 1)` factor in
the two-point normalization `K_2 / (s - 1)! * D_2^s Phi_2` yields `2 ≠ 1`. -/
theorem twoPoint_footnote_counterexample :
    (1 / ((2 - 1).factorial : ℝ)) * (twoPointDeriv^[2] twoPointPhi) 1 ≠
      (1⁻¹ : ℝ) ^ (2 * 2 - 1) := by
  have h2 := twoPointDeriv_iterate_phi (s := 2) (by decide) (x := (1 : ℝ)) one_pos
  norm_num at h2 ⊢; linarith

/-- Sharp repaired stripped two-point correlator
`f_2^(s) = x / (2^(s - 1) * (s - 1)!) * D_2^s Phi_2`. -/
noncomputable def twoPointStripped (s : ℕ) (x : ℝ) : ℝ :=
  x / ((2 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ)) * (twoPointDeriv^[s] twoPointPhi) x

/-- Definition of `twoPointStripped`. -/
theorem twoPointStripped_def :
    twoPointStripped = fun s x ↦
      x / ((2 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ)) * (twoPointDeriv^[s] twoPointPhi) x := by
  funext s x; exact twoPointStripped.eq_def s x

/-- Evaluation formula for `twoPointStripped`. -/
theorem twoPointStripped_apply (s : ℕ) (x : ℝ) :
    twoPointStripped s x =
      x / ((2 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ)) * (twoPointDeriv^[s] twoPointPhi) x :=
  twoPointStripped.eq_def s x

/-- With the repaired `2^(s - 1)` normalization, `f_2^(s) = (x⁻¹)^(2 * s - 1)` for all
`1 ≤ s` and `0 < x`. -/
theorem twoPointStripped_eq {s : ℕ} {x : ℝ} (hs : 1 ≤ s) (hx : 0 < x) :
    twoPointStripped s x = (x⁻¹) ^ (2 * s - 1) := by
  rw [twoPointStripped_apply, twoPointDeriv_iterate_phi hs hx]
  have hnorm : (2 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ) ≠ 0 := by positivity
  have hx' : x ≠ 0 := hx.ne'
  have hpow : x * x⁻¹ ^ (2 * s) = x⁻¹ ^ (2 * s - 1) := by
    have hexp : 2 * s - 1 + 1 = 2 * s := by omega
    conv_lhs => rw [← hexp, pow_succ', ← mul_assoc, mul_inv_cancel₀ hx', one_mul]
  calc
    x / ((2 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ)) *
        ((2 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ) * x⁻¹ ^ (2 * s))
        = x * x⁻¹ ^ (2 * s) := by field_simp [hnorm]
    _ = x⁻¹ ^ (2 * s - 1) := hpow

/-- The all-plus spin-`s` two-point correlator `F_2^{++} = H_2^(2s) * f_2^(s)`. -/
noncomputable def twoPointCorrelator (s : ℕ) (H2 x : ℝ) : ℝ :=
  H2 ^ (2 * s) * twoPointStripped s x

/-- Definition of `twoPointCorrelator`. -/
theorem twoPointCorrelator_def :
    twoPointCorrelator = fun s H2 x ↦ H2 ^ (2 * s) * twoPointStripped s x := by
  funext s H2 x; exact twoPointCorrelator.eq_def s H2 x

/-- Evaluation formula for `twoPointCorrelator`. -/
theorem twoPointCorrelator_apply (s : ℕ) (H2 x : ℝ) :
    twoPointCorrelator s H2 x = H2 ^ (2 * s) * twoPointStripped s x :=
  twoPointCorrelator.eq_def s H2 x

/-- Closed form `F_2^{++} = (bar 1 bar 2)^{2s} / K_2^{2s - 1}` for `1 ≤ s` and `0 < x`. -/
theorem twoPointCorrelator_eq {s : ℕ} {H2 x : ℝ} (hs : 1 ≤ s) (hx : 0 < x) :
    twoPointCorrelator s H2 x = H2 ^ (2 * s) / x ^ (2 * s - 1) := by
  rw [twoPointCorrelator_apply, twoPointStripped_eq hs hx, inv_pow, div_eq_mul_inv]

/-- Right-branch gauge evaluation of `F_2^{++}` for skew-symmetric `c` with `0 < c 0 1`. -/
theorem twoPointCorrelator_gauge {s : ℕ} {c : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : 1 ≤ s) (hc : cᵀ = -c) (h01 : 0 < c 0 1) :
    twoPointCorrelator s (minor (rightBranchGauge c) ![Sum.inl 0, Sum.inl 1])
        (twoPointKMatrix c) =
      (c 0 1 ^ (2 * s - 1))⁻¹ := by
  rw [twoPointHelicityMinor_gauge, twoPointKMatrix_eq_of_skew hc,
    twoPointCorrelator_eq hs h01, one_pow, one_div]

end Papers.arxiv_2610_08915
