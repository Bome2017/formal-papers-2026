module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Papers.arxiv_2602_08094.Definitions

/-!
# Linear and Stable Symplecticity of Decoupled Time Integrators

Linear stability and linear symplecticity theory from Section 3.3, Section 4.2, Section 4.3, and
Appendix C of *Energy-Controllable Time Integration for Elastodynamic Contact*
(`arXiv:2602.08094v1`):

1. Planar $2 \times 2$ linear symplecticity ($\det Q = 1$) and stable symplecticity
   ($\det Q = 1$ and $|\mathrm{Tr}\,Q| \le 2$, equivalently unit-modulus characteristic roots).
2. Exact $2 \times 2$ harmonic-oscillator update matrices `rkHarmonicMatrix` and
   `decoupledHarmonicMatrix` for arbitrary $s$-stage Runge–Kutta tableaus, stage-solution
   realization, universal linear symplecticity of the decoupled symplectic method $\Xi_1$, and
   equivalence with the Cooper–Sanz-Serna symplectic adjoint.
3. Unconditional stable symplecticity of A-1 (`backwardEulerTableau`), strict trace antitonicity
   in $h^2$, unit-modulus characteristic roots, and large-step eigenvalue convergence to
   $e^{\pm i \pi / 3}$.
4. Explicit physical-parameter update matrices $Q^{\mathrm{sym}}$, $Q^{\mathrm{mid}}$, and
   $Q^\alpha$ for $m \ddot{x} = -k x$ with exact $1 / m$ mass scaling, step realizations,
   determinant/trace/discriminant identities, stability regimes, and statement-discrepancy
   witnesses.

## Main declarations

- Planar criteria: `IsLinearlySymplecticMatrix`, `IsStablySymplecticMatrix`,
  `isLinearlySymplecticMatrix_iff_symplectic`, `isStablySymplecticMatrix_iff_unit_roots`.
- General $s$-stage decoupled linear symplecticity: `rkHarmonicMatrix`, `decoupledHarmonicMatrix`,
  `rkHarmonicMatrix_stageOut_eq`, `decoupledHarmonicMatrix_step_eq`,
  `decoupledHarmonicMatrix_det_eq_one`, `decoupled_linearlySymplectic`, `symplecticAdjoint`,
  `symplecticAdjoint_stabilityFunction_eq`, `symplecticAdjoint_note_euler`.
- A-1 unconditional stable symplecticity & asymptotics: `a1_det_and_trace`, `a1_trace_bounds`,
  `a1_trace_strictAnti_sq`, `a1_trace_strictAntiOn_Ici`, `a1_unconditionally_stablySymplectic`,
  `a1EigenvaluePlus`, `a1EigenvalueMinus`, `a1Eigenvalue_charpoly_and_norm`, `a1_tendsto_atTop`,
  `exp_pi_div_three_sixth_root`.
- Physical-parameter matrices: `symplecticEulerMatrix`, `midpointMatrix`, `aSearchLinearMatrix`,
  `symplecticEulerMatrix_realization`, `midpointMatrix_realization`,
  `aSearchLinearMatrix_realization`, `symplecticEulerMatrix_stability`,
  `midpointMatrix_stability`, `aSearchLinearMatrix_det_trace_disc`,
  `aSearchLinearMatrix_stability_Icc`, `erratum_missing_inv_mass_det_ne_one`,
  `erratum_midpoint_trace_missing_slash`.

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Section 3.3 (L598–610): `IsLinearlySymplecticMatrix`, `IsStablySymplecticMatrix`,
    `isLinearlySymplecticMatrix_iff_symplectic`, `isStablySymplecticMatrix_iff_unit_roots`.
  - Section 4.2 (L701–725) & Appendix C (`\label{appendix:stability}`, L1621–1657):
    `rkHarmonicMatrix`, `decoupledHarmonicMatrix`, `rkHarmonicMatrix_stageOut_eq`,
    `decoupledHarmonicMatrix_step_eq`, `decoupledHarmonicMatrix_det_eq_one`,
    `decoupled_linearlySymplectic`, `symplecticAdjoint`,
    `symplecticAdjoint_stabilityFunction_eq`, `symplecticAdjoint_note_euler`.
  - Section 4.2 (L705–706, L716–717), Section 4.3 (L777) & Appendix C (L1659–1666):
    `a1_det_and_trace`, `a1_trace_bounds`, `a1_trace_strictAnti_sq`,
    `a1_trace_strictAntiOn_Ici`, `a1_unconditionally_stablySymplectic`, `a1EigenvaluePlus`,
    `a1EigenvalueMinus`, `a1Eigenvalue_charpoly_and_norm`, `a1_tendsto_atTop`,
    `exp_pi_div_three_sixth_root`.
  - Appendix C (L1668–1689): `symplecticEulerMatrix`, `midpointMatrix`, `aSearchLinearMatrix`,
    `symplecticEulerMatrix_realization`, `midpointMatrix_realization`,
    `aSearchLinearMatrix_realization`, `symplecticEulerMatrix_stability`,
    `midpointMatrix_stability`, `aSearchLinearMatrix_det_trace_disc`,
    `aSearchLinearMatrix_stability_Icc`.

## Formalization Notes

- `main.tex:1672, 1676, 1681` omits the factor $1 / m$ in the $(1, 0)$ entry $-h k$ of
  $Q^{\mathrm{sym}}$, $Q^{\mathrm{mid}}$, and $Q^\alpha$; without $1 / m$, all three matrices fail
  $\det Q = 1$ for $m \ne 1$ (`erratum_missing_inv_mass_det_ne_one`).
- `main.tex:1677` writes $\mathrm{Tr}\,Q^{\mathrm{mid}} = 2(4 - \hbar)(4 + \hbar)$ instead of
  $2(4 - \hbar) / (4 + \hbar)$ (`erratum_midpoint_trace_missing_slash`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open scoped Matrix Topology
open ButcherTableau NumericalAnalysis VariationalIntegrator

/-! ### 1. Planar Linear Symplecticity and Stable Symplecticity Criteria -/

/-- A planar $2 \times 2$ update matrix $Q$ is linearly symplectic if $\det Q = 1$. -/
def IsLinearlySymplecticMatrix (Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop := Q.det = 1

lemma isLinearlySymplecticMatrix_def (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    IsLinearlySymplecticMatrix Q = (Q.det = 1) := by rfl

@[simp, grind =] lemma isLinearlySymplecticMatrix_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} :
    IsLinearlySymplecticMatrix Q ↔ Q.det = 1 := by rfl

/-- A planar $2 \times 2$ update matrix $Q$ is stably symplectic if $\det Q = 1$ and
$|\mathrm{Tr}\,Q| \le 2$. -/
def IsStablySymplecticMatrix (Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Q.det = 1 ∧ |Q.trace| ≤ 2

lemma isStablySymplecticMatrix_def (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    IsStablySymplecticMatrix Q = (Q.det = 1 ∧ |Q.trace| ≤ 2) := by rfl

@[simp, grind =] lemma isStablySymplecticMatrix_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} :
    IsStablySymplecticMatrix Q ↔ Q.det = 1 ∧ |Q.trace| ≤ 2 := by rfl

/-- Every stably symplectic $2 \times 2$ matrix is linearly symplectic. -/
theorem IsStablySymplecticMatrix.isLinearlySymplecticMatrix {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : IsStablySymplecticMatrix Q) : IsLinearlySymplecticMatrix Q := by exact hQ.1

/-- Unit determinant of a $2 \times 2$ real matrix is equivalent both to preservation of
`TauCeti.stdSymplecticForm` and to `SeparableSplitting.IsSymplecticLinear`. -/
theorem isLinearlySymplecticMatrix_iff_symplectic (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (IsLinearlySymplecticMatrix Q ↔
        ∀ u v : ℝ × ℝ,
          TauCeti.stdSymplecticForm (matrixToProdCLM Q u) (matrixToProdCLM Q v) =
            TauCeti.stdSymplecticForm u v) ∧
      (IsLinearlySymplecticMatrix Q ↔
        SeparableSplitting.IsSymplecticLinear (matrixToProdCLM Q)) := by
  exact ⟨(stdSymplecticForm_matrixToProdCLM_iff Q).symm,
    (isSymplecticLinear_matrixToProdCLM_iff Q).symm⟩

private lemma aeval_charpoly_fin_two_complex (Q : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Polynomial.aeval z Q.charpoly = z ^ 2 - (Q.trace : ℂ) * z + (Q.det : ℂ) := by
  rw [Matrix.charpoly_fin_two]
  simp [Algebra.algebraMap_eq_smul_one]

/-- For a linearly symplectic $2 \times 2$ real matrix ($\det Q = 1$), the trace bound
$|\mathrm{Tr}\,Q| \le 2$ holds if and only if every complex root of `Q.charpoly` has modulus $1$. -/
theorem isStablySymplecticMatrix_iff_unit_roots {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : Q.det = 1) :
    |Q.trace| ≤ 2 ↔ ∀ z : ℂ, Polynomial.aeval z Q.charpoly = 0 → ‖z‖ = 1 := by
  set t := Q.trace
  constructor
  · intro ht z hz
    rw [aeval_charpoly_fin_two_complex, hdet, Complex.ofReal_one] at hz
    have h4 : 0 ≤ 4 - t ^ 2 := by nlinarith [abs_le.mp ht]
    set s := Real.sqrt (4 - t ^ 2)
    have hs2 : s ^ 2 = 4 - t ^ 2 := Real.sq_sqrt h4
    have hfac : (z - ((t : ℂ) + Complex.I * (s : ℂ)) / 2) *
        (z - ((t : ℂ) - Complex.I * (s : ℂ)) / 2) = 0 := by
      have hexp : (z - ((t : ℂ) + Complex.I * (s : ℂ)) / 2) *
          (z - ((t : ℂ) - Complex.I * (s : ℂ)) / 2) =
          z ^ 2 - (t : ℂ) * z + (((t ^ 2 + s ^ 2) / 4 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      have hts : (t ^ 2 + s ^ 2) / 4 = 1 := by linarith [hs2]
      rw [hexp, hts, Complex.ofReal_one]
      exact hz
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1]
      have hsq : ‖((t : ℂ) + Complex.I * (s : ℂ)) / 2‖ ^ 2 = 1 := by
        rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, one_mul, zero_add]
        nlinarith [hs2]
      nlinarith [norm_nonneg (((t : ℂ) + Complex.I * (s : ℂ)) / 2)]
    · rw [sub_eq_zero.mp h2]
      have hsq : ‖((t : ℂ) - Complex.I * (s : ℂ)) / 2‖ ^ 2 = 1 := by
        rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          zero_mul, Complex.ofReal_im, mul_zero, sub_self, Complex.sub_im, Complex.mul_im,
          one_mul, zero_sub]
        nlinarith [hs2]
      nlinarith [norm_nonneg (((t : ℂ) - Complex.I * (s : ℂ)) / 2)]
  · intro hroots
    by_contra hgt
    push Not at hgt
    have ht4 : 0 < t ^ 2 - 4 := by
      have hsq : (2 : ℝ) ^ 2 < |t| ^ 2 := (sq_lt_sq₀ (by norm_num) (abs_nonneg t)).mpr hgt
      rw [sq_abs] at hsq
      linarith
    set d := Real.sqrt (t ^ 2 - 4)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr ht4
    have hd2 : d ^ 2 = t ^ 2 - 4 := Real.sq_sqrt ht4.le
    let r : ℝ := if 0 ≤ t then (t + d) / 2 else (t - d) / 2
    have hr_root : Polynomial.aeval (r : ℂ) Q.charpoly = 0 := by
      rw [aeval_charpoly_fin_two_complex, hdet, Complex.ofReal_one]
      have hr_real : r ^ 2 - t * r + 1 = 0 := by
        dsimp only [r]; split_ifs <;> nlinarith [hd2]
      exact_mod_cast hr_real
    have hnorm : |r| = 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hroots (r : ℂ) hr_root
    dsimp only [r] at hnorm
    split_ifs at hnorm with ht0
    · have ht2 : 2 < t := by rwa [abs_of_nonneg ht0] at hgt
      rw [abs_of_pos (by linarith)] at hnorm
      linarith
    · push Not at ht0
      have ht2 : t < -2 := by rw [abs_of_neg ht0] at hgt; linarith
      rw [abs_of_neg (by linarith)] at hnorm
      linarith

/-! ### 2. Harmonic-Oscillator Update Matrices and Decoupled Linear Symplecticity -/

section DecoupledGeneral
variable {s : ℕ}

/-- The $2 \times 2$ update matrix $Q_T(h)$ of an $s$-stage Runge–Kutta tableau `T` on the 1D
harmonic oscillator $\dot{x} = v, \dot{v} = -x$ ($z = x - i v$, $\dot{z} = i z$). -/
def rkHarmonicMatrix (T : ButcherTableau s) (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (T.stabilityFunction (Complex.I * h)).re
    | ⟨0, _⟩, ⟨1, _⟩ => (T.stabilityFunction (Complex.I * h)).im
    | ⟨1, _⟩, ⟨0, _⟩ => -(T.stabilityFunction (Complex.I * h)).im
    | ⟨1, _⟩, ⟨1, _⟩ => (T.stabilityFunction (Complex.I * h)).re

lemma rkHarmonicMatrix_def (T : ButcherTableau s) (h : ℝ) :
    rkHarmonicMatrix T h = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (T.stabilityFunction (Complex.I * h)).re
      | ⟨0, _⟩, ⟨1, _⟩ => (T.stabilityFunction (Complex.I * h)).im
      | ⟨1, _⟩, ⟨0, _⟩ => -(T.stabilityFunction (Complex.I * h)).im
      | ⟨1, _⟩, ⟨1, _⟩ => (T.stabilityFunction (Complex.I * h)).re := by rfl

@[simp, grind =] lemma rkHarmonicMatrix_zero_zero (T : ButcherTableau s) (h : ℝ) :
    rkHarmonicMatrix T h 0 0 = (T.stabilityFunction (Complex.I * h)).re := by rfl

@[simp, grind =] lemma rkHarmonicMatrix_zero_one (T : ButcherTableau s) (h : ℝ) :
    rkHarmonicMatrix T h 0 1 = (T.stabilityFunction (Complex.I * h)).im := by rfl

@[simp, grind =] lemma rkHarmonicMatrix_one_zero (T : ButcherTableau s) (h : ℝ) :
    rkHarmonicMatrix T h 1 0 = -(T.stabilityFunction (Complex.I * h)).im := by rfl

@[simp, grind =] lemma rkHarmonicMatrix_one_one (T : ButcherTableau s) (h : ℝ) :
    rkHarmonicMatrix T h 1 1 = (T.stabilityFunction (Complex.I * h)).re := by rfl

/-- The $2 \times 2$ update matrix $Q_{\Xi_1}(h)$ of the decoupled symplectic method $\Xi_1$
built from `T` (position row) and its symmetric adjoint `T.symmAdjoint` (momentum/velocity row)
on $\dot{x} = v, \dot{v} = -x$. -/
def decoupledHarmonicMatrix (T : ButcherTableau s) (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (T.stabilityFunction (Complex.I * h)).re
    | ⟨0, _⟩, ⟨1, _⟩ => (T.stabilityFunction (Complex.I * h)).im
    | ⟨1, _⟩, ⟨0, _⟩ => -(T.symmAdjoint.stabilityFunction (Complex.I * h)).im
    | ⟨1, _⟩, ⟨1, _⟩ => (T.symmAdjoint.stabilityFunction (Complex.I * h)).re

lemma decoupledHarmonicMatrix_def (T : ButcherTableau s) (h : ℝ) :
    decoupledHarmonicMatrix T h = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (T.stabilityFunction (Complex.I * h)).re
      | ⟨0, _⟩, ⟨1, _⟩ => (T.stabilityFunction (Complex.I * h)).im
      | ⟨1, _⟩, ⟨0, _⟩ => -(T.symmAdjoint.stabilityFunction (Complex.I * h)).im
      | ⟨1, _⟩, ⟨1, _⟩ => (T.symmAdjoint.stabilityFunction (Complex.I * h)).re := by rfl

@[simp, grind =] lemma decoupledHarmonicMatrix_zero_zero (T : ButcherTableau s) (h : ℝ) :
    decoupledHarmonicMatrix T h 0 0 = (T.stabilityFunction (Complex.I * h)).re := by rfl

@[simp, grind =] lemma decoupledHarmonicMatrix_zero_one (T : ButcherTableau s) (h : ℝ) :
    decoupledHarmonicMatrix T h 0 1 = (T.stabilityFunction (Complex.I * h)).im := by rfl

@[simp, grind =] lemma decoupledHarmonicMatrix_one_zero (T : ButcherTableau s) (h : ℝ) :
    decoupledHarmonicMatrix T h 1 0 =
      -(T.symmAdjoint.stabilityFunction (Complex.I * h)).im := by rfl

@[simp, grind =] lemma decoupledHarmonicMatrix_one_one (T : ButcherTableau s) (h : ℝ) :
    decoupledHarmonicMatrix T h 1 1 =
      (T.symmAdjoint.stabilityFunction (Complex.I * h)).re := by rfl

private def harmonicComplex (z : ℝ × ℝ) : ℂ := (z.1 : ℂ) - Complex.I * (z.2 : ℂ)

private lemma harmonicComplex_re (z : ℝ × ℝ) : (harmonicComplex z).re = z.1 := by
  simp [harmonicComplex]

private lemma harmonicComplex_im (z : ℝ × ℝ) : (harmonicComplex z).im = -z.2 := by
  simp [harmonicComplex]

private lemma harmonicComplex_inj {u v : ℝ × ℝ} (h : harmonicComplex u = harmonicComplex v) :
    u = v := by
  ext
  · simpa [harmonicComplex_re] using congrArg Complex.re h
  · have him := congrArg Complex.im h
    simp only [harmonicComplex_im, neg_inj] at him
    exact him

private lemma isStageSolution_harmonic_iff_pencil (T : ButcherTableau s) (h : ℝ) (z₀ : ℝ × ℝ)
    (Y : Fin s → ℝ × ℝ) :
    T.IsStageSolution harmonicVecField h z₀ Y ↔
      T.stabilityPencil (Complex.I * h) *ᵥ (fun j ↦ harmonicComplex (Y j)) =
        fun _ ↦ harmonicComplex z₀ := by
  rw [isStageSolution_iff_forall, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hpen : (T.stabilityPencil (Complex.I * h) *ᵥ (fun j ↦ harmonicComplex (Y j))) i =
      harmonicComplex (Y i) -
        (Complex.I * h) * ∑ j : Fin s, (T.matrix i j : ℂ) * harmonicComplex (Y j) := by
    rw [stabilityPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp [Matrix.mulVec, dotProduct, complexMatrix_apply]
  rw [hpen, sub_eq_iff_eq_add]
  constructor
  · intro hi
    rw [← hi]
    apply Complex.ext
    · simp [harmonicComplex, Prod.fst_sum]
    · simp [harmonicComplex, Prod.snd_sum]; ring
  · intro hi
    apply harmonicComplex_inj
    rw [hi]
    apply Complex.ext
    · simp [harmonicComplex, Prod.fst_sum]
    · simp [harmonicComplex, Prod.snd_sum]; ring

/-- Whenever `T.stabilityPencil (i h)` is invertible, `harmonicVecField` admits a unique stage
solution `Y` for `T` from every initial state `z₀`. -/
theorem existsUnique_harmonic_isStageSolution (T : ButcherTableau s) {h : ℝ}
    (hdet : (T.stabilityPencil (Complex.I * h)).det ≠ 0) (z₀ : ℝ × ℝ) :
    ∃! Y : Fin s → ℝ × ℝ, T.IsStageSolution harmonicVecField h z₀ Y := by
  let P := T.stabilityPencil (Complex.I * h)
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hdet
  let Yc : Fin s → ℂ := P⁻¹ *ᵥ (fun _ ↦ harmonicComplex z₀)
  let Y : Fin s → ℝ × ℝ := fun i ↦ ((Yc i).re, -(Yc i).im)
  have hY_hc : (fun j ↦ harmonicComplex (Y j)) = Yc := by
    ext j; apply Complex.ext <;> simp [harmonicComplex, Y]
  refine ⟨Y, ?_, fun Y' hY' ↦ ?_⟩
  · dsimp only
    rw [isStageSolution_harmonic_iff_pencil, hY_hc]
    dsimp only [Yc, P]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · dsimp only at hY'
    rw [isStageSolution_harmonic_iff_pencil] at hY'
    have hYc' : (fun j ↦ harmonicComplex (Y' j)) = Yc := by
      have hinv := congrArg (P⁻¹ *ᵥ ·) hY'
      simpa [Yc, P, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using hinv
    ext j
    · have hj := congrFun hYc' j
      simpa [harmonicComplex_re, Y] using congrArg Complex.re hj
    · have hj := congrFun hYc' j
      have him := congrArg Complex.im hj
      simp only [harmonicComplex_im] at him
      simp [Y, ← him]

/-- Exact matrix realization of any Runge–Kutta tableau `T` on the 1D harmonic oscillator: every
stage solution outputs `matrixToProdCLM (rkHarmonicMatrix T h) z₀`. -/
theorem rkHarmonicMatrix_stageOut_eq (T : ButcherTableau s) {h : ℝ}
    (hdet : (T.stabilityPencil (Complex.I * h)).det ≠ 0) (z₀ : ℝ × ℝ) {Y : Fin s → ℝ × ℝ}
    (hY : T.IsStageSolution harmonicVecField h z₀ Y) :
    T.stageOut harmonicVecField h z₀ Y = matrixToProdCLM (rkHarmonicMatrix T h) z₀ ∧
      prodToFinTwo (T.stageOut harmonicVecField h z₀ Y) =
        (rkHarmonicMatrix T h) *ᵥ prodToFinTwo z₀ := by
  let P := T.stabilityPencil (Complex.I * h)
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hdet
  have hpen := (isStageSolution_harmonic_iff_pencil T h z₀ Y).mp hY
  have hYc : (fun j ↦ harmonicComplex (Y j)) =
      (harmonicComplex z₀) • (P⁻¹ *ᵥ (1 : Fin s → ℂ)) := by
    have hinv := congrArg (P⁻¹ *ᵥ ·) hpen
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at hinv
    rw [hinv, ← Matrix.mulVec_smul]
    congr 1; ext j; simp
  let A : ℝ := ∑ i : Fin s, T.weights i * (Y i).1
  let B : ℝ := ∑ i : Fin s, T.weights i * (Y i).2
  have hdot : dotProduct T.complexWeights (fun j ↦ harmonicComplex (Y j)) =
      (A : ℂ) - Complex.I * (B : ℂ) := by
    simp only [dotProduct, complexWeights_apply, A, B]
    apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum, harmonicComplex]
  have hout_hc : harmonicComplex (T.stageOut harmonicVecField h z₀ Y) =
      T.stabilityFunction (Complex.I * h) * harmonicComplex z₀ := by
    have hfst : (T.stageOut harmonicVecField h z₀ Y).1 = z₀.1 + h * B := by
      simp [stageOut_apply, Prod.fst_sum, B]
    have hsnd : (T.stageOut harmonicVecField h z₀ Y).2 = z₀.2 - h * A := by
      simp [stageOut_apply, Prod.snd_sum, sub_eq_add_neg, A]
    have hstep : harmonicComplex (T.stageOut harmonicVecField h z₀ Y) =
        harmonicComplex z₀ + (Complex.I * h) * ((A : ℂ) - Complex.I * (B : ℂ)) := by
      rw [harmonicComplex, hfst, hsnd, harmonicComplex]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hstep, ← hdot, hYc, dotProduct_smul, smul_eq_mul, T.stabilityFunction_of_isUnit hu]
    ring
  have hout : T.stageOut harmonicVecField h z₀ Y = matrixToProdCLM (rkHarmonicMatrix T h) z₀ := by
    apply harmonicComplex_inj
    rw [hout_hc]
    apply Complex.ext
    · simp [harmonicComplex]
    · simp [harmonicComplex]
  exact ⟨hout, by rw [hout, prodToFinTwo_matrixToProdCLM]⟩

/-- Exact matrix realization of the decoupled symplectic method $\Xi_1$ (`decoupledSymplecticStep`
and `decoupledSymplecticPRK T`) on the 1D harmonic oscillator via `decoupledHarmonicMatrix T h`. -/
theorem decoupledHarmonicMatrix_step_eq (T : ButcherTableau s) {h : ℝ}
    (hdet1 : (T.stabilityPencil (Complex.I * h)).det ≠ 0)
    (hdet2 : (T.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0)
    (z₀ : ℝ × ℝ) {Y₁ Y₂ : Fin s → ℝ × ℝ}
    (hY₁ : T.IsStageSolution harmonicVecField h z₀ Y₁)
    (hY₂ : T.symmAdjoint.IsStageSolution harmonicVecField h z₀ Y₂) :
    decoupledSymplecticStep (T.stageOut harmonicVecField h z₀ Y₁)
        (T.symmAdjoint.stageOut harmonicVecField h z₀ Y₂) =
      matrixToProdCLM (decoupledHarmonicMatrix T h) z₀ ∧
    ∀ Y : Fin (s + s) → ℝ × ℝ,
      (decoupledSymplecticPRK T).IsStageSolution harmonicVecField h z₀ Y →
      (decoupledSymplecticPRK T).stageOut harmonicVecField h z₀ Y =
        matrixToProdCLM (decoupledHarmonicMatrix T h) z₀ := by
  have h1 := (rkHarmonicMatrix_stageOut_eq T hdet1 z₀ hY₁).1
  have h2 := (rkHarmonicMatrix_stageOut_eq T.symmAdjoint hdet2 z₀ hY₂).1
  have hstep : decoupledSymplecticStep (T.stageOut harmonicVecField h z₀ Y₁)
      (T.symmAdjoint.stageOut harmonicVecField h z₀ Y₂) =
      matrixToProdCLM (decoupledHarmonicMatrix T h) z₀ := by
    rw [decoupledSymplecticStep_def, h1, h2]
    ext <;> simp
  refine ⟨hstep, fun Y hY ↦ ?_⟩
  obtain ⟨⟨hYa, _⟩, hout⟩ := decoupledSymplecticPRK_stage_iff T harmonicVecField h z₀ Y
  obtain ⟨hS₁, hS₂⟩ := hYa hY
  have ha := (rkHarmonicMatrix_stageOut_eq T hdet1 z₀ hS₁).1
  have hb := (rkHarmonicMatrix_stageOut_eq T.symmAdjoint hdet2 z₀ hS₂).1
  rw [hout, decoupledSymplecticStep_def, ha, hb]
  ext <;> simp

/-- Determinant formula
$\det Q_{\Xi_1}(h) = \mathrm{Re}(R_T(i h) \overline{R_{T^\dagger}(i h)})$. -/
theorem decoupledHarmonicMatrix_det_eq_re (T : ButcherTableau s) (h : ℝ) :
    (decoupledHarmonicMatrix T h).det =
      (T.stabilityFunction (Complex.I * h) *
        star (T.symmAdjoint.stabilityFunction (Complex.I * h))).re := by
  rw [Matrix.det_fin_two]
  simp only [decoupledHarmonicMatrix_zero_zero, decoupledHarmonicMatrix_one_one,
    decoupledHarmonicMatrix_zero_one, decoupledHarmonicMatrix_one_zero, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]

/-- Trace formula $\mathrm{Tr}\,Q_{\Xi_1}(h) = \mathrm{Re}(R_T(i h) + R_{T^\dagger}(i h))$. -/
theorem decoupledHarmonicMatrix_trace_eq (T : ButcherTableau s) (h : ℝ) :
    (decoupledHarmonicMatrix T h).trace =
      (T.stabilityFunction (Complex.I * h) + T.symmAdjoint.stabilityFunction (Complex.I * h)).re :=
  by rw [Matrix.trace_fin_two]; simp

/-- Unitary determinant identity for the decoupled symplectic method: whenever both stability
pencils at $i h$ are nonsingular, $\det Q_{\Xi_1}(h) =
\mathrm{Re}(R_T(i h) \overline{R_{T^\dagger}(i h)}) = 1$. -/
theorem decoupledHarmonicMatrix_det_eq_one (T : ButcherTableau s) {h : ℝ}
    (h1 : (T.stabilityPencil (Complex.I * h)).det ≠ 0)
    (h2 : (T.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0) :
    (decoupledHarmonicMatrix T h).det =
        (T.stabilityFunction (Complex.I * h) *
          star (T.symmAdjoint.stabilityFunction (Complex.I * h))).re ∧
      (decoupledHarmonicMatrix T h).det = 1 := by
  have hre := decoupledHarmonicMatrix_det_eq_re T h
  refine ⟨hre, ?_⟩
  rw [hre, T.stabilityFunction_mul_conj_symmAdjoint_imag h h1 h2, Complex.one_re]

/-- For every $s$-stage Runge–Kutta tableau `T` and step size `h` with nonsingular stability
pencils at $i h$, `decoupledHarmonicMatrix T h` is linearly symplectic, preserves both
`TauCeti.stdSymplecticForm` and `SeparableSplitting.pairingSymplecticForm`, and has trace
$\mathrm{Re}(R_T(i h) + R_{T^\dagger}(i h))$. -/
theorem decoupled_linearlySymplectic (T : ButcherTableau s) {h : ℝ}
    (h1 : (T.stabilityPencil (Complex.I * h)).det ≠ 0)
    (h2 : (T.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0) :
    IsLinearlySymplecticMatrix (decoupledHarmonicMatrix T h) ∧
      (∀ u v : ℝ × ℝ,
        TauCeti.stdSymplecticForm
            (matrixToProdCLM (decoupledHarmonicMatrix T h) u)
            (matrixToProdCLM (decoupledHarmonicMatrix T h) v) =
          TauCeti.stdSymplecticForm u v) ∧
      SeparableSplitting.IsSymplecticLinear (matrixToProdCLM (decoupledHarmonicMatrix T h)) ∧
      (decoupledHarmonicMatrix T h).trace =
        (T.stabilityFunction (Complex.I * h) +
          T.symmAdjoint.stabilityFunction (Complex.I * h)).re := by
  have hdet : (decoupledHarmonicMatrix T h).det = 1 :=
    (decoupledHarmonicMatrix_det_eq_one T h1 h2).2
  exact ⟨hdet, (stdSymplecticForm_matrixToProdCLM_iff _).mpr hdet,
    (isSymplecticLinear_matrixToProdCLM_iff _).mpr hdet, decoupledHarmonicMatrix_trace_eq T h⟩

/-- The Cooper–Sanz-Serna symplectic adjoint tableau $\hat{T}$ with entries
$\hat{a}_{ij} = b_j - (b_j / b_i) a_{ji}$, weights $b$, and nodes $1 - c$. -/
def symplecticAdjoint (T : ButcherTableau s) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ T.weights j - (T.weights j / T.weights i) * T.matrix j i
  weights := T.weights
  nodes i := 1 - T.nodes i

lemma symplecticAdjoint_def (T : ButcherTableau s) :
    symplecticAdjoint T =
      ⟨Matrix.of fun i j ↦ T.weights j - (T.weights j / T.weights i) * T.matrix j i,
        T.weights, fun i ↦ 1 - T.nodes i⟩ := by rfl

@[simp, grind =] lemma symplecticAdjoint_matrix_apply (T : ButcherTableau s) (i j : Fin s) :
    (symplecticAdjoint T).matrix i j =
      T.weights j - (T.weights j / T.weights i) * T.matrix j i := by rfl

@[simp, grind =] lemma symplecticAdjoint_weights_apply (T : ButcherTableau s) (i : Fin s) :
    (symplecticAdjoint T).weights i = T.weights i := by rfl

@[simp, grind =] lemma symplecticAdjoint_nodes_apply (T : ButcherTableau s) (i : Fin s) :
    (symplecticAdjoint T).nodes i = 1 - T.nodes i := by rfl

/-- Whenever all weights of `T` are nonzero, `⟨T, symplecticAdjoint T⟩` satisfies the
Cooper–Sanz-Serna partitioned Runge–Kutta symplecticity criterion, and `symplecticAdjoint T` is the
unique momentum tableau (up to nodes) forming a symplectic PRK pair with `T`. -/
theorem symplecticAdjoint_isSymplectic {T : ButcherTableau s} (hw : ∀ i : Fin s, T.weights i ≠ 0) :
    (⟨T, symplecticAdjoint T⟩ : PartitionedButcherTableau s).IsSymplectic ∧
      ∀ T' : ButcherTableau s,
        (⟨T, T'⟩ : PartitionedButcherTableau s).IsSymplectic →
        T'.weights = T.weights ∧ T'.matrix = (symplecticAdjoint T).matrix := by
  refine ⟨⟨fun _ ↦ rfl, fun i j ↦ ?_⟩, fun T' ⟨hw', hm'⟩ ↦ ⟨funext fun i ↦ (hw' i).symm, ?_⟩⟩
  · simp only [symplecticAdjoint_weights_apply, symplecticAdjoint_matrix_apply]
    have hwi := hw i
    field_simp [hwi]
    ring
  · ext i j
    have hij := hm' i j
    dsimp only at hw' hij
    rw [← hw' j] at hij
    have hwi := hw i
    rw [symplecticAdjoint_matrix_apply]
    field_simp [hwi]
    linarith

/-- Linear-analysis equivalence between the Cooper–Sanz-Serna symplectic adjoint and the symmetric
adjoint: whenever all weights of `T` are nonzero, `symplecticAdjoint T` and `T.symmAdjoint` have
identical stability-pencil determinants and stability functions across $\mathbb{C}$. -/
theorem symplecticAdjoint_stabilityFunction_eq {T : ButcherTableau s}
    (hw : ∀ i : Fin s, T.weights i ≠ 0) (z : ℂ) :
    ((symplecticAdjoint T).stabilityPencil z).det = (T.symmAdjoint.stabilityPencil z).det ∧
      (symplecticAdjoint T).stabilityFunction z = T.symmAdjoint.stabilityFunction z := by
  let D : Matrix (Fin s) (Fin s) ℂ := Matrix.diagonal fun i ↦ (T.weights i : ℂ)
  let Dinv : Matrix (Fin s) (Fin s) ℂ := Matrix.diagonal fun i ↦ ((T.weights i : ℂ))⁻¹
  have hDD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hw i))
  have hpencil : (symplecticAdjoint T).stabilityPencil z =
      Dinv * (T.symmAdjoint.stabilityPencil z)ᵀ * D := by
    ext i j
    simp only [Dinv, D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
      stabilityPencil_apply, symplecticAdjoint_matrix_apply, symmAdjoint_matrix_apply,
      Matrix.one_apply]
    have hwi : (T.weights i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i)
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
      field_simp [hwi]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
      field_simp [hwi]; ring
  have hdet_eq : ((symplecticAdjoint T).stabilityPencil z).det =
      (T.symmAdjoint.stabilityPencil z).det := by
    rw [hpencil, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm,
      ← Matrix.det_mul, hDD, Matrix.det_one, one_mul]
  refine ⟨hdet_eq, ?_⟩
  by_cases h0 : (T.symmAdjoint.stabilityPencil z).det = 0
  · rw [stabilityFunction_of_det_eq_zero _ (hdet_eq.trans h0),
      stabilityFunction_of_det_eq_zero _ h0]
  · have h0' : ((symplecticAdjoint T).stabilityPencil z).det ≠ 0 := hdet_eq ▸ h0
    rw [stabilityFunction_eq_det_symmAdjoint_div _ h0',
      stabilityFunction_eq_det_symmAdjoint_div _ h0, hdet_eq]
    congr 1
    have hnum : 1 + z • (symplecticAdjoint T).symmAdjoint.complexMatrix =
        Dinv * (1 + z • T.symmAdjoint.symmAdjoint.complexMatrix)ᵀ * D := by
      ext i j
      simp only [Dinv, D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, complexMatrix_apply,
        symmAdjoint_matrix_apply, symplecticAdjoint_weights_apply, symplecticAdjoint_matrix_apply,
        symmAdjoint_symmAdjoint, smul_eq_mul]
      have hwi : (T.weights i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i)
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
        field_simp [hwi]; ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
        field_simp [hwi]; ring
    rw [hnum, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm,
      ← Matrix.det_mul, hDD, Matrix.det_one, one_mul]

/-- For implicit Euler (`backwardEulerTableau`), both the symmetric adjoint and the
Cooper–Sanz-Serna symplectic adjoint equal explicit Euler (`forwardEulerTableau`), forming
`symplecticEulerPRK`. -/
theorem symplecticAdjoint_note_euler :
    symplecticAdjoint backwardEulerTableau = forwardEulerTableau ∧
      backwardEulerTableau.symmAdjoint = forwardEulerTableau ∧
      symplecticAdjoint backwardEulerTableau = backwardEulerTableau.symmAdjoint ∧
      (⟨backwardEulerTableau, symplecticAdjoint backwardEulerTableau⟩ :
        PartitionedButcherTableau 1) = symplecticEulerPRK := by
  have hs : symplecticAdjoint backwardEulerTableau = forwardEulerTableau := by
    ext i j <;> simp
  exact ⟨hs, symmAdjoint_backwardEulerTableau, hs.trans symmAdjoint_backwardEulerTableau.symm,
    by rw [hs, symplecticEulerPRK_def]⟩

end DecoupledGeneral

/-! ### 3. Unconditional Stable Symplecticity and Asymptotics of A-1 -/

private lemma backwardEuler_stabilityFunction_imag (h : ℝ) :
    (backwardEulerTableau.stabilityPencil (Complex.I * h)).det ≠ 0 ∧
      backwardEulerTableau.stabilityFunction (Complex.I * h) =
        ((1 / (1 + h ^ 2) : ℝ) : ℂ) + Complex.I * ((h / (1 + h ^ 2) : ℝ) : ℂ) := by
  have hne1 : Complex.I * (h : ℂ) ≠ 1 := by
    intro heq; have hre := congrArg Complex.re heq; simp at hre
  have hdet : (backwardEulerTableau.stabilityPencil (Complex.I * h)).det ≠ 0 := by
    rw [det_backwardEulerTableau_stabilityPencil]
    exact sub_ne_zero.mpr hne1.symm
  refine ⟨hdet, ?_⟩
  rw [backwardEulerTableau_stabilityFunction hne1]
  have hden_pos : (0 : ℝ) < 1 + h ^ 2 := by positivity
  have hdenC : (1 : ℂ) - Complex.I * (h : ℂ) ≠ 0 := sub_ne_zero.mpr hne1.symm
  have h1h : (1 : ℂ) + (h : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
  apply mul_left_cancel₀ hdenC
  rw [mul_inv_cancel₀ hdenC]
  push_cast
  field_simp [h1h]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma forwardEuler_stabilityFunction_imag (h : ℝ) :
    (forwardEulerTableau.stabilityPencil (Complex.I * h)).det ≠ 0 ∧
      forwardEulerTableau.stabilityFunction (Complex.I * h) = 1 + Complex.I * (h : ℂ) := by
  have hdet : (forwardEulerTableau.stabilityPencil (Complex.I * h)).det = 1 := by
    rw [← innerThetaTableau_zero, det_innerThetaTableau_stabilityPencil]; simp
  refine ⟨by rw [hdet]; exact one_ne_zero, ?_⟩
  rw [← innerThetaTableau_zero, innerThetaTableau_stabilityFunction (by simp)]
  simp [mul_comm]

/-- Closed-form entries, unit determinant, and trace $1 + 1 / (1 + h^2)$ of A-1
(`decoupledHarmonicMatrix backwardEulerTableau h`) for every step size $h \in \mathbb{R}$. -/
theorem a1_det_and_trace (h : ℝ) :
    decoupledHarmonicMatrix backwardEulerTableau h =
        (Matrix.of fun i j ↦ match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => 1 / (1 + h ^ 2)
          | ⟨0, _⟩, ⟨1, _⟩ => h / (1 + h ^ 2)
          | ⟨1, _⟩, ⟨0, _⟩ => -h
          | ⟨1, _⟩, ⟨1, _⟩ => 1) ∧
      (decoupledHarmonicMatrix backwardEulerTableau h).det = 1 ∧
      (decoupledHarmonicMatrix backwardEulerTableau h).trace = 1 + 1 / (1 + h ^ 2) := by
  obtain ⟨hdet1, hR1⟩ := backwardEuler_stabilityFunction_imag h
  obtain ⟨hdet2, hR2⟩ := forwardEuler_stabilityFunction_imag h
  have hdet2' : (backwardEulerTableau.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0 := by
    rwa [symmAdjoint_backwardEulerTableau]
  have hmat : decoupledHarmonicMatrix backwardEulerTableau h =
      Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1 / (1 + h ^ 2)
        | ⟨0, _⟩, ⟨1, _⟩ => h / (1 + h ^ 2)
        | ⟨1, _⟩, ⟨0, _⟩ => -h
        | ⟨1, _⟩, ⟨1, _⟩ => 1 := by
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, decoupledHarmonicMatrix_zero_zero,
      decoupledHarmonicMatrix_zero_one, decoupledHarmonicMatrix_one_zero,
      decoupledHarmonicMatrix_one_one, symmAdjoint_backwardEulerTableau, hR1, hR2,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Matrix.of_apply]
    norm_num
  refine ⟨hmat, (decoupledHarmonicMatrix_det_eq_one backwardEulerTableau hdet1 hdet2').2, ?_⟩
  rw [hmat, Matrix.trace_fin_two]
  simp only [Matrix.of_apply]
  ring

/-- For every $h \in \mathbb{R}$, the A-1 harmonic trace satisfies $1 < \mathrm{Tr}\,Q \le 2$,
with equality $\mathrm{Tr}\,Q = 2$ iff $h = 0$, hence $|\mathrm{Tr}\,Q| \le 2$ unconditionally. -/
theorem a1_trace_bounds (h : ℝ) :
    1 < (decoupledHarmonicMatrix backwardEulerTableau h).trace ∧
      (decoupledHarmonicMatrix backwardEulerTableau h).trace ≤ 2 ∧
      |(decoupledHarmonicMatrix backwardEulerTableau h).trace| ≤ 2 ∧
      ((decoupledHarmonicMatrix backwardEulerTableau h).trace = 2 ↔ h = 0) := by
  rw [(a1_det_and_trace h).2.2]
  have hden : 0 < 1 + h ^ 2 := by positivity
  have hpos : 0 < 1 / (1 + h ^ 2) := div_pos zero_lt_one hden
  have hle1 : 1 / (1 + h ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg h]) hden.le
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  constructor
  · intro heq
    have hdiv1 : 1 / (1 + h ^ 2) = 1 := by linarith
    have hsq0 : h ^ 2 = 0 := by
      have hm := (div_eq_one_iff_eq hden.ne').mp hdiv1
      linarith
    exact sq_eq_zero_iff.mp hsq0
  · rintro rfl; norm_num

/-- Strict antitonicity of the A-1 harmonic trace in $h^2$: if $h_1^2 < h_2^2$, then
$\mathrm{Tr}\,Q(h_2) < \mathrm{Tr}\,Q(h_1)$. -/
theorem a1_trace_strictAnti_sq {h₁ h₂ : ℝ} (hsq : h₁ ^ 2 < h₂ ^ 2) :
    (decoupledHarmonicMatrix backwardEulerTableau h₂).trace <
      (decoupledHarmonicMatrix backwardEulerTableau h₁).trace := by
  rw [(a1_det_and_trace h₁).2.2, (a1_det_and_trace h₂).2.2]
  have hd1 : 0 < 1 + h₁ ^ 2 := by positivity
  have hdiv : 1 / (1 + h₂ ^ 2) < 1 / (1 + h₁ ^ 2) :=
    one_div_lt_one_div_of_lt hd1 (by linarith)
  linarith

/-- Strict antitonicity of the A-1 harmonic trace on $[0, \infty)$: for $0 \le h_1 < h_2$,
$\mathrm{Tr}\,Q(h_2) < \mathrm{Tr}\,Q(h_1)$. -/
theorem a1_trace_strictAntiOn_Ici :
    StrictAntiOn (fun h : ℝ ↦ (decoupledHarmonicMatrix backwardEulerTableau h).trace)
      (Set.Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  exact a1_trace_strictAnti_sq ((sq_lt_sq₀ hh₁ hh₂).mpr hlt)

/-- A-1 is unconditionally stably symplectic: for every $h \in \mathbb{R}$,
`decoupledHarmonicMatrix backwardEulerTableau h` satisfies `IsStablySymplecticMatrix` and all
complex roots of its characteristic polynomial have unit modulus. -/
theorem a1_unconditionally_stablySymplectic (h : ℝ) :
    IsStablySymplecticMatrix (decoupledHarmonicMatrix backwardEulerTableau h) ∧
      ∀ z : ℂ,
        Polynomial.aeval z (decoupledHarmonicMatrix backwardEulerTableau h).charpoly = 0 →
        ‖z‖ = 1 := by
  have hdet := (a1_det_and_trace h).2.1
  have habs := (a1_trace_bounds h).2.2.1
  exact ⟨⟨hdet, habs⟩, (isStablySymplecticMatrix_iff_unit_roots hdet).mp habs⟩

/-- Upper-half-plane eigenvalue branch $\lambda_+(h) = \frac{1}{2}(t(h) + i \sqrt{4 - t(h)^2})$
of A-1, where $t(h) = 1 + 1 / (1 + h^2)$. -/
def a1EigenvaluePlus (h : ℝ) : ℂ :=
  let t : ℝ := 1 + 1 / (1 + h ^ 2)
  ((t : ℂ) + Complex.I * (Real.sqrt (4 - t ^ 2) : ℂ)) / 2

lemma a1EigenvaluePlus_def (h : ℝ) :
    a1EigenvaluePlus h =
      let t : ℝ := 1 + 1 / (1 + h ^ 2)
      ((t : ℂ) + Complex.I * (Real.sqrt (4 - t ^ 2) : ℂ)) / 2 := by rfl

/-- Lower-half-plane eigenvalue branch $\lambda_-(h) = \frac{1}{2}(t(h) - i \sqrt{4 - t(h)^2})$
of A-1, where $t(h) = 1 + 1 / (1 + h^2)$. -/
def a1EigenvalueMinus (h : ℝ) : ℂ :=
  let t : ℝ := 1 + 1 / (1 + h ^ 2)
  ((t : ℂ) - Complex.I * (Real.sqrt (4 - t ^ 2) : ℂ)) / 2

lemma a1EigenvalueMinus_def (h : ℝ) :
    a1EigenvalueMinus h =
      let t : ℝ := 1 + 1 / (1 + h ^ 2)
      ((t : ℂ) - Complex.I * (Real.sqrt (4 - t ^ 2) : ℂ)) / 2 := by rfl

/-- Exact characteristic-root, unit-modulus, and complex-eigenvector characterization for
`a1EigenvaluePlus h` and `a1EigenvalueMinus h` at every step size $h \in \mathbb{R}$. -/
theorem a1Eigenvalue_charpoly_and_norm (h : ℝ) :
    let Q := decoupledHarmonicMatrix backwardEulerTableau h
    let QC := Q.map (algebraMap ℝ ℂ)
    (∀ z : ℂ, Polynomial.aeval z Q.charpoly = 0 ↔
        z = a1EigenvaluePlus h ∨ z = a1EigenvalueMinus h) ∧
      ‖a1EigenvaluePlus h‖ = 1 ∧
      ‖a1EigenvalueMinus h‖ = 1 ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ QC *ᵥ v = a1EigenvaluePlus h • v) ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ QC *ᵥ v = a1EigenvalueMinus h • v) := by
  intro Q QC
  obtain ⟨hmat, hdet, htr⟩ := a1_det_and_trace h
  set t := 1 + 1 / (1 + h ^ 2)
  have ht_abs : |t| ≤ 2 := by rw [← htr]; exact (a1_trace_bounds h).2.2.1
  have h4 : 0 ≤ 4 - t ^ 2 := by nlinarith [abs_le.mp ht_abs]
  set s := Real.sqrt (4 - t ^ 2)
  have hs2 : s ^ 2 = 4 - t ^ 2 := Real.sq_sqrt h4
  have hfac : ∀ z : ℂ, Polynomial.aeval z Q.charpoly =
      (z - a1EigenvaluePlus h) * (z - a1EigenvalueMinus h) := fun z ↦ by
    rw [aeval_charpoly_fin_two_complex, htr, hdet, Complex.ofReal_one, a1EigenvaluePlus_def,
      a1EigenvalueMinus_def]
    dsimp only
    change z ^ 2 - (t : ℂ) * z + 1 =
      (z - ((t : ℂ) + Complex.I * (s : ℂ)) / 2) * (z - ((t : ℂ) - Complex.I * (s : ℂ)) / 2)
    have hts : (((t ^ 2 + s ^ 2) / 4 : ℝ) : ℂ) = 1 := by
      have h1 : (t ^ 2 + s ^ 2) / 4 = 1 := by linarith [hs2]
      rw [h1, Complex.ofReal_one]
    rw [← hts]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hiff : ∀ z : ℂ, Polynomial.aeval z Q.charpoly = 0 ↔
      z = a1EigenvaluePlus h ∨ z = a1EigenvalueMinus h := fun z ↦ by
    rw [hfac z, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hunit := (a1_unconditionally_stablySymplectic h).2
  have hn1 : ‖a1EigenvaluePlus h‖ = 1 := hunit _ ((hiff _).mpr (Or.inl rfl))
  have hn2 : ‖a1EigenvalueMinus h‖ = 1 := hunit _ ((hiff _).mpr (Or.inr rfl))
  have heig : ∀ μ : ℂ, Polynomial.aeval μ Q.charpoly = 0 →
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ QC *ᵥ v = μ • v := fun μ hμ ↦ by
    rw [aeval_charpoly_fin_two_complex, htr, hdet, Complex.ofReal_one] at hμ
    by_cases hh : h = 0
    · subst hh
      have hμ1 : μ = 1 := by
        have hsq0 : (μ - 1) ^ 2 = 0 := by
          have ht0 : t = 2 := by dsimp only [t]; norm_num
          rw [ht0] at hμ; push_cast at hμ; linear_combination hμ
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      subst hμ1
      refine ⟨![1, 0], fun hc ↦ one_ne_zero (congrFun hc 0), ?_⟩
      ext i; fin_cases i <;> simp [QC, Q, hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · let v : Fin 2 → ℂ := ![((h / (1 + h ^ 2) : ℝ) : ℂ), μ - ((1 / (1 + h ^ 2) : ℝ) : ℂ)]
      have hd_pos : (1 + h ^ 2 : ℝ) ≠ 0 := by positivity
      have hv_ne : v ≠ 0 := by
        intro hc
        have h0 := congrFun hc 0
        simp only [v, Matrix.cons_val_zero, Pi.zero_apply, Complex.ofReal_eq_zero,
          div_eq_zero_iff] at h0
        exact hh (h0.resolve_right hd_pos)
      refine ⟨v, hv_ne, ?_⟩
      have hdC : ((1 + h ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos
      ext i
      fin_cases i
      · simp [QC, Q, hmat, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [QC, Q, hmat, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have ht_def : (t : ℂ) = 1 + (1 + (h : ℂ) ^ 2)⁻¹ := by
          dsimp only [t]; push_cast; simp [one_div]
        rw [ht_def] at hμ
        have hdC' : (1 : ℂ) + (h : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd_pos
        field_simp [hdC'] at hμ ⊢
        linear_combination -hμ
  exact ⟨hiff, hn1, hn2, heig _ ((hiff _).mpr (Or.inl rfl)),
    heig _ ((hiff _).mpr (Or.inr rfl))⟩

/-- Algebraic properties of the limiting A-1 eigenvalues $e^{\pm i \pi / 3}$: both are unit-modulus
roots of $\lambda^2 - \lambda + 1 = 0$ satisfying $\lambda^3 = -1$ and $\lambda^6 = 1$. -/
theorem exp_pi_div_three_sixth_root :
    let ωPlus := Complex.exp (Complex.I * Real.pi / 3)
    let ωMinus := Complex.exp (-Complex.I * Real.pi / 3)
    (ωPlus = (1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℂ) / 2) ∧
      ωPlus ^ 2 - ωPlus + 1 = 0 ∧ ωPlus ^ 3 = -1 ∧ ωPlus ^ 6 = 1 ∧ ‖ωPlus‖ = 1) ∧
    (ωMinus = (1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℂ) / 2) ∧
      ωMinus ^ 2 - ωMinus + 1 = 0 ∧ ωMinus ^ 3 = -1 ∧ ωMinus ^ 6 = 1 ∧ ‖ωMinus‖ = 1) := by
  intro ωPlus ωMinus
  have hs3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hargP : Complex.I * (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hargM : -Complex.I * (Real.pi : ℂ) / 3 = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hPlus : ωPlus = (1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
    dsimp only [ωPlus]
    rw [hargP, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hMinus : ωMinus = (1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
    dsimp only [ωMinus]
    rw [hargM, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hqP : ωPlus ^ 2 - ωPlus + 1 = 0 := by
    rw [hPlus]; ring_nf; rw [Complex.I_sq, hs3]; ring
  have hcP : ωPlus ^ 3 = -1 := by
    have hfac : ωPlus ^ 3 + 1 = (ωPlus + 1) * (ωPlus ^ 2 - ωPlus + 1) := by ring
    rw [hqP, mul_zero] at hfac
    linear_combination hfac
  have h6P : ωPlus ^ 6 = 1 := by
    calc ωPlus ^ 6 = (ωPlus ^ 3) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hcP]
      _ = 1 := by norm_num
  have hnP : ‖ωPlus‖ = 1 := by
    dsimp only [ωPlus]; rw [hargP, Complex.norm_exp_ofReal_mul_I]
  have hqM : ωMinus ^ 2 - ωMinus + 1 = 0 := by
    rw [hMinus]; ring_nf; rw [Complex.I_sq, hs3]; ring
  have hcM : ωMinus ^ 3 = -1 := by
    have hfac : ωMinus ^ 3 + 1 = (ωMinus + 1) * (ωMinus ^ 2 - ωMinus + 1) := by ring
    rw [hqM, mul_zero] at hfac
    linear_combination hfac
  have h6M : ωMinus ^ 6 = 1 := by
    calc ωMinus ^ 6 = (ωMinus ^ 3) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hcM]
      _ = 1 := by norm_num
  have hnM : ‖ωMinus‖ = 1 := by
    dsimp only [ωMinus]; rw [hargM, Complex.norm_exp_ofReal_mul_I]
  exact ⟨⟨hPlus, hqP, hcP, h6P, hnP⟩, ⟨hMinus, hqM, hcM, h6M, hnM⟩⟩

/-- Large-step limit of A-1 as $h \to \infty$: the harmonic trace converges to $1$ and the two
eigenvalue branches converge to $e^{i \pi / 3}$ and $e^{-i \pi / 3}$. -/
theorem a1_tendsto_atTop :
    Filter.Tendsto (fun h : ℝ ↦ (decoupledHarmonicMatrix backwardEulerTableau h).trace)
        Filter.atTop (𝓝 1) ∧
      Filter.Tendsto a1EigenvaluePlus Filter.atTop (𝓝 (Complex.exp (Complex.I * Real.pi / 3))) ∧
      Filter.Tendsto a1EigenvalueMinus Filter.atTop (𝓝 (Complex.exp (-Complex.I * Real.pi / 3))) :=
  by
  have h1h2 : Filter.Tendsto (fun h : ℝ ↦ 1 + h ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hinv0 : Filter.Tendsto (fun h : ℝ ↦ 1 / (1 + h ^ 2)) Filter.atTop (𝓝 0) := by
    have hi : Filter.Tendsto (fun h : ℝ ↦ (1 + h ^ 2)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1h2
    simpa only [one_div] using hi
  have htr_lim : Filter.Tendsto (fun h : ℝ ↦ 1 + 1 / (1 + h ^ 2)) Filter.atTop (𝓝 1) := by
    have ha := hinv0.const_add (1 : ℝ)
    rwa [add_zero] at ha
  have htr_eq : (fun h : ℝ ↦ (decoupledHarmonicMatrix backwardEulerTableau h).trace) =
      fun h : ℝ ↦ 1 + 1 / (1 + h ^ 2) := funext fun h ↦ (a1_det_and_trace h).2.2
  have hsqrt : Filter.Tendsto (fun h : ℝ ↦ Real.sqrt (4 - (1 + 1 / (1 + h ^ 2)) ^ 2))
      Filter.atTop (𝓝 (Real.sqrt 3)) := by
    have h4 : Filter.Tendsto (fun h : ℝ ↦ 4 - (1 + 1 / (1 + h ^ 2)) ^ 2)
        Filter.atTop (𝓝 (4 - 1 ^ 2)) :=
      tendsto_const_nhds.sub (htr_lim.pow 2)
    have h3 : (4 : ℝ) - 1 ^ 2 = 3 := by norm_num
    rw [h3] at h4
    exact Real.continuous_sqrt.continuousAt.tendsto.comp h4
  have htC : Filter.Tendsto (fun h : ℝ ↦ ((1 + 1 / (1 + h ^ 2) : ℝ) : ℂ))
      Filter.atTop (𝓝 1) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp htr_lim
    rwa [Complex.ofReal_one] at hc
  have hsC : Filter.Tendsto
      (fun h : ℝ ↦ ((Real.sqrt (4 - (1 + 1 / (1 + h ^ 2)) ^ 2) : ℝ) : ℂ))
      Filter.atTop (𝓝 (Real.sqrt 3 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  obtain ⟨⟨hPlus, _⟩, ⟨hMinus, _⟩⟩ := exp_pi_div_three_sixth_root
  refine ⟨htr_eq ▸ htr_lim, ?_, ?_⟩
  · have hf : a1EigenvaluePlus = fun h : ℝ ↦
        (((1 + 1 / (1 + h ^ 2) : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt (4 - (1 + 1 / (1 + h ^ 2)) ^ 2) : ℝ) : ℂ)) / 2 :=
      funext a1EigenvaluePlus_def
    have hval : (1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℂ) / 2) =
        (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by ring
    rw [hf, hPlus, hval]
    exact (htC.add (hsC.const_mul Complex.I)).div_const (2 : ℂ)
  · have hf : a1EigenvalueMinus = fun h : ℝ ↦
        (((1 + 1 / (1 + h ^ 2) : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt (4 - (1 + 1 / (1 + h ^ 2)) ^ 2) : ℝ) : ℂ)) / 2 :=
      funext a1EigenvalueMinus_def
    have hval : (1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℂ) / 2) =
        (1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by ring
    rw [hf, hMinus, hval]
    exact (htC.sub (hsC.const_mul Complex.I)).div_const (2 : ℂ)

/-! ### 4. Physical-Parameter Matrices $Q^{\mathrm{sym}}, Q^{\mathrm{mid}}, Q^\alpha$ -/

/-- Exact $2 \times 2$ update matrix $Q^{\mathrm{sym}}(h, k, m)$ of symplectic Euler on the 1D
harmonic oscillator $m \ddot{x} = -k x$ in $(x, v)$ coordinates, retaining the $1 / m$ factor in
entry $(1, 0)$. -/
def symplecticEulerMatrix (h k m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 - h ^ 2 * k / m
    | ⟨0, _⟩, ⟨1, _⟩ => h
    | ⟨1, _⟩, ⟨0, _⟩ => -(h * k / m)
    | ⟨1, _⟩, ⟨1, _⟩ => 1

lemma symplecticEulerMatrix_def (h k m : ℝ) :
    symplecticEulerMatrix h k m = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 - h ^ 2 * k / m
      | ⟨0, _⟩, ⟨1, _⟩ => h
      | ⟨1, _⟩, ⟨0, _⟩ => -(h * k / m)
      | ⟨1, _⟩, ⟨1, _⟩ => 1 := by rfl

@[simp, grind =] lemma symplecticEulerMatrix_zero_zero (h k m : ℝ) :
    symplecticEulerMatrix h k m 0 0 = 1 - h ^ 2 * k / m := by rfl

@[simp, grind =] lemma symplecticEulerMatrix_zero_one (h k m : ℝ) :
    symplecticEulerMatrix h k m 0 1 = h := by rfl

@[simp, grind =] lemma symplecticEulerMatrix_one_zero (h k m : ℝ) :
    symplecticEulerMatrix h k m 1 0 = -(h * k / m) := by rfl

@[simp, grind =] lemma symplecticEulerMatrix_one_one (h k m : ℝ) :
    symplecticEulerMatrix h k m 1 1 = 1 := by rfl

/-- Exact $2 \times 2$ update matrix $Q^{\mathrm{mid}}(h, k, m)$ of implicit midpoint / trapezoidal
integration on $m \ddot{x} = -k x$ in $(x, v)$ coordinates, retaining the $1 / m$ factor in entry
$(1, 0)$. -/
def midpointMatrix (h k m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := 1 + h ^ 2 * k / (4 * m)
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (1 - h ^ 2 * k / (4 * m)) / d
    | ⟨0, _⟩, ⟨1, _⟩ => h / d
    | ⟨1, _⟩, ⟨0, _⟩ => -(h * k / m) / d
    | ⟨1, _⟩, ⟨1, _⟩ => (1 - h ^ 2 * k / (4 * m)) / d

lemma midpointMatrix_def (h k m : ℝ) :
    midpointMatrix h k m =
      let d := 1 + h ^ 2 * k / (4 * m)
      Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (1 - h ^ 2 * k / (4 * m)) / d
        | ⟨0, _⟩, ⟨1, _⟩ => h / d
        | ⟨1, _⟩, ⟨0, _⟩ => -(h * k / m) / d
        | ⟨1, _⟩, ⟨1, _⟩ => (1 - h ^ 2 * k / (4 * m)) / d := by rfl

@[simp, grind =] lemma midpointMatrix_zero_zero (h k m : ℝ) :
    midpointMatrix h k m 0 0 =
      (1 - h ^ 2 * k / (4 * m)) / (1 + h ^ 2 * k / (4 * m)) := by rfl

@[simp, grind =] lemma midpointMatrix_zero_one (h k m : ℝ) :
    midpointMatrix h k m 0 1 = h / (1 + h ^ 2 * k / (4 * m)) := by rfl

@[simp, grind =] lemma midpointMatrix_one_zero (h k m : ℝ) :
    midpointMatrix h k m 1 0 = -(h * k / m) / (1 + h ^ 2 * k / (4 * m)) := by rfl

@[simp, grind =] lemma midpointMatrix_one_one (h k m : ℝ) :
    midpointMatrix h k m 1 1 =
      (1 - h ^ 2 * k / (4 * m)) / (1 + h ^ 2 * k / (4 * m)) := by rfl

/-- Exact $2 \times 2$ update matrix $Q^\alpha(h, k, m)$ of A-search on $m \ddot{x} = -k x$ in
$(x, v)$ coordinates, retaining the $1 / m$ factor in entry $(1, 0)$. -/
def aSearchLinearMatrix (h k m α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := 1 + h ^ 2 * k / m
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 / d
    | ⟨0, _⟩, ⟨1, _⟩ => h / d
    | ⟨1, _⟩, ⟨0, _⟩ => -((h * k / m) * (1 + α * (h ^ 2 * k / m))) / d
    | ⟨1, _⟩, ⟨1, _⟩ => (1 + α * (h ^ 2 * k / m)) / d

lemma aSearchLinearMatrix_def (h k m α : ℝ) :
    aSearchLinearMatrix h k m α =
      let d := 1 + h ^ 2 * k / m
      Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1 / d
        | ⟨0, _⟩, ⟨1, _⟩ => h / d
        | ⟨1, _⟩, ⟨0, _⟩ => -((h * k / m) * (1 + α * (h ^ 2 * k / m))) / d
        | ⟨1, _⟩, ⟨1, _⟩ => (1 + α * (h ^ 2 * k / m)) / d := by rfl

@[simp, grind =] lemma aSearchLinearMatrix_zero_zero (h k m α : ℝ) :
    aSearchLinearMatrix h k m α 0 0 = 1 / (1 + h ^ 2 * k / m) := by rfl

@[simp, grind =] lemma aSearchLinearMatrix_zero_one (h k m α : ℝ) :
    aSearchLinearMatrix h k m α 0 1 = h / (1 + h ^ 2 * k / m) := by rfl

@[simp, grind =] lemma aSearchLinearMatrix_one_zero (h k m α : ℝ) :
    aSearchLinearMatrix h k m α 1 0 =
      -((h * k / m) * (1 + α * (h ^ 2 * k / m))) / (1 + h ^ 2 * k / m) := by rfl

@[simp, grind =] lemma aSearchLinearMatrix_one_one (h k m α : ℝ) :
    aSearchLinearMatrix h k m α 1 1 =
      (1 + α * (h ^ 2 * k / m)) / (1 + h ^ 2 * k / m) := by rfl

/-- Step realization of `symplecticEulerMatrix` on $m \ddot{x} = -k x$: for $m \ne 0$, the
symplectic Euler velocity-position update $(x_0, v_0) \mapsto (x_0 + h v_1, v_0 - h k x_0 / m)$
and `symplecticEulerAdjointPRK` in Legendre coordinates both agree with
`symplecticEulerMatrix h k m *ᵥ ![x₀, v₀]`. -/
theorem symplecticEulerMatrix_realization (h k : ℝ) {m : ℝ} (hm : m ≠ 0) (x₀ v₀ : ℝ) :
    let v₁ := v₀ - h * (k * x₀ / m)
    let x₁ := x₀ + h * v₁
    let M : ℝ →L[ℝ] ℝ := m • ContinuousLinearMap.id ℝ ℝ
    let Minv : ℝ →L[ℝ] ℝ := (1 / m) • ContinuousLinearMap.id ℝ ℝ
    symplecticEulerMatrix h k m *ᵥ ![x₀, v₀] = ![x₁, v₁] ∧
      matrixToProdCLM (symplecticEulerMatrix h k m) (x₀, v₀) = (x₁, v₁) ∧
      invLegendreTransformMap Minv
          (symplecticEulerAdjointPRK.stageOut (hamiltonianVecField Minv (fun x ↦ k * x)) h
            (legendreTransformMap M (x₀, v₀)) (fun _ ↦ (x₀, m * v₀ - h * (k * x₀)))) =
        (x₁, v₁) := by
  intro v₁ x₁ M Minv
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x₁, v₁] <;> ring
  · ext <;> simp [x₁, v₁] <;> ring
  · rw [invLegendreTransformMap_def]
    ext
    · simp only [PartitionedButcherTableau.stageOut_fst, Fin.sum_univ_one,
        symplecticEulerAdjointPRK_pos, forwardEulerTableau_weights_apply,
        hamiltonianVecField_apply, legendreTransformMap_apply, M, Minv, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, x₁, v₁]
      field_simp [hm]
    · simp only [PartitionedButcherTableau.stageOut_snd, Fin.sum_univ_one,
        symplecticEulerAdjointPRK_mom, backwardEulerTableau_weights_apply,
        hamiltonianVecField_apply, legendreTransformMap_apply, M, Minv, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, v₁]
      field_simp [hm]; ring

/-- Step realization of `midpointMatrix` on $m \ddot{x} = -k x$: for $m > 0$ and $k \ge 0$, a state
$(x_1, v_1)$ satisfies the implicit midpoint / trapezoidal equations
$x_1 = x_0 + h (v_0 + v_1) / 2$ and $m (v_1 - v_0) = -h k (x_0 + x_1) / 2$ iff
`![x₁, v₁] = midpointMatrix h k m *ᵥ ![x₀, v₀]`. -/
theorem midpointMatrix_realization (h : ℝ) {k m : ℝ} (hm : 0 < m) (hk : 0 ≤ k)
    (x₀ v₀ x₁ v₁ : ℝ) :
    (x₁ = x₀ + h * ((v₀ + v₁) / 2) ∧ m * (v₁ - v₀) = -h * k * ((x₀ + x₁) / 2)) ↔
      ![x₁, v₁] = midpointMatrix h k m *ᵥ ![x₀, v₀] := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hd_pos : 0 < 1 + h ^ 2 * k / (4 * m) := by
    have hnn : 0 ≤ h ^ 2 * k / (4 * m) := div_nonneg (mul_nonneg (sq_nonneg h) hk) (by positivity)
    linarith
  have hd_ne : 1 + h ^ 2 * k / (4 * m) ≠ 0 := hd_pos.ne'
  constructor
  · rintro ⟨hx, hv⟩
    have hv' : v₁ = v₀ - h * k * (x₀ + x₁) / (2 * m) := by
      have h2m : 2 * m ≠ 0 := by positivity
      field_simp [h2m]; linarith
    have hx_eq : x₁ * (1 + h ^ 2 * k / (4 * m)) =
        (1 - h ^ 2 * k / (4 * m)) * x₀ + h * v₀ := by
      rw [hv'] at hx; field_simp [hm_ne] at hx ⊢; linarith
    have hx_sol : x₁ =
        ((1 - h ^ 2 * k / (4 * m)) * x₀ + h * v₀) / (1 + h ^ 2 * k / (4 * m)) :=
      eq_div_of_mul_eq hd_ne hx_eq
    have hv_sol : v₁ =
        (-(h * k / m) * x₀ + (1 - h ^ 2 * k / (4 * m)) * v₀) / (1 + h ^ 2 * k / (4 * m)) := by
      rw [hv', hx_sol]; field_simp [hm_ne, hd_ne]; ring
    rw [funext_iff, Fin.forall_fin_two]
    constructor
    · simp only [Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        midpointMatrix_zero_zero, midpointMatrix_zero_one, Matrix.cons_val_one, hx_sol]
      ring
    · simp only [Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        midpointMatrix_one_zero, midpointMatrix_one_one, Matrix.cons_val_zero, hv_sol]
      ring
  · intro hvec
    have hx_sol : x₁ = (midpointMatrix h k m *ᵥ ![x₀, v₀]) 0 := congrFun hvec 0
    have hv_sol : v₁ = (midpointMatrix h k m *ᵥ ![x₀, v₀]) 1 := congrFun hvec 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, midpointMatrix_zero_zero,
      midpointMatrix_zero_one, midpointMatrix_one_zero, midpointMatrix_one_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hx_sol hv_sol
    rw [hx_sol, hv_sol]
    refine ⟨?_, ?_⟩ <;> field_simp [hm_ne, hd_ne] <;> ring

/-- Step realization of `aSearchLinearMatrix` on $m \ddot{x} = -k x$: for $m > 0$ and $k \ge 0$,
the implicit Euler position equation has unique solution $x_1 = (x_0 + h v_0) / (1 + h^2 k / m)$,
for which `aSearchVelStep` equals `matrixToProdCLM (aSearchLinearMatrix h k m α) (x₀, v₀)` (and
reduces at $k = m = \alpha = 1$ to `decoupledHarmonicMatrix backwardEulerTableau h`). -/
theorem aSearchLinearMatrix_realization (h α : ℝ) {k m : ℝ} (hm : 0 < m) (hk : 0 ≤ k)
    (x₀ v₀ x₁ : ℝ) :
    let Minv : ℝ →L[ℝ] ℝ := (1 / m) • ContinuousLinearMap.id ℝ ℝ
    (x₁ = x₀ + h * (v₀ - h * (k * x₁ / m)) ↔ x₁ = (x₀ + h * v₀) / (1 + h ^ 2 * k / m)) ∧
      (x₁ = x₀ + h * (v₀ - h * (k * x₁ / m)) →
        aSearchVelStep Minv (fun x ↦ k * x) h α x₀ v₀ x₁ =
            matrixToProdCLM (aSearchLinearMatrix h k m α) (x₀, v₀) ∧
          prodToFinTwo (aSearchVelStep Minv (fun x ↦ k * x) h α x₀ v₀ x₁) =
            aSearchLinearMatrix h k m α *ᵥ ![x₀, v₀]) ∧
      aSearchLinearMatrix h 1 1 1 = decoupledHarmonicMatrix backwardEulerTableau h := by
  intro Minv
  have hm_ne : m ≠ 0 := hm.ne'
  have hd_pos : 0 < 1 + h ^ 2 * k / m := by
    have hnn : 0 ≤ h ^ 2 * k / m := div_nonneg (mul_nonneg (sq_nonneg h) hk) hm.le
    linarith
  have hd_ne : 1 + h ^ 2 * k / m ≠ 0 := hd_pos.ne'
  have hiff : x₁ = x₀ + h * (v₀ - h * (k * x₁ / m)) ↔
      x₁ = (x₀ + h * v₀) / (1 + h ^ 2 * k / m) := by
    constructor
    · intro hx
      apply eq_div_of_mul_eq hd_ne
      field_simp [hm_ne] at hx ⊢; linarith
    · rintro rfl
      field_simp [hm_ne, hd_ne]; ring
  refine ⟨hiff, fun hx ↦ ?_, ?_⟩
  · have hx' := hiff.mp hx
    have hstep : aSearchVelStep Minv (fun x ↦ k * x) h α x₀ v₀ x₁ =
        matrixToProdCLM (aSearchLinearMatrix h k m α) (x₀, v₀) := by
      ext
      · simp only [aSearchVelStep_fst, matrixToProdCLM_apply_fst, aSearchLinearMatrix_zero_zero,
          aSearchLinearMatrix_zero_one, hx']
        ring
      · rw [aSearchVelStep_eq_weighted_force]
        simp only [Minv, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          matrixToProdCLM_apply_snd, aSearchLinearMatrix_one_zero, aSearchLinearMatrix_one_one, hx']
        field_simp [hm_ne, hd_ne]; ring
    refine ⟨hstep, ?_⟩
    rw [hstep, prodToFinTwo_matrixToProdCLM]
    congr 1; ext i; fin_cases i <;> rfl
  · rw [(a1_det_and_trace h).1, ← Matrix.ext_iff]
    have h1pos : (1 : ℝ) + h ^ 2 ≠ 0 := by positivity
    simp only [Fin.forall_fin_two, aSearchLinearMatrix_zero_zero, aSearchLinearMatrix_zero_one,
      aSearchLinearMatrix_one_zero, aSearchLinearMatrix_one_one, Matrix.of_apply]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> field_simp [h1pos]

/-- Linear symplecticity, trace formula $2 - \hbar$, and conditional stable-symplecticity range
$0 \le \hbar \le 4$ ($\hbar = h^2 k / m$) of `symplecticEulerMatrix`. -/
theorem symplecticEulerMatrix_stability (h : ℝ) {k m : ℝ} (hm : 0 < m) (hk : 0 < k) :
    let ħ := h ^ 2 * k / m
    (symplecticEulerMatrix h k m).det = 1 ∧
      IsLinearlySymplecticMatrix (symplecticEulerMatrix h k m) ∧
      (symplecticEulerMatrix h k m).trace = 2 - ħ ∧
      (|(symplecticEulerMatrix h k m).trace| ≤ 2 ↔ 0 ≤ ħ ∧ ħ ≤ 4) ∧
      (IsStablySymplecticMatrix (symplecticEulerMatrix h k m) ↔ ħ ≤ 4) := by
  intro ħ
  have hdet : (symplecticEulerMatrix h k m).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [symplecticEulerMatrix_zero_zero, symplecticEulerMatrix_one_one,
      symplecticEulerMatrix_zero_one, symplecticEulerMatrix_one_zero]
    field_simp [hm.ne']; ring
  have htr : (symplecticEulerMatrix h k m).trace = 2 - ħ := by
    rw [Matrix.trace_fin_two]; simp [ħ]; ring
  have hħ_nn : 0 ≤ ħ := div_nonneg (mul_nonneg (sq_nonneg h) hk.le) hm.le
  have habs : |2 - ħ| ≤ 2 ↔ 0 ≤ ħ ∧ ħ ≤ 4 := by
    rw [abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨hdet, hdet, htr, ?_, ?_⟩
  · rwa [htr]
  · simp [IsStablySymplecticMatrix, hdet, htr, habs, hħ_nn]

/-- Unconditional stable symplecticity, corrected trace formula $2(4 - \hbar) / (4 + \hbar)$, and
large-step trace limit $-2$ of `midpointMatrix` for $m > 0, k > 0$ ($\hbar = h^2 k / m$). -/
theorem midpointMatrix_stability {k m : ℝ} (hm : 0 < m) (hk : 0 < k) :
    (∀ h : ℝ,
      let ħ := h ^ 2 * k / m
      (midpointMatrix h k m).det = 1 ∧
        (midpointMatrix h k m).trace = 2 * (4 - ħ) / (4 + ħ) ∧
        |(midpointMatrix h k m).trace| ≤ 2 ∧
        IsStablySymplecticMatrix (midpointMatrix h k m)) ∧
      Filter.Tendsto (fun h : ℝ ↦ (midpointMatrix h k m).trace) Filter.atTop (𝓝 (-2)) := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hall : ∀ h : ℝ,
      let ħ := h ^ 2 * k / m
      (midpointMatrix h k m).det = 1 ∧
        (midpointMatrix h k m).trace = 2 * (4 - ħ) / (4 + ħ) ∧
        |(midpointMatrix h k m).trace| ≤ 2 ∧
        IsStablySymplecticMatrix (midpointMatrix h k m) := fun h ↦ by
    intro ħ
    have hħ_nn : 0 ≤ ħ := div_nonneg (mul_nonneg (sq_nonneg h) hk.le) hm.le
    have h4ħ : 0 < 4 + ħ := by linarith
    have hd : 1 + h ^ 2 * k / (4 * m) = (4 + ħ) / 4 := by
      dsimp only [ħ]; field_simp [hm_ne]
    have hd_ne : 1 + h ^ 2 * k / (4 * m) ≠ 0 := by rw [hd]; positivity
    have hdet : (midpointMatrix h k m).det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [midpointMatrix_zero_zero, midpointMatrix_one_one, midpointMatrix_zero_one,
        midpointMatrix_one_zero]
      field_simp [hd_ne, hm_ne]; ring
    have htr : (midpointMatrix h k m).trace = 2 * (4 - ħ) / (4 + ħ) := by
      rw [Matrix.trace_fin_two]
      simp only [midpointMatrix_zero_zero, midpointMatrix_one_one, hd]
      have hn : 1 - h ^ 2 * k / (4 * m) = (4 - ħ) / 4 := by
        dsimp only [ħ]; field_simp [hm_ne]
      rw [hn]; field_simp [h4ħ.ne']; ring
    have habs : |(midpointMatrix h k m).trace| ≤ 2 := by
      rw [htr, abs_le]
      exact ⟨by rw [le_div_iff₀ h4ħ]; linarith, by rw [div_le_iff₀ h4ħ]; linarith⟩
    exact ⟨hdet, htr, habs, ⟨hdet, habs⟩⟩
  refine ⟨hall, ?_⟩
  have hħ_top : Filter.Tendsto (fun h : ℝ ↦ h ^ 2 * k / m) Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun h : ℝ ↦ h ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
    exact (hpow.atTop_mul_const hk).atTop_div_const hm
  have h4ħ_top : Filter.Tendsto (fun h : ℝ ↦ 4 + h ^ 2 * k / m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 4 hħ_top
  have hrew : (fun h : ℝ ↦ (midpointMatrix h k m).trace) =
      fun h : ℝ ↦ -2 + 16 * (4 + h ^ 2 * k / m)⁻¹ := by
    ext h
    rw [(hall h).2.1]
    have hpos : 4 + h ^ 2 * k / m ≠ 0 := by
      have hnn : 0 ≤ h ^ 2 * k / m := div_nonneg (mul_nonneg (sq_nonneg h) hk.le) hm.le
      linarith
    field_simp [hpos]; ring
  rw [hrew]
  have h0 : Filter.Tendsto (fun h : ℝ ↦ 16 * (4 + h ^ 2 * k / m)⁻¹) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp h4ħ_top).const_mul 16
  simpa using h0.const_add (-2)

/-- Determinant, trace, and discriminant $(\mathrm{Tr}\,Q^\alpha)^2 - 4 \det Q^\alpha$ identities
for `aSearchLinearMatrix` in terms of $\hbar = h^2 k / m$ ($m > 0, k > 0$). -/
theorem aSearchLinearMatrix_det_trace_disc (h α : ℝ) {k m : ℝ} (hm : 0 < m) (hk : 0 < k) :
    let ħ := h ^ 2 * k / m
    (aSearchLinearMatrix h k m α).det = 1 + (α - 1) * ħ / (1 + ħ) ∧
      (aSearchLinearMatrix h k m α).trace = (2 + α * ħ) / (1 + ħ) ∧
      (aSearchLinearMatrix h k m α).trace ^ 2 - 4 * (aSearchLinearMatrix h k m α).det =
        -(4 * ħ + ħ ^ 2 * α * (4 - α)) / (1 + ħ) ^ 2 := by
  intro ħ
  have hħ_nn : 0 ≤ ħ := div_nonneg (mul_nonneg (sq_nonneg h) hk.le) hm.le
  have h1ħ : 1 + ħ ≠ 0 := by linarith
  have hdet : (aSearchLinearMatrix h k m α).det = 1 + (α - 1) * ħ / (1 + ħ) := by
    rw [Matrix.det_fin_two]
    simp only [aSearchLinearMatrix_zero_zero, aSearchLinearMatrix_one_one,
      aSearchLinearMatrix_zero_one, aSearchLinearMatrix_one_zero]
    dsimp only [ħ] at h1ħ ⊢
    field_simp [h1ħ, hm.ne']
    ring
  have htr : (aSearchLinearMatrix h k m α).trace = (2 + α * ħ) / (1 + ħ) := by
    rw [Matrix.trace_fin_two]
    simp only [aSearchLinearMatrix_zero_zero, aSearchLinearMatrix_one_one]
    change 1 / (1 + ħ) + (1 + α * ħ) / (1 + ħ) = (2 + α * ħ) / (1 + ħ)
    field_simp [h1ħ]; ring
  refine ⟨hdet, htr, ?_⟩
  rw [htr, hdet]; field_simp [h1ħ]; ring

/-- For $\alpha \in [0, 4]$ and $m > 0, k > 0$, `aSearchLinearMatrix` has nonpositive discriminant
$(\mathrm{Tr}\,Q^\alpha)^2 - 4 \det Q^\alpha \le 0$ for all $h \in \mathbb{R}$ (strictly negative
whenever $h \ne 0$), and at $\alpha = 1$ is unconditionally stably symplectic. -/
theorem aSearchLinearMatrix_stability_Icc (h : ℝ) {k m : ℝ} (hm : 0 < m) (hk : 0 < k) :
    (∀ α ∈ Set.Icc (0 : ℝ) 4,
      (aSearchLinearMatrix h k m α).trace ^ 2 - 4 * (aSearchLinearMatrix h k m α).det ≤ 0 ∧
        (h ≠ 0 →
          (aSearchLinearMatrix h k m α).trace ^ 2 - 4 * (aSearchLinearMatrix h k m α).det < 0)) ∧
      (aSearchLinearMatrix h k m 1).det = 1 ∧
      (aSearchLinearMatrix h k m 1).trace = 1 + 1 / (1 + h ^ 2 * k / m) ∧
      |(aSearchLinearMatrix h k m 1).trace| ≤ 2 ∧
      IsStablySymplecticMatrix (aSearchLinearMatrix h k m 1) := by
  set ħ := h ^ 2 * k / m
  have hħ_nn : 0 ≤ ħ := div_nonneg (mul_nonneg (sq_nonneg h) hk.le) hm.le
  have h1ħ_pos : 0 < 1 + ħ := by linarith
  refine ⟨fun α hα ↦ ?_, ?_⟩
  · rw [(aSearchLinearMatrix_det_trace_disc h α hm hk).2.2]
    have hprod_nn : 0 ≤ ħ ^ 2 * α * (4 - α) :=
      mul_nonneg (mul_nonneg (sq_nonneg ħ) hα.1) (by linarith [hα.2])
    have hnum_nn : 0 ≤ 4 * ħ + ħ ^ 2 * α * (4 - α) := by linarith
    refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg (1 + ħ)), fun hh ↦ ?_⟩
    have hħ_pos : 0 < ħ := div_pos (mul_pos (sq_pos_of_ne_zero hh) hk) hm
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos h1ħ_pos)
  · obtain ⟨hdet1, htr1, _⟩ := aSearchLinearMatrix_det_trace_disc h 1 hm hk
    have hdet : (aSearchLinearMatrix h k m 1).det = 1 := by simp [hdet1]
    have htr : (aSearchLinearMatrix h k m 1).trace = 1 + 1 / (1 + ħ) := by
      rw [htr1]
      change (2 + 1 * ħ) / (1 + ħ) = 1 + 1 / (1 + ħ)
      field_simp [h1ħ_pos.ne']; ring
    have hle1 : 1 / (1 + ħ) ≤ 1 := div_le_one_of_le₀ (by linarith) h1ħ_pos.le
    have hpos1 : 0 < 1 / (1 + ħ) := div_pos zero_lt_one h1ħ_pos
    have habs : |(aSearchLinearMatrix h k m 1).trace| ≤ 2 := by
      rw [htr, abs_le]; constructor <;> linarith
    exact ⟨hdet, htr, habs, ⟨hdet, habs⟩⟩

/-- Discrepancy witness for `main.tex:1672, 1676, 1681`: at $m = 2, h = 1, k = 1$ ($m > 0, k > 0$),
omitting the $1 / m$ factor in entry $(1, 0)$ yields determinants $3 / 2 \ne 1$, $113 / 81 \ne 1$,
and $4 / 3 \ne 1$ for $Q^{\mathrm{sym}}$, $Q^{\mathrm{mid}}$, and $Q^1$, whereas the exact
mass-scaled matrices have determinant $1$. -/
theorem erratum_missing_inv_mass_det_ne_one :
    let h : ℝ := 1
    let k : ℝ := 1
    let m : ℝ := 2
    let paperQSym : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 - h ^ 2 * k / m | ⟨0, _⟩, ⟨1, _⟩ => h
      | ⟨1, _⟩, ⟨0, _⟩ => -(h * k) | ⟨1, _⟩, ⟨1, _⟩ => 1
    let dMid := 1 + h ^ 2 * k / (4 * m)
    let paperQMid : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (1 - h ^ 2 * k / (4 * m)) / dMid | ⟨0, _⟩, ⟨1, _⟩ => h / dMid
      | ⟨1, _⟩, ⟨0, _⟩ => -(h * k) / dMid | ⟨1, _⟩, ⟨1, _⟩ => (1 - h ^ 2 * k / (4 * m)) / dMid
    let dA := 1 + h ^ 2 * k / m
    let paperQA1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 / dA | ⟨0, _⟩, ⟨1, _⟩ => h / dA
      | ⟨1, _⟩, ⟨0, _⟩ => -(h * k * (1 + h ^ 2 * k / m)) / dA
      | ⟨1, _⟩, ⟨1, _⟩ => (1 + h ^ 2 * k / m) / dA
    (paperQSym.det = 3 / 2 ∧ paperQSym.det ≠ 1) ∧
      (paperQMid.det = 113 / 81 ∧ paperQMid.det ≠ 1) ∧
      (paperQA1.det = 4 / 3 ∧ paperQA1.det ≠ 1) ∧
      (symplecticEulerMatrix h k m).det = 1 ∧
      (midpointMatrix h k m).det = 1 ∧
      (aSearchLinearMatrix h k m 1).det = 1 := by
  intro h k m paperQSym dMid paperQMid dA paperQA1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Matrix.det_fin_two] <;>
    simp [paperQSym, paperQMid, paperQA1, dMid, dA, h, k, m] <;> norm_num

/-- Discrepancy witness for `main.tex:1677`: at $h = k = m = 1$ ($\hbar = 1$),
`(midpointMatrix 1 1 1).trace = 6 / 5 = 2 * (4 - 1) / (4 + 1)`, whereas the un-divided product
`2 * (4 - 1) * (4 + 1)` equals $30 > 2$. -/
theorem erratum_midpoint_trace_missing_slash :
    (midpointMatrix 1 1 1).trace = 6 / 5 ∧
      (midpointMatrix 1 1 1).trace = 2 * (4 - (1 : ℝ)) / (4 + 1) ∧
      (midpointMatrix 1 1 1).trace ≠ 2 * (4 - (1 : ℝ)) * (4 + 1) := by
  rw [Matrix.trace_fin_two]
  simp
  norm_num

end Papers.arxiv_2602_08094
