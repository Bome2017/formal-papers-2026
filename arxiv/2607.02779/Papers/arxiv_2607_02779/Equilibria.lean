module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2607_02779.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Travelling-Wave Equilibria, Linearization, and Hamiltonian at Zero Speed

This file formalizes the phase-plane equilibrium and linear stability analysis in Section 2.2 of
Georgia R. Weatherley, Adrianne L. Jenner, and Michael C. Dallaston,
*Invading and receding travelling waves of the Fisher-KPP equation with a mass-conserving,
moving boundary* (`arXiv:2607.02779`):

1. **Equilibria and Jacobian**: `twVectorField_eq_zero_iff`, the `2 × 2` Jacobian matrix
   `twJacobian`, its continuous linear map `twJacobianCLM`, `twJacobianCLM_eq_prodMatrixCLM`
   identifying it with `ODE.prodMatrixCLM`, and `hasFDerivAt_twVectorField`.
2. **Saddle at `(1, 0)`**: eigenvalues `saddlePosEig` (`> 0`) and `saddleNegEig` (`< 0`),
   eigenvectors, and nonlinear Lyapunov instability `not_isLyapunovStable_twVectorField_one` via
   `ODE.not_isLyapunovStable_of_contDiffAt_det_neg`.
3. **Five-regime classification at `(0, 0)`**: stable node (`c ≥ 2`), stable spiral (`0 < c < 2`),
   center (`c = 0`), unstable spiral (`-2 < c < 0`), unstable node (`c ≤ -2`), Hurwitz charpoly
   equivalence `origin_charpoly_hurwitz_iff`, and local asymptotic stability
   `isLocallyAsymptoticallyStable_twVectorField_zero` for `c > 0`.
4. **Hamiltonian at `c = 0`**: exact first integral `hamiltonianZero` and conservation
   `hasDerivAt_hamiltonianZero_eq_zero` along `IsTravellingWaveODE 0 U`.

## Main declarations

* `Papers.arxiv_2607_02779.twVectorField_eq_zero_iff`
* `Papers.arxiv_2607_02779.twJacobian`, `Papers.arxiv_2607_02779.twJacobianCLM`,
  `Papers.arxiv_2607_02779.twJacobianCLM_eq_prodMatrixCLM`,
  `Papers.arxiv_2607_02779.hasFDerivAt_twVectorField`
* `Papers.arxiv_2607_02779.saddlePosEig`, `Papers.arxiv_2607_02779.saddleNegEig`,
  `Papers.arxiv_2607_02779.not_isLyapunovStable_twVectorField_one`
* `Papers.arxiv_2607_02779.originEigPlus`, `Papers.arxiv_2607_02779.originEigMinus`,
  `Papers.arxiv_2607_02779.originComplexEig`,
  `Papers.arxiv_2607_02779.origin_charpoly_hurwitz_iff`,
  `Papers.arxiv_2607_02779.isLocallyAsymptoticallyStable_twVectorField_zero`
* `Papers.arxiv_2607_02779.hamiltonianZero`,
  `Papers.arxiv_2607_02779.deriv_hamiltonianZero_eq_zero`

## Source correspondence

* Equilibria and five-regime stability classification: Section 2.2.
* Zero-speed Hamiltonian: Section 2.2 / 2.4 (`c = 0`).

## Formalization Notes

None.
-/

public section

open Filter Topology Matrix

namespace Papers.arxiv_2607_02779

/-! ### 1. Equilibria, Jacobian, and canonical ODE bridges -/

/-- The equilibria of the travelling-wave phase-plane vector field `twVectorField c` are precisely
`(0, 0)` and `(1, 0)` for every wave speed `c ∈ ℝ`. -/
@[simp]
theorem twVectorField_eq_zero_iff (c : ℝ) (p : ℝ × ℝ) :
    twVectorField c p = (0, 0) ↔ p = (0, 0) ∨ p = (1, 0) := by
  rcases p with ⟨U, W⟩
  simp only [twVectorField_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h2⟩
    have hmul : U * (1 - U) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with rfl | h1
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- The `2 × 2` Jacobian matrix of `twVectorField c` at `(U, W)`:
`[[0, 1], [2 U - 1, -c]]`. -/
def twJacobian (c U : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 2 * U - 1
    | 1, 1 => -c

@[simp] lemma twJacobian_00 (c U : ℝ) : twJacobian c U 0 0 = 0 := by rfl
@[simp] lemma twJacobian_01 (c U : ℝ) : twJacobian c U 0 1 = 1 := by rfl
@[simp] lemma twJacobian_10 (c U : ℝ) : twJacobian c U 1 0 = 2 * U - 1 := by rfl
@[simp] lemma twJacobian_11 (c U : ℝ) : twJacobian c U 1 1 = -c := by rfl

/-- The linear map on `ℝ × ℝ` represented by `twJacobian c U`. -/
def twJacobianCLM (c U : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((2 * U - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-c) • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
lemma twJacobianCLM_apply (c U : ℝ) (v : ℝ × ℝ) :
    twJacobianCLM c U v =
      (twJacobian c U 0 0 * v.1 + twJacobian c U 0 1 * v.2,
       twJacobian c U 1 0 * v.1 + twJacobian c U 1 1 * v.2) := by
  ext <;> simp [twJacobianCLM, twJacobian]

/-- Identification of `twJacobianCLM c U` with `ODE.prodMatrixCLM (twJacobian c U)`. -/
theorem twJacobianCLM_eq_prodMatrixCLM (c U : ℝ) :
    twJacobianCLM c U = ODE.prodMatrixCLM (twJacobian c U) := by
  exact ContinuousLinearMap.ext fun v ↦ by simp [twJacobianCLM_apply, ODE.prodMatrixCLM_apply]

/-- Exact Fréchet derivative of `twVectorField c` at any point `p = (U, W)`. -/
theorem hasFDerivAt_twVectorField (c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (twVectorField c) (twJacobianCLM c p.1) p := by
  have hfn : twVectorField c = fun q : ℝ × ℝ ↦ (q.2, -c * q.2 - q.1 * (1 - q.1)) := by
    ext q <;> simp
  rw [hfn]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have h2a : HasFDerivAt (fun q : ℝ × ℝ ↦ -c * q.2)
      ((-c) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd.const_mul (-c)
  have h2b : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * (1 - q.1))
      ((1 - 2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1)
        (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
      have hneg : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        hf1.neg
      have hadd := hneg.add_const (1 : ℝ)
      have hfun : (fun q : ℝ × ℝ ↦ -q.1 + 1) = (fun q : ℝ × ℝ ↦ 1 - q.1) := by
        ext q; ring
      rwa [hfun] at hadd
    have hmul := hf1.mul hf2
    have hclm : p.1 • (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (1 - p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ =
        (1 - 2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      ext <;> simp
      ring
    rwa [hclm] at hmul
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ -c * q.2 - q.1 * (1 - q.1))
      ((2 * p.1 - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-c) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hsub := h2a.sub h2b
    have hclm : (-c) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (1 - 2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ =
        (2 * p.1 - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-c) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      ext <;> simp
    rwa [hclm] at hsub
  have hprod := h1.prodMk h2
  convert hprod using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp [twJacobianCLM_apply]

@[simp]
theorem det_twJacobian (c U : ℝ) : (twJacobian c U).det = 1 - 2 * U := by
  rw [Matrix.det_fin_two]
  simp only [twJacobian_00, twJacobian_01, twJacobian_10, twJacobian_11]
  ring

@[simp]
theorem trace_twJacobian (c U : ℝ) : (twJacobian c U).trace = -c := by
  rw [Matrix.trace_fin_two]
  simp only [twJacobian_00, twJacobian_11, zero_add]

/-- Characterization of complex eigenvalues of `twJacobian c U` via `ODE.IsPlanarCharRoot`:
`μ` is a root of the characteristic polynomial of `twJacobian c U` if and only if
`μ² + c μ + (1 - 2 U) = 0`. -/
theorem twJacobian_charpoly_iff (c U : ℝ) (μ : ℂ) :
    ((twJacobian c U).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ ^ 2 + (c : ℂ) * μ + ((1 - 2 * U : ℝ) : ℂ) = 0 := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    twJacobian_00, twJacobian_01, twJacobian_10, twJacobian_11]
  have heq : μ ^ 2 - ((0 + -c : ℝ) : ℂ) * μ + ((0 * -c - 1 * (2 * U - 1) : ℝ) : ℂ) =
      μ ^ 2 + (c : ℂ) * μ + ((1 - 2 * U : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq]

/-! ### 2. Linearization at `(1, 0)` (universal saddle) -/

theorem det_twJacobian_one (c : ℝ) : (twJacobian c 1).det = -1 := by
  rw [det_twJacobian]
  norm_num

theorem trace_twJacobian_one (c : ℝ) : (twJacobian c 1).trace = -c :=
  trace_twJacobian c 1

/-- Positive (unstable) eigenvalue of `twJacobian c 1` at the saddle `(1, 0)`:
`μ₊(c) = (-c + √(c² + 4)) / 2`. -/
noncomputable def saddlePosEig (c : ℝ) : ℝ :=
  (-c + Real.sqrt (c ^ 2 + 4)) / 2

/-- Negative (stable) eigenvalue of `twJacobian c 1` at the saddle `(1, 0)`:
`μ₋(c) = (-c - √(c² + 4)) / 2`. -/
noncomputable def saddleNegEig (c : ℝ) : ℝ :=
  (-c - Real.sqrt (c ^ 2 + 4)) / 2

lemma saddlePosEig_def (c : ℝ) : saddlePosEig c = (-c + Real.sqrt (c ^ 2 + 4)) / 2 := by rfl
lemma saddleNegEig_def (c : ℝ) : saddleNegEig c = (-c - Real.sqrt (c ^ 2 + 4)) / 2 := by rfl

/-- `saddlePosEig c` is strictly positive for every `c ∈ ℝ`. -/
theorem saddlePosEig_pos (c : ℝ) : 0 < saddlePosEig c := by
  rw [saddlePosEig_def]
  have hlt : c < Real.sqrt (c ^ 2 + 4) := by
    have h1 : c ^ 2 < c ^ 2 + 4 := by linarith
    have h2 : |c| < Real.sqrt (c ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg c) h1
    exact lt_of_le_of_lt (le_abs_self c) h2
  linarith

/-- `saddleNegEig c` is strictly negative for every `c ∈ ℝ`. -/
theorem saddleNegEig_neg (c : ℝ) : saddleNegEig c < 0 := by
  rw [saddleNegEig_def]
  have hlt : -c < Real.sqrt (c ^ 2 + 4) := by
    have h1 : (-c) ^ 2 < c ^ 2 + 4 := by nlinarith
    have h2 : |-c| < Real.sqrt (c ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg (-c)) h1
    exact lt_of_le_of_lt (le_abs_self (-c)) h2
  linarith

theorem saddlePosEig_charEq (c : ℝ) :
    saddlePosEig c ^ 2 + c * saddlePosEig c - 1 = 0 := by
  rw [saddlePosEig_def]
  have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
  nlinarith

theorem saddleNegEig_charEq (c : ℝ) :
    saddleNegEig c ^ 2 + c * saddleNegEig c - 1 = 0 := by
  rw [saddleNegEig_def]
  have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
  nlinarith

theorem saddlePosEig_add_saddleNegEig (c : ℝ) :
    saddlePosEig c + saddleNegEig c = -c := by
  rw [saddlePosEig_def, saddleNegEig_def]
  ring

theorem saddlePosEig_mul_saddleNegEig (c : ℝ) :
    saddlePosEig c * saddleNegEig c = -1 := by
  rw [saddlePosEig_def, saddleNegEig_def]
  have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Helper for eigenvector verification of `twJacobian c U`: a vector `![1, lam]` is an
eigenvector with eigenvalue `lam` whenever `lam^2 + c * lam + (1 - 2 * U) = 0`. -/
private lemma twJacobian_mulVec_eq_smul {c U lam : ℝ}
    (hchar : lam ^ 2 + c * lam + (1 - 2 * U) = 0) :
    twJacobian c U *ᵥ ![1, lam] = lam • ![1, lam] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
    have h10 : twJacobian c U ⟨1, by omega⟩ 0 = 2 * U - 1 := rfl
    have h11 : twJacobian c U ⟨1, by omega⟩ 1 = -c := rfl
    have hv1 : (![1, lam] : Fin 2 → ℝ) ⟨1, by omega⟩ = lam := rfl
    rw [h10, h11, hv1]
    linarith

/-- `(1, saddlePosEig c)` is an eigenvector of `twJacobian c 1` with positive eigenvalue
`saddlePosEig c`. -/
theorem twJacobian_one_mulVec_posEig (c : ℝ) :
    twJacobian c 1 *ᵥ ![1, saddlePosEig c] = saddlePosEig c • ![1, saddlePosEig c] :=
  twJacobian_mulVec_eq_smul (by linarith [saddlePosEig_charEq c])

/-- `(1, saddleNegEig c)` is an eigenvector of `twJacobian c 1` with negative eigenvalue
`saddleNegEig c`. -/
theorem twJacobian_one_mulVec_negEig (c : ℝ) :
    twJacobian c 1 *ᵥ ![1, saddleNegEig c] = saddleNegEig c • ![1, saddleNegEig c] :=
  twJacobian_mulVec_eq_smul (by linarith [saddleNegEig_charEq c])

/-- **Nonlinear saddle instability at `(1, 0)`**: for every wave speed `c ∈ ℝ`, the equilibrium
`(1, 0)` of `twVectorField c` is not Lyapunov stable. -/
theorem not_isLyapunovStable_twVectorField_one (c : ℝ) :
    ¬ ODE.IsLyapunovStable (twVectorField c) (1, 0) := by
  have hf0 : twVectorField c (1, 0) = 0 := by
    change twVectorField c (1, 0) = (0, 0)
    rw [twVectorField_eq_zero_iff]
    exact Or.inr rfl
  have hc1 : ContDiffAt ℝ 1 (twVectorField c) (1, 0) := by
    have hfn : twVectorField c = fun q : ℝ × ℝ ↦ (q.2, -c * q.2 - q.1 * (1 - q.1)) := by
      ext q <;> simp
    rw [hfn]
    have hsnd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.2) := contDiff_snd
    have hfst : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ -c * q.2 - q.1 * (1 - q.1)) :=
      (contDiff_const.mul hsnd).sub (hfst.mul (contDiff_const.sub hfst))
    exact (hsnd.prodMk h2).contDiffAt
  have hf' : HasFDerivAt (twVectorField c) (ODE.prodMatrixCLM (twJacobian c 1)) (1, 0) := by
    rw [← twJacobianCLM_eq_prodMatrixCLM]
    exact hasFDerivAt_twVectorField c (1, 0)
  have hdet : (twJacobian c 1).det < 0 := by
    rw [det_twJacobian_one]
    norm_num
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg hf0 hc1 hf' hdet

/-! ### 3. Linearization at `(0, 0)` (five-regime stability classification) -/

theorem det_twJacobian_zero (c : ℝ) : (twJacobian c 0).det = 1 := by
  rw [det_twJacobian]
  norm_num

theorem trace_twJacobian_zero (c : ℝ) : (twJacobian c 0).trace = -c :=
  trace_twJacobian c 0

/-- All complex eigenvalues of `twJacobian c 0` lie in the open left half-plane (`μ.re < 0`)
if and only if `c > 0`. -/
theorem origin_charpoly_hurwitz_iff (c : ℝ) :
    (∀ μ : ℂ, ((twJacobian c 0).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) ↔ 0 < c := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, trace_twJacobian_zero, det_twJacobian_zero]
  constructor <;> intro h
  · linarith [h.1]
  · exact ⟨by linarith, zero_lt_one⟩

/-- **Nonlinear asymptotic stability at `(0, 0)` for `c > 0`**: for every positive wave speed
`c > 0`, the equilibrium `(0, 0)` of `twVectorField c` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_twVectorField_zero {c : ℝ} (hc : 0 < c) :
    ODE.IsLocallyAsymptoticallyStable (twVectorField c) (0, 0) := by
  have hf0 : twVectorField c (0, 0) = 0 := by
    change twVectorField c (0, 0) = (0, 0)
    rw [twVectorField_eq_zero_iff]
    exact Or.inl rfl
  have hf' : HasFDerivAt (twVectorField c) (ODE.prodMatrixCLM (twJacobian c 0)) (0, 0) := by
    rw [← twJacobianCLM_eq_prodMatrixCLM]
    exact hasFDerivAt_twVectorField c (0, 0)
  have htr : (twJacobian c 0).trace < 0 := by
    rw [trace_twJacobian_zero]
    linarith
  have hdet : 0 < (twJacobian c 0).det := by
    rw [det_twJacobian_zero]
    exact zero_lt_one
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hf0 hf' htr hdet

/-- Larger real eigenvalue of `twJacobian c 0` in the node regimes `|c| ≥ 2`:
`λ₊(c) = (-c + √(c² - 4)) / 2`. -/
noncomputable def originEigPlus (c : ℝ) : ℝ :=
  (-c + Real.sqrt (c ^ 2 - 4)) / 2

/-- Smaller real eigenvalue of `twJacobian c 0` in the node regimes `|c| ≥ 2`:
`λ₋(c) = (-c - √(c² - 4)) / 2`. -/
noncomputable def originEigMinus (c : ℝ) : ℝ :=
  (-c - Real.sqrt (c ^ 2 - 4)) / 2

lemma originEigPlus_def (c : ℝ) :
    originEigPlus c = (-c + Real.sqrt (c ^ 2 - 4)) / 2 := by rfl
lemma originEigMinus_def (c : ℝ) :
    originEigMinus c = (-c - Real.sqrt (c ^ 2 - 4)) / 2 := by rfl

/-- Complex conjugate eigenvalues of `twJacobian c 0` in the spiral/center regime `|c| ≤ 2`:
`(-c / 2) ± (√(4 - c²) / 2) I`. -/
noncomputable def originComplexEig (c : ℝ) (s : ℝ) : ℂ :=
  ⟨-c / 2, s * Real.sqrt (4 - c ^ 2) / 2⟩

lemma originComplexEig_re (c s : ℝ) : (originComplexEig c s).re = -c / 2 := by rfl
lemma originComplexEig_im (c s : ℝ) :
    (originComplexEig c s).im = s * Real.sqrt (4 - c ^ 2) / 2 := by
  rfl

/-- Characteristic equation `λ² + c λ + 1 = 0` for `originEigPlus c` when `c² ≥ 4`. -/
theorem originEigPlus_charEq {c : ℝ} (hc : 4 ≤ c ^ 2) :
    originEigPlus c ^ 2 + c * originEigPlus c + 1 = 0 := by
  rw [originEigPlus_def]
  have hsq : Real.sqrt (c ^ 2 - 4) ^ 2 = c ^ 2 - 4 := Real.sq_sqrt (by linarith)
  nlinarith

/-- Characteristic equation `λ² + c λ + 1 = 0` for `originEigMinus c` when `c² ≥ 4`. -/
theorem originEigMinus_charEq {c : ℝ} (hc : 4 ≤ c ^ 2) :
    originEigMinus c ^ 2 + c * originEigMinus c + 1 = 0 := by
  rw [originEigMinus_def]
  have hsq : Real.sqrt (c ^ 2 - 4) ^ 2 = c ^ 2 - 4 := Real.sq_sqrt (by linarith)
  nlinarith

/-- Eigenvector equation at `(0, 0)` for `originEigPlus c` when `c² ≥ 4`. -/
theorem twJacobian_zero_mulVec_eigPlus {c : ℝ} (hc : 4 ≤ c ^ 2) :
    twJacobian c 0 *ᵥ ![1, originEigPlus c] = originEigPlus c • ![1, originEigPlus c] :=
  twJacobian_mulVec_eq_smul (by linarith [originEigPlus_charEq hc])

/-- Eigenvector equation at `(0, 0)` for `originEigMinus c` when `c² ≥ 4`. -/
theorem twJacobian_zero_mulVec_eigMinus {c : ℝ} (hc : 4 ≤ c ^ 2) :
    twJacobian c 0 *ᵥ ![1, originEigMinus c] = originEigMinus c • ![1, originEigMinus c] :=
  twJacobian_mulVec_eq_smul (by linarith [originEigMinus_charEq hc])

/-- **Regime 1 (`c ≥ 2`, stable node at `(0, 0)`)**: both eigenvalues are real and strictly
negative, `originEigMinus c ≤ originEigPlus c < 0`, and both eigenvectors have slope strictly
greater than `-c` (preventing trajectories approaching `(0, 0)` from intersecting `W = -c U`). -/
theorem origin_stable_node {c : ℝ} (hc : 2 ≤ c) :
    -c < originEigMinus c ∧ originEigMinus c ≤ originEigPlus c ∧ originEigPlus c < 0 ∧
    originEigMinus c ^ 2 + c * originEigMinus c + 1 = 0 ∧
    originEigPlus c ^ 2 + c * originEigPlus c + 1 = 0 := by
  have hc4 : 4 ≤ c ^ 2 := by nlinarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (c ^ 2 - 4) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt (c ^ 2 - 4) < c := by
    have hlt : c ^ 2 - 4 < c ^ 2 := by linarith
    have hsq := Real.sqrt_lt_sqrt (by linarith : 0 ≤ c ^ 2 - 4) hlt
    rwa [Real.sqrt_sq (by linarith : 0 ≤ c)] at hsq
  refine ⟨?_, ?_, ?_, originEigMinus_charEq hc4, originEigPlus_charEq hc4⟩
  · rw [originEigMinus_def]; linarith
  · rw [originEigMinus_def, originEigPlus_def]; linarith
  · rw [originEigPlus_def]; linarith

/-- Characteristic equation `λ² + c λ + 1 = 0` for the complex conjugate roots
`originComplexEig c (±1)` when `c² ≤ 4`. -/
theorem originComplexEig_charEq {c : ℝ} (hc : c ^ 2 ≤ 4) {s : ℝ} (hs : s ^ 2 = 1) :
    originComplexEig c s ^ 2 + (c : ℂ) * originComplexEig c s + 1 = 0 := by
  have hsq : Real.sqrt (4 - c * c) * Real.sqrt (4 - c * c) = 4 - c * c :=
    Real.mul_self_sqrt (by nlinarith)
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
      Complex.ofReal_re, Complex.ofReal_im, originComplexEig_re, originComplexEig_im]
    have hprod : s * Real.sqrt (4 - c * c) / 2 * (s * Real.sqrt (4 - c * c) / 2) =
        (s ^ 2 * (Real.sqrt (4 - c * c) * Real.sqrt (4 - c * c))) / 4 := by ring
    rw [hprod, hs, hsq]
    ring
  · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im,
      Complex.ofReal_re, Complex.ofReal_im, originComplexEig_re, originComplexEig_im]
    ring

/-- **Regime 2 (`0 < c < 2`, stable spiral at `(0, 0)`)**: the characteristic polynomial
`λ² + c λ + 1` has complex conjugate roots with strictly negative real part `-c / 2 < 0` and
nonzero imaginary parts `± √(4 - c²) / 2`. -/
theorem origin_stable_spiral {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    (originComplexEig c 1).re < 0 ∧
    (originComplexEig c 1).im ≠ 0 ∧
    (originComplexEig c (-1)).re < 0 ∧
    (originComplexEig c (-1)).im ≠ 0 ∧
    originComplexEig c 1 ^ 2 + (c : ℂ) * originComplexEig c 1 + 1 = 0 ∧
    originComplexEig c (-1) ^ 2 + (c : ℂ) * originComplexEig c (-1) + 1 = 0 := by
  have hc4 : c ^ 2 < 4 := by nlinarith
  have hrad : 0 < Real.sqrt (4 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_, originComplexEig_charEq hc4.le (by norm_num),
    originComplexEig_charEq hc4.le (by norm_num)⟩
  · simp only [originComplexEig_re]; linarith
  · simp only [originComplexEig_im, one_mul]; exact ne_of_gt (half_pos hrad)
  · simp only [originComplexEig_re]; linarith
  · simp only [originComplexEig_im]; linarith

/-- **Regime 3 (`c = 0`, center at `(0, 0)`)**: the characteristic roots are `± I`. -/
theorem origin_center :
    originComplexEig 0 1 = Complex.I ∧
    originComplexEig 0 (-1) = -Complex.I ∧
    originComplexEig 0 1 ^ 2 + 1 = 0 ∧
    originComplexEig 0 (-1) ^ 2 + 1 = 0 := by
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : originComplexEig 0 1 = Complex.I := by
    apply Complex.ext
    · simp [originComplexEig_re]
    · simp [originComplexEig_im, hsqrt4]
  have h2 : originComplexEig 0 (-1) = -Complex.I := by
    apply Complex.ext
    · simp [originComplexEig_re]
    · simp [originComplexEig_im, hsqrt4]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1]; simp
  · rw [h2]; simp

/-- **Regime 4 (`-2 < c < 0`, unstable spiral at `(0, 0)`)**: the characteristic polynomial
`λ² + c λ + 1` has complex conjugate roots with strictly positive real part `-c / 2 > 0` and
nonzero imaginary parts `± √(4 - c²) / 2`. -/
theorem origin_unstable_spiral {c : ℝ} (hc2 : -2 < c) (hc0 : c < 0) :
    0 < (originComplexEig c 1).re ∧
    (originComplexEig c 1).im ≠ 0 ∧
    0 < (originComplexEig c (-1)).re ∧
    (originComplexEig c (-1)).im ≠ 0 ∧
    originComplexEig c 1 ^ 2 + (c : ℂ) * originComplexEig c 1 + 1 = 0 ∧
    originComplexEig c (-1) ^ 2 + (c : ℂ) * originComplexEig c (-1) + 1 = 0 := by
  have hc4 : c ^ 2 < 4 := by nlinarith
  have hrad : 0 < Real.sqrt (4 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_, originComplexEig_charEq hc4.le (by norm_num),
    originComplexEig_charEq hc4.le (by norm_num)⟩
  · simp only [originComplexEig_re]; linarith
  · simp only [originComplexEig_im, one_mul]; exact ne_of_gt (half_pos hrad)
  · simp only [originComplexEig_re]; linarith
  · simp only [originComplexEig_im]; linarith

/-- **Regime 5 (`c ≤ -2`, unstable node at `(0, 0)`)**: both eigenvalues are real and strictly
positive, `0 < originEigMinus c ≤ originEigPlus c`. -/
theorem origin_unstable_node {c : ℝ} (hc : c ≤ -2) :
    0 < originEigMinus c ∧ originEigMinus c ≤ originEigPlus c ∧
    originEigMinus c ^ 2 + c * originEigMinus c + 1 = 0 ∧
    originEigPlus c ^ 2 + c * originEigPlus c + 1 = 0 := by
  have hc4 : 4 ≤ c ^ 2 := by nlinarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (c ^ 2 - 4) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt (c ^ 2 - 4) < -c := by
    have hlt : c ^ 2 - 4 < (-c) ^ 2 := by nlinarith
    have hsq := Real.sqrt_lt_sqrt (by linarith : 0 ≤ c ^ 2 - 4) hlt
    rwa [Real.sqrt_sq (by linarith : 0 ≤ -c)] at hsq
  refine ⟨?_, ?_, originEigMinus_charEq hc4, originEigPlus_charEq hc4⟩
  · rw [originEigMinus_def]; linarith
  · rw [originEigMinus_def, originEigPlus_def]; linarith

/-! ### 4. Exact Hamiltonian first integral at `c = 0` -/

/-- The Hamiltonian first integral of the `c = 0` travelling-wave system `U'' + U(1 - U) = 0`:
`H(U, W) = W² / 2 + U² / 2 - U³ / 3`. -/
noncomputable def hamiltonianZero (U W : ℝ) : ℝ :=
  W ^ 2 / 2 + U ^ 2 / 2 - U ^ 3 / 3

lemma hamiltonianZero_def (U W : ℝ) :
    hamiltonianZero U W = W ^ 2 / 2 + U ^ 2 / 2 - U ^ 3 / 3 := by
  rfl

@[simp]
lemma hamiltonianZero_zero : hamiltonianZero 0 0 = 0 := by
  simp [hamiltonianZero]

@[simp]
lemma hamiltonianZero_one_zero : hamiltonianZero 1 0 = 1 / 6 := by
  rw [hamiltonianZero_def]
  norm_num

/-- Along any solution `U` of the `c = 0` travelling-wave ODE `U'' = -U(1 - U)`, the Hamiltonian
`hamiltonianZero (U z) (deriv U z)` has zero derivative at every `z ≤ 0`. -/
theorem hasDerivAt_hamiltonianZero_eq_zero {U : ℝ → ℝ} (hode : IsTravellingWaveODE 0 U)
    {z : ℝ} (hz : z ≤ 0) :
    HasDerivAt (fun s ↦ hamiltonianZero (U s) (deriv U s)) 0 z := by
  obtain ⟨hU, hW⟩ := (isTravellingWaveODE_iff 0 U).mp hode z hz
  have h1 : HasDerivAt (fun s ↦ deriv U s ^ 2 / 2)
      (deriv U z * (-0 * deriv U z - U z * (1 - U z))) z := by
    have hp := (hW.pow 2).div_const 2
    convert hp using 1
    ring
  have h2 : HasDerivAt (fun s ↦ U s ^ 2 / 2) (U z * deriv U z) z := by
    have hp := (hU.pow 2).div_const 2
    convert hp using 1
    ring
  have h3 : HasDerivAt (fun s ↦ U s ^ 3 / 3) (U z ^ 2 * deriv U z) z := by
    have hp := (hU.pow 3).div_const 3
    convert hp using 1
    ring
  have hcomb : HasDerivAt (fun s ↦ hamiltonianZero (U s) (deriv U s))
      (deriv U z * (-0 * deriv U z - U z * (1 - U z)) + U z * deriv U z - U z ^ 2 * deriv U z) z :=
    (h1.add h2).sub h3
  have hzero : deriv U z * (-0 * deriv U z - U z * (1 - U z)) + U z * deriv U z -
      U z ^ 2 * deriv U z = 0 := by ring
  rwa [hzero] at hcomb

/-- Along any solution `U` of the `c = 0` travelling-wave ODE, the derivative of
`z ↦ hamiltonianZero (U z) (deriv U z)` vanishes identically on `(-∞, 0]`. -/
theorem deriv_hamiltonianZero_eq_zero {U : ℝ → ℝ} (hode : IsTravellingWaveODE 0 U)
    {z : ℝ} (hz : z ≤ 0) :
    deriv (fun s ↦ hamiltonianZero (U s) (deriv U s)) z = 0 :=
  (hasDerivAt_hamiltonianZero_eq_zero hode hz).deriv

end Papers.arxiv_2607_02779
