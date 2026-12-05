module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.CalabiYau.Monodromy.Symplectic
public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Yukawa
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.LogCosine
public import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
public import PaperLib.Analysis.SpecialFunctions.TrigBernoulliReciprocal
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2605_19552.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirror Periods, Multicovering, and Constant-Map Free Energies

Formalization of Section 2 (§2.1–2.2) and Appendix A of `arXiv:2605.19552v3`:
1. Symplectic form conjugation of `sigmaStd` to `cySymplecticMatrix`, Picard–Lefschetz conifold
   monodromy (`L1010`), and hypergeometric Picard–Fuchs operators (§2.1).
2. Large-volume periods `piLVClassical`, Griffiths transversality, Yukawa match (`X5`) (§2.1).
3. Multicovering `\eqref{multicover}`, Kähler covariant derivative weight covariance
   (`\eqref{eq:hae}`), Schwinger `\eqref{3371}`, and `polyFreeEnergy` / `polyFreeEnergy1` (§2.2,
   App. A).

## Main declarations
- `sigmaPerm_transpose_mul_sigmaStd_mul_sigmaPerm`, `picardLefschetzMonodromy`,
  `picardLefschetzMonodromy_symplectic_sigmaStd`, `hypergeometricPFApply`,
  `quinticPicardFuchsPoly_eq_hypergeometric`, `polyPrepotential0`, `lagrangianConePeriod`,
  `piLVClassical`, `quintic_yukawa_match_X5`, `sincRatioSeries`, `recipSinSqRegSeries`,
  `schwinger_oneLoop_series_expansion`, `multicoverGWFromGV`, `polyFreeEnergy1`,
  `kahlerCovariantDeriv`, `kahlerCovariantDeriv_gauge_transform`,
  `polyFreeEnergy_eq_zeta_regularized`, `schwinger_conifold_gap_coeff`.

## Source correspondence
- `DTgrowthpap_v3.tex` (`arXiv:2605.19552v3`), `\eqref{eq:hypergeom}`–`\eqref{Fgap}`, and
  Appendix `\ref{sec_Schwinger}` (`\eqref{3371}`–`\eqref{Fgap2}`).

## Formalization notes
- `\eqref{kzzz}` (`DTgrowthpap_v3.tex`, §2.1) vs `\eqref{eq:Griffithtransversality}`: reversing the
  wedge order flips `(∂³Π)ᵀ Σ Π = -Πᵀ Σ ∂³Π`.
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter Matrix MeasureTheory
open scoped Topology

/-! ### 1. Symplectic Form Conjugation and Hypergeometric Picard–Fuchs Operator -/

section SymplecticEquivalence

open scoped Polynomial

/-- The signed permutation matrix `sigmaPerm R` is symmetric. -/
@[simp] theorem sigmaPerm_transpose (R : Type*) [Ring R] : (sigmaPerm R)ᵀ = sigmaPerm R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaPerm_def]

/-- `sigmaPerm R` is an involution: `sigmaPerm R * sigmaPerm R = 1`. -/
@[simp] theorem sigmaPerm_mul_self (R : Type*) [Ring R] : sigmaPerm R * sigmaPerm R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, sigmaPerm_def]

/-- `sigmaPerm R` has determinant `-1` (swap of indices `2 ↔ 3`). -/
@[simp] theorem sigmaPerm_det (R : Type*) [CommRing R] : (sigmaPerm R).det = -1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [sigmaPerm_def, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

/-- `sigmaStd R` is skew-symmetric: `(sigmaStd R)ᵀ = -sigmaStd R`. -/
@[simp] theorem sigmaStd_transpose (R : Type*) [Ring R] : (sigmaStd R)ᵀ = -sigmaStd R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaStd_def]

/-- `sigmaStd R` squares to `-1`. -/
@[simp] theorem sigmaStd_sq (R : Type*) [Ring R] : sigmaStd R * sigmaStd R = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, sigmaStd_def]

/-- `sigmaStd R` has determinant `1`. -/
@[simp] theorem sigmaStd_det (R : Type*) [CommRing R] : (sigmaStd R).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [sigmaStd_def, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

/-- Exact conjugation equivalence between `sigmaStd` and `AlgebraicGeometry.cySymplecticMatrix`. -/
theorem sigmaPerm_transpose_mul_sigmaStd_mul_sigmaPerm (R : Type*) [Ring R] :
    (sigmaPerm R)ᵀ * sigmaStd R * sigmaPerm R = AlgebraicGeometry.cySymplecticMatrix R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four,
    sigmaPerm_def, sigmaStd_def, AlgebraicGeometry.cySymplecticMatrix_def, Function.swap]

/-- `M` preserves `sigmaStd R` iff `sigmaPerm R * M * sigmaPerm R` is symplectic. -/
theorem isSymplectic_sigmaStd_iff (R : Type*) [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    Mᵀ * sigmaStd R * M = sigmaStd R ↔
      AlgebraicGeometry.IsSymplecticMatrix R (sigmaPerm R * M * sigmaPerm R) := by
  rw [AlgebraicGeometry.isSymplecticMatrix_iff, ← sigmaPerm_transpose_mul_sigmaStd_mul_sigmaPerm R]
  have hp := sigmaPerm_transpose R; have hpp := sigmaPerm_mul_self R
  have hconj : (sigmaPerm R * M * sigmaPerm R)ᵀ * ((sigmaPerm R)ᵀ * sigmaStd R * sigmaPerm R) *
      (sigmaPerm R * M * sigmaPerm R) = sigmaPerm R * (Mᵀ * sigmaStd R * M) * sigmaPerm R := by
    simp only [Matrix.transpose_mul, hp, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (sigmaPerm R) (sigmaPerm R), hpp, one_mul,
      ← Matrix.mul_assoc (sigmaPerm R) (sigmaPerm R), hpp, one_mul]
  rw [hconj, hp]; refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hinv (A : Matrix (Fin 4) (Fin 4) R) :
      sigmaPerm R * (sigmaPerm R * A * sigmaPerm R) * sigmaPerm R = A := by
    rw [Matrix.mul_assoc (sigmaPerm R) _ (sigmaPerm R),
      Matrix.mul_assoc (sigmaPerm R * A) (sigmaPerm R) (sigmaPerm R), hpp, mul_one,
      ← Matrix.mul_assoc (sigmaPerm R) (sigmaPerm R) A, hpp, one_mul]
  simpa [hinv] using congrArg (fun X ↦ sigmaPerm R * X * sigmaPerm R) h

/-- Coordinate evaluation of `u ⬝ᵥ sigmaStd R *ᵥ v`. -/
@[simp] theorem dotProduct_sigmaStd_mulVec {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    u ⬝ᵥ (sigmaStd R *ᵥ v) = u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, sigmaStd_def]; ring

/-- The `sigmaStd` pairing is alternating. -/
theorem dotProduct_sigmaStd_mulVec_self {R : Type*} [CommRing R] (u : Fin 4 → R) :
    u ⬝ᵥ (sigmaStd R *ᵥ u) = 0 := by simp; ring

/-- The `sigmaStd` pairing is skew-symmetric. -/
theorem dotProduct_sigmaStd_mulVec_skew {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    v ⬝ᵥ (sigmaStd R *ᵥ u) = -(u ⬝ᵥ (sigmaStd R *ᵥ v)) := by simp; ring

/-- Left polynomial factor `∏_{k=1}^4 (X + a_k)` of `\eqref{eq:hypergeom}`. -/
@[expose] noncomputable def hypergeometricPFLeftPoly (M : HypergeometricCYModel) :
    Polynomial ℂ :=
  Hypergeometric.hypergeometricPolyLeft (fun k ↦ (M.exponents k : ℂ))

/-- Definitional unfolding of `hypergeometricPFLeftPoly`. -/
theorem hypergeometricPFLeftPoly_def (M : HypergeometricCYModel) :
    hypergeometricPFLeftPoly M =
      Hypergeometric.hypergeometricPolyLeft (fun k ↦ (M.exponents k : ℂ)) := rfl

/-- Hypergeometric Picard–Fuchs operator `\eqref{eq:hypergeom}`:
`𝒟 f(z) = θ_z⁴ f(z) - μ⁻¹ z ∏_{k=1}^4 (θ_z + a_k) f(z)`. -/
@[expose] noncomputable def hypergeometricPFApply (M : HypergeometricCYModel) (f : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  Hypergeometric.iterEulerThetaOp 4 f z -
    (M.muInv : ℂ) * z * Hypergeometric.evalThetaOp (hypergeometricPFLeftPoly M) f z

/-- Definitional unfolding of `hypergeometricPFApply`. -/
theorem hypergeometricPFApply_def (M : HypergeometricCYModel) (f : ℂ → ℂ) (z : ℂ) :
    hypergeometricPFApply M f z = Hypergeometric.iterEulerThetaOp 4 f z -
      (M.muInv : ℂ) * z * Hypergeometric.evalThetaOp (hypergeometricPFLeftPoly M) f z := rfl

private lemma iterEulerThetaOp_comp_const_mul {c : ℂ} (hc : c ≠ 0) :
    ∀ (k : ℕ) (f : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z →
      Hypergeometric.iterEulerThetaOp k (fun w ↦ f (c * w)) (c⁻¹ * z) =
        Hypergeometric.iterEulerThetaOp k f z
  | 0, _, _, _ => by simp [Hypergeometric.iterEulerThetaOp_zero, ← mul_assoc, mul_inv_cancel₀ hc]
  | k + 1, f, z, hf => by
    have hcz : c * (c⁻¹ * z) = z := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    have hscale : (fun w ↦ Hypergeometric.iterEulerThetaOp k (fun u ↦ f (c * u)) w) =ᶠ[𝓝 (c⁻¹ * z)]
        fun w ↦ Hypergeometric.iterEulerThetaOp k f (c * w) := by
      have hc0 : ContinuousAt (fun w : ℂ ↦ c * w) (c⁻¹ * z) :=
        continuousAt_const.mul continuousAt_id
      filter_upwards [hc0.preimage_mem_nhds ((isOpen_analyticAt ℂ f).mem_nhds (by simpa [hcz]))]
        with w hw
      simpa [show c⁻¹ * (c * w) = w by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]] using
        iterEulerThetaOp_comp_const_mul hc k f (c * w) hw
    have hd : deriv (fun w ↦ Hypergeometric.iterEulerThetaOp k f (c * w)) (c⁻¹ * z) =
        c * deriv (Hypergeometric.iterEulerThetaOp k f) z := by
      have hdiff : DifferentiableAt ℂ (Hypergeometric.iterEulerThetaOp k f) (c * (c⁻¹ * z)) := by
        simpa [hcz] using (Hypergeometric.analyticAt_iterEulerThetaOp k hf).differentiableAt
      have hcomp := hdiff.hasDerivAt.comp (c⁻¹ * z) ((hasDerivAt_id (c⁻¹ * z)).const_mul c)
      rw [mul_one, mul_comm _ c] at hcomp; simpa [Function.comp_def, hcz] using hcomp.deriv
    rw [Hypergeometric.iterEulerThetaOp_succ, Hypergeometric.iterEulerThetaOp_succ,
      Hypergeometric.eulerThetaOp_apply, Hypergeometric.eulerThetaOp_apply, hscale.deriv_eq, hd,
      ← mul_assoc, show c⁻¹ * z * c = z by rw [mul_comm, hcz]]

/-- For analytic `f`, `hypergeometricPFApply M f z` equals `Hypergeometric.hypergeometricDiffOp`
evaluated at `w = μ⁻¹ z` with `α = M.exponents` and `β = (1, 1, 1, 1)`. -/
theorem hypergeometricPFApply_eq_hypergeometricDiffOp (M : HypergeometricCYModel)
    {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    hypergeometricPFApply M f z =
      Hypergeometric.hypergeometricDiffOp (fun k ↦ (M.exponents k : ℂ)) (fun _ ↦ (1 : ℂ))
        (fun w ↦ f ((M.muInv : ℂ)⁻¹ * w)) ((M.muInv : ℂ) * z) := by
  have hmu : (M.muInv : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr M.muInv_pos.ne')
  have hright : Hypergeometric.hypergeometricPolyRight (fun _ : Fin 4 ↦ (1 : ℂ)) =
      Polynomial.X ^ 4 := by simp [Hypergeometric.hypergeometricPolyRight_def, pow_succ]
  rw [hypergeometricPFApply_def, Hypergeometric.hypergeometricDiffOp_apply, hright,
    Hypergeometric.evalThetaOp_X_pow, ← show ((M.muInv : ℂ)⁻¹)⁻¹ * z = (M.muInv : ℂ) * z by
      rw [inv_inv], iterEulerThetaOp_comp_const_mul hmu 4 f z hf,
    Hypergeometric.evalThetaOp_def, Hypergeometric.evalThetaOp_def, Polynomial.sum,
    Polynomial.sum, hypergeometricPFLeftPoly_def]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [iterEulerThetaOp_comp_const_mul hmu k f z hf]

/-- Rescaling `hypergeometricPFLeftPoly X5` by `μ⁻¹ = 5⁵` yields `quinticPicardFuchsPoly`. -/
theorem quinticPicardFuchsPoly_eq_hypergeometric :
    Polynomial.C (X5.muInv : ℂ) * hypergeometricPFLeftPoly X5 =
      AlgebraicGeometry.quinticPicardFuchsPoly.map (Int.castRingHom ℂ) := by
  rw [hypergeometricPFLeftPoly_def, Hypergeometric.hypergeometricPolyLeft_def,
    AlgebraicGeometry.quinticPicardFuchsPoly_def, Fin.prod_univ_four]
  have hmu : (X5.muInv : ℂ) = 5 ^ 5 := by simp [X5_muInv]; norm_num
  have he : (X5.exponents 0 : ℂ) = 1 / 5 ∧ (X5.exponents 1 : ℂ) = 2 / 5 ∧
      (X5.exponents 2 : ℂ) = 3 / 5 ∧ (X5.exponents 3 : ℂ) = 4 / 5 := by simp [X5_exponents]
  have hlin (a : ℂ) : Polynomial.C (5 : ℂ) * (Polynomial.X + Polynomial.C (a / 5)) =
      5 * Polynomial.X + Polynomial.C a := by
    rw [mul_add, ← map_mul, mul_div_cancel₀ _ (by norm_num : (5 : ℂ) ≠ 0)]; rfl
  rw [hmu, he.1, he.2.1, he.2.2.1, he.2.2.2, show (5 : ℂ) ^ 5 = 5 * 5 * 5 * 5 * 5 by norm_num]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_one,
    Polynomial.map_X, map_mul]
  rw [show Polynomial.C (5 : ℂ) * Polynomial.C 5 * Polynomial.C 5 * Polynomial.C 5 *
      Polynomial.C 5 * ((Polynomial.X + Polynomial.C (1 / 5)) *
        (Polynomial.X + Polynomial.C (2 / 5)) * (Polynomial.X + Polynomial.C (3 / 5)) *
        (Polynomial.X + Polynomial.C (4 / 5))) =
      (Polynomial.C (5 : ℂ) * (Polynomial.X + Polynomial.C (1 / 5))) *
        (Polynomial.C (5 : ℂ) * (Polynomial.X + Polynomial.C (2 / 5))) *
        (Polynomial.C (5 : ℂ) * (Polynomial.X + Polynomial.C (3 / 5))) *
        (Polynomial.C (5 : ℂ) * (Polynomial.X + Polynomial.C (4 / 5))) * Polynomial.C 5 by ring,
    hlin 1, hlin 2, hlin 3, hlin 4]
  simp only [map_ofNat, map_one]; ring

end SymplecticEquivalence

/-! ### 2. Classical Large-Volume Periods, Griffiths Transversality, and Genus-0 Multicovering -/

section LargeVolumePeriods

/-- Classical polynomial genus-`0` prepotential `\eqref{F0}`. -/
@[expose] noncomputable def polyPrepotential0 (M : HypergeometricCYModel) (zeta3 t : ℂ) : ℂ :=
  (M.kappa : ℂ) / 6 * t ^ 3 - (M.sigma : ℂ) / 2 * t ^ 2 - (M.c2 : ℂ) / 24 * t -
    (M.eulerChar : ℂ) * zeta3 / (2 * (2 * (Real.pi : ℂ) * Complex.I) ^ 3)

/-- Definitional unfolding of `polyPrepotential0`. -/
theorem polyPrepotential0_def (M : HypergeometricCYModel) (zeta3 t : ℂ) :
    polyPrepotential0 M zeta3 t =
      (M.kappa : ℂ) / 6 * t ^ 3 - (M.sigma : ℂ) / 2 * t ^ 2 - (M.c2 : ℂ) / 24 * t -
        (M.eulerChar : ℂ) * zeta3 / (2 * (2 * (Real.pi : ℂ) * Complex.I) ^ 3) := rfl

/-- Constant term `ℱ^{(0)}_{pol}(0) = -χ ζ(3) / (2 (2πi)³)`. -/
@[simp] theorem polyPrepotential0_zero (M : HypergeometricCYModel) (zeta3 : ℂ) :
    polyPrepotential0 M zeta3 0 =
      -(M.eulerChar : ℂ) * zeta3 / (2 * (2 * (Real.pi : ℂ) * Complex.I) ^ 3) := by
  simp [polyPrepotential0_def, neg_div]

/-- First derivative `∂_t ℱ^{(0)}_{pol}(t) = (κ/2) t² - σ t - c₂ / 24`. -/
@[simp] theorem deriv_polyPrepotential0 (M : HypergeometricCYModel) (zeta3 t : ℂ) :
    deriv (polyPrepotential0 M zeta3) t =
      (M.kappa : ℂ) / 2 * t ^ 2 - (M.sigma : ℂ) * t - (M.c2 : ℂ) / 24 :=
  (((((hasDerivAt_pow 3 t).const_mul ((M.kappa : ℂ) / 6)).sub
    ((hasDerivAt_pow 2 t).const_mul ((M.sigma : ℂ) / 2))).sub
    ((hasDerivAt_id t).const_mul ((M.c2 : ℂ) / 24))).sub (hasDerivAt_const t _)).congr_deriv
    (by push_cast; ring) |>.deriv

/-- Second derivative `∂_t² ℱ^{(0)}_{pol}(t) = κ t - σ`. -/
@[simp] theorem iteratedDeriv_two_polyPrepotential0 (M : HypergeometricCYModel) (zeta3 t : ℂ) :
    iteratedDeriv 2 (polyPrepotential0 M zeta3) t = (M.kappa : ℂ) * t - (M.sigma : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_polyPrepotential0 M zeta3)]
  exact (((((hasDerivAt_pow 2 t).const_mul ((M.kappa : ℂ) / 2)).sub
    ((hasDerivAt_id t).const_mul (M.sigma : ℂ))).sub
    (hasDerivAt_const t ((M.c2 : ℂ) / 24))).congr_deriv (by push_cast; ring)).deriv

/-- Third derivative `∂_t³ ℱ^{(0)}_{pol}(t) = κ`. -/
@[simp] theorem iteratedDeriv_three_polyPrepotential0 (M : HypergeometricCYModel) (zeta3 t : ℂ) :
    iteratedDeriv 3 (polyPrepotential0 M zeta3) t = (M.kappa : ℂ) := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_two_polyPrepotential0 M zeta3)]; simp

/-- Homogeneous Lagrangian-cone period vector
`Π(t) = X⁰(t) • (2 F(t) - t ∂_t F(t), ∂_t F(t), 1, t)`. -/
@[expose] noncomputable def lagrangianConePeriod (X0 F : ℂ → ℂ) (t : ℂ) : Fin 4 → ℂ :=
  X0 t • ![2 * F t - t * deriv F t, deriv F t, 1, t]

/-- Definitional unfolding of `lagrangianConePeriod`. -/
theorem lagrangianConePeriod_def (X0 F : ℂ → ℂ) (t : ℂ) :
    lagrangianConePeriod X0 F t = X0 t • ![2 * F t - t * deriv F t, deriv F t, 1, t] := rfl

private lemma contDiffAt_iteratedDeriv {F : ℂ → ℂ} {s : ℂ} :
    ∀ (k m : ℕ) {n : ℕ}, k + m ≤ n → ContDiffAt ℂ n F s → ContDiffAt ℂ m (iteratedDeriv k F) s
  | 0, _, _, hkm, hF => by simpa [iteratedDeriv_zero] using hF.of_le (by exact_mod_cast (by omega))
  | k + 1, m, _, hkm, hF => by
    rw [iteratedDeriv_succ]
    exact (contDiffAt_iteratedDeriv k (m + 1) (by omega) hF).derivWithin
      (by exact_mod_cast le_rfl)

private lemma hasDerivAt_iteratedDeriv {F : ℂ → ℂ} {s : ℂ} (hF : ContDiffAt ℂ 4 F s)
    {k : ℕ} (hk : k ≤ 3) : HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F s) s := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv k 1 (n := 4) (by omega) hF).differentiableAt
    (by decide)).hasDerivAt

private lemma contDiffAt_lagrangianConeBase {F : ℂ → ℂ} {t : ℂ} (hF : ContDiffAt ℂ 4 F t) :
    ContDiffAt ℂ 3 (fun s : ℂ ↦ ![2 * F s - s * deriv F s, deriv F s, (1 : ℂ), s]) t := by
  have hF' : ContDiffAt ℂ 3 (deriv F) t := by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv 1 3 (n := 4) (by omega) hF
  refine contDiffAt_pi.mpr fun i ↦ ?_; fin_cases i
  · exact (contDiffAt_const.mul (hF.of_le (by decide))).sub (contDiffAt_id.mul hF')
  · exact hF'
  · exact contDiffAt_const
  · exact contDiffAt_id

private lemma iteratedDeriv_pi_apply {n : ℕ} {g : ℂ → Fin 4 → ℂ} {t : ℂ}
    (hg : ContDiffAt ℂ n g t) (i : Fin 4) :
    iteratedDeriv n g t i = iteratedDeriv n (fun s ↦ g s i) t := by
  let p : (Fin 4 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) i
  have hp := congrArg (fun f ↦ f fun _ ↦ (1 : ℂ)) (p.iteratedFDeriv_comp_left hg (i := n) le_rfl)
  simpa [p, iteratedDeriv, Function.comp_def, ContinuousLinearMap.proj_apply] using hp.symm

/-- **Griffiths transversality** (`\eqref{eq:Griffithtransversality}`) and **Yukawa coupling**
(`Π(t)ᵀ Σ ∂_t³ Π(t) = X⁰(t)² ∂_t³ F(t)`) for `lagrangianConePeriod X0 F`. -/
theorem lagrangianConePeriod_symp_iteratedDeriv {X0 F : ℂ → ℂ} {t : ℂ}
    (hX : ContDiffAt ℂ 3 X0 t) (hF : ContDiffAt ℂ 4 F t) :
    (lagrangianConePeriod X0 F t ⬝ᵥ (sigmaStd ℂ *ᵥ lagrangianConePeriod X0 F t) = 0) ∧
    (lagrangianConePeriod X0 F t ⬝ᵥ (sigmaStd ℂ *ᵥ deriv (lagrangianConePeriod X0 F) t) = 0) ∧
    (lagrangianConePeriod X0 F t ⬝ᵥ
      (sigmaStd ℂ *ᵥ iteratedDeriv 2 (lagrangianConePeriod X0 F) t) = 0) ∧
    (lagrangianConePeriod X0 F t ⬝ᵥ
      (sigmaStd ℂ *ᵥ iteratedDeriv 3 (lagrangianConePeriod X0 F) t) =
      X0 t ^ 2 * iteratedDeriv 3 F t) := by
  let v : ℂ → Fin 4 → ℂ := fun s ↦ ![2 * F s - s * deriv F s, deriv F s, 1, s]
  have hv_cd := contDiffAt_lagrangianConeBase hF
  have hpi_cd : ContDiffAt ℂ 3 (lagrangianConePeriod X0 F) t :=
    contDiffAt_pi.mpr fun i ↦ hX.mul ((contDiffAt_pi.mp hv_cd) i)
  have hd_sub {s : ℂ} (hs : ContDiffAt ℂ 4 F s) :
      HasDerivAt (fun u ↦ v u 0) (deriv F s - s * iteratedDeriv 2 F s) s := by
    have h0 : HasDerivAt F (deriv F s) s := by
      simpa [iteratedDeriv_zero, iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv hs (k := 0) (by decide)
    have h1 : HasDerivAt (deriv F) (iteratedDeriv 2 F s) s := by
      simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hs (k := 1) (by decide)
    exact ((h0.const_mul 2).sub ((hasDerivAt_id s).mul h1)).congr_deriv (by simp; ring)
  have hd_d2 {s : ℂ} (hs : ContDiffAt ℂ 4 F s) :
      iteratedDeriv 2 (fun u ↦ v u 0) s = -s * iteratedDeriv 3 F s := by
    have heq : deriv (fun u ↦ v u 0) =ᶠ[𝓝 s] fun u ↦ deriv F u - u * iteratedDeriv 2 F u :=
      (hs.eventually (by simp)).mono fun u hu ↦ (hd_sub hu).deriv
    have h1 : HasDerivAt (deriv F) (iteratedDeriv 2 F s) s := by
      simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hs (k := 1) (by decide)
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
    exact ((h1.sub ((hasDerivAt_id s).mul
      (hasDerivAt_iteratedDeriv hs (k := 2) (by decide)))).congr_deriv (by simp)).deriv
  have hv0_d1 : iteratedDeriv 1 (fun u ↦ v u 0) t = deriv F t - t * iteratedDeriv 2 F t := by
    rw [iteratedDeriv_one]; exact (hd_sub hF).deriv
  have hv0_d3 : iteratedDeriv 3 (fun u ↦ v u 0) t =
      -iteratedDeriv 3 F t - t * iteratedDeriv 4 F t := by
    have heq : iteratedDeriv 2 (fun u ↦ v u 0) =ᶠ[𝓝 t] fun s ↦ -s * iteratedDeriv 3 F s :=
      (hF.eventually (by simp)).mono fun s hs ↦ hd_d2 hs
    rw [iteratedDeriv_succ, heq.deriv_eq]
    exact (((hasDerivAt_id t).neg.mul (hasDerivAt_iteratedDeriv hF (k := 3) le_rfl)).congr_deriv
      (by simp; ring)).deriv
  have hv1 (k : ℕ) : iteratedDeriv k (fun u ↦ v u 1) t = iteratedDeriv (k + 1) F t := by
    change iteratedDeriv k (deriv F) t = iteratedDeriv (k + 1) F t; rw [← iteratedDeriv_succ']
  have hv2 (k : ℕ) (hk : 1 ≤ k) : iteratedDeriv k (fun u ↦ v u 2) t = 0 := by
    cases k with | zero => omega | succ _ => simp [v, iteratedDeriv_const]
  have hv3_1 : iteratedDeriv 1 (fun u ↦ v u 3) t = 1 := by simp [v, iteratedDeriv_one]
  have hv3_2 : iteratedDeriv 2 (fun u ↦ v u 3) t = 0 := by simp [v, iteratedDeriv_succ]
  have hv3_3 : iteratedDeriv 3 (fun u ↦ v u 3) t = 0 := by simp [v, iteratedDeriv_succ]
  have hpi_d (k : ℕ) (hk : k ≤ 3) (i : Fin 4) : iteratedDeriv k (lagrangianConePeriod X0 F) t i =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * iteratedDeriv j X0 t *
        iteratedDeriv (k - j) (fun s ↦ v s i) t := by
    rw [iteratedDeriv_pi_apply (hpi_cd.of_le (by exact_mod_cast hk)) i]
    have hm := iteratedDeriv_mul (hX.of_le (by exact_mod_cast hk))
      ((contDiffAt_pi.mp (hv_cd.of_le (by exact_mod_cast hk))) i)
    have heq : (fun s ↦ lagrangianConePeriod X0 F s i) = X0 * fun s ↦ v s i := rfl
    rw [heq]; dsimp only [v] at hm ⊢; rw [hm]
  have h0123 (i : Fin 4) : lagrangianConePeriod X0 F t i = X0 t * v t i := rfl
  refine ⟨dotProduct_sigmaStd_mulVec_self _, ?_, ?_, ?_⟩
  · rw [dotProduct_sigmaStd_mulVec, ← iteratedDeriv_one]
    simp only [h0123, hpi_d 1 (by decide), Finset.sum_range_succ, Nat.choose, Nat.sub_zero,
      Nat.sub_self, iteratedDeriv_zero, hv0_d1, hv1 1, hv2 1 le_rfl, hv3_1]
    simp [v]; ring
  · rw [dotProduct_sigmaStd_mulVec]
    simp only [h0123, hpi_d 2 (by decide), Finset.sum_range_succ, Nat.choose, Nat.sub_zero,
      Nat.sub_self, iteratedDeriv_zero, hd_d2 hF, hv0_d1, hv1 1, hv1 2, hv2 1 le_rfl,
      hv2 2 (by decide), hv3_1, hv3_2]
    simp [v]; ring
  · rw [dotProduct_sigmaStd_mulVec]
    simp only [h0123, hpi_d 3 (by decide), Finset.sum_range_succ, Nat.choose, Nat.sub_zero,
      Nat.sub_self, iteratedDeriv_zero, hv0_d3, hd_d2 hF, hv0_d1, hv1 1, hv1 2, hv1 3,
      hv2 1 le_rfl, hv2 2 (by decide), hv2 3 (by decide), hv3_1, hv3_2, hv3_3]
    simp [v]; ring

/-- Coordinate-change Griffiths transversality and Yukawa rescaling `\eqref{eq:kttt2}`. -/
theorem lagrangianConePeriod_yukawa_rescaling {X0 F t : ℂ → ℂ} {z : ℂ}
    (hX : ContDiffAt ℂ 3 X0 (t z)) (hF : ContDiffAt ℂ 4 F (t z)) (ht : ContDiffAt ℂ 3 t z)
    (hX0 : X0 (t z) ≠ 0) (ht' : deriv t z ≠ 0) :
    let piVec : ℂ → Fin 4 → ℂ := fun w ↦ lagrangianConePeriod X0 F (t w)
    (piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ piVec z) = 0) ∧
    (piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ deriv piVec z) = 0) ∧
    (piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 2 piVec z) = 0) ∧
    (iteratedDeriv 3 F (t z) = (1 / X0 (t z)) ^ 2 * (deriv t z)⁻¹ ^ 3 *
      (piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 3 piVec z))) := by
  intro piVec; set L := lagrangianConePeriod X0 F
  have hpi_cd : ContDiffAt ℂ 3 L (t z) :=
    contDiffAt_pi.mpr fun i ↦ hX.mul ((contDiffAt_pi.mp (contDiffAt_lagrangianConeBase hF)) i)
  obtain ⟨h0, h1, h2, h3⟩ := lagrangianConePeriod_symp_iteratedDeriv hX hF
  have hd1 : deriv (L ∘ t) z = deriv t z • deriv L (t z) :=
    ((hpi_cd.differentiableAt (by decide)).hasDerivAt.scomp z
      (ht.differentiableAt (by decide)).hasDerivAt).deriv
  have hd2 := iteratedDeriv_scomp_two (hpi_cd.of_le (by decide)) (ht.of_le (by decide))
  have hd3 := iteratedDeriv_scomp_three hpi_cd ht
  refine ⟨h0, ?_, ?_, ?_⟩
  · change L (t z) ⬝ᵥ (sigmaStd ℂ *ᵥ deriv (L ∘ t) z) = 0
    rw [hd1, Matrix.mulVec_smul, dotProduct_smul, h1, smul_zero]
  · change L (t z) ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 2 (L ∘ t) z) = 0
    rw [hd2, Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_smul, dotProduct_smul,
      Matrix.mulVec_smul, dotProduct_smul, h2, h1, smul_zero, smul_zero, add_zero]
  · have hpair3 : L (t z) ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 3 (L ∘ t) z) =
        deriv t z ^ 3 * (X0 (t z) ^ 2 * iteratedDeriv 3 F (t z)) := by
      rw [hd3, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add,
        Matrix.mulVec_smul, dotProduct_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        Matrix.mulVec_smul, dotProduct_smul, h3, h2, h1]; simp [smul_eq_mul]
    change iteratedDeriv 3 F (t z) = (1 / X0 (t z)) ^ 2 * (deriv t z)⁻¹ ^ 3 *
      (L (t z) ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 3 (L ∘ t) z))
    rw [hpair3]; field_simp [hX0, ht']

/-- Classical MUM Frobenius period basis `ϖ^{LV}_{cl}(z) = (1, log z, (log z)²/2, (log z)³/6)`. -/
@[expose] noncomputable def varpiLVClassical (z : ℂ) : Fin 4 → ℂ :=
  ![1, Complex.log z, Complex.log z ^ 2 / 2, Complex.log z ^ 3 / 6]

/-- Definitional unfolding of `varpiLVClassical`. -/
theorem varpiLVClassical_def (z : ℂ) :
    varpiLVClassical z = ![1, Complex.log z, Complex.log z ^ 2 / 2, Complex.log z ^ 3 / 6] := rfl

/-- Classical large-volume integral period vector `Π^{LV}_{cl}(z) = T^{LV} ϖ^{LV}_{cl}(z)`. -/
@[expose] noncomputable def piLVClassical (M : HypergeometricCYModel) (zeta3 z : ℂ) : Fin 4 → ℂ :=
  largeVolumeTransMatrix M zeta3 *ᵥ varpiLVClassical z

/-- Definitional unfolding of `piLVClassical`. -/
theorem piLVClassical_def (M : HypergeometricCYModel) (zeta3 z : ℂ) :
    piLVClassical M zeta3 z = largeVolumeTransMatrix M zeta3 *ᵥ varpiLVClassical z := rfl

/-- Exact match between `piLVClassical` and `lagrangianConePeriod` of `polyPrepotential0` in
`t(z) = log(z) / (2πi)` (`\eqref{def:integralperiods}` ↔ `\eqref{F0}`). -/
theorem piLVClassical_eq_lagrangianConePeriod (M : HypergeometricCYModel) (zeta3 z : ℂ) :
    piLVClassical M zeta3 z =
      lagrangianConePeriod (fun _ ↦ (2 * (Real.pi : ℂ) * Complex.I) ^ 3)
        (polyPrepotential0 M zeta3) (Complex.log z / (2 * (Real.pi : ℂ) * Complex.I)) := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  ext i; fin_cases i
  · simp [piLVClassical_def, largeVolumeTransMatrix_def, varpiLVClassical_def,
      lagrangianConePeriod_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      deriv_polyPrepotential0, polyPrepotential0_def]
    field_simp [hc]; ring
  · simp [piLVClassical_def, largeVolumeTransMatrix_def, varpiLVClassical_def,
      lagrangianConePeriod_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      deriv_polyPrepotential0, polyPrepotential0_def]
    field_simp [hc]; ring
  · simp [piLVClassical_def, largeVolumeTransMatrix_def, varpiLVClassical_def,
      lagrangianConePeriod_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      deriv_polyPrepotential0, polyPrepotential0_def]
  · simp [piLVClassical_def, largeVolumeTransMatrix_def, varpiLVClassical_def,
      lagrangianConePeriod_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      deriv_polyPrepotential0, polyPrepotential0_def]
    field_simp [hpi, Complex.I_ne_zero]; simp [Complex.I_sq]

/-- Classical Griffiths transversality, `\eqref{eq:normalizationkappa}`, `\eqref{eq:kttt2}`, and
the `\eqref{kzzz}` wedge-order sign relation for `piLVClassical M zeta3 z`. -/
theorem piLVClassical_griffiths_and_yukawa (M : HypergeometricCYModel) (zeta3 : ℂ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    let piVec := piLVClassical M zeta3
    (piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ piVec z) = 0) ∧
    (piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ deriv piVec z) = 0) ∧
    (piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 2 piVec z) = 0) ∧
    (piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 3 piVec z) =
      (2 * (Real.pi : ℂ) * Complex.I) ^ 3 * (M.kappa : ℂ) / z ^ 3) ∧
    (iteratedDeriv 3 piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ piVec z) =
      -((2 * (Real.pi : ℂ) * Complex.I) ^ 3 * (M.kappa : ℂ) / z ^ 3)) ∧
    ((1 / piVec z 2) ^ 2 * (2 * (Real.pi : ℂ) * Complex.I * z) ^ 3 *
      (piVec z ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 3 piVec z)) = (M.kappa : ℂ)) := by
  intro piVec; let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  let t : ℂ → ℂ := fun w ↦ Complex.log w / c
  have hF_cd : ContDiffAt ℂ 4 (polyPrepotential0 M zeta3) (t z) := by
    change ContDiffAt ℂ 4 (fun s : ℂ ↦ (M.kappa : ℂ) / 6 * s ^ 3 - (M.sigma : ℂ) / 2 * s ^ 2 -
      (M.c2 : ℂ) / 24 * s - (M.eulerChar : ℂ) * zeta3 / (2 * c ^ 3)) (t z)
    exact (((contDiffAt_const.mul (contDiffAt_id.pow 3)).sub
      (contDiffAt_const.mul (contDiffAt_id.pow 2))).sub
      (contDiffAt_const.mul contDiffAt_id)).sub contDiffAt_const
  have ht_deriv : deriv t z = (c * z)⁻¹ := by
    rw [((Complex.hasDerivAt_log hz).div_const c).deriv, div_eq_mul_inv, mul_comm z⁻¹ c⁻¹,
      ← mul_inv]
  have hpi_eq : piVec = fun w ↦ lagrangianConePeriod (fun _ ↦ c ^ 3)
      (polyPrepotential0 M zeta3) (t w) := funext (piLVClassical_eq_lagrangianConePeriod M zeta3)
  rw [hpi_eq]
  obtain ⟨h0, h1, h2, h3⟩ := lagrangianConePeriod_yukawa_rescaling
    (contDiffAt_const : ContDiffAt ℂ 3 (fun _ ↦ c ^ 3) (t z)) hF_cd
    ((Complex.contDiffAt_log hz).div_const c) (pow_ne_zero 3 hc)
    (by rw [ht_deriv]; exact inv_ne_zero (mul_ne_zero hc hz0))
  set L := lagrangianConePeriod (fun _ ↦ c ^ 3) (polyPrepotential0 M zeta3)
  have hpair3 : L (t z) ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 3 (fun w ↦ L (t w)) z) =
      c ^ 3 * (M.kappa : ℂ) / z ^ 3 := by
    rw [iteratedDeriv_three_polyPrepotential0] at h3
    have hc3_ne : ((1 / c ^ 3) ^ 2 * (c * z) ^ 3) ≠ 0 := by simp [hc, hz0]
    refine mul_left_cancel₀ hc3_ne ?_
    calc _ = (1 / c ^ 3) ^ 2 * (deriv t z)⁻¹ ^ 3 *
            (L (t z) ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 3 (fun w ↦ L (t w)) z)) := by
          rw [ht_deriv, inv_inv]
      _ = (M.kappa : ℂ) := h3.symm
      _ = ((1 / c ^ 3) ^ 2 * (c * z) ^ 3) * (c ^ 3 * (M.kappa : ℂ) / z ^ 3) := by
          field_simp [hc, hz0]
  refine ⟨h0, h1, h2, hpair3, by rw [dotProduct_sigmaStd_mulVec_skew, hpair3], ?_⟩
  have hX0_val : L (t z) 2 = c ^ 3 := by simp [L, lagrangianConePeriod_def]
  change (1 / L (t z) 2) ^ 2 * (c * z) ^ 3 *
    (L (t z) ⬝ᵥ (sigmaStd ℂ *ᵥ iteratedDeriv 3 (fun w ↦ L (t w)) z)) = (M.kappa : ℂ)
  rw [hX0_val, hpair3]; field_simp [hc, hz0]

/-- Classical hypergeometric topological triple coupling `\eqref{eq:normalizationkappa}`:
`κ_{zzz}(z) = (2πi)³ κ / (z³ (1 - μ⁻¹ z))`. -/
@[expose] noncomputable def kappaZZZClassical (M : HypergeometricCYModel) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) ^ 3 * (M.kappa : ℂ) / (z ^ 3 * (1 - (M.muInv : ℂ) * z))

/-- Definitional unfolding of `kappaZZZClassical`. -/
theorem kappaZZZClassical_def (M : HypergeometricCYModel) (z : ℂ) :
    kappaZZZClassical M z = (2 * (Real.pi : ℂ) * Complex.I) ^ 3 * (M.kappa : ℂ) /
      (z ^ 3 * (1 - (M.muInv : ℂ) * z)) := rfl

/-- Leading MUM asymptotic `κ_{zzz}(z) ~ (2πi)³ κ / z³` as `z → 0`. -/
theorem kappaZZZClassical_isEquivalent_zero (M : HypergeometricCYModel) :
    kappaZZZClassical M ~[𝓝[≠] (0 : ℂ)]
      fun z ↦ (2 * (Real.pi : ℂ) * Complex.I) ^ 3 * (M.kappa : ℂ) / z ^ 3 := by
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun z ↦ (1 - (M.muInv : ℂ) * z)⁻¹, ?_, ?_⟩
  · have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)).inv₀
      (by norm_num : (1 : ℂ) - (M.muInv : ℂ) * 0 ≠ 0))
  · have hne : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), 1 - (M.muInv : ℂ) * z ≠ 0 :=
      nhdsWithin_le_nhds ((isOpen_ne.preimage
        (continuous_const.sub (continuous_const.mul continuous_id))).mem_nhds (by simp))
    filter_upwards [self_mem_nhdsWithin, hne] with z hz0 hden
    have hz0' : z ≠ 0 := hz0
    simp only [Pi.mul_apply, kappaZZZClassical_def]; field_simp [hz0', hden]

/-- Genus-`0` multicovering inversion `\eqref{multicover0}` and Yukawa Lambert identity
`\eqref{d3F0}`. -/
theorem multicover0_and_yukawa_lambert {A : Type*} [CommRing A] [Algebra ℚ A]
    (κ : A) {n : ℕ → A} (hn : n 0 = 0) {d : ℕ} (hd : 1 ≤ d) :
    AlgebraicGeometry.gwToGopakumarVafa (AlgebraicGeometry.gopakumarVafaToGW n) = n ∧
    (AlgebraicGeometry.yukawaSeries κ (AlgebraicGeometry.gopakumarVafaToGW n)).coeff d =
      PowerSeries.coeff d (PowerSeries.C κ + ∑ r ∈ Finset.Icc 1 d, (r ^ 3) • n r •
        ((PowerSeries.X : PowerSeries A) ^ r *
          PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries A) ^ r) 1)) :=
  ⟨AlgebraicGeometry.gwToGopakumarVafa_gopakumarVafaToGW hn,
    AlgebraicGeometry.coeff_yukawaSeries_gopakumarVafaToGW_eq_lambert κ n hd⟩

/-- Exact match between `quinticMirrorYukawa` of `X5` and `yukawaSeries`, with `N₁ = n₁ = 2875`,
`N₂ = 4876875 / 8`, and `n₂ = 609250`. -/
theorem quintic_yukawa_match_X5 :
    AlgebraicGeometry.yukawaSeries (X5.kappa : ℚ)
        (AlgebraicGeometry.gopakumarVafaToGW AlgebraicGeometry.quinticGopakumarVafaSeq) =
      AlgebraicGeometry.quinticMirrorYukawa ∧
    AlgebraicGeometry.quinticGromovWittenSeq 1 = 2875 ∧
    AlgebraicGeometry.quinticGromovWittenSeq 2 = 4876875 / 8 ∧
    AlgebraicGeometry.quinticGopakumarVafaSeq 1 = 2875 ∧
    AlgebraicGeometry.quinticGopakumarVafaSeq 2 = 609250 := by
  have hgw : AlgebraicGeometry.gopakumarVafaToGW AlgebraicGeometry.quinticGopakumarVafaSeq =
      AlgebraicGeometry.quinticGromovWittenSeq := by
    rw [AlgebraicGeometry.quinticGopakumarVafaSeq_def]
    exact AlgebraicGeometry.gopakumarVafaToGW_gwToGopakumarVafa
      AlgebraicGeometry.quinticGromovWittenSeq_zero
  refine ⟨?_, AlgebraicGeometry.quinticGromovWittenSeq_one,
    AlgebraicGeometry.quinticGromovWittenSeq_two, AlgebraicGeometry.quinticGopakumarVafaSeq_one,
    AlgebraicGeometry.quinticGopakumarVafaSeq_two⟩
  rw [hgw]; ext d; rcases eq_or_ne d 0 with rfl | hd0
  · simp [AlgebraicGeometry.coeff_zero_yukawaSeries,
      AlgebraicGeometry.coeff_zero_quinticMirrorYukawa]
  · rw [AlgebraicGeometry.coeff_yukawaSeries_of_ne_zero _ _ hd0,
      AlgebraicGeometry.quinticGromovWittenSeq_def, ite_eq_right hd0, nsmul_eq_mul]
    have hd3 : (d : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hd0)
    push_cast; field_simp [hd3]

end LargeVolumePeriods

/-! ### 3. Generalized Multicovering, Constant-Map Free Energy, and Schwinger Regularization -/

section SchwingerAndMulticover

/-- Regularized sine-ratio series `2 sin(X / 2) / X = ∑ (-1)^m X^{2m} / (4^m (2m + 1)!)`. -/
@[expose] noncomputable def sincRatioSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if Even n then (-1 : ℚ) ^ (n / 2) / ((2 : ℚ) ^ n * ((n + 1).factorial : ℚ)) else 0

/-- Definitional unfolding of `sincRatioSeries`. -/
theorem sincRatioSeries_def : sincRatioSeries = PowerSeries.mk fun n ↦
    if Even n then (-1 : ℚ) ^ (n / 2) / ((2 : ℚ) ^ n * ((n + 1).factorial : ℚ)) else 0 := rfl

/-- Constant coefficient `[X⁰](sincRatioSeries) = 1`. -/
@[simp] theorem constantCoeff_sincRatioSeries : sincRatioSeries.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, sincRatioSeries_def, PowerSeries.coeff_mk]; simp

/-- Regularized Schwinger reciprocal series
`X² / (4 sin²(X / 2)) = 1 + ∑_{g=1}^∞ (-1)^{g+1} B_{2g} / (2g (2g - 2)!) X^{2g}`
matching `\eqref{3371}` in `ℚ⟦X⟧`. -/
@[expose] noncomputable def recipSinSqRegSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else if Even n then
    (-1 : ℚ) ^ (n / 2 + 1) * bernoulli n / ((n : ℚ) * ((n - 2).factorial : ℚ)) else 0

/-- Definitional unfolding of `recipSinSqRegSeries`. -/
theorem recipSinSqRegSeries_def : recipSinSqRegSeries = PowerSeries.mk fun n ↦ if n = 0 then 1 else
    if Even n then (-1 : ℚ) ^ (n / 2 + 1) * bernoulli n / ((n : ℚ) * ((n - 2).factorial : ℚ))
    else 0 := rfl

/-- Constant coefficient `[X⁰](recipSinSqRegSeries) = 1`. -/
@[simp] theorem constantCoeff_recipSinSqRegSeries : recipSinSqRegSeries.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, recipSinSqRegSeries_def, PowerSeries.coeff_mk]
  simp

/-- Even-degree coefficient of `recipSinSqRegSeries` for `g ≥ 1`. -/
theorem coeff_two_mul_recipSinSqRegSeries {g : ℕ} (hg : 1 ≤ g) :
    recipSinSqRegSeries.coeff (2 * g) =
      (-1 : ℚ) ^ (g + 1) * bernoulli (2 * g) / ((2 * (g : ℚ)) * ((2 * g - 2).factorial : ℚ)) := by
  rw [recipSinSqRegSeries_def, PowerSeries.coeff_mk, ite_eq_right (by omega),
    ite_eq_left (even_two_mul g)]; simp [Nat.mul_div_right _ (by omega : 0 < 2)]

/-- Real cast of `recipSinSqRegSeries.coeff (2 * g)` for `g ≥ 1` equals
`Real.trigBernoulliReciprocalCoeff g` (`PaperLib`). -/
theorem recipSinSqRegSeries_coeff_eq_trigBernoulliReciprocalCoeff {g : ℕ} (hg : 1 ≤ g) :
    (recipSinSqRegSeries.coeff (2 * g) : ℝ) = Real.trigBernoulliReciprocalCoeff g := by
  rw [coeff_two_mul_recipSinSqRegSeries hg, Real.trigBernoulliReciprocalCoeff_def,
    ite_eq_right (by omega)]; push_cast; rfl

/-- Real-analytic Schwinger one-loop Laurent expansion `\eqref{3371}` on `0 < |x| < 2π`. -/
theorem schwinger_oneLoop_series_expansion {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * Real.pi) :
    HasSum (fun g : ℕ ↦ (recipSinSqRegSeries.coeff (2 * (g + 1)) : ℝ) * x ^ (2 * (g : ℤ) - 1))
      (1 / (4 * x * Real.sin (x / 2) ^ 2) - 1 / x ^ 3) := by
  simpa only [recipSinSqRegSeries_coeff_eq_trigBernoulliReciprocalCoeff (Nat.succ_pos _)] using
    Real.hasSum_inv_four_mul_x_mul_sin_sq_div_two_sub_inv_cube hx0 hx

private lemma map_sincRatioSeries_complex :
    PowerSeries.C Complex.I * PowerSeries.X * PowerSeries.map (algebraMap ℚ ℂ) sincRatioSeries =
      PowerSeries.rescale (Complex.I / 2) (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-Complex.I / 2) (PowerSeries.exp ℂ) := by
  ext n; rw [mul_assoc, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp only [PowerSeries.coeff_zero_X_mul, mul_zero, map_sub, PowerSeries.coeff_rescale,
      pow_zero, one_mul, sub_self]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [PowerSeries.coeff_map, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      sincRatioSeries_def, PowerSeries.coeff_mk, eq_ratCast]
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hp : (Complex.I / 2) ^ (2 * j + 1) =
          Complex.I * (-1 : ℂ) ^ j / (2 : ℂ) ^ (2 * j + 1) := by
        rw [div_pow, pow_succ, pow_mul, Complex.I_sq]; ring
      have hp' : (-Complex.I / 2) ^ (2 * j + 1) =
          -Complex.I * (-1 : ℂ) ^ j / (2 : ℂ) ^ (2 * j + 1) := by
        rw [show (-Complex.I / 2) = -(Complex.I / 2) by ring,
          Odd.neg_pow (odd_two_mul_add_one j), hp]; ring
      rw [ite_eq_left ⟨j, rfl⟩, show (j + j) / 2 = j by omega, show j + j + 1 = 2 * j + 1 by omega,
        hp, hp', show (j + j : ℕ) = 2 * j by omega,
        show (2 : ℂ) ^ (2 * j + 1) = 2 * (2 : ℂ) ^ (2 * j) by rw [pow_succ]; ring]
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * j + 1))]; ring
    · rw [ite_eq_right (Nat.not_even_two_mul_add_one j), Rat.cast_zero, mul_zero,
        show (-Complex.I / 2) = -(Complex.I / 2) by ring, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
        Even.neg_pow (even_two_mul (j + 1)), sub_self]

private lemma rescale_bernoulli_sub_X_deriv :
    PowerSeries.rescale Complex.I
        (bernoulliPowerSeries ℂ - PowerSeries.X * PowerSeries.derivative (bernoulliPowerSeries ℂ)) =
      PowerSeries.map (algebraMap ℚ ℂ) recipSinSqRegSeries := by
  ext n; simp only [PowerSeries.coeff_rescale, map_sub, PowerSeries.coeff_map,
    recipSinSqRegSeries_def, PowerSeries.coeff_mk, eq_ratCast]
  rcases n with _ | _ | k
  · simp [bernoulliPowerSeries, _root_.bernoulli_zero]
  · simp [bernoulliPowerSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      _root_.bernoulli_one]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      ite_eq_right (Nat.succ_ne_zero _)]
    simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, eq_ratCast, Rat.cast_div,
      Rat.cast_natCast, show k + 1 + 1 = k + 2 from rfl]
    have hfac : ((k + 2).factorial : ℂ) =
        ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hsub : Complex.I ^ (k + 2) * ((bernoulli (k + 2) : ℂ) / ((k + 2).factorial : ℂ)) -
        Complex.I ^ (k + 2) * (((bernoulli (k + 2) : ℂ) / ((k + 2).factorial : ℂ)) *
          ((k + 2 : ℕ) : ℂ)) =
        -(Complex.I ^ (k + 2) * (bernoulli (k + 2) : ℂ)) /
          (((k + 2 : ℕ) : ℂ) * (k.factorial : ℂ)) := by
      rw [hfac]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; push_cast; ring
    rw [show ((k + 1 : ℕ) : ℂ) + 1 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, hsub]
    rcases Nat.even_or_odd (k + 2) with ⟨j, hj⟩ | hodd
    · have hj1 : 1 ≤ j := by omega
      rw [ite_eq_left ⟨j, hj⟩, show (k + 2) / 2 = j by omega,
        show k + 2 = 2 * j by omega, show k = 2 * j - 2 by omega, pow_mul Complex.I 2 j,
        Complex.I_sq]; push_cast; rw [pow_succ (-1 : ℂ) j]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
      simp [bernoulli_eq_zero_of_odd hodd (by omega)]

/-- Formal Schwinger identity `\eqref{3371}` in `ℚ⟦X⟧`:
`sincRatioSeries² * recipSinSqRegSeries = 1`. -/
theorem sincRatioSeries_sq_mul_recipSinSqRegSeries :
    sincRatioSeries ^ 2 * recipSinSqRegSeries = 1 := by
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) Rat.cast_injective
  let B := bernoulliPowerSeries ℂ; let E := PowerSeries.exp ℂ
  have hBE : B * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℂ
  have hBE' := congr_arg PowerSeries.derivative hBE
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_one, sub_zero,
    PowerSeries.derivative_exp, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul] at hBE'
  have h1 : (B - PowerSeries.X * PowerSeries.derivative B) * (E - 1) = PowerSeries.X * B * E := by
    calc (B - PowerSeries.X * PowerSeries.derivative B) * (E - 1)
        = B * (E - 1) - PowerSeries.X * (PowerSeries.derivative B * (E - 1)) := by ring
      _ = PowerSeries.X - PowerSeries.X * (1 - B * E) := by
          rw [hBE]; congr 2; linear_combination hBE'
      _ = PowerSeries.X * B * E := by ring
  have hODE : (B - PowerSeries.X * PowerSeries.derivative B) * (E - 1) ^ 2 =
      PowerSeries.X ^ 2 * E := by
    calc (B - PowerSeries.X * PowerSeries.derivative B) * (E - 1) ^ 2
        = ((B - PowerSeries.X * PowerSeries.derivative B) * (E - 1)) * (E - 1) := by ring
      _ = PowerSeries.X * (B * (E - 1)) * E := by rw [h1]; ring
      _ = PowerSeries.X ^ 2 * E := by rw [hBE]; ring
  have hres := congr_arg (PowerSeries.rescale Complex.I) hODE
  let Ep := PowerSeries.rescale (Complex.I / 2) E; let Em := PowerSeries.rescale (-Complex.I / 2) E
  have hEpEm : Ep * Em = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, show (Complex.I / 2 + -Complex.I / 2 : ℂ) = 0 by ring,
      PowerSeries.rescale_zero]; simp
  have hE : PowerSeries.rescale Complex.I E = Ep * Ep := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, show Complex.I / 2 + Complex.I / 2 = Complex.I by ring]
  have hE1 : PowerSeries.rescale Complex.I E - 1 = (Ep - Em) * Ep := by
    calc PowerSeries.rescale Complex.I E - 1 = Ep * Ep - 1 := by rw [hE]
      _ = Ep * Ep - Em * Ep := by rw [mul_comm Em Ep, hEpEm]
      _ = (Ep - Em) * Ep := by ring
  rw [map_mul, map_pow, rescale_bernoulli_sub_X_deriv, map_sub, map_one, hE1,
    ← map_sincRatioSeries_complex, map_mul, map_pow, PowerSeries.rescale_X, hE] at hres
  have hEp2 : ((Ep * Ep) * (Em * Em)) = 1 := by
    rw [show (Ep * Ep) * (Em * Em) = (Ep * Em) * (Ep * Em) by ring, hEpEm, one_mul]
  have hmul := congr_arg (· * (Em * Em)) hres
  have hid : PowerSeries.map (algebraMap ℚ ℂ) recipSinSqRegSeries * ((PowerSeries.C Complex.I *
        PowerSeries.X * PowerSeries.map (algebraMap ℚ ℂ) sincRatioSeries) * Ep) ^ 2 * (Em * Em) =
      (PowerSeries.C Complex.I * PowerSeries.X) ^ 2 *
        PowerSeries.map (algebraMap ℚ ℂ) (sincRatioSeries ^ 2 * recipSinSqRegSeries) := by
    calc _ = (PowerSeries.C Complex.I * PowerSeries.X) ^ 2 *
            (PowerSeries.map (algebraMap ℚ ℂ) sincRatioSeries ^ 2 *
              PowerSeries.map (algebraMap ℚ ℂ) recipSinSqRegSeries) * ((Ep * Ep) * (Em * Em)) := by
          ring
      _ = _ := by rw [hEp2, mul_one, ← map_pow, ← map_mul]
  rw [hid, mul_assoc ((PowerSeries.C Complex.I * PowerSeries.X) ^ 2), hEp2] at hmul
  have hCX2 : (PowerSeries.C Complex.I * PowerSeries.X) ^ 2 ≠ (0 : PowerSeries ℂ) := fun h ↦ by
    have h2 := congrArg (PowerSeries.coeff 2) h
    rw [mul_pow, ← map_pow, Complex.I_sq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h2
    simp at h2
  simpa only [map_one] using mul_left_cancel₀ hCX2 hmul

/-- `recipSinSqRegSeries` equals `(PowerSeries.invOfUnit sincRatioSeries 1) ^ 2` in `ℚ⟦X⟧`. -/
theorem recipSinSqRegSeries_eq_invOfUnit_sq :
    recipSinSqRegSeries = PowerSeries.invOfUnit sincRatioSeries 1 ^ 2 := by
  have hu2 : sincRatioSeries ^ 2 * PowerSeries.invOfUnit sincRatioSeries 1 ^ 2 = 1 := by
    rw [← mul_pow, PowerSeries.mul_invOfUnit _ 1 constantCoeff_sincRatioSeries, one_pow]
  calc recipSinSqRegSeries
      = PowerSeries.invOfUnit sincRatioSeries 1 ^ 2 *
          (sincRatioSeries ^ 2 * recipSinSqRegSeries) := by
        rw [← mul_assoc, mul_comm (PowerSeries.invOfUnit sincRatioSeries 1 ^ 2), hu2, one_mul]
    _ = PowerSeries.invOfUnit sincRatioSeries 1 ^ 2 := by
        rw [sincRatioSeries_sq_mul_recipSinSqRegSeries, mul_one]

/-- Generalized genus-`g` Gopakumar–Vafa to Gromov–Witten multicovering `\eqref{multicover}`. -/
@[expose] noncomputable def multicoverGWFromGV (gv : ℕ → ℕ → ℚ) (g d : ℕ) : ℚ :=
  ∑ k ∈ d.divisors, (k : ℚ) ^ (2 * (g : ℤ) - 3) *
    (gv 0 (d / k) * recipSinSqRegSeries.coeff (2 * g) +
      ∑ h ∈ Finset.Icc 1 g, gv h (d / k) * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h))

/-- Definitional unfolding of `multicoverGWFromGV`. -/
theorem multicoverGWFromGV_def (gv : ℕ → ℕ → ℚ) (g d : ℕ) :
    multicoverGWFromGV gv g d = ∑ k ∈ d.divisors, (k : ℚ) ^ (2 * (g : ℤ) - 3) *
      (gv 0 (d / k) * recipSinSqRegSeries.coeff (2 * g) + ∑ h ∈ Finset.Icc 1 g,
        gv h (d / k) * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h)) := rfl

/-- At genus `g = 0`, `multicoverGWFromGV gv 0 d` reduces to `gopakumarVafaToGW (gv 0) d`. -/
@[simp] theorem multicoverGWFromGV_zero (gv : ℕ → ℕ → ℚ) (d : ℕ) :
    multicoverGWFromGV gv 0 d = AlgebraicGeometry.gopakumarVafaToGW (gv 0) d := by
  rw [multicoverGWFromGV_def, AlgebraicGeometry.gopakumarVafaToGW_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc0 : recipSinSqRegSeries.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_recipSinSqRegSeries]
  simp only [Nat.cast_zero, mul_zero, zero_sub, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
    Finset.sum_empty, add_zero, hc0, mul_one, Algebra.algebraMap_self, RingHom.id_apply,
    _root_.zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, one_div]; simp

/-- At genus `g = 1`,
`multicoverGWFromGV gv 1 d = ∑_{k ∣ d} (GV_{d/k}^{(1)} + GV_{d/k}^{(0)} / 12) / k`. -/
@[simp] theorem multicoverGWFromGV_one (gv : ℕ → ℕ → ℚ) (d : ℕ) :
    multicoverGWFromGV gv 1 d =
      ∑ k ∈ d.divisors, (gv 1 (d / k) + gv 0 (d / k) / 12) / (k : ℚ) := by
  rw [multicoverGWFromGV_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc2 : recipSinSqRegSeries.coeff 2 = 1 / 12 := by
    rw [coeff_two_mul_recipSinSqRegSeries (g := 1) le_rfl]; norm_num [bernoulli_two, Nat.factorial]
  simp only [Nat.cast_one, mul_one, show (2 : ℤ) - 3 = -1 by decide, _root_.zpow_neg_one,
    Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, PowerSeries.coeff_one,
    ↓reduceIte, hc2]; ring

/-- For `g ≥ 1, d ≥ 1`, `multicoverGWFromGV` isolates `gv g d` plus lower terms. -/
theorem multicoverGWFromGV_eq_gv_add_lower (gv : ℕ → ℕ → ℚ) {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d) :
    multicoverGWFromGV gv g d = gv g d +
      (gv 0 d * recipSinSqRegSeries.coeff (2 * g) +
        ∑ h ∈ Finset.Ico 1 g, gv h d * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h)) +
      ∑ k ∈ d.divisors.erase 1, (k : ℚ) ^ (2 * (g : ℤ) - 3) *
        (gv 0 (d / k) * recipSinSqRegSeries.coeff (2 * g) + ∑ h ∈ Finset.Icc 1 g,
          gv h (d / k) * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h)) := by
  rw [multicoverGWFromGV_def, ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr (by omega))]
  have hIcc : Finset.Icc 1 g = insert g (Finset.Ico 1 g) := by
    ext h; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hc0 : (sincRatioSeries ^ (2 * g - 2)).coeff (2 * g - 2 * g) = 1 := by
    rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_sincRatioSeries, one_pow]
  rw [show ((1 : ℕ) : ℚ) ^ (2 * (g : ℤ) - 3) = 1 by simp, one_mul, Nat.div_one, hIcc,
    Finset.sum_insert (by simp), hc0, mul_one]; ring

/-- Formal `λ`-series coefficient identity for `\eqref{multicover}`. -/
theorem multicoverGWFromGV_generating_identity (gv : ℕ → ℕ → ℚ) {g G d : ℕ} (hgG : g ≤ G) :
    PowerSeries.coeff (2 * g)
        (∑ k ∈ d.divisors, ((k : ℚ)⁻¹ ^ 3) •
          (gv 0 (d / k) • PowerSeries.rescale (k : ℚ) recipSinSqRegSeries +
            ∑ h ∈ Finset.Icc 1 G, gv h (d / k) •
              (((PowerSeries.C (k : ℚ) * PowerSeries.X) ^ (2 * h)) *
                PowerSeries.rescale (k : ℚ) (sincRatioSeries ^ (2 * h - 2))))) =
      multicoverGWFromGV gv g d := by
  rw [map_sum, multicoverGWFromGV_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_mem_divisors hk))
  simp only [LinearMap.map_smul, map_add, map_sum, smul_eq_mul, PowerSeries.coeff_rescale]
  have hk_pow : (k : ℚ)⁻¹ ^ 3 * (k : ℚ) ^ (2 * g) = (k : ℚ) ^ (2 * (g : ℤ) - 3) := by
    rw [← zpow_natCast (k : ℚ)⁻¹ 3, _root_.inv_zpow, ← _root_.zpow_neg,
      ← zpow_natCast (k : ℚ) (2 * g), ← zpow_add₀ hk0,
      show (-((3 : ℕ) : ℤ)) + ((2 * g : ℕ) : ℤ) = 2 * (g : ℤ) - 3 by push_cast; ring]
  have hterm (h : ℕ) : PowerSeries.coeff (2 * g)
        ((PowerSeries.C (k : ℚ) * PowerSeries.X) ^ (2 * h) *
          PowerSeries.rescale (k : ℚ) (sincRatioSeries ^ (2 * h - 2))) =
      if h ≤ g then (k : ℚ) ^ (2 * g) * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h)
      else 0 := by
    rw [mul_pow, ← map_pow, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hle : h ≤ g
    · rw [ite_eq_left hle, ite_eq_left (by omega : 2 * h ≤ 2 * g), PowerSeries.coeff_rescale,
        ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : 2 * h ≤ 2 * g)]
    · rw [ite_eq_right hle, ite_eq_right (by omega : ¬ 2 * h ≤ 2 * g), mul_zero]
  have hfilt : (Finset.Icc 1 G).filter (fun h ↦ h ≤ g) = Finset.Icc 1 g := by
    ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  simp_rw [hterm, mul_ite, mul_zero, ← Finset.sum_filter]; rw [hfilt]
  have hsum : (∑ h ∈ Finset.Icc 1 g, gv h (d / k) *
        ((k : ℚ) ^ (2 * g) * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h))) =
      (k : ℚ) ^ (2 * g) * ∑ h ∈ Finset.Icc 1 g,
        gv h (d / k) * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, ← hk_pow]; ring

/-- Exact values of `polyFreeEnergy` at genus `2` and `3`. -/
theorem polyFreeEnergy_two_three (chi : ℤ) :
    polyFreeEnergy chi 2 = (2 * (Real.pi : ℂ) * Complex.I) ^ 3 * (chi : ℂ) / 5760 ∧
    polyFreeEnergy chi 3 = -(2 * (Real.pi : ℂ) * Complex.I) ^ 6 * (chi : ℂ) / 1451520 := by
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hb6 : bernoulli 6 = 1 / 42 := by
    have h5 : bernoulli' 5 = 0 := by
      rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h5, Nat.choose]
  exact ⟨by simp [polyFreeEnergy_def, bernoulli_two, hb4]; ring,
    by simp [polyFreeEnergy_def, hb4, hb6, Nat.factorial]; ring⟩

/-- Schwinger zeta-regularized identity (`\eqref{Fgpol}` ↔ `\eqref{3383}`) for `g ≥ 2`. -/
theorem polyFreeEnergy_eq_zeta_regularized (chi : ℤ) {g : ℕ} (hg : 2 ≤ g) :
    polyFreeEnergy chi g = (-(chi : ℂ) / 2) * (2 * (Real.pi : ℂ) * Complex.I) ^ (3 * (g : ℤ) - 3) *
      (((-1 : ℂ) ^ (g + 1) * (bernoulli (2 * g) : ℂ) /
        ((2 * (g : ℂ)) * ((2 * g - 2).factorial : ℂ))) * riemannZeta (3 - 2 * (g : ℂ))) := by
  have hzeta : riemannZeta (3 - 2 * (g : ℂ)) =
      -(bernoulli (2 * g - 2) : ℂ) / (2 * (g : ℂ) - 2) := by
    have hg2 : (g : ℂ) - 2 = ((g - 2 : ℕ) : ℂ) := by rw [Nat.cast_sub hg]; norm_num
    rw [show (3 - 2 * (g : ℂ)) = -1 - 2 * ((g - 2 : ℕ) : ℂ) by rw [← hg2]; ring,
      riemannZeta_neg_two_mul_sub_one (g - 2), show 2 * (g - 2) + 2 = 2 * g - 2 by omega,
      show 2 * ((g - 2 : ℕ) : ℂ) + 2 = 2 * (g : ℂ) - 2 by rw [← hg2]; ring]
  rw [hzeta, polyFreeEnergy_def]
  field_simp [mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega) : (g : ℂ) ≠ 0),
    sub_ne_zero.mpr (by exact_mod_cast (by omega : 2 * g ≠ 2) : 2 * (g : ℂ) ≠ 2),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * g - 2)) : ((2 * g - 2).factorial : ℂ) ≠ 0)]

/-- Genus-`0` constant-term zeta evaluation `\eqref{F0}`. -/
theorem polyPrepotential0_zero_eq_schwinger (M : HypergeometricCYModel) :
    polyPrepotential0 M (riemannZeta 3) 0 =
      (-(M.eulerChar : ℂ) / 2) * riemannZeta 3 * (2 * (Real.pi : ℂ) * Complex.I) ^ (-3 : ℤ) := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [polyPrepotential0_zero, _root_.zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
  field_simp [hc]

private lemma factorial_two_mul_sub_two_complex {g : ℕ} (hg : 2 ≤ g) :
    ((2 * g - 2).factorial : ℂ) = (2 * (g : ℂ) - 2) * ((2 * g - 3).factorial : ℂ) := by
  rw [show 2 * g - 2 = (2 * g - 3) + 1 by omega, Nat.factorial_succ]; push_cast
  rw [show ((2 * g - 3 : ℕ) : ℂ) + 1 = 2 * (g : ℂ) - 2 by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * g)]; norm_num; ring]

/-- Exact Schwinger one-loop conifold gap normalization (`\eqref{eq:schwingerloop2}` ↔
`\eqref{Fgap}`). -/
theorem schwinger_conifold_gap_coeff {g : ℕ} (hg : 2 ≤ g) {t_c : ℂ} (htc : t_c ≠ 0) :
    ((-1 : ℂ) ^ (g + 1) * (bernoulli (2 * g) : ℂ) /
        ((2 * (g : ℂ)) * ((2 * g - 2).factorial : ℂ))) *
      (2 * (Real.pi : ℂ) * Complex.I) ^ (3 * (g : ℤ) - 3) *
      (((2 * g - 3).factorial : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * t_c) ^ (2 * g - 2)) =
      (-1 : ℂ) ^ (g - 1) * (2 * (Real.pi : ℂ) * Complex.I) ^ (g - 1) * (bernoulli (2 * g) : ℂ) /
        ((2 * (g : ℂ)) * (2 * (g : ℂ) - 2) * t_c ^ (2 * g - 2)) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
  have hneg : (-2 * (Real.pi : ℂ) * Complex.I * t_c) ^ (2 * g - 2) =
      c ^ (2 * g - 2) * t_c ^ (2 * g - 2) := by
    rw [show (-2 * (Real.pi : ℂ) * Complex.I * t_c) = -(c * t_c) by dsimp [c]; ring,
      Even.neg_pow ⟨g - 1, by omega⟩, mul_pow]
  have hcpow : c ^ (3 * (g : ℤ) - 3) = c ^ (g - 1) * c ^ (2 * g - 2) := by
    rw [show (3 * (g : ℤ) - 3) = ((3 * g - 3 : ℕ) : ℤ) by rw [Nat.cast_sub (by omega)]; norm_num,
      zpow_natCast, ← pow_add, show (g - 1) + (2 * g - 2) = 3 * g - 3 by omega]
  have hsign : (-1 : ℂ) ^ (g + 1) = (-1 : ℂ) ^ (g - 1) := by
    rw [show g + 1 = (g - 1) + 2 by omega, pow_add]; norm_num
  change ((-1 : ℂ) ^ (g + 1) * (bernoulli (2 * g) : ℂ) /
        ((2 * (g : ℂ)) * ((2 * g - 2).factorial : ℂ))) * c ^ (3 * (g : ℤ) - 3) *
      (((2 * g - 3).factorial : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * t_c) ^ (2 * g - 2)) =
    (-1 : ℂ) ^ (g - 1) * c ^ (g - 1) * (bernoulli (2 * g) : ℂ) /
      ((2 * (g : ℂ)) * (2 * (g : ℂ) - 2) * t_c ^ (2 * g - 2))
  rw [factorial_two_mul_sub_two_complex hg, hneg, hcpow, hsign]
  field_simp [hc, htc, mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega) : (g : ℂ) ≠ 0),
    sub_ne_zero.mpr (by exact_mod_cast (by omega : 2 * g ≠ 2) : 2 * (g : ℂ) ≠ 2),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * g - 3)) : ((2 * g - 3).factorial : ℂ) ≠ 0)]

/-- Genus-`1` polynomial constant-map free energy `ℱ^{(1)}_{pol}(t) = (c₂ / 24) t`
(`\eqref{Fgpol}`, `DTgrowthpap_v1.tex:925`). -/
@[expose] noncomputable def polyFreeEnergy1 (c2 : ℤ) (t : ℂ) : ℂ := ((c2 : ℂ) / 24) * t

/-- Definitional unfolding of `polyFreeEnergy1`. -/
theorem polyFreeEnergy1_def (c2 : ℤ) (t : ℂ) :
    polyFreeEnergy1 c2 t = ((c2 : ℂ) / 24) * t := rfl

/-- Complex derivative `∂_t ℱ^{(1)}_{pol}(t) = c₂ / 24` (`\eqref{Fgpol}`). -/
theorem deriv_polyFreeEnergy1 (c2 : ℤ) (t : ℂ) :
    deriv (polyFreeEnergy1 c2) t = (c2 : ℂ) / 24 := by
  rw [funext (polyFreeEnergy1_def c2), deriv_const_mul_field, deriv_id'', mul_one]

/-- Picard–Lefschetz conifold monodromy matrix `M_c = I₄ - m_c (Σ v) vᵀ`
(Footnote 3, `DTgrowthpap_v1.tex:1010`). -/
@[expose] def picardLefschetzMonodromy {R : Type*} [CommRing R] (mc : R) (v : Fin 4 → R) :
    Matrix (Fin 4) (Fin 4) R :=
  1 - mc • Matrix.vecMulVec (sigmaStd R *ᵥ v) v

/-- Definitional unfolding of `picardLefschetzMonodromy`. -/
theorem picardLefschetzMonodromy_def {R : Type*} [CommRing R] (mc : R) (v : Fin 4 → R) :
    picardLefschetzMonodromy mc v = 1 - mc • Matrix.vecMulVec (sigmaStd R *ᵥ v) v := rfl

/-- Every Picard–Lefschetz conifold monodromy `M_c = I₄ - m_c (Σ v) vᵀ` preserves the
symplectic intersection pairing `sigmaStd R` (`M_cᵀ Σ M_c = Σ`, `DTgrowthpap_v1.tex:1010`). -/
theorem picardLefschetzMonodromy_symplectic_sigmaStd {R : Type*} [CommRing R] (mc : R)
    (v : Fin 4 → R) :
    (picardLefschetzMonodromy mc v)ᵀ * sigmaStd R * picardLefschetzMonodromy mc v =
      sigmaStd R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [picardLefschetzMonodromy_def, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, sigmaStd_def] <;> ring

/-- Kähler covariant derivative `D_z f = (∂_z + k K_z) f` of a Kähler-weight-`k` section
(`k = 2 - 2h` in `\eqref{eq:hae}`, `DTgrowthpap_v1.tex:962–968`). -/
@[expose] noncomputable def kahlerCovariantDeriv (Kz : ℂ → ℂ) (k : ℤ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv f z + (k : ℂ) * Kz z * f z

/-- Definitional unfolding of `kahlerCovariantDeriv`. -/
theorem kahlerCovariantDeriv_def (Kz : ℂ → ℂ) (k : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    kahlerCovariantDeriv Kz k f z = deriv f z + (k : ℂ) * Kz z * f z := rfl

/-- Gauge covariance of `kahlerCovariantDeriv` under a holomorphic Kähler transformation
`K_z ↦ K_z - φ'(z) / φ(z)` and `f ↦ φ^k f` (`\eqref{eq:hae}`, `DTgrowthpap_v1.tex:964–968`). -/
theorem kahlerCovariantDeriv_gauge_transform {Kz φ f : ℂ → ℂ} {z : ℂ} (k : ℤ)
    (hφ : DifferentiableAt ℂ φ z) (hf : DifferentiableAt ℂ f z) (hφ0 : φ z ≠ 0) :
    kahlerCovariantDeriv (fun w ↦ Kz w - deriv φ w / φ w) k (fun w ↦ φ w ^ k * f w) z =
      φ z ^ k * kahlerCovariantDeriv Kz k f z := by
  have hd_zpow : HasDerivAt (fun w ↦ φ w ^ k) ((k : ℂ) * φ z ^ (k - 1) * deriv φ z) z := by
    have hc := HasDerivAt.comp z (hasDerivAt_zpow k (φ z) (Or.inl hφ0)) hφ.hasDerivAt
    exact hc.congr_deriv (by ring)
  have hd_prod : deriv (fun w ↦ φ w ^ k * f w) z =
      ((k : ℂ) * φ z ^ (k - 1) * deriv φ z) * f z + φ z ^ k * deriv f z :=
    (hd_zpow.mul hf.hasDerivAt).deriv
  have hzpow_sub : φ z ^ (k - 1) * φ z = φ z ^ k := by
    rw [← zpow_add_one₀ hφ0, sub_add_cancel]
  rw [kahlerCovariantDeriv_def, kahlerCovariantDeriv_def, hd_prod]
  field_simp [hφ0]
  linear_combination (k : ℂ) * deriv φ z * f z * hzpow_sub

end SchwingerAndMulticover

end Papers.arxiv_2605_19552
