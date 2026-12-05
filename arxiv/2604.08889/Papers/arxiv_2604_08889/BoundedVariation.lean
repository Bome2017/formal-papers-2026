module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08889.BoundedVariationIter
public import PaperLib.Probability.LevyProcess.ScaleFunction

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bounded Variation Scale Function Representation (Theorem 2.2)

This module formalizes Theorem 2.2 (`teoScaleFnBV`) and Section 5.2 of Angtuncio Hernández and
Peralta, *Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with
Rational Jumps* (`arXiv:2604.08889v1`), proved under standard Lean axioms. The Riccati equation
`(2.11)` and recursive scheme convergence `(2.12)` are established in
`Papers.arxiv_2604_08889.BoundedVariationIter` and re-exported here.

## Main declarations

* `Papers.arxiv_2604_08889.bvNu`, `bvScaleFunction`: overshoot transform vector
  `ν = (Φ_q I - T)⁻¹ t` and bounded-variation `q`-scale function candidate
  `W^(q)(x) = (ψ'(Φ_q))⁻¹ (e^{Φ_q x} - Ψ e^{G x} ν)`.
* `Papers.arxiv_2604_08889.bvPsiLim_wienerHopf_factorization`, `bvPsiLim_dotProduct_nu`,
  `bvScaleFunction_zero_eq_inv_d`: Wiener–Hopf factorization, derivative identity, and boundary
  value `W^(q)(0) = 1 / d`.
* `Papers.arxiv_2604_08889.isHurwitzStable_bvGenerator_sub_phi`,
  `integrableOn_exp_neg_mul_bvScaleFunction`, `integral_exp_neg_mul_bvScaleFunction`: Hurwitz
  stability of `G - Φ_q I` and exact Laplace transform `(ψ(θ) - q)⁻¹` for `θ > Φ_q`.
* `Papers.arxiv_2604_08889.eq_bvScaleFunction_of_isScaleFunction`, `theorem_scaleFnBV`:
  uniqueness via Lerch's theorem and the full bundled Theorem 2.2 (`teoScaleFnBV`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2604_08889

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Scale Function Candidate, Wiener–Hopf Factorization, and Boundary Value -/

section ScaleFunctionAndAlgebra

/-- Overshoot Laplace-transform vector `ν = (Φ_q I - T)⁻¹ t` (`eq:nu_bv`) where `t = -T 1`. -/
def bvNu (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : ι → ℝ :=
  (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
    (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (1 : ι → ℝ)))

theorem bvNu_def (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    bvNu d lam q α T =
      (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
        (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (1 : ι → ℝ))) := by rfl

/-- Matrix-exponential `q`-scale function formula `(2.10)` (`eq:scale_bv`) in the bounded-variation
case (`σ = 0`, `d > 0`), vanishing on `(-∞, 0)`. -/
def bvScaleFunction (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0
  else
    let ψ := meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))
    let Φq := laplaceRightInverse ψ q
    let Ψ := bvPsiLim d lam q α T
    (deriv ψ Φq)⁻¹ *
      (Real.exp (Φq * x) -
        Ψ ⬝ᵥ (NormedSpace.exp (x • bvGenerator T Ψ) *ᵥ bvNu d lam q α T))

theorem bvScaleFunction_def (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    bvScaleFunction d lam q α T =
      fun x ↦
        if x < 0 then 0
        else
          let ψ := meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))
          let Φq := laplaceRightInverse ψ q
          let Ψ := bvPsiLim d lam q α T
          (deriv ψ Φq)⁻¹ *
            (Real.exp (Φq * x) -
              Ψ ⬝ᵥ (NormedSpace.exp (x • bvGenerator T Ψ) *ᵥ bvNu d lam q α T)) := by rfl

@[simp, grind =]
theorem bvScaleFunction_of_neg (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) {x : ℝ} (hx : x < 0) :
    bvScaleFunction d lam q α T x = 0 := by
  simp [bvScaleFunction, hx]

@[simp, grind =]
theorem bvScaleFunction_of_nonneg (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    bvScaleFunction d lam q α T x =
      (deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))⁻¹ *
        (Real.exp
            (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q * x) -
          bvPsiLim d lam q α T ⬝ᵥ
            (NormedSpace.exp (x • bvGenerator T (bvPsiLim d lam q α T)) *ᵥ
              bvNu d lam q α T)) := by
  simp [bvScaleFunction, not_lt.mpr hx]

/-- Continuity of `bvScaleFunction d lam q α T` on `[0, ∞)`. -/
theorem continuousOn_bvScaleFunction (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    ContinuousOn (bvScaleFunction d lam q α T) (Ici 0) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let ψ := meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))
  let Φq := laplaceRightInverse ψ q
  let Ψ := bvPsiLim d lam q α T
  have hcont : Continuous fun x : ℝ ↦
      (deriv ψ Φq)⁻¹ *
        (Real.exp (Φq * x) -
          Ψ ⬝ᵥ (NormedSpace.exp (x • bvGenerator T Ψ) *ᵥ bvNu d lam q α T)) :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.dotProduct
        ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mulVec
          continuous_const)))
  exact hcont.continuousOn.congr fun x hx ↦ bvScaleFunction_of_nonneg d lam q α T hx

private lemma isMatrixExponentialRep_neg_mulVec_one {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (hME : IsStandardizedMatrixExponentialRep α T) :
    IsMatrixExponentialRep α T (-(T *ᵥ (1 : ι → ℝ))) := by
  have ht : -(T *ᵥ (1 : ι → ℝ)) = -T *ᵥ (fun _ ↦ (1 : ℝ)) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  exact ht ▸ hME.isMatrixExponentialRep

private lemma bvPsiLim_dotProduct_vec (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (v : ι → ℝ) :
    bvPsiLim d lam q α T ⬝ᵥ v =
      (lam / d) *
        matrixExpLST α T v
          (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) := by
  rw [bvPsiLim_def, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec, matrixExpLST_apply]

omit [DecidableEq ι] in
private lemma vecMul_vecMulVec (u v w : ι → ℝ) :
    u ᵥ* Matrix.vecMulVec v w = (u ⬝ᵥ v) • w := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]

private lemma resolvent_sub_eq {T : Matrix ι ι ℝ} {a b : ℝ}
    (ha : IsUnit (a • (1 : Matrix ι ι ℝ) - T)) (hb : IsUnit (b • (1 : Matrix ι ι ℝ) - T)) :
    (a • (1 : Matrix ι ι ℝ) - T)⁻¹ - (b • (1 : Matrix ι ι ℝ) - T)⁻¹ =
      (b - a) • ((a • (1 : Matrix ι ι ℝ) - T)⁻¹ * (b • (1 : Matrix ι ι ℝ) - T)⁻¹) := by
  have hda : IsUnit (a • (1 : Matrix ι ι ℝ) - T).det := (Matrix.isUnit_iff_isUnit_det _).mp ha
  have hdb : IsUnit (b • (1 : Matrix ι ι ℝ) - T).det := (Matrix.isUnit_iff_isUnit_det _).mp hb
  have hdiff : (b • (1 : Matrix ι ι ℝ) - T) - (a • (1 : Matrix ι ι ℝ) - T) =
      (b - a) • (1 : Matrix ι ι ℝ) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  calc (a • (1 : Matrix ι ι ℝ) - T)⁻¹ - (b • (1 : Matrix ι ι ℝ) - T)⁻¹
      = (a • (1 : Matrix ι ι ℝ) - T)⁻¹ *
            ((b • (1 : Matrix ι ι ℝ) - T) * (b • (1 : Matrix ι ι ℝ) - T)⁻¹) -
          ((a • (1 : Matrix ι ι ℝ) - T)⁻¹ * (a • (1 : Matrix ι ι ℝ) - T)) *
            (b • (1 : Matrix ι ι ℝ) - T)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdb, Matrix.nonsing_inv_mul _ hda,
            Matrix.mul_one, Matrix.one_mul]
    _ = (a • (1 : Matrix ι ι ℝ) - T)⁻¹ *
          ((b • (1 : Matrix ι ι ℝ) - T) - (a • (1 : Matrix ι ι ℝ) - T)) *
          (b • (1 : Matrix ι ι ℝ) - T)⁻¹ := by noncomm_ring
    _ = (b - a) • ((a • (1 : Matrix ι ι ℝ) - T)⁻¹ * (b • (1 : Matrix ι ι ℝ) - T)⁻¹) := by
          rw [hdiff, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Exact Wiener–Hopf factorization for the bounded-variation matrix-exponential Laplace exponent:
for every `θ` with `IsUnit (θ • 1 - T)`,
`ψ(θ) - q = d (θ - Φ_q) (1 - Ψ (θ I - T)⁻¹ t)`. -/
theorem bvPsiLim_wienerHopf_factorization {d lam q : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    {θ : ℝ} (hθ : IsUnit (θ • (1 : Matrix ι ι ℝ) - T)) :
    meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))) θ - q =
      d * (θ - laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) *
        (1 - bvPsiLim d lam q α T ⬝ᵥ
          ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (1 : ι → ℝ))))) := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let ψ := meLaplaceExponent d 0 lam α T t
  let Φq := laplaceRightInverse ψ q
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  have hres := resolvent_sub_eq (hME'.isHurwitzStable.isUnit_smul_one_sub hΦ_nn) hθ
  have hroot : ψ Φq = q :=
    meLaplaceExponent_laplaceRightInverse_eq (Or.inl ⟨rfl, hd⟩) lam hME' hq
  have hprod :
      d * (θ - Φq) * (bvPsiLim d lam q α T ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t)) =
        lam * (matrixExpLST α T t Φq - matrixExpLST α T t θ) := by
    have h1 : bvPsiLim d lam q α T ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t) =
        (lam / d) *
          (α ⬝ᵥ (((Φq • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ • (1 : Matrix ι ι ℝ) - T)⁻¹) *ᵥ t)) := by
      rw [bvPsiLim_dotProduct_vec, matrixExpLST_apply, Matrix.mulVec_mulVec]
    have h2 : (θ - Φq) *
        (α ⬝ᵥ (((Φq • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ • (1 : Matrix ι ι ℝ) - T)⁻¹) *ᵥ t)) =
        matrixExpLST α T t Φq - matrixExpLST α T t θ := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, ← hres, Matrix.sub_mulVec,
        dotProduct_sub, matrixExpLST_apply, matrixExpLST_apply]
    rw [h1]
    have hdne : d ≠ 0 := hd.ne'
    let X : ℝ :=
      α ⬝ᵥ (((Φq • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ • (1 : Matrix ι ι ℝ) - T)⁻¹) *ᵥ t)
    calc d * (θ - Φq) * ((lam / d) * X)
        = lam * ((θ - Φq) * X) := by field_simp [hdne]
      _ = lam * (matrixExpLST α T t Φq - matrixExpLST α T t θ) := by rw [h2]
  have hsub : ψ θ - q = ψ θ - ψ Φq := by rw [hroot]
  rw [hsub]
  simp only [ψ, meLaplaceExponent_apply]
  linarith [hprod]

/-- Derivative identity `1 - Ψ ⬝ᵥ ν = ψ'(Φ_q) / d`. -/
theorem bvPsiLim_dotProduct_nu {d lam q : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    1 - bvPsiLim d lam q α T ⬝ᵥ bvNu d lam q α T =
      deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) / d := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let Φq := laplaceRightInverse (meLaplaceExponent d 0 lam α T t) q
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  have hderiv := deriv_meLaplaceExponent d 0 lam α hME'.isHurwitzStable t hΦ_nn
  have hdot : bvPsiLim d lam q α T ⬝ᵥ bvNu d lam q α T =
      (lam / d) * (α ⬝ᵥ ((((Φq • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t)) := by
    rw [bvPsiLim_dotProduct_vec, bvNu_def, matrixExpLST_apply, Matrix.mulVec_mulVec, ← sq]
  rw [hdot, hderiv]
  have hdne : d ≠ 0 := hd.ne'
  field_simp [hdne]; ring

/-- Classical bounded-variation boundary value `W^(q)(0) = 1 / d`. -/
theorem bvScaleFunction_zero_eq_inv_d {d lam q : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv :
      0 < deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q)) :
    bvScaleFunction d lam q α T 0 = d⁻¹ := by
  rw [bvScaleFunction_of_nonneg d lam q α T le_rfl]
  simp only [mul_zero, Real.exp_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [bvPsiLim_dotProduct_nu (lam := lam) hd hq hME, div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ hderiv.ne', one_mul]

end ScaleFunctionAndAlgebra

/-! ### 2. Hurwitz Stability of `G - Φ_q I` and Exact Laplace Transform -/

section HurwitzAndLaplace

private lemma isUnit_det_complex_smul_one_sub {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    {w : ℂ} (hw : 0 ≤ w.re) :
    IsUnit (w • (1 : Matrix ι ι ℂ) - T.map (algebraMap ℝ ℂ)).det := by
  refine isUnit_iff_ne_zero.mpr fun hzero ↦ ?_
  have haeval : Polynomial.aeval w T.charpoly = 0 := by
    have h1 : Polynomial.aeval w T.charpoly = (T.map (algebraMap ℝ ℂ)).charpoly.eval w := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [h1, Matrix.eval_charpoly]
    have hmat : Matrix.scalar ι w - T.map (algebraMap ℝ ℂ) =
        w • (1 : Matrix ι ι ℂ) - T.map (algebraMap ℝ ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hmat, hzero]
  linarith [Matrix.isHurwitzStable_iff.mp hT w haeval]

private lemma complex_resolvent_eq_integral {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    (a b : ι → ℂ) {w : ℂ} (hw : 0 ≤ w.re) :
    ∫ y in Ioi (0 : ℝ),
        Complex.exp (-w * (y : ℂ)) *
          (a ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ b)) =
      a ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - T.map (algebraMap ℝ ℂ))⁻¹ *ᵥ b) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let Tℂ : Matrix ι ι ℂ := T.map (algebraMap ℝ ℂ)
  have hdet_unit := isUnit_det_complex_smul_one_sub hT hw
  let u : ι → ℂ := (w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ b
  let L : Matrix ι ι ℝ →L[ℝ] ℂ :=
    { toFun := fun M ↦ a ⬝ᵥ ((M.map (algebraMap ℝ ℂ)) *ᵥ u)
      map_add' := fun M N ↦ by
        have hmap : (M + N).map (algebraMap ℝ ℂ) =
            M.map (algebraMap ℝ ℂ) + N.map (algebraMap ℝ ℂ) := by
          ext i j; simp
        rw [hmap, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by
        change a ⬝ᵥ (((c • M).map (algebraMap ℝ ℂ)) *ᵥ u) =
          (c : ℂ) * (a ⬝ᵥ ((M.map (algebraMap ℝ ℂ)) *ᵥ u))
        have hmap : (c • M).map (algebraMap ℝ ℂ) = (c : ℂ) • M.map (algebraMap ℝ ℂ) := by
          ext i j; simp
        rw [hmap, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      cont := by
        have heq : (fun M : Matrix ι ι ℝ ↦ a ⬝ᵥ ((M.map (algebraMap ℝ ℂ)) *ᵥ u)) =
            fun M ↦ ∑ i : ι, ∑ j : ι, a i * ((M i j : ℂ) * u j) := by
          ext M; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [heq]; fun_prop }
  let g : ℝ → ℂ := fun y ↦ -(Complex.exp (-w * (y : ℂ)) * L (NormedSpace.exp (y • T)))
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt g
        (Complex.exp (-w * (y : ℂ)) *
          (a ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ b))) y := by
    intro y _
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)))
        (Complex.exp (-w * (y : ℂ)) * (-w)) y :=
      (Complex.hasDerivAt_exp (-w * (y : ℂ))).comp y
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-w))
    have hd_L : HasDerivAt (fun s : ℝ ↦ L (NormedSpace.exp (s • T)))
        (L (NormedSpace.exp (y • T) * T)) y :=
      L.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_exp_smul_const T y)
    refine (hd_exp.mul hd_L).neg.congr_deriv ?_
    have hmul : L (NormedSpace.exp (y • T) * T) =
        a ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ (Tℂ *ᵥ u)) := by
      have hmap_mul : (NormedSpace.exp (y • T) * T).map (algebraMap ℝ ℂ) =
          (NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ) * Tℂ := by
        ext i j; simp [Matrix.mul_apply, Tℂ]
      simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [hmap_mul, ← Matrix.mulVec_mulVec]
    have hcancel : (w • (1 : Matrix ι ι ℂ) - Tℂ) *ᵥ u = b := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_unit, Matrix.one_mulVec]
    have hcomb : a ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ b) =
        w * L (NormedSpace.exp (y • T)) - L (NormedSpace.exp (y • T) * T) := by
      rw [← hcancel, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, hmul]
      rfl
    rw [hcomb]; ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hL0 : Tendsto (fun y : ℝ ↦ L (NormedSpace.exp (y • T))) atTop (𝓝 0) := by
      simpa [Function.comp_def, map_zero] using
        (L.continuous.tendsto 0).comp hT.tendsto_exp_smul_atTop_zero
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun y hy ↦ ?_⟩) (by simpa using hL0.norm)
    dsimp only [g]
    rw [norm_neg, norm_mul, Complex.norm_exp, show (-w * (y : ℂ)).re = -w.re * y by simp]
    simpa [one_mul] using mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by nlinarith)) (norm_nonneg _)
  have hint : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-w * (y : ℂ)) *
        (a ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ b))) (Ioi 0) := by
    obtain ⟨K, γ, hK, hγ, hdecay⟩ := hT.exists_l2_opNorm_exp_smul_le
    let C : ℝ := (∑ i : ι, ∑ j : ι, ‖a i‖ * ‖b j‖) * K
    have hdom : IntegrableOn (fun y : ℝ ↦ C * Real.exp (-γ * y)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul C
    have hcont : Continuous fun y : ℝ ↦
        Complex.exp (-w * (y : ℂ)) *
          (a ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ b)) := by
      have heq : (fun y : ℝ ↦
          Complex.exp (-w * (y : ℂ)) *
            (a ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ b))) =
          fun y : ℝ ↦ Complex.exp (-w * (y : ℂ)) *
            ∑ i : ι, ∑ j : ι, a i * (((NormedSpace.exp (y • T) i j : ℝ) : ℂ) * b j) := by
        ext y; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [heq]
      have hexp_cont : ∀ i j : ι, Continuous fun y : ℝ ↦ NormedSpace.exp (y • T) i j := fun i j ↦
        (continuous_apply j).comp ((continuous_apply i).comp
          ((NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℝ)).comp
            (continuous_id.smul continuous_const)))
      fun_prop
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [norm_mul, Complex.norm_exp, show (-w * (y : ℂ)).re = -w.re * y by simp]
    have hmat_le : ‖a ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ b)‖ ≤
        C * Real.exp (-γ * y) := by
      let M := NormedSpace.exp (y • T)
      have hval : a ⬝ᵥ ((M.map (algebraMap ℝ ℂ)) *ᵥ b) =
          ∑ i : ι, ∑ j : ι, a i * ((M i j : ℂ) * b j) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hval]
      calc ‖∑ i : ι, ∑ j : ι, a i * ((M i j : ℂ) * b j)‖
          ≤ ∑ i : ι, ∑ j : ι, ‖a i * ((M i j : ℂ) * b j)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
        _ ≤ ∑ i : ι, ∑ j : ι, (‖a i‖ * ‖b j‖) * (K * Real.exp (-γ * y)) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                show ‖a i‖ * (|M i j| * ‖b j‖) = (‖a i‖ * ‖b j‖) * |M i j| by ring]
              exact mul_le_mul_of_nonneg_left
                ((Matrix.norm_apply_le_l2_opNorm M i j).trans (hdecay y hy.le)) (by positivity)
        _ = C * Real.exp (-γ * y) := by
              dsimp only [C]
              simp_rw [← Finset.sum_mul, mul_assoc]
    simpa [one_mul] using mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) hmat_le
      (norm_nonneg _) zero_le_one
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  have h1 : (1 : Matrix ι ι ℝ).map (algebraMap ℝ ℂ) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_smul,
    NormedSpace.exp_zero, zero_sub, neg_neg]
  change a ⬝ᵥ (((1 : Matrix ι ι ℝ).map (algebraMap ℝ ℂ)) *ᵥ u) = _
  rw [h1, Matrix.one_mulVec]

/-- Hurwitz stability of `G - Φ_q I` when `0 < ψ'(Φ_q)`. -/
theorem isHurwitzStable_bvGenerator_sub_phi {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv :
      0 < deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q)) :
    (bvGenerator T (bvPsiLim d lam q α T) -
      laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
        (1 : Matrix ι ι ℝ)).IsHurwitzStable := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let ψ := meLaplaceExponent d 0 lam α T t
  let Φq := laplaceRightInverse ψ q
  let Ψ := bvPsiLim d lam q α T
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hT := hME'.isHurwitzStable
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv heig
  by_contra hge
  push Not at hge
  let w : ℂ := z + (Φq : ℂ)
  have hw_re_ge : Φq ≤ w.re := by simp [w]; linarith
  have hw_re_nn : 0 ≤ w.re := hΦ_nn.trans hw_re_ge
  let Tℂ : Matrix ι ι ℂ := T.map (algebraMap ℝ ℂ)
  let tℂ : ι → ℂ := fun i ↦ (t i : ℂ)
  let Ψℂ : ι → ℂ := fun i ↦ (Ψ i : ℂ)
  have hdet_unit := isUnit_det_complex_smul_one_sub hT hw_re_nn
  have heig' : (w • (1 : Matrix ι ι ℂ) - Tℂ) *ᵥ v = (Ψℂ ⬝ᵥ v) • tℂ := by
    have hmap : ((bvGenerator T Ψ - Φq • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)) *ᵥ v =
        Tℂ *ᵥ v + (Ψℂ ⬝ᵥ v) • tℂ - (Φq : ℂ) • v := by
      have hmat_map :
          (bvGenerator T Ψ - Φq • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) =
            Tℂ + Matrix.vecMulVec tℂ Ψℂ - (Φq : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [bvGenerator_eq T Ψ]
        ext i j
        by_cases hij : i = j <;>
          simp [Tℂ, tℂ, Ψℂ, t, Matrix.vecMulVec_apply, hij]
      rw [hmat_map, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      congr 2
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hrew : (w • (1 : Matrix ι ι ℂ) - Tℂ) *ᵥ v = z • v + (Φq : ℂ) • v - Tℂ *ᵥ v := by
      ext i; simp only [w, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew, ← heig, hmap]; abel
  have hv_eq : v = (Ψℂ ⬝ᵥ v) • ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ) := by
    have h1 := congr_arg ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ ·) heig'
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
  have hΨv_ne : Ψℂ ⬝ᵥ v ≠ 0 := fun h0 ↦ hv (by rw [hv_eq, h0, zero_smul])
  have hchar_eq : Ψℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ) = 1 := by
    have hdot := congr_arg (Ψℂ ⬝ᵥ ·) hv_eq
    rw [dotProduct_smul, smul_eq_mul] at hdot
    exact mul_left_cancel₀ hΨv_ne (by rw [mul_one, ← hdot])
  have hΨexp_nn : ∀ y : ℝ, 0 < y → 0 ≤ Ψ ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) := by
    intro y hy
    change 0 ≤ bvPsiLim d lam q α T ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t)
    rw [bvPsiLim_dotProduct_vec,
      ← integral_Ioi_exp_neg_mul_matrixExp α hT (NormedSpace.exp (y • T) *ᵥ t) hΦ_nn]
    refine mul_nonneg (div_pos hlam hd).le
      (setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
    refine mul_nonneg (Real.exp_nonneg _) ?_
    have hexp_add : NormedSpace.exp (u • T) *ᵥ (NormedSpace.exp (y • T) *ᵥ t) =
        NormedSpace.exp ((u + y) • T) *ᵥ t := by
      rw [Matrix.mulVec_mulVec, add_smul,
        NormedSpace.exp_add_of_commute (((Commute.refl T).smul_left u).smul_right y)]
    rw [hexp_add]
    have hdn := hME'.density_nonneg (u + y)
    rwa [matrixExpDensity_of_pos α T t (add_pos hu hy)] at hdn
  have hnorm_le : ‖Ψℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ)‖ ≤
      Ψ ⬝ᵥ bvNu d lam q α T := by
    rw [← complex_resolvent_eq_integral hT Ψℂ tℂ hw_re_nn]
    have hcast : ∀ y : ℝ,
        Ψℂ ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ tℂ) =
          ((Ψ ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) : ℝ) : ℂ) := fun y ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap, Ψℂ, tℂ]
      push_cast; rfl
    have hbound_y : ∀ y ∈ Ioi (0 : ℝ),
        ‖Complex.exp (-w * (y : ℂ)) *
            (Ψℂ ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ tℂ))‖ ≤
          Real.exp (-Φq * y) * (Ψ ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t)) := by
      intro y (hy : 0 < y)
      rw [hcast y, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hΨexp_nn y hy), show (-w * (y : ℂ)).re = -w.re * y by simp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (hΨexp_nn y hy)
    have hint_rhs := integrableOn_exp_neg_mul_matrixExp_Ioi Ψ hT t hΦ_nn
    have hint_lhs : IntegrableOn
        (fun y : ℝ ↦ ‖Complex.exp (-w * (y : ℂ)) *
          (Ψℂ ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ tℂ))‖) (Ioi 0) := by
      have hcont : Continuous fun y : ℝ ↦
          ‖Complex.exp (-w * (y : ℂ)) * ((Ψ ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) : ℝ) : ℂ)‖ :=
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp
            (continuous_const.dotProduct
              ((NormedSpace.exp_continuous.comp
                (continuous_id.smul continuous_const)).matrix_mulVec continuous_const)))).norm
      refine hint_rhs.mono' (hcont.congr fun y ↦ by rw [hcast y]).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbound_y y hy
    calc ‖∫ y in Ioi (0 : ℝ), Complex.exp (-w * (y : ℂ)) *
            (Ψℂ ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ tℂ))‖
        ≤ ∫ y in Ioi (0 : ℝ), ‖Complex.exp (-w * (y : ℂ)) *
            (Ψℂ ⬝ᵥ (((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ)) *ᵥ tℂ))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioi (0 : ℝ), Real.exp (-Φq * y) * (Ψ ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t)) :=
            setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hbound_y
      _ = Ψ ⬝ᵥ bvNu d lam q α T := by
            rw [integral_Ioi_exp_neg_mul_matrixExp Ψ hT t hΦ_nn, matrixExpLST_apply, bvNu_def]
  rw [hchar_eq, norm_one] at hnorm_le
  have hnu : 1 - Ψ ⬝ᵥ bvNu d lam q α T = deriv ψ Φq / d :=
    bvPsiLim_dotProduct_nu (lam := lam) hd hq hME
  have hpos : 0 < deriv ψ Φq / d := div_pos hderiv hd
  linarith

/-- Integrability of `x ↦ e^{-θ x} W^(q)(x)` on `(0, ∞)` for every `θ > Φ_q`. -/
theorem integrableOn_exp_neg_mul_bvScaleFunction {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv :
      0 < deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {θ : ℝ}
    (hθ : laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q < θ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-θ * x) * bvScaleFunction d lam q α T x) (Ioi 0) := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let ψ := meLaplaceExponent d 0 lam α T t
  let Φq := laplaceRightInverse ψ q
  let Ψ := bvPsiLim d lam q α T
  let G := bvGenerator T Ψ
  have hG_θ : (G - θ • (1 : Matrix ι ι ℝ)).IsHurwitzStable := by
    have hsplit : G - θ • (1 : Matrix ι ι ℝ) =
        (G - Φq • (1 : Matrix ι ι ℝ)) - (θ - Φq) • (1 : Matrix ι ι ℝ) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    exact (isHurwitzStable_bvGenerator_sub_phi hd hlam hq hME hderiv).isHurwitzStable_sub_smul_one
      (sub_nonneg.mpr hθ.le)
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(θ - Φq) * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-θ * x) * (Ψ ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ bvNu d lam q α T)))
      (Ioi 0) :=
    integrableOn_exp_neg_mul_matrixExp_Ioi_of_hurwitz_sub Ψ (bvNu d lam q α T) hG_θ
  have hcomb : IntegrableOn
      (fun x : ℝ ↦ (deriv ψ Φq)⁻¹ *
        (Real.exp (-(θ - Φq) * x) -
          Real.exp (-θ * x) * (Ψ ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ bvNu d lam q α T)))) (Ioi 0) :=
    (hint1.sub hint2).const_mul (deriv ψ Φq)⁻¹
  refine hcomb.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [bvScaleFunction_of_nonneg d lam q α T hx.le]
  have hexp : Real.exp (-θ * x) * Real.exp (Φq * x) = Real.exp (-(θ - Φq) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [ψ, Φq, Ψ, G, t]
  rw [← hexp]; ring

/-- Exact Laplace transform of `bvScaleFunction` for every `θ > Φ_q`:
`∫_{x > 0} e^{-θ x} W^(q)(x) dx = (ψ(θ) - q)⁻¹`. -/
theorem integral_exp_neg_mul_bvScaleFunction {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv :
      0 < deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {θ : ℝ}
    (hθ : laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q < θ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * bvScaleFunction d lam q α T x =
      (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))) θ - q)⁻¹ := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let ψ := meLaplaceExponent d 0 lam α T t
  let Φq := laplaceRightInverse ψ q
  let Ψ := bvPsiLim d lam q α T
  let G := bvGenerator T Ψ
  let ν := bvNu d lam q α T
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hT := hME'.isHurwitzStable
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  have hθ_nn : 0 ≤ θ := hΦ_nn.trans hθ.le
  have hG_θ : (G - θ • (1 : Matrix ι ι ℝ)).IsHurwitzStable := by
    have hsplit : G - θ • (1 : Matrix ι ι ℝ) =
        (G - Φq • (1 : Matrix ι ι ℝ)) - (θ - Φq) • (1 : Matrix ι ι ℝ) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    exact (isHurwitzStable_bvGenerator_sub_phi hd hlam hq hME hderiv).isHurwitzStable_sub_smul_one
      (sub_nonneg.mpr hθ.le)
  have hdet_G : IsUnit (θ • (1 : Matrix ι ι ℝ) - G).det := by
    have hunit : IsUnit (θ • (1 : Matrix ι ι ℝ) - G) := by
      simpa [zero_smul, zero_sub, neg_sub] using hG_θ.isUnit_smul_one_sub (le_refl (0 : ℝ))
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hunit_Tθ : IsUnit (θ • (1 : Matrix ι ι ℝ) - T) := hT.isUnit_smul_one_sub hθ_nn
  have hdet_Tθ : IsUnit (θ • (1 : Matrix ι ι ℝ) - T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit_Tθ
  have hunit_TΦ : IsUnit (Φq • (1 : Matrix ι ι ℝ) - T) := hT.isUnit_smul_one_sub hΦ_nn
  have hdet_TΦ : IsUnit (Φq • (1 : Matrix ι ι ℝ) - T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit_TΦ
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(θ - Φq) * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-θ * x) * (Ψ ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ ν))) (Ioi 0) :=
    integrableOn_exp_neg_mul_matrixExp_Ioi_of_hurwitz_sub Ψ ν hG_θ
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      Real.exp (-θ * x) * bvScaleFunction d lam q α T x =
        (deriv ψ Φq)⁻¹ *
          (Real.exp (-(θ - Φq) * x) -
            Real.exp (-θ * x) * (Ψ ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ ν))) := fun x hx ↦ by
    rw [bvScaleFunction_of_nonneg d lam q α T hx.le]
    have hexp : Real.exp (-θ * x) * Real.exp (Φq * x) = Real.exp (-(θ - Φq) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [ψ, Φq, Ψ, G, ν, t]; rw [← hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_sub hint1 hint2, integral_Ioi_exp_neg_mul_matrixExp_of_hurwitz_sub Ψ ν hG_θ,
    matrixExpLST_apply]
  have hsub_pos : 0 < θ - Φq := sub_pos.mpr hθ
  have hi1 : ∫ x in Ioi (0 : ℝ), Real.exp (-(θ - Φq) * x) = (θ - Φq)⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith : -(θ - Φq) < 0) 0]
    simp only [mul_zero, Real.exp_zero, neg_sub]
    have hne : Φq - θ ≠ 0 := by linarith
    field_simp [hsub_pos.ne', hne]; ring
  rw [hi1]
  let Rθ : Matrix ι ι ℝ := (θ • (1 : Matrix ι ι ℝ) - T)⁻¹
  let RΦ : Matrix ι ι ℝ := (Φq • (1 : Matrix ι ι ℝ) - T)⁻¹
  let RG : Matrix ι ι ℝ := (θ • (1 : Matrix ι ι ℝ) - G)⁻¹
  let r : ℝ := Ψ ⬝ᵥ (Rθ *ᵥ t)
  have hwh : ψ θ - q = d * (θ - Φq) * (1 - r) := by
    simpa [ψ, Φq, Ψ, Rθ, r, t] using
      bvPsiLim_wienerHopf_factorization (lam := lam) hd hq hME hunit_Tθ
  have hψ_gt : 0 < ψ θ - q :=
    sub_pos.mpr (psi_gt_of_gt_laplaceRightInverse
      (IsMatrixExponentialRep.meLaplaceExponent_zero hME' d 0 lam)
      (tendsto_meLaplaceExponent_atTop (Or.inl ⟨rfl, hd⟩) lam α T t) hq hθ)
  have h1mr_pos : 0 < 1 - r :=
    pos_of_mul_pos_right (hwh ▸ hψ_gt) (mul_pos hd hsub_pos).le
  have hsm : (1 - r) • (Ψ ᵥ* RG) = Ψ ᵥ* Rθ := by
    have hsplit : θ • (1 : Matrix ι ι ℝ) - G =
        (θ • (1 : Matrix ι ι ℝ) - T) - Matrix.vecMulVec t Ψ := by
      dsimp only [G, t]; rw [bvGenerator_eq T Ψ]; abel
    have hleft : (Ψ ᵥ* Rθ) ᵥ* (θ • (1 : Matrix ι ι ℝ) - G) = (1 - r) • Ψ := by
      rw [hsplit, Matrix.vecMul_sub, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet_Tθ,
        Matrix.vecMul_one, vecMul_vecMulVec, ← Matrix.dotProduct_mulVec]
      ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r]; ring
    calc (1 - r) • (Ψ ᵥ* RG)
        = ((1 - r) • Ψ) ᵥ* RG := (Matrix.smul_vecMul _ _ _).symm
      _ = ((Ψ ᵥ* Rθ) ᵥ* (θ • (1 : Matrix ι ι ℝ) - G)) ᵥ* RG := by rw [hleft]
      _ = (Ψ ᵥ* Rθ) ᵥ* ((θ • (1 : Matrix ι ι ℝ) - G) * RG) := Matrix.vecMul_vecMul _ _ _
      _ = Ψ ᵥ* Rθ := by rw [Matrix.mul_nonsing_inv _ hdet_G, Matrix.vecMul_one]
  have hdot_G : (1 - r) * (Ψ ⬝ᵥ (RG *ᵥ ν)) = Ψ ⬝ᵥ (Rθ *ᵥ ν) := by
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct, hsm]
  have hcomm_res : RΦ * Rθ = Rθ * RΦ := by
    have hmul : (Φq • (1 : Matrix ι ι ℝ) - T) * (θ • (1 : Matrix ι ι ℝ) - T) =
        (θ • (1 : Matrix ι ι ℝ) - T) * (Φq • (1 : Matrix ι ι ℝ) - T) := by
      ext i j
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hli : (RΦ * Rθ) * ((θ • (1 : Matrix ι ι ℝ) - T) * (Φq • (1 : Matrix ι ι ℝ) - T)) = 1 := by
      calc (RΦ * Rθ) * ((θ • (1 : Matrix ι ι ℝ) - T) * (Φq • (1 : Matrix ι ι ℝ) - T))
          = RΦ * ((Rθ * (θ • (1 : Matrix ι ι ℝ) - T)) * (Φq • (1 : Matrix ι ι ℝ) - T)) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.nonsing_inv_mul _ hdet_Tθ, Matrix.one_mul,
                Matrix.nonsing_inv_mul _ hdet_TΦ]
    have hri : ((Φq • (1 : Matrix ι ι ℝ) - T) * (θ • (1 : Matrix ι ι ℝ) - T)) * (Rθ * RΦ) = 1 := by
      calc ((Φq • (1 : Matrix ι ι ℝ) - T) * (θ • (1 : Matrix ι ι ℝ) - T)) * (Rθ * RΦ)
          = (Φq • (1 : Matrix ι ι ℝ) - T) * (((θ • (1 : Matrix ι ι ℝ) - T) * Rθ) * RΦ) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.mul_nonsing_inv _ hdet_Tθ, Matrix.one_mul,
                Matrix.mul_nonsing_inv _ hdet_TΦ]
    calc RΦ * Rθ
        = (RΦ * Rθ) * (((Φq • (1 : Matrix ι ι ℝ) - T) * (θ • (1 : Matrix ι ι ℝ) - T)) *
            (Rθ * RΦ)) := by rw [hri, Matrix.mul_one]
      _ = ((RΦ * Rθ) * ((θ • (1 : Matrix ι ι ℝ) - T) * (Φq • (1 : Matrix ι ι ℝ) - T))) *
            (Rθ * RΦ) := by rw [hmul, ← Matrix.mul_assoc]
      _ = Rθ * RΦ := by rw [hli, Matrix.one_mul]
  have hdot_T : (θ - Φq) * (Ψ ⬝ᵥ (Rθ *ᵥ ν)) = Ψ ⬝ᵥ ν - r := by
    have hres := resolvent_sub_eq hunit_TΦ hunit_Tθ
    change (θ - Φq) * (Ψ ⬝ᵥ (Rθ *ᵥ (RΦ *ᵥ t))) = Ψ ⬝ᵥ (RΦ *ᵥ t) - Ψ ⬝ᵥ (Rθ *ᵥ t)
    rw [Matrix.mulVec_mulVec, ← hcomm_res, ← smul_eq_mul, ← dotProduct_smul,
      ← Matrix.smul_mulVec, ← hres, Matrix.sub_mulVec, dotProduct_sub]
  have hG_val : Ψ ⬝ᵥ (RG *ᵥ ν) = (Ψ ⬝ᵥ ν - r) / ((θ - Φq) * (1 - r)) :=
    (eq_div_iff (mul_ne_zero hsub_pos.ne' h1mr_pos.ne')).mpr (by
      calc Ψ ⬝ᵥ (RG *ᵥ ν) * ((θ - Φq) * (1 - r))
          = (θ - Φq) * ((1 - r) * (Ψ ⬝ᵥ (RG *ᵥ ν))) := by ring
        _ = (θ - Φq) * (Ψ ⬝ᵥ (Rθ *ᵥ ν)) := by rw [hdot_G]
        _ = Ψ ⬝ᵥ ν - r := hdot_T)
  have hnu : 1 - Ψ ⬝ᵥ ν = deriv ψ Φq / d := bvPsiLim_dotProduct_nu (lam := lam) hd hq hME
  have hnu' : (1 - Ψ ⬝ᵥ ν) * d = deriv ψ Φq := by rw [hnu, div_mul_cancel₀ _ hd.ne']
  change (deriv ψ Φq)⁻¹ * ((θ - Φq)⁻¹ - Ψ ⬝ᵥ (RG *ᵥ ν)) = (ψ θ - q)⁻¹
  rw [hwh, hG_val]
  have hd_ne : deriv ψ Φq ≠ 0 := hderiv.ne'
  have hd_ne' : d ≠ 0 := hd.ne'
  field_simp [hd_ne, hd_ne', hsub_pos.ne', h1mr_pos.ne']
  linarith [hnu']

end HurwitzAndLaplace

/-! ### 3. Main Theorem 2.2 (`teoScaleFnBV`) -/

section MainTheorem

/-- Uniqueness of the bounded-variation `q`-scale function (`teoScaleFnBV`, `(2.10)`):
any `W` satisfying `IsScaleFunction ψ q W` agrees with `bvScaleFunction d lam q α T` for all
`x ≥ 0`. -/
theorem eq_bvScaleFunction_of_isScaleFunction {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv :
      0 < deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {W : ℝ → ℝ}
    (hW : IsScaleFunction (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q W)
    {x : ℝ} (hx : 0 ≤ x) :
    W x = bvScaleFunction d lam q α T x := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let Φq := laplaceRightInverse (meLaplaceExponent d 0 lam α T t) q
  let s₀ : ℝ := Φq + 1
  have hs₀ : Φq < s₀ := lt_add_one Φq
  have hconv : ∀ (f : ℝ → ℝ) (s : ℝ),
      (fun y : ℝ ↦ Real.exp (-(s * y)) * f y) = fun y ↦ Real.exp (-s * y) * f y := fun _ _ ↦ by
    ext y; simp [neg_mul]
  have hEqOn : EqOn W (bvScaleFunction d lam q α T) (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn
      (hW.continuousOn.mono Ioi_subset_Ici_self)
      ((continuousOn_bvScaleFunction d lam q α T).mono Ioi_subset_Ici_self)
      (by simpa only [hconv] using hW.integrableOn_exp_mul hs₀)
      (by simpa only [hconv] using
        integrableOn_exp_neg_mul_bvScaleFunction hd hlam hq hME hderiv hs₀)
      fun s hs ↦ by
        have hlt : Φq < s := hs₀.trans_le hs
        simpa only [hconv] using
          (hW.integral_exp_mul hlt).trans
            (integral_exp_neg_mul_bvScaleFunction hd hlam hq hME hderiv hlt).symm
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact tendsto_nhds_unique
      ((hW.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      (((continuousOn_bvScaleFunction d lam q α T 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (eventually_nhdsWithin_of_forall fun _ hy ↦ (hEqOn hy).symm))
  · exact hEqOn hx_pos

/-- **Theorem 2.2** (`teoScaleFnBV` of Angtuncio Hernández–Peralta, `arXiv:2604.08889v1`):
for a bounded-variation spectrally negative Lévy process (`σ = 0`, `d > 0`) with Poisson jump
rate `λ > 0`, standardized matrix-exponential jump representation `(α, T)` (`t = -T 1`), and
killing rate `q ≥ 0` with `ψ'(Φ_q) > 0`:
1. `(2.10)` (`eq:scale_bv`): for every `x ≥ 0`,
   `W^(q)(x) = (ψ'(Φ_q))⁻¹ (e^{Φ_q x} - Ψ e^{G x} ν)` with `G = T + t Ψ` and
   `ν = (Φ_q I - T)⁻¹ t`;
2. `(2.11)` (`eq:Psi_bv`): `Ψ ((λ + q) I - d T - d t Ψ) = λ α`;
3. `(2.12)` (`eq:iteration_bv1`): `Ψ_n → Ψ` as `n → ∞`. -/
theorem theorem_scaleFnBV {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv :
      0 < deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {W : ℝ → ℝ}
    (hW : IsScaleFunction (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q W) :
    (∀ x ≥ 0,
      W x =
        (deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
          (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))⁻¹ *
          (Real.exp
              (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q * x) -
            bvPsiLim d lam q α T ⬝ᵥ
              (NormedSpace.exp (x • bvGenerator T (bvPsiLim d lam q α T)) *ᵥ
                bvNu d lam q α T))) ∧
    bvPsiLim d lam q α T ᵥ*
        ((lam + q) • (1 : Matrix ι ι ℝ) - d • T -
          d • Matrix.vecMulVec (-(T *ᵥ (1 : ι → ℝ))) (bvPsiLim d lam q α T)) =
      lam • α ∧
    Tendsto (bvPsiIter d lam q α T) atTop (𝓝 (bvPsiLim d lam q α T)) := by
  refine ⟨fun x hx ↦ ?_, bvPsiLim_riccati hd hq hME, tendsto_bvPsiIter hd hlam hq hME⟩
  rw [eq_bvScaleFunction_of_isScaleFunction hd hlam hq hME hderiv hW hx,
    bvScaleFunction_of_nonneg d lam q α T hx]

end MainTheorem

end Papers.arxiv_2604_08889
