module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oliver Jenkinson and Mark Pollicott, "An elementary proof of Brémont's theorem on the convergence
of equilibrium measures at temperature zero", arXiv:2610.19990v1 (source cold12.tex, submitted
2026-10-14, updated 2026-10-15), https://arxiv.org/abs/2610.19990v1. Original paper copyright (c)
2026 Oliver Jenkinson and Mark Pollicott, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_19990/README.md. -/

public import Papers.arxiv_2610_19990.BoundedAlgebraicLimit
public import Papers.arxiv_2610_19990.ExtremalMeasures
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Dynamical Zeta Determinant Formula for Equilibrium Integrals

Two-coordinate potentials on one-sided Markov shifts, spectral pressure identification via left
Perron–Frobenius eigenvectors, the twisted transfer matrix $B_{t,u}$ and dynamical zeta determinant
$\Delta(z, t, u) = \det(I - z B_{t,u})$, combinatorial principal-minor expansions and membership of
coefficients in $\mathcal{E}$ and $\mathcal{E}_{\mathbb{Q}}$, real-analytic implicit-function
regularity of the reciprocal Perron root $z(t, u) = e^{-P(t f + u g)}$, the variational derivative
formula $m_{tf}(g) \, z(t) \, \partial_z \Delta(z(t), t, 0) = \partial_u \Delta(z(t), t, 0)$, and
the resulting polynomial identities over $\mathcal{E}$ and $\mathcal{E}_{\mathbb{Q}}$.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2610_19990`:

- Two-coordinate potentials and pressure: `twoCoordPotential`,
  `isLocallyConstantAtLevel_twoCoordPotential`,
  `isLocallyConstantPotential_twoCoordPotential`,
  `sftTopologicalPressure_twoCoordPotential_eq`.
- Twisted transfer matrix and zeta determinant: `twistedTransferMatrix`,
  `isPrimitive_twistedTransferMatrix`, `isIrreducible_twistedTransferMatrix`,
  `zetaDet`, `zetaDet_eq_eval_charpolyRev`, `contDiff_zetaDet`,
  `zetaDetCoeff`, `zetaDetCoeff_zero`, `zetaDet_eq_sum_coeffs`.
- Principal-minor expansion and exponential sums: `admissiblePermCoeff`,
  `zetaDetCoeff_eq_sum`, `zetaDetCoeffAtZero`, `zetaDetCoeffDerivU`,
  `hasDerivAt_zetaDetCoeff_u_zero`, `zetaDetCoeffAtZero_mem_expSumRat`,
  `zetaDetCoeffAtZero_mem_expSumReal`, `zetaDetCoeffDerivU_mem_expSumReal`,
  `zetaDetCoeffDerivU_mem_expSumRat`.
- Partial derivatives and simple Perron zero: `zetaDetDerivZ`,
  `hasDerivAt_zetaDet_z`, `mul_zetaDetDerivZ_eq_sum`,
  `zetaDetDerivUZero`, `hasDerivAt_zetaDet_u_zero`, `zetaRoot`,
  `zetaRoot_pos`, `zetaRoot_eq_inv_ruelleEigenvalue`,
  `rootMultiplicity_charpolyRev_zetaRoot_eq_one`, `zetaDet_zetaRoot_eq_zero`,
  `zetaDetDerivZ_zetaRoot_ne_zero`.
- Implicit-function analyticity and equilibrium integral formula:
  `abs_sftTopologicalPressure_twoCoord_sub_le`,
  `continuous_sftTopologicalPressure_twoCoord`, `continuous_zetaRoot_prod`,
  `contDiffAt_zetaRoot_prod`, `contDiff_zetaRoot_prod`,
  `zetaRootAtZero`, `hasDerivAt_pressure_twisting_zero`,
  `hasDerivAt_zetaRoot_u_zero`,
  `equilibriumIntegral_mul_zetaRoot_mul_zetaDetDerivZ`,
  `equilibriumIntegral_eq_div`, `equilibriumIntegralAnalytic`,
  `equilibriumIntegralAnalytic_eq_of_isEquilibriumMeasure`,
  `abs_equilibriumIntegralAnalytic_apply_le`.
- Polynomial identities over $\mathcal{E}$ and $\mathcal{E}_{\mathbb{Q}}$:
  `zetaPhiPoly`, `zetaPsiOnePoly`, `zetaPsiTwoPoly`,
  `zetaPhiPolyRat`, `zetaPsiOnePolyRat`, `zetaPsiTwoPolyRat`,
  `natDegree_zetaPhiPoly_le`, `coeff_zetaPhiPoly_zero`,
  `natDegree_zetaPhiPolyRat_le`, `coeff_zetaPhiPolyRat_zero`,
  `eval_zetaPhiPoly_zetaRootAtZero`, `eval_zetaPhiPoly_zetaRootAtZero_apply`,
  `eval_zetaPsiOnePoly_zetaRootAtZero_ne_zero`,
  `equilibriumIntegralAnalytic_mul_eval_zetaPsiOnePoly`,
  `eval_zetaPhiPolyRat_zetaRootAtZero`,
  `eval_zetaPhiPolyRat_zetaRootAtZero_apply`,
  `eval_zetaPsiOnePolyRat_zetaRootAtZero_ne_zero`,
  `equilibriumIntegralAnalytic_mul_eval_zetaPsiOnePolyRat`.

## Source correspondence

Corresponds to `cold12.tex` (arXiv:2610.19990v1):
- `\label{sec:formula}` (lines 236–264): `twoCoordPotential`,
  `sftTopologicalPressure_twoCoordPotential_eq`, `twistedTransferMatrix`,
  `zetaDet`.
- `\label{lem:formula}` & `\label{eq:formula}` (lines 265–290): `zetaRoot`,
  `rootMultiplicity_charpolyRev_zetaRoot_eq_one`, `contDiffAt_zetaRoot_prod`,
  `zetaRootAtZero`, `hasDerivAt_pressure_twisting_zero`,
  `hasDerivAt_zetaRoot_u_zero`,
  `equilibriumIntegral_mul_zetaRoot_mul_zetaDetDerivZ`,
  `equilibriumIntegralAnalytic`.
- `\label{eq:coeffs}` & `\label{eq:coeffsQ}` (lines 292–312): `admissiblePermCoeff`,
  `zetaDetCoeff_eq_sum`, `zetaDetCoeffAtZero_mem_expSumReal`,
  `zetaDetCoeffDerivU_mem_expSumReal`, `zetaDetCoeffAtZero_mem_expSumRat`,
  `zetaDetCoeffDerivU_mem_expSumRat`.
- `\label{eq:zy}` (lines 402–422): `zetaPhiPoly`, `zetaPsiOnePoly`,
  `zetaPsiTwoPoly`, `zetaPhiPolyRat`, `zetaPsiOnePolyRat`,
  `zetaPsiTwoPolyRat`, and their root, nonvanishing, and product identities.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ContDiff Matrix Polynomial
open Dynamics

namespace Papers.arxiv_2610_19990

/-! ### 1. Two-Coordinate Potentials and Spectral Pressure Identification -/

section TwoCoordPotential

section Basic
variable {α : Type*}

/-- Potential on `OneSidedMarkovSpace T` depending only on the first two coordinates `(x_0, x_1)`.
-/
def twoCoordPotential {T : α → α → Prop} (φ : α × α → ℝ) (x : OneSidedMarkovSpace T) : ℝ :=
  φ (x.1 0, x.1 1)
lemma twoCoordPotential_def {T : α → α → Prop} (φ : α × α → ℝ) :
    (twoCoordPotential φ : OneSidedMarkovSpace T → ℝ) = fun x ↦ φ (x.1 0, x.1 1) := rfl
@[simp, grind =]
lemma twoCoordPotential_apply {T : α → α → Prop} (φ : α × α → ℝ) (x : OneSidedMarkovSpace T) :
    twoCoordPotential φ x = φ (x.1 0, x.1 1) := rfl

/-- Scalar multiplication of `twoCoordPotential` pushes inside the two-coordinate kernel. -/
theorem smul_twoCoordPotential {T : α → α → Prop} (c : ℝ) (φ : α × α → ℝ) :
    c • (twoCoordPotential φ : OneSidedMarkovSpace T → ℝ) =
      twoCoordPotential (fun p ↦ c * φ p) := by ext x; simp

/-- Every `twoCoordPotential φ` is locally constant at cylinder level `2`. -/
theorem isLocallyConstantAtLevel_twoCoordPotential (T : α → α → Prop) (φ : α × α → ℝ) :
    IsLocallyConstantAtLevel T 2 (twoCoordPotential φ) :=
  fun x y hxy ↦ by simp only [twoCoordPotential_apply, hxy 0 (by omega), hxy 1 (by omega)]

/-- Every `twoCoordPotential φ` is a locally constant potential on `OneSidedMarkovSpace T`. -/
theorem isLocallyConstantPotential_twoCoordPotential (T : α → α → Prop) (φ : α × α → ℝ) :
    IsLocallyConstantPotential T (twoCoordPotential φ) :=
  ⟨2, isLocallyConstantAtLevel_twoCoordPotential T φ⟩

end Basic

section SpectralPressureBridge
variable {α : Type*} [Fintype α]

private lemma sftTransferOp_iterate_mono_local {T : α → α → Prop}
    {ψ φ₁ φ₂ : OneSidedMarkovSpace T → ℝ} (h : ∀ y, φ₁ y ≤ φ₂ y) (n : ℕ)
    (x : OneSidedMarkovSpace T) :
    (sftTransferOp T ψ)^[n] φ₁ x ≤ (sftTransferOp T ψ)^[n] φ₂ x := by
  induction n generalizing x with
  | zero => exact h x
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact sftTransferOp_mono ih x

private lemma sftTransferOp_iterate_smul_local (T : α → α → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) (c : ℝ) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : OneSidedMarkovSpace T) :
    (sftTransferOp T ψ)^[n] (c • φ) x = c * (sftTransferOp T ψ)^[n] φ x := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (sftTransferOp T ψ)^[m] (c • φ) = c • (sftTransferOp T ψ)^[m] φ from funext ih,
      sftTransferOp_smul]

private lemma sftTransferOp_ruelleLeftEigenvector [Nonempty α] {T : α → α → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (φ : α × α → ℝ)
    (x : OneSidedMarkovSpace T) :
    sftTransferOp T (twoCoordPotential φ)
      (fun y ↦ Matrix.ruelleLeftEigenvector hirr φ (y.1 0)) x =
      Matrix.ruelleEigenvalue hirr φ * Matrix.ruelleLeftEigenvector hirr φ (x.1 0) := by
  classical
  have heig := congrFun (Matrix.transpose_mulVec_ruelleLeftEigenvector hirr φ) (x.1 0)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.ruelleMatrix_apply,
    Pi.smul_apply, smul_eq_mul] at heig
  rw [sftTransferOp_def, ← heig]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : T a (x.1 0)
  · rw [dite_eq_left ha, Matrix.transitionMatrix_apply_of ℝ ha, one_mul, twoCoordPotential_apply,
      oneSidedMarkovCons_val_zero, oneSidedMarkovCons_val_succ]
  · rw [dite_eq_right ha, Matrix.transitionMatrix_apply_of_not ℝ ha, zero_mul, zero_mul]

/-- For a primitive transition relation `T` on a finite nonempty alphabet, the symbolic topological
pressure of `twoCoordPotential φ` equals the Perron–Frobenius spectral pressure
`Matrix.spectralPressure hprim.isIrreducible φ`. -/
theorem sftTopologicalPressure_twoCoordPotential_eq [DecidableEq α] [Nonempty α]
    {T : α → α → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (φ : α × α → ℝ) :
    sftTopologicalPressure T (twoCoordPotential φ) =
      Matrix.spectralPressure hprim.isIrreducible φ := by
  obtain ⟨x₀⟩ := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  let hirr := hprim.isIrreducible
  let l := Matrix.ruelleLeftEigenvector hirr φ
  let lam := Matrix.ruelleEigenvalue hirr φ
  have hlam : 0 < lam := Matrix.ruelleEigenvalue_pos hirr φ
  let h : OneSidedMarkovSpace T → ℝ := fun x ↦ l (x.1 0)
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty l
  let C₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty l
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦
    Matrix.ruelleLeftEigenvector_pos hirr φ a
  have hlo (x : OneSidedMarkovSpace T) : c₀ ≤ h x := Finset.inf'_le l (Finset.mem_univ (x.1 0))
  have hhi (x : OneSidedMarkovSpace T) : h x ≤ C₀ := Finset.le_sup' l (Finset.mem_univ (x.1 0))
  have hC₀ : 0 < C₀ := hc₀.trans_le ((hlo x₀).trans (hhi x₀))
  have heig (n : ℕ) (x : OneSidedMarkovSpace T) :
      (sftTransferOp T (twoCoordPotential φ))^[n] h x = lam ^ n * h x := by
    induction n generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',
        show (sftTransferOp T (twoCoordPotential φ))^[k] h = (lam ^ k) • h from funext ih,
        sftTransferOp_smul, sftTransferOp_ruelleLeftEigenvector hirr φ x, pow_succ]; ring
  have hZ (n : ℕ) : (c₀ / C₀) * lam ^ n ≤ sftPartitionSum T (twoCoordPotential φ) n ∧
      sftPartitionSum T (twoCoordPotential φ) n ≤ (C₀ / c₀) * lam ^ n := by
    have hup (x : OneSidedMarkovSpace T) :
        (sftTransferOp T (twoCoordPotential φ))^[n] (fun _ ↦ 1) x ≤ (C₀ / c₀) * lam ^ n := by
      have h2 := sftTransferOp_iterate_mono_local (ψ := twoCoordPotential φ)
        (φ₁ := fun _ ↦ 1) (φ₂ := c₀⁻¹ • h)
        (fun y ↦ by simp [inv_mul_eq_div, one_le_div hc₀, hlo y]) n x
      rw [sftTransferOp_iterate_smul_local, heig] at h2
      have hnn : 0 ≤ c₀⁻¹ * lam ^ n := by positivity
      nlinarith [hhi x, show c₀⁻¹ * (lam ^ n * h x) = (c₀⁻¹ * lam ^ n) * h x by ring,
        show (C₀ / c₀) * lam ^ n = (c₀⁻¹ * lam ^ n) * C₀ by ring]
    have hdn (x : OneSidedMarkovSpace T) :
        (c₀ / C₀) * lam ^ n ≤ (sftTransferOp T (twoCoordPotential φ))^[n] (fun _ ↦ 1) x := by
      have h2 := sftTransferOp_iterate_mono_local (ψ := twoCoordPotential φ)
        (φ₁ := C₀⁻¹ • h) (φ₂ := fun _ ↦ 1)
        (fun y ↦ by simp [inv_mul_eq_div, div_le_one hC₀, hhi y]) n x
      rw [sftTransferOp_iterate_smul_local, heig] at h2
      have hnn : 0 ≤ C₀⁻¹ * lam ^ n := by positivity
      nlinarith [hlo x, show C₀⁻¹ * (lam ^ n * h x) = (C₀⁻¹ * lam ^ n) * h x by ring,
        show (c₀ / C₀) * lam ^ n = (C₀⁻¹ * lam ^ n) * c₀ by ring]
    rw [sftPartitionSum_def]
    exact ⟨(hdn x₀).trans (le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact hup x⟩ ⟨x₀, rfl⟩),
      csSup_le ⟨_, ⟨x₀, rfl⟩⟩ fun _ ⟨x, hr⟩ ↦ hr ▸ hup x⟩
  have hlog (c : ℝ) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
      Real.log (c * lam ^ n) / (n : ℝ) = Real.log c / (n : ℝ) + Real.log lam := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_mul hc.ne' (pow_pos hlam n).ne', Real.log_pow, add_div,
      mul_div_cancel_left₀ _ hn0]
  have ht (c : ℝ) :
      Tendsto (fun n : ℕ ↦ c / (n : ℝ) + Real.log lam) atTop (𝓝 (Real.log lam)) := by
    simpa [zero_add] using
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rw [Matrix.spectralPressure_def]
  exact sftTopologicalPressure_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ht (Real.log (c₀ / C₀))) (ht (Real.log (C₀ / c₀)))
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [← hlog _ (div_pos hc₀ hC₀) hn]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (mul_pos (div_pos hc₀ hC₀) (pow_pos hlam n)) (hZ n).1)
        (Nat.cast_nonneg n)⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [← hlog _ (div_pos hC₀ hc₀) hn]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (lt_of_lt_of_le (mul_pos (div_pos hc₀ hC₀) (pow_pos hlam n)) (hZ n).1)
          (hZ n).2) (Nat.cast_nonneg n)⟩))

end SpectralPressureBridge
end TwoCoordPotential

/-! ### 2. Twisted Transfer Matrix and Dynamical Zeta Determinant -/

section TwistedMatrixAndZetaDet

section MatrixDefs
variable {α : Type*}

/-- Twisted transfer matrix $B_{t,u}(i, j) = B(i, j) e^{t f_2(i, j) + u g_2(i, j)}$ associated with
a transition relation `T` and two-coordinate kernels `f₂, g₂`. -/
noncomputable def twistedTransferMatrix (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    Matrix α α ℝ :=
  Matrix.ruelleMatrix (Matrix.transitionMatrix ℝ T) (fun p ↦ t * f₂ p + u * g₂ p)
lemma twistedTransferMatrix_def (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    twistedTransferMatrix T f₂ g₂ t u =
      Matrix.ruelleMatrix (Matrix.transitionMatrix ℝ T) (fun p ↦ t * f₂ p + u * g₂ p) := rfl
@[simp, grind =]
lemma twistedTransferMatrix_apply (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) (i j : α) :
    twistedTransferMatrix T f₂ g₂ t u i j =
      Matrix.transitionMatrix ℝ T i j * Real.exp (t * f₂ (i, j) + u * g₂ (i, j)) := rfl

/-- At `u = 0`, `twistedTransferMatrix T f₂ g₂ t 0` is independent of `g₂`. -/
theorem twistedTransferMatrix_zero_right (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t : ℝ) :
    twistedTransferMatrix T f₂ g₂ t 0 =
      Matrix.ruelleMatrix (Matrix.transitionMatrix ℝ T) (fun p ↦ t * f₂ p) := by ext i j; simp

/-- Irreducibility of `Matrix.transitionMatrix ℝ T` transfers to `twistedTransferMatrix`. -/
theorem isIrreducible_twistedTransferMatrix {T : α → α → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    (twistedTransferMatrix T f₂ g₂ t u).IsIrreducible := hirr.ruelleMatrix _

/-- Primitivity of `Matrix.transitionMatrix ℝ T` transfers to `twistedTransferMatrix`. -/
theorem isPrimitive_twistedTransferMatrix [Fintype α] [DecidableEq α] {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    (twistedTransferMatrix T f₂ g₂ t u).IsPrimitive := hprim.ruelleMatrix _

end MatrixDefs

section ZetaDet
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Dynamical zeta determinant $\Delta(z, t, u) := \det(I - z B_{t,u})$. -/
noncomputable def zetaDet (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t u : ℝ) : ℝ :=
  Matrix.det (1 - z • twistedTransferMatrix T f₂ g₂ t u)
lemma zetaDet_def (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t u : ℝ) :
    zetaDet T f₂ g₂ z t u = Matrix.det (1 - z • twistedTransferMatrix T f₂ g₂ t u) := rfl

/-- `zetaDet T f₂ g₂ z t u` equals the evaluation at `z` of
`(twistedTransferMatrix T f₂ g₂ t u).charpolyRev`. -/
theorem zetaDet_eq_eval_charpolyRev (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t u : ℝ) :
    zetaDet T f₂ g₂ z t u = Polynomial.eval z (twistedTransferMatrix T f₂ g₂ t u).charpolyRev := by
  rw [zetaDet_def, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ω (f i)) :
    ContDiff ℝ ω (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint real-analytic (`ContDiff ℝ ω`) regularity of `((t, u), z) ↦ zetaDet T f₂ g₂ z t u`. -/
theorem contDiff_zetaDet (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) :
    ContDiff ℝ ω (fun w : (ℝ × ℝ) × ℝ ↦ zetaDet T f₂ g₂ w.2 w.1.1 w.1.2) := by
  have hentry (i j : α) :
      ContDiff ℝ ω (fun w : (ℝ × ℝ) × ℝ ↦
        (1 - w.2 • twistedTransferMatrix T f₂ g₂ w.1.1 w.1.2) i j) := by
    have hEq : (fun w : (ℝ × ℝ) × ℝ ↦
        (1 - w.2 • twistedTransferMatrix T f₂ g₂ w.1.1 w.1.2) i j) =
        fun w : (ℝ × ℝ) × ℝ ↦ (1 : Matrix α α ℝ) i j -
          w.2 * (Matrix.transitionMatrix ℝ T i j *
            Real.exp ((w.1.1 * f₂ (i, j)) + (w.1.2 * g₂ (i, j)))) := by ext w; simp
    rw [hEq]
    exact contDiff_const.sub (contDiff_snd.mul (contDiff_const.mul
      (((contDiff_fst.comp contDiff_fst).mul contDiff_const).add
        ((contDiff_snd.comp contDiff_fst).mul contDiff_const)).exp))
  have hdet : (fun w : (ℝ × ℝ) × ℝ ↦ zetaDet T f₂ g₂ w.2 w.1.1 w.1.2) =
      fun w ↦ ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : α, (1 - w.2 • twistedTransferMatrix T f₂ g₂ w.1.1 w.1.2) (σ i) i := by
    ext w; rw [zetaDet_def, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (contDiff_finset_prod Finset.univ fun i _ ↦ hentry (σ i) i)

/-- The `n`-th coefficient $c_n(t, u)$ of $z^n$ in $\Delta(z, t, u) = \det(I - z B_{t,u})$. -/
noncomputable def zetaDetCoeff (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (n : ℕ) (t u : ℝ) : ℝ :=
  (twistedTransferMatrix T f₂ g₂ t u).charpolyRev.coeff n
lemma zetaDetCoeff_def (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (n : ℕ) (t u : ℝ) :
    zetaDetCoeff T f₂ g₂ n t u = (twistedTransferMatrix T f₂ g₂ t u).charpolyRev.coeff n := rfl

@[simp]
theorem zetaDetCoeff_zero (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    zetaDetCoeff T f₂ g₂ 0 t u = 1 := Matrix.coeff_charpolyRev_zero _

/-- Polynomial expansion $\Delta(z, t, u) = 1 + \sum_{n=1}^{N} c_n(t, u) z^n$ where
$N = |\alpha|$. -/
theorem zetaDet_eq_sum_coeffs (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t u : ℝ) :
    zetaDet T f₂ g₂ z t u =
      1 + ∑ n ∈ Finset.Icc 1 (Fintype.card α), zetaDetCoeff T f₂ g₂ n t u * z ^ n := by
  rw [zetaDet_eq_eval_charpolyRev,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Matrix.natDegree_charpolyRev_le _)) z]
  have hrange : Finset.range (Fintype.card α + 1) = insert 0 (Finset.Icc 1 (Fintype.card α)) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 (Fintype.card α))]
  simp [zetaDetCoeff_def]

end ZetaDet
end TwistedMatrixAndZetaDet

/-! ### 3. Principal-Minor Expansion and Exponential Sums (`\label{eq:coeffs}`,
`\label{eq:coeffsQ}`) -/

section PrincipalMinorCoeffs

section PermWeight
variable {α : Type*}

/-- Signed admissibility weight `(-1)^n · sign(π)` when `∀ i : J, T i.1 (π i).1` (and `0`
otherwise) appearing in the principal-minor expansion of $c_n(t, u)$. -/
noncomputable def admissiblePermCoeff (T : α → α → Prop) (n : ℕ) (J : Finset α)
    (π : Equiv.Perm J) : ℤ := by
  classical exact if ∀ i : J, T i.1 (π i).1 then (-1 : ℤ) ^ n * (Equiv.Perm.sign π : ℤ) else 0
lemma admissiblePermCoeff_def (T : α → α → Prop) (n : ℕ) (J : Finset α) (π : Equiv.Perm J) :
    admissiblePermCoeff T n J π = (by
      classical
      exact if ∀ i : J, T i.1 (π i).1 then (-1 : ℤ) ^ n * (Equiv.Perm.sign π : ℤ) else 0) := rfl

end PermWeight

section CoeffExpSum
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Explicit principal-minor expansion of $c_n(t, u)$ over subsets $J \subseteq \alpha$ of
cardinality $n$ and permutations $\pi$ of $J$. -/
theorem zetaDetCoeff_eq_sum (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (n : ℕ) (t u : ℝ) :
    zetaDetCoeff T f₂ g₂ n t u =
      ∑ J ∈ (Finset.univ : Finset α).powersetCard n, ∑ π : Equiv.Perm J,
        (admissiblePermCoeff T n J π : ℝ) *
          Real.exp (t * (∑ i : J, f₂ (i.1, (π i).1)) + u * (∑ i : J, g₂ (i.1, (π i).1))) := by
  let M := twistedTransferMatrix T f₂ g₂ t u
  rw [zetaDetCoeff_def, Matrix.coeff_charpolyRev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Matrix.det_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm J)) _ _ fun σ ↦ ?_
  have hprod_reindex : (∏ i : J, M (σ i).1 i.1) = ∏ j : J, M j.1 (σ⁻¹ j).1 :=
    Fintype.prod_equiv σ (fun i : J ↦ M (σ i).1 i.1) (fun j : J ↦ M j.1 (σ⁻¹ j).1)
      fun i ↦ by simp
  simp only [Matrix.submatrix_apply]
  change (-1 : ℝ) ^ n * ((Equiv.Perm.sign σ : ℤ) • ∏ i : J, M (σ i).1 i.1) =
    (admissiblePermCoeff T n J ((Equiv.inv (Equiv.Perm J)) σ) : ℝ) *
      Real.exp (t * (∑ i : J, f₂ (i.1, ((Equiv.inv (Equiv.Perm J) σ) i).1)) +
        u * (∑ i : J, g₂ (i.1, ((Equiv.inv (Equiv.Perm J) σ) i).1)))
  have hinv_eq : (Equiv.inv (Equiv.Perm J) σ) = σ⁻¹ := rfl
  rw [hinv_eq, zsmul_eq_mul, hprod_reindex, admissiblePermCoeff_def]
  by_cases hadm : ∀ j : J, T j.1 (σ⁻¹ j).1
  · rw [ite_eq_left hadm]
    have hsign : ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℝ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [Equiv.Perm.sign_inv]
    have hprod_exp : (∏ j : J, M j.1 (σ⁻¹ j).1) =
        Real.exp (t * (∑ j : J, f₂ (j.1, (σ⁻¹ j).1)) + u * (∑ j : J, g₂ (j.1, (σ⁻¹ j).1))) := by
      have h1 : (∏ j : J, M j.1 (σ⁻¹ j).1) =
          ∏ j : J, Real.exp (t * f₂ (j.1, (σ⁻¹ j).1) + u * g₂ (j.1, (σ⁻¹ j).1)) :=
        Finset.prod_congr rfl fun j _ ↦ by
          dsimp only [M]
          rw [twistedTransferMatrix_apply, Matrix.transitionMatrix_apply_of ℝ (hadm j), one_mul]
      rw [h1, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hprod_exp]; push_cast; rw [← hsign, mul_assoc]; convert rfl
  · rw [ite_eq_right hadm]; push Not at hadm; obtain ⟨j₀, hj₀⟩ := hadm
    have hzero : ∏ j : J, M j.1 (σ⁻¹ j).1 = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) (by
      dsimp only [M]
      rw [twistedTransferMatrix_apply, Matrix.transitionMatrix_apply_of_not ℝ hj₀, zero_mul])
    rw [hzero]; simp

/-- Untwisted coefficient function $t \mapsto c_n(t, 0)$ packaged in
`analyticFunSubalgebra` (independent of `g₂`). -/
noncomputable def zetaDetCoeffAtZero (T : α → α → Prop) (f₂ : α × α → ℝ) (n : ℕ) :
    analyticFunSubalgebra :=
  ∑ J ∈ (Finset.univ : Finset α).powersetCard n, ∑ π : Equiv.Perm J,
    (admissiblePermCoeff T n J π : ℚ) • expFun (∑ i : J, f₂ (i.1, (π i).1))
lemma zetaDetCoeffAtZero_def (T : α → α → Prop) (f₂ : α × α → ℝ) (n : ℕ) :
    zetaDetCoeffAtZero T f₂ n =
      ∑ J ∈ (Finset.univ : Finset α).powersetCard n, ∑ π : Equiv.Perm J,
        (admissiblePermCoeff T n J π : ℚ) • expFun (∑ i : J, f₂ (i.1, (π i).1)) := rfl

/-- Evaluating `zetaDetCoeffAtZero T f₂ n` at `t` recovers `zetaDetCoeff T f₂ g₂ n t 0` for any
two-coordinate observable `g₂`. -/
theorem zetaDetCoeffAtZero_apply (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (n : ℕ) (t : ℝ) :
    (zetaDetCoeffAtZero T f₂ n : ℝ → ℝ) t = zetaDetCoeff T f₂ g₂ n t 0 := by
  rw [zetaDetCoeffAtZero_def, zetaDetCoeff_eq_sum, analyticFun_sum_apply]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [analyticFun_sum_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  change (((admissiblePermCoeff T n J π : ℚ) •
      (expFun (∑ i : J, f₂ (i.1, (π i).1)) : ℝ → ℝ)) t) = _
  simp [Rat.smul_def, mul_comm t]

/-- `u`-derivative coefficient function $t \mapsto \partial_u c_n(t, 0)$ packaged in
`analyticFunSubalgebra`. -/
noncomputable def zetaDetCoeffDerivU (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (n : ℕ) :
    analyticFunSubalgebra :=
  ∑ J ∈ (Finset.univ : Finset α).powersetCard n, ∑ π : Equiv.Perm J,
    ((admissiblePermCoeff T n J π : ℝ) * ∑ i : J, g₂ (i.1, (π i).1)) •
      expFun (∑ i : J, f₂ (i.1, (π i).1))
lemma zetaDetCoeffDerivU_def (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (n : ℕ) :
    zetaDetCoeffDerivU T f₂ g₂ n =
      ∑ J ∈ (Finset.univ : Finset α).powersetCard n, ∑ π : Equiv.Perm J,
        ((admissiblePermCoeff T n J π : ℝ) * ∑ i : J, g₂ (i.1, (π i).1)) •
          expFun (∑ i : J, f₂ (i.1, (π i).1)) := rfl
@[simp]
theorem zetaDetCoeffDerivU_apply (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (n : ℕ) (t : ℝ) :
    (zetaDetCoeffDerivU T f₂ g₂ n : ℝ → ℝ) t =
      ∑ J ∈ (Finset.univ : Finset α).powersetCard n, ∑ π : Equiv.Perm J,
        ((admissiblePermCoeff T n J π : ℝ) * ∑ i : J, g₂ (i.1, (π i).1)) *
          Real.exp ((∑ i : J, f₂ (i.1, (π i).1)) * t) := by
  rw [zetaDetCoeffDerivU_def, analyticFun_sum_apply]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [analyticFun_sum_apply]
  exact Finset.sum_congr rfl fun π _ ↦ by simp

/-- Differentiation of $u \mapsto c_n(t, u)$ at $u = 0$ yields `zetaDetCoeffDerivU T f₂ g₂ n`. -/
theorem hasDerivAt_zetaDetCoeff_u_zero (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u ↦ zetaDetCoeff T f₂ g₂ n t u)
      ((zetaDetCoeffDerivU T f₂ g₂ n : ℝ → ℝ) t) 0 := by
  have hfun : (fun u ↦ zetaDetCoeff T f₂ g₂ n t u) =
      fun u ↦ ∑ J ∈ (Finset.univ : Finset α).powersetCard n, ∑ π : Equiv.Perm J,
        (admissiblePermCoeff T n J π : ℝ) *
          Real.exp (t * (∑ i : J, f₂ (i.1, (π i).1)) + u * (∑ i : J, g₂ (i.1, (π i).1))) :=
    funext (zetaDetCoeff_eq_sum T f₂ g₂ n t)
  rw [hfun, zetaDetCoeffDerivU_apply]
  refine HasDerivAt.fun_sum fun J _ ↦ HasDerivAt.fun_sum fun π _ ↦ ?_
  let F := ∑ i : J, f₂ (i.1, (π i).1)
  let G := ∑ i : J, g₂ (i.1, (π i).1)
  have hlin : HasDerivAt (fun u : ℝ ↦ t * F + u * G) G 0 := by
    simpa [zero_add] using ((hasDerivAt_id (0 : ℝ)).mul_const G).const_add (t * F)
  convert hlin.exp.const_mul (admissiblePermCoeff T n J π : ℝ) using 1
  simp [F, G, mul_comm t]; ring

/-- Untwisted determinant coefficients $c_n(\cdot, 0)$ always belong to $\mathcal{E}_{\mathbb{Q}}$
(`\label{eq:coeffsQ}`). -/
theorem zetaDetCoeffAtZero_mem_expSumRat (T : α → α → Prop) (f₂ : α × α → ℝ) (n : ℕ) :
    zetaDetCoeffAtZero T f₂ n ∈ expSumRat := by
  rw [zetaDetCoeffAtZero_def]
  exact finsetSum_mem_expSumRat _ fun J _ ↦ finsetSum_mem_expSumRat _ fun π _ ↦
    expSumRat.smul_mem (expFun_mem_expSumRat _) _

/-- Untwisted determinant coefficients $c_n(\cdot, 0)$ belong to $\mathcal{E}$
(`\label{eq:coeffs}`). -/
theorem zetaDetCoeffAtZero_mem_expSumReal (T : α → α → Prop) (f₂ : α × α → ℝ) (n : ℕ) :
    zetaDetCoeffAtZero T f₂ n ∈ expSumReal :=
  expSumRat_subset_expSumReal (zetaDetCoeffAtZero_mem_expSumRat T f₂ n)

/-- Twisted derivative coefficients $\partial_u c_n(\cdot, 0)$ belong to $\mathcal{E}$
(`\label{eq:coeffs}`). -/
theorem zetaDetCoeffDerivU_mem_expSumReal (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (n : ℕ) :
    zetaDetCoeffDerivU T f₂ g₂ n ∈ expSumReal := by
  rw [zetaDetCoeffDerivU_def]
  exact finsetSum_mem_expSumReal _ fun J _ ↦ finsetSum_mem_expSumReal _ fun π _ ↦
    expSumReal.smul_mem (expFun_mem_expSumReal _) _

/-- When `g₂` takes rational values, $\partial_u c_n(\cdot, 0)$ belongs to
$\mathcal{E}_{\mathbb{Q}}$ (`\label{eq:coeffsQ}`). -/
theorem zetaDetCoeffDerivU_mem_expSumRat (T : α → α → Prop) (f₂ : α × α → ℝ)
    {g₂ : α × α → ℝ} (hg₂ : ∀ p, g₂ p ∈ Set.range ((↑) : ℚ → ℝ)) (n : ℕ) :
    zetaDetCoeffDerivU T f₂ g₂ n ∈ expSumRat := by
  choose qg hqg using hg₂
  have hEq : zetaDetCoeffDerivU T f₂ g₂ n =
      ∑ J ∈ (Finset.univ : Finset α).powersetCard n, ∑ π : Equiv.Perm J,
        ((admissiblePermCoeff T n J π : ℚ) * ∑ i : J, qg (i.1, (π i).1)) •
          expFun (∑ i : J, f₂ (i.1, (π i).1)) := by
    ext t; rw [zetaDetCoeffDerivU_apply, analyticFun_sum_apply]
    refine Finset.sum_congr rfl fun J _ ↦ ?_; rw [analyticFun_sum_apply]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    change _ = ((((admissiblePermCoeff T n J π : ℚ) * ∑ i : J, qg (i.1, (π i).1)) •
      (expFun (∑ i : J, f₂ (i.1, (π i).1)) : ℝ → ℝ)) t)
    simp [Rat.smul_def, hqg]
  rw [hEq]
  exact finsetSum_mem_expSumRat _ fun J _ ↦ finsetSum_mem_expSumRat _ fun π _ ↦
    expSumRat.smul_mem (expFun_mem_expSumRat _) _

end CoeffExpSum
end PrincipalMinorCoeffs

/-! ### 4. Partial Derivatives of the Zeta Determinant -/

section ZetaDetDerivatives
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Partial derivative $\partial_z \Delta(z, t, u)$ of `zetaDet` with respect to `z`. -/
noncomputable def zetaDetDerivZ (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t u : ℝ) : ℝ :=
  Polynomial.eval z (Polynomial.derivative (twistedTransferMatrix T f₂ g₂ t u).charpolyRev)
lemma zetaDetDerivZ_def (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t u : ℝ) :
    zetaDetDerivZ T f₂ g₂ z t u =
      Polynomial.eval z (Polynomial.derivative (twistedTransferMatrix T f₂ g₂ t u).charpolyRev) :=
  rfl

/-- `z ↦ zetaDet T f₂ g₂ z t u` has derivative `zetaDetDerivZ T f₂ g₂ z t u` at `z`. -/
theorem hasDerivAt_zetaDet_z (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t u : ℝ) :
    HasDerivAt (fun w ↦ zetaDet T f₂ g₂ w t u) (zetaDetDerivZ T f₂ g₂ z t u) z := by
  have hfun : (fun w ↦ zetaDet T f₂ g₂ w t u) =
      fun w ↦ Polynomial.eval w (twistedTransferMatrix T f₂ g₂ t u).charpolyRev :=
    funext fun w ↦ zetaDet_eq_eval_charpolyRev T f₂ g₂ w t u
  rw [hfun, zetaDetDerivZ_def]
  exact (twistedTransferMatrix T f₂ g₂ t u).charpolyRev.hasDerivAt z

/-- Polynomial expansion $z \, \partial_z \Delta(z, t, u) = \sum_{n=1}^{N} n \, c_n(t, u) \, z^n$.
-/
theorem mul_zetaDetDerivZ_eq_sum (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t u : ℝ) :
    z * zetaDetDerivZ T f₂ g₂ z t u =
      ∑ n ∈ Finset.Icc 1 (Fintype.card α), (n : ℝ) * zetaDetCoeff T f₂ g₂ n t u * z ^ n := by
  have hd1 := hasDerivAt_zetaDet_z T f₂ g₂ z t u
  have hfun : (fun w ↦ zetaDet T f₂ g₂ w t u) =
      fun w ↦ 1 + ∑ n ∈ Finset.Icc 1 (Fintype.card α), zetaDetCoeff T f₂ g₂ n t u * w ^ n :=
    funext fun w ↦ zetaDet_eq_sum_coeffs T f₂ g₂ w t u
  have hd2 : HasDerivAt (fun w ↦ zetaDet T f₂ g₂ w t u)
      (∑ n ∈ Finset.Icc 1 (Fintype.card α),
        zetaDetCoeff T f₂ g₂ n t u * ((n : ℝ) * z ^ (n - 1))) z := by
    rw [hfun]
    convert (hasDerivAt_const z (1 : ℝ)).add (HasDerivAt.fun_sum fun n _ ↦
      (hasDerivAt_pow n z).const_mul (zetaDetCoeff T f₂ g₂ n t u)) using 1; simp
  rw [hd1.unique hd2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hpow : z * z ^ (n - 1) = z ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1, pow_succ']
  calc z * (zetaDetCoeff T f₂ g₂ n t u * ((n : ℝ) * z ^ (n - 1)))
      = (n : ℝ) * zetaDetCoeff T f₂ g₂ n t u * (z * z ^ (n - 1)) := by ring
    _ = (n : ℝ) * zetaDetCoeff T f₂ g₂ n t u * z ^ n := by rw [hpow]

/-- Partial derivative $\partial_u \Delta(z, t, 0) = \sum_{n=1}^{N} \partial_u c_n(t, 0) \, z^n$. -/
noncomputable def zetaDetDerivUZero (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Fintype.card α), (zetaDetCoeffDerivU T f₂ g₂ n : ℝ → ℝ) t * z ^ n
lemma zetaDetDerivUZero_def (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t : ℝ) :
    zetaDetDerivUZero T f₂ g₂ z t =
      ∑ n ∈ Finset.Icc 1 (Fintype.card α), (zetaDetCoeffDerivU T f₂ g₂ n : ℝ → ℝ) t * z ^ n := rfl

/-- `u ↦ zetaDet T f₂ g₂ z t u` has derivative `zetaDetDerivUZero T f₂ g₂ z t` at `u = 0`. -/
theorem hasDerivAt_zetaDet_u_zero (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (z t : ℝ) :
    HasDerivAt (fun u ↦ zetaDet T f₂ g₂ z t u) (zetaDetDerivUZero T f₂ g₂ z t) 0 := by
  have hfun : (fun u ↦ zetaDet T f₂ g₂ z t u) =
      fun u ↦ 1 + ∑ n ∈ Finset.Icc 1 (Fintype.card α), zetaDetCoeff T f₂ g₂ n t u * z ^ n :=
    funext (zetaDet_eq_sum_coeffs T f₂ g₂ z t)
  rw [hfun, zetaDetDerivUZero_def]
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (HasDerivAt.fun_sum fun n _ ↦
    (hasDerivAt_zetaDetCoeff_u_zero T f₂ g₂ n t).mul_const (z ^ n)) using 1; simp

end ZetaDetDerivatives

/-! ### 5. Reciprocal Perron Root `zetaRoot` and Simplicity -/

section ZetaRoot

private lemma reflect_X_sub_C_pow {K : Type*} [Field K] (r : K) (hr : r ≠ 0) (k : ℕ) :
    ((Polynomial.X - Polynomial.C r) ^ k).reflect k =
      Polynomial.C ((-r) ^ k) * (Polynomial.X - Polynomial.C r⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (Polynomial.X - Polynomial.C r).natDegree ≤ 1 := by compute_degree!
    have hk : ((Polynomial.X - Polynomial.C r) ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k h1)).trans_eq (Nat.mul_one k)
    rw [pow_succ, Polynomial.reflect_mul _ _ hk h1, ih]
    have href1 : (Polynomial.X - Polynomial.C r).reflect 1 =
        Polynomial.C (-r) * (Polynomial.X - Polynomial.C r⁻¹) := by
      rw [Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one,
        mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hr]
      simp [Polynomial.C_neg]; ring
    rw [href1, pow_succ, pow_succ, map_mul]; ring

private lemma rootMultiplicity_reflect_inv {K : Type*} [Field K] {p : K[X]} {N : ℕ}
    (hpN : p.natDegree ≤ N) {r : K} (hr : r ≠ 0) :
    (p.reflect N).rootMultiplicity r⁻¹ = p.rootMultiplicity r := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · let m := p.rootMultiplicity r; let q := p /ₘ (Polynomial.X - Polynomial.C r) ^ m
    have hp_eq : (Polynomial.X - Polynomial.C r) ^ m * q = p :=
      p.pow_mul_divByMonic_rootMultiplicity_eq r
    have hxm_ne : (Polynomial.X - Polynomial.C r) ^ m ≠ 0 :=
      pow_ne_zero m (Polynomial.X_sub_C_ne_zero r)
    have hq_ne : q ≠ 0 := fun hq0 ↦ hp0 (by rw [← hp_eq, hq0, mul_zero])
    have hxm_deg : ((Polynomial.X - Polynomial.C r) ^ m).natDegree = m := by simp
    have hdeg_add : m + q.natDegree = p.natDegree := by
      rw [← hxm_deg, ← Polynomial.natDegree_mul hxm_ne hq_ne, hp_eq]
    have hmN : m ≤ N := by omega
    have hqN : q.natDegree ≤ N - m := by omega
    have href_p : p.reflect N =
        (q.reflect (N - m) * Polynomial.C ((-r) ^ m)) * (Polynomial.X - Polynomial.C r⁻¹) ^ m := by
      conv_lhs => rw [← hp_eq, ← Nat.add_sub_cancel' hmN]
      rw [Polynomial.reflect_mul _ _ hxm_deg.le hqN, reflect_X_sub_C_pow r hr m]; ring
    let _ : Invertible r := invertibleOfNonzero hr
    have hinv_eq : (⅟r : K) = r⁻¹ := rfl
    have hq_not_root : ¬ (q.reflect (N - m)).IsRoot r⁻¹ := by
      rw [Polynomial.IsRoot, ← Polynomial.eval₂_id, ← hinv_eq,
        Polynomial.eval₂_reflect_eq_zero_iff (RingHom.id K) r (N - m) q hqN, Polynomial.eval₂_id]
      exact Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero r hp0
    have hq_ref_ne : q.reflect (N - m) ≠ 0 := Polynomial.reflect_eq_zero_iff.not.mpr hq_ne
    have hc_ne : Polynomial.C ((-r) ^ m) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero m (neg_ne_zero.mpr hr))
    rw [href_p, Polynomial.rootMultiplicity_mul_X_sub_C_pow (mul_ne_zero hq_ref_ne hc_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hq_ref_ne hc_ne),
      Polynomial.rootMultiplicity_eq_zero hq_not_root, Polynomial.rootMultiplicity_C,
      add_zero, zero_add]

section RootBasic
variable {α : Type*} [Fintype α]

/-- Reciprocal pressure exponential $z(t, u) := e^{-P(t f_2 + u g_2)}$. -/
noncomputable def zetaRoot (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) : ℝ :=
  Real.exp (-sftTopologicalPressure T (twoCoordPotential (fun p ↦ t * f₂ p + u * g₂ p)))
lemma zetaRoot_def (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    zetaRoot T f₂ g₂ t u =
      Real.exp (-sftTopologicalPressure T (twoCoordPotential (fun p ↦ t * f₂ p + u * g₂ p))) := rfl

/-- Strict positivity $z(t, u) > 0$ of `zetaRoot`. -/
theorem zetaRoot_pos (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    0 < zetaRoot T f₂ g₂ t u := Real.exp_pos _

/-- Nonvanishing $z(t, u) \ne 0$ of `zetaRoot`. -/
theorem zetaRoot_ne_zero (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    zetaRoot T f₂ g₂ t u ≠ 0 := (zetaRoot_pos T f₂ g₂ t u).ne'

/-- At `u = 0`, `zetaRoot T f₂ g₂ t 0` equals $e^{-P(t \cdot f)}$ and is independent of `g₂`. -/
theorem zetaRoot_zero_right (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t : ℝ) :
    zetaRoot T f₂ g₂ t 0 = Real.exp (-sftTopologicalPressure T (t • twoCoordPotential f₂)) := by
  rw [zetaRoot_def, smul_twoCoordPotential]; congr 3; ext p; simp

/-- Taking `-Real.log` of `zetaRoot` recovers the twisted topological pressure. -/
theorem neg_log_zetaRoot (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    -Real.log (zetaRoot T f₂ g₂ t u) =
      sftTopologicalPressure T (twoCoordPotential (fun p ↦ t * f₂ p + u * g₂ p)) := by
  rw [zetaRoot_def, Real.log_exp, neg_neg]

end RootBasic

private lemma charpolyRev_twisted_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    (twistedTransferMatrix T f₂ g₂ t u).charpolyRev ≠ 0 := fun h0 ↦ by
  have hc := Matrix.coeff_charpolyRev_zero (twistedTransferMatrix T f₂ g₂ t u)
  rw [h0, Polynomial.coeff_zero] at hc; exact zero_ne_one hc

section SimpleZero
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Under primitivity of `T`, `zetaRoot T f₂ g₂ t u` equals the reciprocal of the Perron–Frobenius
eigenvalue of `twistedTransferMatrix T f₂ g₂ t u`. -/
theorem zetaRoot_eq_inv_ruelleEigenvalue {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    zetaRoot T f₂ g₂ t u =
      (Matrix.ruelleEigenvalue hprim.isIrreducible (fun p ↦ t * f₂ p + u * g₂ p))⁻¹ := by
  rw [zetaRoot_def, sftTopologicalPressure_twoCoordPotential_eq hprim, Real.exp_neg,
    Matrix.exp_spectralPressure]

/-- `zetaRoot T f₂ g₂ t u` is a simple root (multiplicity `1`) of
`(twistedTransferMatrix T f₂ g₂ t u).charpolyRev` (`\label{lem:formula}`). -/
theorem rootMultiplicity_charpolyRev_zetaRoot_eq_one {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    (twistedTransferMatrix T f₂ g₂ t u).charpolyRev.rootMultiplicity
      (zetaRoot T f₂ g₂ t u) = 1 := by
  let φ : α × α → ℝ := fun p ↦ t * f₂ p + u * g₂ p
  have hr : Matrix.ruelleEigenvalue hprim.isIrreducible φ ≠ 0 :=
    (Matrix.ruelleEigenvalue_pos hprim.isIrreducible φ).ne'
  rw [zetaRoot_eq_inv_ruelleEigenvalue hprim, Matrix.charpolyRev_eq_reflect,
    rootMultiplicity_reflect_inv (Matrix.charpoly_natDegree_eq_dim _).le hr]
  exact (isIrreducible_twistedTransferMatrix hprim.isIrreducible f₂ g₂ t
    u).rootMultiplicity_charpoly_eq_one
    (Matrix.ruelleRightEigenvector_pos hprim.isIrreducible φ)
    (Matrix.mulVec_ruelleRightEigenvector hprim.isIrreducible φ)

/-- $\Delta(z(t, u), t, u) = 0$ for all $t, u \in \mathbb{R}$ (`\label{lem:formula}`). -/
theorem zetaDet_zetaRoot_eq_zero {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    zetaDet T f₂ g₂ (zetaRoot T f₂ g₂ t u) t u = 0 := by
  have hm : 0 < (twistedTransferMatrix T f₂ g₂ t u).charpolyRev.rootMultiplicity
      (zetaRoot T f₂ g₂ t u) := by
    rw [rootMultiplicity_charpolyRev_zetaRoot_eq_one hprim]; exact zero_lt_one
  rw [zetaDet_eq_eval_charpolyRev]
  exact (Polynomial.rootMultiplicity_pos (charpolyRev_twisted_ne_zero T f₂ g₂ t u)).mp hm

/-- Simplicity of $z(t, u)$ implies $\partial_z \Delta(z(t, u), t, u) \ne 0$
(`\label{lem:formula}`). -/
theorem zetaDetDerivZ_zetaRoot_ne_zero {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t u : ℝ) :
    zetaDetDerivZ T f₂ g₂ (zetaRoot T f₂ g₂ t u) t u ≠ 0 := by
  intro hderiv0
  have hroot : (twistedTransferMatrix T f₂ g₂ t u).charpolyRev.IsRoot (zetaRoot T f₂ g₂ t u) := by
    rw [Polynomial.IsRoot, ← zetaDet_eq_eval_charpolyRev]
    exact zetaDet_zetaRoot_eq_zero hprim f₂ g₂ t u
  have hgt : 1 < (twistedTransferMatrix T f₂ g₂ t u).charpolyRev.rootMultiplicity
      (zetaRoot T f₂ g₂ t u) :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot
      (charpolyRev_twisted_ne_zero T f₂ g₂ t u)).mpr ⟨hroot, hderiv0⟩
  rw [rootMultiplicity_charpolyRev_zetaRoot_eq_one hprim] at hgt; exact lt_irrefl 1 hgt

end SimpleZero
end ZetaRoot

/-! ### 6. Implicit-Function Analyticity and Equilibrium Integral Formula (`\label{lem:formula}`) -/

section ImplicitAnalyticity

section PressureContinuity
variable {α : Type*} [Fintype α]

/-- Uniform Lipschitz bound on $(t, u) \mapsto P(t f_2 + u g_2)$ when `OneSidedMarkovSpace T` is
nonempty. -/
theorem abs_sftTopologicalPressure_twoCoord_sub_le {T : α → α → Prop}
    [Nonempty (OneSidedMarkovSpace T)] (f₂ g₂ : α × α → ℝ) (p₁ p₂ : ℝ × ℝ) :
    |sftTopologicalPressure T (twoCoordPotential (fun q ↦ p₁.1 * f₂ q + p₁.2 * g₂ q)) -
      sftTopologicalPressure T (twoCoordPotential (fun q ↦ p₂.1 * f₂ q + p₂.2 * g₂ q))| ≤
      |p₁.1 - p₂.1| * (∑ q : α × α, |f₂ q|) + |p₁.2 - p₂.2| * (∑ q : α × α, |g₂ q|) := by
  let Bf : ℝ := ∑ q : α × α, |f₂ q|; let Bg : ℝ := ∑ q : α × α, |g₂ q|
  have hf_le (q : α × α) : |f₂ q| ≤ Bf :=
    Finset.single_le_sum (fun r _ ↦ abs_nonneg (f₂ r)) (Finset.mem_univ q)
  have hg_le (q : α × α) : |g₂ q| ≤ Bg :=
    Finset.single_le_sum (fun r _ ↦ abs_nonneg (g₂ r)) (Finset.mem_univ q)
  have hbd (p : ℝ × ℝ) (x : OneSidedMarkovSpace T) :
      |twoCoordPotential (fun q ↦ p.1 * f₂ q + p.2 * g₂ q) x| ≤ |p.1| * Bf + |p.2| * Bg := by
    simp only [twoCoordPotential_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_le _) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_le _) (abs_nonneg _)
  refine abs_sftTopologicalPressure_sub_le
    (fun x ↦ (abs_le.mp (hbd p₁ x)).1) (fun x ↦ (abs_le.mp (hbd p₁ x)).2)
    (fun x ↦ (abs_le.mp (hbd p₂ x)).1) (fun x ↦ (abs_le.mp (hbd p₂ x)).2) fun x ↦ ?_
  simp only [twoCoordPotential_apply]
  rw [show (p₁.1 * f₂ (x.1 0, x.1 1) + p₁.2 * g₂ (x.1 0, x.1 1)) -
      (p₂.1 * f₂ (x.1 0, x.1 1) + p₂.2 * g₂ (x.1 0, x.1 1)) =
      (p₁.1 - p₂.1) * f₂ (x.1 0, x.1 1) + (p₁.2 - p₂.2) * g₂ (x.1 0, x.1 1) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_le _) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_le _) (abs_nonneg _)

/-- Continuity of $(t, u) \mapsto P(t f_2 + u g_2)$ when `OneSidedMarkovSpace T` is nonempty. -/
theorem continuous_sftTopologicalPressure_twoCoord {T : α → α → Prop}
    [Nonempty (OneSidedMarkovSpace T)] (f₂ g₂ : α × α → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      sftTopologicalPressure T (twoCoordPotential (fun q ↦ p.1 * f₂ q + p.2 * g₂ q))) := by
  rw [continuous_iff_continuousAt]; intro p₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hB : Continuous (fun p : ℝ × ℝ ↦
      |p.1 - p₀.1| * (∑ q : α × α, |f₂ q|) + |p.2 - p₀.2| * (∑ q : α × α, |g₂ q|)) :=
    (((continuous_fst.sub continuous_const).abs).mul continuous_const).add
      (((continuous_snd.sub continuous_const).abs).mul continuous_const)
  have hB0 : Tendsto (fun p : ℝ × ℝ ↦
      |p.1 - p₀.1| * (∑ q : α × α, |f₂ q|) + |p.2 - p₀.2| * (∑ q : α × α, |g₂ q|))
      (𝓝 p₀) (𝓝 0) := by
    simpa using (hB.continuousAt (x := p₀)).tendsto
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun p ↦ by rw [Real.norm_eq_abs]; exact abs_sftTopologicalPressure_twoCoord_sub_le f₂ g₂ p p₀)
    hB0

/-- Continuity of $(t, u) \mapsto z(t, u)$ when `OneSidedMarkovSpace T` is nonempty. -/
theorem continuous_zetaRoot_prod {T : α → α → Prop} [Nonempty (OneSidedMarkovSpace T)]
    (f₂ g₂ : α × α → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ zetaRoot T f₂ g₂ p.1 p.2) :=
  Real.continuous_exp.comp (continuous_neg.comp (continuous_sftTopologicalPressure_twoCoord f₂ g₂))

end PressureContinuity

section RootAnalytic
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Real-analytic (`ContDiffAt ℝ ω`) regularity of $(t, u) \mapsto z(t, u)$ at every point of
$\mathbb{R} \times \mathbb{R}$, proved via the implicit function theorem (`\label{lem:formula}`). -/
theorem contDiffAt_zetaRoot_prod {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (p₀ : ℝ × ℝ) :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ ↦ zetaRoot T f₂ g₂ p.1 p.2) p₀ := by
  have _ : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  let F : (ℝ × ℝ) × ℝ → ℝ := fun w ↦ zetaDet T f₂ g₂ w.2 w.1.1 w.1.2
  let z : ℝ × ℝ → ℝ := fun p ↦ zetaRoot T f₂ g₂ p.1 p.2
  have hcdf : ContDiffAt ℝ ω F (p₀, z p₀) := (contDiff_zetaDet T f₂ g₂).contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ F (p₀, z p₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have hinr : HasFDerivAt (fun y : ℝ ↦ (p₀, y)) (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) (z p₀) :=
    (hasFDerivAt_const (𝕜 := ℝ) p₀ (z p₀)).prodMk (hasFDerivAt_id (z p₀))
  have hc_eq : L 1 = zetaDetDerivZ T f₂ g₂ (z p₀) p₀.1 p₀.2 :=
    ((hcdf.differentiableAt hω).hasFDerivAt.comp (z p₀) hinr).hasDerivAt.unique
      (hasDerivAt_zetaDet_z T f₂ g₂ (z p₀) p₀.1 p₀.2)
  have hc_ne : L 1 ≠ 0 := hc_eq ▸ zetaDetDerivZ_zetaRoot_ne_zero hprim f₂ g₂ p₀.1 p₀.2
  have hinv : L.IsInvertible := by
    let e : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.ofBijective L.toLinearMap
      ⟨fun x y hxy ↦ by
        have hx : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
        have hy : L y = y * L 1 := by simpa using L.map_smul y (1 : ℝ)
        exact mul_right_cancel₀ hc_ne (hx.symm.trans (hxy.trans hy)),
       fun y ↦ ⟨y / L 1, by
        change L (y / L 1) = y
        have h1 : L (y / L 1) = (y / L 1) * L 1 := by simpa using L.map_smul (y / L 1) (1 : ℝ)
        rw [h1, div_mul_cancel₀ _ hc_ne]⟩⟩
    exact ⟨e.toContinuousLinearEquiv, rfl⟩
  have hev_iff := hcdf.eventually_apply_eq_iff_implicitFunction hω hinv
  have hcont_graph : ContinuousAt (fun p : ℝ × ℝ ↦ (p, z p)) p₀ :=
    continuousAt_id.prodMk (continuous_zetaRoot_prod f₂ g₂).continuousAt
  have hev_eq : z =ᶠ[𝓝 p₀] hcdf.implicitFunction hω hinv := by
    filter_upwards [hcont_graph.eventually hev_iff] with p hp
    exact (hp.mp (by dsimp only [F, z]; rw [zetaDet_zetaRoot_eq_zero hprim,
      zetaDet_zetaRoot_eq_zero hprim])).symm
  exact (hcdf.contDiffAt_implicitFunction hω hinv).congr_of_eventuallyEq hev_eq

/-- Global `ContDiff ℝ ω` smoothness of $(t, u) \mapsto z(t, u)$ on $\mathbb{R} \times \mathbb{R}$.
-/
theorem contDiff_zetaRoot_prod {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) :
    ContDiff ℝ ω (fun p : ℝ × ℝ ↦ zetaRoot T f₂ g₂ p.1 p.2) :=
  contDiff_iff_contDiffAt.mpr (contDiffAt_zetaRoot_prod hprim f₂ g₂)

/-- Untwisted reciprocal pressure root $t \mapsto z(t) = e^{-P(t f_2)}$ packaged in
`analyticFunSubalgebra` (`\label{lem:formula}`). -/
noncomputable def zetaRootAtZero {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) :
    analyticFunSubalgebra :=
  ⟨fun t ↦ zetaRoot T f₂ 0 t 0, fun t _ ↦
    (((contDiff_zetaRoot_prod hprim f₂ 0).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt (x := t)).analyticAt⟩
lemma zetaRootAtZero_def {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) :
    (zetaRootAtZero hprim f₂ : ℝ → ℝ) = fun t ↦ zetaRoot T f₂ 0 t 0 := rfl

/-- Evaluating `zetaRootAtZero hprim f₂` at `t` gives `zetaRoot T f₂ g₂ t 0` for any `g₂`. -/
theorem zetaRootAtZero_apply {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t : ℝ) :
    (zetaRootAtZero hprim f₂ : ℝ → ℝ) t = zetaRoot T f₂ g₂ t 0 := by
  change zetaRoot T f₂ 0 t 0 = zetaRoot T f₂ g₂ t 0
  rw [zetaRoot_zero_right, zetaRoot_zero_right]

end RootAnalytic

section EquilibriumFormula
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Variational derivative $\partial_u P(t f_2 + u g_2)\big|_{u=0} = \int g_2 \, dm$ at any
equilibrium measure `m` for `t • twoCoordPotential f₂` (`\label{lem:formula}`). -/
theorem hasDerivAt_pressure_twisting_zero {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t : ℝ)
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm : IsEquilibriumMeasure T (t • twoCoordPotential f₂) m) :
    HasDerivAt (fun u ↦
      sftTopologicalPressure T (twoCoordPotential (fun p ↦ t * f₂ p + u * g₂ p)))
      (∫ x, twoCoordPotential g₂ x ∂(m : Measure (OneSidedMarkovSpace T))) 0 := by
  let P_u : ℝ → ℝ := fun u ↦
    sftTopologicalPressure T (twoCoordPotential (fun p ↦ t * f₂ p + u * g₂ p))
  let I : ℝ := ∫ x, twoCoordPotential g₂ x ∂(m : Measure (OneSidedMarkovSpace T))
  have hP0 : P_u 0 = sftTopologicalPressure T (t • twoCoordPotential f₂) := by
    dsimp only [P_u]; rw [smul_twoCoordPotential]; congr 2; ext p; simp
  have hf_int : Integrable (t • twoCoordPotential f₂) (m : Measure (OneSidedMarkovSpace T)) :=
    (((isLocallyConstantPotential_twoCoordPotential T f₂).smul t).isOneSidedHolder
      (by norm_num : (0 : ℝ) < 1 / 2)).integrable (by norm_num : (1 / 2 : ℝ) < 1)
      (m : Measure (OneSidedMarkovSpace T))
  have hg_int : Integrable (twoCoordPotential g₂) (m : Measure (OneSidedMarkovSpace T)) :=
    ((isLocallyConstantPotential_twoCoordPotential T g₂).isOneSidedHolder
      (by norm_num : (0 : ℝ) < 1 / 2)).integrable (by norm_num : (1 / 2 : ℝ) < 1)
      (m : Measure (OneSidedMarkovSpace T))
  have hmin : IsLocalMin (fun u : ℝ ↦ P_u u - u * I) 0 := Filter.Eventually.of_forall fun u ↦ by
    have hvar := measureFreeEnergy_oneSided_le_sftTopologicalPressure hprim
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      ((isLocallyConstantPotential_twoCoordPotential T
        (fun p ↦ t * f₂ p + u * g₂ p)).isOneSidedHolder (by norm_num))
      (mem_invariantProbMeasures_iff.mp hm.1)
    have hfe_u : measureFreeEnergy (oneSidedMarkovShift T)
        (twoCoordPotential (fun p ↦ t * f₂ p + u * g₂ p))
        (m : Measure (OneSidedMarkovSpace T)) = P_u 0 + u * I := by
      have hpot_eq : (twoCoordPotential (fun p ↦ t * f₂ p + u * g₂ p) :
          OneSidedMarkovSpace T → ℝ) =
          fun x ↦ (t • twoCoordPotential f₂) x + u * twoCoordPotential g₂ x := by ext x; simp
      rw [measureFreeEnergy_def, hpot_eq, integral_add hf_int (hg_int.const_mul u),
        integral_const_mul, ← add_assoc, ← measureFreeEnergy_def, hm.2, hP0]
    dsimp only; linarith
  have hz_diff : DifferentiableAt ℝ (fun u : ℝ ↦ zetaRoot T f₂ g₂ t u) 0 :=
    (((contDiff_zetaRoot_prod hprim f₂ g₂).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt).differentiableAt (by simp)
  have hP_diff : DifferentiableAt ℝ P_u 0 := by
    rw [show P_u = fun u ↦ -Real.log (zetaRoot T f₂ g₂ t u) from
      funext fun u ↦ (neg_log_zetaRoot T f₂ g₂ t u).symm]
    exact (hz_diff.log (zetaRoot_ne_zero T f₂ g₂ t 0)).neg
  have hP_hd : HasDerivAt P_u (deriv P_u 0) 0 := hP_diff.hasDerivAt
  have hsub_hd : HasDerivAt (fun u : ℝ ↦ P_u u - u * I) (deriv P_u 0 - I) 0 :=
    hP_hd.sub (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const I)
  rwa [sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hsub_hd)] at hP_hd

/-- Derivative $\partial_u z(t, 0) = -(\int g_2 \, dm) \, z(t, 0)$ at any equilibrium measure `m`
for `t • twoCoordPotential f₂` (`\label{lem:formula}`). -/
theorem hasDerivAt_zetaRoot_u_zero {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t : ℝ)
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm : IsEquilibriumMeasure T (t • twoCoordPotential f₂) m) :
    HasDerivAt (fun u ↦ zetaRoot T f₂ g₂ t u)
      (-(∫ x, twoCoordPotential g₂ x ∂(m : Measure (OneSidedMarkovSpace T))) *
        zetaRoot T f₂ g₂ t 0) 0 := by
  have hP := (hasDerivAt_pressure_twisting_zero hprim f₂ g₂ t hm).neg.exp
  have hfun : (fun u ↦ zetaRoot T f₂ g₂ t u) =
      fun u ↦ Real.exp (-sftTopologicalPressure T
        (twoCoordPotential (fun p ↦ t * f₂ p + u * g₂ p))) := rfl
  rw [hfun]; convert hP using 1; rw [zetaRoot_def]; simp [mul_comm]

/-- **Dynamical zeta determinant formula for equilibrium integrals** (`\label{eq:formula}` in
`\label{lem:formula}`): for any equilibrium measure `m` of `t • twoCoordPotential f₂`,
$m(g_2) \, z(t) \, \partial_z \Delta(z(t), t, 0) = \partial_u \Delta(z(t), t, 0)$. -/
theorem equilibriumIntegral_mul_zetaRoot_mul_zetaDetDerivZ {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t : ℝ)
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm : IsEquilibriumMeasure T (t • twoCoordPotential f₂) m) :
    (∫ x, twoCoordPotential g₂ x ∂(m : Measure (OneSidedMarkovSpace T))) *
      (zetaRoot T f₂ g₂ t 0 * zetaDetDerivZ T f₂ g₂ (zetaRoot T f₂ g₂ t 0) t 0) =
      zetaDetDerivUZero T f₂ g₂ (zetaRoot T f₂ g₂ t 0) t := by
  let z : ℝ → ℝ := fun u ↦ zetaRoot T f₂ g₂ t u
  let I : ℝ := ∫ x, twoCoordPotential g₂ x ∂(m : Measure (OneSidedMarkovSpace T))
  have hz_hd : HasDerivAt z (-I * z 0) 0 := hasDerivAt_zetaRoot_u_zero hprim f₂ g₂ t hm
  have hcomp_zero : HasDerivAt (fun u ↦ zetaDet T f₂ g₂ (z u) t u) 0 0 := by
    rw [show (fun u ↦ zetaDet T f₂ g₂ (z u) t u) = fun _ ↦ 0 from
      funext fun u ↦ zetaDet_zetaRoot_eq_zero hprim f₂ g₂ t u]
    exact hasDerivAt_const 0 0
  have hcomp_sum : HasDerivAt (fun u ↦ zetaDet T f₂ g₂ (z u) t u)
      (∑ n ∈ Finset.Icc 1 (Fintype.card α),
        ((zetaDetCoeffDerivU T f₂ g₂ n : ℝ → ℝ) t * z 0 ^ n +
          zetaDetCoeff T f₂ g₂ n t 0 * ((n : ℝ) * z 0 ^ (n - 1) * (-I * z 0)))) 0 := by
    rw [show (fun u ↦ zetaDet T f₂ g₂ (z u) t u) =
      fun u ↦ 1 + ∑ n ∈ Finset.Icc 1 (Fintype.card α), zetaDetCoeff T f₂ g₂ n t u * z u ^ n from
      funext fun u ↦ zetaDet_eq_sum_coeffs T f₂ g₂ (z u) t u]
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (HasDerivAt.fun_sum fun n _ ↦
      (hasDerivAt_zetaDetCoeff_u_zero T f₂ g₂ n t).mul (hz_hd.pow n)) using 1; simp
  have heq0 := hcomp_sum.unique hcomp_zero
  have hsplit : (∑ n ∈ Finset.Icc 1 (Fintype.card α),
      ((zetaDetCoeffDerivU T f₂ g₂ n : ℝ → ℝ) t * z 0 ^ n +
        zetaDetCoeff T f₂ g₂ n t 0 * ((n : ℝ) * z 0 ^ (n - 1) * (-I * z 0)))) =
      zetaDetDerivUZero T f₂ g₂ (z 0) t - I * (z 0 * zetaDetDerivZ T f₂ g₂ (z 0) t 0) := by
    rw [Finset.sum_add_distrib, ← zetaDetDerivUZero_def, mul_zetaDetDerivZ_eq_sum,
      Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hpow : z 0 ^ (n - 1) * z 0 = z 0 ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1, pow_succ]
    calc zetaDetCoeff T f₂ g₂ n t 0 * ((n : ℝ) * z 0 ^ (n - 1) * (-I * z 0))
        = -(I * ((n : ℝ) * zetaDetCoeff T f₂ g₂ n t 0 * (z 0 ^ (n - 1) * z 0))) := by ring
      _ = -(I * ((n : ℝ) * zetaDetCoeff T f₂ g₂ n t 0 * z 0 ^ n)) := by rw [hpow]
  rw [hsplit] at heq0; linarith

/-- Quotient formula
$m(g_2) = \partial_u \Delta(z(t), t, 0) / (z(t) \, \partial_z \Delta(z(t), t, 0))$ for any
equilibrium measure `m` of `t • twoCoordPotential f₂`. -/
theorem equilibriumIntegral_eq_div {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t : ℝ)
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm : IsEquilibriumMeasure T (t • twoCoordPotential f₂) m) :
    ∫ x, twoCoordPotential g₂ x ∂(m : Measure (OneSidedMarkovSpace T)) =
      zetaDetDerivUZero T f₂ g₂ (zetaRoot T f₂ g₂ t 0) t /
        (zetaRoot T f₂ g₂ t 0 * zetaDetDerivZ T f₂ g₂ (zetaRoot T f₂ g₂ t 0) t 0) :=
  eq_div_of_mul_eq (mul_ne_zero (zetaRoot_ne_zero T f₂ g₂ t 0)
    (zetaDetDerivZ_zetaRoot_ne_zero hprim f₂ g₂ t 0))
    (equilibriumIntegral_mul_zetaRoot_mul_zetaDetDerivZ hprim f₂ g₂ t hm)

private noncomputable def twoCoordEquilibriumMeasure {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) (t : ℝ) :
    ProbabilityMeasure (OneSidedMarkovSpace T) :=
  sftEquilibriumMeasure hprim (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (((isLocallyConstantPotential_twoCoordPotential T f₂).smul t).isOneSidedHolder (by norm_num))

private lemma isEquilibriumMeasure_twoCoordEquilibriumMeasure {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) (t : ℝ) :
    IsEquilibriumMeasure T (t • twoCoordPotential f₂) (twoCoordEquilibriumMeasure hprim f₂ t) :=
  isEquilibriumMeasure_sftEquilibriumMeasure hprim (by norm_num) (by norm_num) _

/-- Real-analytic function $t \mapsto m_{t f_2}(g_2)$ packaged in `analyticFunSubalgebra`
(`\label{lem:formula}`). -/
noncomputable def equilibriumIntegralAnalytic {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) :
    analyticFunSubalgebra :=
  ⟨fun t ↦ ∫ x, twoCoordPotential g₂ x ∂(sftEquilibriumMeasure hprim
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (((isLocallyConstantPotential_twoCoordPotential T f₂).smul t).isOneSidedHolder
        (by norm_num)) : Measure (OneSidedMarkovSpace T)), by
    let z0 := zetaRootAtZero hprim f₂
    let numAlg : analyticFunSubalgebra :=
      ∑ n ∈ Finset.Icc 1 (Fintype.card α), zetaDetCoeffDerivU T f₂ g₂ n * z0 ^ n
    let denAlg : analyticFunSubalgebra :=
      ∑ n ∈ Finset.Icc 1 (Fintype.card α), ((n : ℝ) • zetaDetCoeffAtZero T f₂ n) * z0 ^ n
    have hnum_eq (t : ℝ) : (numAlg : ℝ → ℝ) t =
        zetaDetDerivUZero T f₂ g₂ (zetaRoot T f₂ g₂ t 0) t := by
      simp only [numAlg, analyticFun_sum_apply, analyticFun_mul_apply,
        analyticFun_pow_apply, zetaDetDerivUZero_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [zetaRootAtZero_apply hprim f₂ g₂]
    have hden_eq (t : ℝ) : (denAlg : ℝ → ℝ) t =
        zetaRoot T f₂ g₂ t 0 * zetaDetDerivZ T f₂ g₂ (zetaRoot T f₂ g₂ t 0) t 0 := by
      rw [mul_zetaDetDerivZ_eq_sum]
      simp only [denAlg, analyticFun_sum_apply, analyticFun_mul_apply,
        analyticFun_smul_apply, analyticFun_pow_apply,
        zetaDetCoeffAtZero_apply T f₂ g₂]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [zetaRootAtZero_apply hprim f₂ g₂]
    have hdiv_eq : (fun t : ℝ ↦ ∫ x, twoCoordPotential g₂ x
        ∂(twoCoordEquilibriumMeasure hprim f₂ t : Measure (OneSidedMarkovSpace T))) =
        fun t ↦ (numAlg : ℝ → ℝ) t / (denAlg : ℝ → ℝ) t := by
      ext t; rw [hnum_eq t, hden_eq t]
      exact equilibriumIntegral_eq_div hprim f₂ g₂ t
        (isEquilibriumMeasure_twoCoordEquilibriumMeasure hprim f₂ t)
    change AnalyticOnNhd ℝ (fun t : ℝ ↦ ∫ x, twoCoordPotential g₂ x
      ∂(twoCoordEquilibriumMeasure hprim f₂ t : Measure (OneSidedMarkovSpace T))) Set.univ
    rw [hdiv_eq]
    exact numAlg.2.div denAlg.2 fun t _ ↦ by
      rw [hden_eq t]
      exact mul_ne_zero (zetaRoot_ne_zero T f₂ g₂ t 0)
        (zetaDetDerivZ_zetaRoot_ne_zero hprim f₂ g₂ t 0)⟩
lemma equilibriumIntegralAnalytic_def {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) :
    (equilibriumIntegralAnalytic hprim f₂ g₂ : ℝ → ℝ) =
      fun t ↦ ∫ x, twoCoordPotential g₂ x ∂(sftEquilibriumMeasure hprim
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (((isLocallyConstantPotential_twoCoordPotential T f₂).smul t).isOneSidedHolder
          (by norm_num)) : Measure (OneSidedMarkovSpace T)) := rfl

/-- For any equilibrium measure `m` of `t • twoCoordPotential f₂`, evaluating
`equilibriumIntegralAnalytic hprim f₂ g₂` at `t` equals `∫ x, twoCoordPotential g₂ x ∂m`. -/
theorem equilibriumIntegralAnalytic_eq_of_isEquilibriumMeasure {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) (t : ℝ)
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm : IsEquilibriumMeasure T (t • twoCoordPotential f₂) m) :
    (equilibriumIntegralAnalytic hprim f₂ g₂ : ℝ → ℝ) t =
      ∫ x, twoCoordPotential g₂ x ∂(m : Measure (OneSidedMarkovSpace T)) := by
  rw [eq_sftEquilibriumMeasure_of_isEquilibriumMeasure hprim (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
    (((isLocallyConstantPotential_twoCoordPotential T f₂).smul t).isOneSidedHolder (by norm_num))
    hm]
  rfl

/-- Uniform boundedness $|m_{t f_2}(g_2)| \le B$ whenever $|g_2(p)| \le B$ for all $p$. -/
theorem abs_equilibriumIntegralAnalytic_apply_le {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ)
    {B : ℝ} (hB : ∀ p : α × α, |g₂ p| ≤ B) (t : ℝ) :
    |(equilibriumIntegralAnalytic hprim f₂ g₂ : ℝ → ℝ) t| ≤ B := by
  let m := twoCoordEquilibriumMeasure hprim f₂ t
  have hg_int : Integrable (fun x : OneSidedMarkovSpace T ↦ |twoCoordPotential g₂ x|)
      (m : Measure (OneSidedMarkovSpace T)) :=
    (((isLocallyConstantPotential_twoCoordPotential T g₂).isOneSidedHolder
      (by norm_num : (0 : ℝ) < 1 / 2)).integrable
      (by norm_num : (1 / 2 : ℝ) < 1) (m : Measure (OneSidedMarkovSpace T))).abs
  change |∫ x, twoCoordPotential g₂ x ∂(m : Measure (OneSidedMarkovSpace T))| ≤ B
  exact abs_integral_le_integral_abs.trans
    ((integral_mono hg_int (integrable_const B) fun x ↦ hB _).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))

end EquilibriumFormula
end ImplicitAnalyticity

/-! ### 7. Exponential-Sum Polynomial Identities (`\label{eq:zy}`) -/

section ZetaPolynomials

section PolyDefs
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Polynomial $\Phi(\xi) = 1 + \sum_{n=1}^{N} c_n(\cdot, 0) \, \xi^n$ over
`expSumReal.toSubring` (`\label{eq:zy}`). -/
noncomputable def zetaPhiPoly (T : α → α → Prop) (f₂ : α × α → ℝ) :
    Polynomial expSumReal.toSubring :=
  1 + ∑ n ∈ Finset.Icc 1 (Fintype.card α),
    Polynomial.C ⟨zetaDetCoeffAtZero T f₂ n, zetaDetCoeffAtZero_mem_expSumReal T f₂ n⟩ *
      Polynomial.X ^ n
lemma zetaPhiPoly_def (T : α → α → Prop) (f₂ : α × α → ℝ) :
    zetaPhiPoly T f₂ =
      1 + ∑ n ∈ Finset.Icc 1 (Fintype.card α),
        Polynomial.C ⟨zetaDetCoeffAtZero T f₂ n, zetaDetCoeffAtZero_mem_expSumReal T f₂ n⟩ *
          Polynomial.X ^ n := rfl

/-- Polynomial $\Psi_1(\xi) = \sum_{n=1}^{N} n \, c_n(\cdot, 0) \, \xi^n$ over
`expSumReal.toSubring` (`\label{eq:zy}`). -/
noncomputable def zetaPsiOnePoly (T : α → α → Prop) (f₂ : α × α → ℝ) :
    Polynomial expSumReal.toSubring :=
  ∑ n ∈ Finset.Icc 1 (Fintype.card α),
    Polynomial.C ⟨(n : ℝ) • zetaDetCoeffAtZero T f₂ n,
      expSumReal.smul_mem (zetaDetCoeffAtZero_mem_expSumReal T f₂ n) (n : ℝ)⟩ *
      Polynomial.X ^ n
lemma zetaPsiOnePoly_def (T : α → α → Prop) (f₂ : α × α → ℝ) :
    zetaPsiOnePoly T f₂ =
      ∑ n ∈ Finset.Icc 1 (Fintype.card α),
        Polynomial.C ⟨(n : ℝ) • zetaDetCoeffAtZero T f₂ n,
          expSumReal.smul_mem (zetaDetCoeffAtZero_mem_expSumReal T f₂ n) (n : ℝ)⟩ *
          Polynomial.X ^ n := rfl

/-- Polynomial $\Psi_2(\xi) = \sum_{n=1}^{N} \partial_u c_n(\cdot, 0) \, \xi^n$ over
`expSumReal.toSubring` (`\label{eq:zy}`). -/
noncomputable def zetaPsiTwoPoly (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) :
    Polynomial expSumReal.toSubring :=
  ∑ n ∈ Finset.Icc 1 (Fintype.card α),
    Polynomial.C ⟨zetaDetCoeffDerivU T f₂ g₂ n, zetaDetCoeffDerivU_mem_expSumReal T f₂ g₂ n⟩ *
      Polynomial.X ^ n
lemma zetaPsiTwoPoly_def (T : α → α → Prop) (f₂ g₂ : α × α → ℝ) :
    zetaPsiTwoPoly T f₂ g₂ =
      ∑ n ∈ Finset.Icc 1 (Fintype.card α),
        Polynomial.C ⟨zetaDetCoeffDerivU T f₂ g₂ n, zetaDetCoeffDerivU_mem_expSumReal T f₂ g₂ n⟩ *
          Polynomial.X ^ n := rfl

/-- Rational-coefficient polynomial $\Phi(\xi)$ over `expSumRat.toSubring` (`\label{eq:zy}`).
-/
noncomputable def zetaPhiPolyRat (T : α → α → Prop) (f₂ : α × α → ℝ) :
    Polynomial expSumRat.toSubring :=
  1 + ∑ n ∈ Finset.Icc 1 (Fintype.card α),
    Polynomial.C ⟨zetaDetCoeffAtZero T f₂ n, zetaDetCoeffAtZero_mem_expSumRat T f₂ n⟩ *
      Polynomial.X ^ n
lemma zetaPhiPolyRat_def (T : α → α → Prop) (f₂ : α × α → ℝ) :
    zetaPhiPolyRat T f₂ =
      1 + ∑ n ∈ Finset.Icc 1 (Fintype.card α),
        Polynomial.C ⟨zetaDetCoeffAtZero T f₂ n, zetaDetCoeffAtZero_mem_expSumRat T f₂ n⟩ *
          Polynomial.X ^ n := rfl

/-- Rational-coefficient polynomial $\Psi_1(\xi)$ over `expSumRat.toSubring`
(`\label{eq:zy}`). -/
noncomputable def zetaPsiOnePolyRat (T : α → α → Prop) (f₂ : α × α → ℝ) :
    Polynomial expSumRat.toSubring :=
  ∑ n ∈ Finset.Icc 1 (Fintype.card α),
    Polynomial.C ⟨(n : ℚ) • zetaDetCoeffAtZero T f₂ n,
      expSumRat.smul_mem (zetaDetCoeffAtZero_mem_expSumRat T f₂ n) (n : ℚ)⟩ *
      Polynomial.X ^ n
lemma zetaPsiOnePolyRat_def (T : α → α → Prop) (f₂ : α × α → ℝ) :
    zetaPsiOnePolyRat T f₂ =
      ∑ n ∈ Finset.Icc 1 (Fintype.card α),
        Polynomial.C ⟨(n : ℚ) • zetaDetCoeffAtZero T f₂ n,
          expSumRat.smul_mem (zetaDetCoeffAtZero_mem_expSumRat T f₂ n) (n : ℚ)⟩ *
          Polynomial.X ^ n := rfl

/-- Rational-coefficient polynomial $\Psi_2(\xi)$ over `expSumRat.toSubring` when `g₂` takes
values in $\mathbb{Q}$ (`\label{eq:coeffsQ}`, `\label{eq:zy}`). -/
noncomputable def zetaPsiTwoPolyRat (T : α → α → Prop) (f₂ : α × α → ℝ)
    {g₂ : α × α → ℝ} (hg₂ : ∀ p, g₂ p ∈ Set.range ((↑) : ℚ → ℝ)) :
    Polynomial expSumRat.toSubring :=
  ∑ n ∈ Finset.Icc 1 (Fintype.card α),
    Polynomial.C ⟨zetaDetCoeffDerivU T f₂ g₂ n, zetaDetCoeffDerivU_mem_expSumRat T f₂ hg₂ n⟩ *
      Polynomial.X ^ n
lemma zetaPsiTwoPolyRat_def (T : α → α → Prop) (f₂ : α × α → ℝ)
    {g₂ : α × α → ℝ} (hg₂ : ∀ p, g₂ p ∈ Set.range ((↑) : ℚ → ℝ)) :
    zetaPsiTwoPolyRat T f₂ hg₂ =
      ∑ n ∈ Finset.Icc 1 (Fintype.card α),
        Polynomial.C ⟨zetaDetCoeffDerivU T f₂ g₂ n, zetaDetCoeffDerivU_mem_expSumRat T f₂ hg₂ n⟩ *
          Polynomial.X ^ n := rfl

private lemma natDegree_one_add_sum_le {R : Type*} [CommRing R] (N : ℕ) (c : ℕ → R) :
    (1 + ∑ n ∈ Finset.Icc 1 N, Polynomial.C (c n) * Polynomial.X ^ n).natDegree ≤ N :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦
      (Polynomial.natDegree_C_mul_X_pow_le (c n) n).trans (Finset.mem_Icc.mp hn).2))

private lemma coeff_zero_one_add_sum {R : Type*} [CommRing R] (N : ℕ) (c : ℕ → R) :
    (1 + ∑ n ∈ Finset.Icc 1 N, Polynomial.C (c n) * Polynomial.X ^ n).coeff 0 = 1 := by
  rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, Polynomial.finsetSum_coeff,
    Finset.sum_eq_zero fun n hn ↦ ?_, add_zero]
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]; have hn1 := (Finset.mem_Icc.mp hn).1; omega

/-- Degree bound $\deg \Phi \le |\alpha|$. -/
theorem natDegree_zetaPhiPoly_le (T : α → α → Prop) (f₂ : α × α → ℝ) :
    (zetaPhiPoly T f₂).natDegree ≤ Fintype.card α := by
  rw [zetaPhiPoly_def]; exact natDegree_one_add_sum_le _ _

/-- Constant coefficient $\Phi(0) = 1$. -/
@[simp] theorem coeff_zetaPhiPoly_zero (T : α → α → Prop) (f₂ : α × α → ℝ) :
    (zetaPhiPoly T f₂).coeff 0 = 1 := by rw [zetaPhiPoly_def]; exact coeff_zero_one_add_sum _ _

/-- Degree bound $\deg \Phi_{\mathbb{Q}} \le |\alpha|$. -/
theorem natDegree_zetaPhiPolyRat_le (T : α → α → Prop) (f₂ : α × α → ℝ) :
    (zetaPhiPolyRat T f₂).natDegree ≤ Fintype.card α := by
  rw [zetaPhiPolyRat_def]; exact natDegree_one_add_sum_le _ _

/-- Constant coefficient $\Phi_{\mathbb{Q}}(0) = 1$. -/
@[simp] theorem coeff_zetaPhiPolyRat_zero (T : α → α → Prop) (f₂ : α × α → ℝ) :
    (zetaPhiPolyRat T f₂).coeff 0 = 1 := by
  rw [zetaPhiPolyRat_def]; exact coeff_zero_one_add_sum _ _

private lemma map_zetaPhiPolyRat_eq (T : α → α → Prop) (f₂ : α × α → ℝ) :
    (zetaPhiPolyRat T f₂).map expSumRat.toSubring.subtype =
      (zetaPhiPoly T f₂).map expSumReal.toSubring.subtype := by
  simp only [zetaPhiPolyRat_def, zetaPhiPoly_def, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  rfl

private lemma map_zetaPsiOnePolyRat_eq (T : α → α → Prop) (f₂ : α × α → ℝ) :
    (zetaPsiOnePolyRat T f₂).map expSumRat.toSubring.subtype =
      (zetaPsiOnePoly T f₂).map expSumReal.toSubring.subtype := by
  simp only [zetaPsiOnePolyRat_def, zetaPsiOnePoly_def, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 2

private lemma map_zetaPsiTwoPolyRat_eq (T : α → α → Prop) (f₂ : α × α → ℝ)
    {g₂ : α × α → ℝ} (hg₂ : ∀ p, g₂ p ∈ Set.range ((↑) : ℚ → ℝ)) :
    (zetaPsiTwoPolyRat T f₂ hg₂).map expSumRat.toSubring.subtype =
      (zetaPsiTwoPoly T f₂ g₂).map expSumReal.toSubring.subtype := by
  simp only [zetaPsiTwoPolyRat_def, zetaPsiTwoPoly_def, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rfl

private lemma eval_map_zetaPhiPoly_apply (T : α → α → Prop) (f₂ g₂ : α × α → ℝ)
    (z : analyticFunSubalgebra) (t : ℝ) :
    ((Polynomial.eval z ((zetaPhiPoly T f₂).map expSumReal.toSubring.subtype) :
      analyticFunSubalgebra) : ℝ → ℝ) t =
      zetaDet T f₂ g₂ ((z : ℝ → ℝ) t) t 0 := by
  rw [zetaPhiPoly_def, zetaDet_eq_sum_coeffs]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, analyticFun_add_apply, analyticFun_one_apply,
    analyticFun_sum_apply, analyticFun_mul_apply, analyticFun_pow_apply,
    Subring.subtype_apply, zetaDetCoeffAtZero_apply T f₂ g₂]

private lemma eval_map_zetaPsiOnePoly_apply (T : α → α → Prop) (f₂ g₂ : α × α → ℝ)
    (z : analyticFunSubalgebra) (t : ℝ) :
    ((Polynomial.eval z ((zetaPsiOnePoly T f₂).map expSumReal.toSubring.subtype) :
      analyticFunSubalgebra) : ℝ → ℝ) t =
      (z : ℝ → ℝ) t * zetaDetDerivZ T f₂ g₂ ((z : ℝ → ℝ) t) t 0 := by
  rw [zetaPsiOnePoly_def, mul_zetaDetDerivZ_eq_sum]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, analyticFun_sum_apply, analyticFun_mul_apply,
    analyticFun_pow_apply, Subring.subtype_apply, analyticFun_smul_apply,
    zetaDetCoeffAtZero_apply T f₂ g₂]

private lemma eval_map_zetaPsiTwoPoly_apply (T : α → α → Prop) (f₂ g₂ : α × α → ℝ)
    (z : analyticFunSubalgebra) (t : ℝ) :
    ((Polynomial.eval z ((zetaPsiTwoPoly T f₂ g₂).map expSumReal.toSubring.subtype) :
      analyticFunSubalgebra) : ℝ → ℝ) t =
      zetaDetDerivUZero T f₂ g₂ ((z : ℝ → ℝ) t) t := by
  rw [zetaPsiTwoPoly_def, zetaDetDerivUZero_def]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, analyticFun_sum_apply, analyticFun_mul_apply,
    analyticFun_pow_apply, Subring.subtype_apply]

end PolyDefs

section PolyRootIdentities
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- $\Phi(z) = 0$ in `analyticFunSubalgebra` (`\label{eq:zy}`). -/
theorem eval_zetaPhiPoly_zetaRootAtZero {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) :
    Polynomial.eval (zetaRootAtZero hprim f₂)
      ((zetaPhiPoly T f₂).map expSumReal.toSubring.subtype) = 0 := by
  ext t; rw [eval_map_zetaPhiPoly_apply T f₂ 0, zetaRootAtZero_apply hprim f₂ 0,
    zetaDet_zetaRoot_eq_zero hprim, analyticFun_zero_apply]

/-- Pointwise form of $\Phi(z)(t) = 0$ for `exists_relation_of_poly_eval_zero`. -/
theorem eval_zetaPhiPoly_zetaRootAtZero_apply {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) (t : ℝ) :
    ((Polynomial.eval (zetaRootAtZero hprim f₂)
      ((zetaPhiPoly T f₂).map expSumReal.toSubring.subtype) :
        analyticFunSubalgebra) : ℝ → ℝ) t = 0 := by
  rw [eval_zetaPhiPoly_zetaRootAtZero hprim f₂, analyticFun_zero_apply]

/-- $\Psi_1(z) \ne 0$ in `analyticFunSubalgebra` (`\label{eq:zy}`). -/
theorem eval_zetaPsiOnePoly_zetaRootAtZero_ne_zero {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) :
    Polynomial.eval (zetaRootAtZero hprim f₂)
      ((zetaPsiOnePoly T f₂).map expSumReal.toSubring.subtype) ≠ 0 := by
  intro h0
  have hev := congrArg (fun a : analyticFunSubalgebra ↦ (a : ℝ → ℝ) 0) h0
  rw [eval_map_zetaPsiOnePoly_apply T f₂ 0, zetaRootAtZero_apply hprim f₂ 0,
    analyticFun_zero_apply] at hev
  exact mul_ne_zero (zetaRoot_ne_zero T f₂ 0 0 0)
    (zetaDetDerivZ_zetaRoot_ne_zero hprim f₂ 0 0 0) hev

/-- $\Phi_{\mathbb{Q}}(z) = 0$ in `analyticFunSubalgebra` (`\label{eq:zy}`). -/
theorem eval_zetaPhiPolyRat_zetaRootAtZero {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) :
    Polynomial.eval (zetaRootAtZero hprim f₂)
      ((zetaPhiPolyRat T f₂).map expSumRat.toSubring.subtype) = 0 := by
  rw [map_zetaPhiPolyRat_eq, eval_zetaPhiPoly_zetaRootAtZero hprim f₂]

/-- Pointwise form of $\Phi_{\mathbb{Q}}(z)(t) = 0$ for `exists_relation_of_poly_eval_zero`. -/
theorem eval_zetaPhiPolyRat_zetaRootAtZero_apply {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) (t : ℝ) :
    ((Polynomial.eval (zetaRootAtZero hprim f₂)
      ((zetaPhiPolyRat T f₂).map expSumRat.toSubring.subtype) :
        analyticFunSubalgebra) : ℝ → ℝ) t = 0 := by
  rw [eval_zetaPhiPolyRat_zetaRootAtZero hprim f₂, analyticFun_zero_apply]

/-- $\Psi_{1,\mathbb{Q}}(z) \ne 0$ in `analyticFunSubalgebra` (`\label{eq:zy}`). -/
theorem eval_zetaPsiOnePolyRat_zetaRootAtZero_ne_zero {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ) :
    Polynomial.eval (zetaRootAtZero hprim f₂)
      ((zetaPsiOnePolyRat T f₂).map expSumRat.toSubring.subtype) ≠ 0 := by
  rw [map_zetaPsiOnePolyRat_eq]; exact eval_zetaPsiOnePoly_zetaRootAtZero_ne_zero hprim f₂

end PolyRootIdentities

section PolyProductIdentities
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Polynomial product identity $y \cdot \Psi_1(z) = \Psi_2(z)$ in `analyticFunSubalgebra`
(`\label{eq:zy}`). -/
theorem equilibriumIntegralAnalytic_mul_eval_zetaPsiOnePoly {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ g₂ : α × α → ℝ) :
    equilibriumIntegralAnalytic hprim f₂ g₂ *
      Polynomial.eval (zetaRootAtZero hprim f₂)
        ((zetaPsiOnePoly T f₂).map expSumReal.toSubring.subtype) =
      Polynomial.eval (zetaRootAtZero hprim f₂)
        ((zetaPsiTwoPoly T f₂ g₂).map expSumReal.toSubring.subtype) := by
  ext t
  rw [analyticFun_mul_apply, eval_map_zetaPsiOnePoly_apply T f₂ g₂,
    eval_map_zetaPsiTwoPoly_apply T f₂ g₂, zetaRootAtZero_apply hprim f₂ g₂,
    equilibriumIntegralAnalytic_def]
  exact equilibriumIntegral_mul_zetaRoot_mul_zetaDetDerivZ hprim f₂ g₂ t
    (isEquilibriumMeasure_sftEquilibriumMeasure hprim (by norm_num) (by norm_num) _)

/-- Rational-coefficient polynomial product identity $y \cdot \Psi_{1,\mathbb{Q}}(z) =
\Psi_{2,\mathbb{Q}}(z)$ in `analyticFunSubalgebra` when `g₂` takes values in $\mathbb{Q}$
(`\label{eq:coeffsQ}`, `\label{eq:zy}`). -/
theorem equilibriumIntegralAnalytic_mul_eval_zetaPsiOnePolyRat {T : α → α → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (f₂ : α × α → ℝ)
    {g₂ : α × α → ℝ} (hg₂ : ∀ p, g₂ p ∈ Set.range ((↑) : ℚ → ℝ)) :
    equilibriumIntegralAnalytic hprim f₂ g₂ *
      Polynomial.eval (zetaRootAtZero hprim f₂)
        ((zetaPsiOnePolyRat T f₂).map expSumRat.toSubring.subtype) =
      Polynomial.eval (zetaRootAtZero hprim f₂)
        ((zetaPsiTwoPolyRat T f₂ hg₂).map expSumRat.toSubring.subtype) := by
  rw [map_zetaPsiOnePolyRat_eq, map_zetaPsiTwoPolyRat_eq]
  exact equilibriumIntegralAnalytic_mul_eval_zetaPsiOnePoly hprim f₂ g₂

end PolyProductIdentities
end ZetaPolynomials

end Papers.arxiv_2610_19990
