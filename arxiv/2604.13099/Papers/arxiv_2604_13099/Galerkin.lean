module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumita Datta, "Melnikov Analysis of
   Deterministic and Stochastic Manifold Splitting in the Kuramoto--Sivashinsky Equation",
   arXiv:2604.13099, https://arxiv.org/abs/2604.13099. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier Galerkin Truncation, Linearization, and Adjoint ODE for the KS Equation

This module formalizes the Fourier spectral Galerkin truncation, exact modal projection of the
Kuramoto--Sivashinsky (KS) PDE, reality-condition preservation, Fr\'echet Jacobian, and adjoint
variational ODE system under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_13099.GalerkinMode`, `Papers.arxiv_2604_13099.GalerkinState`,
  `Papers.arxiv_2604_13099.waveNumber`, `Papers.arxiv_2604_13099.galerkinEval`,
  `Papers.arxiv_2604_13099.galerkinInner`: symmetric Fourier mode truncation `[-N, N]`,
  wavenumber `2 * π / L`, Fourier expansion on `[0, L]`, and `L²([0, L])` Hermitian inner product.
* `Papers.arxiv_2604_13099.integral_fourierMode`,
  `Papers.arxiv_2604_13099.galerkinParseval`: Fourier character orthogonality on `[0, L]` and
  the exact Parseval identity.
* `Papers.arxiv_2604_13099.ksComplexEval`, `Papers.arxiv_2604_13099.galerkinRHS`,
  `Papers.arxiv_2604_13099.galerkinProjection_ksComplexEval`: complexified KS differential
  operator, Galerkin ODE vector field, and exact Fourier projection theorem.
* `Papers.arxiv_2604_13099.IsRealModes`,
  `Papers.arxiv_2604_13099.galerkinEval_im_eq_zero_of_isRealModes`,
  `Papers.arxiv_2604_13099.isRealModes_galerkinRHS`,
  `Papers.arxiv_2604_13099.galerkinRHS_zero_mode`: Hermitian reality condition, real-valuedness
  of the reconstruction, reality invariance of the Galerkin flow, and mean-zero conservation.
* `Papers.arxiv_2604_13099.galerkinJacobian`,
  `Papers.arxiv_2604_13099.hasFDerivAt_galerkinRHS`: explicit linearized Jacobian operator and
  proof that it is the Fr\'echet derivative of `galerkinRHS`.
* `Papers.arxiv_2604_13099.galerkinJacobianAdjoint`,
  `Papers.arxiv_2604_13099.galerkinJacobianTranspose`,
  `Papers.arxiv_2604_13099.galerkinInner_jacobian_eq`,
  `Papers.arxiv_2604_13099.isRealModes_galerkinJacobianAdjoint`,
  `Papers.arxiv_2604_13099.galerkinAdjoint_eq_pde_projection`,
  `Papers.arxiv_2604_13099.galerkinInner_const_of_adjoint`: Hermitian conjugate-transpose
  adjoint `-J*`, un-conjugated transpose `-Jᵀ`, exact inner-product adjointness, PDE adjoint
  projection identity under real modes, and conservation of `galerkinInner` along linearized and
  adjoint solutions.

## Source correspondence

* Section 5.1 (Galerkin spectral truncation) of `KS-F11.tex`:
  mode expansion, wavenumber `q = 2π / L`, and projected Galerkin ODE system.
* Section 5.2 (Homoclinic orbit) and Section 5.3 (Adjoint system) of
  `KS-F11.tex`: linearization about a trajectory `a_h(t)` and
  adjoint variational equation preserving `⟨ψ(t), v(t)⟩`.

## Formalization Notes

* For complex Fourier coefficients `a : GalerkinMode N → ℂ`, the source writes the adjoint ODE
  using the un-conjugated transpose `-J(t)ᵀ` rather than the Hermitian conjugate transpose
  `-J(t)*` (`galerkinJacobianAdjoint`). Both operators are provided here (`galerkinJacobianAdjoint`
  and `galerkinJacobianTranspose`); only `-J*` satisfies exact `galerkinInner` adjointness and
  time-invariance of `galerkinInner (ψ t) (v t)`.
-/

namespace Papers.arxiv_2604_13099

@[expose] public section

/-! ### Fourier Modes and Galerkin State Space -/

/-- Symmetric Fourier mode index `k ∈ ℤ` satisfying `-(N : ℤ) ≤ k ≤ N`. -/
@[ext]
structure GalerkinMode (N : ℕ) where
  /-- Integer wavenumber index. -/
  val : ℤ
  /-- Symmetric truncation bound `-(N : ℤ) ≤ val ∧ val ≤ N`. -/
  prop : -(N : ℤ) ≤ val ∧ val ≤ N
deriving DecidableEq

/-- Equivalence between `GalerkinMode N` and the finite integer interval `[-N, N]`. -/
def galerkinModeEquivIcc (N : ℕ) : GalerkinMode N ≃ Finset.Icc (-(N : ℤ)) (N : ℤ) where
  toFun k := ⟨k.1, Finset.mem_Icc.mpr k.2⟩
  invFun k := ⟨k.1, Finset.mem_Icc.mp k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (N : ℕ) : Zero (GalerkinMode N) where
  zero := ⟨0, by omega⟩

instance (N : ℕ) : Neg (GalerkinMode N) where
  neg k := ⟨-k.1, by have := k.2; omega⟩

instance (N : ℕ) : InvolutiveNeg (GalerkinMode N) where
  neg_neg k := by
    ext
    exact Int.neg_neg k.1

instance (N : ℕ) : Fintype (GalerkinMode N) :=
  Fintype.ofEquiv _ (galerkinModeEquivIcc N).symm

/-- Integer value of the zero Fourier mode. -/
@[simp, grind =]
theorem galerkinMode_val_zero (N : ℕ) : (0 : GalerkinMode N).1 = 0 := rfl

/-- Integer value of the negated Fourier mode. -/
@[simp, grind =]
theorem galerkinMode_val_neg {N : ℕ} (k : GalerkinMode N) : (-k).1 = -k.1 := rfl

/-- Negation of the zero Fourier mode is zero. -/
@[simp]
theorem galerkinMode_neg_zero (N : ℕ) : -(0 : GalerkinMode N) = 0 := by
  ext
  simp

/-- A Fourier mode equals `0` if and only if its integer index is `0`. -/
@[simp]
theorem galerkinMode_val_eq_zero_iff {N : ℕ} (k : GalerkinMode N) : k.1 = 0 ↔ k = 0 :=
  ⟨fun h ↦ GalerkinMode.ext h, fun h ↦ by subst h; rfl⟩

/-- Number of active modes in the symmetric truncation `[-N, N]`. -/
theorem galerkinMode_card (N : ℕ) : Fintype.card (GalerkinMode N) = 2 * N + 1 := by
  rw [Fintype.card_congr (galerkinModeEquivIcc N), Fintype.card_coe, Int.card_Icc]
  omega

/-- Finite-dimensional complex phase space of truncated Fourier coefficients `k ∈ [-N, N]`. -/
abbrev GalerkinState (N : ℕ) : Type := GalerkinMode N → ℂ

/-! ### Wavenumber, Spatial Reconstruction, Orthogonality, and Parseval Identity -/

noncomputable section

/-- Fundamental spatial wavenumber `q = 2π / L` on the periodic domain `[0, L]`. -/
def waveNumber (L : ℝ) : ℝ := 2 * Real.pi / L

/-- Definitional unfolding lemma for `waveNumber`. -/
theorem waveNumber_def (L : ℝ) : waveNumber L = 2 * Real.pi / L := rfl

/-- Truncated complex Fourier expansion `∑_{|k| ≤ N} a_k exp(i k q x)` at position `x`. -/
def galerkinEval (L : ℝ) (N : ℕ) (a : GalerkinState N) (x : ℝ) : ℂ :=
  ∑ k : GalerkinMode N,
    a k * Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))

/-- Definitional unfolding lemma for `galerkinEval`. -/
theorem galerkinEval_def (L : ℝ) (N : ℕ) (a : GalerkinState N) (x : ℝ) :
    galerkinEval L N a x =
      ∑ k : GalerkinMode N,
        a k * Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := rfl

/-- Complex `L²([0, L])` Hermitian inner product on `GalerkinState N`, conjugate-linear in the
first argument and linear in the second. -/
def galerkinInner (L : ℝ) {N : ℕ} (ψ v : GalerkinState N) : ℂ :=
  (L : ℂ) * ∑ k : GalerkinMode N, starRingEnd ℂ (ψ k) * v k

/-- Definitional unfolding lemma for `galerkinInner`. -/
theorem galerkinInner_def (L : ℝ) {N : ℕ} (ψ v : GalerkinState N) :
    galerkinInner L ψ v = (L : ℂ) * ∑ k : GalerkinMode N, starRingEnd ℂ (ψ k) * v k := rfl

/-- Conjugate symmetry of `galerkinInner`. -/
theorem galerkinInner_conj_symm (L : ℝ) {N : ℕ} (ψ v : GalerkinState N) :
    starRingEnd ℂ (galerkinInner L ψ v) = galerkinInner L v ψ := by
  simp [galerkinInner_def, map_mul, map_sum, Complex.conj_ofReal, mul_comm]

/-- Left-negation linearity of `galerkinInner`. -/
@[simp]
theorem galerkinInner_neg_left (L : ℝ) {N : ℕ} (ψ v : GalerkinState N) :
    galerkinInner L (-ψ) v = -galerkinInner L ψ v := by
  simp [galerkinInner_def, Finset.sum_neg_distrib]

/-- Right-additivity of `galerkinInner`. -/
@[simp]
theorem galerkinInner_add_right (L : ℝ) {N : ℕ} (ψ v w : GalerkinState N) :
    galerkinInner L ψ (v + w) = galerkinInner L ψ v + galerkinInner L ψ w := by
  simp [galerkinInner_def, mul_add, Finset.sum_add_distrib]

/-- Left-additivity of `galerkinInner`. -/
@[simp]
theorem galerkinInner_add_left (L : ℝ) {N : ℕ} (ψ₁ ψ₂ v : GalerkinState N) :
    galerkinInner L (ψ₁ + ψ₂) v = galerkinInner L ψ₁ v + galerkinInner L ψ₂ v := by
  simp [galerkinInner_def, add_mul, Finset.sum_add_distrib, mul_add]

/-- Zero in the left slot of `galerkinInner`. -/
@[simp]
theorem galerkinInner_zero_left (L : ℝ) {N : ℕ} (v : GalerkinState N) :
    galerkinInner L 0 v = 0 := by
  simp [galerkinInner_def]

/-- Zero in the right slot of `galerkinInner`. -/
@[simp]
theorem galerkinInner_zero_right (L : ℝ) {N : ℕ} (ψ : GalerkinState N) :
    galerkinInner L ψ 0 = 0 := by
  simp [galerkinInner_def]

/-- Nonnegativity of `galerkinInner L ψ ψ` for `0 ≤ L`. -/
theorem galerkinInner_self_re_nonneg {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (ψ : GalerkinState N) :
    0 ≤ (galerkinInner L ψ ψ).re := by
  rw [galerkinInner_def]
  have hsum :
      ∑ k : GalerkinMode N, starRingEnd ℂ (ψ k) * ψ k =
        ((∑ k : GalerkinMode N, Complex.normSq (ψ k) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, Complex.mul_conj]
  rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine mul_nonneg hL (Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _)

/-- Fourier character orthogonality on `[0, L]`: the interval integral of
`exp(i m q x)` over `0..L` equals `L` when `m = 0` and `0` when `m ≠ 0`. -/
theorem integral_fourierMode (L : ℝ) (m : ℤ) :
    ∫ x in (0 : ℝ)..L,
      Complex.exp (Complex.I * (m : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) =
      if m = 0 then (L : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [Complex.real_smul]
  · simp only [hm, ↓reduceIte]
    by_cases hL : L = 0
    · subst hL
      simp
    · set c : ℂ := Complex.I * (m : ℂ) * (waveNumber L : ℂ)
      have hc : c ≠ 0 := by
        have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
        have hq : waveNumber L ≠ 0 := by
          rw [waveNumber_def]
          exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL
        have hqC : (waveNumber L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hmC) hqC
      have hderiv :
          ∀ x ∈ Set.uIcc (0 : ℝ) L,
            HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
              (Complex.exp (c * (x : ℂ))) x := by
        intro x _
        have hx : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
          simpa using (hasDerivAt_id x).ofReal_comp.const_mul c
        convert hx.cexp.const_mul c⁻¹ using 1
        rw [mul_comm (Complex.exp (c * (x : ℂ))), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      have hint :
          IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
            MeasureTheory.volume 0 L :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 L
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hcL : c * (L : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
        dsimp [c]
        rw [waveNumber_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        calc
          Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ) / (L : ℂ)) * (L : ℂ)
              = Complex.I * (m : ℂ) * ((2 * (Real.pi : ℂ) / (L : ℂ)) * (L : ℂ)) := by ring
          _ = Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ)) := by rw [div_mul_cancel₀ _ hLC]
          _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      have hexpL : Complex.exp (c * (L : ℂ)) = 1 := by
        rw [hcL, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by
        simp
      rw [hexpL, hexp0, sub_self]

/-- Exact `L²([0, L])` Parseval identity relating the spatial integral of
`conj(galerkinEval L N ψ x) * galerkinEval L N v x` to `galerkinInner L ψ v`. -/
theorem galerkinParseval (L : ℝ) (N : ℕ) (ψ v : GalerkinState N) :
    ∫ x in (0 : ℝ)..L,
      starRingEnd ℂ (galerkinEval L N ψ x) * galerkinEval L N v x =
      galerkinInner L ψ v := by
  have hintegrand :
      (fun x : ℝ ↦ starRingEnd ℂ (galerkinEval L N ψ x) * galerkinEval L N v x) =
        fun x : ℝ ↦
          ∑ j : GalerkinMode N, ∑ k : GalerkinMode N,
            (starRingEnd ℂ (ψ j) * v k) *
              Complex.exp
                (Complex.I * ((k.1 - j.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
    ext x
    rw [galerkinEval_def, galerkinEval_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (Complex.I * (j.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) =
          -Complex.I * (j.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ) := by
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
    have hexp :
        Complex.exp (-Complex.I * (j.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) *
            Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) =
          Complex.exp
            (Complex.I * ((k.1 - j.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hconj]
    calc
      starRingEnd ℂ (ψ j) *
            Complex.exp (-Complex.I * (j.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) *
          (v k * Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))
          = (starRingEnd ℂ (ψ j) * v k) *
              (Complex.exp (-Complex.I * (j.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) *
                Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) := by ring
      _ = (starRingEnd ℂ (ψ j) * v k) *
            Complex.exp
              (Complex.I * ((k.1 - j.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
          rw [hexp]
  rw [hintegrand]
  have hint_inner :
      ∀ j ∈ (Finset.univ : Finset (GalerkinMode N)),
        IntervalIntegrable
          (fun x : ℝ ↦
            ∑ k : GalerkinMode N,
              (starRingEnd ℂ (ψ j) * v k) *
                Complex.exp
                  (Complex.I * ((k.1 - j.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))
          MeasureTheory.volume 0 L := by
    intro j _
    refine (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 L
  rw [intervalIntegral.integral_finsetSum hint_inner]
  have hsum_j :
      (∑ j : GalerkinMode N,
        ∫ x in (0 : ℝ)..L,
          ∑ k : GalerkinMode N,
            (starRingEnd ℂ (ψ j) * v k) *
              Complex.exp
                (Complex.I * ((k.1 - j.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) =
        ∑ j : GalerkinMode N, (L : ℂ) * (starRingEnd ℂ (ψ j) * v j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint_k :
        ∀ k ∈ (Finset.univ : Finset (GalerkinMode N)),
          IntervalIntegrable
            (fun x : ℝ ↦
              (starRingEnd ℂ (ψ j) * v k) *
                Complex.exp
                  (Complex.I * ((k.1 - j.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))
            MeasureTheory.volume 0 L := fun k _ ↦
      (continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 L
    rw [intervalIntegral.integral_finsetSum hint_k]
    have hcollapse :
        (∑ k : GalerkinMode N,
          ∫ x in (0 : ℝ)..L,
            (starRingEnd ℂ (ψ j) * v k) *
              Complex.exp
                (Complex.I * ((k.1 - j.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) =
          ∑ k : GalerkinMode N,
            if k = j then (L : ℂ) * (starRingEnd ℂ (ψ j) * v j) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_fourierMode]
      have hkj : k.1 - j.1 = 0 ↔ k = j := by
        rw [sub_eq_zero, GalerkinMode.ext_iff]
      by_cases hk : k = j
      · subst hk
        simp [mul_comm]
      · simp only [mt hkj.mp hk, hk, ↓reduceIte, mul_zero]
    rw [hcollapse, Finset.sum_ite_eq']
    simp
  rw [hsum_j, ← Finset.mul_sum, galerkinInner_def]

/-! ### Derivatives of `galerkinEval` and Exact KS Galerkin Projection -/

private lemma contDiff_cexp_const_mul_ofReal (c : ℂ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private lemma iteratedDeriv_cexp_const_mul_ofReal (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) =
      fun x : ℝ ↦ c ^ n * Complex.exp (c * (x : ℂ)) := by
  induction n with
  | zero =>
      ext x
      simp
  | succ n ih =>
      ext x
      rw [iteratedDeriv_succ, ih]
      have hderiv :
          HasDerivAt (fun y : ℝ ↦ c ^ n * Complex.exp (c * (y : ℂ)))
            (c ^ (n + 1) * Complex.exp (c * (x : ℂ))) x := by
        have hx : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
          simpa using (hasDerivAt_id x).ofReal_comp.const_mul c
        convert hx.cexp.const_mul (c ^ n) using 1
        ring
      exact hderiv.deriv

/-- Exact `n`-th spatial derivative of the Galerkin trigonometric polynomial `galerkinEval`. -/
theorem iteratedDeriv_galerkinEval (L : ℝ) (N : ℕ) (a : GalerkinState N) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (galerkinEval L N a) x =
      ∑ k : GalerkinMode N,
        a k * (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ)) ^ n *
          Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
  have hfun :
      galerkinEval L N a =
        fun y : ℝ ↦
          ∑ k : GalerkinMode N,
            a k * Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (y : ℂ)) := by
    ext y
    rfl
  rw [hfun, iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcd :
        ContDiffAt ℝ n
          (fun y : ℝ ↦
            Complex.exp ((Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ)) * (y : ℂ))) x :=
      ((contDiff_cexp_const_mul_ofReal
        (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ))).of_le le_top).contDiffAt
    rw [iteratedDeriv_const_mul (a k) hcd,
      iteratedDeriv_cexp_const_mul_ofReal (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ)) n]
    simp only [mul_assoc]
  · intro k _
    exact ((contDiff_const.mul
      (contDiff_cexp_const_mul_ofReal
        (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ)))).of_le le_top).contDiffAt

/-- First spatial derivative of `galerkinEval`. -/
theorem deriv_galerkinEval (L : ℝ) (N : ℕ) (a : GalerkinState N) (x : ℝ) :
    deriv (galerkinEval L N a) x =
      ∑ k : GalerkinMode N,
        a k * (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ)) *
          Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
  simpa using iteratedDeriv_galerkinEval L N a 1 x

/-- Complexified Kuramoto--Sivashinsky differential operator
`-(u'') - u'''' - u * u'`. -/
def ksComplexEval (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(iteratedDeriv 2 u x) - iteratedDeriv 4 u x - u x * deriv u x

/-- Definitional unfolding lemma for `ksComplexEval`. -/
theorem ksComplexEval_def (u : ℝ → ℂ) (x : ℝ) :
    ksComplexEval u x = -(iteratedDeriv 2 u x) - iteratedDeriv 4 u x - u x * deriv u x := rfl

/-- Right-hand side of the Fourier-projected Galerkin ODE system for `a : GalerkinState N`. -/
def galerkinRHS (L : ℝ) (N : ℕ) (a : GalerkinState N) (k : GalerkinMode N) : ℂ :=
  ((k.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 - (k.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * a k -
    (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) / 2) *
      ∑ m : GalerkinMode N,
        if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then a m * a ⟨k.1 - m.1, h⟩ else 0

/-- Definitional unfolding lemma for `galerkinRHS`. -/
theorem galerkinRHS_def (L : ℝ) (N : ℕ) (a : GalerkinState N) (k : GalerkinMode N) :
    galerkinRHS L N a k =
      ((k.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
          (k.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * a k -
        (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) / 2) *
          ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              a m * a ⟨k.1 - m.1, h⟩ else 0 := rfl

private lemma continuous_fourierSum (L : ℝ) (N : ℕ) (c : GalerkinMode N → ℂ)
    (shift : GalerkinMode N → ℤ) :
    Continuous fun x : ℝ ↦
      ∑ m : GalerkinMode N,
        c m * Complex.exp (Complex.I * (shift m : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma sum_galerkin_eq_sum_pair (N : ℕ) (k : GalerkinMode N)
    (g : GalerkinMode N → GalerkinMode N → ℂ) :
    (∑ m : GalerkinMode N,
      if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then g m ⟨k.1 - m.1, h⟩ else 0) =
      ∑ m : GalerkinMode N, ∑ n : GalerkinMode N,
        if m.1 + n.1 - k.1 = 0 then g m n else 0 := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
  · simp only [h.1, h.2, and_self, ↓reduceDIte]
    have huniq :
        (∑ n : GalerkinMode N, if m.1 + n.1 - k.1 = 0 then g m n else 0) =
          ∑ n : GalerkinMode N, if n = ⟨k.1 - m.1, h⟩ then g m ⟨k.1 - m.1, h⟩ else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hiff : m.1 + n.1 - k.1 = 0 ↔ n = ⟨k.1 - m.1, h⟩ := by
        rw [GalerkinMode.ext_iff]
        dsimp
        omega
      by_cases hn : n = ⟨k.1 - m.1, h⟩
      · subst hn
        have heq : m.1 + (k.1 - m.1) - k.1 = 0 := by omega
        simp only [heq, ↓reduceIte]
      · simp only [mt hiff.mp hn, hn, ↓reduceIte]
    rw [huniq, Finset.sum_ite_eq']
    simp
  · simp only [h, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hne : m.1 + n.1 - k.1 ≠ 0 := by
      have hn := n.2
      omega
    simp only [hne, ↓reduceIte]

private lemma sum_galerkin_conv_swap (N : ℕ) (k : GalerkinMode N)
    (g : GalerkinMode N → GalerkinMode N → ℂ) :
    (∑ m : GalerkinMode N,
      if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then g m ⟨k.1 - m.1, h⟩ else 0) =
      ∑ m : GalerkinMode N,
        if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then g ⟨k.1 - m.1, h⟩ m else 0 := by
  rw [sum_galerkin_eq_sum_pair N k g, Finset.sum_comm]
  have hswap :
      (∑ n : GalerkinMode N, ∑ m : GalerkinMode N,
        if m.1 + n.1 - k.1 = 0 then g m n else 0) =
        ∑ n : GalerkinMode N, ∑ m : GalerkinMode N,
          if n.1 + m.1 - k.1 = 0 then g m n else 0 := by
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_comm m.1 n.1]
  rw [hswap]
  symm
  exact sum_galerkin_eq_sum_pair N k (fun n m ↦ g m n)

private lemma sum_galerkin_conv_symm (N : ℕ) (k : GalerkinMode N) (a : GalerkinState N) :
    (∑ m : GalerkinMode N,
      if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
        ((k.1 - m.1 : ℤ) : ℂ) * (a m * a ⟨k.1 - m.1, h⟩) else 0) =
      ((k.1 : ℂ) / 2) *
        ∑ m : GalerkinMode N,
          if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
            a m * a ⟨k.1 - m.1, h⟩ else 0 := by
  set S : ℂ :=
    ∑ m : GalerkinMode N,
      if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
        ((k.1 - m.1 : ℤ) : ℂ) * (a m * a ⟨k.1 - m.1, h⟩) else 0
  have hS_alt :
      S =
        ∑ m : GalerkinMode N,
          if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
            (m.1 : ℂ) * (a m * a ⟨k.1 - m.1, h⟩) else 0 := by
    dsimp [S]
    rw [sum_galerkin_conv_swap N k (fun m n ↦ (n.1 : ℂ) * (a m * a n))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
    · simp only [h.1, h.2, and_self, ↓reduceDIte, mul_comm (a ⟨k.1 - m.1, h⟩) (a m)]
    · simp only [h, ↓reduceDIte]
  have h2S :
      (2 : ℂ) * S =
        (k.1 : ℂ) *
          ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              a m * a ⟨k.1 - m.1, h⟩ else 0 := by
    calc
      (2 : ℂ) * S = S + S := by ring
      _ = (∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              ((k.1 - m.1 : ℤ) : ℂ) * (a m * a ⟨k.1 - m.1, h⟩) else 0) +
          ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              (m.1 : ℂ) * (a m * a ⟨k.1 - m.1, h⟩) else 0 := by
          conv_lhs => rhs; rw [hS_alt]
      _ = ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              (k.1 : ℂ) * (a m * a ⟨k.1 - m.1, h⟩) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
          · simp only [h.1, h.2, and_self, ↓reduceDIte]
            push_cast
            ring
          · simp only [h, ↓reduceDIte, add_zero]
      _ = (k.1 : ℂ) *
            ∑ m : GalerkinMode N,
              if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
                a m * a ⟨k.1 - m.1, h⟩ else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
          · simp only [h.1, h.2, and_self, ↓reduceDIte]
          · simp only [h, ↓reduceDIte, mul_zero]
  calc
    S = ((2 : ℂ) * S) / 2 := by ring
    _ = ((k.1 : ℂ) / 2) *
          ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              a m * a ⟨k.1 - m.1, h⟩ else 0 := by
        rw [h2S]
        ring

private lemma integral_fourier_linear (L : ℝ) (N : ℕ) (k : GalerkinMode N)
    (c : GalerkinMode N → ℂ) :
    ∫ x in (0 : ℝ)..L,
      (∑ m : GalerkinMode N,
        c m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
        Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) =
      (L : ℂ) * c k := by
  have hint :
      (fun x : ℝ ↦
        (∑ m : GalerkinMode N,
          c m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
          Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦
          ∑ m : GalerkinMode N,
            c m * Complex.exp
              (Complex.I * ((m.1 - k.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hint]
  have hint_m :
      ∀ m ∈ (Finset.univ : Finset (GalerkinMode N)),
        IntervalIntegrable
          (fun x : ℝ ↦
            c m * Complex.exp
              (Complex.I * ((m.1 - k.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))
          MeasureTheory.volume 0 L := fun m _ ↦
    (continuous_const.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 L
  rw [intervalIntegral.integral_finsetSum hint_m]
  have hcollapse :
      (∑ m : GalerkinMode N,
        ∫ x in (0 : ℝ)..L,
          c m * Complex.exp
            (Complex.I * ((m.1 - k.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) =
        ∑ m : GalerkinMode N, if m = k then (L : ℂ) * c k else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_fourierMode]
    have hmk : m.1 - k.1 = 0 ↔ m = k := by
      rw [sub_eq_zero, GalerkinMode.ext_iff]
    by_cases hm : m = k
    · subst hm
      simp [mul_comm]
    · simp only [mt hmk.mp hm, hm, ↓reduceIte, mul_zero]
  rw [hcollapse, Finset.sum_ite_eq']
  simp

private lemma integral_fourier_bilinear (L : ℝ) (N : ℕ) (k : GalerkinMode N)
    (u v : GalerkinMode N → ℂ) :
    ∫ x in (0 : ℝ)..L,
      ((∑ m : GalerkinMode N,
          u m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
        (∑ n : GalerkinMode N,
          v n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))) *
        Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) =
      (L : ℂ) * ∑ m : GalerkinMode N,
        if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
          u m * v ⟨k.1 - m.1, h⟩ else 0 := by
  have hint :
      (fun x : ℝ ↦
        ((∑ m : GalerkinMode N,
            u m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
          (∑ n : GalerkinMode N,
            v n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))) *
          Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦
          ∑ m : GalerkinMode N, ∑ n : GalerkinMode N,
            (u m * v n) * Complex.exp
              (Complex.I * ((m.1 + n.1 - k.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
    ext x
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp :
        Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) *
            Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) =
          Complex.exp
            (Complex.I * ((m.1 + n.1 - k.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      u m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) *
          (v n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
          Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))
          = (u m * v n) *
              (Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) *
                Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) *
                Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) := by ring
      _ = (u m * v n) * Complex.exp
            (Complex.I * ((m.1 + n.1 - k.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
          rw [hexp]
  rw [hint]
  have hint_m :
      ∀ m ∈ (Finset.univ : Finset (GalerkinMode N)),
        IntervalIntegrable
          (fun x : ℝ ↦
            ∑ n : GalerkinMode N,
              (u m * v n) * Complex.exp
                (Complex.I * ((m.1 + n.1 - k.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))
          MeasureTheory.volume 0 L := fun m _ ↦
    (continuous_fourierSum L N (fun n ↦ u m * v n) (fun n ↦ m.1 + n.1 - k.1)).intervalIntegrable
      0 L
  rw [intervalIntegral.integral_finsetSum hint_m]
  have hinner :
      (∑ m : GalerkinMode N,
        ∫ x in (0 : ℝ)..L,
          ∑ n : GalerkinMode N,
            (u m * v n) * Complex.exp
              (Complex.I * ((m.1 + n.1 - k.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) =
        (L : ℂ) * ∑ m : GalerkinMode N, ∑ n : GalerkinMode N,
          if m.1 + n.1 - k.1 = 0 then u m * v n else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hint_n :
        ∀ n ∈ (Finset.univ : Finset (GalerkinMode N)),
          IntervalIntegrable
            (fun x : ℝ ↦
              (u m * v n) * Complex.exp
                (Complex.I * ((m.1 + n.1 - k.1 : ℤ) : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))
            MeasureTheory.volume 0 L := fun n _ ↦
      (continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 L
    rw [intervalIntegral.integral_finsetSum hint_n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_fourierMode]
    by_cases hmnk : m.1 + n.1 - k.1 = 0
    · simp only [hmnk, ↓reduceIte, mul_comm]
    · simp only [hmnk, ↓reduceIte, mul_zero]
  rw [hinner, ← sum_galerkin_eq_sum_pair N k (fun m n ↦ u m * v n)]

private lemma galerkinEval_second_add_fourth_deriv (L : ℝ) (N : ℕ) (f : GalerkinState N)
    (x : ℝ) :
    iteratedDeriv 2 (galerkinEval L N f) x + iteratedDeriv 4 (galerkinEval L N f) x =
      ∑ k : GalerkinMode N,
        (-((k.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
            (k.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * f k) *
          Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
  rw [iteratedDeriv_galerkinEval, iteratedDeriv_galerkinEval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [hi2]
      _ = 1 := by ring
  calc
    f k * (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ)) ^ 2 *
          Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) +
        f k * (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ)) ^ 4 *
          Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))
        = (f k * (Complex.I ^ 2 * (k.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2) +
            f k * (Complex.I ^ 4 * (k.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4)) *
            Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by ring
    _ = (-((k.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
            (k.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * f k) *
          Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
        rw [hi2, hi4]
        ring

private lemma integral_fourier_sub_bilinear (L : ℝ) (N : ℕ) (k : GalerkinMode N)
    (c u v : GalerkinMode N → ℂ) :
    ∫ x in (0 : ℝ)..L,
      ((∑ m : GalerkinMode N,
          c m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) -
        (∑ m : GalerkinMode N,
            u m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
          (∑ n : GalerkinMode N,
            v n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))) *
        Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) =
      (L : ℂ) * (c k - ∑ m : GalerkinMode N,
        if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
          u m * v ⟨k.1 - m.1, h⟩ else 0) := by
  have hsub :
      (fun x : ℝ ↦
        ((∑ m : GalerkinMode N,
            c m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) -
          (∑ m : GalerkinMode N,
              u m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
            (∑ n : GalerkinMode N,
              v n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))) *
          Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦
          (∑ m : GalerkinMode N,
            c m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
            Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) -
          ((∑ m : GalerkinMode N,
              u m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
            (∑ n : GalerkinMode N,
              v n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))) *
            Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
    ext x
    ring
  have hint1 :
      IntervalIntegrable
        (fun x : ℝ ↦
          (∑ m : GalerkinMode N,
            c m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
            Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))
        MeasureTheory.volume 0 L :=
    ((continuous_fourierSum L N c (fun m ↦ m.1)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 L
  have hint2 :
      IntervalIntegrable
        (fun x : ℝ ↦
          ((∑ m : GalerkinMode N,
              u m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
            (∑ n : GalerkinMode N,
              v n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))) *
            Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))
        MeasureTheory.volume 0 L :=
    (((continuous_fourierSum L N u (fun m ↦ m.1)).mul
      (continuous_fourierSum L N v (fun n ↦ n.1))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 L
  rw [hsub, intervalIntegral.integral_sub hint1 hint2, integral_fourier_linear,
    integral_fourier_bilinear, mul_sub]

/-- Exact Fourier projection theorem: for `0 < L`, projecting `ksComplexEval (galerkinEval L N a)`
onto the `k`-th Fourier mode yields `galerkinRHS L N a k`. -/
theorem galerkinProjection_ksComplexEval (L : ℝ) (hL : 0 < L) (N : ℕ)
    (a : GalerkinState N) (k : GalerkinMode N) :
    (L : ℂ)⁻¹ * ∫ x in (0 : ℝ)..L,
      ksComplexEval (galerkinEval L N a) x *
        Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) =
      galerkinRHS L N a k := by
  let c : GalerkinMode N → ℂ := fun m ↦
    ((m.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 - (m.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * a m
  let v : GalerkinMode N → ℂ := fun n ↦
    (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ)) * a n
  have hks :
      (fun x : ℝ ↦
        ksComplexEval (galerkinEval L N a) x *
          Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦
          ((∑ m : GalerkinMode N,
              c m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) -
            (∑ m : GalerkinMode N,
                a m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
              (∑ n : GalerkinMode N,
                v n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))) *
            Complex.exp (-Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
    ext x
    rw [ksComplexEval_def]
    have hlin :
        -(iteratedDeriv 2 (galerkinEval L N a) x) - iteratedDeriv 4 (galerkinEval L N a) x =
          ∑ m : GalerkinMode N,
            c m * Complex.exp (Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
      have hsum := galerkinEval_second_add_fourth_deriv L N a x
      rw [show -(iteratedDeriv 2 (galerkinEval L N a) x) - iteratedDeriv 4 (galerkinEval L N a) x =
        -(iteratedDeriv 2 (galerkinEval L N a) x + iteratedDeriv 4 (galerkinEval L N a) x) by ring,
        hsum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [c]
      ring
    have hderiv :
        deriv (galerkinEval L N a) x =
          ∑ n : GalerkinMode N,
            v n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
      rw [deriv_galerkinEval]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [v]
      ring
    rw [hlin, hderiv, galerkinEval_def]
  rw [hks, integral_fourier_sub_bilinear]
  have hnl_sum :
      (∑ m : GalerkinMode N,
        if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then a m * v ⟨k.1 - m.1, h⟩ else 0) =
        (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) / 2) *
          ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              a m * a ⟨k.1 - m.1, h⟩ else 0 := by
    have hfac :
        (∑ m : GalerkinMode N,
          if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then a m * v ⟨k.1 - m.1, h⟩ else 0) =
          (Complex.I * (waveNumber L : ℂ)) *
            ∑ m : GalerkinMode N,
              if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
                ((k.1 - m.1 : ℤ) : ℂ) * (a m * a ⟨k.1 - m.1, h⟩) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
      · simp only [h.1, h.2, and_self, ↓reduceDIte]
        dsimp [v]
        push_cast
        ring
      · simp only [h, ↓reduceDIte, mul_zero]
    rw [hfac, sum_galerkin_conv_symm]
    ring
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [hnl_sum, ← mul_assoc, inv_mul_cancel₀ hLC, one_mul, galerkinRHS_def]

/-! ### Reality Condition and Mean-Zero Conservation -/

/-- Reality condition on truncated Fourier coefficients: `a_{-k} = conj(a_k)` for all modes. -/
def IsRealModes {N : ℕ} (a : GalerkinState N) : Prop :=
  ∀ k : GalerkinMode N, a (-k) = starRingEnd ℂ (a k)

/-- Definitional unfolding lemma for `IsRealModes`. -/
theorem isRealModes_def {N : ℕ} (a : GalerkinState N) :
    IsRealModes a ↔ ∀ k : GalerkinMode N, a (-k) = starRingEnd ℂ (a k) := Iff.rfl

/-- Characterization lemma for `IsRealModes`. -/
@[simp]
theorem isRealModes_iff {N : ℕ} (a : GalerkinState N) :
    IsRealModes a ↔ ∀ k : GalerkinMode N, a (-k) = starRingEnd ℂ (a k) := Iff.rfl

/-- Zero state satisfies `IsRealModes`. -/
theorem isRealModes_zero (N : ℕ) : IsRealModes (0 : GalerkinState N) := by
  intro k
  simp

/-- Sums of real-mode states satisfy `IsRealModes`. -/
theorem isRealModes_add {N : ℕ} {a b : GalerkinState N}
    (ha : IsRealModes a) (hb : IsRealModes b) : IsRealModes (a + b) := by
  intro k
  simp [ha k, hb k]

/-- Negations of real-mode states satisfy `IsRealModes`. -/
theorem isRealModes_neg {N : ℕ} {a : GalerkinState N} (ha : IsRealModes a) :
    IsRealModes (-a) := by
  intro k
  simp [ha k]

/-- Differences of real-mode states satisfy `IsRealModes`. -/
theorem isRealModes_sub {N : ℕ} {a b : GalerkinState N}
    (ha : IsRealModes a) (hb : IsRealModes b) : IsRealModes (a - b) := by
  intro k
  simp [ha k, hb k]

/-- The zero-frequency mode of a real-mode state has zero imaginary part. -/
theorem isRealModes_zero_mode_im {N : ℕ} {a : GalerkinState N} (ha : IsRealModes a) :
    (a 0).im = 0 := by
  have h0 := ha 0
  rw [galerkinMode_neg_zero] at h0
  exact Complex.conj_eq_iff_im.mp h0.symm

/-- If `a` satisfies `IsRealModes`, its spatial Fourier reconstruction `galerkinEval L N a x`
is real-valued at every `x : ℝ`. -/
theorem galerkinEval_im_eq_zero_of_isRealModes (L : ℝ) (N : ℕ)
    {a : GalerkinState N} (ha : IsRealModes a) (x : ℝ) :
    (galerkinEval L N a x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [galerkinEval_def, map_sum]
  have hconj :
      (∑ k : GalerkinMode N,
        starRingEnd ℂ
          (a k * Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))) =
        ∑ k : GalerkinMode N,
          a (-k) * Complex.exp (Complex.I * ((-k).1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, ← ha k, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, galerkinMode_val_neg,
      Int.cast_neg]
    ring
  rw [hconj]
  exact Fintype.sum_equiv (Equiv.neg (GalerkinMode N)) _ _ (fun _ ↦ rfl)

/-- The Galerkin KS vector field `galerkinRHS` preserves the reality subspace `IsRealModes`. -/
theorem isRealModes_galerkinRHS (L : ℝ) (N : ℕ) {a : GalerkinState N} (ha : IsRealModes a) :
    IsRealModes (galerkinRHS L N a) := by
  intro k
  rw [galerkinRHS_def, galerkinRHS_def]
  have hq : starRingEnd ℂ (waveNumber L : ℂ) = (waveNumber L : ℂ) := Complex.conj_ofReal _
  have hlin :
      (((-k).1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
          ((-k).1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * a (-k) =
        starRingEnd ℂ
          (((k.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
              (k.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * a k) := by
    simp only [galerkinMode_val_neg, Int.cast_neg, map_mul, map_sub, map_pow, map_intCast, hq,
      ha k]
    ring
  have hsum :
      (∑ m : GalerkinMode N,
        if h : -(N : ℤ) ≤ (-k).1 - m.1 ∧ (-k).1 - m.1 ≤ N then
          a m * a ⟨(-k).1 - m.1, h⟩ else 0) =
        starRingEnd ℂ
          (∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              a m * a ⟨k.1 - m.1, h⟩ else 0) := by
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg (GalerkinMode N)) _ _ fun m ↦ ?_
    simp only [Equiv.neg_apply, galerkinMode_val_neg]
    by_cases h1 : -(N : ℤ) ≤ -k.1 - m.1 ∧ -k.1 - m.1 ≤ N
    · have h2 : -(N : ℤ) ≤ k.1 - -m.1 ∧ k.1 - -m.1 ≤ N := by omega
      simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceDIte]
      have heq : (⟨-k.1 - m.1, h1⟩ : GalerkinMode N) = -⟨k.1 - -m.1, h2⟩ := by
        ext
        simp only [galerkinMode_val_neg]
        omega
      have hnegm : starRingEnd ℂ (a (-m)) = a m := by
        rw [ha m, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hnegk : starRingEnd ℂ (a ⟨k.1 - -m.1, h2⟩) = a ⟨-k.1 - m.1, h1⟩ := by
        rw [← ha ⟨k.1 - -m.1, h2⟩, ← heq]
      rw [map_mul, hnegm, hnegk]
    · have h2 : ¬(-(N : ℤ) ≤ k.1 - -m.1 ∧ k.1 - -m.1 ≤ N) := by omega
      simp only [h1, h2, ↓reduceDIte, map_zero]
  have hpref :
      Complex.I * ((-k).1 : ℂ) * (waveNumber L : ℂ) / 2 =
        starRingEnd ℂ (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) / 2) := by
    simp only [galerkinMode_val_neg, Int.cast_neg, map_div₀, map_mul, Complex.conj_I,
      map_intCast, hq, map_ofNat]
    ring
  conv_rhs =>
    rw [map_sub]
    rhs
    rw [map_mul]
  conv_lhs => rw [hlin, hsum, hpref]

/-- Mean-zero conservation: the `k = 0` component of `galerkinRHS L N a` vanishes identically. -/
@[simp]
theorem galerkinRHS_zero_mode (L : ℝ) (N : ℕ) (a : GalerkinState N) :
    galerkinRHS L N a 0 = 0 := by
  simp [galerkinRHS_def]

/-! ### Linearized Jacobian and Conjugate-Transpose Adjoint Operator -/

/-- Linearized Jacobian `J(a) = D(galerkinRHS)(a)` as a continuous `ℂ`-linear operator on
`GalerkinState N`. -/
def galerkinJacobian (L : ℝ) (N : ℕ) (a : GalerkinState N) :
    GalerkinState N →L[ℂ] GalerkinState N :=
  ContinuousLinearMap.pi fun k : GalerkinMode N ↦
    let q : ℂ := (waveNumber L : ℂ)
    let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : GalerkinMode N ↦ ℂ)
    (((k.1 : ℂ) ^ 2 * q ^ 2 - (k.1 : ℂ) ^ 4 * q ^ 4) • proj k) -
      (Complex.I * (k.1 : ℂ) * q) •
        ∑ m : GalerkinMode N,
          if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
            a ⟨k.1 - m.1, h⟩ • proj m
          else 0

/-- Explicit coordinate formula for `galerkinJacobian L N a v k`. -/
@[simp, grind =]
theorem galerkinJacobian_apply (L : ℝ) (N : ℕ) (a v : GalerkinState N) (k : GalerkinMode N) :
    galerkinJacobian L N a v k =
      ((k.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
          (k.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * v k -
        Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) *
          ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              a ⟨k.1 - m.1, h⟩ * v m else 0 := by
  simp only [galerkinJacobian, ContinuousLinearMap.pi_apply, sub_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
  · simp only [h.1, h.2, and_self, ↓reduceDIte, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
  · simp only [h, ↓reduceDIte, zero_apply]

/-- Exact Fr\'echet differentiability of `galerkinRHS L N` with derivative `galerkinJacobian`. -/
theorem hasFDerivAt_galerkinRHS (L : ℝ) (N : ℕ) (a : GalerkinState N) :
    HasFDerivAt (galerkinRHS L N) (galerkinJacobian L N a) a := by
  refine hasFDerivAt_pi'' fun k ↦ ?_
  simp_rw [galerkinRHS_def]
  let q : ℂ := (waveNumber L : ℂ)
  let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : GalerkinMode N ↦ ℂ)
  have hlin :
      HasFDerivAt
        (fun b : GalerkinState N ↦
          ((k.1 : ℂ) ^ 2 * q ^ 2 - (k.1 : ℂ) ^ 4 * q ^ 4) * b k)
        (((k.1 : ℂ) ^ 2 * q ^ 2 - (k.1 : ℂ) ^ 4 * q ^ 4) • proj k) a :=
    (hasFDerivAt_apply k a).const_mul _
  have hterm :
      ∀ m : GalerkinMode N,
        HasFDerivAt
          (fun b : GalerkinState N ↦
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              b m * b ⟨k.1 - m.1, h⟩ else 0)
          (if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
            a m • proj ⟨k.1 - m.1, h⟩ + a ⟨k.1 - m.1, h⟩ • proj m else 0) a := by
    intro m
    by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
    · simp only [h.1, h.2, and_self, ↓reduceDIte]
      exact (hasFDerivAt_apply m a).mul (hasFDerivAt_apply ⟨k.1 - m.1, h⟩ a)
    · simp only [h, ↓reduceDIte]
      exact hasFDerivAt_const 0 a
  have hsum :
      HasFDerivAt
        (fun b : GalerkinState N ↦
          ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              b m * b ⟨k.1 - m.1, h⟩ else 0)
        (∑ m : GalerkinMode N,
          if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
            a m • proj ⟨k.1 - m.1, h⟩ + a ⟨k.1 - m.1, h⟩ • proj m else 0) a := by
    convert HasFDerivAt.sum fun m _ ↦ hterm m using 1
    ext b
    simp
  have hnl :
      HasFDerivAt
        (fun b : GalerkinState N ↦
          (Complex.I * (k.1 : ℂ) * q / 2) *
            ∑ m : GalerkinMode N,
              if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
                b m * b ⟨k.1 - m.1, h⟩ else 0)
        ((Complex.I * (k.1 : ℂ) * q / 2) •
          ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              a m • proj ⟨k.1 - m.1, h⟩ + a ⟨k.1 - m.1, h⟩ • proj m else 0) a :=
    hsum.const_mul _
  convert hlin.sub hnl using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    galerkinJacobian_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul]
  have hsplit :
      (∑ m : GalerkinMode N,
        (if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
          a m • proj ⟨k.1 - m.1, h⟩ + a ⟨k.1 - m.1, h⟩ • proj m else 0) v) =
        (∑ m : GalerkinMode N,
          if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
            a m * v ⟨k.1 - m.1, h⟩ else 0) +
          ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              a ⟨k.1 - m.1, h⟩ * v m else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
    · dsimp only [proj]
      simp only [h.1, h.2, and_self, ↓reduceDIte, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    · simp only [h, ↓reduceDIte, zero_apply, add_zero]
  rw [hsplit, sum_galerkin_conv_swap N k (fun m n ↦ a m * v n)]
  dsimp [q, proj]
  ring

/-- Hermitian conjugate-transpose adjoint `J(a)*` of `galerkinJacobian L N a` with respect to
`galerkinInner`. -/
def galerkinJacobianAdjoint (L : ℝ) (N : ℕ) (a : GalerkinState N) :
    GalerkinState N →L[ℂ] GalerkinState N :=
  ContinuousLinearMap.pi fun m : GalerkinMode N ↦
    let q : ℂ := (waveNumber L : ℂ)
    let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : GalerkinMode N ↦ ℂ)
    (((m.1 : ℂ) ^ 2 * q ^ 2 - (m.1 : ℂ) ^ 4 * q ^ 4) • proj m) +
      (Complex.I * q) •
        ∑ k : GalerkinMode N,
          if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
            ((k.1 : ℂ) * starRingEnd ℂ (a ⟨k.1 - m.1, h⟩)) • proj k
          else 0

/-- Explicit coordinate formula for `galerkinJacobianAdjoint L N a ψ m`. -/
@[simp, grind =]
theorem galerkinJacobianAdjoint_apply (L : ℝ) (N : ℕ) (a ψ : GalerkinState N)
    (m : GalerkinMode N) :
    galerkinJacobianAdjoint L N a ψ m =
      ((m.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
          (m.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * ψ m +
        Complex.I * (waveNumber L : ℂ) *
          ∑ k : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              (k.1 : ℂ) * starRingEnd ℂ (a ⟨k.1 - m.1, h⟩) * ψ k else 0 := by
  simp only [galerkinJacobianAdjoint, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
  · simp only [h.1, h.2, and_self, ↓reduceDIte, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, mul_assoc]
  · simp only [h, ↓reduceDIte, zero_apply]

/-- Un-conjugated transpose `J(a)ᵀ` of `galerkinJacobian L N a`, satisfying the bilinear
pairing identity `∑ k, ψ k * J(a) v k = ∑ m, J(a)ᵀ ψ m * v m` rather than Hermitian
adjointness for `galerkinInner`. -/
def galerkinJacobianTranspose (L : ℝ) (N : ℕ) (a : GalerkinState N) :
    GalerkinState N →L[ℂ] GalerkinState N :=
  ContinuousLinearMap.pi fun m : GalerkinMode N ↦
    let q : ℂ := (waveNumber L : ℂ)
    let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : GalerkinMode N ↦ ℂ)
    (((m.1 : ℂ) ^ 2 * q ^ 2 - (m.1 : ℂ) ^ 4 * q ^ 4) • proj m) -
      (Complex.I * q) •
        ∑ k : GalerkinMode N,
          if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
            ((k.1 : ℂ) * a ⟨k.1 - m.1, h⟩) • proj k
          else 0

/-- Explicit coordinate formula for `galerkinJacobianTranspose L N a ψ m`. -/
@[simp, grind =]
theorem galerkinJacobianTranspose_apply (L : ℝ) (N : ℕ) (a ψ : GalerkinState N)
    (m : GalerkinMode N) :
    galerkinJacobianTranspose L N a ψ m =
      ((m.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
          (m.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * ψ m -
        Complex.I * (waveNumber L : ℂ) *
          ∑ k : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              (k.1 : ℂ) * a ⟨k.1 - m.1, h⟩ * ψ k else 0 := by
  simp only [galerkinJacobianTranspose, ContinuousLinearMap.pi_apply, sub_apply, smul_apply,
    sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
  · simp only [h.1, h.2, and_self, ↓reduceDIte, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, mul_assoc]
  · simp only [h, ↓reduceDIte, zero_apply]

private lemma sum_mul_galerkinJacobian (L : ℝ) (N : ℕ) (a w v : GalerkinState N) :
    (∑ k : GalerkinMode N, w k * galerkinJacobian L N a v k) =
      (∑ k : GalerkinMode N,
        ((k.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
            (k.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * w k * v k) -
        Complex.I * (waveNumber L : ℂ) *
          ∑ k : GalerkinMode N, ∑ m : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              (k.1 : ℂ) * a ⟨k.1 - m.1, h⟩ * w k * v m else 0 := by
  simp_rw [galerkinJacobian_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul :
        w k * (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) *
            ∑ m : GalerkinMode N,
              if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
                a ⟨k.1 - m.1, h⟩ * v m else 0) =
          Complex.I * (waveNumber L : ℂ) *
            ((k.1 : ℂ) * w k * ∑ m : GalerkinMode N,
              if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
                a ⟨k.1 - m.1, h⟩ * v m else 0) := by ring
    rw [hmul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
    · simp only [h.1, h.2, and_self, ↓reduceDIte]; ring
    · simp only [h, ↓reduceDIte, mul_zero]

/-- Bilinear transpose pairing identity for `galerkinJacobianTranspose`. -/
theorem galerkinTranspose_pairing (L : ℝ) (N : ℕ) (a ψ v : GalerkinState N) :
    (∑ k : GalerkinMode N, ψ k * galerkinJacobian L N a v k) =
      ∑ m : GalerkinMode N, galerkinJacobianTranspose L N a ψ m * v m := by
  have hRHS :
      (∑ m : GalerkinMode N, galerkinJacobianTranspose L N a ψ m * v m) =
        (∑ m : GalerkinMode N,
          ((m.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
              (m.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * ψ m * v m) -
          Complex.I * (waveNumber L : ℂ) *
            ∑ m : GalerkinMode N, ∑ k : GalerkinMode N,
              if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
                (k.1 : ℂ) * a ⟨k.1 - m.1, h⟩ * ψ k * v m else 0 := by
    simp_rw [galerkinJacobianTranspose_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc (Complex.I * (waveNumber L : ℂ)), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
    · simp only [h.1, h.2, and_self, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, zero_mul]
  rw [sum_mul_galerkinJacobian, hRHS, Finset.sum_comm]

/-- Exact Hermitian adjointness: `galerkinJacobianAdjoint L N a` is the adjoint of
`galerkinJacobian L N a` with respect to `galerkinInner L`. -/
theorem galerkinInner_jacobian_eq (L : ℝ) (N : ℕ) (a ψ v : GalerkinState N) :
    galerkinInner L ψ (galerkinJacobian L N a v) =
      galerkinInner L (galerkinJacobianAdjoint L N a ψ) v := by
  have hq : starRingEnd ℂ (waveNumber L : ℂ) = (waveNumber L : ℂ) := Complex.conj_ofReal _
  have hRHS :
      galerkinInner L (galerkinJacobianAdjoint L N a ψ) v =
        (L : ℂ) *
          ((∑ m : GalerkinMode N,
              ((m.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
                  (m.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) *
                starRingEnd ℂ (ψ m) * v m) -
            Complex.I * (waveNumber L : ℂ) *
              ∑ m : GalerkinMode N, ∑ k : GalerkinMode N,
                if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
                  (k.1 : ℂ) * a ⟨k.1 - m.1, h⟩ * starRingEnd ℂ (ψ k) * v m else 0) := by
    rw [galerkinInner_def]
    congr 1
    simp only [galerkinJacobianAdjoint_apply, map_add, map_mul, map_sub, map_pow, map_intCast,
      Complex.conj_I, hq, map_sum, add_mul, Finset.sum_add_distrib]
    rw [sub_eq_add_neg]
    congr 1
    rw [← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hneg : -(Complex.I * (waveNumber L : ℂ)) = -Complex.I * (waveNumber L : ℂ) := by ring
    rw [mul_assoc (-Complex.I * (waveNumber L : ℂ)), Finset.sum_mul, hneg]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
    · simp only [h.1, h.2, and_self, ↓reduceDIte, map_mul, map_intCast,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    · simp only [h, ↓reduceDIte, map_zero, zero_mul]
  rw [galerkinInner_def, sum_mul_galerkinJacobian, hRHS, Finset.sum_comm]

/-- The conjugate-transpose adjoint `galerkinJacobianAdjoint` preserves `IsRealModes` whenever
both the base state `a` and the adjoint state `ψ` satisfy `IsRealModes`. -/
theorem isRealModes_galerkinJacobianAdjoint (L : ℝ) (N : ℕ)
    {a ψ : GalerkinState N} (ha : IsRealModes a) (hψ : IsRealModes ψ) :
    IsRealModes (galerkinJacobianAdjoint L N a ψ) := by
  intro m
  rw [galerkinJacobianAdjoint_apply, galerkinJacobianAdjoint_apply]
  have hq : starRingEnd ℂ (waveNumber L : ℂ) = (waveNumber L : ℂ) := Complex.conj_ofReal _
  have hlin :
      (((-m).1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
          ((-m).1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * ψ (-m) =
        starRingEnd ℂ
          (((m.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 -
              (m.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * ψ m) := by
    simp only [galerkinMode_val_neg, Int.cast_neg, map_mul, map_sub, map_pow, map_intCast, hq,
      hψ m]
    ring
  have hsum :
      (∑ k : GalerkinMode N,
        if h : -(N : ℤ) ≤ k.1 - (-m).1 ∧ k.1 - (-m).1 ≤ N then
          (k.1 : ℂ) * starRingEnd ℂ (a ⟨k.1 - (-m).1, h⟩) * ψ k else 0) =
        -(starRingEnd ℂ
          (∑ k : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              (k.1 : ℂ) * starRingEnd ℂ (a ⟨k.1 - m.1, h⟩) * ψ k else 0)) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (GalerkinMode N)) _ _ fun k ↦ ?_
    simp only [Equiv.neg_apply, galerkinMode_val_neg]
    by_cases h1 : -(N : ℤ) ≤ k.1 - -m.1 ∧ k.1 - -m.1 ≤ N
    · have h2 : -(N : ℤ) ≤ -k.1 - m.1 ∧ -k.1 - m.1 ≤ N := by omega
      simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceDIte]
      have heq : (⟨k.1 - -m.1, h1⟩ : GalerkinMode N) = -⟨-k.1 - m.1, h2⟩ := by
        ext; simp only [galerkinMode_val_neg]; omega
      have hnegk : starRingEnd ℂ (ψ (-k)) = ψ k := by
        rw [hψ k, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [heq, ha ⟨-k.1 - m.1, h2⟩, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp only [Int.cast_neg, map_neg, map_mul, map_intCast, RingHomCompTriple.comp_apply,
        RingHom.id_apply, hnegk]
      ring
    · have h2 : ¬(-(N : ℤ) ≤ -k.1 - m.1 ∧ -k.1 - m.1 ≤ N) := by omega
      simp only [h1, h2, ↓reduceDIte, map_zero, neg_zero]
  have hpref :
      Complex.I * (waveNumber L : ℂ) = -starRingEnd ℂ (Complex.I * (waveNumber L : ℂ)) := by
    simp only [map_mul, Complex.conj_I, hq]; ring
  conv_rhs =>
    rw [map_add]
    rhs
    rw [map_mul]
  conv_lhs => rw [hlin, hsum, hpref]
  ring

/-- Complexified adjoint KS differential operator `ψ'' + ψ'''' - u * ψ'`. -/
def ksAdjointComplexEval (u ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  iteratedDeriv 2 ψ x + iteratedDeriv 4 ψ x - u x * deriv ψ x

/-- Definitional unfolding lemma for `ksAdjointComplexEval`. -/
theorem ksAdjointComplexEval_def (u ψ : ℝ → ℂ) (x : ℝ) :
    ksAdjointComplexEval u ψ x = iteratedDeriv 2 ψ x + iteratedDeriv 4 ψ x - u x * deriv ψ x :=
  rfl

/-- Exact PDE projection identity for the adjoint: when `a` satisfies `IsRealModes`, the `m`-th
Fourier mode of `ψ'' + ψ'''' - (galerkinEval L N a) * ψ'` equals
`(-galerkinJacobianAdjoint L N a ψ) m`. -/
theorem galerkinAdjoint_eq_pde_projection (L : ℝ) (hL : 0 < L) (N : ℕ)
    {a : GalerkinState N} (ha : IsRealModes a) (ψ : GalerkinState N) (m : GalerkinMode N) :
    (L : ℂ)⁻¹ * ∫ x in (0 : ℝ)..L,
      ksAdjointComplexEval (galerkinEval L N a) (galerkinEval L N ψ) x *
        Complex.exp (-Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) =
      (-galerkinJacobianAdjoint L N a ψ) m := by
  let c : GalerkinMode N → ℂ := fun k ↦
    -((k.1 : ℂ) ^ 2 * (waveNumber L : ℂ) ^ 2 - (k.1 : ℂ) ^ 4 * (waveNumber L : ℂ) ^ 4) * ψ k
  let v : GalerkinMode N → ℂ := fun k ↦
    (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ)) * ψ k
  have hks :
      (fun x : ℝ ↦
        ksAdjointComplexEval (galerkinEval L N a) (galerkinEval L N ψ) x *
          Complex.exp (-Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦
          ((∑ k : GalerkinMode N,
              c k * Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) -
            (∑ n : GalerkinMode N,
                a n * Complex.exp (Complex.I * (n.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ))) *
              (∑ k : GalerkinMode N,
                v k * Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)))) *
            Complex.exp (-Complex.I * (m.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
    ext x
    rw [ksAdjointComplexEval_def, galerkinEval_second_add_fourth_deriv L N ψ x, galerkinEval_def]
    have hderiv :
        deriv (galerkinEval L N ψ) x =
          ∑ k : GalerkinMode N,
            v k * Complex.exp (Complex.I * (k.1 : ℂ) * (waveNumber L : ℂ) * (x : ℂ)) := by
      rw [deriv_galerkinEval]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [v]
      ring
    rw [hderiv]
  rw [hks, integral_fourier_sub_bilinear]
  have hnl_sum :
      (∑ n : GalerkinMode N,
        if h : -(N : ℤ) ≤ m.1 - n.1 ∧ m.1 - n.1 ≤ N then a n * v ⟨m.1 - n.1, h⟩ else 0) =
        (Complex.I * (waveNumber L : ℂ)) *
          ∑ k : GalerkinMode N,
            if h : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N then
              (k.1 : ℂ) * starRingEnd ℂ (a ⟨k.1 - m.1, h⟩) * ψ k else 0 := by
    rw [sum_galerkin_conv_swap N m (fun n k ↦ a n * v k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : -(N : ℤ) ≤ k.1 - m.1 ∧ k.1 - m.1 ≤ N
    · have hm : -(N : ℤ) ≤ m.1 - k.1 ∧ m.1 - k.1 ≤ N := by omega
      simp only [hm.1, hm.2, hk.1, hk.2, and_self, ↓reduceDIte]
      have heq : (⟨m.1 - k.1, hm⟩ : GalerkinMode N) = -⟨k.1 - m.1, hk⟩ := by
        ext
        simp only [galerkinMode_val_neg]
        omega
      rw [heq, ha ⟨k.1 - m.1, hk⟩]
      dsimp [v]
      ring
    · have hm : ¬(-(N : ℤ) ≤ m.1 - k.1 ∧ m.1 - k.1 ≤ N) := by omega
      simp only [hm, hk, ↓reduceDIte, mul_zero]
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [hnl_sum, ← mul_assoc, inv_mul_cancel₀ hLC, one_mul, Pi.neg_apply,
    galerkinJacobianAdjoint_apply]
  dsimp [c]
  ring

/-- Pointwise time-derivative cancellation: if `v` and `ψ` satisfy the linearized and
conjugate-transpose adjoint ODEs at `t`, then `galerkinInner L (ψ ·) (v ·)` has derivative `0`
at `t`. -/
theorem hasDerivAt_galerkinInner_of_adjoint {L : ℝ} {N : ℕ}
    {a_h v ψ : ℝ → GalerkinState N} {t : ℝ}
    (hv : HasDerivAt v (galerkinJacobian L N (a_h t) (v t)) t)
    (hψ : HasDerivAt ψ (-galerkinJacobianAdjoint L N (a_h t) (ψ t)) t) :
    HasDerivAt (fun s : ℝ ↦ galerkinInner L (ψ s) (v s)) 0 t := by
  have hv_k :
      ∀ k : GalerkinMode N,
        HasDerivAt (fun s : ℝ ↦ v s k) (galerkinJacobian L N (a_h t) (v t) k) t := by
    intro k
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GalerkinMode N ↦ ℂ)
      k).hasFDerivAt.comp_hasDerivAt t hv
  have hψ_k :
      ∀ k : GalerkinMode N,
        HasDerivAt (fun s : ℝ ↦ ψ s k)
          ((-galerkinJacobianAdjoint L N (a_h t) (ψ t)) k) t := by
    intro k
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GalerkinMode N ↦ ℂ)
      k).hasFDerivAt.comp_hasDerivAt t hψ
  have hterm :
      ∀ k : GalerkinMode N,
        HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (ψ s k) * v s k)
          (starRingEnd ℂ ((-galerkinJacobianAdjoint L N (a_h t) (ψ t)) k) * v t k +
            starRingEnd ℂ (ψ t k) * galerkinJacobian L N (a_h t) (v t) k) t := by
    intro k
    have hstar :
        HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (ψ s k))
          (starRingEnd ℂ ((-galerkinJacobianAdjoint L N (a_h t) (ψ t)) k)) t :=
      (hψ_k k).star
    exact hstar.mul (hv_k k)
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ k : GalerkinMode N, starRingEnd ℂ (ψ s k) * v s k)
        (∑ k : GalerkinMode N,
          (starRingEnd ℂ ((-galerkinJacobianAdjoint L N (a_h t) (ψ t)) k) * v t k +
            starRingEnd ℂ (ψ t k) * galerkinJacobian L N (a_h t) (v t) k)) t := by
    convert HasDerivAt.sum fun k _ ↦ hterm k using 1
    ext s
    simp
  have hinner := hsum.const_mul (L : ℂ)
  have hzero :
      (L : ℂ) *
          ∑ k : GalerkinMode N,
            (starRingEnd ℂ ((-galerkinJacobianAdjoint L N (a_h t) (ψ t)) k) * v t k +
              starRingEnd ℂ (ψ t k) * galerkinJacobian L N (a_h t) (v t) k) = 0 := by
    rw [Finset.sum_add_distrib, mul_add, ← galerkinInner_def, ← galerkinInner_def,
      galerkinInner_neg_left, galerkinInner_jacobian_eq, neg_add_cancel]
  rw [hzero] at hinner
  simpa only [galerkinInner_def] using hinner

/-- Conservation of the pairing `galerkinInner L (ψ t) (v t)` along global solutions of the
linearized and conjugate-transpose adjoint Galerkin ODEs. -/
theorem galerkinInner_const_of_adjoint {L : ℝ} {N : ℕ}
    {a_h v ψ : ℝ → GalerkinState N}
    (hv : ∀ t : ℝ, HasDerivAt v (galerkinJacobian L N (a_h t) (v t)) t)
    (hψ : ∀ t : ℝ, HasDerivAt ψ (-galerkinJacobianAdjoint L N (a_h t) (ψ t)) t)
    (t : ℝ) :
    galerkinInner L (ψ t) (v t) = galerkinInner L (ψ 0) (v 0) := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ galerkinInner L (ψ s) (v s)) :=
    fun s ↦ (hasDerivAt_galerkinInner_of_adjoint (hv s) (hψ s)).differentiableAt
  have hderiv : ∀ s : ℝ, deriv (fun u : ℝ ↦ galerkinInner L (ψ u) (v u)) s = 0 :=
    fun s ↦ (hasDerivAt_galerkinInner_of_adjoint (hv s) (hψ s)).deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

end

end

end Papers.arxiv_2604_13099
