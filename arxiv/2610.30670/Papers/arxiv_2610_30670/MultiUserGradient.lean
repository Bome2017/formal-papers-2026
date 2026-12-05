module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30670.MultiUserZFAndSearch
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.Matrix.Wirtinger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Closed-Form ZF Rate Gradient (Appendix B)

Formalizes Appendix B of the two-timescale pinching-antenna system (PASS) paper under standard
Lean axioms, building on `MultiUserZFAndSearch`:

- `Robj`, `dPhaseResp`, `dStackedPhaseVec`, `dChannelMatrix`, `dZfGram`, and block-matrix
  identity `dZfGram_apply_eq_block` (Eqs. 59--61).
- Real Fréchet derivatives `hasFDerivAt_channelMatrix`, `hasFDerivAt_zfGram`,
  `hasFDerivAt_zfRate_channelMatrix`, and `hasFDerivAt_Robj` via
  `PaperLib.Analysis.Matrix.Wirtinger`, yielding `hasDerivAt_zfRate_coord` and
  `hasFDerivAt_zfRate_euclidean` (Eqs. 57--58).
- `exists_conjTranspose_erratum_counterexample`: non-degenerate 2-PA, 2-user multi-path PASS
  witness satisfying `IsLoSConsistent` and `2 ≤ L_{k,n}` showing Eq. (58)'s `(Z^*)⁻¹` differs
  from the true inverse `Z⁻¹`.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Appendix B (`\label{appendixB}`), Eqs. (57)--(61).

## Formalization notes

In Appendix B, Eq. (58) uses the entrywise conjugate inverse `(Z(x)^*)⁻¹` in place of the true
inverse `Z(x)⁻¹` in `tr(Z(x)⁻¹ (∂Z(x)/∂x_n) Z(x)⁻¹)`. Since `Z(x) = H(x)^H H(x)` is complex
Hermitian rather than real symmetric, `tr((Z^*)⁻¹ dZ (Z^*)⁻¹) ≠ tr(Z⁻¹ dZ Z⁻¹)` in general
(`exists_conjTranspose_erratum_counterexample`). The repaired Eq. (58) is `zfRatePartial`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Closed-Form Gradient `\nabla_x R(x)` (Appendix B, Eqs. 57--61) -/

/-- Instantaneous ZF achievable rate `R(x)` as a function of PA positions `x : Fin N → ℝ`. -/
def Robj {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (P σsq : ℝ) (x : Fin N → ℝ) : ℝ :=
  zfRate P σsq (channelMatrix p r x₀ x)

/-- Definitional unfolding of `Robj`. -/
theorem Robj_def {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (P σsq : ℝ) (x : Fin N → ℝ) :
    Robj p r x₀ P σsq x = zfRate P σsq (channelMatrix p r x₀ x) := by rw [Robj]

/-- Derivative `d/dx_n [g_n(x_n) (f_{k,n}(x_n))_l]` from Eq. (61). -/
def dPhaseResp {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) (l : Fin (p.numPaths k n)) : ℂ :=
  Complex.I *
    ((2 * Real.pi * (Real.cos (r.aod k n l) / p.wavelength + 1 / p.waveguideWavelength) : ℝ) :
      ℂ) *
    waveguideResp p n xn * phaseVec p r x₀ k n xn l

/-- Definitional unfolding of `dPhaseResp`. -/
theorem dPhaseResp_def {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) (l : Fin (p.numPaths k n)) :
    dPhaseResp p r x₀ k n xn l =
      Complex.I *
        ((2 * Real.pi *
          (Real.cos (r.aod k n l) / p.wavelength + 1 / p.waveguideWavelength) : ℝ) : ℂ) *
        waveguideResp p n xn * phaseVec p r x₀ k n xn l := by rw [dPhaseResp]

/-- Derivative of the in-waveguide response `x_n ↦ g_n(x_n)`. -/
theorem hasDerivAt_waveguideResp {N K : ℕ} (p : ChannelParams N K) (n : Fin N) (xn : ℝ) :
    HasDerivAt (fun t ↦ waveguideResp p n t)
      (Complex.I * ((2 * Real.pi / p.waveguideWavelength : ℝ) : ℂ) * waveguideResp p n xn)
      xn := by
  rw [show (fun t ↦ waveguideResp p n t) = fun t ↦ (p.powerScale n : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi / p.waveguideWavelength * t : ℝ) : ℂ)) from
    funext fun t ↦ waveguideResp_def p n t]
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi / p.waveguideWavelength * t)
      (2 * Real.pi / p.waveguideWavelength) xn := by
    simpa using (hasDerivAt_id xn).const_mul (2 * Real.pi / p.waveguideWavelength)
  have harg : HasDerivAt
      (fun t : ℝ ↦ Complex.I * ((2 * Real.pi / p.waveguideWavelength * t : ℝ) : ℂ))
      (Complex.I * ((2 * Real.pi / p.waveguideWavelength : ℝ) : ℂ)) xn := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, smul_eq_mul, mul_one] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt xn hlin).const_mul Complex.I
  refine (harg.cexp.const_mul (p.powerScale n : ℂ)).congr_deriv ?_
  rw [waveguideResp_def]; ring

/-- Derivative of a component of the free-space phase vector `x_n ↦ (f_{k,n}(x_n))_l`. -/
theorem hasDerivAt_phaseVec {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) (l : Fin (p.numPaths k n)) :
    HasDerivAt (fun t ↦ phaseVec p r x₀ k n t l)
      (Complex.I * ((2 * Real.pi * Real.cos (r.aod k n l) / p.wavelength : ℝ) : ℂ) *
        phaseVec p r x₀ k n xn l) xn := by
  rw [show (fun t ↦ phaseVec p r x₀ k n t l) = fun t ↦ Complex.exp (Complex.I *
      ((2 * Real.pi / p.wavelength * (t - x₀ n) * Real.cos (r.aod k n l) : ℝ) : ℂ)) from
    funext fun t ↦ phaseVec_apply p r x₀ k n t l]
  have hlin : HasDerivAt
      (fun t : ℝ ↦ 2 * Real.pi / p.wavelength * (t - x₀ n) * Real.cos (r.aod k n l))
      (2 * Real.pi * Real.cos (r.aod k n l) / p.wavelength) xn :=
    ((((hasDerivAt_id xn).sub_const (x₀ n)).const_mul _).mul_const _).congr_deriv (by ring)
  have harg : HasDerivAt
      (fun t : ℝ ↦ Complex.I *
        ((2 * Real.pi / p.wavelength * (t - x₀ n) * Real.cos (r.aod k n l) : ℝ) : ℂ))
      (Complex.I * ((2 * Real.pi * Real.cos (r.aod k n l) / p.wavelength : ℝ) : ℂ)) xn := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, smul_eq_mul, mul_one] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt xn hlin).const_mul Complex.I
  refine harg.cexp.congr_deriv ?_
  rw [phaseVec_apply]; ring

/-- Componentwise derivative of `g_n(x_n) f_{k,n}(x_n)` from Eq. (61). -/
theorem hasDerivAt_waveguideResp_mul_phaseVec {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ)
    (l : Fin (p.numPaths k n)) :
    HasDerivAt (fun t ↦ waveguideResp p n t * phaseVec p r x₀ k n t l)
      (dPhaseResp p r x₀ k n xn l) xn := by
  refine ((hasDerivAt_waveguideResp p n xn).mul
    (hasDerivAt_phaseVec p r x₀ k n xn l)).congr_deriv ?_
  rw [dPhaseResp_def]; push_cast; ring

/-- Partial derivative `∂f_k(x)/∂x_n` of the stacked phase vector from Eq. (60). -/
def dStackedPhaseVec {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    (m : Fin N) × Fin (p.numPaths k m) → ℂ :=
  fun ⟨m, l⟩ ↦ if h : m = n then dPhaseResp p r x₀ k n (x n) (h ▸ l) else 0

@[simp]
theorem dStackedPhaseVec_apply_same {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (k : Fin K) (n : Fin N)
    (l : Fin (p.numPaths k n)) :
    dStackedPhaseVec p r x₀ x k n ⟨n, l⟩ = dPhaseResp p r x₀ k n (x n) l := by
  rw [dStackedPhaseVec]; simp

@[simp]
theorem dStackedPhaseVec_apply_ne {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (k : Fin K) {m n : Fin N}
    (hne : m ≠ n) (l : Fin (p.numPaths k m)) :
    dStackedPhaseVec p r x₀ x k n ⟨m, l⟩ = 0 := by rw [dStackedPhaseVec]; simp [hne]

/-- Coordinatewise derivative of `stackedPhaseVec` with respect to `x_n`. -/
theorem hasDerivAt_stackedPhaseVec_coord {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (k : Fin K) (n : Fin N)
    (idx : (m : Fin N) × Fin (p.numPaths k m)) :
    HasDerivAt (fun t ↦ stackedPhaseVec p r x₀ (Function.update x n t) k idx)
      (dStackedPhaseVec p r x₀ x k n idx) (x n) := by
  rcases idx with ⟨m, l⟩
  by_cases h : m = n
  · subst h
    rw [show (fun t ↦ stackedPhaseVec p r x₀ (Function.update x m t) k ⟨m, l⟩) =
        fun t ↦ waveguideResp p m t * phaseVec p r x₀ k m t l from
        funext fun t ↦ by rw [stackedPhaseVec_apply, Function.update_self],
      dStackedPhaseVec_apply_same]
    exact hasDerivAt_waveguideResp_mul_phaseVec p r x₀ k m (x m) l
  · rw [show (fun t ↦ stackedPhaseVec p r x₀ (Function.update x n t) k ⟨m, l⟩) =
        fun _ ↦ waveguideResp p m (x m) * phaseVec p r x₀ k m (x m) l from
        funext fun t ↦ by rw [stackedPhaseVec_apply, Function.update_of_ne h],
      dStackedPhaseVec_apply_ne p r x₀ x k h l]
    exact hasDerivAt_const _ _

/-- Coordinate partial derivative `∂H(x)/∂x_n` of the channel matrix, supported on row `n`. -/
def dChannelMatrix {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (n : Fin N) : Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun m k ↦
    if m = n then
      ∑ l : Fin (p.numPaths k n), star (r.pathResp k n l) * dPhaseResp p r x₀ k n (x n) l
    else 0

/-- Definitional unfolding of `dChannelMatrix`. -/
theorem dChannelMatrix_def {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (n : Fin N) :
    dChannelMatrix p r x₀ x n = Matrix.of fun m k ↦
      if m = n then
        ∑ l : Fin (p.numPaths k n), star (r.pathResp k n l) * dPhaseResp p r x₀ k n (x n) l
      else 0 := by rw [dChannelMatrix]

@[simp]
theorem dChannelMatrix_apply_same {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    dChannelMatrix p r x₀ x n n k =
      ∑ l : Fin (p.numPaths k n), star (r.pathResp k n l) * dPhaseResp p r x₀ k n (x n) l := by
  rw [dChannelMatrix_def]; simp

@[simp]
theorem dChannelMatrix_apply_of_ne {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) {m n : Fin N} (hne : m ≠ n)
    (k : Fin K) : dChannelMatrix p r x₀ x n m k = 0 := by
  rw [dChannelMatrix_def]; simp [hne]

/-- Column `k` of `dChannelMatrix p r x₀ x n` equals `B_k^H (∂f_k(x)/∂x_n)`. -/
theorem dChannelMatrix_col_eq_conjTranspose_mulVec {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (n : Fin N) (m : Fin N)
    (k : Fin K) :
    ((pathResponseMatrix p r k)ᴴ *ᵥ dStackedPhaseVec p r x₀ x k n) m =
      dChannelMatrix p r x₀ x n m k := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  by_cases hmn : m = n
  · subst hmn
    rw [Finset.sum_eq_single m (fun m' _ hm' ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [Matrix.conjTranspose_apply, pathResponseMatrix_apply, hm'])
      (fun hm ↦ (hm (Finset.mem_univ m)).elim)]
    simp [Matrix.conjTranspose_apply, pathResponseMatrix_apply]
  · rw [dChannelMatrix_apply_of_ne p r x₀ x hmn k]
    refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hm'n : m' = n
    · subst hm'n; simp [Matrix.conjTranspose_apply, pathResponseMatrix_apply, Ne.symm hmn]
    · rw [dStackedPhaseVec_apply_ne p r x₀ x k hm'n l, mul_zero]

/-- Continuous `ℝ`-linear map representing the Fréchet differential `DH(x)` of `channelMatrix`. -/
def dChannelMatrixCLM {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin K) ℂ :=
  ∑ n : Fin N,
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n).smulRight
      (dChannelMatrix p r x₀ x n)

/-- Definitional unfolding of `dChannelMatrixCLM`. -/
theorem dChannelMatrixCLM_def {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) :
    dChannelMatrixCLM p r x₀ x = ∑ n : Fin N,
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n).smulRight
        (dChannelMatrix p r x₀ x n) := by rw [dChannelMatrixCLM]

@[simp]
theorem dChannelMatrixCLM_apply {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x h : Fin N → ℝ) :
    dChannelMatrixCLM p r x₀ x h = ∑ n : Fin N, h n • dChannelMatrix p r x₀ x n := by
  rw [dChannelMatrixCLM_def]; simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

theorem dChannelMatrixCLM_single {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (n : Fin N) :
    dChannelMatrixCLM p r x₀ x (Pi.single n 1) = dChannelMatrix p r x₀ x n := by
  rw [dChannelMatrixCLM_apply, Finset.sum_eq_single n
    (fun _ _ hm ↦ by simp [Pi.single_eq_of_ne hm]) (fun hn ↦ (hn (Finset.mem_univ n)).elim)]
  simp

/-- Real Fréchet derivative of `x ↦ channelMatrix p r x₀ x` under the `ℓ²` operator norm. -/
theorem hasFDerivAt_channelMatrix {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) :
    HasFDerivAt (fun y : Fin N → ℝ ↦ channelMatrix p r x₀ y) (dChannelMatrixCLM p r x₀ x) x := by
  classical
  have hdecomp : (fun y : Fin N → ℝ ↦ channelMatrix p r x₀ y) =
      fun y ↦ ∑ m : Fin N, ∑ k : Fin K,
        (userChannel p r x₀ y k m) • Matrix.single m k (1 : ℂ) := by
    ext y i j; rw [channelMatrix_apply, Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun _ _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hm])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hk])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp
  have hmk : ∀ (m : Fin N) (k : Fin K),
      HasFDerivAt (fun y : Fin N → ℝ ↦ (userChannel p r x₀ y k m) • Matrix.single m k (1 : ℂ))
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) m).smulRight
          ((dChannelMatrix p r x₀ x m m k) • Matrix.single m k (1 : ℂ))) x := fun m k ↦ by
    let φ : ℝ → ℂ := fun t ↦ ∑ l : Fin (p.numPaths k m),
      star (r.pathResp k m l) * (waveguideResp p m t * phaseVec p r x₀ k m t l)
    have hφ_deriv : HasDerivAt φ (dChannelMatrix p r x₀ x m m k) (x m) :=
      dChannelMatrix_apply_same p r x₀ x m k ▸ HasDerivAt.fun_sum fun l _ ↦
        (hasDerivAt_waveguideResp_mul_phaseVec p r x₀ k m (x m) l).const_mul _
    have hcomp := (hφ_deriv.hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) m).hasFDerivAt
      ).smul_const (Matrix.single m k (1 : ℂ))
    rw [show (fun y : Fin N → ℝ ↦ userChannel p r x₀ y k m • Matrix.single m k (1 : ℂ)) =
        fun y ↦ φ (y m) • Matrix.single m k (1 : ℂ) from funext fun y ↦ by
      rw [userChannel_apply, Finset.mul_sum]
      exact congrArg (· • Matrix.single m k (1 : ℂ)) (Finset.sum_congr rfl fun l _ ↦ by ring)]
    refine hcomp.congr_fderiv ?_; ext h i j
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Matrix.single_apply]
    split_ifs <;> ring
  have hsum : HasFDerivAt
      (fun y : Fin N → ℝ ↦ ∑ m : Fin N, ∑ k : Fin K,
        userChannel p r x₀ y k m • Matrix.single m k (1 : ℂ))
      (∑ m : Fin N, ∑ k : Fin K,
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) m).smulRight
          ((dChannelMatrix p r x₀ x m m k) • Matrix.single m k (1 : ℂ))) x :=
    HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun k _ ↦ hmk m k
  rw [hdecomp]; refine hsum.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_); ext i j
  rw [dChannelMatrixCLM_apply, Matrix.sum_apply, sum_apply, Matrix.sum_apply]
  simp_rw [sum_apply, Matrix.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Matrix.smul_apply, Complex.real_smul]
  rw [Finset.sum_eq_single i (fun _ _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hm])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hk])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim),
    Finset.sum_eq_single i (fun _ _ hm ↦ by
      rw [dChannelMatrix_apply_of_ne p r x₀ x hm.symm j, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp [smul_eq_mul]

/-- Coordinate partial derivative `∂Z(x)/∂x_n` of `Z(x) = H(x)^H H(x)`. -/
def dZfGram {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (n : Fin N) : Matrix (Fin K) (Fin K) ℂ :=
  (dChannelMatrix p r x₀ x n)ᴴ * channelMatrix p r x₀ x +
    (channelMatrix p r x₀ x)ᴴ * dChannelMatrix p r x₀ x n

/-- Definitional unfolding of `dZfGram`. -/
theorem dZfGram_def {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (n : Fin N) :
    dZfGram p r x₀ x n = (dChannelMatrix p r x₀ x n)ᴴ * channelMatrix p r x₀ x +
      (channelMatrix p r x₀ x)ᴴ * dChannelMatrix p r x₀ x n := by rw [dZfGram]

theorem dZfGram_isHermitian {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (n : Fin N) :
    (dZfGram p r x₀ x n).IsHermitian := by
  rw [dZfGram_def, Matrix.isHermitian_iff_isSelfAdjoint, IsSelfAdjoint,
    Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [add_comm]

/-- Equivalence with Eq. (59): the `(i, j)` entry of `dZfGram` equals the block-diagonal
phase-vector expression `(∂f_i/∂x_n)^H B_i B_j^H f_j + f_i^H B_i B_j^H (∂f_j/∂x_n)`. -/
theorem dZfGram_apply_eq_block {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (n : Fin N) (i j : Fin K) :
    dZfGram p r x₀ x n i j =
      star (dStackedPhaseVec p r x₀ x i n) ⬝ᵥ
          ((pathResponseMatrix p r i * (pathResponseMatrix p r j)ᴴ) *ᵥ
            stackedPhaseVec p r x₀ x j) +
        star (stackedPhaseVec p r x₀ x i) ⬝ᵥ
          ((pathResponseMatrix p r i * (pathResponseMatrix p r j)ᴴ) *ᵥ
            dStackedPhaseVec p r x₀ x j n) := by
  have hvec : ∀ (u : (m : Fin N) × Fin (p.numPaths i m) → ℂ)
      (v : (m : Fin N) × Fin (p.numPaths j m) → ℂ),
      star u ⬝ᵥ ((pathResponseMatrix p r i * (pathResponseMatrix p r j)ᴴ) *ᵥ v) =
        star ((pathResponseMatrix p r i)ᴴ *ᵥ u) ⬝ᵥ ((pathResponseMatrix p r j)ᴴ *ᵥ v) := by
    intro u v; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1; ext m; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [hvec, hvec, dZfGram_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1 <;>
    · simp only [dotProduct, Matrix.conjTranspose_apply, Pi.star_apply, channelMatrix_apply,
        userChannel_def]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [dChannelMatrix_col_eq_conjTranspose_mulVec]

/-- Continuous `ℝ`-linear map representing the Fréchet differential `DZ(x)` of `x ↦ Z(x)`. -/
def dZfGramCLM {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] Matrix (Fin K) (Fin K) ℂ :=
  ∑ n : Fin N,
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n).smulRight
      (dZfGram p r x₀ x n)

/-- Definitional unfolding of `dZfGramCLM`. -/
theorem dZfGramCLM_def {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) :
    dZfGramCLM p r x₀ x = ∑ n : Fin N,
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n).smulRight
        (dZfGram p r x₀ x n) := by rw [dZfGramCLM]

@[simp]
theorem dZfGramCLM_apply {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x h : Fin N → ℝ) :
    dZfGramCLM p r x₀ x h = (dChannelMatrixCLM p r x₀ x h)ᴴ * channelMatrix p r x₀ x +
      (channelMatrix p r x₀ x)ᴴ * dChannelMatrixCLM p r x₀ x h := by
  rw [dZfGramCLM_def, sum_apply]
  simp_rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, dZfGram_def,
    dChannelMatrixCLM_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial,
    Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]

theorem dZfGramCLM_single {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (n : Fin N) :
    dZfGramCLM p r x₀ x (Pi.single n 1) = dZfGram p r x₀ x n := by
  rw [dZfGramCLM_apply, dChannelMatrixCLM_single, dZfGram_def]

/-- Real Fréchet derivative of `x ↦ zfGram (channelMatrix p r x₀ x)` via
`PaperLib.Analysis.Matrix.Wirtinger`. -/
theorem hasFDerivAt_zfGram {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) :
    HasFDerivAt (fun y : Fin N → ℝ ↦ zfGram (channelMatrix p r x₀ y))
      (dZfGramCLM p r x₀ x) x := by
  have hH := hasFDerivAt_channelMatrix p r x₀ x
  rw [show (fun y : Fin N → ℝ ↦ zfGram (channelMatrix p r x₀ y)) =
      fun y ↦ (channelMatrix p r x₀ y)ᴴ * channelMatrix p r x₀ y from
    funext fun y ↦ zfGram_def _]
  refine (hH.conjTranspose.matrix_mul hH).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  rw [dZfGramCLM_apply]; simp only [add_apply, ContinuousLinearMap.comp_apply,
    Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply, Matrix.conjTransposeCLM_apply, add_comm]

/-- Repaired Eq. (58): coordinate partial derivative `∂R(x)/∂x_n` using the true inverse
`Z(x)⁻¹` rather than the conjugate `(Z(x)^*)⁻¹`. -/
def zfRatePartial {N K : ℕ} (p : ChannelParams N K) (P σsq : ℝ)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (n : Fin N) : ℝ :=
  let Z := zfGram (channelMatrix p r x₀ x)
  let trInv := (Z⁻¹).trace.re
  P / (trInv * (trInv * σsq + P) * Real.log 2) * (Z⁻¹ * dZfGram p r x₀ x n * Z⁻¹).trace.re

/-- Definitional unfolding of `zfRatePartial`. -/
theorem zfRatePartial_def {N K : ℕ} (p : ChannelParams N K) (P σsq : ℝ)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (n : Fin N) :
    zfRatePartial p P σsq r x₀ x n =
      let Z := zfGram (channelMatrix p r x₀ x)
      let trInv := (Z⁻¹).trace.re
      P / (trInv * (trInv * σsq + P) * Real.log 2) *
        (Z⁻¹ * dZfGram p r x₀ x n * Z⁻¹).trace.re := by rw [zfRatePartial]

/-- Fréchet differential of `H ↦ zfRate P σsq H` at `H₀` under the `ℓ²` operator norm. -/
def zfRateChannelFDerivCLM {N K : ℕ} (P σsq : ℝ) (H₀ : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin N) (Fin K) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dH ↦
        let Z₀ := zfGram H₀
        let trInv := (Z₀⁻¹).trace.re
        P / (trInv * (trInv * σsq + P) * Real.log 2) *
          (Z₀⁻¹ * (dHᴴ * H₀ + H₀ᴴ * dH) * Z₀⁻¹).trace.re
      map_add' := fun dH₁ dH₂ ↦ by simp [Matrix.add_mul, Matrix.mul_add]; ring
      map_smul' := fun c dH ↦ by
        simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
          ← smul_add, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, RingHom.id_apply]; ring }

@[simp]
theorem zfRateChannelFDerivCLM_apply {N K : ℕ} (P σsq : ℝ) (H₀ dH : Matrix (Fin N) (Fin K) ℂ) :
    zfRateChannelFDerivCLM P σsq H₀ dH =
      let Z₀ := zfGram H₀
      let trInv := (Z₀⁻¹).trace.re
      P / (trInv * (trInv * σsq + P) * Real.log 2) *
        (Z₀⁻¹ * (dHᴴ * H₀ + H₀ᴴ * dH) * Z₀⁻¹).trace.re := by rw [zfRateChannelFDerivCLM]; rfl

/-- Real Fréchet derivative of `H ↦ zfRate P σsq H` at any matrix `H₀` with positive-definite
Gram matrix `H₀^H H₀`, via `HasFDerivAt.conjTranspose`, `HasFDerivAt.matrix_mul`,
`HasFDerivAt.matrix_inv`, and `HasFDerivAt.trace` from `PaperLib.Analysis.Matrix.Wirtinger`. -/
theorem hasFDerivAt_zfRate_channelMatrix {N K : ℕ} [NeZero K] {P σsq : ℝ} (hP : 0 < P)
    (hσ : 0 < σsq) {H₀ : Matrix (Fin N) (Fin K) ℂ} (hH₀ : (zfGram H₀).PosDef) :
    HasFDerivAt (fun H : Matrix (Fin N) (Fin K) ℂ ↦ zfRate P σsq H)
      (zfRateChannelFDerivCLM P σsq H₀) H₀ := by
  let Z₀ := zfGram H₀
  let trInv : ℝ := (Z₀⁻¹).trace.re
  have hZ : HasFDerivAt (fun H : Matrix (Fin N) (Fin K) ℂ ↦ zfGram H)
      ((Matrix.mulLeftCLM H₀ᴴ) + (Matrix.mulRightCLM H₀).comp
        (Matrix.conjTransposeCLM (Fin N) (Fin K))) H₀ := by
    rw [show (fun H : Matrix (Fin N) (Fin K) ℂ ↦ zfGram H) = fun H ↦ Hᴴ * H from
      funext fun H ↦ zfGram_def H]
    exact ((hasFDerivAt_id H₀).conjTranspose.matrix_mul (hasFDerivAt_id H₀)).congr_fderiv
      (by ext dH; simp)
  have htr := Complex.reCLM.hasFDerivAt.comp H₀ (hZ.matrix_inv hH₀.isUnit).trace
  have htrInv_pos : 0 < trInv := zfGram_inv_trace_re_pos hH₀
  have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + P / (t * σsq)))
      (-(P / (trInv * (trInv * σsq + P) * Real.log 2))) trInv := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * σsq) σsq trInv := by
      simpa using (hasDerivAt_id trInv).mul_const σsq
    have hdiv : HasDerivAt (fun t : ℝ ↦ 1 + P / (t * σsq))
        (P * (-σsq / (trInv * σsq) ^ 2)) trInv := by
      simpa only [div_eq_mul_inv] using
        ((hmul.fun_inv (mul_pos htrInv_pos hσ).ne').const_mul P).const_add 1
    have hlog := hdiv.log (add_pos zero_lt_one (div_pos hP (mul_pos htrInv_pos hσ))).ne'
    refine ((hlog.div_const (Real.log 2)).congr_deriv ?_ : HasDerivAt
      (fun t : ℝ ↦ Real.log (1 + P / (t * σsq)) / Real.log 2) _ trInv)
    field_simp [htrInv_pos.ne', hσ.ne', (add_pos (mul_pos htrInv_pos hσ) hP).ne',
      (Real.log_pos one_lt_two).ne']
  rw [show (fun H : Matrix (Fin N) (Fin K) ℂ ↦ zfRate P σsq H) =
      (fun t : ℝ ↦ Real.logb 2 (1 + P / (t * σsq))) ∘
        (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ((zfGram H)⁻¹).trace.re) from
    funext fun H ↦ zfRate_def P σsq H]
  refine (hlog_deriv.comp_hasFDerivAt H₀ htr).congr_fderiv (ContinuousLinearMap.ext fun dH ↦ ?_)
  rw [zfRateChannelFDerivCLM_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply, add_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply,
    Matrix.conjTransposeCLM_apply, Matrix.traceCLM_apply, Complex.reCLM_apply, smul_eq_mul,
    Matrix.trace_neg, Complex.neg_re]
  rw [add_comm ((dH)ᴴ * H₀) (H₀ᴴ * dH)]; ring

/-- Real Fréchet derivative of `x ↦ Robj p r x₀ P σsq x` on `Fin N → ℝ`. -/
theorem hasFDerivAt_Robj {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) {P σsq : ℝ} (hP : 0 < P)
    (hσ : 0 < σsq) {x : Fin N → ℝ} (hPos : (zfGram (channelMatrix p r x₀ x)).PosDef) :
    HasFDerivAt (fun y : Fin N → ℝ ↦ Robj p r x₀ P σsq y)
      (∑ n : Fin N,
        zfRatePartial p P σsq r x₀ x n •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) n) x := by
  rw [show (fun y : Fin N → ℝ ↦ Robj p r x₀ P σsq y) =
      (fun H : Matrix (Fin N) (Fin K) ℂ ↦ zfRate P σsq H) ∘ (fun y ↦ channelMatrix p r x₀ y) from
    funext fun y ↦ Robj_def p r x₀ P σsq y]
  refine ((hasFDerivAt_zfRate_channelMatrix hP hσ hPos).comp x
    (hasFDerivAt_channelMatrix p r x₀ x)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, zfRateChannelFDerivCLM_apply]
  rw [← dZfGramCLM_apply, dZfGramCLM_def, sum_apply, Matrix.mul_sum, Matrix.sum_mul]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.smul_re,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [zfRatePartial_def]; ring

/-- Repaired Appendix B / Eq. (58): coordinate partial derivative of `R(x)` with respect to
`x_n` whenever `Z(x) = H(x)^H H(x)` is positive definite. -/
theorem hasDerivAt_zfRate_coord {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) {P σsq : ℝ} (hP : 0 < P)
    (hσ : 0 < σsq) (n : Fin N) (hPos : (zfGram (channelMatrix p r x₀ x)).PosDef) :
    HasDerivAt (fun t ↦ zfRate P σsq (channelMatrix p r x₀ (Function.update x n t)))
      (zfRatePartial p P σsq r x₀ x n) (x n) := by
  have hcomp := (hasFDerivAt_Robj p r x₀ hP hσ hPos).comp_hasDerivAt_of_eq (x n)
    (hasDerivAt_update x n (x n)) (Function.update_eq_self n x).symm
  rw [show (fun t ↦ zfRate P σsq (channelMatrix p r x₀ (Function.update x n t))) =
      (fun y : Fin N → ℝ ↦ Robj p r x₀ P σsq y) ∘ Function.update x n from
    funext fun t ↦ Robj_def p r x₀ P σsq (Function.update x n t)]
  refine hcomp.congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single n (fun m _ hmn ↦ by simp [Pi.single_eq_of_ne hmn])
    (fun hn ↦ (hn (Finset.mem_univ n)).elim)]
  simp

/-- Euclidean-space gradient `∇_x R(x)` assembled from `zfRatePartial`. -/
def zfRateGrad {N K : ℕ} (p : ChannelParams N K) (P σsq : ℝ)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n ↦ zfRatePartial p P σsq r x₀ x.ofLp n

/-- Definitional unfolding of `zfRateGrad`. -/
theorem zfRateGrad_def {N K : ℕ} (p : ChannelParams N K) (P σsq : ℝ)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    zfRateGrad p P σsq r x₀ x = WithLp.toLp 2 fun n ↦ zfRatePartial p P σsq r x₀ x.ofLp n := by
  rw [zfRateGrad]

@[simp]
theorem zfRateGrad_apply {N K : ℕ} (p : ChannelParams N K) (P σsq : ℝ)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : zfRateGrad p P σsq r x₀ x n = zfRatePartial p P σsq r x₀ x.ofLp n := by
  rw [zfRateGrad_def]

/-- Compatibility of `zfRateGrad` with `innerSL ℝ` for projected gradient ascent on
`EuclideanSpace ℝ (Fin N)`. -/
theorem hasFDerivAt_zfRate_euclidean {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) {P σsq : ℝ} (hP : 0 < P)
    (hσ : 0 < σsq) {x : EuclideanSpace ℝ (Fin N)}
    (hPos : (zfGram (channelMatrix p r x₀ x.ofLp)).PosDef) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ Robj p r x₀ P σsq y.ofLp)
      (innerSL ℝ (zfRateGrad p P σsq r x₀ x)) x := by
  let toPi : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).toContinuousLinearMap
  refine ((hasFDerivAt_Robj p r x₀ hP hσ hPos).comp x toPi.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, innerSL_apply_apply]
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, zfRateGrad_apply]; exact mul_comm _ _

/-! ### 2. Rational-Distance `2 × 2` PASS Configuration and Eq. (58) Erratum -/

private def erratumGeom : PassGeometry 2 2 :=
  ⟨100, 100, 12, ![0, 9], ![1, 1], ![WithLp.toLp 2 ![20, 0, 0], WithLp.toLp 2 ![20, 9, 0]]⟩

private theorem erratumGeom_isValid : erratumGeom.IsValid := by
  rw [PassGeometry.isValid_def, erratumGeom]
  exact ⟨by norm_num, by norm_num, fun n ↦ by fin_cases n <;> norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun k ↦ by fin_cases k <;> simp <;> norm_num⟩

private def erratumParams : ChannelParams 2 2 :=
  ⟨1, 2, 1, 2, ![1, 1], fun _ _ ↦ 1 / 3, fun _ _ ↦ 2⟩

private theorem erratumParams_isValid : erratumParams.IsValid := by
  rw [ChannelParams.isValid_def, erratumParams]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

private def erratumX₀ : Fin 2 → ℝ := ![20, 20]

private lemma erratum_distToUser (k n : Fin 2) :
    distToUser erratumGeom erratumX₀ k n = if k = n then 12 else 15 :=
  (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) (by split_ifs <;> norm_num)).mp (by
    rw [distToUser_sq]; fin_cases k <;> fin_cases n <;> simp [erratumGeom, erratumX₀] <;>
      norm_num)

private lemma erratum_losAoD (k n : Fin 2) :
    losAoD erratumGeom erratumX₀ k n = Real.pi / 2 := by
  rw [losAoD_def, show erratumGeom.userPos k 0 - erratumX₀ n = 0 from by
    fin_cases k <;> fin_cases n <;> simp [erratumGeom, erratumX₀], zero_div, Real.arccos_zero]

private lemma erratum_losPathResp (k n : Fin 2) :
    losPathResp erratumGeom erratumParams erratumX₀ k n =
      ((if k = n then (1 / 24 : ℝ) else 1 / 30 : ℝ) : ℂ) := by
  rw [losPathResp_def, erratum_distToUser, show erratumParams.wavelength = 1 from rfl,
    show erratumParams.refGain = 1 from rfl, show erratumParams.pathLossExp = 2 from rfl,
    show erratumParams.ricianFactor k n = 1 / 3 from rfl]
  split_ifs
  · rw [show Complex.I * ((2 * Real.pi / 1 * 12 : ℝ) : ℂ) =
        ((12 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one,
      show 1 * (12 : ℝ) ^ (-(2 : ℝ)) * (1 / 3) / (1 / 3 + 1) = (1 / 24) ^ 2 from by
        norm_num [Real.rpow_neg], Real.sqrt_sq (by norm_num)]
  · rw [show Complex.I * ((2 * Real.pi / 1 * 15 : ℝ) : ℂ) =
        ((15 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one,
      show 1 * (15 : ℝ) ^ (-(2 : ℝ)) * (1 / 3) / (1 / 3 + 1) = (1 / 30) ^ 2 from by
        norm_num [Real.rpow_neg], Real.sqrt_sq (by norm_num)]

private def erratumRealization : PathRealization 2 2 erratumParams.numPaths where
  pathResp k n l := if l.val = 0 then losPathResp erratumGeom erratumParams erratumX₀ k n
    else (if k = 1 ∧ n = 1 then 2 * Complex.I else 1) -
      losPathResp erratumGeom erratumParams erratumX₀ k n
  aod k n l := if l.val = 0 then losAoD erratumGeom erratumX₀ k n else 0

private theorem erratum_isLoSConsistent :
    IsLoSConsistent erratumGeom erratumParams erratumX₀ erratumRealization := by
  rw [isLoSConsistent_iff]
  refine ⟨fun k n hl ↦ ⟨by simp [erratumRealization], by simp [erratumRealization]⟩,
    fun k n l ↦ ?_⟩
  fin_cases l <;>
    simp only [erratumRealization, ↓reduceIte, erratum_losAoD, Nat.one_ne_zero, Set.mem_Icc]
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact ⟨le_rfl, Real.pi_pos.le⟩

private lemma erratum_waveguideWavelength : erratumParams.waveguideWavelength = 1 / 2 := by
  rw [ChannelParams.waveguideWavelength_def]; norm_num [erratumParams]

private lemma erratum_waveguideResp (n : Fin 2) :
    waveguideResp erratumParams n (erratumX₀ n) = 1 := by
  rw [waveguideResp_def, erratum_waveguideWavelength,
    show erratumParams.powerScale n = 1 from by fin_cases n <;> rfl,
    show erratumX₀ n = 20 from by fin_cases n <;> rfl,
    show Complex.I * ((2 * Real.pi / (1 / 2) * 20 : ℝ) : ℂ) =
      ((40 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]; norm_num

private lemma erratum_phaseVec (k n : Fin 2) (l : Fin (erratumParams.numPaths k n)) :
    phaseVec erratumParams erratumRealization erratumX₀ k n (erratumX₀ n) l = 1 := by
  rw [phaseVec_apply, sub_self]; simp

private lemma erratum_hx₀ (n : Fin 2) : erratumX₀ n ∈ largeRegion erratumGeom n := by
  rw [mem_largeRegion_iff, erratumGeom]; fin_cases n <;> norm_num [erratumX₀]

private lemma erratum_channelMatrix :
    channelMatrix erratumParams erratumRealization erratumX₀ erratumX₀ =
      !![(1 : ℂ), 1; 1, -(2 * Complex.I)] := by
  ext m k; rw [channelMatrix_apply, userChannel_apply, erratum_waveguideResp m, one_mul]
  simp only [erratum_phaseVec, mul_one]; change (∑ l : Fin 2, _) = _; rw [Fin.sum_univ_two]
  fin_cases m <;> fin_cases k <;> simp [erratumRealization, erratum_losPathResp]

private lemma erratum_zfGram :
    zfGram (channelMatrix erratumParams erratumRealization erratumX₀ erratumX₀) =
      !![(2 : ℂ), 1 - 2 * Complex.I; 1 + 2 * Complex.I, 5] := by
  rw [zfGram_def, erratum_channelMatrix]; ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; norm_num
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofNat]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofNat]
    ring_nf; simp [Complex.I_sq]; norm_num

private lemma erratum_zfGram_posDef :
    (zfGram (channelMatrix erratumParams erratumRealization erratumX₀ erratumX₀)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (zfGram_isHermitian _) fun z hz ↦ ?_
  rw [erratum_zfGram]
  have hquad : star z ⬝ᵥ (!![(2 : ℂ), 1 - 2 * Complex.I; 1 + 2 * Complex.I, 5] *ᵥ z) =
      ((‖z 0‖ ^ 2 + ‖z 0 + (1 - 2 * Complex.I) * z 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, show ((‖z 0‖ ^ 2 : ℝ) : ℂ) = z 0 * star (z 0) from by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
      show ((‖z 0 + (1 - 2 * Complex.I) * z 1‖ ^ 2 : ℝ) : ℂ) =
        (z 0 + (1 - 2 * Complex.I) * z 1) * star (z 0 + (1 - 2 * Complex.I) * z 1) from by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, star_add, star_mul, Complex.star_def, map_sub, map_one,
      map_mul, Complex.conj_I, Complex.conj_ofNat]
    ring_nf; simp [Complex.I_sq]; ring
  have hpos : 0 < ‖z 0‖ ^ 2 + ‖z 0 + (1 - 2 * Complex.I) * z 1‖ ^ 2 :=
    lt_of_le_of_ne (by positivity) fun h0 ↦ by
      have hz0 : z 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg ‖z 0 + (1 - 2 * Complex.I) * z 1‖]))
      have hz1 : z 0 + (1 - 2 * Complex.I) * z 1 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖z 0‖]))
      rw [hz0, zero_add] at hz1
      have hc : (1 - 2 * Complex.I : ℂ) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; norm_num at this
      exact hz (funext fun i ↦ by
        fin_cases i <;> [exact hz0; exact (mul_eq_zero.mp hz1).resolve_left hc])
  rw [hquad, RCLike.pos_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hpos, trivial⟩

private lemma erratum_dChannelMatrix :
    dChannelMatrix erratumParams erratumRealization erratumX₀ erratumX₀ 0 =
      !![Complex.I * ((71 / 12 * Real.pi : ℝ) : ℂ),
         Complex.I * ((89 / 15 * Real.pi : ℝ) : ℂ); 0, 0] := by
  ext m k; fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue, dChannelMatrix_apply_same]
    fin_cases k <;>
      · simp only [dPhaseResp_def, erratum_waveguideResp, erratum_phaseVec,
          erratum_waveguideWavelength, mul_one, Fin.isValue]
        change (∑ l : Fin 2, _) = _; rw [Fin.sum_univ_two]
        simp only [erratumRealization, Fin.isValue, Fin.val_zero, ↓reduceIte, erratum_losAoD,
          erratum_losPathResp, Real.cos_pi_div_two, Fin.val_one, Nat.one_ne_zero, Real.cos_zero]
        norm_num [erratumParams]; ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [dChannelMatrix_apply_of_ne erratumParams erratumRealization erratumX₀ erratumX₀
      (by decide)]; fin_cases k <;> simp

private lemma erratum_dZfGram :
    dZfGram erratumParams erratumRealization erratumX₀ erratumX₀ 0 =
      !![(0 : ℂ), Complex.I * ((Real.pi / 60 : ℝ) : ℂ);
         -(Complex.I * ((Real.pi / 60 : ℝ) : ℂ)), 0] := by
  rw [dZfGram_def, erratum_dChannelMatrix, erratum_channelMatrix]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.conj_ofReal, Complex.conj_ofNat] <;> ring

private lemma erratum_zfGram_inv :
    (zfGram (channelMatrix erratumParams erratumRealization erratumX₀ erratumX₀))⁻¹ =
      (1 / 5 : ℂ) • !![(5 : ℂ), -(1 - 2 * Complex.I); -(1 + 2 * Complex.I), 2] := by
  refine Matrix.inv_eq_right_inv ?_; rw [erratum_zfGram]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

private lemma erratum_zfGram_conj_inv :
    ((zfGram (channelMatrix erratumParams erratumRealization erratumX₀ erratumX₀)).map star)⁻¹ =
      (1 / 5 : ℂ) • !![(5 : ℂ), -(1 + 2 * Complex.I); -(1 - 2 * Complex.I), 2] := by
  refine Matrix.inv_eq_right_inv ?_; rw [erratum_zfGram]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, Complex.conj_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

private lemma erratum_true_trace :
    ((zfGram (channelMatrix erratumParams erratumRealization erratumX₀ erratumX₀))⁻¹ *
        dZfGram erratumParams erratumRealization erratumX₀ erratumX₀ 0 *
        (zfGram (channelMatrix erratumParams erratumRealization erratumX₀
          erratumX₀))⁻¹).trace.re = 7 * Real.pi / 375 := by
  rw [erratum_zfGram_inv, erratum_dZfGram]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num; ring

private lemma erratum_conj_trace :
    (((zfGram (channelMatrix erratumParams erratumRealization erratumX₀ erratumX₀)).map star)⁻¹ *
        dZfGram erratumParams erratumRealization erratumX₀ erratumX₀ 0 *
        ((zfGram (channelMatrix erratumParams erratumRealization erratumX₀ erratumX₀)).map
          star)⁻¹).trace.re = -(7 * Real.pi / 375) := by
  rw [erratum_zfGram_conj_inv, erratum_dZfGram]; simp [Matrix.trace, Fin.sum_univ_two]
  norm_num; ring

/-- **Appendix B Eq. (58) erratum witness**: on a non-degenerate 2-PA, 2-user multi-path PASS
configuration satisfying `PassGeometry.IsValid`, `ChannelParams.IsValid`, `2 ≤ p.numPaths k n`,
`IsLoSConsistent`, and `largeRegion`/`smallRegion` feasibility, `Z = H^H H` is positive definite
yet non-real, and `dZ = ∂Z/∂x_0` is non-real, so replacing `Z⁻¹` by the entrywise conjugate
inverse `(Z^*)⁻¹` in Eq. (58) produces a strictly different trace and partial derivative. -/
theorem exists_conjTranspose_erratum_counterexample :
    ∃ (g : PassGeometry 2 2) (p : ChannelParams 2 2) (r : PathRealization 2 2 p.numPaths)
      (x₀ x : Fin 2 → ℝ) (P σsq : ℝ),
      g.IsValid ∧ p.IsValid ∧ (∀ k n, 2 ≤ p.numPaths k n) ∧ IsLoSConsistent g p x₀ r ∧
      (∀ n, x₀ n ∈ largeRegion g n) ∧ (∀ n, x n ∈ smallRegion g x₀ n) ∧
      0 < P ∧ 0 < σsq ∧ (zfGram (channelMatrix p r x₀ x)).PosDef ∧
      let Z := zfGram (channelMatrix p r x₀ x)
      let dZ := dZfGram p r x₀ x 0
      let trInv := (Z⁻¹).trace.re
      ((Z.map star)⁻¹ * dZ * (Z.map star)⁻¹).trace.re ≠ (Z⁻¹ * dZ * Z⁻¹).trace.re ∧
      P / (trInv * (trInv * σsq + P) * Real.log 2) *
          ((Z.map star)⁻¹ * dZ * (Z.map star)⁻¹).trace.re ≠
        zfRatePartial p P σsq r x₀ x 0 := by
  have hx : ∀ n, erratumX₀ n ∈ smallRegion erratumGeom erratumX₀ n := fun n ↦ by
    rw [mem_smallRegion_iff, erratumGeom]; fin_cases n <;> norm_num [erratumX₀]
  have htr_ne : -(7 * Real.pi / 375) ≠ 7 * Real.pi / 375 := by linarith [Real.pi_pos]
  refine ⟨erratumGeom, erratumParams, erratumRealization, erratumX₀, erratumX₀, 1, 1,
    erratumGeom_isValid, erratumParams_isValid, fun _ _ ↦ by norm_num [erratumParams],
    erratum_isLoSConsistent, erratum_hx₀, hx, zero_lt_one, zero_lt_one, erratum_zfGram_posDef,
    by rw [erratum_conj_trace, erratum_true_trace]; exact htr_ne, fun heq ↦ ?_⟩
  rw [zfRatePartial_def] at heq; dsimp only at heq
  rw [erratum_conj_trace, erratum_true_trace] at heq
  have htr := zfGram_inv_trace_re_pos erratum_zfGram_posDef
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact htr_ne (mul_left_cancel₀ (by positivity) heq)

end Papers.arxiv_2610_30670

end
