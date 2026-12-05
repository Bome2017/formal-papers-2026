module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_10765.Defs
public import Papers.arxiv_2607_10765.PauliAlgebra
public import Papers.arxiv_2607_10765.OperatorNorms

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Lp.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Elementary Trotter Bounds and Weyl Trace-Ratio Estimates

This module formalizes the size bounds, one-step Trotter error estimates, Weyl trace-ratio
inequalities, and positive-semidefinite lower bounds for `arXiv:2607.10765v1`.

## Main declarations

* `Papers.arxiv_2607_10765.trotterPartFn_zero_eq`, `re_trotterPartFn_zero_pos`,
  `im_trotterPartFn_zero`, `abs_log_trotterPartFn_zero_le`,
  `abs_log_trotterPartFn_zero_div_le`, `norm_trotterPartFn_le`,
  `norm_trotterPartFn_div_le`: partition-function size bounds (`lem:size_bounds`).
* `Papers.arxiv_2607_10765.norm_trotterStep_sub_exp_le`,
  `norm_conjPauliZProd_sub_le_of_bondWeight`, `norm_conjPauliZProd_sub_le`:
  one-step Trotter approximation and conjugated-insertion bounds (`lem:one_step`).
* `Papers.arxiv_2607_10765.im_trace_pow_eq_zero`, `re_trace_pow_pos`,
  `trace_pow_ratio_bounds`: Weyl trace-ratio bounds (`lem:weyl_ratio`).
* `Papers.arxiv_2607_10765.exp_fieldHamiltonian_sub_posSemidef`,
  `trotterStep_sub_exp_posSemidef`: uniform positive-semidefinite lower bounds for the exact
  imaginary-time step and Trotter step.

## Source correspondence

* `lem:size_bounds` (`main.tex:79-87, 442-469`): `trotterPartFn_zero_eq`,
  `abs_log_trotterPartFn_zero_le`, `norm_trotterPartFn_le`.
* `lem:one_step` (`main.tex:471-521`): `norm_trotterStep_sub_exp_le`,
  `norm_conjPauliZProd_sub_le`.
* `lem:weyl_ratio` (`main.tex:523-541`): `trace_pow_ratio_bounds`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_10765

section SizeBounds

variable {n : ℕ}

private theorem norm_toEuclideanLin_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖A.toEuclideanLin ψ‖ ≤ ‖A‖ * ‖ψ‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) ψ

private theorem mulVec_ket_ofLp (L : QubitMat n) (z : Fin n → Bool) (k : Fin n → Bool) :
    (L.toEuclideanLin (QuantumInformation.ket z)).ofLp k = L k z := by
  change (L *ᵥ (QuantumInformation.ket z).ofLp) k = L k z
  rw [Matrix.mulVec]
  refine (Finset.sum_eq_single z (fun y _ hy ↦ ?_)
    (fun hz ↦ absurd (Finset.mem_univ z) hz)).trans ?_
  · rw [QuantumInformation.ket_apply]; simp [hy]
  · rw [QuantumInformation.ket_apply]; simp

private theorem conjTranspose_mul_self_diag_eq_norm_sq (L : QubitMat n) (z : Fin n → Bool) :
    (Lᴴ * L) z z = ((‖L.toEuclideanLin (QuantumInformation.ket z)‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mulVec_ket_ofLp, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow]

private theorem norm_trotterHalfStep_ket_pos (sys : TwoQubitSystem n) (ε : ℝ)
    (z : Fin n → Bool) :
    0 < ‖(trotterHalfStep sys ε).toEuclideanLin (QuantumInformation.ket z)‖ := by
  let L := trotterHalfStep sys ε
  let L_inv := trotterHalfStepInv sys ε
  have h1 : (1 : ℝ) ≤ ‖L_inv‖ * ‖L.toEuclideanLin (QuantumInformation.ket z)‖ := by
    calc
      (1 : ℝ) = ‖QuantumInformation.ket z‖ := (QuantumInformation.norm_ket z).symm
      _ = ‖(1 : QubitMat n).toEuclideanLin (QuantumInformation.ket z)‖ := by simp
      _ = ‖(L_inv * L).toEuclideanLin (QuantumInformation.ket z)‖ := by
            rw [trotterHalfStepInv_mul]
      _ = ‖L_inv.toEuclideanLin (L.toEuclideanLin (QuantumInformation.ket z))‖ := by
            rw [Matrix.toLpLin_mul_same]; rfl
      _ ≤ ‖L_inv‖ * ‖L.toEuclideanLin (QuantumInformation.ket z)‖ :=
            norm_toEuclideanLin_apply_le L_inv _
  by_contra! hle
  have hzero : ‖L.toEuclideanLin (QuantumInformation.ket z)‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  rw [hzero, mul_zero] at h1
  linarith

/-- At zero fugacity `y = 0` (`M > 0`), `Z_ε(0) = ‖L |0⟩‖^(2M)`. -/
theorem trotterPartFn_zero_eq (sys : TwoQubitSystem n) (ε : ℝ) {M : ℕ} (hM : 0 < M) :
    trotterPartFn sys ε M 0 =
      ((‖(trotterHalfStep sys ε).toEuclideanLin
        (QuantumInformation.ket (fun _ ↦ false))‖ ^ 2 : ℝ) : ℂ) ^ M := by
  let z₀ : Fin n → Bool := fun _ ↦ false
  rw [trotterPartFn_eq_sum_prod hM 0 (trotterHalfStep_mul_inv sys ε)
    (trotterHalfStepInv_mul sys ε)]
  rw [Finset.sum_eq_single (fun _ ↦ z₀)]
  · have hprod : ∀ m : Fin M,
        ((trotterHalfStep sys ε)ᴴ * trotterHalfStep sys ε) z₀ z₀ *
          (∏ j : Fin n, if z₀ j then (0 : Fin n → Fin M → ℂ) j m else 1) =
        ((‖(trotterHalfStep sys ε).toEuclideanLin
          (QuantumInformation.ket z₀)‖ ^ 2 : ℝ) : ℂ) := by
      intro m
      have hp1 : (∏ j : Fin n, if z₀ j then (0 : Fin n → Fin M → ℂ) j m else 1) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by simp [z₀]
      rw [hp1, mul_one, conjTranspose_mul_self_diag_eq_norm_sq]
    simp_rw [hprod]
    simp [z₀]
  · intro x _ hx
    have hne : ∃ m : Fin M, ∃ j : Fin n, x m j = true := by
      by_contra! hfa
      apply hx
      ext m j
      cases hxj : x m j
      · rfl
      · exact absurd hxj (hfa m j)
    obtain ⟨m₀, j₀, hm₀j₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
    have hp0 : (∏ j : Fin n, if x m₀ j then (0 : Fin n → Fin M → ℂ) j m₀ else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hm₀j₀])
    rw [hp0, mul_zero]
  · intro hz; exact absurd (Finset.mem_univ _) hz

/-- At zero fugacity `y = 0`, `Z_ε(0)` has strictly positive real part. -/
theorem re_trotterPartFn_zero_pos (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ) :
    0 < (trotterPartFn sys ε M 0).re := by
  by_cases hM : M = 0
  · subst hM
    rw [trotterPartFn_def]
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, Matrix.trace_one,
      Complex.natCast_re, Nat.cast_pos]
    exact Fintype.card_pos
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    rw [trotterPartFn_zero_eq sys ε hMpos]
    set v : ℝ :=
      ‖(trotterHalfStep sys ε).toEuclideanLin (QuantumInformation.ket (fun _ ↦ false))‖ ^ 2
    have hv : 0 < v := sq_pos_of_pos (norm_trotterHalfStep_ket_pos sys ε _)
    have hcast : ((v : ℂ) ^ M) = ((v ^ M : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    exact pow_pos hv M

/-- At zero fugacity `y = 0`, `Z_ε(0)` has zero imaginary part. -/
theorem im_trotterPartFn_zero (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ) :
    (trotterPartFn sys ε M 0).im = 0 := by
  by_cases hM : M = 0
  · subst hM
    rw [trotterPartFn_def]
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, Matrix.trace_one,
      Complex.natCast_im]
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    rw [trotterPartFn_zero_eq sys ε hMpos]
    set v : ℝ :=
      ‖(trotterHalfStep sys ε).toEuclideanLin (QuantumInformation.ket (fun _ ↦ false))‖ ^ 2
    have hcast : ((v : ℂ) ^ M) = ((v ^ M : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_im]

/-- Size bound `|log(Z_ε(0))| ≤ 3 M ε W` for `0 ≤ ε` and `0 < M`. -/
theorem abs_log_trotterPartFn_zero_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {ε : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 0 < M) :
    ‖Complex.log (trotterPartFn sys ε M 0)‖ ≤ 3 * ((M : ℝ) * ε) * sys.bondWeight := by
  let L := trotterHalfStep sys ε
  let L_inv := trotterHalfStepInv sys ε
  let ψ₀ : QuantumInformation.QubitSpace n := QuantumInformation.ket (fun _ ↦ false)
  set v : ℝ := ‖L.toEuclideanLin ψ₀‖ ^ 2
  have hnorm_ket : ‖ψ₀‖ = 1 := QuantumInformation.norm_ket _
  have hv_pos : 0 < v := sq_pos_of_pos (norm_trotterHalfStep_ket_pos sys ε _)
  have hL_le : ‖L‖ ≤ Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) := by
    simpa [abs_of_nonneg hε] using norm_trotterHalfStep_le hsys ε
  have hLinv_le : ‖L_inv‖ ≤ Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) := by
    simpa [abs_of_nonneg hε] using norm_trotterHalfStepInv_le hsys ε
  have hLψ_le : ‖L.toEuclideanLin ψ₀‖ ≤ Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) := by
    calc
      ‖L.toEuclideanLin ψ₀‖ ≤ ‖L‖ * ‖ψ₀‖ := norm_toEuclideanLin_apply_le L ψ₀
      _ = ‖L‖ := by rw [hnorm_ket, mul_one]
      _ ≤ Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) := hL_le
  have h1_le : (1 : ℝ) ≤ ‖L_inv‖ * ‖L.toEuclideanLin ψ₀‖ := by
    calc
      (1 : ℝ) = ‖ψ₀‖ := hnorm_ket.symm
      _ = ‖(1 : QubitMat n).toEuclideanLin ψ₀‖ := by simp
      _ = ‖(L_inv * L).toEuclideanLin ψ₀‖ := by rw [trotterHalfStepInv_mul]
      _ = ‖L_inv.toEuclideanLin (L.toEuclideanLin ψ₀)‖ := by rw [Matrix.toLpLin_mul_same]; rfl
      _ ≤ ‖L_inv‖ * ‖L.toEuclideanLin ψ₀‖ := norm_toEuclideanLin_apply_le L_inv _
  have hLψ_ge : Real.exp (-(3 / 2 : ℝ) * ε * sys.bondWeight) ≤ ‖L.toEuclideanLin ψ₀‖ := by
    have hmul : (1 : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) * ‖L.toEuclideanLin ψ₀‖ :=
      h1_le.trans (mul_le_mul_of_nonneg_right hLinv_le (norm_nonneg _))
    have hexp_pos : 0 < Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) := Real.exp_pos _
    rw [show -(3 / 2 : ℝ) * ε * sys.bondWeight = -((3 / 2 : ℝ) * ε * sys.bondWeight) by ring,
      Real.exp_neg, inv_le_iff_one_le_mul₀ hexp_pos]
    linarith
  have hv_le : v ≤ Real.exp (3 * ε * sys.bondWeight) := by
    calc
      v ≤ (Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hLψ_le 2
      _ = Real.exp (3 * ε * sys.bondWeight) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  have hv_ge : Real.exp (-3 * ε * sys.bondWeight) ≤ v := by
    calc
      Real.exp (-3 * ε * sys.bondWeight)
          = (Real.exp (-(3 / 2 : ℝ) * ε * sys.bondWeight)) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ v := pow_le_pow_left₀ (Real.exp_pos _).le hLψ_ge 2
  have hlogv_abs : |Real.log v| ≤ 3 * ε * sys.bondWeight := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · calc
        -(3 * ε * sys.bondWeight) = Real.log (Real.exp (-3 * ε * sys.bondWeight)) := by
              rw [Real.log_exp]; ring
        _ ≤ Real.log v := Real.log_le_log (Real.exp_pos _) hv_ge
    · calc
        Real.log v ≤ Real.log (Real.exp (3 * ε * sys.bondWeight)) :=
              Real.log_le_log hv_pos hv_le
        _ = 3 * ε * sys.bondWeight := Real.log_exp _
  have hvM_pos : 0 < v ^ M := pow_pos hv_pos M
  rw [trotterPartFn_zero_eq sys ε hM]
  have hcast : ((v : ℂ) ^ M) = ((v ^ M : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  have hclog : Complex.log ((v ^ M : ℝ) : ℂ) = (Real.log (v ^ M) : ℂ) := by
    simpa using Complex.log_ofReal_mul hvM_pos (x := 1) one_ne_zero
  rw [hclog, Complex.norm_real, Real.norm_eq_abs, Real.log_pow, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg M)]
  calc
    (M : ℝ) * |Real.log v| ≤ (M : ℝ) * (3 * ε * sys.bondWeight) :=
          mul_le_mul_of_nonneg_left hlogv_abs (Nat.cast_nonneg M)
    _ = 3 * ((M : ℝ) * ε) * sys.bondWeight := by ring

/-- Inverse-temperature convenience form of `abs_log_trotterPartFn_zero_le` at `ε = β / M`. -/
theorem abs_log_trotterPartFn_zero_div_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {β : ℝ} (hβ : 0 ≤ β) {M : ℕ} (hM : 0 < M) :
    ‖Complex.log (trotterPartFn sys (β / M) M 0)‖ ≤ 3 * β * sys.bondWeight := by
  have hε : 0 ≤ β / (M : ℝ) := div_nonneg hβ (Nat.cast_nonneg M)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simpa [mul_div_cancel₀ β hM_ne] using abs_log_trotterPartFn_zero_le hsys hε hM

private theorem norm_list_prod_le_pow {α : Type*} [Fintype α] [DecidableEq α]
    (ls : List (Matrix α α ℂ)) {R : ℝ} (hR : 0 ≤ R) (hls : ∀ A ∈ ls, ‖A‖ ≤ R) :
    ‖ls.prod‖ ≤ R ^ ls.length := by
  induction ls with
  | nil =>
    simp only [List.prod_nil, List.length_nil, pow_zero]
    exact Matrix.l2_opNorm_one_le
  | cons A as ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    have hA : ‖A‖ ≤ R := hls A List.mem_cons_self
    have has : ‖as.prod‖ ≤ R ^ as.length := ih fun B hB ↦ hls B (List.mem_cons_of_mem A hB)
    exact (norm_mul_le _ _).trans (mul_le_mul hA has (norm_nonneg _) hR)

/-- Size bound `|Z_ε(y)| ≤ 2^n exp(3 M ε W)` for `0 ≤ ε`, `0 < M`, and `∀ i m, ‖y i m‖ ≤ 1`. -/
theorem norm_trotterPartFn_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {ε : ℝ} (hε : 0 ≤ ε) {M : ℕ} (_hM : 0 < M) {y : Fin n → Fin M → ℂ}
    (hy : ∀ i m, ‖y i m‖ ≤ 1) :
    ‖trotterPartFn sys ε M y‖ ≤ (2 : ℝ) ^ n * Real.exp (3 * ((M : ℝ) * ε) * sys.bondWeight) := by
  let L := trotterHalfStep sys ε
  let ls : List (QubitMat n) :=
    (List.finRange M).map fun m ↦ L * diagLayerOp (fun i ↦ y i m) * Lᴴ
  have hL : ‖L‖ ≤ Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) := by
    simpa [abs_of_nonneg hε] using norm_trotterHalfStep_le hsys ε
  have hLh : ‖Lᴴ‖ ≤ Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) := by
    simpa [abs_of_nonneg hε] using norm_conjTranspose_trotterHalfStep_le hsys ε
  have hls : ∀ A ∈ ls, ‖A‖ ≤ Real.exp (3 * ε * sys.bondWeight) := by
    intro A hA
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hA
    have hD : ‖diagLayerOp (fun i ↦ y i m)‖ ≤ 1 := norm_diagLayerOp_le fun i ↦ hy i m
    calc
      ‖L * diagLayerOp (fun i ↦ y i m) * Lᴴ‖
          ≤ ‖L * diagLayerOp (fun i ↦ y i m)‖ * ‖Lᴴ‖ := norm_mul_le _ _
      _ ≤ (‖L‖ * ‖diagLayerOp (fun i ↦ y i m)‖) * ‖Lᴴ‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) * 1) *
            Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) :=
            mul_le_mul
              (mul_le_mul hL hD (norm_nonneg _) (Real.exp_pos _).le)
              hLh (norm_nonneg _) (by positivity)
      _ = Real.exp (3 * ε * sys.bondWeight) := by
            rw [mul_one, ← Real.exp_add]; congr 1; ring
  have hprod : ‖ls.prod‖ ≤ Real.exp (3 * ((M : ℝ) * ε) * sys.bondWeight) := by
    have hp := norm_list_prod_le_pow ls (Real.exp_pos _).le hls
    have hlen : ls.length = M := by simp [ls]
    rw [hlen, ← Real.exp_nat_mul] at hp
    simpa [mul_assoc, mul_left_comm] using hp
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  rw [trotterPartFn_def]
  calc
    ‖ls.prod.trace‖ ≤ (Fintype.card (Fin n → Bool) : ℝ) * ‖ls.prod‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (2 : ℝ) ^ n * Real.exp (3 * ((M : ℝ) * ε) * sys.bondWeight) := by
          rw [hcard]; gcongr

/-- Inverse-temperature convenience form of `norm_trotterPartFn_le` at `ε = β / M`. -/
theorem norm_trotterPartFn_div_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {β : ℝ} (hβ : 0 ≤ β) {M : ℕ} (hM : 0 < M) {y : Fin n → Fin M → ℂ}
    (hy : ∀ i m, ‖y i m‖ ≤ 1) :
    ‖trotterPartFn sys (β / M) M y‖ ≤ (2 : ℝ) ^ n * Real.exp (3 * β * sys.bondWeight) := by
  have hε : 0 ≤ β / (M : ℝ) := div_nonneg hβ (Nat.cast_nonneg M)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simpa [mul_div_cancel₀ β hM_ne] using norm_trotterPartFn_le hsys hε hM hy

end SizeBounds

section OneStepBounds

variable {n : ℕ}

private theorem norm_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ∀ k : ℕ, ‖A ^ k‖ ≤ ‖A‖ ^ k
  | 0 => by simpa using Matrix.l2_opNorm_one_le
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le A k) (norm_nonneg A))

private theorem norm_list_sum_le (As : List (QubitMat n)) :
    ‖As.sum‖ ≤ (As.map norm).sum := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h hexp.le
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg, inv_mul_cancel₀ hexp.ne'] at hmul
  linarith

private theorem exp_sub_one_sub_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp x - 1 - x ≤ Real.exp y - 1 - y := by
  have hex : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hediff : y - x ≤ Real.exp (y - x) - 1 := by linarith [Real.add_one_le_exp (y - x)]
  have hmul : y - x ≤ Real.exp x * (Real.exp (y - x) - 1) := by
    calc
      y - x = 1 * (y - x) := (one_mul _).symm
      _ ≤ Real.exp x * (Real.exp (y - x) - 1) := mul_le_mul hex hediff hdiff (Real.exp_pos _).le
  have hexp_eq : Real.exp x * (Real.exp (y - x) - 1) = Real.exp y - Real.exp x := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  rw [hexp_eq] at hmul
  linarith

private theorem exp_sub_one_sub_le_half_sq_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ (x ^ 2 / 2) * Real.exp x := by
  have hsum : Summable fun m : ℕ ↦ x ^ m / (m.factorial : ℝ) :=
    Real.summable_pow_div_factorial x
  have hexp : Real.exp x = 1 + x + ∑' k : ℕ, x ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    have hsplit := hsum.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hsplit
    exact hsplit.symm
  have htsum_tail : Summable fun k : ℕ ↦ x ^ (k + 2) / ((k + 2).factorial : ℝ) :=
    (summable_nat_add_iff 2).mpr hsum
  have htsum_rhs : Summable fun k : ℕ ↦ (x ^ 2 / 2) * (x ^ k / (k.factorial : ℝ)) :=
    hsum.mul_left (x ^ 2 / 2)
  have hle : ∀ k : ℕ,
      x ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ (x ^ 2 / 2) * (x ^ k / (k.factorial : ℝ)) := by
    intro k
    have h2k : 2 ≤ (k + 2) * (k + 1) := by nlinarith
    have hfac : (2 * k.factorial : ℕ) ≤ (k + 2).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      calc
        2 * k.factorial ≤ ((k + 2) * (k + 1)) * k.factorial := Nat.mul_le_mul_right _ h2k
        _ = (k + 2) * ((k + 1) * k.factorial) := by ring
    have hfac_r : 2 * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast hfac
    have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (2 * (k.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hfac_r
    calc
      x ^ (k + 2) / ((k + 2).factorial : ℝ)
          = (x ^ 2 * x ^ k) * ((k + 2).factorial : ℝ)⁻¹ := by
            rw [pow_add, mul_comm (x ^ k) (x ^ 2)]; ring
      _ ≤ (x ^ 2 * x ^ k) * (2 * (k.factorial : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (x ^ 2 / 2) * (x ^ k / (k.factorial : ℝ)) := by ring
  have hrhs_eq : (x ^ 2 / 2) * Real.exp x =
      ∑' k : ℕ, (x ^ 2 / 2) * (x ^ k / (k.factorial : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, tsum_mul_left]
  calc
    Real.exp x - 1 - x = ∑' k : ℕ, x ^ (k + 2) / ((k + 2).factorial : ℝ) := by
          rw [hexp]; ring
    _ ≤ ∑' k : ℕ, (x ^ 2 / 2) * (x ^ k / (k.factorial : ℝ)) :=
          htsum_tail.tsum_le_tsum hle htsum_rhs
    _ = (x ^ 2 / 2) * Real.exp x := hrhs_eq.symm

private theorem norm_exp_sub_one_sub_le (X : QubitMat n) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖ := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  have hsum_real : Summable fun m : ℕ ↦ ‖X‖ ^ m / (m.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖X‖
  have hsum_norm : Summable fun m : ℕ ↦ ‖((m.factorial : ℝ)⁻¹ : ℝ) • X ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_real
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le X m) (by positivity)
  have hsum_mat : Summable fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ : ℝ) • X ^ m :=
    hsum_norm.of_norm
  have hexp_eq : NormedSpace.exp X = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ : ℝ) • X ^ m := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsplit := hsum_mat.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_one, Nat.factorial_one] at hsplit
  have hsub : NormedSpace.exp X - (1 + X) =
      ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹ : ℝ) • X ^ (k + 2) := by
    rw [hexp_eq, ← hsplit]
    abel
  have hsum_tail_norm : Summable fun k : ℕ ↦ ‖(((k + 2).factorial : ℝ)⁻¹ : ℝ) • X ^ (k + 2)‖ :=
    (summable_nat_add_iff 2).mpr hsum_norm
  have hsum_tail_real : Summable fun k : ℕ ↦ ‖X‖ ^ (k + 2) / ((k + 2).factorial : ℝ) :=
    (summable_nat_add_iff 2).mpr hsum_real
  have hexp_r :
      Real.exp ‖X‖ = 1 + ‖X‖ + ∑' k : ℕ, ‖X‖ ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    have hsp := hsum_real.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hsp
    exact hsp.symm
  calc
    ‖NormedSpace.exp X - (1 + X)‖
        = ‖∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹ : ℝ) • X ^ (k + 2)‖ := by rw [hsub]
    _ ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℝ)⁻¹ : ℝ) • X ^ (k + 2)‖ :=
          norm_tsum_le_tsum_norm hsum_tail_norm
    _ ≤ ∑' k : ℕ, ‖X‖ ^ (k + 2) / ((k + 2).factorial : ℝ) := by
          refine hsum_tail_norm.tsum_le_tsum (fun k ↦ ?_) hsum_tail_real
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (norm_pow_le X (k + 2)) (by positivity)
    _ = Real.exp ‖X‖ - 1 - ‖X‖ := by rw [hexp_r]; ring

private theorem norm_list_exp_prod_le {ε : ℝ} (hε : 0 ≤ ε) (As : List (QubitMat n)) :
    ‖(As.map fun A ↦ NormedSpace.exp (-(ε : ℂ) • A)).prod‖ ≤
      Real.exp (ε * (As.map norm).sum) := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  have h1 : ‖(1 : QubitMat n)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  induction As with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, mul_zero, Real.exp_zero]
    exact h1
  | cons A As ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add, Real.exp_add]
    have hA : ‖NormedSpace.exp (-(ε : ℂ) • A)‖ ≤ Real.exp (ε * ‖A‖) := by
      have hnorm : ‖-(ε : ℂ) • A‖ = ε * ‖A‖ := by
        rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
      exact (TauCeti.norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr hnorm.le)
    exact (norm_mul_le _ _).trans (mul_le_mul hA ih (norm_nonneg _) (Real.exp_pos _).le)

private theorem norm_list_exp_prod_sub_one_sub_sum_le {ε : ℝ} (hε : 0 ≤ ε)
    (As : List (QubitMat n)) :
    ‖(As.map fun A ↦ NormedSpace.exp (-(ε : ℂ) • A)).prod - (1 - (ε : ℂ) • As.sum)‖ ≤
      Real.exp (ε * (As.map norm).sum) - 1 - ε * (As.map norm).sum := by
  induction As with
  | nil => simp
  | cons A As ih =>
    set P_A := NormedSpace.exp (-(ε : ℂ) • A)
    set P_B := (As.map fun B ↦ NormedSpace.exp (-(ε : ℂ) • B)).prod
    set x : QubitMat n := (ε : ℂ) • A
    set y : QubitMat n := (ε : ℂ) • As.sum
    set R_A := P_A - (1 - x)
    set R_B := P_B - (1 - y)
    set a : ℝ := ε * ‖A‖
    set b : ℝ := ε * (As.map norm).sum
    have ha : 0 ≤ a := mul_nonneg hε (norm_nonneg _)
    have hb : 0 ≤ b := mul_nonneg hε (List.sum_nonneg fun r hr ↦ by
      obtain ⟨B, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg _)
    have hRA : ‖R_A‖ ≤ Real.exp a - 1 - a := by
      have h := norm_exp_sub_one_sub_le (-(ε : ℂ) • A)
      have hnorm : ‖-(ε : ℂ) • A‖ = a := by
        rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
      rw [hnorm,
        show (1 : QubitMat n) + (-(ε : ℂ) • A) = 1 - x by rw [sub_eq_add_neg, neg_smul]] at h
      exact h
    have hPB : ‖P_B‖ ≤ Real.exp b := norm_list_exp_prod_le hε As
    have hx_norm : ‖x‖ = a := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
    have hy_norm : ‖y‖ ≤ b := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left (norm_list_sum_le As) hε
    have hxy_sum : x + y = (ε : ℂ) • (A :: As).sum := by
      dsimp only [x, y]
      rw [List.sum_cons, smul_add]
    have hid : P_A * P_B - (1 - (ε : ℂ) • (A :: As).sum) =
        R_A * P_B + (1 - x) * R_B + x * y := by
      rw [← hxy_sum]
      dsimp only [R_A, R_B]
      noncomm_ring
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add]
    change ‖P_A * P_B - (1 - (ε : ℂ) • (A :: As).sum)‖ ≤
      Real.exp (a + b) - 1 - (a + b)
    rw [hid]
    have h1x : ‖(1 : QubitMat n) - x‖ ≤ 1 + a := by
      calc
        ‖(1 : QubitMat n) - x‖ ≤ ‖(1 : QubitMat n)‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ 1 + a := add_le_add Matrix.l2_opNorm_one_le hx_norm.le
    have hRa_nonneg : 0 ≤ Real.exp a - 1 - a := by linarith [Real.add_one_le_exp a]
    have hRb_nonneg : 0 ≤ Real.exp b - 1 - b := by linarith [Real.add_one_le_exp b]
    calc
      ‖R_A * P_B + (1 - x) * R_B + x * y‖
          ≤ ‖R_A * P_B + (1 - x) * R_B‖ + ‖x * y‖ := norm_add_le _ _
      _ ≤ (‖R_A * P_B‖ + ‖(1 - x) * R_B‖) + ‖x * y‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖R_A‖ * ‖P_B‖ + ‖1 - x‖ * ‖R_B‖ + ‖x‖ * ‖y‖ :=
            add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (norm_mul_le _ _)
      _ ≤ (Real.exp a - 1 - a) * Real.exp b + (1 + a) * (Real.exp b - 1 - b) + a * b := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul hRA hPB (norm_nonneg _) hRa_nonneg
            · exact mul_le_mul h1x ih (norm_nonneg _) (by positivity)
            · rw [hx_norm]; exact mul_le_mul_of_nonneg_left hy_norm ha
      _ = Real.exp (a + b) - 1 - (a + b) := by
            rw [Real.exp_add]; ring

private theorem trotterStep_eq_list_prod (sys : TwoQubitSystem n) (ε h : ℝ) :
    let As : List (QubitMat n) :=
      (sys.bonds.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b) ++
        [-(h : ℂ) • totalZ n] ++
        (sys.bonds.reverse.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b)
    trotterStep sys ε h = (As.map fun A ↦ NormedSpace.exp (-(ε : ℂ) • A)).prod := by
  intro As
  have hbond : ∀ b : TwoQubitBond n,
      NormedSpace.exp (-(ε : ℂ) • ((1 / 2 : ℂ) • bondHamiltonian b)) = bondHalfStep b ε := by
    intro b
    rw [bondHalfStep_def, smul_smul]
    congr 2; ring
  have hmid : NormedSpace.exp (-(ε : ℂ) • (-(h : ℂ) • totalZ n)) = fieldStepOp n ε h := by
    rw [fieldStepOp_def, smul_smul]
    congr 2; ring
  have hrev : (trotterHalfStep sys ε)ᴴ = (sys.bonds.reverse.map fun b ↦ bondHalfStep b ε).prod := by
    rw [trotterHalfStep_def, Matrix.conjTranspose_list_prod, List.map_map, ← List.map_reverse]
    congr 1
    refine List.map_congr_left fun b _ ↦ (isHermitian_bondHalfStep b ε).eq
  rw [trotterStep_def, hrev]
  simp only [As, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.map_map, Function.comp_def, hbond, hmid, trotterHalfStep_def,
    mul_assoc]

private theorem sum_trotterStep_generators (sys : TwoQubitSystem n) (h : ℝ) :
    let As : List (QubitMat n) :=
      (sys.bonds.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b) ++
        [-(h : ℂ) • totalZ n] ++
        (sys.bonds.reverse.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b)
    As.sum = fieldHamiltonian sys h := by
  intro As
  have hhalf : ∀ bs : List (TwoQubitBond n),
      (bs.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b).sum =
        (1 / 2 : ℂ) • (bs.map bondHamiltonian).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, smul_add]
  have hrev : (sys.bonds.reverse.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b).sum =
      (sys.bonds.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b).sum := by
    rw [List.map_reverse, List.sum_reverse]
  simp only [As, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hrev, hhalf,
    ← TwoQubitSystem.hamiltonian_def, fieldHamiltonian_def]
  rw [add_right_comm, ← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul, neg_smul,
    sub_eq_add_neg]

private theorem norm_sum_trotterStep_generators_le {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) {h : ℝ} (hh : 0 ≤ h) :
    let As : List (QubitMat n) :=
      (sys.bonds.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b) ++
        [-(h : ℂ) • totalZ n] ++
        (sys.bonds.reverse.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b)
    (As.map norm).sum ≤ gammaBound sys h := by
  intro As
  have hhalf : ∀ bs : List (TwoQubitBond n),
      (∀ b ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b.coupling) →
      (bs.map fun b ↦ ‖(1 / 2 : ℂ) • bondHamiltonian b‖).sum ≤
        (3 / 2 : ℝ) * (bs.map fun b ↦ b.coupling.wz).sum := by
    intro bs hbs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hb_le : ‖(1 / 2 : ℂ) • bondHamiltonian b‖ ≤ (3 / 2 : ℝ) * b.coupling.wz := by
        rw [norm_smul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          (1 / 2 : ℝ) * ‖bondHamiltonian b‖ ≤ (1 / 2 : ℝ) * (3 * b.coupling.wz) := by
                gcongr; exact norm_bondHamiltonian_le (hbs b List.mem_cons_self)
          _ = (3 / 2 : ℝ) * b.coupling.wz := by ring
      have ih' := ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
      exact add_le_add hb_le ih'
  have hrev : (sys.bonds.reverse.map fun b ↦ ‖(1 / 2 : ℂ) • bondHamiltonian b‖).sum =
      (sys.bonds.map fun b ↦ ‖(1 / 2 : ℂ) • bondHamiltonian b‖).sum := by
    rw [List.map_reverse, List.sum_reverse]
  have hZ : ‖-(h : ℂ) • totalZ n‖ ≤ (n : ℝ) * h := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_totalZ_le n) hh
  have h1 := hhalf sys.bonds (sys.isLeeYang_iff.mp hsys)
  rw [← TwoQubitSystem.bondWeight_def] at h1
  simp only [As, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, hrev, List.map_map, Function.comp_def, gammaBound_def]
  linarith

/-- One-step Trotter approximation error bound `‖S_ε - exp(-ε H_h)‖ ≤ 2 ε² Γ²`
under `ε Γ ≤ 1 / 2`. -/
theorem norm_trotterStep_sub_exp_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) (hΓ : ε * gammaBound sys h ≤ 1 / 2) :
    ‖trotterStep sys ε h - NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h)‖ ≤
      2 * ε ^ 2 * (gammaBound sys h) ^ 2 := by
  let As : List (QubitMat n) :=
    (sys.bonds.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b) ++
      [-(h : ℂ) • totalZ n] ++
      (sys.bonds.reverse.map fun b ↦ (1 / 2 : ℂ) • bondHamiltonian b)
  set Γ := gammaBound sys h
  have hΓ_nonneg : 0 ≤ Γ := gammaBound_nonneg hsys hh
  have hεΓ_nonneg : 0 ≤ ε * Γ := mul_nonneg hε hΓ_nonneg
  have hσ_nonneg : 0 ≤ (As.map norm).sum :=
    List.sum_nonneg fun r hr ↦ by
      obtain ⟨A, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg _
  have hσ_le : (As.map norm).sum ≤ Γ := norm_sum_trotterStep_generators_le hsys hh
  have hS : ‖trotterStep sys ε h - (1 - (ε : ℂ) • fieldHamiltonian sys h)‖ ≤
      Real.exp (ε * Γ) - 1 - ε * Γ := by
    rw [trotterStep_eq_list_prod sys ε h, ← sum_trotterStep_generators sys h]
    exact (norm_list_exp_prod_sub_one_sub_sum_le hε As).trans
      (exp_sub_one_sub_mono (mul_nonneg hε hσ_nonneg) (mul_le_mul_of_nonneg_left hσ_le hε))
  have hT : ‖NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h) -
        (1 - (ε : ℂ) • fieldHamiltonian sys h)‖ ≤
      Real.exp (ε * Γ) - 1 - ε * Γ := by
    have hnorm : ‖-(ε : ℂ) • fieldHamiltonian sys h‖ = ε * ‖fieldHamiltonian sys h‖ := by
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
    have hle := norm_exp_sub_one_sub_le (-(ε : ℂ) • fieldHamiltonian sys h)
    rw [hnorm, show (1 : QubitMat n) + (-(ε : ℂ) • fieldHamiltonian sys h) =
      1 - (ε : ℂ) • fieldHamiltonian sys h by rw [sub_eq_add_neg, neg_smul]] at hle
    exact hle.trans (exp_sub_one_sub_mono (mul_nonneg hε (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_fieldHamiltonian_le hsys hh) hε))
  have htail : Real.exp (ε * Γ) - 1 - ε * Γ ≤ ε ^ 2 * Γ ^ 2 := by
    calc
      Real.exp (ε * Γ) - 1 - ε * Γ ≤ ((ε * Γ) ^ 2 / 2) * Real.exp (ε * Γ) :=
            exp_sub_one_sub_le_half_sq_mul_exp hεΓ_nonneg
      _ ≤ ((ε * Γ) ^ 2 / 2) * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΓ) (by positivity)
      _ ≤ ((ε * Γ) ^ 2 / 2) * 2 :=
            mul_le_mul_of_nonneg_left exp_half_le_two (by positivity)
      _ = ε ^ 2 * Γ ^ 2 := by ring
  calc
    ‖trotterStep sys ε h - NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h)‖
        = ‖(trotterStep sys ε h - (1 - (ε : ℂ) • fieldHamiltonian sys h)) -
            (NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h) -
              (1 - (ε : ℂ) • fieldHamiltonian sys h))‖ := by
          congr 1; abel
    _ ≤ ‖trotterStep sys ε h - (1 - (ε : ℂ) • fieldHamiltonian sys h)‖ +
          ‖NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h) -
            (1 - (ε : ℂ) • fieldHamiltonian sys h)‖ := norm_sub_le _ _
    _ ≤ (Real.exp (ε * Γ) - 1 - ε * Γ) + (Real.exp (ε * Γ) - 1 - ε * Γ) :=
          add_le_add hS hT
    _ ≤ ε ^ 2 * Γ ^ 2 + ε ^ 2 * Γ ^ 2 := add_le_add htail htail
    _ = 2 * ε ^ 2 * Γ ^ 2 := by ring

private theorem norm_pow_comm_le (A Z : QubitMat n) :
    ∀ k : ℕ, ‖A ^ (k + 1) * Z - Z * A ^ (k + 1)‖ ≤
      ((k + 1 : ℕ) : ℝ) * ‖A‖ ^ k * ‖A * Z - Z * A‖
  | 0 => by simp
  | k + 1 => by
    have hid : A ^ (k + 2) * Z - Z * A ^ (k + 2) =
        A * (A ^ (k + 1) * Z - Z * A ^ (k + 1)) + (A * Z - Z * A) * A ^ (k + 1) := by
      rw [pow_succ']; noncomm_ring
    have hpow : ‖A ^ (k + 1)‖ ≤ ‖A‖ ^ (k + 1) := norm_pow_le A (k + 1)
    rw [hid]
    calc
      ‖A * (A ^ (k + 1) * Z - Z * A ^ (k + 1)) + (A * Z - Z * A) * A ^ (k + 1)‖
          ≤ ‖A‖ * ‖A ^ (k + 1) * Z - Z * A ^ (k + 1)‖ + ‖A * Z - Z * A‖ * ‖A ^ (k + 1)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖A‖ * (((k + 1 : ℕ) : ℝ) * ‖A‖ ^ k * ‖A * Z - Z * A‖) +
            ‖A * Z - Z * A‖ * ‖A‖ ^ (k + 1) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (norm_pow_comm_le A Z k) (norm_nonneg A))
              (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
      _ = ((k + 2 : ℕ) : ℝ) * ‖A‖ ^ (k + 1) * ‖A * Z - Z * A‖ := by
            push_cast; rw [pow_succ']; ring

private theorem norm_exp_comm_le (A Z : QubitMat n) :
    ‖NormedSpace.exp A * Z - Z * NormedSpace.exp A‖ ≤ ‖A * Z - Z * A‖ * Real.exp ‖A‖ := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  have hsum_real : Summable fun m : ℕ ↦ ‖A‖ ^ m / (m.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖A‖
  have hsum_norm : Summable fun m : ℕ ↦ ‖((m.factorial : ℝ)⁻¹ : ℝ) • A ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_real
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le A m) (by positivity)
  have hsum_mat : Summable fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ : ℝ) • A ^ m :=
    hsum_norm.of_norm
  have hexp_eq : NormedSpace.exp A = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ : ℝ) • A ^ m :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) A
  let cR : QubitMat n →L[ℝ] QubitMat n := (ContinuousLinearMap.mul ℝ (QubitMat n)).flip Z
  let cL : QubitMat n →L[ℝ] QubitMat n := ContinuousLinearMap.mul ℝ (QubitMat n) Z
  have hmulR : NormedSpace.exp A * Z = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ : ℝ) • (A ^ m * Z) := by
    change cR (NormedSpace.exp A) = _
    rw [hexp_eq, cR.map_tsum hsum_mat]
    congr 1; ext m; simp [cR]
  have hmulL : Z * NormedSpace.exp A = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ : ℝ) • (Z * A ^ m) := by
    change cL (NormedSpace.exp A) = _
    rw [hexp_eq, cL.map_tsum hsum_mat]
    congr 1; ext m; simp [cL]
  have hsumR : Summable fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ : ℝ) • (A ^ m * Z) := by
    simpa [cR, smul_mul_assoc] using cR.summable hsum_mat
  have hsumL : Summable fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ : ℝ) • (Z * A ^ m) := by
    simpa [cL, mul_smul_comm] using cL.summable hsum_mat
  have hcomm_sum : NormedSpace.exp A * Z - Z * NormedSpace.exp A =
      ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹ : ℝ) • (A ^ (k + 1) * Z - Z * A ^ (k + 1)) := by
    rw [hmulR, hmulL, ← hsumR.tsum_sub hsumL]
    have hsum_sub : Summable fun m : ℕ ↦
        ((m.factorial : ℝ)⁻¹ : ℝ) • (A ^ m * Z) - ((m.factorial : ℝ)⁻¹ : ℝ) • (Z * A ^ m) :=
      hsumR.sub hsumL
    have hsplit := hsum_sub.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, one_mul, mul_one, sub_self, zero_add] at hsplit
    rw [← hsplit]
    refine tsum_congr fun k ↦ (smul_sub _ _ _).symm
  have hsum_rhs : Summable fun k : ℕ ↦ ‖A * Z - Z * A‖ * (‖A‖ ^ k / (k.factorial : ℝ)) :=
    hsum_real.mul_left ‖A * Z - Z * A‖
  have hterm : ∀ k : ℕ,
      ‖(((k + 1).factorial : ℝ)⁻¹ : ℝ) • (A ^ (k + 1) * Z - Z * A ^ (k + 1))‖ ≤
        ‖A * Z - Z * A‖ * (‖A‖ ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      ((k + 1).factorial : ℝ)⁻¹ * ‖A ^ (k + 1) * Z - Z * A ^ (k + 1)‖
          ≤ ((k + 1).factorial : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * ‖A‖ ^ k * ‖A * Z - Z * A‖) :=
            mul_le_mul_of_nonneg_left (norm_pow_comm_le A Z k) (by positivity)
      _ = ‖A * Z - Z * A‖ * (‖A‖ ^ k / (k.factorial : ℝ)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hk1]
  have htail_norm : Summable fun k : ℕ ↦
      ‖(((k + 1).factorial : ℝ)⁻¹ : ℝ) • (A ^ (k + 1) * Z - Z * A ^ (k + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_rhs
  have hexp_rhs : ‖A * Z - Z * A‖ * Real.exp ‖A‖ =
      ∑' k : ℕ, ‖A * Z - Z * A‖ * (‖A‖ ^ k / (k.factorial : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, tsum_mul_left]
  rw [hcomm_sum, hexp_rhs]
  exact (norm_tsum_le_tsum_norm htail_norm).trans (htail_norm.tsum_le_tsum hterm hsum_rhs)

private theorem norm_trotterHalfStep_comm_pauliZProd_le (S : Finset (Fin n)) {ε : ℝ}
    (hε : 0 ≤ ε) : ∀ bs : List (TwoQubitBond n),
    (∀ b ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b.coupling) →
    ‖(bs.map fun b ↦ bondHalfStep b ε).prod * pauliZProd S -
        pauliZProd S * (bs.map fun b ↦ bondHalfStep b ε).prod‖ ≤
      2 * ε * (bs.map fun b ↦ b.coupling.wz).sum *
        Real.exp ((3 / 2 : ℝ) * ε * (bs.map fun b ↦ b.coupling.wz).sum)
  | [], _ => by simp
  | b :: bs, hbs => by
    have hb : Papers.arxiv_2607_10765.IsLeeYang b.coupling := hbs b List.mem_cons_self
    have hbs' : ∀ b' ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b'.coupling :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have ih := norm_trotterHalfStep_comm_pauliZProd_le S hε bs hbs'
    set B := bondHalfStep b ε
    set L := (bs.map fun b' ↦ bondHalfStep b' ε).prod
    set Z := pauliZProd S
    set w := b.coupling.wz
    set W := (bs.map fun b' ↦ b'.coupling.wz).sum
    have hw : 0 ≤ w := hb.wz_nonneg
    have hW : 0 ≤ W := List.sum_nonneg fun r hr ↦ by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hr
      exact (hbs' b' hb').wz_nonneg
    have hB : ‖B‖ ≤ Real.exp ((3 / 2 : ℝ) * ε * w) := by
      simpa [abs_of_nonneg hε] using norm_bondHalfStep_le hb ε
    have hL : ‖L‖ ≤ Real.exp ((3 / 2 : ℝ) * ε * W) := by
      have htmp : ∀ l : List (TwoQubitBond n),
          (∀ b' ∈ l, Papers.arxiv_2607_10765.IsLeeYang b'.coupling) →
          ‖(l.map fun b' ↦ bondHalfStep b' ε).prod‖ ≤
            Real.exp ((3 / 2 : ℝ) * ε * (l.map fun b' ↦ b'.coupling.wz).sum) := fun l hl ↦ by
        induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add, Real.exp_add]
          have hx := norm_bondHalfStep_le (hl x List.mem_cons_self) ε
          rw [abs_of_nonneg hε] at hx
          have ihx' := ihx fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
          exact (norm_mul_le _ _).trans (mul_le_mul hx ihx' (norm_nonneg _) (Real.exp_pos _).le)
      exact htmp bs hbs'
    have hBZ : ‖B * Z - Z * B‖ ≤ 2 * ε * w * Real.exp ((3 / 2 : ℝ) * ε * w) := by
      rw [show B = NormedSpace.exp (-(ε / 2 : ℂ) • bondHamiltonian b) from bondHalfStep_def b ε]
      have hcommA : ‖(-(ε / 2 : ℂ) • bondHamiltonian b) * Z -
          Z * (-(ε / 2 : ℂ) • bondHamiltonian b)‖ ≤ 2 * ε * w := by
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, norm_neg,
          show (ε / 2 : ℂ) = ((ε / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          (ε / 2) * ‖bondHamiltonian b * Z - Z * bondHamiltonian b‖
              ≤ (ε / 2) * (4 * w) :=
                mul_le_mul_of_nonneg_left (norm_comm_bondHamiltonian_pauliZProd_le hb S)
                  (by positivity)
          _ = 2 * ε * w := by ring
      have hnormA : ‖-(ε / 2 : ℂ) • bondHamiltonian b‖ ≤ (3 / 2 : ℝ) * ε * w := by
        rw [norm_smul, norm_neg, show (ε / 2 : ℂ) = ((ε / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          (ε / 2) * ‖bondHamiltonian b‖ ≤ (ε / 2) * (3 * w) :=
                mul_le_mul_of_nonneg_left (norm_bondHamiltonian_le hb) (by positivity)
          _ = (3 / 2 : ℝ) * ε * w := by ring
      exact (norm_exp_comm_le _ Z).trans (mul_le_mul hcommA (Real.exp_le_exp.mpr hnormA)
        (Real.exp_pos _).le (by positivity))
    have hid : (B * L) * Z - Z * (B * L) = B * (L * Z - Z * L) + (B * Z - Z * B) * L := by
      noncomm_ring
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change ‖(B * L) * Z - Z * (B * L)‖ ≤
      2 * ε * (w + W) * Real.exp ((3 / 2 : ℝ) * ε * (w + W))
    rw [hid]
    calc
      ‖B * (L * Z - Z * L) + (B * Z - Z * B) * L‖
          ≤ ‖B * (L * Z - Z * L)‖ + ‖(B * Z - Z * B) * L‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖L * Z - Z * L‖ + ‖B * Z - Z * B‖ * ‖L‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ Real.exp ((3 / 2 : ℝ) * ε * w) *
              (2 * ε * W * Real.exp ((3 / 2 : ℝ) * ε * W)) +
            (2 * ε * w * Real.exp ((3 / 2 : ℝ) * ε * w)) *
              Real.exp ((3 / 2 : ℝ) * ε * W) :=
            add_le_add
              (mul_le_mul hB ih (norm_nonneg _) (Real.exp_pos _).le)
              (mul_le_mul hBZ hL (norm_nonneg _) (by positivity))
      _ = 2 * ε * (w + W) * Real.exp ((3 / 2 : ℝ) * ε * (w + W)) := by
            rw [show (3 / 2 : ℝ) * ε * (w + W) = 3 / 2 * ε * w + 3 / 2 * ε * W by ring,
              Real.exp_add]
            ring

/-- Sharper conjugated-insertion bound `‖L Z_S L⁻¹ - Z_S‖ ≤ 5 ε W` under `3 ε W ≤ 1 / 2`. -/
theorem norm_conjPauliZProd_sub_le_of_bondWeight {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (S : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) (hW : 3 * ε * sys.bondWeight ≤ 1 / 2) :
    ‖conjPauliZProd sys S ε - pauliZProd S‖ ≤ 5 * ε * sys.bondWeight := by
  let L := trotterHalfStep sys ε
  let L_inv := trotterHalfStepInv sys ε
  let Z := pauliZProd S
  have hW_nonneg : 0 ≤ sys.bondWeight := hsys.bondWeight_nonneg
  have hid : conjPauliZProd sys S ε - Z = (L * Z - Z * L) * L_inv := by
    rw [conjPauliZProd_def, sub_mul, mul_assoc Z L L_inv, trotterHalfStep_mul_inv, mul_one]
  have hcomm : ‖L * Z - Z * L‖ ≤
      2 * ε * sys.bondWeight * Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) := by
    simpa [L, trotterHalfStep_def, TwoQubitSystem.bondWeight_def] using
      norm_trotterHalfStep_comm_pauliZProd_le S hε sys.bonds (sys.isLeeYang_iff.mp hsys)
  have hLinv : ‖L_inv‖ ≤ Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) := by
    simpa [L_inv, abs_of_nonneg hε] using norm_trotterHalfStepInv_le hsys ε
  rw [hid]
  calc
    ‖(L * Z - Z * L) * L_inv‖ ≤ ‖L * Z - Z * L‖ * ‖L_inv‖ := norm_mul_le _ _
    _ ≤ (2 * ε * sys.bondWeight * Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight)) *
          Real.exp ((3 / 2 : ℝ) * ε * sys.bondWeight) :=
          mul_le_mul hcomm hLinv (norm_nonneg _) (by positivity)
    _ = 2 * ε * sys.bondWeight * Real.exp (3 * ε * sys.bondWeight) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * ε * sys.bondWeight * Real.exp (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hW) (by positivity)
    _ ≤ 2 * ε * sys.bondWeight * 2 :=
          mul_le_mul_of_nonneg_left exp_half_le_two (by positivity)
    _ ≤ 5 * ε * sys.bondWeight := by
          nlinarith [mul_nonneg hε hW_nonneg]

/-- Conjugated-insertion error bound `‖L Z_S L⁻¹ - Z_S‖ ≤ 5 ε W` under `ε Γ ≤ 1 / 2`. -/
theorem norm_conjPauliZProd_sub_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (S : Finset (Fin n)) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hΓ : ε * gammaBound sys h ≤ 1 / 2) :
    ‖conjPauliZProd sys S ε - pauliZProd S‖ ≤ 5 * ε * sys.bondWeight := by
  have hW : 3 * ε * sys.bondWeight ≤ 1 / 2 := by
    calc
      3 * ε * sys.bondWeight ≤ ε * (3 * sys.bondWeight + (n : ℝ) * h) := by
            nlinarith [mul_nonneg hε (Nat.cast_nonneg n), hh]
      _ = ε * gammaBound sys h := by rw [gammaBound_def]
      _ ≤ 1 / 2 := hΓ
  exact norm_conjPauliZProd_sub_le_of_bondWeight hsys S hε hW

end OneStepBounds

section WeylRatioAndPosSemidef

private theorem eigenvalues_ge_of_sub_smul_one_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) {b : ℝ} (hPb : (P - (b : ℂ) • 1).PosSemidef)
    (j : ι) : b ≤ hP.eigenvalues j := by
  let v : ι → ℂ := ⇑(hP.eigenvectorBasis j)
  have hortho : (star v ⬝ᵥ v) = 1 := by
    have hinner : ⟪hP.eigenvectorBasis j, hP.eigenvectorBasis j⟫_ℂ = 1 := by
      have hite := orthonormal_iff_ite.mp hP.eigenvectorBasis.orthonormal j j
      simp only [↓reduceIte] at hite
      exact hite
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact hinner
  have hnonneg : 0 ≤ RCLike.re (star v ⬝ᵥ ((P - (b : ℂ) • 1) *ᵥ v)) :=
    hPb.re_dotProduct_nonneg v
  have heig : hP.eigenvalues j = RCLike.re (star v ⬝ᵥ (P *ᵥ v)) := hP.eigenvalues_eq j
  have hcalc : star v ⬝ᵥ ((P - (b : ℂ) • 1) *ᵥ v) =
      star v ⬝ᵥ (P *ᵥ v) - (b : ℂ) * (star v ⬝ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  rw [hcalc, hortho, mul_one, map_sub] at hnonneg
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hnonneg
  rw [RCLike.re_to_complex] at heig
  linarith

private theorem eigenvalues₀_ge_of_sub_smul_one_posSemidef {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P.IsHermitian) {b : ℝ}
    (hPb : (P - (b : ℂ) • 1).PosSemidef) (i : Fin (Fintype.card ι)) :
    b ≤ hP.eigenvalues₀ i := by
  rw [← hP.eigenvalues_apply_equivOfCardEq i]
  exact eigenvalues_ge_of_sub_smul_one_posSemidef hP hPb _

/-- For a Hermitian matrix `P`, `Tr[P^N]` has zero imaginary part. -/
theorem im_trace_pow_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (N : ℕ) : (P ^ N).trace.im = 0 := by
  rw [hP.trace_pow_eq_sum_eigenvalues_pow N, Complex.im_sum]
  change (∑ j : ι, ((hP.eigenvalues j : ℂ) ^ N).im) = 0
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

private theorem re_trace_pow_eq_sum_eigenvalues₀_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (N : ℕ) :
    RCLike.re (P ^ N).trace = ∑ i : Fin (Fintype.card ι), (hP.eigenvalues₀ i) ^ N := by
  rw [hP.trace_pow_eq_sum_eigenvalues_pow N, RCLike.re_to_complex, Complex.re_sum]
  change (∑ j : ι, ((hP.eigenvalues j : ℂ) ^ N).re) = _
  have hre : (∑ j : ι, ((hP.eigenvalues j : ℂ) ^ N).re) = ∑ j : ι, hP.eigenvalues j ^ N := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre]
  symm
  refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) _ _
    fun i ↦ ?_
  rw [hP.eigenvalues_apply_equivOfCardEq i]

/-- If `P ⪰ b • 1` with `0 < b` on a nonempty finite index type, then `0 < Re Tr[P^N]`. -/
theorem re_trace_pow_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) {b : ℝ} (hb : 0 < b)
    (hPb : (P - (b : ℂ) • 1).PosSemidef) (N : ℕ) :
    0 < (P ^ N).trace.re := by
  change 0 < RCLike.re (P ^ N).trace
  rw [re_trace_pow_eq_sum_eigenvalues₀_pow hP N]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  exact pow_pos (lt_of_lt_of_le hb (eigenvalues₀_ge_of_sub_smul_one_posSemidef hP hPb i)) N

/-- Weyl trace-ratio bound: if `P, Q ⪰ b • 1` with `b > 0` and `‖P - Q‖ ≤ η`, then for `δ = η / b`
and every `N ≥ 1`, `exp(-N δ) ≤ (1 + δ)^(-N) ≤ Tr[P^N] / Tr[Q^N] ≤ (1 + δ)^N ≤ exp(N δ)`. -/
theorem trace_pow_ratio_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P Q : Matrix ι ι ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) {b η : ℝ} (hb : 0 < b)
    (hPb : (P - (b : ℂ) • 1).PosSemidef) (hQb : (Q - (b : ℂ) • 1).PosSemidef)
    (hPQ : ‖P - Q‖ ≤ η) {N : ℕ} (_hN : 1 ≤ N) :
    let δ := η / b
    Real.exp (-(N : ℝ) * δ) ≤ (1 + δ) ^ (-(N : ℤ)) ∧
      (1 + δ) ^ (-(N : ℤ)) ≤ RCLike.re (P ^ N).trace / RCLike.re (Q ^ N).trace ∧
      RCLike.re (P ^ N).trace / RCLike.re (Q ^ N).trace ≤ (1 + δ) ^ N ∧
      (1 + δ) ^ N ≤ Real.exp ((N : ℝ) * δ) := by
  intro δ
  have hη : 0 ≤ η := (norm_nonneg (P - Q)).trans hPQ
  have hδ : 0 ≤ δ := div_nonneg hη hb.le
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hQP : ‖Q - P‖ ≤ η := by simpa [norm_sub_rev] using hPQ
  have hP_ge : ∀ i, b ≤ hP.eigenvalues₀ i := eigenvalues₀_ge_of_sub_smul_one_posSemidef hP hPb
  have hQ_ge : ∀ i, b ≤ hQ.eigenvalues₀ i := eigenvalues₀_ge_of_sub_smul_one_posSemidef hQ hQb
  have hP_pos_re : 0 < RCLike.re (P ^ N).trace := re_trace_pow_pos hP hb hPb N
  have hQ_pos_re : 0 < RCLike.re (Q ^ N).trace := re_trace_pow_pos hQ hb hQb N
  have htr_P_le : RCLike.re (P ^ N).trace ≤ (1 + δ) ^ N * RCLike.re (Q ^ N).trace := by
    rw [re_trace_pow_eq_sum_eigenvalues₀_pow hP N, re_trace_pow_eq_sum_eigenvalues₀_pow hQ N,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hweyl : hP.eigenvalues₀ i - hQ.eigenvalues₀ i ≤ η :=
      (le_abs_self _).trans ((hP.abs_eigenvalues₀_sub_le_norm hQ i).trans hPQ)
    have hη_le : η ≤ δ * hQ.eigenvalues₀ i := by
      rw [show η = δ * b by dsimp [δ]; field_simp [hb.ne']]
      exact mul_le_mul_of_nonneg_left (hQ_ge i) hδ
    have heig_le : hP.eigenvalues₀ i ≤ (1 + δ) * hQ.eigenvalues₀ i := by linarith
    have hpow := pow_le_pow_left₀ (hb.le.trans (hP_ge i)) heig_le N
    simpa [mul_pow] using hpow
  have htr_Q_le : RCLike.re (Q ^ N).trace ≤ (1 + δ) ^ N * RCLike.re (P ^ N).trace := by
    rw [re_trace_pow_eq_sum_eigenvalues₀_pow hQ N, re_trace_pow_eq_sum_eigenvalues₀_pow hP N,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hweyl : hQ.eigenvalues₀ i - hP.eigenvalues₀ i ≤ η :=
      (le_abs_self _).trans ((hQ.abs_eigenvalues₀_sub_le_norm hP i).trans hQP)
    have hη_le : η ≤ δ * hP.eigenvalues₀ i := by
      rw [show η = δ * b by dsimp [δ]; field_simp [hb.ne']]
      exact mul_le_mul_of_nonneg_left (hP_ge i) hδ
    have heig_le : hQ.eigenvalues₀ i ≤ (1 + δ) * hP.eigenvalues₀ i := by linarith
    have hpow := pow_le_pow_left₀ (hb.le.trans (hQ_ge i)) heig_le N
    simpa [mul_pow] using hpow
  have hpow_pos : 0 < (1 + δ) ^ N := pow_pos h1δ_pos N
  have hexp_bound : (1 + δ) ^ N ≤ Real.exp ((N : ℝ) * δ) := by
    have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    calc
      (1 + δ) ^ N ≤ (Real.exp δ) ^ N := pow_le_pow_left₀ h1δ_pos.le h1 N
      _ = Real.exp ((N : ℝ) * δ) := (Real.exp_nat_mul δ N).symm
  have hzpow : (1 + δ) ^ (-(N : ℤ)) = ((1 + δ) ^ N)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  refine ⟨?_, ?_, ?_, hexp_bound⟩
  · rw [hzpow, show -(N : ℝ) * δ = -((N : ℝ) * δ) by ring, Real.exp_neg]
    exact inv_anti₀ hpow_pos hexp_bound
  · rw [hzpow, le_div_iff₀ hQ_pos_re, inv_mul_le_iff₀ hpow_pos]
    exact htr_Q_le
  · exact (div_le_iff₀ hQ_pos_re).mpr htr_P_le

private theorem posSemidef_real_smul {ι : Type*}
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • A).PosSemidef := by
  classical
  have hsmul : (r : ℂ) • A = r • A := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact hA.smul hr

private theorem posSemidef_sub_of_le {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℂ} {c₁ c₂ : ℝ} (hA : (A - (c₁ : ℂ) • 1).PosSemidef) (hc : c₂ ≤ c₁) :
    (A - (c₂ : ℂ) • 1).PosSemidef := by
  have hpos : (((c₁ - c₂ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    posSemidef_real_smul Matrix.PosSemidef.one (sub_nonneg.mpr hc)
  have hid : A - (c₂ : ℂ) • 1 = (A - (c₁ : ℂ) • 1) + ((c₁ - c₂ : ℝ) : ℂ) • 1 := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  rw [hid]
  exact hA.add hpos

private theorem isHermitian_real_smul {ι : Type*} {r : ℝ} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private theorem posSemidef_exp_sub_exp_neg_norm_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    (NormedSpace.exp X - (Real.exp (-‖X‖) : ℂ) • 1).PosSemidef := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  let U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hU_inv_mul : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU_mul, hU_inv_mul⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul
  have hspec : X = U * Matrix.diagonal (fun j ↦ (hX.eigenvalues j : ℂ)) * U⁻¹ := by
    simpa [U, hU_inv, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hX.spectral_theorem
  have hexp_eq : NormedSpace.exp X =
      U * Matrix.diagonal (fun j ↦ (Real.exp (hX.eigenvalues j) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [Matrix.exp_conj _ _ hU_unit, Matrix.exp_diagonal, Pi.exp_def, hU_inv]
    simp only [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have hone_eq : (Real.exp (-‖X‖) : ℂ) • (1 : Matrix ι ι ℂ) =
      U * Matrix.diagonal (fun _ ↦ (Real.exp (-‖X‖) : ℂ)) * Uᴴ := by
    have hdiag1 : (Real.exp (-‖X‖) : ℂ) • (1 : Matrix ι ι ℂ) =
        Matrix.diagonal fun _ : ι ↦ (Real.exp (-‖X‖) : ℂ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [← hdiag1]
    symm
    rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, hU_mul]
  have heig_ge : ∀ j : ι, -‖X‖ ≤ hX.eigenvalues j := fun j ↦ by
    have hnorm := norm_toEuclideanLin_apply_le X (hX.eigenvectorBasis j)
    have hbasis : ‖hX.eigenvectorBasis j‖ = 1 := hX.eigenvectorBasis.orthonormal.1 j
    rw [hX.toEuclideanLin_eigenvectorBasis j, norm_smul] at hnorm
    change ‖(hX.eigenvalues j : ℂ)‖ * ‖hX.eigenvectorBasis j‖ ≤
      ‖X‖ * ‖hX.eigenvectorBasis j‖ at hnorm
    rw [Complex.norm_real, Real.norm_eq_abs, hbasis, mul_one, mul_one] at hnorm
    exact (abs_le.mp hnorm).1
  have hdiag : (Matrix.diagonal fun j : ι ↦
      (Real.exp (hX.eigenvalues j) - Real.exp (-‖X‖) : ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun j ↦ ?_
    rw [Pi.zero_apply, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_nonneg, sub_self,
      Real.exp_le_exp.mpr (heig_ge j), and_self]
  have hsub : NormedSpace.exp X - (Real.exp (-‖X‖) : ℂ) • 1 =
      U * Matrix.diagonal (fun j : ι ↦
        (Real.exp (hX.eigenvalues j) - Real.exp (-‖X‖) : ℂ)) * Uᴴ := by
    rw [hexp_eq, hone_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hsub]
  exact hdiag.mul_mul_conjTranspose_same U

/-- Lower bound `exp(-ε H_h) ⪰ exp(-ε Γ) • 1` for a Lee-Yang system with `0 ≤ h` and `0 ≤ ε`. -/
theorem exp_fieldHamiltonian_sub_posSemidef {n : ℕ} {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) :
    (NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h) -
      (Real.exp (-ε * gammaBound sys h) : ℂ) • 1).PosSemidef := by
  have hH : (-(ε : ℂ) • fieldHamiltonian sys h).IsHermitian := by
    rw [show -(ε : ℂ) • fieldHamiltonian sys h =
      ((-ε : ℝ) : ℂ) • fieldHamiltonian sys h by rw [Complex.ofReal_neg, neg_smul]]
    exact isHermitian_real_smul (isHermitian_fieldHamiltonian sys h)
  have hnorm : ‖-(ε : ℂ) • fieldHamiltonian sys h‖ ≤ ε * gammaBound sys h := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (norm_fieldHamiltonian_le hsys hh) hε
  have hexp_le : Real.exp (-ε * gammaBound sys h) ≤
      Real.exp (-‖-(ε : ℂ) • fieldHamiltonian sys h‖) :=
    Real.exp_le_exp.mpr (by linarith)
  exact posSemidef_sub_of_le (posSemidef_exp_sub_exp_neg_norm_smul_one hH) hexp_le

private theorem trotterHalfStep_mul_conjTranspose_sub_posSemidef {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) : ∀ bs : List (TwoQubitBond n),
    (∀ b ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b.coupling) →
    (((bs.map fun b ↦ bondHalfStep b ε).prod *
        (bs.map fun b ↦ bondHalfStep b ε).prodᴴ) -
      (Real.exp (-3 * ε * (bs.map fun b ↦ b.coupling.wz).sum) : ℂ) • 1).PosSemidef
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, List.sum_nil, mul_zero, Real.exp_zero,
      Complex.ofReal_one, one_smul, Matrix.conjTranspose_one, mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  | b :: bs, hbs => by
    have hb : Papers.arxiv_2607_10765.IsLeeYang b.coupling := hbs b List.mem_cons_self
    have hbs' : ∀ b' ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b'.coupling :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have ih := trotterHalfStep_mul_conjTranspose_sub_posSemidef hε bs hbs'
    set B := bondHalfStep b ε
    set L := (bs.map fun b' ↦ bondHalfStep b' ε).prod
    set w := b.coupling.wz
    set W := (bs.map fun b' ↦ b'.coupling.wz).sum
    set c : ℝ := Real.exp (-3 * ε * W)
    set d : ℝ := Real.exp (-3 * ε * w)
    have hconj : (B * L) * (B * L)ᴴ = B * (L * Lᴴ) * Bᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    have h1 : (B * (L * Lᴴ) * Bᴴ - (c : ℂ) • (B * Bᴴ)).PosSemidef := by
      have hm := ih.mul_mul_conjTranspose_same B
      simpa [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, mul_assoc] using hm
    have hBB : B * Bᴴ = NormedSpace.exp (-(ε : ℂ) • bondHamiltonian b) := by
      rw [show B = bondHalfStep b ε from rfl, (isHermitian_bondHalfStep b ε).eq, bondHalfStep_def,
        ← NormedSpace.exp_add_smul (bondHamiltonian b) (-(ε / 2 : ℂ)) (-(ε / 2 : ℂ))]
      congr 2; ring
    have hHb : (-(ε : ℂ) • bondHamiltonian b).IsHermitian := by
      rw [show -(ε : ℂ) • bondHamiltonian b =
        ((-ε : ℝ) : ℂ) • bondHamiltonian b by rw [Complex.ofReal_neg, neg_smul]]
      exact isHermitian_real_smul (isHermitian_bondHamiltonian b)
    have hnorm_b : ‖-(ε : ℂ) • bondHamiltonian b‖ ≤ 3 * ε * w := by
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
      calc
        ε * ‖bondHamiltonian b‖ ≤ ε * (3 * w) :=
              mul_le_mul_of_nonneg_left (norm_bondHamiltonian_le hb) hε
        _ = 3 * ε * w := by ring
    have h2_raw : (B * Bᴴ - (d : ℂ) • 1).PosSemidef := by
      rw [hBB]
      exact posSemidef_sub_of_le (posSemidef_exp_sub_exp_neg_norm_smul_one hHb)
        (Real.exp_le_exp.mpr (by linarith))
    have h2 : ((c : ℂ) • (B * Bᴴ - (d : ℂ) • 1)).PosSemidef :=
      posSemidef_real_smul h2_raw (Real.exp_pos _).le
    have hcd : (c : ℂ) * (d : ℂ) = (Real.exp (-3 * ε * (w + W)) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp [c, d]
      rw [← Real.exp_add]
      congr 1; ring
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change ((B * L) * (B * L)ᴴ - (Real.exp (-3 * ε * (w + W)) : ℂ) • 1).PosSemidef
    rw [hconj, ← hcd, ← smul_smul,
      show B * (L * Lᴴ) * Bᴴ - (c : ℂ) • (d : ℂ) • 1 =
        (B * (L * Lᴴ) * Bᴴ - (c : ℂ) • (B * Bᴴ)) + (c : ℂ) • (B * Bᴴ - (d : ℂ) • 1) by
        rw [smul_sub]; abel]
    exact h1.add h2

/-- Lower bound `S_ε ⪰ exp(-ε Γ) • 1` for a Lee-Yang system with `0 ≤ h` and `0 ≤ ε`. -/
theorem trotterStep_sub_exp_posSemidef {n : ℕ} {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) :
    (trotterStep sys ε h - (Real.exp (-ε * gammaBound sys h) : ℂ) • 1).PosSemidef := by
  let L := trotterHalfStep sys ε
  set a : ℝ := Real.exp (-ε * ((n : ℝ) * h))
  set c : ℝ := Real.exp (-3 * ε * sys.bondWeight)
  have hZ : ((ε * h : ℂ) • totalZ n).IsHermitian := by
    rw [show (ε * h : ℂ) • totalZ n = ((ε * h : ℝ) : ℂ) • totalZ n by rw [Complex.ofReal_mul]]
    exact isHermitian_real_smul (totalZ_isHermitian n)
  have hZ_norm : ‖(ε * h : ℂ) • totalZ n‖ ≤ ε * ((n : ℝ) * h) := by
    rw [norm_smul, show (ε * h : ℂ) = ((ε * h : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε hh)]
    calc
      ε * h * ‖totalZ n‖ ≤ ε * h * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (norm_totalZ_le n) (mul_nonneg hε hh)
      _ = ε * ((n : ℝ) * h) := by ring
  have hF_raw : (fieldStepOp n ε h - (a : ℂ) • 1).PosSemidef := by
    rw [fieldStepOp_def]
    exact posSemidef_sub_of_le (posSemidef_exp_sub_exp_neg_norm_smul_one hZ)
      (Real.exp_le_exp.mpr (by linarith))
  have h1 : (L * fieldStepOp n ε h * Lᴴ - (a : ℂ) • (L * Lᴴ)).PosSemidef := by
    have hm := hF_raw.mul_mul_conjTranspose_same L
    simpa [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, mul_assoc] using hm
  have hLL_raw : (L * Lᴴ - (c : ℂ) • 1).PosSemidef := by
    have h0 := trotterHalfStep_mul_conjTranspose_sub_posSemidef hε sys.bonds
      (sys.isLeeYang_iff.mp hsys)
    rwa [← trotterHalfStep_def, ← TwoQubitSystem.bondWeight_def] at h0
  have h2 : ((a : ℂ) • (L * Lᴴ - (c : ℂ) • 1)).PosSemidef :=
    posSemidef_real_smul hLL_raw (Real.exp_pos _).le
  have hac : (a : ℂ) * (c : ℂ) = (Real.exp (-ε * gammaBound sys h) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp [a, c]
    rw [← Real.exp_add, gammaBound_def]
    congr 1; ring
  rw [trotterStep_def]
  change (L * fieldStepOp n ε h * Lᴴ - (Real.exp (-ε * gammaBound sys h) : ℂ) • 1).PosSemidef
  rw [← hac, ← smul_smul,
    show L * fieldStepOp n ε h * Lᴴ - (a : ℂ) • (c : ℂ) • 1 =
      (L * fieldStepOp n ε h * Lᴴ - (a : ℂ) • (L * Lᴴ)) + (a : ℂ) • (L * Lᴴ - (c : ℂ) • 1) by
      rw [smul_sub]; abel]
  exact h1.add h2

end WeylRatioAndPosSemidef

end Papers.arxiv_2607_10765
