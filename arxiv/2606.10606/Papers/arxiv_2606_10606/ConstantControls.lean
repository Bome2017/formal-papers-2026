module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Shapiro, "Frenet turns",
   arXiv:2606.10606, https://arxiv.org/abs/2606.10606v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Constant-Control Spectral Openings and Odd-Dimensional Obstruction

This module formalizes the constant-control matrix analysis, spectral closure, 4D resonant
splitting, even-dimensional implicit-function openings, and odd-dimensional kernel-drift
obstruction for tridiagonal Frenet systems in `ℝ^n`.

## Main declarations

* `Papers.arxiv_2606_10606.constFrenetMatrix`: constant skew-symmetric tridiagonal Frenet
  matrix `B(a₁, …, a_{n-1})`.
* `Papers.arxiv_2606_10606.interlaceControls`: interlacing of odd and even constant controls.
* `Papers.arxiv_2606_10606.exp_two_pi_eq_one_and_integral_eq_zero_of_annihilate`: closure of
  `exp (2π B)` and vanishing of the period integral `∫ t in 0..2π, exp (t B) *ᵥ v` whenever `B^2`
  is annihilated by `∏ j, (X + p_j^2)` with distinct positive integers `p_j`.
* `Papers.arxiv_2606_10606.exists_four_dim_constant_opening`,
  `Papers.arxiv_2606_10606.first_one_turn_four_dim`: explicit constant-control openings for
  nonresonant 4D decorated turn vectors `(p, q)` and the minimal model `(1, 2)`.
* `Papers.arxiv_2606_10606.rem_resonance_four_dim`: splitting of double eigenvalues in 4D for
  nonzero middle control `ε ≠ 0`.
* `Papers.arxiv_2606_10606.evenCharPolyEval`,
  `Papers.arxiv_2606_10606.even_constant_openings`,
  `Papers.arxiv_2606_10606.even_one_turn_constant_opening`: smooth implicit-function
  constant-control openings for pairwise distinct positive turn vectors in even dimension `2r`.
* `Papers.arxiv_2606_10606.odd_constant_control_obstruction`: nonvanishing of the base-curve
  period integral along the one-dimensional kernel of a positive constant Frenet matrix in odd
  dimension `2r + 1`.

## Source correspondence

* `\label{eq:general-tridiagonal-B}`: `Papers.arxiv_2606_10606.constFrenetMatrix`.
* `\label{thm:constant-control-opening}`:
  `Papers.arxiv_2606_10606.exists_four_dim_constant_opening`.
* `\label{cor:first-one-turn}`: `Papers.arxiv_2606_10606.first_one_turn_four_dim`.
* `\label{rem:resonance}`: `Papers.arxiv_2606_10606.rem_resonance_four_dim`.
* `\label{thm:even-constant-openings}`: `Papers.arxiv_2606_10606.even_constant_openings`.
* `\label{cor:even-one-turn}`: `Papers.arxiv_2606_10606.even_one_turn_constant_opening`.
* `\label{prop:odd-constant-obstruction}`:
  `Papers.arxiv_2606_10606.odd_constant_control_obstruction`.
-/

@[expose] public section

namespace Papers.arxiv_2606_10606

open Filter MeasureTheory Polynomial
open scoped ContDiff Matrix Matrix.Norms.L2Operator Topology

/-! ### Constant Tridiagonal Frenet Matrices and Interlaced Controls -/

/-- Constant tridiagonal skew-symmetric Frenet matrix `B(a₁, …, a_{n-1})` of order `n`. -/
def constFrenetMatrix (n : ℕ) (a : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h₁ : i.val = j.val + 1 then
      a ⟨j.val, Nat.lt_sub_of_add_lt (h₁ ▸ i.isLt)⟩
    else if h₂ : j.val = i.val + 1 then
      -a ⟨i.val, Nat.lt_sub_of_add_lt (h₂ ▸ j.isLt)⟩
    else
      0

/-- Definitional equation for `constFrenetMatrix`. -/
theorem constFrenetMatrix_def (n : ℕ) (a : Fin (n - 1) → ℝ) :
    constFrenetMatrix n a = Matrix.of fun i j ↦
      if h₁ : i.val = j.val + 1 then
        a ⟨j.val, Nat.lt_sub_of_add_lt (h₁ ▸ i.isLt)⟩
      else if h₂ : j.val = i.val + 1 then
        -a ⟨i.val, Nat.lt_sub_of_add_lt (h₂ ▸ j.isLt)⟩
      else
        0 := rfl

/-- Entrywise evaluation of `constFrenetMatrix`. -/
@[simp, grind =]
theorem constFrenetMatrix_apply (n : ℕ) (a : Fin (n - 1) → ℝ) (i j : Fin n) :
    constFrenetMatrix n a i j =
      if h₁ : i.val = j.val + 1 then
        a ⟨j.val, Nat.lt_sub_of_add_lt (h₁ ▸ i.isLt)⟩
      else if h₂ : j.val = i.val + 1 then
        -a ⟨i.val, Nat.lt_sub_of_add_lt (h₂ ▸ j.isLt)⟩
      else
        0 := rfl

/-- Skew-symmetry of `constFrenetMatrix`. -/
theorem constFrenetMatrix_transpose (n : ℕ) (a : Fin (n - 1) → ℝ) :
    (constFrenetMatrix n a)ᵀ = -constFrenetMatrix n a := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [Matrix.transpose_apply, Matrix.neg_apply, constFrenetMatrix_apply]
  split_ifs <;> first | omega | simp

/-- Interlaces odd-indexed controls `a : Fin r → ℝ` and even-indexed controls
`b : Fin (r - 1) → ℝ` into a control vector of length `2 * r - 1`. -/
def interlaceControls (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ) :
    Fin (2 * r - 1) → ℝ := fun k ↦
  if h : k.val % 2 = 0 then
    a ⟨k.val / 2, by omega⟩
  else
    b ⟨k.val / 2, by omega⟩

/-- Definitional equation for `interlaceControls`. -/
theorem interlaceControls_def (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ) :
    interlaceControls r a b = fun k ↦
      if h : k.val % 2 = 0 then
        a ⟨k.val / 2, by omega⟩
      else
        b ⟨k.val / 2, by omega⟩ := rfl

/-- Entrywise evaluation of `interlaceControls`. -/
@[simp, grind =]
theorem interlaceControls_apply (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ)
    (k : Fin (2 * r - 1)) :
    interlaceControls r a b k =
      if h : k.val % 2 = 0 then
        a ⟨k.val / 2, by omega⟩
      else
        b ⟨k.val / 2, by omega⟩ := rfl

/-- Even entries of `interlaceControls r a b` recover `a`. -/
theorem interlaceControls_even (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ) (j : Fin r) :
    interlaceControls r a b ⟨2 * j.val, by omega⟩ = a j := by
  simp only [interlaceControls_apply, Nat.mul_mod_right, ↓reduceDIte]
  congr 1
  ext
  simp

/-- Odd entries of `interlaceControls r a b` recover `b`. -/
theorem interlaceControls_odd (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ)
    (j : Fin (r - 1)) :
    interlaceControls r a b ⟨2 * j.val + 1, by omega⟩ = b j := by
  have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  simp only [interlaceControls_apply, hmod, ↓reduceDIte]
  congr 1
  ext
  simp [Nat.mul_add_div (by decide : 0 < 2)]

/-! ### Spectral Closure and Vanishing Base Integral from Annihilating Polynomial -/

private lemma commute_aeval_of_commute {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {x y : A} (h : Commute x y) (P : R[X]) :
    Commute x (Polynomial.aeval y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n r =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right r x).mul_right (h.pow_right n)

private lemma exp_smul_mul_exp_neg_smul {n : ℕ} (t : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (t • B) * NormedSpace.exp ((-t) • B) = 1 := by
  let +nondep hAlgQ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hcomm : Commute (t • B) ((-t) • B) := ((Commute.refl B).smul_left t).smul_right (-t)
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

private noncomputable def evalMulVecCLM {n : ℕ} (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
    (∑ j : Fin n, ‖v j‖)
    fun M ↦ by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
      calc ‖∑ j : Fin n, M i j * v j‖
          ≤ ∑ j : Fin n, ‖M i j * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖M i j‖ * ‖v j‖ := by simp_rw [norm_mul]
        _ ≤ ∑ j : Fin n, ‖M‖ * ‖v j‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_l2_opNorm M i j) (norm_nonneg _)
        _ = (∑ j : Fin n, ‖v j‖) * ‖M‖ := by rw [← Finset.mul_sum, mul_comm]

@[simp]
private lemma evalMulVecCLM_apply {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    evalMulVecCLM v M = M *ᵥ v := rfl

private lemma exp_two_pi_eq_one_of_annihilate {n r : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (p : Fin r → ℕ)
    (hp_pos : ∀ j, 0 < p j) (hp_inj : Pairwise (fun i j ↦ p i ≠ p j))
    (hann : ((List.finRange r).map fun j ↦
      B ^ 2 + ((p j : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).prod = 0) :
    NormedSpace.exp ((2 * Real.pi) • B) = 1 := by
  let +nondep hAlgQ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  rcases n with _ | n
  · exact Subsingleton.elim _ _
  rcases r with _ | r
  · simp only [List.finRange_zero, List.map_nil, List.prod_nil] at hann
    have h01 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 0 := by rw [hann]; rfl
    norm_num at h01
  let nodes : Fin (r + 1) → ℝ := fun j ↦ -((p j : ℝ) ^ 2)
  have hinj : Set.InjOn nodes (↑(Finset.univ : Finset (Fin (r + 1)))) := by
    intro j _ k _ hjk
    have hsq : (p j : ℝ) ^ 2 = (p k : ℝ) ^ 2 := by simpa [nodes] using hjk
    by_contra hne
    exact hp_inj hne (Nat.cast_injective ((sq_eq_sq₀ (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)).mp hsq))
  let L : Fin (r + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun j ↦ Polynomial.aeval (B ^ 2) (Lagrange.basis Finset.univ nodes j)
  have hL_sum : ∑ j : Fin (r + 1), L j = 1 := by
    simp only [L, ← map_sum]
    rw [Lagrange.sum_basis hinj Finset.univ_nonempty, map_one]
  have hL_ann : ∀ j : Fin (r + 1),
      (B ^ 2 + ((p j : ℝ) ^ 2) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) * L j = 0 := by
    intro j
    have hpoly : (Polynomial.X - Polynomial.C (nodes j)) * Lagrange.basis Finset.univ nodes j =
        (∏ k ∈ Finset.univ.erase j, Polynomial.C (nodes j - nodes k)⁻¹) *
          (∏ k : Fin (r + 1), (Polynomial.X - Polynomial.C (nodes k))) := by
      rw [Lagrange.basis]
      simp_rw [Lagrange.basisDivisor]
      rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ Polynomial.X - Polynomial.C (nodes k)) (Finset.mem_univ j)]
      ring
    have haeval := congrArg (Polynomial.aeval (B ^ 2)) hpoly
    have hleft : Polynomial.aeval (B ^ 2) (Polynomial.X - Polynomial.C (nodes j)) =
        B ^ 2 + ((p j : ℝ) ^ 2) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      simp [nodes, Algebra.algebraMap_eq_smul_one]
    have hright : Polynomial.aeval (B ^ 2)
        (∏ k : Fin (r + 1), (Polynomial.X - Polynomial.C (nodes k))) = 0 := by
      have hitem : ∀ k : Fin (r + 1),
          Polynomial.aeval (B ^ 2) (Polynomial.X - Polynomial.C (nodes k)) =
            B ^ 2 + ((p k : ℝ) ^ 2) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := fun k ↦ by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        simp [nodes, Algebra.algebraMap_eq_smul_one]
      change Polynomial.aeval (B ^ 2)
        (((List.finRange (r + 1)).map fun k ↦ Polynomial.X - Polynomial.C (nodes k)).prod) = 0
      rw [map_list_prod, List.map_map]
      simpa only [Function.comp_def, hitem] using hann
    rw [map_mul, map_mul, hleft, hright, mul_zero] at haeval
    exact haeval
  have hfix : ∀ j : Fin (r + 1), NormedSpace.exp (-(2 * Real.pi) • B) * L j = L j := by
    intro j
    set freq : ℝ := (p j : ℝ)
    have hω : freq ≠ 0 := Nat.cast_ne_zero.mpr (hp_pos j).ne'
    let F : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun t ↦
      NormedSpace.exp ((-t) • B) *
        (Real.cos (freq * t) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) +
          (Real.sin (freq * t) / freq) • B) * L j
    have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
      intro t
      have hE : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • B))
          (-(NormedSpace.exp ((-t) • B) * B)) t := by
        have hfun : (fun s : ℝ ↦ NormedSpace.exp ((-s) • B)) =
            fun s : ℝ ↦ NormedSpace.exp (s • (-B)) := by
          ext s; rw [neg_smul, smul_neg]
        rw [hfun]
        convert hasDerivAt_exp_smul_const (-B) t using 1
        simp [neg_smul, smul_neg]
      have hcos : HasDerivAt
          (fun s : ℝ ↦ Real.cos (freq * s) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
          ((-Real.sin (freq * t) * freq) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) t := by
        simpa [mul_one] using ((Real.hasDerivAt_cos (freq * t)).comp t
          ((hasDerivAt_id t).const_mul freq)).smul_const
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin (freq * s) / freq) • B)
          (Real.cos (freq * t) • B) t := by
        simpa [mul_one, hω] using (((Real.hasDerivAt_sin (freq * t)).comp t
          ((hasDerivAt_id t).const_mul freq)).div_const freq).smul_const B
      have hEM := (hE.mul (hcos.add hsin)).mul_const (L j)
      convert hEM using 1
      set E := NormedSpace.exp ((-t) • B)
      have hdiv : (Real.sin (freq * t) / freq) * freq ^ 2 = Real.sin (freq * t) * freq := by
        field_simp
      have h1 : (-(E * B) * (Real.cos (freq * t) • 1 + (Real.sin (freq * t) / freq) • B) +
            E * ((-Real.sin (freq * t) * freq) • 1 + Real.cos (freq * t) • B)) * L j =
          -((Real.sin (freq * t) / freq) • (E * ((B ^ 2 + freq ^ 2 • 1) * L j))) := by
        simp only [neg_mul, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          smul_add, smul_neg, mul_one, one_mul, mul_assoc]
        rw [← mul_assoc B B, ← sq, smul_smul, hdiv]
        module
      change 0 = (-(E * B) * (Real.cos (freq * t) • 1 + (Real.sin (freq * t) / freq) • B) +
        E * ((-Real.sin (freq * t) * freq) • 1 + Real.cos (freq * t) • B)) * L j
      rw [h1, hL_ann j, mul_zero, smul_zero, neg_zero]
    have hconst : F (2 * Real.pi) = F 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
        (fun t ↦ (hF_deriv t).deriv) (2 * Real.pi) 0
    have hF0 : F 0 = L j := by simp [F]
    have hF2pi : F (2 * Real.pi) = NormedSpace.exp (-(2 * Real.pi) • B) * L j := by
      have hcos : Real.cos (freq * (2 * Real.pi)) = 1 := by
        rw [show freq * (2 * Real.pi) = ↑(2 * p j) * Real.pi by dsimp only [freq]; push_cast; ring,
          Real.cos_nat_mul_pi]
        simp [pow_mul]
      have hsin : Real.sin (freq * (2 * Real.pi)) = 0 := by
        rw [show freq * (2 * Real.pi) = ↑(2 * p j) * Real.pi by dsimp only [freq]; push_cast; ring,
          Real.sin_nat_mul_pi]
      simp [F, hcos, hsin]
    rw [← hF2pi, hconst, hF0]
  have hexp_neg : NormedSpace.exp (-(2 * Real.pi) • B) = 1 := by
    calc NormedSpace.exp (-(2 * Real.pi) • B)
        = NormedSpace.exp (-(2 * Real.pi) • B) * ∑ j : Fin (r + 1), L j := by
            rw [hL_sum, mul_one]
      _ = ∑ j : Fin (r + 1), NormedSpace.exp (-(2 * Real.pi) • B) * L j := Finset.mul_sum _ _ _
      _ = ∑ j : Fin (r + 1), L j := Finset.sum_congr rfl fun j _ ↦ hfix j
      _ = 1 := hL_sum
  calc NormedSpace.exp ((2 * Real.pi) • B)
      = NormedSpace.exp ((2 * Real.pi) • B) * NormedSpace.exp (-(2 * Real.pi) • B) := by
          rw [hexp_neg, mul_one]
    _ = 1 := exp_smul_mul_exp_neg_smul (2 * Real.pi) B

private lemma isUnit_of_annihilate {n r : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (p : Fin r → ℕ) (hp_pos : ∀ j, 0 < p j)
    (hann : ((List.finRange r).map fun j ↦
      B ^ 2 + ((p j : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).prod = 0) :
    IsUnit B := by
  let P : ℝ[X] := ∏ j : Fin r, (Polynomial.X + Polynomial.C ((p j : ℝ) ^ 2))
  have hdvd : Polynomial.X ∣ P - Polynomial.C (P.eval 0) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have hP : P = Polynomial.C (P.eval 0) + Polynomial.X * Q := eq_add_of_sub_eq' hQ
  have hP_eval0 : P.eval 0 ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, zero_add, Finset.prod_ne_zero_iff, Finset.mem_univ]
    intro j _
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (hp_pos j).ne' : (p j : ℝ) ≠ 0)
  have haeval_P : Polynomial.aeval (B ^ 2) P = 0 := by
    change Polynomial.aeval (B ^ 2)
      (((List.finRange r).map fun j ↦ Polynomial.X + Polynomial.C ((p j : ℝ) ^ 2)).prod) = 0
    rw [map_list_prod, List.map_map]
    simp only [Function.comp_def, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
    exact hann
  have haeval_eq : (P.eval 0) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      B ^ 2 * Polynomial.aeval (B ^ 2) Q = 0 := by
    have h := congrArg (Polynomial.aeval (B ^ 2)) hP
    rw [haeval_P, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one] at h
    exact h.symm
  have hB2Q : B ^ 2 * Polynomial.aeval (B ^ 2) Q =
      -(P.eval 0) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right haeval_eq
  let c : ℝ := P.eval 0
  let C : Matrix (Fin n) (Fin n) ℝ := (-c⁻¹) • (B * Polynomial.aeval (B ^ 2) Q)
  have hBC : B * C = 1 := by
    calc B * C
        = (-c⁻¹) • (B * (B * Polynomial.aeval (B ^ 2) Q)) := by
            simp only [C, Algebra.mul_smul_comm]
      _ = (-c⁻¹) • (B ^ 2 * Polynomial.aeval (B ^ 2) Q) := by rw [← mul_assoc, ← sq]
      _ = (-c⁻¹) • (-c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rw [hB2Q]
      _ = (c⁻¹ * c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [smul_smul]; ring_nf
      _ = 1 := by rw [inv_mul_cancel₀ hP_eval0, one_smul]
  have hcomm : Commute B (Polynomial.aeval (B ^ 2) Q) :=
    commute_aeval_of_commute (Commute.pow_right (Commute.refl B) 2) Q
  have hCB : C * B = 1 := by
    calc C * B
        = (-c⁻¹) • (B * (Polynomial.aeval (B ^ 2) Q * B)) := by
            simp only [C, Algebra.smul_mul_assoc, mul_assoc]
      _ = (-c⁻¹) • (B * (B * Polynomial.aeval (B ^ 2) Q)) := by rw [hcomm.eq]
      _ = B * C := by simp only [C, Algebra.mul_smul_comm]
      _ = 1 := hBC
  exact ⟨⟨B, C, hBC, hCB⟩, rfl⟩

private lemma integral_exp_mulVec_eq_zero_of_isUnit {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (T : ℝ)
    (hexp : NormedSpace.exp (T • B) = 1) (v : Fin n → ℝ) :
    (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • B) *ᵥ v) = 0 := by
  let +nondep hAlgQ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B)) (B * NormedSpace.exp (s • B)) s :=
    fun s _ ↦ hasDerivAt_exp_smul_const' B s
  have hint_mul : IntervalIntegrable (fun s : ℝ ↦ B * NormedSpace.exp (s • B)) volume 0 T :=
    (Continuous.mul continuous_const
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))).intervalIntegrable
      0 T
  have hFTC : (∫ s in (0 : ℝ)..T, B * NormedSpace.exp (s • B)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_mul, hexp, zero_smul,
      NormedSpace.exp_zero, sub_self]
  have hint_exp : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • B)) volume 0 T :=
    (NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const)).intervalIntegrable 0 T
  have hcomm : B * (∫ s in (0 : ℝ)..T, NormedSpace.exp (s • B)) = 0 := by
    have hL := (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) B).intervalIntegral_comp_comm
      hint_exp
    change (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) B)
      (∫ s in (0 : ℝ)..T, NormedSpace.exp (s • B)) = 0
    rw [← hL]
    simpa [ContinuousLinearMap.mul_apply'] using hFTC
  obtain ⟨u, rfl⟩ := hB
  have hint_zero :
      (∫ s in (0 : ℝ)..T, NormedSpace.exp (s • (u : Matrix (Fin n) (Fin n) ℝ))) = 0 := by
    calc (∫ s in (0 : ℝ)..T, NormedSpace.exp (s • (u : Matrix (Fin n) (Fin n) ℝ)))
        = ↑u⁻¹ * ((u : Matrix (Fin n) (Fin n) ℝ) *
            ∫ s in (0 : ℝ)..T, NormedSpace.exp (s • (u : Matrix (Fin n) (Fin n) ℝ))) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * 0 := by rw [hcomm]
      _ = 0 := mul_zero _
  have hL := (evalMulVecCLM v).intervalIntegral_comp_comm hint_exp
  simp only [evalMulVecCLM_apply] at hL
  exact hL.trans (by rw [hint_zero, Matrix.zero_mulVec])

/-- If `B : Matrix (Fin n) (Fin n) ℝ` satisfies `∏ j, (B ^ 2 + p_j^2 • 1) = 0` for pairwise
distinct positive integers `p_j`, then `exp (2π B) = 1`, `B` is invertible, and the period
integral `∫ t in 0..2π, exp (t B) *ᵥ v` vanishes for every `v : Fin n → ℝ`. -/
theorem exp_two_pi_eq_one_and_integral_eq_zero_of_annihilate
    {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (p : Fin r → ℕ)
    (hp_pos : ∀ j, 0 < p j) (hp_inj : Pairwise (fun i j ↦ p i ≠ p j))
    (hann : ((List.finRange r).map fun j ↦
      B ^ 2 + ((p j : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).prod = 0) :
    NormedSpace.exp ((2 * Real.pi) • B) = 1 ∧
      IsUnit B ∧
      ∀ v : Fin n → ℝ,
        (∫ t in (0 : ℝ)..2 * Real.pi, NormedSpace.exp (t • B) *ᵥ v) = 0 := by
  have hexp : NormedSpace.exp ((2 * Real.pi) • B) = 1 :=
    exp_two_pi_eq_one_of_annihilate B p hp_pos hp_inj hann
  have hunit : IsUnit B := isUnit_of_annihilate B p hp_pos hann
  exact ⟨hexp, hunit, fun v ↦ integral_exp_mulVec_eq_zero_of_isUnit B hunit (2 * Real.pi) hexp v⟩

/-! ### Explicit 4D Constant-Control Openings and Resonant Splitting -/

private lemma constFrenetMatrix_four (a ε c : ℝ) :
    constFrenetMatrix 4 ![a, ε, c] =
      !![0, -a, 0, 0; a, 0, -ε, 0; 0, ε, 0, -c; 0, 0, c, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma four_dim_annihilate_of_relations {a ε c p q : ℝ}
    (hsum : a ^ 2 + c ^ 2 = p ^ 2 + q ^ 2 - ε ^ 2) (hprod : a * c = p * q) :
    let B := constFrenetMatrix 4 ![a, ε, c]
    (B ^ 2 + p ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
      (B ^ 2 + q ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 := by
  intro B
  dsimp only [B]
  rw [constFrenetMatrix_four]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, sq]
  · linear_combination -(a * c + p * q) * hprod + a ^ 2 * hsum
  · linear_combination -(a * ε) * hsum
  · linear_combination -(a * c + p * q) * hprod + (a ^ 2 + ε ^ 2) * hsum
  · linear_combination -(ε * c) * hsum
  · linear_combination -(a * ε) * hsum
  · linear_combination -(a * c + p * q) * hprod + (c ^ 2 + ε ^ 2) * hsum
  · linear_combination -(ε * c) * hsum
  · linear_combination -(a * c + p * q) * hprod + c ^ 2 * hsum

/-- Every nonresonant 4D decorated turn vector `(p, q)` with `p, q > 0` and `p ≠ q` admits
explicit positive constant controls `(a_ε, ε, c_ε)` for all sufficiently small `ε > 0`
satisfying `a_ε → p`, `c_ε → q` as `ε → 0⁺`, `exp (2π B) = 1`, and
`∫ t in 0..2π, exp (t B) *ᵥ e₀ = 0`. -/
theorem exists_four_dim_constant_opening (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    ∃ ε₀ > 0, ∃ a c : ℝ → ℝ,
      Tendsto a (𝓝[>] 0) (𝓝 (p : ℝ)) ∧
      Tendsto c (𝓝[>] 0) (𝓝 (q : ℝ)) ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        0 < a ε ∧ 0 < c ε ∧
        let B := constFrenetMatrix 4 ![a ε, ε, c ε]
        NormedSpace.exp ((2 * Real.pi) • B) = 1 ∧
        (∫ t in (0 : ℝ)..2 * Real.pi, NormedSpace.exp (t • B) *ᵥ Pi.single 0 1) = 0 := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpqR : (p : ℝ) ≠ (q : ℝ) := Nat.cast_injective.ne hpq
  let ε₀ : ℝ := |(p : ℝ) - (q : ℝ)|
  have hε₀ : 0 < ε₀ := abs_sub_pos.mpr hpqR
  let sumRoot : ℝ → ℝ := fun ε ↦ Real.sqrt (((p : ℝ) + q) ^ 2 - ε ^ 2)
  let diffRoot : ℝ → ℝ := fun ε ↦ Real.sqrt (((p : ℝ) - q) ^ 2 - ε ^ 2)
  let u : ℝ → ℝ := fun ε ↦ (sumRoot ε + diffRoot ε) / 2
  let v : ℝ → ℝ := fun ε ↦ (sumRoot ε - diffRoot ε) / 2
  let a : ℝ → ℝ := fun ε ↦ if q < p then u ε else v ε
  let c : ℝ → ℝ := fun ε ↦ if q < p then v ε else u ε
  have hu_cont : Continuous u :=
    ((Continuous.sqrt (by fun_prop)).add (Continuous.sqrt (by fun_prop))).div_const 2
  have hv_cont : Continuous v :=
    ((Continuous.sqrt (by fun_prop)).sub (Continuous.sqrt (by fun_prop))).div_const 2
  have hsum0 : sumRoot 0 = (p : ℝ) + q := by
    simp only [sumRoot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact Real.sqrt_sq (by positivity)
  have hdiff0 : diffRoot 0 = |(p : ℝ) - q| := by
    simp only [diffRoot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact Real.sqrt_sq_eq_abs _
  have ha0 : a 0 = (p : ℝ) := by
    by_cases hqp : q < p
    · have hle : (q : ℝ) ≤ p := Nat.cast_le.mpr hqp.le
      simp only [a, hqp, ↓reduceIte, u, hsum0, hdiff0, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · have hlt : (p : ℝ) < q := Nat.cast_lt.mpr (lt_of_le_of_ne (not_lt.mp hqp) hpq)
      simp only [a, hqp, ↓reduceIte, v, hsum0, hdiff0, abs_of_neg (sub_neg.mpr hlt)]
      ring
  have hc0 : c 0 = (q : ℝ) := by
    by_cases hqp : q < p
    · have hle : (q : ℝ) ≤ p := Nat.cast_le.mpr hqp.le
      simp only [c, hqp, ↓reduceIte, v, hsum0, hdiff0, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · have hlt : (p : ℝ) < q := Nat.cast_lt.mpr (lt_of_le_of_ne (not_lt.mp hqp) hpq)
      simp only [c, hqp, ↓reduceIte, u, hsum0, hdiff0, abs_of_neg (sub_neg.mpr hlt)]
      ring
  have ha_tend : Tendsto a (𝓝[>] 0) (𝓝 (p : ℝ)) := by
    rw [← ha0]
    by_cases hqp : q < p
    · rw [show a = u from funext fun ε ↦ ite_eq_left hqp]
      exact hu_cont.continuousAt.continuousWithinAt
    · rw [show a = v from funext fun ε ↦ ite_eq_right hqp]
      exact hv_cont.continuousAt.continuousWithinAt
  have hc_tend : Tendsto c (𝓝[>] 0) (𝓝 (q : ℝ)) := by
    rw [← hc0]
    by_cases hqp : q < p
    · rw [show c = v from funext fun ε ↦ ite_eq_left hqp]
      exact hv_cont.continuousAt.continuousWithinAt
    · rw [show c = u from funext fun ε ↦ ite_eq_right hqp]
      exact hu_cont.continuousAt.continuousWithinAt
  refine ⟨ε₀, hε₀, a, c, ha_tend, hc_tend, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < ε₀ := hε.2
  have hε_sq : ε ^ 2 < ((p : ℝ) - q) ^ 2 := by
    have habs : |ε| < |(p : ℝ) - q| := by rwa [abs_of_pos hε_pos]
    exact sq_lt_sq.mpr habs
  have hdiff_pos : 0 < ((p : ℝ) - q) ^ 2 - ε ^ 2 := sub_pos.mpr hε_sq
  have hsum_gt : ((p : ℝ) - q) ^ 2 - ε ^ 2 < ((p : ℝ) + q) ^ 2 - ε ^ 2 := by nlinarith
  have hsum_pos : 0 < ((p : ℝ) + q) ^ 2 - ε ^ 2 := hdiff_pos.trans hsum_gt
  have hS_sq : (sumRoot ε) ^ 2 = ((p : ℝ) + q) ^ 2 - ε ^ 2 := Real.sq_sqrt hsum_pos.le
  have hD_sq : (diffRoot ε) ^ 2 = ((p : ℝ) - q) ^ 2 - ε ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hD_pos : 0 < diffRoot ε := Real.sqrt_pos.mpr hdiff_pos
  have hD_lt_S : diffRoot ε < sumRoot ε := Real.sqrt_lt_sqrt hdiff_pos.le hsum_gt
  have hu_pos : 0 < u ε := by dsimp only [u]; linarith
  have hv_pos : 0 < v ε := by dsimp only [v]; linarith
  have ha_pos : 0 < a ε := by by_cases hqp : q < p <;> simp [a, hqp, hu_pos, hv_pos]
  have hc_pos : 0 < c ε := by by_cases hqp : q < p <;> simp [c, hqp, hu_pos, hv_pos]
  have huv_sum : (u ε) ^ 2 + (v ε) ^ 2 = (p : ℝ) ^ 2 + q ^ 2 - ε ^ 2 := by
    calc (u ε) ^ 2 + (v ε) ^ 2
        = ((sumRoot ε) ^ 2 + (diffRoot ε) ^ 2) / 2 := by dsimp only [u, v]; ring
      _ = ((((p : ℝ) + q) ^ 2 - ε ^ 2) + (((p : ℝ) - q) ^ 2 - ε ^ 2)) / 2 := by rw [hS_sq, hD_sq]
      _ = (p : ℝ) ^ 2 + q ^ 2 - ε ^ 2 := by ring
  have huv_prod : u ε * v ε = (p : ℝ) * q := by
    calc u ε * v ε
        = ((sumRoot ε) ^ 2 - (diffRoot ε) ^ 2) / 4 := by dsimp only [u, v]; ring
      _ = ((((p : ℝ) + q) ^ 2 - ε ^ 2) - (((p : ℝ) - q) ^ 2 - ε ^ 2)) / 4 := by rw [hS_sq, hD_sq]
      _ = (p : ℝ) * q := by ring
  have hac_sum : (a ε) ^ 2 + (c ε) ^ 2 = (p : ℝ) ^ 2 + q ^ 2 - ε ^ 2 := by
    by_cases hqp : q < p
    · simpa [a, c, hqp] using huv_sum
    · simpa [a, c, hqp, add_comm] using huv_sum
  have hac_prod : a ε * c ε = (p : ℝ) * q := by
    by_cases hqp : q < p
    · simpa [a, c, hqp] using huv_prod
    · simpa [a, c, hqp, mul_comm] using huv_prod
  let B := constFrenetMatrix 4 ![a ε, ε, c ε]
  have hann2 : (B ^ 2 + (p : ℝ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
      (B ^ 2 + (q : ℝ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 :=
    four_dim_annihilate_of_relations hac_sum hac_prod
  have hann : ((List.finRange 2).map fun j ↦
      B ^ 2 + ((![p, q] j : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).prod = 0 := by
    simpa [List.finRange_succ, mul_one] using hann2
  have hp2_pos : ∀ j : Fin 2, 0 < ![p, q] j := fun j ↦ by fin_cases j <;> simp [hp, hq]
  have hp2_inj : Pairwise (fun i j : Fin 2 ↦ ![p, q] i ≠ ![p, q] j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hpq.symm]
  obtain ⟨hexp, _, hint⟩ :=
    exp_two_pi_eq_one_and_integral_eq_zero_of_annihilate B ![p, q] hp2_pos hp2_inj hann
  exact ⟨ha_pos, hc_pos, hexp, hint (Pi.single 0 1)⟩

/-- Minimal one-tangent-turn decorated vector `(1, 2)` in dimension four admits explicit
positive constant-control openings. -/
theorem first_one_turn_four_dim :
    ∃ ε₀ > 0, ∃ a c : ℝ → ℝ,
      Tendsto a (𝓝[>] 0) (𝓝 (1 : ℝ)) ∧
      Tendsto c (𝓝[>] 0) (𝓝 (2 : ℝ)) ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        0 < a ε ∧ 0 < c ε ∧
        let B := constFrenetMatrix 4 ![a ε, ε, c ε]
        NormedSpace.exp ((2 * Real.pi) • B) = 1 ∧
        (∫ t in (0 : ℝ)..2 * Real.pi, NormedSpace.exp (t • B) *ᵥ Pi.single 0 1) = 0 := by
  simpa using exists_four_dim_constant_opening 1 2 Nat.one_pos Nat.two_pos (by decide)

private lemma four_dim_charpoly_eq (a ε c : ℝ) :
    (constFrenetMatrix 4 ![a, ε, c]).charpoly =
      Polynomial.X ^ 4 + Polynomial.C (a ^ 2 + ε ^ 2 + c ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C ((a * c) ^ 2) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  rw [Matrix.eval_charpoly, constFrenetMatrix_four]
  have hdet : (Matrix.scalar (Fin 4) t -
      (!![0, -a, 0, 0; a, 0, -ε, 0; 0, ε, 0, -c; 0, 0, c, 0] :
        Matrix (Fin 4) (Fin 4) ℝ)).det =
      t ^ 4 + (a ^ 2 + ε ^ 2 + c ^ 2) * t ^ 2 + (a * c) ^ 2 := by
    have hmat : Matrix.scalar (Fin 4) t -
        (!![0, -a, 0, 0; a, 0, -ε, 0; 0, ε, 0, -c; 0, 0, c, 0] :
          Matrix (Fin 4) (Fin 4) ℝ) =
        !![t, a, 0, 0; -a, t, ε, 0; 0, -ε, t, c; 0, 0, -c, t] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hsa : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
    rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, hsa]
    ring
  simpa using hdet

/-- In dimension four, a nonzero middle control `ε ≠ 0` splits double eigenvalues: for any
positive integer `p`, `constFrenetMatrix 4 ![a, ε, c]` neither satisfies `B^2 + p^2 • 1 = 0` nor
has characteristic polynomial `(X^2 + p^2)^2`. -/
theorem rem_resonance_four_dim (p : ℕ) (hp : 0 < p) (a ε c : ℝ) (hε : ε ≠ 0) :
    let B := constFrenetMatrix 4 ![a, ε, c]
    B ^ 2 + ((p : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ≠ 0 ∧
      B.charpoly ≠ (Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) ^ 2)) ^ 2 := by
  intro B
  refine ⟨?_, ?_⟩
  · intro hzero
    have h02 : (B ^ 2 + ((p : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) 0 2 = 0 := by
      rw [hzero]; rfl
    dsimp only [B] at h02
    rw [constFrenetMatrix_four] at h02
    have haε : a * ε = 0 := by
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_four] using h02
    have ha : a = 0 := (mul_eq_zero.mp haε).resolve_right hε
    have h00 : (B ^ 2 + ((p : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) 0 0 = 0 := by
      rw [hzero]; rfl
    dsimp only [B] at h00
    rw [constFrenetMatrix_four] at h00
    have hp0 : -(a * a) + (p : ℝ) ^ 2 = 0 := by
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_four] using h00
    rw [ha, mul_zero, neg_zero, zero_add] at hp0
    exact (pow_pos (Nat.cast_pos.mpr hp) 2).ne' hp0
  · intro hchar
    rw [four_dim_charpoly_eq] at hchar
    have hev0 := congrArg (Polynomial.eval 0) hchar
    have hev1 := congrArg (Polynomial.eval 1) hchar
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hev0 hev1
    have hprod : (a * c) ^ 2 = ((p : ℝ) ^ 2) ^ 2 := by linarith
    have hsum : a ^ 2 + ε ^ 2 + c ^ 2 = 2 * (p : ℝ) ^ 2 := by
      have h1 : (1 + (p : ℝ) ^ 2) ^ 2 = 1 + 2 * (p : ℝ) ^ 2 + ((p : ℝ) ^ 2) ^ 2 := by ring
      linarith
    have hdisc : (a ^ 2 - c ^ 2) ^ 2 + 2 * ε ^ 2 * (a ^ 2 + c ^ 2) + ε ^ 4 =
        (a ^ 2 + ε ^ 2 + c ^ 2) ^ 2 - 4 * (a * c) ^ 2 := by ring
    rw [hsum, hprod] at hdisc
    have hpos : 0 < (a ^ 2 - c ^ 2) ^ 2 + 2 * ε ^ 2 * (a ^ 2 + c ^ 2) + ε ^ 4 := by
      have hε4 : 0 < ε ^ 4 := by
        have hsq : 0 < ε ^ 2 := sq_pos_iff.mpr hε
        nlinarith
      positivity
    linarith

/-! ### Even-Dimensional Constant-Control Openings via Implicit Function Theorem -/

/-- Even-degree polynomial evaluation `∑ m, coeff_{2m}(B(a, b)) * x^m` associated with the
characteristic polynomial of the `2r × 2r` tridiagonal Frenet matrix. -/
noncomputable def evenCharPolyEval (r : ℕ) (a : EuclideanSpace ℝ (Fin r))
    (b : EuclideanSpace ℝ (Fin (r - 1))) (x : ℝ) : ℝ :=
  ∑ m : Fin (r + 1),
    (constFrenetMatrix (2 * r) (interlaceControls r a b)).charpoly.coeff (2 * m.val) * x ^ m.val

/-- Definitional equation for `evenCharPolyEval`. -/
theorem evenCharPolyEval_def (r : ℕ) (a : EuclideanSpace ℝ (Fin r))
    (b : EuclideanSpace ℝ (Fin (r - 1))) (x : ℝ) :
    evenCharPolyEval r a b x =
      ∑ m : Fin (r + 1),
        (constFrenetMatrix (2 * r) (interlaceControls r a b)).charpoly.coeff (2 * m.val) *
          x ^ m.val := rfl

private noncomputable def evenCharPoly (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ) : ℝ[X] :=
  ∑ m : Fin (r + 1),
    Polynomial.C
      ((constFrenetMatrix (2 * r) (interlaceControls r a b)).charpoly.coeff (2 * m.val)) *
      Polynomial.X ^ m.val

private lemma evenCharPoly_eval_eq (r : ℕ) (a : EuclideanSpace ℝ (Fin r))
    (b : EuclideanSpace ℝ (Fin (r - 1))) (x : ℝ) :
    (evenCharPoly r a b).eval x = evenCharPolyEval r a b x := by
  change Polynomial.evalRingHom x (evenCharPoly r a b) = evenCharPolyEval r a b x
  simp [evenCharPoly, evenCharPolyEval, map_sum]

private lemma coeff_comp_neg_X (P : ℝ[X]) (k : ℕ) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n c =>
    have hmul : Polynomial.C c * (-Polynomial.X) ^ n =
        Polynomial.C (c * (-1 : ℝ) ^ n) * Polynomial.X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, ← map_one Polynomial.C, ← Polynomial.C_neg,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    rw [Polynomial.monomial_comp, hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h <;> simp [h, mul_comm, Polynomial.coeff_monomial]

private lemma skew_charpoly_odd_coeff_eq_zero {m : ℕ} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hM : Mᵀ = -M) (k : ℕ) (hk : k % 2 = 1) :
    M.charpoly.coeff k = 0 := by
  have heval : ∀ t : ℝ, M.charpoly.eval (-t) = M.charpoly.eval t := by
    intro t
    rw [Matrix.eval_charpoly]
    have hmat : Matrix.scalar (Fin (2 * m)) (-t) - M =
        -(Matrix.scalar (Fin (2 * m)) t - Mᵀ) := by
      rw [hM]
      ext i j
      by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul, ← Matrix.eval_charpoly, Matrix.charpoly_transpose]
  have hcomp : M.charpoly.comp (-Polynomial.X) = M.charpoly := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ ↦ ?_)
    simp [heval t]
  have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff k) hcomp
  rw [coeff_comp_neg_X, Odd.neg_one_pow (Nat.odd_iff.mpr hk)] at hcoeff
  linarith

private lemma aeval_sq_evenPart_eq {R : Type*} [Ring R] [Algebra ℝ R]
    (P : ℝ[X]) (r : ℕ) (hdeg : P.natDegree ≤ 2 * r)
    (hodd : ∀ k : ℕ, k % 2 = 1 → P.coeff k = 0) (x : R) :
    Polynomial.aeval (x ^ 2)
      (∑ m : Fin (r + 1), Polynomial.C (P.coeff (2 * m.val)) * Polynomial.X ^ m.val) =
      Polynomial.aeval x P := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), map_sum]
  simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, ← pow_mul, Algebra.smul_def]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * r + 1)) (fun k ↦ k % 2 = 0)]
  have hzero : ∑ k ∈ (Finset.range (2 * r + 1)).filter (fun k ↦ ¬k % 2 = 0),
      algebraMap ℝ R (P.coeff k) * x ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [hodd k (by omega), map_zero, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (m : Fin (r + 1)) _ ↦ 2 * m.val) ?_ ?_ ?_ ?_
  · intro m _; rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by omega⟩
  · intro m₁ _ m₂ _ h; ext; omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hk1, hk2⟩
    refine ⟨⟨k / 2, by omega⟩, Finset.mem_univ _, ?_⟩
    simp
    omega
  · intro m _; rw [mul_comm 2 m.val]

private lemma evenCharPoly_aeval_sq_eq_zero (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ) :
    let B := constFrenetMatrix (2 * r) (interlaceControls r a b)
    Polynomial.aeval (B ^ 2) (evenCharPoly r a b) = 0 := by
  intro B
  have hdeg : B.charpoly.natDegree ≤ 2 * r := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hodd : ∀ k : ℕ, k % 2 = 1 → B.charpoly.coeff k = 0 :=
    skew_charpoly_odd_coeff_eq_zero B (constFrenetMatrix_transpose (2 * r) _)
  rw [evenCharPoly, aeval_sq_evenPart_eq B.charpoly r hdeg hodd B, Matrix.aeval_self_charpoly]

private lemma evenCharPoly_eval_sq (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ) (t : ℝ) :
    (evenCharPoly r a b).eval (t ^ 2) =
      (constFrenetMatrix (2 * r) (interlaceControls r a b)).charpoly.eval t := by
  let B := constFrenetMatrix (2 * r) (interlaceControls r a b)
  have hdeg : B.charpoly.natDegree ≤ 2 * r := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hodd : ∀ k : ℕ, k % 2 = 1 → B.charpoly.coeff k = 0 :=
    skew_charpoly_odd_coeff_eq_zero B (constFrenetMatrix_transpose (2 * r) _)
  exact aeval_sq_evenPart_eq B.charpoly r hdeg hodd t

private lemma evenCharPoly_monic_and_natDegree (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ) :
    (evenCharPoly r a b).Monic ∧ (evenCharPoly r a b).natDegree = r := by
  let B := constFrenetMatrix (2 * r) (interlaceControls r a b)
  have hB_deg : B.charpoly.natDegree = 2 * r := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hB_lead : B.charpoly.coeff (2 * r) = 1 := by
    simpa [hB_deg] using (Matrix.charpoly_monic B).coeff_natDegree
  have hsplit : evenCharPoly r a b =
      (∑ m : Fin r, Polynomial.C (B.charpoly.coeff (2 * m.val)) * Polynomial.X ^ m.val) +
        Polynomial.X ^ r := by
    rw [evenCharPoly, Fin.sum_univ_castSucc]
    simp [B, hB_lead]
  rw [hsplit]
  rcases r with _ | r
  · simp
  · have hlt : (∑ m : Fin (r + 1),
        Polynomial.C (B.charpoly.coeff (2 * m.val)) * Polynomial.X ^ m.val).natDegree <
        (Polynomial.X ^ (r + 1) : ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ ↦ ?_)
        (Nat.lt_succ_self r)
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp m.isLt)
    exact ⟨(Polynomial.monic_X_pow (r + 1)).add_of_right (Polynomial.degree_lt_degree hlt),
      (Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt).trans
        (Polynomial.natDegree_X_pow (r + 1))⟩

private lemma evenCharPoly_eq_prod_of_roots (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ)
    (p : Fin r → ℕ) (hp_inj : Pairwise (fun i j ↦ p i ≠ p j))
    (hroots : ∀ j : Fin r, (evenCharPoly r a b).eval (-((p j : ℝ) ^ 2)) = 0) :
    evenCharPoly r a b = ∏ j : Fin r, (Polynomial.X + Polynomial.C ((p j : ℝ) ^ 2)) := by
  obtain ⟨hmon₁, hdeg₁⟩ := evenCharPoly_monic_and_natDegree r a b
  let Q : ℝ[X] := ∏ j : Fin r, (Polynomial.X - Polynomial.C (-((p j : ℝ) ^ 2)))
  have hQ_eq : Q = ∏ j : Fin r, (Polynomial.X + Polynomial.C ((p j : ℝ) ^ 2)) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [sub_eq_add_neg]
  rw [← hQ_eq]
  rcases r with _ | r
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hmon₁ hdeg₁]; simp [Q]
  · have hmon₂ : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
    have hdeg₂ : Q.natDegree = r + 1 := by
      dsimp only [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_fin,
        smul_eq_mul, mul_one]
    by_cases hsub : evenCharPoly (r + 1) a b - Q = 0
    · exact sub_eq_zero.mp hsub
    · have hdeg_lt : (evenCharPoly (r + 1) a b - Q).degree <
          (evenCharPoly (r + 1) a b).degree :=
        Polynomial.degree_sub_lt_left
          (by rw [Polynomial.degree_eq_natDegree hmon₁.ne_zero,
            Polynomial.degree_eq_natDegree hmon₂.ne_zero, hdeg₁, hdeg₂])
          hmon₁.ne_zero
          (by rw [hmon₁.leadingCoeff, hmon₂.leadingCoeff])
      have hsub_deg : (evenCharPoly (r + 1) a b - Q).natDegree < r + 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt hsub).mpr
          (by simpa [Polynomial.degree_eq_natDegree hmon₁.ne_zero, hdeg₁] using hdeg_lt)
      have hinj : Function.Injective (fun j : Fin (r + 1) ↦ -((p j : ℝ) ^ 2)) := by
        intro j k hjk
        dsimp only at hjk
        have hsq : (p j : ℝ) ^ 2 = (p k : ℝ) ^ 2 := by linarith
        by_contra hne
        exact hp_inj hne (Nat.cast_injective ((sq_eq_sq₀ (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)).mp hsq))
      have heval : ∀ j : Fin (r + 1),
          (evenCharPoly (r + 1) a b - Q).eval (-((p j : ℝ) ^ 2)) = 0 := by
        intro j
        have hQj : Q.eval (-((p j : ℝ) ^ 2)) = 0 := by
          dsimp only [Q]
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
        rw [Polynomial.eval_sub, hroots j, hQj, sub_zero]
      exact sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
        (evenCharPoly (r + 1) a b - Q) hinj heval (by simpa using hsub_deg))

private lemma charpoly_at_zero (r : ℕ) (a : Fin r → ℝ) :
    (constFrenetMatrix (2 * r) (interlaceControls r a 0)).charpoly =
      ∏ j : Fin r, (Polynomial.X ^ 2 + Polynomial.C ((a j) ^ 2)) := by
  let B₀ := constFrenetMatrix (2 * r) (interlaceControls r a 0)
  let M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ[X] := Matrix.charmatrix B₀
  let bIdx : Fin (2 * r) → Fin r := fun i ↦ ⟨i.val / 2, by omega⟩
  have hBT : Matrix.BlockTriangular M bIdx := by
    intro i j hij
    change j.val / 2 < i.val / 2 at hij
    have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    have h2 : ¬(j.val = i.val + 1) := by omega
    by_cases h1 : i.val = j.val + 1
    · have hodd_j : ¬(j.val % 2 = 0) := by omega
      simp [M, hne, B₀, constFrenetMatrix_apply, h1, interlaceControls_apply, hodd_j]
    · simp [M, hne, B₀, constFrenetMatrix_apply, h1, h2]
  change M.det = _
  rw [hBT.det]
  have himg : Finset.univ.image bIdx = Finset.univ := by
    ext k
    exact ⟨fun _ ↦ Finset.mem_univ k,
      fun _ ↦ Finset.mem_image.mpr ⟨⟨2 * k.val, by omega⟩, Finset.mem_univ _, by ext; simp [bIdx]⟩⟩
  rw [himg]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk_lt : k.val < r := k.isLt
  let e : Fin 2 ≃ {i : Fin (2 * r) // bIdx i = k} :=
    { toFun := fun u ↦ if u = 0 then ⟨⟨2 * k.val, by omega⟩, by ext; simp [bIdx]⟩
        else ⟨⟨2 * k.val + 1, by omega⟩, by ext; simp [bIdx]; omega⟩
      invFun := fun i ↦ if i.1.val % 2 = 0 then 0 else 1
      left_inv := fun u ↦ by fin_cases u <;> simp
      right_inv := fun i ↦ by
        rcases i with ⟨⟨v, hv⟩, hk'⟩
        have hvk : v / 2 = k.val := Fin.ext_iff.mp hk'
        by_cases hmod : v % 2 = 0
        · simp only [hmod, ↓reduceIte]; ext; simp; omega
        · have hne : ¬((1 : Fin 2) = 0) := by decide
          simp only [hmod, ↓reduceIte, hne]; ext; simp; omega }
  let +nondep hFin : Fintype {i : Fin (2 * r) // bIdx i = k} := Fintype.ofEquiv (Fin 2) e
  have hdet_eq : (M.toSquareBlock bIdx k).det =
      (Matrix.reindex e.symm e.symm (M.toSquareBlock bIdx k)).det := by
    convert (Matrix.det_reindex_self e.symm (M.toSquareBlock bIdx k)).symm
  trans (Matrix.reindex e.symm e.symm (M.toSquareBlock bIdx k)).det
  · convert hdet_eq
  rw [Matrix.det_fin_two]
  have hlt_idx : (⟨2 * k.val, by omega⟩ : Fin (2 * r)) < ⟨2 * k.val + 1, by omega⟩ :=
    Fin.mk_lt_mk.mpr (by omega)
  have h00 : (Matrix.reindex e.symm e.symm (M.toSquareBlock bIdx k)) 0 0 = Polynomial.X := by
    change M ⟨2 * k.val, by omega⟩ ⟨2 * k.val, by omega⟩ = Polynomial.X
    simp [M, B₀]
  have h11 : (Matrix.reindex e.symm e.symm (M.toSquareBlock bIdx k)) 1 1 = Polynomial.X := by
    change M ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val + 1, by omega⟩ = Polynomial.X
    simp [M, B₀]
  have h01 : (Matrix.reindex e.symm e.symm (M.toSquareBlock bIdx k)) 0 1 = Polynomial.C (a k) := by
    change M ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ = Polynomial.C (a k)
    simp [M, B₀, Fin.ne_of_lt hlt_idx, show ¬(2 * k.val = 2 * k.val + 1 + 1) from by omega]
  have h10 : (Matrix.reindex e.symm e.symm (M.toSquareBlock bIdx k)) 1 0 = -Polynomial.C (a k) := by
    change M ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val, by omega⟩ = -Polynomial.C (a k)
    simp [M, B₀, (Fin.ne_of_lt hlt_idx).symm]
  rw [h00, h11, h01, h10]
  simp [sq]

private lemma evenCharPoly_at_zero (r : ℕ) (a : Fin r → ℝ) :
    evenCharPoly r a 0 = ∏ j : Fin r, (Polynomial.X + Polynomial.C ((a j) ^ 2)) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hsq_inf : ({x : ℝ | ∃ t : ℝ, t ^ 2 = x} : Set ℝ).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℝ))
      Nat.cast_injective fun n ↦ ⟨Real.sqrt n, Real.sq_sqrt (Nat.cast_nonneg n)⟩
  refine hsq_inf.mono ?_
  intro x hx
  rcases hx with ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [evenCharPoly_eval_sq, charpoly_at_zero]
  simp [Polynomial.eval_prod]

private def IsPolySmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → ℝ[X]) : Prop :=
  ∀ d : ℕ, ContDiff ℝ ⊤ (fun x ↦ (P x).coeff d)

private lemma isPolySmooth_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) : IsPolySmooth (fun x ↦ Polynomial.C (f x)) := by
  intro d
  rcases d with _ | d
  · simpa using hf
  · simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : E ↦ (0 : ℝ)))

private lemma isPolySmooth_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q : E → ℝ[X]} (hP : IsPolySmooth P) (hQ : IsPolySmooth Q) :
    IsPolySmooth (fun x ↦ P x * Q x) := by
  intro d
  simp_rw [Polynomial.coeff_mul]
  exact ContDiff.sum fun kl _ ↦ (hP kl.1).mul (hQ kl.2)

private lemma isPolySmooth_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (P : ι → E → ℝ[X]) (hP : ∀ i ∈ s, IsPolySmooth (P i)) :
    IsPolySmooth (fun x ↦ ∏ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d
    simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : E ↦ ((1 : ℝ[X]).coeff d)))
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      isPolySmooth_mul (hP i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hP j (Finset.mem_insert_of_mem hj))

private lemma isPolySmooth_charpoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (M : E → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ M x i j)) :
    IsPolySmooth (fun x ↦ (M x).charpoly) := by
  intro d
  have hentry : ∀ i j : Fin m, IsPolySmooth (fun x ↦ (Matrix.charmatrix (M x)) i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      intro k
      simpa only [Matrix.charmatrix_apply_eq, Polynomial.coeff_sub] using
        (contDiff_const : ContDiff ℝ ⊤ (fun _ : E ↦ (Polynomial.X : ℝ[X]).coeff k)).sub
          (isPolySmooth_C (hM i i) k)
    · intro k
      simpa only [Matrix.charmatrix_apply_ne _ _ _ hij, Polynomial.coeff_neg] using
        (isPolySmooth_C (hM i j) k).neg
  have hcoeff_eq : ∀ x : E, (M x).charpoly.coeff d =
      ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin m, (Matrix.charmatrix (M x)) (σ i) i).coeff d := by
    intro x
    have hsum_coeff : ∀ (s : Finset (Equiv.Perm (Fin m))) (f : Equiv.Perm (Fin m) → ℝ[X]),
        (∑ σ ∈ s, f σ).coeff d = ∑ σ ∈ s, (f σ).coeff d := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert σ s hσ ih =>
        rw [Finset.sum_insert hσ, Finset.sum_insert hσ, Polynomial.coeff_add, ih]
    rw [Matrix.charpoly, Matrix.det_apply, hsum_coeff]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hcoeff_eq]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (isPolySmooth_prod Finset.univ (fun i x ↦ (Matrix.charmatrix (M x)) (σ i) i)
      (fun i _ ↦ hentry (σ i) i) d)

private noncomputable def coordCLM (k : ℕ) (i : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap

@[simp]
private lemma coordCLM_apply (k : ℕ) (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    coordCLM k i x = x i := rfl

private lemma contDiff_evenCharPolyEval (r : ℕ) (x : ℝ) :
    ContDiff ℝ ⊤ (fun ba : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin r) ↦
      evenCharPolyEval r ba.2 ba.1 x) := by
  have hB : ∀ i j : Fin (2 * r), ContDiff ℝ ⊤
      (fun ba : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin r) ↦
        constFrenetMatrix (2 * r) (interlaceControls r ba.2 ba.1) i j) := by
    intro i j
    simp only [constFrenetMatrix_apply]
    split_ifs
    · simp only [interlaceControls_apply]
      split_ifs
      · exact (coordCLM r _).contDiff.comp contDiff_snd
      · exact (coordCLM (r - 1) _).contDiff.comp contDiff_fst
    · simp only [interlaceControls_apply]
      split_ifs
      · exact ((coordCLM r _).contDiff.comp contDiff_snd).neg
      · exact ((coordCLM (r - 1) _).contDiff.comp contDiff_fst).neg
    · exact contDiff_const
  have hpoly := isPolySmooth_charpoly
    (fun ba : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin r) ↦
      constFrenetMatrix (2 * r) (interlaceControls r ba.2 ba.1)) hB
  simp only [evenCharPolyEval]
  exact ContDiff.sum fun m _ ↦ (hpoly (2 * m.val)).mul contDiff_const

/-- For every `r ≥ 1` and every vector `p : Fin r → ℕ` of pairwise distinct positive integers,
there exists a smooth map `a` from an open neighborhood `U` of `0` in `ℝ^{r-1}` to `ℝ^r` with
`a 0 = p` such that for all `b ∈ U`, all entries `a b j` are positive, `exp (2π B(a b, b)) = 1`,
and `∫ t in 0..2π, exp (t B(a b, b)) *ᵥ e₀ = 0`. -/
theorem even_constant_openings (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp_pos : ∀ j, 0 < p j) (hp_inj : Pairwise (fun i j ↦ p i ≠ p j)) :
    ∃ U : Set (EuclideanSpace ℝ (Fin (r - 1))),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin (r - 1))) ∈ U ∧
      ∃ a : EuclideanSpace ℝ (Fin (r - 1)) → EuclideanSpace ℝ (Fin r),
        ContDiffOn ℝ ⊤ a U ∧
        (∀ j : Fin r, a 0 j = (p j : ℝ)) ∧
        Tendsto a (𝓝 0)
          (𝓝 ((EuclideanSpace.equiv (Fin r) ℝ).symm fun j ↦ (p j : ℝ))) ∧
        ∀ b ∈ U,
          (∀ j : Fin r, 0 < a b j) ∧
          let B := constFrenetMatrix (2 * r) (interlaceControls r (a b) b)
          NormedSpace.exp ((2 * Real.pi) • B) = 1 ∧
          (∫ t in (0 : ℝ)..2 * Real.pi,
            NormedSpace.exp (t • B) *ᵥ Pi.single ⟨0, by omega⟩ 1) = 0 := by
  let E₁ := EuclideanSpace ℝ (Fin (r - 1))
  let E₂ := EuclideanSpace ℝ (Fin r)
  let toE₂ := (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap
  let pVec : E₂ := (EuclideanSpace.equiv (Fin r) ℝ).symm fun j ↦ (p j : ℝ)
  have hpVec_apply : ∀ j : Fin r, pVec j = (p j : ℝ) := fun _ ↦ rfl
  let Φ : E₁ × E₂ → E₂ := fun ba ↦
    (EuclideanSpace.equiv (Fin r) ℝ).symm fun j ↦
      evenCharPolyEval r ba.2 ba.1 (-((p j : ℝ) ^ 2))
  have hΦ_smooth : ContDiff ℝ ⊤ Φ :=
    toE₂.contDiff.comp (contDiff_pi.2 fun j ↦ contDiff_evenCharPolyEval r (-((p j : ℝ) ^ 2)))
  have hΦ_zero : ∀ y : E₂, Φ (0, y) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm fun j ↦
        ∏ k : Fin r, (y k ^ 2 - (p j : ℝ) ^ 2) := by
    intro y
    ext j
    dsimp only [Φ]
    simp only [← evenCharPoly_eval_eq]
    rw [show (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin (r - 1)))) = 0 from rfl,
      evenCharPoly_at_zero]
    change (∏ k : Fin r, (Polynomial.X + Polynomial.C (y k ^ 2))).eval (-((p j : ℝ) ^ 2)) =
      ∏ k : Fin r, (y k ^ 2 - (p j : ℝ) ^ 2)
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [sub_eq_add_neg, add_comm]
  have hΦ_base : Φ (0, pVec) = 0 := by
    rw [hΦ_zero]
    ext j
    dsimp only [pVec]
    simp only [PiLp.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  let d : Fin r → ℝ := fun j ↦
    2 * (p j : ℝ) * ∏ k ∈ Finset.univ.erase j, ((p k : ℝ) ^ 2 - (p j : ℝ) ^ 2)
  have hd_ne : ∀ j : Fin r, d j ≠ 0 := by
    intro j
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (hp_pos j).ne')) ?_
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_erase] at hk
    have hpkj : (p k : ℝ) ≠ (p j : ℝ) := Nat.cast_injective.ne (hp_inj hk.1)
    exact sub_ne_zero.mpr (fun h ↦ hpkj (by nlinarith))
  let D : E₂ →L[ℝ] E₂ := toE₂.comp (ContinuousLinearMap.pi fun j ↦ d j • coordCLM r j)
  have hD_fderiv : HasFDerivAt (fun y : E₂ ↦ Φ (0, y)) D pVec := by
    rw [funext hΦ_zero]
    refine toE₂.hasFDerivAt.comp pVec (hasFDerivAt_pi.2 fun j ↦ ?_)
    have hcoord : ∀ k : Fin r,
        HasFDerivAt (fun y : E₂ ↦ y k ^ 2 - (p j : ℝ) ^ 2)
          ((2 * (p k : ℝ)) • coordCLM r k) pVec := by
      intro k
      have hsq : (fun y : E₂ ↦ y k ^ 2 - (p j : ℝ) ^ 2) =
          fun y : E₂ ↦ y k * y k - (p j : ℝ) ^ 2 := by
        ext y; ring
      have hder : ((2 * (p k : ℝ)) • coordCLM r k) =
          (coordCLM r k pVec) • coordCLM r k + (coordCLM r k pVec) • coordCLM r k := by
        ext v
        simp [hpVec_apply, smul_eq_mul]
        ring
      rw [hsq, hder]
      exact ((coordCLM r k).hasFDerivAt.mul (coordCLM r k).hasFDerivAt).sub_const _
    have hprod := HasFDerivAt.finsetProd (u := Finset.univ) fun k _ ↦ hcoord k
    convert hprod using 1
    ext v
    simp only [smul_apply, coordCLM_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      hpVec_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ k ∈ Finset.univ.erase j,
        (∏ m ∈ Finset.univ.erase k, ((p m : ℝ) ^ 2 - (p j : ℝ) ^ 2)) *
          (2 * (p k : ℝ) * v k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase] at hk
      have hprod0 : ∏ m ∈ Finset.univ.erase k, ((p m : ℝ) ^ 2 - (p j : ℝ) ^ 2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk.1.symm, Finset.mem_univ j⟩) (sub_self _)
      rw [hprod0, zero_mul]
    rw [hrest, add_zero]
    dsimp only [d]
    ring
  have hn : (⊤ : ℕ∞ω) ≠ 0 := by decide
  have hpart : fderiv ℝ Φ (0, pVec) ∘L ContinuousLinearMap.inr ℝ E₁ E₂ = D :=
    ((hΦ_smooth.differentiable hn (0, pVec)).hasFDerivAt.comp pVec
      (ContinuousLinearMap.inr ℝ E₁ E₂).hasFDerivAt).unique hD_fderiv
  have hi : (fderiv ℝ Φ (0, pVec) ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible := by
    rw [hpart]
    let Dinv : E₂ →L[ℝ] E₂ := toE₂.comp (ContinuousLinearMap.pi fun j ↦ (d j)⁻¹ • coordCLM r j)
    let Dequiv : E₂ ≃L[ℝ] E₂ :=
      { toLinearEquiv :=
          { toFun := D
            invFun := Dinv
            map_add' := D.map_add
            map_smul' := D.map_smul
            left_inv := fun y ↦ by
              ext j
              change (d j)⁻¹ * (d j * y j) = y j
              rw [← mul_assoc, inv_mul_cancel₀ (hd_ne j), one_mul]
            right_inv := fun y ↦ by
              ext j
              change d j * ((d j)⁻¹ * y j) = y j
              rw [← mul_assoc, mul_inv_cancel₀ (hd_ne j), one_mul] }
        continuous_toFun := D.continuous
        continuous_invFun := Dinv.continuous }
    exact ⟨Dequiv, rfl⟩
  obtain ⟨U₀, hU₀_open, h0U₀, hU₀_cd⟩ :=
    hΦ_smooth.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ
      (Set.mem_univ (0, pVec)) hn hi
  set a := (hΦ_smooth.contDiffOn.contDiffAt
    (isOpen_univ.mem_nhds (Set.mem_univ (0, pVec)))).implicitFunction hn hi
  have ha_self : a 0 = pVec := ContDiffAt.implicitFunction_apply_self _ hn hi
  have ha_ev : ∀ᶠ b in 𝓝 (0 : E₁), Φ (b, a b) = Φ (0, pVec) :=
    ContDiffAt.eventually_apply_implicitFunction _ hn hi
  obtain ⟨U₁, hU₁_sub, hU₁_open, h0U₁⟩ := eventually_nhds_iff.mp ha_ev
  have ha_cont : ContinuousAt a 0 := hU₀_cd.continuousOn.continuousAt (hU₀_open.mem_nhds h0U₀)
  have ha_tend : Tendsto a (𝓝 0) (𝓝 pVec) := by rw [← ha_self]; exact ha_cont
  have hpos_ev : ∀ᶠ b in 𝓝 (0 : E₁), ∀ j : Fin r, 0 < a b j := by
    rw [eventually_all]
    intro j
    have hj_cont : ContinuousAt (fun b : E₁ ↦ a b j) 0 :=
      (coordCLM r j).continuous.continuousAt.comp ha_cont
    have hj0 : 0 < a 0 j := by rw [ha_self, hpVec_apply]; exact Nat.cast_pos.mpr (hp_pos j)
    exact hj_cont.eventually (Ioi_mem_nhds hj0)
  obtain ⟨U₂, hU₂_sub, hU₂_open, h0U₂⟩ := eventually_nhds_iff.mp hpos_ev
  refine ⟨U₀ ∩ (U₁ ∩ U₂), hU₀_open.inter (hU₁_open.inter hU₂_open), ⟨h0U₀, h0U₁, h0U₂⟩,
    a, hU₀_cd.mono Set.inter_subset_left, fun j ↦ by rw [ha_self, hpVec_apply], ha_tend,
    fun b hb ↦ ?_⟩
  have hb_pos : ∀ j : Fin r, 0 < a b j := hU₂_sub b hb.2.2
  have hΦ_b : Φ (b, a b) = 0 := (hU₁_sub b hb.2.1).trans hΦ_base
  have hroots : ∀ j : Fin r, (evenCharPoly r (a b) b).eval (-((p j : ℝ) ^ 2)) = 0 := by
    intro j
    rw [evenCharPoly_eval_eq]
    have hj := congrArg (fun y : E₂ ↦ y j) hΦ_b
    simpa [Φ] using hj
  have hpoly_eq := evenCharPoly_eq_prod_of_roots r (a b) b p hp_inj hroots
  let B := constFrenetMatrix (2 * r) (interlaceControls r (a b) b)
  have hann : ((List.finRange r).map fun j ↦
      B ^ 2 + ((p j : ℝ) ^ 2) • (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ)).prod = 0 := by
    have h1 := evenCharPoly_aeval_sq_eq_zero r (a b) b
    change Polynomial.aeval (B ^ 2) (evenCharPoly r (a b) b) = 0 at h1
    rw [hpoly_eq] at h1
    change Polynomial.aeval (B ^ 2)
      (((List.finRange r).map fun j ↦ Polynomial.X + Polynomial.C ((p j : ℝ) ^ 2)).prod) = 0 at h1
    rw [map_list_prod, List.map_map] at h1
    simp only [Function.comp_def, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at h1
    exact h1
  obtain ⟨hexp, _, hint⟩ :=
    exp_two_pi_eq_one_and_integral_eq_zero_of_annihilate B p hp_pos hp_inj hann
  exact ⟨hb_pos, hexp, hint (Pi.single ⟨0, by omega⟩ 1)⟩

/-- In every even dimension `2r` (`r ≥ 1`), the one-tangent-turn decorated vector
`(1, 2, …, r)` admits smooth positive constant-control openings. -/
theorem even_one_turn_constant_opening (r : ℕ) (hr : 1 ≤ r) :
    let p : Fin r → ℕ := fun j ↦ j.val + 1
    ∃ U : Set (EuclideanSpace ℝ (Fin (r - 1))),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin (r - 1))) ∈ U ∧
      ∃ a : EuclideanSpace ℝ (Fin (r - 1)) → EuclideanSpace ℝ (Fin r),
        ContDiffOn ℝ ⊤ a U ∧
        (∀ j : Fin r, a 0 j = (p j : ℝ)) ∧
        Tendsto a (𝓝 0)
          (𝓝 ((EuclideanSpace.equiv (Fin r) ℝ).symm fun j ↦ (p j : ℝ))) ∧
        ∀ b ∈ U,
          (∀ j : Fin r, 0 < a b j) ∧
          let B := constFrenetMatrix (2 * r) (interlaceControls r (a b) b)
          NormedSpace.exp ((2 * Real.pi) • B) = 1 ∧
          (∫ t in (0 : ℝ)..2 * Real.pi,
            NormedSpace.exp (t • B) *ᵥ Pi.single ⟨0, by omega⟩ 1) = 0 := by
  intro p
  refine even_constant_openings r hr p (fun j ↦ Nat.succ_pos j.val) fun i j hij h ↦
    hij (Fin.ext (Nat.succ.inj h))

/-! ### Odd-Dimensional Constant-Control Kernel-Drift Obstruction -/

private lemma constFrenetMatrix_subdiag {n : ℕ} (a : Fin (n - 1) → ℝ)
    {i j : Fin n} (h : i.val = j.val + 1) :
    constFrenetMatrix n a i j = a ⟨j.val, Nat.lt_sub_of_add_lt (h ▸ i.isLt)⟩ :=
  dite_eq_left h

private lemma constFrenetMatrix_superdiag {n : ℕ} (a : Fin (n - 1) → ℝ)
    {i j : Fin n} (h : j.val = i.val + 1) :
    constFrenetMatrix n a i j = -a ⟨i.val, Nat.lt_sub_of_add_lt (h ▸ j.isLt)⟩ := by
  have h1 : i.val ≠ j.val + 1 := by omega
  rw [constFrenetMatrix_apply, dite_eq_right h1, dite_eq_left h]

private lemma constFrenetMatrix_offdiag {n : ℕ} (a : Fin (n - 1) → ℝ)
    {i j : Fin n} (h₁ : i.val ≠ j.val + 1) (h₂ : j.val ≠ i.val + 1) :
    constFrenetMatrix n a i j = 0 := by
  rw [constFrenetMatrix_apply, dite_eq_right h₁, dite_eq_right h₂]

private lemma constFrenetMatrix_mulVec_zero {n : ℕ} (hn : 0 < n)
    (a : Fin (n - 1) → ℝ) (w : Fin n → ℝ) :
    (constFrenetMatrix n a *ᵥ w) ⟨0, hn⟩ =
      if h : 1 < n then -a ⟨0, by omega⟩ * w ⟨1, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h1 : 1 < n
  · rw [dite_eq_left h1]
    let j₁ : Fin n := ⟨1, h1⟩
    rw [Finset.sum_eq_single j₁ ?_ (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
      constFrenetMatrix_superdiag a rfl]
    intro j _ hj
    have hj1 : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
    rw [constFrenetMatrix_offdiag a (by simp) (by simp; omega), zero_mul]
  · rw [dite_eq_right h1]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : j.val < n := j.isLt
    rw [constFrenetMatrix_offdiag a (by simp) (by simp; omega), zero_mul]

private lemma constFrenetMatrix_mulVec_succ {n k : ℕ} (hk : k + 1 < n)
    (a : Fin (n - 1) → ℝ) (w : Fin n → ℝ) :
    (constFrenetMatrix n a *ᵥ w) ⟨k + 1, hk⟩ =
      a ⟨k, by omega⟩ * w ⟨k, by omega⟩ -
        if h : k + 2 < n then a ⟨k + 1, by omega⟩ * w ⟨k + 2, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  let j₀ : Fin n := ⟨k, by omega⟩
  by_cases h2 : k + 2 < n
  · rw [dite_eq_left h2]
    let j₁ : Fin n := ⟨k + 2, h2⟩
    have hj01 : j₀ ≠ j₁ := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
    have hsum : ∑ j : Fin n, constFrenetMatrix n a ⟨k + 1, hk⟩ j * w j =
        constFrenetMatrix n a ⟨k + 1, hk⟩ j₀ * w j₀ +
          constFrenetMatrix n a ⟨k + 1, hk⟩ j₁ * w j₁ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      congr 1
      refine Finset.sum_eq_single j₁ ?_
        (fun hmem ↦ absurd (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩) hmem)
      intro j hj hne1
      rw [Finset.mem_erase] at hj
      have hj0 : j.val ≠ k := fun h ↦ hj.1 (Fin.ext h)
      have hj1 : j.val ≠ k + 2 := fun h ↦ hne1 (Fin.ext h)
      rw [constFrenetMatrix_offdiag a (by simp; omega) (by simp; omega), zero_mul]
    have hb0 : constFrenetMatrix n a ⟨k + 1, hk⟩ j₀ = a ⟨k, by omega⟩ :=
      constFrenetMatrix_subdiag a rfl
    have hb1 : constFrenetMatrix n a ⟨k + 1, hk⟩ j₁ = -a ⟨k + 1, by omega⟩ :=
      constFrenetMatrix_superdiag a rfl
    rw [hsum, hb0, hb1]
    ring
  · rw [dite_eq_right h2, sub_zero,
      Finset.sum_eq_single j₀ ?_ (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
      constFrenetMatrix_subdiag a rfl]
    intro j _ hj0
    have hjv : j.val ≠ k := fun h ↦ hj0 (Fin.ext h)
    have hjlt : j.val < n := j.isLt
    rw [constFrenetMatrix_offdiag a (by simp; omega) (by simp; omega), zero_mul]

private noncomputable def oddFrenetKernelVec (r : ℕ) (a : Fin (2 * r) → ℝ) :
    Fin (2 * r + 1) → ℝ := fun i ↦
  if h : i.val % 2 = 0 then
    ∏ k ∈ Finset.range (i.val / 2),
      if hk : 2 * k + 1 < 2 * r then a ⟨2 * k, by omega⟩ / a ⟨2 * k + 1, hk⟩ else 1
  else
    0

@[simp]
private lemma oddFrenetKernelVec_zero (r : ℕ) (a : Fin (2 * r) → ℝ) :
    oddFrenetKernelVec r a 0 = 1 := by
  simp [oddFrenetKernelVec]

private lemma oddFrenetKernelVec_odd (r m : ℕ) (hm : 2 * m + 1 < 2 * r + 1)
    (a : Fin (2 * r) → ℝ) :
    oddFrenetKernelVec r a ⟨2 * m + 1, hm⟩ = 0 := by
  simp [oddFrenetKernelVec]

private lemma oddFrenetKernelVec_even_succ (r m : ℕ) (hm : 2 * m + 2 < 2 * r + 1)
    (a : Fin (2 * r) → ℝ) :
    oddFrenetKernelVec r a ⟨2 * m + 2, hm⟩ =
      (a ⟨2 * m, by omega⟩ / a ⟨2 * m + 1, by omega⟩) *
        oddFrenetKernelVec r a ⟨2 * m, by omega⟩ := by
  have hmod1 : (2 * m + 2) % 2 = 0 := by omega
  have hmod0 : (2 * m) % 2 = 0 := by omega
  have hk : 2 * m + 1 < 2 * r := by omega
  simp only [oddFrenetKernelVec, hmod1, hmod0, ↓reduceDIte]
  rw [show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m) / 2 = m by omega,
    Finset.prod_range_succ, dite_eq_left hk, mul_comm]

private lemma mulVec_oddFrenetKernelVec (r : ℕ) (a : Fin (2 * r) → ℝ) (ha : ∀ i, a i ≠ 0) :
    (constFrenetMatrix (2 * r + 1) a) *ᵥ oddFrenetKernelVec r a = 0 := by
  ext i
  simp only [Pi.zero_apply]
  rcases i with ⟨iv, hiv⟩
  rcases iv with _ | k
  · have hpos : 0 < 2 * r + 1 := Nat.add_pos_right _ zero_lt_one
    change (constFrenetMatrix (2 * r + 1) a *ᵥ oddFrenetKernelVec r a) ⟨0, hpos⟩ = 0
    rw [constFrenetMatrix_mulVec_zero hpos a]
    split_ifs with h1
    · rw [show (⟨1, h1⟩ : Fin (2 * r + 1)) = ⟨2 * 0 + 1, h1⟩ from rfl,
        oddFrenetKernelVec_odd, mul_zero]
    · rfl
  · rw [constFrenetMatrix_mulVec_succ hiv a]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2 : m + m + 2 < 2 * r + 1 := by omega
      rw [dite_eq_left h2]
      have hm1 : (⟨m + m, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * m, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hm2 : (⟨m + m + 2, h2⟩ : Fin (2 * r + 1)) = ⟨2 * m + 2, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hm1, hm2, oddFrenetKernelVec_even_succ]
      have hne : a ⟨2 * m + 1, by omega⟩ ≠ 0 := ha ⟨2 * m + 1, by omega⟩
      have ha_eq : (⟨m + m, by omega⟩ : Fin (2 * r)) = ⟨2 * m, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hb_eq : (⟨m + m + 1, by omega⟩ : Fin (2 * r)) = ⟨2 * m + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [ha_eq, hb_eq]
      field_simp
      ring
    · rw [oddFrenetKernelVec_odd, mul_zero, zero_sub, neg_eq_zero]
      split_ifs with h2
      · have hodd2 : (⟨2 * m + 1 + 2, h2⟩ : Fin (2 * r + 1)) =
            ⟨2 * (m + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hodd2, oddFrenetKernelVec_odd, mul_zero]
      · rfl

private lemma eq_smul_oddFrenetKernelVec_of_mulVec_eq_zero (r : ℕ)
    (a : Fin (2 * r) → ℝ) (ha : ∀ i, a i ≠ 0) (w : Fin (2 * r + 1) → ℝ)
    (hw : (constFrenetMatrix (2 * r + 1) a) *ᵥ w = 0) :
    w = w 0 • oddFrenetKernelVec r a := by
  ext ⟨iv, hiv⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  induction iv using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · have hpos : 0 < 2 * r + 1 := Nat.add_pos_right _ zero_lt_one
      have h0 := congrFun hw ⟨0, hpos⟩
      simp only [Pi.zero_apply] at h0
      rw [constFrenetMatrix_mulVec_zero hpos a, dite_eq_left hiv] at h0
      have hw1 : w ⟨1, hiv⟩ = 0 := by
        rcases mul_eq_zero.mp h0 with ha0 | hw1
        · exact absurd (neg_eq_zero.mp ha0) (ha ⟨0, by omega⟩)
        · exact hw1
      rw [hw1, show (⟨1, hiv⟩ : Fin (2 * r + 1)) = ⟨2 * 0 + 1, hiv⟩ from rfl,
        oddFrenetKernelVec_odd, mul_zero]
    · have hm1 : m + 1 < 2 * r + 1 := by omega
      have hsucc := congrFun hw ⟨m + 1, hm1⟩
      simp only [Pi.zero_apply] at hsucc
      rw [constFrenetMatrix_mulVec_succ hm1 a, dite_eq_left hiv] at hsucc
      have ha_ne : a ⟨m + 1, by omega⟩ ≠ 0 := ha ⟨m + 1, by omega⟩
      have hw_rec : w ⟨m + 2, hiv⟩ =
          (a ⟨m, by omega⟩ / a ⟨m + 1, by omega⟩) * w ⟨m, by omega⟩ := by
        have hmul : a ⟨m + 1, by omega⟩ * w ⟨m + 2, hiv⟩ =
            a ⟨m, by omega⟩ * w ⟨m, by omega⟩ := by linarith
        field_simp
        linarith
      have ihm := ih m (by omega) (by omega)
      rw [hw_rec, ihm]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : (⟨k + k, by omega⟩ : Fin (2 * r + 1)) = ⟨2 * k, by omega⟩ :=
          Fin.ext (by simp; omega)
        have h2k2 : (⟨k + k + 2, hiv⟩ : Fin (2 * r + 1)) = ⟨2 * k + 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        have ha0 : (⟨k + k, by omega⟩ : Fin (2 * r)) = ⟨2 * k, by omega⟩ :=
          Fin.ext (by simp; omega)
        have ha1 : (⟨k + k + 1, by omega⟩ : Fin (2 * r)) = ⟨2 * k + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [h2k, h2k2, oddFrenetKernelVec_even_succ, ha0, ha1]
        ring
      · have hodd2 : (⟨2 * k + 1 + 2, hiv⟩ : Fin (2 * r + 1)) =
            ⟨2 * (k + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [oddFrenetKernelVec_odd, hodd2, oddFrenetKernelVec_odd]
        ring

private noncomputable def dotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ v ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
      map_smul' := fun c w ↦ dotProduct_smul c v w }
    (∑ i : Fin n, ‖v i‖)
    fun w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Real.norm_eq_abs]
      calc |∑ i : Fin n, v i * w i|
          ≤ ∑ i : Fin n, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |v i| * |w i| := by simp_rw [abs_mul]
        _ ≤ ∑ i : Fin n, |v i| * ‖w‖ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (abs_nonneg _)
        _ = (∑ i : Fin n, |v i|) * ‖w‖ := by rw [← Finset.sum_mul]

@[simp]
private lemma dotCLM_apply {n : ℕ} (v w : Fin n → ℝ) : dotCLM v w = v ⬝ᵥ w := rfl

/-- In odd dimension `2r + 1`, no positive constant Frenet control can close both the frame
and the base curve: whenever `exp (T B) = 1` for `T > 0` and `a_i > 0`, the base-curve
period integral `∫ t in 0..T, exp (t B) *ᵥ e₀` is nonzero. -/
theorem odd_constant_control_obstruction (r : ℕ) (a : Fin (2 * r) → ℝ)
    (ha : ∀ i, 0 < a i) {T : ℝ} (hT : 0 < T)
    (hexp : NormedSpace.exp (T • constFrenetMatrix (2 * r + 1) a) = 1) :
    (∫ t in (0 : ℝ)..T,
      NormedSpace.exp (t • constFrenetMatrix (2 * r + 1) a) *ᵥ Pi.single 0 1) ≠ 0 := by
  let +nondep hAlgQ : NormedAlgebra ℚ (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ) :=
    .restrictScalars ℚ ℝ _
  let B := constFrenetMatrix (2 * r + 1) a
  let e₀ : Fin (2 * r + 1) → ℝ := Pi.single 0 1
  let v := oddFrenetKernelVec r a
  have ha_ne : ∀ i, a i ≠ 0 := fun i ↦ (ha i).ne'
  have hBv : B *ᵥ v = 0 := mulVec_oddFrenetKernelVec r a ha_ne
  have hBTv : Bᵀ *ᵥ v = 0 := by
    rw [constFrenetMatrix_transpose, Matrix.neg_mulVec, hBv, neg_zero]
  have hdot_const : ∀ t : ℝ, v ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ e₀) = 1 := by
    intro t
    let φ : ℝ → ℝ := fun s ↦ v ⬝ᵥ (NormedSpace.exp (s • B) *ᵥ e₀)
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
          (B * NormedSpace.exp (s • B)) s := hasDerivAt_exp_smul_const' B s
      have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B) *ᵥ e₀)
          ((B * NormedSpace.exp (s • B)) *ᵥ e₀) s :=
        (evalMulVecCLM e₀).hasFDerivAt.comp_hasDerivAt s h1
      have h3 : HasDerivAt φ (v ⬝ᵥ ((B * NormedSpace.exp (s • B)) *ᵥ e₀)) s :=
        (dotCLM v).hasFDerivAt.comp_hasDerivAt s h2
      have hzero : v ⬝ᵥ ((B * NormedSpace.exp (s • B)) *ᵥ e₀) = 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hBTv, zero_dotProduct]
      rwa [hzero] at h3
    have hconst : φ t = φ 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv s).differentiableAt)
        (fun s ↦ (hφ_deriv s).deriv) t 0
    have h0 : φ 0 = 1 := by
      simp only [φ, e₀, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
      simp [v, dotProduct_single]
    exact hconst.trans h0
  let w : Fin (2 * r + 1) → ℝ := ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • B) *ᵥ e₀
  change w ≠ 0
  have hint_exp : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • B)) volume 0 T :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).intervalIntegrable 0 T
  have hint_vec : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • B) *ᵥ e₀) volume 0 T :=
    ((evalMulVecCLM e₀).continuous.comp
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))).intervalIntegrable
      0 T
  have hderiv_mul : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B)) (B * NormedSpace.exp (s • B)) s :=
    fun s _ ↦ hasDerivAt_exp_smul_const' B s
  have hint_mul : IntervalIntegrable (fun s : ℝ ↦ B * NormedSpace.exp (s • B)) volume 0 T :=
    (Continuous.mul continuous_const
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))).intervalIntegrable
      0 T
  have hB_int : B * (∫ s in (0 : ℝ)..T, NormedSpace.exp (s • B)) = 0 := by
    have hL := (ContinuousLinearMap.mul ℝ (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ)
      B).intervalIntegral_comp_comm hint_exp
    have hFTC : (∫ s in (0 : ℝ)..T, B * NormedSpace.exp (s • B)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_mul hint_mul, hexp, zero_smul,
        NormedSpace.exp_zero, sub_self]
    change (ContinuousLinearMap.mul ℝ (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ) B)
      (∫ s in (0 : ℝ)..T, NormedSpace.exp (s • B)) = 0
    rw [← hL]
    simpa [ContinuousLinearMap.mul_apply'] using hFTC
  have hw_eq : w = (∫ s in (0 : ℝ)..T, NormedSpace.exp (s • B)) *ᵥ e₀ := by
    simpa [w] using (evalMulVecCLM e₀).intervalIntegral_comp_comm hint_exp
  have hBw : B *ᵥ w = 0 := by rw [hw_eq, Matrix.mulVec_mulVec, hB_int, Matrix.zero_mulVec]
  have hw_smul : w = w 0 • v := eq_smul_oddFrenetKernelVec_of_mulVec_eq_zero r a ha_ne w hBw
  have hdot_w : v ⬝ᵥ w = T := by
    have hL := (dotCLM v).intervalIntegral_comp_comm hint_vec
    simp only [dotCLM_apply] at hL
    rw [← hL]
    simp_rw [hdot_const]
    simp
  have hdot_smul : v ⬝ᵥ w = w 0 * (v ⬝ᵥ v) := by
    nth_rw 1 [hw_smul]
    rw [dotProduct_smul, smul_eq_mul]
  intro hw0
  have h0 : w 0 = 0 := congrFun hw0 0
  rw [h0, zero_mul] at hdot_smul
  linarith

end Papers.arxiv_2606_10606
