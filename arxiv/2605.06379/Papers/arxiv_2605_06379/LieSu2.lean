module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Xuan Zhang, Jing-Ling Chen, "Systematic Extraction of Exact Yang-Mills Solutions via Algebraic
Tensor Ring Decomposition", arXiv:2605.06379 (v1), https://arxiv.org/abs/2605.06379. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2605.06379/README.md. -/

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Canonical `su(2)` Basis, Structure Constants, and Rotated Gauge Frames

Canonical anti-Hermitian Pauli generators `T₁, T₂, T₃ ∈ LieAlgebra.Unitary.su (Fin 2)`, normed
space structure on `LieAlgebra.Unitary.su N`, structure constants `f^{abc} = ε_{abc}`, matrix
exponential `U(θ) = exp(θ T₃) ∈ SU(2)`, and the locally rotated transverse frame
`T_{1,2}(θ) = U(θ)⁻¹ T_{1,2} U(θ)`.

## Main declarations

* `Papers.«arxiv-2605.06379».instNormedAddCommGroupSu`,
  `Papers.«arxiv-2605.06379».instNormedSpaceSu`, `Papers.«arxiv-2605.06379».suValCLM`
* `Papers.«arxiv-2605.06379».su2Gen`, `Papers.«arxiv-2605.06379».su2StructureConst`,
  `Papers.«arxiv-2605.06379».su2StructureConst_contract`,
  `Papers.«arxiv-2605.06379».linearIndependent_su2Gen`
* `Papers.«arxiv-2605.06379».su2Exp`, `Papers.«arxiv-2605.06379».su2Exp_mem_specialUnitaryGroup`,
  `Papers.«arxiv-2605.06379».su2RotT1`, `Papers.«arxiv-2605.06379».su2RotT2`,
  `Papers.«arxiv-2605.06379».trace_su2Rot_combo_re`,
  `Papers.«arxiv-2605.06379».linearIndependent_su2Rot`,
  `Papers.«arxiv-2605.06379».su2Rot_combo_eq_zero_iff`

## Source correspondence

`Ring-Method-v4.tex` (`arXiv:2605.06379v1`):

* Section III (`\label{sec:color_waves}`): `su2Gen`, `su2Exp`, `su2RotT1`, `su2RotT2`.
* Section IV (`\label{sec:static_flux_tubes}`): `su2Exp`, `su2RotT1`, `su2RotT2`.
* Section VI (`\label{sec:discussion}`): `su2StructureConst`, `su2StructureConst_contract`.
-/

public section

namespace Papers.arxiv_2605_06379

open Complex Matrix
open scoped Matrix Matrix.Norms.Elementwise

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Scoped normed space structure on `LieAlgebra.Unitary.su` -/

/-- Scoped elementwise-sup norm group structure on `LieAlgebra.Unitary.su N`, compatible with the
standard product topology and `ℝ`-module structure on `Matrix N N ℂ`. -/
noncomputable scoped instance instNormedAddCommGroupSu (N : Type*) [Fintype N] [DecidableEq N] :
    NormedAddCommGroup (LieAlgebra.Unitary.su N) :=
  Submodule.normedAddCommGroup (LieAlgebra.Unitary.su N).toSubmodule

/-- Scoped real normed space structure on `LieAlgebra.Unitary.su N`. -/
noncomputable scoped instance instNormedSpaceSu (N : Type*) [Fintype N] [DecidableEq N] :
    NormedSpace ℝ (LieAlgebra.Unitary.su N) :=
  Submodule.normedSpace (LieAlgebra.Unitary.su N).toSubmodule

/-- Continuous linear inclusion of `LieAlgebra.Unitary.su N` into `Matrix N N ℂ`. -/
noncomputable def suValCLM (N : Type*) [Fintype N] [DecidableEq N] :
    LieAlgebra.Unitary.su N →L[ℝ] Matrix N N ℂ :=
  (LieAlgebra.Unitary.su N).toSubmodule.subtypeL

@[simp]
theorem suValCLM_apply {N : Type*} [Fintype N] [DecidableEq N] (X : LieAlgebra.Unitary.su N) :
    suValCLM N X = (X : Matrix N N ℂ) := by
  unfold suValCLM; rfl

/-! ### Anti-Hermitian `su(2)` Pauli generators and structure constants -/

private noncomputable def su2Mat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of ![![0, -(I / 2)], ![-(I / 2), 0]]
  | 1 => Matrix.of ![![0, -(1 / 2 : ℂ)], ![(1 / 2 : ℂ), 0]]
  | 2 => Matrix.of ![![-(I / 2), 0], ![0, I / 2]]

private lemma su2Mat_mem_su (a : Fin 3) : su2Mat a ∈ LieAlgebra.Unitary.su (Fin 2) := by
  rw [LieAlgebra.Unitary.mem_su]
  fin_cases a <;> refine ⟨?_, ?_⟩
  all_goals
    first
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat, Matrix.conjTranspose_apply] <;>
        ring)
    | simp [su2Mat, Matrix.trace, Fin.sum_univ_two]

/-- Anti-Hermitian `su(2)` generators `T_a = -i σ_a / 2` (`a = 0, 1, 2` for `T₁, T₂, T₃`). -/
noncomputable def su2Gen (a : Fin 3) : LieAlgebra.Unitary.su (Fin 2) :=
  ⟨su2Mat a, su2Mat_mem_su a⟩

private lemma coe_su2Gen_eq (a : Fin 3) :
    (su2Gen a : Matrix (Fin 2) (Fin 2) ℂ) = su2Mat a := by
  unfold su2Gen; rfl

private lemma su2_comm_helper {a b : Fin 3} {X : LieAlgebra.Unitary.su (Fin 2)}
    (h : su2Mat a * su2Mat b - su2Mat b * su2Mat a = (X : Matrix (Fin 2) (Fin 2) ℂ)) :
    ⁅su2Gen a, su2Gen b⁆ = X := by
  ext i j
  change ((su2Gen a : Matrix (Fin 2) (Fin 2) ℂ) * (su2Gen b : Matrix (Fin 2) (Fin 2) ℂ) -
    (su2Gen b : Matrix (Fin 2) (Fin 2) ℂ) * (su2Gen a : Matrix (Fin 2) (Fin 2) ℂ)) i j =
    (X : Matrix (Fin 2) (Fin 2) ℂ) i j
  rw [coe_su2Gen_eq, coe_su2Gen_eq, h]

@[simp]
theorem su2Gen_bracket_zero_one : ⁅su2Gen 0, su2Gen 1⁆ = su2Gen 2 := by
  refine su2_comm_helper ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_su2Gen_eq, su2Mat] <;> ring

@[simp]
theorem su2Gen_bracket_one_two : ⁅su2Gen 1, su2Gen 2⁆ = su2Gen 0 := by
  refine su2_comm_helper ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_su2Gen_eq, su2Mat] <;> ring

@[simp]
theorem su2Gen_bracket_two_zero : ⁅su2Gen 2, su2Gen 0⁆ = su2Gen 1 := by
  refine su2_comm_helper ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_su2Gen_eq, su2Mat] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

@[simp]
theorem su2Gen_bracket_one_zero : ⁅su2Gen 1, su2Gen 0⁆ = -su2Gen 2 := by
  rw [← lie_skew, su2Gen_bracket_zero_one]

@[simp]
theorem su2Gen_bracket_two_one : ⁅su2Gen 2, su2Gen 1⁆ = -su2Gen 0 := by
  rw [← lie_skew, su2Gen_bracket_one_two]

@[simp]
theorem su2Gen_bracket_zero_two : ⁅su2Gen 0, su2Gen 2⁆ = -su2Gen 1 := by
  rw [← lie_skew, su2Gen_bracket_two_zero]

/-- Direct product trace `Re tr(T_a T_b) = -(1 / 2) δ_{ab}` for anti-Hermitian `su(2)` bases. -/
@[simp]
theorem trace_mul_su2Gen_re (a b : Fin 3) :
    (Matrix.trace ((su2Gen a : Matrix (Fin 2) (Fin 2) ℂ) *
      (su2Gen b : Matrix (Fin 2) (Fin 2) ℂ))).re =
      if a = b then -(1 / 2) else 0 := by
  rw [coe_su2Gen_eq, coe_su2Gen_eq]
  fin_cases a <;> fin_cases b <;> simp [su2Mat, Matrix.trace, Fin.sum_univ_two] <;> norm_num

/-- Hermitian trace pairing of `su(2)` generators: `tr(T_a† T_b) = (1 / 2) δ_{ab}`. -/
theorem traceBilinForm_su2Gen (a b : Fin 3) :
    LieAlgebra.Unitary.traceBilinForm (Fin 2)
      (su2Gen a : Matrix (Fin 2) (Fin 2) ℂ) (su2Gen b : Matrix (Fin 2) (Fin 2) ℂ) =
      if a = b then 1 / 2 else 0 := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply]
  have hskew : (su2Gen a : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = -(su2Gen a : Matrix (Fin 2) (Fin 2) ℂ) :=
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (su2Gen a).2
  rw [hskew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, trace_mul_su2Gen_re]
  split_ifs <;> norm_num

/-- Real linear independence of `T₁, T₂, T₃` in `su(2)`. -/
theorem linearIndependent_su2Gen : LinearIndependent ℝ su2Gen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hpair : LieAlgebra.Unitary.traceBilinForm (Fin 2)
      (su2Gen a : Matrix (Fin 2) (Fin 2) ℂ)
      (((∑ i : Fin 3, c i • su2Gen i : LieAlgebra.Unitary.su (Fin 2)) :
        Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    rw [hc]; simp
  fin_cases a <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three,
        AddMemClass.coe_add, SetLike.val_smul, map_add, map_smul, traceBilinForm_su2Gen,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul] at hpair ⊢
      linarith

/-- Structure constants `f^{abc} = ε_{abc}` of `su(2)` defined via `2 tr(T_c† [T_a, T_b])`. -/
noncomputable def su2StructureConst (a b c : Fin 3) : ℝ :=
  2 * LieAlgebra.Unitary.traceBilinForm (Fin 2)
    (su2Gen c : Matrix (Fin 2) (Fin 2) ℂ)
    ((⁅su2Gen a, su2Gen b⁆ : LieAlgebra.Unitary.su (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional formula for `su2StructureConst`. -/
theorem su2StructureConst_def (a b c : Fin 3) :
    su2StructureConst a b c =
      2 * LieAlgebra.Unitary.traceBilinForm (Fin 2)
        (su2Gen c : Matrix (Fin 2) (Fin 2) ℂ)
        ((⁅su2Gen a, su2Gen b⁆ : LieAlgebra.Unitary.su (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold su2StructureConst; rfl

/-- Explicit cyclic structure constants `f^{123} = f^{231} = f^{312} = 1`. -/
@[simp] theorem su2StructureConst_012 : su2StructureConst 0 1 2 = 1 := by
  rw [su2StructureConst_def, su2Gen_bracket_zero_one, traceBilinForm_su2Gen]; norm_num

@[simp] theorem su2StructureConst_120 : su2StructureConst 1 2 0 = 1 := by
  rw [su2StructureConst_def, su2Gen_bracket_one_two, traceBilinForm_su2Gen]; norm_num

@[simp] theorem su2StructureConst_201 : su2StructureConst 2 0 1 = 1 := by
  rw [su2StructureConst_def, su2Gen_bracket_two_zero, traceBilinForm_su2Gen]; norm_num

private lemma su2StructureConst_eval (a b c : Fin 3) :
    su2StructureConst a b c =
      match a, b, c with
      | 0, 1, 2 => 1
      | 1, 2, 0 => 1
      | 2, 0, 1 => 1
      | 1, 0, 2 => -1
      | 2, 1, 0 => -1
      | 0, 2, 1 => -1
      | _, _, _ => 0 := by
  rw [su2StructureConst_def]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [lie_self, ZeroMemClass.coe_zero, map_zero, mul_zero]
  · rw [su2Gen_bracket_zero_one, traceBilinForm_su2Gen]; fin_cases c <;> simp
  · rw [su2Gen_bracket_zero_two, NegMemClass.coe_neg, map_neg, traceBilinForm_su2Gen]
    fin_cases c <;> simp
  · rw [su2Gen_bracket_one_zero, NegMemClass.coe_neg, map_neg, traceBilinForm_su2Gen]
    fin_cases c <;> simp
  · rw [lie_self, ZeroMemClass.coe_zero, map_zero, mul_zero]
  · rw [su2Gen_bracket_one_two, traceBilinForm_su2Gen]; fin_cases c <;> simp
  · rw [su2Gen_bracket_two_zero, traceBilinForm_su2Gen]; fin_cases c <;> simp
  · rw [su2Gen_bracket_two_one, NegMemClass.coe_neg, map_neg, traceBilinForm_su2Gen]
    fin_cases c <;> simp
  · rw [lie_self, ZeroMemClass.coe_zero, map_zero, mul_zero]

/-- Bracket expansion `[T_a, T_b] = ∑_c f^{abc} T_c` in `su(2)`. -/
theorem su2Gen_bracket_eq_sum (a b : Fin 3) :
    ⁅su2Gen a, su2Gen b⁆ = ∑ c : Fin 3, su2StructureConst a b c • su2Gen c := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, su2StructureConst_eval]

/-- Skew-symmetry `f^{bac} = -f^{abc}` in `su(2)`. -/
theorem su2StructureConst_swap_left (a b c : Fin 3) :
    su2StructureConst b a c = -su2StructureConst a b c := by
  rw [su2StructureConst_def, su2StructureConst_def, ← lie_skew, NegMemClass.coe_neg, map_neg]
  ring

/-- Levi-Civita contraction identity `∑_e ε^{eac} ε^{ebd} = δ_{ab} δ_{cd} - δ_{ad} δ_{bc}`
for `su2StructureConst`. -/
theorem su2StructureConst_contract (a b c d : Fin 3) :
    (∑ e : Fin 3, su2StructureConst e a c * su2StructureConst e b d) =
      (if a = b then (1 : ℝ) else 0) * (if c = d then (1 : ℝ) else 0) -
        (if a = d then (1 : ℝ) else 0) * (if b = c then (1 : ℝ) else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_three, su2StructureConst_eval]

/-! ### Matrix exponential `U(θ) = exp(θ T₃)` and locally rotated `su(2)` frame -/

/-- Abelian gauge group exponential `U(θ) = exp(θ T₃) ∈ SU(2)`. -/
noncomputable def su2Exp (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (θ • (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional formula `su2Exp θ = exp(θ T₃)`. -/
theorem su2Exp_def (θ : ℝ) :
    su2Exp θ = NormedSpace.exp (θ • (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  unfold su2Exp; rfl

/-- Closed-form diagonal representation `U(θ) = exp(θ T₃) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
theorem su2Exp_eq (θ : ℝ) :
    su2Exp θ =
      Matrix.diagonal ![Complex.exp (-((θ / 2 : ℝ) : ℂ) * I),
        Complex.exp (((θ / 2 : ℝ) : ℂ) * I)] := by
  rw [su2Exp_def]
  have hdiag : θ • (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![-((θ / 2 : ℝ) : ℂ) * I, ((θ / 2 : ℝ) : ℂ) * I] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coe_su2Gen_eq, su2Mat, Complex.real_smul] <;> ring
  rw [hdiag, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

/-- Unitarity conjugate transpose `(U(θ))ᴴ = U(-θ)`. -/
@[simp]
theorem su2Exp_conjTranspose (θ : ℝ) : (su2Exp θ)ᴴ = su2Exp (-θ) := by
  rw [su2Exp_eq, su2Exp_eq]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.zero_eta, Fin.isValue,
      ↓reduceIte, Matrix.cons_val_zero, RCLike.star_def]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  · simp
  · simp
  · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.mk_one, Fin.isValue,
      ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, RCLike.star_def]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring

/-- Inverse identity `U(θ) * U(-θ) = 1`. -/
@[simp]
theorem su2Exp_mul_su2Exp_neg (θ : ℝ) : su2Exp θ * su2Exp (-θ) = 1 := by
  rw [su2Exp_eq, su2Exp_eq, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Matrix.diagonal_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.one_apply_eq]
    rw [← Complex.exp_add]
    convert Complex.exp_zero; push_cast; ring
  · simp
  · simp
  · simp only [Matrix.diagonal_apply, Fin.mk_one, Fin.isValue, ↓reduceIte, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.one_apply_eq]
    rw [← Complex.exp_add]
    convert Complex.exp_zero; push_cast; ring

/-- Inverse identity `U(-θ) * U(θ) = 1`. -/
@[simp]
theorem su2Exp_neg_mul_su2Exp (θ : ℝ) : su2Exp (-θ) * su2Exp θ = 1 := by
  simpa using su2Exp_mul_su2Exp_neg (-θ)

/-- Membership of `U(θ) = exp(θ T₃)` in the canonical special unitary group `SU(2)`. -/
theorem su2Exp_mem_specialUnitaryGroup (θ : ℝ) :
    su2Exp θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · change su2Exp θ * (su2Exp θ)ᴴ = 1
    rw [su2Exp_conjTranspose, su2Exp_mul_su2Exp_neg]
  · rw [su2Exp_eq, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.exp_add]
    convert Complex.exp_zero
    ring

/-- Derivative of `U(θ) = exp(θ T₃)`: `d/dθ U(θ) = U(θ) T₃`. -/
theorem hasDerivAt_su2Exp (θ : ℝ) :
    HasDerivAt su2Exp (su2Exp θ * (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ)) θ := by
  have hEntry : ∀ i j : Fin 2,
      HasDerivAt (fun t : ℝ ↦ su2Exp t i j)
        ((su2Exp θ * (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ)) i j) θ := by
    intro i j
    simp_rw [su2Exp_eq, coe_su2Gen_eq]
    fin_cases i <;> fin_cases j
    · have hlin : HasDerivAt (fun t : ℝ ↦ -((t / 2 : ℝ) : ℂ) * I) (-(I / 2)) θ := by
        have h0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
        refine (h0.mul_const (-(I / 2))).congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
        filter_upwards with t; push_cast; ring
      have hc := (Complex.hasDerivAt_exp (-((θ / 2 : ℝ) : ℂ) * I)).scomp θ hlin
      refine hc.congr_deriv ?_
      simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simpa [su2Mat, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const θ (0 : ℂ)
    · simpa [su2Mat, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const θ (0 : ℂ)
    · have hlin : HasDerivAt (fun t : ℝ ↦ ((t / 2 : ℝ) : ℂ) * I) (I / 2) θ := by
        have h0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
        refine (h0.mul_const (I / 2)).congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
        filter_upwards with t; push_cast; ring
      have hc := (Complex.hasDerivAt_exp (((θ / 2 : ℝ) : ℂ) * I)).scomp θ hlin
      refine hc.congr_deriv ?_
      simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have hpi : HasDerivAt (fun t : ℝ ↦ fun i j ↦ su2Exp t i j)
      (fun i j ↦ (su2Exp θ * (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ)) i j) θ :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hEntry i j
  let ofLM : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ofCLM : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    ⟨ofLM, LinearMap.continuous_of_finiteDimensional ofLM⟩
  exact ofCLM.hasFDerivAt.comp_hasDerivAt θ hpi

/-- Maurer-Cartan identity `U(θ)⁻¹ U'(θ) = T₃`. -/
theorem su2Exp_neg_mul_deriv (θ : ℝ) :
    su2Exp (-θ) * deriv su2Exp θ = (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hd : deriv su2Exp θ = su2Exp θ * (su2Gen 2 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (hasDerivAt_su2Exp θ).deriv
  rw [hd, ← mul_assoc, su2Exp_neg_mul_su2Exp, one_mul]

/-- Locally rotated transverse generator `T₁(θ) = U(θ)⁻¹ T₁ U(θ)` in `su(2)`. -/
noncomputable def su2RotT1 (θ : ℝ) : LieAlgebra.Unitary.su (Fin 2) :=
  Real.cos θ • su2Gen 0 - Real.sin θ • su2Gen 1

/-- Locally rotated transverse generator `T₂(θ) = U(θ)⁻¹ T₂ U(θ)` in `su(2)`. -/
noncomputable def su2RotT2 (θ : ℝ) : LieAlgebra.Unitary.su (Fin 2) :=
  Real.sin θ • su2Gen 0 + Real.cos θ • su2Gen 1

/-- Definitional formula for `su2RotT1`. -/
theorem su2RotT1_def (θ : ℝ) :
    su2RotT1 θ = Real.cos θ • su2Gen 0 - Real.sin θ • su2Gen 1 := by
  unfold su2RotT1; rfl

/-- Definitional formula for `su2RotT2`. -/
theorem su2RotT2_def (θ : ℝ) :
    su2RotT2 θ = Real.sin θ • su2Gen 0 + Real.cos θ • su2Gen 1 := by
  unfold su2RotT2; rfl

private lemma cexp_half_mul_self_pos (θ : ℝ) :
    Complex.exp (((θ / 2 : ℝ) : ℂ) * I) * Complex.exp (((θ / 2 : ℝ) : ℂ) * I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [← Complex.exp_add,
    show ((θ / 2 : ℝ) : ℂ) * I + ((θ / 2 : ℝ) : ℂ) * I = (θ : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma cexp_half_mul_self_neg (θ : ℝ) :
    Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) * Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
  rw [← Complex.exp_add,
    show -((θ / 2 : ℝ) : ℂ) * I + -((θ / 2 : ℝ) : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

/-- Gauge-rotation identity `(su2RotT1 θ : Matrix 2 2 ℂ) = U(-θ) * T₁ * U(θ)`. -/
theorem coe_su2RotT1 (θ : ℝ) :
    (su2RotT1 θ : Matrix (Fin 2) (Fin 2) ℂ) =
      su2Exp (-θ) * (su2Gen 0 : Matrix (Fin 2) (Fin 2) ℂ) * su2Exp θ := by
  rw [su2RotT1_def, su2Exp_eq, su2Exp_eq]
  have hp := cexp_half_mul_self_pos θ
  have hn := cexp_half_mul_self_neg θ
  ext i j; fin_cases i <;> fin_cases j
  · simp [coe_su2Gen_eq, su2Mat]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, AddSubgroupClass.coe_sub, SetLike.val_smul,
      coe_su2Gen_eq, su2Mat, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      Complex.real_smul]
    rw [show -((-θ / 2 : ℝ) : ℂ) * I = ((θ / 2 : ℝ) : ℂ) * I by push_cast; ring,
      show Complex.exp (((θ / 2 : ℝ) : ℂ) * I) * -(I / 2) * Complex.exp (((θ / 2 : ℝ) : ℂ) * I) =
        -(I / 2) * (Complex.exp (((θ / 2 : ℝ) : ℂ) * I) * Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) by
        ring,
      hp]
    ring_nf; norm_num
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, AddSubgroupClass.coe_sub, SetLike.val_smul,
      coe_su2Gen_eq, su2Mat, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      Complex.real_smul]
    rw [show ((-θ / 2 : ℝ) : ℂ) * I = -((θ / 2 : ℝ) : ℂ) * I by push_cast; ring,
      show Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) * -(I / 2) *
          Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) =
        -(I / 2) * (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) *
          Complex.exp (-((θ / 2 : ℝ) : ℂ) * I)) by ring,
      hn]
    ring_nf; norm_num
  · simp [coe_su2Gen_eq, su2Mat]

/-- Gauge-rotation identity `(su2RotT2 θ : Matrix 2 2 ℂ) = U(-θ) * T₂ * U(θ)`. -/
theorem coe_su2RotT2 (θ : ℝ) :
    (su2RotT2 θ : Matrix (Fin 2) (Fin 2) ℂ) =
      su2Exp (-θ) * (su2Gen 1 : Matrix (Fin 2) (Fin 2) ℂ) * su2Exp θ := by
  rw [su2RotT2_def, su2Exp_eq, su2Exp_eq]
  have hp := cexp_half_mul_self_pos θ
  have hn := cexp_half_mul_self_neg θ
  ext i j; fin_cases i <;> fin_cases j
  · simp [coe_su2Gen_eq, su2Mat]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, AddMemClass.coe_add, SetLike.val_smul,
      coe_su2Gen_eq, su2Mat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      Complex.real_smul]
    rw [show -((-θ / 2 : ℝ) : ℂ) * I = ((θ / 2 : ℝ) : ℂ) * I by push_cast; ring,
      show Complex.exp (((θ / 2 : ℝ) : ℂ) * I) * -(1 / 2 : ℂ) *
          Complex.exp (((θ / 2 : ℝ) : ℂ) * I) =
        -(1 / 2 : ℂ) * (Complex.exp (((θ / 2 : ℝ) : ℂ) * I) *
          Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) by ring,
      hp]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, AddMemClass.coe_add, SetLike.val_smul,
      coe_su2Gen_eq, su2Mat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      Complex.real_smul]
    rw [show ((-θ / 2 : ℝ) : ℂ) * I = -((θ / 2 : ℝ) : ℂ) * I by push_cast; ring,
      show Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) * (1 / 2 : ℂ) *
          Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) =
        (1 / 2 : ℂ) * (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) *
          Complex.exp (-((θ / 2 : ℝ) : ℂ) * I)) by ring,
      hn]
    ring
  · simp [coe_su2Gen_eq, su2Mat]

/-- Derivative of `T₁(θ)`: `d/dθ T₁(θ) = -T₂(θ)`. -/
theorem hasDerivAt_su2RotT1 (θ : ℝ) : HasDerivAt su2RotT1 (-su2RotT2 θ) θ := by
  rw [funext su2RotT1_def]
  have h1 := (Real.hasDerivAt_cos θ).smul_const (su2Gen 0)
  have h2 := (Real.hasDerivAt_sin θ).smul_const (su2Gen 1)
  refine (h1.sub h2).congr_deriv ?_
  rw [su2RotT2_def]
  module

/-- Derivative of `T₂(θ)`: `d/dθ T₂(θ) = T₁(θ)`. -/
theorem hasDerivAt_su2RotT2 (θ : ℝ) : HasDerivAt su2RotT2 (su2RotT1 θ) θ := by
  rw [funext su2RotT2_def]
  have h1 := (Real.hasDerivAt_sin θ).smul_const (su2Gen 0)
  have h2 := (Real.hasDerivAt_cos θ).smul_const (su2Gen 1)
  refine (h1.add h2).congr_deriv ?_
  rw [su2RotT1_def]
  module

@[simp]
theorem su2RotT1_bracket_su2RotT2 (θ : ℝ) : ⁅su2RotT1 θ, su2RotT2 θ⁆ = su2Gen 2 := by
  rw [su2RotT1_def, su2RotT2_def]
  simp only [sub_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero,
    su2Gen_bracket_zero_one, su2Gen_bracket_one_zero, smul_neg]
  calc
    Real.sin θ • (0 - -(Real.sin θ • su2Gen 2)) + Real.cos θ • (Real.cos θ • su2Gen 2 - 0)
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • su2Gen 2 := by module
    _ = su2Gen 2 := by rw [Real.cos_sq_add_sin_sq, one_smul]

@[simp]
theorem su2RotT2_bracket_su2RotT1 (θ : ℝ) : ⁅su2RotT2 θ, su2RotT1 θ⁆ = -su2Gen 2 := by
  rw [← lie_skew, su2RotT1_bracket_su2RotT2]

@[simp]
theorem su2Gen2_bracket_su2RotT1 (θ : ℝ) : ⁅su2Gen 2, su2RotT1 θ⁆ = su2RotT2 θ := by
  rw [su2RotT1_def, su2RotT2_def, lie_sub, lie_smul, lie_smul,
    su2Gen_bracket_two_zero, su2Gen_bracket_two_one, smul_neg, sub_neg_eq_add, add_comm]

@[simp]
theorem su2RotT1_bracket_su2Gen2 (θ : ℝ) : ⁅su2RotT1 θ, su2Gen 2⁆ = -su2RotT2 θ := by
  rw [← lie_skew, su2Gen2_bracket_su2RotT1]

@[simp]
theorem su2Gen2_bracket_su2RotT2 (θ : ℝ) : ⁅su2Gen 2, su2RotT2 θ⁆ = -su2RotT1 θ := by
  rw [su2RotT1_def, su2RotT2_def, lie_add, lie_smul, lie_smul,
    su2Gen_bracket_two_zero, su2Gen_bracket_two_one, smul_neg]
  abel

@[simp]
theorem su2RotT2_bracket_su2Gen2 (θ : ℝ) : ⁅su2RotT2 θ, su2Gen 2⁆ = su2RotT1 θ := by
  rw [← lie_skew, su2Gen2_bracket_su2RotT2, neg_neg]

/-- Trace pairing formula `Re tr((a₁ T₁(θ) + a₂ T₂(θ) + a₃ T₃)(b₁ T₁(θ) + b₂ T₂(θ) + b₃ T₃))`
`= -(1 / 2) (a₁ b₁ + a₂ b₂ + a₃ b₃)` in the rotated `su(2)` frame. -/
theorem trace_su2Rot_combo_re (θ a1 a2 a3 b1 b2 b3 : ℝ) :
    (Matrix.trace
      (((a1 • su2RotT1 θ + a2 • su2RotT2 θ + a3 • su2Gen 2 : LieAlgebra.Unitary.su (Fin 2)) :
          Matrix (Fin 2) (Fin 2) ℂ) *
        ((b1 • su2RotT1 θ + b2 • su2RotT2 θ + b3 • su2Gen 2 : LieAlgebra.Unitary.su (Fin 2)) :
          Matrix (Fin 2) (Fin 2) ℂ))).re =
      -(1 / 2) * (a1 * b1 + a2 * b2 + a3 * b3) := by
  rw [su2RotT1_def, su2RotT2_def]
  have hcs := Real.cos_sq_add_sin_sq θ
  simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub, SetLike.val_smul,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, trace_mul_su2Gen_re, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  linear_combination -(1 / 2) * a1 * b1 * hcs - (1 / 2) * a2 * b2 * hcs

/-- Real linear independence of `{T₁(θ), T₂(θ), T₃}` in `su(2)`. -/
theorem linearIndependent_su2Rot (θ : ℝ) :
    LinearIndependent ℝ ![su2RotT1 θ, su2RotT2 θ, su2Gen 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcomb : (c 0 * Real.cos θ + c 1 * Real.sin θ) • su2Gen 0 +
      (-c 0 * Real.sin θ + c 1 * Real.cos θ) • su2Gen 1 + c 2 • su2Gen 2 = 0 := by
    have h0 := hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      su2RotT1_def, su2RotT2_def] at h0
    change c 0 • (Real.cos θ • su2Gen 0 - Real.sin θ • su2Gen 1) +
        c 1 • (Real.sin θ • su2Gen 0 + Real.cos θ • su2Gen 1) + c 2 • su2Gen 2 = 0 at h0
    rw [← h0]
    module
  have hli := Fintype.linearIndependent_iff.mp linearIndependent_su2Gen
    ![c 0 * Real.cos θ + c 1 * Real.sin θ, -c 0 * Real.sin θ + c 1 * Real.cos θ, c 2]
    (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hcomb)
  have h0' : c 0 * Real.cos θ + c 1 * Real.sin θ = 0 := hli 0
  have h1' : -c 0 * Real.sin θ + c 1 * Real.cos θ = 0 := hli 1
  have h2' : c 2 = 0 := hli 2
  have hc0 : c 0 = 0 := by
    linear_combination Real.cos θ * h0' - Real.sin θ * h1' - c 0 * Real.cos_sq_add_sin_sq θ
  have hc1 : c 1 = 0 := by
    linear_combination Real.sin θ * h0' + Real.cos θ * h1' - c 1 * Real.cos_sq_add_sin_sq θ
  intro i
  fin_cases i <;> assumption

/-- Coordinate-vanishing equivalence for the rotated `su(2)` frame `{T₁(θ), T₂(θ), T₃}`. -/
theorem su2Rot_combo_eq_zero_iff (θ c1 c2 c3 : ℝ) :
    c1 • su2RotT1 θ + c2 • su2RotT2 θ + c3 • su2Gen 2 = 0 ↔
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  constructor
  · intro h
    have hli := Fintype.linearIndependent_iff.mp (linearIndependent_su2Rot θ) ![c1, c2, c3]
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact h)
    exact ⟨hli 0, hli 1, hli 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp

end Papers.arxiv_2605_06379
