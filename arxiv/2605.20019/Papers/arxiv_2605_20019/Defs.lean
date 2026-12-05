module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Marta Reboiro, "Bounded
   Dyson maps and cavity-driven transitions in a time-dependent non-Hermitian spin-boson model",
   arXiv:2605.20019 (v2), https://arxiv.org/abs/2605.20019v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Foundational Definitions for the Non-Hermitian Spin-Boson Model

This module establishes the shared mathematical spaces, algebraic structures, and operator APIs
used across the formalization of the time-dependent non-Hermitian Schütte–Da Providência
spin-boson model under standard Lean axioms.

## Main declarations

* `Su2SpinOp` — general bounded $\mathfrak{su}(2)$ spin generators `(s0, sp, sm)` on a complex
  inner product space `Hs`, together with commutation and adjoint identities.
* `SpinHalf`, `spinUp`, `spinDown`, `spinHalfS0`, `spinHalfSp`, `spinHalfSm`, `spinHalfSu2` — the
  canonical spin-$1/2$ realization built from the Pauli matrices.
* `BosonSpace`, `BosonSchwartz`, `bosonPosOp`, `bosonMomOp`, `bosonAnnihilOp`, `bosonCreateOp`,
  `bosonNumberSchwartz` — bosonic $L^2(\mathbb{R}; \mathbb{C})$ and Schwartz spaces with
  canonical ladder operators, CCRs, and formal adjointness.
* `hermiteSchwartzComplex`, `bosonNumberOp` — complex Hermite Schwartz modes and the self-adjoint
  unbounded bosonic number operator on `BosonSpace`.
* `SpinBosonSchwartz`, `SpinHalfBoson`, `sbOp`, `sbToL2`, `spinHalfTensorEquiv`,
  `sbToSpinHalfBoson`, `ketUp`, `ketDown`, `spinHalfBosonBasis` — composite spin-boson spaces,
  tensor lifts, and orthonormal Hilbert basis.
-/

public section

namespace Papers.arxiv_2605_20019

open MeasureTheory
open scoped InnerProductSpace SchwartzMap TensorProduct

/-! ## 1. General $\mathfrak{su}(2)$ Spin Representation -/

section Su2SpinOp

/-- General representation of the $\mathfrak{su}(2)$ spin algebra `(s0, sp, sm)` by bounded
linear operators on a complex inner product space `Hs`. -/
structure Su2SpinOp (Hs : Type*) [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] where
  /-- Longitudinal spin generator $S_0$. -/
  s0 : Hs →L[ℂ] Hs
  /-- Spin raising generator $S_+$. -/
  sp : Hs →L[ℂ] Hs
  /-- Spin lowering generator $S_-$. -/
  sm : Hs →L[ℂ] Hs
  /-- Commutation relation $[S_0, S_+] = S_+$. -/
  comm_s0_sp : s0 ∘L sp - sp ∘L s0 = sp
  /-- Commutation relation $[S_0, S_-] = -S_-$. -/
  comm_s0_sm : s0 ∘L sm - sm ∘L s0 = -sm
  /-- Commutation relation $[S_+, S_-] = 2 S_0$. -/
  comm_sp_sm : sp ∘L sm - sm ∘L sp = (2 : ℂ) • s0
  /-- Hermiticity $S_0^\dagger = S_0$ on a Hilbert space. -/
  s0_adjoint [CompleteSpace Hs] : s0.adjoint = s0
  /-- Adjoint pairing $S_+^\dagger = S_-$ on a Hilbert space. -/
  sp_adjoint [CompleteSpace Hs] : sp.adjoint = sm

variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

@[simp]
theorem Su2SpinOp.comm_s0_sp_eq (R : Su2SpinOp Hs) : R.s0 ∘L R.sp - R.sp ∘L R.s0 = R.sp :=
  R.comm_s0_sp

@[simp]
theorem Su2SpinOp.comm_s0_sm_eq (R : Su2SpinOp Hs) : R.s0 ∘L R.sm - R.sm ∘L R.s0 = -R.sm :=
  R.comm_s0_sm

@[simp]
theorem Su2SpinOp.comm_sp_sm_eq (R : Su2SpinOp Hs) :
    R.sp ∘L R.sm - R.sm ∘L R.sp = (2 : ℂ) • R.s0 :=
  R.comm_sp_sm

@[simp]
theorem Su2SpinOp.s0_adjoint_eq [CompleteSpace Hs] (R : Su2SpinOp Hs) : R.s0.adjoint = R.s0 :=
  R.s0_adjoint

@[simp]
theorem Su2SpinOp.sp_adjoint_eq [CompleteSpace Hs] (R : Su2SpinOp Hs) : R.sp.adjoint = R.sm :=
  R.sp_adjoint

/-- The adjoint of the lowering generator $S_-$ is the raising generator $S_+$. -/
@[simp]
theorem Su2SpinOp.sm_adjoint [CompleteSpace Hs] (R : Su2SpinOp Hs) : R.sm.adjoint = R.sp := by
  rw [← R.sp_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- The longitudinal spin generator $S_0$ is self-adjoint. -/
theorem Su2SpinOp.isSelfAdjoint_s0 [CompleteSpace Hs] (R : Su2SpinOp Hs) : IsSelfAdjoint R.s0 :=
  R.s0_adjoint

/-- Operator reordering identity $S_0 S_+ = S_+ S_0 + S_+$. -/
theorem Su2SpinOp.s0_comp_sp (R : Su2SpinOp Hs) : R.s0 ∘L R.sp = R.sp ∘L R.s0 + R.sp :=
  sub_eq_iff_eq_add'.mp R.comm_s0_sp

/-- Operator reordering identity $S_0 S_- = S_- S_0 - S_-$. -/
theorem Su2SpinOp.s0_comp_sm (R : Su2SpinOp Hs) : R.s0 ∘L R.sm = R.sm ∘L R.s0 - R.sm :=
  (sub_eq_iff_eq_add'.mp R.comm_s0_sm).trans (sub_eq_add_neg (R.sm ∘L R.s0) R.sm).symm

/-- Operator reordering identity $S_+ S_- = S_- S_+ + 2 S_0$. -/
theorem Su2SpinOp.sp_comp_sm (R : Su2SpinOp Hs) :
    R.sp ∘L R.sm = R.sm ∘L R.sp + (2 : ℂ) • R.s0 :=
  sub_eq_iff_eq_add'.mp R.comm_sp_sm

/-- Pointwise commutation action $S_0 (S_+ x) = S_+ (S_0 x) + S_+ x$. -/
theorem Su2SpinOp.s0_sp_apply (R : Su2SpinOp Hs) (x : Hs) :
    R.s0 (R.sp x) = R.sp (R.s0 x) + R.sp x :=
  DFunLike.congr_fun R.s0_comp_sp x

/-- Pointwise commutation action $S_0 (S_- x) = S_- (S_0 x) - S_- x$. -/
theorem Su2SpinOp.s0_sm_apply (R : Su2SpinOp Hs) (x : Hs) :
    R.s0 (R.sm x) = R.sm (R.s0 x) - R.sm x :=
  DFunLike.congr_fun R.s0_comp_sm x

/-- Pointwise commutation action $S_+ (S_- x) = S_- (S_+ x) + 2 S_0 x$. -/
theorem Su2SpinOp.sp_sm_apply (R : Su2SpinOp Hs) (x : Hs) :
    R.sp (R.sm x) = R.sm (R.sp x) + (2 : ℂ) • R.s0 x :=
  DFunLike.congr_fun R.sp_comp_sm x

/-- Inner product symmetry of $S_0$: $\langle x, S_0 y \rangle = \langle S_0 x, y \rangle$. -/
theorem Su2SpinOp.inner_s0_right [CompleteSpace Hs] (R : Su2SpinOp Hs) (x y : Hs) :
    ⟪x, R.s0 y⟫_ℂ = ⟪R.s0 x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, R.s0_adjoint]

/-- Inner product adjoint relation for $S_+$:
$\langle x, S_+ y \rangle = \langle S_- x, y \rangle$. -/
theorem Su2SpinOp.inner_sp_right [CompleteSpace Hs] (R : Su2SpinOp Hs) (x y : Hs) :
    ⟪x, R.sp y⟫_ℂ = ⟪R.sm x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, R.sp_adjoint]

/-- Inner product adjoint relation for $S_-$:
$\langle x, S_- y \rangle = \langle S_+ x, y \rangle$. -/
theorem Su2SpinOp.inner_sm_right [CompleteSpace Hs] (R : Su2SpinOp Hs) (x y : Hs) :
    ⟪x, R.sm y⟫_ℂ = ⟪R.sp x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, R.sm_adjoint]

end Su2SpinOp

/-! ## 2. Canonical Spin-$1/2$ Realization -/

section SpinHalf

/-- The canonical two-dimensional complex spin-$1/2$ Hilbert space $\mathbb{C}^2$. -/
abbrev SpinHalf : Type := EuclideanSpace ℂ (Fin 2)

/-- Spin-up basis vector $|\uparrow\rangle = (1, 0)^T \in \mathrm{SpinHalf}$. -/
noncomputable def spinUp : SpinHalf :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

/-- Spin-down basis vector $|\downarrow\rangle = (0, 1)^T \in \mathrm{SpinHalf}$. -/
noncomputable def spinDown : SpinHalf :=
  EuclideanSpace.single (1 : Fin 2) (1 : ℂ)

theorem spinUp_def : spinUp = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by rfl

theorem spinDown_def : spinDown = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by rfl

/-- Coordinate evaluation of `spinUp`. -/
@[simp]
theorem spinUp_apply (i : Fin 2) : spinUp i = if i = 0 then 1 else 0 := by
  simp [spinUp_def]

/-- Coordinate evaluation of `spinDown`. -/
@[simp]
theorem spinDown_apply (i : Fin 2) : spinDown i = if i = 1 then 1 else 0 := by
  simp [spinDown_def]

/-- Basis expansion of any spin-$1/2$ vector in `{spinUp, spinDown}`. -/
theorem spinHalf_eq_add (x : SpinHalf) : x = x 0 • spinUp + x 1 • spinDown := by
  ext i
  fin_cases i <;> simp

/-- Inner product with `spinUp` on the left extracts coordinate `0`. -/
@[simp]
theorem inner_spinUp_left (x : SpinHalf) : ⟪spinUp, x⟫_ℂ = x 0 := by
  rw [spinUp_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Inner product with `spinDown` on the left extracts coordinate `1`. -/
@[simp]
theorem inner_spinDown_left (x : SpinHalf) : ⟪spinDown, x⟫_ℂ = x 1 := by
  rw [spinDown_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Normalization $\langle \uparrow | \uparrow \rangle = 1$. -/
theorem inner_spinUp_spinUp : ⟪spinUp, spinUp⟫_ℂ = 1 := by
  rw [inner_spinUp_left, spinUp_apply]
  simp

/-- Normalization $\langle \downarrow | \downarrow \rangle = 1$. -/
theorem inner_spinDown_spinDown : ⟪spinDown, spinDown⟫_ℂ = 1 := by
  rw [inner_spinDown_left, spinDown_apply]
  simp

/-- Orthogonality $\langle \uparrow | \downarrow \rangle = 0$. -/
theorem inner_spinUp_spinDown : ⟪spinUp, spinDown⟫_ℂ = 0 := by
  rw [inner_spinUp_left, spinDown_apply]
  simp

/-- Orthogonality $\langle \downarrow | \uparrow \rangle = 0$. -/
theorem inner_spinDown_spinUp : ⟪spinDown, spinUp⟫_ℂ = 0 := by
  rw [inner_spinDown_left, spinUp_apply]
  simp

/-- Unit norm `‖spinUp‖ = 1`. -/
@[simp]
theorem norm_spinUp : ‖spinUp‖ = 1 := by
  simp [spinUp_def]

/-- Unit norm `‖spinDown‖ = 1`. -/
@[simp]
theorem norm_spinDown : ‖spinDown‖ = 1 := by
  simp [spinDown_def]

/-- The canonical basis `{spinUp, spinDown}` is orthonormal in `SpinHalf`. -/
theorem spinHalf_orthonormal : Orthonormal ℂ ![spinUp, spinDown] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ longitudinal operator $S_0 = \frac{1}{2} \sigma_z$ on `SpinHalf`. -/
noncomputable def spinHalfS0 : SpinHalf →L[ℂ] SpinHalf :=
  (Matrix.toEuclideanLin
    ((1 / 2 : ℂ) • QuantumInformation.pauliZMat.map (algebraMap ℝ ℂ))).toContinuousLinearMap

/-- Spin-$1/2$ raising operator $S_+ = \frac{1}{2} (\sigma_x + i \sigma_y)$ on `SpinHalf`. -/
noncomputable def spinHalfSp : SpinHalf →L[ℂ] SpinHalf :=
  (Matrix.toEuclideanLin
    ((1 / 2 : ℂ) • (QuantumInformation.pauliXMat.map (algebraMap ℝ ℂ) +
      Complex.I • QuantumInformation.pauliYMat))).toContinuousLinearMap

/-- Spin-$1/2$ lowering operator $S_- = \frac{1}{2} (\sigma_x - i \sigma_y)$ on `SpinHalf`. -/
noncomputable def spinHalfSm : SpinHalf →L[ℂ] SpinHalf :=
  (Matrix.toEuclideanLin
    ((1 / 2 : ℂ) • (QuantumInformation.pauliXMat.map (algebraMap ℝ ℂ) -
      Complex.I • QuantumInformation.pauliYMat))).toContinuousLinearMap

theorem spinHalfS0_def :
    spinHalfS0 =
      (Matrix.toEuclideanLin
        ((1 / 2 : ℂ) •
          QuantumInformation.pauliZMat.map (algebraMap ℝ ℂ))).toContinuousLinearMap := by
  rfl

theorem spinHalfSp_def :
    spinHalfSp =
      (Matrix.toEuclideanLin
        ((1 / 2 : ℂ) • (QuantumInformation.pauliXMat.map (algebraMap ℝ ℂ) +
          Complex.I • QuantumInformation.pauliYMat))).toContinuousLinearMap := by
  rfl

theorem spinHalfSm_def :
    spinHalfSm =
      (Matrix.toEuclideanLin
        ((1 / 2 : ℂ) • (QuantumInformation.pauliXMat.map (algebraMap ℝ ℂ) -
          Complex.I • QuantumInformation.pauliYMat))).toContinuousLinearMap := by
  rfl

/-- Action $S_0 |\uparrow\rangle = \frac{1}{2} |\uparrow\rangle$. -/
@[simp]
theorem spinHalfS0_spinUp : spinHalfS0 spinUp = (2 : ℂ)⁻¹ • spinUp := by
  ext i
  fin_cases i <;>
    simp [spinHalfS0_def, spinUp_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Action $S_0 |\downarrow\rangle = -\frac{1}{2} |\downarrow\rangle$. -/
@[simp]
theorem spinHalfS0_spinDown : spinHalfS0 spinDown = -((2 : ℂ)⁻¹ • spinDown) := by
  ext i
  fin_cases i <;>
    simp [spinHalfS0_def, spinDown_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Action $S_+ |\uparrow\rangle = 0$. -/
@[simp]
theorem spinHalfSp_spinUp : spinHalfSp spinUp = 0 := by
  ext i
  fin_cases i <;>
    simp [spinHalfSp_def, spinUp_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Action $S_+ |\downarrow\rangle = |\uparrow\rangle$. -/
@[simp]
theorem spinHalfSp_spinDown : spinHalfSp spinDown = spinUp := by
  ext i
  fin_cases i <;>
    simp [spinHalfSp_def, spinUp_def, spinDown_def, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]; ring

/-- Action $S_- |\uparrow\rangle = |\downarrow\rangle$. -/
@[simp]
theorem spinHalfSm_spinUp : spinHalfSm spinUp = spinDown := by
  ext i
  fin_cases i <;>
    simp [spinHalfSm_def, spinUp_def, spinDown_def, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]; ring

/-- Action $S_- |\downarrow\rangle = 0$. -/
@[simp]
theorem spinHalfSm_spinDown : spinHalfSm spinDown = 0 := by
  ext i
  fin_cases i <;>
    simp [spinHalfSm_def, spinDown_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma spinHalf_clm_ext {A B : SpinHalf →L[ℂ] SpinHalf}
    (h0 : A spinUp = B spinUp) (h1 : A spinDown = B spinDown) : A = B := by
  ext x i
  rw [spinHalf_eq_add x]
  simp [h0, h1]

/-- The spin-$1/2$ operators `(spinHalfS0, spinHalfSp, spinHalfSm)` instantiate `Su2SpinOp`. -/
noncomputable def spinHalfSu2 : Su2SpinOp SpinHalf where
  s0 := spinHalfS0
  sp := spinHalfSp
  sm := spinHalfSm
  comm_s0_sp := by
    apply spinHalf_clm_ext
    · simp
    · simp only [sub_apply, ContinuousLinearMap.comp_apply, spinHalfSp_spinDown,
        spinHalfS0_spinUp, spinHalfS0_spinDown, map_neg, map_smul, sub_neg_eq_add]
      ext i; fin_cases i <;> simp; norm_num
  comm_s0_sm := by
    apply spinHalf_clm_ext
    · simp only [sub_apply, ContinuousLinearMap.comp_apply, spinHalfSm_spinUp,
        spinHalfS0_spinDown, spinHalfS0_spinUp, map_smul, neg_apply]
      ext i; fin_cases i <;> simp; norm_num
    · simp
  comm_sp_sm := by
    apply spinHalf_clm_ext
    · simp
    · simp
  s0_adjoint := by
    intro _
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [spinHalf_eq_add x, spinHalf_eq_add y]
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_ofNat]
    ring
  sp_adjoint := by
    intro _
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [spinHalf_eq_add x, spinHalf_eq_add y]
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]

@[simp]
theorem spinHalfSu2_s0 : spinHalfSu2.s0 = spinHalfS0 := by rfl

@[simp]
theorem spinHalfSu2_sp : spinHalfSu2.sp = spinHalfSp := by rfl

@[simp]
theorem spinHalfSu2_sm : spinHalfSu2.sm = spinHalfSm := by rfl

end SpinHalf

/-! ## 3. Bosonic Hilbert & Schwartz Space -/

section Boson

/-- The bosonic $L^2(\mathbb{R}; \mathbb{C})$ Hilbert space. -/
abbrev BosonSpace : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- The complex-valued 1D Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{C})$ as a common core
for the bosonic ladder and number operators. -/
abbrev BosonSchwartz : Type := 𝓢(ℝ, ℂ)

/-- The bosonic position operator $x$ on `BosonSchwartz`. -/
noncomputable def bosonPosOp : BosonSchwartz →L[ℂ] BosonSchwartz :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

/-- The bosonic momentum operator $p = -i \partial_x$ on `BosonSchwartz`. -/
noncomputable def bosonMomOp : BosonSchwartz →L[ℂ] BosonSchwartz :=
  (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ

/-- The bosonic annihilation operator $b = (x + \partial_x)/\sqrt{2}$ on `BosonSchwartz`. -/
noncomputable def bosonAnnihilOp : BosonSchwartz →L[ℂ] BosonSchwartz :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (bosonPosOp + SchwartzMap.derivCLM ℂ ℂ)

/-- The bosonic creation operator $b^\dagger = (x - \partial_x)/\sqrt{2}$ on `BosonSchwartz`. -/
noncomputable def bosonCreateOp : BosonSchwartz →L[ℂ] BosonSchwartz :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (bosonPosOp - SchwartzMap.derivCLM ℂ ℂ)

/-- The bosonic number operator $N = b^\dagger b$ on `BosonSchwartz`. -/
noncomputable def bosonNumberSchwartz : BosonSchwartz →L[ℂ] BosonSchwartz :=
  bosonCreateOp.comp bosonAnnihilOp

theorem bosonPosOp_def :
    bosonPosOp = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) := by rfl

theorem bosonMomOp_def :
    bosonMomOp = (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ := by rfl

theorem bosonAnnihilOp_def :
    bosonAnnihilOp =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (bosonPosOp + SchwartzMap.derivCLM ℂ ℂ) := by
  rfl

theorem bosonCreateOp_def :
    bosonCreateOp =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (bosonPosOp - SchwartzMap.derivCLM ℂ ℂ) := by
  rfl

theorem bosonNumberSchwartz_def :
    bosonNumberSchwartz = bosonCreateOp.comp bosonAnnihilOp := by rfl

private lemma hasTemperateGrowth_ofReal :
    (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), one_div]
  norm_num

/-- Pointwise evaluation of the bosonic position operator: `(bosonPosOp f) x = x * f x`. -/
@[simp]
theorem bosonPosOp_apply_apply (f : BosonSchwartz) (x : ℝ) :
    bosonPosOp f x = (x : ℂ) * f x := by
  rw [bosonPosOp_def, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal, smul_eq_mul]

/-- Pointwise evaluation of the bosonic momentum operator: `(bosonMomOp f) x = -i f'(x)`. -/
@[simp]
theorem bosonMomOp_apply_apply (f : BosonSchwartz) (x : ℝ) :
    bosonMomOp f x = -Complex.I * deriv f x := by
  rw [bosonMomOp_def]
  simp only [smul_apply, SchwartzMap.derivCLM_apply, smul_eq_mul]

/-- Pointwise evaluation of the bosonic annihilation operator:
`(bosonAnnihilOp f) x = (x f(x) + f'(x)) / √2`. -/
@[simp]
theorem bosonAnnihilOp_apply_apply (f : BosonSchwartz) (x : ℝ) :
    bosonAnnihilOp f x = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((x : ℂ) * f x + deriv f x) := by
  rw [bosonAnnihilOp_def]
  simp only [smul_apply, add_apply, bosonPosOp_apply_apply, SchwartzMap.derivCLM_apply,
    smul_eq_mul]

/-- Pointwise evaluation of the bosonic creation operator:
`(bosonCreateOp f) x = (x f(x) - f'(x)) / √2`. -/
@[simp]
theorem bosonCreateOp_apply_apply (f : BosonSchwartz) (x : ℝ) :
    bosonCreateOp f x = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((x : ℂ) * f x - deriv f x) := by
  rw [bosonCreateOp_def]
  simp only [smul_apply, sub_apply, bosonPosOp_apply_apply, SchwartzMap.derivCLM_apply,
    smul_eq_mul]

private lemma derivCLM_comm_bosonPosOp :
    (SchwartzMap.derivCLM ℂ ℂ).comp bosonPosOp - bosonPosOp.comp (SchwartzMap.derivCLM ℂ ℂ) =
      ContinuousLinearMap.id ℂ BosonSchwartz := by
  ext f x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    SchwartzMap.derivCLM_apply, bosonPosOp_apply_apply]
  have hmul : ⇑(bosonPosOp f) = fun y : ℝ ↦ (y : ℂ) * f y := funext (bosonPosOp_apply_apply f)
  rw [hmul]
  have hder : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y) ((1 : ℂ) * f x + (x : ℂ) * deriv f x) x :=
    (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul (f.hasDerivAt x)
  rw [hder.deriv]
  ring

/-- Canonical commutation relation $[x, p] = i$ on `BosonSchwartz`. -/
@[simp]
theorem bosonPosOp_comm_bosonMomOp :
    bosonPosOp ∘L bosonMomOp - bosonMomOp ∘L bosonPosOp =
      Complex.I • ContinuousLinearMap.id ℂ BosonSchwartz := by
  have hcomm := derivCLM_comm_bosonPosOp
  rw [bosonMomOp_def]
  calc
    bosonPosOp ∘L ((-Complex.I) • SchwartzMap.derivCLM ℂ ℂ) -
        ((-Complex.I) • SchwartzMap.derivCLM ℂ ℂ) ∘L bosonPosOp
        = Complex.I • ((SchwartzMap.derivCLM ℂ ℂ).comp bosonPosOp -
            bosonPosOp.comp (SchwartzMap.derivCLM ℂ ℂ)) := by
          simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
          module
    _ = Complex.I • ContinuousLinearMap.id ℂ BosonSchwartz := by rw [hcomm]

/-- Canonical commutation relation $[b, b^\dagger] = 1$ on `BosonSchwartz`. -/
@[simp]
theorem bosonAnnihilOp_comm_bosonCreateOp :
    bosonAnnihilOp ∘L bosonCreateOp - bosonCreateOp ∘L bosonAnnihilOp =
      ContinuousLinearMap.id ℂ BosonSchwartz := by
  let X := bosonPosOp
  let D := SchwartzMap.derivCLM ℂ ℂ
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc : c * c = (1 / 2 : ℂ) := inv_sqrt_two_mul_self
  have hA : bosonAnnihilOp = c • (X + D) := bosonAnnihilOp_def
  have hC : bosonCreateOp = c • (X - D) := bosonCreateOp_def
  rw [hA, hC]
  calc
    (c • (X + D)) ∘L (c • (X - D)) - (c • (X - D)) ∘L (c • (X + D))
        = (c * c * 2) • (D.comp X - X.comp D) := by
          simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
            ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp]
          module
    _ = ContinuousLinearMap.id ℂ BosonSchwartz := by
          rw [derivCLM_comm_bosonPosOp, hc]
          norm_num

/-- Moving-boundary / dilatation identity $i (b^{\dagger 2} - b^2) = x p + p x$ on
`BosonSchwartz`. -/
theorem I_mul_createSq_sub_annihilSq :
    Complex.I • (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) =
      bosonPosOp.comp bosonMomOp + bosonMomOp.comp bosonPosOp := by
  let X := bosonPosOp
  let D := SchwartzMap.derivCLM ℂ ℂ
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc : c * c = (1 / 2 : ℂ) := inv_sqrt_two_mul_self
  rw [bosonCreateOp_def, bosonAnnihilOp_def, bosonMomOp_def]
  change Complex.I • ((c • (X - D)).comp (c • (X - D)) -
      (c • (X + D)).comp (c • (X + D))) =
    X.comp ((-Complex.I) • D) + ((-Complex.I) • D).comp X
  have hL :
      (c • (X - D)).comp (c • (X - D)) - (c • (X + D)).comp (c • (X + D)) =
        (-2 * (c * c)) • (X.comp D + D.comp X) := by
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp]
    module
  rw [hL, hc]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul]
  have hcoef : Complex.I * (-2 * (1 / 2 : ℂ)) = -Complex.I := by ring
  rw [hcoef, ← smul_add]

/-- Pointwise evaluation of the bosonic number operator:
`bosonNumberSchwartz f x = ((x^2 - 1) * f x - f''(x)) / 2`. -/
@[simp]
theorem bosonNumberSchwartz_apply_apply (f : BosonSchwartz) (x : ℝ) :
    bosonNumberSchwartz f x = (((x : ℂ) ^ 2 - 1) * f x - deriv (deriv f) x) / 2 := by
  let X := bosonPosOp
  let D := SchwartzMap.derivCLM ℂ ℂ
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc : c * c = (1 / 2 : ℂ) := inv_sqrt_two_mul_self
  have hDX : D.comp X = X.comp D + ContinuousLinearMap.id ℂ BosonSchwartz :=
    sub_eq_iff_eq_add'.mp derivCLM_comm_bosonPosOp
  have hN : bosonNumberSchwartz =
      (1 / 2 : ℂ) • (X.comp X - D.comp D - ContinuousLinearMap.id ℂ BosonSchwartz) := by
    rw [bosonNumberSchwartz_def, bosonCreateOp_def, bosonAnnihilOp_def]
    change (c • (X - D)).comp (c • (X + D)) = _
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.sub_comp, smul_add, smul_sub, smul_smul,
      hc]
    rw [hDX]
    module
  rw [hN]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    SchwartzMap.derivCLM_apply, X, D, bosonPosOp_apply_apply, smul_eq_mul]
  have hderiv : ⇑(SchwartzMap.derivCLM ℂ ℂ f) = deriv f :=
    funext (SchwartzMap.derivCLM_apply ℂ f)
  rw [hderiv]
  ring

/-- Commutator identity $[N, b^\dagger] = b^\dagger$ on `BosonSchwartz`. -/
@[simp]
theorem bosonNumberSchwartz_comm_bosonCreateOp :
    bosonNumberSchwartz ∘L bosonCreateOp - bosonCreateOp ∘L bosonNumberSchwartz =
      bosonCreateOp := by
  rw [bosonNumberSchwartz_def]
  have hcomm : bosonAnnihilOp ∘L bosonCreateOp =
      bosonCreateOp ∘L bosonAnnihilOp + ContinuousLinearMap.id ℂ BosonSchwartz :=
    sub_eq_iff_eq_add'.mp bosonAnnihilOp_comm_bosonCreateOp
  calc
    (bosonCreateOp.comp bosonAnnihilOp) ∘L bosonCreateOp -
        bosonCreateOp ∘L (bosonCreateOp.comp bosonAnnihilOp)
        = bosonCreateOp ∘L (bosonAnnihilOp ∘L bosonCreateOp) -
            bosonCreateOp ∘L (bosonCreateOp ∘L bosonAnnihilOp) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = bosonCreateOp ∘L (bosonCreateOp ∘L bosonAnnihilOp +
            ContinuousLinearMap.id ℂ BosonSchwartz) -
          bosonCreateOp ∘L (bosonCreateOp ∘L bosonAnnihilOp) := by rw [hcomm]
    _ = bosonCreateOp := by
          rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id, add_sub_cancel_left]

/-- Commutator identity $[N, b] = -b$ on `BosonSchwartz`. -/
@[simp]
theorem bosonNumberSchwartz_comm_bosonAnnihilOp :
    bosonNumberSchwartz ∘L bosonAnnihilOp - bosonAnnihilOp ∘L bosonNumberSchwartz =
      -bosonAnnihilOp := by
  rw [bosonNumberSchwartz_def]
  have hcomm : bosonAnnihilOp ∘L bosonCreateOp =
      bosonCreateOp ∘L bosonAnnihilOp + ContinuousLinearMap.id ℂ BosonSchwartz :=
    sub_eq_iff_eq_add'.mp bosonAnnihilOp_comm_bosonCreateOp
  calc
    (bosonCreateOp.comp bosonAnnihilOp) ∘L bosonAnnihilOp -
        bosonAnnihilOp ∘L (bosonCreateOp.comp bosonAnnihilOp)
        = (bosonCreateOp ∘L bosonAnnihilOp) ∘L bosonAnnihilOp -
            (bosonAnnihilOp ∘L bosonCreateOp) ∘L bosonAnnihilOp := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (bosonCreateOp ∘L bosonAnnihilOp) ∘L bosonAnnihilOp -
          (bosonCreateOp ∘L bosonAnnihilOp +
            ContinuousLinearMap.id ℂ BosonSchwartz) ∘L bosonAnnihilOp := by rw [hcomm]
    _ = -bosonAnnihilOp := by
          rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp,
            sub_add_cancel_left]

/-- Expressing $b = (x + i p)/\sqrt{2}$ on `BosonSchwartz`. -/
theorem bosonAnnihilOp_eq_pos_mom :
    bosonAnnihilOp =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (bosonPosOp + Complex.I • bosonMomOp) := by
  rw [bosonAnnihilOp_def, bosonMomOp_def, smul_smul]
  have hI : Complex.I * (-Complex.I) = (1 : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul]

/-- Expressing $b^\dagger = (x - i p)/\sqrt{2}$ on `BosonSchwartz`. -/
theorem bosonCreateOp_eq_pos_mom :
    bosonCreateOp =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (bosonPosOp - Complex.I • bosonMomOp) := by
  rw [bosonCreateOp_def, bosonMomOp_def, smul_smul]
  have hI : Complex.I * (-Complex.I) = (1 : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul]

/-- Complex-valued $n$-th Hermite function lifted to `BosonSchwartz`. -/
noncomputable def hermiteSchwartzComplex (n : ℕ) : BosonSchwartz :=
  (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM

theorem hermiteSchwartzComplex_def (n : ℕ) :
    hermiteSchwartzComplex n =
      (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM := by
  rfl

/-- Pointwise evaluation of `hermiteSchwartzComplex n`. -/
@[simp]
theorem hermiteSchwartzComplex_apply (n : ℕ) (x : ℝ) :
    hermiteSchwartzComplex n x = (TauCeti.hermiteFunction n x : ℂ) := by
  rw [hermiteSchwartzComplex_def, SchwartzMap.postcompCLM_apply]
  simp

/-- Embedding `hermiteSchwartzComplex n` into $L^2(\mathbb{R}; \mathbb{C})$ yields
`TauCeti.hermiteFunctionLp ℂ n`. -/
@[simp]
theorem hermiteSchwartzComplex_toLp (n : ℕ) :
    (hermiteSchwartzComplex n).toLp 2 volume = TauCeti.hermiteFunctionLp ℂ n := by
  apply Lp.ext
  filter_upwards [(hermiteSchwartzComplex n).coeFn_toLp 2 volume,
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x hx1 hx2
  rw [hx1, hx2, hermiteSchwartzComplex_apply]
  rfl

private lemma deriv_hermiteSchwartzComplex (n : ℕ) (x : ℝ) :
    deriv (hermiteSchwartzComplex n) x = ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
  have hf : ⇑(hermiteSchwartzComplex n) = fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ) :=
    funext (hermiteSchwartzComplex_apply n)
  rw [hf]
  have hder : HasDerivAt (fun y : ℝ ↦ (TauCeti.hermiteFunction n y : ℂ))
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      ((TauCeti.hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt)
  exact hder.deriv

/-- Annihilation ladder action on complex Hermite Schwartz functions:
`b ψ_n = √n • ψ_{n-1}`. -/
@[simp, grind =]
theorem bosonAnnihilOp_hermiteSchwartzComplex (n : ℕ) :
    bosonAnnihilOp (hermiteSchwartzComplex n) =
      (Real.sqrt (n : ℝ) : ℂ) • hermiteSchwartzComplex (n - 1) := by
  ext x
  rw [bosonAnnihilOp_apply_apply, smul_apply, hermiteSchwartzComplex_apply,
    hermiteSchwartzComplex_apply, deriv_hermiteSchwartzComplex, smul_eq_mul]
  have hreal := TauCeti.mul_add_deriv_hermiteFunction n x
  have hcx := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  push_cast at hcx
  rw [hcx]
  have h2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h2]
  push_cast
  have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2
  field_simp [hs2c]

/-- Creation ladder action on complex Hermite Schwartz functions:
`b† ψ_n = √(n+1) • ψ_{n+1}`. -/
@[simp, grind =]
theorem bosonCreateOp_hermiteSchwartzComplex (n : ℕ) :
    bosonCreateOp (hermiteSchwartzComplex n) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • hermiteSchwartzComplex (n + 1) := by
  ext x
  rw [bosonCreateOp_apply_apply, smul_apply, hermiteSchwartzComplex_apply,
    hermiteSchwartzComplex_apply, deriv_hermiteSchwartzComplex, smul_eq_mul]
  have hreal := TauCeti.mul_sub_deriv_hermiteFunction n x
  have hcx := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  push_cast at hcx
  rw [hcx]
  have h2 : Real.sqrt (2 * ((n : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) :=
    Real.sqrt_mul (by norm_num) _
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h2]
  push_cast
  have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2
  field_simp [hs2c]

/-- Number operator eigenvalue equation on complex Hermite Schwartz functions:
`N ψ_n = n • ψ_n`. -/
@[simp, grind =]
theorem bosonNumberSchwartz_hermiteSchwartzComplex (n : ℕ) :
    bosonNumberSchwartz (hermiteSchwartzComplex n) =
      (n : ℂ) • hermiteSchwartzComplex n := by
  rw [bosonNumberSchwartz_def, ContinuousLinearMap.comp_apply,
    bosonAnnihilOp_hermiteSchwartzComplex, map_smul, bosonCreateOp_hermiteSchwartzComplex,
    smul_smul]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hsq : (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) =
        ((m : ℂ) + 1) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    rw [hsq]

private lemma schwartz_toLp_smul (a : ℂ) (u : BosonSchwartz) :
    (a • u).toLp 2 volume = a • u.toLp 2 volume := by
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := a • u), map_smul,
    SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := u)]

/-- Formal self-adjointness of `bosonPosOp` on `BosonSchwartz` with respect to the $L^2$ inner
product. -/
theorem inner_toLp_bosonPosOp (f g : BosonSchwartz) :
    ⟪f.toLp 2 volume, (bosonPosOp g).toLp 2 volume⟫_ℂ =
      ⟪(bosonPosOp f).toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  simp only [SchwartzMap.inner_toL2_toL2_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [bosonPosOp_apply_apply, RCLike.inner_apply, map_mul, starRingEnd_apply]
  have hx : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  rw [hx]
  ring

private lemma inner_toLp_derivCLM (f g : BosonSchwartz) :
    ⟪f.toLp 2 volume, (SchwartzMap.derivCLM ℂ ℂ g).toLp 2 volume⟫_ℂ =
      -⟪(SchwartzMap.derivCLM ℂ ℂ f).toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  simp only [SchwartzMap.inner_toL2_toL2_eq]
  let fConj : BosonSchwartz := f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hfConj_apply (x : ℝ) : fConj x = starRingEnd ℂ (f x) := rfl
  have hderiv_fConj (x : ℝ) : deriv fConj x = starRingEnd ℂ (deriv f x) := by
    have hf : ⇑fConj = fun y : ℝ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f y) := rfl
    rw [hf]
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (f.hasDerivAt x)).deriv
  have hibp := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul fConj g
  have hL : ∫ x : ℝ, inner ℂ (f x) (SchwartzMap.derivCLM ℂ ℂ g x) =
      ∫ x : ℝ, fConj x * deriv g x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, SchwartzMap.derivCLM_apply, hfConj_apply, starRingEnd_apply]
    ring
  have hR : -∫ x : ℝ, inner ℂ (SchwartzMap.derivCLM ℂ ℂ f x) (g x) =
      -∫ x : ℝ, deriv fConj x * g x := by
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, SchwartzMap.derivCLM_apply, hderiv_fConj, starRingEnd_apply]
    ring
  rw [hL, hR, hibp]

/-- Formal self-adjointness of `bosonMomOp` on `BosonSchwartz` with respect to the $L^2$ inner
product. -/
theorem inner_toLp_bosonMomOp (f g : BosonSchwartz) :
    ⟪f.toLp 2 volume, (bosonMomOp g).toLp 2 volume⟫_ℂ =
      ⟪(bosonMomOp f).toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  rw [bosonMomOp_def]
  simp only [smul_apply, schwartz_toLp_smul, inner_smul_right, inner_smul_left,
    inner_toLp_derivCLM]
  simp

/-- Formal adjoint pairing between `bosonAnnihilOp` and `bosonCreateOp` on `BosonSchwartz`. -/
theorem inner_toLp_bosonAnnihilOp_eq_createOp (f g : BosonSchwartz) :
    ⟪f.toLp 2 volume, (bosonAnnihilOp g).toLp 2 volume⟫_ℂ =
      ⟪(bosonCreateOp f).toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc_conj : starRingEnd ℂ c = c := by simp [c]
  have htoLp_add (u v : BosonSchwartz) :
      (u + v).toLp 2 volume = u.toLp 2 volume + v.toLp 2 volume := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := u + v), map_add,
      SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := u),
      SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := v)]
  have htoLp_sub (u v : BosonSchwartz) :
      (u - v).toLp 2 volume = u.toLp 2 volume - v.toLp 2 volume := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := u - v), map_sub,
      SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := u),
      SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (f := v)]
  rw [bosonAnnihilOp_def, bosonCreateOp_def]
  change ⟪f.toLp 2 volume, (c • (bosonPosOp g + SchwartzMap.derivCLM ℂ ℂ g)).toLp 2 volume⟫_ℂ =
    ⟪(c • (bosonPosOp f - SchwartzMap.derivCLM ℂ ℂ f)).toLp 2 volume, g.toLp 2 volume⟫_ℂ
  rw [schwartz_toLp_smul, schwartz_toLp_smul, htoLp_add, htoLp_sub, inner_smul_right,
    inner_smul_left, hc_conj, inner_add_right, inner_sub_left, inner_toLp_bosonPosOp,
    inner_toLp_derivCLM]
  ring

/-- Formal adjoint pairing between `bosonCreateOp` and `bosonAnnihilOp` on `BosonSchwartz`. -/
theorem inner_toLp_bosonCreateOp_eq_annihilOp (f g : BosonSchwartz) :
    ⟪f.toLp 2 volume, (bosonCreateOp g).toLp 2 volume⟫_ℂ =
      ⟪(bosonAnnihilOp f).toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  have h := (inner_toLp_bosonAnnihilOp_eq_createOp g f).symm
  simpa only [← inner_conj_symm (f.toLp 2 volume),
    ← inner_conj_symm ((bosonAnnihilOp f).toLp 2 volume)] using congrArg (starRingEnd ℂ) h

/-- Formal symmetry of `bosonNumberSchwartz` on `BosonSchwartz` with respect to the $L^2$ inner
product. -/
theorem inner_toLp_bosonNumberSchwartz (f g : BosonSchwartz) :
    ⟪f.toLp 2 volume, (bosonNumberSchwartz g).toLp 2 volume⟫_ℂ =
      ⟪(bosonNumberSchwartz f).toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  rw [bosonNumberSchwartz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_toLp_bosonCreateOp_eq_annihilOp, inner_toLp_bosonAnnihilOp_eq_createOp]

/-- The self-adjoint unbounded bosonic number operator `N` on `BosonSpace`, constructed as the
diagonal partial linear map `n ↦ (n : ℂ)` in `TauCeti.hermiteHilbertBasis ℂ`. -/
noncomputable def bosonNumberOp : BosonSpace →ₗ.[ℂ] BosonSpace :=
  (TauCeti.hermiteHilbertBasis ℂ).diagonalPMap fun n : ℕ ↦ (n : ℂ)

theorem bosonNumberOp_def :
    bosonNumberOp =
      (TauCeti.hermiteHilbertBasis ℂ).diagonalPMap fun n : ℕ ↦ (n : ℂ) := by
  rfl

/-- The unbounded bosonic number operator `bosonNumberOp` is self-adjoint on `BosonSpace`. -/
theorem isSelfAdjoint_bosonNumberOp : IsSelfAdjoint bosonNumberOp :=
  (TauCeti.hermiteHilbertBasis ℂ).isSelfAdjoint_diagonalPMap (by ext n; simp)

/-- `bosonNumberOp` is a closed operator. -/
theorem bosonNumberOp_isClosed : bosonNumberOp.IsClosed :=
  isSelfAdjoint_bosonNumberOp.isClosed

/-- `bosonNumberOp` is densely defined on `BosonSpace`. -/
theorem bosonNumberOp_denseDomain : Dense (bosonNumberOp.domain : Set BosonSpace) :=
  isSelfAdjoint_bosonNumberOp.dense_domain

/-- Every Hermite mode `hermiteFunctionLp ℂ n` lies in the domain of `bosonNumberOp`. -/
theorem hermiteFunctionLp_mem_bosonNumberOp_domain (n : ℕ) :
    TauCeti.hermiteFunctionLp ℂ n ∈ bosonNumberOp.domain := by
  rw [bosonNumberOp_def, ← congrFun (TauCeti.coe_hermiteHilbertBasis ℂ) n]
  exact (TauCeti.hermiteHilbertBasis ℂ).self_mem_diagonalPMap_domain _ n

/-- Eigenvalue equation `N |n⟩ = n |n⟩` for `bosonNumberOp` on `BosonSpace`. -/
@[simp, grind =]
theorem bosonNumberOp_hermiteFunctionLp (n : ℕ) :
    bosonNumberOp ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_bosonNumberOp_domain n⟩ =
      (n : ℂ) • TauCeti.hermiteFunctionLp ℂ n := by
  have h := (TauCeti.hermiteHilbertBasis ℂ).diagonalPMap_apply_self (fun k : ℕ ↦ (k : ℂ)) n
  have heq : TauCeti.hermiteHilbertBasis ℂ n = TauCeti.hermiteFunctionLp ℂ n :=
    congrFun (TauCeti.coe_hermiteHilbertBasis ℂ) n
  have hsub :
      (⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_bosonNumberOp_domain n⟩ :
        bosonNumberOp.domain) =
      ⟨TauCeti.hermiteHilbertBasis ℂ n,
        (TauCeti.hermiteHilbertBasis ℂ).self_mem_diagonalPMap_domain _ n⟩ :=
    Subtype.ext heq.symm
  rw [hsub]
  exact h.trans (by rw [heq])

/-- Hermite coordinate action of `bosonNumberOp`:
`⟪ψ_n, N f⟫ = n * ⟪ψ_n, f⟫`. -/
theorem inner_hermiteFunctionLp_bosonNumberOp (f : bosonNumberOp.domain) (n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ n, bosonNumberOp f⟫_ℂ =
      (n : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ n, (f : BosonSpace)⟫_ℂ := by
  have hsym := isSelfAdjoint_bosonNumberOp.isFormalAdjoint
    ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_bosonNumberOp_domain n⟩ f
  rw [← hsym, bosonNumberOp_hermiteFunctionLp, inner_smul_left, Complex.conj_natCast]

/-- Summability characterization of the domain of `bosonNumberOp`. -/
theorem mem_bosonNumberOp_domain_iff_summable (f : BosonSpace) :
    f ∈ bosonNumberOp.domain ↔
      Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖⟪TauCeti.hermiteFunctionLp ℂ n, f⟫_ℂ‖ ^ 2 := by
  rw [bosonNumberOp_def, HilbertBasis.mem_diagonalPMap_domain_iff]
  refine summable_congr fun n ↦ ?_
  rw [TauCeti.coe_hermiteHilbertBasis, norm_mul, Complex.norm_natCast, mul_pow]

/-- Every Schwartz function `f : BosonSchwartz` embeds into `bosonNumberOp.domain`. -/
theorem schwartz_toLp_mem_bosonNumberOp_domain (f : BosonSchwartz) :
    f.toLp 2 volume ∈ bosonNumberOp.domain := by
  rw [mem_bosonNumberOp_domain_iff_summable]
  have hinner (n : ℕ) :
      (n : ℝ) ^ 2 * ‖⟪TauCeti.hermiteFunctionLp ℂ n, f.toLp 2 volume⟫_ℂ‖ ^ 2 =
        ‖⟪TauCeti.hermiteFunctionLp ℂ n, (bosonNumberSchwartz f).toLp 2 volume⟫_ℂ‖ ^ 2 := by
    have heq :
        ⟪TauCeti.hermiteFunctionLp ℂ n, (bosonNumberSchwartz f).toLp 2 volume⟫_ℂ =
          (n : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ n, f.toLp 2 volume⟫_ℂ := by
      rw [← hermiteSchwartzComplex_toLp n, inner_toLp_bosonNumberSchwartz,
        bosonNumberSchwartz_hermiteSchwartzComplex, schwartz_toLp_smul, inner_smul_left,
        Complex.conj_natCast]
    rw [heq, norm_mul, mul_pow, Complex.norm_natCast]
  simp_rw [hinner]
  exact TauCeti.summable_norm_sq_inner_hermiteFunctionLp ((bosonNumberSchwartz f).toLp 2 volume)

/-- Compatibility between `bosonNumberOp` and `bosonNumberSchwartz` on the Schwartz core. -/
theorem bosonNumberOp_schwartz_toLp (f : BosonSchwartz) :
    bosonNumberOp ⟨f.toLp 2 volume, schwartz_toLp_mem_bosonNumberOp_domain f⟩ =
      (bosonNumberSchwartz f).toLp 2 volume := by
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
  ext n
  rw [TauCeti.hermiteHilbertBasis_repr_apply, TauCeti.hermiteHilbertBasis_repr_apply,
    inner_hermiteFunctionLp_bosonNumberOp, ← hermiteSchwartzComplex_toLp n,
    inner_toLp_bosonNumberSchwartz, bosonNumberSchwartz_hermiteSchwartzComplex,
    schwartz_toLp_smul, inner_smul_left, Complex.conj_natCast]

end Boson

/-! ## 4. Composite Spin-Boson Space & Tensor Lifts -/

section SpinBoson

/-- Algebraic tensor-product Schwartz core `Hs ⊗[ℂ] 𝓢(ℝ, ℂ)` for general spin representations. -/
abbrev SpinBosonSchwartz (Hs : Type*) [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] : Type _ :=
  Hs ⊗[ℂ] BosonSchwartz

/-- The canonical Hilbert space $L^2(\mathbb{R}; \mathbb{C}) \oplus L^2(\mathbb{R}; \mathbb{C})
\cong \mathbb{C}^2 \otimes L^2(\mathbb{R}; \mathbb{C})$ for the spin-$1/2$ boson model. -/
abbrev SpinHalfBoson : Type := PiLp 2 (fun _ : Fin 2 ↦ BosonSpace)

/-- Lift a pair of bounded spin and Schwartz bosonic operators `(A, B)` to `SpinBosonSchwartz Hs`.
-/
noncomputable def sbOp {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (A : Hs →L[ℂ] Hs) (B : BosonSchwartz →L[ℂ] BosonSchwartz) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  TensorProduct.map A.toLinearMap B.toLinearMap

theorem sbOp_def {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (A : Hs →L[ℂ] Hs) (B : BosonSchwartz →L[ℂ] BosonSchwartz) :
    sbOp A B = TensorProduct.map A.toLinearMap B.toLinearMap := by
  rfl

/-- Evaluation of `sbOp A B` on a pure tensor `s ⊗ₜ f`. -/
@[simp]
theorem sbOp_tmul {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (A : Hs →L[ℂ] Hs) (B : BosonSchwartz →L[ℂ] BosonSchwartz) (s : Hs) (f : BosonSchwartz) :
    sbOp A B (s ⊗ₜ[ℂ] f) = A s ⊗ₜ[ℂ] B f := by
  rfl

/-- Composition law for lifted tensor operators. -/
theorem sbOp_comp {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (A₁ A₂ : Hs →L[ℂ] Hs) (B₁ B₂ : BosonSchwartz →L[ℂ] BosonSchwartz) :
    sbOp (A₁ ∘L A₂) (B₁ ∘L B₂) = (sbOp A₁ B₁).comp (sbOp A₂ B₂) := by
  ext s f
  rfl

/-- Identity lift law `sbOp id id = id`. -/
@[simp]
theorem sbOp_id_id {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] :
    sbOp (ContinuousLinearMap.id ℂ Hs) (ContinuousLinearMap.id ℂ BosonSchwartz) =
      (LinearMap.id : SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs) := by
  ext s f
  rfl

/-- Linearity of `sbOp` in the spin operator. -/
theorem sbOp_add_left {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (A₁ A₂ : Hs →L[ℂ] Hs) (B : BosonSchwartz →L[ℂ] BosonSchwartz) :
    sbOp (A₁ + A₂) B = sbOp A₁ B + sbOp A₂ B := by
  ext s f
  simp [TensorProduct.add_tmul]

/-- Linearity of `sbOp` in the bosonic operator. -/
theorem sbOp_add_right {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (A : Hs →L[ℂ] Hs) (B₁ B₂ : BosonSchwartz →L[ℂ] BosonSchwartz) :
    sbOp A (B₁ + B₂) = sbOp A B₁ + sbOp A B₂ := by
  ext s f
  simp [TensorProduct.tmul_add]

/-- Scalar linearity of `sbOp` in the spin operator. -/
theorem sbOp_smul_left {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (c : ℂ) (A : Hs →L[ℂ] Hs) (B : BosonSchwartz →L[ℂ] BosonSchwartz) :
    sbOp (c • A) B = c • sbOp A B := by
  ext s f
  simp [TensorProduct.smul_tmul']

/-- Scalar linearity of `sbOp` in the bosonic operator. -/
theorem sbOp_smul_right {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (c : ℂ) (A : Hs →L[ℂ] Hs) (B : BosonSchwartz →L[ℂ] BosonSchwartz) :
    sbOp A (c • B) = c • sbOp A B := by
  ext s f
  simp

/-- Canonical $L^2$-embedding `Hs ⊗[ℂ] BosonSchwartz →ₗ[ℂ] (Hs ⊗[ℂ] BosonSpace)`. -/
noncomputable def sbToL2 {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] :
    SpinBosonSchwartz Hs →ₗ[ℂ] (Hs ⊗[ℂ] BosonSpace) :=
  TensorProduct.map LinearMap.id (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap

theorem sbToL2_def {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] :
    (sbToL2 : SpinBosonSchwartz Hs →ₗ[ℂ] (Hs ⊗[ℂ] BosonSpace)) =
      TensorProduct.map LinearMap.id (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap := by
  rfl

/-- Evaluation of `sbToL2` on a pure tensor `s ⊗ₜ f`. -/
@[simp]
theorem sbToL2_tmul {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (s : Hs) (f : BosonSchwartz) :
    sbToL2 (s ⊗ₜ[ℂ] f) = s ⊗ₜ[ℂ] f.toLp 2 volume := by
  rfl

/-- Bounded tensor operator `A ⊗ B` on the Hilbert tensor product `Hs ⊗[ℂ] BosonSpace`. -/
noncomputable def sbL2Op {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (A : Hs →L[ℂ] Hs) (B : BosonSpace →L[ℂ] BosonSpace) :
    (Hs ⊗[ℂ] BosonSpace) →L[ℂ] (Hs ⊗[ℂ] BosonSpace) :=
  TensorProduct.mapL A B

theorem sbL2Op_def {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (A : Hs →L[ℂ] Hs) (B : BosonSpace →L[ℂ] BosonSpace) :
    sbL2Op A B = TensorProduct.mapL A B := by
  rfl

/-- Evaluation of `sbL2Op A B` on a pure tensor `s ⊗ₜ ψ`. -/
@[simp]
theorem sbL2Op_tmul {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (A : Hs →L[ℂ] Hs) (B : BosonSpace →L[ℂ] BosonSpace) (s : Hs) (ψ : BosonSpace) :
    sbL2Op A B (s ⊗ₜ[ℂ] ψ) = A s ⊗ₜ[ℂ] B ψ := by
  rfl

/-- Formal adjoint compatibility for `sbOp` under `sbToL2`: if `(B, B')` is a formal adjoint
pair on `BosonSchwartz`, then `sbOp A.adjoint B` and `sbOp A B'` are formal adjoints under the
$L^2$-tensor inner product. -/
theorem inner_sbToL2_sbOp {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    [CompleteSpace Hs] (A : Hs →L[ℂ] Hs) (B B' : BosonSchwartz →L[ℂ] BosonSchwartz)
    (hB : ∀ f g : BosonSchwartz,
      ⟪f.toLp 2 volume, (B' g).toLp 2 volume⟫_ℂ = ⟪(B f).toLp 2 volume, g.toLp 2 volume⟫_ℂ)
    (x y : SpinBosonSchwartz Hs) :
    ⟪sbToL2 x, sbToL2 (sbOp A B' y)⟫_ℂ = ⟪sbToL2 (sbOp A.adjoint B x), sbToL2 y⟫_ℂ := by
  induction x using TensorProduct.inductionOn with
  | tmul s₁ f₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul s₂ f₂ =>
      simp only [sbOp_tmul, sbToL2_tmul, TensorProduct.inner_tmul,
        ContinuousLinearMap.adjoint_inner_left, hB f₁ f₂]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, inner_add_right, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, inner_add_left, hx₁, hx₂]

private noncomputable def spinHalfTensorLinearEquiv :
    (SpinHalf ⊗[ℂ] BosonSpace) ≃ₗ[ℂ] SpinHalfBoson :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun s ↦
          { toFun := fun ψ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ s i • ψ)
            map_add' := fun ψ₁ ψ₂ ↦ by ext i; simp [smul_add]
            map_smul' := fun c ψ ↦ by ext i; simp [smul_smul, mul_comm] }
        map_add' := fun s₁ s₂ ↦ by ext ψ i; simp [add_smul]
        map_smul' := fun c s ↦ by ext ψ i; simp [smul_smul] })
    { toFun := fun φ ↦ spinUp ⊗ₜ[ℂ] φ 0 + spinDown ⊗ₜ[ℂ] φ 1
      map_add' := fun φ₁ φ₂ ↦ by simp [TensorProduct.tmul_add]; abel
      map_smul' := fun c φ ↦ by simp [TensorProduct.tmul_smul, smul_add] }
    (by
      ext φ i
      fin_cases i <;> simp)
    (by
      apply TensorProduct.ext'
      intro s ψ
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul,
        ← spinHalf_eq_add s])

/-- Canonical unitary equivalence `(SpinHalf ⊗[ℂ] BosonSpace) ≃ₗᵢ[ℂ] SpinHalfBoson`. -/
noncomputable def spinHalfTensorEquiv :
    (SpinHalf ⊗[ℂ] BosonSpace) ≃ₗᵢ[ℂ] SpinHalfBoson :=
  spinHalfTensorLinearEquiv.isometryOfInner fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul s₁ ψ₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul s₂ ψ₂ =>
        change ⟪WithLp.toLp 2 (fun i : Fin 2 ↦ s₁ i • ψ₁),
            WithLp.toLp 2 (fun i : Fin 2 ↦ s₂ i • ψ₂)⟫_ℂ =
          ⟪s₁ ⊗ₜ[ℂ] ψ₁, s₂ ⊗ₜ[ℂ] ψ₂⟫_ℂ
        rw [PiLp.inner_apply, TensorProduct.inner_tmul, PiLp.inner_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, inner_smul_right]
        simp only [RCLike.inner_apply, starRingEnd_apply]
        ring
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, inner_add_right, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, inner_add_left, hx₁, hx₂]

/-- Coordinate evaluation of `spinHalfTensorEquiv` on a pure tensor. -/
@[simp]
theorem spinHalfTensorEquiv_apply_tmul (s : SpinHalf) (ψ : BosonSpace) (i : Fin 2) :
    spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ) i = s i • ψ := by
  rfl

/-- Inverse formula for `spinHalfTensorEquiv`. -/
@[simp]
theorem spinHalfTensorEquiv_symm_apply (φ : SpinHalfBoson) :
    spinHalfTensorEquiv.symm φ = spinUp ⊗ₜ[ℂ] φ 0 + spinDown ⊗ₜ[ℂ] φ 1 := by
  rfl

/-- Canonical embedding of the spin-$1/2$ Schwartz core into `SpinHalfBoson`. -/
noncomputable def sbToSpinHalfBoson : SpinBosonSchwartz SpinHalf →ₗ[ℂ] SpinHalfBoson :=
  spinHalfTensorEquiv.toLinearMap.comp sbToL2

theorem sbToSpinHalfBoson_def :
    sbToSpinHalfBoson = spinHalfTensorEquiv.toLinearMap.comp sbToL2 := by
  rfl

/-- Evaluation of `sbToSpinHalfBoson` on a pure tensor `s ⊗ₜ f`. -/
@[simp]
theorem sbToSpinHalfBoson_tmul (s : SpinHalf) (f : BosonSchwartz) :
    sbToSpinHalfBoson (s ⊗ₜ[ℂ] f) = WithLp.toLp 2 (fun i : Fin 2 ↦ s i • f.toLp 2 volume) := by
  rfl

/-- `sbToSpinHalfBoson` preserves the $L^2$ tensor inner product. -/
theorem inner_sbToSpinHalfBoson (x y : SpinBosonSchwartz SpinHalf) :
    ⟪sbToSpinHalfBoson x, sbToSpinHalfBoson y⟫_ℂ = ⟪sbToL2 x, sbToL2 y⟫_ℂ :=
  spinHalfTensorEquiv.inner_map_map (sbToL2 x) (sbToL2 y)

/-- Formal adjoint compatibility for `sbOp` on `SpinBosonSchwartz SpinHalf` in `SpinHalfBoson`. -/
theorem inner_sbToSpinHalfBoson_sbOp (A : SpinHalf →L[ℂ] SpinHalf)
    (B B' : BosonSchwartz →L[ℂ] BosonSchwartz)
    (hB : ∀ f g : BosonSchwartz,
      ⟪f.toLp 2 volume, (B' g).toLp 2 volume⟫_ℂ = ⟪(B f).toLp 2 volume, g.toLp 2 volume⟫_ℂ)
    (x y : SpinBosonSchwartz SpinHalf) :
    ⟪sbToSpinHalfBoson x, sbToSpinHalfBoson (sbOp A B' y)⟫_ℂ =
      ⟪sbToSpinHalfBoson (sbOp A.adjoint B x), sbToSpinHalfBoson y⟫_ℂ := by
  rw [inner_sbToSpinHalfBoson, inner_sbToSpinHalfBoson, inner_sbToL2_sbOp A B B' hB x y]

/-- Bounded tensor operator `A ⊗ B` acting directly on `SpinHalfBoson`. -/
noncomputable def spinHalfBosonMap (A : SpinHalf →L[ℂ] SpinHalf)
    (B : BosonSpace →L[ℂ] BosonSpace) : SpinHalfBoson →L[ℂ] SpinHalfBoson :=
  spinHalfTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    TensorProduct.mapL A B ∘L
      spinHalfTensorEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem spinHalfBosonMap_def (A : SpinHalf →L[ℂ] SpinHalf) (B : BosonSpace →L[ℂ] BosonSpace) :
    spinHalfBosonMap A B =
      spinHalfTensorEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        TensorProduct.mapL A B ∘L
          spinHalfTensorEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- Action of `spinHalfBosonMap A B` on a pure tensor transported to `SpinHalfBoson`. -/
@[simp]
theorem spinHalfBosonMap_tensor (A : SpinHalf →L[ℂ] SpinHalf) (B : BosonSpace →L[ℂ] BosonSpace)
    (s : SpinHalf) (ψ : BosonSpace) :
    spinHalfBosonMap A B (spinHalfTensorEquiv (s ⊗ₜ[ℂ] ψ)) =
      spinHalfTensorEquiv (A s ⊗ₜ[ℂ] B ψ) := by
  simp [spinHalfBosonMap_def]

/-- Adjoint of `spinHalfBosonMap A B`. -/
@[simp]
theorem spinHalfBosonMap_adjoint (A : SpinHalf →L[ℂ] SpinHalf)
    (B : BosonSpace →L[ℂ] BosonSpace) :
    (spinHalfBosonMap A B).adjoint = spinHalfBosonMap A.adjoint B.adjoint := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  obtain ⟨u, rfl⟩ := spinHalfTensorEquiv.surjective x
  obtain ⟨v, rfl⟩ := spinHalfTensorEquiv.surjective y
  induction u using TensorProduct.inductionOn with
  | tmul s₁ ψ₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul s₂ ψ₂ =>
      simp only [spinHalfBosonMap_tensor, spinHalfTensorEquiv.inner_map_map,
        TensorProduct.inner_tmul, ContinuousLinearMap.adjoint_inner_left]
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add, inner_add_right, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, inner_add_left, hu₁, hu₂]

/-- Basis state $|\uparrow, n\rangle \in \mathrm{SpinHalfBoson}$. -/
noncomputable def ketUp (n : ℕ) : SpinHalfBoson :=
  PiLp.single 2 (0 : Fin 2) (TauCeti.hermiteFunctionLp ℂ n)

/-- Basis state $|\downarrow, n\rangle \in \mathrm{SpinHalfBoson}$. -/
noncomputable def ketDown (n : ℕ) : SpinHalfBoson :=
  PiLp.single 2 (1 : Fin 2) (TauCeti.hermiteFunctionLp ℂ n)

theorem ketUp_def (n : ℕ) :
    ketUp n = PiLp.single 2 (0 : Fin 2) (TauCeti.hermiteFunctionLp ℂ n) := by
  rfl

theorem ketDown_def (n : ℕ) :
    ketDown n = PiLp.single 2 (1 : Fin 2) (TauCeti.hermiteFunctionLp ℂ n) := by
  rfl

@[simp]
theorem ketUp_apply_zero (n : ℕ) : ketUp n 0 = TauCeti.hermiteFunctionLp ℂ n := by
  simp [ketUp_def]

@[simp]
theorem ketUp_apply_one (n : ℕ) : ketUp n 1 = 0 := by
  simp [ketUp_def]

@[simp]
theorem ketDown_apply_zero (n : ℕ) : ketDown n 0 = 0 := by
  simp [ketDown_def]

@[simp]
theorem ketDown_apply_one (n : ℕ) : ketDown n 1 = TauCeti.hermiteFunctionLp ℂ n := by
  simp [ketDown_def]

/-- Schwartz representative $|\uparrow, n\rangle \in
\mathrm{SpinBosonSchwartz}\;\mathrm{SpinHalf}$. -/
noncomputable def ketUpSchwartz (n : ℕ) : SpinBosonSchwartz SpinHalf :=
  spinUp ⊗ₜ[ℂ] hermiteSchwartzComplex n

/-- Schwartz representative $|\downarrow, n\rangle \in
\mathrm{SpinBosonSchwartz}\;\mathrm{SpinHalf}$. -/
noncomputable def ketDownSchwartz (n : ℕ) : SpinBosonSchwartz SpinHalf :=
  spinDown ⊗ₜ[ℂ] hermiteSchwartzComplex n

theorem ketUpSchwartz_def (n : ℕ) :
    ketUpSchwartz n = spinUp ⊗ₜ[ℂ] hermiteSchwartzComplex n := by
  rfl

theorem ketDownSchwartz_def (n : ℕ) :
    ketDownSchwartz n = spinDown ⊗ₜ[ℂ] hermiteSchwartzComplex n := by
  rfl

/-- `ketUpSchwartz n` embeds to `ketUp n` in `SpinHalfBoson`. -/
@[simp]
theorem sbToSpinHalfBoson_ketUpSchwartz (n : ℕ) :
    sbToSpinHalfBoson (ketUpSchwartz n) = ketUp n := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [ketUpSchwartz_def]

/-- `ketDownSchwartz n` embeds to `ketDown n` in `SpinHalfBoson`. -/
@[simp]
theorem sbToSpinHalfBoson_ketDownSchwartz (n : ℕ) :
    sbToSpinHalfBoson (ketDownSchwartz n) = ketDown n := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [ketDownSchwartz_def]

/-- `spinHalfTensorEquiv` sends `spinUp ⊗ₜ ψ_n` to `ketUp n`. -/
@[simp]
theorem spinHalfTensorEquiv_spinUp_hermite (n : ℕ) :
    spinHalfTensorEquiv (spinUp ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n) = ketUp n := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

/-- `spinHalfTensorEquiv` sends `spinDown ⊗ₜ ψ_n` to `ketDown n`. -/
@[simp]
theorem spinHalfTensorEquiv_spinDown_hermite (n : ℕ) :
    spinHalfTensorEquiv (spinDown ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n) = ketDown n := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

/-- Inner product $\langle \uparrow, m \mid \uparrow, n \rangle = \delta_{mn}$. -/
@[simp]
theorem inner_ketUp_ketUp (m n : ℕ) :
    ⟪ketUp m, ketUp n⟫_ℂ = if m = n then 1 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [TauCeti.inner_hermiteFunctionLp]

/-- Inner product $\langle \downarrow, m \mid \downarrow, n \rangle = \delta_{mn}$. -/
@[simp]
theorem inner_ketDown_ketDown (m n : ℕ) :
    ⟪ketDown m, ketDown n⟫_ℂ = if m = n then 1 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [TauCeti.inner_hermiteFunctionLp]

/-- Inner product $\langle \uparrow, m \mid \downarrow, n \rangle = 0$. -/
@[simp]
theorem inner_ketUp_ketDown (m n : ℕ) : ⟪ketUp m, ketDown n⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Inner product $\langle \downarrow, m \mid \uparrow, n \rangle = 0$. -/
@[simp]
theorem inner_ketDown_ketUp (m n : ℕ) : ⟪ketDown m, ketUp n⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Unit norm `‖ketUp n‖ = 1`. -/
@[simp]
theorem norm_ketUp (n : ℕ) : ‖ketUp n‖ = 1 := by
  simp [ketUp_def]

/-- Unit norm `‖ketDown n‖ = 1`. -/
@[simp]
theorem norm_ketDown (n : ℕ) : ‖ketDown n‖ = 1 := by
  simp [ketDown_def]

/-- Coordinate projection $\langle \uparrow, n \mid \varphi \rangle = \langle \psi_n, \varphi_0
\rangle$. -/
theorem inner_ketUp_left (n : ℕ) (φ : SpinHalfBoson) :
    ⟪ketUp n, φ⟫_ℂ = ⟪TauCeti.hermiteFunctionLp ℂ n, φ 0⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Coordinate projection $\langle \downarrow, n \mid \varphi \rangle = \langle \psi_n, \varphi_1
\rangle$. -/
theorem inner_ketDown_left (n : ℕ) (φ : SpinHalfBoson) :
    ⟪ketDown n, φ⟫_ℂ = ⟪TauCeti.hermiteFunctionLp ℂ n, φ 1⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- Orthonormality of the spin-boson Fock basis `Fin 2 × ℕ → SpinHalfBoson`. -/
theorem spinHalfBoson_orthonormal :
    Orthonormal ℂ
      (fun p : Fin 2 × ℕ ↦
        (PiLp.single 2 p.1 (TauCeti.hermiteFunctionLp ℂ p.2) : SpinHalfBoson)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i₁, n₁⟩ ⟨i₂, n₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> simp [← ketUp_def, ← ketDown_def]

/-- Complete orthonormal Hilbert basis `(i, n) ↦ |i, n⟩` of `SpinHalfBoson`. -/
noncomputable def spinHalfBosonBasis : HilbertBasis (Fin 2 × ℕ) ℂ SpinHalfBoson :=
  HilbertBasis.mkOfOrthogonalEqBot spinHalfBoson_orthonormal <| by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    rw [Submodule.mem_orthogonal] at hφ
    apply PiLp.ext
    intro i
    change φ i = 0
    apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
    rw [map_zero]
    ext n
    simp only [TauCeti.hermiteHilbertBasis_repr_apply, lp.coeFn_zero, Pi.zero_apply]
    have h0 := hφ _ (Submodule.subset_span ⟨(i, n), rfl⟩)
    dsimp only at h0
    have hinner :
        ⟪(PiLp.single 2 i (TauCeti.hermiteFunctionLp ℂ n) : SpinHalfBoson), φ⟫_ℂ =
          ⟪TauCeti.hermiteFunctionLp ℂ n, φ i⟫_ℂ := by
      fin_cases i
      · exact inner_ketUp_left n φ
      · exact inner_ketDown_left n φ
    rw [← hinner, h0]

/-- Basis vector formula for `spinHalfBosonBasis`. -/
theorem spinHalfBosonBasis_apply (i : Fin 2) (n : ℕ) :
    spinHalfBosonBasis (i, n) =
      (PiLp.single 2 i (TauCeti.hermiteFunctionLp ℂ n) : SpinHalfBoson) :=
  congrArg (fun f : Fin 2 × ℕ → SpinHalfBoson ↦ f (i, n))
    (HilbertBasis.coe_mkOfOrthogonalEqBot spinHalfBoson_orthonormal _)

/-- Spin-up basis vector `spinHalfBosonBasis (0, n) = ketUp n`. -/
@[simp]
theorem spinHalfBosonBasis_zero (n : ℕ) : spinHalfBosonBasis (0, n) = ketUp n :=
  spinHalfBosonBasis_apply 0 n

/-- Spin-down basis vector `spinHalfBosonBasis (1, n) = ketDown n`. -/
@[simp]
theorem spinHalfBosonBasis_one (n : ℕ) : spinHalfBosonBasis (1, n) = ketDown n :=
  spinHalfBosonBasis_apply 1 n

end SpinBoson

end Papers.arxiv_2605_20019
