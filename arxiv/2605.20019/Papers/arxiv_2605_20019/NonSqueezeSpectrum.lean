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

public import Papers.arxiv_2605_20019.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Non-Squeezing Regime, Instantaneous Spectrum, and Dressed Eigenstates

Formalization of the non-squeezing spin-boson Hamiltonian `h_0`, its conserved charge
`Q = N - S_0`, the two-dimensional invariant Fock sectors for spin-$1/2$, the closed-form
instantaneous eigenvalues and dressed eigenstates, and the self-adjoint Hilbert-space realization
under standard Lean axioms, together with the off-diagonal transposition disproof for
`h_0^{(n)}(t)`.
-/

public section

namespace Papers.arxiv_2605_20019

open MeasureTheory
open scoped InnerProductSpace Matrix

/-! ## 1. Conserved Charge and Non-Squeezing Hamiltonian -/

section GeneralNonSqueeze
variable {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

/-- The conserved charge operator `Q = N - S_0` on `SpinBosonSchwartz Hs`. -/
noncomputable def chargeOp (R : Su2SpinOp Hs) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  sbOp (.id ℂ Hs) bosonNumberSchwartz - sbOp R.s0 (.id ℂ BosonSchwartz)
theorem chargeOp_def (R : Su2SpinOp Hs) :
    chargeOp R = sbOp (.id ℂ Hs) bosonNumberSchwartz - sbOp R.s0 (.id ℂ BosonSchwartz) := by rfl
@[simp] theorem chargeOp_tmul (R : Su2SpinOp Hs) (s : Hs) (f : BosonSchwartz) :
    chargeOp R (s ⊗ₜ[ℂ] f) = s ⊗ₜ[ℂ] bosonNumberSchwartz f - R.s0 s ⊗ₜ[ℂ] f := by
  rw [chargeOp_def, LinearMap.sub_apply, sbOp_tmul, sbOp_tmul,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

/-- The non-squeezing Hamiltonian `h_0 = A_f S_0 + A_b N + g S_+ b† + g^* S_- b`. -/
noncomputable def nonSqueezeHam (R : Su2SpinOp Hs) (af ab : ℝ) (g : ℂ) :
    SpinBosonSchwartz Hs →ₗ[ℂ] SpinBosonSchwartz Hs :=
  (af : ℂ) • sbOp R.s0 (.id ℂ BosonSchwartz) +
    (ab : ℂ) • sbOp (.id ℂ Hs) bosonNumberSchwartz +
    g • sbOp R.sp bosonCreateOp + (star g) • sbOp R.sm bosonAnnihilOp
theorem nonSqueezeHam_def (R : Su2SpinOp Hs) (af ab : ℝ) (g : ℂ) :
    nonSqueezeHam R af ab g = (af : ℂ) • sbOp R.s0 (.id ℂ BosonSchwartz) +
      (ab : ℂ) • sbOp (.id ℂ Hs) bosonNumberSchwartz +
      g • sbOp R.sp bosonCreateOp + (star g) • sbOp R.sm bosonAnnihilOp := by rfl
@[simp] theorem nonSqueezeHam_tmul (R : Su2SpinOp Hs) (af ab : ℝ) (g : ℂ) (s : Hs)
    (f : BosonSchwartz) :
    nonSqueezeHam R af ab g (s ⊗ₜ[ℂ] f) =
      (af : ℂ) • (R.s0 s ⊗ₜ[ℂ] f) + (ab : ℂ) • (s ⊗ₜ[ℂ] bosonNumberSchwartz f) +
        g • (R.sp s ⊗ₜ[ℂ] bosonCreateOp f) + (star g) • (R.sm s ⊗ₜ[ℂ] bosonAnnihilOp f) := by
  rw [nonSqueezeHam_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, sbOp_tmul, ContinuousLinearMap.id_apply]

/-- Conservation of `Q = N - S_0`: `[Q, h_0] = 0` on `SpinBosonSchwartz Hs`. -/
theorem chargeOp_comp_nonSqueezeHam (R : Su2SpinOp Hs) (af ab : ℝ) (g : ℂ) :
    (chargeOp R).comp (nonSqueezeHam R af ab g) =
      (nonSqueezeHam R af ab g).comp (chargeOp R) := by
  apply TensorProduct.ext'; intro s f
  have hNc : bosonNumberSchwartz (bosonCreateOp f) =
      bosonCreateOp (bosonNumberSchwartz f) + bosonCreateOp f :=
    sub_eq_iff_eq_add'.mp (DFunLike.congr_fun bosonNumberSchwartz_comm_bosonCreateOp f)
  have hNa : bosonNumberSchwartz (bosonAnnihilOp f) =
      bosonAnnihilOp (bosonNumberSchwartz f) - bosonAnnihilOp f :=
    (sub_eq_iff_eq_add'.mp (DFunLike.congr_fun bosonNumberSchwartz_comm_bosonAnnihilOp f)).trans
      (sub_eq_add_neg _ _).symm
  simp only [LinearMap.comp_apply, chargeOp_tmul, nonSqueezeHam_tmul, map_add, map_sub,
    map_smul, hNc, hNa, R.s0_sp_apply s, R.s0_sm_apply s, TensorProduct.tmul_add,
    TensorProduct.tmul_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul]; module

/-- Formal symmetry of `nonSqueezeHam R af ab g` under `sbToL2`. -/
theorem inner_sbToL2_nonSqueezeHam [CompleteSpace Hs] (R : Su2SpinOp Hs) (af ab : ℝ) (g : ℂ)
    (x y : SpinBosonSchwartz Hs) :
    ⟪sbToL2 x, sbToL2 (nonSqueezeHam R af ab g y)⟫_ℂ =
      ⟪sbToL2 (nonSqueezeHam R af ab g x), sbToL2 y⟫_ℂ := by
  have hs0 := inner_sbToL2_sbOp R.s0 (.id ℂ _) (.id ℂ _) (fun _ _ ↦ rfl) x y
  have hN := inner_sbToL2_sbOp (.id ℂ Hs) bosonNumberSchwartz bosonNumberSchwartz
    inner_toLp_bosonNumberSchwartz x y
  have hsp := inner_sbToL2_sbOp R.sp bosonAnnihilOp bosonCreateOp
    inner_toLp_bosonCreateOp_eq_annihilOp x y
  have hsm := inner_sbToL2_sbOp R.sm bosonCreateOp bosonAnnihilOp
    inner_toLp_bosonAnnihilOp_eq_createOp x y
  simp only [R.s0_adjoint, ContinuousLinearMap.adjoint_id, R.sp_adjoint, R.sm_adjoint]
    at hs0 hN hsp hsm
  rw [nonSqueezeHam_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, hs0, hN, hsp, hsm, Complex.conj_ofReal]
  rw [show starRingEnd ℂ (star g) = g from star_star g, show starRingEnd ℂ g = star g from rfl]
  ring

end GeneralNonSqueeze

/-- Spin-$1/2$ specialization of the conserved charge `Q = N - S_0`. -/
noncomputable def chargeHalf : SpinBosonSchwartz SpinHalf →ₗ[ℂ] SpinBosonSchwartz SpinHalf :=
  chargeOp spinHalfSu2
theorem chargeHalf_def : chargeHalf = chargeOp spinHalfSu2 := by rfl
theorem chargeHalf_apply (x : SpinBosonSchwartz SpinHalf) :
    chargeHalf x = chargeOp spinHalfSu2 x := by rfl

/-- Spin-$1/2$ specialization of the non-squeezing Hamiltonian `h_0`. -/
noncomputable def nonSqueezeHamHalf (af ab : ℝ) (g : ℂ) :
    SpinBosonSchwartz SpinHalf →ₗ[ℂ] SpinBosonSchwartz SpinHalf :=
  nonSqueezeHam spinHalfSu2 af ab g
theorem nonSqueezeHamHalf_def (af ab : ℝ) (g : ℂ) :
    nonSqueezeHamHalf af ab g = nonSqueezeHam spinHalfSu2 af ab g := by rfl
theorem nonSqueezeHamHalf_apply (af ab : ℝ) (g : ℂ) (x : SpinBosonSchwartz SpinHalf) :
    nonSqueezeHamHalf af ab g x = nonSqueezeHam spinHalfSu2 af ab g x := by rfl

/-- Formal symmetry of `nonSqueezeHamHalf` inside `SpinHalfBoson`. -/
theorem inner_sbToSpinHalfBoson_nonSqueezeHamHalf (af ab : ℝ) (g : ℂ)
    (x y : SpinBosonSchwartz SpinHalf) :
    ⟪sbToSpinHalfBoson x, sbToSpinHalfBoson (nonSqueezeHamHalf af ab g y)⟫_ℂ =
      ⟪sbToSpinHalfBoson (nonSqueezeHamHalf af ab g x), sbToSpinHalfBoson y⟫_ℂ := by
  rw [inner_sbToSpinHalfBoson, inner_sbToSpinHalfBoson, nonSqueezeHamHalf_apply]
  exact inner_sbToL2_nonSqueezeHam spinHalfSu2 af ab g x y

/-! ## 2. Spin-1/2 Fock Sector Decomposition and Matrix Representation -/

/-- `|↑, 0⟩` is an eigenstate of `Q` with eigenvalue `-1/2`. -/
theorem chargeHalf_ketUpSchwartz_zero :
    chargeHalf (ketUpSchwartz 0) = (-1 / 2 : ℂ) • ketUpSchwartz 0 := by
  rw [chargeHalf_apply, ketUpSchwartz_def, chargeOp_tmul, spinHalfSu2_s0, spinHalfS0_spinUp,
    bosonNumberSchwartz_hermiteSchwartzComplex, Nat.cast_zero, zero_smul, TensorProduct.tmul_zero,
    ← TensorProduct.smul_tmul', zero_sub, ← neg_smul]; congr 1; norm_num

/-- `|↓, n⟩` is an eigenstate of `Q` with eigenvalue `n + 1/2`. -/
theorem chargeHalf_ketDownSchwartz (n : ℕ) :
    chargeHalf (ketDownSchwartz n) = ((n : ℂ) + 1 / 2) • ketDownSchwartz n := by
  rw [chargeHalf_apply, ketDownSchwartz_def, chargeOp_tmul, spinHalfSu2_s0, spinHalfS0_spinDown,
    bosonNumberSchwartz_hermiteSchwartzComplex, TensorProduct.tmul_smul, TensorProduct.neg_tmul,
    ← TensorProduct.smul_tmul', sub_neg_eq_add, ← add_smul]; congr 1; norm_num

/-- `|↑, n + 1⟩` is an eigenstate of `Q` with eigenvalue `n + 1/2`. -/
theorem chargeHalf_ketUpSchwartz_succ (n : ℕ) :
    chargeHalf (ketUpSchwartz (n + 1)) = ((n : ℂ) + 1 / 2) • ketUpSchwartz (n + 1) := by
  rw [chargeHalf_apply, ketUpSchwartz_def, chargeOp_tmul, spinHalfSu2_s0, spinHalfS0_spinUp,
    bosonNumberSchwartz_hermiteSchwartzComplex, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', ← sub_smul]; congr 1; push_cast; ring

/-- Action of `h_0` on `|↑, 0⟩`: `h_0 |↑, 0⟩ = (A_f / 2) |↑, 0⟩`. -/
theorem nonSqueezeHamHalf_ketUpSchwartz_zero (af ab : ℝ) (g : ℂ) :
    nonSqueezeHamHalf af ab g (ketUpSchwartz 0) = ((af : ℂ) / 2) • ketUpSchwartz 0 := by
  rw [nonSqueezeHamHalf_apply, ketUpSchwartz_def, nonSqueezeHam_tmul, spinHalfSu2_s0,
    spinHalfSu2_sp, spinHalfSu2_sm, spinHalfS0_spinUp, spinHalfSp_spinUp, spinHalfSm_spinUp,
    bosonNumberSchwartz_hermiteSchwartzComplex, bosonAnnihilOp_hermiteSchwartzComplex]
  simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, smul_zero, add_zero,
    ← TensorProduct.smul_tmul', smul_smul]; congr 1

/-- Action of `h_0` on `|↓, n⟩` inside the `n`-th invariant sector. -/
theorem nonSqueezeHamHalf_ketDownSchwartz (af ab : ℝ) (g : ℂ) (n : ℕ) :
    nonSqueezeHamHalf af ab g (ketDownSchwartz n) =
      ((ab : ℂ) * (n : ℂ) - (af : ℂ) / 2) • ketDownSchwartz n +
        (g * (Real.sqrt ((n : ℝ) + 1) : ℂ)) • ketUpSchwartz (n + 1) := by
  rw [nonSqueezeHamHalf_apply, ketDownSchwartz_def, ketUpSchwartz_def, nonSqueezeHam_tmul,
    spinHalfSu2_s0, spinHalfSu2_sp, spinHalfSu2_sm, spinHalfS0_spinDown, spinHalfSp_spinDown,
    spinHalfSm_spinDown, bosonNumberSchwartz_hermiteSchwartzComplex,
    bosonCreateOp_hermiteSchwartzComplex]
  simp only [TensorProduct.neg_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    TensorProduct.zero_tmul, smul_zero, add_zero, smul_neg, smul_smul]; module

/-- Action of `h_0` on `|↑, n + 1⟩` inside the `n`-th invariant sector. -/
theorem nonSqueezeHamHalf_ketUpSchwartz_succ (af ab : ℝ) (g : ℂ) (n : ℕ) :
    nonSqueezeHamHalf af ab g (ketUpSchwartz (n + 1)) =
      (star g * (Real.sqrt ((n : ℝ) + 1) : ℂ)) • ketDownSchwartz n +
        ((ab : ℂ) * ((n : ℂ) + 1) + (af : ℂ) / 2) • ketUpSchwartz (n + 1) := by
  rw [nonSqueezeHamHalf_apply, ketUpSchwartz_def, ketDownSchwartz_def, nonSqueezeHam_tmul,
    spinHalfSu2_s0, spinHalfSu2_sp, spinHalfSu2_sm, spinHalfS0_spinUp, spinHalfSp_spinUp,
    spinHalfSm_spinUp, bosonNumberSchwartz_hermiteSchwartzComplex,
    bosonAnnihilOp_hermiteSchwartzComplex]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, TensorProduct.zero_tmul,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_zero, add_zero, smul_smul]; module

/-- The $2 \times 2$ block matrix of `h_0` on `span {|↓, n⟩, |↑, n + 1⟩}` with `(0, 1)` entry
`g^* √(n + 1)` and `(1, 0)` entry `g √(n + 1)`. -/
noncomputable def sectorMatrix (n : ℕ) (af ab : ℝ) (g : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(ab * n - af / 2 : ℂ), star g * (Real.sqrt ((n : ℝ) + 1) : ℂ)],
    ![g * (Real.sqrt ((n : ℝ) + 1) : ℂ), (ab * (n + 1) + af / 2 : ℂ)]]
theorem sectorMatrix_def (n : ℕ) (af ab : ℝ) (g : ℂ) : sectorMatrix n af ab g = Matrix.of
    ![![(ab * n - af / 2 : ℂ), star g * (Real.sqrt ((n : ℝ) + 1) : ℂ)],
      ![g * (Real.sqrt ((n : ℝ) + 1) : ℂ), (ab * (n + 1) + af / 2 : ℂ)]] := by rfl
@[simp] theorem sectorMatrix_zero_zero (n : ℕ) (af ab : ℝ) (g : ℂ) :
    sectorMatrix n af ab g 0 0 = (ab : ℂ) * (n : ℂ) - (af : ℂ) / 2 := by rfl
@[simp] theorem sectorMatrix_zero_one (n : ℕ) (af ab : ℝ) (g : ℂ) :
    sectorMatrix n af ab g 0 1 = star g * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by rfl
@[simp] theorem sectorMatrix_one_zero (n : ℕ) (af ab : ℝ) (g : ℂ) :
    sectorMatrix n af ab g 1 0 = g * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by rfl
@[simp] theorem sectorMatrix_one_one (n : ℕ) (af ab : ℝ) (g : ℂ) :
    sectorMatrix n af ab g 1 1 = (ab : ℂ) * ((n : ℂ) + 1) + (af : ℂ) / 2 := by rfl

/-- Matrix-element identity `sectorMatrix n af ab g i j = ⟨e_i | h_0 | e_j⟩`. -/
theorem sectorMatrix_eq_inner (n : ℕ) (af ab : ℝ) (g : ℂ) (i j : Fin 2) :
    sectorMatrix n af ab g i j =
      ⟪sbToSpinHalfBoson (if i = 0 then ketDownSchwartz n else ketUpSchwartz (n + 1)),
        sbToSpinHalfBoson (nonSqueezeHamHalf af ab g
          (if j = 0 then ketDownSchwartz n else ketUpSchwartz (n + 1)))⟫_ℂ := by
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp [nonSqueezeHamHalf_ketDownSchwartz,
    nonSqueezeHamHalf_ketUpSchwartz_succ, inner_add_right, inner_smul_right]

/-- The block matrix `sectorMatrix n af ab g` is Hermitian. -/
theorem sectorMatrix_isHermitian (n : ℕ) (af ab : ℝ) (g : ℂ) :
    (sectorMatrix n af ab g).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]

/-- The literal $2 \times 2$ block matrix in the source paper, which swaps the off-diagonal
entries `g √(n + 1)` and `g^* √(n + 1)`. -/
noncomputable def paperLiteralSectorMatrix (n : ℕ) (af ab : ℝ) (g : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(ab * n - af / 2 : ℂ), g * (Real.sqrt ((n : ℝ) + 1) : ℂ)],
    ![star g * (Real.sqrt ((n : ℝ) + 1) : ℂ), (ab * (n + 1) + af / 2 : ℂ)]]
theorem paperLiteralSectorMatrix_def (n : ℕ) (af ab : ℝ) (g : ℂ) :
    paperLiteralSectorMatrix n af ab g = Matrix.of
      ![![(ab * n - af / 2 : ℂ), g * (Real.sqrt ((n : ℝ) + 1) : ℂ)],
        ![star g * (Real.sqrt ((n : ℝ) + 1) : ℂ), (ab * (n + 1) + af / 2 : ℂ)]] := by rfl
@[simp] theorem paperLiteralSectorMatrix_zero_one (n : ℕ) (af ab : ℝ) (g : ℂ) :
    paperLiteralSectorMatrix n af ab g 0 1 = g * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by rfl

/-- Gauge-sign/transposition disproof (`MovingBoundRev.tex:643-649`): the `(0, 1)` entry of
`paperLiteralSectorMatrix` disagrees with the true matrix element `⟨↓, 0 | h_0 | ↑, 1⟩` at
`n = 0, af = 0, ab = 1, g = i`. -/
theorem sectorMatrix_swap_false :
    ⟪ketDown 0, sbToSpinHalfBoson (nonSqueezeHamHalf 0 1 Complex.I (ketUpSchwartz 1))⟫_ℂ ≠
      paperLiteralSectorMatrix 0 0 1 Complex.I 0 1 := by
  rw [nonSqueezeHamHalf_ketUpSchwartz_succ]
  simp only [map_add, map_smul, sbToSpinHalfBoson_ketDownSchwartz,
    sbToSpinHalfBoson_ketUpSchwartz, inner_add_right, inner_smul_right, inner_ketDown_ketDown,
    ↓reduceIte, inner_ketDown_ketUp, mul_one, mul_zero, add_zero, Nat.cast_zero, zero_add,
    Real.sqrt_one, Complex.ofReal_one, Complex.star_def, Complex.conj_I,
    paperLiteralSectorMatrix_zero_one]
  exact fun h ↦ by have him := congrArg Complex.im h; norm_num at him

/-! ## 3. Instantaneous Spectrum, Mixing Angle, and Phase Factor -/

/-- The spectral splitting gap `Ω_n = √((A_b + A_f)^2 + 4 |g|^2 (n + 1))`. -/
noncomputable def omegaGap (n : ℕ) (af ab : ℝ) (g : ℂ) : ℝ :=
  Real.sqrt ((ab + af) ^ 2 + 4 * ‖g‖ ^ 2 * ((n : ℝ) + 1))
theorem omegaGap_def (n : ℕ) (af ab : ℝ) (g : ℂ) :
    omegaGap n af ab g = Real.sqrt ((ab + af) ^ 2 + 4 * ‖g‖ ^ 2 * ((n : ℝ) + 1)) := by rfl
theorem omegaGap_nonneg (n : ℕ) (af ab : ℝ) (g : ℂ) : 0 ≤ omegaGap n af ab g :=
  Real.sqrt_nonneg _
theorem omegaGap_sq (n : ℕ) (af ab : ℝ) (g : ℂ) :
    omegaGap n af ab g ^ 2 = (ab + af) ^ 2 + 4 * ‖g‖ ^ 2 * ((n : ℝ) + 1) := by
  rw [omegaGap_def]; exact Real.sq_sqrt (by positivity)

/-- Characterization of nonvanishing spectral gap `Ω_n ≠ 0 ↔ A_b + A_f ≠ 0 ∨ g ≠ 0`. -/
theorem omegaGap_ne_zero_iff (n : ℕ) (af ab : ℝ) (g : ℂ) :
    omegaGap n af ab g ≠ 0 ↔ ab + af ≠ 0 ∨ g ≠ 0 := by
  rw [omegaGap_def, ne_eq, Real.sqrt_eq_zero (by positivity)]
  have hn : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
  refine ⟨fun h ↦ by by_contra hc; push Not at hc; exact h (by simp [hc.1, hc.2]), ?_⟩
  rintro (hab | hg) heq
  · exact hab (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ab + af), sq_nonneg ‖g‖]))
  · exact hg (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (show ‖g‖ ^ 2 *
      (4 * ((n : ℝ) + 1)) = 0 by nlinarith [sq_nonneg (ab + af), sq_nonneg ‖g‖])).resolve_right
      hn.ne')))

/-- Instantaneous energy levels `E_n^σ` (`σ = true` for `+`, `σ = false` for `-`). -/
noncomputable def instEnergy (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) : ℝ :=
  ab * ((n : ℝ) + 1 / 2) + (if σ then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) * omegaGap n af ab g
theorem instEnergy_def (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    instEnergy n σ af ab g = ab * ((n : ℝ) + 1 / 2) +
      (if σ then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) * omegaGap n af ab g := by rfl
@[simp] theorem instEnergy_true (n : ℕ) (af ab : ℝ) (g : ℂ) :
    instEnergy n true af ab g =
      ab * ((n : ℝ) + 1 / 2) + (1 / 2 : ℝ) * omegaGap n af ab g := by rfl
@[simp] theorem instEnergy_false (n : ℕ) (af ab : ℝ) (g : ℂ) :
    instEnergy n false af ab g = ab * ((n : ℝ) + 1 / 2) - (1 / 2 : ℝ) * omegaGap n af ab g := by
  rw [instEnergy_def]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- Isolated vacuum energy level `E_vac = A_f / 2` corresponding to `|↑, 0⟩`. -/
noncomputable def vacEnergy (af : ℝ) : ℝ := af / 2
theorem vacEnergy_def : vacEnergy = fun af : ℝ ↦ af / 2 := by rfl
@[simp] theorem vacEnergy_apply (af : ℝ) : vacEnergy af = af / 2 := by rfl

/-- Mixing angle `θ_n = (1 / 2) arccos(-(A_b + A_f) / Ω_n)`. -/
noncomputable def mixingAngle (n : ℕ) (af ab : ℝ) (g : ℂ) : ℝ :=
  (1 / 2 : ℝ) * Real.arccos (-(ab + af) / omegaGap n af ab g)
theorem mixingAngle_def (n : ℕ) (af ab : ℝ) (g : ℂ) : mixingAngle n af ab g =
    (1 / 2 : ℝ) * Real.arccos (-(ab + af) / omegaGap n af ab g) := by rfl

/-- Unit-modulus coupling phase factor `g / |g|` (defaulting to `1` when `g = 0`). -/
noncomputable def phaseFactor (g : ℂ) : ℂ := if g = 0 then 1 else g / (‖g‖ : ℂ)
theorem phaseFactor_def (g : ℂ) : phaseFactor g = if g = 0 then 1 else g / (‖g‖ : ℂ) := by rfl
@[simp] theorem phaseFactor_zero : phaseFactor 0 = 1 := by
  rw [phaseFactor_def, ite_eq_left_iff]; exact fun h ↦ absurd rfl h
theorem phaseFactor_of_ne_zero {g : ℂ} (hg : g ≠ 0) : phaseFactor g = g / (‖g‖ : ℂ) := by
  rw [phaseFactor_def, ite_eq_right_iff]; exact fun h ↦ absurd h hg
@[simp] theorem norm_phaseFactor (g : ℂ) : ‖phaseFactor g‖ = 1 := by
  by_cases hg : g = 0 <;> simp [hg, phaseFactor_of_ne_zero]
@[simp] theorem phaseFactor_mul_star (g : ℂ) :
    phaseFactor g * starRingEnd ℂ (phaseFactor g) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phaseFactor]; norm_num
@[simp] theorem star_phaseFactor_mul (g : ℂ) :
    starRingEnd ℂ (phaseFactor g) * phaseFactor g = 1 := by rw [mul_comm, phaseFactor_mul_star]
@[simp] theorem norm_mul_phaseFactor (g : ℂ) : (‖g‖ : ℂ) * phaseFactor g = g := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [phaseFactor_of_ne_zero hg,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg))]
@[simp] theorem phaseFactor_mul_conj (g : ℂ) : phaseFactor g * starRingEnd ℂ g = (‖g‖ : ℂ) := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [phaseFactor_of_ne_zero hg, div_mul_eq_mul_div, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg))]

/-- For `g = r * exp(i φ)` with `r > 0`, `phaseFactor g = exp(i φ)`. -/
theorem phaseFactor_polar {r φ : ℝ} (hr : 0 < r) :
    phaseFactor ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = r := by
    rw [norm_mul, mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [phaseFactor_of_ne_zero (by rw [← norm_ne_zero_iff, hnorm]; exact hr.ne'), hnorm,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

private lemma neg_add_div_omegaGap_mem_Icc (n : ℕ) (af ab : ℝ) (g : ℂ) :
    -(ab + af) / omegaGap n af ab g ∈ Set.Icc (-1 : ℝ) 1 := by
  have hle : |-(ab + af)| ≤ omegaGap n af ab g := by
    rw [abs_neg, ← Real.sqrt_sq_eq_abs, omegaGap_def]
    exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4 * ‖g‖ ^ 2 * ((n : ℝ) + 1) by positivity])
  rcases eq_or_lt_of_le (omegaGap_nonneg n af ab g) with h0 | hpos
  · simp [← h0]
  · rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hpos]; exact (div_le_one hpos).mpr hle

private lemma omegaGap_pos_and_abs_lt (n : ℕ) (af ab : ℝ) {g : ℂ} (hg : g ≠ 0) :
    0 < omegaGap n af ab g ∧ |ab + af| < omegaGap n af ab g := by
  have hΩ : 0 < omegaGap n af ab g := lt_of_le_of_ne (omegaGap_nonneg n af ab g)
    ((omegaGap_ne_zero_iff n af ab g).mpr (.inr hg)).symm
  refine ⟨hΩ, ?_⟩
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hΩ.le]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [omegaGap_sq]; have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr hg
  nlinarith [sq_nonneg ‖g‖, show (0 : ℝ) < (n : ℝ) + 1 by positivity]

theorem mixingAngle_nonneg (n : ℕ) (af ab : ℝ) (g : ℂ) : 0 ≤ mixingAngle n af ab g :=
  mul_nonneg (by positivity) (Real.arccos_nonneg _)
theorem mixingAngle_le_pi_div_two (n : ℕ) (af ab : ℝ) (g : ℂ) :
    mixingAngle n af ab g ≤ Real.pi / 2 := by
  rw [mixingAngle_def]; linarith [Real.arccos_le_pi (-(ab + af) / omegaGap n af ab g)]
theorem mixingAngle_pos_of_ne_zero (n : ℕ) (af ab : ℝ) {g : ℂ} (hg : g ≠ 0) :
    0 < mixingAngle n af ab g := by
  obtain ⟨hΩ, hlt⟩ := omegaGap_pos_and_abs_lt n af ab hg; have := abs_lt.mp hlt
  exact mul_pos (by positivity) (Real.arccos_pos.mpr ((div_lt_one hΩ).mpr (by linarith)))
theorem mixingAngle_lt_pi_div_two_of_ne_zero (n : ℕ) (af ab : ℝ) {g : ℂ} (hg : g ≠ 0) :
    mixingAngle n af ab g < Real.pi / 2 := by
  obtain ⟨hΩ, hlt⟩ := omegaGap_pos_and_abs_lt n af ab hg; have := abs_lt.mp hlt
  have hgt : -1 < -(ab + af) / omegaGap n af ab g := by rw [lt_div_iff₀ hΩ]; linarith
  rw [mixingAngle_def]
  linarith [lt_of_le_of_ne (Real.arccos_le_pi (-(ab + af) / omegaGap n af ab g))
    (by rw [ne_eq, Real.arccos_eq_pi]; linarith)]

/-- Double-angle cosine identity `cos(2 θ_n) = -(A_b + A_f) / Ω_n` whenever `Ω_n ≠ 0`. -/
theorem cos_two_mul_mixingAngle (n : ℕ) (af ab : ℝ) (g : ℂ) (_hΩ : omegaGap n af ab g ≠ 0) :
    Real.cos (2 * mixingAngle n af ab g) = -(ab + af) / omegaGap n af ab g := by
  have hmem := neg_add_div_omegaGap_mem_Icc n af ab g
  rw [mixingAngle_def, show 2 * ((1 / 2 : ℝ) * Real.arccos _) = Real.arccos _ by ring]
  exact Real.cos_arccos hmem.1 hmem.2

/-- Double-angle sine identity `sin(2 θ_n) = 2 |g| √(n + 1) / Ω_n` whenever `Ω_n ≠ 0`. -/
theorem sin_two_mul_mixingAngle (n : ℕ) (af ab : ℝ) (g : ℂ) (hΩ : omegaGap n af ab g ≠ 0) :
    Real.sin (2 * mixingAngle n af ab g) =
      2 * ‖g‖ * Real.sqrt ((n : ℝ) + 1) / omegaGap n af ab g := by
  rw [mixingAngle_def, show 2 * ((1 / 2 : ℝ) * Real.arccos _) = Real.arccos _ by ring,
    Real.sin_arccos]
  have h1 : 1 - (-(ab + af) / omegaGap n af ab g) ^ 2 =
      (2 * ‖g‖ * Real.sqrt ((n : ℝ) + 1) / omegaGap n af ab g) ^ 2 := by
    have hsq := omegaGap_sq n af ab g
    have hrt : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    field_simp [hΩ]; nlinarith [hsq, hrt]
  rw [h1, Real.sqrt_sq (div_nonneg (by positivity) (omegaGap_nonneg n af ab g))]

/-- Double-angle tangent identity `tan(2 θ_n) = -2 |g| √(n + 1) / (A_b + A_f)`. -/
theorem tan_two_mul_mixingAngle (n : ℕ) (af ab : ℝ) (g : ℂ) (hab : ab + af ≠ 0) :
    Real.tan (2 * mixingAngle n af ab g) =
      -(2 * ‖g‖ * Real.sqrt ((n : ℝ) + 1)) / (ab + af) := by
  have hΩ : omegaGap n af ab g ≠ 0 := (omegaGap_ne_zero_iff n af ab g).mpr (.inl hab)
  rw [Real.tan_eq_sin_div_cos, sin_two_mul_mixingAngle n af ab g hΩ,
    cos_two_mul_mixingAngle n af ab g hΩ]; field_simp [hΩ, hab]

/-! ## 4. Dressed Eigenstates, Complete Hilbert Basis, and Self-Adjoint Hamiltonian -/

/-- Instantaneous dressed eigenstates `|ψ_n^±⟩` in the spin-$1/2$ Schwartz core. -/
noncomputable def dressedKetSchwartz (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    SpinBosonSchwartz SpinHalf :=
  let θ := mixingAngle n af ab g
  if σ then (Real.cos θ : ℂ) • ketDownSchwartz n +
      (phaseFactor g * (Real.sin θ : ℂ)) • ketUpSchwartz (n + 1)
  else (-(Real.sin θ : ℂ)) • ketDownSchwartz n +
      (phaseFactor g * (Real.cos θ : ℂ)) • ketUpSchwartz (n + 1)
theorem dressedKetSchwartz_def (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    dressedKetSchwartz n σ af ab g = let θ := mixingAngle n af ab g
      if σ then (Real.cos θ : ℂ) • ketDownSchwartz n +
          (phaseFactor g * (Real.sin θ : ℂ)) • ketUpSchwartz (n + 1)
      else (-(Real.sin θ : ℂ)) • ketDownSchwartz n +
          (phaseFactor g * (Real.cos θ : ℂ)) • ketUpSchwartz (n + 1) := by rfl
theorem dressedKetSchwartz_true (n : ℕ) (af ab : ℝ) (g : ℂ) :
    dressedKetSchwartz n true af ab g = (Real.cos (mixingAngle n af ab g) : ℂ) •
      ketDownSchwartz n + (phaseFactor g * (Real.sin (mixingAngle n af ab g) : ℂ)) •
      ketUpSchwartz (n + 1) := by rfl
theorem dressedKetSchwartz_false (n : ℕ) (af ab : ℝ) (g : ℂ) :
    dressedKetSchwartz n false af ab g = (-(Real.sin (mixingAngle n af ab g) : ℂ)) •
      ketDownSchwartz n + (phaseFactor g * (Real.cos (mixingAngle n af ab g) : ℂ)) •
      ketUpSchwartz (n + 1) := by rfl

/-- Instantaneous dressed eigenstates `|ψ_n^±⟩` in `SpinHalfBoson`. -/
noncomputable def dressedKet (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) : SpinHalfBoson :=
  sbToSpinHalfBoson (dressedKetSchwartz n σ af ab g)
theorem dressedKet_def (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    dressedKet n σ af ab g = sbToSpinHalfBoson (dressedKetSchwartz n σ af ab g) := by rfl
theorem dressedKet_true (n : ℕ) (af ab : ℝ) (g : ℂ) :
    dressedKet n true af ab g = (Real.cos (mixingAngle n af ab g) : ℂ) • ketDown n +
      (phaseFactor g * (Real.sin (mixingAngle n af ab g) : ℂ)) • ketUp (n + 1) := by
  rw [dressedKet_def, dressedKetSchwartz_true, map_add, map_smul, map_smul,
    sbToSpinHalfBoson_ketDownSchwartz, sbToSpinHalfBoson_ketUpSchwartz]
theorem dressedKet_false (n : ℕ) (af ab : ℝ) (g : ℂ) :
    dressedKet n false af ab g = (-(Real.sin (mixingAngle n af ab g) : ℂ)) • ketDown n +
      (phaseFactor g * (Real.cos (mixingAngle n af ab g) : ℂ)) • ketUp (n + 1) := by
  rw [dressedKet_def, dressedKetSchwartz_false, map_add, map_smul, map_smul,
    sbToSpinHalfBoson_ketDownSchwartz, sbToSpinHalfBoson_ketUpSchwartz]

private lemma cos_sq_add_sin_sq_complex (θ : ℝ) :
    (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq θ

private lemma dressedKetSchwartz_eq (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    dressedKetSchwartz n σ af ab g =
      (((if σ then Real.cos (mixingAngle n af ab g)
          else -Real.sin (mixingAngle n af ab g)) : ℝ) : ℂ) • ketDownSchwartz n +
        (phaseFactor g * (((if σ then Real.sin (mixingAngle n af ab g)
          else Real.cos (mixingAngle n af ab g)) : ℝ) : ℂ)) • ketUpSchwartz (n + 1) := by
  cases σ <;> simp [dressedKetSchwartz_false, dressedKetSchwartz_true]

private lemma dressed_real_eig (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    let c := Real.cos (mixingAngle n af ab g); let s := Real.sin (mixingAngle n af ab g)
    let r := Real.sqrt ((n : ℝ) + 1); let a := if σ then c else -s
    let b := if σ then s else c; let ev := instEnergy n σ af ab g
    a * (ab * n - af / 2) + b * (‖g‖ * r) = ev * a ∧
      a * (‖g‖ * r) + b * (ab * (n + 1) + af / 2) = ev * b := by
  set θ := mixingAngle n af ab g; set c := Real.cos θ; set s := Real.sin θ
  set Ω := omegaGap n af ab g; set r := Real.sqrt ((n : ℝ) + 1)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rcases eq_or_ne Ω 0 with hΩ0 | hΩ0
  · have h0 : ab + af = 0 ∧ g = 0 := by
      by_contra hc; rw [not_and_or] at hc; exact ((omegaGap_ne_zero_iff n af ab g).mpr hc) hΩ0
    cases σ <;> simp [instEnergy_def, eq_neg_of_add_eq_zero_right h0.1, h0.2, omegaGap_def] <;>
      constructor <;> ring
  · have hcos2 : c ^ 2 - s ^ 2 = -(ab + af) / Ω := by
      simpa [c, s, θ, Real.cos_two_mul'] using cos_two_mul_mixingAngle n af ab g hΩ0
    have hsin2 : 2 * s * c = 2 * ‖g‖ * r / Ω := by
      simpa [c, s, θ, Real.sin_two_mul] using sin_two_mul_mixingAngle n af ab g hΩ0
    have haf : af = -ab - Ω * (c ^ 2 - s ^ 2) := by
      have := congrArg (Ω * ·) hcos2; rw [mul_div_cancel₀ _ hΩ0] at this; linarith
    have hgr : ‖g‖ * r = Ω * (s * c) := by
      have := congrArg (Ω * ·) hsin2; rw [mul_div_cancel₀ _ hΩ0] at this; linarith
    have hT : instEnergy n true af ab g = ab * ((n : ℝ) + 1 / 2) + (1 / 2 : ℝ) * Ω := by rfl
    have hF : instEnergy n false af ab g =
        ab * ((n : ℝ) + 1 / 2) - (1 / 2 : ℝ) * Ω := instEnergy_false n af ab g
    cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte, hF]; rw [haf, hgr]
      exact ⟨by linear_combination (1 / 2 : ℝ) * Ω * s * hcs,
        by linear_combination -(1 / 2 : ℝ) * Ω * c * hcs⟩
    · simp only [↓reduceIte, hT]; rw [haf, hgr]
      exact ⟨by linear_combination (1 / 2 : ℝ) * Ω * c * hcs,
        by linear_combination (1 / 2 : ℝ) * Ω * s * hcs⟩

/-- Unconditional eigenvalue equation `h_0 |ψ_n^σ⟩ = E_n^σ |ψ_n^σ⟩` for all `af, ab, g`. -/
theorem nonSqueezeHamHalf_dressedKetSchwartz (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    nonSqueezeHamHalf af ab g (dressedKetSchwartz n σ af ab g) =
      (instEnergy n σ af ab g : ℂ) • dressedKetSchwartz n σ af ab g := by
  obtain ⟨hr1, hr2⟩ := dressed_real_eig n σ af ab g
  have hr1c := congrArg (fun x : ℝ ↦ (x : ℂ)) hr1
  have hr2c := congrArg (fun x : ℝ ↦ (x : ℂ)) hr2
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat] at hr1c hr2c
  have hgr_c : g * (Real.sqrt ((n : ℝ) + 1) : ℂ) =
      phaseFactor g * ((‖g‖ : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) := by
    conv_rhs => rw [mul_left_comm, ← mul_assoc, norm_mul_phaseFactor]
  have hgc : phaseFactor g * star g = (‖g‖ : ℂ) := phaseFactor_mul_conj g
  rw [dressedKetSchwartz_eq, map_add, map_smul, map_smul, nonSqueezeHamHalf_ketDownSchwartz,
    nonSqueezeHamHalf_ketUpSchwartz_succ, smul_add, smul_smul, smul_smul, smul_add, smul_smul,
    smul_smul, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
  congr 2
  · linear_combination hr1c + (((if σ then Real.sin (mixingAngle n af ab g)
        else Real.cos (mixingAngle n af ab g)) : ℝ) : ℂ) *
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * hgc
  · rw [hgr_c]; linear_combination phaseFactor g * hr2c

/-- Orthonormality of the complete dressed eigenbasis `{|↑, 0⟩} ∪ {|ψ_n^±⟩}`. -/
theorem dressedOrthonormal (af ab : ℝ) (g : ℂ) :
    Orthonormal ℂ (fun k : Option (ℕ × Bool) ↦
      match k with | none => ketUp 0 | some (n, σ) => dressedKet n σ af ab g) := by
  rw [orthonormal_iff_ite]; intro k₁ k₂
  rcases k₁ with _ | ⟨n₁, σ₁⟩ <;> rcases k₂ with _ | ⟨n₂, σ₂⟩
  · simp
  · cases σ₂ <;> simp [dressedKet_true, dressedKet_false, inner_add_right, inner_smul_right]
  · cases σ₁ <;> simp [dressedKet_true, dressedKet_false, inner_add_left, inner_smul_left]
  · by_cases hn : n₁ = n₂
    · subst hn; set θ := mixingAngle n₁ af ab g
      have hcs := cos_sq_add_sin_sq_complex θ; have hph := star_phaseFactor_mul g
      cases σ₁ <;> cases σ₂ <;> simp only [Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true,
        Bool.true_eq_false, and_false, ↓reduceIte, dressedKet_true, dressedKet_false,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_ketDown_ketDown,
        inner_ketDown_ketUp, inner_ketUp_ketDown, inner_ketUp_ketUp, map_neg, map_mul,
        Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
      · linear_combination hcs + (Real.cos θ : ℂ) ^ 2 * hph
      · linear_combination (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * hph
      · linear_combination (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * hph
      · linear_combination hcs + (Real.sin θ : ℂ) ^ 2 * hph
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst (Option.some.inj h)) hn]
      cases σ₁ <;> cases σ₂ <;> simp [dressedKet_true, dressedKet_false, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, hn]

/-- Complete orthonormal Hilbert basis of dressed eigenstates on `SpinHalfBoson`. -/
noncomputable def dressedHilbertBasis (af ab : ℝ) (g : ℂ) :
    HilbertBasis (Option (ℕ × Bool)) ℂ SpinHalfBoson :=
  HilbertBasis.mkOfOrthogonalEqBot (dressedOrthonormal af ab g) <| by
    rw [Submodule.eq_bot_iff]; intro φ hφ; rw [Submodule.mem_orthogonal] at hφ
    have h0 : ⟪ketUp 0, φ⟫_ℂ = 0 := hφ _ (Submodule.subset_span ⟨none, rfl⟩)
    have hd : ∀ n : ℕ, ⟪ketDown n, φ⟫_ℂ = 0 ∧ ⟪ketUp (n + 1), φ⟫_ℂ = 0 := by
      intro n
      have hp := hφ _ (Submodule.subset_span ⟨some (n, true), rfl⟩)
      have hm := hφ _ (Submodule.subset_span ⟨some (n, false), rfl⟩)
      simp only [dressedKet_true, dressedKet_false, inner_add_left, inner_smul_left, map_neg,
        map_mul, Complex.conj_ofReal] at hp hm
      have hcs := cos_sq_add_sin_sq_complex (mixingAngle n af ab g)
      have hz : starRingEnd ℂ (phaseFactor g) * ⟪ketUp (n + 1), φ⟫_ℂ = 0 := by
        linear_combination (Real.sin (mixingAngle n af ab g) : ℂ) * hp +
          (Real.cos (mixingAngle n af ab g) : ℂ) * hm -
          (starRingEnd ℂ (phaseFactor g) * ⟪ketUp (n + 1), φ⟫_ℂ) * hcs
      exact ⟨by linear_combination (Real.cos (mixingAngle n af ab g) : ℂ) * hp -
          (Real.sin (mixingAngle n af ab g) : ℂ) * hm - ⟪ketDown n, φ⟫_ℂ * hcs,
        by linear_combination phaseFactor g * hz -
          ⟪ketUp (n + 1), φ⟫_ℂ * phaseFactor_mul_star g⟩
    apply spinHalfBosonBasis.repr.injective; rw [map_zero]; ext ⟨i, m⟩
    rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
    fin_cases i
    · change ⟪spinHalfBosonBasis (0, m), φ⟫_ℂ = 0; rw [spinHalfBosonBasis_zero]
      cases m with | zero => exact h0 | succ n => exact (hd n).2
    · change ⟪spinHalfBosonBasis (1, m), φ⟫_ℂ = 0; rw [spinHalfBosonBasis_one]; exact (hd m).1

theorem dressedHilbertBasis_def (af ab : ℝ) (g : ℂ) :
    ⇑(dressedHilbertBasis af ab g) = fun k : Option (ℕ × Bool) ↦
      match k with | none => ketUp 0 | some (n, σ) => dressedKet n σ af ab g :=
  HilbertBasis.coe_mkOfOrthogonalEqBot (dressedOrthonormal af ab g) _
theorem dressedHilbertBasis_apply (af ab : ℝ) (g : ℂ) (k : Option (ℕ × Bool)) :
    dressedHilbertBasis af ab g k =
      match k with | none => ketUp 0 | some (n, σ) => dressedKet n σ af ab g :=
  congrFun (dressedHilbertBasis_def af ab g) k
@[simp] theorem dressedHilbertBasis_none (af ab : ℝ) (g : ℂ) :
    dressedHilbertBasis af ab g none = ketUp 0 := dressedHilbertBasis_apply af ab g none
@[simp] theorem dressedHilbertBasis_some (af ab : ℝ) (g : ℂ) (n : ℕ) (σ : Bool) :
    dressedHilbertBasis af ab g (some (n, σ)) = dressedKet n σ af ab g :=
  dressedHilbertBasis_apply af ab g (some (n, σ))

/-- Self-adjoint unbounded realization of `h_0` on `SpinHalfBoson`. -/
noncomputable def nonSqueezeHamiltonianOp (af ab : ℝ) (g : ℂ) :
    SpinHalfBoson →ₗ.[ℂ] SpinHalfBoson :=
  (dressedHilbertBasis af ab g).diagonalPMap fun k : Option (ℕ × Bool) ↦
    match k with | none => (vacEnergy af : ℂ) | some (n, σ) => (instEnergy n σ af ab g : ℂ)
theorem nonSqueezeHamiltonianOp_def (af ab : ℝ) (g : ℂ) :
    nonSqueezeHamiltonianOp af ab g =
      (dressedHilbertBasis af ab g).diagonalPMap fun k : Option (ℕ × Bool) ↦ match k with
        | none => (vacEnergy af : ℂ) | some (n, σ) => (instEnergy n σ af ab g : ℂ) := by rfl

/-- `nonSqueezeHamiltonianOp af ab g` is self-adjoint (purely real spectrum). -/
theorem isSelfAdjoint_nonSqueezeHamiltonianOp (af ab : ℝ) (g : ℂ) :
    IsSelfAdjoint (nonSqueezeHamiltonianOp af ab g) :=
  (dressedHilbertBasis af ab g).isSelfAdjoint_diagonalPMap
    (by ext k; cases k <;> simp)
theorem nonSqueezeHamiltonianOp_isClosed (af ab : ℝ) (g : ℂ) :
    (nonSqueezeHamiltonianOp af ab g).IsClosed :=
  (isSelfAdjoint_nonSqueezeHamiltonianOp af ab g).isClosed
theorem nonSqueezeHamiltonianOp_denseDomain (af ab : ℝ) (g : ℂ) :
    Dense ((nonSqueezeHamiltonianOp af ab g).domain : Set SpinHalfBoson) :=
  (isSelfAdjoint_nonSqueezeHamiltonianOp af ab g).dense_domain

theorem dressedHilbertBasis_mem_domain (af ab : ℝ) (g : ℂ) (k : Option (ℕ × Bool)) :
    dressedHilbertBasis af ab g k ∈ (nonSqueezeHamiltonianOp af ab g).domain :=
  (dressedHilbertBasis af ab g).self_mem_diagonalPMap_domain _ k

theorem nonSqueezeHamiltonianOp_dressedHilbertBasis (af ab : ℝ) (g : ℂ)
    (k : Option (ℕ × Bool)) :
    nonSqueezeHamiltonianOp af ab g
        ⟨dressedHilbertBasis af ab g k, dressedHilbertBasis_mem_domain af ab g k⟩ =
      (match k with
        | none => (vacEnergy af : ℂ)
        | some (n, σ) => (instEnergy n σ af ab g : ℂ)) • dressedHilbertBasis af ab g k :=
  (dressedHilbertBasis af ab g).diagonalPMap_apply_self _ k

private lemma ketDownSchwartz_eq_dressed (n : ℕ) (af ab : ℝ) (g : ℂ) :
    ketDownSchwartz n = (Real.cos (mixingAngle n af ab g) : ℂ) •
        dressedKetSchwartz n true af ab g +
      (-(Real.sin (mixingAngle n af ab g) : ℂ)) • dressedKetSchwartz n false af ab g := by
  have h1 : ketDownSchwartz n = ((Real.cos (mixingAngle n af ab g) : ℂ) ^ 2 +
      (Real.sin (mixingAngle n af ab g) : ℂ) ^ 2) • ketDownSchwartz n := by
    rw [cos_sq_add_sin_sq_complex, one_smul]
  rw [dressedKetSchwartz_true, dressedKetSchwartz_false]; conv_lhs => rw [h1]
  simp only [smul_add, smul_smul, sq]; module

private lemma ketUpSchwartz_succ_eq_dressed (n : ℕ) (af ab : ℝ) (g : ℂ) :
    ketUpSchwartz (n + 1) =
      (starRingEnd ℂ (phaseFactor g) * (Real.sin (mixingAngle n af ab g) : ℂ)) •
          dressedKetSchwartz n true af ab g +
        (starRingEnd ℂ (phaseFactor g) * (Real.cos (mixingAngle n af ab g) : ℂ)) •
          dressedKetSchwartz n false af ab g := by
  set θ := mixingAngle n af ab g
  have hsc : (starRingEnd ℂ (phaseFactor g) * (Real.sin θ : ℂ)) *
      (phaseFactor g * (Real.sin θ : ℂ)) + (starRingEnd ℂ (phaseFactor g) * (Real.cos θ : ℂ)) *
      (phaseFactor g * (Real.cos θ : ℂ)) = 1 := by
    calc _ = (starRingEnd ℂ (phaseFactor g) * phaseFactor g) *
          ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) := by ring
      _ = 1 := by rw [star_phaseFactor_mul, cos_sq_add_sin_sq_complex, mul_one]
  rw [dressedKetSchwartz_true, dressedKetSchwartz_false]
  conv_lhs => rw [← one_smul ℂ (ketUpSchwartz (n + 1)), ← hsc]
  simp only [add_smul, smul_add, smul_smul]; module

private lemma dressed_comb_mem (af ab : ℝ) (g : ℂ) (n : ℕ) (a b : ℂ) :
    sbToSpinHalfBoson (a • dressedKetSchwartz n true af ab g +
        b • dressedKetSchwartz n false af ab g) ∈ (nonSqueezeHamiltonianOp af ab g).domain := by
  simp only [map_add, map_smul, ← dressedKet_def, ← dressedHilbertBasis_some af ab g]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (dressedHilbertBasis_mem_domain _ _ _ _))
    (Submodule.smul_mem _ _ (dressedHilbertBasis_mem_domain _ _ _ _))

private lemma dressed_comb_apply (af ab : ℝ) (g : ℂ) (n : ℕ) (a b : ℂ) {x : SpinHalfBoson}
    (hx : x ∈ (nonSqueezeHamiltonianOp af ab g).domain) (y : SpinBosonSchwartz SpinHalf)
    (hxy : x = sbToSpinHalfBoson y) (hy : y =
      a • dressedKetSchwartz n true af ab g + b • dressedKetSchwartz n false af ab g) :
    nonSqueezeHamiltonianOp af ab g ⟨x, hx⟩ =
      sbToSpinHalfBoson (nonSqueezeHamHalf af ab g y) := by
  subst hxy; subst hy; let D := nonSqueezeHamiltonianOp af ab g
  have hd : (⟨_, hx⟩ : D.domain) = a • ⟨_, dressedHilbertBasis_mem_domain af ab g
      (some (n, true))⟩ + b • ⟨_, dressedHilbertBasis_mem_domain af ab g (some (n, false))⟩ :=
    Subtype.ext <| by simp [← dressedKet_def]
  rw [hd, D.map_add, D.map_smul, D.map_smul, nonSqueezeHamiltonianOp_dressedHilbertBasis,
    nonSqueezeHamiltonianOp_dressedHilbertBasis]
  simp only [map_add, map_smul, nonSqueezeHamHalf_dressedKetSchwartz, ← dressedKet_def,
    dressedHilbertBasis_some]

theorem ketUp_mem_nonSqueezeHamiltonianOp_domain (af ab : ℝ) (g : ℂ) (n : ℕ) :
    ketUp n ∈ (nonSqueezeHamiltonianOp af ab g).domain := by
  cases n with
  | zero => rw [← dressedHilbertBasis_none af ab g]; exact dressedHilbertBasis_mem_domain _ _ _ _
  | succ n =>
    rw [← sbToSpinHalfBoson_ketUpSchwartz, ketUpSchwartz_succ_eq_dressed n af ab g]
    exact dressed_comb_mem af ab g n _ _

theorem ketDown_mem_nonSqueezeHamiltonianOp_domain (af ab : ℝ) (g : ℂ) (n : ℕ) :
    ketDown n ∈ (nonSqueezeHamiltonianOp af ab g).domain := by
  rw [← sbToSpinHalfBoson_ketDownSchwartz, ketDownSchwartz_eq_dressed n af ab g]
  exact dressed_comb_mem af ab g n _ _

theorem nonSqueezeHamiltonianOp_ketUp (af ab : ℝ) (g : ℂ) (n : ℕ) :
    nonSqueezeHamiltonianOp af ab g
        ⟨ketUp n, ketUp_mem_nonSqueezeHamiltonianOp_domain af ab g n⟩ =
      sbToSpinHalfBoson (nonSqueezeHamHalf af ab g (ketUpSchwartz n)) := by
  cases n with
  | zero =>
    have hd : (⟨ketUp 0, ketUp_mem_nonSqueezeHamiltonianOp_domain af ab g 0⟩ :
        (nonSqueezeHamiltonianOp af ab g).domain) =
        ⟨_, dressedHilbertBasis_mem_domain af ab g none⟩ :=
      Subtype.ext (dressedHilbertBasis_none af ab g).symm
    rw [hd, nonSqueezeHamiltonianOp_dressedHilbertBasis, dressedHilbertBasis_none,
      nonSqueezeHamHalf_ketUpSchwartz_zero, map_smul, sbToSpinHalfBoson_ketUpSchwartz,
      vacEnergy_apply, Complex.ofReal_div, Complex.ofReal_ofNat]
  | succ n =>
    exact dressed_comb_apply af ab g n _ _ (ketUp_mem_nonSqueezeHamiltonianOp_domain af ab g _)
      _ (sbToSpinHalfBoson_ketUpSchwartz _).symm (ketUpSchwartz_succ_eq_dressed n af ab g)

theorem nonSqueezeHamiltonianOp_ketDown (af ab : ℝ) (g : ℂ) (n : ℕ) :
    nonSqueezeHamiltonianOp af ab g
        ⟨ketDown n, ketDown_mem_nonSqueezeHamiltonianOp_domain af ab g n⟩ =
      sbToSpinHalfBoson (nonSqueezeHamHalf af ab g (ketDownSchwartz n)) :=
  dressed_comb_apply af ab g n _ _ (ketDown_mem_nonSqueezeHamiltonianOp_domain af ab g n)
    _ (sbToSpinHalfBoson_ketDownSchwartz n).symm (ketDownSchwartz_eq_dressed n af ab g)

/-- Every finite Fock linear combination lies in `(nonSqueezeHamiltonianOp af ab g).domain`. -/
theorem fockSpan_mem_nonSqueezeHamiltonianOp_domain (af ab : ℝ) (g : ℂ)
    {x : SpinBosonSchwartz SpinHalf}
    (hx : x ∈ Submodule.span ℂ (Set.range ketUpSchwartz ∪ Set.range ketDownSchwartz)) :
    sbToSpinHalfBoson x ∈ (nonSqueezeHamiltonianOp af ab g).domain := by
  have hle : Submodule.span ℂ (Set.range ketUpSchwartz ∪ Set.range ketDownSchwartz) ≤
      (nonSqueezeHamiltonianOp af ab g).domain.comap sbToSpinHalfBoson := by
    refine Submodule.span_le.mpr fun y hy ↦ ?_
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rcases hy with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · simpa using ketUp_mem_nonSqueezeHamiltonianOp_domain af ab g n
    · simpa using ketDown_mem_nonSqueezeHamiltonianOp_domain af ab g n
  exact hle hx

/-- `nonSqueezeHamiltonianOp` agrees with `nonSqueezeHamHalf` on all finite Fock linear
combinations (in particular on `|↑, 0⟩`, `|↓, n⟩`, and `|↑, n + 1⟩`). -/
theorem nonSqueezeHamiltonianOp_agrees_schwartz (af ab : ℝ) (g : ℂ)
    {x : SpinBosonSchwartz SpinHalf}
    (hx : x ∈ Submodule.span ℂ (Set.range ketUpSchwartz ∪ Set.range ketDownSchwartz)) :
    nonSqueezeHamiltonianOp af ab g
        ⟨sbToSpinHalfBoson x, fockSpan_mem_nonSqueezeHamiltonianOp_domain af ab g hx⟩ =
      sbToSpinHalfBoson (nonSqueezeHamHalf af ab g x) := by
  let D := nonSqueezeHamiltonianOp af ab g
  let mem {y} hy := fockSpan_mem_nonSqueezeHamiltonianOp_domain af ab g (x := y) hy
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact (congrArg D (Subtype.ext (sbToSpinHalfBoson_ketUpSchwartz n))).trans
        (nonSqueezeHamiltonianOp_ketUp af ab g n)
    · exact (congrArg D (Subtype.ext (sbToSpinHalfBoson_ketDownSchwartz n))).trans
        (nonSqueezeHamiltonianOp_ketDown af ab g n)
  | zero =>
    have h0 : (⟨sbToSpinHalfBoson 0, mem (Submodule.zero_mem _)⟩ : D.domain) = 0 :=
      Subtype.ext (map_zero _)
    rw [h0, D.map_zero, map_zero, map_zero]
  | add u v hu hv ihu ihv =>
    have hadd : (⟨sbToSpinHalfBoson (u + v), mem (Submodule.add_mem _ hu hv)⟩ : D.domain) =
        ⟨_, mem hu⟩ + ⟨_, mem hv⟩ := Subtype.ext (map_add _ _ _)
    rw [hadd, D.map_add, ihu, ihv, map_add, map_add]
  | smul c u hu ihu =>
    have hsm : (⟨sbToSpinHalfBoson (c • u), mem (Submodule.smul_mem _ c hu)⟩ : D.domain) =
        c • ⟨_, mem hu⟩ := Subtype.ext (map_smul _ _ _)
    rw [hsm, D.map_smul, ihu, map_smul, map_smul]

end Papers.arxiv_2605_20019
