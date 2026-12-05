module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihong Feng, Ali Hassan, Shuwen Sun,
   "Surrogate modeling for convection-dominated parametric problems based on error learning",
   arXiv:2605.29769, https://arxiv.org/abs/2605.29769. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29769.FomAndPodGreedy
public import Papers.arxiv_2605_29769.GalerkinAndLspgRom
public import Papers.arxiv_2605_29769.NnDecoder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hybrid ROM, Non-Intrusive POD-FFNN-e-decoder, and Inviscid Burgers' Discretizations

Formalization of Sections 3, 4, and 5 of Lihong Feng, Ali Hassan, and Shuwen Sun,
*Surrogate modeling for convection-dominated parametric problems based on error learning*
(`arXiv:2605.29769`; compiled text of
`hybrid-nonintrusive-ROMs.tex`).

## Main declarations

- **Proposed hybrid ROM (`\label{sec:hybrid}`, `\label{eq:ROM-hybrid}`,
  `\label{eq:PODcoefficients}`)**: `hybridRomApprox`, `sub_hybridRomApprox_eq_modelError_sub`,
  `l2GridNorm_sub_hybridRomApprox_eq`, `hybridRomApprox_eq_self_of_eq_modelError`,
  `hybridRomApprox_breaks_subspace_barrier`, `isQOrthonormal_prefixCols_of_isCompactSvd`,
  `PodCnnResi2d.l2GridNormSq_sub_eval_eq`, `hybridRom_fin3_witness`.
- **Non-intrusive `POD-FFNN-e-decoder` (`\label{sec:non-intrusive}`)**:
  `podReducedStates`, `podErrorSnapshots`, `podErrorSnapshots_eq_one_sub_qOrthProj_mul`,
  `transpose_mul_podErrorSnapshots_eq_zero`, `podSnapshot_pythagorean`,
  `podFfnnEdecoderApprox`, `l2GridNorm_sub_podFfnnEdecoderApprox_le`,
  `l2GridNormSq_sub_podFfnnEdecoderApprox_of_orth`, `mseLoss`, `mseLoss_nonneg`,
  `mseLoss_mulVec_eq_of_isQOrthonormal`, `weightedJointLoss`, `weightedJointLoss_nonneg`,
  `weightedJointLoss_eq_zero_iff`, `quadraticTensorCorrection`,
  `quadraticTensorCorrection_eq_hybridRomApprox`.
- **Trajectory relative error metrics & 1D/2D inviscid Burgers' benchmarks
  (`\label{sec:results}`)**: `trajectoryRelL2Error`, `trajectoryRelL2Error_nonneg`,
  `trajectoryRelL2Error_self`, `trajectoryRelL2Error_le_of_pointwise_le`, `maxTestRelL2Error`,
  `maxTestRelL2Error_nonneg`, `trajectoryRelL2Error_le_maxTestRelL2Error`, `burgers1dInitCond`,
  `burgers1dInitCond_zero`, `burgers1dInitCond_half`, `burgers1dInitCond_one`,
  `burgers1dInitCond_of_gt_one`, `burgers1dInitCond_pos`, `burgers2dFom`,
  `burgers2dFom_dim_248`, `burgers2dFom_B_inflow_boundary`, `burgers2dFom_nondegenerate`.

## Source correspondence

- `hybrid-nonintrusive-ROMs.tex`:
  - Section 3 (`\label{sec:hybrid}`, `\label{eq:ROM-hybrid}`, L235–269) &
    `\label{eq:PODcoefficients}` (L280–284): `hybridRomApprox`,
    `sub_hybridRomApprox_eq_modelError_sub`, `l2GridNorm_sub_hybridRomApprox_eq`,
    `hybridRomApprox_eq_self_of_eq_modelError`, `hybridRomApprox_breaks_subspace_barrier`,
    `isQOrthonormal_prefixCols_of_isCompactSvd`, `PodCnnResi2d.l2GridNormSq_sub_eval_eq`,
    `hybridRom_fin3_witness`.
  - Section 4 (`\label{sec:non-intrusive}`, `\label{eq:solution-PODcoefficients}`,
    `\label{eq:errorsnapshots_edecoder}`, Remark 4.1, L310–348): `podReducedStates`,
    `podErrorSnapshots`, `podErrorSnapshots_eq_one_sub_qOrthProj_mul`,
    `transpose_mul_podErrorSnapshots_eq_zero`, `podSnapshot_pythagorean`,
    `podFfnnEdecoderApprox`, `l2GridNorm_sub_podFfnnEdecoderApprox_le`,
    `l2GridNormSq_sub_podFfnnEdecoderApprox_of_orth`, `mseLoss`,
    `mseLoss_mulVec_eq_of_isQOrthonormal`, `weightedJointLoss`, `weightedJointLoss_eq_zero_iff`,
    `quadraticTensorCorrection`, `quadraticTensorCorrection_eq_hybridRomApprox`.
  - Section 5 (`\label{sec:results}`, L350–519): `trajectoryRelL2Error`, `maxTestRelL2Error`,
    `burgers1dInitCond`, `burgers2dFom`, `burgers2dFom_dim_248`, `burgers2dFom_B_inflow_boundary`,
    `burgers2dFom_nondegenerate`.

-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_29769

private lemma l2GridNorm_eq_qNorm_one {k : ℕ} (v : Fin k → ℝ) :
    NumericalAnalysis.l2GridNorm v = Matrix.qNorm (1 : Matrix (Fin k) (Fin k) ℝ) v := by
  rw [← residualErrorEstimator_def, residualErrorEstimator_eq_qNorm]

private lemma l2GridNorm_sq_eq_qNormSq_one {k : ℕ} (v : Fin k → ℝ) :
    NumericalAnalysis.l2GridNorm v ^ 2 = Matrix.qNormSq (1 : Matrix (Fin k) (Fin k) ℝ) v := by
  rw [NumericalAnalysis.l2GridNorm_sq, Matrix.qNormSq_one]
  exact Finset.sum_congr rfl fun i _ ↦ sq (v i)

/-! ### 1. Proposed Hybrid ROM (Section 3) -/

section HybridRom

variable {n r m d : ℕ}

/-- Hybrid ROM solution reconstruction (`\label{eq:ROM-hybrid}`):
$\tilde{\mathbf{u}}(t, \mu) = V \mathbf{z}(t, \mu) + \tilde{\mathbf{e}}(\mathbf{z}(t, \mu))$,
combining a linear reduced-basis prediction `V *ᵥ z` with a neural-network error correction
`fNN z`. -/
def hybridRomApprox (V : Matrix (Fin n) (Fin r) ℝ) (fNN : (Fin r → ℝ) → (Fin n → ℝ))
    (z : Fin r → ℝ) : Fin n → ℝ :=
  V *ᵥ z + fNN z

/-- Definitional expansion of `hybridRomApprox`. -/
theorem hybridRomApprox_def (V : Matrix (Fin n) (Fin r) ℝ) (fNN : (Fin r → ℝ) → (Fin n → ℝ))
    (z : Fin r → ℝ) :
    hybridRomApprox V fNN z = V *ᵥ z + fNN z := rfl

@[simp, grind =]
theorem hybridRomApprox_apply (V : Matrix (Fin n) (Fin r) ℝ) (fNN : (Fin r → ℝ) → (Fin n → ℝ))
    (z : Fin r → ℝ) (i : Fin n) :
    hybridRomApprox V fNN z i = (V *ᵥ z) i + fNN z i := rfl

/-- Exact residual-error identity for `hybridRomApprox`: the full-order approximation error
`u - hybridRomApprox V fNN z` equals the discrepancy `(u - V *ᵥ z) - fNN z` between the true
model-component error `e = u - V *ᵥ z` and its neural-network prediction `fNN z`. -/
theorem sub_hybridRomApprox_eq_modelError_sub (V : Matrix (Fin n) (Fin r) ℝ)
    (fNN : (Fin r → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) (z : Fin r → ℝ) :
    u - hybridRomApprox V fNN z = (u - V *ᵥ z) - fNN z := by
  rw [hybridRomApprox_def, sub_add_eq_sub_sub]

/-- Discrete Euclidean `ℓ²` error of `hybridRomApprox` equals `l2GridNorm ((u - V *ᵥ z) - fNN z)`.
-/
theorem l2GridNorm_sub_hybridRomApprox_eq (V : Matrix (Fin n) (Fin r) ℝ)
    (fNN : (Fin r → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) (z : Fin r → ℝ) :
    NumericalAnalysis.l2GridNorm (u - hybridRomApprox V fNN z) =
      NumericalAnalysis.l2GridNorm ((u - V *ᵥ z) - fNN z) := by
  rw [sub_hybridRomApprox_eq_modelError_sub]

/-- Exact recovery: when `fNN z` matches the model-component error `u - V *ᵥ z`, `hybridRomApprox`
reconstructs `u` with zero error. -/
theorem hybridRomApprox_eq_self_of_eq_modelError (V : Matrix (Fin n) (Fin r) ℝ)
    (fNN : (Fin r → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) (z : Fin r → ℝ)
    (herr : fNN z = u - V *ᵥ z) :
    hybridRomApprox V fNN z = u := by
  rw [hybridRomApprox_def, herr, add_sub_cancel]

/-- **Breaking the linear-subspace accuracy barrier (`\label{sec:hybrid}`)**: even when `u` has
strictly positive orthogonal distance `‖(I - Π_V) u‖₂ > 0` from `range(V)` (so every linear or
nonlinear-manifold approximation `V *ᵥ z` in `range(V)` incurs error at least `‖(I - Π_V) u‖₂ > 0`),
the hybrid ROM with error map `fNN := fun _ ↦ u - V *ᵥ z` achieves zero reconstruction error. -/
theorem hybridRomApprox_breaks_subspace_barrier {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) V) {u : Fin n → ℝ}
    (hperp : (1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V) *ᵥ u ≠ 0)
    (z : Fin r → ℝ) :
    0 < NumericalAnalysis.l2GridNorm
        ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V) *ᵥ u) ∧
      NumericalAnalysis.l2GridNorm
          ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V) *ᵥ u) ≤
        NumericalAnalysis.l2GridNorm (u - V *ᵥ z) ∧
      NumericalAnalysis.l2GridNorm
          (u - hybridRomApprox V (fun _ ↦ u - V *ᵥ z) z) = 0 := by
  have hsub : (1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V) *ᵥ u =
      u - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V *ᵥ u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hpos : 0 < NumericalAnalysis.l2GridNorm
      ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V) *ᵥ u) :=
    (NumericalAnalysis.l2GridNorm_pos_iff _).mpr hperp
  have hle : NumericalAnalysis.l2GridNorm
      ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V) *ᵥ u) ≤
      NumericalAnalysis.l2GridNorm (u - V *ᵥ z) := by
    rw [hsub, l2GridNorm_eq_qNorm_one, l2GridNorm_eq_qNorm_one]
    exact hV.qNorm_sub_qOrthProj_le Matrix.PosSemidef.one u z
  refine ⟨hpos, hle, ?_⟩
  rw [hybridRomApprox_eq_self_of_eq_modelError V (fun _ ↦ u - V *ᵥ z) u z rfl,
    sub_self, NumericalAnalysis.l2GridNorm_zero]

/-- Second and third basis construction procedures from Section 3 (L256–259): given a compact
SVD `IsCompactSvd X U σ W` of either the POD-greedy-selected snapshot matrix `X_s` or the full
training snapshot matrix `X_{all}`, extracting the leading `r ≤ d` left singular vectors
`V = prefixCols U r hr` yields a column-orthonormal reduced basis (`Matrix.IsQOrthonormal 1 V`). -/
theorem isQOrthonormal_prefixCols_of_isCompactSvd {X : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin d) ℝ} {σ : Fin d → ℝ} {W : Matrix (Fin m) (Fin d) ℝ}
    (hsvd : IsCompactSvd X U σ W) (hr : r ≤ d) :
    Matrix.IsQOrthonormal 1 (prefixCols U r hr) :=
  isQOrthonormal_prefixCols ((isCompactSvd_def X U σ W).mp hsvd).1 hr

/-- **Pythagorean error decomposition for `POD-2dCNNResi` (`\label{eq:PODcoefficients}`,
L280–284)**: when `P.basis` has orthonormal columns (`Matrix.IsQOrthonormal 1 P.basis`), the squared
`ℓ²` error between a true error snapshot `e` and `P.eval z = V₀ *ᵥ ê(z)` splits orthogonally into
the irreducible POD truncation error `(I - V₀ V₀ᵀ) e` plus the neural-network coefficient error
`V₀ᵀ e - ê(z)`. -/
theorem PodCnnResi2d.l2GridNormSq_sub_eval_eq {r₀ : ℕ} (P : PodCnnResi2d r r₀ n)
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) P.basis)
    (e : Fin n → ℝ) (z : Fin r → ℝ) :
    NumericalAnalysis.l2GridNorm (e - P.eval z) ^ 2 =
      NumericalAnalysis.l2GridNorm
          ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) P.basis) *ᵥ e) ^ 2 +
        NumericalAnalysis.l2GridNorm ((P.basisᵀ *ᵥ e) - P.decoder.eval z) ^ 2 := by
  have hpyth := hV.qNormSq_pythagorean Matrix.isSymm_one e (P.decoder.eval z)
  have hproj : Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) P.basis *ᵥ e -
      P.basis *ᵥ P.decoder.eval z = P.basis *ᵥ ((P.basisᵀ *ᵥ e) - P.decoder.eval z) := by
    rw [Matrix.qOrthProj_def, Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  have hterm2 : Matrix.qNormSq (1 : Matrix (Fin n) (Fin n) ℝ)
      (Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) P.basis *ᵥ e -
        P.basis *ᵥ P.decoder.eval z) =
      Matrix.qNormSq (1 : Matrix (Fin r₀) (Fin r₀) ℝ) ((P.basisᵀ *ᵥ e) - P.decoder.eval z) := by
    rw [hproj, hV.qNormSq_mulVec, Matrix.qNormSq_one]
  have hsub : (1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) P.basis) *ᵥ e =
      e - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) P.basis *ᵥ e := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [l2GridNorm_sq_eq_qNormSq_one, l2GridNorm_sq_eq_qNormSq_one,
    l2GridNorm_sq_eq_qNormSq_one, PodCnnResi2d.eval_def, hsub, ← hterm2]
  exact hpyth

/-- Concrete non-vacuity witness for `hybridRomApprox` on `Fin 3`: for `V = [1, 0, 0]ᵀ` and target
`u = ![1, 2, 3]`, any linear ROM prediction `V *ᵥ z` has error at least `√13 > 0`, whereas the
hybrid ROM with learned error correction `fNN z = ![0, 2, 3]` recovers `u` with zero error. -/
theorem hybridRom_fin3_witness :
    let V : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let u : Fin 3 → ℝ := ![1, 2, 3]
    let z : Fin 1 → ℝ := ![1]
    let fNN : (Fin 1 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ ![0, 2, 3]
    Matrix.IsQOrthonormal (1 : Matrix (Fin 3) (Fin 3) ℝ) V ∧
      0 < NumericalAnalysis.l2GridNorm (u - V *ᵥ z) ∧
      hybridRomApprox V fNN z = u ∧
      NumericalAnalysis.l2GridNorm (u - hybridRomApprox V fNN z) = 0 := by
  dsimp only
  let V : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let u : Fin 3 → ℝ := ![1, 2, 3]
  let z : Fin 1 → ℝ := ![1]
  let fNN : (Fin 1 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ ![0, 2, 3]
  have hV : Matrix.IsQOrthonormal (1 : Matrix (Fin 3) (Fin 3) ℝ) V := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext a b; fin_cases a; fin_cases b; simp [V, Matrix.mul_apply]
  have herr : u - V *ᵥ z = ![0, 2, 3] := by
    ext i; fin_cases i <;> simp [u, V, z]
  have hne : u - V *ᵥ z ≠ 0 := by
    intro h0; have h1 := congrFun h0 1; rw [herr] at h1; norm_num at h1
  have hhyb : hybridRomApprox V fNN z = u :=
    hybridRomApprox_eq_self_of_eq_modelError V fNN u z herr.symm
  refine ⟨hV, (NumericalAnalysis.l2GridNorm_pos_iff _).mpr hne, hhyb, ?_⟩
  rw [hhyb, sub_self, NumericalAnalysis.l2GridNorm_zero]

end HybridRom

/-! ### 2. Non-Intrusive Variant: POD-FFNN-e-decoder (Section 4) -/

section NonIntrusivePodFfnn

variable {P : Type*} {n r m r₀ : ℕ}

/-- Matrix of POD-reduced states `Z = Vᵀ * X` (`\label{eq:solution-PODcoefficients}`, L321). -/
def podReducedStates (V : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin r) (Fin m) ℝ :=
  Vᵀ * X

/-- Definitional expansion of `podReducedStates`. -/
theorem podReducedStates_def (V : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    podReducedStates V X = Vᵀ * X := rfl

@[simp, grind =]
theorem podReducedStates_apply (V : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin r) (j : Fin m) :
    podReducedStates V X k j = (Vᵀ * X) k j := rfl

/-- Matrix of POD reconstruction error snapshots `X_e = X - V * Z`
(`\label{eq:errorsnapshots_edecoder}`, L330). -/
def podErrorSnapshots (V : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  X - V * podReducedStates V X

/-- Definitional expansion of `podErrorSnapshots`. -/
theorem podErrorSnapshots_def (V : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    podErrorSnapshots V X = X - V * podReducedStates V X := rfl

@[simp, grind =]
theorem podErrorSnapshots_apply (V : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    podErrorSnapshots V X i j = X i j - (V * (Vᵀ * X)) i j := rfl

/-- Projector representation `podErrorSnapshots V X = (1 - Matrix.qOrthProj 1 V) * X`. -/
theorem podErrorSnapshots_eq_one_sub_qOrthProj_mul (V : Matrix (Fin n) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    podErrorSnapshots V X = (1 - Matrix.qOrthProj 1 V) * X :=
  podGreedyDeflate_eq_one_sub_qOrthProj_mul V X

/-- Whenever `Matrix.IsQOrthonormal 1 V`, the POD error snapshot matrix `X_e = X - V Z` is
strictly orthogonal to `V`: `Vᵀ * podErrorSnapshots V X = 0`. -/
theorem transpose_mul_podErrorSnapshots_eq_zero {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Matrix.IsQOrthonormal 1 V) (X : Matrix (Fin n) (Fin m) ℝ) :
    Vᵀ * podErrorSnapshots V X = 0 :=
  transpose_mul_podGreedyDeflate_eq_zero hV X

/-- Columnwise Pythagorean decomposition for POD snapshots: when `Matrix.IsQOrthonormal 1 V`,
every snapshot `u` splits into orthogonal components `V *ᵥ (Vᵀ *ᵥ u)` and `u - V *ᵥ (Vᵀ *ᵥ u)`,
satisfying `‖u‖₂² = ‖Vᵀ *ᵥ u‖₂² + ‖u - V *ᵥ (Vᵀ *ᵥ u)‖₂²`. -/
theorem podSnapshot_pythagorean {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) V) (u : Fin n → ℝ) :
    dotProduct (V *ᵥ (Vᵀ *ᵥ u)) (u - V *ᵥ (Vᵀ *ᵥ u)) = 0 ∧
      NumericalAnalysis.l2GridNorm u ^ 2 =
        NumericalAnalysis.l2GridNorm (Vᵀ *ᵥ u) ^ 2 +
          NumericalAnalysis.l2GridNorm (u - V *ᵥ (Vᵀ *ᵥ u)) ^ 2 := by
  have hGram : Vᵀ * V = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 V).mp hV
  have horth : dotProduct (V *ᵥ (Vᵀ *ᵥ u)) (u - V *ᵥ (Vᵀ *ᵥ u)) = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      hGram, Matrix.one_mulVec, sub_self, dotProduct_zero]
  refine ⟨horth, ?_⟩
  have hpyth := hV.qNormSq_pythagorean Matrix.isSymm_one u 0
  rw [Matrix.mulVec_zero, sub_zero, sub_zero] at hpyth
  have hproj : Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V *ᵥ u = V *ᵥ (Vᵀ *ᵥ u) := by
    rw [Matrix.qOrthProj_def, Matrix.mul_one, Matrix.mulVec_mulVec]
  have hterm : Matrix.qNormSq (1 : Matrix (Fin n) (Fin n) ℝ)
      (Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V *ᵥ u) =
      Matrix.qNormSq (1 : Matrix (Fin r) (Fin r) ℝ) (Vᵀ *ᵥ u) := by
    rw [hproj, hV.qNormSq_mulVec, Matrix.qNormSq_one]
  rw [l2GridNorm_sq_eq_qNormSq_one, l2GridNorm_sq_eq_qNormSq_one, l2GridNorm_sq_eq_qNormSq_one,
    ← hterm, ← hproj, add_comm]
  exact hpyth

/-- Non-intrusive `POD-FFNN-e-decoder` prediction (Section 4, `\label{sec:non-intrusive}`):
`V *ᵥ fFfnn μ + fDec (fFfnn μ)`, where `fFfnn` predicts the POD reduced coordinates and `fDec`
decodes the residual error vector. -/
def podFfnnEdecoderApprox (V : Matrix (Fin n) (Fin r) ℝ) (fFfnn : P → (Fin r → ℝ))
    (fDec : (Fin r → ℝ) → (Fin n → ℝ)) (μ : P) : Fin n → ℝ :=
  V *ᵥ fFfnn μ + fDec (fFfnn μ)

/-- Definitional expansion of `podFfnnEdecoderApprox`. -/
theorem podFfnnEdecoderApprox_def (V : Matrix (Fin n) (Fin r) ℝ) (fFfnn : P → (Fin r → ℝ))
    (fDec : (Fin r → ℝ) → (Fin n → ℝ)) (μ : P) :
    podFfnnEdecoderApprox V fFfnn fDec μ = V *ᵥ fFfnn μ + fDec (fFfnn μ) := rfl

@[simp, grind =]
theorem podFfnnEdecoderApprox_apply (V : Matrix (Fin n) (Fin r) ℝ) (fFfnn : P → (Fin r → ℝ))
    (fDec : (Fin r → ℝ) → (Fin n → ℝ)) (μ : P) (i : Fin n) :
    podFfnnEdecoderApprox V fFfnn fDec μ i = (V *ᵥ fFfnn μ) i + fDec (fFfnn μ) i := rfl

/-- **Coupled error bound for `POD-FFNN-e-decoder`**: when `Matrix.IsQOrthonormal 1 V`, with true
POD coordinates `z = Vᵀ *ᵥ u` and true orthogonal error `e = u - V *ᵥ z`, the total surrogate
error `‖u - (V *ᵥ z̃ + ẽ)‖₂` is bounded by the sum `‖z - z̃‖₂ + ‖e - ẽ‖₂` of the FFNN latent
prediction error and the e-decoder error. -/
theorem l2GridNorm_sub_podFfnnEdecoderApprox_le {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) V)
    (fFfnn : P → (Fin r → ℝ)) (fDec : (Fin r → ℝ) → (Fin n → ℝ))
    (u : Fin n → ℝ) (μ : P) :
    let z : Fin r → ℝ := Vᵀ *ᵥ u
    let e : Fin n → ℝ := u - V *ᵥ z
    NumericalAnalysis.l2GridNorm (u - podFfnnEdecoderApprox V fFfnn fDec μ) ≤
      NumericalAnalysis.l2GridNorm (z - fFfnn μ) +
        NumericalAnalysis.l2GridNorm (e - fDec (fFfnn μ)) := by
  dsimp only
  let z : Fin r → ℝ := Vᵀ *ᵥ u
  let e : Fin n → ℝ := u - V *ᵥ z
  have hsplit : u - podFfnnEdecoderApprox V fFfnn fDec μ =
      V *ᵥ (z - fFfnn μ) + (e - fDec (fFfnn μ)) := by
    rw [podFfnnEdecoderApprox_def, Matrix.mulVec_sub]
    dsimp only [e]
    abel
  have hnormV : NumericalAnalysis.l2GridNorm (V *ᵥ (z - fFfnn μ)) =
      NumericalAnalysis.l2GridNorm (z - fFfnn μ) := by
    rw [l2GridNorm_eq_qNorm_one, l2GridNorm_eq_qNorm_one, hV.qNorm_mulVec, Matrix.qNorm_def,
      Matrix.qNormSq_one]
  rw [hsplit]
  exact (NumericalAnalysis.l2GridNorm_add_le _ _).trans_eq (by rw [hnormV])

/-- Exact Pythagorean decomposition of `POD-FFNN-e-decoder` error when the e-decoder output lies
in the orthogonal complement of `V` (`Vᵀ *ᵥ fDec (fFfnn μ) = 0`). -/
theorem l2GridNormSq_sub_podFfnnEdecoderApprox_of_orth {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) V)
    (fFfnn : P → (Fin r → ℝ)) (fDec : (Fin r → ℝ) → (Fin n → ℝ))
    (u : Fin n → ℝ) (μ : P) (horth : Vᵀ *ᵥ fDec (fFfnn μ) = 0) :
    let z : Fin r → ℝ := Vᵀ *ᵥ u
    let e : Fin n → ℝ := u - V *ᵥ z
    NumericalAnalysis.l2GridNorm (u - podFfnnEdecoderApprox V fFfnn fDec μ) ^ 2 =
      NumericalAnalysis.l2GridNorm (z - fFfnn μ) ^ 2 +
        NumericalAnalysis.l2GridNorm (e - fDec (fFfnn μ)) ^ 2 := by
  dsimp only
  let z : Fin r → ℝ := Vᵀ *ᵥ u
  let e : Fin n → ℝ := u - V *ᵥ z
  have hGram : Vᵀ * V = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 V).mp hV
  have hsplit : u - podFfnnEdecoderApprox V fFfnn fDec μ =
      V *ᵥ (z - fFfnn μ) + (e - fDec (fFfnn μ)) := by
    rw [podFfnnEdecoderApprox_def, Matrix.mulVec_sub]
    dsimp only [e]
    abel
  have hperp : dotProduct (V *ᵥ (z - fFfnn μ)) (e - fDec (fFfnn μ)) = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm, Matrix.mulVec_sub, horth, sub_zero]
    have hVe : Vᵀ *ᵥ e = 0 := by
      dsimp only [e, z]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hGram, Matrix.one_mulVec, sub_self]
    rw [hVe, dotProduct_zero]
  have hnormV : NumericalAnalysis.l2GridNorm (V *ᵥ (z - fFfnn μ)) ^ 2 =
      NumericalAnalysis.l2GridNorm (z - fFfnn μ) ^ 2 := by
    rw [l2GridNorm_sq_eq_qNormSq_one, l2GridNorm_sq_eq_qNormSq_one, hV.qNormSq_mulVec,
      Matrix.qNormSq_one]
  rw [hsplit, NumericalAnalysis.l2GridNorm_sq, ← hnormV, NumericalAnalysis.l2GridNorm_sq,
    NumericalAnalysis.l2GridNorm_sq]
  have hdot : ∀ v : Fin n → ℝ, ∑ i : Fin n, (v i) ^ 2 = dotProduct v v := fun v ↦
    Finset.sum_congr rfl fun i _ ↦ sq (v i)
  rw [hdot, hdot, hdot, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_comm (e - fDec (fFfnn μ)) (V *ᵥ (z - fFfnn μ)), hperp]
  ring

/-- Mean-squared error (MSE) over `N` training samples of dimension `d` (Section 4, L335). -/
noncomputable def mseLoss {N d : ℕ} (target pred : Fin N → Fin d → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin d, (target k i - pred k i) ^ 2

/-- Definitional expansion of `mseLoss`. -/
theorem mseLoss_def {N d : ℕ} (target pred : Fin N → Fin d → ℝ) :
    mseLoss target pred =
      (1 / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin d, (target k i - pred k i) ^ 2 := rfl

/-- Nonnegativity of `mseLoss`. -/
theorem mseLoss_nonneg {N d : ℕ} (target pred : Fin N → Fin d → ℝ) :
    0 ≤ mseLoss target pred := by
  rw [mseLoss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Orthogonal POD-basis invariance of MSE loss (Section 5.2, L557)**: when
`Matrix.IsQOrthonormal 1 V₀`, the full-space MSE between `V₀ *ᵥ ze k` and `V₀ *ᵥ eHat k` equals
the reduced-coordinate MSE between `ze` and `eHat`. -/
theorem mseLoss_mulVec_eq_of_isQOrthonormal {N : ℕ} {V₀ : Matrix (Fin n) (Fin r₀) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) V₀)
    (ze eHat : Fin N → Fin r₀ → ℝ) :
    mseLoss (fun k ↦ V₀ *ᵥ ze k) (fun k ↦ V₀ *ᵥ eHat k) = mseLoss ze eHat := by
  rw [mseLoss_def, mseLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : ∀ i : Fin n, (V₀ *ᵥ ze k) i - (V₀ *ᵥ eHat k) i = (V₀ *ᵥ (ze k - eHat k)) i :=
    fun i ↦ by rw [Matrix.mulVec_sub]; rfl
  have hsub' : ∀ i : Fin r₀, ze k i - eHat k i = (ze k - eHat k) i := fun _ ↦ rfl
  simp_rw [hsub, hsub']
  have hsq : ∀ {m : ℕ} (v : Fin m → ℝ), ∑ i : Fin m, (v i) ^ 2 = Matrix.qNormSq 1 v := fun v ↦ by
    rw [Matrix.qNormSq_one]
    exact Finset.sum_congr rfl fun i _ ↦ sq (v i)
  rw [hsq, hsq (ze k - eHat k), hV.qNormSq_mulVec, Matrix.qNormSq_one]

/-- Weighted composite training loss `α₁ * loss₁ + α₂ * loss₂` for `POD-FFNN-e-decoder`
(Section 4, L335). -/
def weightedJointLoss (α₁ α₂ loss₁ loss₂ : ℝ) : ℝ :=
  α₁ * loss₁ + α₂ * loss₂

/-- Definitional expansion of `weightedJointLoss`. -/
theorem weightedJointLoss_def (α₁ α₂ loss₁ loss₂ : ℝ) :
    weightedJointLoss α₁ α₂ loss₁ loss₂ = α₁ * loss₁ + α₂ * loss₂ := rfl

/-- Nonnegativity of `weightedJointLoss` under nonnegative weights and losses. -/
theorem weightedJointLoss_nonneg {α₁ α₂ loss₁ loss₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hl₁ : 0 ≤ loss₁) (hl₂ : 0 ≤ loss₂) :
    0 ≤ weightedJointLoss α₁ α₂ loss₁ loss₂ :=
  add_nonneg (mul_nonneg hα₁ hl₁) (mul_nonneg hα₂ hl₂)

/-- Under strictly positive weights `0 < α₁`, `0 < α₂` and positive sample count `0 < N`, the
weighted joint MSE loss vanishes if and only if both the FFNN reduced-state predictions and the
e-decoder error predictions match their training targets identically. -/
theorem weightedJointLoss_eq_zero_iff {N r eDim : ℕ} (hN : 0 < N) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (zTarget zPred : Fin N → Fin r → ℝ)
    (eTarget ePred : Fin N → Fin eDim → ℝ) :
    weightedJointLoss α₁ α₂ (mseLoss zTarget zPred) (mseLoss eTarget ePred) = 0 ↔
      zPred = zTarget ∧ ePred = eTarget := by
  have hl₁ : 0 ≤ mseLoss zTarget zPred := mseLoss_nonneg zTarget zPred
  have hl₂ : 0 ≤ mseLoss eTarget ePred := mseLoss_nonneg eTarget ePred
  rw [weightedJointLoss_def, add_eq_zero_iff_of_nonneg (mul_nonneg hα₁.le hl₁)
    (mul_nonneg hα₂.le hl₂), mul_eq_zero, mul_eq_zero, or_iff_right hα₁.ne',
    or_iff_right hα₂.ne']
  have hmse_zero : ∀ {d : ℕ} (y yHat : Fin N → Fin d → ℝ),
      mseLoss y yHat = 0 ↔ yHat = y := fun y yHat ↦ by
    have hNne : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
    rw [mseLoss_def, mul_eq_zero, or_iff_right hNne,
      Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _]
    constructor
    · intro h
      ext k i
      have hk := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _) |>.mp
        (h k (Finset.mem_univ k)) i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hk]
    · intro h; subst h; simp
  rw [hmse_zero, hmse_zero]

/-- Quadratic tensor-correction ROM from Remark 4.1 (`\label{sec:non-intrusive}`, L346–348):
$\hat{u}(\mathbf{x}, \mu) = V \hat{z}(\mathbf{x}, \mu) +
\hat{z}(\mathbf{x}, \mu)^{\mathsf{T}} C(\Phi, \mu) \hat{z}(\mathbf{x}, \mu)$,
where each spatial component `i` applies the bilinear form `z ↦ zᵀ Cᵢ z`. -/
def quadraticTensorCorrection (V : Matrix (Fin n) (Fin r) ℝ)
    (C : Fin n → Matrix (Fin r) (Fin r) ℝ) (zHat : Fin r → ℝ) : Fin n → ℝ :=
  V *ᵥ zHat + fun i ↦ dotProduct zHat (C i *ᵥ zHat)

/-- Definitional expansion of `quadraticTensorCorrection`. -/
theorem quadraticTensorCorrection_def (V : Matrix (Fin n) (Fin r) ℝ)
    (C : Fin n → Matrix (Fin r) (Fin r) ℝ) (zHat : Fin r → ℝ) :
    quadraticTensorCorrection V C zHat =
      V *ᵥ zHat + fun i ↦ dotProduct zHat (C i *ᵥ zHat) := rfl

/-- Identification of `quadraticTensorCorrection` as a quadratic instance of `hybridRomApprox`. -/
theorem quadraticTensorCorrection_eq_hybridRomApprox (V : Matrix (Fin n) (Fin r) ℝ)
    (C : Fin n → Matrix (Fin r) (Fin r) ℝ) (zHat : Fin r → ℝ) :
    quadraticTensorCorrection V C zHat =
      hybridRomApprox V (fun z ↦ fun i ↦ dotProduct z (C i *ᵥ z)) zHat := rfl

end NonIntrusivePodFfnn

/-! ### 3. Trajectory Error Metrics and 1D/2D Inviscid Burgers' Benchmarks (Section 5) -/

section BenchmarksAndMetrics

/-- Trajectory relative `ℓ²` error metric across `Nt` time steps (Section 5, L358):
$\epsilon(\mu) =
\left(\sum_{i=1}^{N_t} \|\mathbf{u}(t_i, \mu) - \tilde{\mathbf{u}}(t_i, \mu)\|_2\right) /
\left(\sum_{i=1}^{N_t} \|\mathbf{u}(t_i, \mu)\|_2\right)$.
Meaningful normalization requires a nontrivial reference trajectory
(`0 < ∑ i, l2GridNorm (u i)`). -/
noncomputable def trajectoryRelL2Error {Nt n : ℕ} (u uTilde : Fin Nt → Fin n → ℝ) : ℝ :=
  (∑ i : Fin Nt, NumericalAnalysis.l2GridNorm (u i - uTilde i)) /
    (∑ i : Fin Nt, NumericalAnalysis.l2GridNorm (u i))

/-- Definitional expansion of `trajectoryRelL2Error`. -/
theorem trajectoryRelL2Error_def {Nt n : ℕ} (u uTilde : Fin Nt → Fin n → ℝ) :
    trajectoryRelL2Error u uTilde =
      (∑ i : Fin Nt, NumericalAnalysis.l2GridNorm (u i - uTilde i)) /
        (∑ i : Fin Nt, NumericalAnalysis.l2GridNorm (u i)) := rfl

/-- Nonnegativity of `trajectoryRelL2Error`. -/
theorem trajectoryRelL2Error_nonneg {Nt n : ℕ} (u uTilde : Fin Nt → Fin n → ℝ) :
    0 ≤ trajectoryRelL2Error u uTilde :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ NumericalAnalysis.l2GridNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ NumericalAnalysis.l2GridNorm_nonneg _)

/-- Reflexivity: `trajectoryRelL2Error u u = 0`. -/
@[simp, grind =]
theorem trajectoryRelL2Error_self {Nt n : ℕ} (u : Fin Nt → Fin n → ℝ) :
    trajectoryRelL2Error u u = 0 := by
  rw [trajectoryRelL2Error_def]
  simp

/-- Comparison theorem: if `uTilde₁` has pointwise-in-time smaller or equal `ℓ²` error than
`uTilde₂` relative to `u`, then `trajectoryRelL2Error u uTilde₁ ≤ trajectoryRelL2Error u uTilde₂`.
-/
theorem trajectoryRelL2Error_le_of_pointwise_le {Nt n : ℕ} (u uTilde₁ uTilde₂ : Fin Nt → Fin n → ℝ)
    (hle : ∀ i : Fin Nt,
      NumericalAnalysis.l2GridNorm (u i - uTilde₁ i) ≤
        NumericalAnalysis.l2GridNorm (u i - uTilde₂ i)) :
    trajectoryRelL2Error u uTilde₁ ≤ trajectoryRelL2Error u uTilde₂ := by
  rw [trajectoryRelL2Error_def, trajectoryRelL2Error_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hle i)
    (Finset.sum_nonneg fun _ _ ↦ NumericalAnalysis.l2GridNorm_nonneg _)

/-- Maximum relative `ℓ²` error $\epsilon_{\max} = \max_{\mu \in \mathcal{P}_{\mathrm{test}}}
\epsilon(\mu)$ over a nonempty finite test parameter set `Ptest` (Section 5, L360). -/
noncomputable def maxTestRelL2Error {P : Type*} {Nt n : ℕ}
    (Ptest : Finset P) (hP : Ptest.Nonempty) (u uTilde : P → Fin Nt → Fin n → ℝ) : ℝ :=
  Ptest.sup' hP fun μ ↦ trajectoryRelL2Error (u μ) (uTilde μ)

/-- Definitional expansion of `maxTestRelL2Error`. -/
theorem maxTestRelL2Error_def {P : Type*} {Nt n : ℕ}
    (Ptest : Finset P) (hP : Ptest.Nonempty) (u uTilde : P → Fin Nt → Fin n → ℝ) :
    maxTestRelL2Error Ptest hP u uTilde =
      Ptest.sup' hP fun μ ↦ trajectoryRelL2Error (u μ) (uTilde μ) := rfl

/-- Every test parameter `μ ∈ Ptest` satisfies
`trajectoryRelL2Error (u μ) (uTilde μ) ≤ maxTestRelL2Error Ptest hP u uTilde`. -/
theorem trajectoryRelL2Error_le_maxTestRelL2Error {P : Type*} {Nt n : ℕ}
    {Ptest : Finset P} (hP : Ptest.Nonempty) (u uTilde : P → Fin Nt → Fin n → ℝ)
    {μ : P} (hμ : μ ∈ Ptest) :
    trajectoryRelL2Error (u μ) (uTilde μ) ≤ maxTestRelL2Error Ptest hP u uTilde :=
  Finset.le_sup' (fun ν ↦ trajectoryRelL2Error (u ν) (uTilde ν)) hμ

/-- Nonnegativity of `maxTestRelL2Error`. -/
theorem maxTestRelL2Error_nonneg {P : Type*} {Nt n : ℕ}
    (Ptest : Finset P) (hP : Ptest.Nonempty) (u uTilde : P → Fin Nt → Fin n → ℝ) :
    0 ≤ maxTestRelL2Error Ptest hP u uTilde := by
  let ⟨μ₀, hμ₀⟩ := hP
  exact (trajectoryRelL2Error_nonneg (u μ₀) (uTilde μ₀)).trans
    (trajectoryRelL2Error_le_maxTestRelL2Error hP u uTilde hμ₀)

/-- Parametrized initial condition for the 1D inviscid Burgers' equation (Section 5.1, L378–383):
$u(x, 0; \mu) = 1 + \frac{\mu}{2} \sin(2\pi x - \pi/2) + 1$ for $0 \le x \le 1$, and $1$
otherwise. -/
noncomputable def burgers1dInitCond (μ x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 then 1 + (μ / 2) * Real.sin (2 * Real.pi * x - Real.pi / 2) + 1 else 1

/-- Definitional expansion of `burgers1dInitCond`. -/
theorem burgers1dInitCond_def (μ x : ℝ) :
    burgers1dInitCond μ x =
      if 0 ≤ x ∧ x ≤ 1 then 1 + (μ / 2) * Real.sin (2 * Real.pi * x - Real.pi / 2) + 1 else 1 :=
  rfl

/-- Evaluation of `burgers1dInitCond` at `x = 0`: `2 - μ / 2`. -/
theorem burgers1dInitCond_zero (μ : ℝ) : burgers1dInitCond μ 0 = 2 - μ / 2 := by
  have hcond : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := ⟨le_rfl, zero_le_one⟩
  simp only [burgers1dInitCond_def, hcond, and_self, ↓reduceIte, mul_zero, zero_sub,
    Real.sin_neg, Real.sin_pi_div_two]
  ring

/-- Evaluation of `burgers1dInitCond` at the midpoint `x = 1 / 2`: `2 + μ / 2`. -/
theorem burgers1dInitCond_half (μ : ℝ) : burgers1dInitCond μ (1 / 2) = 2 + μ / 2 := by
  have hcond : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
  have hang : 2 * Real.pi * (1 / 2 : ℝ) - Real.pi / 2 = Real.pi / 2 := by ring
  simp only [burgers1dInitCond_def, hcond, and_self, ↓reduceIte, hang, Real.sin_pi_div_two]
  ring

/-- Evaluation of `burgers1dInitCond` at `x = 1`: `2 - μ / 2`. -/
theorem burgers1dInitCond_one (μ : ℝ) : burgers1dInitCond μ 1 = 2 - μ / 2 := by
  have hcond : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
  have hang : 2 * Real.pi * (1 : ℝ) - Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  simp only [burgers1dInitCond_def, hcond, and_self, ↓reduceIte, hang, Real.sin_add_pi,
    Real.sin_pi_div_two]
  ring

/-- Evaluation of `burgers1dInitCond` outside `[0, 1]` (`1 < x`): identically `1`. -/
theorem burgers1dInitCond_of_gt_one (μ : ℝ) {x : ℝ} (hx : 1 < x) :
    burgers1dInitCond μ x = 1 := by
  have hcond : ¬ ((0 : ℝ) ≤ x ∧ x ≤ 1) := fun h ↦ not_le_of_gt hx h.2
  simp only [burgers1dInitCond_def, hcond, ↓reduceIte]

/-- Strictly positive lower bound on `burgers1dInitCond μ x` for every `μ ∈ [0.9, 1.1]` and `x : ℝ`.
-/
theorem burgers1dInitCond_pos {μ : ℝ} (hμ0 : (0.9 : ℝ) ≤ μ) (hμ1 : μ ≤ 1.1) (x : ℝ) :
    0 < burgers1dInitCond μ x := by
  rw [burgers1dInitCond_def]
  split_ifs
  · have hsin : -1 ≤ Real.sin (2 * Real.pi * x - Real.pi / 2) := Real.neg_one_le_sin _
    have hmul : -(μ / 2) ≤ (μ / 2) * Real.sin (2 * Real.pi * x - Real.pi / 2) := by
      nlinarith
    linarith
  · exact zero_lt_one

/-- Backward finite-difference semi-discretization of the 2D inviscid Burgers' system on
$\Omega = [0, L_x] \times [0, L_y]$ with `nx × ny` interior grid cells and two velocity components
`(u_x, u_y)` packed into `Fin (2 * (nx * ny)) → ℝ` (Section 5.2, L492–519), parameterized by
`μ = (μ₁, μ₂)` where `μ₁` prescribes the left-boundary inflow `u_x(0, y, t; μ) = μ₁` on `Γ₁` and
`μ₂` controls the exponential source term `0.02 * exp(μ₂ * x)`. -/
noncomputable def burgers2dFom (nx ny : ℕ) (Lx Ly : ℝ) : ParametricOde (ℝ × ℝ) (2 * (nx * ny)) where
  E := fun _ ↦ (1 : Matrix (Fin (2 * (nx * ny))) (Fin (2 * (nx * ny))) ℝ)
  A := fun _ ↦ 0
  f := fun state _ idx ↦
    let dx : ℝ := Lx / (nx + 1 : ℕ)
    let dy : ℝ := Ly / (ny + 1 : ℕ)
    let split := finProdFinEquiv.symm idx
    let comp : Fin 2 := split.1
    let cell := finProdFinEquiv.symm split.2
    let ix : Fin nx := cell.1
    let iy : Fin ny := cell.2
    let ux (cx : Fin nx) (cy : Fin ny) : ℝ :=
      state (finProdFinEquiv ((0 : Fin 2), finProdFinEquiv (cx, cy)))
    let uy (cx : Fin nx) (cy : Fin ny) : ℝ :=
      state (finProdFinEquiv ((1 : Fin 2), finProdFinEquiv (cx, cy)))
    let uxc := ux ix iy
    let uyc := uy ix iy
    let uxm := if h : 0 < ix.1 then ux ⟨ix.1 - 1, by omega⟩ iy else 0
    let uym := if h : 0 < iy.1 then uy ix ⟨iy.1 - 1, by omega⟩ else 0
    let uxym := if h : 0 < iy.1 then ux ix ⟨iy.1 - 1, by omega⟩ else 0
    let uyxm := if h : 0 < ix.1 then uy ⟨ix.1 - 1, by omega⟩ iy else 0
    if comp = 0 then
      -((uxc ^ 2 - uxm ^ 2) / (2 * dx)) - ((uxc * uyc - uxym * uym) / (2 * dy))
    else
      -((uyc ^ 2 - uym ^ 2) / (2 * dy)) - ((uxc * uyc - uxm * uyxm) / (2 * dx))
  B := fun _ μ idx ↦
    let dx : ℝ := Lx / (nx + 1 : ℕ)
    let split := finProdFinEquiv.symm idx
    let comp : Fin 2 := split.1
    let cell := finProdFinEquiv.symm split.2
    let ix : Fin nx := cell.1
    let xCoord : ℝ := ((ix.1 + 1 : ℕ) : ℝ) * dx
    if comp = 0 then
      (0.02 : ℝ) * Real.exp (μ.2 * xCoord) + (if ix.1 = 0 then (μ.1 ^ 2) / (2 * dx) else 0)
    else
      0

/-- Exact state-space dimension `n = 248 × 248 × 2 = 123,008` of the 2D inviscid Burgers' FOM
in Section 5.2 (L518). -/
theorem burgers2dFom_dim_248 : 2 * (248 * 248) = 123008 := by decide

/-- Left-boundary inflow parameter sensitivity (`\label{sec:results}`, L518): at the first interior
column `ix = 0`, the boundary parameter `μ₁` enters the `u_x` source/boundary vector `B` with
exact inflow flux `(μ₁ ^ 2) / (2 * dx)`, while `u_y` entries of `B` vanish identically. -/
theorem burgers2dFom_B_inflow_boundary {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    (Lx Ly t μ₁ μ₂ : ℝ) :
    let dx : ℝ := Lx / (nx + 1 : ℕ)
    let idx0 : Fin (2 * (nx * ny)) :=
      finProdFinEquiv ((0 : Fin 2), finProdFinEquiv (⟨0, hnx⟩, ⟨0, hny⟩))
    let idx1 : Fin (2 * (nx * ny)) :=
      finProdFinEquiv ((1 : Fin 2), finProdFinEquiv (⟨0, hnx⟩, ⟨0, hny⟩))
    (burgers2dFom nx ny Lx Ly).B t (μ₁, μ₂) idx0 -
        (burgers2dFom nx ny Lx Ly).B t (0, μ₂) idx0 = (μ₁ ^ 2) / (2 * dx) ∧
      (burgers2dFom nx ny Lx Ly).B t (μ₁, μ₂) idx1 = 0 := by
  dsimp only [burgers2dFom]
  simp only [Equiv.symm_apply_apply, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero,
    Fin.one_eq_zero_iff]
  refine ⟨by ring, rfl⟩

/-- Non-vacuity witness for `burgers2dFom`: on a `2 × 2` interior grid (`n = 8` degrees of freedom)
on `[0, 100]^2` at `μ = (5, 0.02)`, `burgers2dFom` has identity descriptor matrix `E = 1`, zero
linear matrix `A = 0`, nontrivial nonlinear flux `f` on non-uniform states, and strictly positive
boundary/source vector `B`. -/
theorem burgers2dFom_nondegenerate :
    let M : ParametricOde (ℝ × ℝ) (2 * (2 * 2)) := burgers2dFom 2 2 100 100
    let μ : ℝ × ℝ := (5, 0.02)
    M.E μ = 1 ∧ M.A μ = 0 ∧
      M.B 0 μ ≠ 0 ∧ M.f (fun i ↦ (i.1 : ℝ)) μ ≠ 0 := by
  dsimp only
  let M : ParametricOde (ℝ × ℝ) (2 * (2 * 2)) := burgers2dFom 2 2 100 100
  let μ : ℝ × ℝ := (5, 0.02)
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro hB
    let idx0 : Fin (2 * (2 * 2)) := finProdFinEquiv ((0 : Fin 2), finProdFinEquiv (0, 0))
    have h0 := congrFun hB idx0
    simp only [burgers2dFom, idx0, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte,
      Pi.zero_apply] at h0
    have hexp : 0 < (0.02 : ℝ) * Real.exp (0.02 * (((0 + 1 : ℕ) : ℝ) * (100 / (2 + 1 : ℕ)))) :=
      mul_pos (by norm_num) (Real.exp_pos _)
    have hsq : 0 < (5 : ℝ) ^ 2 / (2 * (100 / (2 + 1 : ℕ))) := by norm_num
    linarith
  · intro hf
    let idx1 : Fin (2 * (2 * 2)) := finProdFinEquiv ((0 : Fin 2), finProdFinEquiv (1, 0))
    have h1 := congrFun hf idx1
    simp only [burgers2dFom, idx1, Equiv.symm_apply_apply, ↓reduceIte, Pi.zero_apply] at h1
    norm_num [finProdFinEquiv] at h1

end BenchmarksAndMetrics

end Papers.arxiv_2605_29769
