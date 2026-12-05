module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.FixedPoint
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# M-Matrix Sensitivity and Implicit-Function Smoothness for the Resolvent System

M-matrix extremum invertibility and comparison lemmas, resolvent coupling matrices and vectors,
block Jacobian invertibility, implicit-function `C^∞` smoothness, exact sensitivity ODE, and
two-sided derivative bounds for `(resolventDelta, resolventDeltaTilde)` (Appendix A, eqs. (66),
(73)–(80), and (82) of Hongru Li et al., *Task-Oriented Precoding for Edge Inference over
Large-Scale MIMO Systems*, `arXiv:2607.17877v1`), formalized with standard Lean axioms.

## Main definitions

* `resolventVec`: normalized trace vector `M_k⁻¹ Re Tr(Ω_k Θ²)`.
* `resolventCoupling`: coupling matrix `M_k⁻¹ Re Tr(Ω_k Θ₁ Ω_l Θ₂)`.
* `resolventBlockJacobianCLM`: block Jacobian operator of the fixed-point residual map.
* `fpImplicitMap`: fixed-point residual map
  `(z, (δ, δtilde)) ↦ (δ - fpStepReceive Ω M z δtilde, δtilde - fpStepTransmit Ωtilde M z δ)`.

## Main results

1. **General M-matrix extremum lemmas**:
   `abs_le_of_le_mulVec_add`, `abs_mulVec_le_of_one_sub_nonneg`,
   `nonneg_mulVec_of_one_sub_nonneg`, `isUnit_one_sub_of_nonneg_mulVec_lt`.
2. **Coupling matrices and vectors**:
   `resolventCoupling_nonneg`, `abs_resolventCoupling_le`, `abs_resolventCoupling_mul_le`,
   `resolventVec_pos`.
3. **M-matrix identity and block Jacobian invertibility**:
   `inv_neg_smul_resolventDelta_eq`, `one_sub_sq_mul_resolventCoupling_mulVec_delta`,
   `isUnit_one_sub_sq_mul_resolventCoupling`, `isInvertible_resolventBlockJacobian`.
4. **Implicit-function smoothness, sensitivity ODE, and derivative bounds**:
   `continuousAt_resolventDeltaPair`, `contDiffAt_resolventDeltaPair`,
   `hasDerivAt_resolventDelta`, `hasDerivAt_resolventDeltaTilde`, `resolventDelta_ode`,
   `resolventDelta_deriv_bounds`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Filter Set
open scoped BigOperators ComplexOrder ContDiff Matrix MatrixOrder Matrix.Norms.L2Operator
  Topology

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instSensMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. General M-Matrix Extremum Lemmas -/

/-- Entrywise extremum bound for sub-M-matrix inequalities: if `0 ≤ R`, `w > 0`, `R *ᵥ w < w`,
`|u k| ≤ (R *ᵥ (|u ·|)) k + |b k|`, and `|b k| ≤ C * ((1 - R) *ᵥ w) k`, then `|u k| ≤ C * w k`. -/
theorem abs_le_of_le_mulVec_add {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ}
    (hR : ∀ i j, 0 ≤ R i j) {w u b : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hRw : ∀ k, (R *ᵥ w) k < w k) {C : ℝ}
    (hu : ∀ k, |u k| ≤ (R *ᵥ fun j ↦ |u j|) k + |b k|)
    (hb : ∀ k, |b k| ≤ C * ((1 - R) *ᵥ w) k) :
    ∀ k, |u k| ≤ C * w k := by
  intro k
  let r : Fin K → ℝ := fun j ↦ |u j| / w j
  let M : ℝ := Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ r
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨k, Finset.mem_univ k⟩ r
  have hle : ∀ j, |u j| ≤ M * w j :=
    fun j ↦ (div_le_iff₀ (hw j)).mp (Finset.le_sup' r (Finset.mem_univ j))
  have hk₀_eq : |u k₀| = M * w k₀ := by
    have hM : M = |u k₀| / w k₀ := hk₀
    rw [hM, div_mul_cancel₀ _ (hw k₀).ne']
  have h1Rw_pos : 0 < ((1 - R) *ᵥ w) k₀ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    exact sub_pos.mpr (hRw k₀)
  have hMC : M ≤ C := by
    by_contra! hlt
    have hRu : (R *ᵥ fun j ↦ |u j|) k₀ ≤ M * (R *ᵥ w) k₀ := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        have := mul_le_mul_of_nonneg_left (hle j) (hR k₀ j); linarith
    have hbound : M * w k₀ ≤ M * (R *ᵥ w) k₀ + C * ((1 - R) *ᵥ w) k₀ := by
      linarith [hu k₀, hb k₀, hRu, hk₀_eq]
    have h1 : C * ((1 - R) *ᵥ w) k₀ < M * ((1 - R) *ᵥ w) k₀ :=
      mul_lt_mul_of_pos_right hlt h1Rw_pos
    have h2 : ((1 - R) *ᵥ w) k₀ = w k₀ - (R *ᵥ w) k₀ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rw [h2] at h1 hbound
    linarith
  exact (hle k).trans (mul_le_mul_of_nonneg_right hMC (hw k).le)

/-- Entrywise extremum bound for M-matrix systems `(1 - R) *ᵥ u = b`. -/
theorem abs_mulVec_le_of_one_sub_nonneg {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ}
    (hR : ∀ i j, 0 ≤ R i j) {w u b : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hRw : ∀ k, (R *ᵥ w) k < w k) {C : ℝ} (hu : (1 - R) *ᵥ u = b)
    (hb : ∀ k, |b k| ≤ C * ((1 - R) *ᵥ w) k) :
    ∀ k, |u k| ≤ C * w k := by
  refine abs_le_of_le_mulVec_add hR hw hRw (fun k ↦ ?_) hb
  have huk : u k = (R *ᵥ u) k + b k := by
    have hk := congrFun hu k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hk
    linarith
  rw [huk]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hR k j)]

/-- M-matrix monotonicity (inverse positivity): if `0 ≤ R`, `w > 0`, `(1 - R) *ᵥ w > 0`, and
`(1 - R) *ᵥ u ≥ 0`, then `u ≥ 0`. -/
theorem nonneg_mulVec_of_one_sub_nonneg {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ}
    (hR : ∀ i j, 0 ≤ R i j) {w u : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hRw : ∀ k, 0 < ((1 - R) *ᵥ w) k) (hu : ∀ k, 0 ≤ ((1 - R) *ᵥ u) k) :
    ∀ k, 0 ≤ u k := by
  intro k
  let r : Fin K → ℝ := fun j ↦ (-u j) / w j
  let M : ℝ := Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ r
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨k, Finset.mem_univ k⟩ r
  have hle : ∀ j, -u j ≤ M * w j :=
    fun j ↦ (div_le_iff₀ (hw j)).mp (Finset.le_sup' r (Finset.mem_univ j))
  have hk₀_eq : -u k₀ = M * w k₀ := by
    have hM : M = (-u k₀) / w k₀ := hk₀
    rw [hM, div_mul_cancel₀ _ (hw k₀).ne']
  have hM0 : M ≤ 0 := by
    by_contra! hpos
    have hRu : -(R *ᵥ u) k₀ ≤ M * (R *ᵥ w) k₀ := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        have := mul_le_mul_of_nonneg_left (hle j) (hR k₀ j); linarith
    have huk₀ : -u k₀ ≤ -(R *ᵥ u) k₀ := by
      have hk := hu k₀; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hk; linarith
    have hRw_lt : (R *ᵥ w) k₀ < w k₀ := by
      have hk := hRw k₀; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hk; linarith
    have hstrict : M * (R *ᵥ w) k₀ < M * w k₀ := mul_lt_mul_of_pos_left hRw_lt hpos
    linarith
  have hk_neg : -u k ≤ 0 := (hle k).trans (mul_nonpos_of_nonpos_of_nonneg hM0 (hw k).le)
  linarith

/-- If `R ≥ 0` and `R *ᵥ w < w` for some strictly positive weight `w`, then `1 - R` is invertible.
-/
theorem isUnit_one_sub_of_nonneg_mulVec_lt {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ}
    (hR : ∀ i j, 0 ≤ R i j) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hRw : ∀ k, (R *ᵥ w) k < w k) : IsUnit (1 - R) := by
  have hker : LinearMap.ker (1 - R).mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    have h0 := abs_mulVec_le_of_one_sub_nonneg hR hw hRw (C := 0) hu (fun _ ↦ by simp)
    rw [Submodule.mem_bot]
    ext k
    simpa [abs_nonpos_iff] using h0 k
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker
  have hinv_lin : (1 - R).mulVecLin ∘ₗ ↑u⁻¹ = LinearMap.id ∧
      ↑u⁻¹ ∘ₗ (1 - R).mulVecLin = LinearMap.id := by
    rw [← hu]; exact ⟨u.mul_inv, u.inv_mul⟩
  let B : Matrix (Fin K) (Fin K) ℝ := (Matrix.toLin' (R := ℝ)).symm ↑u⁻¹
  have hB : Matrix.toLin' B = ↑u⁻¹ := (Matrix.toLin' (R := ℝ)).apply_symm_apply _
  refine ⟨⟨1 - R, B, ?_, ?_⟩, rfl⟩
  · ext i j
    have hx := congrFun (congrArg
      (fun f : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ) ↦ f (Pi.single j 1)) hinv_lin.1) i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ← hB, Matrix.toLin'_apply,
      Matrix.mulVecLin_apply] at hx
    have hmul : ((1 - R) *ᵥ (B *ᵥ Pi.single j 1)) i = ((1 - R) * B) i j := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
    rw [hmul] at hx
    simpa [Matrix.one_apply, Pi.single_apply] using hx
  · ext i j
    have hx := congrFun (congrArg
      (fun f : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ) ↦ f (Pi.single j 1)) hinv_lin.2) i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ← hB, Matrix.toLin'_apply,
      Matrix.mulVecLin_apply] at hx
    have hmul : (B *ᵥ ((1 - R) *ᵥ Pi.single j 1)) i = (B * (1 - R)) i j := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
    rw [hmul] at hx
    simpa [Matrix.one_apply, Pi.single_apply] using hx

/-! ### 2. Coupling Matrices and Vectors -/

/-- Normalized trace vector `[v]_k = M_k⁻¹ Re Tr(Ω_k Θ²)` in the sensitivity system. -/
def resolventVec {K : ℕ} {ιr : Type*} [Fintype ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (M : Fin K → ℕ) (Θ : Matrix ιr ιr ℂ) (k : Fin K) : ℝ :=
  (M k : ℝ)⁻¹ * (Ω k * Θ * Θ).trace.re

/-- Definitional equality for `resolventVec`. -/
theorem resolventVec_def {K : ℕ} {ιr : Type*} [Fintype ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (M : Fin K → ℕ) (Θ : Matrix ιr ιr ℂ) :
    resolventVec Ω M Θ = fun k ↦ (M k : ℝ)⁻¹ * (Ω k * Θ * Θ).trace.re := by rfl

/-- Coordinatewise evaluation of `resolventVec`. -/
@[simp]
theorem resolventVec_apply {K : ℕ} {ιr : Type*} [Fintype ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (M : Fin K → ℕ) (Θ : Matrix ιr ιr ℂ) (k : Fin K) :
    resolventVec Ω M Θ k = (M k : ℝ)⁻¹ * (Ω k * Θ * Θ).trace.re := by rfl

/-- Resolvent coupling matrix `[Γ]_{k,l} = M_k⁻¹ Re Tr(Ω_k Θ₁ Ω_l Θ₂)`. -/
def resolventCoupling {K : ℕ} {ιr : Type*} [Fintype ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (M : Fin K → ℕ) (Θ₁ Θ₂ : Matrix ιr ιr ℂ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k l ↦ (M k : ℝ)⁻¹ * (Ω k * Θ₁ * Ω l * Θ₂).trace.re

/-- Definitional equality for `resolventCoupling`. -/
theorem resolventCoupling_def {K : ℕ} {ιr : Type*} [Fintype ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (M : Fin K → ℕ) (Θ₁ Θ₂ : Matrix ιr ιr ℂ) :
    resolventCoupling Ω M Θ₁ Θ₂ =
      Matrix.of fun k l ↦ (M k : ℝ)⁻¹ * (Ω k * Θ₁ * Ω l * Θ₂).trace.re := by rfl

/-- Entrywise evaluation of `resolventCoupling`. -/
@[simp]
theorem resolventCoupling_apply {K : ℕ} {ιr : Type*} [Fintype ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (M : Fin K → ℕ) (Θ₁ Θ₂ : Matrix ιr ιr ℂ) (k l : Fin K) :
    resolventCoupling Ω M Θ₁ Θ₂ k l =
      (M k : ℝ)⁻¹ * (Ω k * Θ₁ * Ω l * Θ₂).trace.re := by rfl

/-- Nonnegativity of the diagonal resolvent coupling matrix `resolventCoupling Ω M Θ Θ`. -/
theorem resolventCoupling_nonneg {K : ℕ} {ιr : Type*} [Fintype ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    (M : Fin K → ℕ) {Θ : Matrix ιr ιr ℂ} (hΘ : Θ.PosSemidef) (k l : Fin K) :
    0 ≤ resolventCoupling Ω M Θ Θ k l := by
  classical
  let S := CFC.sqrt Θ
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Θ)).isHermitian.eq
  have hSS : S * S = Θ := CFC.sqrt_mul_sqrt_self Θ hΘ.nonneg
  have hSk : (S * Ω k * S).PosSemidef := by
    simpa only [hSh] using (hΩ k).mul_mul_conjTranspose_same S
  have hSl : (S * Ω l * S).PosSemidef := by
    simpa only [hSh] using (hΩ l).mul_mul_conjTranspose_same S
  have htr : ((S * Ω k * S) * (S * Ω l * S)).trace = (Ω k * Θ * Ω l * Θ).trace := by
    calc ((S * Ω k * S) * (S * Ω l * S)).trace
        = (S * ((Ω k * (S * S) * Ω l) * S)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Ω k * (S * S) * Ω l) * (S * S)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Ω k * Θ * Ω l * Θ).trace := by rw [hSS]
  rw [resolventCoupling_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  rw [← htr]
  exact hSk.re_trace_mul_nonneg hSl

/-- Cauchy–Schwarz bound for mixed resolvent couplings (`appendix-de-proof.tex` eq. (82)). -/
theorem abs_resolventCoupling_le {K : ℕ} {ιr : Type*} [Fintype ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    (M : Fin K → ℕ) {Θ₁ Θ₂ : Matrix ιr ιr ℂ} (hΘ₁ : Θ₁.PosSemidef) (hΘ₂ : Θ₂.PosSemidef)
    (k l : Fin K) :
    |resolventCoupling Ω M Θ₁ Θ₂ k l| ≤
      Real.sqrt (resolventCoupling Ω M Θ₁ Θ₁ k l * resolventCoupling Ω M Θ₂ Θ₂ k l) := by
  classical
  let Sk := CFC.sqrt (Ω k)
  let Sl := CFC.sqrt (Ω l)
  have hSkh : Skᴴ = Sk := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ω k))).isHermitian.eq
  have hSlh : Slᴴ = Sl := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ω l))).isHermitian.eq
  have hSk2 : Sk * Sk = Ω k := CFC.sqrt_mul_sqrt_self (Ω k) (hΩ k).nonneg
  have hSl2 : Sl * Sl = Ω l := CFC.sqrt_mul_sqrt_self (Ω l) (hΩ l).nonneg
  have htr_id : ∀ {A B : Matrix ιr ιr ℂ}, A.IsHermitian → B.IsHermitian →
      ((Sk * B * Sl)ᴴ * (Sk * A * Sl)).trace = (Ω k * A * Ω l * B).trace := by
    intro A B _ hB
    calc ((Sk * B * Sl)ᴴ * (Sk * A * Sl)).trace
        = ((Sk * A * Sl) * (Sl * B * Sk)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.conjTranspose_mul, hSkh, hSlh, hB.eq,
              Matrix.mul_assoc]
      _ = (Sk * (A * (Sl * Sl) * B * Sk)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * (Sl * Sl) * B) * (Sk * Sk)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Ω k * A * Ω l * B).trace := by
          rw [hSl2, hSk2, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  set X : Matrix ιr ιr ℂ := Sk * Θ₁ * Sl
  set Y : Matrix ιr ιr ℂ := Sk * Θ₂ * Sl
  have hnorm : |(Yᴴ * X).trace.re| ≤ ∑ i : ιr, ∑ j : ιr, ‖Y i j‖ * ‖X i j‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have htr : (Yᴴ * X).trace = ∑ i : ιr, ∑ j : ιr, star (Y i j) * X i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_comm
    rw [htr]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [norm_mul, norm_star]
  have hcs : (∑ p : ιr × ιr, ‖Y p.1 p.2‖ * ‖X p.1 p.2‖) ^ 2 ≤
      (∑ p : ιr × ιr, ‖Y p.1 p.2‖ ^ 2) * (∑ p : ιr × ιr, ‖X p.1 p.2‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  simp only [Fintype.sum_prod_type] at hcs
  have hsum_sq : ∑ i : ιr, ∑ j : ιr, ‖Y i j‖ * ‖X i j‖ =
      Real.sqrt ((∑ i : ιr, ∑ j : ιr, ‖Y i j‖ * ‖X i j‖) ^ 2) :=
    (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
  have htr_cs : |(Ω k * Θ₁ * Ω l * Θ₂).trace.re| ≤
      Real.sqrt ((Ω k * Θ₁ * Ω l * Θ₁).trace.re * (Ω k * Θ₂ * Ω l * Θ₂).trace.re) := by
    rw [← htr_id hΘ₁.isHermitian hΘ₂.isHermitian, ← htr_id hΘ₁.isHermitian hΘ₁.isHermitian,
      ← htr_id hΘ₂.isHermitian hΘ₂.isHermitian]
    refine hnorm.trans ?_
    rw [hsum_sq]
    refine Real.sqrt_le_sqrt (hcs.trans_eq ?_)
    rw [← Matrix.re_trace_conjTranspose_mul_self_eq_sum Y,
      ← Matrix.re_trace_conjTranspose_mul_self_eq_sum X, mul_comm]
    rfl
  have hM_nn : (0 : ℝ) ≤ (M k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [resolventCoupling_apply, resolventCoupling_apply, resolventCoupling_apply,
    abs_mul, abs_of_nonneg hM_nn]
  calc (M k : ℝ)⁻¹ * |(Ω k * Θ₁ * Ω l * Θ₂).trace.re|
      ≤ (M k : ℝ)⁻¹ *
          Real.sqrt ((Ω k * Θ₁ * Ω l * Θ₁).trace.re * (Ω k * Θ₂ * Ω l * Θ₂).trace.re) :=
        mul_le_mul_of_nonneg_left htr_cs hM_nn
    _ = Real.sqrt (((M k : ℝ)⁻¹) ^ 2 *
          ((Ω k * Θ₁ * Ω l * Θ₁).trace.re * (Ω k * Θ₂ * Ω l * Θ₂).trace.re)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM_nn]
    _ = Real.sqrt (((M k : ℝ)⁻¹ * (Ω k * Θ₁ * Ω l * Θ₁).trace.re) *
          ((M k : ℝ)⁻¹ * (Ω k * Θ₂ * Ω l * Θ₂).trace.re)) := by congr 1; ring

/-- Matrix-product Cauchy–Schwarz bound for mixed resolvent couplings
(`appendix-de-proof.tex` eq. (82)). -/
theorem abs_resolventCoupling_mul_le {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [Fintype ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (M : Fin K → ℕ)
    {Θ₁ Θ₂ : Matrix ιr ιr ℂ} (hΘ₁ : Θ₁.PosSemidef) (hΘ₂ : Θ₂.PosSemidef)
    {Φ₁ Φ₂ : Matrix ιt ιt ℂ} (hΦ₁ : Φ₁.PosSemidef) (hΦ₂ : Φ₂.PosSemidef)
    (k l : Fin K) :
    |(resolventCoupling Ω M Θ₁ Θ₂ * resolventCoupling Ωtilde M Φ₁ Φ₂) k l| ≤
      Real.sqrt ((resolventCoupling Ω M Θ₁ Θ₁ * resolventCoupling Ωtilde M Φ₁ Φ₁) k l *
        (resolventCoupling Ω M Θ₂ Θ₂ * resolventCoupling Ωtilde M Φ₂ Φ₂) k l) := by
  let a : Fin K → ℝ := fun m ↦
    resolventCoupling Ω M Θ₁ Θ₁ k m * resolventCoupling Ωtilde M Φ₁ Φ₁ m l
  let b : Fin K → ℝ := fun m ↦
    resolventCoupling Ω M Θ₂ Θ₂ k m * resolventCoupling Ωtilde M Φ₂ Φ₂ m l
  have ha : ∀ m, 0 ≤ a m := fun m ↦ mul_nonneg
    (resolventCoupling_nonneg hΩ M hΘ₁ k m)
    (resolventCoupling_nonneg hΩt M hΦ₁ m l)
  have hb : ∀ m, 0 ≤ b m := fun m ↦ mul_nonneg
    (resolventCoupling_nonneg hΩ M hΘ₂ k m)
    (resolventCoupling_nonneg hΩt M hΦ₂ m l)
  have hsum_ab : |(resolventCoupling Ω M Θ₁ Θ₂ * resolventCoupling Ωtilde M Φ₁ Φ₂) k l| ≤
      ∑ m : Fin K, Real.sqrt (a m) * Real.sqrt (b m) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul]
    have h1 := abs_resolventCoupling_le hΩ M hΘ₁ hΘ₂ k m
    have h2 := abs_resolventCoupling_le hΩt M hΦ₁ hΦ₂ m l
    refine (mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul (mul_nonneg (resolventCoupling_nonneg hΩ M hΘ₁ k m)
        (resolventCoupling_nonneg hΩ M hΘ₂ k m)),
      ← Real.sqrt_mul (ha m)]
    congr 1; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun m ↦ Real.sqrt (a m)) (fun m ↦ Real.sqrt (b m))
  have hsq_a : ∑ m : Fin K, (Real.sqrt (a m)) ^ 2 = ∑ m : Fin K, a m :=
    Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (ha m)
  have hsq_b : ∑ m : Fin K, (Real.sqrt (b m)) ^ 2 = ∑ m : Fin K, b m :=
    Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hb m)
  rw [hsq_a, hsq_b] at hcs
  refine hsum_ab.trans ?_
  have hsq_sum : ∑ m : Fin K, Real.sqrt (a m) * Real.sqrt (b m) =
      Real.sqrt ((∑ m : Fin K, Real.sqrt (a m) * Real.sqrt (b m)) ^ 2) :=
    (Real.sqrt_sq (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
  rw [hsq_sum]
  exact Real.sqrt_le_sqrt (hcs.trans_eq (by simp only [Matrix.mul_apply, a, b]))

private lemma smul_one_sq_le_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (_hΘ : Θ.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hcΘ : ((c : ℂ) • (1 : Matrix ι ι ℂ)) ≤ Θ) :
    (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ≤ Θ * Θ := by
  let P : Matrix ι ι ℂ := Θ - (c : ℂ) • 1
  have hP : P.PosSemidef := Matrix.le_iff.mp hcΘ
  have hΘ_eq : Θ = (c : ℂ) • 1 + P := (add_sub_cancel _ _).symm
  have hdiff : Θ * Θ - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      ((2 * c : ℝ) : ℂ) • P + P * Pᴴ := by
    rw [hΘ_eq, hP.isHermitian.eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  rw [Matrix.le_iff, hdiff, show ((2 * c : ℝ) : ℂ) • P = (2 * c) • P by
    ext i j; simp [Complex.real_smul]]
  exact (hP.smul (by linarith)).add (Matrix.posSemidef_self_mul_conjTranspose P)

private lemma trace_re_mul_sq_ge_of_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ωk Θ : Matrix ι ι ℂ} (hΩk : Ωk.PosSemidef) (hΘ : Θ.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (hcΘ : ((c : ℂ) • (1 : Matrix ι ι ℂ)) ≤ Θ) :
    c ^ 2 * Ωk.trace.re ≤ (Ωk * Θ * Θ).trace.re := by
  have hsub : (Θ * Θ - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    Matrix.le_iff.mp (smul_one_sq_le_mul_self hΘ hc hcΘ)
  have h := hΩk.re_trace_mul_nonneg hsub
  change 0 ≤ (Ωk * (Θ * Θ - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))).trace.re at h
  have htr : (Ωk * (Θ * Θ - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))).trace.re =
      (Ωk * Θ * Θ).trace.re - c ^ 2 * Ωk.trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Matrix.mul_assoc]
  rw [htr] at h
  linarith

/-- Strict positivity of `resolventVec` when `Ω k` is PSD with positive trace, `0 < M k`,
and `Θ` is positive definite. -/
theorem resolventVec_pos {K : ℕ} {ιr : Type*} [Fintype ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} {M : Fin K → ℕ} {Θ : Matrix ιr ιr ℂ} {k : Fin K}
    (hΩk : (Ω k).PosSemidef) (hΩ_tr : 0 < (Ω k).trace.re) (hMk : 0 < M k) (hΘ : Θ.PosDef) :
    0 < resolventVec Ω M Θ k := by
  classical
  have hne : Nonempty ιr := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : (Ω k).trace.re = 0 := by simp [Matrix.trace]
    linarith
  let lmin := hΘ.isHermitian.minEigenvalue
  have hl : 0 < lmin := hΘ.minEigenvalue_pos
  have hcΘ : ((lmin : ℂ) • (1 : Matrix ιr ιr ℂ)) ≤ Θ :=
    Matrix.le_iff.mpr hΘ.isHermitian.posSemidef_sub_minEigenvalue_smul_one
  have hlb := trace_re_mul_sq_ge_of_smul_one_le hΩk hΘ.isHermitian hl.le hcΘ
  have hpos : 0 < (Ω k * Θ * Θ).trace.re :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hl) hΩ_tr) hlb
  rw [resolventVec_apply]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hMk)) hpos

/-! ### 3. M-Matrix Identity and Block Jacobian Invertibility -/

private lemma inv_neg_smul_fpStepReceive_eq {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Fin K → Matrix ι ι ℂ} (hA : ∀ k, (A k).PosSemidef) (M : Fin K → ℕ)
    {z : ℝ} (_hz : z < 0) {a b : Fin K → ℝ} (hb : ∀ k, 0 ≤ b k)
    (ha : a = fpStepReceive A M z b) :
    (-z)⁻¹ • a = resolventVec A M (thetaReceive A z b) +
      resolventCoupling A M (thetaReceive A z b) (thetaReceive A z b) *ᵥ b := by
  let S : Matrix ι ι ℂ := 1 + ∑ l : Fin K, (b l : ℂ) • A l
  have hS : S.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun l _ ↦ by
      rw [show (b l : ℂ) • A l = b l • A l by ext i j; simp [Complex.real_smul]]
      exact (hA l).smul (hb l))
  have hSinvmul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hθS : thetaReceive A z b * S = (((-z)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [thetaReceive_def, Matrix.smul_mul, hSinvmul]
    congr 1; push_cast; ring
  have hθid : thetaReceive A z b * thetaReceive A z b +
      ∑ l : Fin K, (b l : ℂ) • (thetaReceive A z b * A l * thetaReceive A z b) =
      (((-z)⁻¹ : ℝ) : ℂ) • thetaReceive A z b := by
    calc thetaReceive A z b * thetaReceive A z b +
          ∑ l : Fin K, (b l : ℂ) • (thetaReceive A z b * A l * thetaReceive A z b)
        = (thetaReceive A z b * (1 + ∑ l : Fin K, (b l : ℂ) • A l)) * thetaReceive A z b := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Finset.mul_sum,
            Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (((-z)⁻¹ : ℝ) : ℂ) • thetaReceive A z b := by
          rw [hθS, Matrix.smul_mul, Matrix.one_mul]
  ext k
  have hk : a k = (M k : ℝ)⁻¹ * (A k * thetaReceive A z b).trace.re := by
    rw [ha, fpStepReceive_apply]
  have htr := congrArg (fun X : Matrix ι ι ℂ ↦ (M k : ℝ)⁻¹ * (A k * X).trace.re) hθid
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, mul_add,
    Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum] at htr
  have hterm : ∀ l : Fin K, (M k : ℝ)⁻¹ *
      (A k * ((b l : ℂ) • (thetaReceive A z b * A l * thetaReceive A z b))).trace.re =
      resolventCoupling A M (thetaReceive A z b) (thetaReceive A z b) k l * b l := fun l ↦ by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, resolventCoupling_apply]
    simp only [Matrix.mul_assoc]; ring
  have hrhs : (M k : ℝ)⁻¹ * (A k * ((((-z)⁻¹ : ℝ) : ℂ) • thetaReceive A z b)).trace.re =
      (-z)⁻¹ * a k := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hk]
    ring
  simp_rw [hterm] at htr
  rw [hrhs] at htr
  rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, resolventVec_apply, Matrix.mulVec, dotProduct,
    ← htr, Matrix.mul_assoc]

/-- Exact M-matrix identity `(-z)⁻¹ • δ = v + Γ *ᵥ δtilde` (and transmit symmetry) for any
fixed-point solution `(δ, δtilde)`. -/
theorem inv_neg_smul_resolventDelta_eq {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    {M : Fin K → ℕ} {z : ℝ} (hz : z < 0) {δ δtilde : Fin K → ℝ}
    (hfp : IsResolventFixedPoint Ω Ωtilde M z δ δtilde) :
    let Θ := thetaReceive Ω z δtilde
    let Θtilde := thetaTransmit Ωtilde z δ
    let Γ := resolventCoupling Ω M Θ Θ
    let Γtilde := resolventCoupling Ωtilde M Θtilde Θtilde
    (-z)⁻¹ • δ = resolventVec Ω M Θ + Γ *ᵥ δtilde ∧
      (-z)⁻¹ • δtilde = resolventVec Ωtilde M Θtilde + Γtilde *ᵥ δ := by
  intro Θ Θtilde Γ Γtilde
  rw [isResolventFixedPoint_iff] at hfp
  rcases hfp with ⟨hpos, hδ_eq, hδt_eq⟩
  refine ⟨inv_neg_smul_fpStepReceive_eq hΩ M hz (fun k ↦ (hpos k).2.le) hδ_eq, ?_⟩
  have hθt_eq : Θtilde = thetaReceive Ωtilde z δ := by
    simp only [Θtilde, thetaTransmit_def, thetaReceive_def]
  have hδt_eq' : δtilde = fpStepReceive Ωtilde M z δ := by
    ext k; rw [congrFun hδt_eq k, fpStepTransmit_apply, fpStepReceive_apply,
      thetaTransmit_def, thetaReceive_def]
  simpa only [← hθt_eq] using
    inv_neg_smul_fpStepReceive_eq hΩt M hz (fun k ↦ (hpos k).1.le) hδt_eq'

/-- M-matrix identity `(1 - z^2 • (Γ * Γtilde)) *ᵥ δ = (-z) • v + z^2 • (Γ *ᵥ vtilde)` and its
transmit-side counterpart. -/
theorem one_sub_sq_mul_resolventCoupling_mulVec_delta {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    {M : Fin K → ℕ} {z : ℝ} (hz : z < 0) {δ δtilde : Fin K → ℝ}
    (hfp : IsResolventFixedPoint Ω Ωtilde M z δ δtilde) :
    let Θ := thetaReceive Ω z δtilde
    let Θtilde := thetaTransmit Ωtilde z δ
    let Γ := resolventCoupling Ω M Θ Θ
    let Γtilde := resolventCoupling Ωtilde M Θtilde Θtilde
    let v := resolventVec Ω M Θ
    let vtilde := resolventVec Ωtilde M Θtilde
    (1 - z ^ 2 • (Γ * Γtilde)) *ᵥ δ = (-z) • v + z ^ 2 • (Γ *ᵥ vtilde) ∧
      (1 - z ^ 2 • (Γtilde * Γ)) *ᵥ δtilde = (-z) • vtilde + z ^ 2 • (Γtilde *ᵥ v) := by
  intro Θ Θtilde Γ Γtilde v vtilde
  obtain ⟨h1, h2⟩ := inv_neg_smul_resolventDelta_eq hΩ hΩt hz hfp
  have hnz : (-z) ≠ 0 := (neg_pos.mpr hz).ne'
  have h1' : δ = (-z) • v + (-z) • (Γ *ᵥ δtilde) := by
    have := congrArg ((-z) • ·) h1
    rwa [smul_smul, mul_inv_cancel₀ hnz, one_smul, smul_add] at this
  have h2' : δtilde = (-z) • vtilde + (-z) • (Γtilde *ᵥ δ) := by
    have := congrArg ((-z) • ·) h2
    rwa [smul_smul, mul_inv_cancel₀ hnz, one_smul, smul_add] at this
  constructor
  · have hsub : δ = (-z) • v + z ^ 2 • (Γ *ᵥ vtilde) + (z ^ 2 • (Γ * Γtilde)) *ᵥ δ := by
      conv_lhs => rw [h1', h2']
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul, smul_smul,
        show (-z) * (-z) = z ^ 2 by ring, Matrix.smul_mulVec, Matrix.mulVec_mulVec, add_assoc]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_of_eq_add hsub
  · have hsub : δtilde = (-z) • vtilde + z ^ 2 • (Γtilde *ᵥ v) +
        (z ^ 2 • (Γtilde * Γ)) *ᵥ δtilde := by
      conv_lhs => rw [h2', h1']
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul, smul_smul,
        show (-z) * (-z) = z ^ 2 by ring, Matrix.smul_mulVec, Matrix.mulVec_mulVec, add_assoc]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_of_eq_add hsub

private lemma coupling_mul_nonneg {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : Fin K) :
    0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hA i m) (hB m j)

private lemma mulVec_nonneg {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ} {v : Fin K → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ j, 0 ≤ v j) (i : Fin K) :
    0 ≤ (A *ᵥ v) i := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hv j)

/-- Invertibility of `1 - z^2 • (Γ * Γtilde)` and `1 - z^2 • (Γtilde * Γ)` for any fixed-point
solution `(δ, δtilde)`. -/
theorem isUnit_one_sub_sq_mul_resolventCoupling {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) {δ δtilde : Fin K → ℝ}
    (hfp : IsResolventFixedPoint Ω Ωtilde M z δ δtilde) :
    let Θ := thetaReceive Ω z δtilde
    let Θtilde := thetaTransmit Ωtilde z δ
    let Γ := resolventCoupling Ω M Θ Θ
    let Γtilde := resolventCoupling Ωtilde M Θtilde Θtilde
    IsUnit (1 - z ^ 2 • (Γ * Γtilde)) ∧ IsUnit (1 - z ^ 2 • (Γtilde * Γ)) := by
  intro Θ Θtilde Γ Γtilde
  have hpos := ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).1
  have hΘ : Θ.PosDef := thetaReceive_posDef hΩ hz (fun k ↦ (hpos k).2.le)
  have hΘt : Θtilde.PosDef := thetaTransmit_posDef hΩt hz (fun k ↦ (hpos k).1.le)
  have hΓ_nn : ∀ i j, 0 ≤ Γ i j := resolventCoupling_nonneg hΩ M hΘ.posSemidef
  have hΓt_nn : ∀ i j, 0 ≤ Γtilde i j := resolventCoupling_nonneg hΩt M hΘt.posSemidef
  have hv_pos : ∀ k, 0 < resolventVec Ω M Θ k :=
    fun k ↦ resolventVec_pos (hΩ k) (hΩ_tr k) (hM k) hΘ
  have hvt_pos : ∀ k, 0 < resolventVec Ωtilde M Θtilde k :=
    fun k ↦ resolventVec_pos (hΩt k) (hΩt_tr k) (hM k) hΘt
  obtain ⟨hid1, hid2⟩ := one_sub_sq_mul_resolventCoupling_mulVec_delta hΩ hΩt hz hfp
  have h1 : ∀ k, ((z ^ 2 • (Γ * Γtilde)) *ᵥ δ) k < δ k := fun k ↦ by
    have hk := congrFun hid1 k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hk
    have hrhs : 0 < ((-z) • resolventVec Ω M Θ + z ^ 2 • (Γ *ᵥ resolventVec Ωtilde M Θtilde)) k :=
      add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hz) (hv_pos k))
        (mul_nonneg (sq_nonneg z) (mulVec_nonneg hΓ_nn (fun l ↦ (hvt_pos l).le) k))
    linarith
  have h2 : ∀ k, ((z ^ 2 • (Γtilde * Γ)) *ᵥ δtilde) k < δtilde k := fun k ↦ by
    have hk := congrFun hid2 k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hk
    have hrhs : 0 <
        ((-z) • resolventVec Ωtilde M Θtilde + z ^ 2 • (Γtilde *ᵥ resolventVec Ω M Θ)) k :=
      add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hz) (hvt_pos k))
        (mul_nonneg (sq_nonneg z) (mulVec_nonneg hΓt_nn (fun l ↦ (hv_pos l).le) k))
    linarith
  exact ⟨isUnit_one_sub_of_nonneg_mulVec_lt
      (fun i j ↦ mul_nonneg (sq_nonneg z) (coupling_mul_nonneg hΓ_nn hΓt_nn i j))
      (fun k ↦ (hpos k).1) h1,
    isUnit_one_sub_of_nonneg_mulVec_lt
      (fun i j ↦ mul_nonneg (sq_nonneg z) (coupling_mul_nonneg hΓt_nn hΓ_nn i j))
      (fun k ↦ (hpos k).2) h2⟩

/-- Block Jacobian continuous linear operator
`(u, utilde) ↦ (u - z • (Γ *ᵥ utilde), utilde - z • (Γtilde *ᵥ u))` of the resolvent system. -/
def resolventBlockJacobianCLM {K : ℕ} (z : ℝ) (Γ Γtilde : Matrix (Fin K) (Fin K) ℝ) :
    ((Fin K → ℝ) × (Fin K → ℝ)) →L[ℝ] ((Fin K → ℝ) × (Fin K → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (p.1 - z • (Γ *ᵥ p.2), p.2 - z • (Γtilde *ᵥ p.1))
      map_add' := fun p q ↦ Prod.ext
        (funext fun k ↦ by simp [Matrix.mulVec_add]; ring)
        (funext fun k ↦ by simp [Matrix.mulVec_add]; ring)
      map_smul' := fun r p ↦ Prod.ext
        (funext fun k ↦ by simp [Matrix.mulVec_smul]; ring)
        (funext fun k ↦ by simp [Matrix.mulVec_smul]; ring) }

/-- Definitional equality for `resolventBlockJacobianCLM`. -/
theorem resolventBlockJacobianCLM_def {K : ℕ} (z : ℝ) (Γ Γtilde : Matrix (Fin K) (Fin K) ℝ) :
    resolventBlockJacobianCLM z Γ Γtilde = LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ (p.1 - z • (Γ *ᵥ p.2), p.2 - z • (Γtilde *ᵥ p.1))
        map_add' := fun p q ↦ Prod.ext
          (funext fun k ↦ by simp [Matrix.mulVec_add]; ring)
          (funext fun k ↦ by simp [Matrix.mulVec_add]; ring)
        map_smul' := fun r p ↦ Prod.ext
          (funext fun k ↦ by simp [Matrix.mulVec_smul]; ring)
          (funext fun k ↦ by simp [Matrix.mulVec_smul]; ring) } := by rfl

/-- Evaluation formula for `resolventBlockJacobianCLM`. -/
@[simp]
theorem resolventBlockJacobianCLM_apply {K : ℕ} (z : ℝ) (Γ Γtilde : Matrix (Fin K) (Fin K) ℝ)
    (p : (Fin K → ℝ) × (Fin K → ℝ)) :
    resolventBlockJacobianCLM z Γ Γtilde p =
      (p.1 - z • (Γ *ᵥ p.2), p.2 - z • (Γtilde *ᵥ p.1)) := by rfl

private lemma isInvertible_resolventBlockJacobianCLM {K : ℕ} (z : ℝ)
    (Γ Γtilde : Matrix (Fin K) (Fin K) ℝ) (hu : IsUnit (1 - z ^ 2 • (Γ * Γtilde))) :
    (resolventBlockJacobianCLM z Γ Γtilde).IsInvertible := by
  let A := 1 - z ^ 2 • (Γ * Γtilde)
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  let e : ((Fin K → ℝ) × (Fin K → ℝ)) ≃ₗ[ℝ] ((Fin K → ℝ) × (Fin K → ℝ)) :=
    { toFun := resolventBlockJacobianCLM z Γ Γtilde
      map_add' := (resolventBlockJacobianCLM z Γ Γtilde).map_add
      map_smul' := (resolventBlockJacobianCLM z Γ Γtilde).map_smul
      invFun := fun q ↦
        let u := A⁻¹ *ᵥ (q.1 + z • (Γ *ᵥ q.2))
        (u, q.2 + z • (Γtilde *ᵥ u))
      left_inv := fun p ↦ by
        dsimp only
        have hAu : A *ᵥ p.1 = p.1 - z • (Γ *ᵥ p.2) + z • (Γ *ᵥ (p.2 - z • (Γtilde *ᵥ p.1))) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_sub, smul_smul,
            ← sq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
          abel
        have hu' : A⁻¹ *ᵥ (p.1 - z • (Γ *ᵥ p.2) + z • (Γ *ᵥ (p.2 - z • (Γtilde *ᵥ p.1)))) =
            p.1 := by
          rw [← hAu, Matrix.mulVec_mulVec, hinvA, Matrix.one_mulVec]
        exact Prod.ext hu' (by simp [hu'])
      right_inv := fun q ↦ by
        dsimp only
        set u := A⁻¹ *ᵥ (q.1 + z • (Γ *ᵥ q.2))
        have hAu : A *ᵥ u = q.1 + z • (Γ *ᵥ q.2) := by
          rw [Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
        have h1 : u - z • (Γ *ᵥ (q.2 + z • (Γtilde *ᵥ u))) = q.1 := by
          have hexp : u - z • (Γ *ᵥ (q.2 + z • (Γtilde *ᵥ u))) =
              A *ᵥ u - z • (Γ *ᵥ q.2) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_add, smul_smul,
              ← sq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
            abel
          rw [hexp, hAu, add_sub_cancel_right]
        exact Prod.ext h1 (by simp) }
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext p <;> rfl

/-- Invertibility of `resolventBlockJacobianCLM` at any positive fixed-point solution `(δ, δtilde)`
for `z < 0`. -/
theorem isInvertible_resolventBlockJacobian {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) {δ δtilde : Fin K → ℝ}
    (hfp : IsResolventFixedPoint Ω Ωtilde M z δ δtilde) :
    let Θ := thetaReceive Ω z δtilde
    let Θtilde := thetaTransmit Ωtilde z δ
    let Γ := resolventCoupling Ω M Θ Θ
    let Γtilde := resolventCoupling Ωtilde M Θtilde Θtilde
    (resolventBlockJacobianCLM z Γ Γtilde).IsInvertible :=
  isInvertible_resolventBlockJacobianCLM z _ _
    (isUnit_one_sub_sq_mul_resolventCoupling hΩ hΩ_tr hΩt hΩt_tr hM hz hfp).1

/-! ### 4. Implicit-Function Smoothness, Sensitivity ODE, and Derivative Bounds -/

/-- Fixed-point residual map
`F(z, (δ, δtilde)) = (δ - fpStepReceive Ω M z δtilde, δtilde - fpStepTransmit Ωtilde M z δ)`. -/
def fpImplicitMap {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt]
    (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ) (M : Fin K → ℕ) :
    ℝ × ((Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ) × (Fin K → ℝ) :=
  fun p ↦ (p.2.1 - fpStepReceive Ω M p.1 p.2.2, p.2.2 - fpStepTransmit Ωtilde M p.1 p.2.1)

/-- Definitional equality for `fpImplicitMap`. -/
theorem fpImplicitMap_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt]
    (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ) (M : Fin K → ℕ) :
    fpImplicitMap Ω Ωtilde M = fun p ↦
      (p.2.1 - fpStepReceive Ω M p.1 p.2.2, p.2.2 - fpStepTransmit Ωtilde M p.1 p.2.1) := by rfl

/-- Evaluation formula for `fpImplicitMap`. -/
@[simp]
theorem fpImplicitMap_apply {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt]
    (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ) (M : Fin K → ℕ)
    (p : ℝ × ((Fin K → ℝ) × (Fin K → ℝ))) :
    fpImplicitMap Ω Ωtilde M p =
      (p.2.1 - fpStepReceive Ω M p.1 p.2.2, p.2.2 - fpStepTransmit Ωtilde M p.1 p.2.1) := by rfl

private lemma posDef_one_add_sum_smul_real {K : ℕ} {ι : Type*} [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    (1 + ∑ k : Fin K, δ k • Ω k).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ (hΩ k).smul (hδ k))

private lemma thetaReceive_eq_real_smul_ringInverse {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Fin K → Matrix ι ι ℂ) (z : ℝ) (δtilde : Fin K → ℝ) :
    thetaReceive Ω z δtilde = (-z⁻¹) • Ring.inverse (1 + ∑ l : Fin K, δtilde l • Ω l) := by
  rw [thetaReceive_def, ← Matrix.nonsing_inv_eq_ringInverse]
  ext i j; simp [Complex.real_smul]

private noncomputable def fpSumCLM {K : ℕ} {ι : Type*}
    (Ω : Fin K → Matrix ι ι ℂ) : (Fin K → ℝ) →L[ℝ] Matrix ι ι ℂ :=
  ∑ l : Fin K, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l).smulRight (Ω l)

private lemma fpSumCLM_apply {K : ℕ} {ι : Type*}
    (Ω : Fin K → Matrix ι ι ℂ) (v : Fin K → ℝ) :
    fpSumCLM Ω v = ∑ l : Fin K, v l • Ω l := by
  simp [fpSumCLM, sum_apply]

private noncomputable def fpTraceCLM {K : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Fin K → Matrix ι ι ℂ) (M : Fin K → ℕ) (k : Fin K) : Matrix ι ι ℂ →L[ℝ] ℝ :=
  ((M k : ℝ)⁻¹ • Complex.reCLM).comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (Ω k * A).trace
        map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r A ↦ by
          simp only [RingHom.id_apply]
          rw [show r • A = (r : ℂ) • A by ext i j; simp [Complex.real_smul],
            Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          rfl })

private lemma contDiffAt_thetaReceive {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {z₀ : ℝ} (hz₀ : z₀ < 0) {δtilde₀ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde₀ k) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ thetaReceive Ω p.1 p.2) (z₀, δtilde₀) := by
  have hfun : (fun p : ℝ × (Fin K → ℝ) ↦ thetaReceive Ω p.1 p.2) =
      fun p ↦ (-p.1⁻¹) • Ring.inverse (1 + fpSumCLM Ω p.2) := by
    ext p i j; rw [thetaReceive_eq_real_smul_ringInverse, fpSumCLM_apply]
  rw [hfun]
  have hc : ContDiffAt ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ -p.1⁻¹) (z₀, δtilde₀) :=
    (contDiffAt_fst.inv (show (z₀, δtilde₀).1 ≠ 0 from hz₀.ne)).neg
  have hS : ContDiffAt ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ 1 + fpSumCLM Ω p.2) (z₀, δtilde₀) :=
    contDiffAt_const.add ((fpSumCLM Ω).contDiff.contDiffAt.comp (z₀, δtilde₀) contDiffAt_snd)
  obtain ⟨u, hu⟩ := (posDef_one_add_sum_smul_real hΩ hδ).isUnit
  have hinv : ContDiffAt ℝ ⊤ (Ring.inverse : Matrix ι ι ℂ → Matrix ι ι ℂ)
      (1 + fpSumCLM Ω δtilde₀) := by
    rw [fpSumCLM_apply, ← hu]
    exact contDiffAt_ringInverse ℝ u
  have hSinv : ContDiffAt ℝ ⊤ (Ring.inverse ∘ fun p : ℝ × (Fin K → ℝ) ↦ 1 + fpSumCLM Ω p.2)
      (z₀, δtilde₀) :=
    ContDiffAt.comp (z₀, δtilde₀) hinv hS
  exact hc.smul (𝕜' := ℝ) hSinv

private lemma contDiffAt_fpStepReceive {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (M : Fin K → ℕ)
    {z₀ : ℝ} (hz₀ : z₀ < 0) {δtilde₀ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde₀ k) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ fpStepReceive Ω M p.1 p.2) (z₀, δtilde₀) := by
  rw [contDiffAt_pi]
  intro k
  have hfk : (fun p : ℝ × (Fin K → ℝ) ↦ fpStepReceive Ω M p.1 p.2 k) =
      fun p ↦ fpTraceCLM Ω M k (thetaReceive Ω p.1 p.2) := by
    ext p; simp [fpTraceCLM, fpStepReceive_apply, smul_eq_mul]
  rw [hfk]
  exact (fpTraceCLM Ω M k).contDiff.contDiffAt.comp (z₀, δtilde₀)
    (contDiffAt_thetaReceive hΩ hz₀ hδ)

private noncomputable def fpStepReceiveDerivCLM {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Fin K → Matrix ι ι ℂ) (M : Fin K → ℕ) (z₀ : ℝ) (δtilde₀ : Fin K → ℝ) :
    (ℝ × (Fin K → ℝ)) →L[ℝ] (Fin K → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦
        ((-z₀)⁻¹ * d.1) • fpStepReceive Ω M z₀ δtilde₀ +
          z₀ • (resolventCoupling Ω M (thetaReceive Ω z₀ δtilde₀) (thetaReceive Ω z₀ δtilde₀) *ᵥ
            d.2)
      map_add' := fun d₁ d₂ ↦ funext fun k ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_add]
        ring
      map_smul' := fun r d ↦ funext fun k ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Matrix.mulVec_smul, RingHom.id_apply]
        ring }

private lemma hasFDerivAt_fpStepReceive {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (M : Fin K → ℕ)
    {z₀ : ℝ} (hz₀ : z₀ < 0) {δtilde₀ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde₀ k) :
    HasFDerivAt (fun p : ℝ × (Fin K → ℝ) ↦ fpStepReceive Ω M p.1 p.2)
      (fpStepReceiveDerivCLM Ω M z₀ δtilde₀) (z₀, δtilde₀) := by
  let S : (Fin K → ℝ) → Matrix ι ι ℂ := fun v ↦ 1 + ∑ l : Fin K, v l • Ω l
  have hS : HasFDerivAt (fun p : ℝ × (Fin K → ℝ) ↦ S p.2)
      ((fpSumCLM Ω).comp (ContinuousLinearMap.snd ℝ ℝ (Fin K → ℝ))) (z₀, δtilde₀) := by
    have hfun : (fun p : ℝ × (Fin K → ℝ) ↦ S p.2) =
        fun p ↦ (1 : Matrix ι ι ℂ) + fpSumCLM Ω (ContinuousLinearMap.snd ℝ ℝ (Fin K → ℝ) p) := by
      ext p i j; simp [S, fpSumCLM_apply]
    rw [hfun]
    exact ((fpSumCLM Ω).comp (ContinuousLinearMap.snd ℝ ℝ (Fin K → ℝ))).hasFDerivAt.const_add 1
  obtain ⟨u, hu⟩ := (posDef_one_add_sum_smul_real hΩ hδ).isUnit
  have hu_inv : (↑u⁻¹ : Matrix ι ι ℂ) = (S δtilde₀)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← show (u : Matrix ι ι ℂ) = S δtilde₀ from hu,
      Ring.inverse_unit]
  have hring : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) (S δtilde₀)⁻¹ (S δtilde₀)⁻¹)
      (S δtilde₀) := by
    simpa only [← show (u : Matrix ι ι ℂ) = S δtilde₀ from hu, hu_inv] using
      hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hSinv := hring.comp (z₀, δtilde₀) hS
  have hc : HasFDerivAt (fun p : ℝ × (Fin K → ℝ) ↦ -p.1⁻¹)
      ((z₀ ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Fin K → ℝ)) (z₀, δtilde₀) := by
    have h1 := ((hasDerivAt_inv (by exact hz₀.ne :
      (ContinuousLinearMap.fst ℝ ℝ (Fin K → ℝ)) (z₀, δtilde₀) ≠ 0)).neg).comp_hasFDerivAt
        (z₀, δtilde₀) (ContinuousLinearMap.fst ℝ ℝ (Fin K → ℝ)).hasFDerivAt
    simpa [Function.comp_def] using h1
  have hθ_fderiv : HasFDerivAt (fun p : ℝ × (Fin K → ℝ) ↦ thetaReceive Ω p.1 p.2)
      ((-z₀⁻¹) •
          ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) (S δtilde₀)⁻¹ (S δtilde₀)⁻¹).comp
            ((fpSumCLM Ω).comp (ContinuousLinearMap.snd ℝ ℝ (Fin K → ℝ)))) +
        ((z₀ ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Fin K → ℝ)).smulRight
          (Ring.inverse (S δtilde₀))) (z₀, δtilde₀) := by
    have hθ_eq : (fun p : ℝ × (Fin K → ℝ) ↦ thetaReceive Ω p.1 p.2) =
        (fun p : ℝ × (Fin K → ℝ) ↦ -p.1⁻¹) •
          (Ring.inverse ∘ fun p : ℝ × (Fin K → ℝ) ↦ S p.2) := by
      ext p i j
      change (thetaReceive Ω p.1 p.2) i j = ((-p.1⁻¹) • Ring.inverse (S p.2)) i j
      rw [thetaReceive_eq_real_smul_ringInverse]
    rw [hθ_eq]
    exact hc.smul (𝕜' := ℝ) hSinv
  have hpi : fpStepReceiveDerivCLM Ω M z₀ δtilde₀ =
      ContinuousLinearMap.pi fun k ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).comp
          (fpStepReceiveDerivCLM Ω M z₀ δtilde₀) :=
    ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  rw [hpi, hasFDerivAt_pi]
  intro k
  have hfk : (fun p : ℝ × (Fin K → ℝ) ↦ fpStepReceive Ω M p.1 p.2 k) =
      (fpTraceCLM Ω M k) ∘ fun p : ℝ × (Fin K → ℝ) ↦ thetaReceive Ω p.1 p.2 := by
    ext p; simp [fpTraceCLM, fpStepReceive_apply, smul_eq_mul]
  rw [hfk]
  refine ((fpTraceCLM Ω M k).hasFDerivAt.comp (z₀, δtilde₀) hθ_fderiv).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dz, utilde⟩ ↦ ?_
  let Θ := thetaReceive Ω z₀ δtilde₀
  have hSinv_eq : (S δtilde₀)⁻¹ = (-z₀) • Θ := by
    have hθ0 := thetaReceive_eq_real_smul_ringInverse Ω z₀ δtilde₀
    rw [← Matrix.nonsing_inv_eq_ringInverse] at hθ0
    change Θ = (-z₀⁻¹) • (S δtilde₀)⁻¹ at hθ0
    have hscaled : (-z₀) • Θ = ((-z₀) * (-z₀⁻¹)) • (S δtilde₀)⁻¹ := by rw [hθ0, smul_smul]
    rwa [show (-z₀) * (-z₀⁻¹) = 1 by field_simp [hz₀.ne], one_smul, eq_comm] at hscaled
  have hSinv_ring : Ring.inverse (S δtilde₀) = (-z₀) • Θ := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, hSinv_eq]
  have hterm1 : ((z₀ ^ 2)⁻¹ * dz) • Ring.inverse (S δtilde₀) = ((-z₀)⁻¹ * dz) • Θ := by
    rw [hSinv_ring, smul_smul]; congr 1; field_simp [hz₀.ne]
  have hterm2 : (-z₀⁻¹) • (-((S δtilde₀)⁻¹ * fpSumCLM Ω utilde * (S δtilde₀)⁻¹)) =
      ∑ l : Fin K, (z₀ * utilde l) • (Θ * Ω l * Θ) := by
    simp only [hSinv_eq, fpSumCLM_apply, Matrix.smul_mul, Matrix.mul_smul, smul_neg, smul_smul,
      Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← neg_smul]
    congr 1
    field_simp [hz₀.ne]
  have hderiv_mat : (-z₀⁻¹) • (-((S δtilde₀)⁻¹ * fpSumCLM Ω utilde * (S δtilde₀)⁻¹)) +
      ((z₀ ^ 2)⁻¹ * dz) • Ring.inverse (S δtilde₀) =
      ((-z₀)⁻¹ * dz) • Θ + ∑ l : Fin K, (z₀ * utilde l) • (Θ * Ω l * Θ) := by
    rw [hterm1, hterm2, add_comm]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
  change fpTraceCLM Ω M k ((-z₀⁻¹) • (-((S δtilde₀)⁻¹ * fpSumCLM Ω utilde * (S δtilde₀)⁻¹)) +
      ((z₀ ^ 2)⁻¹ * dz) • Ring.inverse (S δtilde₀)) =
    (fpStepReceiveDerivCLM Ω M z₀ δtilde₀ (dz, utilde)) k
  rw [hderiv_mat, map_add, map_smul, map_sum]
  simp only [fpTraceCLM, ContinuousLinearMap.comp_apply, smul_apply, Complex.reCLM_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_smul]
  simp only [fpStepReceiveDerivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fpStepReceive_apply,
    resolventCoupling_apply, Matrix.mulVec, dotProduct, Matrix.mul_assoc, Finset.mul_sum]
  dsimp only [Θ]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Continuity of `z ↦ (resolventDelta Ω Ωtilde M z, resolventDeltaTilde Ω Ωtilde M z)` at every
`z₀ < 0`. -/
theorem continuousAt_resolventDeltaPair {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z₀ : ℝ} (hz₀ : z₀ < 0) :
    ContinuousAt (fun z ↦ (resolventDelta Ω Ωtilde M z, resolventDeltaTilde Ω Ωtilde M z)) z₀ := by
  let p : ℝ → (Fin K → ℝ) × (Fin K → ℝ) :=
    fun z ↦ (resolventDelta Ω Ωtilde M z, resolventDeltaTilde Ω Ωtilde M z)
  let a := 3 / 2 * z₀
  let b := z₀ / 2
  have ha : a < z₀ := by dsimp only [a]; linarith
  have hb : z₀ < b := by dsimp only [b]; linarith
  have hb0 : b < 0 := by dsimp only [b]; linarith
  let U₀ := resolventUpperBound Ω Ωtilde M b
  have hU₀ : 0 < U₀ := resolventUpperBound_pos hΩ_tr hM hb0
  let αr₀ := 1 + U₀ * ∑ l : Fin K, ‖Ω l‖
  let αt₀ := 1 + U₀ * ∑ l : Fin K, ‖Ωtilde l‖
  let L₀ := min
    (Finset.univ.inf' Finset.univ_nonempty fun k ↦ (-a * αr₀ * (M k : ℝ))⁻¹ * (Ω k).trace.re)
    (Finset.univ.inf' Finset.univ_nonempty fun k ↦ (-a * αt₀ * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re)
  have hL₀_pos : 0 < L₀ := by
    have hαr₀ : 0 < αr₀ := by
      have hsn : 0 ≤ ∑ l : Fin K, ‖Ω l‖ := Finset.sum_nonneg fun l _ ↦ norm_nonneg (Ω l)
      have := mul_nonneg hU₀.le hsn
      dsimp only [αr₀]; linarith
    have hαt₀ : 0 < αt₀ := by
      have hsn : 0 ≤ ∑ l : Fin K, ‖Ωtilde l‖ :=
        Finset.sum_nonneg fun l _ ↦ norm_nonneg (Ωtilde l)
      have := mul_nonneg hU₀.le hsn
      dsimp only [αt₀]; linarith
    refine lt_min ?_ ?_ <;> rw [Finset.lt_inf'_iff] <;> intro k _
    · exact mul_pos (inv_pos.mpr (mul_pos (mul_pos (by dsimp only [a]; linarith) hαr₀)
        (Nat.cast_pos.mpr (hM k)))) (hΩ_tr k)
    · exact mul_pos (inv_pos.mpr (mul_pos (mul_pos (by dsimp only [a]; linarith) hαt₀)
        (Nat.cast_pos.mpr (hM k)))) (hΩt_tr k)
  have hbox_unif : ∀ z ∈ Icc a b, ∀ k,
      (p z).1 k ∈ Icc L₀ U₀ ∧ (p z).2 k ∈ Icc L₀ U₀ := by
    intro z hz k
    have hz_neg : z < 0 := lt_of_le_of_lt hz.2 hb0
    have hzb := resolventDelta_mem_box hΩ hΩ_tr hΩt hΩt_tr hM hz_neg k
    have hU_le : resolventUpperBound Ω Ωtilde M z ≤ U₀ := by
      dsimp only [U₀]; rw [resolventUpperBound_def, resolventUpperBound_def]
      refine max_le (le_trans (Finset.sup'_le _ _ fun l _ ↦ ?_) (le_max_left _ _))
          (le_trans (Finset.sup'_le _ _ fun l _ ↦ ?_) (le_max_right _ _))
      · refine (mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos (neg_pos.mpr hb0)
          (Nat.cast_pos.mpr (hM l))) (mul_le_mul_of_nonneg_right (by linarith [hz.2])
          (Nat.cast_nonneg _))) (hΩ_tr l).le).trans
          (Finset.le_sup' (f := fun j ↦ (-b * (M j : ℝ))⁻¹ * (Ω j).trace.re) (Finset.mem_univ l))
      · refine (mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos (neg_pos.mpr hb0)
          (Nat.cast_pos.mpr (hM l))) (mul_le_mul_of_nonneg_right (by linarith [hz.2])
          (Nat.cast_nonneg _))) (hΩt_tr l).le).trans
          (Finset.le_sup' (f := fun j ↦ (-b * (M j : ℝ))⁻¹ * (Ωtilde j).trace.re)
            (Finset.mem_univ l))
    have hL_le : L₀ ≤ resolventLowerBound Ω Ωtilde M z := by
      have hαr_le : 1 + resolventUpperBound Ω Ωtilde M z * ∑ l : Fin K, ‖Ω l‖ ≤ αr₀ :=
        add_le_add_right (mul_le_mul_of_nonneg_right hU_le
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) 1
      have hαt_le : 1 + resolventUpperBound Ω Ωtilde M z * ∑ l : Fin K, ‖Ωtilde l‖ ≤ αt₀ :=
        add_le_add_right (mul_le_mul_of_nonneg_right hU_le
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) 1
      have hαr_pos : 0 < 1 + resolventUpperBound Ω Ωtilde M z * ∑ l : Fin K, ‖Ω l‖ := by
        have h1 := (resolventUpperBound_pos (Ωtilde := Ωtilde) hΩ_tr hM hz_neg).le
        have h2 : 0 ≤ ∑ l : Fin K, ‖Ω l‖ := Finset.sum_nonneg fun l _ ↦ norm_nonneg (Ω l)
        have h12 := mul_nonneg h1 h2
        linarith
      have hαt_pos : 0 < 1 + resolventUpperBound Ω Ωtilde M z * ∑ l : Fin K, ‖Ωtilde l‖ := by
        have h1 := (resolventUpperBound_pos (Ωtilde := Ωtilde) hΩ_tr hM hz_neg).le
        have h2 : 0 ≤ ∑ l : Fin K, ‖Ωtilde l‖ :=
          Finset.sum_nonneg fun l _ ↦ norm_nonneg (Ωtilde l)
        have h12 := mul_nonneg h1 h2
        linarith
      rw [resolventLowerBound_def]
      refine le_min ?_ ?_ <;> rw [Finset.le_inf'_iff] <;> intro l _
      · refine (min_le_left _ _).trans ((Finset.inf'_le _ (Finset.mem_univ l)).trans ?_)
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos (mul_pos (neg_pos.mpr hz_neg) hαr_pos)
          (Nat.cast_pos.mpr (hM l))) (mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith [hz.1]) hαr_le hαr_pos.le (by linarith))
          (Nat.cast_nonneg _))) (hΩ_tr l).le
      · refine (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ l)).trans ?_)
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos (mul_pos (neg_pos.mpr hz_neg) hαt_pos)
          (Nat.cast_pos.mpr (hM l))) (mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith [hz.1]) hαt_le hαt_pos.le (by linarith))
          (Nat.cast_nonneg _))) (hΩt_tr l).le
    exact ⟨⟨hL_le.trans hzb.1.1, hzb.1.2.trans hU_le⟩,
      ⟨hL_le.trans hzb.2.1, hzb.2.2.trans hU_le⟩⟩
  let Kbox : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
    (Set.pi Set.univ fun _ ↦ Icc L₀ U₀) ×ˢ (Set.pi Set.univ fun _ ↦ Icc L₀ U₀)
  have hK_cpt : IsCompact Kbox :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [ContinuousAt, Metric.tendsto_nhds]
  by_contra! hnc
  rcases hnc with ⟨ε, hε, hfreq⟩
  have hIoo : Ioo a b ∈ 𝓝 z₀ := isOpen_Ioo.mem_nhds ⟨ha, hb⟩
  have hex : ∀ n : ℕ, ∃ z ∈ Ioo a b, dist z z₀ < ((n + 1 : ℝ))⁻¹ ∧ ε ≤ dist (p z) (p z₀) := by
    intro n
    have hnb : Metric.ball z₀ ((n + 1 : ℝ)⁻¹) ∩ Ioo a b ∈ 𝓝 z₀ :=
      Filter.inter_mem (Metric.ball_mem_nhds z₀ (by positivity)) hIoo
    obtain ⟨z, hz_far, hz_mem⟩ := (hfreq.and_eventually hnb).exists
    exact ⟨z, hz_mem.2, hz_mem.1, hz_far⟩
  choose seq hseq_mem hseq_dist hseq_far using hex
  have hseq_K : ∀ n, p (seq n) ∈ Kbox := fun n ↦
    let hm := hbox_unif (seq n) (Ioo_subset_Icc_self (hseq_mem n))
    ⟨fun k _ ↦ (hm k).1, fun k _ ↦ (hm k).2⟩
  obtain ⟨qstar, hq_mem, φ, hφ, htend_q⟩ := hK_cpt.tendsto_subseq hseq_K
  have htend_seq : Tendsto (seq ∘ φ) atTop (𝓝 z₀) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ (hseq_dist (φ n)).trans (lt_of_le_of_lt ?_ hN)⟩
    rw [one_div]
    exact inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hn.trans (hφ.id_le n)) 1)
  have hfp_sub : ∀ n, (p (seq (φ n))).1 = fpStepReceive Ω M (seq (φ n)) (p (seq (φ n))).2 ∧
      (p (seq (φ n))).2 = fpStepTransmit Ωtilde M (seq (φ n)) (p (seq (φ n))).1 := fun n ↦
    ((isResolventFixedPoint_iff Ω Ωtilde M (seq (φ n)) _ _).mp
      (isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM
        (lt_of_lt_of_le (hseq_mem (φ n)).2 hb0.le))).2
  have hq_nn : (∀ k, 0 ≤ qstar.1 k) ∧ (∀ k, 0 ≤ qstar.2 k) :=
    ⟨fun k ↦ hL₀_pos.le.trans (hq_mem.1 k trivial).1,
     fun k ↦ hL₀_pos.le.trans (hq_mem.2 k trivial).1⟩
  have hcont_t : ContinuousAt (fun v : ℝ × (Fin K → ℝ) ↦ fpStepTransmit Ωtilde M v.1 v.2)
      (z₀, qstar.1) := by
    have hfun : (fun v : ℝ × (Fin K → ℝ) ↦ fpStepTransmit Ωtilde M v.1 v.2) =
        fun v ↦ fpStepReceive Ωtilde M v.1 v.2 := by
      ext v k; simp [fpStepTransmit_apply, fpStepReceive_apply, thetaTransmit_def, thetaReceive_def]
    rw [hfun]
    exact (contDiffAt_fpStepReceive hΩt M hz₀ hq_nn.1).continuousAt
  have hlim1 : qstar.1 = fpStepReceive Ω M z₀ qstar.2 := tendsto_nhds_unique
    ((continuousAt_fst.tendsto.comp htend_q).congr fun n ↦ (hfp_sub n).1)
    ((contDiffAt_fpStepReceive hΩ M hz₀ hq_nn.2).continuousAt.tendsto.comp
      (htend_seq.prodMk_nhds (continuousAt_snd.tendsto.comp htend_q)))
  have hlim2 : qstar.2 = fpStepTransmit Ωtilde M z₀ qstar.1 := tendsto_nhds_unique
    ((continuousAt_snd.tendsto.comp htend_q).congr fun n ↦ (hfp_sub n).2)
    (hcont_t.tendsto.comp (htend_seq.prodMk_nhds (continuousAt_fst.tendsto.comp htend_q)))
  have hq_fp : IsResolventFixedPoint Ω Ωtilde M z₀ qstar.1 qstar.2 :=
    (isResolventFixedPoint_iff Ω Ωtilde M z₀ qstar.1 qstar.2).mpr
      ⟨fun k ↦ ⟨lt_of_lt_of_le hL₀_pos (hq_mem.1 k trivial).1,
        lt_of_lt_of_le hL₀_pos (hq_mem.2 k trivial).1⟩, hlim1, hlim2⟩
  obtain ⟨hq1, hq2⟩ := eq_resolventDelta_of_isResolventFixedPoint hΩ hΩ_tr hΩt hΩt_tr hM hz₀ hq_fp
  have hq_eq : qstar = p z₀ := Prod.ext hq1 hq2
  rw [hq_eq] at htend_q
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_iff_dist_tendsto_zero.mp htend_q).eventually (Iio_mem_nhds hε))
  have hlt : dist (p (seq (φ N))) (p z₀) < ε := hN N le_rfl
  linarith [hlt, hseq_far (φ N)]

/-- Real-analytic (`ContDiffAt ℝ ⊤`) smoothness of
`z ↦ (resolventDelta Ω Ωtilde M z, resolventDeltaTilde Ω Ωtilde M z)` on `{z < 0}`. -/
theorem contDiffAt_resolventDeltaPair {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z₀ : ℝ} (hz₀ : z₀ < 0) :
    ContDiffAt ℝ ⊤
      (fun z ↦ (resolventDelta Ω Ωtilde M z, resolventDeltaTilde Ω Ωtilde M z)) z₀ := by
  let p : ℝ → (Fin K → ℝ) × (Fin K → ℝ) :=
    fun z ↦ (resolventDelta Ω Ωtilde M z, resolventDeltaTilde Ω Ωtilde M z)
  let δ₀ := resolventDelta Ω Ωtilde M z₀
  let δtilde₀ := resolventDeltaTilde Ω Ωtilde M z₀
  let u₀ : ℝ × ((Fin K → ℝ) × (Fin K → ℝ)) := (z₀, (δ₀, δtilde₀))
  have hfp₀ := isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz₀
  have hpos₀ := ((isResolventFixedPoint_iff Ω Ωtilde M z₀ δ₀ δtilde₀).mp hfp₀).1
  let F := fpImplicitMap Ω Ωtilde M
  have hteq : (fun q : ℝ × ((Fin K → ℝ) × (Fin K → ℝ)) ↦ fpStepTransmit Ωtilde M q.1 q.2.1) =
      fun q ↦ fpStepReceive Ωtilde M q.1 q.2.1 := by
    funext q k
    rw [fpStepTransmit_apply, fpStepReceive_apply, thetaTransmit_def, thetaReceive_def]
  have hcd_F : ContDiffAt ℝ ⊤ F u₀ := by
    have hfun : F = fun q : ℝ × ((Fin K → ℝ) × (Fin K → ℝ)) ↦
        (q.2.1 - fpStepReceive Ω M q.1 q.2.2, q.2.2 - fpStepReceive Ωtilde M q.1 q.2.1) := by
      funext q
      rw [show F = fpImplicitMap Ω Ωtilde M from rfl, fpImplicitMap_apply,
        show fpStepTransmit Ωtilde M q.1 q.2.1 = fpStepReceive Ωtilde M q.1 q.2.1 from
          congrFun hteq q]
    rw [hfun]
    have h1 := (contDiffAt_fst.comp u₀ contDiffAt_snd).sub
      ((contDiffAt_fpStepReceive hΩ M hz₀ (fun k ↦ (hpos₀ k).2.le)).comp u₀
        (contDiffAt_fst.prodMk (contDiffAt_snd.comp u₀ contDiffAt_snd)))
    have h2 := (contDiffAt_snd.comp u₀ contDiffAt_snd).sub
      ((contDiffAt_fpStepReceive hΩt M hz₀ (fun k ↦ (hpos₀ k).1.le)).comp u₀
        (contDiffAt_fst.prodMk (contDiffAt_fst.comp u₀ contDiffAt_snd)))
    exact h1.prodMk h2
  let L₁ := fpStepReceiveDerivCLM Ω M z₀ δtilde₀
  let L₂ := fpStepReceiveDerivCLM Ωtilde M z₀ δ₀
  let qFst := ContinuousLinearMap.fst ℝ ℝ ((Fin K → ℝ) × (Fin K → ℝ))
  let qSnd := ContinuousLinearMap.snd ℝ ℝ ((Fin K → ℝ) × (Fin K → ℝ))
  let dFst := (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → ℝ)).comp qSnd
  let dSnd := (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → ℝ)).comp qSnd
  let dF := (dFst - L₁.comp (qFst.prod dSnd)).prod (dSnd - L₂.comp (qFst.prod dFst))
  have hfd_F : HasFDerivAt F dF u₀ := by
    have hfd1 := dFst.hasFDerivAt.sub
      ((hasFDerivAt_fpStepReceive hΩ M hz₀ (fun k ↦ (hpos₀ k).2.le)).comp u₀
        (qFst.prod dSnd).hasFDerivAt)
    have hfd2 := dSnd.hasFDerivAt.sub
      ((hasFDerivAt_fpStepReceive hΩt M hz₀ (fun k ↦ (hpos₀ k).1.le)).comp u₀
        (qFst.prod dFst).hasFDerivAt)
    have hfd2' : HasFDerivAt (fun q : ℝ × ((Fin K → ℝ) × (Fin K → ℝ)) ↦
        q.2.2 - fpStepTransmit Ωtilde M q.1 q.2.1) (dSnd - L₂.comp (qFst.prod dFst)) u₀ := by
      have hfun2 : (fun q : ℝ × ((Fin K → ℝ) × (Fin K → ℝ)) ↦
          q.2.2 - fpStepTransmit Ωtilde M q.1 q.2.1) =
          (fun q : ℝ × ((Fin K → ℝ) × (Fin K → ℝ)) ↦
            q.2.2 - fpStepReceive Ωtilde M q.1 q.2.1) := by
        funext q; rw [congrFun hteq q]
      rw [hfun2]; exact hfd2
    exact hfd1.prodMk hfd2'
  have hcomp_eq : fderiv ℝ F u₀ ∘L
      ContinuousLinearMap.inr ℝ ℝ ((Fin K → ℝ) × (Fin K → ℝ)) =
      resolventBlockJacobianCLM z₀ (resolventCoupling Ω M (thetaReceive Ω z₀ δtilde₀)
        (thetaReceive Ω z₀ δtilde₀))
        (resolventCoupling Ωtilde M (thetaTransmit Ωtilde z₀ δ₀)
          (thetaTransmit Ωtilde z₀ δ₀)) := by
    rw [hfd_F.fderiv]
    refine ContinuousLinearMap.ext fun ⟨u, utilde⟩ ↦
      Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.prod_apply, sub_apply, dF, dFst, dSnd, qFst, qSnd,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', L₁,
        fpStepReceiveDerivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, resolventBlockJacobianCLM_apply]
      simp
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.prod_apply, sub_apply, dF, dFst, dSnd, qFst, qSnd,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', L₂,
        fpStepReceiveDerivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, resolventBlockJacobianCLM_apply, thetaTransmit_def, thetaReceive_def]
      simp
  have hinv : (fderiv ℝ F u₀ ∘L
      ContinuousLinearMap.inr ℝ ℝ ((Fin K → ℝ) × (Fin K → ℝ))).IsInvertible := by
    rw [hcomp_eq]
    exact isInvertible_resolventBlockJacobian hΩ hΩ_tr hΩt hΩt_tr hM hz₀ hfp₀
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hcd_F.implicitFunction htop hinv
  have hev_graph : ∀ᶠ y in 𝓝 z₀, F (y, p y) = F u₀ := by
    filter_upwards [isOpen_Iio.mem_nhds hz₀] with y hy
    have hfp_y := ((isResolventFixedPoint_iff Ω Ωtilde M y _ _).mp
      (isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hy)).2
    have hfp_0 := ((isResolventFixedPoint_iff Ω Ωtilde M z₀ _ _).mp hfp₀).2
    dsimp only [F, p, u₀, δ₀, δtilde₀]
    rw [fpImplicitMap_apply, fpImplicitMap_apply, ← hfp_y.1, ← hfp_y.2]
    conv_rhs => rw [← hfp_0.1, ← hfp_0.2]
    simp
  have hev_eq : ψ =ᶠ[𝓝 z₀] p := by
    have htend : Tendsto (fun y ↦ (y, p y)) (𝓝 z₀) (𝓝 u₀) :=
      continuousAt_id.tendsto.prodMk_nhds
        (continuousAt_resolventDeltaPair hΩ hΩ_tr hΩt hΩt_tr hM hz₀).tendsto
    filter_upwards [htend.eventually (hcd_F.eventually_apply_eq_iff_implicitFunction htop hinv),
      hev_graph] with y hy_iff hy_F
    exact hy_iff.mp hy_F
  exact (hcd_F.contDiffAt_implicitFunction htop hinv).congr_of_eventuallyEq hev_eq.symm

/-- Existence of the derivative (`HasDerivAt`) for `resolventDelta` at any `z < 0`. -/
theorem hasDerivAt_resolventDelta {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    HasDerivAt (resolventDelta Ω Ωtilde M) (deriv (resolventDelta Ω Ωtilde M) z) z :=
  ((contDiffAt_fst.comp z
    (contDiffAt_resolventDeltaPair hΩ hΩ_tr hΩt hΩt_tr hM hz)).differentiableAt
    (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).hasDerivAt

/-- Existence of the derivative (`HasDerivAt`) for `resolventDeltaTilde` at any `z < 0`. -/
theorem hasDerivAt_resolventDeltaTilde {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    HasDerivAt (resolventDeltaTilde Ω Ωtilde M) (deriv (resolventDeltaTilde Ω Ωtilde M) z) z :=
  ((contDiffAt_snd.comp z
    (contDiffAt_resolventDeltaPair hΩ hΩ_tr hΩt hΩt_tr hM hz)).differentiableAt
    (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).hasDerivAt

/-- Sensitivity ODE (`appendix-de-proof.tex` eq. (66)) satisfied by `resolventDelta` and
`resolventDeltaTilde` at every `z < 0`. -/
theorem resolventDelta_ode {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    let δ := resolventDelta Ω Ωtilde M z
    let δtilde := resolventDeltaTilde Ω Ωtilde M z
    let Θ := thetaReceive Ω z δtilde
    let Θtilde := thetaTransmit Ωtilde z δ
    let Γ := resolventCoupling Ω M Θ Θ
    let Γtilde := resolventCoupling Ωtilde M Θtilde Θtilde
    let v := resolventVec Ω M Θ
    let vtilde := resolventVec Ωtilde M Θtilde
    (1 - z ^ 2 • (Γ * Γtilde)) *ᵥ (fun k ↦ deriv (fun y ↦ resolventDelta Ω Ωtilde M y k) z) = v ∧
      (1 - z ^ 2 • (Γtilde * Γ)) *ᵥ
        (fun k ↦ deriv (fun y ↦ resolventDeltaTilde Ω Ωtilde M y k) z) = vtilde := by
  intro δ δtilde Θ Θtilde Γ Γtilde v vtilde
  have hfp := isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz
  have hpos := ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).1
  have hδ := hasDerivAt_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz
  have hδt := hasDerivAt_resolventDeltaTilde hΩ hΩ_tr hΩt hΩt_tr hM hz
  let δ' := deriv (resolventDelta Ω Ωtilde M) z
  let δtilde' := deriv (resolventDeltaTilde Ω Ωtilde M) z
  have hcoord1 : (fun k ↦ deriv (fun y ↦ resolventDelta Ω Ωtilde M y k) z) = δ' := funext fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt
      z hδ).deriv
  have hcoord2 : (fun k ↦ deriv (fun y ↦ resolventDeltaTilde Ω Ωtilde M y k) z) = δtilde' :=
    funext fun k ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt
        z hδt).deriv
  have hev1 : resolventDelta Ω Ωtilde M =ᶠ[𝓝 z]
      fun y ↦ fpStepReceive Ω M y (resolventDeltaTilde Ω Ωtilde M y) := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with y hy
    exact ((isResolventFixedPoint_iff Ω Ωtilde M y _ _).mp
      (isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hy)).2.1
  have hev2 : resolventDeltaTilde Ω Ωtilde M =ᶠ[𝓝 z]
      fun y ↦ fpStepReceive Ωtilde M y (resolventDelta Ω Ωtilde M y) := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with y hy
    have hy2 := ((isResolventFixedPoint_iff Ω Ωtilde M y _ _).mp
      (isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hy)).2.2
    ext k; rw [congrFun hy2 k, fpStepTransmit_apply, fpStepReceive_apply, thetaTransmit_def,
      thetaReceive_def]
  have hcomp1 := ((hasFDerivAt_fpStepReceive hΩ M hz (fun k ↦ (hpos k).2.le)).comp z
    ((hasDerivAt_id z).hasFDerivAt.prodMk hδt.hasFDerivAt)).hasDerivAt
  have hcomp2 := ((hasFDerivAt_fpStepReceive hΩt M hz (fun k ↦ (hpos k).1.le)).comp z
    ((hasDerivAt_id z).hasFDerivAt.prodMk hδ.hasFDerivAt)).hasDerivAt
  have heq1 : δ' = (-z)⁻¹ • δ + z • (Γ *ᵥ δtilde') := by
    have h1 := (hδ.congr_of_eventuallyEq hev1.symm).unique hcomp1
    have hfp_d := ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).2.1
    simpa [fpStepReceiveDerivCLM, ← hfp_d, Γ, Θ] using h1
  have heq2 : δtilde' = (-z)⁻¹ • δtilde + z • (Γtilde *ᵥ δ') := by
    have h2 := (hδt.congr_of_eventuallyEq hev2.symm).unique hcomp2
    have hfp_dt : fpStepReceive Ωtilde M z δ = δtilde := by
      ext k
      have hk := congrFun ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).2.2 k
      rw [fpStepReceive_apply, thetaReceive_def, ← thetaTransmit_def, ← fpStepTransmit_apply, ← hk]
    simpa [fpStepReceiveDerivCLM, hfp_dt, Γtilde, Θtilde, thetaTransmit_def, thetaReceive_def]
      using h2
  obtain ⟨hid1, hid2⟩ := inv_neg_smul_resolventDelta_eq hΩ hΩt hz hfp
  rw [hcoord1, hcoord2]
  constructor
  · have hsub : δ' = (-z)⁻¹ • δ - Γ *ᵥ δtilde + (z ^ 2 • (Γ * Γtilde)) *ᵥ δ' := by
      conv_lhs => rw [heq1, heq2]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul, smul_smul,
        show z * (-z)⁻¹ = -1 by rw [inv_neg, mul_neg, mul_inv_cancel₀ hz.ne],
        neg_one_smul, ← sq, Matrix.smul_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
      abel
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← show (-z)⁻¹ • δ - Γ *ᵥ δtilde = v by
      rw [hid1, add_sub_cancel_right]]
    exact sub_eq_of_eq_add hsub
  · have hsub : δtilde' = (-z)⁻¹ • δtilde - Γtilde *ᵥ δ + (z ^ 2 • (Γtilde * Γ)) *ᵥ δtilde' := by
      conv_lhs => rw [heq2, heq1]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul, smul_smul,
        show z * (-z)⁻¹ = -1 by rw [inv_neg, mul_neg, mul_inv_cancel₀ hz.ne],
        neg_one_smul, ← sq, Matrix.smul_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
      abel
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← show (-z)⁻¹ • δtilde - Γtilde *ᵥ δ = vtilde by
      rw [hid2, add_sub_cancel_right]]
    exact sub_eq_of_eq_add hsub

private lemma loewner_smul_one_le_thetaReceive_of_le {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ}
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} {z : ℝ} (hz : z < 0)
    {δtilde : Fin K → ℝ} (hδt0 : ∀ k, 0 ≤ δtilde k)
    (hδt_le : ∀ k, δtilde k ≤ (-z * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re) :
    (((|z| + ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re)⁻¹ : ℝ) : ℂ) •
      (1 : Matrix ιr ιr ℂ) ≤ thetaReceive Ω z δtilde := by
  let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
  have hCr_nn : 0 ≤ Cr := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))) (hΩt_tr l).le
  have hmz : 0 < -z := neg_pos.mpr hz
  have hS : (1 + ∑ l : Fin K, (δtilde l : ℂ) • Ω l).PosDef :=
    posDef_one_add_sum_smul_real hΩ hδt0
  have hΩ_le : ∀ l, Ω l ≤ ‖Ω l‖ • (1 : Matrix ιr ιr ℂ) := fun l ↦ by
    by_cases hne : Nonempty ιr
    · rw [Matrix.le_iff, show ‖Ω l‖ • (1 : Matrix ιr ιr ℂ) = (‖Ω l‖ : ℂ) • 1 by
        ext i j; simp [Complex.real_smul]]
      have hneg := (hΩ l).isHermitian.neg.posSemidef_sub_minEigenvalue_smul_one
      rw [(hΩ l).isHermitian.minEigenvalue_neg, ← (hΩ l).l2_opNorm_eq_maxEigenvalue] at hneg
      convert hneg using 1; ext i j; simp [sub_eq_add_neg, add_comm]
    · have : IsEmpty ιr := not_nonempty_iff.mp hne
      rw [Matrix.le_iff]; convert Matrix.PosSemidef.zero using 1; ext i; exact isEmptyElim i
  have hsum_le : ∑ l : Fin K, (δtilde l : ℂ) • Ω l ≤
      ((-z)⁻¹ * Cr) • (1 : Matrix ιr ιr ℂ) := by
    calc ∑ l : Fin K, (δtilde l : ℂ) • Ω l
        = ∑ l : Fin K, δtilde l • Ω l :=
            Finset.sum_congr rfl fun l _ ↦ by ext i j; simp [Complex.real_smul]
      _ ≤ ∑ l : Fin K, ((-z)⁻¹ * (‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re)) •
            (1 : Matrix ιr ιr ℂ) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have h1 : δtilde l • Ω l ≤ (δtilde l * ‖Ω l‖) • (1 : Matrix ιr ιr ℂ) := by
            rw [Matrix.le_iff, ← smul_smul, ← smul_sub]
            exact (Matrix.le_iff.mp (hΩ_le l)).smul (hδt0 l)
          refine h1.trans ?_
          rw [Matrix.le_iff, ← sub_smul]
          have hcoef : δtilde l * ‖Ω l‖ ≤
              (-z)⁻¹ * (‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) := by
            calc δtilde l * ‖Ω l‖
                ≤ ((-z * (M l : ℝ))⁻¹ * (Ωtilde l).trace.re) * ‖Ω l‖ :=
                  mul_le_mul_of_nonneg_right (hδt_le l) (norm_nonneg _)
              _ = (-z)⁻¹ * (‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) := by
                  rw [mul_inv]; ring
          exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hcoef)
      _ = ((-z)⁻¹ * Cr) • (1 : Matrix ιr ιr ℂ) := by
          simp only [← Finset.sum_smul, Cr, ← Finset.mul_sum]
  have hSle : 1 + ∑ l : Fin K, (δtilde l : ℂ) • Ω l ≤
      (1 + (-z)⁻¹ * Cr) • (1 : Matrix ιr ιr ℂ) := by
    rw [add_smul, one_smul]; exact add_le_add_right hsum_le 1
  have hinv : (1 + (-z)⁻¹ * Cr)⁻¹ • (1 : Matrix ιr ιr ℂ) ≤
      (1 + ∑ l : Fin K, (δtilde l : ℂ) • Ω l)⁻¹ := by
    have h1Cr : ((1 + (-z)⁻¹ * Cr : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hinv_smul : ((1 + (-z)⁻¹ * Cr) • (1 : Matrix ιr ιr ℂ))⁻¹ =
        (1 + (-z)⁻¹ * Cr)⁻¹ • (1 : Matrix ιr ιr ℂ) := by
      have hc : (1 + (-z)⁻¹ * Cr : ℝ) • (1 : Matrix ιr ιr ℂ) =
          ((1 + (-z)⁻¹ * Cr : ℝ) : ℂ) • 1 := by ext i j; simp [Complex.real_smul]
      have hcinv : (1 + (-z)⁻¹ * Cr : ℝ)⁻¹ • (1 : Matrix ιr ιr ℂ) =
          (((1 + (-z)⁻¹ * Cr : ℝ) : ℂ))⁻¹ • 1 := by ext i j; simp [Complex.real_smul]
      rw [hc, hcinv]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1Cr, one_smul,
        Matrix.mul_one]
    rw [← hinv_smul]
    exact hS.inv_le_inv hSle
  have hscale : ((-z)⁻¹ * (1 + (-z)⁻¹ * Cr)⁻¹) • (1 : Matrix ιr ιr ℂ) ≤
      thetaReceive Ω z δtilde := by
    rw [thetaReceive_def, show (-z⁻¹ : ℝ) = (-z)⁻¹ by ring,
      show (((-z)⁻¹ : ℝ) : ℂ) • (1 + ∑ l, (δtilde l : ℂ) • Ω l)⁻¹ =
        (-z)⁻¹ • (1 + ∑ l, (δtilde l : ℂ) • Ω l)⁻¹ by ext i j; simp [Complex.real_smul],
      Matrix.le_iff, ← smul_smul, ← smul_sub]
    exact (Matrix.le_iff.mp hinv).smul (inv_nonneg.mpr hmz.le)
  have hscalar : (-z)⁻¹ * (1 + (-z)⁻¹ * Cr)⁻¹ = (|z| + Cr)⁻¹ := by
    rw [abs_of_neg hz, ← mul_inv, mul_add, mul_one, mul_inv_cancel_left₀ hmz.ne']
  rw [hscalar] at hscale
  simpa only [show ((|z| + Cr)⁻¹ : ℝ) • (1 : Matrix ιr ιr ℂ) =
      (((|z| + Cr)⁻¹ : ℝ) : ℂ) • 1 by ext i j; simp [Complex.real_smul]] using hscale

/-- Quantitative two-sided derivative and vector bounds (`appendix-de-proof.tex` eq. (80)) for
`resolventDelta` and `resolventDeltaTilde` at every `z < 0`. -/
theorem resolventDelta_deriv_bounds {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) (k : Fin K) :
    let δ := resolventDelta Ω Ωtilde M z
    let δtilde := resolventDeltaTilde Ω Ωtilde M z
    let Θ := thetaReceive Ω z δtilde
    let Θtilde := thetaTransmit Ωtilde z δ
    let v := resolventVec Ω M Θ
    let vtilde := resolventVec Ωtilde M Θtilde
    (M k : ℝ)⁻¹ * (Ω k).trace.re /
        (|z| + ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) ^ 2 ≤ v k ∧
      v k ≤ deriv (fun y ↦ resolventDelta Ω Ωtilde M y k) z ∧
      deriv (fun y ↦ resolventDelta Ω Ωtilde M y k) z ≤ (-z)⁻¹ * δ k ∧
      (-z)⁻¹ * δ k ≤ (M k : ℝ)⁻¹ * (Ω k).trace.re / z ^ 2 ∧
      (M k : ℝ)⁻¹ * (Ωtilde k).trace.re /
        (|z| + ∑ l : Fin K, ‖Ωtilde l‖ * (M l : ℝ)⁻¹ * (Ω l).trace.re) ^ 2 ≤ vtilde k ∧
      vtilde k ≤ deriv (fun y ↦ resolventDeltaTilde Ω Ωtilde M y k) z ∧
      deriv (fun y ↦ resolventDeltaTilde Ω Ωtilde M y k) z ≤ (-z)⁻¹ * δtilde k ∧
      (-z)⁻¹ * δtilde k ≤ (M k : ℝ)⁻¹ * (Ωtilde k).trace.re / z ^ 2 := by
  intro δ δtilde Θ Θtilde v vtilde
  have hfp := isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz
  have hpos := ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).1
  have hΘ : Θ.PosDef := thetaReceive_posDef hΩ hz (fun j ↦ (hpos j).2.le)
  have hΘt : Θtilde.PosDef := thetaTransmit_posDef hΩt hz (fun j ↦ (hpos j).1.le)
  let Γ := resolventCoupling Ω M Θ Θ
  let Γtilde := resolventCoupling Ωtilde M Θtilde Θtilde
  have hΓ_nn : ∀ i j, 0 ≤ Γ i j := resolventCoupling_nonneg hΩ M hΘ.posSemidef
  have hΓt_nn : ∀ i j, 0 ≤ Γtilde i j := resolventCoupling_nonneg hΩt M hΘt.posSemidef
  have hv_pos : ∀ j, 0 < v j := fun j ↦ resolventVec_pos (hΩ j) (hΩ_tr j) (hM j) hΘ
  have hvt_pos : ∀ j, 0 < vtilde j := fun j ↦ resolventVec_pos (hΩt j) (hΩt_tr j) (hM j) hΘt
  obtain ⟨hid1, hid2⟩ := one_sub_sq_mul_resolventCoupling_mulVec_delta hΩ hΩt hz hfp
  obtain ⟨hode1, hode2⟩ := resolventDelta_ode hΩ hΩ_tr hΩt hΩt_tr hM hz
  let δ' : Fin K → ℝ := fun j ↦ deriv (fun y ↦ resolventDelta Ω Ωtilde M y j) z
  let δtilde' : Fin K → ℝ := fun j ↦ deriv (fun y ↦ resolventDeltaTilde Ω Ωtilde M y j) z
  have h1Rw : ∀ j, 0 < ((1 - z ^ 2 • (Γ * Γtilde)) *ᵥ δ) j := fun j ↦ by
    rw [congrFun hid1 j, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hz) (hv_pos j))
      (mul_nonneg (sq_nonneg z) (mulVec_nonneg hΓ_nn (fun l ↦ (hvt_pos l).le) j))
  have h2Rw : ∀ j, 0 < ((1 - z ^ 2 • (Γtilde * Γ)) *ᵥ δtilde) j := fun j ↦ by
    rw [congrFun hid2 j, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hz) (hvt_pos j))
      (mul_nonneg (sq_nonneg z) (mulVec_nonneg hΓt_nn (fun l ↦ (hv_pos l).le) j))
  have hR_nn : ∀ i j, 0 ≤ (z ^ 2 • (Γ * Γtilde)) i j :=
    fun i j ↦ mul_nonneg (sq_nonneg z) (coupling_mul_nonneg hΓ_nn hΓt_nn i j)
  have hRt_nn : ∀ i j, 0 ≤ (z ^ 2 • (Γtilde * Γ)) i j :=
    fun i j ↦ mul_nonneg (sq_nonneg z) (coupling_mul_nonneg hΓt_nn hΓ_nn i j)
  have hδ'_nn : ∀ j, 0 ≤ δ' j := nonneg_mulVec_of_one_sub_nonneg hR_nn
    (fun j ↦ (hpos j).1) h1Rw fun j ↦ by rw [congrFun hode1 j]; exact (hv_pos j).le
  have hδt'_nn : ∀ j, 0 ≤ δtilde' j := nonneg_mulVec_of_one_sub_nonneg hRt_nn
    (fun j ↦ (hpos j).2) h2Rw fun j ↦ by rw [congrFun hode2 j]; exact (hvt_pos j).le
  have hv_le_δ' : v k ≤ δ' k := by
    have hk := congrFun hode1 k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hk
    have hmul_nn : 0 ≤ ((z ^ 2 • (Γ * Γtilde)) *ᵥ δ') k := mulVec_nonneg hR_nn hδ'_nn k
    linarith
  have hvt_le_δt' : vtilde k ≤ δtilde' k := by
    have hk := congrFun hode2 k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hk
    have hmul_nn : 0 ≤ ((z ^ 2 • (Γtilde * Γ)) *ᵥ δtilde') k :=
      mulVec_nonneg hRt_nn hδt'_nn k
    linarith
  have hδ'_le_inv : δ' k ≤ (-z)⁻¹ * δ k := by
    have hdiff : ∀ j, 0 ≤ ((1 - z ^ 2 • (Γ * Γtilde)) *ᵥ ((-z)⁻¹ • δ - δ')) j := fun j ↦ by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        congrFun hid1 j, congrFun hode1 j, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ (neg_pos.mpr hz).ne',
        one_mul, add_sub_cancel_left]
      exact mul_nonneg (inv_nonneg.mpr (neg_pos.mpr hz).le)
        (mul_nonneg (sq_nonneg z) (mulVec_nonneg hΓ_nn (fun l ↦ (hvt_pos l).le) j))
    have hnn := nonneg_mulVec_of_one_sub_nonneg hR_nn (fun j ↦ (hpos j).1) h1Rw hdiff k
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hnn; linarith
  have hδt'_le_inv : δtilde' k ≤ (-z)⁻¹ * δtilde k := by
    have hdiff : ∀ j, 0 ≤ ((1 - z ^ 2 • (Γtilde * Γ)) *ᵥ ((-z)⁻¹ • δtilde - δtilde')) j :=
        fun j ↦ by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        congrFun hid2 j, congrFun hode2 j, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ (neg_pos.mpr hz).ne',
        one_mul, add_sub_cancel_left]
      exact mul_nonneg (inv_nonneg.mpr (neg_pos.mpr hz).le)
        (mul_nonneg (sq_nonneg z) (mulVec_nonneg hΓt_nn (fun l ↦ (hv_pos l).le) j))
    have hnn := nonneg_mulVec_of_one_sub_nonneg hRt_nn (fun j ↦ (hpos j).2) h2Rw hdiff k
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hnn; linarith
  have hδ_le_ub : ∀ j, δ j ≤ (-z * (M j : ℝ))⁻¹ * (Ω j).trace.re := fun j ↦ by
    rw [congrFun ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).2.1 j]
    exact (fpStepReceive_pos_and_le hΩ hΩ_tr hM hz (fun l ↦ (hpos l).2.le) j).2
  have hδt_le_ub : ∀ j, δtilde j ≤ (-z * (M j : ℝ))⁻¹ * (Ωtilde j).trace.re := fun j ↦ by
    rw [congrFun ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).2.2 j]
    exact (fpStepTransmit_pos_and_le hΩt hΩt_tr hM hz (fun l ↦ (hpos l).1.le) j).2
  have hinv_δ_ub : (-z)⁻¹ * δ k ≤ (M k : ℝ)⁻¹ * (Ω k).trace.re / z ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (hδ_le_ub k)
      (inv_nonneg.mpr (neg_pos.mpr hz).le)).trans_eq ?_
    rw [mul_inv, div_eq_mul_inv]; ring
  have hinv_δt_ub : (-z)⁻¹ * δtilde k ≤ (M k : ℝ)⁻¹ * (Ωtilde k).trace.re / z ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (hδt_le_ub k)
      (inv_nonneg.mpr (neg_pos.mpr hz).le)).trans_eq ?_
    rw [mul_inv, div_eq_mul_inv]; ring
  have hv_lb : (M k : ℝ)⁻¹ * (Ω k).trace.re /
      (|z| + ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) ^ 2 ≤ v k := by
    let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
    have hCr_nn : 0 ≤ Cr := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))) (hΩt_tr l).le
    have hc_pos : 0 < (|z| + Cr)⁻¹ :=
      inv_pos.mpr (add_pos_of_pos_of_nonneg (abs_pos.mpr hz.ne) hCr_nn)
    have htr_lb := trace_re_mul_sq_ge_of_smul_one_le (hΩ k) hΘ.isHermitian hc_pos.le
      (loewner_smul_one_le_thetaReceive_of_le hΩ hΩt_tr hz (fun j ↦ (hpos j).2.le) hδt_le_ub)
    calc (M k : ℝ)⁻¹ * (Ω k).trace.re / (|z| + Cr) ^ 2
        = (M k : ℝ)⁻¹ * ((|z| + Cr)⁻¹ ^ 2 * (Ω k).trace.re) := by
          rw [div_eq_mul_inv, inv_pow]; ring
      _ ≤ (M k : ℝ)⁻¹ * (Ω k * Θ * Θ).trace.re :=
          mul_le_mul_of_nonneg_left htr_lb (inv_nonneg.mpr (Nat.cast_nonneg (M k)))
      _ = v k := rfl
  have hvt_lb : (M k : ℝ)⁻¹ * (Ωtilde k).trace.re /
      (|z| + ∑ l : Fin K, ‖Ωtilde l‖ * (M l : ℝ)⁻¹ * (Ω l).trace.re) ^ 2 ≤ vtilde k := by
    let Ct := ∑ l : Fin K, ‖Ωtilde l‖ * (M l : ℝ)⁻¹ * (Ω l).trace.re
    have hCt_nn : 0 ≤ Ct := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))) (hΩ_tr l).le
    have hc_pos : 0 < (|z| + Ct)⁻¹ :=
      inv_pos.mpr (add_pos_of_pos_of_nonneg (abs_pos.mpr hz.ne) hCt_nn)
    have hθt_lb := loewner_smul_one_le_thetaReceive_of_le hΩt hΩ_tr hz
      (fun j ↦ (hpos j).1.le) hδ_le_ub
    rw [show thetaReceive Ωtilde z δ = Θtilde by
      simp [Θtilde, thetaTransmit_def, thetaReceive_def]] at hθt_lb
    have htr_lb := trace_re_mul_sq_ge_of_smul_one_le (hΩt k) hΘt.isHermitian hc_pos.le hθt_lb
    calc (M k : ℝ)⁻¹ * (Ωtilde k).trace.re / (|z| + Ct) ^ 2
        = (M k : ℝ)⁻¹ * ((|z| + Ct)⁻¹ ^ 2 * (Ωtilde k).trace.re) := by
          rw [div_eq_mul_inv, inv_pow]; ring
      _ ≤ (M k : ℝ)⁻¹ * (Ωtilde k * Θtilde * Θtilde).trace.re :=
          mul_le_mul_of_nonneg_left htr_lb (inv_nonneg.mpr (Nat.cast_nonneg (M k)))
      _ = vtilde k := rfl
  exact ⟨hv_lb, hv_le_δ', hδ'_le_inv, hinv_δ_ub, hvt_lb, hvt_le_δt', hδt'_le_inv, hinv_δt_ub⟩

end

end Papers.arxiv_2607_17877

end
