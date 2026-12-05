module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_03061.Defs
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Sum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Conley–Zehnder Elementary Blocks and Symplectic Block Sums

This module formalizes planar rotations, the three elementary Conley–Zehnder symplectic blocks
(hyperbolic Type 1, elliptic Type 2, and complex loxodromic Type 3), their unitary retractions and
Iwasawa deformations, and symplectic reindexing and block direct sums (`IsCZStandardBlockSum`),
supporting Section 6 of Sylvain E. Cappell and Edward Y. Miller,
*Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`), under standard Lean
axioms.

Two minor typos in Section 6 of `arXiv:2609.03061v1` are noted in the statements:
in Type 2 (elliptic plane), the unit-circle non-degeneracy condition is
`Real.sin α ≠ 0` (equivalently `Circle.exp α ≠ ±1`) rather than `α ≠ ±1`;
in Type 3 (complex loxodromic quadruple), the eigenvalues of the unitary retraction `G[M[3]]`
are `{e^{iθ}, e^{-iθ}}` (since `R(θ)` has eigenvalues `e^{±iθ}`) rather than `{e^{iθ}, e^{iθ}}`.

## Main declarations

* **Planar rotations**: `rotMat2`, `rotMat2_def`, `rotMat2_zero`, `rotMat2_add`, `rotMat2_neg`,
  `rotMat2_transpose`, `rotMat2_mul_transpose`, `rotMat2_transpose_mul`, `contDiff_rotMat2`,
  `planarRot`, `coe_planarRot`, `planarRot_toBlocks`, `planarRot_zero`, `planarRot_add`,
  `planarRot_neg`, `planarRot_inv`, `unitaryRetract_planarRot`, `contDiff_planarRot`.
* **Elementary Conley–Zehnder blocks**:
  - Type 1 (hyperbolic): `czHyperbolicBlock`, `coe_czHyperbolicBlock`,
    `unitaryRetract_czHyperbolicBlock`, `iwasawaDeform_czHyperbolicBlock`.
  - Type 2 (elliptic): `czEllipticBlock`, `coe_czEllipticBlock`, `unitaryRetract_czEllipticBlock`,
    `iwasawaDeform_czEllipticBlock`, `charpoly_unitaryRetract_czEllipticBlock`.
  - Type 3 (loxodromic): `czLoxodromicBlock`, `coe_czLoxodromicBlock`,
    `unitaryRetract_czLoxodromicBlock`, `charpoly_roots_unitaryRetract_czLoxodromicBlock`,
    `iwasawaDeform_czLoxodromicBlock`.
* **Symplectic reindexing and block direct sums**: `symplecticReindex`, `coe_symplecticReindex`,
  `symplecticReindex_refl`, `symplecticReindex_mul`, `symplecticReindex_one`,
  `symplecticReindex_inv`, `symplecticBlockSum`, `coe_symplecticBlockSum`,
  `symplecticBlockSum_mul`, `symplecticBlockSum_one`, `symplecticBlockSum_inv`,
  `IsCZStandardBlockSum`, `IsCZStandardBlockSum.reindex_finCongr`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Complex Filter Matrix Polynomial Set
open TauCeti (coe_unitaryTorusHom unitaryTorusHom)
open scoped ComplexOrder _root_.ContDiff MatrixOrder Matrix.Norms.L2Operator

/-- Real normed algebra structure on square real matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealCZB {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal

/-! ### Private Helpers -/

private lemma map_ofReal_mul {m l p : Type*} [Fintype l] (A : Matrix m l ℝ) (B : Matrix l p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma scalar_one_rpow {k : Type*} [Fintype k] [DecidableEq k] (c : ℝ) (hc : 0 < c)
    (s : ℝ) : (c • (1 : Matrix k k ℝ)) ^ s = (c ^ s) • (1 : Matrix k k ℝ) := by
  let X : Matrix k k ℝ := Real.log c • (1 : Matrix k k ℝ)
  have hX : X.IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [X, hij, Ne.symm]
  have hexpX : NormedSpace.exp X = c • (1 : Matrix k k ℝ) := by
    rw [show X = Real.log c • (1 : Matrix k k ℝ) from rfl,
      NormedSpace.exp_real_smul_one, Real.exp_log hc]
  have hP : (c • (1 : Matrix k k ℝ)).PosDef := hexpX ▸ hX.posDef_exp
  have hlog : cfc Real.log (c • (1 : Matrix k k ℝ)) = X := by
    rw [← hexpX]; exact hX.cfc_log_exp
  rw [hP.rpow_eq_exp_smul_cfc_log s, hlog, smul_smul, NormedSpace.exp_real_smul_one,
    mul_comm, ← Real.rpow_def_of_pos hc s]

private lemma contDiff_of_entries {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℝ → Matrix m m ℝ} (hf : ∀ i j, ContDiff ℝ ⊤ (fun t ↦ f t i j)) :
    ContDiff ℝ ⊤ f :=
  (({ toFun := fun g i j ↦ g (i, j), invFun := fun M p ↦ M p.1 p.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
      (m × m → ℝ) ≃ₗ[ℝ] Matrix m m ℝ).toLinearMap.toContinuousLinearMap.contDiff
    (n := (⊤ : WithTop ℕ∞))).comp (contDiff_pi.mpr fun p ↦ hf p.1 p.2)

private lemma iwasawa_blocks {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    let U := unitaryRetract M
    let X := (U : Matrix n n ℂ).map Complex.re
    let Y := (U : Matrix n n ℂ).map Complex.im
    let R := gramBlock M.1 ^ (1 / 2 : ℝ)
    let R' := gramBlock M.1 ^ (-(1 / 2 : ℝ))
    let α := symmShearBlock M.1
    M.1.toBlocks₁₁ = X * R ∧ M.1.toBlocks₂₁ = Y * R ∧
      M.1.toBlocks₁₂ = X * R * α - Y * R' ∧ M.1.toBlocks₂₂ = Y * R * α + X * R' := by
  intro U X Y R R' α
  have hiw := congrArg Subtype.val (iwasawa_decomposition M)
  have hU : (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      Matrix.fromBlocks X (-Y) Y X := by
    ext (i | i) (j | j) <;> simp [X, Y, coe_unitaryInclusion, realify_apply_inl_inl,
      realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hU, coe_iwasawaDiag, coe_iwasawaUnipotent,
    fromBlocks_multiply, fromBlocks_multiply] at hiw
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.neg_mul] at hiw
  rw [hiw]
  exact ⟨rfl, rfl, by dsimp only [R, R', α]; ext i j; simp [sub_eq_add_neg], rfl⟩

private lemma unitary_real_imag_rel {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    let X := (U : Matrix n n ℂ).map Complex.re
    let Y := (U : Matrix n n ℂ).map Complex.im
    Xᵀ * X + Yᵀ * Y = 1 ∧ Xᵀ * Y - Yᵀ * X = 0 := by
  intro X Y
  let M : Matrix n n ℂ := U
  have hU : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have hexp (i j : n) :
      ((Xᵀ * X + Yᵀ * Y) i j : ℂ) + (((Xᵀ * Y - Yᵀ * X) i j : ℝ) : ℂ) * Complex.I =
        (Mᴴ * M) i j := by
    simp only [X, Y, M, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, sub_mul,
      Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    apply Complex.ext <;> simp; ring
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · have hre := congrArg Complex.re (hexp i j)
    rw [hU] at hre
    by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using hre
  · have him := congrArg Complex.im (hexp i j)
    rw [hU] at him
    by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using him

private lemma gramBlock_rpow_symm_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ Matrix.symplecticGroup n ℝ) (s t : ℝ) :
    (gramBlock M ^ s)ᵀ = gramBlock M ^ s ∧
      gramBlock M ^ s * gramBlock M ^ t = gramBlock M ^ (s + t) := by
  have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock hM)
  have hS := Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.rpow _ s hH)
  exact ⟨by simpa [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using hS.1.eq,
    (CFC.rpow_add (x := s) (y := t) hH.isUnit).symm⟩

private lemma gramBlock_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    gramBlock M.1 =
      M.1.toBlocks₁₁ᵀ * M.1.toBlocks₁₁ + M.1.toBlocks₂₁ᵀ * M.1.toBlocks₂₁ := by
  obtain ⟨h11, h21, -, -⟩ := iwasawa_blocks M
  obtain ⟨hXY1, -⟩ := unitary_real_imag_rel (unitaryRetract M)
  obtain ⟨hRT, hRR⟩ := gramBlock_rpow_symm_mul M.2 (1 / 2 : ℝ) (1 / 2 : ℝ)
  have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock M.2)
  have hRR' : gramBlock M.1 ^ (1 / 2 : ℝ) * gramBlock M.1 ^ (1 / 2 : ℝ) = gramBlock M.1 := by
    rw [hRR]; norm_num [CFC.rpow_one _ hH.nonneg]
  rw [h11, h21, transpose_mul, transpose_mul, hRT]
  set R := gramBlock M.1 ^ (1 / 2 : ℝ)
  set X := (unitaryRetract M : Matrix n n ℂ).map Complex.re
  set Y := (unitaryRetract M : Matrix n n ℂ).map Complex.im
  symm
  calc
    R * Xᵀ * (X * R) + R * Yᵀ * (Y * R) = R * ((Xᵀ * X + Yᵀ * Y) * R) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = gramBlock M.1 := by rw [hXY1, one_mul, hRR']

private lemma coe_unitaryRetract_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    (unitaryRetract M : Matrix n n ℂ) =
      (M.1.toBlocks₁₁.map Complex.ofReal + Complex.I • M.1.toBlocks₂₁.map Complex.ofReal) *
        (gramBlock M.1 ^ (-(1 / 2 : ℝ))).map Complex.ofReal := by
  obtain ⟨h11, h21, -, -⟩ := iwasawa_blocks M
  obtain ⟨-, hRR⟩ := gramBlock_rpow_symm_mul M.2 (1 / 2 : ℝ) (-(1 / 2 : ℝ))
  have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock M.2)
  have hR1 : gramBlock M.1 ^ (1 / 2 : ℝ) * gramBlock M.1 ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [hRR]; norm_num [CFC.rpow_zero _ hH.nonneg]
  set R := gramBlock M.1 ^ (1 / 2 : ℝ)
  set R' := gramBlock M.1 ^ (-(1 / 2 : ℝ))
  set X := (unitaryRetract M : Matrix n n ℂ).map Complex.re
  set Y := (unitaryRetract M : Matrix n n ℂ).map Complex.im
  rw [h11, h21, map_ofReal_mul, map_ofReal_mul, ← smul_mul_assoc, ← add_mul, Matrix.mul_assoc,
    ← map_ofReal_mul, hR1, Matrix.map_one Complex.ofReal rfl Complex.ofReal_one, mul_one]
  ext i j
  simp only [X, Y, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm I]
  exact (Complex.re_add_im _).symm

private lemma symmShearBlock_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    symmShearBlock M.1 =
      (gramBlock M.1)⁻¹ *
        (M.1.toBlocks₁₁ᵀ * M.1.toBlocks₁₂ + M.1.toBlocks₂₁ᵀ * M.1.toBlocks₂₂) := by
  obtain ⟨h11, h21, h12, h22⟩ := iwasawa_blocks M
  obtain ⟨hXY1, hXY2⟩ := unitary_real_imag_rel (unitaryRetract M)
  obtain ⟨hRT, _⟩ := gramBlock_rpow_symm_mul M.2 (1 / 2 : ℝ) (-(1 / 2 : ℝ))
  have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock M.2)
  have hRR' : gramBlock M.1 ^ (1 / 2 : ℝ) * gramBlock M.1 ^ (1 / 2 : ℝ) = gramBlock M.1 := by
    rw [(gramBlock_rpow_symm_mul M.2 (1 / 2 : ℝ) (1 / 2 : ℝ)).2]
    norm_num [CFC.rpow_one _ hH.nonneg]
  have hDinv : (gramBlock M.1)⁻¹ * gramBlock M.1 = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (posDef_gramBlock M.2).isUnit)
  set R := gramBlock M.1 ^ (1 / 2 : ℝ)
  set R' := gramBlock M.1 ^ (-(1 / 2 : ℝ))
  set X := (unitaryRetract M : Matrix n n ℂ).map Complex.re
  set Y := (unitaryRetract M : Matrix n n ℂ).map Complex.im
  set α := symmShearBlock M.1
  have hsub : M.1.toBlocks₁₁ᵀ * M.1.toBlocks₁₂ + M.1.toBlocks₂₁ᵀ * M.1.toBlocks₂₂ =
      gramBlock M.1 * α := by
    rw [h11, h21, h12, h22, transpose_mul, transpose_mul, hRT]
    have hZ : R * Xᵀ * (X * R * α - Y * R') + R * Yᵀ * (Y * R * α + X * R') =
        R * ((Xᵀ * X + Yᵀ * Y) * (R * α)) - R * ((Xᵀ * Y - Yᵀ * X) * R') := by
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [hZ, hXY1, hXY2, Matrix.zero_mul, Matrix.mul_zero, sub_zero, one_mul, ← Matrix.mul_assoc,
      hRR']
  rw [hsub, ← Matrix.mul_assoc, hDinv, one_mul]

/-! ### 1. Planar Rotations `R(θ)` and `planarRot` -/

/-- The `2 × 2` planar rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
def rotMat2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem rotMat2_def (θ : ℝ) :
    rotMat2 θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl

@[simp]
theorem rotMat2_zero : rotMat2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat2]

theorem rotMat2_add (θ₁ θ₂ : ℝ) : rotMat2 (θ₁ + θ₂) = rotMat2 θ₁ * rotMat2 θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem rotMat2_transpose (θ : ℝ) : (rotMat2 θ)ᵀ = rotMat2 (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat2, Real.cos_neg, Real.sin_neg]

theorem rotMat2_neg (θ : ℝ) : rotMat2 (-θ) = (rotMat2 θ)ᵀ :=
  (rotMat2_transpose θ).symm

theorem rotMat2_mul_transpose (θ : ℝ) : rotMat2 θ * (rotMat2 θ)ᵀ = 1 := by
  rw [rotMat2_transpose, ← rotMat2_add, add_neg_cancel, rotMat2_zero]

theorem rotMat2_transpose_mul (θ : ℝ) : (rotMat2 θ)ᵀ * rotMat2 θ = 1 := by
  rw [rotMat2_transpose, ← rotMat2_add, neg_add_cancel, rotMat2_zero]

theorem contDiff_rotMat2 : ContDiff ℝ ⊤ rotMat2 :=
  contDiff_of_entries fun i j ↦ by
    fin_cases i <;> fin_cases j
    · change ContDiff ℝ ⊤ Real.cos; fun_prop
    · change ContDiff ℝ ⊤ (fun θ ↦ -Real.sin θ); fun_prop
    · change ContDiff ℝ ⊤ Real.sin; fun_prop
    · change ContDiff ℝ ⊤ Real.cos; fun_prop

/-- Symplectic `2 × 2` rotation `K(e^{iθ}) = [[cos θ, -sin θ], [sin θ, cos θ]] ∈ Sp(2, ℝ)`. -/
def planarRot (θ : ℝ) : Matrix.symplecticGroup (Fin 1) ℝ :=
  unitaryInclusion (TauCeti.unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp θ)

@[simp]
theorem coe_planarRot (θ : ℝ) :
    (planarRot θ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      Matrix.fromBlocks (Matrix.scalar (Fin 1) (Real.cos θ))
        (Matrix.scalar (Fin 1) (-Real.sin θ))
        (Matrix.scalar (Fin 1) (Real.sin θ))
        (Matrix.scalar (Fin 1) (Real.cos θ)) := by
  ext (i | i) (j | j)
  all_goals
    fin_cases i; fin_cases j
    simp [planarRot, coe_unitaryInclusion, coe_unitaryTorusHom, realify_apply_inl_inl,
      realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem planarRot_toBlocks (θ : ℝ) :
    (planarRot θ).1.toBlocks₁₁ = Matrix.scalar (Fin 1) (Real.cos θ) ∧
      (planarRot θ).1.toBlocks₁₂ = Matrix.scalar (Fin 1) (-Real.sin θ) ∧
      (planarRot θ).1.toBlocks₂₁ = Matrix.scalar (Fin 1) (Real.sin θ) ∧
      (planarRot θ).1.toBlocks₂₂ = Matrix.scalar (Fin 1) (Real.cos θ) := by
  rw [coe_planarRot]
  exact ⟨toBlocks_fromBlocks₁₁ _ _ _ _, toBlocks_fromBlocks₁₂ _ _ _ _,
    toBlocks_fromBlocks₂₁ _ _ _ _, toBlocks_fromBlocks₂₂ _ _ _ _⟩

@[simp]
theorem planarRot_zero : planarRot 0 = 1 := by
  ext (i | i) (j | j)
  all_goals fin_cases i; fin_cases j; simp [coe_planarRot]

theorem planarRot_add (θ₁ θ₂ : ℝ) : planarRot (θ₁ + θ₂) = planarRot θ₁ * planarRot θ₂ := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coe_planarRot, fromBlocks_multiply, Real.cos_add, Real.sin_add, sub_eq_add_neg, add_comm]

theorem planarRot_neg (θ : ℝ) : planarRot (-θ) = (planarRot θ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← planarRot_add, neg_add_cancel, planarRot_zero]

@[simp]
theorem planarRot_inv (θ : ℝ) : (planarRot θ)⁻¹ = planarRot (-θ) :=
  (planarRot_neg θ).symm

@[simp]
theorem unitaryRetract_planarRot (θ : ℝ) :
    unitaryRetract (planarRot θ) =
      TauCeti.unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp θ := by
  simp [planarRot, unitaryRetract_unitaryInclusion]

theorem contDiff_planarRot :
    ContDiff ℝ ⊤ (fun θ ↦ (planarRot θ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :=
  contDiff_of_entries fun i j ↦ by
    rcases i with i | i <;> rcases j with j | j <;> (fin_cases i; fin_cases j)
    · simp only [coe_planarRot, fromBlocks_apply₁₁, scalar_apply, diagonal_apply_eq]; fun_prop
    · simp only [coe_planarRot, fromBlocks_apply₁₂, scalar_apply, diagonal_apply_eq]; fun_prop
    · simp only [coe_planarRot, fromBlocks_apply₂₁, scalar_apply, diagonal_apply_eq]; fun_prop
    · simp only [coe_planarRot, fromBlocks_apply₂₂, scalar_apply, diagonal_apply_eq]; fun_prop

/-! ### 2. Elementary Conley–Zehnder Blocks (Types 1, 2, 3) -/

/-- Type 1 Conley–Zehnder hyperbolic block `M[1](β) = diag(β, β⁻¹) ∈ Sp(2, ℝ)` for `β ≠ 0`. -/
def czHyperbolicBlock (β : ℝ) (hβ : β ≠ 0) : Matrix.symplecticGroup (Fin 1) ℝ :=
  ⟨Matrix.fromBlocks (Matrix.scalar (Fin 1) β) 0 0 (Matrix.scalar (Fin 1) β⁻¹),
    SymplecticGroup.fromBlocks_diagonal_mem <| by
      ext i j; fin_cases i; fin_cases j; simp [hβ]⟩

@[simp]
theorem coe_czHyperbolicBlock (β : ℝ) (hβ : β ≠ 0) :
    (czHyperbolicBlock β hβ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      Matrix.fromBlocks (Matrix.scalar (Fin 1) β) 0 0 (Matrix.scalar (Fin 1) β⁻¹) := rfl

private lemma scalar_fin_one_eq_smul (c : ℝ) :
    Matrix.scalar (Fin 1) c = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

theorem unitaryRetract_czHyperbolicBlock (β : ℝ) (hβ : β ≠ 0) :
    (unitaryRetract (czHyperbolicBlock β hβ) : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.scalar (Fin 1) (Real.sign β : ℂ) := by
  have hG : gramBlock (czHyperbolicBlock β hβ).1 = Matrix.scalar (Fin 1) (β ^ 2) := by
    rw [gramBlock_symplectic]
    ext i j; fin_cases i; fin_cases j
    simp [coe_czHyperbolicBlock, sq]
  have hrpow : gramBlock (czHyperbolicBlock β hβ).1 ^ (-(1 / 2 : ℝ)) =
      Matrix.scalar (Fin 1) |β|⁻¹ := by
    rw [hG, scalar_fin_one_eq_smul, scalar_one_rpow (β ^ 2) (sq_pos_of_ne_zero hβ),
      ← scalar_fin_one_eq_smul]
    congr 1
    rw [← sq_abs β, ← Real.rpow_natCast_mul (abs_nonneg β)]
    norm_num; simp [Real.rpow_neg_one]
  rw [coe_unitaryRetract_symplectic, hrpow]
  ext i j; fin_cases i; fin_cases j
  simp only [coe_czHyperbolicBlock, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁,
    Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue, Fin.mk_zero,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.zero_apply, Complex.ofReal_zero, smul_zero, add_zero]
  rw [← Complex.ofReal_mul]
  congr 1
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt, inv_neg, mul_neg, mul_inv_cancel₀ hβ]
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, mul_inv_cancel₀ hβ]

theorem iwasawaDeform_czHyperbolicBlock (β : ℝ) (hβ : β ≠ 0) (u : ℝ) :
    iwasawaDeform (czHyperbolicBlock β hβ) u =
      czHyperbolicBlock (Real.sign β * |β| ^ (1 - u))
        (mul_ne_zero (by
          rcases lt_or_gt_of_ne hβ with hlt | hgt
          · rw [Real.sign_of_neg hlt]; norm_num
          · rw [Real.sign_of_pos hgt]; norm_num)
          (Real.rpow_pos_of_pos (abs_pos.mpr hβ) _).ne') := by
  have hG : gramBlock (czHyperbolicBlock β hβ).1 = Matrix.scalar (Fin 1) (β ^ 2) := by
    rw [gramBlock_symplectic]
    ext i j; fin_cases i; fin_cases j
    simp [coe_czHyperbolicBlock, sq]
  have hα : symmShearBlock (czHyperbolicBlock β hβ).1 = 0 := by
    rw [symmShearBlock_symplectic]
    ext i j; fin_cases i; fin_cases j
    simp [coe_czHyperbolicBlock]
  have hrpow (s : ℝ) : gramBlock (czHyperbolicBlock β hβ).1 ^ s =
      Matrix.scalar (Fin 1) (|β| ^ (2 * s)) := by
    rw [hG, scalar_fin_one_eq_smul, scalar_one_rpow (β ^ 2) (sq_pos_of_ne_zero hβ),
      ← scalar_fin_one_eq_smul]
    congr 1
    rw [← sq_abs β, ← Real.rpow_natCast_mul (abs_nonneg β)]
    simp
  have hU : (unitaryInclusion (unitaryRetract (czHyperbolicBlock β hβ)) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      Matrix.fromBlocks (Matrix.scalar (Fin 1) (Real.sign β)) 0 0
        (Matrix.scalar (Fin 1) (Real.sign β)) := by
    have hre := unitaryRetract_czHyperbolicBlock β hβ
    ext (i | i) (j | j) <;> (fin_cases i; fin_cases j)
    · have hij := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0).re) hre
      simpa [coe_unitaryInclusion, realify_apply_inl_inl] using hij
    · have hij := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ -(M 0 0).im) hre
      simpa [coe_unitaryInclusion, realify_apply_inl_inr] using hij
    · have hij := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0).im) hre
      simpa [coe_unitaryInclusion, realify_apply_inr_inl] using hij
    · have hij := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0).re) hre
      simpa [coe_unitaryInclusion, realify_apply_inr_inr] using hij
  refine Subtype.ext ?_
  rw [coe_iwasawaDeform, hU, hrpow ((1 - u) / 2), hrpow (-((1 - u) / 2)), hα, smul_zero,
    Matrix.fromBlocks_one, mul_one, fromBlocks_multiply, coe_czHyperbolicBlock]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  have hexp1 : 2 * ((1 - u) / 2) = 1 - u := by ring
  have hexp2 : 2 * -((1 - u) / 2) = -(1 - u) := by ring
  ext (i | i) (j | j) <;> (fin_cases i; fin_cases j)
  · simp [hexp1]
  · simp
  · simp
  · simp only [fromBlocks_apply₂₂, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue,
      Matrix.scalar_apply, Fin.mk_zero, Matrix.diagonal_apply_eq, hexp2,
      Real.rpow_neg (abs_nonneg β), mul_inv, Real.inv_sign]

/-- Type 2 Conley–Zehnder elliptic block `M[2](α) = R(α) ∈ Sp(2, ℝ)`. -/
def czEllipticBlock (α : ℝ) : Matrix.symplecticGroup (Fin 1) ℝ := planarRot α

@[simp]
theorem coe_czEllipticBlock (α : ℝ) :
    (czEllipticBlock α : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      (planarRot α : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := rfl

@[simp]
theorem unitaryRetract_czEllipticBlock (α : ℝ) :
    unitaryRetract (czEllipticBlock α) =
      TauCeti.unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp α :=
  unitaryRetract_planarRot α

@[simp]
theorem iwasawaDeform_czEllipticBlock (α u : ℝ) :
    iwasawaDeform (czEllipticBlock α) u = czEllipticBlock α :=
  iwasawaDeform_unitaryInclusion _ u

theorem charpoly_unitaryRetract_czEllipticBlock (α : ℝ) :
    (unitaryRetract (czEllipticBlock α) : Matrix (Fin 1) (Fin 1) ℂ).charpoly =
      X - C (Circle.exp α : ℂ) := by
  rw [unitaryRetract_czEllipticBlock, coe_unitaryTorusHom, charpoly_diagonal]
  simp

/-- Type 3 Conley–Zehnder complex loxodromic block `M[3](r, θ) = [[r R(θ), 0], [0, r⁻¹ R(θ)]]`. -/
def czLoxodromicBlock (r θ : ℝ) (hr : r ≠ 0) : Matrix.symplecticGroup (Fin 2) ℝ :=
  ⟨Matrix.fromBlocks (r • rotMat2 θ) 0 0 (r⁻¹ • rotMat2 θ),
    SymplecticGroup.fromBlocks_diagonal_mem <| by
      rw [transpose_smul, smul_mul_smul_comm, mul_inv_cancel₀ hr, one_smul,
        rotMat2_transpose_mul]⟩

@[simp]
theorem coe_czLoxodromicBlock (r θ : ℝ) (hr : r ≠ 0) :
    (czLoxodromicBlock r θ hr : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks (r • rotMat2 θ) 0 0 (r⁻¹ • rotMat2 θ) := rfl

theorem unitaryRetract_czLoxodromicBlock (r θ : ℝ) (hr : 0 < r) :
    (unitaryRetract (czLoxodromicBlock r θ hr.ne') : Matrix (Fin 2) (Fin 2) ℂ) =
      (rotMat2 θ).map Complex.ofReal := by
  have hG : gramBlock (czLoxodromicBlock r θ hr.ne').1 =
      (r ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [gramBlock_symplectic, coe_czLoxodromicBlock, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₂₁, transpose_zero, Matrix.zero_mul, add_zero, transpose_smul,
      smul_mul_smul_comm, rotMat2_transpose_mul, ← sq]
  have hrpow : gramBlock (czLoxodromicBlock r θ hr.ne').1 ^ (-(1 / 2 : ℝ)) =
      r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hG, scalar_one_rpow (r ^ 2) (sq_pos_of_ne_zero hr.ne'),
      ← Real.rpow_natCast_mul hr.le]
    simp [Real.rpow_neg_one]
  rw [coe_unitaryRetract_symplectic, hrpow, coe_czLoxodromicBlock, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₂₁, Matrix.map_zero Complex.ofReal Complex.ofReal_zero, smul_zero,
    add_zero, ← map_ofReal_mul]
  congr 1
  simp [hr.ne']

theorem charpoly_roots_unitaryRetract_czLoxodromicBlock (r θ : ℝ) (hr : 0 < r) :
    (unitaryRetract (czLoxodromicBlock r θ hr.ne') : Matrix (Fin 2) (Fin 2) ℂ).charpoly.roots =
      {((Circle.exp θ : Circle) : ℂ), ((Circle.exp (-θ) : Circle) : ℂ)} := by
  rw [unitaryRetract_czLoxodromicBlock r θ hr]
  have hcp : ((rotMat2 θ).map Complex.ofReal).charpoly =
      (X - C (Circle.exp θ : ℂ)) * (X - C (Circle.exp (-θ) : ℂ)) := by
    rw [charpoly_fin_two]
    have htr : ((rotMat2 θ).map Complex.ofReal).trace =
        (Circle.exp θ : ℂ) + (Circle.exp (-θ) : ℂ) := by
      simp only [trace, diag, Fin.sum_univ_two, Matrix.map_apply, rotMat2, of_apply,
        cons_val_zero, cons_val_one, Circle.coe_exp, Complex.ofReal_neg, neg_mul,
        Complex.exp_mul_I]
      rw [show -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
      ring
    have hdet : ((rotMat2 θ).map Complex.ofReal).det =
        (Circle.exp θ : ℂ) * (Circle.exp (-θ) : ℂ) := by
      rw [det_fin_two]
      simp only [Matrix.map_apply, rotMat2, of_apply, cons_val_zero, cons_val_one,
        ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
      norm_cast
      linarith [Real.cos_sq_add_sin_sq θ]
    rw [htr, hdet, map_add, map_mul]; ring
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

theorem iwasawaDeform_czLoxodromicBlock (r θ : ℝ) (hr : 0 < r) (u : ℝ) :
    iwasawaDeform (czLoxodromicBlock r θ hr.ne') u =
      czLoxodromicBlock (r ^ (1 - u)) θ (Real.rpow_pos_of_pos hr _).ne' := by
  have hG : gramBlock (czLoxodromicBlock r θ hr.ne').1 =
      (r ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [gramBlock_symplectic]
    simp only [coe_czLoxodromicBlock, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁,
      transpose_zero, transpose_smul, smul_mul_smul_comm, rotMat2_transpose_mul, ← sq]
    simp
  have hα : symmShearBlock (czLoxodromicBlock r θ hr.ne').1 = 0 := by
    rw [symmShearBlock_symplectic]
    simp [coe_czLoxodromicBlock, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hrpow (s : ℝ) : gramBlock (czLoxodromicBlock r θ hr.ne').1 ^ s =
      (r ^ (2 * s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hG, scalar_one_rpow (r ^ 2) (sq_pos_of_ne_zero hr.ne'),
      ← Real.rpow_natCast_mul hr.le]
    simp
  have hU : (unitaryInclusion (unitaryRetract (czLoxodromicBlock r θ hr.ne')) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks (rotMat2 θ) 0 0 (rotMat2 θ) := by
    have hre := unitaryRetract_czLoxodromicBlock r θ hr
    ext (i | i) (j | j)
    · have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i j).re) hre
      simpa [coe_unitaryInclusion, realify_apply_inl_inl] using hij
    · have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ -(M i j).im) hre
      simpa [coe_unitaryInclusion, realify_apply_inl_inr] using hij
    · have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i j).im) hre
      simpa [coe_unitaryInclusion, realify_apply_inr_inl] using hij
    · have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i j).re) hre
      simpa [coe_unitaryInclusion, realify_apply_inr_inr] using hij
  refine Subtype.ext ?_
  rw [coe_iwasawaDeform, hU, hrpow ((1 - u) / 2), hrpow (-((1 - u) / 2)), hα, smul_zero,
    Matrix.fromBlocks_one, mul_one, fromBlocks_multiply, coe_czLoxodromicBlock]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.mul_one, smul_zero]
  rw [show 2 * ((1 - u) / 2) = 1 - u by ring, show 2 * -((1 - u) / 2) = -(1 - u) by ring,
    Real.rpow_neg hr.le]

/-! ### 3. Symplectic Reindexing, Direct Sums, and `IsCZStandardBlockSum` -/

theorem reindex_J {m n : Type*} [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) (Matrix.J m ℝ) = Matrix.J n ℝ := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, e.symm.apply_eq_iff_eq]

/-- Reindex a symplectic matrix along an equivalence `e : m ≃ n` as a group isomorphism. -/
def symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) : Matrix.symplecticGroup m ℝ ≃* Matrix.symplecticGroup n ℝ where
  toFun M := ⟨Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) M.1, by
    rw [SymplecticGroup.mem_iff']
    have hmul : (Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) M.1)ᵀ *
        Matrix.J n ℝ * Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) M.1 =
        Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)
          (M.1ᵀ * Matrix.J m ℝ * M.1) := by
      rw [Matrix.transpose_reindex]
      simp only [← Matrix.coe_reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e e), map_mul]
      rw [Matrix.coe_reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e e), reindex_J e]
    rw [hmul, SymplecticGroup.mem_iff'.1 M.2, reindex_J e]⟩
  invFun N := ⟨Matrix.reindex (Equiv.sumCongr e.symm e.symm)
      (Equiv.sumCongr e.symm e.symm) N.1, by
    rw [SymplecticGroup.mem_iff']
    have hmul : (Matrix.reindex (Equiv.sumCongr e.symm e.symm)
          (Equiv.sumCongr e.symm e.symm) N.1)ᵀ *
        Matrix.J m ℝ * Matrix.reindex (Equiv.sumCongr e.symm e.symm)
          (Equiv.sumCongr e.symm e.symm) N.1 =
        Matrix.reindex (Equiv.sumCongr e.symm e.symm) (Equiv.sumCongr e.symm e.symm)
          (N.1ᵀ * Matrix.J n ℝ * N.1) := by
      rw [Matrix.transpose_reindex]
      simp only [← Matrix.coe_reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e.symm e.symm), map_mul]
      rw [Matrix.coe_reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e.symm e.symm), reindex_J e.symm]
    rw [hmul, SymplecticGroup.mem_iff'.1 N.2, reindex_J e.symm]⟩
  left_inv M := Subtype.ext <| by ext i j; simp [Matrix.reindex_apply]
  right_inv N := Subtype.ext <| by ext i j; simp [Matrix.reindex_apply]
  map_mul' M₁ M₂ := Subtype.ext <| by
    change Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e e) (M₁.1 * M₂.1) =
      Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e e) M₁.1 *
        Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e e) M₂.1
    exact map_mul (Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e e)) M₁.1 M₂.1

@[simp]
theorem coe_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) :
    (symplecticReindex e M : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) M.1 := rfl

@[simp]
theorem symplecticReindex_refl {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix.symplecticGroup m ℝ) : symplecticReindex (Equiv.refl m) M = M := by
  ext i j; simp [Matrix.reindex_apply]

theorem symplecticReindex_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (M₁ M₂ : Matrix.symplecticGroup m ℝ) :
    symplecticReindex e (M₁ * M₂) = symplecticReindex e M₁ * symplecticReindex e M₂ :=
  map_mul (symplecticReindex e) M₁ M₂

@[simp]
theorem symplecticReindex_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) : symplecticReindex e 1 = 1 :=
  map_one (symplecticReindex e)

@[simp]
theorem symplecticReindex_inv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) :
    symplecticReindex e M⁻¹ = (symplecticReindex e M)⁻¹ :=
  map_inv (symplecticReindex e) M

/-- Symplectic direct sum `Sp(2k, ℝ) × Sp(2m, ℝ) → Sp(2(k + m), ℝ)` indexed by `Fin (k + m)`. -/
def symplecticBlockSum {k m : ℕ}
    (A : Matrix.symplecticGroup (Fin k) ℝ) (B : Matrix.symplecticGroup (Fin m) ℝ) :
    Matrix.symplecticGroup (Fin (k + m)) ℝ :=
  symplecticReindex finSumFinEquiv
    ⟨Matrix.symplecticSum A.1 B.1, Matrix.symplecticSum_mem_symplecticGroup A.2 B.2⟩

@[simp]
theorem coe_symplecticBlockSum {k m : ℕ}
    (A : Matrix.symplecticGroup (Fin k) ℝ) (B : Matrix.symplecticGroup (Fin m) ℝ) :
    (symplecticBlockSum A B : Matrix (Fin (k + m) ⊕ Fin (k + m)) (Fin (k + m) ⊕ Fin (k + m)) ℝ) =
      Matrix.reindex (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
        (Equiv.sumCongr finSumFinEquiv finSumFinEquiv) (Matrix.symplecticSum A.1 B.1) := rfl

theorem symplecticBlockSum_mul {k m : ℕ}
    (A₁ A₂ : Matrix.symplecticGroup (Fin k) ℝ) (B₁ B₂ : Matrix.symplecticGroup (Fin m) ℝ) :
    symplecticBlockSum (A₁ * A₂) (B₁ * B₂) =
      symplecticBlockSum A₁ B₁ * symplecticBlockSum A₂ B₂ := by
  dsimp only [symplecticBlockSum]
  rw [← symplecticReindex_mul]
  congr 1; ext i j; simp

@[simp]
theorem symplecticBlockSum_one {k m : ℕ} :
    symplecticBlockSum (1 : Matrix.symplecticGroup (Fin k) ℝ)
      (1 : Matrix.symplecticGroup (Fin m) ℝ) = 1 := by
  dsimp only [symplecticBlockSum]
  rw [← symplecticReindex_one finSumFinEquiv]
  congr 1; ext i j; simp

@[simp]
theorem symplecticBlockSum_inv {k m : ℕ}
    (A : Matrix.symplecticGroup (Fin k) ℝ) (B : Matrix.symplecticGroup (Fin m) ℝ) :
    symplecticBlockSum A⁻¹ B⁻¹ = (symplecticBlockSum A B)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← symplecticBlockSum_mul, inv_mul_cancel, inv_mul_cancel, symplecticBlockSum_one]

/-- Inductive predicate characterizing block-diagonal sums of the three elementary Conley–Zehnder
symplectic blocks (hyperbolic Type 1, elliptic Type 2, and loxodromic Type 3). -/
inductive IsCZStandardBlockSum : ∀ {m : ℕ}, Matrix.symplecticGroup (Fin m) ℝ → Prop
  | zero (M : Matrix.symplecticGroup (Fin 0) ℝ) : IsCZStandardBlockSum M
  | hyperbolic {m : ℕ} (β : ℝ) (hβ : β ≠ 0) (habs : |β| ≠ 1)
      {M' : Matrix.symplecticGroup (Fin m) ℝ} (hM' : IsCZStandardBlockSum M') :
      IsCZStandardBlockSum (symplecticBlockSum (czHyperbolicBlock β hβ) M')
  | elliptic {m : ℕ} (α : ℝ) (hsin : Real.sin α ≠ 0)
      {M' : Matrix.symplecticGroup (Fin m) ℝ} (hM' : IsCZStandardBlockSum M') :
      IsCZStandardBlockSum (symplecticBlockSum (czEllipticBlock α) M')
  | loxodromic {m : ℕ} (r θ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hsin : Real.sin θ ≠ 0)
      {M' : Matrix.symplecticGroup (Fin m) ℝ} (hM' : IsCZStandardBlockSum M') :
      IsCZStandardBlockSum (symplecticBlockSum (czLoxodromicBlock r θ hr0.ne') M')

theorem IsCZStandardBlockSum.reindex_finCongr {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {M : Matrix.symplecticGroup (Fin m₁) ℝ} (hM : IsCZStandardBlockSum M) :
    IsCZStandardBlockSum (symplecticReindex (finCongr hm) M) := by
  subst hm
  simpa using hM

end Papers.arxiv_2609_03061
