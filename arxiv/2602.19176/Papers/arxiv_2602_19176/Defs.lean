module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import PaperLib.NumberTheory.Modular.FreeProduct
public import TauCeti.Algebra.Group.Conj
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Modular Group Symmetries and Free-Product Generators

Core group-theoretic definitions and symmetry involutions for `arXiv:2602.19176v1` under standard
Lean axioms: the modular group `PSL(2, ℤ)` and its free-product presentation `(ℤ/2ℤ) * (ℤ/3ℤ)` on
`A = S` and `B = S T`, the projective reflection `w = [diag(1, -1)] ∈ PGL(2, ℤ)`, and Sarnak's
Klein four-group of involutions `{Id, φ_R, φ_w, φ_Amb}` on `PSL(2, ℤ)` and `ConjClasses PSL(2, ℤ)`.

## Main declarations

* `Papers.arxiv_2602_19176.modA`, `Papers.arxiv_2602_19176.modB`,
  `Papers.arxiv_2602_19176.modCoprodEquiv`: modular generators `A = S` (order `2`), `B = S T`
  (order `3`), and the binary free-product isomorphism
  `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) ≃* PSL(2, ℤ)`.
* `Papers.arxiv_2602_19176.reflMatrixGL`, `Papers.arxiv_2602_19176.reflW`: the reflection
  `diag(1, -1)` in `GL (Fin 2) ℤ` and its projective image `w ∈ PGL(2, ℤ)`.
* `Papers.arxiv_2602_19176.phiR`, `Papers.arxiv_2602_19176.phiW`,
  `Papers.arxiv_2602_19176.phiAmb`, `Papers.arxiv_2602_19176.conjPhiR`,
  `Papers.arxiv_2602_19176.conjPhiW`, `Papers.arxiv_2602_19176.conjPhiAmb`,
  `Papers.arxiv_2602_19176.kleinSubgroup`: Sarnak's involutions on `PSL(2, ℤ)` and on
  `ConjClasses PSL(2, ℤ)`, and the Klein four-subgroup they generate.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`, Section 1, lines 95–159):
  - Modular generators `S`, `T`, `A = S`, `B = S T` and `(ℤ/2ℤ) * (ℤ/3ℤ) ≃* PSL(2, ℤ)`
    (lines 96–100, 156–159).
  - Reflection `w = diag(1, -1) ∈ PGL(2, ℤ)` and Klein four-group involutions
    `Id, φ_R, φ_w, φ_Amb` (lines 104–117, 368–414, 868–915).
-/

public section

namespace Papers.arxiv_2602_19176

open scoped MatrixGroups

/-! ### Generators `A = S`, `B = S T`, and `(ℤ/2ℤ) * (ℤ/3ℤ) ≃* PSL(2, ℤ)` -/

/-- The order-two generator `A = S` (`z ↦ -1/z`) of `PSL(2, ℤ)`. -/
def modA : PSL(2, ℤ) := (ModularGroup.S : PSL(2, ℤ))

/-- Explicit definition of `modA`. -/
theorem modA_def : modA = (ModularGroup.S : PSL(2, ℤ)) := by rfl

/-- The order-three generator `B = S T` (`z ↦ -1/(z + 1)`) of `PSL(2, ℤ)`. -/
def modB : PSL(2, ℤ) := (TauCeti.ModularGroup.R : PSL(2, ℤ))

/-- Explicit definition of `modB`. -/
theorem modB_def : modB = (TauCeti.ModularGroup.R : PSL(2, ℤ)) := by rfl

/-- Product expression `B = S * T` in `PSL(2, ℤ)`. -/
theorem modB_eq_modA_mul_T : modB = modA * (ModularGroup.T : PSL(2, ℤ)) := by
  rw [modA_def, modB_def, TauCeti.ModularGroup.R_def, QuotientGroup.mk_mul]

/-- `modA` has square `1` in `PSL(2, ℤ)`. -/
@[simp, grind =]
theorem modA_sq : modA ^ 2 = 1 := TauCeti.ModularGroup.coe_S_sq

/-- `modA` is self-inverse in `PSL(2, ℤ)`. -/
@[simp, grind =]
theorem modA_inv : modA⁻¹ = modA := TauCeti.ModularGroup.coe_S_inv

/-- `modA * modA = 1` in `PSL(2, ℤ)`. -/
@[simp, grind =]
theorem modA_mul_self : modA * modA = 1 := by rw [← sq, modA_sq]

/-- `modA` is nontrivial in `PSL(2, ℤ)`. -/
theorem modA_ne_one : modA ≠ 1 := by
  intro h
  have hord : orderOf modA = 2 := TauCeti.ModularGroup.orderOf_coe_S
  rw [h, orderOf_one] at hord
  omega

/-- Exact group order of `modA` in `PSL(2, ℤ)`. -/
@[simp]
theorem orderOf_modA : orderOf modA = 2 := TauCeti.ModularGroup.orderOf_coe_S

/-- `modB` has cube `1` in `PSL(2, ℤ)`. -/
@[simp, grind =]
theorem modB_pow_three : modB ^ 3 = 1 := TauCeti.ModularGroup.coe_R_pow_three

/-- In `PSL(2, ℤ)`, `modB ^ 2 = modB⁻¹`. -/
theorem modB_sq_eq_inv : modB ^ 2 = modB⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, modB_pow_three]

/-- In `PSL(2, ℤ)`, `modB⁻¹ ^ 2 = modB`. -/
theorem modB_inv_sq_eq : (modB⁻¹) ^ 2 = modB := by
  rw [inv_pow, modB_sq_eq_inv, inv_inv]

/-- `modB` is nontrivial in `PSL(2, ℤ)`. -/
theorem modB_ne_one : modB ≠ 1 := by
  intro h
  have hord : orderOf modB = 3 := TauCeti.ModularGroup.orderOf_coe_R
  rw [h, orderOf_one] at hord
  omega

/-- Exact group order of `modB` in `PSL(2, ℤ)`. -/
@[simp]
theorem orderOf_modB : orderOf modB = 3 := TauCeti.ModularGroup.orderOf_coe_R

/-- `modB⁻¹` is distinct from `modB` in `PSL(2, ℤ)`. -/
theorem modB_inv_ne_modB : modB⁻¹ ≠ modB := by
  intro h
  have hsq : modB ^ 2 = 1 := by
    calc modB ^ 2 = modB⁻¹ * modB := by rw [sq, h]
      _ = 1 := inv_mul_cancel modB
  have hdvd : orderOf modB ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  rw [orderOf_modB] at hdvd
  omega

/-- Conjugating `T * S` by `A = S` yields `B = S * T`. -/
theorem modA_mul_TS_mul_modA :
    modA * ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) * modA = modB := by
  rw [modB_eq_modA_mul_T, modA_def, mul_assoc, mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq,
    mul_one]

/-- Conjugating `B = S * T` by `A = S` yields `T * S`. -/
theorem modA_mul_modB_mul_modA :
    modA * modB * modA = (ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S := by
  rw [modB_eq_modA_mul_T, modA_def, ← mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq, one_mul]

/-- The free-product isomorphism `(ℤ/2ℤ) * (ℤ/3ℤ) ≃* PSL(2, ℤ)` mapping the nontrivial element
of `ℤ/2ℤ` to `modA = S` and the generator `1` of `ℤ/3ℤ` to `modB = S T`. -/
noncomputable def modCoprodEquiv :
    Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) ≃* PSL(2, ℤ) :=
  ModularGroup.psl2zCoprodEquiv.trans (MulAut.conj modA)

/-- Explicit definition of `modCoprodEquiv`. -/
theorem modCoprodEquiv_def :
    modCoprodEquiv = ModularGroup.psl2zCoprodEquiv.trans (MulAut.conj modA) := by rfl

private lemma zmod2_val_zero : ZMod.val (0 : ZMod 2) = 0 := rfl
private lemma zmod2_val_one : ZMod.val (1 : ZMod 2) = 1 := rfl
private lemma zmod3_val_one : ZMod.val (1 : ZMod 3) = 1 := rfl

/-- `modCoprodEquiv` maps the generator of `ℤ/2ℤ` to `modA`. -/
@[simp, grind =]
theorem modCoprodEquiv_inl_one :
    modCoprodEquiv (Monoid.Coprod.inl (Multiplicative.ofAdd 1)) = modA := by
  simp [modCoprodEquiv, MulAut.conj_apply, zmod2_val_one, modA_def]

/-- `modCoprodEquiv` maps the generator `1` of `ℤ/3ℤ` to `modB`. -/
@[simp, grind =]
theorem modCoprodEquiv_inr_one :
    modCoprodEquiv (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) = modB := by
  rw [modCoprodEquiv_def, MulEquiv.trans_apply, ModularGroup.psl2zCoprodEquiv_inr]
  change (MulAut.conj modA)
      (((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) ^ ZMod.val (1 : ZMod 3)) = modB
  rw [zmod3_val_one, pow_one, MulAut.conj_apply, modA_inv]
  exact modA_mul_TS_mul_modA

/-- `modCoprodEquiv` maps `2 ∈ ℤ/3ℤ` (`-1`) to `modB⁻¹`. -/
@[simp, grind =]
theorem modCoprodEquiv_inr_two :
    modCoprodEquiv (Monoid.Coprod.inr (Multiplicative.ofAdd 2)) = modB⁻¹ := by
  have h : (Multiplicative.ofAdd (2 : ZMod 3)) = (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ := by
    decide
  rw [h, map_inv, map_inv, modCoprodEquiv_inr_one]

/-- Inverse image of `modA` under `modCoprodEquiv`. -/
@[simp, grind =]
theorem modCoprodEquiv_symm_modA :
    modCoprodEquiv.symm modA = Monoid.Coprod.inl (Multiplicative.ofAdd 1) :=
  modCoprodEquiv.symm_apply_eq.mpr modCoprodEquiv_inl_one.symm

/-- Inverse image of `modB` under `modCoprodEquiv`. -/
@[simp, grind =]
theorem modCoprodEquiv_symm_modB :
    modCoprodEquiv.symm modB = Monoid.Coprod.inr (Multiplicative.ofAdd 1) :=
  modCoprodEquiv.symm_apply_eq.mpr modCoprodEquiv_inr_one.symm

/-- Inverse image of `modB⁻¹` under `modCoprodEquiv`. -/
@[simp, grind =]
theorem modCoprodEquiv_symm_modB_inv :
    modCoprodEquiv.symm modB⁻¹ = Monoid.Coprod.inr (Multiplicative.ofAdd 2) :=
  modCoprodEquiv.symm_apply_eq.mpr modCoprodEquiv_inr_two.symm

/-! ### Reflection `w ∈ PGL(2, ℤ)` and Sarnak's Klein four-group `{Id, φ_R, φ_w, φ_Amb}` -/

/-- The reflection matrix `diag(1, -1)` as an element of `GL (Fin 2) ℤ`. -/
def reflMatrixGL : GL (Fin 2) ℤ where
  val := Matrix.of ![![1, 0], ![0, -1]]
  inv := Matrix.of ![![1, 0], ![0, -1]]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit matrix entries of `reflMatrixGL`. -/
theorem reflMatrixGL_val : (reflMatrixGL : Matrix (Fin 2) (Fin 2) ℤ) =
    Matrix.of ![![1, 0], ![0, -1]] := by rfl

/-- `reflMatrixGL` is self-inverse in `GL (Fin 2) ℤ`. -/
@[simp, grind =]
theorem reflMatrixGL_inv : reflMatrixGL⁻¹ = reflMatrixGL := by
  ext i j; rfl

/-- `reflMatrixGL` is an involution in `GL (Fin 2) ℤ`. -/
@[simp, grind =]
theorem reflMatrixGL_sq : reflMatrixGL ^ 2 = 1 := by
  rw [sq, ← mul_inv_cancel reflMatrixGL, reflMatrixGL_inv]

/-- The projective reflection `w = [diag(1, -1)] ∈ PGL(2, ℤ)`. -/
def reflW : PGL(2, ℤ) := Matrix.ProjGenLinGroup.mk reflMatrixGL

/-- Explicit definition of `reflW`. -/
theorem reflW_def : reflW = Matrix.ProjGenLinGroup.mk reflMatrixGL := by rfl

/-- `reflW` is self-inverse in `PGL(2, ℤ)`. -/
@[simp, grind =]
theorem reflW_inv : reflW⁻¹ = reflW := by
  rw [reflW_def, ← map_inv, reflMatrixGL_inv]

/-- `reflW ^ 2 = 1` in `PGL(2, ℤ)`. -/
@[simp, grind =]
theorem reflW_sq : reflW ^ 2 = 1 := by
  rw [reflW_def, ← map_pow, reflMatrixGL_sq, map_one]

private lemma det_reflMatrixGL : (reflMatrixGL : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  simp [reflMatrixGL_val, Matrix.det_fin_two]

/-- Conjugation of `SL(2, ℤ)` by `diag(1, -1)`, sending `((a, b), (c, d))` to
`((a, -b), (-c, d))`. -/
def conjReflSL : SL(2, ℤ) ≃* SL(2, ℤ) where
  toFun M :=
    { val := reflMatrixGL.val * M.val * reflMatrixGL.val
      property := by rw [Matrix.det_mul, Matrix.det_mul, M.prop, det_reflMatrixGL]; ring }
  invFun M :=
    { val := reflMatrixGL.val * M.val * reflMatrixGL.val
      property := by rw [Matrix.det_mul, Matrix.det_mul, M.prop, det_reflMatrixGL]; ring }
  left_inv M := by
    ext i j
    have hsq : reflMatrixGL.val * reflMatrixGL.val = 1 := reflMatrixGL.val_inv
    have hmul : reflMatrixGL.val * (reflMatrixGL.val * M.val * reflMatrixGL.val) *
        reflMatrixGL.val = M.val := by
      calc reflMatrixGL.val * (reflMatrixGL.val * M.val * reflMatrixGL.val) * reflMatrixGL.val
          = (reflMatrixGL.val * reflMatrixGL.val) * M.val *
              (reflMatrixGL.val * reflMatrixGL.val) := by simp [Matrix.mul_assoc]
        _ = M.val := by rw [hsq, Matrix.one_mul, Matrix.mul_one]
    exact congr_fun (congr_fun hmul i) j
  right_inv M := by
    ext i j
    have hsq : reflMatrixGL.val * reflMatrixGL.val = 1 := reflMatrixGL.val_inv
    have hmul : reflMatrixGL.val * (reflMatrixGL.val * M.val * reflMatrixGL.val) *
        reflMatrixGL.val = M.val := by
      calc reflMatrixGL.val * (reflMatrixGL.val * M.val * reflMatrixGL.val) * reflMatrixGL.val
          = (reflMatrixGL.val * reflMatrixGL.val) * M.val *
              (reflMatrixGL.val * reflMatrixGL.val) := by simp [Matrix.mul_assoc]
        _ = M.val := by rw [hsq, Matrix.one_mul, Matrix.mul_one]
    exact congr_fun (congr_fun hmul i) j
  map_mul' M N := by
    ext i j
    have hsq : reflMatrixGL.val * reflMatrixGL.val = 1 := reflMatrixGL.val_inv
    have hmul : reflMatrixGL.val * (M.val * N.val) * reflMatrixGL.val =
        (reflMatrixGL.val * M.val * reflMatrixGL.val) *
          (reflMatrixGL.val * N.val * reflMatrixGL.val) := by
      calc reflMatrixGL.val * (M.val * N.val) * reflMatrixGL.val
          = reflMatrixGL.val * M.val * (reflMatrixGL.val * reflMatrixGL.val) *
              N.val * reflMatrixGL.val := by rw [hsq, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (reflMatrixGL.val * M.val * reflMatrixGL.val) *
              (reflMatrixGL.val * N.val * reflMatrixGL.val) := by simp [Matrix.mul_assoc]
    exact congr_fun (congr_fun hmul i) j

private lemma conjReflSL_coe (M : SL(2, ℤ)) :
    (conjReflSL M : Matrix (Fin 2) (Fin 2) ℤ) = reflMatrixGL.val * M.val * reflMatrixGL.val := rfl

/-- Explicit matrix formula `((a, -b), (-c, d))` for `conjReflSL` on `SL(2, ℤ)`. -/
theorem conjReflSL_entries (M : SL(2, ℤ)) :
    (conjReflSL M : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![M 0 0, -M 0 1], ![-M 1 0, M 1 1]] := by
  rw [conjReflSL_coe, reflMatrixGL_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma conjReflSL_neg (M : SL(2, ℤ)) : conjReflSL (-M) = -conjReflSL M := by
  ext i j
  change (conjReflSL (-M) : Matrix (Fin 2) (Fin 2) ℤ) i j =
    (-(conjReflSL M : Matrix (Fin 2) (Fin 2) ℤ)) i j
  rw [conjReflSL_coe, conjReflSL_coe]
  simp

private lemma conjReflSL_mem_center {M : SL(2, ℤ)} (hM : M ∈ Subgroup.center SL(2, ℤ)) :
    conjReflSL M ∈ Subgroup.center SL(2, ℤ) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hM ⊢
  rcases hM with rfl | rfl
  · exact Or.inl (map_one conjReflSL)
  · exact Or.inr (by rw [conjReflSL_neg, map_one])

/-- Sarnak's inert automorphism `φ_w : PSL(2, ℤ) ≃* PSL(2, ℤ)` induced by conjugation by the
reflection `w = [diag(1, -1)] ∈ PGL(2, ℤ)`. -/
def phiW : PSL(2, ℤ) ≃* PSL(2, ℤ) :=
  QuotientGroup.congr (Subgroup.center SL(2, ℤ)) (Subgroup.center SL(2, ℤ)) conjReflSL
    (by
      ext M
      simp only [Subgroup.mem_map]
      refine ⟨fun ⟨N, hN, hNM⟩ ↦ hNM ▸ conjReflSL_mem_center hN, fun hM ↦ ?_⟩
      refine ⟨conjReflSL.symm M, ?_, conjReflSL.apply_symm_apply M⟩
      exact conjReflSL_mem_center hM)

/-- Evaluation of `phiW` on the quotient class of `M : SL(2, ℤ)`. -/
@[simp, grind =]
theorem phiW_mk (M : SL(2, ℤ)) : phiW (M : PSL(2, ℤ)) = (conjReflSL M : PSL(2, ℤ)) := by rfl

/-- Compatibility of `phiW` with conjugation by `reflW` inside `PGL(2, ℤ)`:
`toPGL (phiW γ) = w⁻¹ * toPGL γ * w`. -/
theorem toPGL_phiW (γ : PSL(2, ℤ)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (phiW γ) =
      reflW⁻¹ * Matrix.ProjectiveSpecialLinearGroup.toPGL γ * reflW := by
  induction γ using QuotientGroup.induction_on with | H M =>
  rw [phiW_mk, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, reflW_inv, reflW_def, ← map_mul, ← map_mul]
  congr 1
  ext i j
  exact congr_fun (congr_fun (conjReflSL_coe M) i) j

/-- `phiW` is an involution on `PSL(2, ℤ)`. -/
@[simp, grind =]
theorem phiW_phiW (γ : PSL(2, ℤ)) : phiW (phiW γ) = γ := by
  induction γ using QuotientGroup.induction_on with | H M =>
  rw [phiW_mk, phiW_mk]
  have h : conjReflSL (conjReflSL M) = M := conjReflSL.left_inv M
  rw [h]

/-- `phiW` is equal to its own inverse as a multiplicative equivalence. -/
@[simp]
theorem phiW_symm : phiW.symm = phiW := by
  ext γ
  exact phiW.symm_apply_eq.mpr (phiW_phiW γ).symm

/-- Action of `phiW` on `modA = S`: `φ_w(A) = A`. -/
@[simp, grind =]
theorem phiW_modA : phiW modA = modA := by
  rw [modA_def, phiW_mk, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  right
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjReflSL_entries, ModularGroup.coe_S]

/-- Action of `phiW` on `modB = S T`: `φ_w(B) = A B⁻¹ A`. -/
@[simp, grind =]
theorem phiW_modB : phiW modB = modA * modB⁻¹ * modA := by
  rw [modB_def, modA_def, phiW_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  right
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjReflSL_entries, TauCeti.ModularGroup.coe_R, ModularGroup.coe_S,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Action of `phiW` on `modB⁻¹`: `φ_w(B⁻¹) = A B A`. -/
@[simp, grind =]
theorem phiW_modB_inv : phiW modB⁻¹ = modA * modB * modA := by
  rw [map_inv, phiW_modB, mul_inv_rev, mul_inv_rev, inv_inv, modA_inv, mul_assoc]

/-- Action of `phiW` on a signed block `A B^n`: `φ_w(A B^n) = B^{-n} A`. -/
theorem phiW_modA_mul_zpow_modB (n : ℤ) :
    phiW (modA * modB ^ n) = modB ^ (-n) * modA := by
  have hconj : ∀ k : ℤ, (modA * modB⁻¹ * modA) ^ k = modA * modB ^ (-k) * modA := fun k ↦ by
    have heq : modA * modB⁻¹ * modA = (MulAut.conj modA) modB⁻¹ := by
      simp [MulAut.conj_apply]
    rw [heq, ← map_zpow, MulAut.conj_apply, modA_inv, inv_zpow, ← zpow_neg]
  rw [map_mul, phiW_modA, map_zpow, phiW_modB, hconj, ← mul_assoc, ← mul_assoc, modA_mul_self,
    one_mul]

/-- Sarnak's reciprocal involution `φ_R(γ) = γ⁻¹` on `PSL(2, ℤ)`. -/
def phiR : Equiv.Perm PSL(2, ℤ) := Equiv.inv PSL(2, ℤ)

/-- Explicit evaluation of `phiR`. -/
@[grind =]
theorem phiR_apply (γ : PSL(2, ℤ)) : phiR γ = γ⁻¹ := by rfl

/-- `phiR` is an involution: `φ_R(φ_R(γ)) = γ`. -/
@[simp, grind =]
theorem phiR_phiR (γ : PSL(2, ℤ)) : phiR (phiR γ) = γ := inv_inv γ

/-- `phiR` is an anti-homomorphism: `φ_R(x * y) = φ_R(y) * φ_R(x)`. -/
theorem phiR_mul (x y : PSL(2, ℤ)) : phiR (x * y) = phiR y * phiR x := mul_inv_rev x y

/-- Sarnak's ambiguous involution `φ_Amb = φ_R ∘ φ_w` on `PSL(2, ℤ)`. -/
def phiAmb : Equiv.Perm PSL(2, ℤ) := phiW.toEquiv.trans phiR

/-- Explicit evaluation of `phiAmb`: `φ_Amb(γ) = (φ_w(γ))⁻¹`. -/
@[grind =]
theorem phiAmb_apply (γ : PSL(2, ℤ)) : phiAmb γ = (phiW γ)⁻¹ := by rfl

/-- `φ_R` and `φ_w` commute: `φ_Amb(γ) = φ_w(γ⁻¹) = (φ_w(γ))⁻¹`. -/
theorem phiAmb_eq_phiW_inv (γ : PSL(2, ℤ)) : phiAmb γ = phiW γ⁻¹ := (map_inv phiW γ).symm

/-- Commutation identity `φ_R ∘ φ_w = φ_w ∘ φ_R` in `Equiv.Perm PSL(2, ℤ)`. -/
theorem phiR_comp_phiW_eq_phiW_comp_phiR :
    phiR * phiW.toEquiv = phiW.toEquiv * phiR := by
  ext γ
  exact (map_inv phiW γ).symm

/-- Compatibility of `phiAmb` with `reflW ∈ PGL(2, ℤ)`:
`toPGL (phiAmb γ) = w⁻¹ * (toPGL γ)⁻¹ * w`. -/
theorem toPGL_phiAmb (γ : PSL(2, ℤ)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (phiAmb γ) =
      reflW⁻¹ * (Matrix.ProjectiveSpecialLinearGroup.toPGL γ)⁻¹ * reflW := by
  rw [phiAmb_eq_phiW_inv, toPGL_phiW, map_inv]

/-- `phiAmb` is an involution: `φ_Amb(φ_Amb(γ)) = γ`. -/
@[simp, grind =]
theorem phiAmb_phiAmb (γ : PSL(2, ℤ)) : phiAmb (phiAmb γ) = γ := by
  rw [phiAmb_apply, phiAmb_apply, map_inv, phiW_phiW, inv_inv]

/-- `phiAmb` is an anti-homomorphism: `φ_Amb(x * y) = φ_Amb(y) * φ_Amb(x)`. -/
theorem phiAmb_mul (x y : PSL(2, ℤ)) : phiAmb (x * y) = phiAmb y * phiAmb x := by
  rw [phiAmb_apply, map_mul, mul_inv_rev, ← phiAmb_apply, ← phiAmb_apply]

/-- `phiAmb` preserves `1`. -/
@[simp, grind =]
theorem phiAmb_one : phiAmb 1 = 1 := by rw [phiAmb_apply, map_one, inv_one]

/-- `phiAmb` commutes with integer powers: `φ_Amb(γ ^ n) = (φ_Amb γ) ^ n`. -/
theorem phiAmb_zpow (γ : PSL(2, ℤ)) (n : ℤ) : phiAmb (γ ^ n) = (phiAmb γ) ^ n := by
  rw [phiAmb_apply, map_zpow, ← inv_zpow, ← phiAmb_apply]

/-- `phiAmb` commutes with natural powers: `φ_Amb(γ ^ n) = (φ_Amb γ) ^ n`. -/
theorem phiAmb_pow (γ : PSL(2, ℤ)) (n : ℕ) : phiAmb (γ ^ n) = (phiAmb γ) ^ n := by
  rw [← zpow_natCast, phiAmb_zpow, zpow_natCast]

/-- Action of `phiAmb` on `modA`: `φ_Amb(A) = A`. -/
@[simp, grind =]
theorem phiAmb_modA : phiAmb modA = modA := by
  rw [phiAmb_apply, phiW_modA, modA_inv]

/-- Action of `phiAmb` on `modB`: `φ_Amb(B) = A B A`. -/
@[simp, grind =]
theorem phiAmb_modB : phiAmb modB = modA * modB * modA := by
  rw [phiAmb_eq_phiW_inv, phiW_modB_inv]

/-- Action of `phiAmb` on `modB⁻¹`: `φ_Amb(B⁻¹) = A B⁻¹ A`. -/
@[simp, grind =]
theorem phiAmb_modB_inv : phiAmb modB⁻¹ = modA * modB⁻¹ * modA := by
  rw [phiAmb_eq_phiW_inv, inv_inv, phiW_modB]

/-- Action of `phiAmb` on a signed block `A B^n`: `φ_Amb(A B^n) = A B^n`. -/
@[simp, grind =]
theorem phiAmb_modA_mul_zpow_modB (n : ℤ) :
    phiAmb (modA * modB ^ n) = modA * modB ^ n := by
  rw [phiAmb_apply, phiW_modA_mul_zpow_modB, mul_inv_rev, modA_inv, ← zpow_neg, neg_neg]

/-! ### Induced Klein four-group action on `ConjClasses PSL(2, ℤ)` -/

private lemma isConj_inv {G : Type*} [Group G] {x y : G} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨c, by rw [← hc, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]⟩

/-- The reciprocal involution on conjugacy classes `[γ] ↦ [γ⁻¹]`. -/
def conjPhiR : Equiv.Perm (ConjClasses PSL(2, ℤ)) where
  toFun := Quotient.map' (fun γ : PSL(2, ℤ) ↦ γ⁻¹) fun _ _ h ↦ isConj_inv h
  invFun := Quotient.map' (fun γ : PSL(2, ℤ) ↦ γ⁻¹) fun _ _ h ↦ isConj_inv h
  left_inv c := by
    obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk γ⁻¹⁻¹ = ConjClasses.mk γ
    rw [inv_inv]
  right_inv c := by
    obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk γ⁻¹⁻¹ = ConjClasses.mk γ
    rw [inv_inv]

/-- Evaluation of `conjPhiR` on `ConjClasses.mk γ`. -/
@[simp, grind =]
theorem conjPhiR_mk (γ : PSL(2, ℤ)) :
    conjPhiR (ConjClasses.mk γ) = ConjClasses.mk (phiR γ) := by
  change ConjClasses.mk γ⁻¹ = ConjClasses.mk (phiR γ)
  rw [phiR_apply]

/-- The inert involution on conjugacy classes `[γ] ↦ [φ_w(γ)]`. -/
def conjPhiW : Equiv.Perm (ConjClasses PSL(2, ℤ)) :=
  MulEquiv.conjClassesEquiv phiW

/-- Evaluation of `conjPhiW` on `ConjClasses.mk γ`. -/
@[simp, grind =]
theorem conjPhiW_mk (γ : PSL(2, ℤ)) :
    conjPhiW (ConjClasses.mk γ) = ConjClasses.mk (phiW γ) :=
  MulEquiv.conjClassesEquiv_mk phiW γ

/-- The ambiguous involution on conjugacy classes `[γ] ↦ [φ_Amb(γ)]`. -/
def conjPhiAmb : Equiv.Perm (ConjClasses PSL(2, ℤ)) :=
  conjPhiW.trans conjPhiR

/-- Evaluation of `conjPhiAmb` on `ConjClasses.mk γ`. -/
@[simp, grind =]
theorem conjPhiAmb_mk (γ : PSL(2, ℤ)) :
    conjPhiAmb (ConjClasses.mk γ) = ConjClasses.mk (phiAmb γ) := by
  change conjPhiR (conjPhiW (ConjClasses.mk γ)) = ConjClasses.mk (phiAmb γ)
  rw [conjPhiW_mk, conjPhiR_mk, phiR_apply, phiAmb_apply]

/-- `conjPhiR` is an involution on `ConjClasses PSL(2, ℤ)`. -/
@[simp, grind =]
theorem conjPhiR_sq : conjPhiR ^ 2 = 1 := by
  ext c
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  simp [sq, Equiv.Perm.mul_apply]

/-- `conjPhiW` is an involution on `ConjClasses PSL(2, ℤ)`. -/
@[simp, grind =]
theorem conjPhiW_sq : conjPhiW ^ 2 = 1 := by
  ext c
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  simp [sq, Equiv.Perm.mul_apply]

/-- `conjPhiAmb` is an involution on `ConjClasses PSL(2, ℤ)`. -/
@[simp, grind =]
theorem conjPhiAmb_sq : conjPhiAmb ^ 2 = 1 := by
  ext c
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  simp [sq, Equiv.Perm.mul_apply]

/-- `conjPhiR` and `conjPhiW` multiply to `conjPhiAmb`. -/
theorem conjPhiR_mul_conjPhiW : conjPhiR * conjPhiW = conjPhiAmb := by rfl

/-- `conjPhiW * conjPhiR = conjPhiAmb`. -/
theorem conjPhiW_mul_conjPhiR : conjPhiW * conjPhiR = conjPhiAmb := by
  ext c
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  simp [Equiv.Perm.mul_apply, phiAmb_apply, phiR_apply]

private lemma inv_pow_zmod2_add {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1) (a b : ZMod 2) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  fin_cases a <;> fin_cases b
  · change g ^ ZMod.val (0 : ZMod 2) = g ^ ZMod.val (0 : ZMod 2) * g ^ ZMod.val (0 : ZMod 2)
    rw [zmod2_val_zero, pow_zero, mul_one]
  · change g ^ ZMod.val (1 : ZMod 2) = g ^ ZMod.val (0 : ZMod 2) * g ^ ZMod.val (1 : ZMod 2)
    rw [zmod2_val_zero, zmod2_val_one, pow_zero, one_mul]
  · change g ^ ZMod.val (1 : ZMod 2) = g ^ ZMod.val (1 : ZMod 2) * g ^ ZMod.val (0 : ZMod 2)
    rw [zmod2_val_zero, zmod2_val_one, pow_zero, mul_one]
  · change g ^ ZMod.val (0 : ZMod 2) = g ^ ZMod.val (1 : ZMod 2) * g ^ ZMod.val (1 : ZMod 2)
    rw [zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, ← sq, hg]

/-- Homomorphism from `Multiplicative (ZMod 2 × ZMod 2)` into `Equiv.Perm (ConjClasses PSL(2, ℤ))`
realizing Sarnak's Klein four-group `K = {1, φ_R, φ_w, φ_Amb}`. -/
def kleinFourHom :
    Multiplicative (ZMod 2 × ZMod 2) →* Equiv.Perm (ConjClasses PSL(2, ℤ)) where
  toFun x :=
    conjPhiR ^ (Multiplicative.toAdd x).1.val * conjPhiW ^ (Multiplicative.toAdd x).2.val
  map_one' := by simp
  map_mul' x y := by
    have hcomm : Commute conjPhiR conjPhiW :=
      conjPhiR_mul_conjPhiW.trans conjPhiW_mul_conjPhiR.symm
    change conjPhiR ^ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1).val *
        conjPhiW ^ ((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2).val = _
    rw [inv_pow_zmod2_add conjPhiR_sq, inv_pow_zmod2_add conjPhiW_sq, mul_assoc,
      ← mul_assoc (conjPhiR ^ (Multiplicative.toAdd y).1.val),
      (hcomm.pow_left _).pow_right _, mul_assoc, mul_assoc]

/-- Sarnak's Klein four-group `K ≤ Equiv.Perm (ConjClasses PSL(2, ℤ))`. -/
def kleinSubgroup : Subgroup (Equiv.Perm (ConjClasses PSL(2, ℤ))) := kleinFourHom.range

/-- Explicit carrier characterization of `kleinSubgroup`. -/
theorem mem_kleinSubgroup_iff {φ : Equiv.Perm (ConjClasses PSL(2, ℤ))} :
    φ ∈ kleinSubgroup ↔ φ = 1 ∨ φ = conjPhiR ∨ φ = conjPhiW ∨ φ = conjPhiAmb := by
  simp only [kleinSubgroup, MonoidHom.mem_range, kleinFourHom, MonoidHom.coe_mk, OneHom.coe_mk]
  constructor
  · rintro ⟨x, rfl⟩
    rcases hx : Multiplicative.toAdd x with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · left
      change conjPhiR ^ ZMod.val (0 : ZMod 2) * conjPhiW ^ ZMod.val (0 : ZMod 2) = 1
      simp
    · right; right; left
      change conjPhiR ^ ZMod.val (0 : ZMod 2) * conjPhiW ^ ZMod.val (1 : ZMod 2) = conjPhiW
      simp [zmod2_val_one]
    · right; left
      change conjPhiR ^ ZMod.val (1 : ZMod 2) * conjPhiW ^ ZMod.val (0 : ZMod 2) = conjPhiR
      simp [zmod2_val_one]
    · right; right; right
      change conjPhiR ^ ZMod.val (1 : ZMod 2) * conjPhiW ^ ZMod.val (1 : ZMod 2) = conjPhiAmb
      simp [zmod2_val_one, conjPhiR_mul_conjPhiW]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Multiplicative.ofAdd (0, 0), by simp⟩
    · refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
      change conjPhiR ^ ZMod.val (1 : ZMod 2) * conjPhiW ^ ZMod.val (0 : ZMod 2) = conjPhiR
      simp [zmod2_val_one]
    · refine ⟨Multiplicative.ofAdd (0, 1), ?_⟩
      change conjPhiR ^ ZMod.val (0 : ZMod 2) * conjPhiW ^ ZMod.val (1 : ZMod 2) = conjPhiW
      simp [zmod2_val_one]
    · refine ⟨Multiplicative.ofAdd (1, 1), ?_⟩
      change conjPhiR ^ ZMod.val (1 : ZMod 2) * conjPhiW ^ ZMod.val (1 : ZMod 2) = conjPhiAmb
      simp [zmod2_val_one, conjPhiR_mul_conjPhiW]

end Papers.arxiv_2602_19176
