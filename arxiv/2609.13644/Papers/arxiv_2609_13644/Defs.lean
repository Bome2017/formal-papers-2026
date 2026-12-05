module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Na Zhang, "Basis Rigidity of
   the AES S-box and Generic Rigidity of Inversion under Affine Transformations",
   arXiv:2609.13644 (v1), https://arxiv.org/abs/2609.13644. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Basis Representations, Linear Stabilizers, and Transformed Inversion

This module establishes the foundational definitions and reduction lemmas for basis rigidity of
transformed finite-field inversion over characteristic two (`arXiv:2609.13644v1`, Section 2):

1. **Basis representations and linear stabilizers (`sec:basis-stabilizers`)**: ordered
   `\mathbb{F}_2`-bases `B` of a finite field `F` of characteristic `2`, change-of-basis matrices
   `P_B \in \mathrm{GL}_n(\mathbb{F}_2)` satisfying `[x]_E = P_B [x]_B`, coordinate realizations
   `F_B`, basis equivalence `B \sim_F B'`, linear stabilizer `\mathrm{Stab}(F)`, basis
   rigidity (`F_B = F_{B'} \implies B = B'`), and the orbit-stabilizer count of distinct basis
   realizations.
2. **Transformed inversion and semilinear candidates (`sec:postprocessed-inversion`)**: the
   finite-field inversion map `J_n(x) = x^{-1}`, affine outer transformations
   `F_{A,c}(x) = A(J_n(x)) + c`, Frobenius automorphism `\sigma(x) = x^2`, multiplication
   maps `M_a(x) = a x`, semilinear candidates `T_{a,r} = M_a \sigma^r` and
   `U_{a,r} = M_{a^{-1}} \sigma^r`, and the stabilizer reduction lemma (`lem:reduction`).

## Main declarations

* `Papers.arxiv_2609_13644.basisChangeMatrix`: change-of-basis matrix
  `P_B \in \mathrm{GL}_n(\mathbb{F}_2)`.
* `Papers.arxiv_2609_13644.coordRealization`: coordinate realization `F_B` in ordered basis `B`.
* `Papers.arxiv_2609_13644.BasisEquiv`, `Papers.arxiv_2609_13644.IsBasisRigid`: basis
  equivalence and basis rigidity (`\label{def:basis-equivalence}`, `\label{def:basis-rigidity}`).
* `Papers.arxiv_2609_13644.linearStabilizer`: linear stabilizer `\mathrm{Stab}(F)` as a
  subgroup of `F ≃ₗ[ZMod 2] F`, together with `basisToGL` identifying `F ≃ₗ[ZMod 2] F` with
  `Matrix.GeneralLinearGroup (Fin n) (ZMod 2)`.
* `Papers.arxiv_2609_13644.fieldInv`, `Papers.arxiv_2609_13644.transformedInv`: inversion `J_n`
  and transformed inversion `F_{A,c}` (`\label{def:transformed-inversion}`).
* `Papers.arxiv_2609_13644.frobEquiv`, `Papers.arxiv_2609_13644.mulLinearEquiv`,
  `Papers.arxiv_2609_13644.semilinearCand`, `Papers.arxiv_2609_13644.semilinearConjCand`:
  Frobenius and multiplication automorphisms and semilinear candidates `T_{a,r}`, `U_{a,r}`.
* `Papers.arxiv_2609_13644.mem_linearStabilizer_transformedInv_iff`: stabilizer reduction
  characterization (`\label{lem:reduction}`).

## Source correspondence

* `main.tex` (`arXiv:2609.13644v1`):
  * `\label{def:basis-equivalence}`: `BasisEquiv`, `linearStabilizer`, `basisToGL`
  * `\label{equ1}`: `coordRealization_eq_conj`, `basisEquiv_iff_mem_linearStabilizer`,
    `basisEquiv_iff_matrix_mem_stabilizer`
  * `\label{def:basis-rigidity}`: `IsBasisRigid`, `isBasisRigid_iff_linearStabilizer_eq_bot`,
    `natCard_basisEquiv_quotient`
  * `\label{def:transformed-inversion}`: `fieldInv`, `transformedInv`, `frobEquiv`,
    `mulLinearEquiv`, `semilinearCand`, `semilinearConjCand`
  * `\label{lem:reduction}`: `mem_linearStabilizer_transformedInv_iff`
-/

public section

namespace Papers.arxiv_2609_13644

open Module Matrix

/-! ### 1. Basis Representations and Linear Stabilizers -/

section BasisStabilizers

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}

/-- Given an ordered reference `\mathbb{F}_2`-basis `E` and an ordered `\mathbb{F}_2`-basis `B`
of `F`, `basisChangeMatrix E B` is the invertible matrix `P_B \in \mathrm{GL}_n(\mathbb{F}_2)`
satisfying `[x]_E = P_B [x]_B`. -/
noncomputable def basisChangeMatrix (E B : Basis (Fin n) (ZMod 2) F) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) where
  val := E.toMatrix B
  inv := B.toMatrix E
  val_inv := by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]
  inv_val := by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]

@[simp]
theorem coe_basisChangeMatrix (E B : Basis (Fin n) (ZMod 2) F) :
    ((basisChangeMatrix E B : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
      Matrix (Fin n) (Fin n) (ZMod 2)) = E.toMatrix B := by
  unfold basisChangeMatrix
  rfl

theorem coe_inv_basisChangeMatrix (E B : Basis (Fin n) (ZMod 2) F) :
    (((basisChangeMatrix E B)⁻¹ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
      Matrix (Fin n) (Fin n) (ZMod 2)) = B.toMatrix E := by
  unfold basisChangeMatrix
  rfl

/-- Coordinate realization `F_B : \mathbb{F}_2^n \to \mathbb{F}_2^n` of a map `f : F \to F` in an
ordered `\mathbb{F}_2`-basis `B`, defined by `F_B(v) = [f(B.\mathrm{equivFun}^{-1}(v))]_B`. -/
noncomputable def coordRealization (B : Basis (Fin n) (ZMod 2) F) (f : F → F) :
    (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
  fun v ↦ B.equivFun (f (B.equivFun.symm v))

theorem coordRealization_def (B : Basis (Fin n) (ZMod 2) F) (f : F → F) :
    coordRealization B f = fun v ↦ B.equivFun (f (B.equivFun.symm v)) := by
  unfold coordRealization
  rfl

@[simp]
theorem coordRealization_apply (B : Basis (Fin n) (ZMod 2) F) (f : F → F) (v : Fin n → ZMod 2) :
    coordRealization B f v = B.equivFun (f (B.equivFun.symm v)) := by
  unfold coordRealization
  rfl

/-- Coordinate change formula `[x]_E = P_B [x]_B` relating `E.equivFun` and `B.equivFun`. -/
theorem equivFun_eq_mulVec_basisChangeMatrix (E B : Basis (Fin n) (ZMod 2) F) (x : F) :
    E.equivFun x = (basisChangeMatrix E B : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ B.equivFun x := by
  rw [coe_basisChangeMatrix]
  ext i
  rw [Basis.equivFun_apply, Matrix.mulVec, dotProduct]
  have hx : x = ∑ j : Fin n, B.equivFun x j • B j := by
    rw [← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
  conv_lhs => rw [hx, map_sum]
  simp [Basis.toMatrix_apply, mul_comm]

/-- Conjugation formula `F_B = P_B^{-1} F_E P_B` expressing the coordinate realization in `B` in
terms of the reference basis `E` and `P_B = \mathrm{basisChangeMatrix}\ E\ B`. -/
theorem coordRealization_eq_conj (E B : Basis (Fin n) (ZMod 2) F) (f : F → F)
    (v : Fin n → ZMod 2) :
    coordRealization B f v =
      (((basisChangeMatrix E B)⁻¹ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
        Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
          coordRealization E f
            ((basisChangeMatrix E B : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v) := by
  have h1 : (basisChangeMatrix E B : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v =
      E.equivFun (B.equivFun.symm v) := by
    have h0 := equivFun_eq_mulVec_basisChangeMatrix E B (B.equivFun.symm v)
    rw [LinearEquiv.apply_symm_apply] at h0
    exact h0.symm
  rw [coordRealization_apply, h1, coordRealization_apply, LinearEquiv.symm_apply_apply]
  have h2 : (((basisChangeMatrix E B)⁻¹ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
      Matrix (Fin n) (Fin n) (ZMod 2)) =
      (basisChangeMatrix B E : Matrix (Fin n) (Fin n) (ZMod 2)) := by
    rw [coe_inv_basisChangeMatrix, coe_basisChangeMatrix]
  rw [h2, ← equivFun_eq_mulVec_basisChangeMatrix B E]

/-- Two ordered `\mathbb{F}_2`-bases `B` and `B'` are equivalent with respect to `f : F \to F`
(`B \sim_f B'`) if they induce the same coordinate realization `F_B = F_{B'}`. -/
def BasisEquiv (f : F → F) (B B' : Basis (Fin n) (ZMod 2) F) : Prop :=
  coordRealization B f = coordRealization B' f

theorem basisEquiv_def (f : F → F) (B B' : Basis (Fin n) (ZMod 2) F) :
    BasisEquiv f B B' ↔ coordRealization B f = coordRealization B' f := by
  unfold BasisEquiv
  rfl

/-- Basis equivalence with respect to `f` is an equivalence relation on ordered
`\mathbb{F}_2`-bases. -/
theorem basisEquiv_equivalence (f : F → F) : Equivalence (BasisEquiv (n := n) f) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The linear stabilizer `\mathrm{Stab}(f) = \{T \in \mathrm{GL}_{\mathbb{F}_2}(F) :
T \circ f = f \circ T\}` of a map `f : F \to F`, realized as a subgroup of `F ≃ₗ[ZMod 2] F`. -/
def linearStabilizer (f : F → F) : Subgroup (F ≃ₗ[ZMod 2] F) where
  carrier := {T : F ≃ₗ[ZMod 2] F | ∀ x : F, T (f x) = f (T x)}
  mul_mem' {T₁ T₂} h₁ h₂ x := by
    change T₁ (T₂ (f x)) = f (T₁ (T₂ x))
    rw [h₂ x, h₁ (T₂ x)]
  one_mem' _ := rfl
  inv_mem' {T} h x := by
    apply T.injective
    change T (T.symm (f x)) = T (f (T.symm x))
    rw [LinearEquiv.apply_symm_apply, h (T.symm x), LinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem mem_linearStabilizer {f : F → F} {T : F ≃ₗ[ZMod 2] F} :
    T ∈ linearStabilizer f ↔ ∀ x : F, T (f x) = f (T x) :=
  Iff.rfl

/-- Canonical group isomorphism identifying `F ≃ₗ[ZMod 2] F` with
`\mathrm{GL}_n(\mathbb{F}_2)` via an ordered `\mathbb{F}_2`-basis `E`. -/
noncomputable def basisToGL (E : Basis (Fin n) (ZMod 2) F) :
    (F ≃ₗ[ZMod 2] F) ≃* Matrix.GeneralLinearGroup (Fin n) (ZMod 2) where
  toFun T :=
    { val := LinearMap.toMatrix E E (T : F →ₗ[ZMod 2] F)
      inv := LinearMap.toMatrix E E (T.symm : F →ₗ[ZMod 2] F)
      val_inv := by
        rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
      inv_val := by
        rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id] }
  invFun M :=
    { toLinearMap := Matrix.toLin E E (M : Matrix (Fin n) (Fin n) (ZMod 2))
      invFun := Matrix.toLin E E ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
        Matrix (Fin n) (Fin n) (ZMod 2))
      left_inv := fun x ↦ by
        change (Matrix.toLin E E ↑M⁻¹ ∘ₗ Matrix.toLin E E ↑M) x = x
        rw [← Matrix.toLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.toLin_one, LinearMap.id_apply]
      right_inv := fun x ↦ by
        change (Matrix.toLin E E ↑M ∘ₗ Matrix.toLin E E ↑M⁻¹) x = x
        rw [← Matrix.toLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.toLin_one, LinearMap.id_apply] }
  left_inv T := by
    ext x
    change Matrix.toLin E E (LinearMap.toMatrix E E (T : F →ₗ[ZMod 2] F)) x = T x
    rw [Matrix.toLin_toMatrix]
    rfl
  right_inv M := by
    ext i j
    change LinearMap.toMatrix E E (Matrix.toLin E E (M : Matrix (Fin n) (Fin n) (ZMod 2))) i j =
      (M : Matrix (Fin n) (Fin n) (ZMod 2)) i j
    rw [LinearMap.toMatrix_toLin]
  map_mul' T₁ T₂ := by
    apply Units.ext
    change LinearMap.toMatrix E E ((T₁ * T₂ : F ≃ₗ[ZMod 2] F) : F →ₗ[ZMod 2] F) =
      LinearMap.toMatrix E E (T₁ : F →ₗ[ZMod 2] F) *
        LinearMap.toMatrix E E (T₂ : F →ₗ[ZMod 2] F)
    have hcomp : ((T₁ * T₂ : F ≃ₗ[ZMod 2] F) : F →ₗ[ZMod 2] F) =
        (T₁ : F →ₗ[ZMod 2] F) ∘ₗ (T₂ : F →ₗ[ZMod 2] F) := rfl
    rw [hcomp, LinearMap.toMatrix_comp E E E]

@[simp]
theorem coe_basisToGL_apply (E : Basis (Fin n) (ZMod 2) F) (T : F ≃ₗ[ZMod 2] F) :
    ((basisToGL E T : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
      Matrix (Fin n) (Fin n) (ZMod 2)) = LinearMap.toMatrix E E (T : F →ₗ[ZMod 2] F) := by
  unfold basisToGL
  rfl

/-- Matrix-level linear stabilizer `\mathrm{Stab}_E(f) \le \mathrm{GL}_n(\mathbb{F}_2)`
obtained by transporting `linearStabilizer f` along `basisToGL E`. -/
noncomputable def matrixStabilizer (E : Basis (Fin n) (ZMod 2) F) (f : F → F) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :=
  (linearStabilizer f).map (basisToGL E).toMonoidHom

@[simp]
theorem mem_matrixStabilizer_iff (E : Basis (Fin n) (ZMod 2) F) (f : F → F)
    (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    M ∈ matrixStabilizer E f ↔
      ∀ v : Fin n → ZMod 2,
        (M : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ coordRealization E f v =
          coordRealization E f ((M : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v) := by
  rw [matrixStabilizer, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, mem_linearStabilizer]
  have hmul : ∀ (T : F ≃ₗ[ZMod 2] F) (x : F),
      (LinearMap.toMatrix E E (T : F →ₗ[ZMod 2] F)) *ᵥ E.equivFun x = E.equivFun (T x) := by
    intro T x
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hx : x = ∑ j : Fin n, E.equivFun x j • E j := by
      rw [← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    conv_rhs => rw [hx, map_sum]
    simp [LinearMap.toMatrix_apply, mul_comm]
  constructor
  · rintro ⟨T, hT, rfl⟩ v
    have hv : v = E.equivFun (E.equivFun.symm v) := (E.equivFun.apply_symm_apply v).symm
    rw [hv, coe_basisToGL_apply, hmul]
    simp only [coordRealization_apply, LinearEquiv.symm_apply_apply, hT, hmul]
  · intro hM
    refine ⟨(basisToGL E).symm M, fun x ↦ ?_, (basisToGL E).apply_symm_apply M⟩
    have hM' := hM (E.equivFun x)
    have hT : ((basisToGL E ((basisToGL E).symm M) :
        Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) =
        (M : Matrix (Fin n) (Fin n) (ZMod 2)) :=
      congrArg Units.val ((basisToGL E).apply_symm_apply M)
    rw [← hT, coe_basisToGL_apply] at hM'
    simp only [coordRealization_apply, hmul, LinearEquiv.symm_apply_apply] at hM'
    exact E.equivFun.injective hM'

private lemma basis_equiv_refl_apply (B B' : Basis (Fin n) (ZMod 2) F) (x : F) :
    B.equiv B' (Equiv.refl (Fin n)) x = B'.equivFun.symm (B.equivFun x) := by
  have hx : x = ∑ i : Fin n, B.equivFun x i • B i := by
    rw [← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
  conv_lhs => rw [hx, map_sum]
  rw [Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Basis.equiv_apply, Equiv.refl_apply]

/-- Basis-equivalence characterization (`\label{equ1}`): `F_B = F_{B'}` if and only if
`B.equiv B' \in \mathrm{Stab}(f)`. -/
theorem basisEquiv_iff_mem_linearStabilizer (f : F → F) (B B' : Basis (Fin n) (ZMod 2) F) :
    BasisEquiv f B B' ↔ B.equiv B' (Equiv.refl (Fin n)) ∈ linearStabilizer f := by
  rw [basisEquiv_def, mem_linearStabilizer]
  constructor
  · intro h x
    have hv := congrArg B'.equivFun.symm (congrFun h (B.equivFun x))
    simp only [coordRealization_apply, LinearEquiv.symm_apply_apply] at hv
    rw [basis_equiv_refl_apply, basis_equiv_refl_apply, hv]
  · intro h
    ext v i
    have hx := congrArg (fun y ↦ B'.equivFun y i) (h (B.equivFun.symm v))
    simp only [basis_equiv_refl_apply, LinearEquiv.apply_symm_apply] at hx
    simpa [coordRealization_apply] using hx

/-- Matrix form of the basis-equivalence characterization (`\label{equ1}`):
`F_B = F_{B'}` if and only if `P_{B'} P_B^{-1} \in \mathrm{Stab}_E(f)`. -/
theorem basisEquiv_iff_matrix_mem_stabilizer (E B B' : Basis (Fin n) (ZMod 2) F) (f : F → F) :
    BasisEquiv f B B' ↔
      basisChangeMatrix E B' * (basisChangeMatrix E B)⁻¹ ∈ matrixStabilizer E f := by
  rw [basisEquiv_iff_mem_linearStabilizer, matrixStabilizer, Subgroup.mem_map]
  have hmat : basisToGL E (B.equiv B' (Equiv.refl (Fin n))) =
      basisChangeMatrix E B' * (basisChangeMatrix E B)⁻¹ := by
    apply Units.ext
    rw [Units.val_mul, coe_basisToGL_apply, coe_basisChangeMatrix, coe_inv_basisChangeMatrix]
    ext k l
    rw [Matrix.mul_apply, LinearMap.toMatrix_apply]
    have hb : E l = ∑ m : Fin n, B.toMatrix E m l • B m := by
      have h1 : E l = ∑ m : Fin n, B.repr (E l) m • B m := (B.sum_repr (E l)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Basis.toMatrix_apply]
    conv_lhs => rw [hb, map_sum]
    simp [Basis.toMatrix_apply, Basis.equiv_apply, mul_comm]
  constructor
  · intro h
    exact ⟨B.equiv B' (Equiv.refl (Fin n)), h, hmat⟩
  · rintro ⟨T, hT, hTeq⟩
    have hTeq' : T = B.equiv B' (Equiv.refl (Fin n)) :=
      (basisToGL E).injective (hTeq.trans hmat.symm)
    rwa [← hTeq']

/-- A map `f : F \to F` is *basis rigid* if distinct ordered `\mathbb{F}_2`-bases always induce
distinct coordinate realizations (`F_B = F_{B'} \implies B = B'`). -/
def IsBasisRigid (n : ℕ) (f : F → F) : Prop :=
  ∀ B B' : Basis (Fin n) (ZMod 2) F, coordRealization B f = coordRealization B' f → B = B'

theorem isBasisRigid_def (n : ℕ) (f : F → F) :
    IsBasisRigid n f ↔
      ∀ B B' : Basis (Fin n) (ZMod 2) F, coordRealization B f = coordRealization B' f → B = B' := by
  unfold IsBasisRigid
  rfl

/-- Criterion for basis rigidity: `f : F \to F` is basis rigid if and only if its linear
stabilizer is trivial (`\mathrm{Stab}(f) = \{I\}`). -/
theorem isBasisRigid_iff_linearStabilizer_eq_bot (f : F → F)
    (hE : Nonempty (Basis (Fin n) (ZMod 2) F)) :
    IsBasisRigid n f ↔ linearStabilizer f = ⊥ := by
  obtain ⟨E⟩ := hE
  constructor
  · intro hrig
    rw [eq_bot_iff]
    intro T hT
    rw [Subgroup.mem_bot]
    let B' : Basis (Fin n) (ZMod 2) F := E.map T
    have hBeq : BasisEquiv f E B' := by
      rw [basisEquiv_iff_mem_linearStabilizer]
      have hTeq : E.equiv B' (Equiv.refl (Fin n)) = T := by
        apply LinearEquiv.toLinearMap_injective
        apply E.ext
        intro i
        change E.equiv B' (Equiv.refl (Fin n)) (E i) = T (E i)
        rw [Basis.equiv_apply, Equiv.refl_apply]
        rfl
      rwa [hTeq]
    have hE' : E = B' := hrig E B' hBeq
    ext x
    have hi : ∀ i : Fin n, E i = B' i := fun i ↦ congrFun (congrArg DFunLike.coe hE') i
    have hx : x = ∑ i : Fin n, E.equivFun x i • E i := by
      rw [← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    have hx' : x = T x := by
      conv_rhs => rw [hx, map_sum]
      simp only [map_smul]
      have hterm : ∀ i : Fin n, E.equivFun x i • T (E i) = E.equivFun x i • E i := fun i ↦ by
        have hti : T (E i) = B' i := rfl
        rw [hti, ← hi i]
      simp only [hterm, ← hx]
    exact hx'.symm
  · intro hbot B B' hBB'
    have hmem : B.equiv B' (Equiv.refl (Fin n)) ∈ linearStabilizer f :=
      (basisEquiv_iff_mem_linearStabilizer f B B').mp hBB'
    rw [hbot, Subgroup.mem_bot] at hmem
    ext i
    have hi : B.equiv B' (Equiv.refl (Fin n)) (B i) = (1 : F ≃ₗ[ZMod 2] F) (B i) :=
      congrFun (congrArg DFunLike.coe hmem) (B i)
    rw [Basis.equiv_apply, Equiv.refl_apply] at hi
    exact hi.symm

/-- Orbit-stabilizer count `N_{\mathrm{rep}}(f) = |\mathrm{GL}_n(\mathbb{F}_2)| /
|\mathrm{Stab}(f)|` of equivalence classes of ordered `\mathbb{F}_2`-bases. -/
theorem natCard_basisEquiv_quotient [Finite F] (E : Basis (Fin n) (ZMod 2) F) (f : F → F) :
    Nat.card (Quotient ⟨BasisEquiv (n := n) f, basisEquiv_equivalence f⟩) =
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) /
        Nat.card (linearStabilizer f) := by
  let _ : Fintype F := Fintype.ofFinite F
  let G := F ≃ₗ[ZMod 2] F
  have _ : Finite G := Finite.of_equiv _ (basisToGL E).symm.toEquiv
  have _ : Finite (linearStabilizer f) := Subtype.finite
  let smulB : G → Basis (Fin n) (ZMod 2) F → Basis (Fin n) (ZMod 2) F := fun T B ↦ B.map T.symm
  have hsmul_mul : ∀ (T₁ T₂ : G) (B : Basis (Fin n) (ZMod 2) F),
      smulB (T₁ * T₂) B = smulB T₂ (smulB T₁ B) := by
    intro T₁ T₂ B
    ext i
    rfl
  have horb : ∀ B : Basis (Fin n) (ZMod 2) F, ∃ T : G, smulB T E = B := by
    intro B
    refine ⟨(E.equiv B (Equiv.refl (Fin n))).symm, ?_⟩
    ext i
    simp [smulB]
  have hrel : ∀ B B' : Basis (Fin n) (ZMod 2) F,
      BasisEquiv f B B' ↔ ∃ T ∈ linearStabilizer f, smulB T B = B' := by
    intro B B'
    rw [basisEquiv_iff_mem_linearStabilizer]
    constructor
    · intro h
      refine ⟨(B.equiv B' (Equiv.refl (Fin n))).symm, (linearStabilizer f).inv_mem h, ?_⟩
      ext i
      simp [smulB]
    · rintro ⟨T, hT, rfl⟩
      have hTeq : B.equiv (smulB T B) (Equiv.refl (Fin n)) = T.symm := by
        apply LinearEquiv.toLinearMap_injective
        apply B.ext
        intro i
        change B.equiv (smulB T B) (Equiv.refl (Fin n)) (B i) = T.symm (B i)
        rw [Basis.equiv_apply, Equiv.refl_apply]
        rfl
      rw [hTeq]
      exact (linearStabilizer f).inv_mem hT
  have hinj : ∀ T₁ T₂ : G, smulB T₁ E = smulB T₂ E → T₁ = T₂ := by
    intro T₁ T₂ h12
    have hsymm : T₁.symm = T₂.symm := by
      ext x
      have hi : ∀ i : Fin n, T₁.symm (E i) = T₂.symm (E i) := fun i ↦
        congrFun (congrArg DFunLike.coe h12) i
      calc
        T₁.symm x = T₁.symm (∑ i : Fin n, E.equivFun x i • E i) := by
            rw [← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
        _ = ∑ i : Fin n, E.equivFun x i • T₁.symm (E i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ map_smul T₁.symm _ _
        _ = ∑ i : Fin n, E.equivFun x i • T₂.symm (E i) := by simp only [hi]
        _ = T₂.symm x := by
            have hs : ∑ i : Fin n, E.equivFun x i • T₂.symm (E i) =
                T₂.symm (∑ i : Fin n, E.equivFun x i • E i) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ ↦ (map_smul T₂.symm _ _).symm
            rw [hs, ← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    exact LinearEquiv.symm_bijective.injective hsymm
  have hquot : Quotient ⟨BasisEquiv (n := n) f, basisEquiv_equivalence f⟩ ≃
      (G ⧸ linearStabilizer f) :=
    { toFun := Quotient.lift
        (fun B ↦ QuotientGroup.mk (Classical.choose (horb B)))
        (fun B B' hBB' ↦ by
          obtain ⟨T, hT, hTB⟩ := (hrel B B').mp hBB'
          rw [QuotientGroup.eq]
          have h1 := Classical.choose_spec (horb B)
          have h2 := Classical.choose_spec (horb B')
          have heq : Classical.choose (horb B') = Classical.choose (horb B) * T :=
            hinj _ _ (h2.trans (hTB.symm.trans ((congrArg (smulB T) h1.symm).trans
              (hsmul_mul _ _ _).symm)))
          rw [heq, inv_mul_cancel_left]
          exact hT)
      invFun := fun c ↦ Quotient.liftOn' c
        (fun T : G ↦ Quotient.mk _ (smulB T E))
        (fun T₁ T₂ h12 ↦ by
          have h12' : T₁⁻¹ * T₂ ∈ linearStabilizer f := QuotientGroup.leftRel_apply.mp h12
          apply Quotient.sound
          change BasisEquiv f (smulB T₁ E) (smulB T₂ E)
          rw [hrel]
          refine ⟨T₁⁻¹ * T₂, h12', ?_⟩
          rw [← hsmul_mul, mul_inv_cancel_left])
      left_inv := fun q ↦ Quotient.inductionOn q fun B ↦ by
        apply Quotient.sound
        change BasisEquiv f (smulB (Classical.choose (horb B)) E) B
        rw [Classical.choose_spec (horb B)]
        rfl
      right_inv := fun c ↦ QuotientGroup.induction_on c fun T ↦ by
        simp only [Quotient.liftOn'_mk, Quotient.lift_mk]
        rw [QuotientGroup.eq]
        have h1 := Classical.choose_spec (horb (smulB T E))
        have heq : Classical.choose (horb (smulB T E)) = T := hinj _ _ h1
        rw [heq, inv_mul_cancel]
        exact (linearStabilizer f).one_mem }
  rw [Nat.card_congr hquot, ← Nat.card_congr (basisToGL E).toEquiv]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (linearStabilizer f)
  rw [hlag, Nat.mul_div_cancel _ (Nat.card_pos)]

end BasisStabilizers

/-! ### 2. Transformed Inversion and Semilinear Candidates -/

section PostprocessedInversion

/-- Finite-field inversion `J_n : F \to F` defined by `J_n(x) = x^{-1}` for `x \neq 0` and
`J_n(0) = 0`. -/
def fieldInv {F : Type*} [Field F] (x : F) : F :=
  x⁻¹

@[simp, grind =]
theorem fieldInv_apply {F : Type*} [Field F] (x : F) : fieldInv x = x⁻¹ := by
  unfold fieldInv
  rfl

theorem fieldInv_zero {F : Type*} [Field F] : fieldInv (0 : F) = 0 := by
  simp

theorem fieldInv_involutive {F : Type*} [Field F] (x : F) : fieldInv (fieldInv x) = x := by
  simp

/-- Transformed inversion map `F_{A,c}(x) = A(J_n(x)) + c` with invertible `\mathbb{F}_2`-linear
outer layer `A` and translation `c \in F` (`\label{def:transformed-inversion}`). -/
def transformedInv {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (A : F ≃ₗ[ZMod 2] F) (c : F) (x : F) : F :=
  A (fieldInv x) + c

theorem transformedInv_def {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (A : F ≃ₗ[ZMod 2] F) (c : F) :
    transformedInv A c = fun x ↦ A (fieldInv x) + c := by
  unfold transformedInv
  rfl

@[simp, grind =]
theorem transformedInv_apply {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (A : F ≃ₗ[ZMod 2] F) (c x : F) :
    transformedInv A c x = A (fieldInv x) + c := by
  unfold transformedInv
  rfl

theorem transformedInv_zero {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (A : F ≃ₗ[ZMod 2] F) (c : F) :
    transformedInv A c 0 = c := by
  simp

/-- Frobenius `\mathbb{F}_2`-linear automorphism `\sigma(x) = x^2` on a finite field of
characteristic `2`. -/
noncomputable def frobEquiv (F : Type*) [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F] :
    F ≃ₗ[ZMod 2] F where
  toFun x := x ^ 2
  map_add' x y := (add_pow_two x y).trans (by simp [CharTwo.two_eq_zero])
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow]
    have hc : c ^ 2 = c := by fin_cases c <;> rfl
    rw [hc]
  invFun x := x ^ (2 ^ (Module.finrank (ZMod 2) F - 1))
  left_inv x := by
    let _ := Fintype.ofFinite F
    have hn : 1 ≤ Module.finrank (ZMod 2) F := Module.finrank_pos
    have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F),
        Nat.card_zmod]
    calc
      (x ^ 2) ^ (2 ^ (Module.finrank (ZMod 2) F - 1))
          = x ^ (2 * 2 ^ (Module.finrank (ZMod 2) F - 1)) := by rw [← pow_mul]
      _ = x ^ (2 ^ Module.finrank (ZMod 2) F) := by
          congr 1
          rw [← pow_succ', Nat.sub_add_cancel hn]
      _ = x ^ Fintype.card F := by rw [hcard]
      _ = x := FiniteField.pow_card x
  right_inv x := by
    let _ := Fintype.ofFinite F
    have hn : 1 ≤ Module.finrank (ZMod 2) F := Module.finrank_pos
    have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F),
        Nat.card_zmod]
    calc
      (x ^ (2 ^ (Module.finrank (ZMod 2) F - 1))) ^ 2
          = x ^ (2 ^ (Module.finrank (ZMod 2) F - 1) * 2) := by rw [← pow_mul]
      _ = x ^ (2 ^ Module.finrank (ZMod 2) F) := by
          congr 1
          rw [← pow_succ, Nat.sub_add_cancel hn]
      _ = x ^ Fintype.card F := by rw [hcard]
      _ = x := FiniteField.pow_card x

@[simp, grind =]
theorem frobEquiv_apply {F : Type*} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
    (x : F) :
    frobEquiv F x = x ^ 2 := by
  unfold frobEquiv
  rfl

@[simp]
theorem frobEquiv_pow_apply {F : Type*} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
    (r : ℕ) (x : F) :
    (frobEquiv F ^ r) x = x ^ (2 ^ r) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, frobEquiv_apply, ih, ← pow_mul, ← pow_succ]

/-- Left multiplication `M_a(x) = a x` as an `\mathbb{F}_2`-linear automorphism for
`a \in F^\times`. -/
def mulLinearEquiv {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : Fˣ) :
    F ≃ₗ[ZMod 2] F where
  toFun x := (a : F) * x
  map_add' x y := mul_add (a : F) x y
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    ring
  invFun x := ((a⁻¹ : Fˣ) : F) * x
  left_inv x := by
    simp
  right_inv x := by
    simp

@[simp, grind =]
theorem mulLinearEquiv_apply {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (a : Fˣ) (x : F) :
    mulLinearEquiv a x = (a : F) * x := by
  unfold mulLinearEquiv
  rfl

@[simp]
theorem mulLinearEquiv_symm {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : Fˣ) :
    (mulLinearEquiv a).symm = mulLinearEquiv a⁻¹ := by
  ext x
  unfold mulLinearEquiv
  rfl

@[simp]
theorem mulLinearEquiv_one {F : Type*} [Field F] [Algebra (ZMod 2) F] :
    mulLinearEquiv (1 : Fˣ) = 1 := by
  ext x
  simp

@[simp]
theorem mulLinearEquiv_mul {F : Type*} [Field F] [Algebra (ZMod 2) F] (a b : Fˣ) :
    mulLinearEquiv (a * b) = mulLinearEquiv a * mulLinearEquiv b := by
  ext x
  simp [mul_assoc]

/-- Semilinear candidate `T_{a,r} = M_a \sigma^r` (`x \mapsto a x^{2^r}`). -/
noncomputable def semilinearCand {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) : F ≃ₗ[ZMod 2] F :=
  mulLinearEquiv a * (frobEquiv F ^ r)

@[simp, grind =]
theorem semilinearCand_apply {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) (x : F) :
    semilinearCand a r x = (a : F) * x ^ (2 ^ r) := by
  simp [semilinearCand]

/-- Partner semilinear candidate `U_{a,r} = M_{a^{-1}} \sigma^r` (`x \mapsto a^{-1} x^{2^r}`). -/
noncomputable def semilinearConjCand {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) : F ≃ₗ[ZMod 2] F :=
  mulLinearEquiv a⁻¹ * (frobEquiv F ^ r)

@[simp, grind =]
theorem semilinearConjCand_apply {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) (x : F) :
    semilinearConjCand a r x = ((a⁻¹ : Fˣ) : F) * x ^ (2 ^ r) := by
  simp [semilinearConjCand]

/-- Stabilizer reduction lemma (`\label{lem:reduction}`): for `T \in \mathrm{GL}_{\mathbb{F}_2}(F)`,
`T \in \mathrm{Stab}(F_{A,c})` if and only if `T(c) = c` and
`J_n \circ T = (A^{-1} T A) \circ J_n`. -/
theorem mem_linearStabilizer_transformedInv_iff {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (A : F ≃ₗ[ZMod 2] F) (c : F) (T : F ≃ₗ[ZMod 2] F) :
    T ∈ linearStabilizer (transformedInv A c) ↔
      T c = c ∧ ∀ x : F, fieldInv (T x) = (A⁻¹ * T * A) (fieldInv x) := by
  rw [mem_linearStabilizer]
  constructor
  · intro hT
    have hc : T c = c := by
      have h0 := hT 0
      simpa using h0
    refine ⟨hc, fun x ↦ ?_⟩
    have hx := hT x
    simp only [transformedInv_apply, map_add, hc] at hx
    have hx' : T (A (fieldInv x)) = A (fieldInv (T x)) := add_right_cancel hx
    calc
      fieldInv (T x) = A.symm (A (fieldInv (T x))) := (A.symm_apply_apply _).symm
      _ = A.symm (T (A (fieldInv x))) := by rw [← hx']
      _ = (A⁻¹ * T * A) (fieldInv x) := rfl
  · rintro ⟨hc, hJ⟩ x
    simp only [transformedInv_apply, map_add, hc]
    congr 1
    have hx : A.symm (T (A (fieldInv x))) = fieldInv (T x) := (hJ x).symm
    calc
      T (A (fieldInv x)) = A (A.symm (T (A (fieldInv x)))) := (A.apply_symm_apply _).symm
      _ = A (fieldInv (T x)) := by rw [hx]

end PostprocessedInversion

end Papers.arxiv_2609_13644
