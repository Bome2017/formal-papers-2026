module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Dlugie, "Braid groups and Burnside
   groups", arXiv:2607.13316, https://arxiv.org/abs/2607.13316. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Automorphism.RankTwoOuter
public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2607_13316.Defs
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.Group

/-!
# Modular Action on Primitive Words and Semidirect Decomposition of the 4-Strand Braid Group

This module proves the two structural results governing the modular action
`modularAction : TauCeti.BraidGroup 3 →* MulAut (FreeGroup (Fin 2))` and the exceptional quotient
`braid4ToBraid3 : TauCeti.BraidGroup 4 →* TauCeti.BraidGroup 3`:

1. **Transitivity on conjugacy classes of primitive words**: the induced matrices of
   `modularAction (σ₁)` and `modularAction (σ₂)` in `SL(2, ℤ)` are `A = [[1, -1], [0, 1]]` and
   `B = [[0, -1], [1, 2]]`. Together with `C = A⁻¹ B A B A = [[0, -1], [1, 0]]`, they generate all
   of `SL(2, ℤ)`. Combining this surjectivity onto `SL(2, ℤ)` with Nielsen's theorem that
   `ker (Aut(F₂) → GL(2, ℤ)) = Inn(F₂)` (`FreeGroup.ker_autToGL_two`) shows that `BraidGroup 3`
   acts transitively on conjugacy classes of primitive words in `FreeGroup (Fin 2)`.
2. **Semidirect product decomposition and classical short exact sequence**: explicit mutually
   inverse homomorphisms `braid4ToSemidirect` and `semidirectToBraid4` yield a group isomorphism
   `braid4EquivSemidirect : BraidGroup 4 ≃* FreeGroup (Fin 2) ⋊[modularAction] BraidGroup 3`
   intertwining `SemidirectProduct.rightHom` with `braid4ToBraid3` and `SemidirectProduct.inr` with
   `TauCeti.BraidGroup.strandIncl`. Consequently, `braid4ToBraid3.ker` equals the normal closure of
   `σ₁ * σ₃⁻¹` and is isomorphic to `FreeGroup (Fin 2)`.

## Main declarations

* `Papers.arxiv_2607_13316.modularAction_autToGL_sigma_zero`
* `Papers.arxiv_2607_13316.modularAction_autToGL_sigma_one`
* `Papers.arxiv_2607_13316.modularAction_autToGL_C`
* `Papers.arxiv_2607_13316.surjective_modularAction_toSL2Z`
* `Papers.arxiv_2607_13316.exists_modularAction_autToGL_eq_of_det_eq_one`
* `Papers.arxiv_2607_13316.modularAction_transitive_isConj_of_isPrimitive`
* `Papers.arxiv_2607_13316.modularAction_transitive_conjClasses_of_isPrimitive`
* `Papers.arxiv_2607_13316.exists_modularAction_of_zero_isConj`
* `Papers.arxiv_2607_13316.semidirectToBraid4`
* `Papers.arxiv_2607_13316.braid4ToSemidirect`
* `Papers.arxiv_2607_13316.braid4EquivSemidirect`
* `Papers.arxiv_2607_13316.rightHom_comp_braid4EquivSemidirect`
* `Papers.arxiv_2607_13316.braid4EquivSemidirect_strandIncl`
* `Papers.arxiv_2607_13316.ker_braid4ToBraid3_eq_normalClosure`
* `Papers.arxiv_2607_13316.kerBraid4ToBraid3EquivFreeGroup`

## Source correspondence

Corresponds to `arXiv:2607.13316v1` (`v1_arXiv.tex`):
* Introduction, `eqn:classis_SES` (lines 26–30)
* Lemma `lemma:action_on_primitive` (lines 98–142)
* Proposition `prop:braid_4_semidirect` (lines 150–161)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13316

open TauCeti

/-! ### 1. Transitivity of the Modular Action on Primitive Conjugacy Classes -/

section TransitivityOnPrimitive

/-- The abelianization matrix of `modularAction (σ₁)` is `A = [[1, -1], [0, 1]]`. -/
theorem modularAction_autToGL_sigma_zero :
    (FreeGroup.autToGL 2 (modularAction (BraidGroup.sigma (0 : Fin (3 - 1)))) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(1 : ℤ), -1], ![0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FreeGroup.autToGL_apply_matrix]

/-- The abelianization matrix of `modularAction (σ₂)` is `B = [[0, -1], [1, 2]]`. -/
theorem modularAction_autToGL_sigma_one :
    (FreeGroup.autToGL 2 (modularAction (BraidGroup.sigma (1 : Fin (3 - 1)))) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(0 : ℤ), -1], ![1, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FreeGroup.autToGL_apply_matrix]

/-- The abelianization matrix of `modularAction (σ₁⁻¹ * σ₂ * σ₁ * σ₂ * σ₁)` is
`C = A⁻¹ B A B A = [[0, -1], [1, 0]]`. -/
theorem modularAction_autToGL_C :
    (FreeGroup.autToGL 2
        (modularAction
          ((BraidGroup.sigma (0 : Fin (3 - 1)))⁻¹ * BraidGroup.sigma 1 *
            BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 0)) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(0 : ℤ), -1], ![1, 0]] := by
  have hinv :
      (FreeGroup.autToGL 2 (modularAction (BraidGroup.sigma (0 : Fin (3 - 1)))⁻¹) :
          Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.of ![![(1 : ℤ), 1], ![0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FreeGroup.autToGL_apply_matrix, map_inv, MulAut.inv_def]
  simp only [map_mul, Units.val_mul, hinv, modularAction_autToGL_sigma_zero,
    modularAction_autToGL_sigma_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every braid in `BraidGroup 3` acts on the abelianization `ℤ²` with determinant `1`. -/
theorem det_autToGL_modularAction (g : BraidGroup 3) :
    (FreeGroup.autToGL 2 (modularAction g) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  let dHom : BraidGroup 3 →* ℤˣ :=
    (Matrix.GeneralLinearGroup.det.comp (FreeGroup.autToGL 2)).comp modularAction
  change (dHom g : ℤ) = 1
  have htriv : dHom = 1 := BraidGroup.hom_ext fun i ↦ by
    fin_cases i <;> ext
    · change (FreeGroup.autToGL 2 (modularAction (BraidGroup.sigma (0 : Fin (3 - 1)))) :
          Matrix (Fin 2) (Fin 2) ℤ).det = 1
      rw [modularAction_autToGL_sigma_zero, Matrix.det_fin_two]
      norm_num
    · change (FreeGroup.autToGL 2 (modularAction (BraidGroup.sigma (1 : Fin (3 - 1)))) :
          Matrix (Fin 2) (Fin 2) ℤ).det = 1
      rw [modularAction_autToGL_sigma_one, Matrix.det_fin_two]
      norm_num
  rw [htriv]
  rfl

private noncomputable def modularActionToSL2Z :
    BraidGroup 3 →* Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun g :=
    ⟨(FreeGroup.autToGL 2 (modularAction g) : Matrix (Fin 2) (Fin 2) ℤ),
      det_autToGL_modularAction g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    change (FreeGroup.autToGL 2 (modularAction (g₁ * g₂)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (FreeGroup.autToGL 2 (modularAction g₁) : Matrix (Fin 2) (Fin 2) ℤ) *
        (FreeGroup.autToGL 2 (modularAction g₂) : Matrix (Fin 2) (Fin 2) ℤ)
    rw [map_mul, map_mul, Units.val_mul]

private lemma modularActionToSL2Z_sigma_zero :
    modularActionToSL2Z (BraidGroup.sigma (0 : Fin (3 - 1))) = ModularGroup.T⁻¹ := by
  apply Subtype.ext
  change (FreeGroup.autToGL 2 (modularAction (BraidGroup.sigma (0 : Fin (3 - 1)))) :
      Matrix (Fin 2) (Fin 2) ℤ) =
    ((ModularGroup.T⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
  rw [modularAction_autToGL_sigma_zero, ModularGroup.coe_T_inv]

private lemma modularActionToSL2Z_C :
    modularActionToSL2Z
        ((BraidGroup.sigma (0 : Fin (3 - 1)))⁻¹ * BraidGroup.sigma 1 *
          BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 0) =
      ModularGroup.S := by
  apply Subtype.ext
  change (FreeGroup.autToGL 2
      (modularAction
        ((BraidGroup.sigma (0 : Fin (3 - 1)))⁻¹ * BraidGroup.sigma 1 *
          BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 0)) :
      Matrix (Fin 2) (Fin 2) ℤ) = (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)
  rw [modularAction_autToGL_C, ModularGroup.coe_S]

/-- The abelianization representation of `modularAction` surjects onto `SL(2, ℤ)`: its image
contains `A = T⁻¹` and `C = A⁻¹ B A B A = S`, which generate `SL(2, ℤ)`. -/
theorem surjective_modularAction_toSL2Z (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ g : BraidGroup 3,
      (FreeGroup.autToGL 2 (modularAction g) : Matrix (Fin 2) (Fin 2) ℤ) =
        (M : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hrange : modularActionToSL2Z.range = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    intro X hX
    rcases hX with rfl | rfl
    · exact ⟨(BraidGroup.sigma (0 : Fin (3 - 1)))⁻¹ * BraidGroup.sigma 1 *
        BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 0, modularActionToSL2Z_C⟩
    · refine ⟨(BraidGroup.sigma (0 : Fin (3 - 1)))⁻¹, ?_⟩
      rw [map_inv, modularActionToSL2Z_sigma_zero, inv_inv]
  have hM : M ∈ modularActionToSL2Z.range := by
    rw [hrange]
    trivial
  obtain ⟨g, hg⟩ := hM
  exact ⟨g, congrArg Subtype.val hg⟩

/-- Every matrix `M : GL (Fin 2) ℤ` with determinant `1` is realized by `modularAction g` for some
`g : BraidGroup 3`. -/
theorem exists_modularAction_autToGL_eq_of_det_eq_one
    {M : Matrix.GeneralLinearGroup (Fin 2) ℤ}
    (hdet : (M : Matrix (Fin 2) (Fin 2) ℤ).det = 1) :
    ∃ g : BraidGroup 3, FreeGroup.autToGL 2 (modularAction g) = M := by
  obtain ⟨g, hg⟩ := surjective_modularAction_toSL2Z ⟨(M : Matrix (Fin 2) (Fin 2) ℤ), hdet⟩
  exact ⟨g, Units.ext hg⟩

private noncomputable def swapAut : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then FreeGroup.of 1 else FreeGroup.of 0)
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then FreeGroup.of 1 else FreeGroup.of 0)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

private lemma swapAut_of_zero : swapAut (FreeGroup.of 0) = FreeGroup.of 1 := by
  simp [swapAut]

private noncomputable def invSecondAut : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then FreeGroup.of 0 else (FreeGroup.of 1)⁻¹)
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then FreeGroup.of 0 else (FreeGroup.of 1)⁻¹)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

private lemma invSecondAut_of_zero : invSecondAut (FreeGroup.of 0) = FreeGroup.of 0 := by
  simp [invSecondAut]

private lemma invSecondAut_of_one : invSecondAut (FreeGroup.of 1) = (FreeGroup.of 1)⁻¹ := by
  simp [invSecondAut]

private lemma det_autToGL_invSecondAut :
    (FreeGroup.autToGL 2 invSecondAut : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  have hmat : (FreeGroup.autToGL 2 invSecondAut : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(1 : ℤ), 0], ![0, -1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FreeGroup.autToGL_apply_matrix, invSecondAut_of_zero, invSecondAut_of_one]
  rw [hmat, Matrix.det_fin_two]
  norm_num

private lemma exists_mulAut_of_zero_eq_of_isPrimitive {u : FreeGroup (Fin 2)}
    (hu : Group.IsPrimitive u) :
    ∃ e : MulAut (FreeGroup (Fin 2)), e (FreeGroup.of 0) = u := by
  obtain ⟨e, a, ha⟩ := FreeGroup.isPrimitive_iff_exists_mulEquiv_of.mp hu
  fin_cases a
  · exact ⟨e, ha⟩
  · refine ⟨e * swapAut, ?_⟩
    rw [MulAut.mul_apply, swapAut_of_zero]
    exact ha

private lemma exists_mulAut_apply_eq_and_det_eq_one {u v : FreeGroup (Fin 2)}
    (hu : Group.IsPrimitive u) (hv : Group.IsPrimitive v) :
    ∃ f : MulAut (FreeGroup (Fin 2)),
      f u = v ∧ (FreeGroup.autToGL 2 f : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  obtain ⟨e₁, he₁⟩ := exists_mulAut_of_zero_eq_of_isPrimitive hu
  obtain ⟨e₂, he₂⟩ := exists_mulAut_of_zero_eq_of_isPrimitive hv
  let f₀ : MulAut (FreeGroup (Fin 2)) := e₂ * e₁⁻¹
  have hf₀ : f₀ u = v := by
    change e₂ (e₁.symm u) = v
    rw [← he₁, MulEquiv.symm_apply_apply, he₂]
  have hunit : IsUnit (FreeGroup.autToGL 2 f₀ : Matrix (Fin 2) (Fin 2) ℤ).det :=
    (FreeGroup.autToGL 2 f₀).det.isUnit
  rcases Int.isUnit_iff.mp hunit with hdet1 | hdet_neg1
  · exact ⟨f₀, hf₀, hdet1⟩
  · refine ⟨e₂ * invSecondAut * e₁⁻¹, ?_, ?_⟩
    · change e₂ (invSecondAut (e₁.symm u)) = v
      rw [← he₁, MulEquiv.symm_apply_apply, invSecondAut_of_zero, he₂]
    · let d : MulAut (FreeGroup (Fin 2)) →* ℤˣ :=
        Matrix.GeneralLinearGroup.det.comp (FreeGroup.autToGL 2)
      have hdmul : d (e₂ * invSecondAut * e₁⁻¹) = d f₀ * d invSecondAut := by
        dsimp only [f₀]
        rw [map_mul, map_mul, map_mul, map_inv, mul_right_comm]
      have hd_val : (d (e₂ * invSecondAut * e₁⁻¹) : ℤ) =
          (d f₀ : ℤ) * (d invSecondAut : ℤ) := by
        rw [hdmul, Units.val_mul]
      change (d (e₂ * invSecondAut * e₁⁻¹) : ℤ) = 1
      rw [hd_val]
      change (FreeGroup.autToGL 2 f₀ : Matrix (Fin 2) (Fin 2) ℤ).det *
          (FreeGroup.autToGL 2 invSecondAut : Matrix (Fin 2) (Fin 2) ℤ).det = 1
      rw [hdet_neg1, det_autToGL_invSecondAut]
      norm_num

/-- The 3-strand braid group acts transitively up to conjugacy on primitive words in
`FreeGroup (Fin 2)` via `modularAction`. -/
theorem modularAction_transitive_isConj_of_isPrimitive {u v : FreeGroup (Fin 2)}
    (hu : Group.IsPrimitive u) (hv : Group.IsPrimitive v) :
    ∃ g : BraidGroup 3, IsConj (modularAction g u) v := by
  obtain ⟨f, hfu, hdet⟩ := exists_mulAut_apply_eq_and_det_eq_one hu hv
  obtain ⟨g, hg⟩ := exists_modularAction_autToGL_eq_of_det_eq_one hdet
  have hker : f * (modularAction g)⁻¹ ∈ (FreeGroup.autToGL 2).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg, mul_inv_cancel]
  rw [FreeGroup.ker_autToGL_two] at hker
  obtain ⟨c, hc⟩ := hker
  refine ⟨g, isConj_iff.mpr ⟨c, ?_⟩⟩
  have hcu := congrArg (fun α : MulAut (FreeGroup (Fin 2)) ↦ α (modularAction g u)) hc
  simpa [MulAut.conj_apply, MulAut.mul_apply, hfu] using hcu

/-- The 3-strand braid group acts transitively on conjugacy classes of primitive words in
`FreeGroup (Fin 2)` via `modularAction`. -/
theorem modularAction_transitive_conjClasses_of_isPrimitive {u v : FreeGroup (Fin 2)}
    (hu : Group.IsPrimitive u) (hv : Group.IsPrimitive v) :
    ∃ g : BraidGroup 3, ConjClasses.mk (modularAction g u) = ConjClasses.mk v := by
  obtain ⟨g, hg⟩ := modularAction_transitive_isConj_of_isPrimitive hu hv
  exact ⟨g, ConjClasses.mk_eq_mk_iff_isConj.mpr hg⟩

/-- Every primitive word in `FreeGroup (Fin 2)` is conjugate to the image of the first free
generator `FreeGroup.of 0` under `modularAction g` for some `g : BraidGroup 3`. -/
theorem exists_modularAction_of_zero_isConj {w : FreeGroup (Fin 2)}
    (hw : Group.IsPrimitive w) :
    ∃ g : BraidGroup 3, IsConj (modularAction g (FreeGroup.of 0)) w :=
  modularAction_transitive_isConj_of_isPrimitive (FreeGroup.isPrimitive_of 0) hw

end TransitivityOnPrimitive

/-! ### 2. Semidirect Product Decomposition of `BraidGroup 4` and the Classical SES -/

section SemidirectDecomposition

private abbrev s0 : BraidGroup 4 := BraidGroup.sigma (0 : Fin (4 - 1))
private abbrev s1 : BraidGroup 4 := BraidGroup.sigma (1 : Fin (4 - 1))
private abbrev s2 : BraidGroup 4 := BraidGroup.sigma (2 : Fin (4 - 1))

private lemma s0_mul_s2 : s0 * s2 = s2 * s0 :=
  BraidGroup.sigma_mul_sigma_comm (Or.inl (by decide))

private lemma s0_inv_mul_s2 : s0⁻¹ * s2 = s2 * s0⁻¹ := by
  have h := congrArg (fun b ↦ s0⁻¹ * b * s0⁻¹) s0_mul_s2.symm
  simpa [mul_assoc] using h

private lemma s2_inv_mul_s0 : s2⁻¹ * s0 = s0 * s2⁻¹ := by
  have h := congrArg (fun b ↦ s2⁻¹ * b * s2⁻¹) s0_mul_s2
  simpa [mul_assoc] using h

private lemma s0_braid_s1 : s0 * s1 * s0 = s1 * s0 * s1 :=
  BraidGroup.sigma_braid (Or.inl rfl)

private lemma s1_braid_s2 : s1 * s2 * s1 = s2 * s1 * s2 :=
  BraidGroup.sigma_braid (Or.inl rfl)

private lemma s0_inv_braid_s1_inv : s0⁻¹ * s1⁻¹ * s0⁻¹ = s1⁻¹ * s0⁻¹ * s1⁻¹ := by
  have h := congrArg Inv.inv s0_braid_s1
  simpa [mul_inv_rev, mul_assoc] using h

private def braid4X : BraidGroup 4 := s0⁻¹ * s2

private def braid4Y : BraidGroup 4 := s1 * braid4X * s1⁻¹

private lemma s0_conj_braid4X : s0 * braid4X * s0⁻¹ = braid4X := by
  dsimp only [braid4X]
  rw [← mul_assoc, mul_inv_cancel, one_mul, ← s0_inv_mul_s2]

private lemma s1_conj_braid4X : s1 * braid4X * s1⁻¹ = braid4Y := rfl

private lemma s0_conj_braid4Y : s0 * braid4Y * s0⁻¹ = braid4X⁻¹ * braid4Y := by
  apply mul_left_cancel (a := braid4X)
  rw [mul_inv_cancel_left]
  dsimp only [braid4X, braid4Y]
  calc
    s0⁻¹ * s2 * (s0 * (s1 * (s0⁻¹ * s2) * s1⁻¹) * s0⁻¹)
        = (s0⁻¹ * (s2 * s0)) * s1 * (s0⁻¹ * s2) * s1⁻¹ * s0⁻¹ := by group
    _ = (s0⁻¹ * (s0 * s2)) * s1 * (s2 * s0⁻¹) * s1⁻¹ * s0⁻¹ := by
          rw [← s0_mul_s2, s0_inv_mul_s2]
    _ = (s2 * s1 * s2) * (s0⁻¹ * s1⁻¹ * s0⁻¹) := by group
    _ = (s1 * s2 * s1) * (s1⁻¹ * s0⁻¹ * s1⁻¹) := by
          rw [← s1_braid_s2, s0_inv_braid_s1_inv]
    _ = s1 * (s2 * s0⁻¹) * s1⁻¹ := by group
    _ = s1 * (s0⁻¹ * s2) * s1⁻¹ := by rw [← s0_inv_mul_s2]

private lemma s1_conj_braid4Y : s1 * braid4Y * s1⁻¹ = braid4Y * braid4X⁻¹ * braid4Y := by
  have h212 : s2 * s1⁻¹ * s2⁻¹ = s1⁻¹ * s2⁻¹ * s1 := by
    have h := congrArg (fun b ↦ s1⁻¹ * s2⁻¹ * b * s1⁻¹ * s2⁻¹) s1_braid_s2.symm
    simpa [mul_assoc] using h
  have h010 : s0 * s1 * s0⁻¹ = s1⁻¹ * s0 * s1 := by
    have h := congrArg (fun b ↦ s1⁻¹ * b * s0⁻¹) s0_braid_s1.symm
    simpa [mul_assoc] using h
  have h010' : s0⁻¹ * s1⁻¹ * s0 = s1 * s0⁻¹ * s1⁻¹ := by
    have h := congrArg (fun b ↦ s0⁻¹ * s1⁻¹ * b * s0⁻¹ * s1⁻¹) s0_braid_s1
    simpa [mul_assoc] using h
  have h212' : s2⁻¹ * s1 * s2 = s1 * s2 * s1⁻¹ := by
    have h := congrArg (fun b ↦ s2⁻¹ * b * s1⁻¹) s1_braid_s2
    simpa [mul_assoc] using h
  symm
  dsimp only [braid4X, braid4Y]
  calc
    s1 * (s0⁻¹ * s2) * s1⁻¹ * (s0⁻¹ * s2)⁻¹ * (s1 * (s0⁻¹ * s2) * s1⁻¹)
        = s1 * (s0⁻¹ * (s2 * s1⁻¹ * s2⁻¹) * (s0 * s1 * s0⁻¹) * s2) * s1⁻¹ := by group
    _ = s1 * (s0⁻¹ * (s1⁻¹ * s2⁻¹ * s1) * (s1⁻¹ * s0 * s1) * s2) * s1⁻¹ := by
          rw [h212, h010]
    _ = s1 * (s0⁻¹ * s1⁻¹ * (s2⁻¹ * s0) * s1 * s2) * s1⁻¹ := by group
    _ = s1 * (s0⁻¹ * s1⁻¹ * (s0 * s2⁻¹) * s1 * s2) * s1⁻¹ := by rw [s2_inv_mul_s0]
    _ = s1 * ((s0⁻¹ * s1⁻¹ * s0) * (s2⁻¹ * s1 * s2)) * s1⁻¹ := by group
    _ = s1 * ((s1 * s0⁻¹ * s1⁻¹) * (s1 * s2 * s1⁻¹)) * s1⁻¹ := by rw [h010', h212']
    _ = s1 * (s1 * (s0⁻¹ * s2) * s1⁻¹) * s1⁻¹ := by group

private noncomputable def freeGroupToBraid4 : FreeGroup (Fin 2) →* BraidGroup 4 :=
  FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then braid4X else braid4Y

private lemma freeGroupToBraid4_of_zero :
    freeGroupToBraid4 (FreeGroup.of 0) = braid4X := by
  simp [freeGroupToBraid4]

private lemma freeGroupToBraid4_of_one :
    freeGroupToBraid4 (FreeGroup.of 1) = braid4Y := by
  simp [freeGroupToBraid4]

private lemma freeGroupToBraid4_conj_compat (g : BraidGroup 3) :
    freeGroupToBraid4.comp (modularAction g).toMonoidHom =
      (MulAut.conj (BraidGroup.strandIncl g)).toMonoidHom.comp freeGroupToBraid4 := by
  induction g using BraidGroup.sigma_induction_on with
  | sigma i =>
    apply FreeGroup.ext_hom
    intro j
    fin_cases i <;> fin_cases j
    · change freeGroupToBraid4
          (modularAction (BraidGroup.sigma (0 : Fin (3 - 1))) (FreeGroup.of 0)) =
        MulAut.conj (BraidGroup.strandIncl (BraidGroup.sigma (0 : Fin (3 - 1))))
          (freeGroupToBraid4 (FreeGroup.of 0))
      rw [modularAction_sigma_zero, modularSigma1_of_zero, freeGroupToBraid4_of_zero,
        BraidGroup.strandIncl_sigma, Fin.castSucc_zero, MulAut.conj_apply]
      exact s0_conj_braid4X.symm
    · change freeGroupToBraid4
          (modularAction (BraidGroup.sigma (0 : Fin (3 - 1))) (FreeGroup.of 1)) =
        MulAut.conj (BraidGroup.strandIncl (BraidGroup.sigma (0 : Fin (3 - 1))))
          (freeGroupToBraid4 (FreeGroup.of 1))
      rw [modularAction_sigma_zero, modularSigma1_of_one, map_mul, map_inv,
        freeGroupToBraid4_of_zero, freeGroupToBraid4_of_one, BraidGroup.strandIncl_sigma,
        Fin.castSucc_zero, MulAut.conj_apply]
      exact s0_conj_braid4Y.symm
    · change freeGroupToBraid4
          (modularAction (BraidGroup.sigma (1 : Fin (3 - 1))) (FreeGroup.of 0)) =
        MulAut.conj (BraidGroup.strandIncl (BraidGroup.sigma (1 : Fin (3 - 1))))
          (freeGroupToBraid4 (FreeGroup.of 0))
      rw [modularAction_sigma_one, modularSigma2_of_zero, freeGroupToBraid4_of_zero,
        freeGroupToBraid4_of_one, BraidGroup.strandIncl_sigma, Fin.castSucc_one,
        MulAut.conj_apply]
      exact s1_conj_braid4X.symm
    · change freeGroupToBraid4
          (modularAction (BraidGroup.sigma (1 : Fin (3 - 1))) (FreeGroup.of 1)) =
        MulAut.conj (BraidGroup.strandIncl (BraidGroup.sigma (1 : Fin (3 - 1))))
          (freeGroupToBraid4 (FreeGroup.of 1))
      rw [modularAction_sigma_one, modularSigma2_of_one, map_mul, map_mul, map_inv,
        freeGroupToBraid4_of_zero, freeGroupToBraid4_of_one, BraidGroup.strandIncl_sigma,
        Fin.castSucc_one, MulAut.conj_apply]
      exact s1_conj_braid4Y.symm
  | one =>
    refine MonoidHom.ext fun w ↦ ?_
    simp
  | mul g₁ g₂ ih₁ ih₂ =>
    refine MonoidHom.ext fun w ↦ ?_
    have h₁ := DFunLike.congr_fun ih₁ (modularAction g₂ w)
    have h₂ := DFunLike.congr_fun ih₂ w
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h₁ h₂ ⊢
    rw [map_mul, MulAut.mul_apply, h₁, h₂, map_mul]
    group
  | inv g ih =>
    refine MonoidHom.ext fun w ↦ ?_
    have h := DFunLike.congr_fun ih ((modularAction g)⁻¹ w)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h ⊢
    have happ : modularAction g ((modularAction g)⁻¹ w) = w := by
      rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
    rw [happ] at h
    rw [map_inv, map_inv]
    calc
      freeGroupToBraid4 ((modularAction g)⁻¹ w)
          = (BraidGroup.strandIncl g)⁻¹ *
              (BraidGroup.strandIncl g * freeGroupToBraid4 ((modularAction g)⁻¹ w) *
                (BraidGroup.strandIncl g)⁻¹) *
              ((BraidGroup.strandIncl g)⁻¹)⁻¹ := by group
      _ = (BraidGroup.strandIncl g)⁻¹ * freeGroupToBraid4 w *
            ((BraidGroup.strandIncl g)⁻¹)⁻¹ := by rw [← h]

/-- The homomorphism `F₂ ⋊_φ Br₃ →* Br₄` sending `x ↦ σ₁⁻¹ σ₃`, `y ↦ σ₂ (σ₁⁻¹ σ₃) σ₂⁻¹`, and
embedding `Br₃` via `TauCeti.BraidGroup.strandIncl`. -/
noncomputable def semidirectToBraid4 :
    FreeGroup (Fin 2) ⋊[modularAction] BraidGroup 3 →* BraidGroup 4 :=
  SemidirectProduct.lift freeGroupToBraid4 (BraidGroup.strandIncl (n := 2))
    freeGroupToBraid4_conj_compat

/-- `semidirectToBraid4` sends `inl x` to `σ₁⁻¹ * σ₃`. -/
@[simp, grind =]
theorem semidirectToBraid4_inl_zero :
    semidirectToBraid4 (SemidirectProduct.inl (FreeGroup.of 0)) =
      (BraidGroup.sigma (0 : Fin (4 - 1)))⁻¹ * BraidGroup.sigma 2 := by
  simp [semidirectToBraid4, freeGroupToBraid4_of_zero, braid4X]

/-- `semidirectToBraid4` sends `inl y` to `σ₂ * (σ₁⁻¹ * σ₃) * σ₂⁻¹`. -/
@[simp, grind =]
theorem semidirectToBraid4_inl_one :
    semidirectToBraid4 (SemidirectProduct.inl (FreeGroup.of 1)) =
      BraidGroup.sigma (1 : Fin (4 - 1)) *
        ((BraidGroup.sigma 0)⁻¹ * BraidGroup.sigma 2) *
        (BraidGroup.sigma 1)⁻¹ := by
  simp [semidirectToBraid4, freeGroupToBraid4_of_one, braid4Y, braid4X]

/-- `semidirectToBraid4` sends `inr b` to `BraidGroup.strandIncl b`. -/
@[simp, grind =]
theorem semidirectToBraid4_inr (b : BraidGroup 3) :
    semidirectToBraid4 (SemidirectProduct.inr b) = BraidGroup.strandIncl b := by
  simp [semidirectToBraid4]

private noncomputable def braid4Img (i : Fin (4 - 1)) :
    FreeGroup (Fin 2) ⋊[modularAction] BraidGroup 3 :=
  if i = 0 then SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1)))
  else if i = 1 then SemidirectProduct.inr (BraidGroup.sigma (1 : Fin (3 - 1)))
  else
    SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1))) *
      SemidirectProduct.inl (FreeGroup.of 0)

private lemma braid4Img_zero :
    braid4Img 0 = SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1))) := by
  simp [braid4Img]

private lemma braid4Img_one :
    braid4Img 1 = SemidirectProduct.inr (BraidGroup.sigma (1 : Fin (3 - 1))) := by
  simp [braid4Img]

private lemma braid4Img_two :
    braid4Img 2 =
      SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1))) *
        SemidirectProduct.inl (FreeGroup.of 0) := by
  simp [braid4Img]

private lemma braid4Img_comm_02 :
    braid4Img 0 * braid4Img 2 = braid4Img 2 * braid4Img 0 := by
  rw [braid4Img_zero, braid4Img_two]
  ext <;> simp

private lemma braid4Img_braid_01 :
    braid4Img 0 * braid4Img 1 * braid4Img 0 = braid4Img 1 * braid4Img 0 * braid4Img 1 := by
  rw [braid4Img_zero, braid4Img_one]
  simp only [← map_mul]
  exact congrArg SemidirectProduct.inr (BraidGroup.sigma_braid (Or.inl rfl))

private lemma braid4Img_braid_12 :
    braid4Img 1 * braid4Img 2 * braid4Img 1 = braid4Img 2 * braid4Img 1 * braid4Img 2 := by
  rw [braid4Img_one, braid4Img_two]
  ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, one_mul, mul_one, map_one, modularAction_sigma_zero,
      modularAction_sigma_one, modularSigma1_of_zero, modularSigma2_of_zero, map_mul,
      MulAut.mul_apply, modularSigma1_of_one]
    group
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inr,
      SemidirectProduct.right_inl, mul_one]
    exact BraidGroup.sigma_braid (i := (1 : Fin (3 - 1))) (j := 0) (Or.inr rfl)

/-- The homomorphism `Br₄ →* F₂ ⋊_φ Br₃` sending `σ₁ ↦ inr σ₁`, `σ₂ ↦ inr σ₂`, and
`σ₃ ↦ inr σ₁ * inl x`. -/
noncomputable def braid4ToSemidirect :
    BraidGroup 4 →* FreeGroup (Fin 2) ⋊[modularAction] BraidGroup 3 :=
  BraidGroup.lift braid4Img
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · simp at h
      · simp at h
      · exact braid4Img_comm_02
      · simp at h
      · simp at h
      · simp at h
      · exact braid4Img_comm_02.symm
      · simp at h
      · simp at h)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · simp at h
      · exact braid4Img_braid_01
      · simp at h
      · exact braid4Img_braid_01.symm
      · simp at h
      · exact braid4Img_braid_12
      · simp at h
      · exact braid4Img_braid_12.symm
      · simp at h)

/-- `braid4ToSemidirect` sends `σ₁` (`sigma 0`) to `inr σ₁`. -/
@[simp, grind =]
theorem braid4ToSemidirect_sigma_zero :
    braid4ToSemidirect (BraidGroup.sigma (0 : Fin (4 - 1))) =
      SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1))) := by
  simp [braid4ToSemidirect, braid4Img_zero]

/-- `braid4ToSemidirect` sends `σ₂` (`sigma 1`) to `inr σ₂`. -/
@[simp, grind =]
theorem braid4ToSemidirect_sigma_one :
    braid4ToSemidirect (BraidGroup.sigma (1 : Fin (4 - 1))) =
      SemidirectProduct.inr (BraidGroup.sigma (1 : Fin (3 - 1))) := by
  simp [braid4ToSemidirect, braid4Img_one]

/-- `braid4ToSemidirect` sends `σ₃` (`sigma 2`) to `inr σ₁ * inl x`. -/
@[simp, grind =]
theorem braid4ToSemidirect_sigma_two :
    braid4ToSemidirect (BraidGroup.sigma (2 : Fin (4 - 1))) =
      SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1))) *
        SemidirectProduct.inl (FreeGroup.of 0) := by
  simp [braid4ToSemidirect, braid4Img_two]

private lemma semidirectToBraid4_comp_braid4ToSemidirect :
    semidirectToBraid4.comp braid4ToSemidirect = MonoidHom.id (BraidGroup 4) := by
  apply BraidGroup.hom_ext
  intro i
  fin_cases i
  · change semidirectToBraid4 (braid4ToSemidirect s0) = s0
    simp
  · change semidirectToBraid4 (braid4ToSemidirect s1) = s1
    simp
  · change semidirectToBraid4 (braid4ToSemidirect s2) = s2
    simp

private lemma braid4ToSemidirect_comp_semidirectToBraid4 :
    braid4ToSemidirect.comp semidirectToBraid4 =
      MonoidHom.id (FreeGroup (Fin 2) ⋊[modularAction] BraidGroup 3) := by
  apply SemidirectProduct.hom_ext
  · apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change braid4ToSemidirect (semidirectToBraid4 (SemidirectProduct.inl (FreeGroup.of 0))) =
        SemidirectProduct.inl (FreeGroup.of 0)
      simp
    · change braid4ToSemidirect (semidirectToBraid4 (SemidirectProduct.inl (FreeGroup.of 1))) =
        SemidirectProduct.inl (FreeGroup.of 1)
      simp only [semidirectToBraid4_inl_one, map_mul, map_inv, braid4ToSemidirect_sigma_zero,
        braid4ToSemidirect_sigma_one, braid4ToSemidirect_sigma_two]
      ext <;> simp
  · apply BraidGroup.hom_ext
    intro i
    fin_cases i
    · change braid4ToSemidirect (semidirectToBraid4
          (SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1))))) =
        SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1)))
      simp
    · change braid4ToSemidirect (semidirectToBraid4
          (SemidirectProduct.inr (BraidGroup.sigma (1 : Fin (3 - 1))))) =
        SemidirectProduct.inr (BraidGroup.sigma (1 : Fin (3 - 1)))
      simp

/-- The semidirect product isomorphism
`BraidGroup 4 ≃* FreeGroup (Fin 2) ⋊[modularAction] BraidGroup 3`. -/
noncomputable def braid4EquivSemidirect :
    BraidGroup 4 ≃* FreeGroup (Fin 2) ⋊[modularAction] BraidGroup 3 :=
  MonoidHom.toMulEquiv braid4ToSemidirect semidirectToBraid4
    semidirectToBraid4_comp_braid4ToSemidirect
    braid4ToSemidirect_comp_semidirectToBraid4

/-- Underlying forward homomorphism of `braid4EquivSemidirect`. -/
theorem braid4EquivSemidirect_toMonoidHom :
    braid4EquivSemidirect.toMonoidHom = braid4ToSemidirect := by
  rfl

/-- Underlying inverse homomorphism of `braid4EquivSemidirect`. -/
theorem braid4EquivSemidirect_symm_toMonoidHom :
    braid4EquivSemidirect.symm.toMonoidHom = semidirectToBraid4 := by
  rfl

/-- `braid4EquivSemidirect` sends `σ₁` (`sigma 0`) to `inr σ₁`. -/
@[simp, grind =]
theorem braid4EquivSemidirect_sigma_zero :
    braid4EquivSemidirect (BraidGroup.sigma (0 : Fin (4 - 1))) =
      SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1))) :=
  braid4ToSemidirect_sigma_zero

/-- `braid4EquivSemidirect` sends `σ₂` (`sigma 1`) to `inr σ₂`. -/
@[simp, grind =]
theorem braid4EquivSemidirect_sigma_one :
    braid4EquivSemidirect (BraidGroup.sigma (1 : Fin (4 - 1))) =
      SemidirectProduct.inr (BraidGroup.sigma (1 : Fin (3 - 1))) :=
  braid4ToSemidirect_sigma_one

/-- `braid4EquivSemidirect` sends `σ₃` (`sigma 2`) to `inr σ₁ * inl x`. -/
@[simp, grind =]
theorem braid4EquivSemidirect_sigma_two :
    braid4EquivSemidirect (BraidGroup.sigma (2 : Fin (4 - 1))) =
      SemidirectProduct.inr (BraidGroup.sigma (0 : Fin (3 - 1))) *
        SemidirectProduct.inl (FreeGroup.of 0) :=
  braid4ToSemidirect_sigma_two

/-- `braid4EquivSemidirect.symm` sends `inl x` to `σ₁⁻¹ * σ₃`. -/
@[simp, grind =]
theorem braid4EquivSemidirect_symm_inl_zero :
    braid4EquivSemidirect.symm (SemidirectProduct.inl (FreeGroup.of 0)) =
      (BraidGroup.sigma (0 : Fin (4 - 1)))⁻¹ * BraidGroup.sigma 2 :=
  semidirectToBraid4_inl_zero

/-- `braid4EquivSemidirect.symm` sends `inl y` to `σ₂ * (σ₁⁻¹ * σ₃) * σ₂⁻¹`. -/
@[simp, grind =]
theorem braid4EquivSemidirect_symm_inl_one :
    braid4EquivSemidirect.symm (SemidirectProduct.inl (FreeGroup.of 1)) =
      BraidGroup.sigma (1 : Fin (4 - 1)) *
        ((BraidGroup.sigma 0)⁻¹ * BraidGroup.sigma 2) *
        (BraidGroup.sigma 1)⁻¹ :=
  semidirectToBraid4_inl_one

/-- `braid4EquivSemidirect.symm` sends `inr b` to `BraidGroup.strandIncl b`. -/
@[simp, grind =]
theorem braid4EquivSemidirect_symm_inr (b : BraidGroup 3) :
    braid4EquivSemidirect.symm (SemidirectProduct.inr b) = BraidGroup.strandIncl b :=
  semidirectToBraid4_inr b

/-- Under `braid4EquivSemidirect`, the standard inclusion `BraidGroup.strandIncl` corresponds to
`SemidirectProduct.inr`. -/
@[simp, grind =]
theorem braid4EquivSemidirect_strandIncl (b : BraidGroup 3) :
    braid4EquivSemidirect (BraidGroup.strandIncl b) = SemidirectProduct.inr b := by
  rw [← braid4EquivSemidirect_symm_inr b, MulEquiv.apply_symm_apply]

/-- Under `braid4EquivSemidirect`, the exceptional quotient `braid4ToBraid3` corresponds to the
canonical projection `SemidirectProduct.rightHom`. -/
theorem rightHom_comp_braid4EquivSemidirect :
    SemidirectProduct.rightHom.comp braid4EquivSemidirect.toMonoidHom = braid4ToBraid3 := by
  apply BraidGroup.hom_ext
  intro i
  fin_cases i
  · change SemidirectProduct.rightHom
        (braid4EquivSemidirect (BraidGroup.sigma (0 : Fin (4 - 1)))) =
      braid4ToBraid3 (BraidGroup.sigma (0 : Fin (4 - 1)))
    simp
  · change SemidirectProduct.rightHom
        (braid4EquivSemidirect (BraidGroup.sigma (1 : Fin (4 - 1)))) =
      braid4ToBraid3 (BraidGroup.sigma (1 : Fin (4 - 1)))
    simp
  · change SemidirectProduct.rightHom
        (braid4EquivSemidirect (BraidGroup.sigma (2 : Fin (4 - 1)))) =
      braid4ToBraid3 (BraidGroup.sigma (2 : Fin (4 - 1)))
    simp

/-- The right component of `braid4EquivSemidirect b` equals `braid4ToBraid3 b`. -/
@[simp, grind =]
theorem right_braid4EquivSemidirect (b : BraidGroup 4) :
    (braid4EquivSemidirect b).right = braid4ToBraid3 b := by
  have h := DFunLike.congr_fun rightHom_comp_braid4EquivSemidirect b
  simpa using h

/-- The kernel of `braid4ToBraid3` is the normal closure of `σ₁ * σ₃⁻¹` in `BraidGroup 4`. -/
theorem ker_braid4ToBraid3_eq_normalClosure :
    braid4ToBraid3.ker =
      Subgroup.normalClosure
        {BraidGroup.sigma (0 : Fin (4 - 1)) * (BraidGroup.sigma 2)⁻¹} := by
  let N : Subgroup (BraidGroup 4) :=
    Subgroup.normalClosure {BraidGroup.sigma (0 : Fin (4 - 1)) * (BraidGroup.sigma 2)⁻¹}
  apply le_antisymm
  · intro b hb
    have hright : SemidirectProduct.rightHom (braid4EquivSemidirect b) = 1 := by
      simpa [MonoidHom.mem_ker] using hb
    have hmem : braid4EquivSemidirect b ∈
        (SemidirectProduct.inl :
          FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⋊[modularAction] BraidGroup 3).range := by
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      exact hright
    obtain ⟨w, hw⟩ := hmem
    have hb_eq : b = braid4EquivSemidirect.symm (SemidirectProduct.inl w) := by
      rw [hw, MulEquiv.symm_apply_apply]
    rw [hb_eq]
    have hx_mem : (BraidGroup.sigma (0 : Fin (4 - 1)))⁻¹ * BraidGroup.sigma 2 ∈ N := by
      have hgen : BraidGroup.sigma (0 : Fin (4 - 1)) * (BraidGroup.sigma 2)⁻¹ ∈ N :=
        Subgroup.subset_normalClosure rfl
      have hinv := N.inv_mem hgen
      have heq : (BraidGroup.sigma (0 : Fin (4 - 1)) * (BraidGroup.sigma 2)⁻¹)⁻¹ =
          (BraidGroup.sigma (0 : Fin (4 - 1)))⁻¹ * BraidGroup.sigma 2 := by
        rw [mul_inv_rev, inv_inv]
        exact s0_inv_mul_s2.symm
      rwa [heq] at hinv
    have hN : N.Normal := by
      dsimp only [N]
      infer_instance
    have hy_mem :
        BraidGroup.sigma (1 : Fin (4 - 1)) *
          ((BraidGroup.sigma 0)⁻¹ * BraidGroup.sigma 2) *
          (BraidGroup.sigma 1)⁻¹ ∈ N :=
      hN.conj_mem _ hx_mem _
    clear hw hb_eq
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i =>
      fin_cases i
      · simpa only [Fin.zero_eta, braid4EquivSemidirect_symm_inl_zero] using hx_mem
      · simpa only [Fin.mk_one, braid4EquivSemidirect_symm_inl_one] using hy_mem
    | inv_of i _ =>
      rw [map_inv, map_inv]
      refine N.inv_mem ?_
      fin_cases i
      · simpa only [Fin.zero_eta, braid4EquivSemidirect_symm_inl_zero] using hx_mem
      · simpa only [Fin.mk_one, braid4EquivSemidirect_symm_inl_one] using hy_mem
    | mul u v hu hv =>
      rw [map_mul, map_mul]
      exact N.mul_mem hu hv
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ rfl
    simp [MonoidHom.mem_ker]

/-- The kernel of `braid4ToBraid3 : BraidGroup 4 →* BraidGroup 3` is isomorphic to the free group
of rank two `FreeGroup (Fin 2)`. -/
noncomputable def kerBraid4ToBraid3EquivFreeGroup :
    braid4ToBraid3.ker ≃* FreeGroup (Fin 2) where
  toFun b := (braid4EquivSemidirect b.1).left
  invFun w :=
    ⟨braid4EquivSemidirect.symm (SemidirectProduct.inl w), by
      rw [MonoidHom.mem_ker, ← right_braid4EquivSemidirect, MulEquiv.apply_symm_apply,
        SemidirectProduct.right_inl]⟩
  left_inv b := by
    apply Subtype.ext
    change braid4EquivSemidirect.symm (SemidirectProduct.inl (braid4EquivSemidirect b.1).left) =
      b.1
    apply braid4EquivSemidirect.injective
    rw [MulEquiv.apply_symm_apply]
    ext
    · simp
    · simp only [SemidirectProduct.right_inl, right_braid4EquivSemidirect]
      exact b.2.symm
  right_inv w := by
    simp
  map_mul' b₁ b₂ := by
    simp only [Subgroup.coe_mul, map_mul, SemidirectProduct.mul_left, right_braid4EquivSemidirect]
    have hb₁ : braid4ToBraid3 b₁.1 = 1 := b₁.2
    rw [hb₁, map_one, MulAut.one_apply]

/-- Evaluating `kerBraid4ToBraid3EquivFreeGroup` extracts the `FreeGroup (Fin 2)` coordinate of
`braid4EquivSemidirect`. -/
@[simp, grind =]
theorem kerBraid4ToBraid3EquivFreeGroup_apply (b : braid4ToBraid3.ker) :
    kerBraid4ToBraid3EquivFreeGroup b = (braid4EquivSemidirect b.1).left := by
  rfl

/-- Evaluating `kerBraid4ToBraid3EquivFreeGroup.symm` embeds `FreeGroup (Fin 2)` via
`SemidirectProduct.inl` and `braid4EquivSemidirect.symm`. -/
@[simp, grind =]
theorem kerBraid4ToBraid3EquivFreeGroup_symm_apply (w : FreeGroup (Fin 2)) :
    (kerBraid4ToBraid3EquivFreeGroup.symm w : BraidGroup 4) =
      braid4EquivSemidirect.symm (SemidirectProduct.inl w) := by
  rfl

end SemidirectDecomposition

end Papers.arxiv_2607_13316
