module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import PaperLib.LinearAlgebra.BilinearForm.Adjoint

/-!
# Bilinear Forms, Super-Adjoints, Duals, and Parity Shift on Superspaces

Foundational superlinear-algebra constructions for the formalization of Saïd Benayadi, Sofiane
Bouarroudj, and Hamza El Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties*
(`arXiv:2605.20775`), Section 2:

- Homogeneous, supersymmetric, super-skew-symmetric, and pseudo-Euclidean bilinear forms on
  internally `ZMod 2`-graded vector spaces (`Superalgebra` / `LieSuperalgebra` carriers).
- Graded orthogonality (`isGradedSubmodule_orthogonal`,
  `isCompl_orthogonal_of_nondegenerate_restrict`) and canonical super-adjoints (`IsSuperAdjoint`,
  `IsSuperSymmEnd`, `IsSuperSkewEnd`, `superAdjoint`).
- Canonical `ZMod 2`-grading `dualGrading` on `Module.Dual K V` and the parity-shift functor
  `ParityShift` (`Π(V)`).

## Main declarations

- `Papers.arxiv_2605_20775.IsHomogeneousForm`, `IsSuperSymmForm`, `IsSuperSkewForm`,
  `IsPseudoEuclideanSuperspace`.
- `Papers.arxiv_2605_20775.IsSuperAdjoint`, `IsSuperSymmEnd`, `IsSuperSkewEnd`, `superAdjoint`.
- `Papers.arxiv_2605_20775.dualGrading`, `decompositionDualGrading`, `ParityShift`,
  `parityShiftGrading`, `decompositionParityShift`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 2 (Bilinear forms on
  a superspace, parity-shift functor `Π`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma zmod2_eq_add_of_add_eq {i j p : ZMod 2} (h : i + j = p) : i = j + p := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one p with rfl | rfl <;> first | rfl | exact absurd h (by decide)

private lemma units_smul_eq_zero_iff {M : Type*} [AddCommGroup M] (u : ℤˣ) {x : M} :
    u • x = 0 ↔ x = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### Bilinear forms on superspaces -/

section BilinFormSuper

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A bilinear form `B` on a superspace `(V, 𝒱)` is homogeneous of parity `p : ZMod 2` if
`B (𝒱 i) (𝒱 j) = 0` whenever `i + j ≠ p`. Even forms have `p = 0`; odd forms have `p = 1`. -/
def IsHomogeneousForm (𝒱 : ZMod 2 → Submodule K V) (p : ZMod 2)
    (B : LinearMap.BilinForm K V) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ p → B x y = 0

theorem isHomogeneousForm_def (𝒱 : ZMod 2 → Submodule K V) (p : ZMod 2)
    (B : LinearMap.BilinForm K V) :
    IsHomogeneousForm 𝒱 p B =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ p → B x y = 0) := by rfl

@[simp] theorem isHomogeneousForm_iff {𝒱 : ZMod 2 → Submodule K V} {p : ZMod 2}
    {B : LinearMap.BilinForm K V} :
    IsHomogeneousForm 𝒱 p B ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ p → B x y = 0 :=
  ⟨fun h _ _ _ _ hx hy hij ↦ h hx hy hij, fun h _ _ _ _ hx hy hij ↦ h _ _ _ _ hx hy hij⟩

/-- A bilinear form `B` on `(V, 𝒱)` is supersymmetric if `B y x = (-1) ^ (i * j) • B x y` for all
homogeneous `x ∈ 𝒱 i` and `y ∈ 𝒱 j`. -/
def IsSuperSymmForm (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → B y x = koszulSign i j • B x y

theorem isSuperSymmForm_def (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) :
    IsSuperSymmForm 𝒱 B =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → B y x = koszulSign i j • B x y) := by rfl

@[simp] theorem isSuperSymmForm_iff {𝒱 : ZMod 2 → Submodule K V} {B : LinearMap.BilinForm K V} :
    IsSuperSymmForm 𝒱 B ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → B y x = koszulSign i j • B x y :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

/-- A bilinear form `B` on `(V, 𝒱)` is super-skew-symmetric if `B y x = -((-1)^(i*j) • B x y)`
for all homogeneous `x ∈ 𝒱 i` and `y ∈ 𝒱 j`. -/
def IsSuperSkewForm (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → B y x = -(koszulSign i j • B x y)

theorem isSuperSkewForm_def (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) :
    IsSuperSkewForm 𝒱 B =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : V⦄, x ∈ 𝒱 i → y ∈ 𝒱 j → B y x = -(koszulSign i j • B x y)) := by
  rfl

@[simp] theorem isSuperSkewForm_iff {𝒱 : ZMod 2 → Submodule K V} {B : LinearMap.BilinForm K V} :
    IsSuperSkewForm 𝒱 B ↔
      ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → B y x = -(koszulSign i j • B x y) :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

/-- A pseudo-Euclidean superspace structure of parity `p` on `(V, 𝒱)`: `B` is homogeneous of
parity `p`, supersymmetric, and non-degenerate. -/
def IsPseudoEuclideanSuperspace (𝒱 : ZMod 2 → Submodule K V) (p : ZMod 2)
    (B : LinearMap.BilinForm K V) : Prop :=
  IsHomogeneousForm 𝒱 p B ∧ IsSuperSymmForm 𝒱 B ∧ B.Nondegenerate

theorem isPseudoEuclideanSuperspace_def (𝒱 : ZMod 2 → Submodule K V) (p : ZMod 2)
    (B : LinearMap.BilinForm K V) :
    IsPseudoEuclideanSuperspace 𝒱 p B =
      (IsHomogeneousForm 𝒱 p B ∧ IsSuperSymmForm 𝒱 B ∧ B.Nondegenerate) := by rfl

@[simp] theorem isPseudoEuclideanSuperspace_iff {𝒱 : ZMod 2 → Submodule K V} {p : ZMod 2}
    {B : LinearMap.BilinForm K V} :
    IsPseudoEuclideanSuperspace 𝒱 p B ↔
      IsHomogeneousForm 𝒱 p B ∧ IsSuperSymmForm 𝒱 B ∧ B.Nondegenerate := Iff.rfl

/-- Evaluating a homogeneous bilinear form `B` of parity `p` on `x` and a homogeneous `y ∈ 𝒱 j`
depends only on the `(j + p)`-component of `x`. -/
theorem IsHomogeneousForm.apply_left_eq_proj {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p j : ZMod 2} {B : LinearMap.BilinForm K V}
    (hH : IsHomogeneousForm 𝒱 p B) (x : V) {y : V} (hy : y ∈ 𝒱 j) :
    B x y = B (proj 𝒱 (j + p) x) y := by
  rw [← proj_zero_add_proj_one 𝒱 x, map_add, LinearMap.add_apply]
  rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one p with rfl | rfl
  · simp [hH (proj_mem 𝒱 1 x) hy (by decide)]
  · simp [hH (proj_mem 𝒱 0 x) hy (by decide)]
  · simp [hH (proj_mem 𝒱 0 x) hy (by decide)]
  · simp [show (1 : ZMod 2) + 1 = 0 by decide, hH (proj_mem 𝒱 1 x) hy (by decide)]

/-- Evaluating a homogeneous bilinear form `B` of parity `p` on a homogeneous `x ∈ 𝒱 i` and `y`
depends only on the `(i + p)`-component of `y`. -/
theorem IsHomogeneousForm.apply_right_eq_proj {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p i : ZMod 2} {B : LinearMap.BilinForm K V}
    (hH : IsHomogeneousForm 𝒱 p B) {x : V} (hx : x ∈ 𝒱 i) (y : V) :
    B x y = B x (proj 𝒱 (i + p) y) := by
  rw [← proj_zero_add_proj_one 𝒱 y, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one p with rfl | rfl
  · simp [hH hx (proj_mem 𝒱 1 y) (by decide)]
  · simp [hH hx (proj_mem 𝒱 0 y) (by decide)]
  · simp [hH hx (proj_mem 𝒱 0 y) (by decide)]
  · simp [show (1 : ZMod 2) + 1 = 0 by decide, hH hx (proj_mem 𝒱 1 y) (by decide)]

/-- On an odd supersymmetric form, `B` is ordinary symmetric (`B.IsSymm`). -/
theorem isSymm_of_isHomogeneousForm_one_of_isSuperSymmForm {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {B : LinearMap.BilinForm K V}
    (hH : IsHomogeneousForm 𝒱 1 B) (hS : IsSuperSymmForm 𝒱 B) : B.IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  have hhom : ∀ {i j : ZMod 2} {a b : V}, a ∈ 𝒱 i → b ∈ 𝒱 j → B a b = B b a := by
    intro i j a b ha hb
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [hH ha hb (by decide), hH hb ha (by decide)]
    · rw [hS ha hb, koszulSign_zero_left, one_smul]
    · rw [hS ha hb, koszulSign_zero_right, one_smul]
    · rw [hH ha hb (by decide), hH hb ha (by decide)]
  rw [← proj_zero_add_proj_one 𝒱 x, ← proj_zero_add_proj_one 𝒱 y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem 𝒱 0 x) (proj_mem 𝒱 0 y), hhom (proj_mem 𝒱 0 x) (proj_mem 𝒱 1 y),
    hhom (proj_mem 𝒱 1 x) (proj_mem 𝒱 0 y), hhom (proj_mem 𝒱 1 x) (proj_mem 𝒱 1 y)]
  ring

/-- For a homogeneous supersymmetric form `B`, left separating is equivalent to right separating. -/
theorem separatingLeft_iff_separatingRight {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hH : IsHomogeneousForm 𝒱 p B) (hS : IsSuperSymmForm 𝒱 B) :
    B.SeparatingLeft ↔ B.SeparatingRight := by
  constructor
  · intro hL x hx
    refine hL x fun y ↦ ?_
    rw [← proj_zero_add_proj_one 𝒱 y, map_add]
    have hcell : ∀ j : ZMod 2, B x (proj 𝒱 j y) = 0 := fun j ↦ by
      rw [hH.apply_left_eq_proj x (proj_mem 𝒱 j y),
        hS (proj_mem 𝒱 j y) (proj_mem 𝒱 (j + p) x),
        ← hH.apply_right_eq_proj (proj_mem 𝒱 j y) x, hx, smul_zero]
    rw [hcell 0, hcell 1, add_zero]
  · intro hR x hx
    refine hR x fun y ↦ ?_
    rw [← proj_zero_add_proj_one 𝒱 y, map_add, LinearMap.add_apply]
    have hcell : ∀ j : ZMod 2, B (proj 𝒱 j y) x = 0 := fun j ↦ by
      rw [hH.apply_right_eq_proj (proj_mem 𝒱 j y) x,
        hS (proj_mem 𝒱 (j + p) x) (proj_mem 𝒱 j y),
        ← hH.apply_left_eq_proj x (proj_mem 𝒱 j y), hx, smul_zero]
    rw [hcell 0, hcell 1, add_zero]

/-- For a homogeneous supersymmetric form `B`, `B.Nondegenerate ↔ B.SeparatingRight`. -/
theorem nondegenerate_iff_separatingRight {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hH : IsHomogeneousForm 𝒱 p B) (hS : IsSuperSymmForm 𝒱 B) :
    B.Nondegenerate ↔ B.SeparatingRight :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(separatingLeft_iff_separatingRight hH hS).mpr h, h⟩⟩

/-- For a homogeneous supersymmetric form `B`, `B.Nondegenerate ↔ B.SeparatingLeft`. -/
theorem nondegenerate_iff_separatingLeft {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hH : IsHomogeneousForm 𝒱 p B) (hS : IsSuperSymmForm 𝒱 B) :
    B.Nondegenerate ↔ B.SeparatingLeft :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, (separatingLeft_iff_separatingRight hH hS).mp h⟩⟩

/-- For a homogeneous supersymmetric form `B`, membership in `B.orthogonal S` for a graded submodule
`S` is symmetric in the two arguments of `B`. -/
theorem mem_orthogonal_iff_right_of_isGraded {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hH : IsHomogeneousForm 𝒱 p B) (hS : IsSuperSymmForm 𝒱 B)
    {S : Submodule K V} (hgr : IsGradedSubmodule 𝒱 S) {x : V} :
    x ∈ B.orthogonal S ↔ ∀ y ∈ S, B x y = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hx y hy
    rw [← proj_zero_add_proj_one 𝒱 y, map_add]
    have hcell : ∀ j : ZMod 2, B x (proj 𝒱 j y) = 0 := fun j ↦ by
      rw [hH.apply_left_eq_proj x (proj_mem 𝒱 j y),
        hS (proj_mem 𝒱 j y) (proj_mem 𝒱 (j + p) x),
        ← hH.apply_right_eq_proj (proj_mem 𝒱 j y) x, hx _ (hgr j y hy), smul_zero]
    rw [hcell 0, hcell 1, add_zero]
  · intro hx y hy
    rw [← proj_zero_add_proj_one 𝒱 y, map_add, LinearMap.add_apply]
    have hcell : ∀ j : ZMod 2, B (proj 𝒱 j y) x = 0 := fun j ↦ by
      rw [hH.apply_right_eq_proj (proj_mem 𝒱 j y) x,
        hS (proj_mem 𝒱 (j + p) x) (proj_mem 𝒱 j y),
        ← hH.apply_left_eq_proj x (proj_mem 𝒱 j y), hx _ (hgr j y hy), smul_zero]
    rw [hcell 0, hcell 1, add_zero]

/-- The orthogonal complement of a graded submodule under a homogeneous supersymmetric form is
again a graded submodule. -/
theorem isGradedSubmodule_orthogonal {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hH : IsHomogeneousForm 𝒱 p B) (hS : IsSuperSymmForm 𝒱 B)
    {S : Submodule K V} (hgr : IsGradedSubmodule 𝒱 S) :
    IsGradedSubmodule 𝒱 (B.orthogonal S) := by
  intro i x hx
  rw [mem_orthogonal_iff_right_of_isGraded hH hS hgr] at hx ⊢
  intro y hy
  rw [← proj_zero_add_proj_one 𝒱 y, map_add]
  have hcell : ∀ j : ZMod 2, B (proj 𝒱 i x) (proj 𝒱 j y) = 0 := fun j ↦ by
    by_cases h : i + j = p
    · have hi : i = j + p := zmod2_eq_add_of_add_eq h
      rw [hi, ← hH.apply_left_eq_proj x (proj_mem 𝒱 j y), hx _ (hgr j y hy)]
    · exact hH (proj_mem 𝒱 i x) (proj_mem 𝒱 j y) h
  rw [hcell 0, hcell 1, add_zero]

/-- A graded submodule `S` is non-degenerate with respect to a homogeneous supersymmetric form `B`
if and only if `S` is disjoint from `B.orthogonal S`. -/
theorem restrict_nondegenerate_iff_disjoint_orthogonal {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hH : IsHomogeneousForm 𝒱 p B) (hS : IsSuperSymmForm 𝒱 B)
    {S : Submodule K V} (hgr : IsGradedSubmodule 𝒱 S) :
    (B.restrict S).Nondegenerate ↔ Disjoint S (B.orthogonal S) := by
  let _ := decompositionSubGrading 𝒱 hgr
  have hH' : IsHomogeneousForm (subGrading 𝒱 S) p (B.restrict S) :=
    fun _ _ _ _ hx hy hij ↦ hH hx hy hij
  have hS' : IsSuperSymmForm (subGrading 𝒱 S) (B.restrict S) :=
    fun _ _ _ _ hx hy ↦ hS hx hy
  rw [nondegenerate_iff_separatingLeft hH' hS', Submodule.disjoint_def]
  constructor
  · intro hnd x hxS hxO
    have hx' : (⟨x, hxS⟩ : S) = 0 := hnd ⟨x, hxS⟩ fun y ↦ by
      exact (mem_orthogonal_iff_right_of_isGraded hH hS hgr).mp hxO y.1 y.2
    exact congrArg Subtype.val hx'
  · intro hdisj x hx
    apply Subtype.ext
    refine hdisj x.1 x.2 ((mem_orthogonal_iff_right_of_isGraded hH hS hgr).mpr fun y hy ↦ ?_)
    exact hx ⟨y, hy⟩

/-- If `S` is a non-degenerate graded submodule of a finite-dimensional pseudo-Euclidean superspace
`(V, 𝒱, B)`, then `V = S ⊕ S⊥` (`IsCompl S (B.orthogonal S)`). -/
theorem isCompl_orthogonal_of_nondegenerate_restrict [FiniteDimensional K V]
    {𝒱 : ZMod 2 → Submodule K V} [DirectSum.Decomposition 𝒱] {p : ZMod 2}
    {B : LinearMap.BilinForm K V} (hPE : IsPseudoEuclideanSuperspace 𝒱 p B)
    {S : Submodule K V} (hgr : IsGradedSubmodule 𝒱 S) (hnd : (B.restrict S).Nondegenerate) :
    IsCompl S (B.orthogonal S) := by
  have hdisj : Disjoint S (B.orthogonal S) :=
    (restrict_nondegenerate_iff_disjoint_orthogonal hPE.1 hPE.2.1 hgr).mp hnd
  have hfin : Module.finrank K S + Module.finrank K (B.orthogonal S) = Module.finrank K V := by
    have hφ : LinearMap.ker (S.dualRestrict.comp B) = B.orthogonal S := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.ext_iff,
        Submodule.dualRestrict_apply, LinearMap.zero_apply,
        mem_orthogonal_iff_right_of_isGraded hPE.1 hPE.2.1 hgr]
      exact ⟨fun h y hy ↦ h ⟨y, hy⟩, fun h y ↦ h y.1 y.2⟩
    have hsurj : Function.Surjective (S.dualRestrict.comp B) := by
      have hBbij : Function.Bijective B :=
        (LinearMap.BilinForm.isPerfPair_iff_nondegenerate.mpr hPE.2.2).bijective_left
      intro f
      obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
      obtain ⟨v, hv⟩ := hBbij.surjective (f.comp (S.projectionOnto T hST))
      refine ⟨v, LinearMap.ext fun x ↦ ?_⟩
      simp [LinearMap.comp_apply, Submodule.dualRestrict_apply, hv,
        Submodule.projectionOnto_apply_left]
    have hrk := LinearMap.finrank_range_add_finrank_ker (S.dualRestrict.comp B)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hφ] at hrk
    exact hrk
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S (B.orthogonal S)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  exact hsup.trans hfin

/-- In a finite-dimensional pseudo-Euclidean superspace, `B` induces a linear equivalence
`V ≃ₗ[K] Module.Dual K V` sending `v` to `B v`. -/
noncomputable def IsPseudoEuclideanSuperspace.toDualEquiv [FiniteDimensional K V]
    {𝒱 : ZMod 2 → Submodule K V} {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 p B) : V ≃ₗ[K] Module.Dual K V :=
  LinearEquiv.ofBijective B
    (LinearMap.BilinForm.isPerfPair_iff_nondegenerate.mpr hPE.2.2).bijective_left

@[simp] theorem IsPseudoEuclideanSuperspace.toDualEquiv_apply [FiniteDimensional K V]
    {𝒱 : ZMod 2 → Submodule K V} {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 p B) (u v : V) :
    hPE.toDualEquiv u v = B u v := by rfl

@[simp] theorem IsPseudoEuclideanSuperspace.apply_toDualEquiv_symm [FiniteDimensional K V]
    {𝒱 : ZMod 2 → Submodule K V} {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 p B) (φ : Module.Dual K V) (v : V) :
    B (hPE.toDualEquiv.symm φ) v = φ v := by
  have h := hPE.toDualEquiv.apply_symm_apply φ
  exact LinearMap.congr_fun h v

/-- `fStar` is the super-adjoint of a homogeneous endomorphism `f` of parity `d` with respect to
`B` if `fStar` is homogeneous of parity `d` and `B (f u) v = (-1)^(d * i) • B u (fStar v)` for
all `u ∈ 𝒱 i` and `v : V`. -/
def IsSuperAdjoint (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) (d : ZMod 2)
    (f fStar : V →ₗ[K] V) : Prop :=
  TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d ∧
    TauCeti.LinearMap.IsHomogeneous fStar 𝒱 𝒱 d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃u : V⦄, u ∈ 𝒱 i → ∀ v : V, B (f u) v = koszulSign d i • B u (fStar v)

theorem isSuperAdjoint_def (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) (d : ZMod 2)
    (f fStar : V →ₗ[K] V) :
    IsSuperAdjoint 𝒱 B d f fStar =
      (TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d ∧
        TauCeti.LinearMap.IsHomogeneous fStar 𝒱 𝒱 d ∧
        ∀ ⦃i : ZMod 2⦄ ⦃u : V⦄, u ∈ 𝒱 i → ∀ v : V, B (f u) v = koszulSign d i • B u (fStar v)) :=
  by rfl

@[simp] theorem isSuperAdjoint_iff {𝒱 : ZMod 2 → Submodule K V} {B : LinearMap.BilinForm K V}
    {d : ZMod 2} {f fStar : V →ₗ[K] V} :
    IsSuperAdjoint 𝒱 B d f fStar ↔
      TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d ∧
        TauCeti.LinearMap.IsHomogeneous fStar 𝒱 𝒱 d ∧
        ∀ (i : ZMod 2) (u : V), u ∈ 𝒱 i → ∀ v : V, B (f u) v = koszulSign d i • B u (fStar v) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ hu v ↦ h3 hu v⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ hu v ↦ h3 _ _ hu v⟩⟩

/-- A homogeneous endomorphism `f` of parity `d` is `B`-supersymmetric (self-adjoint) if
`B (f u) v = (-1)^(d * i) • B u (f v)` for all `u ∈ 𝒱 i` and `v : V`. -/
def IsSuperSymmEnd (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) (d : ZMod 2)
    (f : V →ₗ[K] V) : Prop :=
  TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃u : V⦄, u ∈ 𝒱 i → ∀ v : V, B (f u) v = koszulSign d i • B u (f v)

theorem isSuperSymmEnd_def (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) (d : ZMod 2)
    (f : V →ₗ[K] V) :
    IsSuperSymmEnd 𝒱 B d f =
      (TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d ∧
        ∀ ⦃i : ZMod 2⦄ ⦃u : V⦄, u ∈ 𝒱 i → ∀ v : V, B (f u) v = koszulSign d i • B u (f v)) := by
  rfl

@[simp] theorem isSuperSymmEnd_iff {𝒱 : ZMod 2 → Submodule K V} {B : LinearMap.BilinForm K V}
    {d : ZMod 2} {f : V →ₗ[K] V} :
    IsSuperSymmEnd 𝒱 B d f ↔
      TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d ∧
        ∀ (i : ZMod 2) (u : V), u ∈ 𝒱 i → ∀ v : V, B (f u) v = koszulSign d i • B u (f v) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ hu v ↦ h2 hu v⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ hu v ↦ h2 _ _ hu v⟩⟩

/-- A homogeneous endomorphism `f` of parity `d` is `B`-super-antisymmetric if
`B (f u) v = -((-1)^(d * i) • B u (f v))` for all `u ∈ 𝒱 i` and `v : V`. -/
def IsSuperSkewEnd (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) (d : ZMod 2)
    (f : V →ₗ[K] V) : Prop :=
  TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃u : V⦄, u ∈ 𝒱 i → ∀ v : V, B (f u) v = -(koszulSign d i • B u (f v))

theorem isSuperSkewEnd_def (𝒱 : ZMod 2 → Submodule K V) (B : LinearMap.BilinForm K V) (d : ZMod 2)
    (f : V →ₗ[K] V) :
    IsSuperSkewEnd 𝒱 B d f =
      (TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d ∧
        ∀ ⦃i : ZMod 2⦄ ⦃u : V⦄, u ∈ 𝒱 i → ∀ v : V, B (f u) v = -(koszulSign d i • B u (f v))) :=
  by rfl

@[simp] theorem isSuperSkewEnd_iff {𝒱 : ZMod 2 → Submodule K V} {B : LinearMap.BilinForm K V}
    {d : ZMod 2} {f : V →ₗ[K] V} :
    IsSuperSkewEnd 𝒱 B d f ↔
      TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d ∧
        ∀ (i : ZMod 2) (u : V), u ∈ 𝒱 i → ∀ v : V, B (f u) v = -(koszulSign d i • B u (f v)) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ hu v ↦ h2 hu v⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ hu v ↦ h2 _ _ hu v⟩⟩

/-- Uniqueness of the super-adjoint of a homogeneous endomorphism on a pseudo-Euclidean
superspace. -/
theorem IsSuperAdjoint.unique {𝒱 : ZMod 2 → Submodule K V} [DirectSum.Decomposition 𝒱]
    {p d : ZMod 2} {B : LinearMap.BilinForm K V} (hPE : IsPseudoEuclideanSuperspace 𝒱 p B)
    {f g₁ g₂ : V →ₗ[K] V} (h₁ : IsSuperAdjoint 𝒱 B d f g₁) (h₂ : IsSuperAdjoint 𝒱 B d f g₂) :
    g₁ = g₂ := by
  ext v
  apply sub_eq_zero.mp
  apply hPE.2.2.2 (g₁ v - g₂ v)
  intro u
  rw [← proj_zero_add_proj_one 𝒱 u, map_add, LinearMap.add_apply]
  have hcell : ∀ i : ZMod 2, B (proj 𝒱 i u) (g₁ v - g₂ v) = 0 := fun i ↦ by
    rw [map_sub, sub_eq_zero]
    have heq : koszulSign d i • B (proj 𝒱 i u) (g₁ v) = koszulSign d i • B (proj 𝒱 i u) (g₂ v) :=
      (h₁.2.2 (proj_mem 𝒱 i u) v).symm.trans (h₂.2.2 (proj_mem 𝒱 i u) v)
    have hsub := congrArg (fun a ↦ koszulSign d i • a) heq
    simpa only [smul_smul, koszulSign_mul_self, one_smul] using hsub
  rw [hcell 0, hcell 1, add_zero]

/-- On a finite-dimensional pseudo-Euclidean superspace, every homogeneous endomorphism `f` of
parity `d` admits a canonical super-adjoint `superAdjoint hPE d f`. -/
noncomputable def superAdjoint [FiniteDimensional K V] {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p : ZMod 2} {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 p B) (d : ZMod 2) (f : V →ₗ[K] V) : V →ₗ[K] V :=
  let toDualR : V ≃ₗ[K] Module.Dual K V :=
    LinearEquiv.ofBijective B.flip
      (LinearMap.BilinForm.isPerfPair_iff_nondegenerate.mpr hPE.2.2).bijective_right
  let dualAction : V →ₗ[K] Module.Dual K V :=
    LinearMap.mk₂ K
      (fun v u ↦ koszulSign d 0 • B (f (proj 𝒱 0 u)) v + koszulSign d 1 • B (f (proj 𝒱 1 u)) v)
      (fun _ _ _ ↦ by simp only [map_add, smul_add]; ring)
      (fun _ _ _ ↦ by
        simp only [map_smul, smul_eq_mul]
        rcases Int.units_eq_one_or (koszulSign d 1) with h | h <;> simp [h] <;> ring)
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; ring)
      (fun _ _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rcases Int.units_eq_one_or (koszulSign d 1) with h | h <;> simp [h] <;> ring)
  toDualR.symm.toLinearMap.comp dualAction

/-- Defining super-adjoint identity for `superAdjoint`. -/
theorem superAdjoint_spec [FiniteDimensional K V] {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p d : ZMod 2} {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 p B) {f : V →ₗ[K] V}
    (hf : TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d) :
    IsSuperAdjoint 𝒱 B d f (superAdjoint hPE d f) := by
  have hrel : ∀ ⦃i : ZMod 2⦄ ⦃u : V⦄, u ∈ 𝒱 i → ∀ v : V,
      B (f u) v = koszulSign d i • B u (superAdjoint hPE d f v) := by
    intro i u hu v
    have hval : B u (superAdjoint hPE d f v) =
        koszulSign d 0 • B (f (proj 𝒱 0 u)) v + koszulSign d 1 • B (f (proj 𝒱 1 u)) v := by
      let toDualR : V ≃ₗ[K] Module.Dual K V :=
        LinearEquiv.ofBijective B.flip
          (LinearMap.BilinForm.isPerfPair_iff_nondegenerate.mpr hPE.2.2).bijective_right
      have h := toDualR.apply_symm_apply
        ((LinearMap.mk₂ K
          (fun v' u' ↦ koszulSign d 0 • B (f (proj 𝒱 0 u')) v' +
            koszulSign d 1 • B (f (proj 𝒱 1 u')) v')
          (fun _ _ _ ↦ by simp only [map_add, smul_add]; ring)
          (fun _ _ _ ↦ by
            simp only [map_smul, smul_eq_mul]
            rcases Int.units_eq_one_or (koszulSign d 1) with h | h <;> simp [h] <;> ring)
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; ring)
          (fun _ _ _ ↦ by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            rcases Int.units_eq_one_or (koszulSign d 1) with h | h <;> simp [h] <;> ring)) v)
      exact LinearMap.congr_fun h u
    rw [hval]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_same 𝒱 hu, proj_of_mem_ne 𝒱 hu (by decide)]; simp
    · rw [proj_of_mem_ne 𝒱 hu (by decide), proj_of_mem_same 𝒱 hu]
      simp [smul_smul]
  refine ⟨hf, ?_, hrel⟩
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro j v hv
  rw [mem_iff_proj_eq_self 𝒱]
  apply sub_eq_zero.mp
  apply hPE.2.2.2 (proj 𝒱 (j + d) (superAdjoint hPE d f v) - superAdjoint hPE d f v)
  intro u
  rw [← proj_zero_add_proj_one 𝒱 u, map_add, LinearMap.add_apply]
  have hcell : ∀ i : ZMod 2,
      B (proj 𝒱 i u) (proj 𝒱 (j + d) (superAdjoint hPE d f v) - superAdjoint hPE d f v) = 0 := by
    intro i
    rw [map_sub, sub_eq_zero]
    by_cases h : i + (j + d) = p
    · rw [hPE.1.apply_right_eq_proj (proj_mem 𝒱 i u) (superAdjoint hPE d f v)]
      have heq : i + p = j + d := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one d with rfl | rfl <;>
          rcases eq_zero_or_eq_one p with rfl | rfl <;> first | rfl | exact absurd h (by decide)
      rw [heq]
    · rw [hPE.1 (proj_mem 𝒱 i u) (proj_mem 𝒱 (j + d) _) h]
      symm
      have hne : (i + d) + j ≠ p := fun h' ↦ h (by linear_combination h')
      have he := hrel (proj_mem 𝒱 i u) v
      rw [hPE.1 (hf.map_mem (proj_mem 𝒱 i u)) hv hne] at he
      exact (units_smul_eq_zero_iff (koszulSign d i)).mp he.symm
  rw [hcell 0, hcell 1, add_zero]

/-- Characterization of `superAdjoint` via its defining identity. -/
theorem IsSuperAdjoint.eq_superAdjoint [FiniteDimensional K V] {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p d : ZMod 2} {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 p B) {f g : V →ₗ[K] V}
    (h : IsSuperAdjoint 𝒱 B d f g) : g = superAdjoint hPE d f :=
  h.unique hPE (superAdjoint_spec hPE h.1)

/-- Pointwise bilinear identity satisfied by `superAdjoint`. -/
theorem apply_superAdjoint [FiniteDimensional K V] {𝒱 : ZMod 2 → Submodule K V}
    [DirectSum.Decomposition 𝒱] {p d i : ZMod 2} {B : LinearMap.BilinForm K V}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 p B) {f : V →ₗ[K] V}
    (hf : TauCeti.LinearMap.IsHomogeneous f 𝒱 𝒱 d) {u : V} (hu : u ∈ 𝒱 i) (v : V) :
    B (f u) v = koszulSign d i • B u (superAdjoint hPE d f v) :=
  (superAdjoint_spec hPE hf).2.2 hu v

end BilinFormSuper

/-! ### Dual superspace grading and parity-shift functor -/

section DualAndParityShift

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Canonical `ZMod 2`-grading on `Module.Dual K V`: a functional `f` has parity `i` iff it
vanishes on `𝒱 (i + 1)`. -/
def dualGrading (𝒱 : ZMod 2 → Submodule K V) (i : ZMod 2) : Submodule K (Module.Dual K V) where
  carrier := {f | ∀ x ∈ 𝒱 (i + 1), f x = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  smul_mem' r _ hf x hx := by simp [hf x hx]

theorem dualGrading_def (𝒱 : ZMod 2 → Submodule K V) (i : ZMod 2) :
    (dualGrading 𝒱 i : Set (Module.Dual K V)) = {f | ∀ x ∈ 𝒱 (i + 1), f x = 0} := by rfl

@[simp] theorem mem_dualGrading_iff {𝒱 : ZMod 2 → Submodule K V} {i : ZMod 2}
    {f : Module.Dual K V} :
    f ∈ dualGrading 𝒱 i ↔ ∀ x ∈ 𝒱 (i + 1), f x = 0 := Iff.rfl

/-- Computable internal `ZMod 2`-decomposition on `Module.Dual K V` along `dualGrading 𝒱`. -/
@[instance_reducible]
def decompositionDualGrading (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱] :
    DirectSum.Decomposition (dualGrading 𝒱) :=
  let p (i : ZMod 2) : Module.Dual K V →ₗ[K] ↥(dualGrading 𝒱 i) :=
    { toFun := fun f ↦ ⟨f.comp (proj 𝒱 i), fun x hx ↦ by
        simp [proj_of_mem_ne 𝒱 hx (zmod2_ne_add_one i).symm]⟩
      map_add' := fun f g ↦ Subtype.ext (LinearMap.ext fun x ↦ by simp)
      map_smul' := fun r f ↦ Subtype.ext (LinearMap.ext fun x ↦ by simp) }
  DirectSum.Decomposition.ofLinearMap (dualGrading 𝒱)
    ((DirectSum.lof K (ZMod 2) (fun i ↦ ↥(dualGrading 𝒱 i)) 0).comp (p 0) +
      (DirectSum.lof K (ZMod 2) (fun i ↦ ↥(dualGrading 𝒱 i)) 1).comp (p 1))
    (LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, p]
      change f (proj 𝒱 0 x) + f (proj 𝒱 1 x) = f x
      rw [← map_add, proj_zero_add_proj_one])
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun g ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 g.1 = g := Subtype.ext (LinearMap.ext fun x ↦ by
          change g.1 (proj 𝒱 0 x) = g.1 x
          conv_rhs => rw [← proj_zero_add_proj_one 𝒱 x, map_add]
          rw [g.2 _ (proj_mem 𝒱 1 x), add_zero])
        have h1 : p 1 g.1 = 0 := Subtype.ext (LinearMap.ext fun x ↦ by
          change g.1 (proj 𝒱 1 x) = 0
          exact g.2 _ (proj_mem 𝒱 1 x))
        rw [h0, h1, map_zero, add_zero]
      · have hg0 : ∀ x : V, g.1 (proj 𝒱 0 x) = 0 := fun x ↦
          g.2 (proj 𝒱 0 x) (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using proj_mem 𝒱 0 x)
        have h0 : p 0 g.1 = 0 := Subtype.ext (LinearMap.ext hg0)
        have h1 : p 1 g.1 = g := Subtype.ext (LinearMap.ext fun x ↦ by
          change g.1 (proj 𝒱 1 x) = g.1 x
          conv_rhs => rw [← proj_zero_add_proj_one 𝒱 x, map_add]
          rw [hg0 x, zero_add])
        rw [h0, h1, map_zero, zero_add])

/-- The parity-shifted superspace `Π(V)` as a copy of `V` with swapped even and odd components. -/
@[ext]
structure ParityShift (V : Type*) where
  /-- Construct an element `Π(v)` of the parity-shifted superspace `Π(V)`. -/
  ofVal ::
  /-- Underlying vector `v : V` of `Π(v)`. -/
  val : V

namespace ParityShift

instance instZero {M : Type*} [Zero M] : Zero (ParityShift M) := ⟨⟨0⟩⟩
instance instAdd {M : Type*} [Add M] : Add (ParityShift M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg {M : Type*} [Neg M] : Neg (ParityShift M) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub {M : Type*} [Sub M] : Sub (ParityShift M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMul {R M : Type*} [SMul R M] : SMul R (ParityShift M) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp] theorem val_zero {M : Type*} [Zero M] : (0 : ParityShift M).val = 0 := by rfl
@[simp] theorem val_add {M : Type*} [Add M] (x y : ParityShift M) :
    (x + y).val = x.val + y.val := by rfl
@[simp] theorem val_neg {M : Type*} [Neg M] (x : ParityShift M) : (-x).val = -x.val := by rfl
@[simp] theorem val_sub {M : Type*} [Sub M] (x y : ParityShift M) :
    (x - y).val = x.val - y.val := by rfl
@[simp] theorem val_smul {R M : Type*} [SMul R M] (r : R) (x : ParityShift M) :
    (r • x).val = r • x.val := by rfl

instance instAddCommGroup {M : Type*} [AddCommGroup M] : AddCommGroup (ParityShift M) where
  add_assoc _ _ _ := ParityShift.ext (add_assoc _ _ _)
  zero_add _ := ParityShift.ext (zero_add _)
  add_zero _ := ParityShift.ext (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := ParityShift.ext (zero_nsmul _)
  nsmul_succ _ _ := ParityShift.ext (succ_nsmul _ _)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' _ := ParityShift.ext (zero_zsmul _)
  zsmul_succ' n x := ParityShift.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ParityShift.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := ParityShift.ext (neg_add_cancel _)
  add_comm _ _ := ParityShift.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ParityShift.ext (sub_eq_add_neg _ _)

instance instModule {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] :
    Module R (ParityShift M) where
  one_smul _ := ParityShift.ext (one_smul R _)
  mul_smul _ _ _ := ParityShift.ext (mul_smul _ _ _)
  smul_zero _ := ParityShift.ext (smul_zero _)
  smul_add _ _ _ := ParityShift.ext (smul_add _ _ _)
  add_smul _ _ _ := ParityShift.ext (add_smul _ _ _)
  zero_smul _ := ParityShift.ext (zero_smul R _)

/-- The underlying linear equivalence `V ≃ₗ[R] ParityShift V` (odd as a superspace map). -/
def equiv (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] : M ≃ₗ[R] ParityShift M where
  toFun := ParityShift.ofVal
  invFun := ParityShift.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equiv_apply {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] (x : M) :
    equiv R M x = ParityShift.ofVal x := by rfl

@[simp] theorem equiv_symm_apply {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (x : ParityShift M) : (equiv R M).symm x = x.val := by rfl

end ParityShift

/-- The shifted `ZMod 2`-grading on `ParityShift V`: `Π(V)_i = V_{i + 1}`. -/
def parityShiftGrading {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) (i : ZMod 2) : Submodule R (ParityShift M) :=
  (ℳ (i + 1)).comap (ParityShift.equiv R M).symm.toLinearMap

theorem parityShiftGrading_def {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) (i : ZMod 2) :
    parityShiftGrading ℳ i = (ℳ (i + 1)).comap (ParityShift.equiv R M).symm.toLinearMap := by rfl

@[simp] theorem mem_parityShiftGrading_iff {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {ℳ : ZMod 2 → Submodule R M} {i : ZMod 2} {x : ParityShift M} :
    x ∈ parityShiftGrading ℳ i ↔ x.val ∈ ℳ (i + 1) := Iff.rfl

/-- Internal `ZMod 2`-decomposition on `ParityShift M` along `parityShiftGrading ℳ`. -/
@[instance_reducible]
def decompositionParityShift {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] :
    DirectSum.Decomposition (parityShiftGrading ℳ) :=
  let p (i : ZMod 2) : ParityShift M →ₗ[R] ↥(parityShiftGrading ℳ i) :=
    ((ParityShift.equiv R M).toLinearMap.comp ((proj ℳ (i + 1)).comp
      (ParityShift.equiv R M).symm.toLinearMap)).codRestrict (parityShiftGrading ℳ i)
        fun x ↦ proj_mem ℳ (i + 1) x.val
  DirectSum.Decomposition.ofLinearMap (parityShiftGrading ℳ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(parityShiftGrading ℳ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(parityShiftGrading ℳ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ ParityShift.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, p]
      change proj ℳ (0 + 1) x.val + proj ℳ (1 + 1) x.val = x.val
      rw [zero_add, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      exact proj_zero_add_proj_one ℳ x.val)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : y.1.val ∈ ℳ 1 := by
          have h := mem_parityShiftGrading_iff.mp y.2
          rwa [zero_add] at h
        have h0 : p 0 y.1 = y := Subtype.ext (ParityShift.ext (by
          change proj ℳ (0 + 1) y.1.val = y.1.val
          rw [zero_add, proj_of_mem_same ℳ hy]))
        have h1 : p 1 y.1 = 0 := Subtype.ext (ParityShift.ext (by
          change proj ℳ (1 + 1) y.1.val = 0
          rw [show (1 : ZMod 2) + 1 = 0 by decide, proj_of_mem_ne ℳ hy (by decide)]))
        rw [h0, h1, map_zero, add_zero]
      · have hy : y.1.val ∈ ℳ 0 := by
          have h := mem_parityShiftGrading_iff.mp y.2
          rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h
        have h0 : p 0 y.1 = 0 := Subtype.ext (ParityShift.ext (by
          change proj ℳ (0 + 1) y.1.val = 0
          rw [zero_add, proj_of_mem_ne ℳ hy (by decide)]))
        have h1 : p 1 y.1 = y := Subtype.ext (ParityShift.ext (by
          change proj ℳ (1 + 1) y.1.val = y.1.val
          rw [show (1 : ZMod 2) + 1 = 0 by decide, proj_of_mem_same ℳ hy]))
        rw [h0, h1, map_zero, zero_add])

end DualAndParityShift

end Papers.arxiv_2605_20775
