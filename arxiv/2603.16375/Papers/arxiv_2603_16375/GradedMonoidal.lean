/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Earnshaw, Chad Nester, Mario
   Román, "Monoidal categories graded by partial commutative monoids", arXiv:2603.16375,
   https://arxiv.org/abs/2603.16375, DOI: https://doi.org/10.46298/entics.19580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_16375.PartialCommMonoid
public import «Papers».arxiv_2603_16375.EffectfulCategories

/-!
# Monoidal Categories Graded by Partial Commutative Monoids

Formalization of the first half of Section 3 (`\label{sec:gradpcm}`) of Matthew Earnshaw,
Chad Nester, and Mario Román, *Monoidal categories graded by partial commutative monoids*
(`arXiv:2603.16375v1`), under standard Lean axioms.

## Main declarations

* `GradedMonCat`, `FiberObj`, `GradedMonCat.regradeFunctor`, `GradedMonCat.fiberIndexedFunctor`:
  `E`-graded monoidal categories with identity-on-objects regrading functors and partial monoidal
  products over orthogonal grades.
* `GradedMonCat.regrade_eq_tensor_idUnit`, `GradedMonCat.regrade_witness_unique`,
  `EffectAlgebra.regrade_to_top_eq`: regradings as monoidal products with regraded identities on
  the tensor unit, witness uniqueness over separation algebras, and top-regrading over effect
  algebras.
* `GradedMonCat.strictMonCatOfIdempotent`, `GradedMonCat.zeroStrictMonCat`,
  `GradedMonCat.fiberStrictPremonCat`, `GradedMonCat.ofStrictMonCat`: strict monoidal structure on
  idempotent and zero-grade fibers, strict premonoidal structure on arbitrary fibers, and constant
  gradings from strict monoidal categories.
* `powersetPCM_orth_iff_inter_eq_empty`, `powersetPCM_add_eq`, `rwPCM_orth_iff`,
  `rwPCM_orth_iff_inter_eq_empty`, `rwPCM_read_read_orth`, `rwPCM_write_read_not_orth`,
  `intervalPCM_orth_iff`, `deviceQuantPCM_orth_iff`, `natMaxPCM_orth`, `natPlusPCM_orth`,
  `joinSemilatticePCM_orth`, `natSubsetGradedMonCat`: concrete resource-graded monoidal product
  characterizations and non-degenerate instantiation.

## Source correspondence

* `GradedMonCat`: Definition `\label{gradmoncat}` (`arxivmain.tex` L975–1002), with axioms
  `\label{regfunc}`, `\label{regotimes}`, `\label{otimesunitassoc}`, `\label{otimesid}`, and
  `\label{inter}`.
* `GradedMonCat.regrade_eq_tensor_idUnit`, `GradedMonCat.regrade_witness_unique`,
  `EffectAlgebra.regrade_to_top_eq`: Proposition & corollaries (`arxivmain.tex` L1009–1020).
* `GradedMonCat.strictMonCatOfIdempotent`: Lemma `\label{idem}` (`arxivmain.tex` L1042–1049).
* `GradedMonCat.zeroStrictMonCat`: Corollary `\label{zeromon}` (`arxivmain.tex` L1051–1053).
* `GradedMonCat.fiberStrictPremonCat`: Lemma `\label{toppremon}` (`arxivmain.tex` L1061–1073).
* Concrete grading characterizations: Examples `\label{ex:2gradeff}`, `\label{ex:powersetgrad}`,
  `\label{ex:rw}`, `\label{ex:intgrad}`, `\label{devquant}`, `\label{ex:nmax}`,
  `\label{ex:nplus}`, and join-semilattice example (`arxivmain.tex` L1077–1152).
-/

@[expose] public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe w v u

/-! ### Orthogonality and extension-order helpers on partial commutative monoids -/

namespace PartialCommMonoid

variable {E : PartialCommMonoid.{w}}

/-- Associativity of orthogonality on the right: if `a ⊥ b` and `(a ⊕ b) ⊥ c`, then
`a ⊥ (b ⊕ c)`. -/
theorem orth_assoc_right_sum {a b c : E} (hab : E.Orth a b) (hab_c : E.Orth (E.add hab) c) :
    E.Orth a (E.add (E.orth_assoc_right hab hab_c)) := by
  have hbc : E.Orth b c := E.orth_assoc_right hab hab_c
  have h1 : (E.add? a b).bind (fun x ↦ E.add? x c) = some (E.add hab_c) := by
    rw [E.add?_eq_some_add hab]; exact E.add?_eq_some_add hab_c
  rw [E.add?_assoc, E.add?_eq_some_add hbc] at h1
  exact (E.orth_iff a (E.add hbc)).mpr ⟨E.add hab_c, h1⟩

/-- Associativity of orthogonality on the left: if `b ⊥ c` and `a ⊥ (b ⊕ c)`, then
`(a ⊕ b) ⊥ c`. -/
theorem orth_assoc_left_sum {a b c : E} (hbc : E.Orth b c) (ha_bc : E.Orth a (E.add hbc)) :
    E.Orth (E.add (E.orth_assoc_left hbc ha_bc)) c := by
  have hab : E.Orth a b := E.orth_assoc_left hbc ha_bc
  have h1 : (E.add? b c).bind (fun x ↦ E.add? a x) = some (E.add ha_bc) := by
    rw [E.add?_eq_some_add hbc]; exact E.add?_eq_some_add ha_bc
  rw [← E.add?_assoc, E.add?_eq_some_add hab] at h1
  exact (E.orth_iff (E.add hab) c).mpr ⟨E.add ha_bc, h1⟩

/-- Downward closure of orthogonality along the extension preorder: if `a ≤ c`, `b ≤ d`, and
`c ⊥ d`, then `a ⊥ b`. -/
theorem orth_of_extLE {a b c d : E} (hac : E.extLE a c) (hbd : E.extLE b d)
    (hcd : E.Orth c d) : E.Orth a b := by
  rcases E.le_cong hbd (E.orth_comm hcd) with ⟨hbc, _⟩
  rcases E.le_cong hac (E.orth_comm hbc) with ⟨hab, _⟩
  exact hab

/-- Monotonicity of partial addition in both arguments with respect to the extension preorder:
if `a ≤ c` and `b ≤ d` with `a ⊥ b` and `c ⊥ d`, then `a ⊕ b ≤ c ⊕ d`. -/
theorem add_extLE_add {a b c d : E} {hab : E.Orth a b} {hcd : E.Orth c d}
    (hac : E.extLE a c) (hbd : E.extLE b d) : E.extLE (E.add hab) (E.add hcd) := by
  rcases E.le_cong hbd (E.orth_comm hcd) with ⟨hbc, hbc_le⟩
  have hcb : E.Orth c b := E.orth_comm hbc
  rcases E.le_cong hac hcb with ⟨_, hab_le⟩
  have h2 : E.extLE (E.add hcb) (E.add hcd) := by
    rw [E.add_comm_eq hcb, E.add_comm_eq hcd]; exact hbc_le
  exact E.extLE_trans hab_le h2

end PartialCommMonoid

/-! ### PCM-graded monoidal categories -/

/-- An `E`-graded monoidal category over a partial commutative monoid `(E, ⊕, 0)`, consisting of a
strict monoid of objects `(Obj, ⊗, I)`, a category `C_a` on `Obj` for each grade `a : E`,
identity-on-objects regrading functors `(-)_a^b : C_a → C_b` for `a ≤ b`, and partial monoidal
products `(⊗)_{a, b}` for orthogonal grades `a ⊥ b`, satisfying `(Reg-Act)`, `(Reg-⊗)`,
`(⊗-U-A)`, `(⊗-ID)`, and `(Inter)`. -/
structure GradedMonCat (E : PartialCommMonoid.{w}) : Type (max w u v + 1) where
  /-- Common type of objects across all grade fibers. -/
  Obj : Type u
  /-- Monoidal product on objects. -/
  tensorObj : Obj → Obj → Obj
  /-- Monoidal unit object `I`. -/
  tensorUnit : Obj
  /-- Strict associativity of the monoidal product on objects. -/
  tensor_assoc (X Y Z : Obj) : tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  /-- Strict left unit law on objects. -/
  unit_tensor (X : Obj) : tensorObj tensorUnit X = X
  /-- Strict right unit law on objects. -/
  tensor_unit (X : Obj) : tensorObj X tensorUnit = X
  /-- Fiber category `C_a` on `Obj` for each grade `a : E`. -/
  fiberCat (a : E) : Category.{v} Obj
  /-- Identity-on-objects regrading action `(-)_a^b` on morphisms for `a ≤ b`. -/
  regrade {a b : E} (h : E.extLE a b) {X Y : Obj} : (fiberCat a).Hom X Y → (fiberCat b).Hom X Y
  /-- Preservation of identities by regrading functors. -/
  regrade_id {a b : E} (h : E.extLE a b) (X : Obj) :
    regrade h ((fiberCat a).id X) = (fiberCat b).id X
  /-- Preservation of sequential composition by regrading functors. -/
  regrade_comp {a b : E} (h : E.extLE a b) {X Y Z : Obj}
    (f : (fiberCat a).Hom X Y) (g : (fiberCat a).Hom Y Z) :
    regrade h ((fiberCat a).comp f g) = (fiberCat b).comp (regrade h f) (regrade h g)
  /-- Partial monoidal product `(⊗)_{a, b}` on morphisms for orthogonal grades `a ⊥ b`. -/
  tensorHom {a b : E} (hab : E.Orth a b) {X Y X' Y' : Obj} :
    (fiberCat a).Hom X Y → (fiberCat b).Hom X' Y' →
      (fiberCat (E.add hab)).Hom (tensorObj X X') (tensorObj Y Y')
  /-- `(Reg-Act)` reflexivity: `f_a^a = f`. -/
  regrade_refl {a : E} {X Y : Obj} (f : (fiberCat a).Hom X Y) :
    regrade (E.extLE_refl a) f = f
  /-- `(Reg-Act)` transitivity: `(f_a^b)_b^c = f_a^c`. -/
  regrade_regrade {a b c : E} (hab : E.extLE a b) (hbc : E.extLE b c) {X Y : Obj}
    (f : (fiberCat a).Hom X Y) :
    regrade hbc (regrade hab f) = regrade (E.extLE_trans hab hbc) f
  /-- `(Reg-⊗)`: `(f ⊗ g)_{a ⊕ b}^{c ⊕ d} = f_a^c ⊗ g_b^d` whenever `a ≤ c`, `b ≤ d`, and
  `c ⊥ d` (with `a ⊥ b`). -/
  regrade_tensorHom {a b c d : E} (hab : E.Orth a b) (hcd : E.Orth c d)
    (hac : E.extLE a c) (hbd : E.extLE b d) {X Y X' Y' : Obj}
    (f : (fiberCat a).Hom X Y) (g : (fiberCat b).Hom X' Y') :
    regrade (E.add_extLE_add hac hbd) (tensorHom hab f g) =
      tensorHom hcd (regrade hac f) (regrade hbd g)
  /-- `(⊗-U-A)` right unitality: `f ⊗ id_I ≍ f`. -/
  tensorHom_unit_right {a : E} {X Y : Obj} (f : (fiberCat a).Hom X Y) :
    HEq (tensorHom (E.orth_zero a) f ((fiberCat E.zero).id tensorUnit)) f
  /-- `(⊗-U-A)` left unitality: `id_I ⊗ f ≍ f`. -/
  tensorHom_unit_left {a : E} {X Y : Obj} (f : (fiberCat a).Hom X Y) :
    HEq (tensorHom (E.zero_orth a) ((fiberCat E.zero).id tensorUnit) f) f
  /-- `(⊗-U-A)` associativity: `(f ⊗ g) ⊗ h ≍ f ⊗ (g ⊗ h)`. -/
  tensorHom_assoc {a b c : E} (hab : E.Orth a b) (hab_c : E.Orth (E.add hab) c)
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : (fiberCat a).Hom X₁ Y₁) (g : (fiberCat b).Hom X₂ Y₂) (h : (fiberCat c).Hom X₃ Y₃) :
    HEq (tensorHom hab_c (tensorHom hab f g) h)
      (tensorHom (E.orth_assoc_right_sum hab hab_c) f
        (tensorHom (E.orth_assoc_right hab hab_c) g h))
  /-- `(⊗-ID)`: `id_X ⊗ id_Y ≍ id_{X ⊗ Y}` at grade `0`. -/
  tensorHom_idZero (X Y : Obj) :
    HEq (tensorHom (E.orth_zero E.zero) ((fiberCat E.zero).id X) ((fiberCat E.zero).id Y))
      ((fiberCat E.zero).id (tensorObj X Y))
  /-- `(Inter)` interchange law: `(f ⨾ h) ⊗ (g ⨾ k) = (f ⊗ g) ⨾ (h ⊗ k)`. -/
  tensorHom_comp {a b : E} (hab : E.Orth a b) {X Y Z X' Y' Z' : Obj}
    (f : (fiberCat a).Hom X Y) (h : (fiberCat a).Hom Y Z)
    (g : (fiberCat b).Hom X' Y') (k : (fiberCat b).Hom Y' Z') :
    tensorHom hab ((fiberCat a).comp f h) ((fiberCat b).comp g k) =
      (fiberCat (E.add hab)).comp (tensorHom hab f g) (tensorHom hab h k)

/-- Type-tagged object wrapper for the fiber category `C_a` of an `E`-graded monoidal category `C`
at grade `a : E`. -/
@[ext]
structure FiberObj {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E) (a : E) :
    Type u where
  /-- The underlying object in `C.Obj`. -/
  obj : C.Obj

/-- Category instance on `FiberObj C a` inherited from `C.fiberCat a`. -/
instance instCategoryFiberObj {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)
    (a : E) : Category.{v} (FiberObj C a) where
  Hom X Y := (C.fiberCat a).Hom X.obj Y.obj
  id X := (C.fiberCat a).id X.obj
  comp f g := (C.fiberCat a).comp f g
  id_comp f := (C.fiberCat a).id_comp f
  comp_id f := (C.fiberCat a).comp_id f
  assoc f g h := (C.fiberCat a).assoc f g h

namespace GradedMonCat

variable {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)

/-- Morphisms from `X` to `Y` at grade `a` in `C`. -/
abbrev Hom (a : E) (X Y : C.Obj) : Type v := (C.fiberCat a).Hom X Y

/-- Identity morphism on `X` at grade `0`. -/
abbrev idZero (X : C.Obj) : C.Hom E.zero X X := (C.fiberCat E.zero).id X

/-- Sequential composition at grade `a`. -/
abbrev compGrade {a : E} {X Y Z : C.Obj} (f : C.Hom a X Y) (g : C.Hom a Y Z) : C.Hom a X Z :=
  (C.fiberCat a).comp f g

/-- The strict monoid `(C_obj, ⊗, I)` of objects of an `E`-graded monoidal category. -/
@[instance_reducible]
def objMonoid : Monoid C.Obj where
  mul := C.tensorObj
  one := C.tensorUnit
  mul_assoc := C.tensor_assoc
  one_mul := C.unit_tensor
  mul_one := C.tensor_unit

/-- Identities at grade `a` coincide with regraded grade-`0` identities `(id_X)_0^a`. -/
theorem id_eq_regrade_idZero (a : E) (X : C.Obj) :
    (C.fiberCat a).id X = C.regrade (E.zero_extLE a) (C.idZero X) :=
  (C.regrade_id (E.zero_extLE a) X).symm

/-- Regrading on `regrade_tensorHom` with an arbitrary proof `hsum` of `a ⊕ b ≤ c ⊕ d`. -/
theorem regrade_tensorHom_of_extLE {a b c d : E} (hab : E.Orth a b) (hcd : E.Orth c d)
    (hac : E.extLE a c) (hbd : E.extLE b d) (hsum : E.extLE (E.add hab) (E.add hcd))
    {X Y X' Y' : C.Obj} (f : C.Hom a X Y) (g : C.Hom b X' Y') :
    C.regrade hsum (C.tensorHom hab f g) =
      C.tensorHom hcd (C.regrade hac f) (C.regrade hbd g) :=
  C.regrade_tensorHom hab hcd hac hbd f g

/-- Associativity of `tensorHom` with arbitrary orthogonality witnesses `hbc` and `ha_bc`. -/
theorem tensorHom_assoc' {a b c : E} (hab : E.Orth a b) (hbc : E.Orth b c)
    (hab_c : E.Orth (E.add hab) c) (ha_bc : E.Orth a (E.add hbc))
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f : C.Hom a X₁ Y₁) (g : C.Hom b X₂ Y₂) (h : C.Hom c X₃ Y₃) :
    HEq (C.tensorHom hab_c (C.tensorHom hab f g) h)
      (C.tensorHom ha_bc f (C.tensorHom hbc g h)) :=
  C.tensorHom_assoc hab hab_c f g h

/-- Transport a morphism in `C` along an equality of grades `ha : a = a'`. -/
def castGrade {a a' : E} (ha : a = a') {X Y : C.Obj} (f : C.Hom a X Y) : C.Hom a' X Y :=
  ha ▸ f

@[simp]
theorem castGrade_rfl {a : E} {X Y : C.Obj} (f : C.Hom a X Y) : C.castGrade rfl f = f := rfl

@[simp]
theorem castGrade_castGrade {a b c : E} (hab : a = b) (hbc : b = c) {X Y : C.Obj}
    (f : C.Hom a X Y) :
    C.castGrade hbc (C.castGrade hab f) = C.castGrade (hab.trans hbc) f := by
  subst hab; subst hbc; rfl

theorem castGrade_heq {a a' : E} (ha : a = a') {X Y : C.Obj} (f : C.Hom a X Y) :
    HEq (C.castGrade ha f) f := by
  subst ha; rfl

@[simp]
theorem castGrade_id {a a' : E} (ha : a = a') (X : C.Obj) :
    C.castGrade ha ((C.fiberCat a).id X) = (C.fiberCat a').id X := by
  subst ha; rfl

@[simp]
theorem castGrade_comp {a a' : E} (ha : a = a') {X Y Z : C.Obj}
    (f : C.Hom a X Y) (g : C.Hom a Y Z) :
    C.castGrade ha ((C.fiberCat a).comp f g) =
      (C.fiberCat a').comp (C.castGrade ha f) (C.castGrade ha g) := by
  subst ha; rfl

/-- `castGrade` along `ha : a = a'` coincides with `regrade` along `a ≤ a'`. -/
theorem castGrade_eq_regrade {a a' : E} (ha : a = a') {X Y : C.Obj} (f : C.Hom a X Y) :
    C.castGrade ha f = C.regrade (ha ▸ E.extLE_refl a) f := by
  subst ha; exact (C.regrade_refl f).symm

@[simp]
theorem regrade_castGrade {a a' b : E} (ha : a = a') (h : E.extLE a' b) {X Y : C.Obj}
    (f : C.Hom a X Y) :
    C.regrade h (C.castGrade ha f) = C.regrade (ha ▸ h) f := by
  subst ha; rfl

@[simp]
theorem castGrade_regrade {a b b' : E} (h : E.extLE a b) (hb : b = b') {X Y : C.Obj}
    (f : C.Hom a X Y) :
    C.castGrade hb (C.regrade h f) = C.regrade (hb ▸ h) f := by
  subst hb; rfl

/-- Canonical isomorphism arrow `eqToHom` inside the fiber category `C_a`. -/
def eqToHomGrade (a : E) {X Y : C.Obj} (h : X = Y) : C.Hom a X Y :=
  @eqToHom C.Obj (C.fiberCat a).toCategoryStruct X Y h

@[simp]
theorem eqToHomGrade_refl (a : E) (X : C.Obj) :
    C.eqToHomGrade a (rfl : X = X) = (C.fiberCat a).id X := rfl

@[simp]
theorem regrade_eqToHomGrade {a b : E} (h : E.extLE a b) {X Y : C.Obj} (hXY : X = Y) :
    C.regrade h (C.eqToHomGrade a hXY) = C.eqToHomGrade b hXY := by
  subst hXY; exact C.regrade_id h X

/-- Characterization of heterogeneous equality `HEq f g` between morphisms in `C` across both
grade equalities `ha : a = a'` and object equalities `hx : X = X'`, `hy : Y = Y'`. -/
theorem hom_heq_iff {a a' : E} {X X' Y Y' : C.Obj} (ha : a = a') (hx : X = X') (hy : Y = Y')
    (f : C.Hom a X Y) (g : C.Hom a' X' Y') :
    HEq f g ↔
      (C.fiberCat a').comp (C.eqToHomGrade a' hx.symm)
        ((C.fiberCat a').comp (C.castGrade ha f) (C.eqToHomGrade a' hy)) = g := by
  subst ha; subst hx; subst hy
  let _ := C.fiberCat a
  change HEq f g ↔ 𝟙 X ≫ (f ≫ 𝟙 Y) = g
  rw [Category.comp_id, Category.id_comp, heq_iff_eq]

/-- Characterization of `HEq f g` when only the grade varies (`ha : a = a'`). -/
theorem hom_heq_iff_castGrade {a a' : E} (ha : a = a') {X Y : C.Obj}
    (f : C.Hom a X Y) (g : C.Hom a' X Y) :
    HEq f g ↔ C.castGrade ha f = g := by
  subst ha; exact heq_iff_eq

/-- Congruence of `regrade` with respect to `HEq` across equal grades and objects. -/
theorem regrade_heq {a₁ a₂ b₁ b₂ : E} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hx : X₁ = X₂) (hy : Y₁ = Y₂)
    (h₁ : E.extLE a₁ b₁) (h₂ : E.extLE a₂ b₂)
    {u : C.Hom a₁ X₁ Y₁} {v : C.Hom a₂ X₂ Y₂} (huv : HEq u v) :
    HEq (C.regrade h₁ u) (C.regrade h₂ v) := by
  subst ha; subst hb; subst hx; subst hy; cases eq_of_heq huv; rfl

/-- Congruence of `tensorHom` with respect to `HEq` across equal grades and objects. -/
theorem tensorHom_heq {a₁ a₂ b₁ b₂ : E} {X₁ X₂ Y₁ Y₂ X₁' X₂' Y₁' Y₂' : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (hx' : X₁' = X₂') (hy' : Y₁' = Y₂')
    (hab₁ : E.Orth a₁ b₁) (hab₂ : E.Orth a₂ b₂)
    {f₁ : C.Hom a₁ X₁ Y₁} {f₂ : C.Hom a₂ X₂ Y₂}
    {g₁ : C.Hom b₁ X₁' Y₁'} {g₂ : C.Hom b₂ X₂' Y₂'}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (C.tensorHom hab₁ f₁ g₁) (C.tensorHom hab₂ f₂ g₂) := by
  subst ha; subst hb; subst hx; subst hy; subst hx'; subst hy'
  cases eq_of_heq hf; cases eq_of_heq hg; rfl

private theorem castGrade_tensorHom_castGrade_left {a a' b s : E} (ha : a = a')
    (hab : E.Orth a b) (ha'b : E.Orth a' b) (hs : E.add ha'b = s)
    {X Y X' Y' : C.Obj} (f : C.Hom a X Y) (g : C.Hom b X' Y') :
    HEq (C.castGrade hs (C.tensorHom ha'b (C.castGrade ha f) g)) (C.tensorHom hab f g) :=
  (C.castGrade_heq hs _).trans
    (C.tensorHom_heq ha.symm rfl rfl rfl rfl rfl ha'b hab (C.castGrade_heq ha f) HEq.rfl)

private theorem castGrade_tensorHom_castGrade_right {a b b' s : E} (hb : b = b')
    (hab : E.Orth a b) (hab' : E.Orth a b') (hs : E.add hab' = s)
    {X Y X' Y' : C.Obj} (f : C.Hom a X Y) (g : C.Hom b X' Y') :
    HEq (C.castGrade hs (C.tensorHom hab' f (C.castGrade hb g))) (C.tensorHom hab f g) :=
  (C.castGrade_heq hs _).trans
    (C.tensorHom_heq rfl hb.symm rfl rfl rfl rfl hab' hab HEq.rfl (C.castGrade_heq hb g))

/-- The identity-on-objects regrading functor `(-)_a^b : C_a ⥤ C_b` packaged as a `Functor`
between `FiberObj C a` and `FiberObj C b`. -/
@[simps]
def regradeFunctor {a b : E} (h : E.extLE a b) : FiberObj C a ⥤ FiberObj C b where
  obj X := ⟨X.obj⟩
  map f := C.regrade h f
  map_id X := C.regrade_id h X.obj
  map_comp f g := C.regrade_comp h f g

/-- Reflexivity of `regradeFunctor`: `(-)_a^a = 𝟭 C_a`. -/
@[simp]
theorem regradeFunctor_refl (a : E) :
    C.regradeFunctor (E.extLE_refl a) = 𝟭 (FiberObj C a) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (C.regrade_refl f)

/-- Composition of `regradeFunctor`s: `(-)_a^b ⋙ (-)_b^c = (-)_a^c`. -/
@[simp]
theorem regradeFunctor_comp {a b c : E} (hab : E.extLE a b) (hbc : E.extLE b c) :
    C.regradeFunctor hab ⋙ C.regradeFunctor hbc = C.regradeFunctor (E.extLE_trans hab hbc) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (C.regrade_regrade hab hbc f)

/-- The covariant indexed functor `(ExtensionOrder E) ⥤ Cat` packaging the grade fibers `C_a`
and regrading functors `(-)_a^b` under `(Reg-Act)`. -/
@[simps]
def fiberIndexedFunctor : ExtensionOrder E ⥤ Cat.{v, u} where
  obj a := Cat.of (FiberObj C a.val)
  map h := (C.regradeFunctor (leOfHom h)).toCatHom
  map_id a := by ext : 1; exact C.regradeFunctor_refl a.val
  map_comp f g := by ext : 1; exact (C.regradeFunctor_comp (leOfHom f) (leOfHom g)).symm

/-! ### Regrading as tensoring with the regraded unit identity -/

/-- Every regrading `f_a^b` equals `f ⊗_{a, c} (id_I)_0^c` for any witness `c` of `a ⊕ c = b`. -/
theorem regrade_eq_tensor_idUnit {a b c : E} {X Y : C.Obj} (f : C.Hom a X Y)
    (hab : E.extLE a b) (hc : E.add? a c = some b) :
    HEq (C.regrade hab f)
      (C.tensorHom ((E.orth_iff a c).mpr ⟨b, hc⟩) f
        (C.regrade (E.zero_extLE c) (C.idZero C.tensorUnit))) := by
  let hac : E.Orth a c := (E.orth_iff a c).mpr ⟨b, hc⟩
  have h1 : C.tensorHom hac f (C.regrade (E.zero_extLE c) (C.idZero C.tensorUnit)) =
      C.regrade (E.add_extLE_add (E.extLE_refl a) (E.zero_extLE c))
        (C.tensorHom (E.orth_zero a) f (C.idZero C.tensorUnit)) := by
    conv_lhs => rw [← C.regrade_refl f]
    exact (C.regrade_tensorHom (E.orth_zero a) hac (E.extLE_refl a) (E.zero_extLE c)
      f (C.idZero C.tensorUnit)).symm
  have h2 : HEq (C.regrade (E.add_extLE_add (E.extLE_refl a) (E.zero_extLE c))
        (C.tensorHom (E.orth_zero a) f (C.idZero C.tensorUnit))) (C.regrade hab f) :=
    C.regrade_heq (E.add_zero_eq a) (E.add_eq_of_add?_eq_some hc)
      (C.tensor_unit X) (C.tensor_unit Y) _ hab (C.tensorHom_unit_right f)
  exact ((heq_of_eq h1).trans h2).symm

/-- Typed-equality form of `regrade_eq_tensor_idUnit` via grade and unit-object casts. -/
theorem regrade_eq_cast_tensor_idUnit {a b c : E} {X Y : C.Obj} (f : C.Hom a X Y)
    (hab : E.extLE a b) (hc : E.add? a c = some b) :
    C.regrade hab f =
      (C.fiberCat b).comp (C.eqToHomGrade b (C.tensor_unit X).symm)
        ((C.fiberCat b).comp
          (C.castGrade (E.add_eq_of_add?_eq_some hc)
            (C.tensorHom ((E.orth_iff a c).mpr ⟨b, hc⟩) f
              (C.regrade (E.zero_extLE c) (C.idZero C.tensorUnit))))
          (C.eqToHomGrade b (C.tensor_unit Y))) :=
  ((C.hom_heq_iff (E.add_eq_of_add?_eq_some hc) (C.tensor_unit X) (C.tensor_unit Y)
    _ (C.regrade hab f)).mp (C.regrade_eq_tensor_idUnit f hab hc).symm).symm

/-- Over a separation algebra `E`, the witness `c` of `a ≤ b` realizing
`f_a^b = f ⊗ (id_I)_0^c` is unique. -/
theorem regrade_witness_unique (hE : IsSeparationAlgebra E) {a b : E} (hab : E.extLE a b)
    {X Y : C.Obj} (f : C.Hom a X Y) :
    ∃! c : E, ∃ hc : E.add? a c = some b,
      HEq (C.regrade hab f)
        (C.tensorHom ((E.orth_iff a c).mpr ⟨b, hc⟩) f
          (C.regrade (E.zero_extLE c) (C.idZero C.tensorUnit))) := by
  rcases hab with ⟨c, hc⟩
  exact ⟨c, ⟨hc, C.regrade_eq_tensor_idUnit f ⟨c, hc⟩ hc⟩,
    fun _ ⟨hc', _⟩ ↦ extWitness_unique hE hc' hc⟩

end GradedMonCat

/-- Over an effect algebra `ea`, regrading `(-)_a^1` to the top grade `1 := ea.top` is given by
tensoring with `(id_I)_0^{a^⊥}`. -/
theorem EffectAlgebra.regrade_to_top_eq {E : PartialCommMonoid.{w}} (ea : EffectAlgebra E)
    (C : GradedMonCat.{w, v, u} E) {a : E} {X Y : C.Obj} (f : C.Hom a X Y) :
    HEq (C.regrade (ea.le_top a) f)
      (C.tensorHom ((E.orth_iff a (ea.compl a)).mpr ⟨ea.top, ea.add?_compl a⟩) f
        (C.regrade (E.zero_extLE (ea.compl a)) (C.idZero C.tensorUnit))) :=
  C.regrade_eq_tensor_idUnit f (ea.le_top a) (ea.add?_compl a)

/-! ### Idempotent fibers, zero fiber, and premonoidal fibers -/

namespace GradedMonCat

variable {E : PartialCommMonoid.{w}} (C : GradedMonCat.{w, v, u} E)

/-- For any idempotent grade `e : E` (`e ⊕ e = some e`), the fiber category `C_e` is a strict
monoidal category with monoidal product `⊗_{e, e}` and unit `I`. -/
def strictMonCatOfIdempotent (e : E) (he : E.add? e e = some e) : StrictMonCat.{v, u} :=
  let hee : E.Orth e e := (E.orth_iff e e).mpr ⟨e, he⟩
  let hsum : E.add hee = e := E.add_eq_of_add?_eq_some he
  { Obj := C.Obj
    str := C.fiberCat e
    tensorObj := C.tensorObj
    tensorUnit := C.tensorUnit
    tensor_assoc := C.tensor_assoc
    unit_tensor := C.unit_tensor
    tensor_unit := C.tensor_unit
    tensorHom := fun f g ↦ C.castGrade hsum (C.tensorHom hee f g)
    tensorHom_id_id := fun X Y ↦ by
      rw [C.id_eq_regrade_idZero e X, C.id_eq_regrade_idZero e Y,
        C.id_eq_regrade_idZero e (C.tensorObj X Y),
        ← C.regrade_tensorHom (E.orth_zero E.zero) hee (E.zero_extLE e) (E.zero_extLE e)]
      exact (C.hom_heq_iff_castGrade hsum _ _).mp
        (C.regrade_heq (E.add_zero_eq E.zero) hsum rfl rfl _ (E.zero_extLE e)
          (C.tensorHom_idZero X Y))
    tensorHom_comp := fun f₁ g₁ f₂ g₂ ↦ by rw [C.tensorHom_comp, C.castGrade_comp]
    tensorHom_unit_right := fun f ↦ by
      rw [C.id_eq_regrade_idZero e C.tensorUnit]
      exact (C.castGrade_heq hsum _).trans
        ((C.regrade_eq_tensor_idUnit f (E.extLE_refl e) he).symm.trans
          (heq_of_eq (C.regrade_refl f)))
    tensorHom_unit_left := fun {X Y} f ↦ by
      rw [C.id_eq_regrade_idZero e C.tensorUnit]
      have h1 : C.tensorHom hee (C.regrade (E.zero_extLE e) (C.idZero C.tensorUnit)) f =
          C.regrade (E.add_extLE_add (E.zero_extLE e) (E.extLE_refl e))
            (C.tensorHom (E.zero_orth e) (C.idZero C.tensorUnit) f) := by
        conv_lhs => rw [← C.regrade_refl f]
        exact (C.regrade_tensorHom (E.zero_orth e) hee (E.zero_extLE e) (E.extLE_refl e)
          (C.idZero C.tensorUnit) f).symm
      rw [h1]
      exact (C.castGrade_heq hsum _).trans
        ((C.regrade_heq (E.zero_add_eq e) hsum (C.unit_tensor X) (C.unit_tensor Y)
          _ (E.extLE_refl e) (C.tensorHom_unit_left f)).trans (heq_of_eq (C.regrade_refl f)))
    tensorHom_assoc := fun f g h ↦ by
      have hab_c : E.Orth (E.add hee) e := hsum.symm ▸ hee
      have ha_bc : E.Orth e (E.add hee) := hsum.symm ▸ hee
      exact (C.castGrade_tensorHom_castGrade_left hsum hab_c hee hsum _ h).trans
        ((C.tensorHom_assoc' hee hee hab_c ha_bc f g h).trans
          (C.castGrade_tensorHom_castGrade_right hsum ha_bc hee hsum f _).symm) }

/-- The grade-`0` fiber `C_0` of any `E`-graded monoidal category is a strict monoidal category. -/
def zeroStrictMonCat : StrictMonCat.{v, u} :=
  C.strictMonCatOfIdempotent E.zero (E.add?_zero E.zero)

/-- Canonical `Mathlib.CategoryTheory.MonoidalCategory` structure on the grade-`0` fiber `C_0`. -/
@[instance_reducible]
def zeroMonoidalCategory : @MonoidalCategory C.Obj (C.fiberCat E.zero) :=
  C.zeroStrictMonCat.toMonoidalCategory

@[simp]
theorem zeroStrictMonCat_tensorHom {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom E.zero X₁ Y₁) (g : C.Hom E.zero X₂ Y₂) :
    C.zeroStrictMonCat.tensorHom f g =
      C.castGrade (E.add_zero_eq E.zero) (C.tensorHom (E.orth_zero E.zero) f g) := rfl

/-- Every fiber `C_a` of an `E`-graded monoidal category `C` carries a strict premonoidal
structure with left whiskering `(A ⋉ f) := id_A ⊗_{0, a} f` and right whiskering
`(f ⋊ A) := f ⊗_{a, 0} id_A`. -/
def fiberStrictPremonCat (a : E) : StrictPremonCat.{v, u} where
  Obj := C.Obj
  str := C.fiberCat a
  tensorObj := C.tensorObj
  tensorUnit := C.tensorUnit
  tensor_assoc := C.tensor_assoc
  unit_tensor := C.unit_tensor
  tensor_unit := C.tensor_unit
  whiskerLeft A {_ _} f :=
    C.castGrade (E.zero_add_eq a) (C.tensorHom (E.zero_orth a) (C.idZero A) f)
  whiskerLeft_id A X := by
    rw [C.id_eq_regrade_idZero a X, C.id_eq_regrade_idZero a (C.tensorObj A X)]
    have h1 : C.tensorHom (E.zero_orth a) (C.idZero A)
        (C.regrade (E.zero_extLE a) (C.idZero X)) =
      C.regrade (E.add_extLE_add (E.extLE_refl E.zero) (E.zero_extLE a))
        (C.tensorHom (E.orth_zero E.zero) (C.idZero A) (C.idZero X)) := by
      conv_lhs => rw [← C.regrade_refl (C.idZero A)]
      exact (C.regrade_tensorHom (E.orth_zero E.zero) (E.zero_orth a)
        (E.extLE_refl E.zero) (E.zero_extLE a) (C.idZero A) (C.idZero X)).symm
    rw [h1]
    exact (C.hom_heq_iff_castGrade (E.zero_add_eq a) _ _).mp
      (C.regrade_heq (E.add_zero_eq E.zero) (E.zero_add_eq a) rfl rfl
        _ (E.zero_extLE a) (C.tensorHom_idZero A X))
  whiskerLeft_comp A {_ _ _} f g := by
    conv_lhs => rw [← (C.fiberCat E.zero).id_comp (C.idZero A)]
    rw [C.tensorHom_comp, C.castGrade_comp]
  whiskerRight {_ _} f A :=
    C.castGrade (E.add_zero_eq a) (C.tensorHom (E.orth_zero a) f (C.idZero A))
  id_whiskerRight X A := by
    rw [C.id_eq_regrade_idZero a X, C.id_eq_regrade_idZero a (C.tensorObj X A)]
    have h1 : C.tensorHom (E.orth_zero a)
        (C.regrade (E.zero_extLE a) (C.idZero X)) (C.idZero A) =
      C.regrade (E.add_extLE_add (E.zero_extLE a) (E.extLE_refl E.zero))
        (C.tensorHom (E.orth_zero E.zero) (C.idZero X) (C.idZero A)) := by
      conv_lhs => rw [← C.regrade_refl (C.idZero A)]
      exact (C.regrade_tensorHom (E.orth_zero E.zero) (E.orth_zero a)
        (E.zero_extLE a) (E.extLE_refl E.zero) (C.idZero X) (C.idZero A)).symm
    rw [h1]
    exact (C.hom_heq_iff_castGrade (E.add_zero_eq a) _ _).mp
      (C.regrade_heq (E.add_zero_eq E.zero) (E.add_zero_eq a) rfl rfl
        _ (E.zero_extLE a) (C.tensorHom_idZero X A))
  comp_whiskerRight {_ _ _} f g A := by
    conv_lhs => rw [← (C.fiberCat E.zero).id_comp (C.idZero A)]
    rw [C.tensorHom_comp, C.castGrade_comp]
  whiskerLeft_whiskerRight A {_ _} f B := by
    have hab_c : E.Orth (E.add (E.zero_orth a)) E.zero := E.orth_zero _
    have ha_bc : E.Orth E.zero (E.add (E.orth_zero a)) := E.zero_orth _
    exact (C.castGrade_tensorHom_castGrade_left (E.zero_add_eq a) hab_c (E.orth_zero a)
      (E.add_zero_eq a) _ (C.idZero B)).trans
      ((C.tensorHom_assoc' (E.zero_orth a) (E.orth_zero a) hab_c ha_bc
        (C.idZero A) f (C.idZero B)).trans
        (C.castGrade_tensorHom_castGrade_right (E.add_zero_eq a) ha_bc (E.zero_orth a)
          (E.zero_add_eq a) (C.idZero A) _).symm)
  tensor_whiskerLeft A B {_ _} f := by
    have hab : E.Orth E.zero E.zero := E.orth_zero E.zero
    have hab_c : E.Orth (E.add hab) a := (E.add_zero_eq E.zero).symm ▸ E.zero_orth a
    have ha_bc : E.Orth E.zero (E.add (E.zero_orth a)) := E.zero_orth _
    have hL : HEq (C.castGrade (E.zero_add_eq a)
        (C.tensorHom (E.zero_orth a) (C.idZero (C.tensorObj A B)) f))
        (C.tensorHom hab_c (C.tensorHom hab (C.idZero A) (C.idZero B)) f) :=
      (C.castGrade_heq (E.zero_add_eq a) _).trans
        (C.tensorHom_heq (E.add_zero_eq E.zero).symm rfl rfl rfl rfl rfl (E.zero_orth a) hab_c
          (C.tensorHom_idZero A B).symm HEq.rfl)
    exact hL.trans
      ((C.tensorHom_assoc' hab (E.zero_orth a) hab_c ha_bc (C.idZero A) (C.idZero B) f).trans
        (C.castGrade_tensorHom_castGrade_right (E.zero_add_eq a) ha_bc (E.zero_orth a)
          (E.zero_add_eq a) (C.idZero A) _).symm)
  whiskerRight_tensor {_ _} f A B := by
    have hbc : E.Orth E.zero E.zero := E.orth_zero E.zero
    have hab_c : E.Orth (E.add (E.orth_zero a)) E.zero := E.orth_zero _
    have ha_bc : E.Orth a (E.add hbc) := (E.add_zero_eq E.zero).symm ▸ E.orth_zero a
    have hL : HEq (C.castGrade (E.add_zero_eq a)
        (C.tensorHom (E.orth_zero a) f (C.idZero (C.tensorObj A B))))
        (C.tensorHom ha_bc f (C.tensorHom hbc (C.idZero A) (C.idZero B))) :=
      (C.castGrade_heq (E.add_zero_eq a) _).trans
        (C.tensorHom_heq rfl (E.add_zero_eq E.zero).symm rfl rfl rfl rfl (E.orth_zero a) ha_bc
          HEq.rfl (C.tensorHom_idZero A B).symm)
    exact hL.trans
      ((C.tensorHom_assoc' (E.orth_zero a) hbc hab_c ha_bc f (C.idZero A) (C.idZero B)).symm.trans
        (C.castGrade_tensorHom_castGrade_left (E.add_zero_eq a) hab_c (E.orth_zero a)
          (E.add_zero_eq a) _ (C.idZero B)).symm)
  unit_whiskerLeft f := (C.castGrade_heq (E.zero_add_eq a) _).trans (C.tensorHom_unit_left f)
  whiskerRight_unit f := (C.castGrade_heq (E.add_zero_eq a) _).trans (C.tensorHom_unit_right f)

@[simp]
theorem fiberStrictPremonCat_whiskerLeft (a : E) (A : C.Obj) {X Y : C.Obj} (f : C.Hom a X Y) :
    (C.fiberStrictPremonCat a).whiskerLeft A f =
      C.castGrade (E.zero_add_eq a) (C.tensorHom (E.zero_orth a) (C.idZero A) f) := rfl

@[simp]
theorem fiberStrictPremonCat_whiskerRight (a : E) {X Y : C.Obj} (f : C.Hom a X Y) (A : C.Obj) :
    (C.fiberStrictPremonCat a).whiskerRight f A =
      C.castGrade (E.add_zero_eq a) (C.tensorHom (E.orth_zero a) f (C.idZero A)) := rfl

/-- Constant `E`-graded monoidal category induced by a strict monoidal category `V`, in which
every grade fiber is `V`, regradings are identities, and `⊗_{a, b}` is `V.tensorHom` whenever
`a ⊥ b`. -/
def ofStrictMonCat (E : PartialCommMonoid.{w}) (V : StrictMonCat.{v, u}) :
    GradedMonCat.{w, v, u} E where
  Obj := V.Obj
  tensorObj := V.tensorObj
  tensorUnit := V.tensorUnit
  tensor_assoc := V.tensor_assoc
  unit_tensor := V.unit_tensor
  tensor_unit := V.tensor_unit
  fiberCat _ := V.str
  regrade := fun {_ _} _ {_ _} f ↦ f
  regrade_id := fun {_ _} _ _ ↦ rfl
  regrade_comp := fun {_ _} _ {_ _ _} _ _ ↦ rfl
  tensorHom := fun {_ _} _ {_ _ _ _} f g ↦ V.tensorHom f g
  regrade_refl := fun {_ _ _} _ ↦ rfl
  regrade_regrade := fun {_ _ _} _ _ {_ _} _ ↦ rfl
  regrade_tensorHom := fun {_ _ _ _} _ _ _ _ {_ _ _ _} _ _ ↦ rfl
  tensorHom_unit_right := fun {_ _ _} f ↦ V.tensorHom_unit_right f
  tensorHom_unit_left := fun {_ _ _} f ↦ V.tensorHom_unit_left f
  tensorHom_assoc := fun {_ _ _} _ _ {_ _ _ _ _ _} f g h ↦ V.tensorHom_assoc f g h
  tensorHom_idZero X Y := heq_of_eq (V.tensorHom_id_id X Y)
  tensorHom_comp := fun {_ _} _ {_ _ _ _ _ _} f h g k ↦ V.tensorHom_comp f h g k

end GradedMonCat

/-! ### Concrete resource-graded monoidal product characterizations -/

/-- In `powersetPCM D`, two subset grades are orthogonal if and only if their intersection is
empty (`S ∩ T = ∅`). -/
theorem powersetPCM_orth_iff_inter_eq_empty (D : Type w) (S T : Set D) :
    (powersetPCM D).Orth S T ↔ S ∩ T = ∅ :=
  (powersetPCM_orth_iff D S T).trans Set.disjoint_iff_inter_eq_empty

/-- In `powersetPCM D`, the partial sum of disjoint subset grades `S` and `T` is `S ∪ T`. -/
@[simp]
theorem powersetPCM_add_eq (D : Type w) {S T : Set D} (h : (powersetPCM D).Orth S T) :
    (powersetPCM D).add h = (S ∪ T : Set D) :=
  PartialCommMonoid.add_eq_of_add?_eq_some
    (powersetPCM_add?_eq_some D ((powersetPCM_orth_iff D S T).mp h))

/-- Graded monoidal product in a `powersetPCM D`-graded monoidal category for disjoint device
sets `S` and `T`, landing at grade `S ∪ T`. -/
noncomputable def GradedMonCat.powersetTensorHom {D : Type w}
    (C : GradedMonCat.{w, v, u} (powersetPCM D)) {S T : Set D} (h : Disjoint S T)
    {X Y X' Y' : C.Obj} (f : C.Hom S X Y) (g : C.Hom T X' Y') :
    C.Hom (S ∪ T : Set D) (C.tensorObj X X') (C.tensorObj Y Y') :=
  let hOrth : (powersetPCM D).Orth S T := (powersetPCM_orth_iff D S T).mpr h
  C.castGrade (powersetPCM_add_eq D hOrth) (C.tensorHom hOrth f g)

/-- Orthogonality in the read-write PCM `rwPCM L` holds if and only if the two `(R, W)` pairs are
race-free (`Disjoint W₁ (R₂ ∪ W₂)` and `Disjoint W₂ (R₁ ∪ W₁)`). -/
@[simp]
theorem rwPCM_orth_iff (L : Type w) (x y : Set L × Set L) :
    (rwPCM L).Orth x y ↔ Disjoint x.2 (y.1 ∪ y.2) ∧ Disjoint y.2 (x.1 ∪ x.2) := by
  classical
  refine (PartialCommMonoid.orth_iff (E := rwPCM L) x y).trans ?_
  change (∃ c : Set L × Set L,
    @ite _ (Disjoint x.2 (y.1 ∪ y.2) ∧ Disjoint y.2 (x.1 ∪ x.2)) (Classical.propDecidable _)
      (some (x.1 ∪ y.1, x.2 ∪ y.2)) none = some c) ↔ _
  split_ifs with h
  · exact iff_of_true ⟨(x.1 ∪ y.1, x.2 ∪ y.2), rfl⟩ h
  · exact iff_of_false (fun ⟨_, hc⟩ ↦ by cases hc) h

/-- Set-intersection form of race-freedom in `rwPCM L`: `W₁ ∩ (R₂ ∪ W₂) = ∅` and
`W₂ ∩ (R₁ ∪ W₁) = ∅`. -/
theorem rwPCM_orth_iff_inter_eq_empty (L : Type w) (x y : Set L × Set L) :
    (rwPCM L).Orth x y ↔ x.2 ∩ (y.1 ∪ y.2) = ∅ ∧ y.2 ∩ (x.1 ∪ x.2) = ∅ := by
  rw [rwPCM_orth_iff, Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty]

/-- In `rwPCM L`, the sum of orthogonal grades `(R₁, W₁)` and `(R₂, W₂)` is
`(R₁ ∪ R₂, W₁ ∪ W₂)`. -/
@[simp]
theorem rwPCM_add_eq (L : Type w) {x y : Set L × Set L} (h : (rwPCM L).Orth x y) :
    (rwPCM L).add h = ((x.1 ∪ y.1, x.2 ∪ y.2) : Set L × Set L) := by
  classical
  apply PartialCommMonoid.add_eq_of_add?_eq_some
  have hd : Disjoint x.2 (y.1 ∪ y.2) ∧ Disjoint y.2 (x.1 ∪ x.2) := (rwPCM_orth_iff L x y).mp h
  change @ite _ (Disjoint x.2 (y.1 ∪ y.2) ∧ Disjoint y.2 (x.1 ∪ x.2)) (Classical.propDecidable _)
    (some (x.1 ∪ y.1, x.2 ∪ y.2)) none = some (x.1 ∪ y.1, x.2 ∪ y.2)
  exact ite_eq_left hd

/-- Read-only grades `(R₁, ∅)` and `(R₂, ∅)` in `rwPCM L` are always orthogonal, even when
`R₁` and `R₂` overlap. -/
theorem rwPCM_read_read_orth (L : Type w) (R₁ R₂ : Set L) :
    (rwPCM L).Orth ((R₁, (∅ : Set L)) : Set L × Set L) ((R₂, (∅ : Set L)) : Set L × Set L) := by
  rw [rwPCM_orth_iff]; exact ⟨Set.empty_disjoint _, Set.empty_disjoint _⟩

/-- Write-read overlap on any nonempty location set `W` is not orthogonal in `rwPCM L`. -/
theorem rwPCM_write_read_not_orth {L : Type w} {W : Set L} (hW : W.Nonempty) :
    ¬ (rwPCM L).Orth (((∅ : Set L), W) : Set L × Set L) ((W, (∅ : Set L)) : Set L × Set L) := by
  rw [rwPCM_orth_iff]
  rintro ⟨h1, _⟩; rcases hW with ⟨x, hx⟩
  exact Set.disjoint_left.mp h1 hx (Or.inl hx)

/-- Parallel composition of race-free morphisms in an `rwPCM L`-graded monoidal category. -/
noncomputable def GradedMonCat.rwTensorHom {L : Type w} (C : GradedMonCat.{w, v, u} (rwPCM L))
    {x y : Set L × Set L} (h : Disjoint x.2 (y.1 ∪ y.2) ∧ Disjoint y.2 (x.1 ∪ x.2))
    {X Y X' Y' : C.Obj} (f : C.Hom x X Y) (g : C.Hom y X' Y') :
    C.Hom ((x.1 ∪ y.1, x.2 ∪ y.2) : Set L × Set L) (C.tensorObj X X') (C.tensorObj Y Y') :=
  let hOrth : (rwPCM L).Orth x y := (rwPCM_orth_iff L x y).mpr h
  C.castGrade (rwPCM_add_eq L hOrth) (C.tensorHom hOrth f g)

/-- In `intervalPCM r hr`, two grades `x, y ∈ [0, r]` are orthogonal if and only if
`x + y ≤ r`. -/
@[simp]
theorem intervalPCM_orth_iff (r : ℝ) (hr : 0 ≤ r) (x y : Set.Icc (0 : ℝ) r) :
    (intervalPCM r hr).Orth x y ↔ x.1 + y.1 ≤ r := by
  classical
  refine (PartialCommMonoid.orth_iff (E := intervalPCM r hr) x y).trans ?_
  rw [intervalPCM_add?_def]
  split_ifs with h
  · exact iff_of_true ⟨⟨x.1 + y.1, add_nonneg x.2.1 y.2.1, h⟩, rfl⟩ h
  · exact iff_of_false (fun ⟨_, hc⟩ ↦ by cases hc) h

/-- In `intervalPCM r hr`, the sum of orthogonal grades `x` and `y` has underlying real value
`x + y`. -/
@[simp]
theorem intervalPCM_add_val (r : ℝ) (hr : 0 ≤ r) {x y : Set.Icc (0 : ℝ) r}
    (h : (intervalPCM r hr).Orth x y) :
    ((intervalPCM r hr).add h).1 = x.1 + y.1 := by
  classical
  have hle : x.1 + y.1 ≤ r := (intervalPCM_orth_iff r hr x y).mp h
  have hadd : (intervalPCM r hr).add? x y = some ⟨x.1 + y.1, add_nonneg x.2.1 y.2.1, hle⟩ := by
    rw [intervalPCM_add?_def]; split_ifs; rfl
  exact congrArg Subtype.val (PartialCommMonoid.add_eq_of_add?_eq_some hadd)

/-- Resource-bounded monoidal product in an `intervalPCM r hr`-graded monoidal category when
`x + y ≤ r`. -/
noncomputable def GradedMonCat.intervalTensorHom {r : ℝ} {hr : 0 ≤ r}
    (C : GradedMonCat.{0, v, u} (intervalPCM r hr))
    {x y : Set.Icc (0 : ℝ) r} (h : x.1 + y.1 ≤ r) {X Y X' Y' : C.Obj}
    (f : C.Hom x X Y) (g : C.Hom y X' Y') :
    C.Hom (⟨x.1 + y.1, add_nonneg x.2.1 y.2.1, h⟩ : Set.Icc (0 : ℝ) r)
      (C.tensorObj X X') (C.tensorObj Y Y') :=
  let hOrth : (intervalPCM r hr).Orth x y := (intervalPCM_orth_iff r hr x y).mpr h
  C.castGrade (Subtype.ext (intervalPCM_add_val r hr hOrth)) (C.tensorHom hOrth f g)

/-- Orthogonality in a product PCM `prodPCM A` holds pointwise across all coordinates. -/
@[simp]
theorem prodPCM_orth_iff {I : Type v} {A : I → PartialCommMonoid.{w}} (a b : prodPCM A) :
    (prodPCM A).Orth a b ↔ ∀ i : I, (A i).Orth (a i) (b i) := by
  classical
  refine (PartialCommMonoid.orth_iff (E := prodPCM A) a b).trans ?_
  change (∃ c : ∀ i : I, A i,
    @dite _ (∀ i : I, (A i).Orth (a i) (b i)) (Classical.propDecidable _)
      (fun h ↦ some fun i ↦ (A i).add (h i)) (fun _ ↦ none) = some c) ↔ _
  split_ifs with h
  · exact iff_of_true ⟨fun i ↦ (A i).add (h i), rfl⟩ h
  · exact iff_of_false (fun ⟨_, hc⟩ ↦ by cases hc) h

/-- Addition in `prodPCM A` is computed pointwise. -/
@[simp]
theorem prodPCM_add_apply {I : Type v} {A : I → PartialCommMonoid.{w}} {a b : prodPCM A}
    (h : (prodPCM A).Orth a b) (i : I) :
    (prodPCM A).add h i = (A i).add ((prodPCM_orth_iff a b).mp h i) := by
  classical
  have hall : ∀ j : I, (A j).Orth (a j) (b j) := (prodPCM_orth_iff a b).mp h
  have hadd : (prodPCM A).add? a b = some (fun j ↦ (A j).add (hall j)) := by
    change @dite _ (∀ j : I, (A j).Orth (a j) (b j)) (Classical.propDecidable _)
      (fun hp ↦ some fun j ↦ (A j).add (hp j)) (fun _ ↦ none) = _
    split_ifs; rfl
  exact congrFun (PartialCommMonoid.add_eq_of_add?_eq_some hadd) i

/-- In `deviceQuantPCM b hb`, two quantitative device profiles `f` and `g` are orthogonal if and
only if `f(d) + g(d) ≤ b(d)` for every device `d : D`. -/
@[simp]
theorem deviceQuantPCM_orth_iff {D : Type w} (b : D → ℝ) (hb : ∀ d, 0 ≤ b d)
    (f g : deviceQuantPCM b hb) :
    (deviceQuantPCM b hb).Orth f g ↔ ∀ d : D, (f d).1 + (g d).1 ≤ b d :=
  (prodPCM_orth_iff (A := fun d ↦ intervalPCM (b d) (hb d)) f g).trans
    (forall_congr' fun d ↦ intervalPCM_orth_iff (b d) (hb d) (f d) (g d))

/-- Pointwise sum formula for orthogonal profiles in `deviceQuantPCM b hb`. -/
@[simp]
theorem deviceQuantPCM_add_val {D : Type w} (b : D → ℝ) (hb : ∀ d, 0 ≤ b d)
    {f g : deviceQuantPCM b hb} (h : (deviceQuantPCM b hb).Orth f g) (d : D) :
    ((deviceQuantPCM b hb).add h d).1 = (f d).1 + (g d).1 := by
  have hp := prodPCM_add_apply (A := fun d' ↦ intervalPCM (b d') (hb d')) h d
  exact (congrArg Subtype.val hp).trans (intervalPCM_add_val (b d) (hb d) _)

/-- Graded monoidal product in a `deviceQuantPCM b hb`-graded monoidal category when the
pointwise sum stays within the bound `b` on every device `d`. -/
noncomputable def GradedMonCat.deviceQuantTensorHom {D : Type w} {b : D → ℝ}
    {hb : ∀ d, 0 ≤ b d} (C : GradedMonCat.{w, v, u} (deviceQuantPCM b hb))
    {f g : deviceQuantPCM b hb} (h : ∀ d : D, (f d).1 + (g d).1 ≤ b d)
    {X Y X' Y' : C.Obj} (u : C.Hom f X Y) (v : C.Hom g X' Y') :
    C.Hom (fun d ↦ (⟨(f d).1 + (g d).1, add_nonneg (f d).2.1 (g d).2.1, h d⟩ :
      Set.Icc (0 : ℝ) (b d))) (C.tensorObj X X') (C.tensorObj Y Y') :=
  let hOrth : (deviceQuantPCM b hb).Orth f g := (deviceQuantPCM_orth_iff b hb f g).mpr h
  have hgrade : (deviceQuantPCM b hb).add hOrth =
      (fun d ↦ (⟨(f d).1 + (g d).1, add_nonneg (f d).2.1 (g d).2.1, h d⟩ :
        Set.Icc (0 : ℝ) (b d))) :=
    funext fun d ↦ Subtype.ext (deviceQuantPCM_add_val b hb hOrth d)
  C.castGrade hgrade (C.tensorHom hOrth u v)

/-- Every pair of grades in the total PCM `natMaxPCM` (`(ℕ, max, 0)`) is orthogonal. -/
@[simp]
theorem natMaxPCM_orth (m n : ℕ) : natMaxPCM.Orth m n :=
  (natMaxPCM.orth_iff m n).mpr ⟨(max m n : ℕ), rfl⟩

/-- Addition in `natMaxPCM` is `max m n`. -/
@[simp]
theorem natMaxPCM_add_eq (m n : ℕ) : natMaxPCM.add (natMaxPCM_orth m n) = (max m n : ℕ) :=
  PartialCommMonoid.add_eq_of_add?_eq_some (natMaxPCM_add? m n)

/-- Total graded monoidal product in a `natMaxPCM`-graded monoidal category, having grade
`max m n`. -/
def GradedMonCat.natMaxTensorHom (C : GradedMonCat.{0, v, u} natMaxPCM)
    {m n : ℕ} {X Y X' Y' : C.Obj} (f : C.Hom m X Y) (g : C.Hom n X' Y') :
    C.Hom (max m n : ℕ) (C.tensorObj X X') (C.tensorObj Y Y') :=
  C.castGrade (natMaxPCM_add_eq m n) (C.tensorHom (natMaxPCM_orth m n) f g)

/-- Every pair of elements in `addCommMonoidPCM M` is orthogonal. -/
@[simp]
theorem addCommMonoidPCM_orth (M : Type w) [AddCommMonoid M] (a b : M) :
    (addCommMonoidPCM M).Orth a b :=
  ((addCommMonoidPCM M).orth_iff a b).mpr ⟨(a + b : M), rfl⟩

/-- Addition in `addCommMonoidPCM M` coincides with `a + b`. -/
@[simp]
theorem addCommMonoidPCM_add_eq (M : Type w) [AddCommMonoid M] (a b : M) :
    (addCommMonoidPCM M).add (addCommMonoidPCM_orth M a b) = (a + b : M) :=
  PartialCommMonoid.add_eq_of_add?_eq_some (addCommMonoidPCM_add? M a b)

/-- Every pair of grades in `natPlusPCM` (`(ℕ, +, 0)`) is orthogonal. -/
@[simp]
theorem natPlusPCM_orth (m n : ℕ) : natPlusPCM.Orth m n := addCommMonoidPCM_orth ℕ m n

/-- Addition in `natPlusPCM` is `m + n`. -/
@[simp]
theorem natPlusPCM_add_eq (m n : ℕ) : natPlusPCM.add (natPlusPCM_orth m n) = (m + n : ℕ) :=
  addCommMonoidPCM_add_eq ℕ m n

/-- Total graded monoidal product in a `natPlusPCM`-graded monoidal category, having grade
`m + n`. -/
def GradedMonCat.natPlusTensorHom (C : GradedMonCat.{0, v, u} natPlusPCM)
    {m n : ℕ} {X Y X' Y' : C.Obj} (f : C.Hom m X Y) (g : C.Hom n X' Y') :
    C.Hom (m + n : ℕ) (C.tensorObj X X') (C.tensorObj Y Y') :=
  C.castGrade (natPlusPCM_add_eq m n) (C.tensorHom (natPlusPCM_orth m n) f g)

/-- Every pair of elements in `joinSemilatticePCM S` is orthogonal. -/
@[simp]
theorem joinSemilatticePCM_orth (S : Type w) [SemilatticeSup S] [OrderBot S] (a b : S) :
    (joinSemilatticePCM S).Orth a b :=
  ((joinSemilatticePCM S).orth_iff a b).mpr ⟨(a ⊔ b : S), rfl⟩

/-- Addition in `joinSemilatticePCM S` is the join `a ⊔ b`. -/
@[simp]
theorem joinSemilatticePCM_add_eq (S : Type w) [SemilatticeSup S] [OrderBot S] (a b : S) :
    (joinSemilatticePCM S).add (joinSemilatticePCM_orth S a b) = (a ⊔ b : S) :=
  PartialCommMonoid.add_eq_of_add?_eq_some (joinSemilatticePCM_add? S a b)

/-- Total graded monoidal product in a `joinSemilatticePCM S`-graded monoidal category, having
grade `ℓ₁ ⊔ ℓ₂`. -/
def GradedMonCat.joinSemilatticeTensorHom {S : Type w} [SemilatticeSup S] [OrderBot S]
    (C : GradedMonCat.{w, v, u} (joinSemilatticePCM S))
    {ℓ₁ ℓ₂ : S} {X Y X' Y' : C.Obj} (f : C.Hom ℓ₁ X Y) (g : C.Hom ℓ₂ X' Y') :
    C.Hom (ℓ₁ ⊔ ℓ₂ : S) (C.tensorObj X X') (C.tensorObj Y Y') :=
  C.castGrade (joinSemilatticePCM_add_eq S ℓ₁ ℓ₂)
    (C.tensorHom (joinSemilatticePCM_orth S ℓ₁ ℓ₂) f g)

end Papers.arxiv_2603_16375

end

public section

namespace Papers.arxiv_2603_16375

/-! ### Non-degenerate concrete instantiation of `GradedMonCat` -/

@[instance_reducible]
private def natSubsetFiberCat (S : Set Bool) : CategoryTheory.Category.{0} ℕ where
  Hom _ _ := { k : ℕ // k = 0 ∨ S.Nonempty }
  id _ := ⟨0, Or.inl rfl⟩
  comp f g := ⟨f.1 + g.1, by
    rcases f.2 with hf | hS
    · rcases g.2 with hg | hS
      · exact Or.inl (by omega)
      · exact Or.inr hS
    · exact Or.inr hS⟩
  id_comp f := Subtype.ext (Nat.zero_add f.1)
  comp_id f := Subtype.ext (Nat.add_zero f.1)
  assoc f g h := Subtype.ext (Nat.add_assoc f.1 g.1 h.1)

private lemma natSubset_hom_heq {S T : Set Bool} (hST : S = T)
    {k₁ k₂ : ℕ} {hk₁ : k₁ = 0 ∨ S.Nonempty} {hk₂ : k₂ = 0 ∨ T.Nonempty}
    (hk : k₁ = k₂) :
    HEq (⟨k₁, hk₁⟩ : { k : ℕ // k = 0 ∨ S.Nonempty })
      (⟨k₂, hk₂⟩ : { k : ℕ // k = 0 ∨ T.Nonempty }) := by
  subst hST; subst hk; rfl

/-- Concrete non-constant `powersetPCM Bool`-graded monoidal category on `(ℕ, +, 0)`, in which
grade `∅` carries only zero-cost morphisms while nonempty device subsets carry arbitrary `ℕ`-cost
morphisms, witnessing joint satisfiability of `GradedMonCat` with non-surjective regradings and
partial monoidal products. -/
noncomputable def natSubsetGradedMonCat :
    GradedMonCat.{0, 0, 0} (powersetPCM Bool) where
  Obj := ℕ
  tensorObj := (· + ·)
  tensorUnit := 0
  tensor_assoc := Nat.add_assoc
  unit_tensor := Nat.zero_add
  tensor_unit := Nat.add_zero
  fiberCat := natSubsetFiberCat
  regrade := fun {S T} h {_ _} f ↦
    ⟨f.1, f.2.imp _root_.id fun hS ↦ hS.mono ((powersetPCM_extLE_iff Bool S T).mp h)⟩
  regrade_id := fun {_ _} _ _ ↦ rfl
  regrade_comp := fun {_ _} _ {_ _ _} _ _ ↦ rfl
  tensorHom := fun {S T} hST {_ _ _ _} f g ↦
    ⟨f.1 + g.1, by
      have hu : (powersetPCM Bool).add hST = (S ∪ T : Set Bool) := powersetPCM_add_eq Bool hST
      rcases f.2 with hf | hS
      · rcases g.2 with hg | hT
        · exact Or.inl (by omega)
        · exact Or.inr (hu.symm ▸ hT.mono Set.subset_union_right)
      · exact Or.inr (hu.symm ▸ hS.mono Set.subset_union_left)⟩
  regrade_refl := fun {_ _ _} _ ↦ rfl
  regrade_regrade := fun {_ _ _} _ _ {_ _} _ ↦ rfl
  regrade_tensorHom := fun {_ _ _ _} _ _ _ _ {_ _ _ _} _ _ ↦ rfl
  tensorHom_unit_right := fun {S _ _} f ↦
    natSubset_hom_heq ((powersetPCM Bool).add_zero_eq S) (Nat.add_zero f.1)
  tensorHom_unit_left := fun {S _ _} f ↦
    natSubset_hom_heq ((powersetPCM Bool).zero_add_eq S) (Nat.zero_add f.1)
  tensorHom_assoc := fun {S T U} hST hST_U {_ _ _ _ _ _} f g h ↦
    natSubset_hom_heq ((powersetPCM Bool).add_assoc_eq hST hST_U
      ((powersetPCM Bool).orth_assoc_right hST hST_U)
      ((powersetPCM Bool).orth_assoc_right_sum hST hST_U))
      (Nat.add_assoc f.1 g.1 h.1)
  tensorHom_idZero := fun _ _ ↦
    natSubset_hom_heq ((powersetPCM Bool).add_zero_eq (powersetPCM Bool).zero) rfl
  tensorHom_comp := fun {_ _} _ {_ _ _ _ _ _} f h g k ↦ Subtype.ext (by
    change (f.1 + h.1) + (g.1 + k.1) = (f.1 + g.1) + (h.1 + k.1)
    omega)

/-- Verification that `natSubsetGradedMonCat` has infinitely many distinct objects, a genuinely
non-surjective regrading `∅ ≤ {false}`, defined parallel composition on disjoint device sets
`{false}` and `{true}`, and undefined parallel composition on `{true}` and `{true}`. -/
theorem natSubsetGradedMonCat_nondegenerate :
    (∃ X Y : natSubsetGradedMonCat.Obj, X ≠ Y) ∧
      (∃ u : natSubsetGradedMonCat.Obj,
        ∃ f : natSubsetGradedMonCat.Hom ({false} : Set Bool) u u,
          ∀ g : natSubsetGradedMonCat.Hom (∅ : Set Bool) u u,
            natSubsetGradedMonCat.regrade
              ((powersetPCM Bool).zero_extLE ({false} : Set Bool)) g ≠ f) ∧
      (powersetPCM Bool).Orth ({false} : Set Bool) ({true} : Set Bool) ∧
      ¬ (powersetPCM Bool).Orth ({true} : Set Bool) ({true} : Set Bool) := by
  refine ⟨⟨(0 : ℕ), (1 : ℕ), Nat.zero_ne_one⟩,
    ⟨(0 : ℕ), ⟨1, Or.inr ⟨false, Set.mem_singleton false⟩⟩, fun g h ↦ ?_⟩, ?_, ?_⟩
  · rcases g with ⟨k, hk | hne⟩
    · have hval : k = 1 := congrArg Subtype.val h
      omega
    · exact Set.not_nonempty_empty hne
  · rw [powersetPCM_orth_iff]
    exact Set.disjoint_singleton.mpr (by decide)
  · rw [powersetPCM_orth_iff]
    intro h
    exact Set.disjoint_left.mp h (Set.mem_singleton true) (Set.mem_singleton true)

end Papers.arxiv_2603_16375

end
