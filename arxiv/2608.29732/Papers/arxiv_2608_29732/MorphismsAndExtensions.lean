module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Botur, Ivan Chajda, Helmut Länger,
   "Orthogonal adjointness in posets with $0$", arXiv:2608.29732,
   https://arxiv.org/abs/2608.29732. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.MacNeilleCompletion
public import PaperLib.Order.UpperLower.PosetIdealLattice
public import Papers.arxiv_2608_29732.Basic

import Mathlib.Data.Fintype.Order

/-!
# $\perp$-Morphisms and Extensions of Orthogonally Adjoint Mappings

Formalization of $\perp$-morphisms (single-valued and operator-valued), their relation to
orthogonal adjointness and meet-semilattice homomorphisms, and extension theorems for monotone
orthogonally adjoint pairs to the Dedekind–MacNeille completion `DedekindCut P` (assuming arbitrary
join-meet distributivity) and to the Birkhoff ideal lattice `Order.PosetIdeal P`, proven under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29732.IsOrthMorphism`,
  `Papers.arxiv_2608_29732.IsOpOrthMorphism`,
  `Papers.arxiv_2608_29732.isOpOrthMorphism_of_subset_Iic`,
  `Papers.arxiv_2608_29732.isOrthMorphism_of_le`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_of_bijective_isOrthMorphism`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_of_isOrthMorphism_equiv`,
  `Papers.arxiv_2608_29732.isOrthMorphism_of_map_inf_of_map_bot`.
- `Papers.arxiv_2608_29732.dmExt`,
  `Papers.arxiv_2608_29732.dmExt_principal`,
  `Papers.arxiv_2608_29732.disjoint_principal_dedekindCut_iff`,
  `Papers.arxiv_2608_29732.principal_inf_eq_bot_iff`,
  `Papers.arxiv_2608_29732.iSup_inf_eq_of_sSup_inf_eq`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_dmExt`,
  `Papers.arxiv_2608_29732.exists_orthogonallyAdjointMap_extensions_dedekindCut`.
- `Papers.arxiv_2608_29732.principal_isGLB_iff_biInter`,
  `Papers.arxiv_2608_29732.principal_isGLB_iff_iInf`,
  `Papers.arxiv_2608_29732.idealExt`,
  `Papers.arxiv_2608_29732.idealExt_principal`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_idealExt`,
  `Papers.arxiv_2608_29732.exists_orthogonallyAdjointMap_extensions_posetIdeal`.

## Source correspondence

`Bot_Cha_Lae_Orthogonal_adjointness.tex` (`arXiv:2608.29732`),
lines 573–589, 636–647, and 723–797:

- Lines 575–579: `IsOrthMorphism`, `IsOpOrthMorphism`, `isOpOrthMorphism_singletonOp_iff`.
- Lines 583–589: `isOpOrthMorphism_of_subset_Iic`, `isOrthMorphism_of_le`.
- Lines 636–645: `orthogonallyAdjointMap_of_isOrthMorphism_equiv`,
  `orthogonallyAdjointMap_of_bijective_isOrthMorphism`.
- Line 647: `isOrthMorphism_of_map_inf_of_map_bot`.
- Lines 723–760: `dmExt`, `orthogonallyAdjointMap_dmExt`,
  `exists_orthogonallyAdjointMap_extensions_dedekindCut`.
- Line 762: `principal_isGLB_iff_biInter`, `principal_isGLB_iff_iInf`.
- Lines 764–797: `idealExt`, `orthogonallyAdjointMap_idealExt`,
  `exists_orthogonallyAdjointMap_extensions_posetIdeal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_29732

open Order Set

/-! ### $\perp$-morphisms -/

section OrthMorphisms

/-- A mapping `f : P → Q` between posets with bottom is a `⊥`-morphism if `Disjoint x y`
implies `Disjoint (f x) (f y)` for all `x, y : P`. -/
def IsOrthMorphism {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q]
    (f : P → Q) : Prop :=
  ∀ x y : P, Disjoint x y → Disjoint (f x) (f y)

theorem isOrthMorphism_def {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q]
    [OrderBot Q] (f : P → Q) :
    IsOrthMorphism f ↔ ∀ x y : P, Disjoint x y → Disjoint (f x) (f y) :=
  Iff.rfl

theorem isOrthMorphism_iff {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q]
    [OrderBot Q] (f : P → Q) :
    IsOrthMorphism f ↔ ∀ x y : P, Disjoint x y → Disjoint (f x) (f y) :=
  Iff.rfl

/-- Applying a `⊥`-morphism preserves disjoint pairs. -/
theorem IsOrthMorphism.disjoint {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q]
    [OrderBot Q] {f : P → Q} (hf : IsOrthMorphism f) {x y : P} (h : Disjoint x y) :
    Disjoint (f x) (f y) :=
  hf x y h

/-- Every `⊥`-morphism maps `⊥` to `⊥`. -/
theorem IsOrthMorphism.map_bot {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q]
    [OrderBot Q] {f : P → Q} (hf : IsOrthMorphism f) : f ⊥ = ⊥ :=
  disjoint_self.mp (hf.disjoint disjoint_bot_left)

/-- An operator `f : P → Set Q` between posets with bottom is a `⊥`-morphism if `Disjoint x y`
implies `SetOrth (f x) (f y)` for all `x, y : P`. -/
def IsOpOrthMorphism {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q]
    (f : P → Set Q) : Prop :=
  ∀ x y : P, Disjoint x y → SetOrth (f x) (f y)

theorem isOpOrthMorphism_def {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q]
    [OrderBot Q] (f : P → Set Q) :
    IsOpOrthMorphism f ↔ ∀ x y : P, Disjoint x y → SetOrth (f x) (f y) :=
  Iff.rfl

theorem isOpOrthMorphism_iff {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q]
    [OrderBot Q] (f : P → Set Q) :
    IsOpOrthMorphism f ↔ ∀ x y : P, Disjoint x y → SetOrth (f x) (f y) :=
  Iff.rfl

/-- Applying an operator `⊥`-morphism to disjoint elements yields orthogonal subsets. -/
theorem IsOpOrthMorphism.setOrth {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q]
    [OrderBot Q] {f : P → Set Q} (hf : IsOpOrthMorphism f) {x y : P} (h : Disjoint x y) :
    SetOrth (f x) (f y) :=
  hf x y h

@[simp, grind =] lemma isOpOrthMorphism_singletonOp_iff {P : Type*} [PartialOrder P] [OrderBot P]
    (f : P → P) : IsOpOrthMorphism (singletonOp f) ↔ IsOrthMorphism f := by
  simp [isOpOrthMorphism_def, isOrthMorphism_def]

/-- Any operator `f : PosetOp P` satisfying `f x ⊆ Set.Iic x` for all `x : P` is a
`⊥`-morphism of `P`. -/
theorem isOpOrthMorphism_of_subset_Iic {P : Type*} [PartialOrder P] [OrderBot P] {f : PosetOp P}
    (h : ∀ x : P, f x ⊆ Set.Iic x) : IsOpOrthMorphism f := by
  intro a b hab
  rw [setOrth_def]
  intro c hc d hd e hec hed
  exact hab (hec.trans (h a hc)) (hed.trans (h b hd))

/-- Any mapping `f : P → P` satisfying `f x ≤ x` for all `x : P` is a `⊥`-morphism of `P`. -/
theorem isOrthMorphism_of_le {P : Type*} [PartialOrder P] [OrderBot P] {f : P → P}
    (h : ∀ x : P, f x ≤ x) : IsOrthMorphism f :=
  (isOpOrthMorphism_singletonOp_iff f).mp <|
    isOpOrthMorphism_of_subset_Iic fun x y hy ↦ by
      rw [singletonOp_apply, mem_singleton_iff] at hy
      exact hy.le.trans (h x)

/-- If `f, g : P → P` are mutual two-sided inverses and both are `⊥`-morphisms of `P`, then `f`
and `g` are orthogonally adjoint. -/
theorem orthogonallyAdjointMap_of_bijective_isOrthMorphism {P : Type*} [PartialOrder P]
    [OrderBot P] {f g : P → P} (hgf : Function.LeftInverse g f)
    (hfg : Function.RightInverse g f) (hf : IsOrthMorphism f) (hg : IsOrthMorphism g) :
    OrthogonallyAdjointMap f g := by
  rw [orthogonallyAdjointMap_iff]
  intro a b
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [hgf a] using hg.disjoint h
  · simpa only [hfg b] using hf.disjoint h

/-- If `f : P ≃ P` is a bijection such that both `f` and `f.symm` are `⊥`-morphisms of `P`,
then `f` and `f.symm` are orthogonally adjoint. -/
theorem orthogonallyAdjointMap_of_isOrthMorphism_equiv {P : Type*} [PartialOrder P] [OrderBot P]
    (f : P ≃ P) (hf : IsOrthMorphism f) (hfsymm : IsOrthMorphism f.symm) :
    OrthogonallyAdjointMap f f.symm :=
  orthogonallyAdjointMap_of_bijective_isOrthMorphism f.left_inv f.right_inv hf hfsymm

/-- Every meet- and bottom-preserving mapping between meet-semilattices with bottom is a
`⊥`-morphism. -/
theorem isOrthMorphism_of_map_inf_of_map_bot {P Q : Type*} [SemilatticeInf P] [OrderBot P]
    [SemilatticeInf Q] [OrderBot Q] {f : P → Q} (hinf : ∀ x y : P, f (x ⊓ y) = f x ⊓ f y)
    (hbot : f ⊥ = ⊥) : IsOrthMorphism f := by
  intro x y hxy
  rw [disjoint_iff] at hxy ⊢
  rw [← hinf, hxy, hbot]

end OrthMorphisms

/-! ### Extension to the Dedekind–MacNeille completion -/

section DedekindCutExtension

/-- Canonical monotone extension of a monotone mapping `f : P → P` to the Dedekind–MacNeille
completion `DedekindCut P`, sending `A` to `⨆ x ∈ A.left, DedekindCut.principal (f x)`. -/
def dmExt {P : Type*} [PartialOrder P] {f : P → P} (_hf : Monotone f) :
    DedekindCut P →o DedekindCut P where
  toFun A := ⨆ x ∈ A.left, DedekindCut.principal (f x)
  monotone' _ _ h :=
    iSup₂_le fun x hx ↦ le_iSup₂_of_le x (DedekindCut.left_subset_left_iff.mpr h hx) le_rfl

theorem dmExt_def {P : Type*} [PartialOrder P] {f : P → P} (hf : Monotone f) :
    ⇑(dmExt hf) = fun A : DedekindCut P ↦ ⨆ x ∈ A.left, DedekindCut.principal (f x) := by
  rfl

theorem dmExt_apply {P : Type*} [PartialOrder P] {f : P → P} (hf : Monotone f)
    (A : DedekindCut P) :
    dmExt hf A = ⨆ x ∈ A.left, DedekindCut.principal (f x) := by
  rfl

/-- `dmExt hf` is monotone on `DedekindCut P`. -/
theorem dmExt_monotone {P : Type*} [PartialOrder P] {f : P → P} (hf : Monotone f) :
    Monotone (dmExt hf) :=
  (dmExt hf).monotone

/-- `dmExt hf` extends `f` along the principal cut embedding `DedekindCut.principal`. -/
@[simp, grind =] theorem dmExt_principal {P : Type*} [PartialOrder P] {f : P → P}
    (hf : Monotone f) (a : P) :
    dmExt hf (DedekindCut.principal a) = DedekindCut.principal (f a) := by
  rw [dmExt_apply]
  refine le_antisymm ?_ (le_iSup₂_of_le a (by simp) le_rfl)
  refine iSup₂_le fun x hx ↦ ?_
  rw [DedekindCut.left_principal, mem_Iic] at hx
  exact DedekindCut.principal_le_principal.mpr (hf hx)

/-- Two principal cuts in `DedekindCut P` are disjoint if and only if the underlying elements are
disjoint in `P`. -/
theorem disjoint_principal_dedekindCut_iff {P : Type*} [PartialOrder P]
    [OrderBot P] {a b : P} :
    Disjoint (DedekindCut.principal a) (DedekindCut.principal b) ↔ Disjoint a b := by
  refine ⟨fun h c hca hcb ↦ ?_, fun h C hCa hCb ↦ ?_⟩
  · have hbot : DedekindCut.principal c ≤ ⊥ :=
      h (DedekindCut.principal_le_principal.mpr hca)
        (DedekindCut.principal_le_principal.mpr hcb)
    rw [← DedekindCut.principal_bot, DedekindCut.principal_le_principal] at hbot
    exact hbot
  · rw [← DedekindCut.principal_bot, ← DedekindCut.left_subset_left_iff,
      DedekindCut.left_principal]
    intro x hx
    have hx_a : x ∈ (DedekindCut.principal a).left :=
      DedekindCut.left_subset_left_iff.mpr hCa hx
    have hx_b : x ∈ (DedekindCut.principal b).left :=
      DedekindCut.left_subset_left_iff.mpr hCb hx
    rw [DedekindCut.left_principal, mem_Iic] at hx_a hx_b
    exact h hx_a hx_b

/-- In `DedekindCut P`, the meet of two principal cuts is `⊥` if and only if the underlying
elements are disjoint in `P`. -/
theorem principal_inf_eq_bot_iff {P : Type*} [PartialOrder P] [OrderBot P]
    {a b : P} :
    DedekindCut.principal a ⊓ DedekindCut.principal b = ⊥ ↔ Disjoint a b :=
  disjoint_iff.symm.trans disjoint_principal_dedekindCut_iff

/-- Set-form infinite join-meet distributivity in `DedekindCut P` yields indexed left
join-meet distributivity over any index sort `ι : Sort*`. -/
theorem iSup_inf_eq_of_sSup_inf_eq {P : Type*} [PartialOrder P]
    (hdist : ∀ (S : Set (DedekindCut P)) (A : DedekindCut P), sSup S ⊓ A = ⨆ B ∈ S, B ⊓ A)
    {ι : Sort*} (F : ι → DedekindCut P) (A : DedekindCut P) :
    (⨆ i, F i) ⊓ A = ⨆ i, F i ⊓ A := by
  rw [iSup, hdist (Set.range F) A]
  refine le_antisymm ?_ (iSup_le fun i ↦ le_iSup₂_of_le (F i) ⟨i, rfl⟩ le_rfl)
  refine iSup₂_le fun B hB ↦ ?_
  rcases hB with ⟨i, rfl⟩
  exact le_iSup (fun j ↦ F j ⊓ A) i

private lemma inf_iSup_eq_of_sSup_inf_eq {P : Type*} [PartialOrder P]
    (hdist : ∀ (S : Set (DedekindCut P)) (A : DedekindCut P), sSup S ⊓ A = ⨆ B ∈ S, B ⊓ A)
    (A : DedekindCut P) {ι : Sort*} (F : ι → DedekindCut P) :
    A ⊓ (⨆ i, F i) = ⨆ i, A ⊓ F i := by
  simpa only [inf_comm] using iSup_inf_eq_of_sSup_inf_eq hdist F A

private lemma biSup_inf_biSup_of_sSup_inf_eq {P : Type*} [PartialOrder P]
    (hdist : ∀ (S : Set (DedekindCut P)) (A : DedekindCut P), sSup S ⊓ A = ⨆ B ∈ S, B ⊓ A)
    (S T : Set P) (F G : P → DedekindCut P) :
    (⨆ x ∈ S, F x) ⊓ (⨆ y ∈ T, G y) = ⨆ x ∈ S, ⨆ y ∈ T, F x ⊓ G y := by
  calc (⨆ x ∈ S, F x) ⊓ (⨆ y ∈ T, G y)
      = ⨆ x, (⨆ (_ : x ∈ S), F x) ⊓ (⨆ y ∈ T, G y) :=
        iSup_inf_eq_of_sSup_inf_eq hdist _ _
    _ = ⨆ x ∈ S, F x ⊓ (⨆ y ∈ T, G y) :=
        iSup_congr fun x ↦ iSup_inf_eq_of_sSup_inf_eq hdist _ _
    _ = ⨆ x ∈ S, ⨆ y, F x ⊓ (⨆ (_ : y ∈ T), G y) :=
        iSup_congr fun x ↦ iSup_congr fun _ ↦ inf_iSup_eq_of_sSup_inf_eq hdist _ _
    _ = ⨆ x ∈ S, ⨆ y ∈ T, F x ⊓ G y :=
        iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun y ↦
          inf_iSup_eq_of_sSup_inf_eq hdist _ _

/-- If `f, g : P → P` are monotone and orthogonally adjoint on a poset with bottom, and if meet
distributes over arbitrary joins in `DedekindCut P`, then their canonical extensions `dmExt hf`
and `dmExt hg` are orthogonally adjoint on `DedekindCut P`. -/
theorem orthogonallyAdjointMap_dmExt {P : Type*} [PartialOrder P] [OrderBot P] {f g : P → P}
    (hf : Monotone f) (hg : Monotone g) (hadj : OrthogonallyAdjointMap f g)
    (hdist : ∀ (S : Set (DedekindCut P)) (A : DedekindCut P), sSup S ⊓ A = ⨆ B ∈ S, B ⊓ A) :
    OrthogonallyAdjointMap (dmExt hf) (dmExt hg) := by
  rw [orthogonallyAdjointMap_iff]
  intro A B
  have hL :
      dmExt hf A ⊓ B =
        ⨆ x ∈ A.left, ⨆ y ∈ B.left,
          DedekindCut.principal (f x) ⊓ DedekindCut.principal y := by
    rw [dmExt_apply]
    conv_lhs => rw [← DedekindCut.biSup_left_principal B]
    exact biSup_inf_biSup_of_sSup_inf_eq hdist A.left B.left
      (fun x ↦ DedekindCut.principal (f x)) DedekindCut.principal
  have hR :
      A ⊓ dmExt hg B =
        ⨆ x ∈ A.left, ⨆ y ∈ B.left,
          DedekindCut.principal x ⊓ DedekindCut.principal (g y) := by
    rw [dmExt_apply]
    conv_lhs => rw [← DedekindCut.biSup_left_principal A]
    exact biSup_inf_biSup_of_sSup_inf_eq hdist A.left B.left
      DedekindCut.principal (fun y ↦ DedekindCut.principal (g y))
  have hLHS :
      Disjoint (dmExt hf A) B ↔ ∀ x ∈ A.left, ∀ y ∈ B.left, Disjoint (f x) y := by
    rw [disjoint_iff, hL]
    simp only [iSup_eq_bot, principal_inf_eq_bot_iff]
  have hRHS :
      Disjoint A (dmExt hg B) ↔ ∀ x ∈ A.left, ∀ y ∈ B.left, Disjoint x (g y) := by
    rw [disjoint_iff, hR]
    simp only [iSup_eq_bot, principal_inf_eq_bot_iff]
  rw [hLHS, hRHS]
  exact forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
    (orthogonallyAdjointMap_iff f g).mp hadj x y

/-- Existential formulation of the Dedekind–MacNeille extension theorem for monotone orthogonally
adjoint mappings on a poset with bottom. -/
theorem exists_orthogonallyAdjointMap_extensions_dedekindCut {P : Type*} [PartialOrder P]
    [OrderBot P] {f g : P → P} (hf : Monotone f) (hg : Monotone g)
    (hadj : OrthogonallyAdjointMap f g)
    (hdist : ∀ (S : Set (DedekindCut P)) (A : DedekindCut P), sSup S ⊓ A = ⨆ B ∈ S, B ⊓ A) :
    ∃ fbar gbar : DedekindCut P → DedekindCut P,
      Monotone fbar ∧ Monotone gbar ∧
      (∀ x : P, fbar (DedekindCut.principal x) = DedekindCut.principal (f x)) ∧
      (∀ x : P, gbar (DedekindCut.principal x) = DedekindCut.principal (g x)) ∧
      OrthogonallyAdjointMap fbar gbar :=
  ⟨dmExt hf, dmExt hg, dmExt_monotone hf, dmExt_monotone hg, dmExt_principal hf,
    dmExt_principal hg, orthogonallyAdjointMap_dmExt hf hg hadj hdist⟩

end DedekindCutExtension

/-! ### Ideal lattice and extension theorem -/

section PosetIdealExtension

/-- In a preorder `P`, `b` is a greatest lower bound of `Set.range a` if and only if the carrier
of `Order.PosetIdeal.principal b` equals `⋂ i, (Order.PosetIdeal.principal (a i) : Set P)`. -/
theorem principal_isGLB_iff_biInter {P : Type*} [Preorder P] {ι : Sort*} {a : ι → P} {b : P} :
    IsGLB (Set.range a) b ↔
      (Order.PosetIdeal.principal b : Set P) =
        ⋂ i, (Order.PosetIdeal.principal (a i) : Set P) :=
  Order.PosetIdeal.isGLB_iff_coe_principal_eq_biInter.trans (by rw [biInter_range])

/-- In a preorder with bottom, `b` is a greatest lower bound of `Set.range a` if and only if
`Order.PosetIdeal.principal b = ⨅ i, Order.PosetIdeal.principal (a i)`. -/
theorem principal_isGLB_iff_iInf {P : Type*} [Preorder P] [OrderBot P] {ι : Sort*} {a : ι → P}
    {b : P} :
    IsGLB (Set.range a) b ↔
      Order.PosetIdeal.principal b = ⨅ i, Order.PosetIdeal.principal (a i) :=
  Order.PosetIdeal.isGLB_range_iff_principal_eq_iInf

/-- Canonical monotone extension of a monotone mapping `f : P → P` to the Birkhoff ideal lattice
`Order.PosetIdeal P`, defined as `Order.PosetIdeal.mapMonotone hf`. -/
def idealExt {P : Type*} [PartialOrder P] {f : P → P} (hf : Monotone f) :
    Order.PosetIdeal P →o Order.PosetIdeal P :=
  Order.PosetIdeal.mapMonotone hf

theorem idealExt_def {P : Type*} [PartialOrder P] {f : P → P} (hf : Monotone f) :
    idealExt hf = Order.PosetIdeal.mapMonotone hf := by
  rfl

theorem idealExt_apply {P : Type*} [PartialOrder P] {f : P → P} (hf : Monotone f)
    (I : Order.PosetIdeal P) :
    idealExt hf I = Order.PosetIdeal.mapMonotone hf I := by
  rfl

@[simp, norm_cast, grind =] lemma coe_idealExt {P : Type*} [PartialOrder P] {f : P → P}
    (hf : Monotone f) (I : Order.PosetIdeal P) :
    (idealExt hf I : Set P) = ⋃ i ∈ I, Set.Iic (f i) :=
  Order.PosetIdeal.coe_mapMonotone hf I

@[simp, grind =] lemma mem_idealExt_iff {P : Type*} [PartialOrder P] {f : P → P}
    (hf : Monotone f) {I : Order.PosetIdeal P} {y : P} :
    y ∈ idealExt hf I ↔ ∃ i ∈ I, y ≤ f i :=
  Order.PosetIdeal.mem_mapMonotone_iff hf

/-- `idealExt hf` extends `f` along the principal ideal embedding
`Order.PosetIdeal.principal`. -/
@[simp, grind =] theorem idealExt_principal {P : Type*} [PartialOrder P] {f : P → P}
    (hf : Monotone f) (a : P) :
    idealExt hf (Order.PosetIdeal.principal a) = Order.PosetIdeal.principal (f a) :=
  Order.PosetIdeal.mapMonotone_principal hf a

/-- `idealExt hf` is monotone on `Order.PosetIdeal P`. -/
theorem idealExt_monotone {P : Type*} [PartialOrder P] {f : P → P} (hf : Monotone f) :
    Monotone (idealExt hf) :=
  (idealExt hf).monotone

private lemma idealExt_inf_coe {P : Type*} [PartialOrder P] [OrderBot P] {f : P → P}
    (hf : Monotone f) (I J : Order.PosetIdeal P) :
    ((idealExt hf I ⊓ J : Order.PosetIdeal P) : Set P) =
      ⋃ i ∈ I, ⋃ j ∈ J,
        ((Order.PosetIdeal.principal (f i) ⊓ Order.PosetIdeal.principal j :
          Order.PosetIdeal P) : Set P) := by
  ext x
  simp only [Order.PosetIdeal.coe_inf, mem_inter_iff, SetLike.mem_coe, mem_idealExt_iff,
    mem_iUnion, exists_prop, Order.PosetIdeal.mem_principal_iff]
  refine ⟨fun ⟨⟨i, hi, hxf⟩, hxJ⟩ ↦ ⟨i, hi, x, hxJ, hxf, le_rfl⟩, ?_⟩
  rintro ⟨i, hi, j, hj, hxf, hxj⟩
  exact ⟨⟨i, hi, hxf⟩, J.mem_of_le hxj hj⟩

private lemma disjoint_idealExt_left_iff {P : Type*} [PartialOrder P] [OrderBot P] {f : P → P}
    (hf : Monotone f) (I J : Order.PosetIdeal P) :
    Disjoint (idealExt hf I) J ↔ ∀ i ∈ I, ∀ j ∈ J, Disjoint (f i) j := by
  rw [disjoint_iff]
  refine ⟨fun h i hi j hj ↦ ?_, fun h ↦ ?_⟩
  · rw [← Order.PosetIdeal.disjoint_principal_iff, disjoint_iff, ← le_bot_iff, ← h]
    refine le_inf (inf_le_left.trans ?_)
      (inf_le_right.trans (Order.PosetIdeal.principal_le_iff.mpr hj))
    rw [← idealExt_principal hf i]
    exact idealExt_monotone hf (Order.PosetIdeal.principal_le_iff.mpr hi)
  · refine le_antisymm (fun x hx ↦ ?_) ?_
    · have hcoe :
          x ∈ ⋃ i ∈ I, ⋃ j ∈ J,
            ((Order.PosetIdeal.principal (f i) ⊓ Order.PosetIdeal.principal j :
              Order.PosetIdeal P) : Set P) := by
        rw [← idealExt_inf_coe hf I J]
        exact hx
      rcases mem_iUnion₂.mp hcoe with ⟨i, hi, hcoe'⟩
      rcases mem_iUnion₂.mp hcoe' with ⟨j, hj, hxij⟩
      have hbot :
          Order.PosetIdeal.principal (f i) ⊓ Order.PosetIdeal.principal j = ⊥ :=
        disjoint_iff.mp (Order.PosetIdeal.disjoint_principal_iff.mpr (h i hi j hj))
      exact hbot ▸ hxij
    · intro x hx
      rw [Order.PosetIdeal.bot_eq_principal_bot, Order.PosetIdeal.mem_principal_iff] at hx
      exact (idealExt hf I ⊓ J).mem_of_le hx (Order.PosetIdeal.bot_mem _)

private lemma disjoint_idealExt_right_iff {P : Type*} [PartialOrder P] [OrderBot P] {g : P → P}
    (hg : Monotone g) (I J : Order.PosetIdeal P) :
    Disjoint I (idealExt hg J) ↔ ∀ i ∈ I, ∀ j ∈ J, Disjoint i (g j) := by
  rw [disjoint_comm, disjoint_idealExt_left_iff hg J I]
  exact ⟨fun h i hi j hj ↦ (h j hj i hi).symm, fun h j hj i hi ↦ (h i hi j hj).symm⟩

/-- Every pair of monotone orthogonally adjoint mappings `f, g : P → P` on a poset with bottom
admits monotone orthogonally adjoint extensions `idealExt hf` and `idealExt hg` on the ideal
lattice `Order.PosetIdeal P`. -/
theorem orthogonallyAdjointMap_idealExt {P : Type*} [PartialOrder P] [OrderBot P] {f g : P → P}
    (hf : Monotone f) (hg : Monotone g) (hadj : OrthogonallyAdjointMap f g) :
    OrthogonallyAdjointMap (idealExt hf) (idealExt hg) := by
  rw [orthogonallyAdjointMap_iff]
  intro I J
  rw [disjoint_idealExt_left_iff, disjoint_idealExt_right_iff]
  exact forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦
    (orthogonallyAdjointMap_iff f g).mp hadj i j

/-- Existential formulation of the ideal-lattice extension theorem for monotone orthogonally
adjoint mappings on a poset with bottom. -/
theorem exists_orthogonallyAdjointMap_extensions_posetIdeal {P : Type*} [PartialOrder P]
    [OrderBot P] {f g : P → P} (hf : Monotone f) (hg : Monotone g)
    (hadj : OrthogonallyAdjointMap f g) :
    ∃ fbar gbar : Order.PosetIdeal P → Order.PosetIdeal P,
      Monotone fbar ∧ Monotone gbar ∧
      (∀ x : P, fbar (Order.PosetIdeal.principal x) = Order.PosetIdeal.principal (f x)) ∧
      (∀ x : P, gbar (Order.PosetIdeal.principal x) = Order.PosetIdeal.principal (g x)) ∧
      OrthogonallyAdjointMap fbar gbar :=
  ⟨idealExt hf, idealExt hg, idealExt_monotone hf, idealExt_monotone hg, idealExt_principal hf,
    idealExt_principal hg, orthogonallyAdjointMap_idealExt hf hg hadj⟩

end PosetIdealExtension

/-! ### Joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for the Dedekind–MacNeille extension theorem on `Bool`: `DedekindCut Bool`
satisfies arbitrary join-meet distributivity, proven via `DedekindCut.principalIso`. -/
theorem dedekindCut_bool_sSup_inf_eq (S : Set (DedekindCut Bool)) (A : DedekindCut Bool) :
    sSup S ⊓ A = ⨆ B ∈ S, B ⊓ A := by
  let e : Bool ≃o DedekindCut Bool := DedekindCut.principalIso
  apply e.symm.injective
  rw [map_inf, OrderIso.map_sSup, ← sSup_image, sSup_inf_eq, iSup_image, OrderIso.map_iSup₂]
  simp only [map_inf]

/-- Non-vacuity witness on `Bool`: the identity mapping satisfies all hypotheses of
`orthogonallyAdjointMap_dmExt`, yielding orthogonally adjoint extensions on `DedekindCut Bool`. -/
theorem orthogonallyAdjointMap_dmExt_bool_id :
    OrthogonallyAdjointMap
      (dmExt (monotone_id : Monotone (id : Bool → Bool)))
      (dmExt (monotone_id : Monotone (id : Bool → Bool))) :=
  orthogonallyAdjointMap_dmExt monotone_id monotone_id
    ((orthogonallyAdjointMap_iff (id : Bool → Bool) id).mpr fun _ _ ↦ Iff.rfl)
    dedekindCut_bool_sSup_inf_eq

/-- Non-vacuity witness on `Bool × Bool`: `DedekindCut (Bool × Bool)` satisfies arbitrary
join-meet distributivity via `DedekindCut.principalIso`. -/
theorem dedekindCut_boolProd_sSup_inf_eq
    (S : Set (DedekindCut (Bool × Bool))) (A : DedekindCut (Bool × Bool)) :
    sSup S ⊓ A = ⨆ B ∈ S, B ⊓ A := by
  let e : (Bool × Bool) ≃o DedekindCut (Bool × Bool) := DedekindCut.principalIso
  apply e.symm.injective
  rw [map_inf, OrderIso.map_sSup, ← sSup_image, sSup_inf_eq, iSup_image, OrderIso.map_iSup₂]
  simp only [map_inf]

/-- Non-vacuity witness on `Bool × Bool`: coordinate swap `Prod.swap` is a non-identity monotone
mapping on a non-chain poset satisfying all hypotheses of `orthogonallyAdjointMap_dmExt`. -/
theorem orthogonallyAdjointMap_dmExt_boolProd_swap :
    OrthogonallyAdjointMap
      (dmExt (fun (_ _ : Bool × Bool) h ↦ ⟨h.2, h.1⟩ :
        Monotone (Prod.swap : Bool × Bool → Bool × Bool)))
      (dmExt (fun (_ _ : Bool × Bool) h ↦ ⟨h.2, h.1⟩ :
        Monotone (Prod.swap : Bool × Bool → Bool × Bool))) := by
  have hswap : IsOrthMorphism (Prod.swap : Bool × Bool → Bool × Bool) :=
    isOrthMorphism_of_map_inf_of_map_bot (fun _ _ ↦ rfl) rfl
  have hadj : OrthogonallyAdjointMap (Prod.swap : Bool × Bool → Bool × Bool) Prod.swap :=
    orthogonallyAdjointMap_of_bijective_isOrthMorphism
      Prod.swap_leftInverse Prod.swap_rightInverse hswap hswap
  exact orthogonallyAdjointMap_dmExt _ _ hadj dedekindCut_boolProd_sSup_inf_eq

/-- Non-vacuity witness on `Bool × Bool`: coordinate swap `Prod.swap` is a non-identity monotone
bijective `⊥`-morphism orthogonally adjoint to itself, whose `idealExt` extension is orthogonally
adjoint on `Order.PosetIdeal (Bool × Bool)`. -/
theorem orthogonallyAdjointMap_idealExt_boolProd_swap :
    OrthogonallyAdjointMap
      (idealExt (fun (_ _ : Bool × Bool) h ↦ ⟨h.2, h.1⟩ :
        Monotone (Prod.swap : Bool × Bool → Bool × Bool)))
      (idealExt (fun (_ _ : Bool × Bool) h ↦ ⟨h.2, h.1⟩ :
        Monotone (Prod.swap : Bool × Bool → Bool × Bool))) := by
  have hswap : IsOrthMorphism (Prod.swap : Bool × Bool → Bool × Bool) :=
    isOrthMorphism_of_map_inf_of_map_bot (fun _ _ ↦ rfl) rfl
  have hadj : OrthogonallyAdjointMap (Prod.swap : Bool × Bool → Bool × Bool) Prod.swap :=
    orthogonallyAdjointMap_of_bijective_isOrthMorphism
      Prod.swap_leftInverse Prod.swap_rightInverse hswap hswap
  exact orthogonallyAdjointMap_idealExt _ _ hadj

end NonVacuityWitnesses

end Papers.arxiv_2608_29732
