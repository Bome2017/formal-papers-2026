module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kozicki, Alex Kavvos, "Relational
   Dualities and Bisimulation", arXiv:2605.06533, https://arxiv.org/abs/2605.06533. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06533.RelationalThomasonSim

import Mathlib.Order.BooleanAlgebra.Set

/-!
# Variant Relations, Bisimulatory Relations, and Relational Thomason Duality

This module formalizes the bisimulation half of Section 5 of Piotr Kozicki and Alex Kavvos,
*Relational Dualities and Bisimulation* (`arXiv:2605.06533`, `main.tex:1255-1571`): upper and
variant relations, the self-duality `variantEquivalence : CABARelᵒᵖ ≌ CABARel`, cosimulatory and
bisimulatory relations, the category `CABAOBisim`, Relational Thomason duality
`FrmBisim.{u}ᵒᵖ ≌ CABAOBisim.{u}`, Diagram (2) extending Thomason duality, and the Section 5.1
modal inference rules.

## Main definitions

- `Papers.arxiv_2605_06533.upperRel`: the upper relation lifting `U(R)` (`main.tex:1266-1272`).
- `Papers.arxiv_2605_06533.variantRel`: the variant relation `R•` between CABAs
  (`main.tex:1280-1291`).
- `Papers.arxiv_2605_06533.variantFunctor` and `variantEquivalence`: self-duality
  `CABARel.{u}ᵒᵖ ≌ CABARel.{u}` (`main.tex:1308-1312`).
- `Papers.arxiv_2605_06533.IsCosimulatory`, `IsBisimulatory`, and `CABAOBisim`: cosimulatory
  and bisimulatory relations and the category `CABAOBisim` (`main.tex:1349-1380`).
- `Papers.arxiv_2605_06533.lowerBisimFunctor`, `cabaoToCABAOBisim`, `frmOpenGraphFunctor`:
  the lifting functor `FrmBisim ⥤ CABAOBisim` and the faithful embeddings `j` and `Gr`.

## Main results

- `Papers.arxiv_2605_06533.variantRel_lowerRel`: `(L(R))• = L(R†)` and `U(R) = ((L(R))•)†`
  (`lemma:variant-lower`, `main.tex:1294-1304`).
- `Papers.arxiv_2605_06533.isCosimulation_tfae`: equivalence of cosimulation and variant modal
  rules (`lemma:cosim-black`, `lemma:cosimulatory`, `main.tex:1331-1347`).
- `Papers.arxiv_2605_06533.IsCosimulatory.comp`: cosimulatory relations compose
  (`proposition:cosimulatory-compose`, `main.tex:1365-1375`).
- `Papers.arxiv_2605_06533.lowerBisimFunctor_faithful`, `lowerBisimFunctor_full`,
  `lowerBisimFunctor_essSurj` (`lem:lower-CABAOBISIM-full`, `lemma:lower-frmbisim-dense`,
  `main.tex:1385-1446`).
- `Papers.arxiv_2605_06533.frmBisimEquivCABAOBisim`: `FrmBisim.{u} ≌ CABAOBisim.{u}`
  (`main.tex:1450-1452`).
- `Papers.arxiv_2605_06533.relationalThomasonDuality`: `FrmBisim.{u}ᵒᵖ ≌ CABAOBisim.{u}`
  (`theorem:rel-thomason-bisim`, `main.tex:1457-1460`).
- `Papers.arxiv_2605_06533.cabaoToCABAOBisim_faithful`, `cabaoToCABAOBisim_obj_injective`,
  `frmOpenGraphFunctor_faithful`, `frmOpenGraphFunctor_obj_injective`, and
  `relThomason_extends_thomason`: Diagram (2) (`main.tex:1465-1530`).
- Section 5.1 modal inference rules (`main.tex:1532-1570`).
-/

public section

namespace Papers.arxiv_2605_06533

open CategoryTheory Opposite
open scoped SetRel

universe u v w

/-! ## Upper Relations and Variant Relations -/

/-- **Definition (Upper Relation, `main.tex:1266-1272`)**: Given `R : SetRel X Y`, the upper
relation `upperRel R : SetRel (Set X) (Set Y)` relates `S` to `T` iff
`∀ t ∈ T, ∃ s ∈ S, s ~[R] t`. -/
def upperRel {X : Type u} {Y : Type v} (R : SetRel X Y) : SetRel (Set X) (Set Y) :=
  {p : Set X × Set Y | ∀ t ∈ p.2, ∃ s ∈ p.1, s ~[R] t}

theorem mem_upperRel {X : Type u} {Y : Type v} {R : SetRel X Y} {S : Set X} {T : Set Y} :
    S ~[upperRel R] T ↔ ∀ t ∈ T, ∃ s ∈ S, s ~[R] t :=
  Iff.rfl

/-- `U(R) = (L(R†))†` (`main.tex:1273`). -/
theorem upperRel_eq_inv_lowerRel_inv {X : Type u} {Y : Type v} (R : SetRel X Y) :
    upperRel R = (lowerRel R.inv).inv := by
  ext ⟨S, T⟩
  rw [mem_upperRel, SetRel.mem_inv, mem_lowerRel]
  rfl

/-- **Definition (`main.tex:1280-1291`)**: For a relation `R : SetRel B B'` between CABAs, its
*variant relation* `variantRel R : SetRel B' B` is defined by
`b' ~[R•] b ↔ ∀ atom a' ≤ b', ∃ atom a ≤ b, a ~[R] a'`. -/
def variantRel {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    (R : SetRel B B') : SetRel B' B :=
  {p : B' × B | ∀ a' : B', IsAtom a' → a' ≤ p.1 → ∃ a : B, IsAtom a ∧ a ≤ p.2 ∧ a ~[R] a'}

theorem mem_variantRel {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    {R : SetRel B B'} {b' : B'} {b : B} :
    b' ~[variantRel R] b ↔ ∀ a' : B', IsAtom a' → a' ≤ b' → ∃ a : B, IsAtom a ∧ a ≤ b ∧ a ~[R] a' :=
  Iff.rfl

/-- **Lemma (`lemma:variant-lower`, `main.tex:1294-1304`)**: `(L(R))• = L(R†)` for any relation
`R : SetRel X Y`. -/
theorem variantRel_lowerRel {X : Type u} {Y : Type v} (R : SetRel X Y) :
    variantRel (lowerRel R) = lowerRel R.inv := by
  ext ⟨T, S⟩
  rw [mem_variantRel, mem_lowerRel]
  constructor
  · intro h t htT
    obtain ⟨A, hAAtom, hAS, hAt⟩ :=
      h {t} (Set.isAtom_singleton t) (Set.singleton_subset_iff.mpr htT)
    obtain ⟨s, rfl⟩ := Set.isAtom_iff.mp hAAtom
    exact ⟨s, Set.singleton_subset_iff.mp hAS,
      SetRel.mem_inv.mpr (singleton_mem_lowerRel_singleton.mp hAt)⟩
  · intro h A' hA'Atom hA'T
    obtain ⟨t, rfl⟩ := Set.isAtom_iff.mp hA'Atom
    obtain ⟨s, hsS, hst⟩ := h t (Set.singleton_subset_iff.mp hA'T)
    exact ⟨{s}, Set.isAtom_singleton s, Set.singleton_subset_iff.mpr hsS,
      singleton_mem_lowerRel_singleton.mpr hst⟩

/-- Corollary of `lemma:variant-lower` (`main.tex:1297`): `U(R) = ((L(R))•)†`. -/
theorem upperRel_eq_inv_variantRel_lowerRel {X : Type u} {Y : Type v} (R : SetRel X Y) :
    upperRel R = (variantRel (lowerRel R)).inv := by
  rw [variantRel_lowerRel, upperRel_eq_inv_lowerRel_inv]

/-- The variant of any relation between CABAs is directionally atomic (`main.tex:1305-1307`). -/
theorem isDirectionallyAtomic_variantRel {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    (R : SetRel B B') :
    IsDirectionallyAtomic (variantRel R) where
  leftDisjunctive := isLeftDisjunctive_of_forall fun s b hs a' ha' ha'le ↦ by
    obtain ⟨b', hb's, ha'b'⟩ := ha'.le_sSup.mp ha'le
    exact hs b' hb's a' ha' ha'b'
  atomicFounded := isAtomicFounded_of_forall fun a' b ha' ha'b ↦ by
    obtain ⟨a, haAtom, hab, haa'⟩ := ha'b a' ha' le_rfl
    refine ⟨a, haAtom, hab, fun c hc hca' ↦ ?_⟩
    have hEq : c = a' := (ha'.le_iff_eq hc.ne_bot).mp hca'
    subst hEq
    exact ⟨a, haAtom, le_rfl, haa'⟩
  bimodule := isBimodule_of_forall fun _ _ _ _ hb' h hb a' ha' ha'le ↦ by
    obtain ⟨a, haAtom, hab, haa'⟩ := h a' ha' (ha'le.trans hb')
    exact ⟨a, haAtom, hab.trans hb, haa'⟩

/-- Variant preserves the order identity: `(≤)• = (≤)`. -/
theorem variantRel_leRel (B : Type u) [CompleteAtomicBooleanAlgebra B] :
    variantRel (leRel B) = leRel B := by
  ext ⟨b', b⟩
  rw [mem_variantRel, mem_leRel]
  constructor
  · intro h
    rw [BooleanAlgebra.le_iff_atom_le_imp]
    intro a' ha' ha'b'
    obtain ⟨a, haAtom, hab, haa'⟩ := h a' ha' ha'b'
    have hEq : a = a' := (ha'.le_iff_eq haAtom.ne_bot).mp (mem_leRel.mp haa')
    exact hEq ▸ hab
  · intro h a' ha' ha'b'
    exact ⟨a', ha', ha'b'.trans h, mem_leRel.mpr le_rfl⟩

/-- Variant reverses composition of directionally atomic relations: `(R ○ S)• = S• ○ R•`. -/
theorem variantRel_comp {B : Type u} {B' : Type v} {B'' : Type w}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    [CompleteAtomicBooleanAlgebra B'']
    {R : SetRel B B'} {S : SetRel B' B''}
    (hR : IsDirectionallyAtomic R) (hS : IsDirectionallyAtomic S) :
    variantRel (R ○ S) = variantRel S ○ variantRel R := by
  ext ⟨c, a⟩
  constructor
  · intro hca
    let b : B' := sSup {y : B' | IsAtom y ∧ ∃ a₀ : B, IsAtom a₀ ∧ a₀ ≤ a ∧ a₀ ~[R] y}
    refine ⟨b, ?_, ?_⟩
    · intro c₀ hc₀ hc₀c
      obtain ⟨a₀, ha₀Atom, ha₀a, y, ha₀y, hyc₀⟩ := hca c₀ hc₀ hc₀c
      obtain ⟨y', hy'Atom, hy'y, ha₀y'⟩ := hR.atomicFounded.apply ha₀Atom ha₀y
      refine ⟨y', hy'Atom, ?_, hS.bimodule.apply hy'y hyc₀ le_rfl⟩
      exact le_sSup ⟨hy'Atom, a₀, ha₀Atom, ha₀a, ha₀y'⟩
    · intro y₀ hy₀ hy₀b
      obtain ⟨y', ⟨hy'Atom, a₀, ha₀Atom, ha₀a, ha₀y'⟩, hy₀y'⟩ := hy₀.le_sSup.mp hy₀b
      have hEq : y₀ = y' := (hy'Atom.le_iff_eq hy₀.ne_bot).mp hy₀y'
      exact ⟨a₀, ha₀Atom, ha₀a, hEq ▸ ha₀y'⟩
  · rintro ⟨b, hcb, hba⟩ c₀ hc₀ hc₀c
    obtain ⟨b₀, hb₀Atom, hb₀b, hb₀c₀⟩ := hcb c₀ hc₀ hc₀c
    obtain ⟨a₀, ha₀Atom, ha₀a, ha₀b₀⟩ := hba b₀ hb₀Atom hb₀b
    exact ⟨a₀, ha₀Atom, ha₀a, b₀, ha₀b₀, hb₀c₀⟩

/-- Variant is involutive on directionally atomic relations: `(R•)• = R`. -/
theorem variantRel_variantRel {B : Type u} {B' : Type v}
    [CompleteAtomicBooleanAlgebra B] [CompleteAtomicBooleanAlgebra B']
    {R : SetRel B B'} (hR : IsDirectionallyAtomic R) :
    variantRel (variantRel R) = R := by
  ext ⟨a, b⟩
  rw [mem_variantRel, hR.mem_iff_forall_atom]
  constructor
  · intro h a₀ ha₀ ha₀a
    obtain ⟨b₀, hb₀Atom, hb₀b, hb₀a₀⟩ := h a₀ ha₀ ha₀a
    obtain ⟨a₁, ha₁Atom, ha₁a₀, ha₁b₀⟩ := hb₀a₀ b₀ hb₀Atom le_rfl
    have hEq : a₁ = a₀ := (ha₀.le_iff_eq ha₁Atom.ne_bot).mp ha₁a₀
    exact ⟨b₀, hb₀Atom, hb₀b, hEq ▸ ha₁b₀⟩
  · intro h a₀ ha₀ ha₀a
    obtain ⟨b₀, hb₀Atom, hb₀b, ha₀b₀⟩ := h a₀ ha₀ ha₀a
    refine ⟨b₀, hb₀Atom, hb₀b, fun b₁ hb₁ hb₁b₀ ↦ ?_⟩
    have hEq : b₁ = b₀ := (hb₀Atom.le_iff_eq hb₁.ne_bot).mp hb₁b₀
    exact ⟨a₀, ha₀, le_rfl, hEq ▸ ha₀b₀⟩

/-- The variant functor `(-)• : CABARel.{u}ᵒᵖ ⥤ CABARel.{u}` (`main.tex:1308-1309`). -/
@[expose]
def variantFunctor : CABARel.{u}ᵒᵖ ⥤ CABARel.{u} where
  obj B := B.unop
  map R := ⟨variantRel R.unop.rel, isDirectionallyAtomic_variantRel R.unop.rel⟩
  map_id B := CABARel.Hom.ext (variantRel_leRel B.unop)
  map_comp R S := CABARel.Hom.ext
    (variantRel_comp S.unop.isDirectionallyAtomic R.unop.isDirectionallyAtomic)

/-- The opposite variant functor `CABARel.{u} ⥤ CABARel.{u}ᵒᵖ`. -/
@[expose]
def variantOpFunctor : CABARel.{u} ⥤ CABARel.{u}ᵒᵖ where
  obj B := op B
  map R := op ⟨variantRel R.rel, isDirectionallyAtomic_variantRel R.rel⟩
  map_id B := by
    apply Quiver.Hom.unop_inj
    exact CABARel.Hom.ext (variantRel_leRel B)
  map_comp R S := by
    apply Quiver.Hom.unop_inj
    exact CABARel.Hom.ext
      (variantRel_comp R.isDirectionallyAtomic S.isDirectionallyAtomic)

/-- **Theorem (`main.tex:1310-1312`)**: `(-)• : CABARel.{u}ᵒᵖ ⥤ CABARel.{u}` is an equivalence
of categories (`CABARel.{u}ᵒᵖ ≌ CABARel.{u}`). -/
@[expose]
def variantEquivalence : CABARel.{u}ᵒᵖ ≌ CABARel.{u} where
  functor := variantFunctor
  inverse := variantOpFunctor
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun {X Y} R ↦ by
    apply Quiver.Hom.unop_inj
    apply CABARel.Hom.ext
    change leRel Y.unop ○ R.unop.rel = variantRel (variantRel R.unop.rel) ○ leRel X.unop
    rw [R.unop.isDirectionallyAtomic.bimodule.leRel_comp,
      variantRel_variantRel R.unop.isDirectionallyAtomic,
      R.unop.isDirectionallyAtomic.bimodule.comp_leRel])
  counitIso := NatIso.ofComponents (fun B ↦ Iso.refl B) (fun {B B'} R ↦ by
    apply CABARel.Hom.ext
    change variantRel (variantRel R.rel) ○ leRel B' = leRel B ○ R.rel
    rw [variantRel_variantRel R.isDirectionallyAtomic,
      R.isDirectionallyAtomic.bimodule.comp_leRel,
      R.isDirectionallyAtomic.bimodule.leRel_comp])
  functor_unitIso_comp X := by
    apply CABARel.Hom.ext
    change variantRel (leRel X.unop) ○ leRel X.unop = leRel X.unop
    rw [variantRel_leRel, (isDirectionallyAtomic_leRel X.unop).bimodule.comp_leRel]

/-- `variantFunctor` is an equivalence of categories (`main.tex:1310-1312`). -/
instance variantFunctor_isEquivalence : variantFunctor.{u}.IsEquivalence :=
  variantEquivalence.isEquivalence_functor

/-! ## Cosimulatory and Bisimulatory Relations -/

/-- **Lemma (`lemma:cosim-black`, `lemma:cosimulatory`, `main.tex:1331-1347`)**: For a relation
`Q : SetRel X Y` between Kripke frames `(X, R)` and `(Y, S)`, the following are equivalent:
1. `Q` is a cosimulation;
2. `B ~[(L(Q))•] A → ◆_S(B) ~[(L(Q))•] ◆_R(A)` for all `B, A`;
3. `B ~[(L(Q))•] □_R(A) → ◆_S(B) ~[(L(Q))•] A` for all `B, A`. -/
theorem isCosimulation_tfae {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (Q : SetRel X Y) :
    List.TFAE
      [ IsCosimulation R S Q
      , ∀ (B : Set Y) (A : Set X),
          B ~[variantRel (lowerRel Q)] A →
            frameDiamond S B ~[variantRel (lowerRel Q)] frameDiamond R A
      , ∀ (B : Set Y) (A : Set X),
          B ~[variantRel (lowerRel Q)] frameBox R A →
            frameDiamond S B ~[variantRel (lowerRel Q)] A
      ] := by
  simpa only [isCosimulation_iff, variantRel_lowerRel] using isSimulation_tfae S R Q.inv

/-- Equivalence (i) ↔ (ii) of `lemma:cosim-black` (`main.tex:1331-1338`). -/
theorem isCosimulation_iff_variantRel_diamond {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (Q : SetRel X Y) :
    IsCosimulation R S Q ↔
      ∀ (B : Set Y) (A : Set X),
        B ~[variantRel (lowerRel Q)] A →
          frameDiamond S B ~[variantRel (lowerRel Q)] frameDiamond R A := by
  simpa only [isCosimulation_iff, variantRel_lowerRel] using
    isSimulation_iff_lowerRel_diamond S R Q.inv

/-- Equivalence (i) ↔ (iii) of `lemma:cosimulatory` (`main.tex:1331-1342`). -/
theorem isCosimulation_iff_variantRel_box {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (Q : SetRel X Y) :
    IsCosimulation R S Q ↔
      ∀ (B : Set Y) (A : Set X),
        B ~[variantRel (lowerRel Q)] frameBox R A →
          frameDiamond S B ~[variantRel (lowerRel Q)] A := by
  simpa only [isCosimulation_iff, variantRel_lowerRel] using
    isSimulation_iff_lowerRel_box S R Q.inv

/-- **Definition (`main.tex:1349-1360`)**: A *cosimulatory relation* `Q : SetRel B B'` between
CABAOs is a directionally atomic relation whose variant satisfies
`Y ~[Q•] □_B(X) → ◆_{B'}(Y) ~[Q•] X`. -/
structure IsCosimulatory (B B' : CABAOObj.{u}) (Q : SetRel B B') : Prop where
  /-- `Q` is directionally atomic. -/
  isDirectionallyAtomic : IsDirectionallyAtomic Q
  /-- Cosimulatory law on `variantRel Q`. -/
  cosimulatory : ∀ ⦃Y : B'⦄ ⦃X : B⦄, Y ~[variantRel Q] B.box X → B'.diamond Y ~[variantRel Q] X

/-- A directionally atomic relation is cosimulatory iff its variant is simulatory
(`main.tex:1443`). -/
theorem isCosimulatory_iff_variantRel_isSimulatory {B B' : CABAOObj.{u}} {Q : SetRel B B'} :
    IsCosimulatory B B' Q ↔
      IsDirectionallyAtomic Q ∧ IsSimulatory B' B (variantRel Q) := by
  constructor
  · intro hQ
    exact ⟨hQ.isDirectionallyAtomic, isDirectionallyAtomic_variantRel Q, hQ.cosimulatory⟩
  · rintro ⟨hDA, hSim⟩
    exact ⟨hDA, hSim.simulatory⟩

/-- **Proposition (`proposition:cosimulatory-compose`, `main.tex:1365-1375`)**: The relational
composition of two cosimulatory relations is cosimulatory. -/
theorem IsCosimulatory.comp {B B' B'' : CABAOObj.{u}}
    {R : SetRel B B'} {S : SetRel B' B''}
    (hR : IsCosimulatory B B' R) (hS : IsCosimulatory B' B'' S) :
    IsCosimulatory B B'' (R ○ S) where
  isDirectionallyAtomic := hR.isDirectionallyAtomic.comp hS.isDirectionallyAtomic
  cosimulatory Z X hZX := by
    rw [variantRel_comp hR.isDirectionallyAtomic hS.isDirectionallyAtomic] at hZX ⊢
    have hSimS : IsSimulatory B'' B' (variantRel S) :=
      (isCosimulatory_iff_variantRel_isSimulatory.mp hS).2
    have hSimR : IsSimulatory B' B (variantRel R) :=
      (isCosimulatory_iff_variantRel_isSimulatory.mp hR).2
    exact (hSimS.comp hSimR).simulatory hZX

/-- The order identity `≤` on any CABAO is cosimulatory. -/
theorem isCosimulatory_leRel (B : CABAOObj.{u}) : IsCosimulatory B B (leRel B) where
  isDirectionallyAtomic := isDirectionallyAtomic_leRel B
  cosimulatory _ _ hYX := by
    rw [variantRel_leRel] at hYX ⊢
    exact mem_leRel.mpr (B.diamond_box_gc.le_iff_le.mpr (mem_leRel.mp hYX))

/-- **Definition (`main.tex:1377`)**: A relation `Q : SetRel B B'` between CABAOs is
*bisimulatory* iff it is both simulatory and cosimulatory. -/
structure IsBisimulatory (B B' : CABAOObj.{u}) (Q : SetRel B B') : Prop where
  /-- `Q` is simulatory. -/
  isSimulatory : IsSimulatory B B' Q
  /-- `Q` is cosimulatory. -/
  isCosimulatory : IsCosimulatory B B' Q

theorem IsBisimulatory.isDirectionallyAtomic {B B' : CABAOObj.{u}} {Q : SetRel B B'}
    (hQ : IsBisimulatory B B' Q) : IsDirectionallyAtomic Q :=
  hQ.isSimulatory.isDirectionallyAtomic

theorem IsBisimulatory.comp {B B' B'' : CABAOObj.{u}}
    {R : SetRel B B'} {S : SetRel B' B''}
    (hR : IsBisimulatory B B' R) (hS : IsBisimulatory B' B'' S) :
    IsBisimulatory B B'' (R ○ S) :=
  ⟨hR.isSimulatory.comp hS.isSimulatory, hR.isCosimulatory.comp hS.isCosimulatory⟩

theorem isBisimulatory_leRel (B : CABAOObj.{u}) : IsBisimulatory B B (leRel B) :=
  ⟨isSimulatory_leRel B, isCosimulatory_leRel B⟩

/-! ## Category `CABAOBisim` and Relational Thomason Duality -/

/-- The category `CABAOBisim` of CABAOs and bisimulatory relations (`main.tex:1378-1380`). -/
@[ext]
structure CABAOBisim : Type (u + 1) where
  /-- Construct an object of `CABAOBisim` from a `CABAOObj`. -/
  of ::
  /-- The underlying CABAO object. -/
  toObj : CABAOObj.{u}

namespace CABAOBisim

instance : CoeSort CABAOBisim.{u} (Type u) :=
  ⟨fun B ↦ B.toObj.carrier⟩

instance (B : CABAOBisim.{u}) : CompleteAtomicBooleanAlgebra B :=
  B.toObj.str

/-- Morphisms in `CABAOBisim` are bisimulatory relations. -/
@[ext]
structure Hom (B B' : CABAOBisim.{u}) : Type u where
  /-- The underlying relation between CABAO carriers. -/
  rel : SetRel B B'
  /-- Proof that `rel` is bisimulatory. -/
  isBisimulatory : IsBisimulatory B.toObj B'.toObj rel

instance : Category.{u} CABAOBisim.{u} where
  Hom := Hom
  id B := ⟨leRel B, isBisimulatory_leRel B.toObj⟩
  comp f g := ⟨f.rel ○ g.rel, f.isBisimulatory.comp g.isBisimulatory⟩
  id_comp f := Hom.ext f.isBisimulatory.isDirectionallyAtomic.bimodule.leRel_comp
  comp_id f := Hom.ext f.isBisimulatory.isDirectionallyAtomic.bimodule.comp_leRel
  assoc f g h := Hom.ext (SetRel.comp_assoc f.rel g.rel h.rel)

@[simp]
lemma rel_id (B : CABAOBisim.{u}) : (𝟙 B : B ⟶ B).rel = leRel B :=
  rfl

@[simp]
lemma rel_comp {B B' B'' : CABAOBisim.{u}} (f : B ⟶ B') (g : B' ⟶ B'') :
    (f ≫ g).rel = f.rel ○ g.rel :=
  rfl

end CABAOBisim

/-- If `Q` is a bisimulation between Kripke frames, then `lowerRel Q` is bisimulatory. -/
theorem isBisimulatory_lowerRel {F G : KripkeFrm.{u}} {Q : SetRel F G}
    (hQ : IsBisimulation F.rel G.rel Q) :
    IsBisimulatory (CABAOObj.ofKripkeFrm F) (CABAOObj.ofKripkeFrm G) (lowerRel Q) where
  isSimulatory := isSimulatory_lowerRel hQ.isSimulation
  isCosimulatory :=
    { isDirectionallyAtomic := isDirectionallyAtomic_lowerRel Q
      cosimulatory := fun B A hBA ↦ by
        let B₀ : Set G := B
        let A₀ : Set F := A
        change (CABAOObj.ofKripkeFrm G).diamond B₀ ~[variantRel (lowerRel Q)] A₀
        rw [CABAOObj.ofKripkeFrm_diamond]
        exact (isCosimulation_iff_variantRel_box F.rel G.rel Q).mp hQ.isCosimulation B₀ A₀ hBA }

/-- **Lemma (`main.tex:1385-1387`)**: The lower lifting `L` is a functor
`FrmBisim.{u} ⥤ CABAOBisim.{u}`. -/
@[expose]
def lowerBisimFunctor : FrmBisim.{u} ⥤ CABAOBisim.{u} where
  obj F := CABAOBisim.of (CABAOObj.ofKripkeFrm F.toKripkeFrm)
  map Q := ⟨lowerRel Q.rel, isBisimulatory_lowerRel Q.isBisimulation⟩
  map_id F := CABAOBisim.Hom.ext (lowerRel_id F)
  map_comp Q₁ Q₂ := CABAOBisim.Hom.ext (lowerRel_comp Q₁.rel Q₂.rel)

@[simp]
theorem lowerBisimFunctor_map_rel {F G : FrmBisim.{u}} (Q : F ⟶ G) :
    (lowerBisimFunctor.map Q).rel = lowerRel Q.rel :=
  rfl

/-- **Lemma (`main.tex:1395-1397`)**: `L : FrmBisim ⥤ CABAOBisim` is faithful. -/
instance lowerBisimFunctor_faithful : lowerBisimFunctor.{u}.Faithful where
  map_injective {F G} Q₁ Q₂ h := by
    apply FrmBisim.Hom.ext
    ext ⟨x, y⟩
    have hRel : lowerRel Q₁.rel = lowerRel Q₂.rel := congrArg CABAOBisim.Hom.rel h
    rw [← singleton_mem_lowerRel_singleton (R := Q₁.rel), hRel, singleton_mem_lowerRel_singleton]

/-- Every bisimulatory relation `Q : (P(X), □_R) ↛ (P(Y), □_S)` is `lowerRel T` for a bisimulation
`T : (X, R) ↛ (Y, S)` (`lem:lower-CABAOBISIM-full`, `main.tex:1402-1407`). -/
theorem exists_lowerRel_of_isBisimulatory {F G : KripkeFrm.{u}}
    {Q : SetRel (Set F) (Set G)}
    (hQ : IsBisimulatory (CABAOObj.ofKripkeFrm F) (CABAOObj.ofKripkeFrm G) Q) :
    ∃ T : SetRel F G, IsBisimulation F.rel G.rel T ∧ lowerRel T = Q := by
  obtain ⟨T, hTsim, hTeq⟩ := exists_lowerRel_of_isSimulatory hQ.isSimulatory
  refine ⟨T, isBisimulation_iff.mpr ⟨hTsim, ?_⟩, hTeq⟩
  refine (isCosimulation_iff_variantRel_box F.rel G.rel T).mpr fun B A hBA ↦ ?_
  rw [hTeq] at hBA ⊢
  have hcos : (CABAOObj.ofKripkeFrm G).diamond B ~[variantRel Q] A :=
    hQ.isCosimulatory.cosimulatory (Y := B) (X := A) hBA
  rwa [CABAOObj.ofKripkeFrm_diamond] at hcos

/-- **Lemma (`lem:lower-CABAOBISIM-full`, `main.tex:1402-1407`)**: `L : FrmBisim ⥤ CABAOBisim` is
full. -/
instance lowerBisimFunctor_full : lowerBisimFunctor.{u}.Full where
  map_surjective {F G} Q := by
    obtain ⟨T, hTbisim, hTeq⟩ := exists_lowerRel_of_isBisimulatory Q.isBisimulatory
    exact ⟨⟨T, hTbisim⟩, CABAOBisim.Hom.ext hTeq⟩

/-- Restricting a bisimulatory relation between CABAOs to atoms yields a bisimulation between
their atom Kripke frames. -/
theorem isBisimulation_restrict_atoms {B B' : CABAOObj.{u}} {Q : SetRel B B'}
    (hQ : IsBisimulatory B B' Q) :
    IsBisimulation B.atomRel B'.atomRel
      {p : AtomType B × AtomType B' | p.1.1 ~[Q] p.2.1} := by
  refine isBisimulation_iff.mpr ⟨isSimulation_restrict_atoms hQ.isSimulatory, ?_⟩
  have hSimVar : IsSimulatory B' B (variantRel Q) :=
    (isCosimulatory_iff_variantRel_isSimulatory.mp hQ.isCosimulatory).2
  have hAtomSim := isSimulation_restrict_atoms hSimVar
  have hEq :
      {p : AtomType B' × AtomType B | p.1.1 ~[variantRel Q] p.2.1} =
        SetRel.inv ({p : AtomType B × AtomType B' | p.1.1 ~[Q] p.2.1} :
          SetRel (AtomType B) (AtomType B')) := by
    ext ⟨b, a⟩
    change b.1 ~[variantRel Q] a.1 ↔ a.1 ~[Q] b.1
    constructor
    · intro h
      obtain ⟨a₀, ha₀Atom, ha₀a, ha₀b⟩ := h b.1 b.2 le_rfl
      have hEq : a₀ = a.1 := (a.2.le_iff_eq ha₀Atom.ne_bot).mp ha₀a
      exact hEq ▸ ha₀b
    · intro hab b₀ hb₀ hb₀b
      have hEq : b₀ = b.1 := (b.2.le_iff_eq hb₀.ne_bot).mp hb₀b
      exact ⟨a.1, a.2, le_rfl, hEq ▸ hab⟩
  rw [isCosimulation_iff, ← hEq]
  exact hAtomSim

/-- The atoms pseudo-inverse functor `At : CABAOBisim.{u} ⥤ FrmBisim.{u}`. -/
@[expose]
def cabaobisimAtomsFunctor : CABAOBisim.{u} ⥤ FrmBisim.{u} where
  obj B := FrmBisim.of B.toObj.atomFrame
  map {B B'} Q :=
    ⟨{p : AtomType B × AtomType B' | p.1.1 ~[Q.rel] p.2.1},
      isBisimulation_restrict_atoms Q.isBisimulatory⟩
  map_id B := by
    apply FrmBisim.Hom.ext
    ext ⟨a, b⟩
    change a.1 ~[leRel B] b.1 ↔ a = b
    rw [mem_leRel, b.2.le_iff_eq a.2.ne_bot]
    exact Subtype.ext_iff.symm
  map_comp {B B' B''} R S := by
    apply FrmBisim.Hom.ext
    ext ⟨a, c⟩
    constructor
    · rintro ⟨y, hay, hyc⟩
      obtain ⟨y', hy'Atom, hy'le, hay'⟩ :=
        R.isBisimulatory.isDirectionallyAtomic.atomicFounded.apply a.2 hay
      exact ⟨⟨y', hy'Atom⟩, hay',
        S.isBisimulatory.isDirectionallyAtomic.bimodule.apply hy'le hyc le_rfl⟩
    · rintro ⟨b, hab, hbc⟩
      exact ⟨b.1, hab, hbc⟩

/-- `variantRel R_B = R_B⁻¹` (`lemma:lower-frmbisim-dense`, `main.tex:1431-1437`). -/
theorem variantRel_toPowersetAtoms (B : CABAOObj.{u}) :
    variantRel {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)} =
      {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2} := by
  ext ⟨X, x⟩
  constructor
  · intro h
    refine sSup_le ?_
    rintro _ ⟨c, hcX, rfl⟩
    obtain ⟨a, haAtom, hax, hac⟩ :=
      h {c} (Set.isAtom_singleton c) (Set.singleton_subset_iff.mpr hcX)
    change a ≤ sSup (Subtype.val '' ({c} : Set (AtomType B))) at hac
    rw [Set.image_singleton, sSup_singleton] at hac
    have hEq : a = c.1 := (c.2.le_iff_eq haAtom.ne_bot).mp hac
    exact hEq ▸ hax
  · intro h A hAAtom hAX
    obtain ⟨c, rfl⟩ := Set.isAtom_iff.mp hAAtom
    have hcX : c ∈ X := Set.singleton_subset_iff.mp hAX
    refine ⟨c.1, c.2, (le_sSup (Set.mem_image_of_mem Subtype.val hcX)).trans h, ?_⟩
    change c.1 ≤ sSup (Subtype.val '' ({c} : Set (AtomType B)))
    rw [Set.image_singleton, sSup_singleton]

/-- `variantRel R_B⁻¹ = R_B` (`lemma:lower-frmbisim-dense`, `main.tex:1439-1441`). -/
theorem variantRel_fromPowersetAtoms (B : CABAOObj.{u}) :
    variantRel {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2} =
      {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)} := by
  rw [← variantRel_toPowersetAtoms B]
  have hDA : IsDirectionallyAtomic
      {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)} := by
    rw [← cabaRelToPowersetAtoms_rel (CABARel.of B)]
    exact (cabaRelToPowersetAtoms (CABARel.of B)).isDirectionallyAtomic
  exact variantRel_variantRel hDA

/-- `R_B` is bisimulatory (`lemma:lower-frmbisim-dense`, `main.tex:1420-1446`). -/
theorem isBisimulatory_toPowersetAtoms (B : CABAOObj.{u}) :
    IsBisimulatory B (CABAOObj.ofKripkeFrm B.atomFrame)
      {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)} where
  isSimulatory := isSimulatory_toPowersetAtoms B
  isCosimulatory :=
    isCosimulatory_iff_variantRel_isSimulatory.mpr
      ⟨(isSimulatory_toPowersetAtoms B).isDirectionallyAtomic,
        by
          have hv :
              variantRel (B := B.carrier) (B' := (CABAOObj.ofKripkeFrm B.atomFrame).carrier)
                {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)} =
              {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2} :=
            variantRel_toPowersetAtoms B
          rw [hv]
          exact isSimulatory_fromPowersetAtoms B⟩

/-- `R_B⁻¹` is bisimulatory (`lemma:lower-frmbisim-dense`, `main.tex:1420-1446`). -/
theorem isBisimulatory_fromPowersetAtoms (B : CABAOObj.{u}) :
    IsBisimulatory (CABAOObj.ofKripkeFrm B.atomFrame) B
      {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2} where
  isSimulatory := isSimulatory_fromPowersetAtoms B
  isCosimulatory :=
    isCosimulatory_iff_variantRel_isSimulatory.mpr
      ⟨(isSimulatory_fromPowersetAtoms B).isDirectionallyAtomic,
        by
          have hv :
              variantRel (B := (CABAOObj.ofKripkeFrm B.atomFrame).carrier) (B' := B.carrier)
                {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2} =
              {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)} :=
            variantRel_fromPowersetAtoms B
          rw [hv]
          exact isSimulatory_toPowersetAtoms B⟩

/-- Explicit isomorphism `B ≅ lowerBisimFunctor.obj (FrmBisim.of B.toObj.atomFrame)` in
`CABAOBisim` (`lemma:lower-frmbisim-dense`, `main.tex:1420-1446`). -/
@[expose]
def cabaobisimIsoPowersetAtoms (B : CABAOBisim.{u}) :
    B ≅ lowerBisimFunctor.obj (FrmBisim.of B.toObj.atomFrame) where
  hom := ⟨{p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)},
    isBisimulatory_toPowersetAtoms B.toObj⟩
  inv := ⟨{p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2},
    isBisimulatory_fromPowersetAtoms B.toObj⟩
  hom_inv_id := CABAOBisim.Hom.ext (toPowersetAtoms_comp_fromPowersetAtoms B)
  inv_hom_id := CABAOBisim.Hom.ext (fromPowersetAtoms_comp_toPowersetAtoms B)

/-- **Lemma (`lemma:lower-frmbisim-dense`, `main.tex:1416-1419`)**: `L : FrmBisim ⥤ CABAOBisim` is
essentially surjective. -/
instance lowerBisimFunctor_essSurj : lowerBisimFunctor.{u}.EssSurj where
  mem_essImage B := ⟨FrmBisim.of B.toObj.atomFrame, ⟨(cabaobisimIsoPowersetAtoms B).symm⟩⟩

/-- Unit isomorphism `𝟭 FrmBisim ≅ lowerBisimFunctor ⋙ cabaobisimAtomsFunctor`. -/
noncomputable def relThomasonBisimUnitIso :
    𝟭 FrmBisim.{u} ≅ lowerBisimFunctor.{u} ⋙ cabaobisimAtomsFunctor.{u} :=
  NatIso.ofComponents
    (fun F ↦ FrmBisim.isoOfEquiv (setAtomEquiv F) (CABAOObj.setAtomEquiv_rel_iff F.toKripkeFrm))
    (fun Q ↦ FrmBisim.Hom.ext (setAtomEquiv_graph_naturality Q.rel))

/-- Counit isomorphism `cabaobisimAtomsFunctor ⋙ lowerBisimFunctor ≅ 𝟭 CABAOBisim`. -/
def relThomasonBisimCounitIso :
    cabaobisimAtomsFunctor.{u} ⋙ lowerBisimFunctor.{u} ≅ 𝟭 CABAOBisim.{u} :=
  NatIso.ofComponents
    (fun B ↦ (cabaobisimIsoPowersetAtoms B).symm)
    (fun Q ↦ CABAOBisim.Hom.ext
      (lowerRel_restrict_atoms_comp_fromPowersetAtoms Q.isBisimulatory.isDirectionallyAtomic))

/-- **Theorem (`main.tex:1450-1452`)**: `FrmBisim.{u} ≌ CABAOBisim.{u}`. -/
noncomputable def frmBisimEquivCABAOBisim : FrmBisim.{u} ≌ CABAOBisim.{u} :=
  CategoryTheory.Equivalence.mk
    lowerBisimFunctor cabaobisimAtomsFunctor relThomasonBisimUnitIso relThomasonBisimCounitIso

/-- `lowerBisimFunctor` is an equivalence of categories. -/
instance lowerBisimFunctor_isEquivalence : lowerBisimFunctor.{u}.IsEquivalence :=
  frmBisimEquivCABAOBisim.isEquivalence_functor

/-- **Theorem (Relational Thomason duality, `theorem:rel-thomason-bisim`, `main.tex:1457-1460`)**:
`FrmBisim.{u}ᵒᵖ ≌ CABAOBisim.{u}`, obtained by composing `lowerBisimFunctor` with the formal
duality `FrmBisim.opEquivalence.symm : FrmBisimᵒᵖ ≌ FrmBisim`. -/
noncomputable def relationalThomasonDuality : FrmBisim.{u}ᵒᵖ ≌ CABAOBisim.{u} :=
  FrmBisim.opEquivalence.symm.trans frmBisimEquivCABAOBisim

/-! ## Extension of Thomason Duality (Diagram 2) -/

/-- The relation `j(f*)` associated to a `CABAO` morphism `f* : B ⟶ B'`, defined by
`b ~[j(f*)] b' ↔ b ≤ f_!(b')` (`main.tex:1475-1479`). -/
noncomputable def cabaoHomToRel {B B' : CABAO.{u}} (f : B ⟶ B') : SetRel B B' :=
  cabaHomToRel (B := B.toCABA) (B' := B'.toCABA) (CABA.ofHom f.hom)

theorem mem_cabaoHomToRel {B B' : CABAO.{u}} {f : B ⟶ B'} {b : B} {b' : B'} :
    b ~[cabaoHomToRel f] b' ↔ b ≤ leftAdjointOfSInfHom f.hom.tosInfHom b' := by
  have hAdj : CABA.leftAdjoint (CABA.ofHom f.hom) b' =
      leftAdjointOfSInfHom f.hom.tosInfHom b' :=
    (CABA.leftAdjoint_gc (CABA.ofHom f.hom)).l_unique
      (galoisConnection_leftAdjointOfSInfHom f.hom.tosInfHom) fun _ ↦ rfl
  exact (mem_cabaHomToRel (B := B.toCABA) (B' := B'.toCABA) (f := CABA.ofHom f.hom)).trans
    (iff_of_eq (congrArg (b ≤ ·) hAdj))

/-- Variant of `j(f*)` (`main.tex:1503-1508`): `b ~[j(f*)•] a ↔ b ≤ f*(a)`. -/
theorem variantRel_cabaoHomToRel {B B' : CABAO.{u}} (f : B ⟶ B') :
    variantRel (cabaoHomToRel f) = {p : B' × B | p.1 ≤ f.hom p.2} := by
  have hgc : GaloisConnection (leftAdjointOfSInfHom f.hom.tosInfHom) f.hom :=
    galoisConnection_leftAdjointOfSInfHom f.hom.tosInfHom
  ext ⟨b, a⟩
  constructor
  · intro h
    change b ≤ f.hom a
    rw [BooleanAlgebra.le_iff_atom_le_imp]
    intro y hy hyb
    obtain ⟨x, hxAtom, hxa, hxy⟩ := h y hy hyb
    have hxy' : x ≤ leftAdjointOfSInfHom f.hom.tosInfHom y := mem_cabaoHomToRel.mp hxy
    have hfAtom : IsAtom (leftAdjointOfSInfHom f.hom.tosInfHom y) := leftAdjoint_isAtom f.hom hy
    have hEq : x = leftAdjointOfSInfHom f.hom.tosInfHom y :=
      (hfAtom.le_iff_eq hxAtom.ne_bot).mp hxy'
    exact hgc.le_iff_le.mp (hEq ▸ hxa)
  · intro h y hy hyb
    have hle : leftAdjointOfSInfHom f.hom.tosInfHom y ≤ a :=
      hgc.le_iff_le.mpr (hyb.trans h)
    exact ⟨leftAdjointOfSInfHom f.hom.tosInfHom y, leftAdjoint_isAtom f.hom hy, hle,
      mem_cabaoHomToRel.mpr le_rfl⟩

/-- `j(f*)` is bisimulatory for any `CABAO` morphism `f*` (`main.tex:1485-1512`). -/
theorem isBisimulatory_cabaoHomToRel {B B' : CABAO.{u}} (f : B ⟶ B') :
    IsBisimulatory B.toObj B'.toObj (cabaoHomToRel f) where
  isSimulatory :=
    { isDirectionallyAtomic :=
        isDirectionallyAtomic_cabaHomToRel (B := B.toCABA) (B' := B'.toCABA) (CABA.ofHom f.hom)
      simulatory := fun x y hxy ↦ by
        have hmate := (CABAOObj.mate_box_eq_iff_diamond_eq f.hom).mp f.map_box
        rw [mem_cabaoHomToRel] at hxy ⊢
        calc B.toObj.diamond x
            ≤ B.toObj.diamond (leftAdjointOfSInfHom f.hom.tosInfHom (B'.toObj.box y)) :=
              B.toObj.diamond_mono hxy
          _ = leftAdjointOfSInfHom f.hom.tosInfHom (B'.toObj.diamond (B'.toObj.box y)) :=
              (hmate (B'.toObj.box y)).symm
          _ ≤ leftAdjointOfSInfHom f.hom.tosInfHom y :=
              leftAdjointOfSInfHom_mono f.hom.tosInfHom (B'.toObj.diamond_box_gc.l_u_le y) }
  isCosimulatory :=
    { isDirectionallyAtomic :=
        isDirectionallyAtomic_cabaHomToRel (B := B.toCABA) (B' := B'.toCABA) (CABA.ofHom f.hom)
      cosimulatory := fun b a hba ↦ by
        rw [variantRel_cabaoHomToRel f] at hba ⊢
        change b ≤ f.hom (B.toObj.box a) at hba
        rw [f.map_box a] at hba
        exact B'.toObj.diamond_box_gc.le_iff_le.mpr hba }

/-- The embedding functor `j : CABAO.{u} ⥤ CABAOBisim.{u}` (`main.tex:1475-1513`). -/
@[expose]
noncomputable def cabaoToCABAOBisim : CABAO.{u} ⥤ CABAOBisim.{u} where
  obj B := CABAOBisim.of B.toObj
  map f := ⟨cabaoHomToRel f, isBisimulatory_cabaoHomToRel f⟩
  map_id B := by
    apply CABAOBisim.Hom.ext
    ext ⟨x, y⟩
    simp only [CABAOBisim.rel_id, mem_leRel, mem_cabaoHomToRel, CABAO.hom_id]
    exact by
      change x ≤ leftAdjointOfSInfHom (sInfHom.id B) y ↔ x ≤ y
      rw [leftAdjointOfSInfHom_id]
  map_comp f g := by
    apply CABAOBisim.Hom.ext
    ext ⟨x, z⟩
    constructor
    · intro hxz
      rw [mem_cabaoHomToRel] at hxz
      change x ≤ leftAdjointOfSInfHom (g.hom.tosInfHom.comp f.hom.tosInfHom) z at hxz
      rw [leftAdjointOfSInfHom_comp] at hxz
      exact ⟨leftAdjointOfSInfHom g.hom.tosInfHom z, mem_cabaoHomToRel.mpr hxz,
        mem_cabaoHomToRel.mpr le_rfl⟩
    · rintro ⟨y, hxy, hyz⟩
      rw [mem_cabaoHomToRel] at hxy hyz ⊢
      change x ≤ leftAdjointOfSInfHom (g.hom.tosInfHom.comp f.hom.tosInfHom) z
      rw [leftAdjointOfSInfHom_comp]
      exact hxy.trans (leftAdjointOfSInfHom_mono f.hom.tosInfHom hyz)

/-- **Lemma (`main.tex:1481-1483`)**: `j : CABAO ⥤ CABAOBisim` is faithful. -/
instance cabaoToCABAOBisim_faithful : cabaoToCABAOBisim.{u}.Faithful where
  map_injective {B B'} f g h := by
    have hRel : cabaoHomToRel f = cabaoHomToRel g := congrArg CABAOBisim.Hom.rel h
    have hAdj : ∀ y : B',
        leftAdjointOfSInfHom f.hom.tosInfHom y = leftAdjointOfSInfHom g.hom.tosInfHom y :=
      fun y ↦ by
        apply le_antisymm
        · have h1 : leftAdjointOfSInfHom f.hom.tosInfHom y ~[cabaoHomToRel f] y :=
            mem_cabaoHomToRel.mpr le_rfl
          rw [hRel, mem_cabaoHomToRel] at h1
          exact h1
        · have h2 : leftAdjointOfSInfHom g.hom.tosInfHom y ~[cabaoHomToRel g] y :=
            mem_cabaoHomToRel.mpr le_rfl
          rw [← hRel, mem_cabaoHomToRel] at h2
          exact h2
    ext x
    exact (galoisConnection_leftAdjointOfSInfHom f.hom.tosInfHom).u_unique
      (galoisConnection_leftAdjointOfSInfHom g.hom.tosInfHom) hAdj

/-- **Lemma (`main.tex:1481-1483`)**: `j : CABAO ⥤ CABAOBisim` is injective-on-objects. -/
theorem cabaoToCABAOBisim_obj_injective : Function.Injective cabaoToCABAOBisim.{u}.obj := by
  rintro ⟨B₁⟩ ⟨B₂⟩ h
  cases h
  rfl

/-- The graph embedding functor `Gr : FrmOpen.{u} ⥤ FrmBisim.{u}` (`main.tex:1515-1527`). -/
@[expose]
def frmOpenGraphFunctor : FrmOpen.{u} ⥤ FrmBisim.{u} where
  obj F := FrmBisim.of F.toKripkeFrm
  map f := ⟨f.toFun.graph, (isBisimulation_graph_iff_isOpenFrameHom _ _ _).mpr f.isOpen⟩
  map_id _ := FrmBisim.Hom.ext Function.graph_id
  map_comp f g := FrmBisim.Hom.ext (Function.graph_comp g.toFun f.toFun)

/-- **Lemma (`main.tex:1519-1522`)**: `Gr : FrmOpen ⥤ FrmBisim` is faithful. -/
instance frmOpenGraphFunctor_faithful : frmOpenGraphFunctor.{u}.Faithful where
  map_injective {F G} f g h := by
    have hGr : f.toFun.graph = g.toFun.graph := congrArg FrmBisim.Hom.rel h
    exact FrmOpen.Hom.ext (Function.graph_injective hGr)

/-- **Lemma (`main.tex:1519-1522`)**: `Gr : FrmOpen ⥤ FrmBisim` is injective-on-objects. -/
theorem frmOpenGraphFunctor_obj_injective : Function.Injective frmOpenGraphFunctor.{u}.obj := by
  rintro ⟨F₁⟩ ⟨F₂⟩ h
  cases h
  rfl

/-- **Diagram (2) (`diagram:relthomason-extends-thomason-open`, `main.tex:1465-1472, 1529-1530`)**:
Relational Thomason duality extends Thomason duality strictly on objects and morphisms:
`frmOpenPowersetFunctor ⋙ cabaoToCABAOBisim =
  frmOpenGraphFunctor.op ⋙ FrmBisim.unopFunctor ⋙ lowerBisimFunctor`. -/
theorem relThomason_extends_thomason :
    frmOpenPowersetFunctor.{u} ⋙ cabaoToCABAOBisim.{u} =
      frmOpenGraphFunctor.{u}.op ⋙ FrmBisim.unopFunctor.{u} ⋙ lowerBisimFunctor.{u} := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun {Y X} f ↦ ?_)
  refine heq_of_eq ?_
  apply CABAOBisim.Hom.ext
  ext ⟨A, B⟩
  let A₁ : frmOpenPowersetFunctor.obj Y := A
  let B₁ : frmOpenPowersetFunctor.obj X := B
  have hL : A₁ ~[cabaoHomToRel (frmOpenPowersetFunctor.map f)] B₁ ↔
      A₁ ≤ leftAdjointOfSInfHom (frmOpenPowersetFunctor.map f).hom.tosInfHom B₁ :=
    mem_cabaoHomToRel
  let A₀ : Set Y.unop.toKripkeFrm := A
  let B₀ : Set X.unop.toKripkeFrm := B
  have hAdj : leftAdjointOfSInfHom (CompleteLatticeHom.setPreimage f.unop.toFun).tosInfHom B₀ =
      f.unop.toFun '' B₀ :=
    leftAdjoint_setPreimage_eq_image f.unop.toFun B₀
  change A₁ ~[cabaoHomToRel (frmOpenPowersetFunctor.map f)] B₁ ↔
    A₀ ~[lowerRel f.unop.toFun.graph.inv] B₀
  rw [hL, mem_lowerRel]
  change A₀ ≤ leftAdjointOfSInfHom (CompleteLatticeHom.setPreimage f.unop.toFun).tosInfHom B₀ ↔
    ∀ y ∈ A₀, ∃ x ∈ B₀, f.unop.toFun x = y
  rw [hAdj]
  constructor
  · intro h y hyA
    obtain ⟨x, hxB, hfx⟩ := h hyA
    exact ⟨x, hxB, hfx⟩
  · intro h y hyA
    obtain ⟨x, hxB, hfx⟩ := h y hyA
    exact ⟨x, hxB, hfx⟩

/-- Diagram (2) as a natural isomorphism of functors. -/
noncomputable def relThomason_extends_thomason_iso :
    frmOpenPowersetFunctor.{u} ⋙ cabaoToCABAOBisim.{u} ≅
      frmOpenGraphFunctor.{u}.op ⋙ FrmBisim.unopFunctor.{u} ⋙ lowerBisimFunctor.{u} :=
  eqToIso relThomason_extends_thomason

/-! ## Section 5.1: Modal Formal System Rules -/

section ModalFormalSystem

/-- Simulation `◆`-preservation rule (`main.tex:1541-1545`): if `Q` is a simulation and
`φ ~[L(Q)] ψ`, then `◆ φ ~[L(Q)] ◆ ψ`. -/
theorem simulates_diamond_diamond {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y}
    (hQ : IsSimulation R S Q) {φ : Set X} {ψ : Set Y}
    (h : φ ~[lowerRel Q] ψ) :
    frameDiamond R φ ~[lowerRel Q] frameDiamond S ψ :=
  (isSimulation_iff_lowerRel_diamond R S Q).mp hQ φ ψ h

/-- Simulation `□`-to-`◆` rule (`main.tex:1547-1551`): if `Q` is a simulation and
`φ ~[L(Q)] □ ψ`, then `◆ φ ~[L(Q)] ψ`. -/
theorem simulates_box_to_diamond {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y}
    (hQ : IsSimulation R S Q) {φ : Set X} {ψ : Set Y}
    (h : φ ~[lowerRel Q] frameBox S ψ) :
    frameDiamond R φ ~[lowerRel Q] ψ :=
  (isSimulation_iff_lowerRel_box R S Q).mp hQ φ ψ h

/-- Cosimulation `◆`-preservation rule (`main.tex:1557-1561`): if `Q` is a cosimulation and
`φ ~[L(Q†)] ψ`, then `◆ φ ~[L(Q†)] ◆ ψ`. -/
theorem cosimulates_diamond_diamond {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y}
    (hQ : IsCosimulation R S Q) {φ : Set Y} {ψ : Set X}
    (h : φ ~[lowerRel Q.inv] ψ) :
    frameDiamond S φ ~[lowerRel Q.inv] frameDiamond R ψ :=
  simulates_diamond_diamond (isCosimulation_iff.mp hQ) h

/-- Cosimulation `□`-to-`◆` rule (`main.tex:1563-1567`): if `Q` is a cosimulation and
`φ ~[L(Q†)] □ ψ`, then `◆ φ ~[L(Q†)] ψ`. -/
theorem cosimulates_box_to_diamond {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y}
    (hQ : IsCosimulation R S Q) {φ : Set Y} {ψ : Set X}
    (h : φ ~[lowerRel Q.inv] frameBox R ψ) :
    frameDiamond S φ ~[lowerRel Q.inv] ψ :=
  simulates_box_to_diamond (isCosimulation_iff.mp hQ) h

end ModalFormalSystem

end Papers.arxiv_2605_06533
