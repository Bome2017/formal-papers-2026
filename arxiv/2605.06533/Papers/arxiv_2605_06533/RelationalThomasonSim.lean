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

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2605_06533.ThomasonDuality

import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Tactic.TFAE

/-!
# Simulations, Simulatory Relations, and Relational Thomason Equivalence

This module formalizes the simulation half of Section 5 of Piotr Kozicki and Alex Kavvos,
*Relational Dualities and Bisimulation* (`arXiv:2605.06533`, `main.tex:1034-1249`):
simulations, cosimulations, bisimulations, the categories `FrmSim`, `FrmBisim`, and `CABAOSim`,
and the equivalence `FrmSim.{u} ≌ CABAOSim.{u}`. It also provides 1:1 bridge theorems connecting
Kripke-frame simulations and bisimulations with `Cslib.LTS.IsSimulation` and
`Cslib.LTS.IsBisimulation`.

## Main definitions

- `Papers.arxiv_2605_06533.IsSimulation`, `IsCosimulation`, `IsBisimulation`: simulations,
  cosimulations, and bisimulations between Kripke frames (`main.tex:1040-1051`).
- `Papers.arxiv_2605_06533.FrmSim`, `FrmBisim`: categories of Kripke frames with simulations
  and bisimulations (`main.tex:1073-1079`).
- `Papers.arxiv_2605_06533.FrmBisim.opEquivalence`: dagger self-duality
  `FrmBisim.{u} ≌ FrmBisim.{u}ᵒᵖ` (`main.tex:1076-1079`).
- `Papers.arxiv_2605_06533.IsSimulatory` and `CABAOSim`: simulatory relations between CABAOs
  and the category `CABAOSim` (`main.tex:1127-1167`).
- `Papers.arxiv_2605_06533.lowerSimFunctor` and `cabaosimAtomsFunctor`: the lower lifting
  functor `FrmSim.{u} ⥤ CABAOSim.{u}` and its atoms pseudo-inverse (`main.tex:1169-1204`).

## Main results

- `Papers.arxiv_2605_06533.isSimulation_tfae`: equivalence of simulation, `◆`-preservation
  under `lowerRel`, and the `□`/`◆` simulatory rule (`lemma:sim-black`, `lemma:simulatory`,
  `main.tex:1084-1125`).
- `Papers.arxiv_2605_06533.IsSimulatory.comp`: simulatory relations compose
  (`proposition:simulatory-compose`, `main.tex:1140-1150`).
- `Papers.arxiv_2605_06533.lowerSimFunctor_faithful`, `lowerSimFunctor_full`,
  `lowerSimFunctor_essSurj`: `lowerSimFunctor` is faithful, full, and essentially surjective
  (`lemma:lower-frmsim-faithful`, `lemma:lower-frmsim-full`, `lemma:lower-frmsim-dense`,
  `main.tex:1179-1239`).
- `Papers.arxiv_2605_06533.relationalThomasonSim`: `FrmSim.{u} ≌ CABAOSim.{u}`
  (`theorem:rel-thomason`, `main.tex:1243-1248`).
-/

public section

namespace Papers.arxiv_2605_06533

open CategoryTheory Opposite
open scoped SetRel

universe u v w

/-! ## Simulations, Cosimulations, and Bisimulations -/

section Simulations

/-- **Definition (`main.tex:1044-1046`)**: A relation `Q : SetRel X Y` between Kripke frames
`(X, R)` and `(Y, S)` is a *simulation* (forth condition) when `x ~[Q] y` and `x ~[R] x'` imply
there exists `y'` with `y ~[S] y'` and `x' ~[Q] y'`. -/
def IsSimulation {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (Q : SetRel X Y) : Prop :=
  ∀ ⦃x : X⦄ ⦃y : Y⦄ ⦃x' : X⦄, x ~[Q] y → x ~[R] x' → ∃ y' : Y, y ~[S] y' ∧ x' ~[Q] y'

theorem IsSimulation.apply {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y}
    (hQ : IsSimulation R S Q) {x : X} {y : Y} {x' : X}
    (hxy : x ~[Q] y) (hxx' : x ~[R] x') :
    ∃ y' : Y, y ~[S] y' ∧ x' ~[Q] y' :=
  hQ hxy hxx'

theorem isSimulation_of_forall {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y}
    (h : ∀ ⦃x : X⦄ ⦃y : Y⦄ ⦃x' : X⦄, x ~[Q] y → x ~[R] x' → ∃ y' : Y, y ~[S] y' ∧ x' ~[Q] y') :
    IsSimulation R S Q :=
  h

/-- **Definition (`main.tex:1047`)**: A relation `Q : SetRel X Y` is a *cosimulation* (back
condition) when `Q.inv` is a simulation from `(Y, S)` to `(X, R)`. -/
def IsCosimulation {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (Q : SetRel X Y) : Prop :=
  IsSimulation S R Q.inv

theorem isCosimulation_iff {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y} :
    IsCosimulation R S Q ↔ IsSimulation S R Q.inv :=
  Iff.rfl

/-- **Definition (`main.tex:1048-1049`)**: A relation `Q : SetRel X Y` is a *bisimulation* when
it is both a simulation and a cosimulation. -/
def IsBisimulation {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (Q : SetRel X Y) : Prop :=
  IsSimulation R S Q ∧ IsCosimulation R S Q

theorem isBisimulation_iff {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y} :
    IsBisimulation R S Q ↔ IsSimulation R S Q ∧ IsCosimulation R S Q :=
  Iff.rfl

theorem IsBisimulation.isSimulation {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y}
    (hQ : IsBisimulation R S Q) : IsSimulation R S Q :=
  hQ.1

theorem IsBisimulation.isCosimulation {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y}
    (hQ : IsBisimulation R S Q) : IsCosimulation R S Q :=
  hQ.2

theorem isSimulation_id {X : Type u} (R : SetRel X X) :
    IsSimulation R R SetRel.id := by
  rintro x y x' hxy hxx'
  have hEq : x = y := hxy
  subst hEq
  exact ⟨x', hxx', rfl⟩

theorem IsSimulation.comp {X : Type u} {Y : Type v} {Z : Type w}
    {R : SetRel X X} {S : SetRel Y Y} {T : SetRel Z Z}
    {Q₁ : SetRel X Y} {Q₂ : SetRel Y Z}
    (h₁ : IsSimulation R S Q₁) (h₂ : IsSimulation S T Q₂) :
    IsSimulation R T (Q₁ ○ Q₂) := by
  rintro x z x' ⟨y, hxy, hyz⟩ hxx'
  obtain ⟨y', hyy', hx'y'⟩ := h₁ hxy hxx'
  obtain ⟨z', hzz', hy'z'⟩ := h₂ hyz hyy'
  exact ⟨z', hzz', y', hx'y', hy'z'⟩

theorem isCosimulation_id {X : Type u} (R : SetRel X X) :
    IsCosimulation R R SetRel.id := by
  rw [IsCosimulation, SetRel.inv_id]
  exact isSimulation_id R

theorem IsCosimulation.comp {X : Type u} {Y : Type v} {Z : Type w}
    {R : SetRel X X} {S : SetRel Y Y} {T : SetRel Z Z}
    {Q₁ : SetRel X Y} {Q₂ : SetRel Y Z}
    (h₁ : IsCosimulation R S Q₁) (h₂ : IsCosimulation S T Q₂) :
    IsCosimulation R T (Q₁ ○ Q₂) := by
  rw [IsCosimulation, SetRel.inv_comp]
  exact IsSimulation.comp h₂ h₁

theorem isBisimulation_id {X : Type u} (R : SetRel X X) :
    IsBisimulation R R SetRel.id :=
  ⟨isSimulation_id R, isCosimulation_id R⟩

theorem IsBisimulation.comp {X : Type u} {Y : Type v} {Z : Type w}
    {R : SetRel X X} {S : SetRel Y Y} {T : SetRel Z Z}
    {Q₁ : SetRel X Y} {Q₂ : SetRel Y Z}
    (h₁ : IsBisimulation R S Q₁) (h₂ : IsBisimulation S T Q₂) :
    IsBisimulation R T (Q₁ ○ Q₂) :=
  ⟨h₁.1.comp h₂.1, h₁.2.comp h₂.2⟩

theorem IsBisimulation.inv {X : Type u} {Y : Type v}
    {R : SetRel X X} {S : SetRel Y Y} {Q : SetRel X Y}
    (hQ : IsBisimulation R S Q) :
    IsBisimulation S R Q.inv :=
  ⟨hQ.2, by simpa only [IsCosimulation, SetRel.inv_inv] using hQ.1⟩

/-- The graph of a function `f : X → Y` is a bisimulation iff `f` is an open morphism of frames
(`main.tex:1068-1071`). -/
theorem isBisimulation_graph_iff_isOpenFrameHom {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (f : X → Y) :
    IsBisimulation R S f.graph ↔ IsOpenFrameHom R S f := by
  constructor
  · rintro ⟨hsim, hcosim⟩
    refine ⟨isFrameHom_of_forall fun x₁ x₂ hx ↦ ?_, fun x y' hfy' ↦ ?_⟩
    · obtain ⟨y', hy', hfx₂⟩ := hsim (show x₁ ~[f.graph] f x₁ from rfl) hx
      exact (show f x₂ = y' from hfx₂) ▸ hy'
    · obtain ⟨x', hxx', hfx'⟩ := hcosim (show f x ~[f.graph.inv] x from rfl) hfy'
      exact ⟨x', hxx', hfx'⟩
  · intro hf
    refine ⟨?_, ?_⟩
    · rintro x y x' hxy hxx'
      have hEq : f x = y := hxy
      subst hEq
      exact ⟨f x', hf.map_rel.apply hxx', rfl⟩
    · rintro y x y' hyx hyy'
      have hEq : f x = y := hyx
      subst hEq
      obtain ⟨x', hxx', hfx'⟩ := hf.open_lift hyy'
      exact ⟨x', hxx', hfx'⟩

/-- View a Kripke frame `(X, R)` as an unlabelled (`Unit`-labelled) `Cslib.LTS`. -/
def KripkeFrm.toLTS (F : KripkeFrm.{u}) : Cslib.LTS F Unit where
  Tr x _ y := x ~[F.rel] y

/-- Bridge theorem: `IsSimulation` on Kripke frames coincides with `Cslib.LTS.IsSimulation` on
the associated `Unit`-labelled transition systems. -/
theorem isSimulation_iff_cslib_isSimulation {F G : KripkeFrm.{u}} (Q : SetRel F G) :
    IsSimulation F.rel G.rel Q ↔
      Cslib.LTS.IsSimulation F.toLTS G.toLTS (fun x y ↦ x ~[Q] y) := by
  constructor
  · intro hQ x y hxy _ x' hxx'
    exact hQ hxy hxx'
  · intro hQ x y x' hxy hxx'
    exact hQ hxy () x' hxx'

/-- Bridge theorem: `IsBisimulation` on Kripke frames coincides with `Cslib.LTS.IsBisimulation`
on the associated `Unit`-labelled transition systems. -/
theorem isBisimulation_iff_cslib_isBisimulation {F G : KripkeFrm.{u}} (Q : SetRel F G) :
    IsBisimulation F.rel G.rel Q ↔
      Cslib.LTS.IsBisimulation F.toLTS G.toLTS (fun x y ↦ x ~[Q] y) := by
  rw [IsBisimulation, Cslib.LTS.IsBisimulation.isSimulation_iff,
    isSimulation_iff_cslib_isSimulation]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun y x hyx _ y' hyy' ↦ h₂ hyx hyy'⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun y x y' hyx hyy' ↦ h₂ hyx () y' hyy'⟩

end Simulations

/-! ## Categories `FrmSim` and `FrmBisim` -/

/-- The category `FrmSim` of Kripke frames and simulations (`main.tex:1074-1076`). -/
@[ext]
structure FrmSim : Type (u + 1) where
  /-- Construct an object of `FrmSim` from a Kripke frame. -/
  of ::
  /-- The underlying Kripke frame. -/
  toKripkeFrm : KripkeFrm.{u}

namespace FrmSim

instance : CoeSort FrmSim.{u} (Type u) :=
  ⟨fun F ↦ F.toKripkeFrm.carrier⟩

/-- Morphisms in `FrmSim` are simulations between Kripke frames. -/
@[ext]
structure Hom (F G : FrmSim.{u}) : Type u where
  /-- The underlying relation between worlds. -/
  rel : SetRel F G
  /-- Proof that `rel` is a simulation. -/
  isSimulation : IsSimulation F.toKripkeFrm.rel G.toKripkeFrm.rel rel

instance : Category.{u} FrmSim.{u} where
  Hom := Hom
  id F := ⟨SetRel.id, isSimulation_id F.toKripkeFrm.rel⟩
  comp f g := ⟨f.rel ○ g.rel, f.isSimulation.comp g.isSimulation⟩
  id_comp f := Hom.ext (SetRel.id_comp f.rel)
  comp_id f := Hom.ext (SetRel.comp_id f.rel)
  assoc f g h := Hom.ext (SetRel.comp_assoc f.rel g.rel h.rel)

@[simp]
lemma rel_id (F : FrmSim.{u}) : (𝟙 F : F ⟶ F).rel = SetRel.id :=
  rfl

@[simp]
lemma rel_comp {F G H : FrmSim.{u}} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).rel = f.rel ○ g.rel :=
  rfl

/-- Construct an isomorphism in `FrmSim` from a transition-preserving/reflecting bijection. -/
@[expose]
def isoOfEquiv {F G : FrmSim.{u}} (e : F ≃ G)
    (hrel : ∀ x y : F, x ~[F.toKripkeFrm.rel] y ↔ e x ~[G.toKripkeFrm.rel] e y) : F ≅ G where
  hom :=
    ⟨(e : F → G).graph,
      ((isBisimulation_graph_iff_isOpenFrameHom _ _ _).mpr
        (FrmOpen.isoOfEquiv (F := FrmOpen.of F.toKripkeFrm)
          (G := FrmOpen.of G.toKripkeFrm) e hrel).hom.isOpen).isSimulation⟩
  inv :=
    ⟨(e.symm : G → F).graph,
      ((isBisimulation_graph_iff_isOpenFrameHom _ _ _).mpr
        (FrmOpen.isoOfEquiv (F := FrmOpen.of F.toKripkeFrm)
          (G := FrmOpen.of G.toKripkeFrm) e hrel).inv.isOpen).isSimulation⟩
  hom_inv_id := by
    apply Hom.ext
    rw [rel_comp, rel_id, ← Function.graph_comp]
    have hcomp : (e.symm : G → F) ∘ (e : F → G) = id := funext e.symm_apply_apply
    rw [hcomp, Function.graph_id]
  inv_hom_id := by
    apply Hom.ext
    rw [rel_comp, rel_id, ← Function.graph_comp]
    have hcomp : (e : F → G) ∘ (e.symm : G → F) = id := funext e.apply_symm_apply
    rw [hcomp, Function.graph_id]

end FrmSim

/-- The category `FrmBisim` of Kripke frames and bisimulations (`main.tex:1074-1079`). -/
@[ext]
structure FrmBisim : Type (u + 1) where
  /-- Construct an object of `FrmBisim` from a Kripke frame. -/
  of ::
  /-- The underlying Kripke frame. -/
  toKripkeFrm : KripkeFrm.{u}

namespace FrmBisim

instance : CoeSort FrmBisim.{u} (Type u) :=
  ⟨fun F ↦ F.toKripkeFrm.carrier⟩

/-- Morphisms in `FrmBisim` are bisimulations between Kripke frames. -/
@[ext]
structure Hom (F G : FrmBisim.{u}) : Type u where
  /-- The underlying relation between worlds. -/
  rel : SetRel F G
  /-- Proof that `rel` is a bisimulation. -/
  isBisimulation : IsBisimulation F.toKripkeFrm.rel G.toKripkeFrm.rel rel

instance : Category.{u} FrmBisim.{u} where
  Hom := Hom
  id F := ⟨SetRel.id, isBisimulation_id F.toKripkeFrm.rel⟩
  comp f g := ⟨f.rel ○ g.rel, f.isBisimulation.comp g.isBisimulation⟩
  id_comp f := Hom.ext (SetRel.id_comp f.rel)
  comp_id f := Hom.ext (SetRel.comp_id f.rel)
  assoc f g h := Hom.ext (SetRel.comp_assoc f.rel g.rel h.rel)

@[simp]
lemma rel_id (F : FrmBisim.{u}) : (𝟙 F : F ⟶ F).rel = SetRel.id :=
  rfl

@[simp]
lemma rel_comp {F G H : FrmBisim.{u}} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).rel = f.rel ○ g.rel :=
  rfl

/-- The dagger functor `(-)† : FrmBisim ⥤ FrmBisimᵒᵖ` reversing bisimulations
(`main.tex:1076-1079`). -/
@[expose]
def opFunctor : FrmBisim.{u} ⥤ FrmBisim.{u}ᵒᵖ where
  obj F := op F
  map Q := op ⟨Q.rel.inv, Q.isBisimulation.inv⟩
  map_id F := by
    apply Quiver.Hom.unop_inj
    exact Hom.ext SetRel.inv_id
  map_comp Q₁ Q₂ := by
    apply Quiver.Hom.unop_inj
    exact Hom.ext (SetRel.inv_comp Q₁.rel Q₂.rel)

/-- The inverse dagger functor `(-)† : FrmBisimᵒᵖ ⥤ FrmBisim` (`main.tex:1076-1079`). -/
@[expose]
def unopFunctor : FrmBisim.{u}ᵒᵖ ⥤ FrmBisim.{u} where
  obj F := F.unop
  map Q := ⟨Q.unop.rel.inv, Q.unop.isBisimulation.inv⟩
  map_id _ := Hom.ext SetRel.inv_id
  map_comp Q₁ Q₂ := Hom.ext (SetRel.inv_comp Q₂.unop.rel Q₁.unop.rel)

/-- Formal dagger self-duality `FrmBisim.{u} ≌ FrmBisim.{u}ᵒᵖ` (`main.tex:1077-1079`). -/
@[expose]
def opEquivalence : FrmBisim.{u} ≌ FrmBisim.{u}ᵒᵖ where
  functor := opFunctor
  inverse := unopFunctor
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by
    change opFunctor.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Construct an isomorphism in `FrmBisim` from a transition-preserving/reflecting bijection. -/
@[expose]
def isoOfEquiv {F G : FrmBisim.{u}} (e : F ≃ G)
    (hrel : ∀ x y : F, x ~[F.toKripkeFrm.rel] y ↔ e x ~[G.toKripkeFrm.rel] e y) : F ≅ G where
  hom :=
    ⟨(e : F → G).graph,
      (isBisimulation_graph_iff_isOpenFrameHom _ _ _).mpr
        (FrmOpen.isoOfEquiv (F := FrmOpen.of F.toKripkeFrm)
          (G := FrmOpen.of G.toKripkeFrm) e hrel).hom.isOpen⟩
  inv :=
    ⟨(e.symm : G → F).graph,
      (isBisimulation_graph_iff_isOpenFrameHom _ _ _).mpr
        (FrmOpen.isoOfEquiv (F := FrmOpen.of F.toKripkeFrm)
          (G := FrmOpen.of G.toKripkeFrm) e hrel).inv.isOpen⟩
  hom_inv_id := by
    apply Hom.ext
    rw [rel_comp, rel_id, ← Function.graph_comp]
    have hcomp : (e.symm : G → F) ∘ (e : F → G) = id := funext e.symm_apply_apply
    rw [hcomp, Function.graph_id]
  inv_hom_id := by
    apply Hom.ext
    rw [rel_comp, rel_id, ← Function.graph_comp]
    have hcomp : (e : F → G) ∘ (e.symm : G → F) = id := funext e.apply_symm_apply
    rw [hcomp, Function.graph_id]

end FrmBisim

/-! ## Simulatory Relations and `FrmSim ≌ CABAOSim` -/

/-- **Lemma (`lemma:sim-black`, `lemma:simulatory`, `main.tex:1084-1125`)**: For a relation
`Q : SetRel X Y` between Kripke frames `(X, R)` and `(Y, S)`, the following are equivalent:
1. `Q` is a simulation;
2. `A ~[L(Q)] B → ◆_R(A) ~[L(Q)] ◆_S(B)` for all `A, B`;
3. `A ~[L(Q)] □_S(B) → ◆_R(A) ~[L(Q)] B` for all `A, B`. -/
theorem isSimulation_tfae {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (Q : SetRel X Y) :
    List.TFAE
      [ IsSimulation R S Q
      , ∀ (A : Set X) (B : Set Y),
          A ~[lowerRel Q] B → frameDiamond R A ~[lowerRel Q] frameDiamond S B
      , ∀ (A : Set X) (B : Set Y),
          A ~[lowerRel Q] frameBox S B → frameDiamond R A ~[lowerRel Q] B
      ] := by
  tfae_have 1 → 2 := by
    intro hQ A B hAB
    rw [mem_lowerRel] at hAB ⊢
    intro x hx
    obtain ⟨a, haA, hax⟩ := hx
    obtain ⟨b, hbB, hab⟩ := hAB a haA
    obtain ⟨y, hby, hxy⟩ := hQ hab hax
    exact ⟨y, ⟨b, hbB, hby⟩, hxy⟩
  tfae_have 2 → 3 := by
    intro h A B hAB
    have h1 : frameDiamond R A ~[lowerRel Q] frameDiamond S (frameBox S B) := h A (frameBox S B) hAB
    have h2 : frameDiamond S (frameBox S B) ⊆ B := (frameDiamond_box_gc S).l_u_le B
    exact (isDirectionallyAtomic_lowerRel Q).bimodule.apply le_rfl h1 h2
  tfae_have 3 → 1 := by
    intro h x y x' hxy hxx'
    have hsing : ({x} : Set X) ~[lowerRel Q] ({y} : Set Y) :=
      singleton_mem_lowerRel_singleton.mpr hxy
    have hy : ({y} : Set Y) ⊆ frameBox S (frameDiamond S {y}) :=
      (frameDiamond_box_gc S).le_u_l {y}
    have h1 : ({x} : Set X) ~[lowerRel Q] frameBox S (frameDiamond S {y}) :=
      (isDirectionallyAtomic_lowerRel Q).bimodule.apply le_rfl hsing hy
    have h2 : frameDiamond R {x} ~[lowerRel Q] frameDiamond S {y} := h {x} (frameDiamond S {y}) h1
    have hx' : x' ∈ frameDiamond R {x} := ⟨x, rfl, hxx'⟩
    obtain ⟨y', hy', hx'y'⟩ := mem_lowerRel.mp h2 x' hx'
    obtain ⟨y₀, hy₀, hy₀y'⟩ := hy'
    have hEq : y₀ = y := hy₀
    subst hEq
    exact ⟨y', hy₀y', hx'y'⟩
  tfae_finish

/-- Equivalence (i) ↔ (ii) of `lemma:sim-black` (`main.tex:1084-1091`). -/
theorem isSimulation_iff_lowerRel_diamond {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (Q : SetRel X Y) :
    IsSimulation R S Q ↔
      ∀ (A : Set X) (B : Set Y),
        A ~[lowerRel Q] B → frameDiamond R A ~[lowerRel Q] frameDiamond S B :=
  (isSimulation_tfae R S Q).out 1 2

/-- Equivalence (i) ↔ (iii) of `lemma:simulatory` (`main.tex:1084-1094`). -/
theorem isSimulation_iff_lowerRel_box {X : Type u} {Y : Type v}
    (R : SetRel X X) (S : SetRel Y Y) (Q : SetRel X Y) :
    IsSimulation R S Q ↔
      ∀ (A : Set X) (B : Set Y),
        A ~[lowerRel Q] frameBox S B → frameDiamond R A ~[lowerRel Q] B :=
  (isSimulation_tfae R S Q).out 1 3

/-- **Definition (`main.tex:1127-1138`)**: A *simulatory relation* `Q : SetRel B B'` between CABAOs
is a directionally atomic relation satisfying `A ~[Q] □_{B'}(C) → ◆_B(A) ~[Q] C`. -/
structure IsSimulatory (B B' : CABAOObj.{u}) (Q : SetRel B B') : Prop where
  /-- `Q` is directionally atomic. -/
  isDirectionallyAtomic : IsDirectionallyAtomic Q
  /-- Modal simulation law: `A ~[Q] □ C → ◆ A ~[Q] C`. -/
  simulatory : ∀ ⦃A : B⦄ ⦃C : B'⦄, A ~[Q] B'.box C → B.diamond A ~[Q] C

/-- Simulatory relations preserve `◆` on both sides: `A ~[Q] C → ◆ A ~[Q] ◆ C`. -/
theorem IsSimulatory.map_diamond {B B' : CABAOObj.{u}} {Q : SetRel B B'}
    (hQ : IsSimulatory B B' Q) {A : B} {C : B'} (hAC : A ~[Q] C) :
    B.diamond A ~[Q] B'.diamond C := by
  have h1 : A ~[Q] B'.box (B'.diamond C) :=
    hQ.isDirectionallyAtomic.bimodule.apply le_rfl hAC (B'.diamond_box_gc.le_u_l C)
  exact hQ.simulatory h1

/-- **Proposition (`proposition:simulatory-compose`, `main.tex:1140-1150`)**: The relational
composition of two simulatory relations is simulatory. -/
theorem IsSimulatory.comp {B B' B'' : CABAOObj.{u}}
    {R : SetRel B B'} {S : SetRel B' B''}
    (hR : IsSimulatory B B' R) (hS : IsSimulatory B' B'' S) :
    IsSimulatory B B'' (R ○ S) where
  isDirectionallyAtomic := hR.isDirectionallyAtomic.comp hS.isDirectionallyAtomic
  simulatory A C hAC := by
    obtain ⟨M, hAM, hMC⟩ := hAC
    exact ⟨B'.diamond M, hR.map_diamond hAM, hS.simulatory hMC⟩

/-- The order identity `≤` on any CABAO is simulatory (`main.tex:1166-1167`). -/
theorem isSimulatory_leRel (B : CABAOObj.{u}) : IsSimulatory B B (leRel B) where
  isDirectionallyAtomic := isDirectionallyAtomic_leRel B
  simulatory _ _ h := mem_leRel.mpr (B.diamond_box_gc.le_iff_le.mpr (mem_leRel.mp h))

/-- The category `CABAOSim` of CABAOs and simulatory relations (`main.tex:1161-1167`). -/
@[ext]
structure CABAOSim : Type (u + 1) where
  /-- Construct an object of `CABAOSim` from a `CABAOObj`. -/
  of ::
  /-- The underlying CABAO object. -/
  toObj : CABAOObj.{u}

namespace CABAOSim

instance : CoeSort CABAOSim.{u} (Type u) :=
  ⟨fun B ↦ B.toObj.carrier⟩

instance (B : CABAOSim.{u}) : CompleteAtomicBooleanAlgebra B :=
  B.toObj.str

/-- Morphisms in `CABAOSim` are simulatory relations. -/
@[ext]
structure Hom (B B' : CABAOSim.{u}) : Type u where
  /-- The underlying relation between CABAO carriers. -/
  rel : SetRel B B'
  /-- Proof that `rel` is simulatory. -/
  isSimulatory : IsSimulatory B.toObj B'.toObj rel

instance : Category.{u} CABAOSim.{u} where
  Hom := Hom
  id B := ⟨leRel B, isSimulatory_leRel B.toObj⟩
  comp f g := ⟨f.rel ○ g.rel, f.isSimulatory.comp g.isSimulatory⟩
  id_comp f := Hom.ext f.isSimulatory.isDirectionallyAtomic.bimodule.leRel_comp
  comp_id f := Hom.ext f.isSimulatory.isDirectionallyAtomic.bimodule.comp_leRel
  assoc f g h := Hom.ext (SetRel.comp_assoc f.rel g.rel h.rel)

@[simp]
lemma rel_id (B : CABAOSim.{u}) : (𝟙 B : B ⟶ B).rel = leRel B :=
  rfl

@[simp]
lemma rel_comp {B B' B'' : CABAOSim.{u}} (f : B ⟶ B') (g : B' ⟶ B'') :
    (f ≫ g).rel = f.rel ○ g.rel :=
  rfl

end CABAOSim

/-- If `Q` is a simulation between Kripke frames, then `lowerRel Q` is simulatory. -/
theorem isSimulatory_lowerRel {F G : KripkeFrm.{u}} {Q : SetRel F G}
    (hQ : IsSimulation F.rel G.rel Q) :
    IsSimulatory (CABAOObj.ofKripkeFrm F) (CABAOObj.ofKripkeFrm G) (lowerRel Q) where
  isDirectionallyAtomic := isDirectionallyAtomic_lowerRel Q
  simulatory A C hAC := by
    let A₀ : Set F := A
    let C₀ : Set G := C
    change (CABAOObj.ofKripkeFrm F).diamond A₀ ~[lowerRel Q] C₀
    rw [CABAOObj.ofKripkeFrm_diamond]
    exact (isSimulation_iff_lowerRel_box F.rel G.rel Q).mp hQ A₀ C₀ hAC

/-- **Lemma (`lemma:lower-frmsim-functor`, `main.tex:1169-1172`)**: The lower lifting `L` is a
functor `FrmSim.{u} ⥤ CABAOSim.{u}`. -/
@[expose]
def lowerSimFunctor : FrmSim.{u} ⥤ CABAOSim.{u} where
  obj F := CABAOSim.of (CABAOObj.ofKripkeFrm F.toKripkeFrm)
  map Q := ⟨lowerRel Q.rel, isSimulatory_lowerRel Q.isSimulation⟩
  map_id F := CABAOSim.Hom.ext (lowerRel_id F)
  map_comp Q₁ Q₂ := CABAOSim.Hom.ext (lowerRel_comp Q₁.rel Q₂.rel)

@[simp]
theorem lowerSimFunctor_map_rel {F G : FrmSim.{u}} (Q : F ⟶ G) :
    (lowerSimFunctor.map Q).rel = lowerRel Q.rel :=
  rfl

/-- **Lemma (`lemma:lower-frmsim-faithful`, `main.tex:1179-1182`)**: `L : FrmSim ⥤ CABAOSim` is
faithful. -/
instance lowerSimFunctor_faithful : lowerSimFunctor.{u}.Faithful where
  map_injective {F G} Q₁ Q₂ h := by
    apply FrmSim.Hom.ext
    ext ⟨x, y⟩
    have hRel : lowerRel Q₁.rel = lowerRel Q₂.rel := congrArg CABAOSim.Hom.rel h
    rw [← singleton_mem_lowerRel_singleton (R := Q₁.rel), hRel, singleton_mem_lowerRel_singleton]

/-- Every simulatory relation `Q : (P(X), □_R) ↛ (P(Y), □_S)` is `lowerRel T` for a simulation
`T : (X, R) ↛ (Y, S)` (`lemma:lower-frmsim-full`, `main.tex:1187-1199`). -/
theorem exists_lowerRel_of_isSimulatory {F G : KripkeFrm.{u}}
    {Q : SetRel (Set F) (Set G)}
    (hQ : IsSimulatory (CABAOObj.ofKripkeFrm F) (CABAOObj.ofKripkeFrm G) Q) :
    ∃ T : SetRel F G, IsSimulation F.rel G.rel T ∧ lowerRel T = Q := by
  let T : SetRel F G := {p : F × G | ({p.1} : Set F) ~[Q] ({p.2} : Set G)}
  have hEq : Q = lowerRel T := eq_lowerRel_of_isDirectionallyAtomic hQ.isDirectionallyAtomic
  refine ⟨T, ?_, hEq.symm⟩
  refine (isSimulation_iff_lowerRel_box F.rel G.rel T).mpr fun A B hAB ↦ ?_
  rw [← hEq] at hAB ⊢
  have hsim : (CABAOObj.ofKripkeFrm F).diamond A ~[Q] B := hQ.simulatory (A := A) (C := B) hAB
  rwa [CABAOObj.ofKripkeFrm_diamond] at hsim

/-- **Lemma (`lemma:lower-frmsim-full`, `main.tex:1187-1193`)**: `L : FrmSim ⥤ CABAOSim` is
full. -/
instance lowerSimFunctor_full : lowerSimFunctor.{u}.Full where
  map_surjective {F G} Q := by
    obtain ⟨T, hTsim, hTeq⟩ := exists_lowerRel_of_isSimulatory Q.isSimulatory
    exact ⟨⟨T, hTsim⟩, CABAOSim.Hom.ext hTeq⟩

/-- Restricting a simulatory relation between CABAOs to atoms yields a simulation between their
atom Kripke frames (`main.tex:1201-1204`). -/
theorem isSimulation_restrict_atoms {B B' : CABAOObj.{u}} {Q : SetRel B B'}
    (hQ : IsSimulatory B B' Q) :
    IsSimulation B.atomRel B'.atomRel
      {p : AtomType B × AtomType B' | p.1.1 ~[Q] p.2.1} := by
  intro a b a' hab haa'
  have h1 : B.diamond a.1 ~[Q] B'.diamond b.1 := hQ.map_diamond hab
  have h2 : a'.1 ~[Q] B'.diamond b.1 :=
    hQ.isDirectionallyAtomic.bimodule.apply ((B.mem_atomRel a a').mp haa') h1 le_rfl
  obtain ⟨b', hb'Atom, hb'le, ha'b'⟩ := hQ.isDirectionallyAtomic.atomicFounded.apply a'.2 h2
  exact ⟨⟨b', hb'Atom⟩, (B'.mem_atomRel b ⟨b', hb'Atom⟩).mpr hb'le, ha'b'⟩

/-- The atoms functor `At : CABAOSim.{u} ⥤ FrmSim.{u}` (`main.tex:1201-1204`). -/
@[expose]
def cabaosimAtomsFunctor : CABAOSim.{u} ⥤ FrmSim.{u} where
  obj B := FrmSim.of B.toObj.atomFrame
  map {B B'} Q :=
    ⟨{p : AtomType B × AtomType B' | p.1.1 ~[Q.rel] p.2.1},
      isSimulation_restrict_atoms Q.isSimulatory⟩
  map_id B := by
    apply FrmSim.Hom.ext
    ext ⟨a, b⟩
    change a.1 ~[leRel B] b.1 ↔ a = b
    rw [mem_leRel, b.2.le_iff_eq a.2.ne_bot]
    exact Subtype.ext_iff.symm
  map_comp {B B' B''} R S := by
    apply FrmSim.Hom.ext
    ext ⟨a, c⟩
    constructor
    · rintro ⟨y, hay, hyc⟩
      obtain ⟨y', hy'Atom, hy'le, hay'⟩ :=
        R.isSimulatory.isDirectionallyAtomic.atomicFounded.apply a.2 hay
      exact ⟨⟨y', hy'Atom⟩, hay',
        S.isSimulatory.isDirectionallyAtomic.bimodule.apply hy'le hyc le_rfl⟩
    · rintro ⟨b, hab, hbc⟩
      exact ⟨b.1, hab, hbc⟩

/-- The forward relation `R_B : B ↛ (P(At(B)), □)` for essential surjectivity of
`lowerSimFunctor` (`lemma:lower-frmsim-dense`, `main.tex:1210-1239`). -/
theorem isSimulatory_toPowersetAtoms (B : CABAOObj.{u}) :
    IsSimulatory B (CABAOObj.ofKripkeFrm B.atomFrame)
      {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)} where
  isDirectionallyAtomic := by
    change IsDirectionallyAtomic (B := B) (B' := Set (AtomType B))
      {p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)}
    rw [← cabaRelToPowersetAtoms_rel (CABARel.of B)]
    exact (cabaRelToPowersetAtoms (CABARel.of B)).isDirectionallyAtomic
  simulatory x X hxX := by
    let X₀ : Set (AtomType B) := X
    change x ≤ sSup (Subtype.val '' frameBox B.atomRel X₀) at hxX
    rw [CABAOObj.sSup_frameBox_atomRel] at hxX
    exact B.diamond_box_gc.le_iff_le.mpr hxX

/-- The inverse relation `R_B⁻¹ : (P(At(B)), □) ↛ B` for essential surjectivity of
`lowerSimFunctor` (`lemma:lower-frmsim-dense`, `main.tex:1210-1239`). -/
theorem isSimulatory_fromPowersetAtoms (B : CABAOObj.{u}) :
    IsSimulatory (CABAOObj.ofKripkeFrm B.atomFrame) B
      {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2} where
  isDirectionallyAtomic := by
    change IsDirectionallyAtomic (B := Set (AtomType B)) (B' := B)
      {p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2}
    rw [← powersetAtomsToCABARel_rel (CABARel.of B)]
    exact (powersetAtomsToCABARel (CABARel.of B)).isDirectionallyAtomic
  simulatory X x hXx := by
    let X₀ : Set (AtomType B) := X
    have hd : (CABAOObj.ofKripkeFrm B.atomFrame).diamond X = frameDiamond B.atomRel X₀ :=
      CABAOObj.ofKripkeFrm_diamond B.atomFrame X₀
    change sSup (Subtype.val '' (CABAOObj.ofKripkeFrm B.atomFrame).diamond X) ≤ x
    rw [hd, CABAOObj.sSup_frameDiamond_atomRel]
    exact B.diamond_box_gc.le_iff_le.mpr hXx

/-- Explicit isomorphism `B ≅ lowerSimFunctor.obj (FrmSim.of B.toObj.atomFrame)` in `CABAOSim`
(`lemma:lower-frmsim-dense`, `main.tex:1210-1239`). -/
@[expose]
def cabaosimIsoPowersetAtoms (B : CABAOSim.{u}) :
    B ≅ lowerSimFunctor.obj (FrmSim.of B.toObj.atomFrame) where
  hom := ⟨{p : B × Set (AtomType B) | p.1 ≤ sSup (Subtype.val '' p.2)},
    isSimulatory_toPowersetAtoms B.toObj⟩
  inv := ⟨{p : Set (AtomType B) × B | sSup (Subtype.val '' p.1) ≤ p.2},
    isSimulatory_fromPowersetAtoms B.toObj⟩
  hom_inv_id := CABAOSim.Hom.ext (toPowersetAtoms_comp_fromPowersetAtoms B)
  inv_hom_id := CABAOSim.Hom.ext (fromPowersetAtoms_comp_toPowersetAtoms B)

/-- **Lemma (`lemma:lower-frmsim-dense`, `main.tex:1206-1209`)**: `L : FrmSim ⥤ CABAOSim` is
essentially surjective. -/
instance lowerSimFunctor_essSurj : lowerSimFunctor.{u}.EssSurj where
  mem_essImage B := ⟨FrmSim.of B.toObj.atomFrame, ⟨(cabaosimIsoPowersetAtoms B).symm⟩⟩

/-- Naturality of `setAtomEquiv` with respect to `lowerRel` and atom restriction. -/
theorem setAtomEquiv_graph_naturality {X Y : Type u} (Q : SetRel X Y) :
    Q ○ (setAtomEquiv Y : Y → AtomType (Set Y)).graph =
      (setAtomEquiv X : X → AtomType (Set X)).graph ○
        {p : AtomType (Set X) × AtomType (Set Y) | p.1.1 ~[lowerRel Q] p.2.1} := by
  ext ⟨x, b⟩
  obtain ⟨y, hy⟩ := Set.isAtom_iff.mp b.prop
  have hb : b = setAtomEquiv Y y := by
    apply Subtype.ext
    rw [setAtomEquiv_apply_val]
    exact hy
  constructor
  · rintro ⟨y', hxy', hy'eq⟩
    have hy'eq' : setAtomEquiv Y y' = b := hy'eq
    have hEq : y' = y := (setAtomEquiv Y).injective (hy'eq'.trans hb)
    subst hEq
    refine ⟨setAtomEquiv X x, rfl, ?_⟩
    change (setAtomEquiv X x).1 ~[lowerRel Q] b.1
    rw [setAtomEquiv_apply_val, hy]
    exact singleton_mem_lowerRel_singleton.mpr hxy'
  · rintro ⟨a, haeq, hab⟩
    have ha : a = setAtomEquiv X x := haeq.symm
    refine ⟨y, ?_, hb.symm⟩
    have hab' : ({x} : Set X) ~[lowerRel Q] ({y} : Set Y) := by
      have h1 : a.1 = ({x} : Set X) := by rw [ha, setAtomEquiv_apply_val]
      have h2 : b.1 = ({y} : Set Y) := hy
      rw [← h1, ← h2]
      exact hab
    exact singleton_mem_lowerRel_singleton.mp hab'

/-- Unit isomorphism `𝟭 FrmSim ≅ lowerSimFunctor ⋙ cabaosimAtomsFunctor`. -/
noncomputable def relThomasonSimUnitIso :
    𝟭 FrmSim.{u} ≅ lowerSimFunctor.{u} ⋙ cabaosimAtomsFunctor.{u} :=
  NatIso.ofComponents
    (fun F ↦ FrmSim.isoOfEquiv (setAtomEquiv F) (CABAOObj.setAtomEquiv_rel_iff F.toKripkeFrm))
    (fun Q ↦ FrmSim.Hom.ext (setAtomEquiv_graph_naturality Q.rel))

/-- Counit isomorphism `cabaosimAtomsFunctor ⋙ lowerSimFunctor ≅ 𝟭 CABAOSim`. -/
def relThomasonSimCounitIso :
    cabaosimAtomsFunctor.{u} ⋙ lowerSimFunctor.{u} ≅ 𝟭 CABAOSim.{u} :=
  NatIso.ofComponents
    (fun B ↦ (cabaosimIsoPowersetAtoms B).symm)
    (fun Q ↦ CABAOSim.Hom.ext
      (lowerRel_restrict_atoms_comp_fromPowersetAtoms Q.isSimulatory.isDirectionallyAtomic))

/-- **Theorem (`theorem:rel-thomason`, `main.tex:1243-1248`)**:
`FrmSim.{u} ≌ CABAOSim.{u}`. -/
noncomputable def relationalThomasonSim : FrmSim.{u} ≌ CABAOSim.{u} :=
  CategoryTheory.Equivalence.mk
    lowerSimFunctor cabaosimAtomsFunctor relThomasonSimUnitIso relThomasonSimCounitIso

/-- `lowerSimFunctor` is an equivalence of categories. -/
instance lowerSimFunctor_isEquivalence : lowerSimFunctor.{u}.IsEquivalence :=
  relationalThomasonSim.isEquivalence_functor

end Papers.arxiv_2605_06533
