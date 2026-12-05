module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Spectral duality for some
   modal and residuated groupoid expansions of De Morgan algebras", arXiv:2606.03389 (v1),
   https://arxiv.org/abs/2606.03389v1.
   Original paper copyright (c) 2026 Joseph McDonald, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_03389.DeMorganGroupoids

import PaperLib.Logic.NonClassical.ModalAlgebra

/-!
# Categorical Spectral Dualities for De Morgan Groupoids and S4 De Morgan Groupoids

Formalizes Section 4.4 and the closing S4 De Morgan groupoid duality of Joseph McDonald, *Spectral
duality for some modal and residuated groupoid expansions of De Morgan algebras*
(`arXiv:2606.03389v1`):

- **DMGrp-space spectral frame morphisms (`DMGrpSpectralHom`)** and closure under composition
  (Definition 4.17 & Proposition 4.18).
- **Contravariant duality functors** $\mathcal{F}_F : \mathbf{DMGrp}^{\mathrm{op}} \to
  \mathbf{DMGrpSpec}$ and $\mathcal{G}_F : \mathbf{DMGrpSpec} \to \mathbf{DMGrp}^{\mathrm{op}}$
  (Lemmas 4.20–4.21), their full faithfulness (Lemma 4.22), and the dual equivalence
  `dmGrpDuality : DMGrpAlgCatᵒᵖ ≌ DMGrpSpecCat` (Theorem 4.23).
- **S4 De Morgan groupoids and S4DMGrp-spaces** (`S4DeMorganGroupoid`, `S4DMGrpSpectralSpace`,
  `S4DMGrpSpectralHom`, `S4DMGrpAlgCat`, `S4DMGrpSpecCat`) and the dual equivalence
  `s4DMGrpDuality : S4DMGrpAlgCatᵒᵖ ≌ S4DMGrpSpecCat` (Definitions 4.24–4.25 & Theorem 4.26).
- **Concrete non-Boolean, non-identity models** (`DeMorganGroupoid.instDeMorganDiamond`,
  `DeMorganGroupoid.instS4DeMorganDiamond`, `DeMorganGroupoid.instS4DeMorganGroupoidDiamond`) and
  the counterexample to the omission of $h(-a) = -h(a)$ in Definition 4.15
  (`DeMorganGroupoid.not_comap_commutes_invMap_firstProjDMGrpToBool`).

## Main declarations

- `DMGrpSpectralHom`, `DMGrpSpectralHom.comp`, `DMGrpSpectralHom.comapAlgebraHom`,
  `DeMorganGroupoidHom.comapSpectralHom`.
- `DMGrpAlgCat`, `DMGrpSpecCat`, `dmGrpToSpecFunctor`, `dmGrpSpecToAlgFunctor`,
  `dmGrpToSpecFunctorFullyFaithful`, `dmGrpSpecToAlgFunctorFullyFaithful`, `dmGrpDuality`.
- `S4DeMorganGroupoid`, `S4DeMorganGroupoidHom`, `S4DeMorganGroupoidEquiv`,
  `S4DMGrpSpectralSpace`, `S4DMGrpSpectralHom`, `S4DMGrpAlgCat`, `S4DMGrpSpecCat`,
  `s4DMGrpDuality`.
- `DeMorganGroupoid.instDeMorganDiamond`, `DeMorganGroupoid.instS4DeMorganGroupoidDiamond`,
  `DeMorganGroupoid.firstProjDMGrpToBool`,
  `DeMorganGroupoid.firstProjDMGrpToBool_preserves_groupoid_ops`,
  `DeMorganGroupoid.not_comap_commutes_invMap_firstProjDMGrpToBool`.

## Source correspondence

From `main.tex` (Section 4.4, `arXiv:2606.03389v1`):

- Definitions 4.15–4.19 (`\label{spectral frame morphisms 2}`, lines 700–736) & Proposition 4.18
  (lines 726–733): `DeMorganGroupoidHom`, `DMGrpAlgCat`, `DMGrpSpectralHom`,
  `DMGrpSpectralHom.comp`, `DMGrpSpecCat`.
- Lemma 4.20 (`\label{lemma 4.20}`, lines 737–756): `DeMorganGroupoidHom.comapSpectralHom`.
- Lemma 4.21 (`\label{lemma 4.21}`, lines 757–766): `DMGrpSpectralHom.comapAlgebraHom`.
- Lemma 4.22 (lines 768–773): `dmGrpToSpecFunctorFullyFaithful`,
  `dmGrpSpecToAlgFunctorFullyFaithful`.
- Theorem 4.23 (`\label{duality 2}`, lines 775–780): `dmGrpDuality`.
- Definitions 4.24–4.25 (lines 782–792) & Theorem 4.26 (lines 794–796): `S4DeMorganGroupoid`,
  `S4DMGrpSpectralSpace`, `S4DMGrpSpectralHom`, `S4DMGrpAlgCat`, `S4DMGrpSpecCat`,
  `s4DMGrpDuality`.
-/

@[expose] public section

open CategoryTheory InvolutionLattice TopologicalSpace Topology

namespace Papers.arxiv_2606_03389

/-! ### DMGrp-space spectral frame morphisms -/

/-- A *spectral frame morphism* between DMGrp-spaces `X` and `Y` is a De Morgan spectral frame
morphism `f : X → Y` satisfying:
1. $f^{-1}[\Theta'] = \Theta$,
2. $Sxyz \implies S'f(x)f(y)f(z)$,
3. $S'x'y'f(z) \implies \exists x, y \in X,\, Sxyz \land x' \leqslant f(x) \land y' \leqslant f(y)$,
4. $S'f(x)y'z' \implies \exists y, z \in X,\, Sxyz \land y' \leqslant f(y) \land f(z) \leqslant z'$.
-/
structure DMGrpSpectralHom (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [DMGrpSpectralSpace X] [DMGrpSpectralSpace Y] extends DMSpectralHom X Y where
  /-- Preimage of $\Theta'$ equals $\Theta$. -/
  preimage_unitSet' : toFun ⁻¹' DMGrpSpectralSpace.unitSet = DMGrpSpectralSpace.unitSet
  /-- Forward preservation of the ternary relation $S$. -/
  map_ternaryRel' {x y z : X} :
    DMGrpSpectralSpace.ternaryRel x y z →
      DMGrpSpectralSpace.ternaryRel (toFun x) (toFun y) (toFun z)
  /-- Back condition for fusion along `toFun` in the third argument. -/
  exists_ternaryRel_of_map_right' {x' y' : Y} {z : X} :
    DMGrpSpectralSpace.ternaryRel x' y' (toFun z) →
      ∃ x y : X, DMGrpSpectralSpace.ternaryRel x y z ∧ toFun x ⤳ x' ∧ toFun y ⤳ y'
  /-- Back condition for implication along `toFun` in the first argument. -/
  exists_ternaryRel_of_map_left' {x : X} {y' z' : Y} :
    DMGrpSpectralSpace.ternaryRel (toFun x) y' z' →
      ∃ y z : X, DMGrpSpectralSpace.ternaryRel x y z ∧ toFun y ⤳ y' ∧ z' ⤳ toFun z

namespace DMGrpSpectralHom

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [DMGrpSpectralSpace X] [DMGrpSpectralSpace Y] [DMGrpSpectralSpace Z]

/-- `FunLike` instance for `DMGrpSpectralHom`. -/
instance instFunLike : FunLike (DMGrpSpectralHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _, _, _, _⟩ := f
    obtain ⟨g, _, _, _, _⟩ := g
    have : f = g := DFunLike.coe_injective h
    subst this; rfl

/-- `SpectralMapClass` instance for `DMGrpSpectralHom`. -/
instance instSpectralMapClass : SpectralMapClass (DMGrpSpectralHom X Y) X Y where
  map_spectral f := f.spectral'

/-- Extensionality for `DMGrpSpectralHom`. -/
@[ext]
theorem ext {f g : DMGrpSpectralHom X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Equivariance of a `DMGrpSpectralHom` with respect to `DeMorganSpectralSpace.invMap`. -/
@[simp, grind =] theorem map_invMap (f : DMGrpSpectralHom X Y) (x : X) :
    f (DeMorganSpectralSpace.invMap x) = DeMorganSpectralSpace.invMap (f x) :=
  f.toDMSpectralHom.map_invMap x

/-- Preimage of the distinguished unit set `DMGrpSpectralSpace.unitSet` under a `DMGrpSpectralHom`.
-/
@[simp, grind =] theorem preimage_unitSet (f : DMGrpSpectralHom X Y) :
    f ⁻¹' DMGrpSpectralSpace.unitSet = DMGrpSpectralSpace.unitSet := f.preimage_unitSet'

/-- Forward preservation of `DMGrpSpectralSpace.ternaryRel` by a `DMGrpSpectralHom`. -/
theorem map_ternaryRel (f : DMGrpSpectralHom X Y) {x y z : X}
    (h : DMGrpSpectralSpace.ternaryRel x y z) :
    DMGrpSpectralSpace.ternaryRel (f x) (f y) (f z) := f.map_ternaryRel' h

/-- Back condition in the third argument for `DMGrpSpectralSpace.ternaryRel` along a
`DMGrpSpectralHom`. -/
theorem exists_ternaryRel_of_map_right (f : DMGrpSpectralHom X Y) {x' y' : Y} {z : X}
    (h : DMGrpSpectralSpace.ternaryRel x' y' (f z)) :
    ∃ x y : X, DMGrpSpectralSpace.ternaryRel x y z ∧ f x ⤳ x' ∧ f y ⤳ y' :=
  f.exists_ternaryRel_of_map_right' h

/-- Back condition in the first argument for `DMGrpSpectralSpace.ternaryRel` along a
`DMGrpSpectralHom`. -/
theorem exists_ternaryRel_of_map_left (f : DMGrpSpectralHom X Y) {x : X} {y' z' : Y}
    (h : DMGrpSpectralSpace.ternaryRel (f x) y' z') :
    ∃ y z : X, DMGrpSpectralSpace.ternaryRel x y z ∧ f y ⤳ y' ∧ z' ⤳ f z :=
  f.exists_ternaryRel_of_map_left' h

variable (X) in
/-- Identity `DMGrpSpectralHom`. -/
protected def id : DMGrpSpectralHom X X where
  toDMSpectralHom := DMSpectralHom.id X
  preimage_unitSet' := rfl
  map_ternaryRel' h := h
  exists_ternaryRel_of_map_right' {x' y' _} h := ⟨x', y', h, specializes_rfl, specializes_rfl⟩
  exists_ternaryRel_of_map_left' {_ y' z'} h := ⟨y', z', h, specializes_rfl, specializes_rfl⟩

@[simp, grind =] lemma id_apply (x : X) : DMGrpSpectralHom.id X x = x := rfl

/-- Composition of `DMGrpSpectralHom`s. -/
def comp (g : DMGrpSpectralHom Y Z) (f : DMGrpSpectralHom X Y) : DMGrpSpectralHom X Z where
  toDMSpectralHom := g.toDMSpectralHom.comp f.toDMSpectralHom
  preimage_unitSet' := by
    change f ⁻¹' (g ⁻¹' DMGrpSpectralSpace.unitSet) = DMGrpSpectralSpace.unitSet
    rw [g.preimage_unitSet, f.preimage_unitSet]
  map_ternaryRel' h := g.map_ternaryRel (f.map_ternaryRel h)
  exists_ternaryRel_of_map_right' {x₃ y₃ z₁} h := by
    obtain ⟨x₂, y₂, hS₂, hx₃₂, hy₃₂⟩ := g.exists_ternaryRel_of_map_right h
    obtain ⟨x₁, y₁, hS₁, hx₂₁, hy₂₁⟩ := f.exists_ternaryRel_of_map_right hS₂
    exact ⟨x₁, y₁, hS₁, (hx₂₁.map (map_spectral g).continuous).trans hx₃₂,
      (hy₂₁.map (map_spectral g).continuous).trans hy₃₂⟩
  exists_ternaryRel_of_map_left' {x₁ y₃ z₃} h := by
    obtain ⟨y₂, z₂, hS₂, hy₃₂, hz₂₃⟩ := g.exists_ternaryRel_of_map_left h
    obtain ⟨y₁, z₁, hS₁, hy₂₁, hz₁₂⟩ := f.exists_ternaryRel_of_map_left hS₂
    exact ⟨y₁, z₁, hS₁, (hy₂₁.map (map_spectral g).continuous).trans hy₃₂,
      hz₂₃.trans (hz₁₂.map (map_spectral g).continuous)⟩

@[simp, grind =] lemma comp_apply (g : DMGrpSpectralHom Y Z) (f : DMGrpSpectralHom X Y) (x : X) :
    g.comp f x = g (f x) := rfl
@[simp] lemma id_comp (f : DMGrpSpectralHom X Y) : (DMGrpSpectralHom.id Y).comp f = f := rfl
@[simp] lemma comp_id (f : DMGrpSpectralHom X Y) : f.comp (DMGrpSpectralHom.id X) = f := rfl
@[simp] lemma comp_assoc {W : Type*} [TopologicalSpace W] [DMGrpSpectralSpace W]
    (h : DMGrpSpectralHom Z W) (g : DMGrpSpectralHom Y Z) (f : DMGrpSpectralHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Preimage along a `DMGrpSpectralHom` induces a `DeMorganGroupoidHom` on `CompactOpens`. -/
def comapAlgebraHom (f : DMGrpSpectralHom X Y) :
    DeMorganGroupoidHom (CompactOpens Y) (CompactOpens X) where
  toDeMorganHom := f.toDMSpectralHom.comapAlgebraHom
  map_fusion' U V := CompactOpens.ext <| by
    ext z
    change f z ∈ TernaryFrame.fusionOp DMGrpSpectralSpace.ternaryRel (U : Set Y) (V : Set Y) ↔
      z ∈ TernaryFrame.fusionOp DMGrpSpectralSpace.ternaryRel
        (f ⁻¹' (U : Set Y)) (f ⁻¹' (V : Set Y))
    simp only [TernaryFrame.mem_fusionOp_iff, Set.mem_preimage]
    constructor
    · rintro ⟨x', hx'U, y', hy'V, hS'⟩
      obtain ⟨x, y, hS, hfx, hfy⟩ := f.exists_ternaryRel_of_map_right hS'
      exact ⟨x, hfx.mem_open U.isOpen hx'U, y, hfy.mem_open V.isOpen hy'V, hS⟩
    · rintro ⟨x, hx, y, hy, hS⟩
      exact ⟨f x, hx, f y, hy, f.map_ternaryRel hS⟩
  map_imp' U V := CompactOpens.ext <| by
    ext x
    change f x ∈ TernaryFrame.impOp DMGrpSpectralSpace.ternaryRel (U : Set Y) (V : Set Y) ↔
      x ∈ TernaryFrame.impOp DMGrpSpectralSpace.ternaryRel
        (f ⁻¹' (U : Set Y)) (f ⁻¹' (V : Set Y))
    simp only [TernaryFrame.mem_impOp_iff, Set.mem_preimage]
    constructor
    · intro h y z hS hy
      exact h (f.map_ternaryRel hS) hy
    · intro h y' z' hS' hy'
      obtain ⟨y, z, hS, hfy, hfz⟩ := f.exists_ternaryRel_of_map_left hS'
      exact hfz.mem_open V.isOpen (h hS (hfy.mem_open U.isOpen hy'))
  map_unit' := CompactOpens.ext f.preimage_unitSet

@[simp, grind =] lemma coe_comapAlgebraHom (f : DMGrpSpectralHom X Y) (U : CompactOpens Y) :
    (f.comapAlgebraHom U : Set X) = f ⁻¹' (U : Set Y) := rfl

variable (X) in
/-- Spatial evaluation $\psi$ is a `DMGrpSpectralHom`. -/
def evalHom : DMGrpSpectralHom X (PrimeFilterSpectrum (CompactOpens X)) where
  toDMSpectralHom := DMSpectralHom.evalHom X
  preimage_unitSet' := rfl
  map_ternaryRel' h := DMGrpSpectralSpace.evalPrimeFilter_ternaryRel_iff.mp h
  exists_ternaryRel_of_map_right' {x' y' z} h := by
    obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective x'
    obtain ⟨y, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective y'
    exact ⟨x, y, DMGrpSpectralSpace.evalPrimeFilter_ternaryRel_iff.mpr h,
      specializes_rfl, specializes_rfl⟩
  exists_ternaryRel_of_map_left' {x y' z'} h := by
    obtain ⟨y, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective y'
    obtain ⟨z, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective z'
    exact ⟨y, z, DMGrpSpectralSpace.evalPrimeFilter_ternaryRel_iff.mpr h,
      specializes_rfl, specializes_rfl⟩

variable (X) in
/-- Inverse of spatial evaluation $\psi^{-1}$ is a `DMGrpSpectralHom`. -/
noncomputable def evalSymmHom : DMGrpSpectralHom (PrimeFilterSpectrum (CompactOpens X)) X where
  toDMSpectralHom := DMSpectralHom.evalSymmHom X
  preimage_unitSet' := by
    ext P
    obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
    change SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph x) ∈
      DMGrpSpectralSpace.unitSet ↔ _
    rw [Homeomorph.symm_apply_apply]
    rfl
  map_ternaryRel' {P Q R} h := by
    obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
    obtain ⟨y, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective Q
    obtain ⟨z, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective R
    change DMGrpSpectralSpace.ternaryRel
      (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph x))
      (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph y))
      (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph z))
    simp only [Homeomorph.symm_apply_apply]
    exact DMGrpSpectralSpace.evalPrimeFilter_ternaryRel_iff.mpr h
  exists_ternaryRel_of_map_right' {x' y' R} h := by
    obtain ⟨z, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective R
    have hz : SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter z) = z :=
      SpectralSpace.evalHomeomorph.symm_apply_apply z
    change DMGrpSpectralSpace.ternaryRel x' y'
      (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter z)) at h
    rw [hz] at h
    refine ⟨SpectralSpace.evalPrimeFilter x', SpectralSpace.evalPrimeFilter y',
      DMGrpSpectralSpace.evalPrimeFilter_ternaryRel_iff.mp h, ?_, ?_⟩
    · change SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph x') ⤳ x'
      rw [Homeomorph.symm_apply_apply]
    · change SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph y') ⤳ y'
      rw [Homeomorph.symm_apply_apply]
  exists_ternaryRel_of_map_left' {P y' z'} h := by
    obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
    have hx : SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter x) = x :=
      SpectralSpace.evalHomeomorph.symm_apply_apply x
    change DMGrpSpectralSpace.ternaryRel
      (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter x)) y' z' at h
    rw [hx] at h
    refine ⟨SpectralSpace.evalPrimeFilter y', SpectralSpace.evalPrimeFilter z',
      DMGrpSpectralSpace.evalPrimeFilter_ternaryRel_iff.mp h, ?_, ?_⟩
    · change SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph y') ⤳ y'
      rw [Homeomorph.symm_apply_apply]
    · change z' ⤳ SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalHomeomorph z')
      rw [Homeomorph.symm_apply_apply]

end DMGrpSpectralHom

/-! ### Contravariant spectral maps from De Morgan groupoid homomorphisms -/

namespace DeMorganGroupoidHom

variable {A B : Type*} [DeMorganGroupoid A] [DeMorganGroupoid B]

/-- Pushforward filter $[h(F)) = \{b \in B \mid \exists a \in F,\, h(a) \le b\}$ along a
`DeMorganGroupoidHom`. -/
private def pushFilter (h : DeMorganGroupoidHom A B) (F : Order.PFilter A) : Order.PFilter B :=
  (Order.IsPFilter.of_def (F := {b : B | ∃ a ∈ F, h a ≤ b})
    ⟨⊤, ⊤, F.top_mem, le_top⟩
    (fun b₁ ⟨a₁, ha₁, hb₁⟩ b₂ ⟨a₂, ha₂, hb₂⟩ ↦
      ⟨b₁ ⊓ b₂, ⟨a₁ ⊓ a₂, F.inf_mem ha₁ ha₂, by
        rw [map_inf]; exact inf_le_inf hb₁ hb₂⟩, inf_le_left, inf_le_right⟩)
    (fun h₁₂ ⟨a, ha, hb⟩ ↦ ⟨a, ha, hb.trans h₁₂⟩)).toPFilter

/-- Pullback along a `DeMorganGroupoidHom h : A → B` is a `DMGrpSpectralHom` from
`PrimeFilterSpectrum B` to `PrimeFilterSpectrum A`. -/
def comapSpectralHom (h : DeMorganGroupoidHom A B) :
    DMGrpSpectralHom (PrimeFilterSpectrum B) (PrimeFilterSpectrum A) where
  toDMSpectralHom := h.toDeMorganHom.comapSpectralHom
  preimage_unitSet' := by
    ext x
    change h DeMorganGroupoid.unit ∈ x ↔ DeMorganGroupoid.unit ∈ x
    rw [h.map_unit]
  map_ternaryRel' {x y z} hS := by
    rintro c ⟨a, ha, b, hb, habc⟩
    have hmem : DeMorganGroupoid.fusion (h a) (h b) ∈ z := hS ⟨h a, ha, h b, hb, le_rfl⟩
    rw [← h.map_fusion] at hmem
    exact z.mem_of_le (OrderHomClass.mono h habc) hmem
  exists_ternaryRel_of_map_right' {x' y' z} hS := by
    let Fx : Order.PFilter B := pushFilter h x'.toPFilter
    let Fy : Order.PFilter B := pushFilter h y'.toPFilter
    have hle : DeMorganGroupoid.filterFusion Fx Fy ≤ z.toPFilter := by
      rintro d ⟨u, ⟨a, hax', hau⟩, v, ⟨b, hby', hbv⟩, huvd⟩
      have hab : DeMorganGroupoid.fusion a b ∈ PrimeFilterSpectrum.comap h.toBoundedLatticeHom z :=
        hS ⟨a, hax', b, hby', le_rfl⟩
      have hhab : DeMorganGroupoid.fusion (h a) (h b) ∈ z := by
        change h (DeMorganGroupoid.fusion a b) ∈ z at hab
        rwa [h.map_fusion] at hab
      exact z.mem_of_le ((DeMorganGroupoid.fusion_mono hau hbv).trans huvd) hhab
    obtain ⟨xp, yp, hxp, hyp, hFxp, hFyp, hSp⟩ :=
      DeMorganGroupoid.exists_isPrime_filterFusion_le z.isPrime hle
    refine ⟨⟨xp, hxp⟩, ⟨yp, hyp⟩, hSp, ?_, ?_⟩
    · rw [PrimeFilterSpectrum.specializes_iff_le]
      intro a ha
      exact hFxp ⟨a, ha, le_rfl⟩
    · rw [PrimeFilterSpectrum.specializes_iff_le]
      intro b hb
      exact hFyp ⟨b, hb, le_rfl⟩
  exists_ternaryRel_of_map_left' {x y' z'} hS := by
    let Fy : Order.PFilter B := pushFilter h y'.toPFilter
    let Iset : Set B := {d : B | ∃ c : A, c ∉ z' ∧ d ≤ h c}
    have hI : Order.IsIdeal Iset := by
      refine ⟨?_, ⟨⊥, ⊥, z'.bot_notMem, bot_le⟩, ?_⟩
      · rintro d₁ d₂ h₁₂ ⟨c, hc, hd⟩
        exact ⟨c, hc, h₁₂.trans hd⟩
      · rintro d₁ ⟨c₁, hc₁, hd₁⟩ d₂ ⟨c₂, hc₂, hd₂⟩
        refine ⟨d₁ ⊔ d₂, ⟨c₁ ⊔ c₂, ?_, by rw [map_sup]; exact sup_le_sup hd₁ hd₂⟩,
          le_sup_left, le_sup_right⟩
        rw [PrimeFilterSpectrum.sup_mem_iff, not_or]
        exact ⟨hc₁, hc₂⟩
    have hdisj : Disjoint (DeMorganGroupoid.filterFusion x.toPFilter Fy : Set B)
        (hI.toIdeal : Set B) := by
      rw [Set.disjoint_left]
      rintro d ⟨u, hux, v, ⟨b, hby', hbv⟩, huvd⟩ ⟨c, hcz', hdc⟩
      have hule : u ≤ h (DeMorganGroupoid.imp b c) := by
        rw [map_imp, ← DeMorganGroupoid.fusion_le_iff_le_imp]
        exact (DeMorganGroupoid.fusion_mono_right u hbv).trans (huvd.trans hdc)
      have himp_mem : DeMorganGroupoid.imp b c ∈
          PrimeFilterSpectrum.comap h.toBoundedLatticeHom x := x.mem_of_le hule hux
      exact hcz' (hS ⟨DeMorganGroupoid.imp b c, himp_mem, b, hby',
        DeMorganGroupoid.imp_fusion_le b c⟩)
    obtain ⟨zp, hzp, hxFyzp, hzpI⟩ :=
      DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    obtain ⟨yp, hyp, hFyp, hSp⟩ :=
      DeMorganGroupoid.exists_isPrime_right_of_filterFusion_le hzp hxFyzp
    refine ⟨⟨yp, hyp⟩, ⟨zp, hzp⟩, hSp, ?_, ?_⟩
    · rw [PrimeFilterSpectrum.specializes_iff_le]
      intro b hb
      exact hFyp ⟨b, hb, le_rfl⟩
    · rw [PrimeFilterSpectrum.specializes_iff_le]
      intro c hc
      by_contra hcz'
      exact Set.disjoint_left.mp hzpI hc ⟨c, hcz', le_rfl⟩

@[simp, grind =] lemma comapSpectralHom_apply (h : DeMorganGroupoidHom A B)
    (x : PrimeFilterSpectrum B) :
    h.comapSpectralHom x = PrimeFilterSpectrum.comap h.toBoundedLatticeHom x := rfl

end DeMorganGroupoidHom

/-! ### Categories $\mathbf{DMGrp}$, $\mathbf{DMGrpSpec}$ and categorical duality -/

universe u

/-- Concrete category $\mathbf{DMGrp}$ of De Morgan groupoids and their homomorphisms. -/
structure DMGrpAlgCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `DeMorganGroupoid` instance on `carrier`. -/
  [str : DeMorganGroupoid carrier]

namespace DMGrpAlgCat

/-- Coercion of `DMGrpAlgCat` objects to their underlying carrier types. -/
instance instCoeSort : CoeSort DMGrpAlgCat.{u} (Type u) := ⟨DMGrpAlgCat.carrier⟩

/-- `DeMorganGroupoid` instance on the carrier of a `DMGrpAlgCat` object. -/
instance instDeMorganGroupoid (A : DMGrpAlgCat.{u}) : DeMorganGroupoid A := A.str

/-- Construct an object of `DMGrpAlgCat`. -/
abbrev of (A : Type u) [DeMorganGroupoid A] : DMGrpAlgCat.{u} := ⟨A⟩

/-- Morphisms in `DMGrpAlgCat`. -/
@[ext]
structure Hom (A B : DMGrpAlgCat.{u}) : Type u where
  /-- Underlying `DeMorganGroupoidHom`. -/
  hom : DeMorganGroupoidHom A B

/-- `Category` instance on `DMGrpAlgCat`. -/
instance instCategory : Category DMGrpAlgCat.{u} where
  Hom := Hom
  id A := ⟨DeMorganGroupoidHom.id A⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Construct an isomorphism in `DMGrpAlgCat` from a `DeMorganGroupoidEquiv`. -/
def isoOfEquiv {A B : DMGrpAlgCat.{u}} (e : DeMorganGroupoidEquiv A B) : A ≅ B where
  hom := ⟨e.toDeMorganGroupoidHom⟩
  inv := ⟨e.symm.toDeMorganGroupoidHom⟩
  hom_inv_id := Hom.ext (DeMorganGroupoidHom.ext fun a ↦ e.symm_apply_apply a)
  inv_hom_id := Hom.ext (DeMorganGroupoidHom.ext fun b ↦ e.apply_symm_apply b)

end DMGrpAlgCat

/-- Concrete category $\mathbf{DMGrpSpec}$ of DMGrp-spaces and their spectral frame morphisms. -/
structure DMGrpSpecCat : Type (u + 1) where
  /-- Underlying topological carrier type. -/
  carrier : Type u
  /-- Topology on `carrier`. -/
  [top : TopologicalSpace carrier]
  /-- `DMGrpSpectralSpace` instance on `carrier`. -/
  [str : DMGrpSpectralSpace carrier]

namespace DMGrpSpecCat

/-- Coercion of `DMGrpSpecCat` objects to their underlying carrier types. -/
instance instCoeSort : CoeSort DMGrpSpecCat.{u} (Type u) := ⟨DMGrpSpecCat.carrier⟩

/-- `TopologicalSpace` instance on the carrier of a `DMGrpSpecCat` object. -/
instance instTopologicalSpace (X : DMGrpSpecCat.{u}) : TopologicalSpace X := X.top

/-- `DMGrpSpectralSpace` instance on the carrier of a `DMGrpSpecCat` object. -/
instance instDMGrpSpectralSpace (X : DMGrpSpecCat.{u}) : DMGrpSpectralSpace X := X.str

/-- Construct an object of `DMGrpSpecCat`. -/
abbrev of (X : Type u) [TopologicalSpace X] [DMGrpSpectralSpace X] : DMGrpSpecCat.{u} := ⟨X⟩

/-- Morphisms in `DMGrpSpecCat`. -/
@[ext]
structure Hom (X Y : DMGrpSpecCat.{u}) : Type u where
  /-- Underlying `DMGrpSpectralHom`. -/
  hom : DMGrpSpectralHom X Y

/-- `Category` instance on `DMGrpSpecCat`. -/
instance instCategory : Category DMGrpSpecCat.{u} where
  Hom := Hom
  id X := ⟨DMGrpSpectralHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

end DMGrpSpecCat

/-- The contravariant spectrum functor $\mathcal{F}_F : \mathbf{DMGrp}^{\mathrm{op}} \to
\mathbf{DMGrpSpec}$. -/
def dmGrpToSpecFunctor : DMGrpAlgCat.{u}ᵒᵖ ⥤ DMGrpSpecCat.{u} where
  obj A := DMGrpSpecCat.of (PrimeFilterSpectrum A.unop)
  map f := ⟨DeMorganGroupoidHom.comapSpectralHom f.unop.hom⟩
  map_id _ :=
    DMGrpSpecCat.Hom.ext (DMGrpSpectralHom.ext fun _ ↦ PrimeFilterSpectrum.ext fun _ ↦ Iff.rfl)
  map_comp _ _ :=
    DMGrpSpecCat.Hom.ext (DMGrpSpectralHom.ext fun _ ↦ PrimeFilterSpectrum.ext fun _ ↦ Iff.rfl)

/-- The contravariant compact-open algebra functor $\mathcal{G}_F : \mathbf{DMGrpSpec} \to
\mathbf{DMGrp}^{\mathrm{op}}$. -/
def dmGrpSpecToAlgFunctor : DMGrpSpecCat.{u} ⥤ DMGrpAlgCat.{u}ᵒᵖ where
  obj X := Opposite.op (DMGrpAlgCat.of (CompactOpens X))
  map f := Quiver.Hom.op ⟨f.hom.comapAlgebraHom⟩
  map_id _ := Quiver.Hom.unop_inj
    (DMGrpAlgCat.Hom.ext (DeMorganGroupoidHom.ext fun _ ↦ CompactOpens.ext rfl))
  map_comp _ _ := Quiver.Hom.unop_inj
    (DMGrpAlgCat.Hom.ext (DeMorganGroupoidHom.ext fun _ ↦ CompactOpens.ext rfl))

/-- Unit natural isomorphism for De Morgan groupoid spectral duality. -/
noncomputable def dmGrpDualityUnitIso :
    𝟭 DMGrpAlgCat.{u}ᵒᵖ ≅ dmGrpToSpecFunctor.{u} ⋙ dmGrpSpecToAlgFunctor.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := Quiver.Hom.op ⟨(DeMorganGroupoid.repEquiv A.unop).symm.toDeMorganGroupoidHom⟩
        inv := Quiver.Hom.op ⟨(DeMorganGroupoid.repEquiv A.unop).toDeMorganGroupoidHom⟩
        hom_inv_id := Quiver.Hom.unop_inj (DMGrpAlgCat.Hom.ext (DeMorganGroupoidHom.ext fun a ↦
          (DeMorganGroupoid.repEquiv A.unop).symm_apply_apply a))
        inv_hom_id := Quiver.Hom.unop_inj (DMGrpAlgCat.Hom.ext (DeMorganGroupoidHom.ext fun U ↦
          (DeMorganGroupoid.repEquiv A.unop).apply_symm_apply U)) })
    (fun {A B} f ↦ by
      apply Quiver.Hom.unop_inj
      apply DMGrpAlgCat.Hom.ext
      apply DeMorganGroupoidHom.ext
      intro U
      have hcomm : ∀ b : B.unop,
          (DeMorganGroupoidHom.comapSpectralHom f.unop.hom).comapAlgebraHom
              (DeMorganGroupoid.repEquiv B.unop b) =
            DeMorganGroupoid.repEquiv A.unop (f.unop.hom b) := fun b ↦
        CompactOpens.ext (PrimeFilterSpectrum.preimage_comap_phi f.unop.hom.toBoundedLatticeHom b)
      have hval := hcomm ((DeMorganGroupoid.repEquiv B.unop).symm U)
      have hB : (DeMorganGroupoid.repEquiv B.unop)
          ((DeMorganGroupoid.repEquiv B.unop).symm U) = U :=
        (DeMorganGroupoid.repEquiv B.unop).right_inv U
      rw [hB] at hval
      apply (DeMorganGroupoid.repEquiv A.unop).toRelIso.injective
      change (DeMorganGroupoid.repEquiv A.unop)
          (f.unop.hom ((DeMorganGroupoid.repEquiv B.unop).symm U)) =
        (DeMorganGroupoid.repEquiv A.unop)
          ((DeMorganGroupoid.repEquiv A.unop).symm
            ((DeMorganGroupoidHom.comapSpectralHom f.unop.hom).comapAlgebraHom U))
      have hA : (DeMorganGroupoid.repEquiv A.unop)
          ((DeMorganGroupoid.repEquiv A.unop).symm
            ((DeMorganGroupoidHom.comapSpectralHom f.unop.hom).comapAlgebraHom U)) =
          (DeMorganGroupoidHom.comapSpectralHom f.unop.hom).comapAlgebraHom U :=
        (DeMorganGroupoid.repEquiv A.unop).right_inv _
      rw [hA]
      exact hval.symm)

/-- Counit natural isomorphism for De Morgan groupoid spectral duality. -/
noncomputable def dmGrpDualityCounitIso :
    dmGrpSpecToAlgFunctor.{u} ⋙ dmGrpToSpecFunctor.{u} ≅ 𝟭 DMGrpSpecCat.{u} :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ⟨DMGrpSpectralHom.evalSymmHom X⟩
        inv := ⟨DMGrpSpectralHom.evalHom X⟩
        hom_inv_id := DMGrpSpecCat.Hom.ext (DMGrpSpectralHom.ext fun P ↦
          SpectralSpace.evalHomeomorph.apply_symm_apply P)
        inv_hom_id := DMGrpSpecCat.Hom.ext (DMGrpSpectralHom.ext fun x ↦
          SpectralSpace.evalHomeomorph.symm_apply_apply x) })
    (fun {X Y} f ↦ by
      apply DMGrpSpecCat.Hom.ext
      apply DMGrpSpectralHom.ext
      intro P
      obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
      have hnat : PrimeFilterSpectrum.comap f.hom.comapAlgebraHom.toBoundedLatticeHom
          (SpectralSpace.evalPrimeFilter x) = SpectralSpace.evalPrimeFilter (f.hom x) :=
        SpectralSpace.evalPrimeFilter_comp_eq (map_spectral f.hom) x
      change SpectralSpace.evalHomeomorph.symm
          (PrimeFilterSpectrum.comap f.hom.comapAlgebraHom.toBoundedLatticeHom
            (SpectralSpace.evalPrimeFilter x)) =
        f.hom (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter x))
      rw [hnat]
      exact (SpectralSpace.evalHomeomorph.symm_apply_apply (f.hom x)).trans
        (congrArg f.hom (SpectralSpace.evalHomeomorph.symm_apply_apply x).symm))

/-- Dual equivalence $\mathbf{DMGrp}^{\mathrm{op}} \simeq \mathbf{DMGrpSpec}$ between De Morgan
groupoids and DMGrp-spaces. -/
noncomputable def dmGrpDuality : DMGrpAlgCat.{u}ᵒᵖ ≌ DMGrpSpecCat.{u} :=
  CategoryTheory.Equivalence.mk dmGrpToSpecFunctor dmGrpSpecToAlgFunctor
    dmGrpDualityUnitIso dmGrpDualityCounitIso

/-- Full faithfulness of $\mathcal{F}_F : \mathbf{DMGrp}^{\mathrm{op}} \to \mathbf{DMGrpSpec}$. -/
noncomputable def dmGrpToSpecFunctorFullyFaithful : dmGrpToSpecFunctor.{u}.FullyFaithful :=
  dmGrpDuality.{u}.fullyFaithfulFunctor

/-- Full faithfulness of $\mathcal{G}_F : \mathbf{DMGrpSpec} \to \mathbf{DMGrp}^{\mathrm{op}}$. -/
noncomputable def dmGrpSpecToAlgFunctorFullyFaithful : dmGrpSpecToAlgFunctor.{u}.FullyFaithful :=
  dmGrpDuality.{u}.fullyFaithfulInverse

/-! ### S4 De Morgan groupoids, S4DMGrp-spaces, and duality (Definitions 4.24–4.25 & Theorem 4.26)
-/

/-- An *S4 De Morgan groupoid* is an algebra simultaneously equipped with an `S4DeMorganAlgebra`
structure and a `DeMorganGroupoid` structure sharing the same `DeMorganAlgebra` reduct. -/
class S4DeMorganGroupoid (A : Type*) extends S4DeMorganAlgebra A, DeMorganGroupoid A

/-- An *S4DMGrp-space* is a relational topological space simultaneously equipped with an
`S4DeMorganSpectralSpace` structure and a `DMGrpSpectralSpace` structure sharing the same
`DeMorganSpectralSpace` reduct. -/
class S4DMGrpSpectralSpace (X : Type*) [TopologicalSpace X] extends
    S4DeMorganSpectralSpace X, DMGrpSpectralSpace X

/-- The prime filter spectrum of an `S4DeMorganGroupoid` is an `S4DMGrpSpectralSpace`. -/
instance PrimeFilterSpectrum.instS4DMGrpSpectralSpace {A : Type*} [S4DeMorganGroupoid A] :
    S4DMGrpSpectralSpace (PrimeFilterSpectrum A) where

/-- The compact opens of an `S4DMGrpSpectralSpace` form an `S4DeMorganGroupoid`. -/
instance TopologicalSpace.CompactOpens.instS4DeMorganGroupoid {X : Type*} [TopologicalSpace X]
    [S4DMGrpSpectralSpace X] : S4DeMorganGroupoid (CompactOpens X) where
  __ := TopologicalSpace.CompactOpens.instS4DeMorganAlgebra (X := X)
  __ := TopologicalSpace.CompactOpens.instDeMorganGroupoid (X := X)

/-- Homomorphism of S4 De Morgan groupoids. -/
structure S4DeMorganGroupoidHom (A B : Type*) [S4DeMorganGroupoid A] [S4DeMorganGroupoid B] extends
    DeMorganGroupoidHom A B where
  /-- Preservation of the closure operator $\nabla$. -/
  map_nabla' (a : A) : toFun (S4DeMorganAlgebra.nabla a) = S4DeMorganAlgebra.nabla (toFun a)

namespace S4DeMorganGroupoidHom

variable {A B C : Type*} [S4DeMorganGroupoid A] [S4DeMorganGroupoid B] [S4DeMorganGroupoid C]

/-- `FunLike` instance for `S4DeMorganGroupoidHom`. -/
instance instFunLike : FunLike (S4DeMorganGroupoidHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    have : f = g := DFunLike.coe_injective h
    subst this; rfl

/-- Extensionality for `S4DeMorganGroupoidHom`. -/
@[ext] theorem ext {f g : S4DeMorganGroupoidHom A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Preservation of `nabla` by an `S4DeMorganGroupoidHom`. -/
@[simp, grind =] theorem map_nabla (f : S4DeMorganGroupoidHom A B) (a : A) :
    f (S4DeMorganAlgebra.nabla a) = S4DeMorganAlgebra.nabla (f a) := f.map_nabla' a

/-- Underlying `S4DeMorganHom`. -/
def toS4DeMorganHom (f : S4DeMorganGroupoidHom A B) : S4DeMorganHom A B where
  toDeMorganHom := f.toDeMorganHom
  map_nabla' := f.map_nabla

variable (A) in
/-- Identity `S4DeMorganGroupoidHom`. -/
protected def id : S4DeMorganGroupoidHom A A where
  toDeMorganGroupoidHom := DeMorganGroupoidHom.id A
  map_nabla' _ := rfl

/-- Composition of `S4DeMorganGroupoidHom`s. -/
def comp (g : S4DeMorganGroupoidHom B C) (f : S4DeMorganGroupoidHom A B) :
    S4DeMorganGroupoidHom A C where
  toDeMorganGroupoidHom := g.toDeMorganGroupoidHom.comp f.toDeMorganGroupoidHom
  map_nabla' a := by
    change g (f (S4DeMorganAlgebra.nabla a)) = S4DeMorganAlgebra.nabla (g (f a))
    rw [f.map_nabla, g.map_nabla]

@[simp, grind =] lemma comp_apply (g : S4DeMorganGroupoidHom B C) (f : S4DeMorganGroupoidHom A B)
    (a : A) : g.comp f a = g (f a) := rfl

end S4DeMorganGroupoidHom

/-- Isomorphism of S4 De Morgan groupoids. -/
structure S4DeMorganGroupoidEquiv (A B : Type*) [S4DeMorganGroupoid A] [S4DeMorganGroupoid B]
    extends DeMorganGroupoidEquiv A B where
  /-- Preservation of the closure operator $\nabla$. -/
  map_nabla' (a : A) : toFun (S4DeMorganAlgebra.nabla a) = S4DeMorganAlgebra.nabla (toFun a)

namespace S4DeMorganGroupoidEquiv

variable {A B : Type*} [S4DeMorganGroupoid A] [S4DeMorganGroupoid B]

/-- `EquivLike` instance for `S4DeMorganGroupoidEquiv`. -/
instance instEquivLike : EquivLike (S4DeMorganGroupoidEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨e₁, _⟩ := e₁
    obtain ⟨e₂, _⟩ := e₂
    have : e₁ = e₂ := DFunLike.coe_injective h₁
    subst this; rfl

/-- Preservation of `nabla` by an `S4DeMorganGroupoidEquiv`. -/
@[simp, grind =] theorem map_nabla (e : S4DeMorganGroupoidEquiv A B) (a : A) :
    e (S4DeMorganAlgebra.nabla a) = S4DeMorganAlgebra.nabla (e a) := e.map_nabla' a

/-- View an `S4DeMorganGroupoidEquiv` as an `S4DeMorganGroupoidHom`. -/
def toS4DeMorganGroupoidHom (e : S4DeMorganGroupoidEquiv A B) : S4DeMorganGroupoidHom A B where
  toDeMorganGroupoidHom := e.toDeMorganGroupoidEquiv.toDeMorganGroupoidHom
  map_nabla' := e.map_nabla

@[simp, grind =] lemma toS4DeMorganGroupoidHom_apply (e : S4DeMorganGroupoidEquiv A B) (a : A) :
    e.toS4DeMorganGroupoidHom a = e a := rfl

/-- Inverse of an `S4DeMorganGroupoidEquiv`. -/
protected def symm (e : S4DeMorganGroupoidEquiv A B) : S4DeMorganGroupoidEquiv B A where
  toDeMorganGroupoidEquiv := DeMorganGroupoidEquiv.symm e.toDeMorganGroupoidEquiv
  map_nabla' b := e.toRelIso.injective <| by
    change e.toRelIso (e.toRelIso.symm (S4DeMorganAlgebra.nabla b)) =
      e.toRelIso (S4DeMorganAlgebra.nabla (e.toRelIso.symm b))
    rw [e.toRelIso.apply_symm_apply,
      show e.toRelIso (S4DeMorganAlgebra.nabla (e.toRelIso.symm b)) =
        S4DeMorganAlgebra.nabla (e.toRelIso (e.toRelIso.symm b)) from e.map_nabla _,
      e.toRelIso.apply_symm_apply]

@[simp, grind =] lemma symm_apply_apply (e : S4DeMorganGroupoidEquiv A B) (a : A) :
    e.symm (e a) = a := e.toDeMorganGroupoidEquiv.symm_apply_apply a

@[simp, grind =] lemma apply_symm_apply (e : S4DeMorganGroupoidEquiv A B) (b : B) :
    e (e.symm b) = b := e.toDeMorganGroupoidEquiv.apply_symm_apply b

end S4DeMorganGroupoidEquiv

/-- Representation isomorphism for S4 De Morgan groupoids. -/
noncomputable def S4DeMorganGroupoid.repEquiv (A : Type*) [S4DeMorganGroupoid A] :
    S4DeMorganGroupoidEquiv A (CompactOpens (PrimeFilterSpectrum A)) where
  toDeMorganGroupoidEquiv := DeMorganGroupoid.repEquiv A
  map_nabla' a := CompactOpens.ext (PrimeFilterSpectrum.nablaOp_phi a).symm

/-- Spectral frame morphism between S4DMGrp-spaces. -/
structure S4DMGrpSpectralHom (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [S4DMGrpSpectralSpace X] [S4DMGrpSpectralSpace Y] extends DMGrpSpectralHom X Y where
  /-- Preservation of relational saturation on compact opens:
  $f^{-1}[\nabla_R U] = \nabla_R f^{-1}[U]$. -/
  preimage_nablaOp' (U : CompactOpens Y) :
    toFun ⁻¹' S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (U : Set Y) =
      S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (toFun ⁻¹' (U : Set Y))

namespace S4DMGrpSpectralHom

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [S4DMGrpSpectralSpace X] [S4DMGrpSpectralSpace Y] [S4DMGrpSpectralSpace Z]

/-- `FunLike` instance for `S4DMGrpSpectralHom`. -/
instance instFunLike : FunLike (S4DMGrpSpectralHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    have : f = g := DFunLike.coe_injective h
    subst this; rfl

/-- `SpectralMapClass` instance for `S4DMGrpSpectralHom`. -/
instance instSpectralMapClass : SpectralMapClass (S4DMGrpSpectralHom X Y) X Y where
  map_spectral f := f.spectral'

/-- Extensionality for `S4DMGrpSpectralHom`. -/
@[ext] theorem ext {f g : S4DMGrpSpectralHom X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Preimage commutes with `nablaOp` on compact opens for an `S4DMGrpSpectralHom`. -/
@[simp, grind =] theorem preimage_nablaOp (f : S4DMGrpSpectralHom X Y) (U : CompactOpens Y) :
    f ⁻¹' S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (U : Set Y) =
      S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (f ⁻¹' (U : Set Y)) :=
  f.preimage_nablaOp' U

variable (X) in
/-- Identity `S4DMGrpSpectralHom`. -/
protected def id : S4DMGrpSpectralHom X X where
  toDMGrpSpectralHom := DMGrpSpectralHom.id X
  preimage_nablaOp' _ := rfl

/-- Composition of `S4DMGrpSpectralHom`s. -/
def comp (g : S4DMGrpSpectralHom Y Z) (f : S4DMGrpSpectralHom X Y) :
    S4DMGrpSpectralHom X Z where
  toDMGrpSpectralHom := g.toDMGrpSpectralHom.comp f.toDMGrpSpectralHom
  preimage_nablaOp' U := by
    change f ⁻¹' (g ⁻¹' S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (U : Set Z)) =
      S4DeMorganFrame.nablaOp S4DeMorganSpectralSpace.modalRel (f ⁻¹' (g ⁻¹' (U : Set Z)))
    rw [g.preimage_nablaOp U]
    exact f.preimage_nablaOp (TopologicalSpace.CompactOpens.comap (map_spectral g) U)

/-- Dual `S4DeMorganGroupoidHom` induced by preimage along an `S4DMGrpSpectralHom`. -/
def comapAlgebraHom (f : S4DMGrpSpectralHom X Y) :
    S4DeMorganGroupoidHom (CompactOpens Y) (CompactOpens X) where
  toDeMorganGroupoidHom := f.toDMGrpSpectralHom.comapAlgebraHom
  map_nabla' U := CompactOpens.ext (f.preimage_nablaOp U)

variable (X) in
/-- Spatial evaluation $\psi$ as an `S4DMGrpSpectralHom`. -/
def evalHom : S4DMGrpSpectralHom X (PrimeFilterSpectrum (CompactOpens X)) where
  toDMGrpSpectralHom := DMGrpSpectralHom.evalHom X
  preimage_nablaOp' := (S4DMSpectralHom.evalHom X).preimage_nablaOp

variable (X) in
/-- Inverse of spatial evaluation $\psi^{-1}$ as an `S4DMGrpSpectralHom`. -/
noncomputable def evalSymmHom : S4DMGrpSpectralHom (PrimeFilterSpectrum (CompactOpens X)) X where
  toDMGrpSpectralHom := DMGrpSpectralHom.evalSymmHom X
  preimage_nablaOp' := (S4DMSpectralHom.evalSymmHom X).preimage_nablaOp

end S4DMGrpSpectralHom

/-- Pullback of an `S4DeMorganGroupoidHom` to an `S4DMGrpSpectralHom`. -/
def S4DeMorganGroupoidHom.comapSpectralHom {A B : Type*} [S4DeMorganGroupoid A]
    [S4DeMorganGroupoid B] (h : S4DeMorganGroupoidHom A B) :
    S4DMGrpSpectralHom (PrimeFilterSpectrum B) (PrimeFilterSpectrum A) where
  toDMGrpSpectralHom := h.toDeMorganGroupoidHom.comapSpectralHom
  preimage_nablaOp' := h.toS4DeMorganHom.comapSpectralHom.preimage_nablaOp

/-- Concrete category $\mathbf{S4DMGrp}$ of S4 De Morgan groupoids. -/
structure S4DMGrpAlgCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `S4DeMorganGroupoid` instance on `carrier`. -/
  [str : S4DeMorganGroupoid carrier]

namespace S4DMGrpAlgCat

/-- Coercion of an `S4DMGrpAlgCat` object to its underlying type. -/
instance instCoeSort : CoeSort S4DMGrpAlgCat.{u} (Type u) := ⟨S4DMGrpAlgCat.carrier⟩

/-- `S4DeMorganGroupoid` instance on the carrier of an `S4DMGrpAlgCat` object. -/
instance instS4DeMorganGroupoid (A : S4DMGrpAlgCat.{u}) : S4DeMorganGroupoid A := A.str

/-- Construct an object of `S4DMGrpAlgCat`. -/
abbrev of (A : Type u) [S4DeMorganGroupoid A] : S4DMGrpAlgCat.{u} := ⟨A⟩

/-- Morphisms in `S4DMGrpAlgCat`. -/
@[ext]
structure Hom (A B : S4DMGrpAlgCat.{u}) : Type u where
  /-- Underlying `S4DeMorganGroupoidHom`. -/
  hom : S4DeMorganGroupoidHom A B

/-- Category structure on `S4DMGrpAlgCat`. -/
instance instCategory : Category S4DMGrpAlgCat.{u} where
  Hom := Hom
  id A := ⟨S4DeMorganGroupoidHom.id A⟩
  comp f g := ⟨g.hom.comp f.hom⟩

end S4DMGrpAlgCat

/-- Concrete category $\mathbf{S4DMGrpSpec}$ of S4DMGrp-spaces. -/
structure S4DMGrpSpecCat : Type (u + 1) where
  /-- Underlying topological carrier type. -/
  carrier : Type u
  /-- Topology on `carrier`. -/
  [top : TopologicalSpace carrier]
  /-- `S4DMGrpSpectralSpace` instance on `carrier`. -/
  [str : S4DMGrpSpectralSpace carrier]

namespace S4DMGrpSpecCat

/-- Coercion of an `S4DMGrpSpecCat` object to its underlying type. -/
instance instCoeSort : CoeSort S4DMGrpSpecCat.{u} (Type u) := ⟨S4DMGrpSpecCat.carrier⟩

/-- `TopologicalSpace` instance on the carrier of an `S4DMGrpSpecCat` object. -/
instance instTopologicalSpace (X : S4DMGrpSpecCat.{u}) : TopologicalSpace X := X.top

/-- `S4DMGrpSpectralSpace` instance on the carrier of an `S4DMGrpSpecCat` object. -/
instance instS4DMGrpSpectralSpace (X : S4DMGrpSpecCat.{u}) : S4DMGrpSpectralSpace X := X.str

/-- Construct an object of `S4DMGrpSpecCat`. -/
abbrev of (X : Type u) [TopologicalSpace X] [S4DMGrpSpectralSpace X] : S4DMGrpSpecCat.{u} := ⟨X⟩

/-- Morphisms in `S4DMGrpSpecCat`. -/
@[ext]
structure Hom (X Y : S4DMGrpSpecCat.{u}) : Type u where
  /-- Underlying `S4DMGrpSpectralHom`. -/
  hom : S4DMGrpSpectralHom X Y

/-- Category structure on `S4DMGrpSpecCat`. -/
instance instCategory : Category S4DMGrpSpecCat.{u} where
  Hom := Hom
  id X := ⟨S4DMGrpSpectralHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

end S4DMGrpSpecCat

/-- Spectrum functor $\mathbf{S4DMGrp}^{\mathrm{op}} \to \mathbf{S4DMGrpSpec}$. -/
def s4DMGrpToSpecFunctor : S4DMGrpAlgCat.{u}ᵒᵖ ⥤ S4DMGrpSpecCat.{u} where
  obj A := S4DMGrpSpecCat.of (PrimeFilterSpectrum A.unop)
  map f := ⟨S4DeMorganGroupoidHom.comapSpectralHom f.unop.hom⟩
  map_id _ :=
    S4DMGrpSpecCat.Hom.ext (S4DMGrpSpectralHom.ext fun _ ↦ PrimeFilterSpectrum.ext fun _ ↦ Iff.rfl)
  map_comp _ _ :=
    S4DMGrpSpecCat.Hom.ext (S4DMGrpSpectralHom.ext fun _ ↦ PrimeFilterSpectrum.ext fun _ ↦ Iff.rfl)

/-- Compact-open algebra functor $\mathbf{S4DMGrpSpec} \to \mathbf{S4DMGrp}^{\mathrm{op}}$. -/
def s4DMGrpSpecToAlgFunctor : S4DMGrpSpecCat.{u} ⥤ S4DMGrpAlgCat.{u}ᵒᵖ where
  obj X := Opposite.op (S4DMGrpAlgCat.of (CompactOpens X))
  map f := Quiver.Hom.op ⟨f.hom.comapAlgebraHom⟩
  map_id _ := Quiver.Hom.unop_inj
    (S4DMGrpAlgCat.Hom.ext (S4DeMorganGroupoidHom.ext fun _ ↦ CompactOpens.ext rfl))
  map_comp _ _ := Quiver.Hom.unop_inj
    (S4DMGrpAlgCat.Hom.ext (S4DeMorganGroupoidHom.ext fun _ ↦ CompactOpens.ext rfl))

/-- Dual equivalence $\mathbf{S4DMGrp}^{\mathrm{op}} \simeq \mathbf{S4DMGrpSpec}$ between S4 De
Morgan groupoids and S4DMGrp-spaces. -/
noncomputable def s4DMGrpDuality : S4DMGrpAlgCat.{u}ᵒᵖ ≌ S4DMGrpSpecCat.{u} :=
  CategoryTheory.Equivalence.mk s4DMGrpToSpecFunctor s4DMGrpSpecToAlgFunctor
    (NatIso.ofComponents
      (fun A ↦
        { hom := Quiver.Hom.op ⟨(S4DeMorganGroupoid.repEquiv A.unop).symm.toS4DeMorganGroupoidHom⟩
          inv := Quiver.Hom.op ⟨(S4DeMorganGroupoid.repEquiv A.unop).toS4DeMorganGroupoidHom⟩
          hom_inv_id := Quiver.Hom.unop_inj (S4DMGrpAlgCat.Hom.ext (S4DeMorganGroupoidHom.ext
            fun a ↦ (S4DeMorganGroupoid.repEquiv A.unop).symm_apply_apply a))
          inv_hom_id := Quiver.Hom.unop_inj (S4DMGrpAlgCat.Hom.ext (S4DeMorganGroupoidHom.ext
            fun U ↦ (S4DeMorganGroupoid.repEquiv A.unop).apply_symm_apply U)) })
      (fun {A B} f ↦ by
        apply Quiver.Hom.unop_inj
        apply S4DMGrpAlgCat.Hom.ext
        apply S4DeMorganGroupoidHom.ext
        intro U
        have hcomm : ∀ b : B.unop,
            (S4DeMorganGroupoidHom.comapSpectralHom f.unop.hom).comapAlgebraHom
                (S4DeMorganGroupoid.repEquiv B.unop b) =
              S4DeMorganGroupoid.repEquiv A.unop (f.unop.hom b) := fun b ↦
          CompactOpens.ext (PrimeFilterSpectrum.preimage_comap_phi f.unop.hom.toBoundedLatticeHom b)
        have hval := hcomm ((S4DeMorganGroupoid.repEquiv B.unop).symm U)
        have hB : (S4DeMorganGroupoid.repEquiv B.unop)
            ((S4DeMorganGroupoid.repEquiv B.unop).symm U) = U :=
          (S4DeMorganGroupoid.repEquiv B.unop).right_inv U
        rw [hB] at hval
        apply (S4DeMorganGroupoid.repEquiv A.unop).toRelIso.injective
        change (S4DeMorganGroupoid.repEquiv A.unop)
            (f.unop.hom ((S4DeMorganGroupoid.repEquiv B.unop).symm U)) =
          (S4DeMorganGroupoid.repEquiv A.unop)
            ((S4DeMorganGroupoid.repEquiv A.unop).symm
              ((S4DeMorganGroupoidHom.comapSpectralHom f.unop.hom).comapAlgebraHom U))
        have hA : (S4DeMorganGroupoid.repEquiv A.unop)
            ((S4DeMorganGroupoid.repEquiv A.unop).symm
              ((S4DeMorganGroupoidHom.comapSpectralHom f.unop.hom).comapAlgebraHom U)) =
            (S4DeMorganGroupoidHom.comapSpectralHom f.unop.hom).comapAlgebraHom U :=
          (S4DeMorganGroupoid.repEquiv A.unop).right_inv _
        rw [hA]
        exact hval.symm))
    (NatIso.ofComponents
      (fun X ↦
        { hom := ⟨S4DMGrpSpectralHom.evalSymmHom X⟩
          inv := ⟨S4DMGrpSpectralHom.evalHom X⟩
          hom_inv_id := S4DMGrpSpecCat.Hom.ext (S4DMGrpSpectralHom.ext fun P ↦
            SpectralSpace.evalHomeomorph.apply_symm_apply P)
          inv_hom_id := S4DMGrpSpecCat.Hom.ext (S4DMGrpSpectralHom.ext fun x ↦
            SpectralSpace.evalHomeomorph.symm_apply_apply x) })
      (fun {X Y} f ↦ by
        apply S4DMGrpSpecCat.Hom.ext
        apply S4DMGrpSpectralHom.ext
        intro P
        obtain ⟨x, rfl⟩ := SpectralSpace.evalPrimeFilter_surjective P
        have hnat : PrimeFilterSpectrum.comap f.hom.comapAlgebraHom.toBoundedLatticeHom
            (SpectralSpace.evalPrimeFilter x) = SpectralSpace.evalPrimeFilter (f.hom x) :=
          SpectralSpace.evalPrimeFilter_comp_eq (map_spectral f.hom) x
        change SpectralSpace.evalHomeomorph.symm
            (PrimeFilterSpectrum.comap f.hom.comapAlgebraHom.toBoundedLatticeHom
              (SpectralSpace.evalPrimeFilter x)) =
          f.hom (SpectralSpace.evalHomeomorph.symm (SpectralSpace.evalPrimeFilter x))
        rw [hnat]
        exact (SpectralSpace.evalHomeomorph.symm_apply_apply (f.hom x)).trans
          (congrArg f.hom (SpectralSpace.evalHomeomorph.symm_apply_apply x).symm)))

/-! ### Concrete nontrivial witnesses and Definition 4.15 counterexample -/

namespace DeMorganGroupoid

/-- Every Boolean algebra is canonically a `DeMorganGroupoid` with `fusion = (· ⊓ ·)`,
`imp a b = aᶜ ⊔ b` (Heyting implication), and `unit = ⊤`. -/
instance instOfBooleanAlgebra {B : Type*} [BooleanAlgebra B] : DeMorganGroupoid B where
  fusion a b := a ⊓ b
  imp a b := aᶜ ⊔ b
  unit := ⊤
  unit_fusion a := top_inf_eq a
  fusion_bot a := inf_bot_eq a
  bot_fusion a := bot_inf_eq a
  fusion_sup a b c := inf_sup_left a b c
  sup_fusion a b c := inf_sup_right a b c
  fusion_le_iff_le_imp {a b c} := by
    rw [sup_comm, ← himp_eq, le_himp_iff, inf_comm]

/-- Equipping `DeMorganDiamond` with `fusion = (· ⊓ ·)`, Heyting implication on `Bool × Bool`, and
`unit = ⊤` yields a non-Boolean `DeMorganGroupoid`. -/
instance instDeMorganDiamond : DeMorganGroupoid DeMorganDiamond where
  fusion a b := a ⊓ b
  imp a b := ⟨!a.fst || b.fst, !a.snd || b.snd⟩
  unit := ⊤
  unit_fusion a := top_inf_eq a
  fusion_bot a := inf_bot_eq a
  bot_fusion a := bot_inf_eq a
  fusion_sup a b c := inf_sup_left a b c
  sup_fusion a b c := inf_sup_right a b c
  fusion_le_iff_le_imp {a b c} := by
    obtain ⟨a₁, a₂⟩ := a; obtain ⟨b₁, b₂⟩ := b; obtain ⟨c₁, c₂⟩ := c
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> decide

/-- A non-identity S4 closure operator on `DeMorganDiamond`, sending `⟨false, true⟩` to
`⟨true, true⟩` while fixing `⟨false, false⟩`, `⟨true, false⟩`, and `⟨true, true⟩`. -/
instance instS4DeMorganDiamond : S4DeMorganAlgebra DeMorganDiamond where
  nabla x := ⟨x.fst || x.snd, x.snd⟩
  nabla_sup := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
  nabla_bot := rfl
  le_nabla := by
    rintro ⟨a₁, a₂⟩
    cases a₁ <;> cases a₂ <;> decide
  nabla_nabla_le := by
    rintro ⟨a₁, a₂⟩
    cases a₁ <;> cases a₂ <;> decide

/-- `DeMorganDiamond` is a non-Boolean, non-identity `S4DeMorganGroupoid`. -/
instance instS4DeMorganGroupoidDiamond : S4DeMorganGroupoid DeMorganDiamond where

/-- First projection `DeMorganDiamond → Bool`: a bounded lattice homomorphism preserving `fusion`,
`imp`, and `unit`, but failing to preserve the De Morgan involution `inv`. -/
def firstProjDMGrpToBool : BoundedLatticeHom DeMorganDiamond Bool where
  toFun x := x.fst
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- `firstProjDMGrpToBool` preserves fusion, residual implication, and the left identity constant
`unit` (in addition to the bounded lattice operations $\wedge, \vee, 0, 1$). -/
theorem firstProjDMGrpToBool_preserves_groupoid_ops :
    (∀ a b : DeMorganDiamond,
      firstProjDMGrpToBool (fusion a b) =
        fusion (firstProjDMGrpToBool a) (firstProjDMGrpToBool b)) ∧
    (∀ a b : DeMorganDiamond,
      firstProjDMGrpToBool (imp a b) =
        imp (firstProjDMGrpToBool a) (firstProjDMGrpToBool b)) ∧
    firstProjDMGrpToBool unit = unit := by
  refine ⟨fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl,
    fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl, rfl⟩

/-- The prime-filter pullback of `firstProjDMGrpToBool` does not commute with `invMap`, showing
that preservation of $\wedge, \vee, \cdot, \to, t, 0, 1$ without $h(-a) = -h(a)$ does not yield a
spectral frame morphism. -/
theorem not_comap_commutes_invMap_firstProjDMGrpToBool :
    ∃ x : PrimeFilterSpectrum Bool,
      PrimeFilterSpectrum.comap firstProjDMGrpToBool (PrimeFilterSpectrum.invMap x) ≠
        PrimeFilterSpectrum.invMap (PrimeFilterSpectrum.comap firstProjDMGrpToBool x) := by
  let x : PrimeFilterSpectrum Bool :=
    { toPFilter := Order.PFilter.principal true
      isPrime' := ⟨⟨fun a b hab hb ha ↦ hb (Order.PFilter.mem_principal.mpr
          ((Order.PFilter.mem_principal.mp ha).trans hab)),
        ⟨false, fun h ↦ by
          have : true ≤ false := Order.PFilter.mem_principal.mp h
          exact absurd this (by decide)⟩,
        fun a ha b hb ↦ ⟨a ⊔ b, by
          cases a <;> cases b
          · intro h; exact absurd (Order.PFilter.mem_principal.mp h) (by decide)
          · exact False.elim (hb (Order.PFilter.mem_principal.mpr le_rfl))
          · exact False.elim (ha (Order.PFilter.mem_principal.mpr le_rfl))
          · exact False.elim (ha (Order.PFilter.mem_principal.mpr le_rfl)),
          le_sup_left, le_sup_right⟩⟩⟩ }
  refine ⟨x, fun heq ↦ ?_⟩
  have hmem := SetLike.ext_iff.mp heq ⟨true, false⟩
  simp only [PrimeFilterSpectrum.mem_comap_iff, PrimeFilterSpectrum.mem_invMap_iff,
    PrimeFilterSpectrum.invMap_eq_id_of_booleanAlgebra] at hmem
  have h1 : firstProjDMGrpToBool ⟨true, false⟩ ∈ x := Order.PFilter.mem_principal.mpr le_rfl
  have h2 : firstProjDMGrpToBool (inv (DeMorganDiamond.mk true false)) ∈ x :=
    Order.PFilter.mem_principal.mpr le_rfl
  exact (hmem.mp h1) h2

end DeMorganGroupoid

end Papers.arxiv_2606_03389
