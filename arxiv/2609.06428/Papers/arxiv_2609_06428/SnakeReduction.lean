module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.CategoryTheory.Abelian.Basic
public import Papers.arxiv_2609_06428.Bipullbacks
public import Papers.arxiv_2609_06428.Exactness

/-!
# Snake Ladders, Outer Exactness, and Short-Row Reduction

This module formalizes the foundational building blocks of Section 6 of
Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma* (`arXiv:2609.06428v1`):

1. **Locally discrete abelian categories** (`\label{Ex DiExact}`, `\label{SS:Classical}`):
   `LocallyDiscrete C` is 2-z-exact and 2-di-exact for every abelian category `C`.
2. **Snake ladders and general building blocks** (`\label{Snake Ladder}`,
   `\label{P:RoutineVerification}`, `\label{P:Shape}`, `\label{P:KerBarA}`): bundled snake ladders,
   induced outer 1-morphisms `kerA`, `kerB`, `cokerC`, `cokerD` on 2-kernels and 2-cokernels,
   connecting-morphism shape criterion, and minimal-cost outer 2-kernel/2-cokernel exactness.
3. **Restriction, kernel comparison, and short-row reduction** (`\label{L:Restriction}`,
   `\label{P:KerComparison}`, `\label{SS:GeneralCase}`): restriction along `twoCoim`,
   corestriction along `twoImg`, kernel/cokernel comparison propositions, `reducedShortLadder`, and
   the general reduction `snake_exact_of_short` / `snake_reduction_of_short` from arbitrary 2-exact
   rows to short 2-exact rows.

## Main declarations

- `instIsTwoZExactLocallyDiscrete`, `isNormal1Cell_locallyDiscrete`,
  `instIsTwoDiExactLocallyDiscrete`
- `SnakeLadder`, `SnakeLadder.kerA`, `SnakeLadder.kerB`, `SnakeLadder.cokerC`, `SnakeLadder.cokerD`
- `isTwoCokernel_routineVerification`, `isTwoExactPair_connecting_of_shape`,
  `isTwoKernel_kerA_of_isTwoKernel`, `isTwoCokernel_cokerD_of_isTwoCokernel`
- `SnakeLadder.restrictF`, `SnakeLadder.corestrictH`, `SnakeLadder.reducedShortLadder`,
  `isNormalTwoEpi_twoKerMap_of_restrict`, `isNormalTwoMono_twoCokerMap_of_corestrict`,
  `snake_exact_of_short`, `snake_reduction_of_short`

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category Opposite CategoryTheory.Limits

universe w v u

/-! ### 1. Locally Discrete Abelian Categories are 2-Di-Exact (`Ex DiExact`) -/

section LocallyDiscreteAbelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every abelian category `C`, regarded as a locally discrete 2-category `LocallyDiscrete C`, is
2-z-exact (`DI1`). -/
instance instIsTwoZExactLocallyDiscrete : IsTwoZExact (LocallyDiscrete C) where
  exists_twoKernel _ _ f :=
    ⟨LocallyDiscrete.mk (kernel f.as), (kernel.ι f.as).toLoc,
      (isTwoKernel_toLoc_iff_nonempty_isLimit (kernel.ι f.as) f.as).2
        ⟨kernel.condition f.as, ⟨kernelIsKernel f.as⟩⟩⟩
  exists_twoCokernel _ _ f :=
    ⟨LocallyDiscrete.mk (cokernel f.as), (cokernel.π f.as).toLoc,
      (isTwoCokernel_toLoc_iff_nonempty_isColimit f.as (cokernel.π f.as)).2
        ⟨cokernel.condition f.as, ⟨cokernelIsCokernel f.as⟩⟩⟩

/-- Every 1-morphism in `LocallyDiscrete C` for an abelian category `C` is normal, via its
abelian `(coimage, image)` factorisation. -/
theorem isNormal1Cell_locallyDiscrete {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    IsNormal1Cell f := by
  let e : X.as ⟶ Abelian.coimage f.as := Abelian.coimage.π f.as
  let m : Abelian.coimage f.as ⟶ Y.as := Abelian.factorThruCoimage f.as
  have hm_mono : Mono m := inferInstance
  -- In an abelian category, every epimorphism is normal (cokernel of its kernel) and every
  -- monomorphism is normal (kernel of its cokernel).
  have he_norm : IsNormalTwoEpi e.toLoc :=
    ⟨LocallyDiscrete.mk (kernel f.as), (kernel.ι f.as).toLoc,
      (isTwoCokernel_toLoc_iff_nonempty_isColimit (kernel.ι f.as) e).2
        ⟨cokernel.condition (kernel.ι f.as), ⟨cokernelIsCokernel (kernel.ι f.as)⟩⟩⟩
  have hm_norm : IsNormalTwoMono m.toLoc :=
    ⟨LocallyDiscrete.mk (cokernel m), (cokernel.π m).toLoc,
      (isTwoKernel_toLoc_iff_nonempty_isLimit m (cokernel.π m)).2
        ⟨cokernel.condition m, ⟨Abelian.monoIsKernelOfCokernel
          (CokernelCofork.ofπ (cokernel.π m) (cokernel.condition m)) (cokernelIsCokernel m)⟩⟩⟩
  refine ⟨LocallyDiscrete.mk (Abelian.coimage f.as), e.toLoc, m.toLoc, he_norm, hm_norm,
    ⟨eqToIso (Discrete.ext ?_)⟩⟩
  exact (Abelian.coimage.fac f.as).symm

/-- Every abelian category `C`, regarded as `LocallyDiscrete C`, is 2-di-exact (`Ex DiExact`). -/
instance instIsTwoDiExactLocallyDiscrete : IsTwoDiExact (LocallyDiscrete C) where
  isNormal1Cell_of_isAntinormal1Cell _ _ f _ := isNormal1Cell_locallyDiscrete f

end LocallyDiscreteAbelian

/-! ### 2. Snake Ladders and General Building Blocks -/

section SnakeBuildingBlocks

/-- A **snake ladder** in a bicategory `B` consists of two composable horizontal rows
`A —a→ B₀ —b→ C` and `X —c→ Y —d→ Z`, vertical 1-morphisms `f : A ⟶ X`, `g : B₀ ⟶ Y`,
`h : C ⟶ Z`, and invertible 2-cells `φ : a ≫ g ≅ f ≫ c` and `ψ : b ≫ h ≅ g ≫ d` filling the two
squares. -/
structure SnakeLadder (B : Type u) [Bicategory.{w, v} B] where
  /-- Top-left object. -/
  A : B
  /-- Top-middle object. -/
  B₀ : B
  /-- Top-right object. -/
  C : B
  /-- Bottom-left object. -/
  X : B
  /-- Bottom-middle object. -/
  Y : B
  /-- Bottom-right object. -/
  Z : B
  /-- Top-left horizontal 1-morphism `A ⟶ B₀`. -/
  a : A ⟶ B₀
  /-- Top-right horizontal 1-morphism `B₀ ⟶ C`. -/
  b : B₀ ⟶ C
  /-- Bottom-left horizontal 1-morphism `X ⟶ Y`. -/
  c : X ⟶ Y
  /-- Bottom-right horizontal 1-morphism `Y ⟶ Z`. -/
  d : Y ⟶ Z
  /-- Left vertical 1-morphism `A ⟶ X`. -/
  f : A ⟶ X
  /-- Middle vertical 1-morphism `B₀ ⟶ Y`. -/
  g : B₀ ⟶ Y
  /-- Right vertical 1-morphism `C ⟶ Z`. -/
  h : C ⟶ Z
  /-- Left square 2-isomorphism `a ≫ g ≅ f ≫ c`. -/
  φ : a ≫ g ≅ f ≫ c
  /-- Right square 2-isomorphism `b ≫ h ≅ g ≫ d`. -/
  ψ : b ≫ h ≅ g ≫ d

namespace SnakeLadder

/-- Opposite snake ladder in `Bᵒᵖ`, reversing all 1-morphisms and swapping the top and bottom rows:
`(X, Y, Z)` becomes the top row `(Zᵒᵖ, Yᵒᵖ, Xᵒᵖ)` and `(A, B₀, C)` becomes the bottom row
`(Cᵒᵖ, B₀ᵒᵖ, Aᵒᵖ)`. -/
def op {B : Type u} [Bicategory.{w, v} B] (L : SnakeLadder B) : SnakeLadder Bᵒᵖ where
  A := Opposite.op L.Z
  B₀ := Opposite.op L.Y
  C := Opposite.op L.X
  X := Opposite.op L.C
  Y := Opposite.op L.B₀
  Z := Opposite.op L.A
  a := L.d.op
  b := L.c.op
  c := L.b.op
  d := L.a.op
  f := L.h.op
  g := L.g.op
  h := L.f.op
  φ := L.ψ.symm.op2
  ψ := L.φ.symm.op2

section InducedMaps

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]
  (L : SnakeLadder B)

/-- The induced 1-morphism `ā : twoKerObj L.f ⟶ twoKerObj L.g` on 2-kernels. -/
noncomputable def kerA : twoKerObj L.f ⟶ twoKerObj L.g :=
  twoKerMap L.f L.g L.a L.c L.φ.symm

/-- Defining 2-isomorphism `twoKer L.f ≫ L.a ≅ L.kerA ≫ twoKer L.g`. -/
noncomputable def kerAIso : twoKer L.f ≫ L.a ≅ L.kerA ≫ twoKer L.g :=
  twoKerMapIso L.f L.g L.a L.c L.φ.symm

/-- The induced 1-morphism `b̄ : twoKerObj L.g ⟶ twoKerObj L.h` on 2-kernels. -/
noncomputable def kerB : twoKerObj L.g ⟶ twoKerObj L.h :=
  twoKerMap L.g L.h L.b L.d L.ψ.symm

/-- Defining 2-isomorphism `twoKer L.g ≫ L.b ≅ L.kerB ≫ twoKer L.h`. -/
noncomputable def kerBIso : twoKer L.g ≫ L.b ≅ L.kerB ≫ twoKer L.h :=
  twoKerMapIso L.g L.h L.b L.d L.ψ.symm

/-- The induced 1-morphism `c̲ : twoCokerObj L.f ⟶ twoCokerObj L.g` on 2-cokernels. -/
noncomputable def cokerC : twoCokerObj L.f ⟶ twoCokerObj L.g :=
  twoCokerMap L.f L.g L.a L.c L.φ.symm

/-- Defining 2-isomorphism `L.c ≫ twoCoker L.g ≅ twoCoker L.f ≫ L.cokerC`. -/
noncomputable def cokerCIso : L.c ≫ twoCoker L.g ≅ twoCoker L.f ≫ L.cokerC :=
  twoCokerMapIso L.f L.g L.a L.c L.φ.symm

/-- The induced 1-morphism `d̲ : twoCokerObj L.g ⟶ twoCokerObj L.h` on 2-cokernels. -/
noncomputable def cokerD : twoCokerObj L.g ⟶ twoCokerObj L.h :=
  twoCokerMap L.g L.h L.b L.d L.ψ.symm

/-- Defining 2-isomorphism `L.d ≫ twoCoker L.h ≅ twoCoker L.g ≫ L.cokerD`. -/
noncomputable def cokerDIso : L.d ≫ twoCoker L.h ≅ twoCoker L.g ≫ L.cokerD :=
  twoCokerMapIso L.g L.h L.b L.d L.ψ.symm

end InducedMaps

end SnakeLadder

/-! #### 2.1. Routine Verification (`P:RoutineVerification`), Shape (`P:Shape`), and Outer Kernels
(`P:KerBarA`) -/

section RoutineAndShape

variable {B : Type u} [Bicategory.{w, v} B]

/-- Routine verification (`\label{P:RoutineVerification}`): in a bicategory with a strong bizero
object, given:
- `b : B₀ ⟶ C` a 2-cokernel of `a : A ⟶ B₀`,
- `k : Kg ⟶ B₀` with `p : B₀ ⟶ Ig` a 2-cokernel of `k`,
- `k ≫ b ≅ r ≫ i` (`r : Kg ⟶ I`, `i : I ⟶ C`) with `r` a 2-epimorphism,
- `q : C ⟶ Q` a 2-cokernel of `i`,
- `e : A ⟶ If` a 2-epimorphism,
- `ℓ : If ⟶ Ig` with `e ≫ ℓ ≅ a ≫ p`, and
- `π : Ig ⟶ Q` with `p ≫ π ≅ b ≫ q`,
the 1-morphism `π` is a 2-cokernel of `ℓ`. -/
theorem isTwoCokernel_routineVerification [HasStrongBizero B]
    {A B₀ C Kg Ig I Q If : B}
    {a : A ⟶ B₀} {b : B₀ ⟶ C} {k : Kg ⟶ B₀} {p : B₀ ⟶ Ig}
    {r : Kg ⟶ I} {i : I ⟶ C} {q : C ⟶ Q} {e : A ⟶ If} {ℓ : If ⟶ Ig} {π : Ig ⟶ Q}
    (hb : IsTwoCokernel a b) (hp : IsTwoCokernel k p) (hr : IsTwoEpi r) (hq : IsTwoCokernel i q)
    (he : IsTwoEpi e) (αkb : k ≫ b ≅ r ≫ i) (αeℓ : e ≫ ℓ ≅ a ≫ p) (αpπ : p ≫ π ≅ b ≫ q) :
    IsTwoCokernel ℓ π := by
  refine (isTwoCokernel_iff ℓ π).2 ⟨?_, fun W w hw ↦ ?_, ?_⟩
  · -- `e ≫ (ℓ ≫ π) ≅ (a ≫ b) ≫ q` is null, and `e` is a 2-epimorphism, so `ℓ ≫ π` is null.
    have heℓπ : IsEssNull (e ≫ (ℓ ≫ π)) :=
      (hb.comp_isEssNull.comp_right q).of_iso
        (α_ a b q ≪≫ whiskerLeftIso a αpπ.symm ≪≫ (α_ a p π).symm ≪≫
          whiskerRightIso αeℓ.symm π ≪≫ α_ e ℓ π)
    exact he.coreflectsNull (ℓ ≫ π) heℓπ
  · -- Given `w : Ig ⟶ W` with `ℓ ≫ w` null, descend along `b`, then `q`, then cancel `p`.
    have hapw : IsEssNull (a ≫ (p ≫ w)) :=
      (hw.comp_left e).of_iso ((α_ e ℓ w).symm ≪≫ whiskerRightIso αeℓ w ≪≫ α_ a p w)
    obtain ⟨v, ⟨βv⟩⟩ := hb.exists_factor (p ≫ w) hapw
    have hriv : IsEssNull (r ≫ (i ≫ v)) :=
      (hp.comp_isEssNull.comp_right w).of_iso
        (α_ k p w ≪≫ whiskerLeftIso k βv ≪≫ (α_ k b v).symm ≪≫
          whiskerRightIso αkb v ≪≫ α_ r i v)
    have hiv : IsEssNull (i ≫ v) := hr.coreflectsNull (i ≫ v) hriv
    obtain ⟨w', ⟨βw'⟩⟩ := hq.exists_factor v hiv
    have hpw' : p ≫ (π ≫ w') ≅ p ≫ w :=
      (α_ p π w').symm ≪≫ whiskerRightIso αpπ w' ≪≫ α_ b q w' ≪≫
        whiskerLeftIso b βw'.symm ≪≫ βv.symm
    exact ⟨w', ⟨(hp.isTwoEpi.isoOfCompIso hpw').symm⟩⟩
  · -- `p ≫ π ≅ b ≫ q` is a composite of two 2-epimorphisms, and `p` is a 2-epimorphism!
    exact isTwoEpi_of_comp_cofaithful αpπ.symm (hb.isTwoEpi.comp hq.isTwoEpi)
      hp.isTwoEpi.isCofaithful1Cell

/-- Connecting-morphism shape criterion (`\label{P:Shape}`): in a 2-z-exact strict bicategory `B`,
if `q' : Kh ⟶ Qb` is a normal 2-epimorphism (e.g. a 2-cokernel of `b̄ : Kg ⟶ Kh`), `z : Qb ⟶ Kc`
is an internal equivalence, and `m : Kc ⟶ Cf` is a 2-kernel of a normal 1-morphism
`c̲ : Cf ⟶ Cg`, then for `∂ := q' ≫ z ≫ m : Kh ⟶ Cf`:
1. `∂` is a normal 1-morphism;
2. `(∂, c̲)` is 2-exact at `Cf`; and
3. if `q'` is a 2-cokernel of `b̄` and `b̄` is normal, then `(b̄, ∂)` is 2-exact at `Kh`. -/
theorem isTwoExactPair_connecting_of_shape [Bicategory.Strict B] [IsTwoZExact B]
    {Kg Kh Qb Kc Cf Cg : B} {bbar : Kg ⟶ Kh} {q' : Kh ⟶ Qb} {z : Qb ⟶ Kc}
    {m : Kc ⟶ Cf} {cbar : Cf ⟶ Cg}
    (hq' : IsNormalTwoEpi q') [IsEquivalence z] (hm : IsTwoKernel m cbar)
    (hcbar : IsNormal1Cell cbar) :
    IsNormal1Cell (q' ≫ z ≫ m) ∧ IsTwoExactPair (q' ≫ z ≫ m) cbar ∧
      (IsTwoCokernel bbar q' → IsNormal1Cell bbar → IsTwoExactPair bbar (q' ≫ z ≫ m)) := by
  have hqz : IsNormalTwoEpi (q' ≫ z) := hq'.comp_equiv_right z
  have hm_norm : IsNormalTwoMono m := ⟨Cg, cbar, hm⟩
  have hpart_norm : IsNormal1Cell (q' ≫ z ≫ m) :=
    ⟨Kc, q' ≫ z, m, hqz, hm_norm, ⟨(α_ q' z m).symm⟩⟩
  refine ⟨hpart_norm, ?_, fun hq'_cok hbbar ↦ ?_⟩
  · -- `(q' ≫ z, m)` is a normal image factorisation of `∂`, so `twoImg ∂` is equivalent to `m`,
    -- which is a 2-kernel of `c̲`!
    obtain ⟨⟨t, ht, -, ⟨σ⟩⟩, -⟩ := normal_image_factorisation_unique
      hpart_norm.isNormalTwoEpi_normalCoim (twoImg_isNormalTwoMono (q' ≫ z ≫ m))
      (normalCoimIso (q' ≫ z ≫ m)).symm hqz.isTwoEpi hm_norm.isTwoMono (α_ q' z m).symm
    have _ : IsEquivalence t := ht
    let et := IsEquivalence.asEquivalence t
    have hm_img : IsTwoKernel (twoImg (q' ≫ z ≫ m)) cbar :=
      hm.of_equiv_left t σ.symm
    exact (isTwoExactPair_iff_isTwoKernel_twoImg hpart_norm hcbar).2 hm_img
  · -- Take the canonical normal image factorisation `b̄ ≅ normalCoim b̄ ≫ twoImg b̄`.
    have hq'_img : IsTwoCokernel (twoImg bbar) q' :=
      (isTwoCokernel_iff_of_comp_isTwoEpi q' (normalCoimIso bbar).symm
        hbbar.isNormalTwoEpi_normalCoim.isTwoEpi).1 hq'_cok
    have hk_q' : IsTwoKernel (twoImg bbar) q' :=
      (twoImg_isNormalTwoMono bbar).isTwoKernel_of_isTwoCokernel hq'_img
    have hzm_mono : IsTwoMono (z ≫ m) := (IsEquivalence.isTwoMono z).comp hm.isTwoMono
    have hk_part : IsTwoKernel (twoImg bbar) (q' ≫ z ≫ m) :=
      (isTwoKernel_iff_of_comp_isTwoMono (twoImg bbar) (Iso.refl _) hzm_mono).2 hk_q'
    exact (isTwoExactPair_iff_isTwoKernel_twoImg hbbar hpart_norm).2 hk_part

/-- Minimal-cost outer 2-kernel exactness (`\label{P:KerBarA}`, `\label{Rem BarA Cost}`): in any
bicategory with a strong bizero object (without 2-di-exactness, 2-z-exactness, or normality of
`f, g, h`), given 2-kernels `kf : Kf ⟶ A` of `f`, `kg : Kg ⟶ B₀` of `g`, `kh : Kh ⟶ C` of `h` and
induced 1-morphisms `abar : Kf ⟶ Kg` (`kf ≫ a ≅ abar ≫ kg`) and `bbar : Kg ⟶ Kh`
(`kg ≫ b ≅ bbar ≫ kh`) in a snake ladder `L`, if `L.a` is a 2-kernel of `L.b` and `L.c` is a
2-monomorphism, then `abar` is a 2-kernel of `bbar`. -/
theorem isTwoKernel_kerA_of_isTwoKernel {L : SnakeLadder B} [HasStrongBizero B]
    {Kf Kg Kh : B} {kf : Kf ⟶ L.A} {kg : Kg ⟶ L.B₀} {kh : Kh ⟶ L.C}
    {abar : Kf ⟶ Kg} {bbar : Kg ⟶ Kh}
    (hkf : IsTwoKernel kf L.f) (hkg : IsTwoKernel kg L.g) (hkh : IsTwoKernel kh L.h)
    (αa : kf ≫ L.a ≅ abar ≫ kg) (αb : kg ≫ L.b ≅ bbar ≫ kh)
    (hab : IsTwoKernel L.a L.b) (hc : IsTwoMono L.c) :
    IsTwoKernel abar bbar := by
  refine (isTwoKernel_iff abar bbar).2 ⟨?_, fun T x hx ↦ ?_, ?_⟩
  · -- `(abar ≫ bbar) ≫ kh ≅ kf ≫ (a ≫ b)` is null, and `kh` reflects null morphisms.
    have habkh : IsEssNull ((abar ≫ bbar) ≫ kh) :=
      (hab.comp_isEssNull.comp_left kf).of_iso
        ((α_ kf L.a L.b).symm ≪≫ whiskerRightIso αa L.b ≪≫ α_ abar kg L.b ≪≫
          whiskerLeftIso abar αb ≪≫ (α_ abar bbar kh).symm)
    exact hkh.reflectsNull (abar ≫ bbar) habkh
  · -- Given `x : T ⟶ Kg` with `x ≫ bbar` null, lift `x ≫ kg` along `L.a`, reflect nullity along
    -- `L.c`, and lift along `kf`.
    have hxkgb : IsEssNull ((x ≫ kg) ≫ L.b) :=
      (hx.comp_right kh).of_iso
        (α_ x bbar kh ≪≫ whiskerLeftIso x αb.symm ≪≫ (α_ x kg L.b).symm)
    obtain ⟨y, ⟨βy⟩⟩ := hab.exists_factor (x ≫ kg) hxkgb
    have hyfc : IsEssNull ((y ≫ L.f) ≫ L.c) :=
      (hkg.comp_isEssNull.comp_left x).of_iso
        ((α_ x kg L.g).symm ≪≫ whiskerRightIso βy L.g ≪≫ α_ y L.a L.g ≪≫
          whiskerLeftIso y L.φ ≪≫ (α_ y L.f L.c).symm)
    have hyf : IsEssNull (y ≫ L.f) := hc.reflectsNull (y ≫ L.f) hyfc
    obtain ⟨y', ⟨βy'⟩⟩ := hkf.exists_factor y hyf
    have hkg_eq : x ≫ kg ≅ (y' ≫ abar) ≫ kg :=
      βy ≪≫ whiskerRightIso βy' L.a ≪≫ α_ y' kf L.a ≪≫
        whiskerLeftIso y' αa ≪≫ (α_ y' abar kg).symm
    exact ⟨y', ⟨hkg.isTwoMono.isoOfCompIso hkg_eq⟩⟩
  · -- `abar ≫ kg ≅ kf ≫ L.a` is a composite of two 2-monomorphisms, so `abar` is a 2-monomorphism.
    exact isTwoMono_of_comp_faithful αa (hkf.isTwoMono.comp hab.isTwoMono)
      hkg.isTwoMono.isFaithful1Cell

/-- Dual minimal-cost outer 2-cokernel exactness (`\label{P:KerBarA}`): if `L.d` is a 2-cokernel of
`L.c` and `L.b` is a 2-epimorphism, then `dbar` is a 2-cokernel of `cbar`. -/
theorem isTwoCokernel_cokerD_of_isTwoCokernel {L : SnakeLadder B} [HasStrongBizero B]
    {Cf Cg Ch : B} {qf : L.X ⟶ Cf} {qg : L.Y ⟶ Cg} {qh : L.Z ⟶ Ch}
    {cbar : Cf ⟶ Cg} {dbar : Cg ⟶ Ch}
    (hqf : IsTwoCokernel L.f qf) (hqg : IsTwoCokernel L.g qg) (hqh : IsTwoCokernel L.h qh)
    (αc : L.c ≫ qg ≅ qf ≫ cbar) (αd : L.d ≫ qh ≅ qg ≫ dbar)
    (hcd : IsTwoCokernel L.c L.d) (hb : IsTwoEpi L.b) :
    IsTwoCokernel cbar dbar :=
  (isTwoKernel_op_iff dbar cbar).1 <|
    isTwoKernel_kerA_of_isTwoKernel (L := L.op)
      ((isTwoKernel_op_iff qh L.h).2 hqh) ((isTwoKernel_op_iff qg L.g).2 hqg)
      ((isTwoKernel_op_iff qf L.f).2 hqf) αd.op2 αc.op2
      ((isTwoKernel_op_iff L.d L.c).2 hcd) ((isTwoMono_op_iff L.b).2 hb)

/-- Chosen-object specialization of `isTwoKernel_kerA_of_isTwoKernel` (`\label{P:KerBarA}`). -/
theorem SnakeLadder.isTwoKernel_kerA [Bicategory.Strict B] [IsTwoZExact B] (L : SnakeLadder B)
    (hab : IsTwoKernel L.a L.b) (hc : IsTwoMono L.c) :
    IsTwoKernel L.kerA L.kerB :=
  isTwoKernel_kerA_of_isTwoKernel (twoKer_isTwoKernel L.f) (twoKer_isTwoKernel L.g)
    (twoKer_isTwoKernel L.h) L.kerAIso L.kerBIso hab hc

/-- Chosen-object specialization of `isTwoCokernel_cokerD_of_isTwoCokernel`
(`\label{P:KerBarA}`). -/
theorem SnakeLadder.isTwoCokernel_cokerD [Bicategory.Strict B] [IsTwoZExact B] (L : SnakeLadder B)
    (hcd : IsTwoCokernel L.c L.d) (hb : IsTwoEpi L.b) :
    IsTwoCokernel L.cokerC L.cokerD :=
  isTwoCokernel_cokerD_of_isTwoCokernel (twoCoker_isTwoCokernel L.f) (twoCoker_isTwoCokernel L.g)
    (twoCoker_isTwoCokernel L.h) L.cokerCIso L.cokerDIso hcd hb

end RoutineAndShape

/-! #### 2.2. Restriction Along `twoCoim` and Kernel Comparison
(`L:Restriction`, `P:KerComparison`) -/

section RestrictionAndKerComparison

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]

/-- Explicit restriction `f' : twoCoimObj L.a ⟶ L.X` of `L.f` along `twoCoim L.a` when `L.c` is a
2-monomorphism (`\label{L:Restriction}`). -/
noncomputable def SnakeLadder.restrictF (L : SnakeLadder B) (hc : IsTwoMono L.c) :
    twoCoimObj L.a ⟶ L.X :=
  twoCokerDesc (twoKer L.a) L.f <|
    hc.reflectsNull (twoKer L.a ≫ L.f) <|
      ((twoKer_comp_isEssNull L.a).comp_right L.g).of_iso
        (α_ (twoKer L.a) L.a L.g ≪≫ whiskerLeftIso (twoKer L.a) L.φ ≪≫
          (α_ (twoKer L.a) L.f L.c).symm)

/-- Defining 2-isomorphism `twoCoim L.a ≫ L.restrictF hc ≅ L.f` (`\label{L:Restriction}`). -/
noncomputable def SnakeLadder.restrictFIso (L : SnakeLadder B) (hc : IsTwoMono L.c) :
    twoCoim L.a ≫ L.restrictF hc ≅ L.f :=
  (twoCokerDescIso (twoKer L.a) L.f _).symm

/-- Normality of `L.restrictF hc` when `L.f` is normal (`\label{L:Restriction}`). -/
theorem SnakeLadder.isNormal1Cell_restrictF (L : SnakeLadder B) (hc : IsTwoMono L.c)
    (hf : IsNormal1Cell L.f) : IsNormal1Cell (L.restrictF hc) :=
  isNormal1Cell_of_isTwoEpi_comp (twoCoim_isTwoEpi L.a) (hf.of_iso (L.restrictFIso hc).symm)

/-- Restriction lemma (`\label{L:Restriction}`). -/
theorem SnakeLadder.exists_restrict_twoCoim (L : SnakeLadder B)
    (hc : IsTwoMono L.c) (hf : IsNormal1Cell L.f) :
    ∃ (f' : twoCoimObj L.a ⟶ L.X), Nonempty (twoCoim L.a ≫ f' ≅ L.f) ∧ IsNormal1Cell f' :=
  ⟨L.restrictF hc, ⟨L.restrictFIso hc⟩, L.isNormal1Cell_restrictF hc hf⟩

/-- Explicit corestriction `h' : L.C ⟶ twoImgObj L.d` of `L.h` along `twoImg L.d` when `L.b` is a
2-epimorphism (`\label{L:Restriction}`). -/
noncomputable def SnakeLadder.corestrictH (L : SnakeLadder B) (hb : IsTwoEpi L.b) :
    L.C ⟶ twoImgObj L.d :=
  twoKerLift (twoCoker L.d) L.h <|
    hb.coreflectsNull (L.h ≫ twoCoker L.d) <|
      ((twoCoker_comp_isEssNull L.d).comp_left L.g).of_iso
        ((α_ L.g L.d (twoCoker L.d)).symm ≪≫ whiskerRightIso L.ψ.symm (twoCoker L.d) ≪≫
          α_ L.b L.h (twoCoker L.d))

/-- Defining 2-isomorphism `L.corestrictH hb ≫ twoImg L.d ≅ L.h` (`\label{L:Restriction}`). -/
noncomputable def SnakeLadder.corestrictHIso (L : SnakeLadder B) (hb : IsTwoEpi L.b) :
    L.corestrictH hb ≫ twoImg L.d ≅ L.h :=
  (twoKerLiftIso (twoCoker L.d) L.h _).symm

/-- Normality of `L.corestrictH hb` when `L.h` is normal (`\label{L:Restriction}`). -/
theorem SnakeLadder.isNormal1Cell_corestrictH (L : SnakeLadder B) (hb : IsTwoEpi L.b)
    (hh : IsNormal1Cell L.h) : IsNormal1Cell (L.corestrictH hb) :=
  isNormal1Cell_of_comp_isTwoMono (twoImg_isTwoMono L.d) (hh.of_iso (L.corestrictHIso hb).symm)

/-- Dual corestriction lemma (`\label{L:Restriction}`). -/
theorem SnakeLadder.exists_corestrict_twoImg (L : SnakeLadder B)
    (hb : IsTwoEpi L.b) (hh : IsNormal1Cell L.h) :
    ∃ (h' : L.C ⟶ twoImgObj L.d), Nonempty (h' ≫ twoImg L.d ≅ L.h) ∧ IsNormal1Cell h' :=
  ⟨L.corestrictH hb, ⟨L.corestrictHIso hb⟩, L.isNormal1Cell_corestrictH hb hh⟩

/-- The short-row snake ladder `L₀` obtained from `L` by replacing `L.a` by
`coimToImg L.a ≫ twoImg L.a` and `L.d` by `normalCoim L.d` (`\label{SS:GeneralCase}`). -/
noncomputable def SnakeLadder.reducedShortLadder (L : SnakeLadder B)
    (hc : IsTwoMono L.c) (hb : IsTwoEpi L.b) : SnakeLadder B where
  A := twoCoimObj L.a
  B₀ := L.B₀
  C := L.C
  X := L.X
  Y := L.Y
  Z := twoImgObj L.d
  a := coimToImg L.a ≫ twoImg L.a
  b := L.b
  c := L.c
  d := normalCoim L.d
  f := L.restrictF hc
  g := L.g
  h := L.corestrictH hb
  φ := (twoCoim_isTwoEpi L.a).isoOfCompIso <|
    (α_ (twoCoim L.a) (coimToImg L.a ≫ twoImg L.a) L.g).symm ≪≫
      whiskerRightIso (coimToImgIso L.a) L.g ≪≫ L.φ ≪≫
      whiskerRightIso (L.restrictFIso hc).symm L.c ≪≫
      α_ (twoCoim L.a) (L.restrictF hc) L.c
  ψ := (twoImg_isTwoMono L.d).isoOfCompIso <|
    α_ L.b (L.corestrictH hb) (twoImg L.d) ≪≫
      whiskerLeftIso L.b (L.corestrictHIso hb) ≪≫ L.ψ ≪≫
      whiskerLeftIso L.g (normalCoimIso L.d).symm ≪≫
      (α_ L.g (normalCoim L.d) (twoImg L.d)).symm

/-- Canonical internal equivalence `twoKerObj L.h ⟶ twoKerObj (L.corestrictH hb)` induced by
`L.corestrictHIso hb` (`\label{SS:GeneralCase}`). -/
noncomputable def SnakeLadder.kerCorestrictEquiv (L : SnakeLadder B) (hb : IsTwoEpi L.b) :
    twoKerObj L.h ⟶ twoKerObj (L.corestrictH hb) :=
  Classical.choose <|
    (twoKer_isTwoKernel L.h).exists_equivalence <|
      (isTwoKernel_iff_of_comp_isTwoMono (twoKer (L.corestrictH hb))
        (L.corestrictHIso hb).symm (twoImg_isTwoMono L.d)).2
        (twoKer_isTwoKernel (L.corestrictH hb))

/-- `L.kerCorestrictEquiv hb` is an internal equivalence. -/
theorem SnakeLadder.isEquivalence_kerCorestrictEquiv (L : SnakeLadder B) (hb : IsTwoEpi L.b) :
    IsEquivalence (L.kerCorestrictEquiv hb) :=
  (Classical.choose_spec <|
    (twoKer_isTwoKernel L.h).exists_equivalence <|
      (isTwoKernel_iff_of_comp_isTwoMono (twoKer (L.corestrictH hb))
        (L.corestrictHIso hb).symm (twoImg_isTwoMono L.d)).2
        (twoKer_isTwoKernel (L.corestrictH hb))).1

/-- Defining 2-isomorphism `twoKer L.h ≅ L.kerCorestrictEquiv hb ≫ twoKer (L.corestrictH hb)`. -/
noncomputable def SnakeLadder.kerCorestrictEquivIso (L : SnakeLadder B) (hb : IsTwoEpi L.b) :
    twoKer L.h ≅ L.kerCorestrictEquiv hb ≫ twoKer (L.corestrictH hb) :=
  (Classical.choose_spec <|
    (twoKer_isTwoKernel L.h).exists_equivalence <|
      (isTwoKernel_iff_of_comp_isTwoMono (twoKer (L.corestrictH hb))
        (L.corestrictHIso hb).symm (twoImg_isTwoMono L.d)).2
        (twoKer_isTwoKernel (L.corestrictH hb))).2.some

/-- Canonical internal equivalence `twoCokerObj (L.restrictF hc) ⟶ twoCokerObj L.f` induced by
`L.restrictFIso hc` (`\label{SS:GeneralCase}`). -/
noncomputable def SnakeLadder.cokerRestrictEquiv (L : SnakeLadder B) (hc : IsTwoMono L.c) :
    twoCokerObj (L.restrictF hc) ⟶ twoCokerObj L.f :=
  Classical.choose <|
    ((isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker (L.restrictF hc))
      (L.restrictFIso hc).symm (twoCoim_isTwoEpi L.a)).2
      (twoCoker_isTwoCokernel (L.restrictF hc))).exists_equivalence
      (twoCoker_isTwoCokernel L.f)

/-- `L.cokerRestrictEquiv hc` is an internal equivalence. -/
theorem SnakeLadder.isEquivalence_cokerRestrictEquiv (L : SnakeLadder B) (hc : IsTwoMono L.c) :
    IsEquivalence (L.cokerRestrictEquiv hc) :=
  (Classical.choose_spec <|
    ((isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker (L.restrictF hc))
      (L.restrictFIso hc).symm (twoCoim_isTwoEpi L.a)).2
      (twoCoker_isTwoCokernel (L.restrictF hc))).exists_equivalence
      (twoCoker_isTwoCokernel L.f)).1

/-- Defining 2-isomorphism `twoCoker L.f ≅ twoCoker (L.restrictF hc) ≫ L.cokerRestrictEquiv hc`. -/
noncomputable def SnakeLadder.cokerRestrictEquivIso (L : SnakeLadder B) (hc : IsTwoMono L.c) :
    twoCoker L.f ≅ twoCoker (L.restrictF hc) ≫ L.cokerRestrictEquiv hc :=
  (Classical.choose_spec <|
    ((isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker (L.restrictF hc))
      (L.restrictFIso hc).symm (twoCoim_isTwoEpi L.a)).2
      (twoCoker_isTwoCokernel (L.restrictF hc))).exists_equivalence
      (twoCoker_isTwoCokernel L.f)).2.some

/-- Kernel comparison proposition (`\label{P:KerComparison}`): in a homologically self-dual
2-z-exact strict bicategory `B`, given `e : A ⟶ Q` a normal 2-epimorphism, `f : A ⟶ X` normal, and
`f' : Q ⟶ X` with `αf' : e ≫ f' ≅ f`, the induced comparison on 2-kernels
`ā'' := twoKerMap f f' e (𝟙 X) (ρ_ f ≪≫ αf'.symm) : twoKerObj f ⟶ twoKerObj f'` is a normal
2-epimorphism. -/
theorem isNormalTwoEpi_twoKerMap_of_restrict [IsHomologicallySelfDual B]
    {A Q X : B} {e : A ⟶ Q} {f : A ⟶ X} {f' : Q ⟶ X}
    (he : IsNormalTwoEpi e) (hf : IsNormal1Cell f) (αf' : e ≫ f' ≅ f) :
    IsNormalTwoEpi (twoKerMap f f' e (𝟙 X) (ρ_ f ≪≫ αf'.symm)) := by
  have hke_f : IsEssNull (twoKer e ≫ f) :=
    ((twoKer_comp_isEssNull e).comp_right f').of_iso
      (α_ (twoKer e) e f' ≪≫ whiskerLeftIso (twoKer e) αf')
  let v : twoKerObj e ⟶ twoKerObj f := twoKerLift f (twoKer e) hke_f
  let αv : twoKer e ≅ v ≫ twoKer f := twoKerLiftIso f (twoKer e) hke_f
  have hke_nc : IsEssNull (twoKer e ≫ normalCoim f) :=
    (twoImg_isTwoMono f).reflectsNull _
      (hke_f.of_iso (whiskerLeftIso (twoKer e) (normalCoimIso f).symm ≪≫
        (α_ (twoKer e) (normalCoim f) (twoImg f)).symm))
  have hec : IsTwoCokernel (twoKer e) e := he.isTwoCokernel_of_isTwoKernel (twoKer_isTwoKernel e)
  obtain ⟨w, ⟨αw⟩⟩ := hec.exists_factor (normalCoim f) hke_nc
  let P : PureConfiguration B :=
    { A := twoKerObj e, Y := A, C := Q, X := twoKerObj f, Z := twoImgObj f
      a := twoKer e, b := e, topExact := he.isShortTwoExact_twoKer
      c := twoKer f, d := normalCoim f, botExact := hf.isShortTwoExact_normalCoim
      f := v, h := w, θf := αv, θh := αw.symm }
  have hwf' : w ≫ twoImg f ≅ f' :=
    he.isTwoEpi.isoOfCompIso
      ((α_ e w (twoImg f)).symm ≪≫ whiskerRightIso αw.symm (twoImg f) ≪≫
        normalCoimIso f ≪≫ αf'.symm)
  have hkw_f' : IsTwoKernel (twoKer w) f' :=
    (isTwoKernel_iff_of_comp_isTwoMono (twoKer w) hwf'.symm (twoImg_isTwoMono f)).2
      (twoKer_isTwoKernel w)
  obtain ⟨u, hu, ⟨αu⟩⟩ := hkw_f'.exists_equivalence (twoKer_isTwoKernel f')
  have _ : IsEquivalence u := hu
  let abar'' := twoKerMap f f' e (𝟙 X) (ρ_ f ≪≫ αf'.symm)
  have hcomp_kf' : (twoCoker v ≫ P.pureSnakeComparison ≫ u) ≫ twoKer f' ≅ abar'' ≫ twoKer f' :=
    α_ (twoCoker v) (P.pureSnakeComparison ≫ u) (twoKer f') ≪≫
      whiskerLeftIso (twoCoker v) (α_ P.pureSnakeComparison u (twoKer f') ≪≫
        whiskerLeftIso P.pureSnakeComparison αu.symm) ≪≫
      P.pureSnakeComparisonIso ≪≫
      twoKerMapIso f f' e (𝟙 X) (ρ_ f ≪≫ αf'.symm)
  have hiso : twoCoker v ≫ P.pureSnakeComparison ≫ u ≅ abar'' :=
    (twoKer_isTwoMono f').isoOfCompIso hcomp_kf'
  have _ : IsEquivalence (P.pureSnakeComparison ≫ u) := isEquivalence_comp P.pureSnakeComparison u
  exact ((twoCoker_isNormalTwoEpi v).comp_equiv_right (P.pureSnakeComparison ≫ u)).of_iso hiso

/-- Dual cokernel comparison proposition (`\label{P:KerComparison}`): in a homologically self-dual
2-z-exact strict bicategory `B`, given `m : I ⟶ Z` a normal 2-monomorphism, `h : C ⟶ Z` normal,
and `h' : C ⟶ I` with `αh' : h' ≫ m ≅ h`, the induced comparison on 2-cokernels
`d̲'' := twoCokerMap h' h (𝟙 C) m (αh' ≪≫ (λ_ h).symm) : twoCokerObj h' ⟶ twoCokerObj h` is a
normal 2-monomorphism. -/
theorem isNormalTwoMono_twoCokerMap_of_corestrict [IsHomologicallySelfDual B]
    {C I Z : B} {m : I ⟶ Z} {h : C ⟶ Z} {h' : C ⟶ I}
    (hm : IsNormalTwoMono m) (hh : IsNormal1Cell h) (αh' : h' ≫ m ≅ h) :
    IsNormalTwoMono (twoCokerMap h' h (𝟙 C) m (αh' ≪≫ (λ_ h).symm)) := by
  let d'' := twoCokerMap h' h (𝟙 C) m (αh' ≪≫ (λ_ h).symm)
  have he_op : IsNormalTwoEpi (twoKerMap h.op h'.op m.op (𝟙 (Opposite.op C))
      (ρ_ h.op ≪≫ αh'.op2.symm)) :=
    isNormalTwoEpi_twoKerMap_of_restrict
      ((isNormalTwoEpi_op_iff m).2 hm) ((isNormal1Cell_op_iff h).2 hh) αh'.op2
  have hk_qh : IsTwoKernel (twoCoker h).op h.op :=
    (isTwoKernel_op_iff (twoCoker h) h).2 (twoCoker_isTwoCokernel h)
  have hk_qh' : IsTwoKernel (twoCoker h').op h'.op :=
    (isTwoKernel_op_iff (twoCoker h') h').2 (twoCoker_isTwoCokernel h')
  obtain ⟨u, hu, ⟨αu⟩⟩ := hk_qh.exists_equivalence (twoKer_isTwoKernel h.op)
  obtain ⟨v, hv, ⟨αv⟩⟩ := (twoKer_isTwoKernel h'.op).exists_equivalence hk_qh'
  have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
  let km := twoKerMap h.op h'.op m.op (𝟙 (Opposite.op C)) (ρ_ h.op ≪≫ αh'.op2.symm)
  have hcomm : (u ≫ km ≫ v) ≫ (twoCoker h').op ≅ d''.op ≫ (twoCoker h').op := by
    calc
      (u ≫ km ≫ v) ≫ (twoCoker h').op
        ≅ u ≫ km ≫ (v ≫ (twoCoker h').op) :=
            α_ u (km ≫ v) (twoCoker h').op ≪≫ whiskerLeftIso u (α_ km v (twoCoker h').op)
      _ ≅ u ≫ km ≫ twoKer h'.op :=
            whiskerLeftIso u (whiskerLeftIso km αv.symm)
      _ ≅ u ≫ (twoKer h.op ≫ m.op) :=
            whiskerLeftIso u (twoKerMapIso h.op h'.op m.op (𝟙 _) _).symm
      _ ≅ (u ≫ twoKer h.op) ≫ m.op := (α_ u (twoKer h.op) m.op).symm
      _ ≅ (twoCoker h).op ≫ m.op := whiskerRightIso αu.symm m.op
      _ ≅ d''.op ≫ (twoCoker h').op :=
            (twoCokerMapIso h' h (𝟙 C) m (αh' ≪≫ (λ_ h).symm)).op2
  have hiso : u ≫ km ≫ v ≅ d''.op := hk_qh'.isTwoMono.isoOfCompIso hcomm
  have hd''_op : IsNormalTwoEpi d''.op :=
    (he_op.comp_equiv_right v |>.comp_equiv_left u).of_iso hiso
  exact (isNormalTwoEpi_op_iff d'').1 hd''_op

end RestrictionAndKerComparison

end SnakeBuildingBlocks

/-! ### 3. General Reduction from 2-Exact Rows to Short 2-Exact Rows (`SS:GeneralCase`) -/

section GeneralReduction

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]

/-- Exactness of `B₀ —b→ C → 0` (`IsTwoExactPair b (toBizero C)`) is equivalent to `b` being a
normal 2-epimorphism. -/
theorem isTwoExactPair_toBizero_iff {B₀ C : B} (b : B₀ ⟶ C) :
    IsTwoExactPair b (toBizero C) ↔ IsNormalTwoEpi b := by
  constructor
  · intro hb0
    have htriv : IsTrivialObj (twoCokerObj b) := by
      have hcok : IsTwoCokernel b (twoCoim (toBizero C)) := hb0.isTwoCokernel_twoCoim
      have hk_id : IsTwoKernel (𝟙 C) (toBizero C) :=
        (isTwoKernel_iff (𝟙 C) (toBizero C)).2
          ⟨(isBizero_bizeroObj B).isTrivialObj.isEssNull_to _,
           fun _ z _ ↦ ⟨z, ⟨(ρ_ z).symm⟩⟩, IsEquivalence.isTwoMono (𝟙 C)⟩
      obtain ⟨u, hu, ⟨αu⟩⟩ := (twoKer_isTwoKernel (toBizero C)).exists_equivalence hk_id
      have _ : IsEquivalence u := hu
      have hcok_coim : IsTwoCokernel (𝟙 C) (twoCoim (toBizero C)) :=
        (isTwoCokernel_iff_of_comp_isTwoEpi (twoCoim (toBizero C)) αu (IsEquivalence.isTwoEpi u)).1
          (twoCoim_isTwoCokernel (toBizero C))
      have htriv_coim : IsTrivialObj (twoCoimObj (toBizero C)) :=
        (IsEquivalence.isTwoEpi (𝟙 C)).isTrivialObj_of_isTwoCokernel hcok_coim
      obtain ⟨v, hv, -⟩ := (twoCoker_isTwoCokernel b).exists_equivalence hcok
      have _ : IsEquivalence v := hv
      obtain ⟨e0, _⟩ := (isTrivialObj_iff_exists_equivalence _).1 htriv_coim
      exact (isTrivialObj_iff_exists_equivalence _).2 ⟨v ≫ e0, isEquivalence_comp v e0⟩
    exact hb0.1.isNormalTwoEpi_of_isTrivialObj_cokernel (twoCoker_isTwoCokernel b) htriv
  · intro hb_epi
    have hn0 : IsNormal1Cell (toBizero C) :=
      ((isBizero_bizeroObj B).isTrivialObj.isEssNull_to (toBizero C)).isNormal1Cell
    refine (isTwoExactPair_iff_isEssNull_dinversion hb_epi.isNormal1Cell hn0
      ((isBizero_bizeroObj B).isTrivialObj.isEssNull_to _)).2 ?_
    exact (hb_epi.isTwoEpi.isTrivialObj_of_isTwoCokernel (twoCoker_isTwoCokernel b)).isEssNull_to _

/-- Dual: exactness of `0 → X —c→ Y` (`IsTwoExactPair (fromBizero X) c`) is equivalent to `c` being
a normal 2-monomorphism. -/
theorem isTwoExactPair_fromBizero_iff {X Y : B} (c : X ⟶ Y) :
    IsTwoExactPair (fromBizero X) c ↔ IsNormalTwoMono c := by
  constructor
  · intro hc0
    have htriv : IsTrivialObj (twoKerObj c) := by
      have hker : IsTwoKernel (twoImg (fromBizero X)) c := hc0.isTwoKernel_twoImg
      have htriv_img : IsTrivialObj (twoImgObj (fromBizero X)) :=
        (hc0.1.isEssNull_iff_isTrivialObj_twoImgObj).1
          ((isBizero_bizeroObj B).isTrivialObj.isEssNull_from (fromBizero X))
      obtain ⟨u, hu, -⟩ := (twoKer_isTwoKernel c).exists_equivalence hker
      have _ : IsEquivalence u := hu
      obtain ⟨e0, _⟩ := (isTrivialObj_iff_exists_equivalence _).1 htriv_img
      exact (isTrivialObj_iff_exists_equivalence _).2 ⟨u ≫ e0, isEquivalence_comp u e0⟩
    exact hc0.2.1.isNormalTwoMono_of_isTrivialObj_kernel (twoKer_isTwoKernel c) htriv
  · intro hc_mono
    have hn0 : IsNormal1Cell (fromBizero X) :=
      ((isBizero_bizeroObj B).isTrivialObj.isEssNull_from (fromBizero X)).isNormal1Cell
    refine (isTwoExactPair_iff_isEssNull_dinversion hn0 hc_mono.isNormal1Cell
      ((isBizero_bizeroObj B).isTrivialObj.isEssNull_from _)).2 ?_
    exact (hc_mono.isTwoMono.isTrivialObj_of_isTwoKernel (twoKer_isTwoKernel c)).isEssNull_from _

/-- Top row of `L.reducedShortLadder` is short 2-exact (`\label{SS:GeneralCase}`). -/
theorem SnakeLadder.isShortTwoExact_reducedShortLadder_top (L : SnakeLadder B)
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b) (hc : IsTwoMono L.c) :
    IsShortTwoExact (L.reducedShortLadder hc hb_epi.isTwoEpi).a
      (L.reducedShortLadder hc hb_epi.isTwoEpi).b := by
  have heq : IsEquivalence (coimToImg L.a) := htop.1.isEquivalence_coimToImg
  exact hb_epi.isShortTwoExact_of_isTwoKernel
    (@IsTwoKernel.of_equiv_left _ _ _ _ _ _ _ _ _ _ htop.isTwoKernel_twoImg (coimToImg L.a) heq
      (Iso.refl _))

/-- Bottom row of `L.reducedShortLadder` is short 2-exact (`\label{SS:GeneralCase}`). -/
theorem SnakeLadder.isShortTwoExact_reducedShortLadder_bot (L : SnakeLadder B)
    (hb : IsTwoEpi L.b) (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d) :
    IsShortTwoExact (L.reducedShortLadder hc_mono.isTwoMono hb).c
      (L.reducedShortLadder hc_mono.isTwoMono hb).d := by
  have heq : IsEquivalence (coimToImg L.d) := hbot.2.1.isEquivalence_coimToImg
  have hcd_coim : IsShortTwoExact L.c (twoCoim L.d) :=
    hc_mono.isShortTwoExact_of_isTwoCokernel hbot.isTwoCokernel_twoCoim
  exact ⟨(isTwoKernel_iff_of_comp_isTwoMono L.c (Iso.refl _)
      (@IsEquivalence.isTwoMono _ _ _ _ (coimToImg L.d) heq)).2 hcd_coim.1,
    @IsTwoCokernel.of_equiv_right _ _ _ _ _ _ _ _ _ _ hcd_coim.2 (coimToImg L.d) heq (Iso.refl _)⟩

/-- Explicit transport of exactness from `L.reducedShortLadder` to `L` along
`L.kerCorestrictEquiv` and `L.cokerRestrictEquiv` (`\label{SS:GeneralCase}`). -/
theorem snake_exact_of_short [IsHomologicallySelfDual B]
    (L : SnakeLadder B)
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hh : IsNormal1Cell L.h)
    (dConn₀ : twoKerObj (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).h ⟶
      twoCokerObj (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).f)
    (hdConn₀_norm : IsNormal1Cell dConn₀)
    (hbbar₀_norm : IsNormal1Cell (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).kerB)
    (hcbar₀_norm : IsNormal1Cell (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).cokerC)
    (hex_bd₀ : IsTwoExactPair (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).kerB dConn₀)
    (hex_d₀c : IsTwoExactPair dConn₀
      (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).cokerC) :
    let dConn := L.kerCorestrictEquiv hb_epi.isTwoEpi ≫ dConn₀ ≫
      L.cokerRestrictEquiv hc_mono.isTwoMono
    IsNormal1Cell dConn ∧
    IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
    IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
    (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
    (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) := by
  intro dConn
  let a' : twoCoimObj L.a ⟶ L.B₀ := coimToImg L.a ≫ twoImg L.a
  let αa : twoCoim L.a ≫ a' ≅ L.a := coimToImgIso L.a
  let d' : L.Y ⟶ twoImgObj L.d := normalCoim L.d
  let αd : d' ≫ twoImg L.d ≅ L.d := normalCoimIso L.d
  have ha'b : IsShortTwoExact (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).a
      (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).b :=
    L.isShortTwoExact_reducedShortLadder_top htop hb_epi hc_mono.isTwoMono
  have hcd' : IsShortTwoExact (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).c
      (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).d :=
    L.isShortTwoExact_reducedShortLadder_bot hb_epi.isTwoEpi hc_mono hbot
  let f' := L.restrictF hc_mono.isTwoMono
  let αf' := L.restrictFIso hc_mono.isTwoMono
  let h' := L.corestrictH hb_epi.isTwoEpi
  let αh' := L.corestrictHIso hb_epi.isTwoEpi
  let L₀ := L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi
  let uKh := L.kerCorestrictEquiv hb_epi.isTwoEpi
  have _ : IsEquivalence uKh := L.isEquivalence_kerCorestrictEquiv hb_epi.isTwoEpi
  let αuKh := L.kerCorestrictEquivIso hb_epi.isTwoEpi
  let euKh := IsEquivalence.asEquivalence uKh
  let vCf := L.cokerRestrictEquiv hc_mono.isTwoMono
  have _ : IsEquivalence vCf := L.isEquivalence_cokerRestrictEquiv hc_mono.isTwoMono
  let αvCf := L.cokerRestrictEquivIso hc_mono.isTwoMono
  let evCf := IsEquivalence.asEquivalence vCf
  have hdConn_norm : IsNormal1Cell dConn :=
    (isNormal1Cell_iff_comp_equiv uKh vCf (Iso.refl _)).2 hdConn₀_norm
  have hkerB_comp : (L.kerB ≫ uKh) ≫ twoKer h' ≅ L₀.kerB ≫ twoKer h' :=
    α_ L.kerB uKh (twoKer h') ≪≫ whiskerLeftIso L.kerB αuKh.symm ≪≫
      L.kerBIso.symm ≪≫ L₀.kerBIso
  have hkerB_iso : L.kerB ≫ uKh ≅ L₀.kerB := (twoKer_isTwoMono h').isoOfCompIso hkerB_comp
  have hkerB_eq : L.kerB ≅ (𝟙 _) ≫ L₀.kerB ≫ euKh.inv :=
    (ρ_ L.kerB).symm ≪≫ whiskerLeftIso L.kerB euKh.unit ≪≫
      (α_ L.kerB uKh euKh.inv).symm ≪≫ whiskerRightIso hkerB_iso euKh.inv ≪≫
      (λ_ (L₀.kerB ≫ euKh.inv)).symm
  have hbbar_norm : IsNormal1Cell L.kerB :=
    (isNormal1Cell_iff_comp_equiv (𝟙 _) euKh.inv hkerB_eq).2 hbbar₀_norm
  have hcokerC_comp : twoCoker f' ≫ (vCf ≫ L.cokerC) ≅ twoCoker f' ≫ L₀.cokerC :=
    (α_ (twoCoker f') vCf L.cokerC).symm ≪≫ whiskerRightIso αvCf.symm L.cokerC ≪≫
      L.cokerCIso.symm ≪≫ L₀.cokerCIso
  have hcokerC_iso : vCf ≫ L.cokerC ≅ L₀.cokerC :=
    (twoCoker_isTwoEpi f').isoOfCompIso hcokerC_comp
  have hcokerC_eq : L.cokerC ≅ evCf.inv ≫ L₀.cokerC ≫ (𝟙 _) :=
    (λ_ L.cokerC).symm ≪≫ whiskerRightIso evCf.counit.symm L.cokerC ≪≫
      α_ evCf.inv vCf L.cokerC ≪≫ whiskerLeftIso evCf.inv (hcokerC_iso ≪≫ (ρ_ L₀.cokerC).symm)
  have hcbar_norm : IsNormal1Cell L.cokerC :=
    (isNormal1Cell_iff_comp_equiv evCf.inv (𝟙 _) hcokerC_eq).2 hcbar₀_norm
  have hex_bd : IsTwoExactPair L.kerB dConn := by
    have hcomp_null : IsEssNull (L.kerB ≫ dConn) := by
      have hiso_bd : L.kerB ≫ dConn ≅ L₀.kerB ≫ dConn₀ ≫ vCf :=
        (α_ L.kerB uKh (dConn₀ ≫ vCf)).symm ≪≫ whiskerRightIso hkerB_iso (dConn₀ ≫ vCf)
      exact ((hex_bd₀.comp_isEssNull.comp_right vCf).of_iso (α_ L₀.kerB dConn₀ vCf)).of_iso
        hiso_bd.symm
    refine (isTwoExactPair_iff_isEssNull_dinversion hbbar_norm hdConn_norm hcomp_null).2 ?_
    have hk_d : IsTwoKernel (twoKer dConn ≫ uKh) dConn₀ := by
      have hk1 : IsTwoKernel (twoKer dConn) (uKh ≫ dConn₀) :=
        (isTwoKernel_iff_of_comp_isTwoMono (twoKer dConn) (α_ uKh dConn₀ vCf).symm
          (IsEquivalence.isTwoMono vCf)).1 (twoKer_isTwoKernel dConn)
      have hk2 := hk1.comp_equiv (𝟙 _) uKh
      exact (hk2.of_iso_ker (λ_ _)).of_iso
        ((α_ euKh.inv uKh dConn₀).symm ≪≫ whiskerRightIso euKh.counit dConn₀ ≪≫ λ_ dConn₀)
    have hc1' : IsTwoCokernel L₀.kerB (euKh.inv ≫ twoCoker L.kerB) := by
      refine (isTwoCokernel_iff _ _).2 ⟨?_, fun Z z hz ↦ ?_,
        (IsEquivalence.isTwoEpi euKh.inv).comp (twoCoker_isTwoEpi L.kerB)⟩
      · have h1 : (L.kerB ≫ uKh) ≫ (euKh.inv ≫ twoCoker L.kerB) ≅ L.kerB ≫ twoCoker L.kerB :=
          α_ L.kerB uKh (euKh.inv ≫ twoCoker L.kerB) ≪≫
            whiskerLeftIso L.kerB ((α_ uKh euKh.inv (twoCoker L.kerB)).symm ≪≫
              whiskerRightIso euKh.unit.symm (twoCoker L.kerB) ≪≫ λ_ (twoCoker L.kerB))
        exact (twoCoker_comp_isEssNull L.kerB).of_iso
          (whiskerRightIso hkerB_iso.symm _ ≪≫ h1).symm
      · obtain ⟨w, ⟨β⟩⟩ := (twoCoker_isTwoCokernel L.kerB).exists_factor (uKh ≫ z)
          ((hz.of_iso (whiskerRightIso hkerB_iso.symm z)).of_iso (α_ L.kerB uKh z))
        exact ⟨w, ⟨(λ_ z).symm ≪≫ whiskerRightIso euKh.counit.symm z ≪≫
          α_ euKh.inv uKh z ≪≫ whiskerLeftIso euKh.inv β ≪≫
          (α_ euKh.inv (twoCoker L.kerB) w).symm⟩⟩
    obtain ⟨p, -, ⟨αp⟩⟩ := hk_d.exists_equivalence (twoKer_isTwoKernel dConn₀)
    obtain ⟨q, -, ⟨αq⟩⟩ := (twoCoker_isTwoCokernel L₀.kerB).exists_equivalence hc1'
    have hdinv0 : IsEssNull (twoKer dConn₀ ≫ twoCoker L₀.kerB) :=
      (isTwoExactPair_iff_isEssNull_dinversion hbbar₀_norm hdConn₀_norm
        hex_bd₀.comp_isEssNull).1 hex_bd₀
    have hmid : IsEssNull ((twoKer dConn ≫ uKh) ≫ (euKh.inv ≫ twoCoker L.kerB)) := by
      have hiso_pq : (twoKer dConn ≫ uKh) ≫ (euKh.inv ≫ twoCoker L.kerB) ≅
          p ≫ (twoKer dConn₀ ≫ twoCoker L₀.kerB) ≫ q :=
        whiskerRightIso αp _ ≪≫ whiskerLeftIso (p ≫ twoKer dConn₀) αq ≪≫
          α_ p (twoKer dConn₀) (twoCoker L₀.kerB ≫ q) ≪≫
          whiskerLeftIso p (α_ (twoKer dConn₀) (twoCoker L₀.kerB) q).symm
      exact ((hdinv0.comp_right q).comp_left p).of_iso hiso_pq.symm
    have hcancel : (twoKer dConn ≫ uKh) ≫ (euKh.inv ≫ twoCoker L.kerB) ≅
        twoKer dConn ≫ twoCoker L.kerB :=
      α_ (twoKer dConn) uKh (euKh.inv ≫ twoCoker L.kerB) ≪≫
        whiskerLeftIso (twoKer dConn) ((α_ uKh euKh.inv (twoCoker L.kerB)).symm ≪≫
          whiskerRightIso euKh.unit.symm (twoCoker L.kerB) ≪≫ λ_ (twoCoker L.kerB))
    exact hmid.of_iso hcancel
  have hex_dc : IsTwoExactPair dConn L.cokerC := by
    have hcomp_null : IsEssNull (dConn ≫ L.cokerC) := by
      have hiso_dc : dConn ≫ L.cokerC ≅ uKh ≫ (dConn₀ ≫ L₀.cokerC) :=
        α_ uKh (dConn₀ ≫ vCf) L.cokerC ≪≫
          whiskerLeftIso uKh (α_ dConn₀ vCf L.cokerC ≪≫ whiskerLeftIso dConn₀ hcokerC_iso)
      exact (hex_d₀c.comp_isEssNull.comp_left uKh).of_iso hiso_dc.symm
    refine (isTwoExactPair_iff_isEssNull_dinversion hdConn_norm hcbar_norm hcomp_null).2 ?_
    have hk_c : IsTwoKernel (twoKer L.cokerC ≫ evCf.inv) L₀.cokerC := by
      refine (isTwoKernel_iff _ _).2 ⟨?_, fun Z z hz ↦ ?_,
        (twoKer_isTwoMono L.cokerC).comp (IsEquivalence.isTwoMono evCf.inv)⟩
      · have h1 : (twoKer L.cokerC ≫ evCf.inv) ≫ (vCf ≫ L.cokerC) ≅
            twoKer L.cokerC ≫ L.cokerC :=
          α_ (twoKer L.cokerC) evCf.inv (vCf ≫ L.cokerC) ≪≫
            whiskerLeftIso (twoKer L.cokerC) ((α_ evCf.inv vCf L.cokerC).symm ≪≫
              whiskerRightIso evCf.counit L.cokerC ≪≫ λ_ L.cokerC)
        exact (twoKer_comp_isEssNull L.cokerC).of_iso
          (whiskerLeftIso _ hcokerC_iso.symm ≪≫ h1).symm
      · obtain ⟨w, ⟨β⟩⟩ := (twoKer_isTwoKernel L.cokerC).exists_factor (z ≫ vCf)
          ((hz.of_iso (whiskerLeftIso z hcokerC_iso.symm)).of_iso (α_ z vCf L.cokerC).symm)
        exact ⟨w, ⟨(ρ_ z).symm ≪≫ whiskerLeftIso z evCf.unit ≪≫
          (α_ z vCf evCf.inv).symm ≪≫ whiskerRightIso β evCf.inv ≪≫
          α_ w (twoKer L.cokerC) evCf.inv⟩⟩
    have hc_d : IsTwoCokernel dConn₀ (vCf ≫ twoCoker dConn) := by
      have hc1 : IsTwoCokernel (dConn₀ ≫ vCf) (twoCoker dConn) :=
        (isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker dConn) (Iso.refl _)
          (IsEquivalence.isTwoEpi uKh)).1 (twoCoker_isTwoCokernel dConn)
      refine (isTwoCokernel_iff _ _).2 ⟨hc1.comp_isEssNull.of_iso (α_ dConn₀ vCf (twoCoker dConn)),
        fun Z z hz ↦ ?_, (IsEquivalence.isTwoEpi vCf).comp (twoCoker_isTwoEpi dConn)⟩
      obtain ⟨w, ⟨β⟩⟩ := hc1.exists_factor (evCf.inv ≫ z)
        (hz.of_iso (whiskerRightIso ((ρ_ dConn₀).symm ≪≫ whiskerLeftIso dConn₀ evCf.unit ≪≫
          (α_ dConn₀ vCf evCf.inv).symm) z ≪≫
          α_ (dConn₀ ≫ vCf) evCf.inv z))
      refine ⟨w, ⟨?_⟩⟩
      calc
        z ≅ (vCf ≫ evCf.inv) ≫ z := (λ_ z).symm ≪≫ whiskerRightIso evCf.unit z
        _ ≅ vCf ≫ (evCf.inv ≫ z) := α_ vCf evCf.inv z
        _ ≅ vCf ≫ (twoCoker dConn ≫ w) := whiskerLeftIso vCf β
        _ ≅ (vCf ≫ twoCoker dConn) ≫ w := (α_ vCf (twoCoker dConn) w).symm
    obtain ⟨p, -, ⟨αp⟩⟩ := hk_c.exists_equivalence (twoKer_isTwoKernel L₀.cokerC)
    obtain ⟨q, -, ⟨αq⟩⟩ := (twoCoker_isTwoCokernel dConn₀).exists_equivalence hc_d
    have hdinv0 : IsEssNull (twoKer L₀.cokerC ≫ twoCoker dConn₀) :=
      (isTwoExactPair_iff_isEssNull_dinversion hdConn₀_norm hcbar₀_norm
        hex_d₀c.comp_isEssNull).1 hex_d₀c
    have hmid : IsEssNull ((twoKer L.cokerC ≫ evCf.inv) ≫ (vCf ≫ twoCoker dConn)) := by
      have hiso_pq : (twoKer L.cokerC ≫ evCf.inv) ≫ (vCf ≫ twoCoker dConn) ≅
          p ≫ (twoKer L₀.cokerC ≫ twoCoker dConn₀) ≫ q :=
        whiskerRightIso αp _ ≪≫ whiskerLeftIso (p ≫ twoKer L₀.cokerC) αq ≪≫
          α_ p (twoKer L₀.cokerC) (twoCoker dConn₀ ≫ q) ≪≫
          whiskerLeftIso p (α_ (twoKer L₀.cokerC) (twoCoker dConn₀) q).symm
      exact ((hdinv0.comp_right q).comp_left p).of_iso hiso_pq.symm
    have hcancel : (twoKer L.cokerC ≫ evCf.inv) ≫ (vCf ≫ twoCoker dConn) ≅
        twoKer L.cokerC ≫ twoCoker dConn :=
      α_ (twoKer L.cokerC) evCf.inv (vCf ≫ twoCoker dConn) ≪≫
        whiskerLeftIso (twoKer L.cokerC) ((α_ evCf.inv vCf (twoCoker dConn)).symm ≪≫
          whiskerRightIso evCf.counit (twoCoker dConn) ≪≫ λ_ (twoCoker dConn))
    exact hmid.of_iso hcancel
  have hex_ab : IsTwoExactPair L.kerA L.kerB := by
    let abar'' := twoKerMap L.f f' (twoCoim L.a) (𝟙 L.X) (ρ_ L.f ≪≫ αf'.symm)
    have habar''_epi : IsNormalTwoEpi abar'' :=
      isNormalTwoEpi_twoKerMap_of_restrict (twoCoim_isNormalTwoEpi L.a) hf αf'
    have habar'_ker0 : IsTwoKernel L₀.kerA L₀.kerB :=
      L₀.isTwoKernel_kerA ha'b.1 hc_mono.isTwoMono
    have habar'_ker : IsTwoKernel L₀.kerA L.kerB :=
      (isTwoKernel_iff_of_comp_isTwoMono L₀.kerA hkerB_iso.symm (IsEquivalence.isTwoMono uKh)).1
        habar'_ker0
    have hkerA_comp : L.kerA ≫ twoKer L.g ≅ (abar'' ≫ L₀.kerA) ≫ twoKer L.g :=
      L.kerAIso.symm ≪≫ whiskerLeftIso (twoKer L.f) αa.symm ≪≫
        (α_ (twoKer L.f) (twoCoim L.a) a').symm ≪≫
        whiskerRightIso (twoKerMapIso L.f f' (twoCoim L.a) (𝟙 L.X) _) a' ≪≫
        α_ abar'' (twoKer f') a' ≪≫ whiskerLeftIso abar'' L₀.kerAIso ≪≫
        (α_ abar'' L₀.kerA (twoKer L.g)).symm
    have hkerA_fac : L.kerA ≅ abar'' ≫ L₀.kerA :=
      (twoKer_isTwoMono L.g).isoOfCompIso hkerA_comp
    have habar'_mono : IsNormalTwoMono L₀.kerA := ⟨_, L.kerB, habar'_ker⟩
    have hkerA_norm : IsNormal1Cell L.kerA :=
      ⟨_, abar'', L₀.kerA, habar''_epi, habar'_mono, ⟨hkerA_fac⟩⟩
    obtain ⟨⟨t, ht, -, ⟨σ⟩⟩, -⟩ := normal_image_factorisation_unique
      hkerA_norm.isNormalTwoEpi_normalCoim (twoImg_isNormalTwoMono L.kerA)
      (normalCoimIso L.kerA).symm habar''_epi.isTwoEpi habar'_mono.isTwoMono hkerA_fac
    exact (isTwoExactPair_iff_isTwoKernel_twoImg hkerA_norm hbbar_norm).2
      (@IsTwoKernel.of_equiv_left _ _ _ _ _ _ _ _ _ _ habar'_ker t ht σ.symm)
  have hex_cd : IsTwoExactPair L.cokerC L.cokerD := by
    let dbar'' := twoCokerMap h' L.h (𝟙 L.C) (twoImg L.d) (αh' ≪≫ (λ_ L.h).symm)
    have hdbar''_mono : IsNormalTwoMono dbar'' :=
      isNormalTwoMono_twoCokerMap_of_corestrict (twoImg_isNormalTwoMono L.d) hh αh'
    have hdbar'_cok0 : IsTwoCokernel L₀.cokerC L₀.cokerD :=
      L₀.isTwoCokernel_cokerD hcd'.2 hb_epi.isTwoEpi
    have hdbar'_cok : IsTwoCokernel L.cokerC L₀.cokerD :=
      (isTwoCokernel_iff_of_comp_isTwoEpi L₀.cokerD hcokerC_iso.symm (IsEquivalence.isTwoEpi vCf)).1
        hdbar'_cok0
    have hcokerD_comp : twoCoker L.g ≫ L.cokerD ≅ twoCoker L.g ≫ (L₀.cokerD ≫ dbar'') :=
      L.cokerDIso.symm ≪≫ whiskerRightIso αd.symm (twoCoker L.h) ≪≫
        α_ d' (twoImg L.d) (twoCoker L.h) ≪≫
        whiskerLeftIso d' (twoCokerMapIso h' L.h (𝟙 L.C) (twoImg L.d) _) ≪≫
        (α_ d' (twoCoker h') dbar'').symm ≪≫ whiskerRightIso L₀.cokerDIso dbar'' ≪≫
        α_ (twoCoker L.g) L₀.cokerD dbar''
    have hcokerD_fac : L.cokerD ≅ L₀.cokerD ≫ dbar'' :=
      (twoCoker_isTwoEpi L.g).isoOfCompIso hcokerD_comp
    have hdbar'_epi : IsNormalTwoEpi L₀.cokerD := ⟨_, L.cokerC, hdbar'_cok⟩
    have hcokerD_norm : IsNormal1Cell L.cokerD :=
      ⟨_, L₀.cokerD, dbar'', hdbar'_epi, hdbar''_mono, ⟨hcokerD_fac⟩⟩
    have _ : IsEquivalence (coimToImg L.cokerD) := hcokerD_norm.isEquivalence_coimToImg
    obtain ⟨⟨t, ht, ⟨γ⟩, -⟩, -⟩ := normal_image_factorisation_unique
      (twoCoim_isNormalTwoEpi L.cokerD)
      ((twoImg_isNormalTwoMono L.cokerD).comp_equiv_left (coimToImg L.cokerD))
      (coimToImgIso L.cokerD).symm hdbar'_epi.isTwoEpi hdbar''_mono.isTwoMono hcokerD_fac
    have _ : IsEquivalence t := ht
    let et := IsEquivalence.asEquivalence t
    have hcoim_iso : twoCoim L.cokerD ≅ L₀.cokerD ≫ et.inv :=
      (ρ_ (twoCoim L.cokerD)).symm ≪≫ whiskerLeftIso (twoCoim L.cokerD) et.unit ≪≫
        (α_ (twoCoim L.cokerD) t et.inv).symm ≪≫ whiskerRightIso γ.symm et.inv
    exact (isTwoExactPair_iff_isTwoCokernel_twoCoim hcbar_norm hcokerD_norm).2
      (hdbar'_cok.of_equiv_right et.inv hcoim_iso)
  exact ⟨hdConn_norm, hex_ab, hex_bd, hex_dc, hex_cd,
    fun hab ↦ L.isTwoKernel_kerA hab hc_mono.isTwoMono,
    fun hcd ↦ L.isTwoCokernel_cokerD hcd hb_epi.isTwoEpi⟩

/-- General reduction of the Snake Lemma from arbitrary 2-exact rows (`A —a→ B₀ —b→ C → 0` and
`0 → X —c→ Y —d→ Z`) to short 2-exact rows (`\label{SS:GeneralCase}`, `\label{L:Restriction}`,
`\label{P:KerComparison}`). -/
theorem snake_reduction_of_short [IsHomologicallySelfDual B]
    (hshort : ∀ (L₀ : SnakeLadder B),
      IsShortTwoExact L₀.a L₀.b → IsShortTwoExact L₀.c L₀.d →
      IsNormal1Cell L₀.f → IsNormal1Cell L₀.g → IsNormal1Cell L₀.h →
      ∃ dConn₀ : twoKerObj L₀.h ⟶ twoCokerObj L₀.f,
        IsNormal1Cell dConn₀ ∧ IsNormal1Cell L₀.kerB ∧ IsNormal1Cell L₀.cokerC ∧
        IsTwoExactPair L₀.kerB dConn₀ ∧ IsTwoExactPair dConn₀ L₀.cokerC)
    (L : SnakeLadder B)
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧
      IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
      IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
      (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
      (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) := by
  obtain ⟨dConn₀, hd₀, hb₀, hc₀, hex₁, hex₂⟩ :=
    hshort (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi)
      (L.isShortTwoExact_reducedShortLadder_top htop hb_epi hc_mono.isTwoMono)
      (L.isShortTwoExact_reducedShortLadder_bot hb_epi.isTwoEpi hc_mono hbot)
      (L.isNormal1Cell_restrictF hc_mono.isTwoMono hf) hg
      (L.isNormal1Cell_corestrictH hb_epi.isTwoEpi hh)
  exact ⟨_, snake_exact_of_short L htop hb_epi hc_mono hbot hf hh dConn₀ hd₀ hb₀ hc₀ hex₁ hex₂⟩

end GeneralReduction


end Papers.arxiv_2609_06428
