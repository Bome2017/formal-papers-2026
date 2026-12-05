module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Stannett, "Definability from
   Factorised Symmetry in Ultrapowers", arXiv:2607.29366 (v1), https://arxiv.org/abs/2607.29366v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.ModelTheory.Algebra.Field.Basic
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.ModelTheory.Order
public import Papers.arxiv_2607_29366.GeomDefs

import Mathlib.Data.Rat.Init

/-!
# Induced Coordinate Geometries in Ultrapowers and Non-Vacuity Witnesses

This module formalizes Definition 3.1 (`CoordGeometry.ultrapower`), the canonical coordinate
identification `ultrapowerCoordEquiv : (Fin d → F)^U ≃ (F^U)^d`, and the induced
isomorphism `G^U ≃ G(F^U)` (`CoordGeometry.ultrapowerGeometryEquiv`) of Section 3.1, together
with non-vacuous concrete coordinate geometries over `ℝ`, `ℚ`, and `ZMod 3`.

## Main declarations

- `Papers.arxiv_2607_29366.ultrapowerCoordEquiv`: canonical bijection between
  `Ultrapower U (Fin d → F)` and `Fin d → Ultrapower U F`.
- `Papers.arxiv_2607_29366.CoordGeometry.ultrapower`: the induced coordinate geometry
  $\mathcal{G}(\mathcal{F}^U)$ in an ultrapower (Definition 3.1).
- `Papers.arxiv_2607_29366.CoordGeometry.ultrapowerGeometryEquiv`: the `G.geomLang`-isomorphism
  between `Ultrapower U (Fin d → F)` and `(G.ultrapower U).geomStruct`.
- `Papers.arxiv_2607_29366.r2PlaneGeometry`, `Papers.arxiv_2607_29366.q2PlaneGeometry`,
  `Papers.arxiv_2607_29366.f3PlaneGeometry`: concrete non-vacuity witnesses for ordered-field
  and unordered-field coordinate geometries.

## Source correspondence

- Compiled source:
  `stannett_-_factorised_symmetry_in_ultrapowers.tex`,
  Section 3.1 and standing assumptions in Section 4.1.

## Formalization Notes

None.
-/

public section

open Filter FirstOrder FirstOrder.Language

namespace Papers.arxiv_2607_29366

open PaperLib.FirstOrder.Language

universe u v w z

section UltrapowerGeometry

/-- Canonical coordinate equivalence `(Fin d → F)^U ≃ (F^U)^d` identifying ultrapower tuples
with tuples in the ultrapower (Section 3.1). -/
@[expose] noncomputable def ultrapowerCoordEquiv {d : ℕ} {F : Type w} {I : Type z}
    (U : Ultrafilter I) : Ultrapower U (Fin d → F) ≃ (Fin d → Ultrapower U F) where
  toFun q j := Quotient.liftOn' q (fun f ↦ (fun i ↦ f i j : Ultrapower U F)) (by
    intro f₁ f₂ hEq
    exact Quotient.sound' (Eventually.mono hEq fun i hi ↦ congrFun hi j))
  invFun x := (fun i j ↦ Quotient.out (x j) i : Ultrapower U (Fin d → F))
  left_inv q := by
    refine Quotient.inductionOn' q fun f ↦ Quotient.sound' ?_
    have hcoord : ∀ j : Fin d,
        ∀ᶠ i in U, @Quotient.out (I → F) (U.toFilter.productSetoid fun _ ↦ F)
          (fun i ↦ f i j : Ultrapower U F) i = f i j := fun j ↦ by
      have hq : ((@Quotient.out (I → F) (U.toFilter.productSetoid fun _ ↦ F)
            (fun i ↦ f i j : Ultrapower U F)) : Ultrapower U F) =
          (fun i ↦ f i j : Ultrapower U F) :=
        @Quotient.out_eq (I → F) (U.toFilter.productSetoid fun _ ↦ F)
          (fun i ↦ f i j : Ultrapower U F)
      exact Quotient.exact' hq
    have hall : ∀ᶠ i in U, ∀ j : Fin d,
        @Quotient.out (I → F) (U.toFilter.productSetoid fun _ ↦ F)
          (fun i ↦ f i j : Ultrapower U F) i = f i j :=
      Filter.eventually_all.mpr hcoord
    exact Eventually.mono hall fun i hi ↦ funext fun j ↦ hi j
  right_inv x := by
    ext j
    exact @Quotient.out_eq (I → F) (U.toFilter.productSetoid fun _ ↦ F) (x j)

/-- Evaluating `ultrapowerCoordEquiv` on a representative function `f : I → Fin d → F`. -/
@[simp]
theorem ultrapowerCoordEquiv_coe {d : ℕ} {F : Type w} {I : Type z} (U : Ultrafilter I)
    (f : I → Fin d → F) (j : Fin d) :
    ultrapowerCoordEquiv U (f : Ultrapower U (Fin d → F)) j =
      (fun i ↦ f i j : Ultrapower U F) :=
  rfl

/-- Evaluating `(ultrapowerCoordEquiv U).symm` on constant points `Ultrapower.const U ∘ x`. -/
@[simp]
theorem ultrapowerCoordEquiv_const {d : ℕ} {F : Type w} {I : Type z} (U : Ultrafilter I)
    (x : Fin d → F) :
    ultrapowerCoordEquiv U (Ultrapower.const U x) = fun j ↦ Ultrapower.const U (x j) :=
  rfl

/-- Evaluating `(ultrapowerCoordEquiv U).symm` on an `I`-indexed family of points. -/
@[simp]
theorem ultrapowerCoordEquiv_symm_coe {d : ℕ} {F : Type w} {I : Type z} (U : Ultrafilter I)
    (f : Fin d → I → F) :
    (ultrapowerCoordEquiv U).symm (fun j ↦ (f j : Ultrapower U F)) =
      (fun i j ↦ f j i : Ultrapower U (Fin d → F)) := by
  apply (ultrapowerCoordEquiv U).injective
  have hL : (ultrapowerCoordEquiv U) ((ultrapowerCoordEquiv U).symm
      (fun j ↦ (f j : Ultrapower U F))) = fun j ↦ (f j : Ultrapower U F) :=
    (ultrapowerCoordEquiv U).apply_symm_apply _
  rw [hL]
  ext j
  rfl

/-- `L`-definable coordinate geometry `G(F^U)` induced in the ultrapower `Ultrapower U F`
(Definition 3.1). Note that `φ.reduct (Ultrapower U F)` coincides definitionally with the
ultraproduct of `φ.reduct F`, so `BaseKind.ultrapower_model U` furnishes `baseModel`. -/
@[expose] noncomputable def CoordGeometry.ultrapower {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F]
    (G : CoordGeometry k φ d F) {I : Type z} (U : Ultrafilter I) :
    CoordGeometry k φ d (Ultrapower U F) :=
  let _ := φ.reduct F
  { baseModel := @BaseKind.ultrapower_model k F (φ.reduct F) G.baseModel I U
    numPrims := G.numPrims
    arity := G.arity
    primFormula := G.primFormula }

/-- The number of auxiliary primitives of `G.ultrapower U` equals `G.numPrims`. -/
@[simp]
theorem CoordGeometry.ultrapower_numPrims {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {I : Type z}
    (U : Ultrafilter I) :
    (G.ultrapower U).numPrims = G.numPrims :=
  rfl

/-- The geometry language `(G.ultrapower U).geomLang` is identical to `G.geomLang`. -/
theorem CoordGeometry.ultrapower_geomLang {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {I : Type z}
    (U : Ultrafilter I) :
    (G.ultrapower U).geomLang = G.geomLang :=
  rfl

/-- `keyRel` in the ultrapower `Ultrapower U F` is the ultrapower extension of `keyRel k d F`
transported along `ultrapowerCoordEquiv U` (Section 3.2). -/
theorem mem_ultrapower_keyRel_iff {k : BaseKind} {d : ℕ} {F : Type w}
    [k.lang.Structure F] [F ⊨ k.theory] {I : Type z} (U : Ultrafilter I)
    (xs : Fin 3 → Fin d → Ultrapower U F) :
    xs ∈ @keyRel k d (Ultrapower U F) _ (BaseKind.ultrapower_model U) ↔
      ((ultrapowerCoordEquiv U).symm ∘ xs) ∈ Ultrapower.relExtension U (keyRel k d F) := by
  let _ := k.nonempty_of_model F
  have _ : Nonempty (Fin d → F) := ⟨fun _ ↦ Classical.arbitrary F⟩
  have hrel : xs ∈ @keyRel k d (Ultrapower U F) _ (BaseKind.ultrapower_model U) ↔
      coordPack xs ∈ Ultrapower.relExtension U ((coordPackEquiv 3 d F) '' keyRel k d F) := by
    let _ := BaseKind.ultrapower_model (F := F) (k := k) U
    have hset : ((coordPackEquiv 3 d F) '' keyRel k d F) =
        Set.ofPred (fun v : Fin (3 * d) → F ↦ (keyFormula k d).Realize v) := by
      ext v
      rw [mem_image_coordPackEquiv, Set.mem_ofPred_eq]
      change coordUnpack v ∈ keyRel k d F ↔ (keyFormula k d).Realize v
      exact (realize_keyFormula v).symm
    have hsetU : coordPack xs ∈ Set.ofPred (fun v : Fin (3 * d) → Ultrapower U F ↦
        (keyFormula k d).Realize v) ↔ xs ∈ keyRel k d (Ultrapower U F) := by
      rw [Set.mem_ofPred_eq, realize_keyFormula, coordUnpack_coordPack]
    rw [← hsetU, hset, Ultrapower.relExtension_eq_setOfPred_of_formula U (keyFormula k d)]
  rw [hrel]
  have hxs : ∀ m, ∃ f : I → Fin d → F,
      (f : Ultrapower U (Fin d → F)) = (ultrapowerCoordEquiv U).symm (xs m) :=
    fun m ↦ Quotient.inductionOn' ((ultrapowerCoordEquiv U).symm (xs m)) fun f ↦ ⟨f, rfl⟩
  choose f hf using hxs
  have hxs_eq : ∀ m j, xs m j = (fun a ↦ f m a j : Ultrapower U F) := fun m j ↦ by
    have h1 := congrFun (congrArg (ultrapowerCoordEquiv U) (hf m).symm) j
    simpa [Equiv.apply_symm_apply] using h1
  let gfn : Fin (3 * d) → I → F := fun q a ↦
    f (finProdFinEquiv.symm q).1 a (finProdFinEquiv.symm q).2
  have hpack : coordPack xs = fun q ↦ (gfn q : Ultrapower U F) := by
    ext q
    rw [coordPack_apply, hxs_eq]
  have hcoe : (coordPack xs) ∈
      Ultrapower.relExtension U ((coordPackEquiv 3 d F) '' keyRel k d F) ↔
      ∀ᶠ a in U, (fun q ↦ gfn q a) ∈ (coordPackEquiv 3 d F) '' keyRel k d F := by
    rw [hpack]
    exact Ultrapower.coe_mem_relExtension_iff U gfn
  rw [hcoe, Ultrapower.mem_relExtension_iff]
  constructor
  · intro hev
    refine ⟨f, hf, ?_⟩
    exact Eventually.mono hev fun a ha ↦ by
      rw [mem_image_coordPackEquiv] at ha
      have hcoord : (coordUnpack fun q ↦ gfn q a) = fun m ↦ f m a := by
        ext m j
        rw [coordUnpack_apply]
        dsimp only [gfn]
        rw [finProdFinEquiv.symm_apply_apply]
      rwa [hcoord] at ha
  · rintro ⟨g, hg, hev⟩
    have hfg : ∀ m, ∀ᶠ a in U, f m a = g m a := fun m ↦
      Quotient.exact' ((hf m).trans (hg m).symm)
    have hall : ∀ᶠ a in U, ∀ m, f m a = g m a := Filter.eventually_all.mpr hfg
    exact Eventually.mono (hall.and hev) fun a ⟨hfa, hga⟩ ↦ by
      rw [mem_image_coordPackEquiv]
      have hcoord : (coordUnpack fun q ↦ gfn q a) = fun m ↦ g m a := by
        ext m j
        rw [coordUnpack_apply]
        dsimp only [gfn]
        rw [finProdFinEquiv.symm_apply_apply, hfa m]
      rwa [hcoord]

/-- The key relation `(G.ultrapower U).keyRel` in the induced geometry equals the ultrapower
extension of `G.keyRel` transported along `ultrapowerCoordEquiv U`. -/
theorem CoordGeometry.mem_ultrapower_keyRel_iff {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) (xs : Fin 3 → Fin d → Ultrapower U F) :
    xs ∈ (G.ultrapower U).keyRel ↔
      ((ultrapowerCoordEquiv U).symm ∘ xs) ∈ Ultrapower.relExtension U G.keyRel := by
  let _ := φ.reduct F
  let _ := G.baseModel
  exact @Papers.arxiv_2607_29366.mem_ultrapower_keyRel_iff k d F (φ.reduct F) G.baseModel I U xs

/-- Every primitive relation of `G.ultrapower U` is the ultrapower extension of `G.primRel i`
transported along `ultrapowerCoordEquiv U` (Section 3.2). -/
theorem CoordGeometry.mem_ultrapower_primRel_iff {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) (i : Fin G.numPrims)
    (xs : Fin (G.arity i) → Fin d → Ultrapower U F) :
    xs ∈ (G.ultrapower U).primRel i ↔
      ((ultrapowerCoordEquiv U).symm ∘ xs) ∈ Ultrapower.relExtension U (G.primRel i) := by
  let _ := φ.reduct F
  let _ := G.baseModel
  let _ := k.nonempty_of_model F
  have _ : Nonempty (Fin d → F) := ⟨fun _ ↦ Classical.arbitrary F⟩
  have hrel : xs ∈ (G.ultrapower U).primRel i ↔
      coordPack xs ∈
        Ultrapower.relExtension U ((coordPackEquiv (G.arity i) d F) '' G.primRel i) := by
    have hset : ((coordPackEquiv (G.arity i) d F) '' G.primRel i) =
        Set.ofPred (fun v : Fin (G.arity i * d) → F ↦ (G.primFormula i).Realize v) := by
      ext v
      rw [mem_image_coordPackEquiv, Set.mem_ofPred_eq]
      change (G.primFormula i).Realize (coordPack (coordUnpack v)) ↔ (G.primFormula i).Realize v
      rw [coordPack_coordUnpack]
    have hlhs : xs ∈ (G.ultrapower U).primRel i ↔
        coordPack xs ∈ Set.ofPred (fun v : Fin (G.arity i * d) → Ultrapower U F ↦
          (G.primFormula i).Realize v) :=
      Iff.rfl
    rw [hlhs, hset, Ultrapower.relExtension_eq_setOfPred_of_formula U (G.primFormula i)]
  rw [hrel]
  have hxs : ∀ m, ∃ f : I → Fin d → F,
      (f : Ultrapower U (Fin d → F)) = (ultrapowerCoordEquiv U).symm (xs m) :=
    fun m ↦ Quotient.inductionOn' ((ultrapowerCoordEquiv U).symm (xs m)) fun f ↦ ⟨f, rfl⟩
  choose f hf using hxs
  have hxs_eq : ∀ m j, xs m j = (fun a ↦ f m a j : Ultrapower U F) := fun m j ↦ by
    have h1 := congrFun (congrArg (ultrapowerCoordEquiv U) (hf m).symm) j
    simpa [Equiv.apply_symm_apply] using h1
  let gfn : Fin (G.arity i * d) → I → F := fun q a ↦
    f (finProdFinEquiv.symm q).1 a (finProdFinEquiv.symm q).2
  have hpack : coordPack xs = fun q ↦ (gfn q : Ultrapower U F) := by
    ext q
    rw [coordPack_apply, hxs_eq]
  have hcoe : (coordPack xs) ∈
      Ultrapower.relExtension U ((coordPackEquiv (G.arity i) d F) '' G.primRel i) ↔
      ∀ᶠ a in U, (fun q ↦ gfn q a) ∈ (coordPackEquiv (G.arity i) d F) '' G.primRel i := by
    rw [hpack]
    exact Ultrapower.coe_mem_relExtension_iff U gfn
  rw [hcoe, Ultrapower.mem_relExtension_iff]
  constructor
  · intro hev
    refine ⟨f, hf, ?_⟩
    exact Eventually.mono hev fun a ha ↦ by
      rw [mem_image_coordPackEquiv] at ha
      have hcoord : (coordUnpack fun q ↦ gfn q a) = fun m ↦ f m a := by
        ext m j
        rw [coordUnpack_apply]
        dsimp only [gfn]
        rw [finProdFinEquiv.symm_apply_apply]
      rwa [hcoord] at ha
  · rintro ⟨g, hg, hev⟩
    have hfg : ∀ m, ∀ᶠ a in U, f m a = g m a := fun m ↦
      Quotient.exact' ((hf m).trans (hg m).symm)
    have hall : ∀ᶠ a in U, ∀ m, f m a = g m a := Filter.eventually_all.mpr hfg
    exact Eventually.mono (hall.and hev) fun a ⟨hfa, hga⟩ ↦ by
      rw [mem_image_coordPackEquiv]
      have hcoord : (coordUnpack fun q ↦ gfn q a) = fun m ↦ g m a := by
        ext m j
        rw [coordUnpack_apply]
        dsimp only [gfn]
        rw [finProdFinEquiv.symm_apply_apply, hfa m]
      rwa [hcoord]

/-- Canonical `G.geomLang`-isomorphism `G^U ≃ G(F^U)` induced by `ultrapowerCoordEquiv U`
(Section 3.1, Definition 3.1 & Corollary 3.4). -/
noncomputable def CoordGeometry.ultrapowerGeometryEquiv {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) :
    let _ := G.geomStruct
    let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
    let _ : G.geomLang.Structure (Ultrapower U (Fin d → F)) := Ultraproduct.structure
    (Ultrapower U (Fin d → F)) ≃[G.geomLang] (Fin d → Ultrapower U F) :=
  let _ := G.geomStruct
  let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
  let _ : G.geomLang.Structure (Ultrapower U (Fin d → F)) := Ultraproduct.structure
  { toEquiv := ultrapowerCoordEquiv U
    map_fun' := fun {_} f _ ↦ PEmpty.elim f
    map_rel' := fun {n} r xs ↦ by
      rcases r with ⟨p, hp⟩
      cases p with
      | none =>
        dsimp only [Option.elim] at hp
        subst hp
        have hxs : ∀ m, ∃ f : I → Fin d → F, (f : Ultrapower U (Fin d → F)) = xs m :=
          fun m ↦ Quotient.inductionOn' (xs m) fun f ↦ ⟨f, rfl⟩
        choose f hf using hxs
        have hxsf : xs = fun m ↦ (f m : Ultrapower U (Fin d → F)) := funext fun m ↦ (hf m).symm
        have hlhs : ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl) ∈
            (G.ultrapower U).keyRel ↔
            (fun m ↦ (ultrapowerCoordEquiv U).symm (ultrapowerCoordEquiv U (xs m))) ∈
              Ultrapower.relExtension U G.keyRel :=
          G.mem_ultrapower_keyRel_iff U ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl)
        have hlhs' : ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl) ∈
            (G.ultrapower U).keyRel ↔
            xs ∈ Ultrapower.relExtension U G.keyRel := by
          simpa [Equiv.symm_apply_apply] using hlhs
        have hrel : @Structure.RelMap G.geomLang (Ultrapower U (Fin d → F))
            (Ultraproduct.structure) 3 G.keySymb (fun m ↦ (f m : Ultrapower U (Fin d → F))) ↔
            ∀ᶠ i in U, @Structure.RelMap G.geomLang (Fin d → F) G.geomStruct 3 G.keySymb
              (fun m ↦ f m i) := by
          change (@Structure.RelMap G.geomLang
              (U.toFilter.Product fun _ ↦ (Fin d → F)) _ 3 G.keySymb
              fun m ↦ (⟦fun i ↦ f m i⟧ : U.toFilter.Product fun _ ↦ (Fin d → F))) ↔ _
          exact relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ (Fin d → F))
            G.keySymb (fun m i ↦ f m i)
        have hcoe := Ultrapower.coe_mem_relExtension_iff U f (R := G.keyRel)
        have hev : (∀ᶠ i in U, @Structure.RelMap G.geomLang (Fin d → F) G.geomStruct 3 G.keySymb
              (fun m ↦ f m i)) ↔ ∀ᶠ i in U, (fun m ↦ f m i) ∈ G.keyRel :=
          eventually_congr (Eventually.of_forall fun i ↦ G.relMap_keySymb (fun m ↦ f m i))
        have hrhs : @Structure.RelMap G.geomLang (Ultrapower U (Fin d → F))
            (Ultraproduct.structure) 3 G.keySymb xs ↔
            xs ∈ Ultrapower.relExtension U G.keyRel := by
          rw [hxsf]
          exact hrel.trans (hev.trans hcoe.symm)
        change ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl) ∈
            (G.ultrapower U).keyRel ↔ _
        exact hlhs'.trans hrhs.symm
      | some i =>
        dsimp only [Option.elim] at hp
        subst hp
        have hxs : ∀ m, ∃ f : I → Fin d → F, (f : Ultrapower U (Fin d → F)) = xs m :=
          fun m ↦ Quotient.inductionOn' (xs m) fun f ↦ ⟨f, rfl⟩
        choose f hf using hxs
        have hxsf : xs = fun m ↦ (f m : Ultrapower U (Fin d → F)) := funext fun m ↦ (hf m).symm
        have hlhs : ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl) ∈
            (G.ultrapower U).primRel i ↔
            (fun m ↦ (ultrapowerCoordEquiv U).symm (ultrapowerCoordEquiv U (xs m))) ∈
              Ultrapower.relExtension U (G.primRel i) :=
          G.mem_ultrapower_primRel_iff U i ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl)
        have hlhs' : ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl) ∈
            (G.ultrapower U).primRel i ↔
            xs ∈ Ultrapower.relExtension U (G.primRel i) := by
          simpa [Equiv.symm_apply_apply] using hlhs
        have hrel : @Structure.RelMap G.geomLang (Ultrapower U (Fin d → F))
            (Ultraproduct.structure) (G.arity i) (G.primSymb i)
              (fun m ↦ (f m : Ultrapower U (Fin d → F))) ↔
            ∀ᶠ a in U, @Structure.RelMap G.geomLang (Fin d → F) G.geomStruct (G.arity i)
              (G.primSymb i) (fun m ↦ f m a) := by
          change (@Structure.RelMap G.geomLang
              (U.toFilter.Product fun _ ↦ (Fin d → F)) _ (G.arity i) (G.primSymb i)
              fun m ↦ (⟦fun a ↦ f m a⟧ : U.toFilter.Product fun _ ↦ (Fin d → F))) ↔ _
          exact relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ (Fin d → F))
            (G.primSymb i) (fun m a ↦ f m a)
        have hcoe := Ultrapower.coe_mem_relExtension_iff U f (R := G.primRel i)
        have hev : (∀ᶠ a in U, @Structure.RelMap G.geomLang (Fin d → F) G.geomStruct (G.arity i)
              (G.primSymb i) (fun m ↦ f m a)) ↔ ∀ᶠ a in U, (fun m ↦ f m a) ∈ G.primRel i :=
          eventually_congr (Eventually.of_forall fun a ↦ G.relMap_primSymb i (fun m ↦ f m a))
        have hrhs : @Structure.RelMap G.geomLang (Ultrapower U (Fin d → F))
            (Ultraproduct.structure) (G.arity i) (G.primSymb i) xs ↔
            xs ∈ Ultrapower.relExtension U (G.primRel i) := by
          rw [hxsf]
          exact hrel.trans (hev.trans hcoe.symm)
        change ((ultrapowerCoordEquiv U).toFun ∘ xs ∘ Fin.cast rfl) ∈
            (G.ultrapower U).primRel i ↔ _
        exact hlhs'.trans hrhs.symm }

end UltrapowerGeometry

section NonVacuityWitnesses

/-- Standard `(Language.ring.sum Language.order)` structure on any field `F` equipped with
`CompatibleRing F` and `Language.order.Structure F`. -/
@[instance_reducible]
noncomputable def orderedFieldStructure (F : Type w) [Field F]
    [FirstOrder.Ring.CompatibleRing F] [Language.order.Structure F] :
    (Language.ring.sum Language.order).Structure F :=
  @Language.sumStructure Language.ring Language.order F inferInstance inferInstance

private theorem orderedFieldStructure_isOrdered {F : Type w} [Field F] [LinearOrder F]
    [FirstOrder.Ring.CompatibleRing F] :
    let _ : Language.order.Structure F := Language.orderStructure F
    let _ : (Language.ring.sum Language.order).Structure F := orderedFieldStructure F
    (Language.ring.sum Language.order).OrderedStructure F := by
  let _ : Language.order.Structure F := Language.orderStructure F
  let _ : (Language.ring.sum Language.order).Structure F := orderedFieldStructure F
  constructor
  intro x
  rfl

/-- Non-vacuity witness for an ordered-field coordinate geometry: the affine plane `ℝ²`
with key relation `Wbtw` and no extra auxiliary primitives (`numPrims = 0`). -/
noncomputable def r2PlaneGeometry :
    let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
    let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
    CoordGeometry .orderedField (LHom.id BaseKind.orderedField.lang) 2 ℝ :=
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
  { baseModel := by
      change ℝ ⊨ Theory.orderedField
      have _ : (Language.ring.sum Language.order).OrderedStructure ℝ :=
        orderedFieldStructure_isOrdered
      exact FirstOrder.OrderedRing.instModelOrderedField
    numPrims := 0
    arity := fun i ↦ i.elim0
    primFormula := fun i ↦ i.elim0 }

/-- Non-vacuity witness for an ordered-field coordinate geometry over `ℚ`: the affine plane
`ℚ²` with key relation `Wbtw` and no extra auxiliary primitives (`numPrims = 0`). -/
noncomputable def q2PlaneGeometry :
    let _ : FirstOrder.Ring.CompatibleRing ℚ := FirstOrder.Ring.compatibleRingOfRing ℚ
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    let _ : (BaseKind.orderedField.lang).Structure ℚ := orderedFieldStructure ℚ
    CoordGeometry .orderedField (LHom.id BaseKind.orderedField.lang) 2 ℚ :=
  let _ : FirstOrder.Ring.CompatibleRing ℚ := FirstOrder.Ring.compatibleRingOfRing ℚ
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  let _ : (BaseKind.orderedField.lang).Structure ℚ := orderedFieldStructure ℚ
  { baseModel := by
      change ℚ ⊨ Theory.orderedField
      have _ : (Language.ring.sum Language.order).OrderedStructure ℚ :=
        orderedFieldStructure_isOrdered
      exact FirstOrder.OrderedRing.instModelOrderedField
    numPrims := 0
    arity := fun i ↦ i.elim0
    primFormula := fun i ↦ i.elim0 }

/-- Cardinality strict inequality `2 < Cardinal.mk (ZMod 3)` witnessing the unordered-field
standing hypothesis `|F| > 2` in Section 4. -/
theorem two_lt_mk_zmod_three : 2 < Cardinal.mk (ZMod 3) := by
  rw [Cardinal.mk_fintype, ZMod.card]
  norm_num

/-- Non-vacuity witness for a pure-field coordinate geometry with `|F| > 2`: the affine plane
`(ZMod 3)^2` with key relation `Collinear`. -/
noncomputable def f3PlaneGeometry :
    let _ : FirstOrder.Ring.CompatibleRing (ZMod 3) :=
      FirstOrder.Ring.compatibleRingOfRing (ZMod 3)
    CoordGeometry .field (LHom.id BaseKind.field.lang) 2 (ZMod 3) :=
  let _ : FirstOrder.Ring.CompatibleRing (ZMod 3) :=
    FirstOrder.Ring.compatibleRingOfRing (ZMod 3)
  { baseModel := FirstOrder.Field.instModelField
    numPrims := 0
    arity := fun i ↦ i.elim0
    primFormula := fun i ↦ i.elim0 }

end NonVacuityWitnesses

end Papers.arxiv_2607_29366
