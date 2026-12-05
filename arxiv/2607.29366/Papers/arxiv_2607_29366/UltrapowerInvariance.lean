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

public import Papers.arxiv_2607_29366.UltrapowerGeom

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Ultrapower Transfer, Simon's Criterion, and Affine Preservation

This module formalizes Sections 3.2–3.4 and Lemma 4.3 of Mike Stannett, *"Definability from
Factorised Symmetry in Ultrapowers (Affine Geometries and Beyond)"* (`arXiv:2607.29366v1`).

## Main declarations

- `Papers.arxiv_2607_29366.geomRelExtension`: the transported ultrapower extension
  $R^U \subseteq ((F^U)^d)^n$ along `ultrapowerCoordEquiv U`, with Łoś transfer
  `geomRelExtension_eq_setOfPred_of_formula`, `geomRelExtension_isBaseDefinable`,
  `geomRelExtension_of_geomFormula`, and `mem_geomConcN_ultrapower_of_mem_geomConcN`.
- `Papers.arxiv_2607_29366.simon_ultrapower_criterion` and
  `Papers.arxiv_2607_29366.simon_ultrapower_criterion_ulift`: Simon's ultrapower criterion
  (`ConcN` and `relImage` presentation).
- `Papers.arxiv_2607_29366.geomConcN_of_forall_ultrapower_geom_aut_invariant` and
  `Papers.arxiv_2607_29366.geomConcN_of_forall_ultrapower_geom_aut_invariant_ulift`:
  definability of relations preserved by all automorphisms of induced ultrapower geometries.
- `Papers.arxiv_2607_29366.affinePreservesSentence`,
  `Papers.arxiv_2607_29366.realize_affinePreservesSentence_on`,
  `Papers.arxiv_2607_29366.realize_affinePreservesSentence`,
  `Papers.arxiv_2607_29366.affinePreserves_ultrapower`: first-order expressibility and
  ultrapower transfer of preservation under `AffAut G`.

## Source correspondence

- Compiled source:
  `stannett_-_factorised_symmetry_in_ultrapowers.tex`,
  Sections 3.2–3.4
  and Section 4.2.

## Formalization Notes

None.
-/

public section

open Filter FirstOrder FirstOrder.Language

namespace Papers.arxiv_2607_29366

open PaperLib.FirstOrder.Language

universe u v u₁ w z

section UltrapowerTransfer

/-- The ultrapower extension of an `n`-ary relation `R ⊆ (F^d)^n`, transported from
`Ultrapower U (Fin d → F)` to `Fin d → Ultrapower U F` along `ultrapowerCoordEquiv U`. -/
noncomputable def geomRelExtension {d : ℕ} {F : Type w} {n : ℕ} {I : Type z} (U : Ultrafilter I)
    (R : Set (Fin n → Fin d → F)) : Set (Fin n → Fin d → Ultrapower U F) :=
  (fun xs ↦ (ultrapowerCoordEquiv U) ∘ xs) '' Ultrapower.relExtension U R

/-- Definitional equation for `geomRelExtension`. -/
theorem geomRelExtension_def {d : ℕ} {F : Type w} {n : ℕ} {I : Type z} (U : Ultrafilter I)
    (R : Set (Fin n → Fin d → F)) :
    geomRelExtension U R =
      (fun xs ↦ (ultrapowerCoordEquiv U) ∘ xs) '' Ultrapower.relExtension U R :=
  (rfl)

/-- Pointwise membership characterization for `geomRelExtension`. -/
@[simp]
theorem mem_geomRelExtension_iff {d : ℕ} {F : Type w} {n : ℕ} {I : Type z}
    (U : Ultrafilter I) (R : Set (Fin n → Fin d → F))
    (xs : Fin n → Fin d → Ultrapower U F) :
    xs ∈ geomRelExtension U R ↔
      ((ultrapowerCoordEquiv U).symm ∘ xs) ∈ Ultrapower.relExtension U R := by
  constructor
  · rintro ⟨ys, hys, rfl⟩
    have hcomp : (ultrapowerCoordEquiv U).symm ∘ ((ultrapowerCoordEquiv U) ∘ ys) = ys := by
      ext m
      simp
    rwa [hcomp]
  · intro h
    exact ⟨(ultrapowerCoordEquiv U).symm ∘ xs, h, by ext m; simp⟩

/-- Constant point tuples belong to `geomRelExtension U R` if and only if the base tuple belongs
to `R`. -/
theorem const_comp_mem_geomRelExtension_iff {d : ℕ} {F : Type w} {n : ℕ} {I : Type z}
    (U : Ultrafilter I) (R : Set (Fin n → Fin d → F)) (xs : Fin n → Fin d → F) :
    (fun i j ↦ Ultrapower.const U (xs i j)) ∈ geomRelExtension U R ↔ xs ∈ R := by
  rw [mem_geomRelExtension_iff]
  have hcomp : ((ultrapowerCoordEquiv U).symm ∘ fun i j ↦ Ultrapower.const U (xs i j)) =
      Ultrapower.const U ∘ xs := by
    ext i
    apply (ultrapowerCoordEquiv U).injective
    simp
  rw [hcomp]
  exact Ultrapower.const_comp_mem_relExtension_iff U xs

/-- Membership in `geomRelExtension U R` reduces via `coordPack` to membership in the scalar
ultrapower extension of the packed relation `(coordPackEquiv n d F) '' R`. -/
theorem mem_geomRelExtension_iff_coordPack {d : ℕ} {F : Type w} {n : ℕ} {I : Type z}
    (U : Ultrafilter I) (R : Set (Fin n → Fin d → F))
    (xs : Fin n → Fin d → Ultrapower U F) :
    xs ∈ geomRelExtension U R ↔
      coordPack xs ∈ Ultrapower.relExtension U ((coordPackEquiv n d F) '' R) := by
  rw [mem_geomRelExtension_iff]
  have hxs : ∀ m, ∃ f : I → Fin d → F,
      (f : Ultrapower U (Fin d → F)) = (ultrapowerCoordEquiv U).symm (xs m) :=
    fun m ↦ Quotient.inductionOn' ((ultrapowerCoordEquiv U).symm (xs m)) fun f ↦ ⟨f, rfl⟩
  choose f hf using hxs
  have hxs_eq : ∀ m j, xs m j = (fun a ↦ f m a j : Ultrapower U F) := fun m j ↦ by
    have h1 := congrFun (congrArg (ultrapowerCoordEquiv U) (hf m).symm) j
    simpa [Equiv.apply_symm_apply] using h1
  let gfn : Fin (n * d) → I → F := fun q a ↦
    f (finProdFinEquiv.symm q).1 a (finProdFinEquiv.symm q).2
  have hpack : coordPack xs = fun q ↦ (gfn q : Ultrapower U F) := by
    ext q
    rw [coordPack_apply, hxs_eq]
  have hcoe : (coordPack xs) ∈ Ultrapower.relExtension U ((coordPackEquiv n d F) '' R) ↔
      ∀ᶠ a in U, (fun q ↦ gfn q a) ∈ (coordPackEquiv n d F) '' R := by
    rw [hpack]
    exact Ultrapower.coe_mem_relExtension_iff U gfn
  rw [hcoe, Ultrapower.mem_relExtension_iff]
  constructor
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

/-- If `R ⊆ (F^d)^n` is defined by a parameter-free `L`-formula `ψ` via `coordPack`, then
`geomRelExtension U R` is defined in `Ultrapower U F` by the same formula `ψ`. -/
theorem geomRelExtension_eq_setOfPred_of_formula {L : Language.{u, v}} {F : Type w}
    [L.Structure F] {d n : ℕ} {I : Type z} (U : Ultrafilter I)
    {R : Set (Fin n → Fin d → F)} (ψ : L.Formula (Fin (n * d)))
    (hR : ∀ xs : Fin n → Fin d → F, xs ∈ R ↔ ψ.Realize (coordPack xs)) :
    geomRelExtension U R =
      Set.ofPred (fun xs : Fin n → Fin d → Ultrapower U F ↦ ψ.Realize (coordPack xs)) := by
  have hset : (coordPackEquiv n d F) '' R =
      Set.ofPred (fun v : Fin (n * d) → F ↦ ψ.Realize v) := by
    ext v
    rw [mem_image_coordPackEquiv, Set.mem_ofPred_eq]
    change coordUnpack v ∈ R ↔ ψ.Realize v
    rw [hR, coordPack_coordUnpack]
  ext xs
  rw [mem_geomRelExtension_iff_coordPack, hset,
    Ultrapower.relExtension_eq_setOfPred_of_formula U ψ, Set.mem_ofPred_eq, Set.mem_ofPred_eq]

/-- Pointwise evaluation of `geomRelExtension_eq_setOfPred_of_formula`. -/
theorem mem_geomRelExtension_iff_of_formula {L : Language.{u, v}} {F : Type w}
    [L.Structure F] {d n : ℕ} {I : Type z} (U : Ultrafilter I)
    {R : Set (Fin n → Fin d → F)} (ψ : L.Formula (Fin (n * d)))
    (hR : ∀ xs : Fin n → Fin d → F, xs ∈ R ↔ ψ.Realize (coordPack xs))
    (xs : Fin n → Fin d → Ultrapower U F) :
    xs ∈ geomRelExtension U R ↔ ψ.Realize (coordPack xs) := by
  rw [geomRelExtension_eq_setOfPred_of_formula U ψ hR, Set.mem_ofPred_eq]

/-- Parameter-free `L`-definability of a relation `R ⊆ (F^d)^n` transfers to parameter-free
`L`-definability of `geomRelExtension U R` in `Ultrapower U F`. -/
theorem geomRelExtension_isBaseDefinable {L : Language.{u, v}} {F : Type w} [L.Structure F]
    {d n : ℕ} {I : Type z} (U : Ultrafilter I) {R : Set (Fin n → Fin d → F)}
    (hR : IsBaseDefinable L F R) :
    IsBaseDefinable L (Ultrapower U F) (geomRelExtension U R) := by
  rw [isBaseDefinable_iff, Set.empty_definable_iff] at hR ⊢
  obtain ⟨ψ, hψ⟩ := hR
  have hdef : ∀ xs : Fin n → Fin d → F, xs ∈ R ↔ ψ.Realize (coordPack xs) := fun xs ↦ by
    have hmem : coordPack xs ∈ (coordPackEquiv n d F) '' R ↔
        coordPack xs ∈ Set.ofPred ψ.Realize := by
      rw [hψ]
    rwa [mem_image_coordPackEquiv, coordUnpack_coordPack, Set.mem_ofPred_eq] at hmem
  refine ⟨ψ, ?_⟩
  ext v
  rw [mem_image_coordPackEquiv, Set.mem_ofPred_eq]
  change coordUnpack v ∈ geomRelExtension U R ↔ ψ.Realize v
  rw [mem_geomRelExtension_iff_of_formula U ψ hdef, coordPack_coordUnpack]

/-- Pointwise equivalence between `geomRelExtension U (G.primRel i)` and
`(G.ultrapower U).primRel i`. -/
theorem CoordGeometry.mem_geomRelExtension_primRel_iff {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) (i : Fin G.numPrims)
    (xs : Fin (G.arity i) → Fin d → Ultrapower U F) :
    xs ∈ geomRelExtension U (G.primRel i) ↔ xs ∈ (G.ultrapower U).primRel i := by
  rw [mem_geomRelExtension_iff, G.mem_ultrapower_primRel_iff U i xs]

/-- Every auxiliary primitive relation of `G.ultrapower U` equals
`geomRelExtension U (G.primRel i)`. -/
theorem CoordGeometry.ultrapower_primRel_eq {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) (i : Fin G.numPrims) :
    (G.ultrapower U).primRel i = geomRelExtension U (G.primRel i) :=
  Set.ext fun xs ↦ (G.mem_geomRelExtension_primRel_iff U i xs).symm

/-- Pointwise equivalence between `geomRelExtension U G.keyRel` and `(G.ultrapower U).keyRel`. -/
theorem CoordGeometry.mem_geomRelExtension_keyRel_iff {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) (xs : Fin 3 → Fin d → Ultrapower U F) :
    xs ∈ geomRelExtension U G.keyRel ↔ xs ∈ (G.ultrapower U).keyRel := by
  rw [mem_geomRelExtension_iff, G.mem_ultrapower_keyRel_iff U xs]

/-- The key relation `(G.ultrapower U).keyRel` equals `geomRelExtension U G.keyRel`. -/
theorem CoordGeometry.ultrapower_keyRel_eq {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) :
    (G.ultrapower U).keyRel = geomRelExtension U G.keyRel :=
  Set.ext fun xs ↦ (G.mem_geomRelExtension_keyRel_iff U xs).symm

private noncomputable def ultrapowerCoordGeomEquiv {k : BaseKind} {L : Language.{u, v}}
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
      have hxs : ∀ m, ∃ f : I → Fin d → F, (f : Ultrapower U (Fin d → F)) = xs m :=
        fun m ↦ Quotient.inductionOn' (xs m) fun f ↦ ⟨f, rfl⟩
      choose f hf using hxs
      have hxsf : xs = fun m ↦ (f m : Ultrapower U (Fin d → F)) := funext fun m ↦ (hf m).symm
      have hcomp : ((ultrapowerCoordEquiv U).symm ∘ ((ultrapowerCoordEquiv U) ∘ xs)) = xs := by
        ext m
        exact (ultrapowerCoordEquiv U).symm_apply_apply (xs m)
      rcases r with ⟨p, hp⟩
      cases p with
      | none =>
        dsimp only [Option.elim] at hp
        subst hp
        change ((ultrapowerCoordEquiv U) ∘ xs) ∈ (G.ultrapower U).keyRel ↔
          @Structure.RelMap G.geomLang (Ultrapower U (Fin d → F)) Ultraproduct.structure 3
            G.keySymb xs
        rw [G.mem_ultrapower_keyRel_iff U, hcomp]
        have hrel : @Structure.RelMap G.geomLang (Ultrapower U (Fin d → F))
            Ultraproduct.structure 3 G.keySymb (fun m ↦ (f m : Ultrapower U (Fin d → F))) ↔
            ∀ᶠ i in U, @Structure.RelMap G.geomLang (Fin d → F) G.geomStruct 3 G.keySymb
              (fun m ↦ f m i) := by
          change (@Structure.RelMap G.geomLang (U.toFilter.Product fun _ ↦ (Fin d → F)) _ 3
              G.keySymb fun m ↦ (⟦fun i ↦ f m i⟧ : U.toFilter.Product fun _ ↦ (Fin d → F))) ↔ _
          exact relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ (Fin d → F))
            G.keySymb (fun m i ↦ f m i)
        have hcoe := Ultrapower.coe_mem_relExtension_iff U f (R := G.keyRel)
        have hev : (∀ᶠ i in U, @Structure.RelMap G.geomLang (Fin d → F) G.geomStruct 3
              G.keySymb (fun m ↦ f m i)) ↔ ∀ᶠ i in U, (fun m ↦ f m i) ∈ G.keyRel :=
          eventually_congr (Eventually.of_forall fun i ↦ G.relMap_keySymb (fun m ↦ f m i))
        rw [hxsf]
        exact hcoe.trans (hev.symm.trans hrel.symm)
      | some i =>
        dsimp only [Option.elim] at hp
        subst hp
        change ((ultrapowerCoordEquiv U) ∘ xs) ∈ (G.ultrapower U).primRel i ↔
          @Structure.RelMap G.geomLang (Ultrapower U (Fin d → F)) Ultraproduct.structure
            (G.arity i) (G.primSymb i) xs
        rw [G.mem_ultrapower_primRel_iff U i, hcomp]
        have hrel : @Structure.RelMap G.geomLang (Ultrapower U (Fin d → F))
            Ultraproduct.structure (G.arity i) (G.primSymb i)
              (fun m ↦ (f m : Ultrapower U (Fin d → F))) ↔
            ∀ᶠ a in U, @Structure.RelMap G.geomLang (Fin d → F) G.geomStruct (G.arity i)
              (G.primSymb i) (fun m ↦ f m a) := by
          change (@Structure.RelMap G.geomLang (U.toFilter.Product fun _ ↦ (Fin d → F)) _
              (G.arity i) (G.primSymb i)
              fun m ↦ (⟦fun a ↦ f m a⟧ : U.toFilter.Product fun _ ↦ (Fin d → F))) ↔ _
          exact relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ (Fin d → F))
            (G.primSymb i) (fun m a ↦ f m a)
        have hcoe := Ultrapower.coe_mem_relExtension_iff U f (R := G.primRel i)
        have hev : (∀ᶠ a in U, @Structure.RelMap G.geomLang (Fin d → F) G.geomStruct
              (G.arity i) (G.primSymb i) (fun m ↦ f m a)) ↔
            ∀ᶠ a in U, (fun m ↦ f m a) ∈ G.primRel i :=
          eventually_congr (Eventually.of_forall fun a ↦ G.relMap_primSymb i (fun m ↦ f m a))
        rw [hxsf]
        exact hcoe.trans (hev.symm.trans hrel.symm) }

/-- Every `G.geomLang`-formula `ψ` defining `R` in `G.geomStruct` defines `geomRelExtension U R`
in `(G.ultrapower U).geomStruct`. -/
theorem geomRelExtension_of_geomFormula {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {I : Type z}
    (U : Ultrafilter I) {n : ℕ} (ψ : G.geomLang.Formula (Fin n)) {R : Set (Fin n → Fin d → F)}
    (hR : ∀ xs : Fin n → Fin d → F, xs ∈ R ↔ let _ := G.geomStruct; ψ.Realize xs)
    (xs : Fin n → Fin d → Ultrapower U F) :
    xs ∈ geomRelExtension U R ↔
      let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
      ψ.Realize xs := by
  let _ := G.geomStruct
  let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
  let _ : G.geomLang.Structure (Ultrapower U (Fin d → F)) := Ultraproduct.structure
  let e := ultrapowerCoordGeomEquiv G U
  have hset : R = Set.ofPred (fun ys : Fin n → Fin d → F ↦ ψ.Realize ys) :=
    Set.ext fun ys ↦ hR ys
  have heq : Ultrapower.relExtension U R =
      Set.ofPred (fun ys : Fin n → Ultrapower U (Fin d → F) ↦ ψ.Realize ys) := by
    rw [hset]
    exact Ultrapower.relExtension_eq_setOfPred_of_formula U ψ
  have hcomp : e ∘ ((ultrapowerCoordEquiv U).symm ∘ xs) = xs := by
    funext m
    exact (ultrapowerCoordEquiv U).apply_symm_apply (xs m)
  rw [mem_geomRelExtension_iff, heq, Set.mem_ofPred_eq]
  have hreal := StrongHomClass.realize_formula e ψ (v := (ultrapowerCoordEquiv U).symm ∘ xs)
  rw [hcomp] at hreal
  exact hreal.symm

/-- Every `n`-ary concept `R ∈ geomConcN G n` transfers to `geomRelExtension U R` in
`geomConcN (G.ultrapower U) n`. -/
theorem mem_geomConcN_ultrapower_of_mem_geomConcN {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hR : R ∈ geomConcN G n) :
    geomRelExtension U R ∈ geomConcN (G.ultrapower U) n := by
  let _ := G.geomStruct
  rw [mem_geomConcN_iff, mem_concN_iff_exists_formula] at hR
  obtain ⟨ψ, hψ⟩ := hR
  let _ := (G.ultrapower U).geomStruct
  rw [mem_geomConcN_iff, mem_concN_iff_exists_formula]
  refine ⟨(ψ : (G.ultrapower U).geomLang.Formula (Fin n)), fun xs ↦ ?_⟩
  exact geomRelExtension_of_geomFormula G U ψ hψ xs

/-- Every concept `⟨n, R⟩ ∈ geomConc G` transfers to `⟨n, geomRelExtension U R⟩` in
`geomConc (G.ultrapower U)`. -/
theorem mem_geomConc_ultrapower_of_mem_geomConc {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) {n : ℕ+} {R : Set (Fin n.1 → Fin d → F)}
    (hR : ⟨n, R⟩ ∈ geomConc G) :
    ⟨n, geomRelExtension U R⟩ ∈ geomConc (G.ultrapower U) :=
  mem_geomConcN_ultrapower_of_mem_geomConcN G U hR

end UltrapowerTransfer

section SimonCriterion

/-- **Simon's Ultrapower Criterion** stated in terms of `ConcN` and `relImage`: a relation
`R ⊆ M^n` belongs to `ConcN L M n` iff `Ultrapower.relExtension U R` is preserved by all
`L`-automorphisms of `Ultrapower U M` across all index types `I : Type (max u v w)` and
ultrafilters `U`. -/
theorem simon_ultrapower_criterion {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} :
    R ∈ ConcN L M n ↔
      ∀ {I : Type (max u v w)} (U : Ultrafilter I) (α : Ultrapower U M ≃[L] Ultrapower U M),
        relImage (α.toEquiv : Equiv.Perm (Ultrapower U M)) (Ultrapower.relExtension U R) =
          Ultrapower.relExtension U R := by
  rw [mem_concN_iff, empty_definable_iff_forall_ultrapower_image_invariant]
  rfl

/-- Universe-lifted version of `simon_ultrapower_criterion` quantifying over index types
`I : Type (max u v w z)`. -/
theorem simon_ultrapower_criterion_ulift {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} :
    R ∈ ConcN L M n ↔
      ∀ {I : Type (max u v w z)} (U : Ultrafilter I)
        (α : Ultrapower U M ≃[L] Ultrapower U M),
        relImage (α.toEquiv : Equiv.Perm (Ultrapower U M)) (Ultrapower.relExtension U R) =
          Ultrapower.relExtension U R := by
  rw [mem_concN_iff]
  constructor
  · intro hdef I U α
    exact ultrapower_image_invariant_of_empty_definable hdef U α
  · intro hinv
    refine empty_definable_of_forall_ultrapower_aut_invariant_ulift fun U α ↦ ?_
    exact (image_comp_equiv_eq_self_iff α.toEquiv (Ultrapower.relExtension U R)).mp (hinv U α)

private theorem relImage_eq_self_iff {X : Type*} {n : ℕ} (α : Equiv.Perm X)
    (R : Set (Fin n → X)) :
    relImage α R = R ↔ ∀ xs : Fin n → X, (α ∘ xs) ∈ R ↔ xs ∈ R := by
  rw [Set.ext_iff]
  refine ⟨fun h xs ↦ ?_, fun h ys ↦ ?_⟩
  · have h1 := h (α ∘ xs)
    have hcomp : α.symm ∘ (α ∘ xs) = xs := funext fun i ↦ α.symm_apply_apply (xs i)
    rw [mem_relImage_iff, hcomp] at h1
    exact h1.symm
  · have hcomp : α ∘ (α.symm ∘ ys) = ys := funext fun i ↦ α.apply_symm_apply (ys i)
    have hy := h (α.symm ∘ ys)
    rw [hcomp] at hy
    rw [mem_relImage_iff]
    exact hy.symm

private theorem relImage_ultrapowerGeometryEquiv_conj {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) {n : ℕ} (R : Set (Fin n → Fin d → F))
    (β : let _ := G.geomStruct
         let _ : G.geomLang.Structure (Ultrapower U (Fin d → F)) := Ultraproduct.structure
         Ultrapower U (Fin d → F) ≃[G.geomLang] Ultrapower U (Fin d → F)) :
    let _ := G.geomStruct
    let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
    let _ : G.geomLang.Structure (Ultrapower U (Fin d → F)) := Ultraproduct.structure
    let e := ultrapowerCoordGeomEquiv G U
    relImage (β.toEquiv : Equiv.Perm (Ultrapower U (Fin d → F)))
        (Ultrapower.relExtension U R) = Ultrapower.relExtension U R ↔
      relImage (((e.comp β).comp e.symm).toEquiv : Equiv.Perm (Fin d → Ultrapower U F))
        (geomRelExtension U R) = geomRelExtension U R := by
  let _ := G.geomStruct
  let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
  let _ : G.geomLang.Structure (Ultrapower U (Fin d → F)) := Ultraproduct.structure
  let e := ultrapowerCoordGeomEquiv G U
  let α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F) := (e.comp β).comp e.symm
  change relImage (β.toEquiv : Equiv.Perm (Ultrapower U (Fin d → F)))
      (Ultrapower.relExtension U R) = Ultrapower.relExtension U R ↔
    relImage (α.toEquiv : Equiv.Perm (Fin d → Ultrapower U F))
      (geomRelExtension U R) = geomRelExtension U R
  rw [relImage_eq_self_iff, relImage_eq_self_iff]
  constructor
  · intro h ys
    have hys' : (β ∘ (e.symm ∘ ys)) ∈ Ultrapower.relExtension U R ↔
        (e.symm ∘ ys) ∈ Ultrapower.relExtension U R := h (e.symm ∘ ys)
    have h1 : (α ∘ ys) ∈ geomRelExtension U R ↔
        (β ∘ (e.symm ∘ ys)) ∈ Ultrapower.relExtension U R := by
      rw [mem_geomRelExtension_iff]
      have hcomp : (ultrapowerCoordEquiv U).symm ∘ (α ∘ ys) = β ∘ (e.symm ∘ ys) := by
        funext m
        change e.toEquiv.symm (e.toEquiv (β (e.symm (ys m)))) = β (e.symm (ys m))
        exact e.toEquiv.symm_apply_apply _
      rw [hcomp]
    have h2 : ys ∈ geomRelExtension U R ↔ (e.symm ∘ ys) ∈ Ultrapower.relExtension U R := by
      rw [mem_geomRelExtension_iff]
      rfl
    exact h1.trans (hys'.trans h2.symm)
  · intro h xs
    have hxs' : (α ∘ (e ∘ xs)) ∈ geomRelExtension U R ↔
        (e ∘ xs) ∈ geomRelExtension U R := h (e ∘ xs)
    have h1 : (β ∘ xs) ∈ Ultrapower.relExtension U R ↔
        (α ∘ (e ∘ xs)) ∈ geomRelExtension U R := by
      rw [mem_geomRelExtension_iff]
      have hcomp : (ultrapowerCoordEquiv U).symm ∘ (α ∘ (e ∘ xs)) = β ∘ xs := by
        funext m
        change e.toEquiv.symm (e.toEquiv (β (e.toEquiv.symm (e.toEquiv (xs m))))) = β (xs m)
        rw [e.toEquiv.symm_apply_apply, e.toEquiv.symm_apply_apply]
      rw [hcomp]
    have h2 : xs ∈ Ultrapower.relExtension U R ↔ (e ∘ xs) ∈ geomRelExtension U R := by
      rw [mem_geomRelExtension_iff]
      have hcomp : (ultrapowerCoordEquiv U).symm ∘ (e ∘ xs) = xs := by
        funext m
        exact (ultrapowerCoordEquiv U).symm_apply_apply (xs m)
      rw [hcomp]
    exact h1.trans (hxs'.trans h2.symm)

/-- **Definability from ultrapower invariance** for coordinate geometries: if `geomRelExtension U R`
is preserved by every automorphism of `(G.ultrapower U).geomStruct` across all index types
`I : Type w` and ultrafilters `U`, then `R ∈ geomConcN G n`. -/
theorem geomConcN_of_forall_ultrapower_geom_aut_invariant {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hinv : ∀ {I : Type w} (U : Ultrafilter I),
      let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
      ∀ α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F),
        relImage (α.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)) (geomRelExtension U R) =
          geomRelExtension U R) :
    R ∈ geomConcN G n := by
  let _ := G.geomStruct
  rw [mem_geomConcN_iff, mem_concN_iff]
  refine empty_definable_of_forall_ultrapower_image_invariant fun {I} U β ↦ ?_
  exact (relImage_ultrapowerGeometryEquiv_conj G U R β).mpr (hinv U _)

/-- Biconditional form of `geomConcN_of_forall_ultrapower_geom_aut_invariant`. -/
theorem geomConcN_iff_forall_ultrapower_geom_aut_invariant {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {n : ℕ} {R : Set (Fin n → Fin d → F)} :
    R ∈ geomConcN G n ↔
      ∀ {I : Type w} (U : Ultrafilter I),
        let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
        ∀ α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F),
          relImage (α.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)) (geomRelExtension U R) =
            geomRelExtension U R := by
  refine ⟨fun hR {I} U α ↦ ?_, geomConcN_of_forall_ultrapower_geom_aut_invariant G⟩
  let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
  have hmem : geomRelExtension U R ∈ ConcN G.geomLang (Fin d → Ultrapower U F) n :=
    mem_geomConcN_ultrapower_of_mem_geomConcN G U hR
  exact autSubgroup_preserves_of_mem_concN hmem α

/-- Universe-lifted form of `geomConcN_of_forall_ultrapower_geom_aut_invariant` quantifying over
`I : Type (max w z)`. -/
theorem geomConcN_of_forall_ultrapower_geom_aut_invariant_ulift {k : BaseKind}
    {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F]
    (G : CoordGeometry k φ d F) {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hinv : ∀ {I : Type (max w z)} (U : Ultrafilter I),
      let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
      ∀ α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F),
        relImage (α.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)) (geomRelExtension U R) =
          geomRelExtension U R) :
    R ∈ geomConcN G n := by
  let _ := G.geomStruct
  rw [mem_geomConcN_iff, mem_concN_iff]
  refine empty_definable_of_forall_ultrapower_aut_invariant_ulift.{0, 0, w, z} fun {I} U β ↦ ?_
  have himg : relImage (β.toEquiv : Equiv.Perm (Ultrapower U (Fin d → F)))
      (Ultrapower.relExtension U R) = Ultrapower.relExtension U R :=
    (relImage_ultrapowerGeometryEquiv_conj G U R β).mpr (hinv U _)
  exact (image_comp_equiv_eq_self_iff β.toEquiv (Ultrapower.relExtension U R)).mp himg

/-- Biconditional universe-lifted form of `geomConcN_of_forall_ultrapower_geom_aut_invariant`. -/
theorem geomConcN_iff_forall_ultrapower_geom_aut_invariant_ulift {k : BaseKind}
    {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F]
    (G : CoordGeometry k φ d F) {n : ℕ} {R : Set (Fin n → Fin d → F)} :
    R ∈ geomConcN G n ↔
      ∀ {I : Type (max w z)} (U : Ultrafilter I),
        let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
        ∀ α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F),
          relImage (α.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)) (geomRelExtension U R) =
            geomRelExtension U R := by
  refine ⟨fun hR {I} U α ↦ ?_, geomConcN_of_forall_ultrapower_geom_aut_invariant_ulift G⟩
  let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
  have hmem : geomRelExtension U R ∈ ConcN G.geomLang (Fin d → Ultrapower U F) n :=
    mem_geomConcN_ultrapower_of_mem_geomConcN G U hR
  exact autSubgroup_preserves_of_mem_concN hmem α

end SimonCriterion

section AffinePreservation

private def ringToBase : (k : BaseKind) → Language.ring →ᴸ k.lang
  | .field => LHom.id Language.ring
  | .orderedField => LHom.sumInl

private def ringToLang {k : BaseKind} {L : Language.{u, v}} (φ : k.lang →ᴸ L) :
    Language.ring →ᴸ L :=
  φ.comp (ringToBase k)

private theorem realize_ringSum {F : Type w} [Field F] [FirstOrder.Ring.CompatibleRing F]
    {α : Type*} (v : α → F) (l : List (Language.ring.Term α)) :
    (l.foldr (· + ·) (0 : Language.ring.Term α)).realize v =
      (l.map fun t ↦ t.realize v).sum := by
  induction l with
  | nil => simp [FirstOrder.Ring.realize_zero]
  | cons t l ih => simp [FirstOrder.Ring.realize_add, ih]

private theorem realize_ringProd {F : Type w} [Field F] [FirstOrder.Ring.CompatibleRing F]
    {α : Type*} (v : α → F) (l : List (Language.ring.Term α)) :
    (l.foldr (· * ·) (1 : Language.ring.Term α)).realize v =
      (l.map fun t ↦ t.realize v).prod := by
  induction l with
  | nil => simp [FirstOrder.Ring.realize_one]
  | cons t l ih => simp [FirstOrder.Ring.realize_mul, ih]

private noncomputable def detPermTerm (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    Language.ring.Term ((Fin d × Fin d) ⊕ Fin d) :=
  let prodTerm : Language.ring.Term ((Fin d × Fin d) ⊕ Fin d) :=
    ((List.finRange d).map fun i ↦ Term.var (Sum.inl (σ i, i))).foldr (· * ·)
      (1 : Language.ring.Term _)
  if Equiv.Perm.sign σ = 1 then prodTerm else -prodTerm

private noncomputable def detRingTerm (d : ℕ) :
    Language.ring.Term ((Fin d × Fin d) ⊕ Fin d) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.map (detPermTerm d)).foldr (· + ·)
    (0 : Language.ring.Term _)

private theorem realize_detPermTerm_of_compatibleRing {F : Type w} [Field F]
    [FirstOrder.Ring.CompatibleRing F] {d : ℕ} (σ : Equiv.Perm (Fin d))
    (B : Fin d × Fin d → F) (b : Fin d → F) :
    (detPermTerm d σ).realize (Sum.elim B b) =
      Equiv.Perm.sign σ • ∏ i : Fin d, B (σ i, i) := by
  have hprod : (((List.finRange d).map fun i ↦
      (Term.var (Sum.inl (σ i, i)) : Language.ring.Term ((Fin d × Fin d) ⊕ Fin d))).foldr
        (· * ·) (1 : Language.ring.Term _)).realize (Sum.elim B b) =
      ∏ i : Fin d, B (σ i, i) := by
    rw [realize_ringProd, List.map_map]
    simp [Function.comp_def, Fin.prod_univ_def]
  rw [detPermTerm]
  split_ifs with h
  · rw [h, one_smul]
    exact hprod
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsig | hsig
    · exact absurd hsig h
    · rw [hsig, Units.neg_smul, one_smul, FirstOrder.Ring.realize_neg, hprod]

private theorem realize_detRingTerm_of_compatibleRing {F : Type w} [Field F]
    [FirstOrder.Ring.CompatibleRing F] {d : ℕ} (B : Fin d × Fin d → F) (b : Fin d → F) :
    (detRingTerm d).realize (Sum.elim B b) = Matrix.det (Matrix.of fun i j ↦ B (i, j)) := by
  rw [detRingTerm, realize_ringSum, List.map_map, Matrix.det_apply]
  have hsum : ((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.map
      ((fun t : Language.ring.Term _ ↦ t.realize (Sum.elim B b)) ∘ detPermTerm d)).sum =
      ∑ σ : Equiv.Perm (Fin d), (detPermTerm d σ).realize (Sum.elim B b) := by
    simp [Function.comp_def]
  rw [hsum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact realize_detPermTerm_of_compatibleRing σ B b

private noncomputable def affApplyCoordRingTerm {d m : ℕ} (p : Fin (m * d)) :
    Language.ring.Term (((Fin d × Fin d) ⊕ Fin d) ⊕ Fin (m * d)) :=
  let ij := finProdFinEquiv.symm p
  let bTerm : Language.ring.Term (((Fin d × Fin d) ⊕ Fin d) ⊕ Fin (m * d)) :=
    Term.var (Sum.inl (Sum.inr ij.2))
  let sumTerm : Language.ring.Term (((Fin d × Fin d) ⊕ Fin d) ⊕ Fin (m * d)) :=
    ((List.finRange d).map fun r ↦
      Term.var (Sum.inl (Sum.inl (ij.2, r))) *
        Term.var (Sum.inr (finProdFinEquiv (ij.1, r)))).foldr (· + ·)
      (0 : Language.ring.Term _)
  sumTerm + bTerm

private theorem realize_affApplyCoordRingTerm_of_compatibleRing {F : Type w} [Field F]
    [FirstOrder.Ring.CompatibleRing F] {d m : ℕ} (B : Fin d × Fin d → F) (b : Fin d → F)
    (x : Fin (m * d) → F) (p : Fin (m * d)) :
    (affApplyCoordRingTerm p).realize (Sum.elim (Sum.elim B b) x) =
      (Matrix.mulVec (Matrix.of fun i j ↦ B (i, j))
        (coordUnpack x (finProdFinEquiv.symm p).1) + b) (finProdFinEquiv.symm p).2 := by
  rw [affApplyCoordRingTerm, FirstOrder.Ring.realize_add, realize_ringSum, List.map_map]
  simp only [Function.comp_def, FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, coordUnpack_apply]
  congr 1

private theorem realize_ringTerm_on {k : BaseKind} {L : Language.{u, v}} (φ : k.lang →ᴸ L)
    {α : Type*} {F' : Type u₁} [instL : L.Structure F']
    (hF' : @Theory.Model k.lang F' (φ.reduct F') k.theory)
    (t : Language.ring.Term α) (v : α → F') (rhs : Field F' → F')
    (hrhs : ∀ [instField : Field F'] [FirstOrder.Ring.CompatibleRing F'],
      t.realize v = rhs instField) :
    ((ringToLang φ).onTerm t).realize v =
      rhs (@BaseKind.toField k F' (φ.reduct F') hF') := by
  have hExp : @LHom.IsExpansionOn Language.ring L (ringToLang φ) F'
      ((ringToLang φ).reduct F') instL :=
    LHom.isExpansionOn_reduct (ringToLang φ) F'
  rw [@LHom.realize_onTerm Language.ring L F' ((ringToLang φ).reduct F')
    α instL (ringToLang φ) hExp]
  cases k with
  | field =>
    let _ := φ.reduct F'
    let _ := hF'
    let _ := FirstOrder.Field.fieldOfModelField F'
    let _ := FirstOrder.Field.compatibleRingOfModelField F'
    exact hrhs
  | orderedField =>
    let _ := φ.reduct F'
    let _ := hF'
    let _ := FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure F'
    let _ := FirstOrder.OrderedRing.modelField_of_model_orderedField F'
    let _ := FirstOrder.OrderedRing.fieldOfModelOrderedField F'
    let _ := FirstOrder.OrderedRing.compatibleRingOfModelOrderedField F'
    exact hrhs

private theorem realize_detTerm_on {k : BaseKind} {L : Language.{u, v}} (φ : k.lang →ᴸ L)
    {d : ℕ} {F' : Type u₁} [L.Structure F']
    (hF' : @Theory.Model k.lang F' (φ.reduct F') k.theory)
    (B : Fin d × Fin d → F') (b : Fin d → F') :
    ((ringToLang φ).onTerm (detRingTerm d)).realize (Sum.elim B b) =
      let _ := @BaseKind.toField k F' (φ.reduct F') hF'
      Matrix.det (Matrix.of fun i j ↦ B (i, j)) :=
  realize_ringTerm_on φ hF' (detRingTerm d) (Sum.elim B b)
    (fun instField ↦ let _ := instField; Matrix.det (Matrix.of fun i j ↦ B (i, j)))
    (by intro _ _; exact realize_detRingTerm_of_compatibleRing B b)

private theorem realize_affApplyCoordTerm_on {k : BaseKind} {L : Language.{u, v}}
    (φ : k.lang →ᴸ L) {d m : ℕ} {F' : Type u₁} [L.Structure F']
    (hF' : @Theory.Model k.lang F' (φ.reduct F') k.theory)
    (B : Fin d × Fin d → F') (b : Fin d → F') (x : Fin (m * d) → F') (p : Fin (m * d)) :
    ((ringToLang φ).onTerm (affApplyCoordRingTerm p)).realize (Sum.elim (Sum.elim B b) x) =
      let _ := @BaseKind.toField k F' (φ.reduct F') hF'
      (Matrix.mulVec (Matrix.of fun i j ↦ B (i, j))
        (coordUnpack x (finProdFinEquiv.symm p).1) + b) (finProdFinEquiv.symm p).2 :=
  realize_ringTerm_on φ hF' (affApplyCoordRingTerm p) (Sum.elim (Sum.elim B b) x)
    (fun instField ↦
      let _ := instField
      (Matrix.mulVec (Matrix.of fun i j ↦ B (i, j))
        (coordUnpack x (finProdFinEquiv.symm p).1) + b) (finProdFinEquiv.symm p).2)
    (by intro _ _; exact realize_affApplyCoordRingTerm_of_compatibleRing B b x p)

private theorem realize_zeroTerm_on {k : BaseKind} {L : Language.{u, v}} (φ : k.lang →ᴸ L)
    {α : Type*} {F' : Type u₁} [L.Structure F']
    (hF' : @Theory.Model k.lang F' (φ.reduct F') k.theory) (v : α → F') :
    ((ringToLang φ).onTerm (0 : Language.ring.Term α)).realize v =
      let _ := @BaseKind.toField k F' (φ.reduct F') hF'
      (0 : F') :=
  realize_ringTerm_on φ hF' (0 : Language.ring.Term α) v
    (fun instField ↦ let _ := instField; (0 : F'))
    (by intro _ _; exact FirstOrder.Ring.realize_zero v)

private noncomputable def affPreservesFormula {k : BaseKind} {L : Language.{u, v}}
    (φ : k.lang →ᴸ L) (d : ℕ) {m : ℕ} (ψ : L.Formula (Fin (m * d))) :
    L.Formula ((Fin d × Fin d) ⊕ Fin d) :=
  Formula.iAlls (Fin (m * d))
    ((ψ.relabel Sum.inr).iff
      (ψ.subst fun p ↦ (ringToLang φ).onTerm (affApplyCoordRingTerm p)))

private theorem realize_affPreservesFormula {k : BaseKind} {L : Language.{u, v}}
    (φ : k.lang →ᴸ L) {d m : ℕ} (ψ : L.Formula (Fin (m * d)))
    {F' : Type u₁} [instL : L.Structure F']
    (hF' : @Theory.Model k.lang F' (φ.reduct F') k.theory)
    (B : Fin d × Fin d → F') (b : Fin d → F')
    [instField : Field F']
    (hField : instField = @BaseKind.toField k F' (φ.reduct F') hF') :
    (affPreservesFormula φ d ψ).Realize (Sum.elim B b) ↔
      ∀ xs : Fin m → Fin d → F',
        ψ.Realize (coordPack xs) ↔
          ψ.Realize (coordPack fun i ↦
            Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (xs i) + b) := by
  subst hField
  let _ := @BaseKind.toField k F' (φ.reduct F') hF'
  rw [affPreservesFormula, Formula.realize_iAlls]
  refine ⟨fun h xs ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h (coordPack xs)
    rw [Formula.realize_iff] at hx
    have hR : (fun p : Fin (m * d) ↦
        ((ringToLang φ).onTerm (affApplyCoordRingTerm p)).realize
          (Sum.elim (Sum.elim B b) (coordPack xs))) =
        coordPack fun i ↦ Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (xs i) + b := by
      ext p
      rw [realize_affApplyCoordTerm_on φ hF' B b (coordPack xs) p, coordUnpack_coordPack,
        coordPack_apply]
    have hL' : (ψ.relabel Sum.inr).Realize (Sum.elim (Sum.elim B b) (coordPack xs)) ↔
        ψ.Realize (coordPack xs) := by
      rw [Formula.realize_relabel]
      rfl
    have hR' : Formula.Realize
          (ψ.subst fun p ↦ (ringToLang φ).onTerm (affApplyCoordRingTerm p))
          (Sum.elim (Sum.elim B b) (coordPack xs)) ↔
        ψ.Realize (coordPack fun i ↦
          Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (xs i) + b) := by
      rw [Formula.Realize, BoundedFormula.realize_subst, hR]
      rfl
    exact hL'.symm.trans (hx.trans hR')
  · rw [Formula.realize_iff]
    have hx := h (coordUnpack x)
    rw [coordPack_coordUnpack] at hx
    have hL' : (ψ.relabel Sum.inr).Realize (Sum.elim (Sum.elim B b) x) ↔ ψ.Realize x := by
      rw [Formula.realize_relabel]
      rfl
    have hR : (fun p : Fin (m * d) ↦
        ((ringToLang φ).onTerm (affApplyCoordRingTerm p)).realize (Sum.elim (Sum.elim B b) x)) =
        coordPack fun i ↦ Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (coordUnpack x i) + b := by
      ext p
      rw [realize_affApplyCoordTerm_on φ hF' B b x p, coordPack_apply]
    have hR' : Formula.Realize
          (ψ.subst fun p ↦ (ringToLang φ).onTerm (affApplyCoordRingTerm p))
          (Sum.elim (Sum.elim B b) x) ↔
        ψ.Realize (coordPack fun i ↦
          Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (coordUnpack x i) + b) := by
      rw [Formula.Realize, BoundedFormula.realize_subst, hR]
      rfl
    exact hL'.trans (hx.trans hR'.symm)

/-- First-order sentence in `L` expressing that every affine automorphism of `G` preserves the
relation defined by `ψ`. -/
noncomputable def affinePreservesSentence {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {n : ℕ} (ψ : L.Formula (Fin (n * d))) : L.Sentence :=
  let detNeZero : L.Formula ((Fin d × Fin d) ⊕ Fin d) :=
    (((ringToLang φ).onTerm (detRingTerm d)).equal ((ringToLang φ).onTerm 0)).not
  let presKey : L.Formula ((Fin d × Fin d) ⊕ Fin d) :=
    affPreservesFormula φ d (φ.onFormula (keyFormula k d))
  let presPrims : L.Formula ((Fin d × Fin d) ⊕ Fin d) :=
    Formula.iInf fun i : Fin G.numPrims ↦ affPreservesFormula φ d (G.primFormula i)
  let presR : L.Formula ((Fin d × Fin d) ⊕ Fin d) :=
    affPreservesFormula φ d ψ
  let body : L.Formula ((Fin d × Fin d) ⊕ Fin d) :=
    (detNeZero ⊓ presKey ⊓ presPrims).imp presR
  Formula.iAlls ((Fin d × Fin d) ⊕ Fin d) (body.relabel Sum.inr)

private noncomputable def affineEquivOfDetNeZero (k : BaseKind) {d : ℕ} (F' : Type u₁)
    [k.lang.Structure F'] [F' ⊨ k.theory] (B : Fin d × Fin d → F') (b : Fin d → F')
    (hdet : let _ := BaseKind.toField k F'; Matrix.det (Matrix.of fun i j ↦ B (i, j)) ≠ 0) :
    let _ := BaseKind.toField k F'
    (Fin d → F') ≃ᵃ[F'] (Fin d → F') :=
  let _ := BaseKind.toField k F'
  let M : Matrix (Fin d) (Fin d) F' := Matrix.of fun i j ↦ B (i, j)
  let g : Matrix.GeneralLinearGroup (Fin d) F' := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
  let L : (Fin d → F') ≃ₗ[F'] (Fin d → F') := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  affMapOfEquiv k F' L b

private theorem affineEquivOfDetNeZero_apply (k : BaseKind) {d : ℕ} (F' : Type u₁)
    [k.lang.Structure F'] [F' ⊨ k.theory] (B : Fin d × Fin d → F') (b : Fin d → F')
    (hdet : let _ := BaseKind.toField k F'; Matrix.det (Matrix.of fun i j ↦ B (i, j)) ≠ 0)
    (x : Fin d → F') :
    let _ := BaseKind.toField k F'
    affineEquivOfDetNeZero k F' B b hdet x =
      Matrix.mulVec (Matrix.of fun i j ↦ B (i, j)) x + b := by
  let _ := BaseKind.toField k F'
  dsimp only [affineEquivOfDetNeZero]
  rw [affMapOfEquiv_apply]
  rfl

/-- Realization of `affinePreservesSentence G ψ` in any `L`-structure `F'` equipped with a
coordinate geometry `G'` sharing the primitive formulas of `G` characterizes `Preserves (AffAut G')`
for the relation defined by `ψ` in `F'`. -/
theorem realize_affinePreservesSentence_on {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {F' : Type u₁} [instL : L.Structure F'] (G' : CoordGeometry k φ d F')
    (hnum : G'.numPrims = G.numPrims)
    (har : ∀ i : Fin G.numPrims, G.arity i = G'.arity (Fin.cast hnum.symm i))
    (hprim : ∀ (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → F'),
      (xs ∘ Fin.cast (har i).symm) ∈ G'.primRel (Fin.cast hnum.symm i) ↔
        (G.primFormula i).Realize (coordPack xs))
    {n : ℕ} (ψ : L.Formula (Fin (n * d))) {R' : Set (Fin n → Fin d → F')}
    (hR' : ∀ xs : Fin n → Fin d → F', xs ∈ R' ↔ ψ.Realize (coordPack xs)) :
    F' ⊨ affinePreservesSentence G ψ ↔ Preserves (AffAut G') R' := by
  let _ := φ.reduct F'
  let _ := G'.baseModel
  let _ := G'.field
  rw [affinePreservesSentence, Sentence.Realize, Formula.realize_iAlls, preserves_iff]
  simp only [Formula.realize_relabel, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_not, Formula.realize_equal, Formula.realize_iInf]
  have hKey : ∀ (A : (Fin d → F') ≃ᵃ[F'] (Fin d → F')) (xs : Fin 3 → Fin d → F'),
      (φ.onFormula (keyFormula k d)).Realize (coordPack (A ∘ xs)) ↔
        (φ.onFormula (keyFormula k d)).Realize (coordPack xs) := fun A xs ↦ by
    have _ : φ.IsExpansionOn F' := LHom.isExpansionOn_reduct φ F'
    rw [LHom.realize_onFormula, LHom.realize_onFormula,
      realize_keyFormula, realize_keyFormula, coordUnpack_coordPack, coordUnpack_coordPack]
    exact AffineEquiv.map_keyRel_iff A xs
  constructor
  · intro h π hπ xs
    let A : (Fin d → F') ≃ᵃ[F'] (Fin d → F') := AffAut.toAffineEquiv hπ
    have hπEq : ∀ x : Fin d → F', π x = A x := fun x ↦ (AffAut.toAffineEquiv_apply hπ x).symm
    have hComp : π ∘ xs = A ∘ xs := funext fun m ↦ hπEq (xs m)
    rw [hComp, hR', hR']
    let M : Matrix (Fin d) (Fin d) F' := LinearMap.toMatrix' (A.linear : (Fin d → F') →ₗ[F'] _)
    let Minv : Matrix (Fin d) (Fin d) F' :=
      LinearMap.toMatrix' (A.linear.symm : (Fin d → F') →ₗ[F'] _)
    have hMinv : M * Minv = 1 := by
      dsimp only [M, Minv]
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : (A.linear : (Fin d → F') →ₗ[F'] _).comp
          (A.linear.symm : (Fin d → F') →ₗ[F'] _) = LinearMap.id := by
        ext x
        simp
      rw [hcomp, LinearMap.toMatrix'_id]
    have hdet : Matrix.det M ≠ 0 := Matrix.det_ne_zero_of_right_inverse hMinv
    let B : Fin d × Fin d → F' := fun p ↦ M p.1 p.2
    let b : Fin d → F' := A 0
    have hB : (Matrix.of fun i j ↦ B (i, j)) = M := rfl
    have hAapply : ∀ x : Fin d → F', Matrix.mulVec M x + b = A x := fun x ↦ by
      have hx : Matrix.mulVec M x = A.linear x := LinearMap.toMatrix'_mulVec _ x
      have hAx : A x = A.linear x + A 0 := by
        have h := congrArg (fun f : (Fin d → F') ≃ᵃ[F'] (Fin d → F') ↦ f x) (eq_affMapOfEquiv A)
        simpa [affMapOfEquiv_apply] using h
      rw [hx, hAx]
    have hspec := h (Sum.elim B b)
    have hEval :
        (Sum.elim (default : Empty → F') (Sum.elim B b) ∘ Sum.inr :
          ((Fin d × Fin d) ⊕ Fin d) → F') = Sum.elim B b := by
      ext p
      simp
    rw [hEval] at hspec
    have hdetTerm : ¬ ((ringToLang φ).onTerm (detRingTerm d)).realize (Sum.elim B b) =
        ((ringToLang φ).onTerm (0 : Language.ring.Term _)).realize (Sum.elim B b) := by
      rw [realize_detTerm_on φ G'.baseModel B b, realize_zeroTerm_on φ G'.baseModel]
      rwa [hB]
    have hKeyTerm : (affPreservesFormula φ d (φ.onFormula (keyFormula k d))).Realize
        (Sum.elim B b) := by
      rw [realize_affPreservesFormula φ _ G'.baseModel B b rfl]
      intro ys
      have hcompA : (fun i ↦ Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (ys i) + b) =
          A ∘ ys := funext fun i ↦ by
        dsimp only [Function.comp_apply]
        rw [hB, hAapply]
      rw [hcompA]
      exact (hKey A ys).symm
    have hPrimsTerm : ∀ i : Fin G.numPrims,
        (affPreservesFormula φ d (G.primFormula i)).Realize (Sum.elim B b) := fun i ↦ by
      rw [realize_affPreservesFormula φ _ G'.baseModel B b rfl]
      intro ys
      have hcompA : (fun m ↦ Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (ys m) + b) =
          A ∘ ys := funext fun m ↦ by
        dsimp only [Function.comp_apply]
        rw [hB, hAapply]
      rw [hcompA]
      have hmemA : (A.toEquiv : Equiv.Perm (Fin d → F')) ∈ AffAut G' := by
        have hEq : (A.toEquiv : Equiv.Perm (Fin d → F')) = π :=
          Equiv.ext fun x ↦ (hπEq x).symm
        rwa [hEq]
      have haff := (affineEquiv_mem_affAut_iff G' A).mp hmemA (Fin.cast hnum.symm i)
      have h1 := hprim i (A ∘ ys)
      have h2 := hprim i ys
      have hcompCast : (A ∘ ys) ∘ Fin.cast (har i).symm = A ∘ (ys ∘ Fin.cast (har i).symm) := rfl
      rw [hcompCast] at h1
      exact h2.symm.trans ((haff (ys ∘ Fin.cast (har i).symm)).symm.trans h1)
    have hRterm := hspec ⟨⟨hdetTerm, hKeyTerm⟩, hPrimsTerm⟩
    rw [realize_affPreservesFormula φ ψ G'.baseModel B b rfl] at hRterm
    have hcompA : (fun m ↦ Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (xs m) + b) =
        A ∘ xs := funext fun m ↦ by
      dsimp only [Function.comp_apply]
      rw [hB, hAapply]
    have hxs := (hRterm xs).symm
    rwa [hcompA] at hxs
  · intro h p
    let B : Fin d × Fin d → F' := fun q ↦ p (Sum.inl q)
    let b : Fin d → F' := fun j ↦ p (Sum.inr j)
    have hp : p = Sum.elim B b := by
      ext q
      rcases q with q | q <;> rfl
    have hEval :
        (Sum.elim (default : Empty → F') p ∘ Sum.inr : ((Fin d × Fin d) ⊕ Fin d) → F') =
          Sum.elim B b := by
      ext q
      simp [hp]
    rw [hEval]
    rintro ⟨⟨hdetTerm, _⟩, hPrimsTerm⟩
    have hdet : Matrix.det (Matrix.of fun i j ↦ B (i, j)) ≠ 0 := by
      rw [realize_detTerm_on φ G'.baseModel B b, realize_zeroTerm_on φ G'.baseModel] at hdetTerm
      exact hdetTerm
    let A : (Fin d → F') ≃ᵃ[F'] (Fin d → F') := affineEquivOfDetNeZero k F' B b hdet
    have hAapply : ∀ x : Fin d → F',
        Matrix.mulVec (Matrix.of fun i j ↦ B (i, j)) x + b = A x := fun x ↦
      (affineEquivOfDetNeZero_apply k F' B b hdet x).symm
    have hrel_cast : ∀ {k₁ k₂ : Fin G'.numPrims} (hk : k₁ = k₂)
        (u : Fin (G'.arity k₁) → Fin d → F') (v : Fin (G'.arity k₂) → Fin d → F'),
        (∀ m, u m = v (Fin.cast (congrArg G'.arity hk) m)) →
        (u ∈ G'.primRel k₁ ↔ v ∈ G'.primRel k₂) := by
      rintro k₁ _ rfl u v huv
      have : u = v := funext huv
      rw [this]
    have hAmem : (A.toEquiv : Equiv.Perm (Fin d → F')) ∈ AffAut G' := by
      refine (affineEquiv_mem_affAut_iff G' A).mpr fun j ys ↦ ?_
      let i : Fin G.numPrims := Fin.cast hnum j
      have hj : Fin.cast hnum.symm i = j := Fin.ext rfl
      let zs : Fin (G.arity i) → Fin d → F' := ys ∘ Fin.cast (hj ▸ har i)
      have hterm := hPrimsTerm i
      rw [realize_affPreservesFormula φ _ G'.baseModel B b rfl] at hterm
      have hzs := (hterm zs).symm
      have hcompA : (fun m ↦ Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (zs m) + b) =
          A ∘ zs := funext fun m ↦ hAapply (zs m)
      rw [hcompA] at hzs
      have h1 := hprim i (A ∘ zs)
      have h2 := hprim i zs
      have hcast1 := hrel_cast hj ((A ∘ zs) ∘ Fin.cast (har i).symm) (A ∘ ys) fun m ↦
        congrArg (fun idx ↦ A (ys idx)) (Fin.ext rfl)
      have hcast2 := hrel_cast hj (zs ∘ Fin.cast (har i).symm) ys fun m ↦
        congrArg ys (Fin.ext rfl)
      exact hcast1.symm.trans (h1.trans (hzs.trans (h2.symm.trans hcast2)))
    rw [realize_affPreservesFormula φ ψ G'.baseModel B b rfl]
    intro xs
    have hcompA : (fun m ↦ Matrix.mulVec (Matrix.of fun r s ↦ B (r, s)) (xs m) + b) =
        A ∘ xs := funext fun m ↦ hAapply (xs m)
    rw [hcompA, ← hR' (A ∘ xs), ← hR' xs]
    exact (h (A.toEquiv : Equiv.Perm (Fin d → F')) hAmem xs).symm

/-- Specialization of `realize_affinePreservesSentence_on` to the base geometry `G` on `F`. -/
theorem realize_affinePreservesSentence {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {n : ℕ} (ψ : L.Formula (Fin (n * d))) {R : Set (Fin n → Fin d → F)}
    (hR : ∀ xs : Fin n → Fin d → F, xs ∈ R ↔ ψ.Realize (coordPack xs)) :
    F ⊨ affinePreservesSentence G ψ ↔ Preserves (AffAut G) R :=
  realize_affinePreservesSentence_on G G rfl (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) ψ hR

/-- Specialization of `realize_affinePreservesSentence_on` to `G.ultrapower U` on
`Ultrapower U F` and the transported relation `geomRelExtension U R`. -/
theorem realize_affinePreservesSentence_ultrapower {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) {n : ℕ} (ψ : L.Formula (Fin (n * d)))
    {R : Set (Fin n → Fin d → F)}
    (hR : ∀ xs : Fin n → Fin d → F, xs ∈ R ↔ ψ.Realize (coordPack xs)) :
    Ultrapower U F ⊨ affinePreservesSentence G ψ ↔
      Preserves (AffAut (G.ultrapower U)) (geomRelExtension U R) :=
  realize_affinePreservesSentence_on G (G.ultrapower U) rfl (fun _ ↦ rfl)
    (fun _ _ ↦ Iff.rfl) ψ (mem_geomRelExtension_iff_of_formula U ψ hR)

/-- **Ultrapower transfer of affine preservation**: if `R ⊆ (F^d)^n` is parameter-free
`L`-definable and preserved by `AffAut G`, then for every ultrafilter `U`, `geomRelExtension U R`
is preserved by `AffAut (G.ultrapower U)`. -/
theorem affinePreserves_ultrapower {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {I : Type z} (U : Ultrafilter I) {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hdef : IsBaseDefinable L F R) (hpres : Preserves (AffAut G) R) :
    Preserves (AffAut (G.ultrapower U)) (geomRelExtension U R) := by
  let _ := φ.reduct F
  have _ : Nonempty F := @BaseKind.nonempty_of_model k F (φ.reduct F) G.baseModel
  rw [isBaseDefinable_iff, Set.empty_definable_iff] at hdef
  obtain ⟨ψ, hψ⟩ := hdef
  have hR : ∀ xs : Fin n → Fin d → F, xs ∈ R ↔ ψ.Realize (coordPack xs) := fun xs ↦ by
    have hmem : coordPack xs ∈ (coordPackEquiv n d F) '' R ↔
        coordPack xs ∈ Set.ofPred ψ.Realize := by
      rw [hψ]
    rwa [mem_image_coordPackEquiv, coordUnpack_coordPack, Set.mem_ofPred_eq] at hmem
  have hF : F ⊨ affinePreservesSentence G ψ :=
    (realize_affinePreservesSentence G ψ hR).mpr hpres
  have hUF : Ultrapower U F ⊨ affinePreservesSentence G ψ :=
    (Ultrapower.sentence_realize_iff U (affinePreservesSentence G ψ)).mpr hF
  exact (realize_affinePreservesSentence_ultrapower G U ψ hR).mp hUF

end AffinePreservation

end Papers.arxiv_2607_29366
