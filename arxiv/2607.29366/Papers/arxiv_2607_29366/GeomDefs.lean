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

public import Papers.arxiv_2607_29366.Defs

/-!
# Coordinate Geometries, Concepts, and Affine Automorphisms

This module formalizes Sections 2.3–2.6 of Mike Stannett, *"Definability from Factorised
Symmetry in Ultrapowers (Affine Geometries and Beyond)"* (`arXiv:2607.29366v1`).

## Main declarations

- `Papers.arxiv_2607_29366.CoordGeometry`: finite-relational parameter-free definable
  coordinate geometry $\mathcal{G} = \langle F^d; \mathsf{K}, P_1, \dots, P_m \rangle$
  (Section 2.3), with its canonical first-order language `geomLang`, structure `geomStruct`,
  primitive relation `primRel`, and `expandFormula` translator to $L_{\mathcal{F}}$-formulas.
- `Papers.arxiv_2607_29366.ConcN`, `Papers.arxiv_2607_29366.Conc`: parameter-free definable
  $n$-ary concepts and all concepts of an arbitrary first-order structure (Section 2.4,
  Remark 2.2), specialized via `geomConcN` and `geomConc`.
- `Papers.arxiv_2607_29366.affMapOfEquiv`, `Papers.arxiv_2607_29366.AffAut`,
  `Papers.arxiv_2607_29366.AffAut.toAut`, `Papers.arxiv_2607_29366.AffAut.toAffineEquiv`:
  affine transformations and affine automorphisms $\mathrm{AffAut}(\mathcal{G})$ (Section 2.5).
- `Papers.arxiv_2607_29366.Preserves`, `Papers.arxiv_2607_29366.relImage`:
  group-action preservation of relations on $(F^d)^n$ (Section 2.6).

## Source correspondence

- Compiled source:
  `stannett_-_factorised_symmetry_in_ultrapowers.tex`,
  Sections 2.3–2.6 (`\label{sec:2.3}`–`\label{sec:2.6}`).

## Formalization Notes

None.
-/

public section

open Filter FirstOrder FirstOrder.Language

namespace Papers.arxiv_2607_29366

open PaperLib.FirstOrder.Language

universe u v u₀ u₁ v₀ w z

section CoordinateGeometry

/-- A finite-relational `L`-definable coordinate geometry
`G = ⟨F^d; K, P₁, ..., Pₘ⟩` over an `L`-structure `F` whose `φ`-reduct models
`k.theory` (Section 2.3). Storing `baseModel` avoids duplicate `Structure` typeclasses on `F`
and ensures induced ultrapower geometries `G.ultrapower U` resolve automatically. -/
structure CoordGeometry (k : BaseKind) {L : Language.{u, v}} (φ : k.lang →ᴸ L)
    (d : ℕ) (F : Type w) [L.Structure F] where
  /-- Proof that the `φ`-reduct of `F` models `k.theory`. -/
  baseModel : @Theory.Model k.lang F (φ.reduct F) k.theory
  /-- Number of auxiliary primitive relations beyond the key relation `K`. -/
  numPrims : ℕ
  /-- Arity of each auxiliary primitive relation. -/
  arity : Fin numPrims → ℕ
  /-- Formula in `L` on `arity i * d` scalar variables defining primitive `i` in `F`. -/
  primFormula : ∀ i : Fin numPrims, L.Formula (Fin (arity i * d))

/-- The finite relational language `L_G = {K, P₁, ..., Pₘ}` of a coordinate geometry
`G` (Section 2.3). -/
@[expose] def CoordGeometry.geomLang {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) : Language.{0, 0} where
  Functions _ := PEmpty
  Relations n := { p : Option (Fin G.numPrims) // Option.elim p 3 G.arity = n }

/-- The key ternary relation `K` associated with `G` on `Fin d → F`. -/
@[expose] noncomputable def CoordGeometry.keyRel {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    Set (Fin 3 → Fin d → F) :=
  @Papers.arxiv_2607_29366.keyRel k d F (φ.reduct F) G.baseModel

/-- Unfolding lemma for `CoordGeometry.keyRel`. -/
theorem CoordGeometry.keyRel_def {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    G.keyRel = @Papers.arxiv_2607_29366.keyRel k d F (φ.reduct F) G.baseModel :=
  rfl

/-- The `i`-th auxiliary primitive relation `Pᵢ ⊆ (Fin d → F)^(arity i)` defined by
`G.primFormula i` via coordinate packing. -/
@[expose] def CoordGeometry.primRel {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) (i : Fin G.numPrims) :
    Set (Fin (G.arity i) → Fin d → F) :=
  { xs | (G.primFormula i).Realize (coordPack xs) }

/-- Every auxiliary primitive relation `G.primRel i` is parameter-free `L`-definable. -/
theorem CoordGeometry.primRel_isBaseDefinable {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    (i : Fin G.numPrims) :
    IsBaseDefinable L F (G.primRel i) := by
  rw [isBaseDefinable_iff, Set.empty_definable_iff]
  refine ⟨G.primFormula i, ?_⟩
  ext v
  change v ∈ (coordPackEquiv (G.arity i) d F) '' G.primRel i ↔ (G.primFormula i).Realize v
  rw [mem_image_coordPackEquiv, primRel, Set.mem_ofPred_eq, coordPack_coordUnpack]

/-- First-order `G.geomLang`-structure on `Fin d → F` interpreting `none` as `G.keyRel`
and `some i` as `G.primRel i`. -/
@[expose, instance_reducible]
noncomputable def CoordGeometry.geomStruct {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    G.geomLang.Structure (Fin d → F) where
  funMap f _ := PEmpty.elim f
  RelMap {n} r xs := by
    rcases r with ⟨p, hp⟩
    cases p with
    | none =>
      dsimp only [Option.elim] at hp
      exact (xs ∘ Fin.cast hp) ∈ G.keyRel
    | some i =>
      dsimp only [Option.elim] at hp
      exact (xs ∘ Fin.cast hp) ∈ G.primRel i

/-- Relation symbol naming the distinguished key relation `K` in `G.geomLang`. -/
@[expose] def CoordGeometry.keySymb {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) : G.geomLang.Relations 3 :=
  ⟨none, rfl⟩

/-- Relation symbol naming the `i`-th auxiliary primitive `Pᵢ` in `G.geomLang`. -/
@[expose] def CoordGeometry.primSymb {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) (i : Fin G.numPrims) :
    G.geomLang.Relations (G.arity i) :=
  ⟨some i, rfl⟩

/-- Interpreting `G.keySymb` in `G.geomStruct` recovers `G.keyRel`. -/
@[simp]
theorem CoordGeometry.relMap_keySymb {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    (xs : Fin 3 → Fin d → F) :
    let _ := G.geomStruct
    Structure.RelMap G.keySymb xs ↔ xs ∈ G.keyRel :=
  Iff.rfl

/-- Interpreting `G.primSymb i` in `G.geomStruct` recovers `G.primRel i`. -/
@[simp]
theorem CoordGeometry.relMap_primSymb {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) (i : Fin G.numPrims)
    (xs : Fin (G.arity i) → Fin d → F) :
    let _ := G.geomStruct
    Structure.RelMap (G.primSymb i) xs ↔ xs ∈ G.primRel i :=
  Iff.rfl

private def geomTermVar {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {α : Type u₀}
    (t : G.geomLang.Term α) : α :=
  match t with
  | .var x => x
  | .func f _ => PEmpty.elim f

private theorem realize_geomTermVar {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {F' : Type u₁} (sG' : G.geomLang.Structure (Fin d → F'))
    {α : Type u₀} (ρ : α → Fin d → F') (t : G.geomLang.Term α) :
    ρ (geomTermVar G t) = @Term.realize G.geomLang (Fin d → F') sG' α ρ t := by
  let _ := sG'
  cases t with
  | var x => exact (Term.realize_var ρ x).symm
  | func f _ => exact PEmpty.elim f

private noncomputable def expandRel {k : BaseKind} {L : Language.{u, v}}
    (φ : k.lang →ᴸ L) {d : ℕ} {F : Type w} [L.Structure F]
    (G : CoordGeometry k φ d F) {α : Type u₀} {n k' : ℕ} (r : G.geomLang.Relations k')
    (ts : Fin k' → G.geomLang.Term (α ⊕ Fin n)) : L.Formula ((α ⊕ Fin n) × Fin d) :=
  match r with
  | ⟨none, hp⟩ =>
    (φ.onFormula (keyFormula k d)).relabel fun p : Fin (3 * d) ↦
      let ij := finProdFinEquiv.symm p
      (geomTermVar G (ts (Fin.cast hp ij.1)), ij.2)
  | ⟨some i, hp⟩ =>
    (G.primFormula i).relabel fun p : Fin (G.arity i * d) ↦
      let ij := finProdFinEquiv.symm p
      (geomTermVar G (ts (Fin.cast hp ij.1)), ij.2)

private noncomputable def expandBoundedFormula {k : BaseKind} {L : Language.{u, v}}
    (φ : k.lang →ᴸ L) {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    ∀ {α : Type u₀} {n : ℕ},
      G.geomLang.BoundedFormula α n → L.Formula ((α ⊕ Fin n) × Fin d)
  | _, _, .falsum => ⊥
  | _, _, .equal t₁ t₂ =>
    match t₁, t₂ with
    | .var x₁, .var x₂ =>
      Formula.iInf fun j : Fin d ↦ Term.equal (Term.var (x₁, j)) (Term.var (x₂, j))
  | _, _, .rel r ts => expandRel φ G r ts
  | _, _, .imp ψ₁ ψ₂ =>
    (expandBoundedFormula φ G ψ₁).imp (expandBoundedFormula φ G ψ₂)
  | _, _, .all ψ =>
    let ψ' :=
      (expandBoundedFormula φ G ψ).relabel fun (p : (_ ⊕ Fin (_ + 1)) × Fin d) ↦
        match p.1 with
        | Sum.inl a => Sum.inl (Sum.inl a, p.2)
        | Sum.inr m => Fin.lastCases (Sum.inr p.2) (fun m' ↦ Sum.inl (Sum.inr m', p.2)) m
    ψ'.iAlls (Fin d)

private theorem expandBoundedFormula_rel {k : BaseKind} {L : Language.{u, v}}
    (φ : k.lang →ᴸ L) {d : ℕ} {F : Type w} [L.Structure F]
    (G : CoordGeometry k φ d F) {α : Type u₀} {n k' : ℕ} (r : G.geomLang.Relations k')
    (ts : Fin k' → G.geomLang.Term (α ⊕ Fin n)) :
    expandBoundedFormula φ G (BoundedFormula.rel r ts) = expandRel φ G r ts := by
  rw [expandBoundedFormula]

private theorem realize_expandBoundedFormula {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {F' : Type u₁} [L.Structure F'] (hF' : let _ := φ.reduct F'; F' ⊨ k.theory)
    (sG' : G.geomLang.Structure (Fin d → F'))
    (hkey : let _ := φ.reduct F'
      ∀ xs : Fin 3 → Fin d → F',
        @Structure.RelMap G.geomLang (Fin d → F') sG' 3 G.keySymb xs ↔ xs ∈ keyRel k d F')
    (hprim : ∀ (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → F'),
      @Structure.RelMap G.geomLang (Fin d → F') sG' (G.arity i) (G.primSymb i) xs ↔
        (G.primFormula i).Realize (coordPack xs)) :
    ∀ {α : Type u₀} {n : ℕ} (ψ : G.geomLang.BoundedFormula α n)
      (v : α → Fin d → F') (xs : Fin n → Fin d → F'),
      @BoundedFormula.Realize G.geomLang (Fin d → F') sG' α n ψ v xs ↔
        (expandBoundedFormula φ G ψ).Realize (fun (p : (α ⊕ Fin n) × Fin d) ↦
          Sum.elim v xs p.1 p.2) := by
  intro α n ψ
  let _ := sG'
  let _ := φ.reduct F'
  let _ := hF'
  induction ψ with
  | falsum =>
    intro v xs
    change False ↔ (expandBoundedFormula φ G BoundedFormula.falsum).Realize _
    rw [expandBoundedFormula, Formula.realize_bot]
  | equal t₁ t₂ =>
    intro v xs
    rcases t₁ with x₁ | ⟨f₁, _⟩
    · rcases t₂ with x₂ | ⟨f₂, _⟩
      · change (@Term.realize G.geomLang (Fin d → F') sG' _ (Sum.elim v xs) (Term.var x₁) =
            @Term.realize G.geomLang (Fin d → F') sG' _ (Sum.elim v xs) (Term.var x₂)) ↔
          (expandBoundedFormula φ G (BoundedFormula.equal (Term.var x₁) (Term.var x₂))).Realize _
        simp only [Term.realize_var, expandBoundedFormula, Formula.realize_iInf,
          Formula.realize_equal, funext_iff]
      · exact PEmpty.elim f₂
    · exact PEmpty.elim f₁
  | @rel n' k' r ts =>
    intro v xs
    rw [expandBoundedFormula_rel]
    rcases r with ⟨p, hp⟩
    cases p with
    | none =>
      dsimp only [Option.elim] at hp
      subst hp
      have hlhs : @BoundedFormula.Realize G.geomLang (Fin d → F') sG' α n'
          (BoundedFormula.rel ⟨none, rfl⟩ ts) v xs ↔
          @Structure.RelMap G.geomLang (Fin d → F') sG' 3 G.keySymb
            (fun i ↦ @Term.realize G.geomLang (Fin d → F') sG' _ (Sum.elim v xs) (ts i)) :=
        Iff.rfl
      have hrhs : (expandRel φ G ⟨none, rfl⟩ ts).Realize
            (fun p : (α ⊕ Fin n') × Fin d ↦ Sum.elim v xs p.1 p.2) ↔
          (φ.onFormula (keyFormula k d)).Realize (fun p : Fin (3 * d) ↦
            Sum.elim v xs (geomTermVar G (ts (finProdFinEquiv.symm p).1))
              (finProdFinEquiv.symm p).2) := by
        dsimp only [expandRel]
        rw [Formula.realize_relabel]
        refine iff_of_eq (congrArg (Formula.Realize (φ.onFormula (keyFormula k d))) ?_)
        ext p
        rfl
      refine hlhs.trans (Iff.trans ?_ hrhs.symm)
      rw [hkey, LHom.realize_onFormula, realize_keyFormula]
      have harg : coordUnpack (fun p : Fin (3 * d) ↦
          Sum.elim v xs (geomTermVar G (ts (finProdFinEquiv.symm p).1))
            (finProdFinEquiv.symm p).2) =
          fun i ↦ @Term.realize G.geomLang (Fin d → F') sG' _ (Sum.elim v xs) (ts i) := by
        ext i j
        rw [coordUnpack_apply, finProdFinEquiv.symm_apply_apply]
        exact congrFun (realize_geomTermVar G sG' (Sum.elim v xs) (ts i)) j
      rw [harg]
    | some i =>
      dsimp only [Option.elim] at hp
      subst hp
      have hlhs : @BoundedFormula.Realize G.geomLang (Fin d → F') sG' α n'
          (BoundedFormula.rel ⟨some i, rfl⟩ ts) v xs ↔
          @Structure.RelMap G.geomLang (Fin d → F') sG' (G.arity i) (G.primSymb i)
            (fun m ↦ @Term.realize G.geomLang (Fin d → F') sG' _ (Sum.elim v xs) (ts m)) :=
        Iff.rfl
      have hrhs : (expandRel φ G ⟨some i, rfl⟩ ts).Realize
            (fun p : (α ⊕ Fin n') × Fin d ↦ Sum.elim v xs p.1 p.2) ↔
          (G.primFormula i).Realize (coordPack (fun m ↦
            @Term.realize G.geomLang (Fin d → F') sG' _ (Sum.elim v xs) (ts m))) := by
        dsimp only [expandRel]
        rw [Formula.realize_relabel]
        refine iff_of_eq (congrArg (Formula.Realize (G.primFormula i)) ?_)
        ext p
        rw [coordPack_apply]
        exact congrFun
          (realize_geomTermVar G sG' (Sum.elim v xs) (ts (finProdFinEquiv.symm p).1))
          (finProdFinEquiv.symm p).2
      exact hlhs.trans ((hprim i _).trans hrhs.symm)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro v xs
    rw [BoundedFormula.realize_imp, expandBoundedFormula, Formula.realize_imp, ih₁ v xs, ih₂ v xs]
  | @all n' ψ ih =>
    intro v xs
    rw [BoundedFormula.realize_all]
    simp only [expandBoundedFormula, Formula.realize_iAlls]
    refine forall_congr' fun x ↦ ?_
    rw [ih v (Fin.snoc xs x), Formula.realize_relabel]
    refine iff_of_eq (congrArg (Formula.Realize (expandBoundedFormula φ G ψ)) ?_)
    ext ⟨u, j⟩
    rcases u with a | m
    · rfl
    · refine Fin.lastCases ?_ ?_ m
      · simp
      · intro m'
        simp

/-- Translates any `G.geomLang`-formula `ψ` on `n` point variables into an `L`-formula on
`Fin (n * d)` scalar variables defining the exact same relation on `(Fin d → F)^n` inside `F`
and inside every base-language ultrapower `Ultrapower U F` (Sections 2.3 & 3.2). -/
noncomputable def CoordGeometry.expandFormula {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {n : ℕ}
    (ψ : G.geomLang.Formula (Fin n)) : L.Formula (Fin (n * d)) :=
  (expandBoundedFormula φ G ψ).relabel fun (q : (Fin n ⊕ Fin 0) × Fin d) ↦
    finProdFinEquiv (q.1.elim id Fin.elim0, q.2)

/-- Realization of `G.expandFormula ψ` on `F`. -/
theorem CoordGeometry.realize_expandFormula {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {n : ℕ}
    (ψ : G.geomLang.Formula (Fin n)) (xs : Fin n → Fin d → F) :
    (G.expandFormula ψ).Realize (coordPack xs) ↔
      let _ := G.geomStruct
      ψ.Realize xs := by
  let _ := G.geomStruct
  rw [CoordGeometry.expandFormula, Formula.realize_relabel]
  have hr := realize_expandBoundedFormula G G.baseModel G.geomStruct
    (fun ys ↦ G.relMap_keySymb ys) (fun i ys ↦ G.relMap_primSymb i ys) ψ xs Fin.elim0
  have hfn : (coordPack xs ∘ fun (q : (Fin n ⊕ Fin 0) × Fin d) ↦
      finProdFinEquiv (q.1.elim id Fin.elim0, q.2)) =
      fun p : (Fin n ⊕ Fin 0) × Fin d ↦ Sum.elim xs Fin.elim0 p.1 p.2 := by
    ext ⟨u, j⟩
    rcases u with i | m
    · simp
    · exact m.elim0
  rw [hfn, ← hr]
  rfl

/-- Realization of `G.expandFormula ψ` on an arbitrary `L`-structure `F'` whose primitives agree
with `G.primFormula` (in particular, `Ultrapower U F` with `G.ultrapower U`). -/
theorem CoordGeometry.realize_expandFormula_on {k : BaseKind} {L : Language.{u, v}}
    {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    {F' : Type u₁} [L.Structure F'] (G' : CoordGeometry k φ d F')
    (hnum : G'.numPrims = G.numPrims)
    (har : ∀ i : Fin G.numPrims, G.arity i = G'.arity (Fin.cast hnum.symm i))
    (hprim : ∀ (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → F'),
      (xs ∘ Fin.cast (har i).symm) ∈ G'.primRel (Fin.cast hnum.symm i) ↔
        (G.primFormula i).Realize (coordPack xs))
    {n : ℕ} (ψ : G.geomLang.Formula (Fin n)) (xs : Fin n → Fin d → F') :
    (G.expandFormula ψ).Realize (coordPack xs) ↔
      @Formula.Realize G.geomLang (Fin d → F')
        { funMap := fun f _ ↦ PEmpty.elim f
          RelMap := fun {m} r ys ↦ by
            rcases r with ⟨p, hp⟩
            cases p with
            | none => exact (ys ∘ Fin.cast hp) ∈ G'.keyRel
            | some i =>
              dsimp only [Option.elim] at hp
              exact (ys ∘ Fin.cast ((har i).symm.trans hp)) ∈ G'.primRel (Fin.cast hnum.symm i) }
        _ ψ xs := by
  let _ := φ.reduct F'
  let _ := G'.baseModel
  let sG' : G.geomLang.Structure (Fin d → F') :=
    { funMap := fun f _ ↦ PEmpty.elim f
      RelMap := fun {m} r ys ↦ by
        rcases r with ⟨p, hp⟩
        cases p with
        | none => exact (ys ∘ Fin.cast hp) ∈ G'.keyRel
        | some i =>
          dsimp only [Option.elim] at hp
          exact (ys ∘ Fin.cast ((har i).symm.trans hp)) ∈ G'.primRel (Fin.cast hnum.symm i) }
  have hkey : ∀ ys : Fin 3 → Fin d → F',
      @Structure.RelMap G.geomLang (Fin d → F') sG' 3 G.keySymb ys ↔
        ys ∈ Papers.arxiv_2607_29366.keyRel k d F' := by
    intro ys
    change (ys ∘ Fin.cast rfl) ∈ G'.keyRel ↔ ys ∈ Papers.arxiv_2607_29366.keyRel k d F'
    exact G'.keyRel_def ▸ Iff.rfl
  have hpr : ∀ (i : Fin G.numPrims) (ys : Fin (G.arity i) → Fin d → F'),
      @Structure.RelMap G.geomLang (Fin d → F') sG' (G.arity i) (G.primSymb i) ys ↔
        (G.primFormula i).Realize (coordPack ys) := by
    intro i ys
    exact hprim i ys
  rw [CoordGeometry.expandFormula, Formula.realize_relabel]
  have hr := realize_expandBoundedFormula G G'.baseModel sG' hkey hpr ψ xs Fin.elim0
  have hfn : (coordPack xs ∘ fun (q : (Fin n ⊕ Fin 0) × Fin d) ↦
      finProdFinEquiv (q.1.elim id Fin.elim0, q.2)) =
      fun p : (Fin n ⊕ Fin 0) × Fin d ↦ Sum.elim xs Fin.elim0 p.1 p.2 := by
    ext ⟨u, j⟩
    rcases u with i | m
    · simp
    · exact m.elim0
  rw [hfn, ← hr]
  rfl

/-- Canonical `Field F` instance extracted from `G.baseModel`. -/
@[expose, instance_reducible]
noncomputable def CoordGeometry.field {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) : Field F :=
  @BaseKind.toField k F (φ.reduct F) G.baseModel

end CoordinateGeometry

section ConceptsAndSymmetries

/-- The set `Conc_n(M)` of all parameter-free `L`-definable `n`-ary relations on `M`
(Section 2.4, Remark 2.2). -/
@[expose] def ConcN (L : Language.{u, v}) (M : Type w) [L.Structure M] (n : ℕ) :
    Set (Set (Fin n → M)) :=
  { R | (∅ : Set M).Definable L R }

/-- Membership characterization for `ConcN`. -/
@[simp]
theorem mem_concN_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    {R : Set (Fin n → M)} :
    R ∈ ConcN L M n ↔ (∅ : Set M).Definable L R :=
  Iff.rfl

/-- Characterization of `ConcN` in terms of `L.Formula (Fin n)`. -/
theorem mem_concN_iff_exists_formula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} :
    R ∈ ConcN L M n ↔ ∃ φ : L.Formula (Fin n), ∀ xs : Fin n → M, xs ∈ R ↔ φ.Realize xs := by
  rw [mem_concN_iff, Set.empty_definable_iff]
  refine exists_congr fun φ ↦ ?_
  simp only [Set.ext_iff, Set.mem_ofPred_eq]

/-- The graded collection `Conc(M)` of all parameter-free `L`-definable relations of arity
`n ≥ 1` on `M` (Section 2.4, Remark 2.2). -/
@[expose] def Conc (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Set (Σ n : ℕ+, Set (Fin n.1 → M)) :=
  { p | p.2 ∈ ConcN L M p.1.1 }

/-- Membership characterization for `Conc`. -/
@[simp]
theorem mem_conc_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ+} {R : Set (Fin n.1 → M)} :
    ⟨n, R⟩ ∈ Conc L M ↔ R ∈ ConcN L M n.1 :=
  Iff.rfl

/-- Parameter-free `n`-ary concepts `Conc_n(G)` of a coordinate geometry `G` (Section 2.4). -/
@[expose] noncomputable def geomConcN {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) (n : ℕ) :
    Set (Set (Fin n → Fin d → F)) :=
  let _ := G.geomStruct
  ConcN G.geomLang (Fin d → F) n

/-- Parameter-free concepts `Conc(G)` of a coordinate geometry `G` (Section 2.4). -/
@[expose] noncomputable def geomConc {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    Set (Σ n : ℕ+, Set (Fin n.1 → Fin d → F)) :=
  let _ := G.geomStruct
  Conc G.geomLang (Fin d → F)

/-- Membership in `geomConcN`. -/
@[simp]
theorem mem_geomConcN_iff {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {n : ℕ}
    {R : Set (Fin n → Fin d → F)} :
    R ∈ geomConcN G n ↔ let _ := G.geomStruct; R ∈ ConcN G.geomLang (Fin d → F) n :=
  Iff.rfl

/-- Membership in `geomConc`. -/
@[simp]
theorem mem_geomConc_iff {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {n : ℕ+}
    {R : Set (Fin n.1 → Fin d → F)} :
    ⟨n, R⟩ ∈ geomConc G ↔ R ∈ geomConcN G n.1 :=
  Iff.rfl

/-- The key ternary relation `G.keyRel` belongs to `geomConcN G 3`. -/
theorem keyRel_mem_geomConcN {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    G.keyRel ∈ geomConcN G 3 := by
  let _ := G.geomStruct
  rw [mem_geomConcN_iff, mem_concN_iff_exists_formula]
  refine ⟨G.keySymb.formula Term.var, fun xs ↦ ?_⟩
  rw [Formula.realize_rel]
  simp [G.relMap_keySymb]

/-- Every auxiliary primitive relation `G.primRel i` belongs to `geomConcN G (G.arity i)`. -/
theorem primRel_mem_geomConcN {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) (i : Fin G.numPrims) :
    G.primRel i ∈ geomConcN G (G.arity i) := by
  let _ := G.geomStruct
  rw [mem_geomConcN_iff, mem_concN_iff_exists_formula]
  refine ⟨(G.primSymb i).formula Term.var, fun xs ↦ ?_⟩
  rw [Formula.realize_rel]
  simp [G.relMap_primSymb]

/-- Every `L`-definable concept of `M` is preserved by all `L`-automorphisms of `M`. -/
theorem aut_invariant_of_mem_concN {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} (hR : R ∈ ConcN L M n) (α : M ≃[L] M) :
    (fun xs ↦ α ∘ xs) '' R = R :=
  empty_definable_image_equiv hR α

/-- Canonical `AffineEquiv` on `Fin d → F` built from a linear equivalence on `F^d` and a
translation vector `b : Fin d → F` (`x ↦ B x + b`, Section 2.5). -/
@[expose] noncomputable def affMapOfEquiv (k : BaseKind) {d : ℕ} (F : Type w) [k.lang.Structure F]
    [F ⊨ k.theory] :
    let _ := k.toField F
    ((Fin d → F) ≃ₗ[F] (Fin d → F)) → (Fin d → F) → ((Fin d → F) ≃ᵃ[F] (Fin d → F)) :=
  fun B b ↦
    let _ := k.toField F
    B.toAffineEquiv.trans (AffineEquiv.constVAdd F (Fin d → F) b)

/-- Pointwise evaluation of `affMapOfEquiv`: `x ↦ B x + b`. -/
@[simp]
theorem affMapOfEquiv_apply {k : BaseKind} {d : ℕ} {F : Type w} [k.lang.Structure F]
    [F ⊨ k.theory]
    (B : let _ := k.toField F; (Fin d → F) ≃ₗ[F] (Fin d → F))
    (b x : Fin d → F) :
    let _ := k.toField F
    affMapOfEquiv k F B b x = B x + b := by
  let _ := k.toField F
  change (AffineEquiv.constVAdd F (Fin d → F) b) (B.toAffineEquiv x) = B x + b
  simp [AffineEquiv.constVAdd_apply, vadd_eq_add, add_comm]

/-- Every affine equivalence `A` on `Fin d → F` has the form `x ↦ B x + b` with `B = A.linear`
and `b = A 0`. -/
theorem eq_affMapOfEquiv {k : BaseKind} {d : ℕ} {F : Type w} [k.lang.Structure F] [F ⊨ k.theory]
    (A : let _ := k.toField F; (Fin d → F) ≃ᵃ[F] (Fin d → F)) :
    let _ := k.toField F
    A = affMapOfEquiv k F A.linear (A 0) := by
  let _ := k.toField F
  ext x j
  rw [affMapOfEquiv_apply]
  have hmap := A.map_vadd 0 x
  have hmapj := congrFun hmap j
  simpa [add_comm] using hmapj

/-- The group `AffAut(G) = Aut(G) ∩ Aff(F^d)` of affine automorphisms of a coordinate geometry
`G` (Section 2.5). -/
noncomputable def AffAut {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) :
    Subgroup (Equiv.Perm (Fin d → F)) :=
  let _ := G.geomStruct
  let _ := G.field
  let autSub : Subgroup (Equiv.Perm (Fin d → F)) :=
    { carrier := { π | ∃ α : (Fin d → F) ≃[G.geomLang] (Fin d → F), π = α.toEquiv }
      one_mem' := ⟨FirstOrder.Language.Equiv.refl G.geomLang (Fin d → F), rfl⟩
      mul_mem' := by
        rintro π₁ π₂ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
        exact ⟨α₁.comp α₂, rfl⟩
      inv_mem' := by
        rintro π ⟨α, rfl⟩
        exact ⟨α.symm, rfl⟩ }
  let affSub : Subgroup (Equiv.Perm (Fin d → F)) :=
    { carrier := { π | ∃ A : (Fin d → F) ≃ᵃ[F] (Fin d → F), π = A.toEquiv }
      one_mem' := ⟨AffineEquiv.refl F (Fin d → F), rfl⟩
      mul_mem' := by
        rintro π₁ π₂ ⟨A₁, rfl⟩ ⟨A₂, rfl⟩
        exact ⟨A₂.trans A₁, rfl⟩
      inv_mem' := by
        rintro π ⟨A, rfl⟩
        exact ⟨A.symm, rfl⟩ }
  autSub ⊓ affSub

/-- Constructs a membership proof `π ∈ AffAut G` from matching `G.geomLang`-automorphism and
`AffineEquiv` witnesses. -/
theorem mem_affAut_iff {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) (π : Equiv.Perm (Fin d → F)) :
    let _ := G.geomStruct
    let _ := G.field
    π ∈ AffAut G ↔
      (∃ α : (Fin d → F) ≃[G.geomLang] (Fin d → F), π = α.toEquiv) ∧
      (∃ A : (Fin d → F) ≃ᵃ[F] (Fin d → F), π = A.toEquiv) :=
  Iff.rfl

/-- Extracts the `G.geomLang`-automorphism witness from `π ∈ AffAut G`. -/
noncomputable def AffAut.toAut {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] {G : CoordGeometry k φ d F} {π : Equiv.Perm (Fin d → F)}
    (hπ : π ∈ AffAut G) :
    let _ := G.geomStruct
    (Fin d → F) ≃[G.geomLang] (Fin d → F) :=
  let _ := G.geomStruct
  Classical.choose ((mem_affAut_iff G π).mp hπ).1

/-- Evaluation of `AffAut.toAut`. -/
@[simp]
theorem AffAut.toAut_apply {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ}
    {F : Type w} [L.Structure F] {G : CoordGeometry k φ d F} {π : Equiv.Perm (Fin d → F)}
    (hπ : π ∈ AffAut G) (x : Fin d → F) :
    (AffAut.toAut hπ) x = π x := by
  let _ := G.geomStruct
  have hspec := Classical.choose_spec ((mem_affAut_iff G π).mp hπ).1
  change ((AffAut.toAut hπ).toEquiv) x = π x
  exact congrArg (fun f : Equiv.Perm (Fin d → F) ↦ f x) hspec.symm

/-- Extracts the `AffineEquiv` witness from `π ∈ AffAut G`. -/
noncomputable def AffAut.toAffineEquiv {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] {G : CoordGeometry k φ d F}
    {π : Equiv.Perm (Fin d → F)} (hπ : π ∈ AffAut G) :
    let _ := G.field
    (Fin d → F) ≃ᵃ[F] (Fin d → F) :=
  let _ := G.field
  Classical.choose ((mem_affAut_iff G π).mp hπ).2

/-- Evaluation of `AffAut.toAffineEquiv`. -/
@[simp]
theorem AffAut.toAffineEquiv_apply {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] {G : CoordGeometry k φ d F}
    {π : Equiv.Perm (Fin d → F)} (hπ : π ∈ AffAut G) (x : Fin d → F) :
    let _ := G.field
    (AffAut.toAffineEquiv hπ) x = π x := by
  let _ := G.field
  have hspec := Classical.choose_spec ((mem_affAut_iff G π).mp hπ).2
  change ((AffAut.toAffineEquiv hπ).toEquiv) x = π x
  exact congrArg (fun f : Equiv.Perm (Fin d → F) ↦ f x) hspec.symm

/-- An affine equivalence `A` belongs to `AffAut G` iff `A` preserves every auxiliary primitive
relation `G.primRel i` (since every affine equivalence preserves `G.keyRel`). -/
theorem affineEquiv_mem_affAut_iff {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F)
    (A : let _ := G.field; (Fin d → F) ≃ᵃ[F] (Fin d → F)) :
    let _ := G.field
    (A.toEquiv : Equiv.Perm (Fin d → F)) ∈ AffAut G ↔
      ∀ (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → F),
        (A ∘ xs) ∈ G.primRel i ↔ xs ∈ G.primRel i := by
  let _ := G.geomStruct
  let _ := G.field
  let _ := φ.reduct F
  let _ := G.baseModel
  change ((∃ α : (Fin d → F) ≃[G.geomLang] (Fin d → F), (A.toEquiv : Equiv.Perm _) = α.toEquiv) ∧
    (∃ A' : (Fin d → F) ≃ᵃ[F] (Fin d → F), (A.toEquiv : Equiv.Perm _) = A'.toEquiv)) ↔
      ∀ (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → F),
        (A ∘ xs) ∈ G.primRel i ↔ xs ∈ G.primRel i
  refine ⟨fun ⟨⟨α, hα⟩, _⟩ i xs ↦ ?_, fun hprim ↦ ⟨⟨⟨A.toEquiv, ?_, ?_⟩, rfl⟩, ⟨A, rfl⟩⟩⟩
  · have hEq : ∀ x, A x = α x := fun x ↦ by
      have hx := congrArg (fun f : Equiv.Perm (Fin d → F) ↦ f x) hα
      exact hx
    have hcomp : A ∘ xs = α ∘ xs := funext fun m ↦ hEq (xs m)
    rw [hcomp]
    have hm := α.map_rel (G.primSymb i) xs
    simpa [G.relMap_primSymb] using hm
  · intro _ f _
    exact PEmpty.elim f
  · intro _ r xs
    rcases r with ⟨p, hp⟩
    cases p with
    | none =>
      dsimp only [Option.elim] at hp
      subst hp
      change (A ∘ xs) ∈ G.keyRel ↔ xs ∈ G.keyRel
      rw [G.keyRel_def]
      exact AffineEquiv.map_keyRel_iff A xs
    | some i =>
      dsimp only [Option.elim] at hp
      subst hp
      change (A ∘ xs) ∈ G.primRel i ↔ xs ∈ G.primRel i
      exact hprim i xs

/-- The image of a relation `R ⊆ X^n` under a permutation `α : Perm X` (Section 2.6). -/
@[expose] def relImage {X : Type*} {n : ℕ} (α : Equiv.Perm X) (R : Set (Fin n → X)) :
    Set (Fin n → X) :=
  (fun xs ↦ α ∘ xs) '' R

/-- Pointwise characterization of `relImage`. -/
@[simp]
theorem mem_relImage_iff {X : Type*} {n : ℕ} (α : Equiv.Perm X) (R : Set (Fin n → X))
    (ys : Fin n → X) :
    ys ∈ relImage α R ↔ (α.symm ∘ ys) ∈ R := by
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    have heq : α.symm ∘ (α ∘ xs) = xs := by ext i; simp
    rwa [heq]
  · intro h
    exact ⟨α.symm ∘ ys, h, by ext i; simp⟩

/-- A subgroup `H ≤ Perm X` preserves `R ⊆ X^n` iff `α(R) = R` for all `α ∈ H` (Section 2.6). -/
@[expose] def Preserves {X : Type*} (H : Subgroup (Equiv.Perm X)) {n : ℕ}
    (R : Set (Fin n → X)) : Prop :=
  ∀ α ∈ H, relImage α R = R

/-- Equivalent pointwise formulation of `Preserves H R`. -/
theorem preserves_iff {X : Type*} (H : Subgroup (Equiv.Perm X)) {n : ℕ} (R : Set (Fin n → X)) :
    Preserves H R ↔ ∀ α ∈ H, ∀ xs : Fin n → X, (α ∘ xs) ∈ R ↔ xs ∈ R :=
  forall₂_congr fun α _ ↦ image_comp_equiv_eq_self_iff α R

/-- Every concept `R ∈ ConcN L M n` is preserved by the automorphism subgroup of `M`. -/
theorem autSubgroup_preserves_of_mem_concN {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} (hR : R ∈ ConcN L M n) :
    ∀ α : M ≃[L] M, relImage (α.toEquiv : Equiv.Perm M) R = R :=
  aut_invariant_of_mem_concN hR

/-- Every concept `R ∈ geomConcN G n` is preserved by `AffAut G`. -/
theorem preserves_affAut_of_mem_geomConcN {k : BaseKind} {L : Language.{u, v}} {φ : k.lang →ᴸ L}
    {d : ℕ} {F : Type w} [L.Structure F] (G : CoordGeometry k φ d F) {n : ℕ}
    {R : Set (Fin n → Fin d → F)} (hR : R ∈ geomConcN G n) :
    Preserves (AffAut G) R := by
  let _ := G.geomStruct
  intro π hπ
  have hEq : (fun xs : Fin n → Fin d → F ↦ (π : Equiv.Perm (Fin d → F)) ∘ xs) =
      fun xs ↦ (AffAut.toAut hπ) ∘ xs := by
    ext xs i j
    exact (congrFun (AffAut.toAut_apply hπ (xs i)) j).symm
  change (fun xs ↦ π ∘ xs) '' R = R
  rw [hEq]
  exact aut_invariant_of_mem_concN hR (AffAut.toAut hπ)

end ConceptsAndSymmetries

end Papers.arxiv_2607_29366
