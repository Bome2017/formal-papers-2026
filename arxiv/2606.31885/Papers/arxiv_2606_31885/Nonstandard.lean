module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoàv Montacute, "Halo Semantics for Modal
   Logic", arXiv:2606.31885, https://arxiv.org/abs/2606.31885, DOI:
   https://doi.org/10.4204/EPTCS.447.35. Original paper copyright (c) 2026 Yoàv Montacute,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.GoodUltrafilter
public import PaperLib.ModelTheory.Saturation.InternalSet
public import PaperLib.ModelTheory.Saturation.NonstandardExtension
public import PaperLib.ModelTheory.Saturation.TopologicalMonad
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Nonstandard Framework, Halos, and Topological Characterizations

This module formalizes Section 2 of Yoàv Montacute, *Halo Semantics for Modal Logic*
(`arXiv:2606.31885`), under standard Lean axioms.

## Main declarations

* `subsetLanguage`: first-order language over `X` with a constant symbol for every point `x : X`
  and a unary predicate symbol for every subset `A : Set X`, equipping `X` with its standard
  structure `instStructureSubsetLanguageSelf`.
* `NonstandardExtension`: an axiomatic polysaturated nonstandard extension of `X` packaging the
  nonstandard universe `StarX`, an elementary `(subsetLanguage X)`-embedding `elemEmb` (encoding
  the Extension Principle `NSA1` and the full first-order Transfer Principle `NSA2`), internal
  sets `IsInternal` (and external sets `NonstandardExtension.IsExternal`) closed under Boolean
  operations, and the Polysaturation Principle `NSA3` for arbitrary families of internal subsets
  indexed via injections into `Set (Set X) × Set X`.
* `ofGoodUltrafilter`, `nonempty_nonstandardExtension`, `canonicalExtension`: concrete
  instantiation of `NonstandardExtension X` on `Filter.Germ U.toFilter X` from Kunen's countably
  incomplete good ultrafilters (`Ultrafilter.exists_isCountablyIncomplete_isGood`), aligning
  `star` definitionally with `Ultrafilter.starSet`, `IsInternal` with
  `Ultrafilter.IsInternalSubset`, and `halo` with `Ultrafilter.monadSet`.
* `NonstandardExtension.halo` and `NonstandardExtension.beacon`: the halo $\mu(x)$ of a point
  $x \in X$ and the beacon $\mathrm{bcn}(B)$ of a subset $B \subseteq {}^*X$.
* Nonstandard characterizations of closure, closed sets, open sets, limit points (`derivedSet`),
  isolated points, $T_1$ spaces, and Hausdorff ($T_2$) spaces.

## Source correspondence

- `main.tex` (Section 2.1, `\label{def:nsmodel}`):
  `subsetLanguage`, `instStructureSubsetLanguageSelf`, `NonstandardExtension`,
  `NonstandardExtension.std`, `NonstandardExtension.star`, `NonstandardExtension.IsExternal`,
  `NonstandardExtension.isExternal_range_std`, `ofGoodUltrafilter`,
  `ofGoodUltrafilter_star_eq_starSet`, `ofGoodUltrafilter_isInternal_eq`,
  `ofGoodUltrafilter_halo_eq_monadSet`, `nonempty_nonstandardExtension`, `canonicalExtension`.
- `main.tex` (Section 2.1, `\label{lem:star}`):
  `NonstandardExtension.star_inter`, `NonstandardExtension.star_union`,
  `NonstandardExtension.star_compl`, `NonstandardExtension.star_sdiff`,
  `NonstandardExtension.star_mono`, `NonstandardExtension.star_empty`,
  `NonstandardExtension.star_univ`, `NonstandardExtension.star_singleton`,
  `NonstandardExtension.std_mem_star_iff`, `NonstandardExtension.star_finset`,
  `NonstandardExtension.star_witness`.
- `main.tex` (Section 2.2, `\label{def:halo}`,
  `\label{lem:halorefl}`, `\label{lem:halomono}`, `\label{def:st}`):
  `NonstandardExtension.halo`, `NonstandardExtension.std_mem_halo`,
  `NonstandardExtension.halo_mono`, `NonstandardExtension.beacon`.
- `main.tex` (Section 2.2, `\label{prop:nschar}`):
  `NonstandardExtension.mem_closure_iff_halo_inter_star_nonempty`,
  `NonstandardExtension.closure_eq_beacon_star`, `NonstandardExtension.isClosed_iff_eq_beacon_star`,
  `NonstandardExtension.isOpen_iff_forall_halo_subset_star`,
  `NonstandardExtension.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty`,
  `NonstandardExtension.isolated_in_iff_halo_inter_star_eq`,
  `NonstandardExtension.nhdsWithin_eq_pure_iff_halo_inter_star_eq`,
  `NonstandardExtension.t1Space_iff_forall_halo_inter_range_std_eq`,
  `NonstandardExtension.t2Space_iff_pairwise_halo_disjoint`,
  `NonstandardExtension.t2Space_iff_forall_ne_halo_inter_eq_empty`.
-/

public section

open Cardinal Filter FirstOrder FirstOrder.Language Set Topology

namespace Papers.arxiv_2606_31885

universe u

section LanguageAndAxioms

/-- First-order language over `X` equipped with a constant symbol for every standard point `x : X`
and a unary predicate symbol for every standard subset `A : Set X`. -/
abbrev subsetLanguage (X : Type u) : Language.{u, u} where
  Functions
    | 0 => X
    | _ + 1 => PEmpty
  Relations
    | 1 => Set X
    | 0 => PEmpty
    | _ + 2 => PEmpty

/-- Canonical `(subsetLanguage X)`-structure on `X` interpreting each point symbol `x : X` as `x`
and each unary subset predicate `A : Set X` as standard membership `(· ∈ A)`. -/
instance instStructureSubsetLanguageSelf (X : Type u) :
    (subsetLanguage X).Structure X where
  funMap {n} f _ :=
    match n, f with
    | 0, x => x
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r v :=
    match n, r with
    | 1, A => v 0 ∈ A
    | 0, r => PEmpty.elim r
    | _ + 2, r => PEmpty.elim r

private lemma subsetLanguage_funMap_self {X : Type u} (x : X) (v : Fin 0 → X) :
    Structure.funMap (L := subsetLanguage X) (M := X) (n := 0) x v = x :=
  rfl

private lemma subsetLanguage_relMap_self {X : Type u} (A : Set X) (v : Fin 1 → X) :
    Structure.RelMap (L := subsetLanguage X) (M := X) (n := 1) A v ↔ v 0 ∈ A :=
  Iff.rfl

/-- An axiomatic polysaturated nonstandard extension of a type `X`, packaging:
- the nonstandard extension universe `StarX` with a `(subsetLanguage X)`-structure;
- an elementary embedding `elemEmb : X ↪ₑ[subsetLanguage X] StarX` encoding the Extension
  Principle (`NSA1`) and the first-order Transfer Principle (`NSA2`);
- the predicate `IsInternal` of internal subsets of `StarX`, containing all standard extensions
  and closed under Boolean operations; and
- the Polysaturation Principle (`NSA3`) asserting that every family of internal subsets indexed via
  an injection into `Set (Set X) × Set X` with the finite intersection property has nonempty
  intersection. -/
structure NonstandardExtension (X : Type u) where
  /-- The nonstandard extension universe ${}^*X$. -/
  StarX : Type u
  /-- Interpretation of point constants and subset predicates on ${}^*X$. -/
  [instStruc : (subsetLanguage X).Structure StarX]
  /-- Elementary embedding `X ↪ₑ[subsetLanguage X] StarX` encoding Extension (`NSA1`) and
  first-order Transfer (`NSA2`). -/
  elemEmb : X ↪ₑ[subsetLanguage X] StarX
  /-- Predicate distinguishing internal subsets of ${}^*X$ from external ones. -/
  IsInternal : Set StarX → Prop
  /-- Nonstandard extensions ${}^*A$ of standard subsets $A \subseteq X$ are internal. -/
  isInternal_star_raw (A : Set X) :
    IsInternal {y : StarX | Structure.RelMap (L := subsetLanguage X) (M := StarX) (n := 1) A ![y]}
  /-- Complements of internal subsets are internal. -/
  isInternal_compl {B : Set StarX} : IsInternal B → IsInternal Bᶜ
  /-- Binary intersections of internal subsets are internal. -/
  isInternal_inter {B C : Set StarX} : IsInternal B → IsInternal C → IsInternal (B ∩ C)
  /-- Polysaturation (`NSA3`) for families of internal subsets of cardinality at most
  $|V_2(X) \times V_1(X)|$ with the finite intersection property. -/
  saturation {ι : Type u} (e : ι → Set (Set X) × Set X) (he : Function.Injective e)
    (B : ι → Set StarX) (hInt : ∀ i, IsInternal (B i))
    (hfip : ∀ F : Finset ι, (⋂ i ∈ F, B i).Nonempty) :
    (⋂ i, B i).Nonempty

end LanguageAndAxioms

namespace NonstandardExtension

/-- Scoped `(subsetLanguage X)`-structure instance on `E.StarX`. -/
scoped instance instStructureStarX {X : Type u} (E : NonstandardExtension X) :
    (subsetLanguage X).Structure E.StarX :=
  E.instStruc

section TransferAndInternal

variable {X : Type u} (E : NonstandardExtension X)

/-- The canonical embedding $\mathrm{std} : X \to {}^*X$ of standard points into ${}^*X$. -/
@[expose] def std (x : X) : E.StarX :=
  E.elemEmb x

/-- Definitional expansion of `NonstandardExtension.std`. -/
lemma std_def (x : X) : E.std x = E.elemEmb x :=
  rfl

/-- The star map sending each subset $A \subseteq X$ to its nonstandard extension
${}^*A \subseteq {}^*X$. -/
@[expose] def star (A : Set X) : Set E.StarX :=
  {y : E.StarX | Structure.RelMap (L := subsetLanguage X) (M := E.StarX) (n := 1) A ![y]}

/-- Definitional expansion of `NonstandardExtension.star`. -/
lemma star_def (A : Set X) :
    E.star A =
      {y : E.StarX | Structure.RelMap (L := subsetLanguage X) (M := E.StarX) (n := 1) A ![y]} :=
  rfl

/-- Injectivity of the standard embedding `E.std` (Extension Principle `NSA1`). -/
theorem std_injective : Function.Injective E.std :=
  E.elemEmb.injective

/-- Injectivity of `E.std` stated as an equivalence. -/
@[simp]
theorem std_inj {x y : X} : E.std x = E.std y ↔ x = y :=
  E.std_injective.eq_iff

/-- Nonstandard extensions of standard subsets are internal. -/
theorem isInternal_star (A : Set X) : E.IsInternal (E.star A) :=
  E.isInternal_star_raw A

/-- Binary unions of internal subsets are internal. -/
theorem isInternal_union {B C : Set E.StarX} (hB : E.IsInternal B) (hC : E.IsInternal C) :
    E.IsInternal (B ∪ C) := by
  have hEq : B ∪ C = (Bᶜ ∩ Cᶜ)ᶜ := by ext; simp
  rw [hEq]
  exact E.isInternal_compl (E.isInternal_inter (E.isInternal_compl hB) (E.isInternal_compl hC))

/-- Set differences of internal subsets are internal. -/
theorem isInternal_sdiff {B C : Set E.StarX} (hB : E.IsInternal B) (hC : E.IsInternal C) :
    E.IsInternal (B \ C) := by
  rw [Set.sdiff_eq]
  exact E.isInternal_inter hB (E.isInternal_compl hC)

/-- Helper unary predicate formula $A(t)$ in `subsetLanguage X`. -/
private def memPredFormula {α : Type*} {n : ℕ} (A : Set X)
    (t : (subsetLanguage X).Term (α ⊕ Fin n)) :
    (subsetLanguage X).BoundedFormula α n :=
  BoundedFormula.rel (L := subsetLanguage X) (A : (subsetLanguage X).Relations 1) ![t]

private lemma realize_memPredFormula_self {α : Type*} {n : ℕ} (A : Set X)
    (t : (subsetLanguage X).Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    (memPredFormula A t).Realize v xs ↔ t.realize (Sum.elim v xs) ∈ A :=
  Iff.rfl

private lemma realize_memPredFormula_star {α : Type*} {n : ℕ} (A : Set X)
    (t : (subsetLanguage X).Term (α ⊕ Fin n)) (v : α → E.StarX) (xs : Fin n → E.StarX) :
    (memPredFormula A t).Realize v xs ↔ t.realize (Sum.elim v xs) ∈ E.star A := by
  change Structure.RelMap (L := subsetLanguage X) (M := E.StarX) (n := 1) A
      (fun i : Fin 1 ↦ (![t] i).realize (Sum.elim v xs)) ↔
    Structure.RelMap (L := subsetLanguage X) (M := E.StarX) (n := 1) A
      ![t.realize (Sum.elim v xs)]
  have h : (fun i : Fin 1 ↦ (![t] i).realize (Sum.elim v xs)) = ![t.realize (Sum.elim v xs)] := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  rw [h]

private lemma realize_all₁ {M : Type u} [(subsetLanguage X).Structure M] {α : Type*}
    (ψ : (subsetLanguage X).BoundedFormula α 1) (v : α → M) (xs : Fin 0 → M) :
    ψ.all.Realize v xs ↔ ∀ y : M, ψ.Realize v ![y] := by
  simp only [BoundedFormula.realize_all]
  refine forall_congr' fun y ↦ ?_
  have h : Fin.snoc xs y = ![y] := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  rw [h]

private lemma realize_ex₂ {M : Type u} [(subsetLanguage X).Structure M] {α : Type*}
    (ψ : (subsetLanguage X).BoundedFormula α 2) (v : α → M) (y : M) :
    ψ.ex.Realize v ![y] ↔ ∃ z : M, ψ.Realize v ![y, z] := by
  simp only [BoundedFormula.realize_ex]
  refine exists_congr fun z ↦ ?_
  have h : Fin.snoc ![y] z = ![y, z] := by
    ext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    rw [Fin.eq_zero j]
    rfl
  rw [h]

/-- Extension and Transfer for point membership: $\mathrm{std}(x) \in {}^*A \iff x \in A$. -/
@[simp]
theorem std_mem_star_iff (x : X) (A : Set X) : E.std x ∈ E.star A ↔ x ∈ A := by
  have hmap := E.elemEmb.map_rel (n := 1) A ![x]
  have hfun : E.elemEmb ∘ ![x] = ![E.std x] := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  rw [hfun] at hmap
  exact hmap.trans (subsetLanguage_relMap_self A ![x])

private lemma transfer_all₁ (ψ : (subsetLanguage X).BoundedFormula Empty 1)
    (hX : ∀ x : X, ψ.Realize default ![x]) (y : E.StarX) :
    ψ.Realize default ![y] := by
  have hSent : X ⊨ ψ.all := by
    rw [Sentence.Realize, Formula.Realize, realize_all₁]
    exact hX
  have hStar : E.StarX ⊨ ψ.all := (E.elemEmb.map_sentence ψ.all).mp hSent
  rw [Sentence.Realize, Formula.Realize, realize_all₁] at hStar
  exact hStar y

/-- Transfer for binary intersections: ${}^*(A \cap B) = {}^*A \cap {}^*B$. -/
theorem star_inter (A B : Set X) : E.star (A ∩ B) = E.star A ∩ E.star B := by
  let x0 : (subsetLanguage X).Term (Empty ⊕ Fin 1) := .var (.inr 0)
  ext y
  have hy := E.transfer_all₁
    ((memPredFormula (A ∩ B) x0).iff (memPredFormula A x0 ⊓ memPredFormula B x0))
    (fun x ↦ by simp [x0, realize_memPredFormula_self]) y
  simpa [x0, realize_memPredFormula_star] using hy

/-- Transfer for binary unions: ${}^*(A \cup B) = {}^*A \cup {}^*B$. -/
theorem star_union (A B : Set X) : E.star (A ∪ B) = E.star A ∪ E.star B := by
  let x0 : (subsetLanguage X).Term (Empty ⊕ Fin 1) := .var (.inr 0)
  ext y
  have hy := E.transfer_all₁
    ((memPredFormula (A ∪ B) x0).iff (memPredFormula A x0 ⊔ memPredFormula B x0))
    (fun x ↦ by simp [x0, realize_memPredFormula_self]) y
  simpa [x0, realize_memPredFormula_star] using hy

/-- Transfer for complements: ${}^*(A^c) = ({}^*A)^c$. -/
theorem star_compl (A : Set X) : E.star Aᶜ = (E.star A)ᶜ := by
  let x0 : (subsetLanguage X).Term (Empty ⊕ Fin 1) := .var (.inr 0)
  ext y
  have hy := E.transfer_all₁
    ((memPredFormula Aᶜ x0).iff (memPredFormula A x0).not)
    (fun x ↦ by simp [x0, realize_memPredFormula_self]) y
  simpa [x0, realize_memPredFormula_star] using hy

/-- Transfer for the empty set: ${}^*\emptyset = \emptyset$. -/
@[simp]
theorem star_empty : E.star (∅ : Set X) = ∅ := by
  let x0 : (subsetLanguage X).Term (Empty ⊕ Fin 1) := .var (.inr 0)
  ext y
  have hy := E.transfer_all₁ (memPredFormula (∅ : Set X) x0).not
    (fun x ↦ by simp [x0, realize_memPredFormula_self]) y
  simpa [x0, realize_memPredFormula_star] using hy

/-- Transfer for the whole space: ${}^*X = \mathrm{univ}$. -/
@[simp]
theorem star_univ : E.star (Set.univ : Set X) = Set.univ := by
  rw [← Set.compl_empty, E.star_compl, E.star_empty, Set.compl_empty]

/-- The empty subset of ${}^*X$ is internal. -/
theorem isInternal_empty : E.IsInternal (∅ : Set E.StarX) := by
  rw [← E.star_empty]
  exact E.isInternal_star ∅

/-- The universal subset of ${}^*X$ is internal. -/
theorem isInternal_univ : E.IsInternal (Set.univ : Set E.StarX) := by
  rw [← E.star_univ]
  exact E.isInternal_star Set.univ

/-- Transfer and Extension for singletons: ${}^*\{x\} = \{\mathrm{std}(x)\}$. -/
@[simp]
theorem star_singleton (x : X) : E.star {x} = {E.std x} := by
  let x0 : (subsetLanguage X).Term (Unit ⊕ Fin 1) := .var (.inr 0)
  let c : (subsetLanguage X).Term (Unit ⊕ Fin 1) := .var (.inl ())
  let φ : (subsetLanguage X).Formula Unit :=
    BoundedFormula.all ((memPredFormula ({x} : Set X) x0).iff (x0.bdEqual c))
  have hX : φ.Realize (fun _ ↦ x) := by
    rw [Formula.Realize, realize_all₁]
    intro z
    simp [x0, c, realize_memPredFormula_self]
  have hStar : φ.Realize (E.elemEmb ∘ fun _ ↦ x) := (E.elemEmb.map_formula φ (fun _ ↦ x)).mpr hX
  rw [Formula.Realize, realize_all₁] at hStar
  ext y
  simpa [x0, c, realize_memPredFormula_star, ← E.std_def] using hStar y

/-- Removing a standard singleton from an internal subset yields an internal subset. -/
theorem isInternal_sdiff_std_singleton {B : Set E.StarX} (hB : E.IsInternal B) (x : X) :
    E.IsInternal (B \ {E.std x}) := by
  rw [← E.star_singleton x]
  exact E.isInternal_sdiff hB (E.isInternal_star {x})

/-- First-order Transfer of bounded punctured witness existence
$\forall x \in P,\, (x \in U \to \exists z \in U,\, z \in A \land z \neq x)$ to ${}^*X$. -/
theorem star_witness (P U A : Set X)
    (h : ∀ x ∈ P, x ∈ U → (U ∩ (A \ {x})).Nonempty) :
    ∀ y ∈ E.star P, y ∈ E.star U → (E.star U ∩ (E.star A \ {y})).Nonempty := by
  let yVar : (subsetLanguage X).Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let zVar : (subsetLanguage X).Term (Empty ⊕ Fin 2) := .var (.inr 1)
  let yVar1 : (subsetLanguage X).Term (Empty ⊕ Fin 1) := .var (.inr 0)
  let inner : (subsetLanguage X).BoundedFormula Empty 2 :=
    memPredFormula U zVar ⊓ (memPredFormula A zVar ⊓ (zVar.bdEqual yVar).not)
  let σ : (subsetLanguage X).Sentence :=
    BoundedFormula.all ((memPredFormula P yVar1 ⊓ memPredFormula U yVar1).imp inner.ex)
  have hX : X ⊨ σ := by
    rw [Sentence.Realize, Formula.Realize, realize_all₁]
    intro x
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_ex₂,
      inner, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_memPredFormula_self, yVar1, yVar, zVar, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, and_imp]
    intro hxP hxU
    obtain ⟨z, hzU, hzA, hzx⟩ := h x hxP hxU
    exact ⟨z, hzU, hzA, hzx⟩
  have hStar : E.StarX ⊨ σ := (E.elemEmb.map_sentence σ).mp hX
  rw [Sentence.Realize, Formula.Realize, realize_all₁] at hStar
  intro y hyP hyU
  have hy := hStar y
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_ex₂,
    inner, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_memPredFormula_star, yVar1, yVar, zVar, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, and_imp] at hy
  obtain ⟨z, hzU, hzA, hzy⟩ := hy hyP hyU
  exact ⟨z, hzU, hzA, hzy⟩

/-- The star map commutes with set difference. -/
theorem star_sdiff (A B : Set X) : E.star (A \ B) = E.star A \ E.star B := by
  rw [Set.sdiff_eq, E.star_inter, E.star_compl, ← Set.sdiff_eq]

/-- The star map commutes with relative complement in `Set.univ`. -/
theorem star_sdiff_univ (A : Set X) : E.star (Set.univ \ A) = Set.univ \ E.star A := by
  rw [E.star_sdiff, E.star_univ]

/-- Monotonicity of the star map. -/
theorem star_mono {A B : Set X} (h : A ⊆ B) : E.star A ⊆ E.star B := by
  have hAB : A ∩ B = A := Set.inter_eq_left.mpr h
  calc
    E.star A = E.star (A ∩ B) := by rw [hAB]
    _ = E.star A ∩ E.star B := E.star_inter A B
    _ ⊆ E.star B := Set.inter_subset_right

/-- Every standard point belongs to ${}^*X$. -/
theorem range_std_subset_star_univ : Set.range E.std ⊆ E.star Set.univ := by
  rw [E.star_univ]
  exact Set.subset_univ _

/-- The standard image of `A` is contained in ${}^*A$. -/
theorem std_image_subset_star (A : Set X) : E.std '' A ⊆ E.star A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (E.std_mem_star_iff x A).mpr hx

/-- The standard points in ${}^*A$ are precisely `E.std '' A`. -/
theorem star_inter_range_std (A : Set X) : E.star A ∩ Set.range E.std = E.std '' A := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨hz, x, rfl⟩
    exact ⟨x, (E.std_mem_star_iff x A).mp hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(E.std_mem_star_iff x A).mpr hx, x, rfl⟩

/-- Nonstandard elements of ${}^*A$ coincide with elements of ${}^*A$ outside `E.std '' A`. -/
theorem star_sdiff_range_std_eq (A : Set X) :
    E.star A \ Set.range E.std = E.star A \ (E.std '' A) := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨hz, hnot⟩
    exact ⟨hz, fun ⟨x, _, hxz⟩ ↦ hnot ⟨x, hxz⟩⟩
  · rintro ⟨hz, hnot⟩
    refine ⟨hz, ?_⟩
    rintro ⟨x, rfl⟩
    exact hnot ⟨x, (E.std_mem_star_iff x A).mp hz, rfl⟩

/-- Finite sets are fixed up to `E.std` by the star map. -/
theorem star_finset (F : Finset X) : E.star (F : Set X) = E.std '' (F : Set X) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F _ ih =>
    rw [Finset.coe_insert, Set.insert_eq, E.star_union, E.star_singleton, ih,
      ← Set.insert_eq, ← Set.image_insert_eq, Set.insert_eq]

/-- Removing the standard image of any finite set from an internal set leaves an internal set. -/
theorem isInternal_sdiff_std_finset {B : Set E.StarX} (hB : E.IsInternal B) (F : Finset X) :
    E.IsInternal (B \ (E.std '' (F : Set X))) := by
  rw [← E.star_finset F]
  exact E.isInternal_sdiff hB (E.isInternal_star (F : Set X))

/-- Every set of the form ${}^*A \setminus \mathrm{std}[F]$ for $F$ finite is internal. -/
theorem isInternal_star_sdiff_std_finset (A : Set X) (F : Finset X) :
    E.IsInternal (E.star A \ (E.std '' (F : Set X))) :=
  E.isInternal_sdiff_std_finset (E.isInternal_star A) F

/-- Specialized saturation helper for families of internal difference sets indexed via
`Set X × Finset X`. -/
theorem saturation_star_sdiff {ι : Type u} (e : ι → Set X × Finset X) (he : Function.Injective e)
    (A : ι → Set X) (G : ι → Finset X)
    (hfip : ∀ F : Finset ι,
      (⋂ i ∈ F, (E.star (A i) \ (E.std '' (G i : Set X)))).Nonempty) :
    (⋂ i, (E.star (A i) \ (E.std '' (G i : Set X)))).Nonempty := by
  refine E.saturation (fun i ↦ ({(e i).1}, ((e i).2 : Set X))) ?_
    (fun i ↦ E.star (A i) \ (E.std '' (G i : Set X)))
    (fun i ↦ E.isInternal_star_sdiff_std_finset (A i) (G i)) hfip
  intro i j hij
  have h1 : (e i).1 = (e j).1 := Set.singleton_injective (Prod.mk.inj hij).1
  have h2 : (e i).2 = (e j).2 := Finset.coe_injective (Prod.mk.inj hij).2
  exact he (Prod.ext h1 h2)

/-- A subset of ${}^*X$ is external if it is not internal. -/
@[expose] def IsExternal (B : Set E.StarX) : Prop :=
  ¬ E.IsInternal B

/-- Definitional expansion of `IsExternal`. -/
lemma isExternal_def (B : Set E.StarX) : E.IsExternal B = ¬ E.IsInternal B := rfl

/-- Unfolding characterization of `IsExternal`. -/
@[simp, grind =]
theorem isExternal_iff {B : Set E.StarX} : E.IsExternal B ↔ ¬ E.IsInternal B := Iff.rfl

/-- For any infinite space `X`, the embedded standard universe `Set.range E.std` inside ${}^*X$ is
an external set. -/
theorem isExternal_range_std [Infinite X] : E.IsExternal (Set.range E.std) := by
  rw [isExternal_iff]
  intro hInt
  have hfip : ∀ F : Finset X, (⋂ x ∈ F, (Set.range E.std \ {E.std x})).Nonempty := by
    intro F
    obtain ⟨w, hw⟩ := ((Set.infinite_univ (α := X)).sdiff (Finset.finite_toSet F)).nonempty
    refine ⟨E.std w, Set.mem_iInter₂.mpr fun x hxF ↦ ⟨⟨w, rfl⟩, ?_⟩⟩
    rw [Set.mem_singleton_iff, E.std_inj]
    exact fun hwx ↦ hw.2 (hwx ▸ hxF)
  obtain ⟨y, hy⟩ := E.saturation (fun x : X ↦ (∅, {x}))
    (fun x₁ x₂ h ↦ Set.singleton_injective (Prod.mk.inj h).2)
    (fun x : X ↦ Set.range E.std \ {E.std x})
    (fun x ↦ E.isInternal_sdiff_std_singleton hInt x) hfip
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hy0 := Set.mem_iInter.mp hy x₀
  obtain ⟨z, rfl⟩ := hy0.1
  exact (Set.mem_iInter.mp hy z).2 rfl

end TransferAndInternal

end NonstandardExtension

section GoodUltrafilterInstantiation

/-- Canonical `(subsetLanguage X)`-structure on `Filter.Germ U.toFilter X` interpreting constants
via `Filter.Germ.const` and unary subset predicates via `Ultrafilter.starSet`. -/
instance instStructureSubsetLanguageGerm {I : Type u} (U : Ultrafilter I) (X : Type u) :
    (subsetLanguage X).Structure (Filter.Germ U.toFilter X) where
  funMap {n} f _ :=
    match n, f with
    | 0, x => (x : Filter.Germ U.toFilter X)
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r v :=
    match n, r with
    | 1, A => v 0 ∈ U.starSet A
    | 0, r => PEmpty.elim r
    | _ + 2, r => PEmpty.elim r

/-- First-order `(subsetLanguage X)`-isomorphism identifying `Ultrapower U X` with
`Filter.Germ U.toFilter X`. -/
noncomputable def ultrapowerGermSubsetEquiv {I : Type u} (U : Ultrafilter I) (X : Type u) :
    Ultrapower U X ≃[subsetLanguage X] Filter.Germ U.toFilter X where
  toEquiv := Ultrapower.germEquiv X U
  map_fun' {n} f x := by
    cases n with
    | zero =>
      refine Quotient.induction_on_pi x fun g ↦ ?_
      exact (congrArg (Ultrapower.germEquiv X U)
        (FirstOrder.Language.funMap_quotient_mk'
          (U.toFilter.productSetoid fun _ ↦ X) f g)).trans
        (Ultrapower.germEquiv_const U f)
    | succ m => exact PEmpty.elim f
  map_rel' {n} r x := by
    cases n with
    | zero => exact PEmpty.elim r
    | succ m =>
      cases m with
      | zero =>
        refine Quotient.induction_on_pi x fun g ↦ ?_
        have hrel :
            Structure.RelMap (L := subsetLanguage X)
                (M := Filter.Germ U.toFilter X) (n := 1) r
                ((Ultrapower.germEquiv X U).toFun ∘ fun k : Fin 1 ↦ (g k : Ultrapower U X)) ↔
              Ultrapower.germEquiv X U (g 0 : Ultrapower U X) ∈ U.starSet r := Iff.rfl
        have hmem :
            Ultrapower.germEquiv X U (g 0 : Ultrapower U X) ∈ U.starSet r ↔
              ∀ᶠ i in U.toFilter, g 0 i ∈ (r : Set X) := by
          rw [Ultrapower.germEquiv_coe, U.coe_mem_starSet]
        exact hrel.trans <| hmem.trans <|
          (FirstOrder.Language.relMap_quotient_mk'
            (U.toFilter.productSetoid fun _ ↦ X) r g).symm
      | succ k => exact PEmpty.elim r

/-- Elementary embedding `X ↪ₑ[subsetLanguage X] Filter.Germ U.toFilter X` induced by Łoś's theorem
along any ultrafilter `U`. -/
noncomputable def germSubsetElementaryEmbedding {I : Type u} (U : Ultrafilter I) (X : Type u) :
    X ↪ₑ[subsetLanguage X] Filter.Germ U.toFilter X :=
  (ultrapowerGermSubsetEquiv U X).toElementaryEmbedding.comp
    (Ultrapower.elementaryEmbedding (subsetLanguage X) X U)

/-- Concrete polysaturated `NonstandardExtension X` built on `Filter.Germ U.toFilter X` from any
countably incomplete `(Order.succ #(Set (Set X) × Set X × ULift ℕ))`-good ultrafilter `U`. -/
@[expose] noncomputable def ofGoodUltrafilter {X : Type u} {I : Type u} (U : Ultrafilter I)
    (hinc : U.toFilter.IsCountablyIncomplete)
    (hgood : U.IsGood (Order.succ #(Set (Set X) × Set X × ULift.{u} ℕ))) :
    NonstandardExtension X where
  StarX := Filter.Germ U.toFilter X
  elemEmb := germSubsetElementaryEmbedding U X
  IsInternal := Ultrafilter.IsInternalSubset U
  isInternal_star_raw A := ⟨(A : Ultrafilter.InternalSet U X),
    (Ultrafilter.InternalSet.toSet_const U A).symm⟩
  isInternal_compl := by
    rintro B ⟨A, rfl⟩
    refine ⟨A.map compl, ?_⟩
    ext x
    refine Filter.Germ.inductionOn₂ x A fun f S ↦ ?_
    change ¬ (∀ᶠ i in U.toFilter, f i ∈ S i) ↔ ∀ᶠ i in U.toFilter, f i ∈ (S i)ᶜ
    exact Ultrafilter.eventually_not.symm
  isInternal_inter := by
    rintro B C ⟨A₁, rfl⟩ ⟨A₂, rfl⟩
    refine ⟨A₁ ⊓ A₂, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Ultrafilter.InternalSet.mem_toSet_iff,
      Ultrafilter.internalMem_inf_iff]
  saturation {ι} e he B hInt hfip := by
    classical
    have hcard : #ι < Order.succ #(Set (Set X) × Set X × ULift.{u} ℕ) := by
      rw [Order.lt_succ_iff]
      exact Cardinal.mk_le_of_injective (f := fun i ↦ ((e i).1, (e i).2, ULift.up 0))
        fun i j h ↦ he (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    have hsat : Ultrafilter.IsDirectedSaturated U ι X :=
      (hgood.isKappaSaturated hinc X) ι hcard
    choose A hA using hInt
    have hIfip : Ultrafilter.HasInternalFIP U A := by
      intro F
      obtain ⟨x, hx⟩ := hfip F
      refine ⟨x, fun c hc ↦ ?_⟩
      have hxc : x ∈ B c := Set.mem_iInter₂.mp hx c hc
      rwa [hA c, Ultrafilter.InternalSet.mem_toSet_iff] at hxc
    obtain ⟨y, hy⟩ := hsat A hIfip
    refine ⟨y, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [hA i, Ultrafilter.InternalSet.mem_toSet_iff]
    exact hy i

/-- On `ofGoodUltrafilter`, `star` coincides definitionally with `Ultrafilter.starSet`. -/
theorem ofGoodUltrafilter_star_eq_starSet {X : Type u} {I : Type u} (U : Ultrafilter I)
    (hinc : U.toFilter.IsCountablyIncomplete)
    (hgood : U.IsGood (Order.succ #(Set (Set X) × Set X × ULift.{u} ℕ))) :
    (ofGoodUltrafilter U hinc hgood).star = U.starSet :=
  rfl

/-- On `ofGoodUltrafilter`, `IsInternal` coincides definitionally with
`Ultrafilter.IsInternalSubset`. -/
theorem ofGoodUltrafilter_isInternal_eq {X : Type u} {I : Type u} (U : Ultrafilter I)
    (hinc : U.toFilter.IsCountablyIncomplete)
    (hgood : U.IsGood (Order.succ #(Set (Set X) × Set X × ULift.{u} ℕ))) :
    (ofGoodUltrafilter U hinc hgood).IsInternal = Ultrafilter.IsInternalSubset U :=
  rfl

/-- Every type `X` admits a polysaturated nonstandard extension, constructed via Kunen's theorem on
the existence of countably incomplete good ultrafilters. -/
theorem nonempty_nonstandardExtension (X : Type u) :
    Nonempty (NonstandardExtension X) := by
  obtain ⟨I, U, hinc, hgood⟩ :=
    Ultrafilter.exists_isCountablyIncomplete_isGood
      (κ := Set (Set X) × Set X × ULift.{u} ℕ)
  exact ⟨ofGoodUltrafilter U hinc hgood⟩

/-- Canonical polysaturated nonstandard extension of a type `X`. -/
noncomputable def canonicalExtension (X : Type u) : NonstandardExtension X :=
  Classical.choice (nonempty_nonstandardExtension X)

end GoodUltrafilterInstantiation

namespace NonstandardExtension

section HaloAndBeacon

variable {X : Type u}

/-- The halo $\mu(x) = \bigcap_{U \in \mathcal{N}(x)} {}^*U$ of a point $x$ in a topological
space $X$. -/
@[expose] def halo [TopologicalSpace X] (E : NonstandardExtension X) (x : X) : Set E.StarX :=
  ⋂ (U : Set X) (_ : IsOpen U) (_ : x ∈ U), E.star U

/-- On `ofGoodUltrafilter`, `halo` coincides definitionally with `Ultrafilter.monadSet` from
`PaperLib.ModelTheory.Saturation.TopologicalMonad`. -/
theorem ofGoodUltrafilter_halo_eq_monadSet [TopologicalSpace X] {I : Type u} (U : Ultrafilter I)
    (hinc : U.toFilter.IsCountablyIncomplete)
    (hgood : U.IsGood (Order.succ #(Set (Set X) × Set X × ULift.{u} ℕ))) :
    (ofGoodUltrafilter (X := X) U hinc hgood).halo = U.monadSet :=
  rfl

/-- Membership characterization of `E.halo x`. -/
theorem mem_halo_iff [TopologicalSpace X] (E : NonstandardExtension X) {x : X} {y : E.StarX} :
    y ∈ E.halo x ↔ ∀ U : Set X, IsOpen U → x ∈ U → y ∈ E.star U := by
  simp [halo]

/-- The halo of `x` equals the intersection of ${}^*U$ over all neighborhoods
$U \in \mathcal{N}(x)$. -/
theorem halo_eq_iInter_nhds [TopologicalSpace X] (E : NonstandardExtension X) (x : X) :
    E.halo x = ⋂ U ∈ 𝓝 x, E.star U := by
  ext y
  rw [E.mem_halo_iff, Set.mem_iInter₂]
  constructor
  · intro hy U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    exact E.star_mono hVU (hy V hVopen hxV)
  · intro hy U hU hxU
    exact hy U (hU.mem_nhds hxU)

/-- Every standard point belongs to its own halo. -/
theorem std_mem_halo [TopologicalSpace X] (E : NonstandardExtension X) (x : X) :
    E.std x ∈ E.halo x := by
  rw [E.mem_halo_iff]
  intro U _ hxU
  exact (E.std_mem_star_iff x U).mpr hxU

/-- The halo of any point is nonempty. -/
theorem halo_nonempty [TopologicalSpace X] (E : NonstandardExtension X) (x : X) :
    (E.halo x).Nonempty :=
  ⟨E.std x, E.std_mem_halo x⟩

/-- Anti-monotonicity of halos with respect to inclusion of open-set families (`t₁ ≤ t₂` in
Mathlib means `t₁` is finer than `t₂`, i.e., every `t₂`-open set is `t₁`-open):
$\mu_{t_1}(x) \subseteq \mu_{t_2}(x)$. -/
theorem halo_mono {t₁ t₂ : TopologicalSpace X} (h : t₁ ≤ t₂)
    (E : NonstandardExtension X) (x : X) :
    @halo X t₁ E x ⊆ @halo X t₂ E x := by
  intro y hy
  rw [@NonstandardExtension.mem_halo_iff X t₁ E] at hy
  rw [@NonstandardExtension.mem_halo_iff X t₂ E]
  intro U hU₂ hxU
  exact hy U (h U hU₂) hxU

/-- The beacon $\mathrm{bcn}(B) = \{x \in X \mid \mu(x) \cap B \neq \emptyset\}$ of a subset
$B \subseteq {}^*X$. -/
@[expose] def beacon [TopologicalSpace X] (E : NonstandardExtension X) (B : Set E.StarX) : Set X :=
  {x : X | (E.halo x ∩ B).Nonempty}

/-- Membership characterization of `E.beacon B`. -/
@[simp]
theorem mem_beacon_iff [TopologicalSpace X] (E : NonstandardExtension X)
    {B : Set E.StarX} {x : X} :
    x ∈ E.beacon B ↔ (E.halo x ∩ B).Nonempty :=
  Iff.rfl

end HaloAndBeacon

section Characterizations

variable {X : Type u} [TopologicalSpace X] (E : NonstandardExtension X)

/-- Nonstandard characterization of closure: $x \in \mathrm{cl}(A)$ iff
$\mu(x) \cap {}^*A \neq \emptyset$. -/
theorem mem_closure_iff_halo_inter_star_nonempty (A : Set X) (x : X) :
    x ∈ closure A ↔ (E.halo x ∩ E.star A).Nonempty := by
  rw [mem_closure_iff]
  constructor
  · intro hcl
    let ι := {U : Set X // IsOpen U ∧ x ∈ U}
    have hfip : ∀ F : Finset ι,
        (⋂ U ∈ F, (E.star (U.1 ∩ A) \ (E.std '' ((∅ : Finset X) : Set X)))).Nonempty := by
      intro F
      let W : Set X := ⋂ U ∈ F, U.1
      have hWopen : IsOpen W := isOpen_biInter_finset fun U _ ↦ U.2.1
      have hxW : x ∈ W := Set.mem_iInter₂.mpr fun U _ ↦ U.2.2
      obtain ⟨y, hyW, hyA⟩ := hcl W hWopen hxW
      refine ⟨E.std y, Set.mem_iInter₂.mpr fun U hUF ↦ ?_⟩
      simp only [Finset.coe_empty, Set.image_empty, Set.sdiff_empty, E.std_mem_star_iff,
        Set.mem_inter_iff]
      exact ⟨Set.mem_iInter₂.mp hyW U hUF, hyA⟩
    obtain ⟨z, hz⟩ := E.saturation_star_sdiff (fun U : ι ↦ (U.1, ∅))
      (fun U V h ↦ Subtype.ext (Prod.mk.inj h).1)
      (fun U : ι ↦ U.1 ∩ A) (fun _ ↦ ∅) hfip
    refine ⟨z, ?_, ?_⟩
    · rw [E.mem_halo_iff]
      intro U hU hxU
      have hzU := Set.mem_iInter.mp hz ⟨U, hU, hxU⟩
      simp only [Finset.coe_empty, Set.image_empty, Set.sdiff_empty, E.star_inter,
        Set.mem_inter_iff] at hzU
      exact hzU.1
    · have hzX := Set.mem_iInter.mp hz ⟨Set.univ, isOpen_univ, Set.mem_univ x⟩
      simp only [Finset.coe_empty, Set.image_empty, Set.sdiff_empty, Set.univ_inter] at hzX
      exact hzX
  · rintro ⟨z, hzHalo, hzStar⟩ U hU hxU
    have hzU : z ∈ E.star U := (E.mem_halo_iff.mp hzHalo) U hU hxU
    have hNonempty : (E.star (U ∩ A)).Nonempty := by
      rw [E.star_inter]
      exact ⟨z, hzU, hzStar⟩
    by_contra hDisj
    rw [Set.not_nonempty_iff_eq_empty] at hDisj
    rw [hDisj, E.star_empty] at hNonempty
    exact Set.not_nonempty_empty hNonempty

/-- The closure of $A$ equals the beacon of ${}^*A$. -/
theorem closure_eq_beacon_star (A : Set X) : closure A = E.beacon (E.star A) := by
  ext x
  exact E.mem_closure_iff_halo_inter_star_nonempty A x

/-- A set $A$ is closed iff $A = \mathrm{bcn}({}^*A)$. -/
theorem isClosed_iff_eq_beacon_star (A : Set X) : IsClosed A ↔ A = E.beacon (E.star A) := by
  rw [← closure_eq_iff_isClosed, E.closure_eq_beacon_star, eq_comm]

/-- Nonstandard characterization of open sets: $A$ is open iff $\mu(x) \subseteq {}^*A$ for
every $x \in A$. -/
theorem isOpen_iff_forall_halo_subset_star (A : Set X) :
    IsOpen A ↔ ∀ x ∈ A, E.halo x ⊆ E.star A := by
  rw [← isClosed_compl_iff, E.isClosed_iff_eq_beacon_star, Set.ext_iff]
  constructor
  · intro h x hxA y hyHalo
    by_contra hyNotA
    have hxBcn : x ∈ E.beacon (E.star Aᶜ) := by
      rw [mem_beacon_iff, E.star_compl]
      exact ⟨y, hyHalo, hyNotA⟩
    have hxCompl : x ∈ Aᶜ := (h x).mpr hxBcn
    exact hxCompl hxA
  · intro h x
    simp only [Set.mem_compl_iff, mem_beacon_iff, E.star_compl]
    constructor
    · intro hxNotA
      exact ⟨E.std x, E.std_mem_halo x, by simpa using hxNotA⟩
    · rintro ⟨y, hyHalo, hyNotA⟩ hxA
      exact hyNotA (h x hxA hyHalo)

/-- Nonstandard characterization of limit points (`derivedSet`): $x \in d(A)$ iff
$\mu(x) \cap ({}^*A \setminus \{\mathrm{std}(x)\}) \neq \emptyset$. -/
theorem mem_derivedSet_iff_halo_inter_star_sdiff_nonempty (A : Set X) (x : X) :
    x ∈ derivedSet A ↔ (E.halo x ∩ (E.star A \ {E.std x})).Nonempty := by
  rw [mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro hacc
    let ι := {U : Set X // IsOpen U ∧ x ∈ U}
    have hfip : ∀ F : Finset ι,
        (⋂ U ∈ F,
          (E.star (U.1 ∩ (A \ {x})) \ (E.std '' ((∅ : Finset X) : Set X)))).Nonempty := by
      intro F
      let W : Set X := ⋂ U ∈ F, U.1
      have hWopen : IsOpen W := isOpen_biInter_finset fun U _ ↦ U.2.1
      have hxW : x ∈ W := Set.mem_iInter₂.mpr fun U _ ↦ U.2.2
      obtain ⟨y, ⟨hyW, hyA⟩, hyx⟩ := hacc W (hWopen.mem_nhds hxW)
      refine ⟨E.std y, Set.mem_iInter₂.mpr fun U hUF ↦ ?_⟩
      simp only [Finset.coe_empty, Set.image_empty, Set.sdiff_empty, E.std_mem_star_iff,
        Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨Set.mem_iInter₂.mp hyW U hUF, hyA, hyx⟩
    obtain ⟨z, hz⟩ := E.saturation_star_sdiff (fun U : ι ↦ (U.1, ∅))
      (fun U V h ↦ Subtype.ext (Prod.mk.inj h).1)
      (fun U : ι ↦ U.1 ∩ (A \ {x})) (fun _ ↦ ∅) hfip
    refine ⟨z, ?_, ?_⟩
    · rw [E.mem_halo_iff]
      intro U hU hxU
      have hzU := Set.mem_iInter.mp hz ⟨U, hU, hxU⟩
      simp only [Finset.coe_empty, Set.image_empty, Set.sdiff_empty, E.star_inter,
        Set.mem_inter_iff] at hzU
      exact hzU.1
    · have hzX := Set.mem_iInter.mp hz ⟨Set.univ, isOpen_univ, Set.mem_univ x⟩
      simp only [Finset.coe_empty, Set.image_empty, Set.sdiff_empty, Set.univ_inter,
        E.star_sdiff, E.star_singleton] at hzX
      exact hzX
  · rintro ⟨z, hzHalo, hzStarA, hzx⟩ U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    have hzV : z ∈ E.star V := (E.mem_halo_iff.mp hzHalo) V hVopen hxV
    have hNonempty : (E.star (V ∩ (A \ {x}))).Nonempty := by
      rw [E.star_inter, E.star_sdiff, E.star_singleton]
      exact ⟨z, hzV, hzStarA, hzx⟩
    by_contra hNoPt
    push Not at hNoPt
    have hEmpty : V ∩ (A \ {x}) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hyV hyA hyx
      exact hyx (hNoPt y ⟨hVU hyV, hyA⟩)
    rw [hEmpty, E.star_empty] at hNonempty
    exact Set.not_nonempty_empty hNonempty

/-- Nonstandard characterization of isolated points: $x \in A$ is isolated in $A$ iff
$\mu(x) \cap {}^*A = \{\mathrm{std}(x)\}$. -/
theorem isolated_in_iff_halo_inter_star_eq (A : Set X) {x : X} (hx : x ∈ A) :
    (∃ U : Set X, IsOpen U ∧ U ∩ A = {x}) ↔ E.halo x ∩ E.star A = {E.std x} := by
  have hxMem : E.std x ∈ E.halo x ∩ E.star A :=
    ⟨E.std_mem_halo x, (E.std_mem_star_iff x A).mpr hx⟩
  have hIso : (∃ U : Set X, IsOpen U ∧ U ∩ A = {x}) ↔ x ∉ derivedSet A := by
    rw [mem_derivedSet, accPt_iff_nhds]
    constructor
    · rintro ⟨U, hUopen, hUA⟩ hacc
      have hxU : x ∈ U := by
        have : x ∈ U ∩ A := by rw [hUA]; exact Set.mem_singleton x
        exact this.1
      obtain ⟨y, ⟨hyU, hyA⟩, hyx⟩ := hacc U (hUopen.mem_nhds hxU)
      have hyx' : y = x := Set.mem_singleton_iff.mp (hUA ▸ ⟨hyU, hyA⟩)
      exact hyx hyx'
    · intro hnot
      push Not at hnot
      obtain ⟨U, hU, hUA⟩ := hnot
      obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
      refine ⟨V, hVopen, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hyV, hyA⟩
        exact hUA y ⟨hVU hyV, hyA⟩
      · rintro rfl
        exact ⟨hxV, hx⟩
  rw [hIso, E.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty]
  constructor
  · intro hnot
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzHalo, hzStar⟩
      by_contra hzx
      exact hnot ⟨z, hzHalo, hzStar, hzx⟩
    · rintro rfl
      exact hxMem
  · rintro heq ⟨z, hzHalo, hzStar, hzx⟩
    have hzMem : z ∈ E.halo x ∩ E.star A := ⟨hzHalo, hzStar⟩
    rw [heq, Set.mem_singleton_iff] at hzMem
    exact hzx hzMem

/-- Filter-based characterization of isolated points: $\mathcal{N}_A(x) = \mathrm{pure}(x)$ iff
$\mu(x) \cap {}^*A = \{\mathrm{std}(x)\}$. -/
theorem nhdsWithin_eq_pure_iff_halo_inter_star_eq (A : Set X) {x : X} (hx : x ∈ A) :
    𝓝[A] x = pure x ↔ E.halo x ∩ E.star A = {E.std x} := by
  rw [← E.isolated_in_iff_halo_inter_star_eq A hx]
  constructor
  · intro hEq
    have hMem : {x} ∈ 𝓝[A] x := by
      rw [hEq]
      exact mem_pure.mpr rfl
    rw [mem_nhdsWithin] at hMem
    obtain ⟨U, hUopen, hxU, hUA⟩ := hMem
    refine ⟨U, hUopen, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ Set.mem_singleton_iff.mp (hUA hy), fun hyx ↦ hyx ▸ ⟨hxU, hx⟩⟩
  · rintro ⟨U, hUopen, hUA⟩
    refine le_antisymm ?_ (pure_le_nhdsWithin hx)
    intro S hS
    rw [mem_nhdsWithin]
    have hxU : x ∈ U := by
      have : x ∈ U ∩ A := by rw [hUA]; exact Set.mem_singleton x
      exact this.1
    refine ⟨U, hUopen, hxU, ?_⟩
    rw [hUA]
    exact Set.singleton_subset_iff.mpr (mem_pure.mp hS)

/-- Nonstandard characterization of $T_1$ spaces: $X$ is $T_1$ iff
$\mu(x) \cap \mathrm{range}(\mathrm{std}) = \{\mathrm{std}(x)\}$ for every $x \in X$. -/
theorem t1Space_iff_forall_halo_inter_range_std_eq :
    T1Space X ↔ ∀ x : X, E.halo x ∩ Set.range E.std = {E.std x} := by
  rw [t1Space_iff_exists_open]
  constructor
  · intro hT1 x
    ext z
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzHalo, y, rfl⟩
      by_contra hyx
      have hyx' : y ≠ x := fun h ↦ hyx (congrArg E.std h)
      obtain ⟨U, hUopen, hxU, hyU⟩ := @hT1 x y hyx'.symm
      have hyStar : E.std y ∈ E.star U := (E.mem_halo_iff.mp hzHalo) U hUopen hxU
      exact hyU ((E.std_mem_star_iff y U).mp hyStar)
    · rintro rfl
      exact ⟨E.std_mem_halo x, x, rfl⟩
  · intro h x y hxy
    have hnotMem : E.std y ∉ E.halo x ∩ Set.range E.std := by
      rw [h x, Set.mem_singleton_iff]
      exact E.std_injective.ne (Ne.symm hxy)
    have hnotHalo : E.std y ∉ E.halo x := fun hyHalo ↦ hnotMem ⟨hyHalo, y, rfl⟩
    rw [E.mem_halo_iff] at hnotHalo
    push Not at hnotHalo
    obtain ⟨U, hUopen, hxU, hyStar⟩ := hnotHalo
    exact ⟨U, hUopen, hxU, fun hyU ↦ hyStar ((E.std_mem_star_iff y U).mpr hyU)⟩

/-- Nonstandard characterization of Hausdorff ($T_2$) spaces via disjoint halos: $X$ is $T_2$ iff
$\mu(x)$ and $\mu(y)$ are disjoint for all distinct $x, y \in X$. -/
theorem t2Space_iff_pairwise_halo_disjoint :
    T2Space X ↔ Pairwise (fun x y : X ↦ Disjoint (E.halo x) (E.halo y)) := by
  classical
  rw [t2Space_iff_disjoint_nhds]
  constructor
  · intro hT2 x y hxy
    rw [Set.disjoint_left]
    intro z hzX hzY
    obtain ⟨U, hUNhds, V, hVNhds, hUV⟩ := Filter.disjoint_iff.mp (hT2 hxy)
    rw [E.halo_eq_iInter_nhds] at hzX hzY
    have hzU : z ∈ E.star U := Set.mem_iInter₂.mp hzX U hUNhds
    have hzV : z ∈ E.star V := Set.mem_iInter₂.mp hzY V hVNhds
    have hEmpty : E.star (U ∩ V) = ∅ := by
      rw [hUV.inter_eq, E.star_empty]
    rw [E.star_inter, Set.ext_iff] at hEmpty
    exact (hEmpty z).mp ⟨hzU, hzV⟩
  · intro hHalo x y hxy
    have hDisj : Disjoint (E.halo x) (E.halo y) := hHalo hxy
    rw [Filter.disjoint_iff]
    by_contra hNotDisj
    push Not at hNotDisj
    let ι' := {U : Set X // (IsOpen U ∧ x ∈ U) ∨ (IsOpen U ∧ y ∈ U)}
    let famA : ι' → Set X := fun U ↦ U.1
    have hfip' : ∀ F : Finset ι',
        (⋂ U ∈ F, (E.star (famA U) \ (E.std '' ((∅ : Finset X) : Set X)))).Nonempty := by
      intro F
      let W₁ : Set X := ⋂ U ∈ F.filter (fun U ↦ IsOpen U.1 ∧ x ∈ U.1), U.1
      let W₂ : Set X := ⋂ U ∈ F.filter (fun U ↦ IsOpen U.1 ∧ y ∈ U.1), U.1
      have hW₁Open : IsOpen W₁ := isOpen_biInter_finset fun U hU ↦ (Finset.mem_filter.mp hU).2.1
      have hW₂Open : IsOpen W₂ := isOpen_biInter_finset fun U hU ↦ (Finset.mem_filter.mp hU).2.1
      have hxW₁ : x ∈ W₁ := Set.mem_iInter₂.mpr fun U hU ↦ (Finset.mem_filter.mp hU).2.2
      have hyW₂ : y ∈ W₂ := Set.mem_iInter₂.mpr fun U hU ↦ (Finset.mem_filter.mp hU).2.2
      have hInter := hNotDisj W₁ (hW₁Open.mem_nhds hxW₁) W₂ (hW₂Open.mem_nhds hyW₂)
      obtain ⟨w, hwW₁, hwW₂⟩ := Set.not_disjoint_iff.mp hInter
      refine ⟨E.std w, Set.mem_iInter₂.mpr fun U hUF ↦ ?_⟩
      simp only [Finset.coe_empty, Set.image_empty, Set.sdiff_empty, E.std_mem_star_iff, famA]
      rcases U.2 with hUx | hUy
      · exact Set.mem_iInter₂.mp hwW₁ U (Finset.mem_filter.mpr ⟨hUF, hUx⟩)
      · exact Set.mem_iInter₂.mp hwW₂ U (Finset.mem_filter.mpr ⟨hUF, hUy⟩)
    obtain ⟨z, hz⟩ := E.saturation_star_sdiff (fun U : ι' ↦ (U.1, ∅))
      (fun U V h ↦ Subtype.ext (Prod.mk.inj h).1)
      famA (fun _ ↦ ∅) hfip'
    have hzX : z ∈ E.halo x := by
      rw [E.mem_halo_iff]
      intro U hU hxU
      have hzU := Set.mem_iInter.mp hz ⟨U, Or.inl ⟨hU, hxU⟩⟩
      simpa [famA] using hzU
    have hzY : z ∈ E.halo y := by
      rw [E.mem_halo_iff]
      intro V hV hyV
      have hzV := Set.mem_iInter.mp hz ⟨V, Or.inr ⟨hV, hyV⟩⟩
      simpa [famA] using hzV
    exact Set.disjoint_left.mp hDisj hzX hzY

/-- Nonstandard characterization of Hausdorff ($T_2$) spaces stated via empty intersections
$\mu(x) \cap \mu(y) = \emptyset$ for distinct $x, y \in X$. -/
theorem t2Space_iff_forall_ne_halo_inter_eq_empty :
    T2Space X ↔ ∀ x y : X, x ≠ y → (E.halo x ∩ E.halo y : Set E.StarX) = ∅ := by
  rw [E.t2Space_iff_pairwise_halo_disjoint]
  simp only [Pairwise, Set.disjoint_iff_inter_eq_empty]

end Characterizations

end NonstandardExtension

end Papers.arxiv_2606_31885
