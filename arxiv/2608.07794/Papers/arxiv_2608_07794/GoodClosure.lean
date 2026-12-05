module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_07794.OrderedRingFormula

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic

/-!
# The Good Closure Property, Effective Set Descriptions, and Hemihedral Minimality

Formalizes the good closure property and constructive effective good closure algebras on subsets of
a real vector space, parameter-only polynomial evaluation, the four canonical families
$\mathcal{B}_1 \supseteq \mathcal{B}_2(D) \supseteq \mathcal{B}_3 \supseteq \mathcal{B}_4$ of
bounded convex, o-minimal definable, semialgebraic, and hemihedral finite unions, constructive
formula-level effective good closure instances on `Fin d → ℝ`, and the characterization of
$\mathcal{B}_4$ as the smallest family with good closure containing all singletons.

## Main declarations

- `Convex.HasGoodClosure`: good closure property, finite-family operations (`biUnion_mem`,
  `sum_mem`, `finsetPosGeomJoin_mem`, `convexHull_biUnion_mem`), and parameter-only evaluation
  (`evalCL_empty_mem`, `evalMonomial_empty_mem`, `evalPoly_empty_mem`,
  `convexHull_evalPoly_empty_mem`).
- `Convex.EffectiveGoodClosure`: constructive description algebra equipping `ℬ` with `m`-ary
  transformers and formal set-polynomial evaluators `evalPolyDesc` and `convEvalPolyDesc`.
- `Convex.boundedConvexUnionFamily`, `Convex.ominimalBoundedConvexUnionFamily`,
  `Convex.semialgebraicBoundedConvexUnionFamily`, `Convex.hemihedraUnionFamily`: the four families
  $\mathcal{B}_1, \mathcal{B}_2(D), \mathcal{B}_3, \mathcal{B}_4$, their inclusion hierarchy, and
  `hasGoodClosure_*` theorems.
- `Convex.BoundedQFAffineFormula`, `Convex.effectiveGoodClosureHemihedra`,
  `Convex.B3QFFormula`, `Convex.effectiveGoodClosureSemialgebraic`: constructive effective good
  closure structures for $\mathcal{B}_4$ and $\mathcal{B}_3$ on `Fin d → ℝ`.
- `Convex.finsetPosGeomJoin_singleton_eq_intrinsicInterior_convexHull`,
  `Convex.hemihedraUnionFamily_subset_of_hasGoodClosure`: relative interior of a polytope as the
  positive geometric join of its vertex singletons and minimality of $\mathcal{B}_4$.

## Source correspondence

- `def:property:closure`, `eqn:def:good-closure-property` (`arxiv-intro.tex`, lines 389–403):
  `Convex.HasGoodClosure`, `Convex.EffectiveGoodClosure`.
- `eg:closure`, `rem:BSS` (`arxiv-intro.tex`, lines 407–453):
  `Convex.boundedConvexUnionFamily`, `Convex.ominimalBoundedConvexUnionFamily`,
  `Convex.semialgebraicBoundedConvexUnionFamily`, `Convex.hemihedraUnionFamily`.
- `rem:hemihedra` (`arxiv-intro.tex`, lines 456–474):
  `Convex.finsetPosGeomJoin_singleton_eq_intrinsicInterior_convexHull`,
  `Convex.singleton_mem_hemihedraUnionFamily`,
  `Convex.hemihedraUnionFamily_subset_of_hasGoodClosure`.
- `prop:closure-under-ops` & parameter evaluation (`arxiv-system-algebra.tex`, lines 1297–1440):
  `Convex.hasGoodClosure_boundedConvexUnionFamily`,
  `Convex.hasGoodClosure_ominimalBoundedConvexUnionFamily`,
  `Convex.hasGoodClosure_semialgebraicBoundedConvexUnionFamily`,
  `Convex.hasGoodClosure_hemihedraUnionFamily`, `Convex.effectiveGoodClosureHemihedra`,
  `Convex.effectiveGoodClosureSemialgebraic`, `Convex.HasGoodClosure.evalPoly_empty_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07794
open Set _root_.Convex
open scoped Pointwise

namespace Convex

/-! ### 1. Good closure property and parameter-only polynomial evaluation -/

section GoodClosureBasic
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A family `ℬ` of subsets of `V` has the **good closure property** if it contains `∅` and is
closed under binary unions, nonnegative scalar multiplication, Minkowski sums, positive geometric
joins, and convex hulls. -/
def HasGoodClosure (ℬ : Set (Set V)) : Prop :=
  ∅ ∈ ℬ ∧
  (∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∪ B ∈ ℬ) ∧
  (∀ c : ℝ, 0 ≤ c → ∀ A ∈ ℬ, c • A ∈ ℬ) ∧
  (∀ A ∈ ℬ, ∀ B ∈ ℬ, A + B ∈ ℬ) ∧
  (∀ A ∈ ℬ, ∀ B ∈ ℬ, posGeomJoin A B ∈ ℬ) ∧
  (∀ A ∈ ℬ, convexHull ℝ A ∈ ℬ)

theorem hasGoodClosure_def (ℬ : Set (Set V)) :
    HasGoodClosure ℬ =
      (∅ ∈ ℬ ∧
       (∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∪ B ∈ ℬ) ∧
       (∀ c : ℝ, 0 ≤ c → ∀ A ∈ ℬ, c • A ∈ ℬ) ∧
       (∀ A ∈ ℬ, ∀ B ∈ ℬ, A + B ∈ ℬ) ∧
       (∀ A ∈ ℬ, ∀ B ∈ ℬ, posGeomJoin A B ∈ ℬ) ∧
       (∀ A ∈ ℬ, convexHull ℝ A ∈ ℬ)) := by rfl

theorem hasGoodClosure_iff {ℬ : Set (Set V)} :
    HasGoodClosure ℬ ↔
      ∅ ∈ ℬ ∧
      (∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∪ B ∈ ℬ) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ A ∈ ℬ, c • A ∈ ℬ) ∧
      (∀ A ∈ ℬ, ∀ B ∈ ℬ, A + B ∈ ℬ) ∧
      (∀ A ∈ ℬ, ∀ B ∈ ℬ, posGeomJoin A B ∈ ℬ) ∧
      (∀ A ∈ ℬ, convexHull ℝ A ∈ ℬ) := Iff.rfl

theorem HasGoodClosure.empty_mem {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ) : ∅ ∈ ℬ := hℬ.1
theorem HasGoodClosure.union_mem {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ) {A B : Set V}
    (hA : A ∈ ℬ) (hB : B ∈ ℬ) : A ∪ B ∈ ℬ := hℬ.2.1 A hA B hB
theorem HasGoodClosure.smul_mem {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ) {c : ℝ} (hc : 0 ≤ c)
    {A : Set V} (hA : A ∈ ℬ) : c • A ∈ ℬ := hℬ.2.2.1 c hc A hA
theorem HasGoodClosure.add_mem {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ) {A B : Set V}
    (hA : A ∈ ℬ) (hB : B ∈ ℬ) : A + B ∈ ℬ := hℬ.2.2.2.1 A hA B hB
theorem HasGoodClosure.posGeomJoin_mem {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ) {A B : Set V}
    (hA : A ∈ ℬ) (hB : B ∈ ℬ) : posGeomJoin A B ∈ ℬ := hℬ.2.2.2.2.1 A hA B hB
theorem HasGoodClosure.convexHull_mem {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ) {A : Set V}
    (hA : A ∈ ℬ) : convexHull ℝ A ∈ ℬ := hℬ.2.2.2.2.2 A hA

/-- Finite indexed union closure under `HasGoodClosure`. -/
theorem HasGoodClosure.biUnion_mem {ι : Type*} {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ)
    {s : Finset ι} {B : ι → Set V} (hB : ∀ i ∈ s, B i ∈ ℬ) : (⋃ i ∈ s, B i) ∈ ℬ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hℬ.empty_mem
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact hℬ.union_mem (hB i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hB j (Finset.mem_insert_of_mem hj))

/-- Nonempty finite Minkowski sum closure under `HasGoodClosure`. -/
theorem HasGoodClosure.sum_mem {ι : Type*} {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ)
    {s : Finset ι} (hs : s.Nonempty) {B : ι → Set V} (hB : ∀ i ∈ s, B i ∈ ℬ) :
    (∑ i ∈ s, B i) ∈ ℬ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hB i (Finset.mem_singleton_self i)
  | cons i s hi _ ih =>
    rw [Finset.sum_cons]
    exact hℬ.add_mem (hB i (Finset.mem_cons_self i s))
      (ih fun j hj ↦ hB j (Finset.mem_cons_of_mem hj))

/-- Finite positive geometric join closure under `HasGoodClosure`. -/
theorem HasGoodClosure.finsetPosGeomJoin_mem {ι : Type*} {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ)
    {s : Finset ι} {B : ι → Set V} (hB : ∀ i ∈ s, B i ∈ ℬ) : finsetPosGeomJoin s B ∈ ℬ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hℬ.empty_mem
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using hB i (Finset.mem_singleton_self i)
    | cons i s hi hs ih =>
      rw [Finset.cons_eq_insert, finsetPosGeomJoin_insert_of_notMem hs hi]
      exact hℬ.posGeomJoin_mem (hB i (Finset.mem_cons_self i s))
        (ih fun j hj ↦ hB j (Finset.mem_cons_of_mem hj))

/-- Convex hull of a finite union stays in `ℬ` under `HasGoodClosure`. -/
theorem HasGoodClosure.convexHull_biUnion_mem {ι : Type*} {ℬ : Set (Set V)}
    (hℬ : HasGoodClosure ℬ) {s : Finset ι} {B : ι → Set V} (hB : ∀ i ∈ s, B i ∈ ℬ) :
    convexHull ℝ (⋃ i ∈ s, B i) ∈ ℬ :=
  hℬ.convexHull_mem (hℬ.biUnion_mem hB)

/-- Every parameter-only formal convex combination `E : FormalCL Empty Ω_p` has at least one
strictly positive parameter weight. -/
theorem FormalCL.filter_pos_inr_nonempty {Ω_p : Type*} [Fintype Ω_p] (E : FormalCL Empty Ω_p)
    [DecidablePred (fun p : Ω_p ↦ 0 < E.coeff (.inr p))] :
    (Finset.univ.filter (fun p : Ω_p ↦ 0 < E.coeff (.inr p))).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hp0 (p : Ω_p) : E.coeff (.inr p) = 0 := by
    have hnot : p ∉ Finset.univ.filter (fun q : Ω_p ↦ 0 < E.coeff (.inr q)) := by simp [h]
    exact le_antisymm (not_lt.mp (by simpa using hnot)) (E.coeff_nonneg (.inr p))
  have h1 : (0 : ℝ) = 1 := by
    calc (0 : ℝ) = ∑ ω : Empty ⊕ Ω_p, E.coeff ω := by
          rw [Fintype.sum_sum_type]; simp [hp0]
      _ = 1 := E.sum_coeff
  exact zero_ne_one h1

/-- Evaluating a parameter-only formal convex combination on sets in `ℬ` stays in `ℬ`. -/
theorem HasGoodClosure.evalCL_empty_mem {Ω_p : Type*} [Fintype Ω_p] {ℬ : Set (Set V)}
    (hℬ : HasGoodClosure ℬ) {P : Ω_p → Set V} (hP : ∀ p, P p ∈ ℬ) (E : FormalCL Empty Ω_p) :
    evalCL E Empty.elim P ∈ ℬ := by
  classical
  rw [evalCL_def, show Finset.univ.filter (fun v : Empty ↦ 0 < E.coeff (.inl v)) = ∅ by
      ext v; exact v.elim,
    Finset.sum_empty, zero_add]
  exact hℬ.sum_mem (FormalCL.filter_pos_inr_nonempty E) fun p _ ↦
    hℬ.smul_mem (E.coeff_nonneg (.inr p)) (hP p)

/-- Evaluating a parameter-only formal monomial on sets in `ℬ` stays in `ℬ`. -/
theorem HasGoodClosure.evalMonomial_empty_mem {Ω_p : Type*} [Fintype Ω_p] {ℬ : Set (Set V)}
    (hℬ : HasGoodClosure ℬ) {P : Ω_p → Set V} (hP : ∀ p, P p ∈ ℬ)
    (M : SetMonomial Empty Ω_p) : evalMonomial M Empty.elim P ∈ ℬ := by
  rw [evalMonomial_def]; exact hℬ.finsetPosGeomJoin_mem fun E _ ↦ hℬ.evalCL_empty_mem hP E

/-- Evaluating a parameter-only formal set polynomial on sets in `ℬ` stays in `ℬ`. -/
theorem HasGoodClosure.evalPoly_empty_mem {Ω_p : Type*} [Fintype Ω_p] {ℬ : Set (Set V)}
    (hℬ : HasGoodClosure ℬ) {P : Ω_p → Set V} (hP : ∀ p, P p ∈ ℬ)
    (φ : SetPoly Empty Ω_p) : evalPoly φ Empty.elim P ∈ ℬ := by
  rw [evalPoly_def]; exact hℬ.biUnion_mem fun M _ ↦ hℬ.evalMonomial_empty_mem hP M

/-- The convex hull of a parameter-only polynomial evaluation on sets in `ℬ` stays in `ℬ`. -/
theorem HasGoodClosure.convexHull_evalPoly_empty_mem {Ω_p : Type*} [Fintype Ω_p] {ℬ : Set (Set V)}
    (hℬ : HasGoodClosure ℬ) {P : Ω_p → Set V} (hP : ∀ p, P p ∈ ℬ)
    (φ : SetPoly Empty Ω_p) : convexHull ℝ (evalPoly φ Empty.elim P) ∈ ℬ :=
  hℬ.convexHull_mem (hℬ.evalPoly_empty_mem hP φ)

end GoodClosureBasic

/-! ### 2. Constructive effective good closure algebras -/

section EffectiveGoodClosure
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Constructive effective good closure structure equipping `ℬ : Set (Set V)` over a
coordinate-equipped real vector space `V ≃ₗ[ℝ] (Fin dim → ℝ)` with a description type `Desc`,
realization map `realize : Desc → Set V`, quantifier-free ordered-ring formula representation
`toQFFormula : Desc → RealQFFormula dim` (`rem:BSS`), and explicit description transformers for
all operations of `HasGoodClosure`. -/
structure EffectiveGoodClosure (ℬ : Set (Set V)) (Desc : Type*) (realize : Desc → Set V) where
  /-- Ambient coordinate dimension $\dim_{\mathbb{R}} V$. -/
  dim : ℕ
  /-- Linear coordinate isomorphism identifying `V` with `Fin dim → ℝ`. -/
  coord : V ≃ₗ[ℝ] (Fin dim → ℝ)
  /-- Underlying quantifier-free first-order polynomial formula over `ℝ` (`rem:BSS`). -/
  toQFFormula : Desc → RealQFFormula dim
  /-- Compatibility of `toQFFormula` with `realize` under `coord`. -/
  realizeSet_toQFFormula : ∀ d, (toQFFormula d).realizeSet = coord '' realize d
  /-- The underlying set family satisfies `HasGoodClosure`. -/
  hasGoodClosure : HasGoodClosure ℬ
  /-- Every description realizes to a member of `ℬ`. -/
  realize_mem : ∀ d, realize d ∈ ℬ
  /-- Every member of `ℬ` admits at least one description. -/
  exists_desc : ∀ B ∈ ℬ, ∃ d, realize d = B
  /-- Description of the empty set `∅`. -/
  emptyDesc : Desc
  /-- Soundness of `emptyDesc`. -/
  realize_emptyDesc : realize emptyDesc = ∅
  /-- Description transformer for binary union. -/
  unionDesc : Desc → Desc → Desc
  /-- Soundness of `unionDesc`. -/
  realize_unionDesc : ∀ d₁ d₂, realize (unionDesc d₁ d₂) = realize d₁ ∪ realize d₂
  /-- Description transformer for nonnegative scalar multiplication. -/
  smulDesc : (c : ℝ) → 0 ≤ c → Desc → Desc
  /-- Soundness of `smulDesc`. -/
  realize_smulDesc : ∀ (c : ℝ) (hc : 0 ≤ c) (d : Desc), realize (smulDesc c hc d) = c • realize d
  /-- Description transformer for Minkowski addition. -/
  addDesc : Desc → Desc → Desc
  /-- Soundness of `addDesc`. -/
  realize_addDesc : ∀ d₁ d₂, realize (addDesc d₁ d₂) = realize d₁ + realize d₂
  /-- Description transformer for positive geometric join. -/
  posGeomJoinDesc : Desc → Desc → Desc
  /-- Soundness of `posGeomJoinDesc`. -/
  realize_posGeomJoinDesc : ∀ d₁ d₂,
    realize (posGeomJoinDesc d₁ d₂) = posGeomJoin (realize d₁) (realize d₂)
  /-- Description transformer for convex hull. -/
  convDesc : Desc → Desc
  /-- Soundness of `convDesc`. -/
  realize_convDesc : ∀ d, realize (convDesc d) = convexHull ℝ (realize d)

namespace EffectiveGoodClosure

variable {ℬ : Set (Set V)} {Desc : Type*} {realize : Desc → Set V}

/-- Every member of a family `ℬ` admitting an `EffectiveGoodClosure` is semialgebraic. -/
theorem isSemialgebraicSet_of_mem [FiniteDimensional ℝ V]
    (E : EffectiveGoodClosure ℬ Desc realize) {B : Set V} (hB : B ∈ ℬ) :
    IsSemialgebraicSet B := by
  obtain ⟨desc, rfl⟩ := E.exists_desc B hB
  rw [isSemialgebraicSet_iff_exists_linearEquiv]
  exact ⟨E.dim, E.coord,
    E.realizeSet_toQFFormula desc ▸ (E.toQFFormula desc).isSemialgebraic_realizeSet⟩

/-- Finite union description transformer over `s : Finset ι`. -/
noncomputable def biUnionDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    (s : Finset ι) (f : ι → Desc) : Desc :=
  s.toList.foldr (fun i acc ↦ E.unionDesc (f i) acc) E.emptyDesc

theorem realize_biUnionDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    (s : Finset ι) (f : ι → Desc) :
    realize (E.biUnionDesc s f) = ⋃ i ∈ s, realize (f i) := by
  have hlist (L : List ι) :
      realize (L.foldr (fun i acc ↦ E.unionDesc (f i) acc) E.emptyDesc) =
        ⋃ i ∈ L, realize (f i) := by
    induction L with
    | nil => simp [E.realize_emptyDesc]
    | cons i L ih => simp [E.realize_unionDesc, ih]
  rw [biUnionDesc, hlist]; ext x; simp

/-- Tuple scalar multiplication description transformer `(b_1 · B_1, ..., b_m · B_m)`. -/
def smulFamilyDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (f : ι → Desc) : ι → Desc :=
  fun i ↦ E.smulDesc (b i) (hb i) (f i)

theorem realize_smulFamilyDesc (E : EffectiveGoodClosure ℬ Desc realize)
    {ι : Type*} (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (f : ι → Desc) (i : ι) :
    realize (E.smulFamilyDesc b hb f i) = b i • realize (f i) :=
  E.realize_smulDesc (b i) (hb i) (f i)

private def listSumDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*} (f : ι → Desc) :
    (L : List ι) → L ≠ [] → Desc
  | [], h => (h rfl).elim
  | [i], _ => f i
  | i :: j :: rest, _ => E.addDesc (f i) (listSumDesc E f (j :: rest) (List.cons_ne_nil j rest))

private lemma realize_listSumDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    [DecidableEq ι] (f : ι → Desc) :
    ∀ (L : List ι) (hL : L ≠ []), L.Nodup →
      realize (listSumDesc E f L hL) = ∑ i ∈ L.toFinset, realize (f i)
  | [], h, _ => (h rfl).elim
  | [i], _, _ => by simp [listSumDesc]
  | i :: j :: rest, _, hnd => by
    rw [List.nodup_cons] at hnd
    have hi : i ∉ (j :: rest).toFinset := by simpa using hnd.1
    rw [listSumDesc, E.realize_addDesc,
      realize_listSumDesc E f (j :: rest) (List.cons_ne_nil j rest) hnd.2]
    conv_rhs => rw [List.toFinset_cons]
    exact (Finset.sum_insert (f := fun k ↦ realize (f k)) hi).symm

/-- Nonempty finite Minkowski sum description transformer over `s : Finset ι`. -/
noncomputable def sumDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Desc) : Desc :=
  listSumDesc E f s.toList (by simpa [Finset.toList_eq_nil] using hs.ne_empty)

theorem realize_sumDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Desc) :
    realize (E.sumDesc s hs f) = ∑ i ∈ s, realize (f i) := by
  classical
  rw [sumDesc, realize_listSumDesc E f s.toList _ s.nodup_toList, Finset.toList_toFinset]

private def listPosGeomJoinDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    (f : ι → Desc) : List ι → Desc
  | [] => E.emptyDesc
  | [i] => f i
  | i :: j :: rest => E.posGeomJoinDesc (f i) (listPosGeomJoinDesc E f (j :: rest))

private lemma realize_listPosGeomJoinDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    [DecidableEq ι] (f : ι → Desc) :
    ∀ (L : List ι), L.Nodup →
      realize (listPosGeomJoinDesc E f L) = finsetPosGeomJoin L.toFinset (realize ∘ f)
  | [], _ => by simp [listPosGeomJoinDesc, E.realize_emptyDesc]
  | [i], _ => by simp [listPosGeomJoinDesc]
  | i :: j :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have hne : (j :: rest).toFinset.Nonempty := ⟨j, List.mem_toFinset.mpr List.mem_cons_self⟩
    have hi : i ∉ (j :: rest).toFinset := by simpa using hnd.1
    rw [listPosGeomJoinDesc, E.realize_posGeomJoinDesc,
      realize_listPosGeomJoinDesc E f (j :: rest) hnd.2]
    conv_rhs => rw [List.toFinset_cons]
    exact (finsetPosGeomJoin_insert_of_notMem hne hi (realize ∘ f)).symm

/-- Finite positive geometric join description transformer over `s : Finset ι`. -/
noncomputable def finsetPosGeomJoinDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    (s : Finset ι) (f : ι → Desc) : Desc :=
  listPosGeomJoinDesc E f s.toList

theorem realize_finsetPosGeomJoinDesc (E : EffectiveGoodClosure ℬ Desc realize)
    {ι : Type*} (s : Finset ι) (f : ι → Desc) :
    realize (E.finsetPosGeomJoinDesc s f) = finsetPosGeomJoin s (realize ∘ f) := by
  classical
  rw [finsetPosGeomJoinDesc, realize_listPosGeomJoinDesc E f s.toList s.nodup_toList,
    Finset.toList_toFinset]

/-- Convex-hull-of-finite-union description transformer `conv(B_1 ∪ ⋯ ∪ B_m)`. -/
noncomputable def convBiUnionDesc (E : EffectiveGoodClosure ℬ Desc realize) {ι : Type*}
    (s : Finset ι) (f : ι → Desc) : Desc :=
  E.convDesc (E.biUnionDesc s f)

theorem realize_convBiUnionDesc (E : EffectiveGoodClosure ℬ Desc realize)
    {ι : Type*} (s : Finset ι) (f : ι → Desc) :
    realize (E.convBiUnionDesc s f) = convexHull ℝ (⋃ i ∈ s, realize (f i)) := by
  rw [convBiUnionDesc, E.realize_convDesc, E.realize_biUnionDesc]

/-- Constructive description evaluator for a parameter-only `c : FormalCL Empty Ω_p`. -/
noncomputable def evalCLDesc (E : EffectiveGoodClosure ℬ Desc realize) {Ω_p : Type*}
    [Fintype Ω_p] (c : FormalCL Empty Ω_p) (P_desc : Ω_p → Desc) : Desc := by
  classical
  exact E.sumDesc (Finset.univ.filter fun p : Ω_p ↦ 0 < c.coeff (.inr p))
    (FormalCL.filter_pos_inr_nonempty c)
    (fun p ↦ E.smulDesc (c.coeff (.inr p)) (c.coeff_nonneg (.inr p)) (P_desc p))

theorem realize_evalCLDesc (E : EffectiveGoodClosure ℬ Desc realize)
    {Ω_p : Type*} [Fintype Ω_p] (c : FormalCL Empty Ω_p) (P_desc : Ω_p → Desc) :
    realize (E.evalCLDesc c P_desc) = evalCL c Empty.elim (realize ∘ P_desc) := by
  classical
  unfold evalCLDesc
  rw [E.realize_sumDesc, evalCL_def,
    show Finset.univ.filter (fun v : Empty ↦ 0 < c.coeff (.inl v)) = ∅ by ext v; exact v.elim,
    Finset.sum_empty, zero_add]
  exact Finset.sum_congr rfl fun p _ ↦ E.realize_smulDesc _ _ _

/-- Constructive description evaluator for a parameter-only `M : SetMonomial Empty Ω_p`. -/
noncomputable def evalMonomialDesc (E : EffectiveGoodClosure ℬ Desc realize) {Ω_p : Type*}
    [Fintype Ω_p] (M : SetMonomial Empty Ω_p) (P_desc : Ω_p → Desc) : Desc :=
  E.finsetPosGeomJoinDesc M.supp (fun c ↦ E.evalCLDesc c P_desc)

theorem realize_evalMonomialDesc (E : EffectiveGoodClosure ℬ Desc realize)
    {Ω_p : Type*} [Fintype Ω_p] (M : SetMonomial Empty Ω_p) (P_desc : Ω_p → Desc) :
    realize (E.evalMonomialDesc M P_desc) = evalMonomial M Empty.elim (realize ∘ P_desc) := by
  rw [evalMonomialDesc, E.realize_finsetPosGeomJoinDesc, evalMonomial_def]
  exact finsetPosGeomJoin_congr fun c _ ↦ E.realize_evalCLDesc c P_desc

/-- Constructive description evaluator for a parameter-only `φ : SetPoly Empty Ω_p`. -/
noncomputable def evalPolyDesc (E : EffectiveGoodClosure ℬ Desc realize) {Ω_p : Type*}
    [Fintype Ω_p] (φ : SetPoly Empty Ω_p) (P_desc : Ω_p → Desc) : Desc :=
  E.biUnionDesc φ.mono (fun M ↦ E.evalMonomialDesc M P_desc)

theorem realize_evalPolyDesc (E : EffectiveGoodClosure ℬ Desc realize)
    {Ω_p : Type*} [Fintype Ω_p] (φ : SetPoly Empty Ω_p) (P_desc : Ω_p → Desc) :
    realize (E.evalPolyDesc φ P_desc) = evalPoly φ Empty.elim (realize ∘ P_desc) := by
  rw [evalPolyDesc, E.realize_biUnionDesc, evalPoly_def]
  simp_rw [E.realize_evalMonomialDesc]

/-- Constructive description evaluator for
`convexHull ℝ (evalPoly φ Empty.elim (realize ∘ P_desc))`. -/
noncomputable def convEvalPolyDesc (E : EffectiveGoodClosure ℬ Desc realize) {Ω_p : Type*}
    [Fintype Ω_p] (φ : SetPoly Empty Ω_p) (P_desc : Ω_p → Desc) : Desc :=
  E.convDesc (E.evalPolyDesc φ P_desc)

theorem realize_convEvalPolyDesc (E : EffectiveGoodClosure ℬ Desc realize)
    {Ω_p : Type*} [Fintype Ω_p] (φ : SetPoly Empty Ω_p) (P_desc : Ω_p → Desc) :
    realize (E.convEvalPolyDesc φ P_desc) =
      convexHull ℝ (evalPoly φ Empty.elim (realize ∘ P_desc)) := by
  rw [convEvalPolyDesc, E.realize_convDesc, E.realize_evalPolyDesc]

end EffectiveGoodClosure
end EffectiveGoodClosure

/-! ### 3. The four canonical good-closure families -/

section CanonicalFamilies

/-- Family $\mathcal{B}_1$ of finite unions of bounded convex subsets of `V`. -/
def boundedConvexUnionFamily (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Set (Set V) :=
  {S | ∃ C : Finset (Set V), (∀ c ∈ C, Bornology.IsBounded c ∧ Convex ℝ c) ∧ S = ⋃ c ∈ C, c}

theorem boundedConvexUnionFamily_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    boundedConvexUnionFamily V =
      {S | ∃ C : Finset (Set V), (∀ c ∈ C, Bornology.IsBounded c ∧ Convex ℝ c) ∧ S = ⋃ c ∈ C, c} :=
  by rfl

/-- Family $\mathcal{B}_2(D)$ of finite unions of bounded convex `D`-definable subsets of `V`. -/
def ominimalBoundedConvexUnionFamily (D : Real.OMinimalStructure) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : Set (Set V) :=
  {S | ∃ C : Finset (Set V),
    (∀ c ∈ C, Bornology.IsBounded c ∧ Convex ℝ c ∧ IsOMinimalDefinableSet D c) ∧ S = ⋃ c ∈ C, c}

theorem ominimalBoundedConvexUnionFamily_def (D : Real.OMinimalStructure) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ominimalBoundedConvexUnionFamily D V =
      {S | ∃ C : Finset (Set V),
        (∀ c ∈ C, Bornology.IsBounded c ∧ Convex ℝ c ∧ IsOMinimalDefinableSet D c) ∧
          S = ⋃ c ∈ C, c} := by rfl

/-- Family $\mathcal{B}_3$ of finite unions of bounded convex semialgebraic subsets of `V`. -/
def semialgebraicBoundedConvexUnionFamily (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : Set (Set V) :=
  {S | ∃ C : Finset (Set V),
    (∀ c ∈ C, Bornology.IsBounded c ∧ Convex ℝ c ∧ IsSemialgebraicSet c) ∧ S = ⋃ c ∈ C, c}

theorem semialgebraicBoundedConvexUnionFamily_def (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    semialgebraicBoundedConvexUnionFamily V =
      {S | ∃ C : Finset (Set V),
        (∀ c ∈ C, Bornology.IsBounded c ∧ Convex ℝ c ∧ IsSemialgebraicSet c) ∧
          S = ⋃ c ∈ C, c} := by rfl

/-- Family $\mathcal{B}_4$ of finite unions of hemihedra in `V`. -/
def hemihedraUnionFamily (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Set (Set V) :=
  {S | ∃ C : Finset (Set V), (∀ c ∈ C, IsHemihedron c) ∧ S = ⋃ c ∈ C, c}

theorem hemihedraUnionFamily_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    hemihedraUnionFamily V =
      {S | ∃ C : Finset (Set V), (∀ c ∈ C, IsHemihedron c) ∧ S = ⋃ c ∈ C, c} := by rfl

/-- In finite dimensions, a subset belongs to `hemihedraUnionFamily V` if and only if it is
bounded and semilinear. -/
theorem mem_hemihedraUnionFamily_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} :
    S ∈ hemihedraUnionFamily V ↔ Bornology.IsBounded S ∧ IsSemilinear S := by
  rw [hemihedraUnionFamily_def]
  exact isBounded_and_isSemilinear_iff_exists_finset_isHemihedron.symm

/-- Inclusion $\mathcal{B}_4 \subseteq \mathcal{B}_3$ in finite dimensions. -/
theorem hemihedraUnionFamily_subset_semialgebraic (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    hemihedraUnionFamily V ⊆ semialgebraicBoundedConvexUnionFamily V := by
  rintro S ⟨C, hC, rfl⟩
  exact ⟨C, fun c hc ↦ ⟨(hC c hc).isBounded, (hC c hc).convex, (hC c hc).isSemialgebraicSet⟩, rfl⟩

/-- Inclusion $\mathcal{B}_3 \subseteq \mathcal{B}_2(D)$ for every o-minimal structure `D` on `ℝ`.
-/
theorem semialgebraic_subset_ominimalBoundedConvexUnionFamily (D : Real.OMinimalStructure)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    semialgebraicBoundedConvexUnionFamily V ⊆ ominimalBoundedConvexUnionFamily D V := by
  rintro S ⟨C, hC, rfl⟩
  exact ⟨C, fun c hc ↦ ⟨(hC c hc).1, (hC c hc).2.1, (hC c hc).2.2.isOMinimalDefinableSet D⟩, rfl⟩

/-- Inclusion $\mathcal{B}_2(D) \subseteq \mathcal{B}_1$. -/
theorem ominimal_subset_boundedConvexUnionFamily (D : Real.OMinimalStructure) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ominimalBoundedConvexUnionFamily D V ⊆ boundedConvexUnionFamily V := by
  rintro S ⟨C, hC, rfl⟩
  exact ⟨C, fun c hc ↦ ⟨(hC c hc).1, (hC c hc).2.1⟩, rfl⟩

section HomogenizationProjections
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Projection characterization of `posGeomJoin A B` via `posHomogenization`:
$A \mathring{\star} B = \{u + v \mid ((t, u), (s, v)) \in A^+ \times B^+,\; t + s = 1\}$. -/
theorem posGeomJoin_eq_image_posHomogenization (A B : Set V) :
    posGeomJoin A B =
      ((LinearMap.snd ℝ ℝ V).comp (LinearMap.fst ℝ (ℝ × V) (ℝ × V)) +
        (LinearMap.snd ℝ ℝ V).comp (LinearMap.snd ℝ (ℝ × V) (ℝ × V))) ''
        ((posHomogenization A ×ˢ posHomogenization B) ∩
          {q : (ℝ × V) × (ℝ × V) |
            ((LinearMap.fst ℝ ℝ V).comp (LinearMap.fst ℝ (ℝ × V) (ℝ × V)) +
              (LinearMap.fst ℝ ℝ V).comp (LinearMap.snd ℝ (ℝ × V) (ℝ × V))) q = 1}) := by
  ext z
  simp only [mem_posGeomJoin_iff, mem_image, mem_inter_iff, mem_prod, mem_posHomogenization_iff,
    mem_ofPred_eq, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Prod.exists]
  constructor
  · rintro ⟨t, ht0, ht1, a, ha, b, hb, rfl⟩
    exact ⟨t, t • a, 1 - t, (1 - t) • b,
      ⟨⟨⟨ht0, a, ha, rfl⟩, ⟨sub_pos.mpr ht1, b, hb, rfl⟩⟩, add_sub_cancel t 1⟩, rfl⟩
  · rintro ⟨t, _, s, _, ⟨⟨⟨ht0, a, ha, rfl⟩, ⟨hs0, b, hb, rfl⟩⟩, hts⟩, rfl⟩
    have hs : s = 1 - t := eq_sub_of_add_eq' hts
    exact ⟨t, ht0, by linarith, a, ha, b, hb, by rw [hs]⟩

/-- Carathéodory projection characterization of `convexHull ℝ A` via `nonnegHomogenization` in
finite dimensions. -/
theorem convexHull_eq_image_nonnegHomogenization [FiniteDimensional ℝ V] (A : Set V) :
    convexHull ℝ A =
      (∑ i : Fin (Module.finrank ℝ V + 1),
        (LinearMap.snd ℝ ℝ V).comp (LinearMap.proj i)) ''
        ({w : Fin (Module.finrank ℝ V + 1) → ℝ × V | ∀ i, w i ∈ nonnegHomogenization A} ∩
          {w | (∑ i : Fin (Module.finrank ℝ V + 1),
            (LinearMap.fst ℝ ℝ V).comp (LinearMap.proj i)) w = 1}) := by
  classical
  set m := Module.finrank ℝ V + 1
  ext x
  simp only [mem_image, mem_inter_iff, mem_ofPred_eq, LinearMap.sum_apply, Finset.sum_apply]
  simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply]
  constructor
  · intro hx
    obtain ⟨ι, _, z, t, hzA, hAff, ht0, ht1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact hAff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    let w : Fin m → ℝ × V := Function.extend g (fun i ↦ (t i, t i • z i)) fun _ ↦ (0, 0)
    refine ⟨w, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj
        simp only [w, g.injective.extend_apply, mem_nonnegHomogenization_iff,
          mem_posHomogenization_iff]
        exact Or.inl ⟨ht0 i, z i, hzA (mem_range_self i), rfl⟩
      · rw [mem_nonnegHomogenization_iff]
        exact Or.inr (by simp [w, Function.extend_apply' _ _ _ hj])
    · rw [← ht1]
      exact (Fintype.sum_of_injective g g.injective t (fun j ↦ (w j).1)
        (fun j hj ↦ by simp [w, Function.extend_apply' _ _ _ hj])
        fun i ↦ by simp [w, g.injective.extend_apply]).symm
    · exact (Fintype.sum_of_injective g g.injective (fun i ↦ t i • z i) (fun j ↦ (w j).2)
        (fun j hj ↦ by simp [w, Function.extend_apply' _ _ _ hj])
        fun i ↦ by simp [w, g.injective.extend_apply]).symm
  · rintro ⟨w, ⟨hwA, hw1⟩, rfl⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, (w i₀).1 ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hw1
    rcases mem_nonnegHomogenization_iff.mp (hwA i₀) with hwpos₀ | h0
    · obtain ⟨_, a₀, ha₀, _⟩ := mem_posHomogenization_iff.mp hwpos₀
      have hchoice (i : Fin m) : ∃ a ∈ A, (w i).2 = (w i).1 • a := by
        rcases mem_nonnegHomogenization_iff.mp (hwA i) with hwposi | h0
        · obtain ⟨_, a, ha, hwa⟩ := mem_posHomogenization_iff.mp hwposi
          exact ⟨a, ha, hwa⟩
        · exact ⟨a₀, ha₀, by simp [h0]⟩
      choose a haA hwa using hchoice
      simp_rw [hwa]
      exact (convex_convexHull ℝ A).sum_mem
        (fun i _ ↦ fst_nonneg_of_mem_nonnegHomogenization (hwA i)) hw1
        fun i _ ↦ subset_convexHull ℝ A (haA i)
    · exact (hi₀ (congrArg Prod.fst h0)).elim

/-- In any finite-dimensional real vector space, the `(finrank ℝ V + 1)`-fold iterated positive
geometric join of `A` equals `convexHull ℝ A`. -/
theorem iteratedPosGeomJoin_finrank_succ_eq_convexHull [FiniteDimensional ℝ V] (A : Set V) :
    iteratedPosGeomJoin (Module.finrank ℝ V + 1) A = convexHull ℝ A := by
  have hle_succ : ∀ {k : ℕ}, 1 ≤ k → iteratedPosGeomJoin k A ⊆ iteratedPosGeomJoin (k + 1) A := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => simpa using subset_posGeomJoin_self A
    | succ k hk ih =>
      rw [iteratedPosGeomJoin_succ_of_pos hk, iteratedPosGeomJoin_succ_of_pos (by omega)]
      exact posGeomJoin_mono ih Subset.rfl
  have hmono : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → iteratedPosGeomJoin m A ⊆ iteratedPosGeomJoin n A := by
    intro m n hm hmn; induction n, hmn using Nat.le_induction with
    | base => exact Subset.rfl
    | succ n hmn ih => exact ih.trans (hle_succ (hm.trans hmn))
  have hsub : ∀ k : ℕ, iteratedPosGeomJoin k A ⊆ convexHull ℝ A := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      induction k with
      | zero => simpa using subset_convexHull ℝ A
      | succ k ih =>
        rw [iteratedPosGeomJoin_add_two]
        intro _ hx
        obtain ⟨_, ht0, ht1, _, ha, _, hb, rfl⟩ := mem_posGeomJoin_iff.mp hx
        exact (convex_convexHull ℝ A) (ih ha) (subset_convexHull ℝ A hb)
          ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel _ _)
  refine Subset.antisymm (hsub _) ?_
  rw [← iteratedPosGeomJoin_eq_convexHull A]
  exact hmono (by omega) (Nat.add_le_add_right (Submodule.finrank_le _) 1)

/-- Positive geometric join preserves semilinear sets in finite dimensions. -/
theorem IsSemilinear.posGeomJoin [FiniteDimensional ℝ V] {A B : Set V}
    (hA : IsSemilinear A) (hB : IsSemilinear B) : IsSemilinear (Convex.posGeomJoin A B) := by
  rw [posGeomJoin_eq_image_posHomogenization]
  exact ((hA.posHomogenization.prod hB.posHomogenization).inter
    (isSemilinear_eq _ 1)).image_linearMap _

/-- Positive geometric join preserves o-minimal definable sets in finite dimensions. -/
theorem IsOMinimalDefinableSet.posGeomJoin [FiniteDimensional ℝ V] {D : Real.OMinimalStructure}
    {A B : Set V} (hA : IsOMinimalDefinableSet D A) (hB : IsOMinimalDefinableSet D B) :
    IsOMinimalDefinableSet D (Convex.posGeomJoin A B) := by
  rw [posGeomJoin_eq_image_posHomogenization]
  exact ((hA.posHomogenization.prod hB.posHomogenization).inter
    ((isSemilinear_eq _ 1).isOMinimalDefinableSet D)).image_linearMap _

/-- Positive geometric join preserves semialgebraic sets in finite dimensions. -/
theorem IsSemialgebraicSet.posGeomJoin [FiniteDimensional ℝ V] {A B : Set V}
    (hA : IsSemialgebraicSet A) (hB : IsSemialgebraicSet B) :
    IsSemialgebraicSet (Convex.posGeomJoin A B) := by
  rw [← isOMinimalDefinableSet_semialgebraicOMinimalStructure_iff] at hA hB ⊢
  exact hA.posGeomJoin hB

end HomogenizationProjections

section GoodClosureProofs
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma isBounded_convexHull {S : Set V} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (convexHull ℝ S) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : V)).mp hS
  exact Metric.isBounded_closedBall.subset (convexHull_min hR (convex_closedBall 0 R))

variable [FiniteDimensional ℝ V]

private lemma isBounded_smul (c : ℝ) {A : Set V} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (c • A) := by
  rw [show c • A = (c • LinearMap.id : V →ₗ[ℝ] V) '' A by ext x; simp]
  exact (c • LinearMap.id : V →ₗ[ℝ] V).toContinuousLinearMap.lipschitzWith.isBounded_image hA

private lemma isBounded_add {A B : Set V} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (A + B) := by
  let addMap : (V × V) →ₗ[ℝ] V := LinearMap.fst ℝ V V + LinearMap.snd ℝ V V
  rw [show A + B = addMap '' (A ×ˢ B) by ext x; simp [addMap, Set.mem_add]]
  exact addMap.toContinuousLinearMap.lipschitzWith.isBounded_image (hA.prod hB)

private lemma hasGoodClosure_finiteUnionClosure (𝒞 : Set (Set V))
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ A ∈ 𝒞, c • A ∈ 𝒞)
    (hadd : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A + B ∈ 𝒞)
    (hjoin : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, posGeomJoin A B ∈ 𝒞) :
    HasGoodClosure {S : Set V | ∃ C : Finset (Set V), (∀ c ∈ C, c ∈ 𝒞) ∧ S = ⋃ c ∈ C, c} := by
  classical
  set ℬ : Set (Set V) :=
    {S : Set V | ∃ C : Finset (Set V), (∀ c ∈ C, c ∈ 𝒞) ∧ S = ⋃ c ∈ C, c}
  have hjoinℬ : ∀ A ∈ ℬ, ∀ B ∈ ℬ, posGeomJoin A B ∈ ℬ := by
    rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
    refine ⟨(C₁ ×ˢ C₂).image fun p ↦ posGeomJoin p.1 p.2, ?_, ?_⟩
    · intro c hc; obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
      exact hjoin a (hC₁ a (Finset.mem_product.mp hab).1) b (hC₂ b (Finset.mem_product.mp hab).2)
    · rw [Finset.set_biUnion_finset_image]
      ext x; simp only [mem_posGeomJoin_iff, mem_iUnion, exists_prop, Finset.mem_product,
        Prod.exists]
      exact ⟨fun ⟨t, ht0, ht1, u, ⟨a, ha, hu⟩, v, ⟨b, hb, hv⟩, hx⟩ ↦
          ⟨a, b, ⟨ha, hb⟩, t, ht0, ht1, u, hu, v, hv, hx⟩,
        fun ⟨a, b, ⟨ha, hb⟩, t, ht0, ht1, u, hu, v, hv, hx⟩ ↦
          ⟨t, ht0, ht1, u, ⟨a, ha, hu⟩, v, ⟨b, hb, hv⟩, hx⟩⟩
  refine ⟨⟨∅, by simp, by simp⟩, ?_, ?_, ?_, hjoinℬ, ?_⟩
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
    refine ⟨C₁ ∪ C₂, fun c hc ↦ (Finset.mem_union.mp hc).elim (hC₁ c) (hC₂ c), ?_⟩
    rw [Finset.set_biUnion_union]
  · rintro c hc _ ⟨C, hC, rfl⟩
    refine ⟨C.image (c • ·), fun s hs ↦ ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs; exact hsmul c hc a (hC a ha)
    · rw [Finset.set_biUnion_finset_image, smul_set_biUnion]
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
    refine ⟨(C₁ ×ˢ C₂).image fun p ↦ p.1 + p.2, ?_, ?_⟩
    · intro c hc; obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
      exact hadd a (hC₁ a (Finset.mem_product.mp hab).1) b (hC₂ b (Finset.mem_product.mp hab).2)
    · rw [Finset.set_biUnion_finset_image]
      ext x; simp only [Set.mem_add, mem_iUnion, Finset.mem_product, Prod.exists]
      exact ⟨fun ⟨a, ⟨c₁, hc₁, ha⟩, b, ⟨c₂, hc₂, hb⟩, h⟩ ↦ ⟨c₁, c₂, ⟨hc₁, hc₂⟩, a, ha, b, hb, h⟩,
        fun ⟨c₁, c₂, ⟨hc₁, hc₂⟩, a, ha, b, hb, h⟩ ↦ ⟨a, ⟨c₁, hc₁, ha⟩, b, ⟨c₂, hc₂, hb⟩, h⟩⟩
  · intro A hA
    rw [← iteratedPosGeomJoin_finrank_succ_eq_convexHull A]
    have hitr : ∀ m : ℕ, iteratedPosGeomJoin (m + 1) A ∈ ℬ := fun m ↦ by
      induction m with
      | zero => simpa using hA
      | succ m ih => rw [iteratedPosGeomJoin_add_two]; exact hjoinℬ _ ih A hA
    exact hitr (Module.finrank ℝ V)

/-- The family `boundedConvexUnionFamily V` ($\mathcal{B}_1$) has the good closure property in
finite dimensions. -/
theorem hasGoodClosure_boundedConvexUnionFamily : HasGoodClosure (boundedConvexUnionFamily V) := by
  rw [boundedConvexUnionFamily_def]
  exact hasGoodClosure_finiteUnionClosure {c : Set V | Bornology.IsBounded c ∧ Convex ℝ c}
    (fun c _ _ ⟨hb, hc⟩ ↦ ⟨isBounded_smul c hb, hc.smul c⟩)
    (fun _ ⟨hb₁, hc₁⟩ _ ⟨hb₂, hc₂⟩ ↦ ⟨isBounded_add hb₁ hb₂, hc₁.add hc₂⟩)
    (fun A ⟨hb₁, hc₁⟩ B ⟨hb₂, hc₂⟩ ↦
      ⟨(isBounded_convexHull (hb₁.union hb₂)).subset (posGeomJoin_subset_convexHull_union A B),
        convex_posGeomJoin hc₁ hc₂⟩)

/-- The family `ominimalBoundedConvexUnionFamily D V` ($\mathcal{B}_2(D)$) has the good closure
property in finite dimensions for every o-minimal structure `D` on `ℝ`. -/
theorem hasGoodClosure_ominimalBoundedConvexUnionFamily (D : Real.OMinimalStructure) :
    HasGoodClosure (ominimalBoundedConvexUnionFamily D V) := by
  rw [ominimalBoundedConvexUnionFamily_def]
  refine hasGoodClosure_finiteUnionClosure
    {c : Set V | Bornology.IsBounded c ∧ Convex ℝ c ∧ IsOMinimalDefinableSet D c}
    (fun c _ A ⟨hb, hc, hd⟩ ↦ ⟨isBounded_smul c hb, hc.smul c, ?_⟩)
    (fun A ⟨hb₁, hc₁, hd₁⟩ B ⟨hb₂, hc₂, hd₂⟩ ↦ ⟨isBounded_add hb₁ hb₂, hc₁.add hc₂, ?_⟩)
    (fun A ⟨hb₁, hc₁, hd₁⟩ B ⟨hb₂, hc₂, hd₂⟩ ↦
      ⟨(isBounded_convexHull (hb₁.union hb₂)).subset (posGeomJoin_subset_convexHull_union A B),
        convex_posGeomJoin hc₁ hc₂, hd₁.posGeomJoin hd₂⟩)
  · rw [show c • A = (c • LinearMap.id : V →ₗ[ℝ] V) '' A by ext x; simp]
    exact hd.image_linearMap _
  · rw [show A + B = (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V) '' (A ×ˢ B) by
      ext x; simp [Set.mem_add]]
    exact (hd₁.prod hd₂).image_linearMap _

/-- The family `semialgebraicBoundedConvexUnionFamily V` ($\mathcal{B}_3$) has the good closure
property in finite dimensions. -/
theorem hasGoodClosure_semialgebraicBoundedConvexUnionFamily :
    HasGoodClosure (semialgebraicBoundedConvexUnionFamily V) := by
  have h := hasGoodClosure_ominimalBoundedConvexUnionFamily Real.semialgebraicOMinimalStructure
    (V := V)
  convert h using 1
  ext S
  simp [semialgebraicBoundedConvexUnionFamily_def, ominimalBoundedConvexUnionFamily_def]

/-- The family `hemihedraUnionFamily V` ($\mathcal{B}_4$) has the good closure property in finite
dimensions. -/
theorem hasGoodClosure_hemihedraUnionFamily : HasGoodClosure (hemihedraUnionFamily V) := by
  rw [hemihedraUnionFamily_def]
  refine hasGoodClosure_finiteUnionClosure {c : Set V | IsHemihedron c}
    (fun c _ A hA ↦ ?_) (fun A hA B hB ↦ ?_) (fun A hA B hB ↦ ?_)
  · rw [show c • A = (c • LinearMap.id (R := ℝ) (M := V)) '' A by ext x; simp]
    exact hA.image_linearMap (c • LinearMap.id (R := ℝ) (M := V))
  · dsimp only [mem_ofPred_eq] at hA hB ⊢
    rw [isHemihedron_iff_isBounded_convex_isSemilinear] at hA hB ⊢
    refine ⟨isBounded_add hA.1 hB.1, hA.2.1.add hB.2.1, ?_⟩
    rw [show A + B = (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V) '' (A ×ˢ B) by
      ext x; simp [Set.mem_add]]
    exact (hA.2.2.prod hB.2.2).image_linearMap _
  · dsimp only [mem_ofPred_eq] at hA hB ⊢
    rw [isHemihedron_iff_isBounded_convex_isSemilinear] at hA hB ⊢
    exact ⟨(isBounded_convexHull (hA.1.union hB.1)).subset
        (posGeomJoin_subset_convexHull_union A B),
      convex_posGeomJoin hA.2.1 hB.2.1, hA.2.2.posGeomJoin hB.2.2⟩

end GoodClosureProofs

/-! #### Constructive `EffectiveGoodClosure` instances for $\mathcal{B}_4$ and $\mathcal{B}_3$ -/

section EffectiveInstances

/-- Quantifier-free affine formulas on `Fin d → ℝ` whose realization set is bounded, serving as
constructive descriptions for `hemihedraUnionFamily (Fin d → ℝ)`. -/
@[expose] def BoundedQFAffineFormula (d : ℕ) : Type :=
  {φ : QFAffineFormula d // Bornology.IsBounded φ.realizeSet}

private noncomputable def eqZeroLinFormula {N : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    QFAffineFormula N :=
  (QFAffineFormula.eqZero ![1] c).preimageAffine
    ((LinearMap.pi fun _ : Fin 1 ↦ L).toAffineMap)

private lemma realize_eqZeroLinFormula {N : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (z : Fin N → ℝ) : (eqZeroLinFormula L c).Realize z ↔ L z + c = 0 := by
  simp [eqZeroLinFormula]

private noncomputable def prodQFAffineFormula {m n : ℕ} (φ : QFAffineFormula m)
    (ψ : QFAffineFormula n) : QFAffineFormula (m + n) :=
  let pL := LinearMap.pi fun i ↦ LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.castAdd n i)
  let pR := LinearMap.pi fun j ↦ LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.natAdd m j)
  (φ.preimageAffine pL.toAffineMap).and (ψ.preimageAffine pR.toAffineMap)

private lemma realize_prodQFAffineFormula_append {m n : ℕ} (φ : QFAffineFormula m)
    (ψ : QFAffineFormula n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (prodQFAffineFormula φ ψ).Realize (Fin.append x y) ↔ φ.Realize x ∧ ψ.Realize y := by
  have hl : (LinearMap.pi fun i ↦ LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.castAdd n i))
      (Fin.append x y) = x := by ext i; simp
  have hr : (LinearMap.pi fun j ↦ LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.natAdd m j))
      (Fin.append x y) = y := by ext j; simp
  simp [prodQFAffineFormula, hl, hr]

private def tailProjLin (d m : ℕ) : (Fin (d + m) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun j ↦ LinearMap.proj (Fin.natAdd d j)

private noncomputable def imageLinearQFAffineFormula {m d : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (φ : QFAffineFormula m) : QFAffineFormula d :=
  let eqs : QFAffineFormula (d + m) :=
    (List.finRange d).foldr
      (fun i acc ↦
        (eqZeroLinFormula
          (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.castAdd m i) -
            (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
              (f.comp (tailProjLin d m))) 0).and acc)
      .top
  ((φ.preimageAffine (tailProjLin d m).toAffineMap).and eqs).elimExistsMany

private lemma realizeSet_imageLinearQFAffineFormula {m d : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (φ : QFAffineFormula m) :
    (imageLinearQFAffineFormula f φ).realizeSet = f '' φ.realizeSet := by
  have hprojR (y : Fin d → ℝ) (x : Fin m → ℝ) : tailProjLin d m (Fin.append y x) = x := by
    ext j; simp [-Fin.natAdd_eq_addNat, tailProjLin, Fin.append_right]
  have hfold (z : Fin (d + m) → ℝ) (L : List (Fin d)) :
      (L.foldr
        (fun i acc ↦
          (eqZeroLinFormula
            (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.castAdd m i) -
              (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
                (f.comp (tailProjLin d m))) 0).and acc)
        .top).Realize z ↔ ∀ i ∈ L, z (Fin.castAdd m i) = f (tailProjLin d m z) i := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.foldr_cons, QFAffineFormula.realize_and, realize_eqZeroLinFormula,
        LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, add_zero, sub_eq_zero,
        ih, List.forall_mem_cons]
  ext y
  dsimp only [imageLinearQFAffineFormula]
  simp only [QFAffineFormula.mem_realizeSet_iff, QFAffineFormula.realize_elimExistsMany,
    QFAffineFormula.realize_and, QFAffineFormula.realize_preimageAffine, LinearMap.coe_toAffineMap,
    hfold, List.mem_finRange, forall_const, hprojR, Fin.append_left, mem_image]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, (funext hy).symm⟩,
    fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, fun i ↦ congrFun hy.symm i⟩⟩

private noncomputable def posGeomJoinQFAffineFormula {d : ℕ} (φ ψ : QFAffineFormula d) :
    QFAffineFormula d :=
  let sumTS : (Fin ((d + 1) + (d + 1)) → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.castAdd (d + 1) (Fin.last d)) +
      LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.natAdd (d + 1) (Fin.last d))
  let projAdd : (Fin ((d + 1) + (d + 1)) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun i ↦
      LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.castAdd (d + 1) i.castSucc) +
        LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.natAdd (d + 1) i.castSucc)
  imageLinearQFAffineFormula projAdd
    ((prodQFAffineFormula φ.posHomogenize ψ.posHomogenize).and (eqZeroLinFormula sumTS (-1)))

private lemma realizeSet_posGeomJoinQFAffineFormula {d : ℕ} (φ ψ : QFAffineFormula d) :
    (posGeomJoinQFAffineFormula φ ψ).realizeSet = posGeomJoin φ.realizeSet ψ.realizeSet := by
  rw [posGeomJoinQFAffineFormula, realizeSet_imageLinearQFAffineFormula]
  ext x
  simp only [mem_image, QFAffineFormula.mem_realizeSet_iff, QFAffineFormula.realize_and,
    realize_eqZeroLinFormula, mem_posGeomJoin_iff]
  constructor
  · rintro ⟨w, ⟨hwprod, hwsum⟩, rfl⟩
    let w₁ : Fin (d + 1) → ℝ := fun i ↦ w (Fin.castAdd (d + 1) i)
    let w₂ : Fin (d + 1) → ℝ := fun i ↦ w (Fin.natAdd (d + 1) i)
    have hw_eq : w = Fin.append w₁ w₂ := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · exact (Fin.append_left w₁ w₂ i).symm
      · exact (Fin.append_right w₁ w₂ i).symm
    rw [hw_eq, realize_prodQFAffineFormula_append] at hwprod
    rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂] at hwprod
    obtain ⟨ht, ha⟩ := (QFAffineFormula.realize_posHomogenize_snoc _ _ _).mp hwprod.1
    obtain ⟨hs, hb⟩ := (QFAffineFormula.realize_posHomogenize_snoc _ _ _).mp hwprod.2
    have hts : w₁ (Fin.last d) + w₂ (Fin.last d) = 1 := by
      simp only [LinearMap.add_apply, LinearMap.proj_apply] at hwsum; linarith
    have hs_eq : w₂ (Fin.last d) = 1 - w₁ (Fin.last d) := eq_sub_of_add_eq' hts
    refine ⟨w₁ (Fin.last d), ht, by linarith, (w₁ (Fin.last d))⁻¹ • Fin.init w₁, ha,
      (w₂ (Fin.last d))⁻¹ • Fin.init w₂, hb, ?_⟩
    rw [smul_inv_smul₀ ht.ne', ← hs_eq, smul_inv_smul₀ hs.ne']
    ext i; simp [w₁, w₂, Fin.init]
  · rintro ⟨t, ht0, ht1, a, ha, b, hb, rfl⟩
    have hs0 : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨Fin.append (Fin.snoc (t • a) t) (Fin.snoc ((1 - t) • b) (1 - t)), ⟨?_, ?_⟩, ?_⟩
    · rw [realize_prodQFAffineFormula_append, QFAffineFormula.realize_posHomogenize_snoc,
        QFAffineFormula.realize_posHomogenize_snoc]
      rw [inv_smul_smul₀ ht0.ne', inv_smul_smul₀ hs0.ne']
      exact ⟨⟨ht0, ha⟩, ⟨hs0, hb⟩⟩
    · simp [-Fin.natAdd_eq_addNat, -Fin.natAdd_last, Fin.append_left, Fin.append_right]
    · ext i; simp [-Fin.natAdd_eq_addNat, Fin.append_left, Fin.append_right]

private noncomputable def addQFAffineFormula {d : ℕ} (φ ψ : QFAffineFormula d) :
    QFAffineFormula d :=
  imageLinearQFAffineFormula
    (LinearMap.pi fun i ↦
      LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.castAdd d i) +
        LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.natAdd d i))
    (prodQFAffineFormula φ ψ)

private lemma realizeSet_addQFAffineFormula {d : ℕ} (φ ψ : QFAffineFormula d) :
    (addQFAffineFormula φ ψ).realizeSet = φ.realizeSet + ψ.realizeSet := by
  rw [addQFAffineFormula, realizeSet_imageLinearQFAffineFormula]
  ext z; simp only [mem_image, QFAffineFormula.mem_realizeSet_iff, Set.mem_add]
  constructor
  · rintro ⟨w, hw, rfl⟩
    let x : Fin d → ℝ := fun i ↦ w (Fin.castAdd d i)
    let y : Fin d → ℝ := fun i ↦ w (Fin.natAdd d i)
    have hw_eq : w = Fin.append x y := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · exact (Fin.append_left x y i).symm
      · exact (Fin.append_right x y i).symm
    rw [hw_eq, realize_prodQFAffineFormula_append] at hw
    exact ⟨x, hw.1, y, hw.2, by ext i; simp [x, y]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨Fin.append x y, (realize_prodQFAffineFormula_append _ _ x y).mpr ⟨hx, hy⟩,
      by ext i; simp [-Fin.natAdd_eq_addNat, Fin.append_left, Fin.append_right]⟩

private noncomputable def iterJoinQFAffineFormula {d : ℕ} :
    ℕ → QFAffineFormula d → QFAffineFormula d
  | 0, φ => φ
  | k + 1, φ => posGeomJoinQFAffineFormula (iterJoinQFAffineFormula k φ) φ

private lemma realizeSet_iterJoinQFAffineFormula {d : ℕ} (k : ℕ) (φ : QFAffineFormula d) :
    (iterJoinQFAffineFormula k φ).realizeSet = iteratedPosGeomJoin (k + 1) φ.realizeSet := by
  induction k with
  | zero => simp [iterJoinQFAffineFormula]
  | succ k ih =>
    rw [iterJoinQFAffineFormula, realizeSet_posGeomJoinQFAffineFormula, ih,
      iteratedPosGeomJoin_add_two]

private lemma realizeSet_convQFAffineFormula {d : ℕ} (φ : QFAffineFormula d) :
    (iterJoinQFAffineFormula d φ).realizeSet = convexHull ℝ φ.realizeSet := by
  have hconv := iteratedPosGeomJoin_finrank_succ_eq_convexHull φ.realizeSet
  rw [Module.finrank_fin_fun ℝ] at hconv
  exact (realizeSet_iterJoinQFAffineFormula d φ).trans hconv

/-- **Constructive effective good closure for $\mathcal{B}_4$ (`hemihedraUnionFamily`)** on
`Fin d → ℝ`, realized via explicit quantifier-free affine formulas and Fourier–Motzkin
elimination. -/
noncomputable def effectiveGoodClosureHemihedra (d : ℕ) :
    EffectiveGoodClosure (hemihedraUnionFamily (Fin d → ℝ)) (BoundedQFAffineFormula d)
      (fun φ ↦ φ.1.realizeSet) where
  dim := d
  coord := LinearEquiv.refl ℝ (Fin d → ℝ)
  toQFFormula φ := φ.1.toRealQFFormula
  realizeSet_toQFFormula φ := by ext x; simp
  hasGoodClosure := hasGoodClosure_hemihedraUnionFamily
  realize_mem φ := mem_hemihedraUnionFamily_iff.mpr ⟨φ.2, φ.1.isSemilinear_realizeSet⟩
  exists_desc B hB := by
    obtain ⟨hb, hsemi⟩ := mem_hemihedraUnionFamily_iff.mp hB
    obtain ⟨φ, rfl⟩ := isSemilinear_fin_iff_exists_qfAffineFormula.mp hsemi
    exact ⟨⟨φ, hb⟩, rfl⟩
  emptyDesc := ⟨.bot, by simp⟩
  realize_emptyDesc := by simp
  unionDesc φ ψ := ⟨φ.1.or ψ.1, by simp [φ.2, ψ.2]⟩
  realize_unionDesc φ ψ := by simp
  smulDesc c _ φ :=
    ⟨imageLinearQFAffineFormula (c • LinearMap.id) φ.1, by
      rw [realizeSet_imageLinearQFAffineFormula, show (c • LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] _) ''
        φ.1.realizeSet = c • φ.1.realizeSet by ext x; simp]
      exact isBounded_smul c φ.2⟩
  realize_smulDesc c _ φ := by rw [realizeSet_imageLinearQFAffineFormula]; ext x; simp
  addDesc φ ψ :=
    ⟨addQFAffineFormula φ.1 ψ.1, by
      rw [realizeSet_addQFAffineFormula]; exact isBounded_add φ.2 ψ.2⟩
  realize_addDesc φ ψ := realizeSet_addQFAffineFormula φ.1 ψ.1
  posGeomJoinDesc φ ψ :=
    ⟨posGeomJoinQFAffineFormula φ.1 ψ.1, by
      rw [realizeSet_posGeomJoinQFAffineFormula]
      exact (isBounded_convexHull (φ.2.union ψ.2)).subset
        (posGeomJoin_subset_convexHull_union _ _)⟩
  realize_posGeomJoinDesc φ ψ := realizeSet_posGeomJoinQFAffineFormula φ.1 ψ.1
  convDesc φ :=
    ⟨iterJoinQFAffineFormula d φ.1, by
      rw [realizeSet_convQFAffineFormula]; exact isBounded_convexHull φ.2⟩
  realize_convDesc φ := realizeSet_convQFAffineFormula φ.1

/-- Quantifier-free first-order formulas of ordered rings with real parameters whose realization
set belongs to `semialgebraicBoundedConvexUnionFamily (Fin d → ℝ)`. -/
@[expose] def B3QFFormula (d : ℕ) : Type :=
  {φ : RealQFFormula d // φ.realizeSet ∈ semialgebraicBoundedConvexUnionFamily (Fin d → ℝ)}

private lemma isSemialgebraic_of_mem_b3 {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ semialgebraicBoundedConvexUnionFamily (Fin d → ℝ)) :
    TauCeti.IsSemialgebraic B := by
  obtain ⟨C, hC, rfl⟩ := hB
  rw [← isSemialgebraicSet_fin_iff]
  exact IsSemialgebraicSet.biUnion C.finite_toSet fun c hc ↦ (hC c hc).2.2

/-- **Constructive effective good closure for $\mathcal{B}_3$
(`semialgebraicBoundedConvexUnionFamily`)** on `Fin d → ℝ` via syntactic ordered-ring formula
transformers (`RealQFFormula.smul`, `add`, `posGeomJoin`, `convexHull`) and Tarski–Seidenberg
quantifier elimination. -/
noncomputable def effectiveGoodClosureSemialgebraic (d : ℕ) :
    EffectiveGoodClosure (semialgebraicBoundedConvexUnionFamily (Fin d → ℝ)) (B3QFFormula d)
      (fun φ ↦ φ.1.realizeSet) where
  dim := d
  coord := LinearEquiv.refl ℝ (Fin d → ℝ)
  toQFFormula φ := φ.1
  realizeSet_toQFFormula φ := by ext x; simp
  hasGoodClosure := hasGoodClosure_semialgebraicBoundedConvexUnionFamily
  realize_mem φ := φ.2
  exists_desc B hB := by
    obtain ⟨ψ, hψ, rfl⟩ := TauCeti.isSemialgebraic_iff_exists_isQF.mp (isSemialgebraic_of_mem_b3 hB)
    let φ : RealQFFormula d := ⟨ψ, hψ⟩
    refine ⟨⟨φ, ?_⟩, RealQFFormula.realizeSet_def φ⟩
    rwa [RealQFFormula.realizeSet_def]
  emptyDesc := ⟨.bot, by simpa using hasGoodClosure_semialgebraicBoundedConvexUnionFamily.empty_mem⟩
  realize_emptyDesc := by simp
  unionDesc φ ψ := ⟨φ.1.or ψ.1, by
    simpa using hasGoodClosure_semialgebraicBoundedConvexUnionFamily.union_mem φ.2 ψ.2⟩
  realize_unionDesc φ ψ := by simp
  smulDesc c hc φ := ⟨φ.1.smul c, by
    simpa using hasGoodClosure_semialgebraicBoundedConvexUnionFamily.smul_mem hc φ.2⟩
  realize_smulDesc c _ φ := by simp
  addDesc φ ψ := ⟨φ.1.add ψ.1, by
    simpa using hasGoodClosure_semialgebraicBoundedConvexUnionFamily.add_mem φ.2 ψ.2⟩
  realize_addDesc φ ψ := by simp
  posGeomJoinDesc φ ψ := ⟨φ.1.posGeomJoin ψ.1, by
    simpa using hasGoodClosure_semialgebraicBoundedConvexUnionFamily.posGeomJoin_mem φ.2 ψ.2⟩
  realize_posGeomJoinDesc φ ψ := by simp
  convDesc φ := ⟨φ.1.convexHull, by
    simpa using hasGoodClosure_semialgebraicBoundedConvexUnionFamily.convexHull_mem φ.2⟩
  realize_convDesc φ := by simp

end EffectiveInstances
end CanonicalFamilies

/-! ### 4. Polytope relative interiors from singletons and minimality of $\mathcal{B}_4$ -/

/-- Every singleton subset `{v}` belongs to `hemihedraUnionFamily V`. -/
theorem singleton_mem_hemihedraUnionFamily {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) : ({v} : Set V) ∈ hemihedraUnionFamily V :=
  ⟨{{v}}, fun _ h ↦ Finset.mem_singleton.mp h ▸ isHemihedron_singleton v, by simp⟩

section HemihedraMinimality
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- For any nonempty finite point set `s : Finset V`, the positive geometric join of the singletons
`{v}` (`v ∈ s`) equals the intrinsic interior (`relint`) of `convexHull ℝ (s : Set V)`. -/
theorem finsetPosGeomJoin_singleton_eq_intrinsicInterior_convexHull {s : Finset V}
    (hs : s.Nonempty) :
    finsetPosGeomJoin s (fun v ↦ ({v} : Set V)) =
      intrinsicInterior ℝ (convexHull ℝ (s : Set V)) := by
  classical
  set P : Set V := convexHull ℝ (s : Set V)
  have hPconv : Convex ℝ P := convex_convexHull ℝ (s : Set V)
  obtain ⟨v₀, hv₀⟩ := id hs
  have hPne : P.Nonempty := ⟨v₀, subset_convexHull ℝ _ hv₀⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨-, w, hw0, hw1, a, ha, rfl⟩ := mem_finsetPosGeomJoin_iff.mp hx
    have hxa : ∑ v ∈ s, w v • a v = ∑ v ∈ s, w v • v :=
      Finset.sum_congr rfl fun v hv ↦ by rw [mem_singleton_iff.mp (ha v hv)]
    rw [hxa]
    obtain ⟨p, hpint⟩ := hPne.intrinsicInterior hPconv
    obtain ⟨u, hu0, hu1, hp_eq⟩ := Finset.mem_convexHull'.mp (intrinsicInterior_subset hpint)
    let wmin : ℝ := s.inf' hs w
    have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff hs).mpr hw0
    let t : ℝ := min (1 / 2) (wmin / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (half_pos hwmin_pos)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have htu_le (v : V) (hv : v ∈ s) : t * u v ≤ w v := by
      have huv1 : u v ≤ 1 := hu1 ▸ Finset.single_le_sum (fun y hy ↦ hu0 y hy) hv
      have htw : t ≤ wmin / 2 := min_le_right _ _
      have hwm : wmin ≤ w v := Finset.inf'_le w hv
      nlinarith
    let q : V := ∑ v ∈ s, ((w v - t * u v) / (1 - t)) • v
    have hqP : q ∈ P := Finset.mem_convexHull'.mpr
      ⟨fun v ↦ (w v - t * u v) / (1 - t),
        fun v hv ↦ div_nonneg (sub_nonneg.mpr (htu_le v hv)) h1t.le,
        by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hw1, hu1, mul_one, mul_inv_cancel₀ h1t.ne'],
        rfl⟩
    refine hPconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hpint (subset_intrinsicClosure hqP) ⟨t, 1 - t, ht0, h1t, add_sub_cancel t 1, ?_⟩
    rw [← hp_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul, mul_div_cancel₀ _ h1t.ne', add_sub_cancel]
  · have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    let c : V := ∑ v ∈ s, (s.card : ℝ)⁻¹ • v
    have hcP : c ∈ P := Finset.mem_convexHull'.mpr
      ⟨fun _ ↦ (s.card : ℝ)⁻¹, fun _ _ ↦ inv_nonneg.mpr hcard.le,
        by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'], rfl⟩
    have hvdir : x - c ∈ (affineSpan ℝ P).direction := by
      simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P (intrinsicInterior_subset hx))
          (subset_affineSpan ℝ P hcP)
    obtain ⟨ε, hεP, hεpos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hvdir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace hεpos : 0 < ε := mem_Ioi.mp hεpos
    obtain ⟨u, hu0, hu1, hy_eq⟩ := Finset.mem_convexHull'.mp hεP
    have h1ε : 0 < 1 + ε := by linarith
    refine mem_finsetPosGeomJoin_iff.mpr
      ⟨hs, fun v ↦ (ε / (1 + ε)) * (s.card : ℝ)⁻¹ + (1 / (1 + ε)) * u v,
        fun v hv ↦ add_pos_of_pos_of_nonneg (mul_pos (div_pos hεpos h1ε) (inv_pos.mpr hcard))
          (mul_nonneg (div_nonneg zero_le_one h1ε.le) (hu0 v hv)),
        by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, mul_one, Finset.sum_const,
            nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', mul_one, ← add_div, add_comm ε 1,
            div_self h1ε.ne'],
        id, fun v _ ↦ rfl, ?_⟩
    have hx_comb : (ε / (1 + ε)) • c + (1 / (1 + ε)) • (x + ε • (x - c)) = x := by
      match_scalars <;> field_simp; ring
    conv_rhs => rw [← hx_comb, ← hy_eq]
    simp only [c, id_eq, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, add_smul]

/-- **Minimality of $\mathcal{B}_4$**: `hemihedraUnionFamily V` is contained in every family `ℬ`
having `HasGoodClosure` and containing every singleton subset of `V`. -/
theorem hemihedraUnionFamily_subset_of_hasGoodClosure {ℬ : Set (Set V)}
    (hℬ : HasGoodClosure ℬ) (hsing : ∀ v : V, ({v} : Set V) ∈ ℬ) :
    hemihedraUnionFamily V ⊆ ℬ := by
  rintro S ⟨C, hC, rfl⟩
  refine hℬ.biUnion_mem fun h hh ↦ ?_
  obtain ⟨-, Q, hQ, rfl⟩ := isHemihedron_iff.mp (hC h hh)
  refine hℬ.biUnion_mem fun q hq ↦ ?_
  obtain ⟨s, rfl⟩ := isPolytope_iff.mp (hQ q hq)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hℬ.empty_mem
  · rw [← finsetPosGeomJoin_singleton_eq_intrinsicInterior_convexHull hs]
    exact hℬ.finsetPosGeomJoin_mem fun v _ ↦ hsing v

end HemihedraMinimality

end Convex
end Papers.arxiv_2608_07794
