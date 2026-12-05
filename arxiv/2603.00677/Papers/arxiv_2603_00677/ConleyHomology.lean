module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00677.PosetTopology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.LinearAlgebra.Dimension.Subsingleton
import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# Order-Complex Relative Homology and Homological Conley Index

This module formalizes the order-complex chain complex, relative homology, homological Conley
index, and motif Betti-number computations on partial orders:

1. Ordered simplices `Papers.arxiv_2603_00677.PosetSimplex` and relative simplices
   `Papers.arxiv_2603_00677.PosetRelSimplex`, face maps
   `Papers.arxiv_2603_00677.PosetSimplex.face`, relative boundary operators
   `Papers.arxiv_2603_00677.posetRelBoundary`, and the chain-complex identity
   $\partial_k \circ \partial_{k+1} = 0$.
2. Relative and absolute order-complex chain complexes
   `Papers.arxiv_2603_00677.posetRelChainComplex` and
   `Papers.arxiv_2603_00677.posetChainComplex` in `ModuleCat R`, together with the canonical
   short exact sequence `Papers.arxiv_2603_00677.posetRelChainShortComplex` for $Y \subseteq Z$.
3. Relative homology `Papers.arxiv_2603_00677.posetRelHomology`, the homological Conley index
   `Papers.arxiv_2603_00677.conleyIndex`, and Conley Betti numbers
   `Papers.arxiv_2603_00677.conleyBetti` over a field.
4. Vanishing criteria from strict-chain bounds and explicit evaluations for minimal singletons,
   elementary collapsible vertex-edge pairs, and isolated height-$1$ edges.

## Main declarations

- `Papers.arxiv_2603_00677.PosetSimplex`, `Papers.arxiv_2603_00677.PosetRelSimplex`,
  `Papers.arxiv_2603_00677.PosetSimplex.face`,
  `Papers.arxiv_2603_00677.PosetSimplex.face_apply`,
  `Papers.arxiv_2603_00677.PosetSimplex.face_face`: order-complex simplices and face laws.
- `Papers.arxiv_2603_00677.posetRelProjectSingle`,
  `Papers.arxiv_2603_00677.posetRelBoundary`, `Papers.arxiv_2603_00677.posetRelBoundary_def`,
  `Papers.arxiv_2603_00677.posetRelBoundary_single`,
  `Papers.arxiv_2603_00677.posetRelBoundary_comp_posetRelBoundary`: relative boundary operator.
- `Papers.arxiv_2603_00677.posetRelChainComplex`,
  `Papers.arxiv_2603_00677.posetRelChainComplex_X`,
  `Papers.arxiv_2603_00677.posetRelChainComplex_d`,
  `Papers.arxiv_2603_00677.posetChainComplex`,
  `Papers.arxiv_2603_00677.posetChainComplex_def`,
  `Papers.arxiv_2603_00677.posetSimplexIncl`,
  `Papers.arxiv_2603_00677.posetChainInclusion`,
  `Papers.arxiv_2603_00677.posetRelChainQuotient`,
  `Papers.arxiv_2603_00677.posetRelChainShortComplex`,
  `Papers.arxiv_2603_00677.shortExact_posetRelChainShortComplex`: chain complexes and short
  exact sequence for $Y \subseteq Z$.
- `Papers.arxiv_2603_00677.posetRelHomology`, `Papers.arxiv_2603_00677.posetRelHomology_def`,
  `Papers.arxiv_2603_00677.conleyIndex`, `Papers.arxiv_2603_00677.conleyIndex_def`,
  `Papers.arxiv_2603_00677.conleyBetti`, `Papers.arxiv_2603_00677.conleyBetti_def`,
  `Papers.arxiv_2603_00677.subsingleton_posetRelHomology_of_isEmpty`,
  `Papers.arxiv_2603_00677.conleyIndex_subsingleton_of_forall_not_strictMono`,
  `Papers.arxiv_2603_00677.conleyBetti_eq_zero_of_forall_not_strictMono`: relative homology,
  Conley index, Conley Betti numbers, and chain-length vanishing criteria.
- `Papers.arxiv_2603_00677.conleyIndexSingletonZeroLinearEquiv`,
  `Papers.arxiv_2603_00677.nontrivial_conleyIndex_singleton_zero`,
  `Papers.arxiv_2603_00677.subsingleton_conleyIndex_singleton_succ`,
  `Papers.arxiv_2603_00677.conleyBetti_singleton_zero`,
  `Papers.arxiv_2603_00677.conleyBetti_singleton_one`,
  `Papers.arxiv_2603_00677.subsingleton_conleyIndex_collapsiblePair`,
  `Papers.arxiv_2603_00677.conleyBetti_collapsiblePair_eq_zero`,
  `Papers.arxiv_2603_00677.subsingleton_conleyIndex_isolatedEdge_zero`,
  `Papers.arxiv_2603_00677.conleyIndexIsolatedEdgeOneLinearEquiv`,
  `Papers.arxiv_2603_00677.nontrivial_conleyIndex_isolatedEdge_one`,
  `Papers.arxiv_2603_00677.subsingleton_conleyIndex_isolatedEdge_add_two`,
  `Papers.arxiv_2603_00677.conleyBetti_isolatedEdge_zero`,
  `Papers.arxiv_2603_00677.conleyBetti_isolatedEdge_one`: minimal singleton, collapsible pair,
  and isolated height-$1$ edge Conley index and Betti computations.

## Source correspondence

- Source file: `main.tex` (`arXiv:2603.00677v1`).
- Definition (Conley index, lines 486 and 562--570):
  `Papers.arxiv_2603_00677.PosetSimplex`, `Papers.arxiv_2603_00677.PosetRelSimplex`,
  `Papers.arxiv_2603_00677.posetRelBoundary`,
  `Papers.arxiv_2603_00677.posetRelChainComplex`,
  `Papers.arxiv_2603_00677.posetChainComplex`,
  `Papers.arxiv_2603_00677.posetRelChainShortComplex`,
  `Papers.arxiv_2603_00677.shortExact_posetRelChainShortComplex`,
  `Papers.arxiv_2603_00677.posetRelHomology`, `Papers.arxiv_2603_00677.conleyIndex`,
  `Papers.arxiv_2603_00677.conleyBetti`.
- `\label{ex:construction}`, `\label{fig:Mgraph-example}` (Conley index and Betti-number motif
  computations, lines 1666--1688):
  `Papers.arxiv_2603_00677.conleyIndexSingletonZeroLinearEquiv`,
  `Papers.arxiv_2603_00677.conleyBetti_singleton_zero`,
  `Papers.arxiv_2603_00677.conleyBetti_singleton_one`,
  `Papers.arxiv_2603_00677.subsingleton_conleyIndex_collapsiblePair`,
  `Papers.arxiv_2603_00677.conleyBetti_collapsiblePair_eq_zero`,
  `Papers.arxiv_2603_00677.conleyIndexIsolatedEdgeOneLinearEquiv`,
  `Papers.arxiv_2603_00677.conleyBetti_isolatedEdge_zero`,
  `Papers.arxiv_2603_00677.conleyBetti_isolatedEdge_one`.
-/

public section

namespace Papers.arxiv_2603_00677

open CategoryTheory OrderDual Relation Set
open scoped Finset

/-! ### Order-complex relative homology and homological Conley index -/

section OrderComplexAndConleyIndex

variable {X : Type*} [PartialOrder X]

/-- Ordered $k$-simplices of the order complex of $Z \subseteq X$: strict chains in $Z$. -/
abbrev PosetSimplex (Z : Set X) (k : ℕ) : Type _ :=
  {c : Fin (k + 1) → X // StrictMono c ∧ ∀ i, c i ∈ Z}

/-- Relative ordered $k$-simplices of $(Z, Y)$: strict chains in $Z$ not wholly contained in
$Y$. -/
abbrev PosetRelSimplex (Z Y : Set X) (k : ℕ) : Type _ :=
  {c : Fin (k + 1) → X // StrictMono c ∧ (∀ i, c i ∈ Z) ∧ ¬ ∀ i, c i ∈ Y}

/-- The $j$-th face of an ordered $(k + 1)$-simplex in $Z$. -/
def PosetSimplex.face {Z : Set X} {k : ℕ} (c : PosetSimplex Z (k + 1)) (j : Fin (k + 2)) :
    PosetSimplex Z k :=
  ⟨c.1 ∘ j.succAbove, c.2.1.comp (Fin.strictMono_succAbove j), fun i ↦ c.2.2 (j.succAbove i)⟩

/-- Evaluation of the $j$-th face of an ordered simplex on index `i`. -/
@[simp] theorem PosetSimplex.face_apply {Z : Set X} {k : ℕ} (c : PosetSimplex Z (k + 1))
    (j : Fin (k + 2)) (i : Fin (k + 1)) : (c.face j).1 i = c.1 (j.succAbove i) := by rfl

/-- Simplicial face identity $d_i (d_{j+1} c) = d_j (d_i c)$ for $i \le j$. -/
theorem PosetSimplex.face_face {Z : Set X} {k : ℕ} (c : PosetSimplex Z (k + 2))
    {i j : Fin (k + 2)} (hij : i ≤ j) : (c.face j.succ).face i = (c.face i.castSucc).face j := by
  apply Subtype.ext; funext m; have := m.2; have := i.2; have := j.2
  exact congrArg c.1 <| Fin.ext <| by
    simp only [Fin.succAbove, Fin.lt_def, Fin.le_def, Fin.val_castSucc, apply_ite Fin.val,
      Fin.val_succ] at hij ⊢; split_ifs <;> omega

/-- Projection of `c : PosetSimplex Z k` to `PosetRelSimplex Z Y k →₀ R`. -/
noncomputable def posetRelProjectSingle (R : Type*) [Ring R] {Z Y : Set X} {k : ℕ}
    (c : PosetSimplex Z k) : PosetRelSimplex Z Y k →₀ R := by
  classical
  exact if h : ¬ ∀ i, c.1 i ∈ Y then Finsupp.single ⟨c.1, c.2.1, c.2.2, h⟩ 1 else 0

/-- Evaluation of `posetRelProjectSingle` when `c` is not wholly contained in `Y`. -/
theorem posetRelProjectSingle_of_not_forall (R : Type*) [Ring R] {Z Y : Set X} {k : ℕ}
    {c : PosetSimplex Z k} (h : ¬ ∀ i, c.1 i ∈ Y) :
    posetRelProjectSingle R (Y := Y) c = Finsupp.single ⟨c.1, c.2.1, c.2.2, h⟩ 1 := by
  classical exact dite_eq_left h

/-- Evaluation of `posetRelProjectSingle` when `c` lies entirely in `Y`. -/
@[simp] theorem posetRelProjectSingle_of_forall (R : Type*) [Ring R] {Z Y : Set X} {k : ℕ}
    {c : PosetSimplex Z k} (h : ∀ i, c.1 i ∈ Y) :
    posetRelProjectSingle R (Y := Y) c = 0 := by
  classical exact dite_eq_right (not_not.mpr h)

/-- Alternating boundary operator $\partial_k : C_{k+1}(Z, Y; R) \to C_k(Z, Y; R)$. -/
noncomputable def posetRelBoundary (R : Type*) [Ring R] (Z Y : Set X) (k : ℕ) :
    (PosetRelSimplex Z Y (k + 1) →₀ R) →ₗ[R] (PosetRelSimplex Z Y k →₀ R) :=
  Finsupp.linearCombination R fun c ↦ ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) •
    posetRelProjectSingle R (Y := Y) (PosetSimplex.face ⟨c.1, c.2.1, c.2.2.1⟩ j)

/-- Definitional equation for `posetRelBoundary`. -/
theorem posetRelBoundary_def (R : Type*) [Ring R] (Z Y : Set X) (k : ℕ) :
    posetRelBoundary R Z Y k = Finsupp.linearCombination R fun c ↦ ∑ j : Fin (k + 2),
      (-1 : R) ^ (j : ℕ) •
        posetRelProjectSingle R (Y := Y) (PosetSimplex.face ⟨c.1, c.2.1, c.2.2.1⟩ j) := by rfl

/-- Action of `posetRelBoundary` on a basis element `Finsupp.single c r`. -/
@[simp] theorem posetRelBoundary_single (R : Type*) [Ring R] {Z Y : Set X} {k : ℕ}
    (c : PosetRelSimplex Z Y (k + 1)) (r : R) :
    posetRelBoundary R Z Y k (Finsupp.single c r) = r • ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) •
      posetRelProjectSingle R (Y := Y) (PosetSimplex.face ⟨c.1, c.2.1, c.2.2.1⟩ j) :=
  Finsupp.linearCombination_single R r c

private theorem posetRelBoundary_projectSingle (R : Type*) [Ring R] {Z Y : Set X} {k : ℕ}
    (c : PosetSimplex Z (k + 1)) :
    posetRelBoundary R Z Y k (posetRelProjectSingle R (Y := Y) c) =
      ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) • posetRelProjectSingle R (Y := Y) (c.face j) := by
  by_cases hc : ¬ ∀ i, c.1 i ∈ Y
  · rw [posetRelProjectSingle_of_not_forall R hc, posetRelBoundary_single, one_smul]
  · push Not at hc
    rw [posetRelProjectSingle_of_forall R hc, map_zero]; symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [posetRelProjectSingle_of_forall R fun i ↦ hc (j.succAbove i), smul_zero]

private theorem neg_one_pow_ring_smul_eq_zsmul {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (n : ℕ) (m : M) : (-1 : R) ^ n • m = (-1 : ℤ) ^ n • m := by
  rw [← show (((-1 : ℤ) ^ n : ℤ) : R) = (-1 : R) ^ n by simp, Int.cast_smul_eq_zsmul]

/-- The relative boundary satisfies $\partial_k \circ \partial_{k+1} = 0$ for all $Y, Z$. -/
@[simp] theorem posetRelBoundary_comp_posetRelBoundary (R : Type*) [Ring R] (Z Y : Set X)
    (k : ℕ) : posetRelBoundary R Z Y k ∘ₗ posetRelBoundary R Z Y (k + 1) = 0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  change posetRelBoundary R Z Y k (posetRelBoundary R Z Y (k + 1) (Finsupp.single c 1)) = 0
  rw [posetRelBoundary_single, one_smul, map_sum]
  let c₀ : PosetSimplex Z (k + 2) := ⟨c.1, c.2.1, c.2.2.1⟩
  simp_rw [map_smul, posetRelBoundary_projectSingle, neg_one_pow_ring_smul_eq_zsmul]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ posetRelProjectSingle R (Y := Y) ((c₀.face i).face j))
    (fun i j hij ↦ by rw [PosetSimplex.face_face c₀ hij])

/-- Relative chain complex $C_*(Z, Y; R)$ of $(Z, Y)$ in `ModuleCat R`. -/
@[expose] noncomputable def posetRelChainComplex (R : Type*) [Ring R] (Z Y : Set X) :
    ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of R (PosetRelSimplex Z Y k →₀ R))
    (fun k ↦ ModuleCat.ofHom (posetRelBoundary R Z Y k))
    (fun k ↦ ModuleCat.hom_ext (posetRelBoundary_comp_posetRelBoundary R Z Y k))

/-- Degree-$k$ module of the relative order-complex chain complex. -/
@[simp] theorem posetRelChainComplex_X (R : Type*) [Ring R] (Z Y : Set X) (k : ℕ) :
    (posetRelChainComplex R Z Y).X k = ModuleCat.of R (PosetRelSimplex Z Y k →₀ R) := by rfl

/-- Differential from degree $k + 1$ to degree $k$ in `posetRelChainComplex`. -/
@[simp] theorem posetRelChainComplex_d (R : Type*) [Ring R] (Z Y : Set X) (k : ℕ) :
    (posetRelChainComplex R Z Y).d (k + 1) k = ModuleCat.ofHom (posetRelBoundary R Z Y k) := by
  dsimp only [posetRelChainComplex]; exact ChainComplex.of_d _ _ k

/-- Absolute chain complex $C_*(Z; R) := C_*(Z, \emptyset; R)$ of $Z$. -/
noncomputable abbrev posetChainComplex (R : Type*) [Ring R] (Z : Set X) :
    ChainComplex (ModuleCat R) ℕ := posetRelChainComplex R Z ∅

/-- Definitional identification of `posetChainComplex` with `posetRelChainComplex R Z ∅`. -/
theorem posetChainComplex_def (R : Type*) [Ring R] (Z : Set X) :
    posetChainComplex R Z = posetRelChainComplex R Z ∅ := by rfl

/-- Inclusion of $(Y, \emptyset)$-simplices into $(Z, \emptyset)$-simplices for
$Y \subseteq Z$. -/
def posetSimplexIncl {Y Z : Set X} (hYZ : Y ⊆ Z) (k : ℕ)
    (c : PosetRelSimplex Y ∅ k) : PosetRelSimplex Z ∅ k :=
  ⟨c.1, c.2.1, fun i ↦ hYZ (c.2.2.1 i), c.2.2.2⟩

/-- Underlying chain evaluation of `posetSimplexIncl`. -/
@[simp] theorem posetSimplexIncl_apply {Y Z : Set X} (hYZ : Y ⊆ Z) (k : ℕ)
    (c : PosetRelSimplex Y ∅ k) (i : Fin (k + 1)) :
    (posetSimplexIncl hYZ k c).1 i = c.1 i := by rfl

private noncomputable def posetChainInclMap (R : Type*) [Ring R] {Y Z : Set X} (hYZ : Y ⊆ Z)
    (k : ℕ) : (PosetRelSimplex Y ∅ k →₀ R) →ₗ[R] (PosetRelSimplex Z ∅ k →₀ R) :=
  Finsupp.linearCombination R fun c ↦ Finsupp.single (posetSimplexIncl hYZ k c) 1

private noncomputable def posetRelQuotMap (R : Type*) [Ring R] (Z Y : Set X) (k : ℕ) :
    (PosetRelSimplex Z ∅ k →₀ R) →ₗ[R] (PosetRelSimplex Z Y k →₀ R) :=
  Finsupp.linearCombination R fun c ↦ posetRelProjectSingle R (Y := Y) ⟨c.1, c.2.1, c.2.2.1⟩

private theorem posetRelQuotMap_comp_inclMap (R : Type*) [Ring R] {Y Z : Set X} (hYZ : Y ⊆ Z)
    (k : ℕ) : posetRelQuotMap R Z Y k ∘ₗ posetChainInclMap R hYZ k = 0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  change posetRelQuotMap R Z Y k (posetChainInclMap R hYZ k (Finsupp.single c 1)) = 0
  simp only [posetChainInclMap, posetRelQuotMap, Finsupp.linearCombination_single, one_smul]
  exact posetRelProjectSingle_of_forall R c.2.2.1

/-- Chain map $C_*(Y; R) \longrightarrow C_*(Z; R)$ induced by $Y \subseteq Z$. -/
noncomputable def posetChainInclusion (R : Type*) [Ring R] {Y Z : Set X} (hYZ : Y ⊆ Z) :
    posetChainComplex R Y ⟶ posetChainComplex R Z :=
  ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (posetChainInclMap R hYZ k)) fun k ↦ by
    rw [posetRelChainComplex_d, posetRelChainComplex_d]
    apply ModuleCat.hom_ext; refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    change posetRelBoundary R Z ∅ k (posetChainInclMap R hYZ (k + 1) (Finsupp.single c 1)) =
      posetChainInclMap R hYZ k (posetRelBoundary R Y ∅ k (Finsupp.single c 1))
    simp only [posetChainInclMap, Finsupp.linearCombination_single, one_smul,
      posetRelBoundary_single, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    rw [posetRelProjectSingle_of_not_forall R (Y := ∅) fun h ↦ h 0,
      posetRelProjectSingle_of_not_forall R (Y := ∅) fun h ↦ h 0,
      Finsupp.linearCombination_single, one_smul]
    rfl

/-- Quotient chain map $C_*(Z; R) \longrightarrow C_*(Z, Y; R)$. -/
noncomputable def posetRelChainQuotient (R : Type*) [Ring R] (Z Y : Set X) :
    posetChainComplex R Z ⟶ posetRelChainComplex R Z Y :=
  ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (posetRelQuotMap R Z Y k)) fun k ↦ by
    rw [posetRelChainComplex_d, posetRelChainComplex_d]
    apply ModuleCat.hom_ext; refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    change posetRelBoundary R Z Y k (posetRelQuotMap R Z Y (k + 1) (Finsupp.single c 1)) =
      posetRelQuotMap R Z Y k (posetRelBoundary R Z ∅ k (Finsupp.single c 1))
    simp only [posetRelQuotMap, Finsupp.linearCombination_single, one_smul,
      posetRelBoundary_projectSingle, posetRelBoundary_single, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    rw [posetRelProjectSingle_of_not_forall R (Y := ∅) fun h ↦ h 0,
      Finsupp.linearCombination_single, one_smul]

/-- Short complex $0 \to C_*(Y; R) \to C_*(Z; R) \to C_*(Z, Y; R) \to 0$ for $Y \subseteq Z$. -/
noncomputable def posetRelChainShortComplex (R : Type*) [Ring R] {Y Z : Set X} (hYZ : Y ⊆ Z) :
    ShortComplex (ChainComplex (ModuleCat R) ℕ) :=
  ShortComplex.mk (posetChainInclusion R hYZ) (posetRelChainQuotient R Z Y) <| by
    apply HomologicalComplex.hom_ext; intro k; apply ModuleCat.hom_ext
    exact posetRelQuotMap_comp_inclMap R hYZ k

/-- For $Y \subseteq Z$, $0 \to C_*(Y; R) \to C_*(Z; R) \to C_*(Z, Y; R) \to 0$ is short exact. -/
theorem shortExact_posetRelChainShortComplex (R : Type*) [Ring R] {Y Z : Set X} (hYZ : Y ⊆ Z) :
    (posetRelChainShortComplex R hYZ).ShortExact := by
  classical
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k ↦ ?_
  let ik := posetChainInclMap R hYZ k; let pk := posetRelQuotMap R Z Y k
  let rk : (PosetRelSimplex Z ∅ k →₀ R) →ₗ[R] (PosetRelSimplex Y ∅ k →₀ R) :=
    Finsupp.linearCombination R fun c ↦
      if h : ∀ i, c.1 i ∈ Y then Finsupp.single ⟨c.1, c.2.1, h, c.2.2.2⟩ 1 else 0
  let sk : (PosetRelSimplex Z Y k →₀ R) →ₗ[R] (PosetRelSimplex Z ∅ k →₀ R) :=
    Finsupp.linearCombination R fun c ↦ Finsupp.single ⟨c.1, c.2.1, c.2.2.1, fun h ↦ h 0⟩ 1
  have hri : ∀ x, rk (ik x) = x := by
    suffices h : rk ∘ₗ ik = LinearMap.id from fun x ↦ congr($h x)
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    change rk (ik (Finsupp.single c 1)) = Finsupp.single c 1
    simp only [ik, posetChainInclMap, rk, Finsupp.linearCombination_single, one_smul]
    exact dite_eq_left c.2.2.1
  have hps : ∀ y, pk (sk y) = y := by
    suffices h : pk ∘ₗ sk = LinearMap.id from fun y ↦ congr($h y)
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    change pk (sk (Finsupp.single c 1)) = Finsupp.single c 1
    simp only [pk, posetRelQuotMap, sk, Finsupp.linearCombination_single, one_smul]
    exact posetRelProjectSingle_of_not_forall R c.2.2.2
  refine ModuleCat.shortComplex_shortExact _ (fun y ↦ ⟨fun hy ↦ ⟨rk y, ?_⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ congr($(posetRelQuotMap_comp_inclMap R hYZ k) x)⟩)
    (Function.LeftInverse.injective hri) (Function.RightInverse.surjective hps)
  let y' : PosetRelSimplex Z ∅ k →₀ R := y; change ik (rk y') = y'
  have hy_coeff : ∀ c : PosetRelSimplex Z ∅ k, (¬ ∀ i, c.1 i ∈ Y) → y' c = 0 := fun c hc ↦ by
    let c' : PosetRelSimplex Z Y k := ⟨c.1, c.2.1, c.2.2.1, hc⟩; have hp0 : pk y' = 0 := hy
    rw [← show pk y' c' = y' c by
      rw [← Finsupp.sum_single y', map_finsuppSum, Finsupp.sum_apply]
      simp_rw [pk, posetRelQuotMap, Finsupp.linearCombination_single]
      rw [Finsupp.sum, Finset.sum_eq_single c]
      · rw [posetRelProjectSingle_of_not_forall R hc]; simp [c']
      · intro b _ hbc; by_cases hb : ¬ ∀ i, b.1 i ∈ Y
        · rw [posetRelProjectSingle_of_not_forall R hb]
          let b' : PosetRelSimplex Z Y k := ⟨b.1, b.2.1, b.2.2.1, hb⟩
          simp [b', show b' ≠ c' from fun heq ↦ hbc (Subtype.ext congr(($heq).1))]
        · push Not at hb; rw [posetRelProjectSingle_of_forall R hb]; simp
      · intro hc0; rw [Finsupp.notMem_support_iff.mp hc0]; simp, hp0, Finsupp.zero_apply]
  have hsum := Finsupp.sum_single y'
  calc ik (rk y') = ik (rk (y'.sum Finsupp.single)) := by conv_lhs => rw [← hsum]
    _ = y'.sum fun c r ↦ ik (rk (Finsupp.single c r)) := by rw [map_finsuppSum, map_finsuppSum]
    _ = y'.sum Finsupp.single := Finset.sum_congr rfl fun c hc ↦ by
        dsimp only; have hcY : ∀ i, c.1 i ∈ Y := by
          by_contra hnot; exact Finsupp.mem_support_iff.mp hc (hy_coeff c hnot)
        rw [show Finsupp.single c (y' c) = y' c • Finsupp.single c 1 by simp, rk.map_smul,
          ik.map_smul]
        simp only [rk, ik, posetChainInclMap, Finsupp.linearCombination_single, one_smul]
        rw [dite_eq_left hcY, Finsupp.linearCombination_single, one_smul]
        simp [posetSimplexIncl]
    _ = y' := hsum

/-- Relative order-complex homology $H_k(Z, Y; R) := H_k(C_*(Z, Y; R))$. -/
noncomputable def posetRelHomology (R : Type*) [Ring R] (Z Y : Set X) (k : ℕ) : ModuleCat R :=
  (posetRelChainComplex R Z Y).homology k

/-- Definitional equation for `posetRelHomology`. -/
theorem posetRelHomology_def (R : Type*) [Ring R] (Z Y : Set X) (k : ℕ) :
    posetRelHomology R Z Y k = (posetRelChainComplex R Z Y).homology k := by rfl

/-- Homological Conley index $CH_k(M; R) := H_k(\mathrm{cl}(M), \mathrm{mo}(M); R)$. -/
noncomputable def conleyIndex (R : Type*) [Ring R] (M : Set X) (k : ℕ) : ModuleCat R :=
  posetRelHomology R (posetClosure M) (posetMouth M) k

/-- Definitional equation for `conleyIndex`. -/
theorem conleyIndex_def (R : Type*) [Ring R] (M : Set X) (k : ℕ) :
    conleyIndex R M k = posetRelHomology R (posetClosure M) (posetMouth M) k := by rfl

/-- $k$-th Conley Betti number $\beta_k(M; K) := \dim_K CH_k(M; K)$ over a field $K$. -/
noncomputable def conleyBetti (K : Type*) [Field K] (M : Set X) (k : ℕ) : ℕ :=
  Module.finrank K (conleyIndex K M k)

/-- Definitional equation for `conleyBetti`. -/
theorem conleyBetti_def (K : Type*) [Field K] (M : Set X) (k : ℕ) :
    conleyBetti K M k = Module.finrank K (conleyIndex K M k) := by rfl

private noncomputable def posetRelHomologyZeroLinearEquiv (R : Type*) [Ring R] (Z Y : Set X) :
    (posetRelHomology R Z Y 0 : Type _) ≃ₗ[R]
      ((PosetRelSimplex Z Y 0 →₀ R) ⧸ LinearMap.range (posetRelBoundary R Z Y 0)) := by
  let K := posetRelChainComplex R Z Y
  rw [posetRelHomology_def]
  exact (K.isoHomologyι₀ ≪≫ K.opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    (K.sc' 1 0 0).moduleCatOpcyclesIso ≪≫ (Submodule.quotEquivOfEq _ _ (by
      change LinearMap.range (K.d 1 0).hom = _; rw [posetRelChainComplex_d]; rfl)).toModuleIso
    ).toLinearEquiv

private noncomputable def posetRelHomologySuccLinearEquivOfIsEmpty (R : Type*) [Ring R]
    (Z Y : Set X) (k : ℕ) [IsEmpty (PosetRelSimplex Z Y (k + 2))] :
    (posetRelHomology R Z Y (k + 1) : Type _) ≃ₗ[R] LinearMap.ker (posetRelBoundary R Z Y k) := by
  let K := posetRelChainComplex R Z Y; let S := K.sc' (k + 2) (k + 1) k
  rw [posetRelHomology_def]
  have _ : Subsingleton S.X₁ :=
    show Subsingleton (PosetRelSimplex Z Y (k + 2) →₀ R) from inferInstance
  have hbot : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim x 0, map_zero]
  exact (K.homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEqBot _ hbot ≪≫ₗ
    LinearEquiv.ofEq _ _ (congrArg LinearMap.ker <|
      show (K.d (k + 1) k).hom = _ by rw [posetRelChainComplex_d]; rfl)

/-- If `PosetRelSimplex Z Y k` is empty, then `posetRelHomology R Z Y k` is trivial. -/
theorem subsingleton_posetRelHomology_of_isEmpty (R : Type*) [Ring R] (Z Y : Set X) (k : ℕ)
    [IsEmpty (PosetRelSimplex Z Y k)] : Subsingleton (posetRelHomology R Z Y k) := by
  let K := posetRelChainComplex R Z Y
  rw [posetRelHomology_def]
  have hsub : Subsingleton (K.X k) :=
    show Subsingleton (PosetRelSimplex Z Y k →₀ R) from inferInstance
  have hzero : Limits.IsZero (K.X k) :=
    ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        rw [hsub.elim x 0, map_zero, map_zero]⟩⟩,
      fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ hsub.elim _ _⟩⟩⟩
  have hid := congrArg ModuleCat.Hom.hom
    ((HomologicalComplex.ExactAt.of_isZero hzero).isZero_homology.eq_of_src
      (𝟙 (K.homology k)) (0 : K.homology k ⟶ K.homology k))
  exact ⟨fun x y ↦ (congr($hid x)).trans (congr($hid y)).symm⟩

/-- If `posetClosure M` admits no strict `(k + 1)`-chain, then `conleyIndex R M k` is trivial. -/
theorem conleyIndex_subsingleton_of_forall_not_strictMono (R : Type*) [Ring R] (M : Set X)
    (k : ℕ) (h : ∀ c : Fin (k + 1) → X, (∀ i, c i ∈ posetClosure M) → ¬ StrictMono c) :
    Subsingleton (conleyIndex R M k) :=
  have _ : IsEmpty (PosetRelSimplex (posetClosure M) (posetMouth M) k) :=
    ⟨fun c ↦ h c.1 c.2.2.1 c.2.1⟩
  conleyIndex_def R M k ▸
    subsingleton_posetRelHomology_of_isEmpty R (posetClosure M) (posetMouth M) k

/-- Over a field `K`, if `posetClosure M` has no strict `(k + 1)`-chain,
`conleyBetti K M k = 0`. -/
theorem conleyBetti_eq_zero_of_forall_not_strictMono (K : Type*) [Field K] (M : Set X) (k : ℕ)
    (h : ∀ c : Fin (k + 1) → X, (∀ i, c i ∈ posetClosure M) → ¬ StrictMono c) :
    conleyBetti K M k = 0 := by
  have _ := conleyIndex_subsingleton_of_forall_not_strictMono K M k h
  simp [conleyBetti_def, Module.finrank, rank_subsingleton']

private def mkRelZero {Z Y : Set X} (x : X) (hxZ : x ∈ Z) (hxY : x ∉ Y) :
    PosetRelSimplex Z Y 0 :=
  ⟨fun _ ↦ x, fun _ _ h ↦ absurd h (by omega), fun _ ↦ hxZ, fun h ↦ hxY (h 0)⟩

private def mkRelOne {Z Y : Set X} {a b : X} (hab : a < b) (haZ : a ∈ Z) (hbZ : b ∈ Z)
    (hbY : b ∉ Y) : PosetRelSimplex Z Y 1 :=
  ⟨![a, b], Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hab,
    fun i ↦ by fin_cases i <;> assumption, fun h ↦ hbY (h 1)⟩

private theorem boundary_mkRelOne (R : Type*) [Ring R] {Z Y : Set X} {a b : X}
    (hab : a < b) (haZ : a ∈ Z) (hbZ : b ∈ Z) (hbY : b ∉ Y) :
    posetRelBoundary R Z Y 0 (Finsupp.single (mkRelOne hab haZ hbZ hbY) 1) =
      Finsupp.single (mkRelZero b hbZ hbY) 1 -
        posetRelProjectSingle R (Y := Y) (PosetSimplex.face
          ⟨![a, b], (mkRelOne hab haZ hbZ hbY).2.1, (mkRelOne hab haZ hbZ hbY).2.2.1⟩ 1) := by
  rw [posetRelBoundary_single, one_smul, Fin.sum_univ_two]
  have h0 : posetRelProjectSingle R (Y := Y) (PosetSimplex.face ⟨![a, b],
      (mkRelOne hab haZ hbZ hbY).2.1, (mkRelOne hab haZ hbZ hbY).2.2.1⟩ 0) =
      Finsupp.single (mkRelZero b hbZ hbY) 1 := by
    rw [posetRelProjectSingle_of_not_forall R fun h ↦ hbY (h 0)]
    congr 1; exact Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  simp [mkRelOne, h0, sub_eq_add_neg]

private theorem boundary_mkRelOne_of_mem (R : Type*) [Ring R] {Z Y : Set X} {a b : X}
    (hab : a < b) (haZ : a ∈ Z) (hbZ : b ∈ Z) (haY : a ∈ Y) (hbY : b ∉ Y) :
    posetRelBoundary R Z Y 0 (Finsupp.single (mkRelOne hab haZ hbZ hbY) 1) =
      Finsupp.single (mkRelZero b hbZ hbY) 1 := by
  rw [boundary_mkRelOne]
  rw [posetRelProjectSingle_of_forall R fun i ↦ by fin_cases i; exact haY, sub_zero]

/-- For a minimal element `v : X`, $CH_0(\{v\}; R) \simeq_R R$. -/
noncomputable def conleyIndexSingletonZeroLinearEquiv (R : Type*) [Ring R] {v : X}
    (hv : ∀ x, x ≤ v → x = v) : (conleyIndex R ({v} : Set X) 0 : Type _) ≃ₗ[R] R := by
  let Z := posetClosure ({v} : Set X); let Y := posetMouth ({v} : Set X)
  have hcl : Z = {v} := by
    ext x; simp only [Z, posetClosure_singleton, Set.mem_Iic, Set.mem_singleton_iff]
    exact ⟨hv x, fun h ↦ h.le⟩
  have hmo : Y = ∅ := by
    dsimp only [Y]; rw [posetMouth_def]
    change Z \ {v} = ∅; rw [hcl, Set.sdiff_self]
  let c₀ := mkRelZero v (hcl ▸ Set.mem_singleton v) (fun h ↦ notMem_empty v (hmo ▸ h))
  have huniq : ∀ c : PosetRelSimplex Z Y 0, c = c₀ := fun c ↦
    Subtype.ext (funext fun i ↦ Set.mem_singleton_iff.mp (hcl ▸ c.2.2.1 i))
  have _ : IsEmpty (PosetRelSimplex Z Y 1) := ⟨fun c ↦ by
    have h0 : c.1 0 ∈ ({v} : Set X) := hcl ▸ c.2.2.1 0
    have h1 : c.1 1 ∈ ({v} : Set X) := hcl ▸ c.2.2.1 1
    exact (c.2.1 (by decide : (0 : Fin 2) < 1)).ne
      ((Set.mem_singleton_iff.mp h0).trans (Set.mem_singleton_iff.mp h1).symm)⟩
  have hbot : LinearMap.range (posetRelBoundary R Z Y 0) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim x 0, map_zero]
  rw [conleyIndex_def]
  exact posetRelHomologyZeroLinearEquiv R Z Y ≪≫ₗ Submodule.quotEquivOfEqBot _ hbot ≪≫ₗ
    { toFun := fun f ↦ f c₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := Finsupp.single c₀,
      left_inv := fun f ↦ by ext c; rw [huniq c]; simp
      right_inv := fun r ↦ by simp }

/-- For a minimal element `v`, $CH_0(\{v\}; \mathbb{Z})$ is nontrivial. -/
theorem nontrivial_conleyIndex_singleton_zero {v : X} (hv : ∀ x, x ≤ v → x = v) :
    Nontrivial (conleyIndex ℤ ({v} : Set X) 0) :=
  (conleyIndexSingletonZeroLinearEquiv ℤ hv).toEquiv.nontrivial

/-- For a minimal element `v`, $CH_{k+1}(\{v\}; R)$ is trivial for all `k`. -/
theorem subsingleton_conleyIndex_singleton_succ (R : Type*) [Ring R] {v : X}
    (hv : ∀ x, x ≤ v → x = v) (k : ℕ) : Subsingleton (conleyIndex R ({v} : Set X) (k + 1)) :=
  conleyIndex_subsingleton_of_forall_not_strictMono R ({v} : Set X) (k + 1) fun c hc hmono ↦ by
    obtain ⟨_, ha0, hle0⟩ := mem_posetClosure_iff.mp (hc 0)
    obtain ⟨_, ha1, hle1⟩ := mem_posetClosure_iff.mp (hc 1)
    exact (hmono (Nat.zero_lt_succ _ : (0 : Fin (k + 2)) < 1)).ne
      ((hv _ (Set.mem_singleton_iff.mp ha0 ▸ hle0)).trans
        (hv _ (Set.mem_singleton_iff.mp ha1 ▸ hle1)).symm)

/-- Over a field `K`, a minimal singleton `{v}` has $\beta_0(\{v\}) = 1$. -/
theorem conleyBetti_singleton_zero (K : Type*) [Field K] {v : X} (hv : ∀ x, x ≤ v → x = v) :
    conleyBetti K ({v} : Set X) 0 = 1 := by
  rw [conleyBetti_def, (conleyIndexSingletonZeroLinearEquiv K hv).finrank_eq,
    CommSemiring.finrank_self]

/-- Over a field `K`, a minimal singleton `{v}` has $\beta_1(\{v\}) = 0$. -/
theorem conleyBetti_singleton_one (K : Type*) [Field K] {v : X} (hv : ∀ x, x ≤ v → x = v) :
    conleyBetti K ({v} : Set X) 1 = 0 := by
  have _ := subsingleton_conleyIndex_singleton_succ K hv 0
  simp [conleyBetti_def, Module.finrank, rank_subsingleton']

private theorem no_three_chain_of_le_edge {k : ℕ} {v w e : X}
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (c : Fin (k + 3) → X) (hc : ∀ i, c i = v ∨ c i = w ∨ c i = e) :
    ¬ StrictMono c := fun hmono ↦ by
  have h01 : c 0 < c 1 := hmono (Fin.lt_def.mpr (by simp))
  have h12 : c 1 < c 2 := hmono <| Fin.lt_def.mpr <| by
    change 1 % (k + 3) < 2 % (k + 3)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hc1 : c 1 = e := (hc 1).elim (fun h ↦ absurd ((hv _ (h ▸ h01.le)).trans h.symm) h01.ne)
    fun h ↦ h.elim (fun h ↦ absurd ((hw _ (h ▸ h01.le)).trans h.symm) h01.ne) id
  have hc2 : c 2 = e := (hc 2).elim (fun h ↦ absurd ((hv _ (h ▸ h12.le)).trans h.symm) h12.ne)
    fun h ↦ h.elim (fun h ↦ absurd ((hw _ (h ▸ h12.le)).trans h.symm) h12.ne) id
  exact h12.ne (hc1.trans hc2.symm)

private theorem two_chain_eq_of_le_edge {v w e : X}
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (c : Fin 2 → X) (hmono : StrictMono c) (hc : ∀ i, c i = v ∨ c i = w ∨ c i = e) :
    c = ![v, e] ∨ c = ![w, e] := by
  have h01 : c 0 < c 1 := hmono (by decide : (0 : Fin 2) < 1)
  have hc1 : c 1 = e := (hc 1).elim (fun h ↦ absurd ((hv _ (h ▸ h01.le)).trans h.symm) h01.ne)
    fun h ↦ h.elim (fun h ↦ absurd ((hw _ (h ▸ h01.le)).trans h.symm) h01.ne) id
  rcases hc 0 with h0 | h0 | h0
  · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, hc1])
  · exact Or.inr (funext fun i ↦ by fin_cases i <;> simp [h0, hc1])
  · exact absurd (h0.trans hc1.symm) h01.ne

private theorem bijective_posetRelBoundary_collapsiblePair (R : Type*) [Ring R] {v w e : X}
    (hve : v < e) (hwe : w < e) (hwv : w ≠ v)
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (he : ∀ x, x ≤ e → x = v ∨ x = w ∨ x = e) : Function.Bijective
      (posetRelBoundary R (posetClosure ({v, e} : Set X)) (posetMouth ({v, e} : Set X)) 0) := by
  classical
  let Z := posetClosure ({v, e} : Set X); let Y := posetMouth ({v, e} : Set X)
  have hZ : ∀ x, x ∈ Z ↔ x = v ∨ x = w ∨ x = e := fun x ↦ by
    simp only [Z, mem_posetClosure_iff, mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ha, hxa⟩ ↦ ha.elim (fun h ↦ Or.inl (hv x (h ▸ hxa))) (fun h ↦ he x (h ▸ hxa)),
      fun h ↦ h.elim (fun h ↦ ⟨x, Or.inl h, le_rfl⟩)
        (fun h ↦ h.elim (fun h ↦ ⟨e, Or.inr rfl, h ▸ hwe.le⟩) (fun h ↦ ⟨x, Or.inr h, le_rfl⟩))⟩
  have hY : ∀ x, x ∈ Y ↔ x = w := fun x ↦ by
    rw [mem_posetMouth_iff, hZ]; simp only [mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxZ, hxM⟩ ↦ hxZ.elim (fun h ↦ (hxM (Or.inl h)).elim)
      (fun h ↦ h.elim id fun h' ↦ (hxM (Or.inr h')).elim),
      fun h ↦ ⟨Or.inr (Or.inl h), fun hm ↦ hm.elim (hwv ∘ h.symm.trans) (hwe.ne ∘ h.symm.trans)⟩⟩
  let p_v := mkRelZero v ((hZ v).mpr (Or.inl rfl)) (hwv.symm ∘ (hY v).mp)
  let p_e := mkRelZero e ((hZ e).mpr (Or.inr (Or.inr rfl))) (hwe.ne.symm ∘ (hY e).mp)
  have hp_exh : ∀ c : PosetRelSimplex Z Y 0, c = p_v ∨ c = p_e := fun c ↦ by
    rcases (hZ (c.1 0)).mp (c.2.2.1 0) with h0 | h0 | h0
    · exact Or.inl (Subtype.ext (funext fun i ↦ by fin_cases i; exact h0))
    · exact (c.2.2.2 fun i ↦ by fin_cases i; exact (hY _).mpr h0).elim
    · exact Or.inr (Subtype.ext (funext fun i ↦ by fin_cases i; exact h0))
  have hp_ne : p_v ≠ p_e := fun h ↦ hve.ne congr(($h).1 0)
  let σ_ve := mkRelOne hve ((hZ v).mpr (Or.inl rfl)) ((hZ e).mpr (Or.inr (Or.inr rfl)))
    (hwe.ne.symm ∘ (hY e).mp)
  let σ_we := mkRelOne hwe ((hZ w).mpr (Or.inr (Or.inl rfl))) ((hZ e).mpr (Or.inr (Or.inr rfl)))
    (hwe.ne.symm ∘ (hY e).mp)
  have hσ_exh : ∀ c : PosetRelSimplex Z Y 1, c = σ_ve ∨ c = σ_we := fun c ↦
    (two_chain_eq_of_le_edge hv hw c.1 c.2.1 fun i ↦ (hZ _).mp (c.2.2.1 i)).imp Subtype.ext
      Subtype.ext
  have hd_ve : posetRelBoundary R Z Y 0 (Finsupp.single σ_ve 1) =
      Finsupp.single p_e 1 - Finsupp.single p_v 1 := by
    rw [boundary_mkRelOne]
    rw [posetRelProjectSingle_of_not_forall R fun h ↦ hwv.symm ((hY v).mp (h 0))]
    congr 2; exact Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  have hd_we : posetRelBoundary R Z Y 0 (Finsupp.single σ_we 1) = Finsupp.single p_e 1 :=
    boundary_mkRelOne_of_mem R hwe _ _ ((hY w).mpr rfl) _
  let invMap : (PosetRelSimplex Z Y 0 →₀ R) →ₗ[R] (PosetRelSimplex Z Y 1 →₀ R) :=
    Finsupp.linearCombination R fun c ↦
      if c = p_v then Finsupp.single σ_we 1 - Finsupp.single σ_ve 1 else Finsupp.single σ_we 1
  have hright : ∀ y, posetRelBoundary R Z Y 0 (invMap y) = y := by
    suffices h : posetRelBoundary R Z Y 0 ∘ₗ invMap = LinearMap.id from fun y ↦ congr($h y)
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    change posetRelBoundary R Z Y 0 (invMap (Finsupp.single c 1)) = Finsupp.single c 1
    rcases hp_exh c with rfl | rfl <;> simp [invMap, hp_ne.symm, hd_we, hd_ve]
  have hleft : ∀ x, invMap (posetRelBoundary R Z Y 0 x) = x := by
    suffices h : invMap ∘ₗ posetRelBoundary R Z Y 0 = LinearMap.id from fun x ↦ congr($h x)
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    change invMap (posetRelBoundary R Z Y 0 (Finsupp.single c 1)) = Finsupp.single c 1
    rcases hσ_exh c with rfl | rfl
    · rw [hd_ve, map_sub]; simp [invMap, hp_ne.symm]
    · rw [hd_we]; simp [invMap, hp_ne.symm]
  exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

/-- For an elementary collapsible pair `M = {v, e}`, `conleyIndex R {v, e} k` is trivial in all
degrees `k`. -/
theorem subsingleton_conleyIndex_collapsiblePair (R : Type*) [Ring R] {v w e : X}
    (hve : v < e) (hwe : w < e) (hwv : w ≠ v)
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (he : ∀ x, x ≤ e → x = v ∨ x = w ∨ x = e) (k : ℕ) :
    Subsingleton (conleyIndex R ({v, e} : Set X) k) := by
  let Z := posetClosure ({v, e} : Set X); let Y := posetMouth ({v, e} : Set X)
  have hZ_sub : ∀ x ∈ Z, x = v ∨ x = w ∨ x = e := fun x hx ↦ by
    obtain ⟨_, ha, hxa⟩ := mem_posetClosure_iff.mp hx
    exact (Set.mem_insert_iff.mp ha).elim (fun h ↦ Or.inl (hv x (h ▸ hxa)))
      (fun h ↦ he x (Set.mem_singleton_iff.mp h ▸ hxa))
  rcases k with _ | _ | k'
  · have htop := LinearMap.range_eq_top.mpr
      (bijective_posetRelBoundary_collapsiblePair R hve hwe hwv hv hw he).2
    have _ : Subsingleton ((PosetRelSimplex Z Y 0 →₀ R) ⧸
        LinearMap.range (posetRelBoundary R Z Y 0)) := by rw [htop]; infer_instance
    rw [conleyIndex_def]
    exact (posetRelHomologyZeroLinearEquiv R Z Y).toEquiv.subsingleton
  · have _ : IsEmpty (PosetRelSimplex Z Y 2) := ⟨fun c ↦
      no_three_chain_of_le_edge hv hw c.1 (fun i ↦ hZ_sub _ (c.2.2.1 i)) c.2.1⟩
    have hker := LinearMap.ker_eq_bot.mpr
      (bijective_posetRelBoundary_collapsiblePair R hve hwe hwv hv hw he).1
    have _ : Subsingleton (LinearMap.ker (posetRelBoundary R Z Y 0)) := by
      rw [hker]; infer_instance
    rw [conleyIndex_def]
    exact (posetRelHomologySuccLinearEquivOfIsEmpty R Z Y 0).toEquiv.subsingleton
  · exact conleyIndex_subsingleton_of_forall_not_strictMono R ({v, e} : Set X) (k' + 2)
      fun c hc ↦ no_three_chain_of_le_edge hv hw c fun i ↦ hZ_sub _ (hc i)

/-- Over a field `K`, an elementary collapsible pair `{v, e}` has $\beta_k(\{v, e\}) = 0$. -/
theorem conleyBetti_collapsiblePair_eq_zero (K : Type*) [Field K] {v w e : X}
    (hve : v < e) (hwe : w < e) (hwv : w ≠ v)
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (he : ∀ x, x ≤ e → x = v ∨ x = w ∨ x = e) (k : ℕ) :
    conleyBetti K ({v, e} : Set X) k = 0 := by
  have _ := subsingleton_conleyIndex_collapsiblePair K hve hwe hwv hv hw he k
  simp [conleyBetti_def, Module.finrank, rank_subsingleton']

private theorem isolatedEdge_closure_mouth {v w e : X} (hve : v < e) (hwe : w < e)
    (he : ∀ x, x < e → x = v ∨ x = w) :
    (∀ x, x ∈ posetClosure ({e} : Set X) ↔ x = v ∨ x = w ∨ x = e) ∧
      (∀ x, x ∈ posetMouth ({e} : Set X) ↔ x = v ∨ x = w) := by
  have hZ : ∀ x, x ∈ posetClosure ({e} : Set X) ↔ x = v ∨ x = w ∨ x = e := fun x ↦ by
    rw [mem_posetClosure_iff]; simp only [Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun hxe ↦ hxe.lt_or_eq.elim (fun hlt ↦ (he x hlt).imp id Or.inl) (Or.inr ∘ Or.inr),
      fun h ↦ h.elim (fun h ↦ h ▸ hve.le) (fun h ↦ h.elim (fun h ↦ h ▸ hwe.le) le_of_eq)⟩
  refine ⟨hZ, fun x ↦ ?_⟩; rw [mem_posetMouth_iff, hZ, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxZ, hxe⟩ ↦ hxZ.elim Or.inl fun h ↦ h.elim Or.inr (False.elim ∘ hxe),
    fun h ↦ ⟨h.imp id Or.inl, h.elim (fun h ↦ h ▸ hve.ne) (fun h ↦ h ▸ hwe.ne)⟩⟩

/-- For an isolated height-$1$ element `e` with strict predecessors `v, w`,
$CH_0(\{e\}; R) = 0$. -/
theorem subsingleton_conleyIndex_isolatedEdge_zero (R : Type*) [Ring R] {v w e : X}
    (hve : v < e) (hwe : w < e) (he : ∀ x, x < e → x = v ∨ x = w) :
    Subsingleton (conleyIndex R ({e} : Set X) 0) := by
  let Z := posetClosure ({e} : Set X); let Y := posetMouth ({e} : Set X)
  obtain ⟨hZ, hY⟩ := isolatedEdge_closure_mouth hve hwe he
  let p_e : PosetRelSimplex Z Y 0 := mkRelZero e ((hZ e).mpr (Or.inr (Or.inr rfl)))
    fun h ↦ ((hY e).mp h).elim hve.ne.symm hwe.ne.symm
  have hp_uniq : ∀ c : PosetRelSimplex Z Y 0, c = p_e := fun c ↦ by
    rcases (hZ (c.1 0)).mp (c.2.2.1 0) with h0 | h0 | h0
    · exact (c.2.2.2 fun i ↦ by fin_cases i; exact (hY _).mpr (Or.inl h0)).elim
    · exact (c.2.2.2 fun i ↦ by fin_cases i; exact (hY _).mpr (Or.inr h0)).elim
    · exact Subtype.ext (funext fun i ↦ by fin_cases i; exact h0)
  let σ_ve : PosetRelSimplex Z Y 1 := mkRelOne hve ((hZ v).mpr (Or.inl rfl))
    ((hZ e).mpr (Or.inr (Or.inr rfl))) fun h ↦ ((hY e).mp h).elim hve.ne.symm hwe.ne.symm
  have hd_ve : posetRelBoundary R Z Y 0 (Finsupp.single σ_ve 1) = Finsupp.single p_e 1 :=
    boundary_mkRelOne_of_mem R hve _ _ ((hY v).mpr (Or.inl rfl)) _
  have htop : LinearMap.range (posetRelBoundary R Z Y 0) = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦ ⟨y p_e • Finsupp.single σ_ve 1, by
      rw [map_smul, hd_ve]; ext c; rw [hp_uniq c]; simp⟩
  have _ : Subsingleton ((PosetRelSimplex Z Y 0 →₀ R) ⧸
      LinearMap.range (posetRelBoundary R Z Y 0)) := by rw [htop]; infer_instance
  rw [conleyIndex_def]
  exact (posetRelHomologyZeroLinearEquiv R Z Y).toEquiv.subsingleton

/-- For an isolated height-$1$ element `e` with minimal predecessors `v ≠ w`,
$CH_1(\{e\}; R) \simeq_R R$. -/
noncomputable def conleyIndexIsolatedEdgeOneLinearEquiv (R : Type*) [Ring R] {v w e : X}
    (hve : v < e) (hwe : w < e) (hvw : v ≠ w)
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (he : ∀ x, x < e → x = v ∨ x = w) : (conleyIndex R ({e} : Set X) 1 : Type _) ≃ₗ[R] R := by
  let Z := posetClosure ({e} : Set X); let Y := posetMouth ({e} : Set X)
  obtain ⟨hZ, hY⟩ := isolatedEdge_closure_mouth hve hwe he
  have heY : e ∉ Y := fun h ↦ ((hY e).mp h).elim hve.ne.symm hwe.ne.symm
  let p_e : PosetRelSimplex Z Y 0 := mkRelZero e ((hZ e).mpr (Or.inr (Or.inr rfl))) heY
  let σ_ve : PosetRelSimplex Z Y 1 := mkRelOne hve ((hZ v).mpr (Or.inl rfl))
    ((hZ e).mpr (Or.inr (Or.inr rfl))) heY
  let σ_we : PosetRelSimplex Z Y 1 := mkRelOne hwe ((hZ w).mpr (Or.inr (Or.inl rfl)))
    ((hZ e).mpr (Or.inr (Or.inr rfl))) heY
  have hσ_exh : ∀ c : PosetRelSimplex Z Y 1, c = σ_ve ∨ c = σ_we := fun c ↦
    (two_chain_eq_of_le_edge hv hw c.1 c.2.1 fun i ↦ (hZ _).mp (c.2.2.1 i)).imp Subtype.ext
      Subtype.ext
  have hσ_ne : σ_ve ≠ σ_we := fun h ↦ hvw congr(($h).1 0)
  have hd_ve : posetRelBoundary R Z Y 0 (Finsupp.single σ_ve 1) = Finsupp.single p_e 1 :=
    boundary_mkRelOne_of_mem R hve _ _ ((hY v).mpr (Or.inl rfl)) _
  have hd_we : posetRelBoundary R Z Y 0 (Finsupp.single σ_we 1) = Finsupp.single p_e 1 :=
    boundary_mkRelOne_of_mem R hwe _ _ ((hY w).mpr (Or.inr rfl)) _
  have hf_decomp : ∀ f : PosetRelSimplex Z Y 1 →₀ R,
      f = f σ_ve • Finsupp.single σ_ve 1 + f σ_we • Finsupp.single σ_we 1 := fun f ↦ by
    ext c; rcases hσ_exh c with rfl | rfl <;> simp [hσ_ne, hσ_ne.symm]
  have _ : IsEmpty (PosetRelSimplex Z Y 2) := ⟨fun c ↦
    no_three_chain_of_le_edge hv hw c.1 (fun i ↦ (hZ _).mp (c.2.2.1 i)) c.2.1⟩
  rw [conleyIndex_def]
  exact posetRelHomologySuccLinearEquivOfIsEmpty R Z Y 0 ≪≫ₗ
    { toFun := fun f ↦ f.1 σ_ve, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun r ↦ ⟨r • (Finsupp.single σ_ve 1 - Finsupp.single σ_we 1), by
        rw [LinearMap.mem_ker, map_smul, map_sub, hd_ve, hd_we, sub_self, smul_zero]⟩,
      left_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext
        have hdf : posetRelBoundary R Z Y 0 f = 0 := hf
        rw [hf_decomp f, map_add, map_smul, map_smul, hd_ve, hd_we, ← add_smul] at hdf
        have hw_eq : f σ_we = -f σ_ve :=
          eq_neg_of_add_eq_zero_right (by simpa using congr($hdf p_e))
        ext c; rcases hσ_exh c with rfl | rfl <;> simp [hσ_ne, hσ_ne.symm, hw_eq]
      right_inv := fun r ↦ by simp [hσ_ne] }

/-- For an isolated height-$1$ edge `e` with minimal predecessors `v ≠ w`,
$CH_1(\{e\}; \mathbb{Z})$ is nontrivial. -/
theorem nontrivial_conleyIndex_isolatedEdge_one {v w e : X}
    (hve : v < e) (hwe : w < e) (hvw : v ≠ w)
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (he : ∀ x, x < e → x = v ∨ x = w) : Nontrivial (conleyIndex ℤ ({e} : Set X) 1) :=
  (conleyIndexIsolatedEdgeOneLinearEquiv ℤ hve hwe hvw hv hw he).toEquiv.nontrivial

/-- For an isolated height-$1$ edge `e`, $CH_{k+2}(\{e\}; R) = 0$. -/
theorem subsingleton_conleyIndex_isolatedEdge_add_two (R : Type*) [Ring R] {v w e : X}
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (he : ∀ x, x < e → x = v ∨ x = w) (k : ℕ) :
    Subsingleton (conleyIndex R ({e} : Set X) (k + 2)) :=
  conleyIndex_subsingleton_of_forall_not_strictMono R ({e} : Set X) (k + 2) fun c hc ↦
    no_three_chain_of_le_edge hv hw c fun i ↦ by
      obtain ⟨_, ha, hle⟩ := mem_posetClosure_iff.mp (hc i)
      exact (Set.mem_singleton_iff.mp ha ▸ hle).lt_or_eq.elim
        (fun hlt ↦ (he (c i) hlt).imp id Or.inl) (Or.inr ∘ Or.inr)

/-- Over a field `K`, an isolated height-$1$ edge `{e}` has $\beta_0(\{e\}) = 0$. -/
theorem conleyBetti_isolatedEdge_zero (K : Type*) [Field K] {v w e : X}
    (hve : v < e) (hwe : w < e) (he : ∀ x, x < e → x = v ∨ x = w) :
    conleyBetti K ({e} : Set X) 0 = 0 := by
  have _ := subsingleton_conleyIndex_isolatedEdge_zero K hve hwe he
  simp [conleyBetti_def, Module.finrank, rank_subsingleton']

/-- Over a field `K`, an isolated height-$1$ edge `{e}` has $\beta_1(\{e\}) = 1$. -/
theorem conleyBetti_isolatedEdge_one (K : Type*) [Field K] {v w e : X}
    (hve : v < e) (hwe : w < e) (hvw : v ≠ w)
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (he : ∀ x, x < e → x = v ∨ x = w) : conleyBetti K ({e} : Set X) 1 = 1 := by
  rw [conleyBetti_def, (conleyIndexIsolatedEdgeOneLinearEquiv K hve hwe hvw hv hw he).finrank_eq,
    CommSemiring.finrank_self]

end OrderComplexAndConleyIndex

end Papers.arxiv_2603_00677
