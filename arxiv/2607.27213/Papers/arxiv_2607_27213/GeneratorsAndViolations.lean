module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Souza, Wagner da Rocha, Carlile
   Lavor, "A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem",
   arXiv:2607.27213, https://arxiv.org/abs/2607.27213. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27213.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Finset.SymmDiff
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.SymmDiff

/-!
# Graph-Derived Generators, Labeled Violations, and Mirror Compatibility

This module formalizes Sections 4 (`generators.tex`), 5 (`violations.tex`), and the algebraic
rank and mirror-compatibility results (Lemma , Definition
, and Lemma ) of Section 6
(`results.tex`) from Souza, da Rocha, and Lavor (`arXiv:2607.27213`).

## Main declarations

- `Papers.arxiv_2607_27213.predecessorCliques`: The predecessor clique set `𝒞`.
- `Papers.arxiv_2607_27213.generatorRoots`: Root set `Gen(C)` for a predecessor clique `C`.
- `Papers.arxiv_2607_27213.coneSupport`, `Papers.arxiv_2607_27213.baseSupport`:
  Constrained branch supports of cone and base generators.
- `Papers.arxiv_2607_27213.GenIndex`: Labeled index type for cone and base generators.
- `Papers.arxiv_2607_27213.genSupport`, `Papers.arxiv_2607_27213.genClique`,
  `Papers.arxiv_2607_27213.genMask`: Support, mirror clique, and binary mask of each generator.
- `Papers.arxiv_2607_27213.coneMask_linearIndependent`: Linear independence of cone masks.
- `Papers.arxiv_2607_27213.maskMatrix`, `Papers.arxiv_2607_27213.maskMap`: Generator mask
  matrix `M` and its linear map.
- `Papers.arxiv_2607_27213.GenViolates`, `Papers.arxiv_2607_27213.labeledViolations`,
  `Papers.arxiv_2607_27213.violationMatrix`, `Papers.arxiv_2607_27213.violationMap`:
  Labeled violation predicate, index set `ℒ`, matrix `V`, and linear map.
- `Papers.arxiv_2607_27213.feasibleShiftSpace`: Algebraic feasible branch-shift space `K_F`.
- `Papers.arxiv_2607_27213.branchShiftSpace_finrank_eq`: Rank formula.
- `Papers.arxiv_2607_27213.IsMirrorCompatible`: Combinatorial mirror-compatibility predicate.
- `Papers.arxiv_2607_27213.selectedBlockSupport`,
  `Papers.arxiv_2607_27213.kernel_induced_mirrorCompatible`: Selected block support `S_C` and
  compatibility for `α ∈ ker V`.

## Source correspondence

- `generators.tex` Section 4, Definitions ,
  , .
- `violations.tex` Section 5, Definition
  .
- `results.tex` Section 6, Lemma , Definition
  , Lemma .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27213

open scoped Matrix

/-! ### Predecessor cliques, generator roots, and supports -/

/-- The predecessor-clique family `𝒞 = {U_w | w ∈ B_c}` associated with constrained branches. -/
def predecessorCliques (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (constrainedBranches K G U).image U

@[simp]
theorem mem_predecessorCliques {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {C : Finset (Fin n)} :
    C ∈ predecessorCliques K G U ↔ ∃ w ∈ constrainedBranches K G U, U w = C := by
  simp [predecessorCliques]

theorem predecessorCliques_card_eq {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {C : Finset (Fin n)} (hC : C ∈ predecessorCliques K G U) : C.card = K := by
  rcases mem_predecessorCliques.mp hC with ⟨w, hw, rfl⟩
  exact hU.pred_card w (mem_constrainedBranches.mp hw).2

theorem predecessorCliques_isClique {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {C : Finset (Fin n)} (hC : C ∈ predecessorCliques K G U) : G.IsClique (C : Set (Fin n)) := by
  rcases mem_predecessorCliques.mp hC with ⟨w, hw, rfl⟩
  exact hU.pred_clique w (mem_constrainedBranches.mp hw).2

/-- The generator root set `Gen(C) = {w ∈ B_c | U_w = C}`
(Definition ). -/
def generatorRoots (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (C : Finset (Fin n)) : Finset (Fin n) :=
  (constrainedBranches K G U).filter fun w ↦ U w = C

@[simp]
theorem mem_generatorRoots {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {C : Finset (Fin n)} {w : Fin n} :
    w ∈ generatorRoots K G U C ↔ w ∈ constrainedBranches K G U ∧ U w = C := by
  simp [generatorRoots]

theorem generatorRoots_subset_constrainedBranches (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) (C : Finset (Fin n)) :
    generatorRoots K G U C ⊆ constrainedBranches K G U :=
  Finset.filter_subset _ _

theorem generatorRoots_nonempty {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {C : Finset (Fin n)}
    (hC : C ∈ predecessorCliques K G U) : (generatorRoots K G U C).Nonempty := by
  rcases mem_predecessorCliques.mp hC with ⟨w, hw, hUw⟩
  exact ⟨w, mem_generatorRoots.mpr ⟨hw, hUw⟩⟩

/-- Constrained support `supp(m_q) = B_c ∩ Cone(q)` of the cone generator at `q`
(Definition ). -/
def coneSupport (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (q : Fin n) : Finset (Fin n) :=
  constrainedBranches K G U ∩ dependencyCone U q

@[simp]
theorem mem_coneSupport {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {q x : Fin n} :
    x ∈ coneSupport K G U q ↔ x ∈ constrainedBranches K G U ∧ x ∈ dependencyCone U q := by
  simp [coneSupport]

theorem coneSupport_subset_constrainedBranches (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) (q : Fin n) :
    coneSupport K G U q ⊆ constrainedBranches K G U :=
  Finset.inter_subset_left

theorem self_mem_coneSupport {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {q : Fin n} (hq : q ∈ constrainedBranches K G U) :
    q ∈ coneSupport K G U q :=
  mem_coneSupport.mpr ⟨hq, self_mem_dependencyCone U q⟩

theorem mem_coneSupport_le {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {q x : Fin n} (hx : x ∈ coneSupport K G U q) : q ≤ x :=
  mem_dependencyCone_le U (mem_coneSupport.mp hx).2

theorem disjoint_coneSupport_pred {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U) (q : Fin n) :
    Disjoint (coneSupport K G U q) (U q) := by
  rw [Finset.disjoint_left]
  intro x hx hxu
  have hle : q ≤ x := mem_coneSupport_le hx
  have hlt : x < q := mem_pred_lt hU hxu
  exact not_le_of_gt hlt hle

/-- Constrained support `supp(m_C) = B_c ∩ ⋃_{w ∈ Gen(C)} Cone(w)` of the base generator for `C`
(Definition ). -/
def baseSupport (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (C : Finset (Fin n)) : Finset (Fin n) :=
  constrainedBranches K G U ∩ (generatorRoots K G U C).biUnion (dependencyCone U)

@[simp]
theorem mem_baseSupport {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {C : Finset (Fin n)} {x : Fin n} :
    x ∈ baseSupport K G U C ↔
      x ∈ constrainedBranches K G U ∧ ∃ w ∈ generatorRoots K G U C, x ∈ dependencyCone U w := by
  simp [baseSupport]

theorem baseSupport_subset_constrainedBranches (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) (C : Finset (Fin n)) :
    baseSupport K G U C ⊆ constrainedBranches K G U :=
  Finset.inter_subset_left

theorem baseSupport_eq_biUnion_coneSupport (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) (C : Finset (Fin n)) :
    baseSupport K G U C = (generatorRoots K G U C).biUnion (coneSupport K G U) := by
  ext x
  simp only [mem_baseSupport, Finset.mem_biUnion, mem_coneSupport]
  constructor
  · rintro ⟨hx, w, hw, hxw⟩
    exact ⟨w, hw, hx, hxw⟩
  · rintro ⟨w, hw, hx, hxw⟩
    exact ⟨hx, w, hw, hxw⟩

theorem baseSupport_eq_inter_allRoots {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {C : Finset (Fin n)} (hC : C ∈ predecessorCliques K G U) :
    constrainedBranches K G U ∩
        (Finset.univ.filter fun w ↦ U w = C).biUnion (dependencyCone U) =
      baseSupport K G U C := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_baseSupport, mem_generatorRoots]
  constructor
  · rintro ⟨hx, w, hUw, hxw⟩
    have hxL : x ∈ relevantVertices K G U := (mem_constrainedBranches.mp hx).1
    have hwfix : w ∈ fixingSet U x := (mem_dependencyCone_iff_mem_fixingSet U hU w x).mp hxw
    have hwL : w ∈ relevantVertices K G U := fixingSet_subset_relevantVertices hU hxL hwfix
    have hwK : K ≤ w.val := by
      by_contra hlt
      have hwseed : w.val < K := Nat.lt_of_not_le hlt
      have hUempty : U w = ∅ := hU.seed_pred_empty w hwseed
      have hcard : C.card = K := predecessorCliques_card_eq hU hC
      rw [← hUw, hUempty, Finset.card_empty] at hcard
      lia
    exact ⟨hx, w, ⟨mem_constrainedBranches.mpr ⟨hwL, hwK⟩, hUw⟩, hxw⟩
  · rintro ⟨hx, w, ⟨_, hUw⟩, hxw⟩
    exact ⟨hx, w, hUw, hxw⟩

theorem disjoint_baseSupport_clique {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U) (C : Finset (Fin n)) :
    Disjoint (baseSupport K G U C) C := by
  rw [Finset.disjoint_left]
  intro x hx hxC
  rcases mem_baseSupport.mp hx with ⟨_, w, hw, hxw⟩
  have hUw : U w = C := (mem_generatorRoots.mp hw).2
  have hle : w ≤ x := mem_dependencyCone_le U hxw
  have hlt : x < w := mem_pred_lt hU (hUw ▸ hxC)
  exact not_le_of_gt hlt hle

/-! ### Labeled generator family, masks, and mask matrix -/

/-- Labeled generator index family `𝒢 = {g_q | q ∈ B_c} ⊔ {g_C | C ∈ 𝒞}` retaining cone and base
labels as distinct columns even when their branch masks coincide. -/
inductive GenIndex (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : Type
  | cone (q : ↥(constrainedBranches K G U)) : GenIndex K G U
  | base (C : ↥(predecessorCliques K G U)) : GenIndex K G U
  deriving DecidableEq

/-- Equivalence between `GenIndex K G U` and the disjoint sum of constrained branches and
predecessor cliques. -/
def genIndexEquivSum (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    GenIndex K G U ≃ ↥(constrainedBranches K G U) ⊕ ↥(predecessorCliques K G U) where
  toFun
    | .cone q => Sum.inl q
    | .base C => Sum.inr C
  invFun
    | Sum.inl q => .cone q
    | Sum.inr C => .base C
  left_inv g := by cases g <;> rfl
  right_inv s := by cases s <;> rfl

@[simp]
theorem genIndexEquivSum_cone {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (q : ↥(constrainedBranches K G U)) :
    genIndexEquivSum K G U (.cone q) = Sum.inl q := by
  simp [genIndexEquivSum]

@[simp]
theorem genIndexEquivSum_base {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (C : ↥(predecessorCliques K G U)) :
    genIndexEquivSum K G U (.base C) = Sum.inr C := by
  simp [genIndexEquivSum]

@[simp]
theorem genIndexEquivSum_symm_inl {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (q : ↥(constrainedBranches K G U)) :
    (genIndexEquivSum K G U).symm (Sum.inl q) = .cone q := by
  simp [genIndexEquivSum]

@[simp]
theorem genIndexEquivSum_symm_inr {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (C : ↥(predecessorCliques K G U)) :
    (genIndexEquivSum K G U).symm (Sum.inr C) = .base C := by
  simp [genIndexEquivSum]

/-- Finite type instance for `GenIndex K G U`, via `genIndexEquivSum K G U`. -/
scoped instance instFintypeGenIndex (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : Fintype (GenIndex K G U) :=
  Fintype.ofEquiv _ (genIndexEquivSum K G U).symm

theorem fintype_card_genIndex (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    Fintype.card (GenIndex K G U) =
      (constrainedBranches K G U).card + (predecessorCliques K G U).card := by
  rw [Fintype.card_congr (genIndexEquivSum K G U), Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe]

theorem sum_genIndex {M : Type*} [AddCommMonoid M] {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} (f : GenIndex K G U → M) :
    ∑ g : GenIndex K G U, f g =
      (∑ q : ↥(constrainedBranches K G U), f (.cone q)) +
        (∑ C : ↥(predecessorCliques K G U), f (.base C)) := by
  rw [← Equiv.sum_comp (genIndexEquivSum K G U).symm f, Fintype.sum_sum_type]
  simp only [genIndexEquivSum_symm_inl, genIndexEquivSum_symm_inr]

/-- Constrained branch support `S_g = supp(m_g)` of a generator `g : GenIndex K G U`. -/
def genSupport (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : GenIndex K G U → Finset (Fin n)
  | .cone q => coneSupport K G U q.1
  | .base C => baseSupport K G U C.1

/-- Mirror predecessor clique `C_g` associated with a generator `g : GenIndex K G U`. -/
def genClique (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : GenIndex K G U → Finset (Fin n)
  | .cone q => U q.1
  | .base C => C.1

/-- Binary branch mask `m_g ∈ 𝔽_2^{B_c}` of a generator `g : GenIndex K G U`. -/
def genMask (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (g : GenIndex K G U) :
    ↥(constrainedBranches K G U) → ZMod 2 :=
  fun i ↦ if i.1 ∈ genSupport K G U g then 1 else 0

@[simp]
theorem genSupport_cone {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (q : ↥(constrainedBranches K G U)) :
    genSupport K G U (.cone q) = coneSupport K G U q.1 := by
  simp [genSupport]

@[simp]
theorem genSupport_base {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (C : ↥(predecessorCliques K G U)) :
    genSupport K G U (.base C) = baseSupport K G U C.1 := by
  simp [genSupport]

@[simp]
theorem genClique_cone {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (q : ↥(constrainedBranches K G U)) :
    genClique K G U (.cone q) = U q.1 := by
  simp [genClique]

@[simp]
theorem genClique_base {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (C : ↥(predecessorCliques K G U)) :
    genClique K G U (.base C) = C.1 := by
  simp [genClique]

theorem genSupport_subset_constrainedBranches (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) (g : GenIndex K G U) :
    genSupport K G U g ⊆ constrainedBranches K G U := by
  cases g with
  | cone q =>
    rw [genSupport_cone]
    exact coneSupport_subset_constrainedBranches K G U q.1
  | base C =>
    rw [genSupport_base]
    exact baseSupport_subset_constrainedBranches K G U C.1

theorem genClique_mem_predecessorCliques (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) (g : GenIndex K G U) :
    genClique K G U g ∈ predecessorCliques K G U := by
  cases g with
  | cone q =>
    rw [genClique_cone]
    exact mem_predecessorCliques.mpr ⟨q.1, q.2, rfl⟩
  | base C =>
    rw [genClique_base]
    exact C.2

theorem disjoint_genSupport_genClique {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U) (g : GenIndex K G U) :
    Disjoint (genSupport K G U g) (genClique K G U g) := by
  cases g with
  | cone q =>
    rw [genSupport_cone, genClique_cone]
    exact disjoint_coneSupport_pred hU q.1
  | base C =>
    rw [genSupport_base, genClique_base]
    exact disjoint_baseSupport_clique hU C.1

@[simp]
theorem genMask_apply {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (g : GenIndex K G U) (i : ↥(constrainedBranches K G U)) :
    genMask K G U g i = if i.1 ∈ genSupport K G U g then 1 else 0 := by
  simp [genMask]

theorem genMask_eq_one_iff {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {g : GenIndex K G U} {i : ↥(constrainedBranches K G U)} :
    genMask K G U g i = 1 ↔ i.1 ∈ genSupport K G U g := by
  rw [genMask_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

theorem genMask_eq_zero_iff {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {g : GenIndex K G U} {i : ↥(constrainedBranches K G U)} :
    genMask K G U g i = 0 ↔ i.1 ∉ genSupport K G U g := by
  rw [genMask_apply]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- The cone generator masks `{m_q | q ∈ B_c}` are linearly independent over `ZMod 2` by
triangularity in the vertex order on `Fin n`. -/
theorem coneMask_linearIndependent (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    LinearIndependent (ZMod 2)
      fun q : ↥(constrainedBranches K G U) ↦ genMask K G U (.cone q) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have hstrong : ∀ k : ℕ, ∀ p : ↥(constrainedBranches K G U), p.1.val < k → c p = 0 := by
    intro k
    induction k with
    | zero =>
      intro p hp
      lia
    | succ k ih =>
      intro p hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · exact ih p hlt
      · have heval := congrArg (fun f ↦ f p) hc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        have hsingle :
            ∑ r : ↥(constrainedBranches K G U), c r * genMask K G U (.cone r) p = c p := by
          rw [Finset.sum_eq_single p]
          · have hself : p.1 ∈ genSupport K G U (.cone p) := by
              rw [genSupport_cone]
              exact self_mem_coneSupport p.2
            rw [genMask_eq_one_iff.mpr hself, mul_one]
          · intro r _ hrne
            by_cases hrp : p.1 ∈ genSupport K G U (.cone r)
            · rw [genSupport_cone] at hrp
              have hle : r.1 ≤ p.1 := mem_coneSupport_le hrp
              have hrlt : r.1.val < k := by
                have hneval : r.1.val ≠ p.1.val := fun h ↦ hrne (Subtype.ext (Fin.ext h))
                have hvalle : r.1.val ≤ p.1.val := hle
                lia
              rw [ih r hrlt, zero_mul]
            · rw [genMask_eq_zero_iff.mpr hrp, mul_zero]
          · intro hp_mem
            exact absurd (Finset.mem_univ p) hp_mem
        rw [hsingle] at heval
        exact heval
  exact hstrong (q.1.val + 1) q (Nat.lt_succ_self _)

/-- Basis of `↥(constrainedBranches K G U) → ZMod 2` formed by the cone generator masks. -/
noncomputable def coneMask_basis (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    Module.Basis ↥(constrainedBranches K G U) (ZMod 2)
      (↥(constrainedBranches K G U) → ZMod 2) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent (coneMask_linearIndependent K G U)

@[simp]
theorem coneMask_basis_apply {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (q : ↥(constrainedBranches K G U)) :
    coneMask_basis K G U q = genMask K G U (.cone q) := by
  rw [coneMask_basis]
  classical
  exact congrFun (coe_basisOfPiSpaceOfLinearIndependent (coneMask_linearIndependent K G U)) q

theorem coneMask_span (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    Submodule.span (ZMod 2)
        (Set.range fun q : ↥(constrainedBranches K G U) ↦ genMask K G U (.cone q)) = ⊤ :=
  (coneMask_linearIndependent K G U).span_eq_top_of_card_eq_finrank'
    (Module.finrank_fintype_fun_eq_card (R := ZMod 2)
      (η := ↥(constrainedBranches K G U))).symm

/-- The set `𝒢_C = {g ∈ 𝒢 : C_g = C}` of generators with mirror clique `C`. -/
def cliqueGenerators (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (C : Finset (Fin n)) : Finset (GenIndex K G U) :=
  Finset.univ.filter fun g ↦ genClique K G U g = C

@[simp]
theorem mem_cliqueGenerators {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {C : Finset (Fin n)} {g : GenIndex K G U} :
    g ∈ cliqueGenerators K G U C ↔ genClique K G U g = C := by
  simp [cliqueGenerators]

theorem cliqueGenerators_disjoint {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {C₁ C₂ : Finset (Fin n)} (hne : C₁ ≠ C₂) :
    Disjoint (cliqueGenerators K G U C₁) (cliqueGenerators K G U C₂) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  exact hne ((mem_cliqueGenerators.mp h1).symm.trans (mem_cliqueGenerators.mp h2))

theorem biUnion_cliqueGenerators (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    (predecessorCliques K G U).biUnion (cliqueGenerators K G U) = Finset.univ := by
  ext g
  simp only [Finset.mem_biUnion, mem_cliqueGenerators, Finset.mem_univ, iff_true]
  exact ⟨genClique K G U g, genClique_mem_predecessorCliques K G U g, rfl⟩

/-- The `|B_c| × |𝒢|` binary mask matrix `M` (Definition ). -/
def maskMatrix (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    Matrix ↥(constrainedBranches K G U) (GenIndex K G U) (ZMod 2) :=
  fun i g ↦ genMask K G U g i

@[simp]
theorem maskMatrix_apply {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (i : ↥(constrainedBranches K G U)) (g : GenIndex K G U) :
    maskMatrix K G U i g = genMask K G U g i := by
  simp [maskMatrix]

/-- Linear map `(GenIndex K G U → ZMod 2) →ₗ[ZMod 2] (↥(constrainedBranches K G U) → ZMod 2)`
induced by `maskMatrix`. -/
def maskMap (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    (GenIndex K G U → ZMod 2) →ₗ[ZMod 2] (↥(constrainedBranches K G U) → ZMod 2) :=
  (maskMatrix K G U).mulVecLin

@[simp]
theorem maskMap_apply {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (α : GenIndex K G U → ZMod 2) :
    maskMap K G U α = maskMatrix K G U *ᵥ α := by
  simp [maskMap]

theorem maskMap_apply_coord {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (α : GenIndex K G U → ZMod 2)
    (i : ↥(constrainedBranches K G U)) :
    maskMap K G U α i = ∑ g : GenIndex K G U, α g * genMask K G U g i := by
  rw [maskMap_apply, Matrix.mulVec]
  refine Finset.sum_congr rfl ?_
  intro g _
  dsimp only
  rw [maskMatrix_apply, mul_comm]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ite_indicator (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

theorem maskMap_eq_sum_filter {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (α : GenIndex K G U → ZMod 2) :
    maskMap K G U α =
      ∑ g ∈ Finset.univ.filter fun g ↦ α g = 1, genMask K G U g := by
  ext i
  rw [maskMap_apply_coord, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro g _
  rcases zmod2_eq_zero_or_one (α g) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem maskMap_single {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (g : GenIndex K G U) :
    maskMap K G U (Pi.single g 1) = genMask K G U g := by
  ext i
  rw [maskMap_apply_coord]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

theorem maskMap_surjective (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    Function.Surjective (maskMap K G U) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← coneMask_span K G U, Submodule.span_le]
  rintro _ ⟨q, rfl⟩
  exact ⟨Pi.single (.cone q) 1, maskMap_single (.cone q)⟩

/-! ### Labeled violations, violation matrix, and feasible shift space -/

/-- Generator `g` violates active edge `e ∈ F` with mirror label `C_g` when `|e ∩ S_g| = 1`
and `e \ S_g ⊈ C_g` (Section 5, `violations.tex`). -/
def GenViolates (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (g : GenIndex K G U) (e : Sym2 (Fin n)) : Prop :=
  e ∈ activeEdges K G U ∧
    (e.toFinset ∩ genSupport K G U g).card = 1 ∧
    ¬ (e.toFinset \ genSupport K G U g ⊆ genClique K G U g)

theorem genViolates_iff {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {g : GenIndex K G U} {e : Sym2 (Fin n)} :
    GenViolates K G U g e ↔
      e ∈ activeEdges K G U ∧
        (e.toFinset ∩ genSupport K G U g).card = 1 ∧
        ¬ (e.toFinset \ genSupport K G U g ⊆ genClique K G U g) := by
  simp [GenViolates]

/-- Decidable instance for the generator violation predicate `GenViolates K G U g e`. -/
scoped instance instDecidableGenViolates (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (g : GenIndex K G U) (e : Sym2 (Fin n)) :
    Decidable (GenViolates K G U g e) :=
  decidable_of_iff _ genViolates_iff.symm

/-- Labeled violation index set `ℒ = {(e, C_g) | g ∈ 𝒢, e ∈ F, g violates e}`. -/
def labeledViolations (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : Finset (Sym2 (Fin n) × Finset (Fin n)) :=
  (Finset.univ : Finset (GenIndex K G U)).biUnion fun g ↦
    ((activeEdges K G U).filter fun e ↦ GenViolates K G U g e).image fun e ↦
      (e, genClique K G U g)

@[simp]
theorem mem_labeledViolations {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {p : Sym2 (Fin n) × Finset (Fin n)} :
    p ∈ labeledViolations K G U ↔
      ∃ g : GenIndex K G U, GenViolates K G U g p.1 ∧ genClique K G U g = p.2 := by
  simp only [labeledViolations, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
    Finset.mem_filter, true_and]
  constructor
  · rintro ⟨g, ⟨e, ⟨_, hviol⟩, hep⟩⟩
    rw [← hep]
    exact ⟨g, hviol, rfl⟩
  · rintro ⟨g, hviol, hC⟩
    have he : p.1 ∈ activeEdges K G U := (genViolates_iff.mp hviol).1
    exact ⟨g, ⟨p.1, ⟨he, hviol⟩, Prod.ext rfl hC⟩⟩

/-- The `|ℒ| × |𝒢|` labeled violation matrix `V` (Definition ). -/
def violationMatrix (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    Matrix ↥(labeledViolations K G U) (GenIndex K G U) (ZMod 2) :=
  fun ℓ g ↦ if genClique K G U g = ℓ.1.2 ∧ GenViolates K G U g ℓ.1.1 then 1 else 0

@[simp]
theorem violationMatrix_apply {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (ℓ : ↥(labeledViolations K G U)) (g : GenIndex K G U) :
    violationMatrix K G U ℓ g =
      if genClique K G U g = ℓ.1.2 ∧ GenViolates K G U g ℓ.1.1 then 1 else 0 := by
  simp [violationMatrix]

/-- Linear map `(GenIndex K G U → ZMod 2) →ₗ[ZMod 2] (↥(labeledViolations K G U) → ZMod 2)`
induced by `violationMatrix`. -/
def violationMap (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    (GenIndex K G U → ZMod 2) →ₗ[ZMod 2] (↥(labeledViolations K G U) → ZMod 2) :=
  (violationMatrix K G U).mulVecLin

@[simp]
theorem violationMap_apply {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (α : GenIndex K G U → ZMod 2) :
    violationMap K G U α = violationMatrix K G U *ᵥ α := by
  simp [violationMap]

theorem violationMap_apply_coord {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (α : GenIndex K G U → ZMod 2)
    (ℓ : ↥(labeledViolations K G U)) :
    violationMap K G U α ℓ =
      ∑ g : GenIndex K G U,
        (if genClique K G U g = ℓ.1.2 ∧ GenViolates K G U g ℓ.1.1 then 1 else 0) * α g := by
  rw [violationMap_apply, Matrix.mulVec]
  simp only [violationMatrix_apply]
  rfl

/-- Algebraic feasible branch-shift space `K_F = M(ker V) ⊆ 𝔽_2^{B_c}`. -/
def feasibleShiftSpace (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    Submodule (ZMod 2) (↥(constrainedBranches K G U) → ZMod 2) :=
  Submodule.map (maskMap K G U) (LinearMap.ker (violationMap K G U))

theorem feasibleShiftSpace_def (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    feasibleShiftSpace K G U =
      Submodule.map (maskMap K G U) (LinearMap.ker (violationMap K G U)) := by
  simp [feasibleShiftSpace]

@[simp]
theorem mem_feasibleShiftSpace {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {h : ↥(constrainedBranches K G U) → ZMod 2} :
    h ∈ feasibleShiftSpace K G U ↔
      ∃ α ∈ LinearMap.ker (violationMap K G U), maskMap K G U α = h := by
  simp [feasibleShiftSpace]

/-! ### Rank formula and cardinalities -/

private lemma matrix_rank_eq_finrank_range_mulVecLin {F m c : Type*} [Field F]
    [Fintype c] (A : Matrix m c F) :
    A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.range_mulVecLin]

private lemma matrix_rank_add_finrank_ker {F m c : Type*} [Field F] [Fintype c]
    (A : Matrix m c F) :
    A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) = Fintype.card c := by
  rw [matrix_rank_eq_finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

private lemma ker_fromRows_mulVecLin {F m₁ m₂ c : Type*} [Field F] [Fintype c]
    (M : Matrix m₁ c F) (V : Matrix m₂ c F) :
    LinearMap.ker (Matrix.fromRows M V).mulVecLin =
      LinearMap.ker M.mulVecLin ⊓ LinearMap.ker V.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
  · rintro ⟨hM, hV⟩
    ext x
    cases x with
    | inl i => exact congrFun hM i
    | inr j => exact congrFun hV j

private lemma rank_le_rank_fromRows {F m₁ m₂ c : Type*} [Field F] [Fintype c]
    (M : Matrix m₁ c F) (V : Matrix m₂ c F) :
    V.rank ≤ (Matrix.fromRows M V).rank := by
  have hle : LinearMap.ker (Matrix.fromRows M V).mulVecLin ≤ LinearMap.ker V.mulVecLin := by
    rw [ker_fromRows_mulVecLin]
    exact inf_le_right
  have hfin : Module.finrank F (LinearMap.ker (Matrix.fromRows M V).mulVecLin) ≤
      Module.finrank F (LinearMap.ker V.mulVecLin) := Submodule.finrank_mono hle
  have h1 := matrix_rank_add_finrank_ker V
  have h2 := matrix_rank_add_finrank_ker (Matrix.fromRows M V)
  lia

private lemma finrank_map_ker_eq_rank_sub {F m₁ m₂ c : Type*} [Field F] [Fintype c]
    (M : Matrix m₁ c F) (V : Matrix m₂ c F) :
    Module.finrank F (Submodule.map M.mulVecLin (LinearMap.ker V.mulVecLin)) =
      (Matrix.fromRows M V).rank - V.rank := by
  let K := LinearMap.ker V.mulVecLin
  let res : K →ₗ[F] (m₁ → F) := M.mulVecLin.comp K.subtype
  have hrange : LinearMap.range res = Submodule.map M.mulVecLin K := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, res, LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, a.2, ha⟩, fun ⟨a, ha, hy⟩ ↦ ⟨⟨a, ha⟩, hy⟩⟩
  have hker_eq : Submodule.map K.subtype (LinearMap.ker res) =
      LinearMap.ker M.mulVecLin ⊓ K := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
      Submodule.mem_inf, res, LinearMap.comp_apply]
    constructor
    · rintro ⟨w, hw, hMv, rfl⟩
      exact ⟨hMv, hw⟩
    · rintro ⟨hMv, hw⟩
      exact ⟨v, hw, hMv, rfl⟩
  have hker_fin : Module.finrank F (LinearMap.ker res) =
      Module.finrank F (LinearMap.ker (Matrix.fromRows M V).mulVecLin) := by
    rw [← Submodule.finrank_map_subtype_eq K (LinearMap.ker res), hker_eq,
      ker_fromRows_mulVecLin]
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  rw [hrange, hker_fin] at hrn
  have hV := matrix_rank_add_finrank_ker V
  have hMV := matrix_rank_add_finrank_ker (Matrix.fromRows M V)
  have hle := rank_le_rank_fromRows M V
  change Module.finrank F (Submodule.map M.mulVecLin (LinearMap.ker V.mulVecLin)) +
      Module.finrank F (LinearMap.ker (Matrix.fromRows M V).mulVecLin) =
    Module.finrank F (LinearMap.ker V.mulVecLin) at hrn
  omega

theorem rank_violation_le_rank_fromRows (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) :
    (violationMatrix K G U).rank ≤
      (Matrix.fromRows (maskMatrix K G U) (violationMatrix K G U)).rank :=
  rank_le_rank_fromRows (maskMatrix K G U) (violationMatrix K G U)

/-- Branch-shift rank formula:
`dim K_F = rank [M; V] - rank V`. -/
theorem branchShiftSpace_finrank_eq (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) :
    Module.finrank (ZMod 2) (feasibleShiftSpace K G U) =
      (Matrix.fromRows (maskMatrix K G U) (violationMatrix K G U)).rank -
        (violationMatrix K G U).rank := by
  rw [feasibleShiftSpace_def]
  change Module.finrank (ZMod 2)
      (Submodule.map (maskMatrix K G U).mulVecLin
        (LinearMap.ker (violationMatrix K G U).mulVecLin)) =
    (Matrix.fromRows (maskMatrix K G U) (violationMatrix K G U)).rank -
      (violationMatrix K G U).rank
  exact finrank_map_ker_eq_rank_sub (maskMatrix K G U) (violationMatrix K G U)

theorem natCard_feasibleShiftSpace (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) :
    Nat.card (feasibleShiftSpace K G U) =
      2 ^ Module.finrank (ZMod 2) (feasibleShiftSpace K G U) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

theorem natCard_coset_feasibleShiftSpace (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n))
    (s0 : ↥(constrainedBranches K G U) → ZMod 2) :
    Nat.card {h | ∃ k ∈ feasibleShiftSpace K G U, h = s0 + k} =
      2 ^ Module.finrank (ZMod 2) (feasibleShiftSpace K G U) := by
  let e : ↥(feasibleShiftSpace K G U) ≃
      ↥{h | ∃ k ∈ feasibleShiftSpace K G U, h = s0 + k} :=
    { toFun := fun k ↦ ⟨s0 + k.1, ⟨k.1, k.2, rfl⟩⟩
      invFun := fun h ↦ ⟨h.1 - s0, by
        rcases h.2 with ⟨k, hk, heq⟩
        rw [heq, add_sub_cancel_left]
        exact hk⟩
      left_inv := fun k ↦ by ext i; simp
      right_inv := fun h ↦ by ext i; simp }
  rw [← Nat.card_congr e, natCard_feasibleShiftSpace]

/-! ### Mirror compatibility and selected block supports -/

/-- A block `(S, C)` is mirror-compatible with the active edge set `F` if every active edge
`e ∈ F` crossing `S` (`|e ∩ S| = 1`) has its fixed endpoint in `C`, i.e., `e \ S ⊆ C`
(Definition ). -/
def IsMirrorCompatible (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (S C : Finset (Fin n)) : Prop :=
  ∀ e ∈ activeEdges K G U, (e.toFinset ∩ S).card = 1 → e.toFinset \ S ⊆ C

theorem isMirrorCompatible_iff {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {S C : Finset (Fin n)} :
    IsMirrorCompatible K G U S C ↔
      ∀ e ∈ activeEdges K G U, (e.toFinset ∩ S).card = 1 → e.toFinset \ S ⊆ C :=
  Iff.rfl

theorem IsMirrorCompatible.sdiff_subset {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {S C : Finset (Fin n)}
    (h : IsMirrorCompatible K G U S C) {e : Sym2 (Fin n)} (he : e ∈ activeEdges K G U)
    (hcross : (e.toFinset ∩ S).card = 1) : e.toFinset \ S ⊆ C :=
  h e he hcross

/-- Symmetric difference `S_C = ⊕_{g ∈ α_C} S_g` of the supports of generators with mirror `C`
selected by `α` (`α g = 1`). -/
def selectedBlockSupport (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (α : GenIndex K G U → ZMod 2)
    (C : Finset (Fin n)) : Finset (Fin n) :=
  ((cliqueGenerators K G U C).filter fun g ↦ α g = 1).fold symmDiff ∅ (genSupport K G U)

private lemma mem_fold_symmDiff_iff {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (q : α) :
    q ∈ s.fold symmDiff ∅ f ↔ (∑ g ∈ s, if q ∈ f g then (1 : ZMod 2) else 0) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.sum_insert ha, Finset.mem_symmDiff, ih]
    by_cases hqa : q ∈ f a
    · have hc : ∀ z : ZMod 2, (1 + z = 1 ↔ z ≠ 1) := by
        intro z
        rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide
      simp [hqa, hc]
    · simp [hqa]

theorem mem_selectedBlockSupport_iff_indicator {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} {α : GenIndex K G U → ZMod 2}
    {C : Finset (Fin n)} {q : Fin n} :
    q ∈ selectedBlockSupport K G U α C ↔
      (∑ g ∈ (cliqueGenerators K G U C).filter fun g ↦ α g = 1,
        if q ∈ genSupport K G U g then (1 : ZMod 2) else 0) = 1 := by
  rw [selectedBlockSupport]
  exact mem_fold_symmDiff_iff _ _ q

theorem mem_selectedBlockSupport_subtype_iff {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} {α : GenIndex K G U → ZMod 2}
    {C : Finset (Fin n)} {q : ↥(constrainedBranches K G U)} :
    q.1 ∈ selectedBlockSupport K G U α C ↔
      (∑ g ∈ (cliqueGenerators K G U C).filter fun g ↦ α g = 1,
        genMask K G U g q) = 1 := by
  rw [mem_selectedBlockSupport_iff_indicator]
  refine iff_of_eq (congrArg (· = 1) (Finset.sum_congr rfl ?_))
  intro g _
  rw [genMask_apply]

theorem selectedBlockSupport_subset_constrainedBranches {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} (α : GenIndex K G U → ZMod 2)
    (C : Finset (Fin n)) :
    selectedBlockSupport K G U α C ⊆ constrainedBranches K G U := by
  intro q hq
  rw [mem_selectedBlockSupport_iff_indicator] at hq
  have hne : ∃ g ∈ (cliqueGenerators K G U C).filter fun g ↦ α g = 1,
      (if q ∈ genSupport K G U g then (1 : ZMod 2) else 0) ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hq
    exact zero_ne_one hq
  rcases hne with ⟨g, _, hqg⟩
  have hqmem : q ∈ genSupport K G U g := by
    by_contra hnot
    simp [hnot] at hqg
  exact genSupport_subset_constrainedBranches K G U g hqmem

theorem mem_selectedBlockSupport_iff {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {α : GenIndex K G U → ZMod 2} {C : Finset (Fin n)}
    {q : Fin n} :
    q ∈ selectedBlockSupport K G U α C ↔
      ∃ hq : q ∈ constrainedBranches K G U,
        (∑ g ∈ (cliqueGenerators K G U C).filter fun g ↦ α g = 1,
          genMask K G U g ⟨q, hq⟩) = 1 := by
  constructor
  · intro hq
    have hqc : q ∈ constrainedBranches K G U :=
      selectedBlockSupport_subset_constrainedBranches α C hq
    exact ⟨hqc, (mem_selectedBlockSupport_subtype_iff (q := ⟨q, hqc⟩)).mp hq⟩
  · rintro ⟨hq, hsum⟩
    exact (mem_selectedBlockSupport_subtype_iff (q := ⟨q, hq⟩)).mpr hsum

theorem sum_selectedBlockSupport_mask (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) (α : GenIndex K G U → ZMod 2) :
    ∑ C ∈ predecessorCliques K G U,
        (fun q : ↥(constrainedBranches K G U) ↦
          if q.1 ∈ selectedBlockSupport K G U α C then (1 : ZMod 2) else 0) =
      maskMap K G U α := by
  ext q
  rw [Finset.sum_apply, maskMap_apply_coord]
  have hterm : ∀ C : Finset (Fin n),
      (if q.1 ∈ selectedBlockSupport K G U α C then (1 : ZMod 2) else 0) =
        ∑ g ∈ cliqueGenerators K G U C, α g * genMask K G U g q := by
    intro C
    have hiff := mem_selectedBlockSupport_subtype_iff (α := α) (C := C) (q := q)
    have hite : (if q.1 ∈ selectedBlockSupport K G U α C then (1 : ZMod 2) else 0) =
        ∑ g ∈ (cliqueGenerators K G U C).filter fun g ↦ α g = 1, genMask K G U g q := by
      by_cases hmem : q.1 ∈ selectedBlockSupport K G U α C
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), hiff.mp hmem]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
        have hne1 : (∑ g ∈ (cliqueGenerators K G U C).filter fun g ↦ α g = 1,
            genMask K G U g q) ≠ 1 := mt hiff.mpr hmem
        rcases zmod2_eq_zero_or_one _ with h0 | h1
        · exact h0.symm
        · exact absurd h1 hne1
    rw [hite, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro g _
    rcases zmod2_eq_zero_or_one (α g) with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hterm]
  rw [← Finset.sum_biUnion (fun C₁ _ C₂ _ hne ↦ cliqueGenerators_disjoint hne),
    biUnion_cliqueGenerators]

theorem selectedBlockSupport_disjoint_clique {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (α : GenIndex K G U → ZMod 2) (C : Finset (Fin n)) :
    Disjoint (selectedBlockSupport K G U α C) C := by
  rw [Finset.disjoint_left]
  intro x hx hxC
  rw [mem_selectedBlockSupport_iff_indicator] at hx
  have hne : ∃ g ∈ (cliqueGenerators K G U C).filter fun g ↦ α g = 1,
      (if x ∈ genSupport K G U g then (1 : ZMod 2) else 0) ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hx
    exact zero_ne_one hx
  rcases hne with ⟨g, hg, hxg⟩
  have hCg : genClique K G U g = C := mem_cliqueGenerators.mp (Finset.mem_filter.mp hg).1
  have hxgmem : x ∈ genSupport K G U g := by
    by_contra hnot
    simp [hnot] at hxg
  exact Finset.disjoint_left.mp (disjoint_genSupport_genClique hU g) hxgmem (hCg ▸ hxC)

theorem selectedBlockSupport_ge_firstRoot {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (α : GenIndex K G U → ZMod 2) {C : Finset (Fin n)}
    {r : Fin n} (hr : ∀ q ∈ constrainedBranches K G U, U q = C → r ≤ q)
    {x : Fin n} (hx : x ∈ selectedBlockSupport K G U α C) : r ≤ x := by
  rw [mem_selectedBlockSupport_iff_indicator] at hx
  have hne : ∃ g ∈ (cliqueGenerators K G U C).filter fun g ↦ α g = 1,
      (if x ∈ genSupport K G U g then (1 : ZMod 2) else 0) ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hx
    exact zero_ne_one hx
  rcases hne with ⟨g, hg, hxg⟩
  have hCg : genClique K G U g = C := mem_cliqueGenerators.mp (Finset.mem_filter.mp hg).1
  have hxgmem : x ∈ genSupport K G U g := by
    by_contra hnot
    simp [hnot] at hxg
  cases g with
  | cone q =>
    rw [genSupport_cone] at hxgmem
    rw [genClique_cone] at hCg
    exact (hr q.1 q.2 hCg).trans (mem_coneSupport_le hxgmem)
  | base C' =>
    rw [genSupport_base] at hxgmem
    rw [genClique_base] at hCg
    subst hCg
    rcases mem_baseSupport.mp hxgmem with ⟨_, w, hw, hxw⟩
    rcases mem_generatorRoots.mp hw with ⟨hwB, hUw⟩
    exact (hr w hwB hUw).trans (mem_dependencyCone_le U hxw)

private lemma sym2_cross_endpoints {n : ℕ} {e : Sym2 (Fin n)} {S : Finset (Fin n)}
    (hnotdiag : ¬ e.IsDiag) (hcross : (e.toFinset ∩ S).card = 1) :
    ∃ a b : Fin n, a ≠ b ∧ e = s(a, b) ∧ a ∈ S ∧ b ∉ S ∧ e.toFinset \ S = {b} := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa [Sym2.IsDiag] using hnotdiag
    have hpair : s(x, y).toFinset = {x, y} := by
      ext z
      simp [Sym2.mem_toFinset]
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · have hinter : s(x, y).toFinset ∩ S = {x, y} := by
          ext z
          simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun hz ↦ hz.1
          · rintro (rfl | rfl) <;> exact ⟨by simp, ‹_›⟩
        rw [hinter, Finset.card_pair hxy] at hcross
        omega
      · refine ⟨x, y, hxy, rfl, hx, hy, ?_⟩
        ext z
        simp only [hpair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hz⟩
          · exact absurd hx hz
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hy⟩
    · by_cases hy : y ∈ S
      · refine ⟨y, x, hxy.symm, Sym2.eq_swap, hy, hx, ?_⟩
        ext z
        simp only [hpair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hz⟩
          · rfl
          · exact absurd hy hz
        · rintro rfl
          exact ⟨Or.inl rfl, hx⟩
      · have hinter : s(x, y).toFinset ∩ S = ∅ := by
          ext z
          simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        rw [hinter, Finset.card_empty] at hcross
        omega

private lemma genViolates_indicator_pair {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {C : Finset (Fin n)} {g : GenIndex K G U}
    (hCg : genClique K G U g = C) {a b : Fin n} (hab : a ≠ b)
    (he : s(a, b) ∈ activeEdges K G U) (haC : a ∉ C) (hbC : b ∉ C) :
    (if a ∈ genSupport K G U g then (1 : ZMod 2) else 0) +
        (if b ∈ genSupport K G U g then (1 : ZMod 2) else 0) =
      if GenViolates K G U g s(a, b) then (1 : ZMod 2) else 0 := by
  have hpair : s(a, b).toFinset = {a, b} := by
    ext z
    simp [Sym2.mem_toFinset]
  by_cases ha : a ∈ genSupport K G U g <;> by_cases hb : b ∈ genSupport K G U g
  · have hinter : s(a, b).toFinset ∩ genSupport K G U g = {a, b} := by
      ext z
      simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        exact hz.1
      · rintro (rfl | rfl) <;> exact ⟨by simp, ‹_›⟩
    have hnv : ¬ GenViolates K G U g s(a, b) := by
      intro hviol
      have hc := (genViolates_iff.mp hviol).2.1
      rw [hinter, Finset.card_pair hab] at hc
      omega
    simp only [ha, hb, hnv, ↓reduceIte]
    decide
  · have hinter : s(a, b).toFinset ∩ genSupport K G U g = {a} := by
      ext z
      simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact absurd hz hb
      · rintro rfl
        exact ⟨Or.inl rfl, ha⟩
    have hsdiff : s(a, b).toFinset \ genSupport K G U g = {b} := by
      ext z
      simp only [hpair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact absurd ha hz
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hb⟩
    have hv : GenViolates K G U g s(a, b) := by
      rw [genViolates_iff]
      refine ⟨he, ?_, ?_⟩
      · rw [hinter, Finset.card_singleton]
      · rw [hsdiff, Finset.singleton_subset_iff, hCg]
        exact hbC
    simp only [ha, hb, hv, ↓reduceIte, add_zero]
  · have hinter : s(a, b).toFinset ∩ genSupport K G U g = {b} := by
      ext z
      simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact absurd hz ha
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hb⟩
    have hsdiff : s(a, b).toFinset \ genSupport K G U g = {a} := by
      ext z
      simp only [hpair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact absurd hb hz
      · rintro rfl
        exact ⟨Or.inl rfl, ha⟩
    have hv : GenViolates K G U g s(a, b) := by
      rw [genViolates_iff]
      refine ⟨he, ?_, ?_⟩
      · rw [hinter, Finset.card_singleton]
      · rw [hsdiff, Finset.singleton_subset_iff, hCg]
        exact haC
    simp only [ha, hb, hv, ↓reduceIte, zero_add]
  · have hinter : s(a, b).toFinset ∩ genSupport K G U g = ∅ := by
      ext z
      simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    have hnv : ¬ GenViolates K G U g s(a, b) := by
      intro hviol
      have hc := (genViolates_iff.mp hviol).2.1
      rw [hinter, Finset.card_empty] at hc
      omega
    simp only [ha, hb, hnv, ↓reduceIte, add_zero]

/-- Kernel-induced mirror compatibility: for `α ∈ ker V`
and any vertex subset `C`, the selected block `(S_C, C)` is mirror-compatible with `F`. -/
theorem kernel_induced_mirrorCompatible {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {α : GenIndex K G U → ZMod 2} (hα : α ∈ LinearMap.ker (violationMap K G U))
    {C : Finset (Fin n)} :
    IsMirrorCompatible K G U (selectedBlockSupport K G U α C) C := by
  intro e he hcross
  have heG : e ∈ G.edgeFinset := activeEdges_subset_edgeFinset G U hU he
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset heG
  rcases sym2_cross_endpoints hnd hcross with ⟨a, b, hab, rfl, haS, hbS, hsdiff⟩
  rw [hsdiff, Finset.singleton_subset_iff]
  have haC : a ∉ C :=
    Finset.disjoint_left.mp (selectedBlockSupport_disjoint_clique hU α C) haS
  by_contra hbC
  let αC : Finset (GenIndex K G U) := (cliqueGenerators K G U C).filter fun g ↦ α g = 1
  have ha_sum :
      (∑ g ∈ αC, if a ∈ genSupport K G U g then (1 : ZMod 2) else 0) = 1 :=
    mem_selectedBlockSupport_iff_indicator.mp haS
  have hb_ne :
      (∑ g ∈ αC, if b ∈ genSupport K G U g then (1 : ZMod 2) else 0) ≠ 1 := by
    intro h1
    exact hbS (mem_selectedBlockSupport_iff_indicator.mpr h1)
  have hb_sum :
      (∑ g ∈ αC, if b ∈ genSupport K G U g then (1 : ZMod 2) else 0) = 0 := by
    rcases zmod2_eq_zero_or_one _ with h0 | h1
    · exact h0
    · exact absurd h1 hb_ne
  have hcongr :
      ∑ g ∈ αC,
          ((if a ∈ genSupport K G U g then (1 : ZMod 2) else 0) +
            (if b ∈ genSupport K G U g then (1 : ZMod 2) else 0)) =
        ∑ g ∈ αC, (if GenViolates K G U g s(a, b) then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro g hg
    have hCg : genClique K G U g = C := mem_cliqueGenerators.mp (Finset.mem_filter.mp hg).1
    exact genViolates_indicator_pair hCg hab he haC hbC
  have hsum_viol :
      ∑ g ∈ αC, (if GenViolates K G U g s(a, b) then (1 : ZMod 2) else 0) = 1 := by
    rw [← hcongr, Finset.sum_add_distrib, ha_sum, hb_sum, add_zero]
  have hex : ∃ g ∈ αC, GenViolates K G U g s(a, b) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ g ∈ αC, (if GenViolates K G U g s(a, b) then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun g hg ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnone g hg)
    rw [hzero] at hsum_viol
    exact zero_ne_one hsum_viol
  rcases hex with ⟨g₀, hg₀, hviol₀⟩
  have hCg₀ : genClique K G U g₀ = C := mem_cliqueGenerators.mp (Finset.mem_filter.mp hg₀).1
  have hmemL : (s(a, b), C) ∈ labeledViolations K G U :=
    mem_labeledViolations.mpr ⟨g₀, hviol₀, hCg₀⟩
  have hker_coord : violationMap K G U α ⟨(s(a, b), C), hmemL⟩ = 0 := by
    rw [LinearMap.mem_ker] at hα
    exact congrFun hα ⟨(s(a, b), C), hmemL⟩
  rw [violationMap_apply_coord] at hker_coord
  have hrewrite :
      ∑ g : GenIndex K G U,
          (if genClique K G U g = C ∧ GenViolates K G U g s(a, b) then (1 : ZMod 2) else 0) *
            α g =
        ∑ g ∈ αC, if GenViolates K G U g s(a, b) then (1 : ZMod 2) else 0 := by
    dsimp only [αC]
    rw [Finset.sum_filter, cliqueGenerators, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro g _
    rcases zmod2_eq_zero_or_one (α g) with h0 | h1
    · simp [h0]
    · by_cases hCeq : genClique K G U g = C <;> by_cases hv : GenViolates K G U g s(a, b) <;>
        simp [h1, hCeq, hv]
  change ∑ g : GenIndex K G U,
      (if genClique K G U g = C ∧ GenViolates K G U g s(a, b) then (1 : ZMod 2) else 0) *
        α g = 0 at hker_coord
  rw [hrewrite, hsum_viol] at hker_coord
  exact one_ne_zero hker_coord

end Papers.arxiv_2607_27213
