module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14628.RankFunction

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Functional Representability and Contraction-Closure

This module formalizes the first half of Section 3.2 (`L789–989`) of Berrekkal, Ellis-Monaghan,
Moody, and de Mulatier, *A formal framework for higher-order spin models via hypergraphs,
polymatroids, and the Tutte polynomial* (`arXiv:2608.14628v1`).

## Main declarations

- Solution sets (`L793–805`): `InteractionFamily.solutionSet`,
  `HypergraphicalModel.solutionSet`, `HypergraphicalModel.subsetSolutionSet`,
  `HypergraphicalModel.countingFunc_eq_natCard_solutionSet`.
- Functional representability: `FuncDecomp`,
  `InteractionFamily.IsFuncRepr`.
- Examples: `boolParityIsing_isFuncRepr`, `orFamily`,
  `orFamily_isBoolean`, `orFamily_isLoopblind`, `orFamily_not_isFuncRepr`.
- Dependency map uniqueness: `FuncDecomp.sigma_perm_indep`,
  `FuncDecomp.sigma_const_dep`, `FuncDecomp.exists_symmetric_fun`, `FuncDecomp.card_indep_eq`,
  `FuncDecomp.card_dep_eq`, `FuncDecomp.sigma_eq_of_equiv`.
- Model functional representation: `FuncDecomp.indepVerts`,
  `FuncDecomp.depVerts`, `FuncDecomp.extendVerts`, `FuncDecomp.inducedModelSolutionEquiv`,
  `InteractionFamily.IsFuncRepr.inducedModel_solutionSet`.
- Contraction-closure: `FuncDecomp.indepCast`,
  `FuncDecomp.depCast`, `FuncDecomp.extendSigma`, `InteractionFamily.IsContractionClosedAt`,
  `InteractionFamily.IsContractionClosed`.
- Examples: `boolParityIsing_ex314`, `mixFamily`,
  `mixFamily_isBoolean`, `mixFamily_exists_funcDecomp`,
  `mixFamily_not_isContractionClosedAt_three`, `mixFamily_not_isContractionClosed`,
  `mixFamily_not_isLoopblind`, `mixFamily_not_isFuncRepr`.
- Uniqueness & decomposition independence: `InteractionFamily.contractionClosed_subset_unique`,
  `InteractionFamily.isContractionClosedAt_of_funcDecomp`,
  `InteractionFamily.contractionClosed_of_decomp`.

## Source notes

In `\label{ex:contraction_closure}` (`L951–962` of `mainaxv.tex`),
`mixFamily` satisfies `IsBoolean` and admits a `FuncDecomp` for every `k : ℕ`, while failing
contraction-closure at `k = k' = 3` (`mixFamily_not_isContractionClosedAt_three`); in addition,
`mixFamily` is not loopblind (`mixFamily_not_isLoopblind`, witnessed on `k = 2`, `A = {0, 0, 1}`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Solution Sets (`L793–805`) -/

namespace InteractionFamily

section SolutionSets

variable {S : Type*}

/-- Solution set `K_{Φ^k} = {s : Fin k → S | Φ^k(s) = 1}` of an interaction family `I`. -/
def solutionSet (I : InteractionFamily S) (k : ℕ) : Set (Fin k → S) := {s | I.phi k s = 1}

/-- Definitional unfolding of `InteractionFamily.solutionSet`. -/
lemma solutionSet_def (I : InteractionFamily S) (k : ℕ) :
    I.solutionSet k = {s | I.phi k s = 1} := by rfl

/-- Membership in `I.solutionSet k`. -/
@[simp] lemma mem_solutionSet (I : InteractionFamily S) (k : ℕ) (s : Fin k → S) :
    s ∈ I.solutionSet k ↔ I.phi k s = 1 := by rfl

end SolutionSets

end InteractionFamily

namespace HypergraphicalModel

section SolutionSets

variable {V E S : Type*} {H : MultisetHypergraph V E}

/-- Solution set `K_{φ^e} = {s : H.verts → S | φ^e(s) = 1}` of edge `e` in model `M`. -/
def solutionSet (M : HypergraphicalModel H S) (e : E) : Set (H.verts → S) := {s | M.phi e s = 1}

/-- Definitional unfolding of `HypergraphicalModel.solutionSet`. -/
lemma solutionSet_def (M : HypergraphicalModel H S) (e : E) :
    M.solutionSet e = {s | M.phi e s = 1} := by rfl

/-- Membership in `M.solutionSet e`. -/
@[simp] lemma mem_solutionSet (M : HypergraphicalModel H S) (e : E) (s : H.verts → S) :
    s ∈ M.solutionSet e ↔ M.phi e s = 1 := by rfl

/-- Solution set `K_A = ⋂_{e ∈ A ∩ H.edges} K_{φ^e}` for a subset `A : Finset E`. -/
def subsetSolutionSet (M : HypergraphicalModel H S) (A : Finset E) : Set (H.verts → S) :=
  {s | ∀ e ∈ A, e ∈ H.edges → M.phi e s = 1}

/-- Definitional unfolding of `HypergraphicalModel.subsetSolutionSet`. -/
lemma subsetSolutionSet_def (M : HypergraphicalModel H S) (A : Finset E) :
    M.subsetSolutionSet A = {s | ∀ e ∈ A, e ∈ H.edges → M.phi e s = 1} := by rfl

/-- Membership in `M.subsetSolutionSet A`. -/
@[simp] lemma mem_subsetSolutionSet (M : HypergraphicalModel H S) (A : Finset E)
    (s : H.verts → S) :
    s ∈ M.subsetSolutionSet A ↔ ∀ e ∈ A, e ∈ H.edges → M.phi e s = 1 := by rfl

/-- For `A ⊆ H.edges`, `M.subsetSolutionSet A` equals `⋂ e ∈ A, M.solutionSet e`. -/
lemma subsetSolutionSet_eq_biInter (M : HypergraphicalModel H S) {A : Finset E}
    (hA : A ⊆ H.edges) :
    M.subsetSolutionSet A = ⋂ e ∈ A, M.solutionSet e := by
  ext s; simp only [mem_subsetSolutionSet, Set.mem_iInter, mem_solutionSet]
  exact ⟨fun h e he ↦ h e he (hA he), fun h e he _ ↦ h e he⟩

/-- `M.subsetSolutionSet` depends only on `A ∩ H.edges`. -/
@[simp] lemma subsetSolutionSet_inter_edges [DecidableEq E] (M : HypergraphicalModel H S)
    (A : Finset E) :
    M.subsetSolutionSet (A ∩ H.edges) = M.subsetSolutionSet A := by
  ext s; simp only [mem_subsetSolutionSet, Finset.mem_inter, and_imp]
  exact ⟨fun h e heA heH ↦ h e heA heH heH, fun h e heA _ heH ↦ h e heA heH⟩

/-- The counting function `M.countingFunc A` equals `Nat.card (M.subsetSolutionSet A)`. -/
lemma countingFunc_eq_natCard_solutionSet (M : HypergraphicalModel H S) (A : Finset E) :
    M.countingFunc A = Nat.card (M.subsetSolutionSet A) := by
  rw [countingFunc_def]; rfl

end SolutionSets

end HypergraphicalModel

/-! ### 2. Functional Representability (`def:funcrepr`, `L839–845`) -/

/-- A *functional decomposition* of `Φ^k : (Fin k → S) → ℂ` consists of a partition
`[k] = indep ⊔ dep` together with a dependency map `sigma : (indep → S) → (dep → S)` such that
`Φ^k(s) = 1 ↔ s|_dep = sigma (s|_indep)`. -/
structure FuncDecomp {S : Type*} (I : InteractionFamily S) (k : ℕ) where
  /-- The independent coordinate indices `I ⊆ Fin k`. -/
  indep : Finset (Fin k)
  /-- The dependent coordinate indices `D ⊆ Fin k`. -/
  dep : Finset (Fin k)
  /-- Disjointness of `I` and `D`. -/
  disjoint : Disjoint indep dep
  /-- Covering condition `I ∪ D = Finset.univ`. -/
  union_univ : indep ∪ dep = Finset.univ
  /-- The dependency map `σ : S^I → S^D`. -/
  sigma : (indep → S) → (dep → S)
  /-- Characterization of `K_{Φ^k}` as the graph of `σ`. -/
  mem_iff : ∀ s : Fin k → S,
    I.phi k s = 1 ↔ ∀ j : dep, s j.1 = sigma (fun i : indep ↦ s i.1) j

namespace FuncDecomp

section Basic

variable {S : Type*} {I : InteractionFamily S} {k : ℕ}

/-- Every index outside `d.indep` belongs to `d.dep`. -/
lemma mem_dep_of_notMem_indep (d : FuncDecomp I k) {i : Fin k} (hi : i ∉ d.indep) :
    i ∈ d.dep :=
  (Finset.mem_union.mp (d.union_univ.symm ▸ Finset.mem_univ i)).resolve_left hi

/-- Every index outside `d.dep` belongs to `d.indep`. -/
lemma mem_indep_of_notMem_dep (d : FuncDecomp I k) {i : Fin k} (hi : i ∉ d.dep) :
    i ∈ d.indep :=
  (Finset.mem_union.mp (d.union_univ.symm ▸ Finset.mem_univ i)).resolve_right hi

/-- No index lies in both `d.indep` and `d.dep`. -/
lemma notMem_dep_of_mem_indep (d : FuncDecomp I k) {i : Fin k} (hi : i ∈ d.indep) :
    i ∉ d.dep := Finset.disjoint_left.mp d.disjoint hi

/-- No index lies in both `d.dep` and `d.indep`. -/
lemma notMem_indep_of_mem_dep (d : FuncDecomp I k) {i : Fin k} (hi : i ∈ d.dep) :
    i ∉ d.indep := Finset.disjoint_right.mp d.disjoint hi

/-- `#d.indep + #d.dep = k`. -/
lemma card_indep_add_card_dep (d : FuncDecomp I k) : #d.indep + #d.dep = k := by
  rw [← Finset.card_union_of_disjoint d.disjoint, d.union_univ, Finset.card_fin]

/-- Extend an independent spin assignment `sI : d.indep → S` to a full configuration on
`Fin k` using `d.sigma`. -/
def extend (d : FuncDecomp I k) (sI : d.indep → S) (i : Fin k) : S :=
  if hi : i ∈ d.indep then sI ⟨i, hi⟩ else d.sigma sI ⟨i, d.mem_dep_of_notMem_indep hi⟩

/-- Definitional unfolding of `FuncDecomp.extend`. -/
lemma extend_def (d : FuncDecomp I k) (sI : d.indep → S) (i : Fin k) :
    d.extend sI i =
      if hi : i ∈ d.indep then sI ⟨i, hi⟩ else d.sigma sI ⟨i, d.mem_dep_of_notMem_indep hi⟩ :=
  by rfl

/-- Evaluation of `d.extend sI` on an independent index `i ∈ d.indep`. -/
@[simp] lemma extend_of_mem_indep (d : FuncDecomp I k) (sI : d.indep → S) {i : Fin k}
    (hi : i ∈ d.indep) : d.extend sI i = sI ⟨i, hi⟩ := by
  rw [extend_def]; exact dite_eq_left hi

/-- Evaluation of `d.extend sI` on a dependent index `j ∈ d.dep`. -/
@[simp] lemma extend_of_mem_dep (d : FuncDecomp I k) (sI : d.indep → S) {j : Fin k}
    (hj : j ∈ d.dep) : d.extend sI j = d.sigma sI ⟨j, hj⟩ := by
  rw [extend_def, dite_eq_right (d.notMem_indep_of_mem_dep hj)]

/-- Restricting `d.extend sI` back to `d.indep` recovers `sI`. -/
lemma restrict_extend_indep (d : FuncDecomp I k) (sI : d.indep → S) :
    (fun i : d.indep ↦ d.extend sI i.1) = sI := by
  funext i; exact d.extend_of_mem_indep sI i.2

/-- Restricting `d.extend sI` to `d.dep` recovers `d.sigma sI`. -/
lemma restrict_extend_dep (d : FuncDecomp I k) (sI : d.indep → S) :
    (fun j : d.dep ↦ d.extend sI j.1) = d.sigma sI := by
  funext j; exact d.extend_of_mem_dep sI j.2

/-- Every extended configuration `d.extend sI` belongs to the solution set of `I.phi k`. -/
@[simp] lemma phi_extend_eq_one (d : FuncDecomp I k) (sI : d.indep → S) :
    I.phi k (d.extend sI) = 1 := by
  rw [d.mem_iff]; intro j; simp

/-- `d.extend` is injective. -/
lemma extend_injective (d : FuncDecomp I k) : Function.Injective d.extend := by
  intro s₁ s₂ h; funext i
  have hi := congrFun h i.1
  rwa [d.extend_of_mem_indep s₁ i.2, d.extend_of_mem_indep s₂ i.2] at hi

/-- Equivalence between `(d.indep → S)` and `I.solutionSet k`. -/
def solutionSetEquiv (d : FuncDecomp I k) : (d.indep → S) ≃ I.solutionSet k where
  toFun sI := ⟨d.extend sI, (I.mem_solutionSet k _).mpr (d.phi_extend_eq_one sI)⟩
  invFun s i := s.1 i.1
  left_inv sI := d.restrict_extend_indep sI
  right_inv s := by
    ext x
    change d.extend (fun i : d.indep ↦ s.1 i.1) x = s.1 x
    by_cases hx : x ∈ d.indep
    · exact d.extend_of_mem_indep _ hx
    · have hxd := d.mem_dep_of_notMem_indep hx
      rw [d.extend_of_mem_dep _ hxd]
      exact ((d.mem_iff s.1).mp ((I.mem_solutionSet k _).mp s.2) ⟨x, hxd⟩).symm

/-- Forward action of `d.solutionSetEquiv`. -/
@[simp] lemma solutionSetEquiv_apply (d : FuncDecomp I k) (sI : d.indep → S) :
    (d.solutionSetEquiv sI : Fin k → S) = d.extend sI := by rfl

/-- Inverse action of `d.solutionSetEquiv`. -/
@[simp] lemma solutionSetEquiv_symm_apply (d : FuncDecomp I k) (s : I.solutionSet k)
    (i : d.indep) :
    d.solutionSetEquiv.symm s i = s.1 i.1 := by rfl

/-- Characterization of `I.solutionSet k` as the range of `d.extend`. -/
lemma solutionSet_eq_range (d : FuncDecomp I k) :
    I.solutionSet k = Set.range d.extend := by
  ext s
  refine ⟨fun hs ↦ ⟨d.solutionSetEquiv.symm ⟨s, hs⟩,
    congrArg Subtype.val (d.solutionSetEquiv.apply_symm_apply ⟨s, hs⟩)⟩,
    fun ⟨_, h⟩ ↦ (I.mem_solutionSet k s).mpr (h ▸ d.phi_extend_eq_one _)⟩

/-- Cardinality of `I.solutionSet k` equals `|S| ^ |I|`. -/
lemma natCard_solutionSet (d : FuncDecomp I k) :
    Nat.card (I.solutionSet k) = Nat.card S ^ #d.indep := by
  rw [← Nat.card_congr d.solutionSetEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := d.indep), Fintype.card_coe]

end Basic

end FuncDecomp

namespace InteractionFamily

/-- Definition 3.9 (`def:funcrepr`): A loopblind boolean interaction family `I` is
*functionally representable* if every `k : ℕ` admits a functional decomposition `FuncDecomp I k`. -/
def IsFuncRepr {S : Type*} (I : InteractionFamily S) : Prop :=
  I.IsLoopblind ∧ I.IsBoolean ∧ ∀ k : ℕ, Nonempty (FuncDecomp I k)

/-- Characterization of `InteractionFamily.IsFuncRepr`. -/
lemma isFuncRepr_iff {S : Type*} (I : InteractionFamily S) :
    I.IsFuncRepr ↔ I.IsLoopblind ∧ I.IsBoolean ∧ ∀ k : ℕ, Nonempty (FuncDecomp I k) :=
  Iff.rfl

end InteractionFamily

/-! ### 3. Examples of Functional Representability (Example 3.10) -/

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    have hv := ZMod.val_lt x; rw [← ZMod.natCast_zmod_val x]
    rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h <;> simp [h]
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> decide

private lemma ite_10_eq_one_iff (P : Prop) [Decidable P] :
    (if P then (1 : ℂ) else 0) = 1 ↔ P := by
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero.symm h

private lemma ite_10_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℂ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc (h.mp hp)).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (hp (h.mpr hc)).elim]

private lemma zmod2_sum_decomp_iff (n : ℕ) (s : Fin (n + 1) → ZMod 2) :
    ((if (∑ i : Fin (n + 1), s i) = 0 then (1 : ℂ) else 0) = 1) ↔
      ∀ j : ({Fin.last n} : Finset (Fin (n + 1))),
        s j.1 = ∑ i : (Finset.univ.erase (Fin.last n) : Finset (Fin (n + 1))), s i.1 := by
  have hsum : ∑ i : Fin (n + 1), s i =
      (∑ i ∈ Finset.univ.erase (Fin.last n), s i) + s (Fin.last n) :=
    (Finset.sum_erase_add Finset.univ s (Finset.mem_univ (Fin.last n))).symm
  have hattach :
      ∑ i : (Finset.univ.erase (Fin.last n) : Finset (Fin (n + 1))), s i.1 =
        ∑ i ∈ Finset.univ.erase (Fin.last n), s i :=
    Finset.sum_attach (Finset.univ.erase (Fin.last n)) s
  rw [ite_10_eq_one_iff, hsum, zmod2_add_eq_zero_iff, ← hattach]
  refine ⟨fun hs j ↦ ?_, fun hj ↦ hj ⟨Fin.last n, Finset.mem_singleton_self _⟩⟩
  rw [Finset.mem_singleton.mp j.2]; exact hs

/-- Explicit functional decomposition of `boolParityIsingFamily` at arity `k`. -/
def boolParityIsingDecomp : (k : ℕ) → FuncDecomp boolParityIsingFamily k
  | 0 =>
    { indep := ∅
      dep := ∅
      disjoint := Finset.disjoint_empty_left ∅
      union_univ := by ext i; exact Fin.elim0 i
      sigma := fun _ j ↦ Fin.elim0 j.1
      mem_iff := fun s ↦ by
        simp only [boolParityIsingFamily_phi, Finset.univ_eq_empty, Finset.sum_empty,
          ↓reduceIte, true_iff]
        exact fun j ↦ Fin.elim0 j.1 }
  | n + 1 =>
    { indep := Finset.univ.erase (Fin.last n)
      dep := {Fin.last n}
      disjoint := by simp
      union_univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_singleton, iff_true]; exact ne_or_eq i (Fin.last n)
      sigma := fun sI _ ↦ ∑ i : (Finset.univ.erase (Fin.last n) : Finset (Fin (n + 1))), sI i
      mem_iff := fun s ↦ by rw [boolParityIsingFamily_phi]; exact zmod2_sum_decomp_iff n s }

@[simp] lemma boolParityIsingDecomp_succ_indep (n : ℕ) :
    (boolParityIsingDecomp (n + 1)).indep = Finset.univ.erase (Fin.last n) := by rfl

@[simp] lemma boolParityIsingDecomp_succ_dep (n : ℕ) :
    (boolParityIsingDecomp (n + 1)).dep = {Fin.last n} := by rfl

@[simp] lemma boolParityIsingDecomp_succ_sigma (n : ℕ)
    (sI : (boolParityIsingDecomp (n + 1)).indep → ZMod 2)
    (j : (boolParityIsingDecomp (n + 1)).dep) :
    (boolParityIsingDecomp (n + 1)).sigma sI j =
      ∑ i : (Finset.univ.erase (Fin.last n) : Finset (Fin (n + 1))),
        sI ⟨i.1, (boolParityIsingDecomp_succ_indep n).symm ▸ i.2⟩ := by rfl

/-- Example 3.10 (`ex:func_repr`, positive part): `boolParityIsingFamily` is functionally
representable. -/
theorem boolParityIsing_isFuncRepr : boolParityIsingFamily.IsFuncRepr :=
  ⟨boolParityIsing_isLoopblind, boolParityIsingFamily_isBoolean, fun k ↦
    ⟨boolParityIsingDecomp k⟩⟩

/-- Example 3.10 (`ex:func_repr`, negative part): The boolean *OR interaction family* `I^{Or}`
on spin set `ZMod 2`, with `Φ^k_{Or}(s) = 1` iff at least one coordinate equals `1`. -/
def orFamily : InteractionFamily (ZMod 2) where
  phi k s := if ∃ i : Fin k, s i = 1 then 1 else 0
  symm k σ s := ite_10_congr
    ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simp [hi]⟩⟩

/-- Evaluation formula for `orFamily`. -/
@[simp] lemma orFamily_phi (k : ℕ) (s : Fin k → ZMod 2) :
    orFamily.phi k s = if ∃ i : Fin k, s i = 1 then 1 else 0 := by rfl

/-- Multiset evaluation formula for `orFamily`. -/
lemma orFamily_evalMultiset (m : Multiset (ZMod 2)) :
    orFamily.evalMultiset m = if ∃ x ∈ m, x = 1 then 1 else 0 := by
  induction m using Quot.inductionOn with
  | h l =>
    change orFamily.evalMultiset (l : Multiset (ZMod 2)) =
      if ∃ x ∈ (l : Multiset (ZMod 2)), x = 1 then 1 else 0
    rw [InteractionFamily.evalMultiset_coe, orFamily_phi]
    refine ite_10_congr ?_
    simp only [Multiset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨l[i], List.getElem_mem _, hi⟩,
      fun ⟨x, hx, h⟩ ↦ by obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx; exact ⟨i, hi.trans h⟩⟩

/-- `orFamily` is boolean. -/
theorem orFamily_isBoolean : orFamily.IsBoolean := by
  rw [InteractionFamily.isBoolean_iff]
  intro k s; rw [orFamily_phi]; split_ifs <;> simp

/-- `orFamily` is loopblind, reducing any multiset `A` to `A.toFinset`. -/
theorem orFamily_isLoopblind : orFamily.IsLoopblind := by
  refine orFamily.isLoopblind_of_exists fun k _ A _ ↦ ?_
  refine ⟨A.toFinset, fun i hi ↦ Multiset.mem_toFinset.mp hi, fun s ↦ ?_⟩
  rw [orFamily_evalMultiset, orFamily_evalMultiset]
  exact ite_10_congr (by simp [Multiset.mem_map])

/-- Cardinality of the `k`-ary solution set of `orFamily` is `2^k - 1`. -/
lemma card_orFamily_solutionSet (k : ℕ) :
    Nat.card (orFamily.solutionSet k) = 2 ^ k - 1 := by
  classical
  have hsol : orFamily.solutionSet k =
      ((Finset.univ.erase (fun _ : Fin k ↦ (0 : ZMod 2)) : Finset (Fin k → ZMod 2)) :
        Set (Fin k → ZMod 2)) := by
    ext s
    simp only [InteractionFamily.mem_solutionSet, orFamily_phi, Finset.mem_coe,
      Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hnot : (∃ i : Fin k, s i = 1) ↔ s ≠ fun _ ↦ 0 := by
      refine ⟨fun ⟨i, hi⟩ h0 ↦ absurd (hi.symm.trans (congrFun h0 i)) (by decide), fun hs ↦ ?_⟩
      by_contra hnone; push Not at hnone
      exact hs (funext fun i ↦ (h01 (s i)).resolve_right (hnone i))
    split_ifs with h
    · exact iff_of_true rfl (hnot.mp h)
    · exact iff_of_false (by norm_num) (fun hne ↦ h (hnot.mpr hne))
  rw [hsol, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- Example 3.10 (`ex:func_repr`, negative part): `orFamily` is not functionally representable,
because `|K_{Φ^2_{Or}}| = 3` cannot equal `2^{|I|}`. -/
theorem orFamily_not_isFuncRepr : ¬ orFamily.IsFuncRepr := by
  intro h; obtain ⟨d⟩ := h.2.2 2
  have hcard := d.natCard_solutionSet
  rw [card_orFamily_solutionSet 2, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at hcard
  have := d.card_indep_add_card_dep
  rcases (by omega : #d.indep = 0 ∨ #d.indep = 1 ∨ #d.indep = 2) with hc | hc | hc <;>
    simp [hc] at hcard

/-! ### 4. Uniqueness of the Dependency Map (Proposition 3.11) -/

namespace FuncDecomp

section Uniqueness

variable {S : Type*} {I : InteractionFamily S} {k : ℕ}

/-- Proposition 3.11(1) (`prop:func_decomp_equiv`), input-symmetry part: `d.sigma` is invariant
under arbitrary permutations of the independent coordinate set `d.indep`. -/
theorem sigma_perm_indep (d : FuncDecomp I k) (π : Equiv.Perm d.indep) (sI : d.indep → S) :
    d.sigma (sI ∘ π) = d.sigma sI := by
  let πhat : Equiv.Perm (Fin k) :=
    { toFun := fun i ↦ if hi : i ∈ d.indep then (π ⟨i, hi⟩).1 else i
      invFun := fun i ↦ if hi : i ∈ d.indep then (π.symm ⟨i, hi⟩).1 else i
      left_inv := fun i ↦ by by_cases hi : i ∈ d.indep <;> simp [hi, (π _).2]
      right_inv := fun i ↦ by by_cases hi : i ∈ d.indep <;> simp [hi, (π.symm _).2] }
  let s' : Fin k → S := d.extend sI ∘ πhat
  have hs' : I.phi k s' = 1 := by rw [I.symm k πhat (d.extend sI), d.phi_extend_eq_one sI]
  have hmem := (d.mem_iff s').mp hs'
  have hind_eq : (fun i : d.indep ↦ s' i.1) = sI ∘ π := by
    funext i; simp [s', πhat, i.2, (π i).2]
  rw [hind_eq] at hmem
  funext j
  have hj_eq : s' j.1 = d.sigma sI j := by
    simp [s', πhat, d.notMem_indep_of_mem_dep j.2, j.2]
  exact (hmem j).symm.trans hj_eq

/-- Proposition 3.11(1) (`prop:func_decomp_equiv`), constant-output part: all dependent
coordinates of `d.sigma sI` take the same value. -/
theorem sigma_const_dep (d : FuncDecomp I k) (sI : d.indep → S) (j₁ j₂ : d.dep) :
    d.sigma sI j₁ = d.sigma sI j₂ := by
  let τ : Equiv.Perm (Fin k) := Equiv.swap j₁.1 j₂.1
  let s' : Fin k → S := d.extend sI ∘ τ
  have hs' : I.phi k s' = 1 := by rw [I.symm k τ (d.extend sI), d.phi_extend_eq_one sI]
  have hind_eq : (fun i : d.indep ↦ s' i.1) = sI := by
    funext i
    have hne1 : i.1 ≠ j₁.1 := fun h ↦ d.notMem_dep_of_mem_indep i.2 (h ▸ j₁.2)
    have hne2 : i.1 ≠ j₂.1 := fun h ↦ d.notMem_dep_of_mem_indep i.2 (h ▸ j₂.2)
    simp [s', τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, i.2]
  have hmem := (d.mem_iff s').mp hs' j₁
  rw [hind_eq] at hmem
  exact hmem.symm.trans (by simp [s', τ, Equiv.swap_apply_left, j₂.2])

/-- Proposition 3.11(1) (`prop:func_decomp_equiv`): When `S` is nonempty, `d.sigma sI` has the form
`fun _ ↦ f sI` for a permutation-invariant function `f : (d.indep → S) → S`. -/
theorem exists_symmetric_fun [Nonempty S] (d : FuncDecomp I k) :
    ∃ f : (d.indep → S) → S,
      (∀ (π : Equiv.Perm d.indep) (sI : d.indep → S), f (sI ∘ π) = f sI) ∧
      ∀ (sI : d.indep → S) (j : d.dep), d.sigma sI j = f sI := by
  by_cases hne : d.dep.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    exact ⟨fun sI ↦ d.sigma sI ⟨j₀, hj₀⟩,
      fun π sI ↦ congrFun (d.sigma_perm_indep π sI) ⟨j₀, hj₀⟩,
      fun sI j ↦ d.sigma_const_dep sI j ⟨j₀, hj₀⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨a₀⟩ := ‹Nonempty S›
    exact ⟨fun _ ↦ a₀, fun _ _ ↦ rfl, fun _ j ↦ (Finset.notMem_empty j.1 (hne ▸ j.2)).elim⟩

/-- Proposition 3.11(2) (`prop:func_decomp_equiv`), size uniqueness: when `S` is finite with
`1 < |S|`, any two functional decompositions of `I.phi k` have the same number of independent
coordinates. -/
theorem card_indep_eq (hq : 1 < Nat.card S) (d₁ d₂ : FuncDecomp I k) :
    #d₁.indep = #d₂.indep :=
  Nat.pow_right_injective hq (d₁.natCard_solutionSet.symm.trans d₂.natCard_solutionSet)

/-- Size uniqueness for the dependent coordinate set `d.dep` when `S` is finite with `1 < |S|`. -/
theorem card_dep_eq (hq : 1 < Nat.card S) (d₁ d₂ : FuncDecomp I k) :
    #d₁.dep = #d₂.dep := by
  have h1 := d₁.card_indep_add_card_dep
  have h2 := d₂.card_indep_add_card_dep
  have hi := card_indep_eq hq d₁ d₂; omega

private def partPerm (d₁ d₂ : FuncDecomp I k) (eI : d₁.indep ≃ d₂.indep)
    (eD : d₁.dep ≃ d₂.dep) : Equiv.Perm (Fin k) where
  toFun x := if hx : x ∈ d₁.indep then (eI ⟨x, hx⟩).1
    else (eD ⟨x, d₁.mem_dep_of_notMem_indep hx⟩).1
  invFun y := if hy : y ∈ d₂.indep then (eI.symm ⟨y, hy⟩).1
    else (eD.symm ⟨y, d₂.mem_dep_of_notMem_indep hy⟩).1
  left_inv x := by
    by_cases hx : x ∈ d₁.indep
    · simp [hx, (eI ⟨x, hx⟩).2]
    · simp [hx, d₂.notMem_indep_of_mem_dep (eD ⟨x, d₁.mem_dep_of_notMem_indep hx⟩).2]
  right_inv y := by
    by_cases hy : y ∈ d₂.indep
    · simp [hy, (eI.symm ⟨y, hy⟩).2]
    · simp [hy, d₁.notMem_indep_of_mem_dep (eD.symm ⟨y, d₂.mem_dep_of_notMem_indep hy⟩).2]

private lemma partPerm_indep (d₁ d₂ : FuncDecomp I k) (eI : d₁.indep ≃ d₂.indep)
    (eD : d₁.dep ≃ d₂.dep) {i : Fin k} (hi : i ∈ d₁.indep) :
    partPerm d₁ d₂ eI eD i = (eI ⟨i, hi⟩).1 := dite_eq_left hi

private lemma partPerm_dep (d₁ d₂ : FuncDecomp I k) (eI : d₁.indep ≃ d₂.indep)
    (eD : d₁.dep ≃ d₂.dep) {j : Fin k} (hj : j ∈ d₁.dep) :
    partPerm d₁ d₂ eI eD j = (eD ⟨j, hj⟩).1 := dite_eq_right (d₁.notMem_indep_of_mem_dep hj)

private lemma partPerm_symm_indep (d₁ d₂ : FuncDecomp I k) (eI : d₁.indep ≃ d₂.indep)
    (eD : d₁.dep ≃ d₂.dep) {i : Fin k} (hi : i ∈ d₂.indep) :
    (partPerm d₁ d₂ eI eD).symm i = (eI.symm ⟨i, hi⟩).1 := dite_eq_left hi

private lemma partPerm_symm_dep (d₁ d₂ : FuncDecomp I k) (eI : d₁.indep ≃ d₂.indep)
    (eD : d₁.dep ≃ d₂.dep) {j : Fin k} (hj : j ∈ d₂.dep) :
    (partPerm d₁ d₂ eI eD).symm j = (eD.symm ⟨j, hj⟩).1 :=
  dite_eq_right (d₂.notMem_indep_of_mem_dep hj)

/-- Proposition 3.11(2) (`prop:func_decomp_equiv`), map uniqueness: under any coordinate bijections
`eI : d₁.indep ≃ d₂.indep` and `eD : d₁.dep ≃ d₂.dep`, the dependency maps `d₁.sigma` and
`d₂.sigma` coincide. -/
theorem sigma_eq_of_equiv (d₁ d₂ : FuncDecomp I k)
    (eI : d₁.indep ≃ d₂.indep) (eD : d₁.dep ≃ d₂.dep)
    (sI : d₁.indep → S) (j : d₁.dep) :
    d₂.sigma (sI ∘ eI.symm) (eD j) = d₁.sigma sI j := by
  let π := partPerm d₁ d₂ eI eD
  let s₂ : Fin k → S := d₁.extend sI ∘ π.symm
  have hs₂ : I.phi k s₂ = 1 := by
    rw [I.symm k π.symm (d₁.extend sI), d₁.phi_extend_eq_one sI]
  have hind : (fun i₂ : d₂.indep ↦ s₂ i₂.1) = sI ∘ eI.symm := by
    funext i₂; simp [s₂, π, partPerm_symm_indep d₁ d₂ eI eD i₂.2, (eI.symm i₂).2]
  have hmem := (d₂.mem_iff s₂).mp hs₂ (eD j)
  rw [hind] at hmem
  have hval : s₂ (eD j).1 = d₁.sigma sI j := by
    simp [s₂, π, partPerm_symm_dep d₁ d₂ eI eD (eD j).2, j.2]
  exact hmem.symm.trans hval

end Uniqueness

end FuncDecomp

/-! ### 5. Model Functional Representation on Loopless Hypergraphs (Proposition 3.12) -/

namespace FuncDecomp

section ModelRep

variable {V E S : Type*} [DecidableEq V] {I : InteractionFamily S}
variable {H : MultisetHypergraph V E} {e : E}

/-- Independent vertex subset `I_v ⊆ H.edgeVerts e` transferred along `enum`. -/
def indepVerts (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) : Finset V :=
  d.indep.map ⟨fun i ↦ (enum i).1, fun _ _ h ↦ enum.injective (Subtype.ext h)⟩

/-- Definitional unfolding of `FuncDecomp.indepVerts`. -/
lemma indepVerts_def (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.indepVerts enum = d.indep.map
      ⟨fun i ↦ (enum i).1, fun _ _ h ↦ enum.injective (Subtype.ext h)⟩ := by rfl

/-- Dependent vertex subset `D_v ⊆ H.edgeVerts e` transferred along `enum`. -/
def depVerts (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) : Finset V :=
  d.dep.map ⟨fun i ↦ (enum i).1, fun _ _ h ↦ enum.injective (Subtype.ext h)⟩

/-- Definitional unfolding of `FuncDecomp.depVerts`. -/
lemma depVerts_def (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.depVerts enum = d.dep.map
      ⟨fun i ↦ (enum i).1, fun _ _ h ↦ enum.injective (Subtype.ext h)⟩ := by rfl

/-- Membership in `d.indepVerts enum`. -/
@[simp] lemma mem_indepVerts (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (v : V) :
    v ∈ d.indepVerts enum ↔ ∃ i ∈ d.indep, (enum i).1 = v := by
  rw [indepVerts_def, Finset.mem_map]; exact Iff.rfl

/-- Membership in `d.depVerts enum`. -/
@[simp] lemma mem_depVerts (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (v : V) :
    v ∈ d.depVerts enum ↔ ∃ i ∈ d.dep, (enum i).1 = v := by
  rw [depVerts_def, Finset.mem_map]; exact Iff.rfl

/-- `d.indepVerts enum` and `d.depVerts enum` are disjoint. -/
lemma disjoint_indepVerts_depVerts (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    Disjoint (d.indepVerts enum) (d.depVerts enum) := by
  rw [Finset.disjoint_left]; intro v hI hD
  obtain ⟨i, hi, rfl⟩ := (d.mem_indepVerts enum v).mp hI
  obtain ⟨j, hj, hji⟩ := (d.mem_depVerts enum (enum i).1).mp hD
  exact d.notMem_dep_of_mem_indep hi (enum.injective (Subtype.ext hji) ▸ hj)

/-- `d.indepVerts enum ∪ d.depVerts enum = H.edgeVerts e`. -/
lemma indepVerts_union_depVerts (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.indepVerts enum ∪ d.depVerts enum = H.edgeVerts e := by
  ext v; simp only [Finset.mem_union, mem_indepVerts, mem_depVerts]
  refine ⟨fun h ↦ by rcases h with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> exact (enum i).2, fun hv ↦ ?_⟩
  let i := enum.symm ⟨v, hv⟩
  have hei : (enum i).1 = v := congrArg Subtype.val (enum.apply_symm_apply ⟨v, hv⟩)
  by_cases hi : i ∈ d.indep
  · exact Or.inl ⟨i, hi, hei⟩
  · exact Or.inr ⟨i, d.mem_dep_of_notMem_indep hi, hei⟩

/-- `d.indepVerts enum ⊆ H.edgeVerts e`. -/
lemma indepVerts_subset_edgeVerts (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.indepVerts enum ⊆ H.edgeVerts e := fun _ hv ↦
  (d.indepVerts_union_depVerts enum) ▸ Finset.mem_union_left _ hv

/-- `d.depVerts enum ⊆ H.edgeVerts e`. -/
lemma depVerts_subset_edgeVerts (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.depVerts enum ⊆ H.edgeVerts e := fun _ hv ↦
  (d.indepVerts_union_depVerts enum) ▸ Finset.mem_union_right _ hv

/-- `d.indepVerts enum ⊆ H.verts` when `e ∈ H.edges`. -/
lemma indepVerts_subset_verts (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.indepVerts enum ⊆ H.verts := fun v hv ↦
  H.inc_subset_verts he ((H.mem_edgeVerts e v).mp (d.indepVerts_subset_edgeVerts enum hv))

/-- `d.depVerts enum ⊆ H.verts` when `e ∈ H.edges`. -/
lemma depVerts_subset_verts (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.depVerts enum ⊆ H.verts := fun v hv ↦
  H.inc_subset_verts he ((H.mem_edgeVerts e v).mp (d.depVerts_subset_edgeVerts enum hv))

/-- `d.indepVerts enum ⊆ H.verts \ d.depVerts enum` when `e ∈ H.edges`. -/
lemma indepVerts_subset_sdiff_depVerts (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.indepVerts enum ⊆ H.verts \ d.depVerts enum := fun _ hv ↦
  Finset.mem_sdiff.mpr ⟨d.indepVerts_subset_verts he enum hv,
    Finset.disjoint_left.mp (d.disjoint_indepVerts_depVerts enum) hv⟩

/-- Preimage under `enum` of a vertex in `d.depVerts enum` lies in `d.dep`. -/
lemma enum_symm_mem_dep (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {v : V} (hv : v ∈ d.depVerts enum) :
    enum.symm ⟨v, d.depVerts_subset_edgeVerts enum hv⟩ ∈ d.dep := by
  obtain ⟨j, hj, hjeq⟩ := (d.mem_depVerts enum v).mp hv
  rw [enum.symm_apply_eq.mpr (Subtype.ext hjeq.symm)]; exact hj

/-- Vertex-level dependency map `σ_v : (I_v → S) → (D_v → S)` transferred along `enum`. -/
def sigmaVerts (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (sI : d.indepVerts enum → S) (j : d.depVerts enum) : S :=
  d.sigma
    (fun i : d.indep ↦ sI ⟨(enum i.1).1, (d.mem_indepVerts enum _).mpr ⟨i.1, i.2, rfl⟩⟩)
    ⟨enum.symm ⟨j.1, d.depVerts_subset_edgeVerts enum j.2⟩, d.enum_symm_mem_dep enum j.2⟩

/-- Definitional unfolding of `FuncDecomp.sigmaVerts`. -/
lemma sigmaVerts_def (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (sI : d.indepVerts enum → S) (j : d.depVerts enum) :
    d.sigmaVerts enum sI j = d.sigma
      (fun i : d.indep ↦ sI ⟨(enum i.1).1, (d.mem_indepVerts enum _).mpr ⟨i.1, i.2, rfl⟩⟩)
      ⟨enum.symm ⟨j.1, d.depVerts_subset_edgeVerts enum j.2⟩, d.enum_symm_mem_dep enum j.2⟩ :=
  by rfl

/-- Extend a free configuration `s' : (H.verts \ d.depVerts enum) → S` to a full configuration
on `H.verts → S` using `d.sigmaVerts`. -/
def extendVerts (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S) (v : H.verts) : S :=
  if hv : v.1 ∈ d.depVerts enum then
    d.sigmaVerts enum
      (fun i : d.indepVerts enum ↦ s' ⟨i.1, d.indepVerts_subset_sdiff_depVerts he enum i.2⟩)
      ⟨v.1, hv⟩
  else s' ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩

/-- Definitional unfolding of `FuncDecomp.extendVerts`. -/
lemma extendVerts_def (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S) (v : H.verts) :
    d.extendVerts he enum s' v = if hv : v.1 ∈ d.depVerts enum then d.sigmaVerts enum
      (fun i : d.indepVerts enum ↦ s' ⟨i.1, d.indepVerts_subset_sdiff_depVerts he enum i.2⟩)
      ⟨v.1, hv⟩ else s' ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ := by rfl

/-- Value of `d.extendVerts` at a vertex outside `d.depVerts enum`. -/
@[simp] lemma extendVerts_of_notMem (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S) {v : H.verts}
    (hv : v.1 ∉ d.depVerts enum) :
    d.extendVerts he enum s' v = s' ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ := by
  rw [extendVerts_def]; exact dite_eq_right hv

/-- Value of `d.extendVerts` at a vertex in `d.depVerts enum`. -/
@[simp] lemma extendVerts_of_mem (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S) {v : H.verts}
    (hv : v.1 ∈ d.depVerts enum) :
    d.extendVerts he enum s' v = d.sigmaVerts enum
      (fun i : d.indepVerts enum ↦ s' ⟨i.1, d.indepVerts_subset_sdiff_depVerts he enum i.2⟩)
      ⟨v.1, hv⟩ := by rw [extendVerts_def]; exact dite_eq_left hv

private lemma list_pmap_ofFn_nodup {α β : Type*} {p : α → Prop} :
    ∀ {m : ℕ} (g : Fin m → α) (f : ∀ a, p a → β) (h : ∀ a ∈ List.ofFn g, p a),
      (List.ofFn g).pmap f h =
        List.ofFn (fun i : Fin m ↦ f (g i) (h (g i) (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  | 0, _, _, _ => by simp
  | _ + 1, g, f, h => by
    simp only [List.ofFn_succ, List.pmap_cons]; congr 1
    exact list_pmap_ofFn_nodup (fun i ↦ g i.succ) f fun a ha ↦ h a (by simp [List.ofFn_succ, ha])

private lemma inducedModel_phi_eq_phi_enum [DecidableEq E]
    (I : InteractionFamily S) (H : MultisetHypergraph V E) {e : E} (he : e ∈ H.edges)
    (hnd : (H.inc e).Nodup) (s : H.verts → S)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    (I.inducedModel H).phi e s =
      I.phi (H.inc e).card
        (fun i ↦ s ⟨(enum i).1, H.inc_subset_verts he ((H.mem_edgeVerts e _).mp (enum i).2)⟩) := by
  rw [I.inducedModel_phi_of_mem H he s, ← I.evalMultiset_ofFn]; congr 1
  rw [MultisetHypergraph.restrictState_def]
  have hndF : (List.ofFn (fun i : Fin (H.inc e).card ↦ (enum i).1) : Multiset V).Nodup := by
    rw [Multiset.coe_nodup, List.nodup_ofFn]
    exact fun i j hij ↦ enum.injective (Subtype.ext hij)
  have hm : H.inc e = (List.ofFn (fun i : Fin (H.inc e).card ↦ (enum i).1) : Multiset V) := by
    refine (Multiset.Nodup.ext hnd hndF).mpr fun v ↦ ?_
    simp only [Multiset.mem_coe, List.mem_ofFn, ← H.mem_edgeVerts e v]
    exact ⟨fun hv ↦ ⟨enum.symm ⟨v, hv⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ (enum i).2⟩
  have hpmap : ∀ (m : Multiset V) (hm' : ∀ v ∈ m, v ∈ H.verts),
      m = (List.ofFn (fun i : Fin (H.inc e).card ↦ (enum i).1) : Multiset V) →
      m.pmap (fun v hv ↦ s ⟨v, hv⟩) hm' =
        (List.ofFn (fun i : Fin (H.inc e).card ↦
          s ⟨(enum i).1, H.inc_subset_verts he ((H.mem_edgeVerts e _).mp (enum i).2)⟩) :
          Multiset S) := by
    intro m hm' heqm; subst heqm
    exact congrArg Multiset.ofList (list_pmap_ofFn_nodup _ _ _)
  exact hpmap (H.inc e) _ hm

/-- Characterization of `(I.inducedModel H).phi e s = 1` on a loopless hypergraph `H` via
`d.indepVerts enum`, `d.depVerts enum`, and `d.sigmaVerts enum`. -/
lemma inducedModel_phi_eq_one_iff [DecidableEq E]
    (d : FuncDecomp I (H.inc e).card) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (s : H.verts → S) :
    (I.inducedModel H).phi e s = 1 ↔
      ∀ j : d.depVerts enum,
        s ⟨j.1, d.depVerts_subset_verts he enum j.2⟩ =
          d.sigmaVerts enum
            (fun i : d.indepVerts enum ↦ s ⟨i.1, d.indepVerts_subset_verts he enum i.2⟩) j := by
  have hnd : (H.inc e).Nodup := (MultisetHypergraph.isLoopless_iff H).mp hH e he
  rw [inducedModel_phi_eq_phi_enum I H he hnd s enum, d.mem_iff]
  constructor
  · intro h j
    let jd := enum.symm ⟨j.1, d.depVerts_subset_edgeVerts enum j.2⟩
    have h1 := h ⟨jd, d.enum_symm_mem_dep enum j.2⟩
    have heq : (enum jd).1 = j.1 := congrArg Subtype.val (enum.apply_symm_apply _)
    have hsub : (⟨(enum jd).1, H.inc_subset_verts he ((H.mem_edgeVerts e _).mp (enum jd).2)⟩ :
        H.verts) = ⟨j.1, d.depVerts_subset_verts he enum j.2⟩ := Subtype.ext heq
    rw [hsub] at h1; rw [h1, sigmaVerts_def]
  · intro h ⟨j, hj⟩
    have hv : (enum j).1 ∈ d.depVerts enum := (d.mem_depVerts enum _).mpr ⟨j, hj, rfl⟩
    have h1 := h ⟨(enum j).1, hv⟩
    rw [sigmaVerts_def] at h1
    refine h1.trans ?_
    congr 1; exact Subtype.ext (enum.symm_apply_eq.mpr (Subtype.ext rfl))

/-- Every extended configuration `d.extendVerts he enum s'` solves edge `e` in
`I.inducedModel H`. -/
lemma inducedModel_phi_extendVerts_eq_one [DecidableEq E]
    (d : FuncDecomp I (H.inc e).card) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S) :
    (I.inducedModel H).phi e (d.extendVerts he enum s') = 1 := by
  rw [d.inducedModel_phi_eq_one_iff hH he enum]; intro j
  rw [d.extendVerts_of_mem he enum s' j.2]; congr 1; funext i
  have hi : i.1 ∉ d.depVerts enum :=
    Finset.disjoint_left.mp (d.disjoint_indepVerts_depVerts enum) i.2
  rw [d.extendVerts_of_notMem he enum s' hi]

/-- Equivalence between `((H.verts \ d.depVerts enum : Finset V) → S)` and the edge solution set
`(I.inducedModel H).solutionSet e` on a loopless hypergraph `H`. -/
def inducedModelSolutionEquiv [DecidableEq E]
    (d : FuncDecomp I (H.inc e).card) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    ((H.verts \ d.depVerts enum : Finset V) → S) ≃ (I.inducedModel H).solutionSet e where
  toFun s' :=
    ⟨d.extendVerts he enum s',
      ((I.inducedModel H).mem_solutionSet e _).mpr
        (d.inducedModel_phi_extendVerts_eq_one hH he enum s')⟩
  invFun s v := s.1 ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
  left_inv s' := funext fun v ↦ d.extendVerts_of_notMem he enum s' (Finset.mem_sdiff.mp v.2).2
  right_inv s := by
    ext v
    change d.extendVerts he enum (fun w ↦ s.1 ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩) v = s.1 v
    by_cases hv : v.1 ∈ d.depVerts enum
    · rw [d.extendVerts_of_mem he enum _ hv]
      have hs := ((I.inducedModel H).mem_solutionSet e s.1).mp s.2
      exact (((d.inducedModel_phi_eq_one_iff hH he enum s.1).mp hs) ⟨v.1, hv⟩).symm
    · exact d.extendVerts_of_notMem he enum _ hv

/-- Forward action of `d.inducedModelSolutionEquiv`. -/
@[simp] lemma inducedModelSolutionEquiv_apply [DecidableEq E]
    (d : FuncDecomp I (H.inc e).card) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S) :
    ((d.inducedModelSolutionEquiv hH he enum s') : H.verts → S) =
      d.extendVerts he enum s' := by rfl

/-- Inverse action of `d.inducedModelSolutionEquiv`. -/
@[simp] lemma inducedModelSolutionEquiv_symm_apply [DecidableEq E]
    (d : FuncDecomp I (H.inc e).card) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    (s : (I.inducedModel H).solutionSet e) (v : (H.verts \ d.depVerts enum : Finset V)) :
    (d.inducedModelSolutionEquiv hH he enum).symm s v = s.1 ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ :=
  by rfl

end ModelRep

end FuncDecomp

namespace InteractionFamily

/-- Proposition 3.12 (`prop:modelfuncrep`): For a functionally representable interaction family
`I`, a loopless hypergraph `H`, and an active edge `e ∈ H.edges`, there exist a partition
`I_v ⊔ D_v = H.edgeVerts e` and a dependency map `σ : (I_v → S) → (D_v → S)` describing
`K_{φ^e}` and inducing a bijection between `S^{V \ D_v}` and `K_{φ^e}`. -/
theorem IsFuncRepr.inducedModel_solutionSet {V E S : Type*} [DecidableEq V] [DecidableEq E]
    {I : InteractionFamily S} (hI : I.IsFuncRepr) {H : MultisetHypergraph V E}
    (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges) :
    ∃ (I_v D_v : Finset V) (σ : (I_v → S) → (D_v → S))
      (hI_sub : I_v ⊆ H.verts) (hD_sub : D_v ⊆ H.verts),
      Disjoint I_v D_v ∧ I_v ∪ D_v = H.edgeVerts e ∧
      (∀ s : H.verts → S,
        s ∈ (I.inducedModel H).solutionSet e ↔
          ∀ j : D_v, s ⟨j.1, hD_sub j.2⟩ = σ (fun i : I_v ↦ s ⟨i.1, hI_sub i.2⟩) j) ∧
      Nonempty (((H.verts \ D_v : Finset V) → S) ≃ (I.inducedModel H).solutionSet e) := by
  obtain ⟨d⟩ := hI.2.2 (H.inc e).card
  have hcard : #(H.edgeVerts e) = (H.inc e).card := by
    rw [H.edgeVerts_def, Multiset.toFinset_card_of_nodup
      ((MultisetHypergraph.isLoopless_iff H).mp hH e he)]
  let enum : Fin (H.inc e).card ≃ H.edgeVerts e :=
    (finCongr hcard.symm).trans (Finset.equivFin (H.edgeVerts e)).symm
  exact ⟨d.indepVerts enum, d.depVerts enum, d.sigmaVerts enum,
    d.indepVerts_subset_verts he enum, d.depVerts_subset_verts he enum,
    d.disjoint_indepVerts_depVerts enum, d.indepVerts_union_depVerts enum,
    fun s ↦ d.inducedModel_phi_eq_one_iff hH he enum s, ⟨d.inducedModelSolutionEquiv hH he enum⟩⟩

end InteractionFamily

/-! ### 6. Contraction-Closure (`def:contraction_closed`, `L919–934`) -/

namespace FuncDecomp

section ContractionExtension

variable {S : Type*} {I : InteractionFamily S} {k : ℕ}

/-- Image of `d.indep` in `Fin k'` under `Fin.castLEEmb hk`. -/
def indepCast (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') : Finset (Fin k') :=
  d.indep.map (Fin.castLEEmb hk)

/-- Definitional unfolding of `FuncDecomp.indepCast`. -/
lemma indepCast_def (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') :
    d.indepCast hk = d.indep.map (Fin.castLEEmb hk) := by rfl

/-- Image of `d.dep` in `Fin k'` under `Fin.castLEEmb hk`. -/
def depCast (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') : Finset (Fin k') :=
  d.dep.map (Fin.castLEEmb hk)

/-- Definitional unfolding of `FuncDecomp.depCast`. -/
lemma depCast_def (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') :
    d.depCast hk = d.dep.map (Fin.castLEEmb hk) := by rfl

/-- Membership in `d.indepCast hk`. -/
@[simp] lemma mem_indepCast (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') (j : Fin k') :
    j ∈ d.indepCast hk ↔ ∃ i ∈ d.indep, Fin.castLE hk i = j := by simp [indepCast_def]

/-- Membership in `d.depCast hk`. -/
@[simp] lemma mem_depCast (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') (j : Fin k') :
    j ∈ d.depCast hk ↔ ∃ i ∈ d.dep, Fin.castLE hk i = j := by simp [depCast_def]

/-- Membership of `Fin.castLE hk i` in `d.indepCast hk`. -/
lemma mem_indepCast_castLE (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') (i : Fin k) :
    Fin.castLE hk i ∈ d.indepCast hk ↔ i ∈ d.indep := by simp [indepCast_def]

/-- Membership of `Fin.castLE hk i` in `d.depCast hk`. -/
lemma mem_depCast_castLE (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') (i : Fin k) :
    Fin.castLE hk i ∈ d.depCast hk ↔ i ∈ d.dep := by simp [depCast_def]

/-- `d.indepCast hk` and `d.depCast hk` are disjoint. -/
lemma disjoint_indepCast_depCast (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') :
    Disjoint (d.indepCast hk) (d.depCast hk) := by
  rw [indepCast_def, depCast_def]; exact (Finset.disjoint_map _).mpr d.disjoint

/-- Any element of `d.depCast hk` has index strictly less than `k`. -/
lemma lt_of_mem_depCast (d : FuncDecomp I k) {k' : ℕ} {hk : k ≤ k'} {j : Fin k'}
    (hj : j ∈ d.depCast hk) : j.1 < k := by
  obtain ⟨i, _, rfl⟩ := (d.mem_depCast hk j).mp hj; exact i.isLt

/-- For `j ∈ d.depCast hk`, the truncated index `⟨j.1, _⟩ : Fin k` lies in `d.dep`. -/
lemma mem_dep_of_castLE_mem_depCast (d : FuncDecomp I k) {k' : ℕ} {hk : k ≤ k'} {j : Fin k'}
    (hj : j ∈ d.depCast hk) : (⟨j.1, d.lt_of_mem_depCast hj⟩ : Fin k) ∈ d.dep := by
  obtain ⟨i, hi, hij⟩ := (d.mem_depCast hk j).mp hj
  exact (Fin.ext (congrArg Fin.val hij).symm : (⟨j.1, d.lt_of_mem_depCast hj⟩ : Fin k) = i) ▸ hi

/-- Independent indices embedded via `Fin.castLE hk` lie outside `d.depCast hk`. -/
lemma castLE_indep_notMem_depCast (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k') {i : Fin k}
    (hi : i ∈ d.indep) : Fin.castLE hk i ∉ d.depCast hk :=
  (d.mem_depCast_castLE hk i).not.mpr (d.notMem_dep_of_mem_indep hi)

/-- Extension map `σ̂ : S^{[k'] \ D} → S^{[k']}` from Definition 3.13 (`def:contraction_closed`).
-/
def extendSigma (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k')
    (s : {j : Fin k' // j ∉ d.depCast hk} → S) (j : Fin k') : S :=
  if hj : j ∈ d.depCast hk then
    d.sigma
      (fun x : d.indep ↦ s ⟨Fin.castLE hk x.1, d.castLE_indep_notMem_depCast hk x.2⟩)
      ⟨⟨j.1, d.lt_of_mem_depCast hj⟩, d.mem_dep_of_castLE_mem_depCast hj⟩
  else s ⟨j, hj⟩

/-- Definitional unfolding of `FuncDecomp.extendSigma`. -/
lemma extendSigma_def (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k')
    (s : {j : Fin k' // j ∉ d.depCast hk} → S) (j : Fin k') :
    d.extendSigma hk s j = if hj : j ∈ d.depCast hk then d.sigma
      (fun x : d.indep ↦ s ⟨Fin.castLE hk x.1, d.castLE_indep_notMem_depCast hk x.2⟩)
      ⟨⟨j.1, d.lt_of_mem_depCast hj⟩, d.mem_dep_of_castLE_mem_depCast hj⟩ else s ⟨j, hj⟩ :=
  by rfl

/-- Evaluation of `d.extendSigma hk s` outside `d.depCast hk`. -/
@[simp] lemma extendSigma_of_notMem (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k')
    (s : {j : Fin k' // j ∉ d.depCast hk} → S) {j : Fin k'} (hj : j ∉ d.depCast hk) :
    d.extendSigma hk s j = s ⟨j, hj⟩ := by rw [extendSigma_def]; exact dite_eq_right hj

/-- Evaluation of `d.extendSigma hk s` on `Fin.castLE hk i` for `i ∈ d.dep`. -/
lemma extendSigma_of_mem_dep (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k')
    (s : {j : Fin k' // j ∉ d.depCast hk} → S) {i : Fin k} (hi : i ∈ d.dep) :
    d.extendSigma hk s (Fin.castLE hk i) = d.sigma (fun x : d.indep ↦
      s ⟨Fin.castLE hk x.1, d.castLE_indep_notMem_depCast hk x.2⟩) ⟨i, hi⟩ := by
  rw [extendSigma_def, dite_eq_left ((d.mem_depCast_castLE hk i).mpr hi)]; rfl

/-- Evaluation of `d.extendSigma hk s` on `Fin.castLE hk i` for `i ∈ d.indep`. -/
lemma extendSigma_of_mem_indep (d : FuncDecomp I k) {k' : ℕ} (hk : k ≤ k')
    (s : {j : Fin k' // j ∉ d.depCast hk} → S) {i : Fin k} (hi : i ∈ d.indep) :
    d.extendSigma hk s (Fin.castLE hk i) =
      s ⟨Fin.castLE hk i, d.castLE_indep_notMem_depCast hk hi⟩ :=
  d.extendSigma_of_notMem hk s (d.castLE_indep_notMem_depCast hk hi)

end ContractionExtension

end FuncDecomp

namespace InteractionFamily

section ContractionClosed

variable {S : Type*}

/-- Contraction-closure condition at a specific functional decomposition `d : FuncDecomp I k`. -/
def IsContractionClosedAt (I : InteractionFamily S) {k : ℕ} (d : FuncDecomp I k) : Prop :=
  ∀ (k' : ℕ) (hk : k ≤ k') (A : Finset (Fin k')),
    (∃ c : ℂ, ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
      I.evalMultiset (A.val.map (d.extendSigma hk s)) = c) ∨
    (∃! A' : Finset {j : Fin k' // j ∉ d.depCast hk},
      ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
        I.evalMultiset (A.val.map (d.extendSigma hk s)) = I.evalMultiset (A'.val.map s))

/-- Characterization of `InteractionFamily.IsContractionClosedAt`. -/
lemma isContractionClosedAt_iff (I : InteractionFamily S) {k : ℕ} (d : FuncDecomp I k) :
    I.IsContractionClosedAt d ↔
      ∀ (k' : ℕ) (hk : k ≤ k') (A : Finset (Fin k')),
        (∃ c : ℂ, ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
          I.evalMultiset (A.val.map (d.extendSigma hk s)) = c) ∨
        (∃! A' : Finset {j : Fin k' // j ∉ d.depCast hk},
          ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
            I.evalMultiset (A.val.map (d.extendSigma hk s)) = I.evalMultiset (A'.val.map s)) :=
  Iff.rfl

/-- Definition 3.13 (`def:contraction_closed`): A functionally representable interaction family
`I` is *contraction-closed* if `I.IsContractionClosedAt d` holds for every `k : ℕ` and every
functional decomposition `d : FuncDecomp I k`. -/
def IsContractionClosed (I : InteractionFamily S) : Prop :=
  I.IsFuncRepr ∧ ∀ (k : ℕ) (d : FuncDecomp I k), I.IsContractionClosedAt d

/-- Characterization of `InteractionFamily.IsContractionClosed`. -/
lemma isContractionClosed_iff (I : InteractionFamily S) :
    I.IsContractionClosed ↔
      I.IsFuncRepr ∧ ∀ (k : ℕ) (d : FuncDecomp I k), I.IsContractionClosedAt d :=
  Iff.rfl

/-! ### 7. Automatic Uniqueness in Contraction-Closure (Proposition 3.15) -/

/-- Proposition 3.15 (`prop:contraction_closed_uniqueness`): Uniqueness of `A'` in
Definition 3.13 is automatic whenever `s ↦ I.evalMultiset (A.val.map (d.extendSigma hk s))` is
not constant. -/
theorem contractionClosed_subset_unique (I : InteractionFamily S) {k k' : ℕ} (hk : k ≤ k')
    (d : FuncDecomp I k) (A : Finset (Fin k'))
    (hnc : ¬ ∃ c : ℂ, ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
      I.evalMultiset (A.val.map (d.extendSigma hk s)) = c)
    {A₁ A₂ : Finset {j : Fin k' // j ∉ d.depCast hk}}
    (h₁ : ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
      I.evalMultiset (A.val.map (d.extendSigma hk s)) = I.evalMultiset (A₁.val.map s))
    (h₂ : ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
      I.evalMultiset (A.val.map (d.extendSigma hk s)) = I.evalMultiset (A₂.val.map s)) :
    A₁ = A₂ :=
  I.subset_unique_of_nonconst
    (fun ⟨c, hc⟩ ↦ hnc ⟨c, fun s ↦ (h₁ s).trans (hc s)⟩)
    (fun s ↦ (h₁ s).symm.trans (h₂ s))

/-- Convenience constructor for `IsContractionClosedAt` using automatic uniqueness
(`contractionClosed_subset_unique`). -/
lemma isContractionClosedAt_of_exists (I : InteractionFamily S) {k : ℕ} (d : FuncDecomp I k)
    (h : ∀ (k' : ℕ) (hk : k ≤ k') (A : Finset (Fin k')),
      (¬ ∃ c : ℂ, ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
        I.evalMultiset (A.val.map (d.extendSigma hk s)) = c) →
      ∃ A' : Finset {j : Fin k' // j ∉ d.depCast hk},
        ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
          I.evalMultiset (A.val.map (d.extendSigma hk s)) = I.evalMultiset (A'.val.map s)) :
    I.IsContractionClosedAt d := by
  intro k' hk A
  by_cases hc : ∃ c : ℂ, ∀ s : {j : Fin k' // j ∉ d.depCast hk} → S,
      I.evalMultiset (A.val.map (d.extendSigma hk s)) = c
  · exact Or.inl hc
  · obtain ⟨A', hA'⟩ := h k' hk A hc
    exact Or.inr ⟨A', hA', fun B hB ↦ (I.contractionClosed_subset_unique hk d A hc hA' hB).symm⟩

end ContractionClosed

end InteractionFamily

/-! ### 8. Examples of Contraction-Closure (Example 3.14) -/

private lemma zmod2_sum_erase_two
    (f : ↥(Finset.univ.erase (Fin.last 2) : Finset (Fin 3)) → ZMod 2) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have h01 : (Finset.univ : Finset ↥(Finset.univ.erase (Fin.last 2) : Finset (Fin 3))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [h01, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Example 3.14 (`ex:contraction_closure`, positive illustration): For `boolParityIsingFamily`
at `k = 3`, `k' = 4` (`I = {0, 1}`, `D = {2}`), substituting `σ̂` into `A = {0, 2, 3}` yields
`A' = {1, 3}`. -/
theorem boolParityIsing_ex314 :
    let d := boolParityIsingDecomp 3
    let hk : (3 : ℕ) ≤ 4 := by omega
    let A : Finset (Fin 4) := {0, 2, 3}
    let A' : Finset {j : Fin 4 // j ∉ d.depCast hk} :=
      {⟨1, by rw [FuncDecomp.mem_depCast, boolParityIsingDecomp_succ_dep 2]; simp⟩,
       ⟨3, by rw [FuncDecomp.mem_depCast, boolParityIsingDecomp_succ_dep 2]; simp⟩}
    ∀ s : {j : Fin 4 // j ∉ d.depCast hk} → ZMod 2,
      boolParityIsingFamily.evalMultiset (A.val.map (d.extendSigma hk s)) =
        boolParityIsingFamily.evalMultiset (A'.val.map s) := by
  intro d hk A A' s
  rw [boolParityIsingFamily_evalMultiset, boolParityIsingFamily_evalMultiset]
  have hnot : ∀ x : Fin 4, x.1 ≠ 2 → x ∉ d.depCast hk := fun x hx h ↦ by
    rw [FuncDecomp.mem_depCast, boolParityIsingDecomp_succ_dep 2] at h
    obtain ⟨i, hi, rfl⟩ := h; rw [Finset.mem_singleton] at hi; exact hx (congrArg Fin.val hi)
  have h0d := hnot 0 (by decide)
  have h1d := hnot 1 (by decide)
  have h3d := hnot 3 (by decide)
  have hA : (A.val.map (d.extendSigma hk s)).sum =
      d.extendSigma hk s 0 + d.extendSigma hk s 2 + d.extendSigma hk s 3 := by
    change ∑ x ∈ ({0, 2, 3} : Finset (Fin 4)), d.extendSigma hk s x = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; abel
  have hA' : (A'.val.map s).sum = s ⟨1, h1d⟩ + s ⟨3, h3d⟩ := by
    change ∑ x ∈ ({⟨1, h1d⟩, ⟨3, h3d⟩} : Finset {j : Fin 4 // j ∉ d.depCast hk}), s x = _
    have h13 : (⟨1, h1d⟩ : {j : Fin 4 // j ∉ d.depCast hk}) ≠ ⟨3, h3d⟩ :=
      fun h ↦ absurd (congrArg Subtype.val h) (by decide : (1 : Fin 4) ≠ 3)
    rw [Finset.sum_insert (by simp [h13]), Finset.sum_singleton]
  have h2 : d.extendSigma hk s 2 = s ⟨0, h0d⟩ + s ⟨1, h1d⟩ := by
    have hi : (Fin.last 2 : Fin 3) ∈ (boolParityIsingDecomp 3).dep := by
      rw [boolParityIsingDecomp_succ_dep 2]; simp
    rw [show (2 : Fin 4) = Fin.castLE hk (Fin.last 2) from rfl, d.extendSigma_of_mem_dep hk s hi]
    dsimp only [d]; rw [boolParityIsingDecomp_succ_sigma 2, zmod2_sum_erase_two]; rfl
  have h2z : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [hA, hA', d.extendSigma_of_notMem hk s h0d, d.extendSigma_of_notMem hk s h3d, h2,
    show s ⟨0, h0d⟩ + (s ⟨0, h0d⟩ + s ⟨1, h1d⟩) + s ⟨3, h3d⟩ = s ⟨1, h1d⟩ + s ⟨3, h3d⟩ by
      rw [← add_assoc (s ⟨0, h0d⟩), h2z, zero_add]]

/-- Example 3.14 (`ex:contraction_closure`, negative example): The mixed interaction family
`I^{mix}` on `ZMod 2`, where `Φ^1_{mix}(s) = 1` iff `s 0 = 1` and `Φ^k_{mix}(s) = 1` iff
`∑ s_i = 0` for `k ≠ 1`. -/
def mixFamily : InteractionFamily (ZMod 2) where
  phi k s :=
    if hk : k = 1 then (if s ⟨0, hk ▸ Nat.zero_lt_one⟩ = 1 then 1 else 0)
    else (if (∑ i : Fin k, s i) = 0 then 1 else 0)
  symm k σ s := by
    by_cases hk : k = 1
    · subst hk; have h0 : σ 0 = 0 := Subsingleton.elim (σ 0) 0; simp [h0]
    · have hsum : ∑ i : Fin k, s (σ i) = ∑ i : Fin k, s i :=
        Fintype.sum_equiv σ _ _ fun _ ↦ rfl
      simp only [Function.comp_apply, dite_eq_right hk, hsum]

/-- Evaluation formula for `mixFamily` at `k = 1`. -/
@[simp] lemma mixFamily_phi_one (s : Fin 1 → ZMod 2) :
    mixFamily.phi 1 s = if s 0 = 1 then 1 else 0 := by rfl

/-- Evaluation formula for `mixFamily` at `k ≠ 1`. -/
lemma mixFamily_phi_ne_one {k : ℕ} (hk : k ≠ 1) (s : Fin k → ZMod 2) :
    mixFamily.phi k s = if (∑ i : Fin k, s i) = 0 then 1 else 0 := by
  change (if h : k = 1 then _ else if (∑ i : Fin k, s i) = 0 then 1 else 0) = _
  exact dite_eq_right hk

/-- Multiset evaluation formula for `mixFamily`. -/
lemma mixFamily_evalMultiset (m : Multiset (ZMod 2)) :
    mixFamily.evalMultiset m =
      if m.card = 1 then (if m.sum = 1 then 1 else 0)
      else (if m.sum = 0 then 1 else 0) := by
  induction m using Quot.inductionOn with
  | h l =>
    change mixFamily.evalMultiset (l : Multiset (ZMod 2)) =
      if (l : Multiset (ZMod 2)).card = 1 then
        (if (l : Multiset (ZMod 2)).sum = 1 then 1 else 0)
      else (if (l : Multiset (ZMod 2)).sum = 0 then 1 else 0)
    rw [InteractionFamily.evalMultiset_coe, Multiset.coe_card, Multiset.sum_coe]
    have hl : List.ofFn (fun i : Fin l.length ↦ l[i]) = l :=
      List.ext_getElem (by simp) fun n hn1 hn2 ↦ by simp
    have hsum : ∑ i : Fin l.length, l[i] = l.sum := by rw [← List.sum_ofFn, hl]
    by_cases h1 : l.length = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp at h1
      · simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, add_zero]; rfl
      · simp at h1
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, mixFamily_phi_ne_one h1, hsum]

/-- `mixFamily` is boolean. -/
theorem mixFamily_isBoolean : mixFamily.IsBoolean := by
  rw [InteractionFamily.isBoolean_iff]
  intro k s
  by_cases h1 : k = 1
  · subst h1; rw [mixFamily_phi_one]; split_ifs <;> simp
  · rw [mixFamily_phi_ne_one h1]; split_ifs <;> simp

/-- Explicit functional decomposition of `mixFamily` for every arity `k : ℕ`. -/
def mixFamilyDecomp : (k : ℕ) → FuncDecomp mixFamily k
  | 0 =>
    { indep := ∅
      dep := ∅
      disjoint := Finset.disjoint_empty_left ∅
      union_univ := by ext i; exact Fin.elim0 i
      sigma := fun _ j ↦ Fin.elim0 j.1
      mem_iff := fun s ↦ by
        rw [mixFamily_phi_ne_one (by decide)]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, ↓reduceIte, true_iff]
        exact fun j ↦ Fin.elim0 j.1 }
  | 1 =>
    { indep := ∅
      dep := {0}
      disjoint := Finset.disjoint_empty_left _
      union_univ := by ext i; fin_cases i; simp
      sigma := fun _ _ ↦ 1
      mem_iff := fun s ↦ by
        rw [mixFamily_phi_one, ite_10_eq_one_iff]
        exact ⟨fun hs j ↦ (Finset.mem_singleton.mp j.2).symm ▸ hs,
          fun hj ↦ hj ⟨0, Finset.mem_singleton_self 0⟩⟩ }
  | m + 2 =>
    { indep := Finset.univ.erase (Fin.last (m + 1))
      dep := {Fin.last (m + 1)}
      disjoint := by simp
      union_univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_singleton, iff_true]; exact ne_or_eq i (Fin.last (m + 1))
      sigma := fun sI _ ↦
        ∑ i : (Finset.univ.erase (Fin.last (m + 1)) : Finset (Fin (m + 2))), sI i
      mem_iff := fun s ↦ by
        rw [mixFamily_phi_ne_one (by omega)]; exact zmod2_sum_decomp_iff (m + 1) s }

@[simp] lemma mixFamilyDecomp_indep (m : ℕ) :
    (mixFamilyDecomp (m + 2)).indep = Finset.univ.erase (Fin.last (m + 1)) := by rfl

@[simp] lemma mixFamilyDecomp_dep (m : ℕ) :
    (mixFamilyDecomp (m + 2)).dep = {Fin.last (m + 1)} := by rfl

@[simp] lemma mixFamilyDecomp_sigma (m : ℕ)
    (sI : (mixFamilyDecomp (m + 2)).indep → ZMod 2)
    (j : (mixFamilyDecomp (m + 2)).dep) :
    (mixFamilyDecomp (m + 2)).sigma sI j =
      ∑ i : (Finset.univ.erase (Fin.last (m + 1)) : Finset (Fin (m + 2))),
        sI ⟨i.1, (mixFamilyDecomp_indep m).symm ▸ i.2⟩ := by rfl

/-- `mixFamily` admits a functional decomposition for every `k : ℕ`. -/
theorem mixFamily_exists_funcDecomp : ∀ k : ℕ, Nonempty (FuncDecomp mixFamily k) :=
  fun k ↦ ⟨mixFamilyDecomp k⟩

/-- Example 3.14 (`ex:contraction_closure`, negative part): `mixFamily` fails contraction-closure
already at `k = 3`, `k' = 3`, `A = {2}`. -/
theorem mixFamily_not_isContractionClosedAt_three :
    ¬ mixFamily.IsContractionClosedAt (mixFamilyDecomp 3) := by
  intro hcc
  let d := mixFamilyDecomp 3
  let hk : (3 : ℕ) ≤ 3 := le_rfl
  let A : Finset (Fin 3) := {2}
  have hnot : ∀ x : Fin 3, x.1 ≠ 2 → x ∉ d.depCast hk := fun x hx h ↦ by
    rw [FuncDecomp.mem_depCast, show d.dep = {Fin.last 2} from mixFamilyDecomp_dep 1] at h
    obtain ⟨i, hi, rfl⟩ := h; rw [Finset.mem_singleton] at hi; exact hx (congrArg Fin.val hi)
  have h0d := hnot 0 (by decide)
  have h1d := hnot 1 (by decide)
  let s00 : {j : Fin 3 // j ∉ d.depCast hk} → ZMod 2 := fun _ ↦ 0
  let s10 : {j : Fin 3 // j ∉ d.depCast hk} → ZMod 2 := fun j ↦ if j.1 = 0 then 1 else 0
  let s01 : {j : Fin 3 // j ∉ d.depCast hk} → ZMod 2 := fun j ↦ if j.1 = 1 then 1 else 0
  have hext : ∀ (s : {j : Fin 3 // j ∉ d.depCast hk} → ZMod 2),
      d.extendSigma hk s 2 = s ⟨0, h0d⟩ + s ⟨1, h1d⟩ := fun s ↦ by
    have hi : (Fin.last 2 : Fin 3) ∈ (mixFamilyDecomp 3).dep := by
      rw [mixFamilyDecomp_dep 1]; simp
    rw [show (2 : Fin 3) = Fin.castLE hk (Fin.last 2) from rfl, d.extendSigma_of_mem_dep hk s hi]
    dsimp only [d]; rw [mixFamilyDecomp_sigma 1, zmod2_sum_erase_two]; rfl
  have hval : ∀ s : {j : Fin 3 // j ∉ d.depCast hk} → ZMod 2,
      mixFamily.evalMultiset (A.val.map (d.extendSigma hk s)) =
        if s ⟨0, h0d⟩ + s ⟨1, h1d⟩ = 1 then 1 else 0 := fun s ↦ by
    have hA : A.val.map (d.extendSigma hk s) = (d.extendSigma hk s 2 ::ₘ 0) := rfl
    rw [hA, mixFamily_evalMultiset]; simp [hext s]
  have hv00 : mixFamily.evalMultiset (A.val.map (d.extendSigma hk s00)) = 0 := by
    rw [hval]; simp [s00]
  have hv10 : mixFamily.evalMultiset (A.val.map (d.extendSigma hk s10)) = 1 := by
    rw [hval]; simp [s10]
  rcases hcc 3 hk A with ⟨c, hc⟩ | ⟨A', hA', _⟩
  · exact zero_ne_one (hv00.symm.trans ((hc s00).trans (hc s10).symm) |>.trans hv10)
  · have hmem_ext : ∀ x : {j : Fin 3 // j ∉ d.depCast hk},
        x = ⟨0, h0d⟩ ∨ x = ⟨1, h1d⟩ := by
      rintro ⟨j, hj⟩; fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hj (by rw [FuncDecomp.mem_depCast, show d.dep = {Fin.last 2} from
          mixFamilyDecomp_dep 1]; simp)).elim
    have hcard1 : A'.card = 1 := by
      by_contra hne1
      have h0 := hA' s00
      have hsum0 : (A'.val.map s00).sum = 0 := Multiset.sum_eq_zero fun y hy ↦ by
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hy; rfl
      rw [hv00, mixFamily_evalMultiset, Multiset.card_map, Finset.card_val,
        ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim, hsum0] at h0
      simp at h0
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hx_eval : ∀ s : {j : Fin 3 // j ∉ d.depCast hk} → ZMod 2,
        mixFamily.evalMultiset (({x} : Finset _).val.map s) = if s x = 1 then 1 else 0 :=
      fun s ↦ by rw [Finset.singleton_val, Multiset.map_singleton, mixFamily_evalMultiset]; simp
    rcases hmem_ext x with rfl | rfl
    · have h1 := hA' s01; rw [hval, hx_eval] at h1; simp [s01] at h1
    · have h1 := hA' s10; rw [hv10, hx_eval] at h1; simp [s10] at h1

/-- `mixFamily` is not contraction-closed. -/
theorem mixFamily_not_isContractionClosed : ¬ mixFamily.IsContractionClosed :=
  fun h ↦ mixFamily_not_isContractionClosedAt_three (h.2 3 (mixFamilyDecomp 3))

private lemma complex_exp_nat_ne_one {n : ℕ} (hn : n ≠ 0) : Complex.exp (n : ℂ) ≠ 1 := by
  intro h1
  have hre := congrArg Complex.re h1
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.one_re] at hre
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  linarith [Real.add_one_lt_exp hnpos.ne']

/-- `mixFamily` is also not loopblind, as witnessed by the multiset `{0, 0, 1}` in `Fin 2`. -/
theorem mixFamily_not_isLoopblind : ¬ mixFamily.IsLoopblind := by
  intro hlb
  let H : MultisetHypergraph (Fin 2) (Fin 1) :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun _ ↦ (0 ::ₘ 0 ::ₘ 1 ::ₘ 0)
      inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
      inc_eq_zero_of_notMem := fun e he ↦ (he (Finset.mem_univ e)).elim }
  obtain ⟨Hbar, hV, hLoopless, hEdges, hDist⟩ :=
    InteractionFamily.exists_loopless_maxEntDist_eq hlb H
  let g : Fin 1 → ℂ := fun _ ↦ 1
  let s00 : H.verts → ZMod 2 := fun _ ↦ 0
  let s01 : H.verts → ZMod 2 := fun v ↦ if v.1 = 1 then 1 else 0
  let s10 : H.verts → ZMod 2 := fun v ↦ if v.1 = 0 then 1 else 0
  have hH_val : ∀ s : H.verts → ZMod 2,
      (mixFamily.inducedModel H).phi 0 s =
        if s ⟨1, Finset.mem_univ 1⟩ = 0 then 1 else 0 := fun s ↦ by
    rw [mixFamily.inducedModel_phi_of_mem H (Finset.mem_univ 0) s,
      MultisetHypergraph.restrictState_def]
    have hpm : ∀ (m : Multiset (Fin 2)) (h : ∀ v ∈ m, v ∈ H.verts), m = (0 ::ₘ 0 ::ₘ 1 ::ₘ 0) →
        m.pmap (fun v hv ↦ s ⟨v, hv⟩) h = (s ⟨0, Finset.mem_univ 0⟩ ::ₘ
          s ⟨0, Finset.mem_univ 0⟩ ::ₘ s ⟨1, Finset.mem_univ 1⟩ ::ₘ 0) := by
      rintro m h rfl; simp only [Multiset.pmap_cons, Multiset.pmap_zero]
    rw [hpm (H.inc 0) _ rfl, mixFamily_evalMultiset]
    have h2z : ∀ x : ZMod 2, x + x = 0 := by decide
    simp [← add_assoc, h2z]
  have h0_mem : (0 : Fin 1) ∈ Hbar.edges := hEdges ▸ Finset.mem_univ 0
  have hEH : H.edges = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ 0, fun e _ ↦ Subsingleton.elim e 0⟩
  have hE_eq : Hbar.edges = {0} := hEdges.trans hEH
  have hZbar_ne : (mixFamily.inducedModel Hbar).partitionFunction g ≠ 0 := by
    refine HypergraphicalModel.partitionFunction_ne_zero_of_real _ g fun e he s ↦ ?_
    rw [mixFamily.inducedModel_phi_of_mem Hbar he s]
    rcases mixFamily_isBoolean.evalMultiset_mem (Hbar.restrictState he s) with h | h <;>
      simp [h, g]
  have hphi_rel : ∀ s₁ s₂ : H.verts → ZMod 2, ∀ c : ℂ,
      (mixFamily.inducedModel H).maxEntDist g s₁ = c * (mixFamily.inducedModel H).maxEntDist g s₂ →
      Complex.exp ((mixFamily.inducedModel Hbar).phi 0 (fun v ↦ s₁ ⟨v.1, hV ▸ v.2⟩)) =
        c * Complex.exp ((mixFamily.inducedModel Hbar).phi 0 (fun v ↦ s₂ ⟨v.1, hV ▸ v.2⟩)) := by
    intro s₁ s₂ c hratio
    rw [hDist g s₁, hDist g s₂] at hratio
    simp only [HypergraphicalModel.maxEntDist_def, hE_eq, Finset.prod_singleton, g, one_mul,
      div_eq_mul_inv] at hratio
    exact mul_right_cancel₀ (inv_ne_zero hZbar_ne) (by simpa only [mul_assoc] using hratio)
  have hR01 := hphi_rel s00 s01 (Complex.exp 1) (by
    simp only [HypergraphicalModel.maxEntDist_def, hEH, Finset.prod_singleton, g, one_mul,
      hH_val, s00, s01, div_eq_mul_inv]; simp)
  have hR10 := hphi_rel s10 s00 1 (by
    simp only [HypergraphicalModel.maxEntDist_def, hEH, Finset.prod_singleton, g, one_mul,
      hH_val, s10, s00]; simp)
  rw [one_mul] at hR10
  have hnd : (Hbar.inc 0).Nodup := (MultisetHypergraph.isLoopless_iff Hbar).mp hLoopless 0 h0_mem
  let incFin : Finset (Fin 2) := (Hbar.inc 0).toFinset
  have hinc_eq : Hbar.inc 0 = incFin.val := by
    simp [incFin, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
  have hpmap_val : ∀ s : H.verts → ZMod 2,
      (mixFamily.inducedModel Hbar).phi 0 (fun v ↦ s ⟨v.1, hV ▸ v.2⟩) =
        mixFamily.evalMultiset (incFin.val.map fun x ↦ s ⟨x, Finset.mem_univ x⟩) := fun s ↦ by
    rw [mixFamily.inducedModel_phi_of_mem Hbar h0_mem, MultisetHypergraph.restrictState_def]
    congr 1
    have hpm : ∀ (m : Multiset (Fin 2)) (hm : ∀ v ∈ m, v ∈ Hbar.verts), m = incFin.val →
        m.pmap (fun v hv ↦ s ⟨v, hV ▸ hv⟩) hm =
          incFin.val.map (fun x ↦ s ⟨x, Finset.mem_univ x⟩) := by
      rintro m hm rfl
      exact Multiset.pmap_eq_map _ (fun x ↦ s ⟨x, Finset.mem_univ x⟩) incFin.val hm
    exact hpm (Hbar.inc 0) _ hinc_eq
  rw [hpmap_val s00, hpmap_val s01] at hR01
  rw [hpmap_val s10, hpmap_val s00] at hR10
  have h1c : Complex.exp ((1 : ℕ) : ℂ) ≠ 1 := complex_exp_nat_ne_one (by decide)
  have h2c : Complex.exp ((2 : ℕ) : ℂ) ≠ 1 := complex_exp_nat_ne_one (by decide)
  by_cases h1inc : (1 : Fin 2) ∈ incFin
  · by_cases h0inc : (0 : Fin 2) ∈ incFin
    · have hinc : incFin = {0, 1} := by ext x; fin_cases x <;> simp [h0inc, h1inc]
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have hv10 : incFin.val.map (fun x ↦ s10 ⟨x, Finset.mem_univ x⟩) = (1 ::ₘ 0 ::ₘ 0) := by
        rw [hinc, Finset.insert_val_of_notMem (by simp [hne01]), Finset.singleton_val]; simp [s10]
      have hv00 : incFin.val.map (fun x ↦ s00 ⟨x, Finset.mem_univ x⟩) = (0 ::ₘ 0 ::ₘ 0) := by
        rw [hinc, Finset.insert_val_of_notMem (by simp [hne01]), Finset.singleton_val]; simp [s00]
      have he0 : mixFamily.evalMultiset ((1 : ZMod 2) ::ₘ 0 ::ₘ 0) = 0 := by
        simp [mixFamily_evalMultiset]
      have he1 : mixFamily.evalMultiset ((0 : ZMod 2) ::ₘ 0 ::ₘ 0) = 1 := by
        simp [mixFamily_evalMultiset]
      rw [hv10, hv00, he0, he1, Complex.exp_zero] at hR10
      exact h1c (by simpa using hR10.symm)
    · have hinc : incFin = {1} := by ext x; fin_cases x <;> simp [h0inc, h1inc]
      rw [hinc] at hR01
      have hv0 : ({1} : Finset (Fin 2)).val.map (fun x ↦ s00 ⟨x, Finset.mem_univ x⟩) = (0 ::ₘ 0) :=
        by simp [s00]
      have hv1 : ({1} : Finset (Fin 2)).val.map (fun x ↦ s01 ⟨x, Finset.mem_univ x⟩) = (1 ::ₘ 0) :=
        by simp [s01]
      have he0 : mixFamily.evalMultiset ((0 : ZMod 2) ::ₘ 0) = 0 := by
        simp [mixFamily_evalMultiset]
      have he1 : mixFamily.evalMultiset ((1 : ZMod 2) ::ₘ 0) = 1 := by
        simp [mixFamily_evalMultiset]
      rw [hv0, hv1, he0, he1, Complex.exp_zero, ← Complex.exp_add] at hR01
      exact h2c (by simpa [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num] using hR01.symm)
  · have hsame : incFin.val.map (fun x ↦ s00 ⟨x, Finset.mem_univ x⟩) =
        incFin.val.map (fun x ↦ s01 ⟨x, Finset.mem_univ x⟩) :=
      Multiset.map_congr rfl fun x hx ↦ by
        fin_cases x <;> [simp [s00, s01]; exact (h1inc hx).elim]
    rw [hsame] at hR01
    exact h1c (by
      simpa using (mul_right_cancel₀ (Complex.exp_ne_zero _) ((one_mul _).trans hR01)).symm)

/-- `mixFamily` is not functionally representable in the sense of Definition 3.9, because it
fails loopblindness (`mixFamily_not_isLoopblind`), even though it admits a `FuncDecomp` for
every arity (`mixFamily_exists_funcDecomp`). -/
theorem mixFamily_not_isFuncRepr : ¬ mixFamily.IsFuncRepr :=
  fun h ↦ mixFamily_not_isLoopblind h.1

/-! ### 9. Independence of Decomposition (Proposition 3.16) -/

namespace InteractionFamily

section Independence

private def extendPerm {k k' : ℕ} (hk : k ≤ k') (π₀ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k') where
  toFun j := if hj : j.1 < k then Fin.castLE hk (π₀ ⟨j.1, hj⟩) else j
  invFun j := if hj : j.1 < k then Fin.castLE hk (π₀.symm ⟨j.1, hj⟩) else j
  left_inv j := by
    by_cases hj : j.1 < k
    · simp only [hj, ↓reduceDIte]; ext; simp
    · simp only [hj, ↓reduceDIte]
  right_inv j := by
    by_cases hj : j.1 < k
    · simp only [hj, ↓reduceDIte]; ext; simp
    · simp only [hj, ↓reduceDIte]

private lemma extendPerm_castLE {k k' : ℕ} (hk : k ≤ k') (π₀ : Equiv.Perm (Fin k))
    (i : Fin k) : extendPerm hk π₀ (Fin.castLE hk i) = Fin.castLE hk (π₀ i) :=
  dite_eq_left i.isLt

private lemma extendPerm_symm_castLE {k k' : ℕ} (hk : k ≤ k') (π₀ : Equiv.Perm (Fin k))
    (i : Fin k) : (extendPerm hk π₀).symm (Fin.castLE hk i) = Fin.castLE hk (π₀.symm i) :=
  dite_eq_left i.isLt

/-- Proposition 3.16 (`prop:independence_decomposition`, per-arity form): When `S` is finite with
`1 < |S|`, contraction-closure at `d₁ : FuncDecomp I k` transfers to any other functional
decomposition `d₂ : FuncDecomp I k`. -/
theorem isContractionClosedAt_of_funcDecomp {S : Type*} (hq : 1 < Nat.card S)
    {I : InteractionFamily S} {k : ℕ} {d₁ d₂ : FuncDecomp I k}
    (h₁ : I.IsContractionClosedAt d₁) :
    I.IsContractionClosedAt d₂ := by
  classical
  let eI : d₁.indep ≃ d₂.indep := Fintype.equivOfCardEq (by simp [d₁.card_indep_eq hq d₂])
  let eD : d₁.dep ≃ d₂.dep := Fintype.equivOfCardEq (by simp [d₁.card_dep_eq hq d₂])
  intro k' hk A
  let π : Equiv.Perm (Fin k') := extendPerm hk (FuncDecomp.partPerm d₁ d₂ eI eD)
  have hdep_iff : ∀ j : Fin k', j ∈ d₁.depCast hk ↔ π j ∈ d₂.depCast hk := fun j ↦ by
    constructor
    · intro hj; obtain ⟨i, hi, rfl⟩ := (d₁.mem_depCast hk j).mp hj
      rw [extendPerm_castLE, FuncDecomp.partPerm_dep d₁ d₂ eI eD hi]
      exact (d₂.mem_depCast_castLE hk _).mpr (eD ⟨i, hi⟩).2
    · intro hj; obtain ⟨i, hi, hij⟩ := (d₂.mem_depCast hk (π j)).mp hj
      rw [show j = π.symm (Fin.castLE hk i) by rw [hij, π.symm_apply_apply],
        extendPerm_symm_castLE, FuncDecomp.partPerm_symm_dep d₁ d₂ eI eD hi]
      exact (d₁.mem_depCast_castLE hk _).mpr (eD.symm ⟨i, hi⟩).2
  let π_free : {j : Fin k' // j ∉ d₁.depCast hk} ≃ {j : Fin k' // j ∉ d₂.depCast hk} :=
    { toFun := fun x ↦ ⟨π x.1, fun h ↦ x.2 ((hdep_iff x.1).mpr h)⟩
      invFun := fun y ↦ ⟨π.symm y.1, fun h ↦ y.2 (by simpa using (hdep_iff (π.symm y.1)).mp h)⟩
      left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) }
  have hext_rel : ∀ (s' : {j : Fin k' // j ∉ d₂.depCast hk} → S),
      d₂.extendSigma hk s' ∘ π = d₁.extendSigma hk (s' ∘ π_free) := fun s' ↦ by
    funext j
    by_cases hj : j ∈ d₁.depCast hk
    · obtain ⟨i, hi, rfl⟩ := (d₁.mem_depCast hk j).mp hj
      have hπj : π (Fin.castLE hk i) = Fin.castLE hk (eD ⟨i, hi⟩).1 := by
        rw [extendPerm_castLE, FuncDecomp.partPerm_dep d₁ d₂ eI eD hi]
      simp only [Function.comp_apply, hπj, d₂.extendSigma_of_mem_dep hk s' (eD ⟨i, hi⟩).2,
        d₁.extendSigma_of_mem_dep hk (s' ∘ π_free) hi]
      have hsI : (fun x : d₂.indep ↦ s' ⟨Fin.castLE hk x.1,
            d₂.castLE_indep_notMem_depCast hk x.2⟩) =
          (fun x : d₁.indep ↦ s' (π_free ⟨Fin.castLE hk x.1,
            d₁.castLE_indep_notMem_depCast hk x.2⟩)) ∘ eI.symm := by
        funext x₂; simp only [Function.comp_apply]; congr 1; apply Subtype.ext
        change Fin.castLE hk x₂.1 = π (Fin.castLE hk (eI.symm x₂).1)
        rw [extendPerm_castLE, FuncDecomp.partPerm_indep d₁ d₂ eI eD (eI.symm x₂).2,
          eI.apply_symm_apply]
      change d₂.sigma _ (eD ⟨i, hi⟩) = d₁.sigma _ ⟨i, hi⟩
      rw [hsI]; exact d₁.sigma_eq_of_equiv d₂ eI eD _ ⟨i, hi⟩
    · have hj2 : π j ∉ d₂.depCast hk := fun h ↦ hj ((hdep_iff j).mpr h)
      simp only [Function.comp_apply, d₂.extendSigma_of_notMem hk s' hj2,
        d₁.extendSigma_of_notMem hk (s' ∘ π_free) hj]; rfl
  have hmap_eq : ∀ (s' : {j : Fin k' // j ∉ d₂.depCast hk} → S),
      (A.map π.symm.toEmbedding).val.map (d₁.extendSigma hk (s' ∘ π_free)) =
        A.val.map (d₂.extendSigma hk s') := fun s' ↦ by
    rw [Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ ↦ ?_
    change d₁.extendSigma hk (s' ∘ π_free) (π.symm a) = d₂.extendSigma hk s' a
    rw [← hext_rel s']; simp
  rcases h₁ k' hk (A.map π.symm.toEmbedding) with ⟨c, hc⟩ | ⟨B, hB, hBuniq⟩
  · exact Or.inl ⟨c, fun s' ↦ by rw [← hmap_eq s']; exact hc (s' ∘ π_free)⟩
  · right
    refine ⟨B.map π_free.toEmbedding, fun s' ↦ ?_, fun A'' hA'' ↦ ?_⟩
    · have hBs := hB (s' ∘ π_free); rw [hmap_eq s'] at hBs
      rw [hBs, Finset.map_val, Multiset.map_map]; rfl
    · have hB'' : ∀ s : {j : Fin k' // j ∉ d₁.depCast hk} → S,
          I.evalMultiset ((A.map π.symm.toEmbedding).val.map (d₁.extendSigma hk s)) =
            I.evalMultiset ((A''.map π_free.symm.toEmbedding).val.map s) := fun s ↦ by
        have hs : s = (s ∘ π_free.symm) ∘ π_free := by funext x; simp
        conv_lhs => rw [hs, hmap_eq (s ∘ π_free.symm)]
        rw [hA'' (s ∘ π_free.symm), Finset.map_val, Multiset.map_map]; rfl
      have hBeq := hBuniq (A''.map π_free.symm.toEmbedding) hB''
      have hcomp : π_free.symm.toEmbedding.trans π_free.toEmbedding =
          Function.Embedding.refl _ := by ext x; simp
      simpa [Finset.map_map, hcomp] using congrArg (Finset.map π_free.toEmbedding) hBeq

/-- Proposition 3.16 (`prop:independence_decomposition`): A functionally representable interaction
family `I` over a finite spin set `S` with `1 < |S|` is contraction-closed as soon as every arity
`k` admits at least one contraction-closed functional decomposition. -/
theorem contractionClosed_of_decomp {S : Type*} (hq : 1 < Nat.card S)
    {I : InteractionFamily S} (hI : I.IsFuncRepr)
    (h : ∀ k : ℕ, ∃ d : FuncDecomp I k, I.IsContractionClosedAt d) :
    I.IsContractionClosed := by
  refine ⟨hI, fun k _ ↦ ?_⟩
  obtain ⟨_, hd₁⟩ := h k
  exact I.isContractionClosedAt_of_funcDecomp hq hd₁

end Independence

end InteractionFamily

end Papers.arxiv_2608_14628
