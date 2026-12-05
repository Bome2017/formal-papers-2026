module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Steffen Staab,
   "Causality and Minimal Supports in Recursive Datalog", arXiv:2607.16443,
   https://arxiv.org/abs/2607.16443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Order.Antichain
public import Papers.arxiv_2607_16443.Datalog
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic

/-!
# Partitioned Instances, Minimal Endogenous Supports, and Decomposition

Formalizes Subsections 2.1 and 2.2 of *Causality and Minimal Supports in Recursive Datalog*
(`arXiv:2607.16443`, `main.tex:176-238`), including Definitions `def:endogenous-instance` and
`def:support` and Proposition `prop:decomposition`.

## Main definitions

* `Papers.arxiv_2607_16443.PartitionedInstance`: partitioned instance `(D^x, D^n, A)` with
  disjoint exogenous and endogenous finite extensional databases (`def:endogenous-instance`).
* `Papers.arxiv_2607_16443.IsEndogenousSupport`, `IsMinimalSupport`, `minimalSupports`:
  endogenous supports and the finite family `S_{P, D, A}` of inclusion-minimal endogenous supports
  (`def:support`).
* `Papers.arxiv_2607_16443.supportHypergraph`: the finite support hypergraph
  `H_{P, D, A} = (D^n, S_{P, D, A})` represented on Mathlib's `Hypergraph` (`def:support`).

## Main results

* `Papers.arxiv_2607_16443.minimalSupports_isAntichain`: `S_{P, D, A}` is an antichain under
  set inclusion.
* `Papers.arxiv_2607_16443.entails_iff_exists_minimalSupport_subset`: `P ∪ D^x ∪ E ⊨ A` iff
  some minimal support `S ∈ S_{P, D, A}` satisfies `S ⊆ E`.
* `Papers.arxiv_2607_16443.prop_decomposition`: Proposition `prop:decomposition`
  (`main.tex:217-225`).
-/

public section

namespace Papers.arxiv_2607_16443

universe u v w t

/-- A partitioned database instance `(D^x, D^n, A)` for positive Datalog (`def:endogenous-instance`,
`main.tex:180-183`): `exog` (`D^x`) and `endog` (`D^n`) are disjoint finite sets of extensional
ground atoms, and `goal` (`A`) is a ground atom over `Σ_E ∪ Σ_I`. -/
@[ext]
structure PartitionedInstance (Sig : Signature.{u, v}) (Const : Type t) where
  /-- Fixed exogenous background facts `D^x`. -/
  exog : Database Sig Const
  /-- Deletable endogenous facts `D^n`. -/
  endog : Database Sig Const
  /-- Target ground atom `A`. -/
  goal : GroundAtom Sig Const
  /-- Disjointness of exogenous and endogenous facts. -/
  disjoint : Disjoint exog endog

namespace PartitionedInstance

variable {Sig : Signature.{u, v}} {Var : Type w} {Const : Type t}

/-- The combined input database `D = D^x ∪ D^n` (`main.tex:182`). -/
def db [DecidableEq Const] (I : PartitionedInstance Sig Const) :
    Database Sig Const :=
  I.exog ∪ I.endog

/-- Database obtained by deleting endogenous facts `Δ`, i.e., `D \ Δ := D^x ∪ (D^n \ Δ)`
(`main.tex:185`). -/
def delete [DecidableEq Const] (I : PartitionedInstance Sig Const)
    (Δ : Database Sig Const) : Database Sig Const :=
  I.exog ∪ (I.endog \ Δ)

/-- Active-domain admissibility condition of Definition `def:endogenous-instance` (`main.tex:182`):
all constants of `I.goal` belong to `adom(P, D^x ∪ D^n)`. -/
def IsFor [DecidableEq Const] (I : PartitionedInstance Sig Const)
    (P : Program Sig Var Const) : Prop :=
  groundAtomConsts I.goal ⊆ adom P I.db

@[simp] theorem delete_empty [DecidableEq Const]
    (I : PartitionedInstance Sig Const) : I.delete ∅ = I.db := by
  simp [delete, db]

theorem delete_eq_db_sdiff [DecidableEq Const]
    (I : PartitionedInstance Sig Const) {Δ : Database Sig Const} (hΔ : Δ ⊆ I.endog) :
    I.delete Δ = I.db \ Δ := by
  ext a
  simp only [delete, db, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hx | ⟨hn, hnd⟩)
    · refine ⟨Or.inl hx, fun ha => ?_⟩
      exact Finset.disjoint_left.mp I.disjoint hx (hΔ ha)
    · exact ⟨Or.inr hn, hnd⟩
  · rintro ⟨hx | hn, hnd⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hn, hnd⟩

theorem delete_subset_db [DecidableEq Const]
    (I : PartitionedInstance Sig Const) (Δ : Database Sig Const) :
    I.delete Δ ⊆ I.db := by
  intro a ha
  rcases Finset.mem_union.mp ha with hx | hn
  · exact Finset.mem_union_left _ hx
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hn).1

theorem delete_sdiff_self [DecidableEq Const]
    (I : PartitionedInstance Sig Const) {S : Database Sig Const} (hS : S ⊆ I.endog) :
    I.delete (I.endog \ S) = I.exog ∪ S := by
  simp only [delete, Finset.sdiff_sdiff_eq_self hS]

theorem delete_insert_sdiff_self [DecidableEq Const]
    (I : PartitionedInstance Sig Const) {S : Database Sig Const} (hS : S ⊆ I.endog)
    (τ : EdbAtom Sig Const) :
    I.delete (insert τ (I.endog \ S)) = I.exog ∪ S.erase τ := by
  simp only [delete]
  congr 1
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hxE, hnot⟩
    push Not at hnot
    exact ⟨hnot.1, hnot.2 hxE⟩
  · rintro ⟨hne, hxS⟩
    refine ⟨hS hxS, ?_⟩
    rintro (rfl | ⟨_, hnotS⟩)
    · exact hne rfl
    · exact hnotS hxS

theorem isFor_of_entails [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    (h : Entails P I.db I.goal) : I.IsFor P :=
  consts_subset_adom_of_entails h

end PartitionedInstance

section Supports

variable {Sig : Signature.{u, v}} {Var : Type w} {Const : Type t}

/-- `S ⊆ D^n` is an endogenous support for `A` if `P ∪ D^x ∪ S ⊨ A` (`def:support`,
`main.tex:194-197`). -/
def IsEndogenousSupport [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (S : Database Sig Const) : Prop :=
  S ⊆ I.endog ∧ Entails P (I.exog ∪ S) I.goal

/-- `S ⊆ D^n` is a minimal endogenous support for `A` if it is an endogenous support and no proper
subset `S' ⊂ S` satisfies `P ∪ D^x ∪ S' ⊨ A` (`def:support`, `main.tex:198`). -/
def IsMinimalSupport [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (S : Database Sig Const) : Prop :=
  IsEndogenousSupport P I S ∧ ∀ S' ⊂ S, ¬ Entails P (I.exog ∪ S') I.goal

theorem isMinimalSupport_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {S : Database Sig Const} :
    IsMinimalSupport P I S ↔
      (S ⊆ I.endog ∧ Entails P (I.exog ∪ S) I.goal) ∧
        ∀ S' ⊂ S, ¬ Entails P (I.exog ∪ S') I.goal := by rfl

/-- The finite family `S_{P, D, A}` of all inclusion-minimal endogenous supports for `I.goal`
(`def:support`, `main.tex:200-206`). -/
noncomputable def minimalSupports [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) :
    Finset (Database Sig Const) := by
  classical
  exact I.endog.powerset.filter (IsMinimalSupport P I)

theorem mem_minimalSupports_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {S : Database Sig Const} :
    S ∈ minimalSupports P I ↔ IsMinimalSupport P I S := by
  classical
  simp only [minimalSupports, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem subset_endog_of_mem_minimalSupports [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {S : Database Sig Const} (hS : S ∈ minimalSupports P I) : S ⊆ I.endog :=
  (mem_minimalSupports_iff.mp hS).1.1

theorem entails_of_mem_minimalSupports [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {S : Database Sig Const} (hS : S ∈ minimalSupports P I) :
    Entails P (I.exog ∪ S) I.goal :=
  (mem_minimalSupports_iff.mp hS).1.2

theorem not_entails_ssubset_of_mem_minimalSupports [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {S S' : Database Sig Const} (hS : S ∈ minimalSupports P I) (hsub : S' ⊂ S) :
    ¬ Entails P (I.exog ∪ S') I.goal :=
  (mem_minimalSupports_iff.mp hS).2 S' hsub

/-- The finite support hypergraph `H_{P, D, A} = (D^n, S_{P, D, A})` (`def:support`,
`main.tex:207-212`), realized on Mathlib's `Hypergraph`. -/
noncomputable def supportHypergraph [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) :
    Hypergraph (EdbAtom Sig Const) where
  vertexSet := (I.endog : Set (EdbAtom Sig Const))
  edgeSet := (fun S : Database Sig Const => (S : Set (EdbAtom Sig Const))) ''
    (minimalSupports P I : Set (Database Sig Const))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨S, hS, rfl⟩
    exact Finset.coe_subset.mpr (subset_endog_of_mem_minimalSupports hS)

@[simp] theorem supportHypergraph_vertexSet [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) :
    (supportHypergraph P I).vertexSet = (I.endog : Set (EdbAtom Sig Const)) := by rfl

theorem supportHypergraph_vertexSet_finite [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) :
    (supportHypergraph P I).vertexSet.Finite :=
  I.endog.finite_toSet

theorem supportHypergraph_edgeSet_finite [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) :
    (supportHypergraph P I).edgeSet.Finite :=
  (minimalSupports P I).finite_toSet.image _

theorem mem_supportHypergraph_edgeSet_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {e : Set (EdbAtom Sig Const)} :
    e ∈ (supportHypergraph P I).edgeSet ↔
      ∃ S ∈ minimalSupports P I, (S : Set (EdbAtom Sig Const)) = e := by
  rfl

/-- `S_{P, D, A}` is an antichain under set inclusion (first assertion of
Proposition `prop:decomposition`, `main.tex:219`). -/
theorem minimalSupports_isAntichain [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) :
    IsAntichain (· ⊆ ·) (minimalSupports P I : Set (Database Sig Const)) := by
  intro S₁ hS₁ S₂ hS₂ hne hsub
  have hssub : S₁ ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  exact not_entails_ssubset_of_mem_minimalSupports hS₂ hssub
    (entails_of_mem_minimalSupports hS₁)

/-- Every supporting subset `E ⊆ D^n` contains a minimal endogenous support. -/
private theorem exists_minimalSupport_subset_of_entails [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {E : Database Sig Const} (hE : E ⊆ I.endog) (hEnt : Entails P (I.exog ∪ E) I.goal) :
    ∃ S ∈ minimalSupports P I, S ⊆ E := by
  classical
  let F : Finset (Database Sig Const) := E.powerset.filter fun S => Entails P (I.exog ∪ S) I.goal
  have hE_mem : E ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl E), hEnt⟩
  obtain ⟨S, hS_mem, hS_min⟩ := F.exists_minimal ⟨E, hE_mem⟩
  have hS_sub : S ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
  have hS_ent : Entails P (I.exog ∪ S) I.goal := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, mem_minimalSupports_iff.mpr ⟨⟨hS_sub.trans hE, hS_ent⟩, ?_⟩, hS_sub⟩
  intro S' hS' hEnt'
  have hS'_mem : S' ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS'.subset.trans hS_sub), hEnt'⟩
  exact hS'.not_subset (hS_min hS'_mem hS'.subset)

/-- Decomposition equivalence (second assertion of Proposition `prop:decomposition`,
`main.tex:219-224`): for every `E ⊆ D^n`, `P ∪ D^x ∪ E ⊨ A` iff some minimal endogenous support
`S ∈ S_{P, D, A}` satisfies `S ⊆ E`. -/
theorem entails_iff_exists_minimalSupport_subset [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {E : Database Sig Const} (hE : E ⊆ I.endog) :
    Entails P (I.exog ∪ E) I.goal ↔ ∃ S ∈ minimalSupports P I, S ⊆ E := by
  constructor
  · exact exists_minimalSupport_subset_of_entails hE
  · rintro ⟨S, hS, hSE⟩
    exact entails_mono P (Finset.union_subset_union_right hSE) (entails_of_mem_minimalSupports hS)

/-- Deletion form of the decomposition equivalence: `P ∪ (D \ Δ) ⊨ A` iff some minimal support
is disjoint from `Δ` (i.e., contained in `D^n \ Δ`). -/
theorem entails_delete_iff_exists_minimalSupport_subset [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    (Δ : Database Sig Const) :
    Entails P (I.delete Δ) I.goal ↔ ∃ S ∈ minimalSupports P I, S ⊆ I.endog \ Δ :=
  entails_iff_exists_minimalSupport_subset Finset.sdiff_subset

/-- **Proposition `prop:decomposition`** (`main.tex:217-225`):
`S_{P, D, A}` is a finite antichain under set inclusion, and for every `E ⊆ D^n`,
`P ∪ D^x ∪ E ⊨ A ↔ ∃ S ∈ S_{P, D, A}, S ⊆ E`. -/
theorem prop_decomposition [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) :
    (minimalSupports P I : Set (Database Sig Const)).Finite ∧
      IsAntichain (· ⊆ ·) (minimalSupports P I : Set (Database Sig Const)) ∧
      ∀ E ⊆ I.endog, Entails P (I.exog ∪ E) I.goal ↔ ∃ S ∈ minimalSupports P I, S ⊆ E :=
  ⟨(minimalSupports P I).finite_toSet, minimalSupports_isAntichain P I,
    fun _ hE => entails_iff_exists_minimalSupport_subset hE⟩

/-- Exogenous entailment characterization (`main.tex:215`): `∅ ∈ S_{P, D, A}` iff `P ∪ D^x ⊨ A`. -/
theorem empty_mem_minimalSupports_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const} :
    ∅ ∈ minimalSupports P I ↔ Entails P I.exog I.goal := by
  rw [mem_minimalSupports_iff]
  constructor
  · intro h
    simpa only [Finset.union_empty] using h.1.2
  · intro h
    refine ⟨⟨Finset.empty_subset _, by simpa only [Finset.union_empty] using h⟩, fun S' hS' => ?_⟩
    exact False.elim (Finset.not_ssubset_empty S' hS')

/-- Exogenous entailment yields `S_{P, D, A} = {∅}` (`main.tex:215`). -/
theorem minimalSupports_eq_singleton_empty_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const} :
    minimalSupports P I = {∅} ↔ Entails P I.exog I.goal := by
  constructor
  · intro h
    apply empty_mem_minimalSupports_iff.mp
    rw [h]
    exact Finset.mem_singleton_self ∅
  · intro h
    have hempty : ∅ ∈ minimalSupports P I := empty_mem_minimalSupports_iff.mpr h
    ext S
    rw [Finset.mem_singleton]
    constructor
    · intro hS
      by_contra hne
      exact minimalSupports_isAntichain P I hempty hS (Ne.symm hne) (Finset.empty_subset S)
    · rintro rfl
      exact hempty

/-- Nonemptiness of `S_{P, D, A}` is equivalent to `P ∪ D ⊨ A`. -/
theorem minimalSupports_nonempty_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const} :
    (minimalSupports P I).Nonempty ↔ Entails P I.db I.goal := by
  change (minimalSupports P I).Nonempty ↔ Entails P (I.exog ∪ I.endog) I.goal
  rw [entails_iff_exists_minimalSupport_subset (Finset.Subset.refl I.endog)]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, hS, subset_endog_of_mem_minimalSupports hS⟩
  · rintro ⟨S, hS, _⟩
    exact ⟨S, hS⟩

end Supports

end Papers.arxiv_2607_16443
