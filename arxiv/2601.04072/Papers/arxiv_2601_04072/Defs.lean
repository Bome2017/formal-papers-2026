module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Daniel Kleber, Ramamohan
   Paturi, Christopher Rosin, Michael Saks, Navid Talebanfard, "The Exact Complexity of Majority
   in Depth-Three Circuits with Bottom Fan-in Three", arXiv:2601.04072,
   https://arxiv.org/abs/2601.04072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Monotone CNFs, Transversals, Threshold Functions, and `Σ_3^k` Circuits

Core definitions and foundational properties for the formalization of `arXiv:2601.04072`
(*The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three*, compiled
`Introduction/{intro,graphs,circuits}.tex`, `UpperBounds/upper-bound-head.tex`, `appendix.tex`).

## Main definitions

- `MonotoneCNF`: finite monotone CNF formula `(vars, clauses)` with `C ⊆ vars` for all
  `C ∈ clauses`.
- `MonotoneCNF.IsKCNF`, `MonotoneCNF.IsUniform`, `MonotoneCNF.IsTransversal`,
  `MonotoneCNF.transversals`, `MonotoneCNF.numTransversals`, `MonotoneCNF.IsThreshold`,
  `MonotoneCNF.transversalNum`, `MonotoneCNF.maxTransversals`, `MonotoneCNF.IsExtremal`.
- `MonotoneCNF.map`, `MonotoneCNF.restrict`, `MonotoneCNF.minClauses`, `MonotoneCNF.disjointSum`.
- `MonotoneCNF.ContainsTriangle`, `MonotoneCNF.ContainsRefE`, `MonotoneCNF.ContainsPath`,
  `MonotoneCNF.ContainsCycle`: clause configurations from `UpperBounds/upper-bound-head.tex`.
- `IsMonotoneCNF`, `IsKCNFList`, `cnfToMonotoneCNF`, `monotoneCNFToCNF`, `Sigma3Computes`,
  `IsMonotoneSigma3`, `IsSigma3`: bridge to `Cslib.Logic.PL.CNF` and `Cslib.threshold`.

## Main results

- `MonotoneCNF.exists_critical_clause`: critical-clause existence for minimum-size transversals
  (`Introduction/graphs.tex:28-31`).
- `MonotoneCNF.card_transversals_filter_restrict`: exact bijection between filtered transversals
  and transversals of a restricted CNF.
- `MonotoneCNF.disjointSum_numTransversals`: multiplicativity of minimum transversal counts under
  disjoint sum.
- `eval_eq_true_iff_isTransversal`: semantic equivalence between monotone `Cslib.Logic.PL.CNF`
  satisfaction and `MonotoneCNF.IsTransversal`.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset

/-! ### Monotone CNFs and Transversals -/

/-- A finite monotone CNF formula `(vars, clauses)` over an ambient variable type `α`, equivalently
a finite hypergraph or set system whose clauses are subsets of `vars`. -/
@[ext]
structure MonotoneCNF (α : Type*) where
  /-- The finite set of variables `V`. -/
  vars : Finset α
  /-- The finite set of monotone clauses `F`. -/
  clauses : Finset (Finset α)
  /-- Every clause uses only variables from `vars`. -/
  clauses_subset : ∀ C ∈ clauses, C ⊆ vars

namespace MonotoneCNF

variable {α β : Type*}

/-- The number of variables `n(F)` of a monotone CNF. -/
@[expose] def numVars (F : MonotoneCNF α) : ℕ := F.vars.card

/-- The number of clauses `m(F)` of a monotone CNF. -/
@[expose] def numClauses (F : MonotoneCNF α) : ℕ := F.clauses.card

/-- A monotone CNF is a `k`-CNF if every clause has cardinality at most `k`. -/
def IsKCNF (F : MonotoneCNF α) (k : ℕ) : Prop :=
  ∀ C ∈ F.clauses, C.card ≤ k

/-- Every clause of a monotone `k`-CNF has cardinality at most `k`. -/
theorem IsKCNF.card_le {F : MonotoneCNF α} {k : ℕ} (h : F.IsKCNF k) {C : Finset α}
    (hC : C ∈ F.clauses) : C.card ≤ k :=
  h C hC

/-- Characterization of `IsKCNF`. -/
theorem isKCNF_iff {F : MonotoneCNF α} {k : ℕ} :
    F.IsKCNF k ↔ ∀ C ∈ F.clauses, C.card ≤ k :=
  Iff.rfl

/-- A monotone CNF is `k`-uniform if every clause has cardinality exactly `k`. -/
def IsUniform (F : MonotoneCNF α) (k : ℕ) : Prop :=
  ∀ C ∈ F.clauses, C.card = k

/-- Every clause of a `k`-uniform monotone CNF has cardinality `k`. -/
theorem IsUniform.card_eq {F : MonotoneCNF α} {k : ℕ} (h : F.IsUniform k) {C : Finset α}
    (hC : C ∈ F.clauses) : C.card = k :=
  h C hC

/-- Characterization of `IsUniform`. -/
theorem isUniform_iff {F : MonotoneCNF α} {k : ℕ} :
    F.IsUniform k ↔ ∀ C ∈ F.clauses, C.card = k :=
  Iff.rfl

/-- Every `k`-uniform monotone CNF is a monotone `k`-CNF. -/
theorem IsUniform.isKCNF {F : MonotoneCNF α} {k : ℕ} (h : F.IsUniform k) : F.IsKCNF k :=
  fun C hC ↦ (h C hC).le

/-- Monotonicity of `IsKCNF` in the clause width bound `k`. -/
theorem IsKCNF.mono {F : MonotoneCNF α} {k₁ k₂ : ℕ} (h : F.IsKCNF k₁) (hle : k₁ ≤ k₂) :
    F.IsKCNF k₂ :=
  fun C hC ↦ (h C hC).trans hle

/-- A subset `T` of `F.vars` is a transversal (satisfying assignment) of `F` if it intersects
every clause of `F`. -/
def IsTransversal (F : MonotoneCNF α) (T : Finset α) : Prop :=
  T ⊆ F.vars ∧ ∀ C ∈ F.clauses, ∃ x ∈ T, x ∈ C

instance instDecidableIsTransversal [DecidableEq α] (F : MonotoneCNF α) (T : Finset α) :
    Decidable (F.IsTransversal T) :=
  inferInstanceAs (Decidable (T ⊆ F.vars ∧ ∀ C ∈ F.clauses, ∃ x ∈ T, x ∈ C))

/-- Characterization of `IsTransversal`. -/
theorem isTransversal_iff {F : MonotoneCNF α} {T : Finset α} :
    F.IsTransversal T ↔ T ⊆ F.vars ∧ ∀ C ∈ F.clauses, ∃ x ∈ T, x ∈ C :=
  Iff.rfl

/-- Every transversal is a subset of `F.vars`. -/
theorem IsTransversal.subset_vars {F : MonotoneCNF α} {T : Finset α} (h : F.IsTransversal T) :
    T ⊆ F.vars :=
  h.1

/-- Every transversal intersects every clause of `F`. -/
theorem IsTransversal.hits {F : MonotoneCNF α} {T : Finset α} (h : F.IsTransversal T)
    {C : Finset α} (hC : C ∈ F.clauses) : ∃ x ∈ T, x ∈ C :=
  h.2 C hC

/-- Adding variables to a transversal preserves the transversal property. -/
theorem IsTransversal.mono {F : MonotoneCNF α} {T₁ T₂ : Finset α}
    (hT₁ : F.IsTransversal T₁) (hsub : T₁ ⊆ T₂) (hvars : T₂ ⊆ F.vars) :
    F.IsTransversal T₂ :=
  ⟨hvars, fun C hC ↦ let ⟨x, hxT, hxC⟩ := hT₁.2 C hC; ⟨x, hsub hxT, hxC⟩⟩

/-- If `F` contains the empty clause, it has no transversals. -/
theorem not_isTransversal_of_empty_mem {F : MonotoneCNF α} (h : ∅ ∈ F.clauses) (T : Finset α) :
    ¬ F.IsTransversal T := by
  rintro ⟨-, hhit⟩
  obtain ⟨x, -, hx⟩ := hhit ∅ h
  exact Finset.notMem_empty x hx

/-- If `F` has no empty clause, then `F.vars` itself is a transversal. -/
theorem vars_isTransversal_of_empty_notMem {F : MonotoneCNF α} (h : ∅ ∉ F.clauses) :
    F.IsTransversal F.vars := by
  refine ⟨Subset.rfl, fun C hC ↦ ?_⟩
  have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ h (h0 ▸ hC)
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, F.clauses_subset C hC hx, hx⟩

/-- The set `γ_t(F)` of all `t`-transversals of `F`. -/
def transversals [DecidableEq α] (F : MonotoneCNF α) (t : ℕ) : Finset (Finset α) :=
  (F.vars.powersetCard t).filter F.IsTransversal

/-- Membership in `F.transversals t`. -/
theorem mem_transversals [DecidableEq α] {F : MonotoneCNF α} {t : ℕ} {T : Finset α} :
    T ∈ F.transversals t ↔ F.IsTransversal T ∧ T.card = t := by
  simp only [transversals, mem_filter, mem_powersetCard, IsTransversal]
  tauto

/-- The number `θ_t(F)` of `t`-transversals of `F`. -/
def numTransversals [DecidableEq α] (F : MonotoneCNF α) (t : ℕ) : ℕ :=
  (F.transversals t).card

/-- Cardinality characterization of `numTransversals`. -/
theorem numTransversals_eq_card_transversals [DecidableEq α] (F : MonotoneCNF α) (t : ℕ) :
    F.numTransversals t = (F.transversals t).card := by
  simp [numTransversals]

/-- `θ_t(F)` is always at most `F.vars.card.choose t`. -/
theorem numTransversals_le_choose [DecidableEq α] (F : MonotoneCNF α) (t : ℕ) :
    F.numTransversals t ≤ F.vars.card.choose t := by
  simpa [numTransversals, transversals, card_powersetCard] using
    card_filter_le (F.vars.powersetCard t) F.IsTransversal

/-- If `∅ ∈ F.clauses`, then `F` has zero `t`-transversals. -/
theorem numTransversals_eq_zero_of_empty_mem [DecidableEq α] {F : MonotoneCNF α}
    (h : ∅ ∈ F.clauses) (t : ℕ) : F.numTransversals t = 0 := by
  rw [numTransversals, card_eq_zero, eq_empty_iff_forall_notMem]
  intro T hT
  exact not_isTransversal_of_empty_mem h T (mem_transversals.mp hT).1

/-- For `t = 0`, `F` has at most `1` zero-transversal. -/
theorem numTransversals_zero_le_one [DecidableEq α] (F : MonotoneCNF α) :
    F.numTransversals 0 ≤ 1 := by
  simpa using F.numTransversals_le_choose 0

/-- If `F` has any clause, then `F` has no `0`-transversals. -/
theorem numTransversals_zero_of_clauses_nonempty [DecidableEq α] {F : MonotoneCNF α}
    (h : F.clauses.Nonempty) : F.numTransversals 0 = 0 := by
  rw [numTransversals, card_eq_zero, eq_empty_iff_forall_notMem]
  intro T hT
  obtain ⟨hTr, hcard⟩ := mem_transversals.mp hT
  have hT0 : T = ∅ := card_eq_zero.mp hcard
  obtain ⟨C, hC⟩ := h
  obtain ⟨x, hx, -⟩ := hTr.2 C hC
  rw [hT0] at hx
  exact Finset.notMem_empty x hx

/-- If `F` has no clauses, then `F` has exactly one `0`-transversal (namely `∅`). -/
theorem numTransversals_zero_of_clauses_empty [DecidableEq α] {F : MonotoneCNF α}
    (h : F.clauses = ∅) : F.numTransversals 0 = 1 := by
  have heq : F.transversals 0 = {∅} := by
    ext T
    simp only [mem_transversals, mem_singleton, isTransversal_iff, h, notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro ⟨-, hc⟩; exact card_eq_zero.mp hc
    · rintro rfl; exact ⟨empty_subset _, rfl⟩
  simp [numTransversals, heq]

/-- A monotone CNF is `t`-threshold if every transversal has cardinality at least `t`. -/
def IsThreshold (F : MonotoneCNF α) (t : ℕ) : Prop :=
  ∀ T : Finset α, F.IsTransversal T → t ≤ T.card

/-- Characterization of `IsThreshold`. -/
theorem isThreshold_iff {F : MonotoneCNF α} {t : ℕ} :
    F.IsThreshold t ↔ ∀ T : Finset α, F.IsTransversal T → t ≤ T.card :=
  Iff.rfl

/-- Every transversal of a `t`-threshold CNF has size at least `t`. -/
theorem IsThreshold.le_card {F : MonotoneCNF α} {t : ℕ} (ht : F.IsThreshold t) {T : Finset α}
    (hT : F.IsTransversal T) : t ≤ T.card :=
  ht T hT

/-- Every monotone CNF is `0`-threshold. -/
@[simp]
theorem isThreshold_zero (F : MonotoneCNF α) : F.IsThreshold 0 :=
  fun _ _ ↦ Nat.zero_le _

/-- Every monotone CNF containing `∅` is vacuously `t`-threshold. -/
theorem isThreshold_of_empty_mem {F : MonotoneCNF α} (h : ∅ ∈ F.clauses) (t : ℕ) :
    F.IsThreshold t :=
  fun T hT ↦ (not_isTransversal_of_empty_mem h T hT).elim

/-- The transversal number `τ(F)`: minimum size of a transversal of `F` (`0` when `F` has no
transversals). -/
noncomputable def transversalNum (F : MonotoneCNF α) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset α, F.IsTransversal T ∧ T.card = k}

/-- If `∅ ∉ F.clauses`, then `F` admits a transversal of size `F.transversalNum`. -/
theorem exists_transversal_card_eq_transversalNum {F : MonotoneCNF α} (h : ∅ ∉ F.clauses) :
    ∃ T : Finset α, F.IsTransversal T ∧ T.card = F.transversalNum := by
  have hne : {k : ℕ | ∃ T : Finset α, F.IsTransversal T ∧ T.card = k}.Nonempty :=
    ⟨F.vars.card, F.vars, F.vars_isTransversal_of_empty_notMem h, rfl⟩
  exact Nat.sInf_mem hne

/-- Every transversal has size at least `F.transversalNum`. -/
theorem transversalNum_le_card {F : MonotoneCNF α} {T : Finset α} (hT : F.IsTransversal T) :
    F.transversalNum ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- When `∅ ∉ F.clauses`, `F` is `t`-threshold iff `t ≤ F.transversalNum`. -/
theorem isThreshold_iff_le_transversalNum {F : MonotoneCNF α} (h : ∅ ∉ F.clauses) {t : ℕ} :
    F.IsThreshold t ↔ t ≤ F.transversalNum := by
  constructor
  · intro ht
    obtain ⟨T, hT, hcard⟩ := F.exists_transversal_card_eq_transversalNum h
    exact hcard ▸ ht T hT
  · intro hle T hT
    exact hle.trans (F.transversalNum_le_card hT)

/-- **Fact (Critical clauses of a transversal, `Introduction/graphs.tex:28-31`)**:
If `F` is `t`-threshold and `γ` is a `t`-transversal of `F`, then for every `x ∈ γ` there exists a
critical clause `C ∈ F.clauses` such that `C ∩ γ = {x}`. -/
theorem exists_critical_clause [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {γ : Finset α} (hγ : γ ∈ F.transversals t) {x : α} (hx : x ∈ γ) :
    ∃ C ∈ F.clauses, C ∩ γ = {x} := by
  obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
  by_contra hno
  push Not at hno
  have herase : F.IsTransversal (γ.erase x) := by
    refine ⟨(erase_subset x γ).trans hTr.1, fun C hC ↦ ?_⟩
    obtain ⟨y, hyγ, hyC⟩ := hTr.2 C hC
    by_cases hyx : y = x
    · subst hyx
      have hne : C ∩ γ ≠ {y} := hno C hC
      have hsub : {y} ⊆ C ∩ γ := singleton_subset_iff.mpr (mem_inter.mpr ⟨hyC, hyγ⟩)
      have hssub : {y} ⊂ C ∩ γ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
      obtain ⟨z, hz, hzy⟩ := exists_of_ssubset hssub
      rw [mem_inter] at hz
      rw [mem_singleton] at hzy
      exact ⟨z, mem_erase.mpr ⟨hzy, hz.2⟩, hz.1⟩
    · exact ⟨y, mem_erase.mpr ⟨hyx, hyγ⟩, hyC⟩
  have hle := ht (γ.erase x) herase
  have hlt : (γ.erase x).card < t := by
    rw [card_erase_of_mem hx, hcard]
    have hpos : 0 < γ.card := card_pos.mpr ⟨x, hx⟩
    omega
  omega

/-- Domination corollary of critical clauses: if every clause containing `x` also contains some
other variable in `γ`, then `x ∉ γ`. -/
theorem notMem_of_forall_mem_exists_other [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {γ : Finset α} (hγ : γ ∈ F.transversals t) {x : α}
    (hdom : ∀ C ∈ F.clauses, x ∈ C → ∃ y ∈ C, y ≠ x ∧ y ∈ γ) : x ∉ γ := by
  intro hx
  obtain ⟨C, hC, hcrit⟩ := exists_critical_clause ht hγ hx
  have hxC : x ∈ C := (mem_inter.mp (hcrit ▸ mem_singleton_self x)).1
  obtain ⟨y, hyC, hyx, hyγ⟩ := hdom C hC hxC
  have hymem : y ∈ C ∩ γ := mem_inter.mpr ⟨hyC, hyγ⟩
  rw [hcrit, mem_singleton] at hymem
  exact hyx hymem

/-- Unique-critical-clause corollary: if `x ∈ γ` and every clause containing `x` other than `C₀`
already contains another element of `γ`, then every `y ∈ C₀` with `y ≠ x` satisfies `y ∉ γ`. -/
theorem notMem_of_unique_critical_clause [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {γ : Finset α} (hγ : γ ∈ F.transversals t) {x : α} (hx : x ∈ γ)
    {C₀ : Finset α}
    (hother : ∀ C ∈ F.clauses, x ∈ C → C ≠ C₀ → ∃ y ∈ C, y ≠ x ∧ y ∈ γ)
    {y : α} (hyC : y ∈ C₀) (hyx : y ≠ x) : y ∉ γ := by
  intro hyγ
  obtain ⟨C, hC, hcrit⟩ := exists_critical_clause ht hγ hx
  have hxC : x ∈ C := (mem_inter.mp (hcrit ▸ mem_singleton_self x)).1
  by_cases hCC₀ : C = C₀
  · subst hCC₀
    have hymem : y ∈ C ∩ γ := mem_inter.mpr ⟨hyC, hyγ⟩
    rw [hcrit, mem_singleton] at hymem
    exact hyx hymem
  · obtain ⟨z, hzC, hzx, hzγ⟩ := hother C hC hxC hCC₀
    have hzmem : z ∈ C ∩ γ := mem_inter.mpr ⟨hzC, hzγ⟩
    rw [hcrit, mem_singleton] at hzmem
    exact hzx hzmem

/-- Relabeling a monotone CNF along a map `f : α → β`. -/
def map [DecidableEq β] (F : MonotoneCNF α) (f : α → β) : MonotoneCNF β where
  vars := F.vars.image f
  clauses := F.clauses.image (Finset.image f)
  clauses_subset := by
    intro D hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    exact image_subset_image (F.clauses_subset C hC)

/-- Variable set of `F.map f`. -/
@[simp]
theorem map_vars [DecidableEq β] (F : MonotoneCNF α) (f : α → β) :
    (F.map f).vars = F.vars.image f := by
  simp [map]

/-- Clause set of `F.map f`. -/
@[simp]
theorem map_clauses [DecidableEq β] (F : MonotoneCNF α) (f : α → β) :
    (F.map f).clauses = F.clauses.image (Finset.image f) := by
  simp [map]

/-- Relabeling along an injection preserves `vars.card`. -/
theorem map_numVars [DecidableEq β] {F : MonotoneCNF α} {f : α → β}
    (hf : Set.InjOn f F.vars) : (F.map f).vars.card = F.vars.card :=
  card_image_of_injOn hf

/-- Relabeling preserves `IsKCNF`. -/
theorem map_isKCNF [DecidableEq β] {F : MonotoneCNF α} {k : ℕ} (hk : F.IsKCNF k) (f : α → β) :
    (F.map f).IsKCNF k := by
  intro D hD
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
  exact card_image_le.trans (hk C hC)

/-- Relabeling along an injection preserves `IsUniform`. -/
theorem map_isUniform [DecidableEq β] {F : MonotoneCNF α} {k : ℕ} (hu : F.IsUniform k)
    {f : α → β} (hf : Set.InjOn f F.vars) : (F.map f).IsUniform k := by
  intro D hD
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
  rw [card_image_of_injOn (hf.mono (F.clauses_subset C hC))]
  exact hu C hC

/-- Relabeling along an injection preserves `IsTransversal` in both directions. -/
theorem map_isTransversal_image_iff [DecidableEq β] {F : MonotoneCNF α} {f : α → β}
    (hf : Set.InjOn f F.vars) {T : Finset α} (hT : T ⊆ F.vars) :
    (F.map f).IsTransversal (T.image f) ↔ F.IsTransversal T := by
  constructor
  · rintro ⟨-, hhit⟩
    refine ⟨hT, fun C hC ↦ ?_⟩
    obtain ⟨y, hyT, hyC⟩ := hhit (C.image f) (mem_image_of_mem _ hC)
    obtain ⟨x₁, hx₁T, rfl⟩ := mem_image.mp hyT
    obtain ⟨x₂, hx₂C, hfx⟩ := mem_image.mp hyC
    have hxeq : x₂ = x₁ := hf (F.clauses_subset C hC hx₂C) (hT hx₁T) hfx
    exact ⟨x₁, hx₁T, hxeq ▸ hx₂C⟩
  · rintro ⟨-, hhit⟩
    refine ⟨image_subset_image hT, fun D hD ↦ ?_⟩
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    obtain ⟨x, hxT, hxC⟩ := hhit C hC
    exact ⟨f x, mem_image_of_mem f hxT, mem_image_of_mem f hxC⟩

/-- Relabeling along an injection preserves `IsThreshold`. -/
theorem map_isThreshold [DecidableEq β] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {f : α → β} (hf : Set.InjOn f F.vars) :
    (F.map f).IsThreshold t := by
  classical
  intro S hS
  have hsub : S ⊆ F.vars.image f := hS.1
  let T : Finset α := F.vars.filter (fun x ↦ f x ∈ S)
  have hTvars : T ⊆ F.vars := filter_subset _ _
  have himg : T.image f = S := by
    ext y
    simp only [T, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hfx⟩, rfl⟩; exact hfx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hsub hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hTr : F.IsTransversal T := (map_isTransversal_image_iff hf hTvars).mp (himg ▸ hS)
  have hcard : T.card = S.card := by
    rw [← himg, card_image_of_injOn (hf.mono hTvars)]
  exact hcard ▸ ht T hTr

/-- Relabeling along an injection preserves `numTransversals`. -/
theorem map_numTransversals [DecidableEq α] [DecidableEq β] {F : MonotoneCNF α}
    {f : α → β} (hf : Set.InjOn f F.vars) (t : ℕ) :
    (F.map f).numTransversals t = F.numTransversals t := by
  unfold numTransversals
  symm
  refine Finset.card_nbij' (fun T ↦ T.image f) (fun S ↦ F.vars.filter (fun x ↦ f x ∈ S))
    ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_transversals] at hT ⊢
    obtain ⟨hTr, hcard⟩ := hT
    refine ⟨(map_isTransversal_image_iff hf hTr.1).mpr hTr, ?_⟩
    rw [card_image_of_injOn (hf.mono hTr.1), hcard]
  · intro S hS
    simp only [mem_coe, mem_transversals] at hS ⊢
    obtain ⟨hTr, hcard⟩ := hS
    have hTvars : F.vars.filter (fun x ↦ f x ∈ S) ⊆ F.vars := filter_subset _ _
    have himg : (F.vars.filter (fun x ↦ f x ∈ S)).image f = S := by
      ext y
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨x, ⟨-, hfx⟩, rfl⟩; exact hfx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (hTr.1 hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine ⟨(map_isTransversal_image_iff hf hTvars).mp (by rwa [himg]), ?_⟩
    rw [← card_image_of_injOn (hf.mono hTvars), himg, hcard]
  · intro T hT
    simp only [mem_coe, mem_transversals] at hT
    obtain ⟨hTr, -⟩ := hT
    ext x
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hxV, y, hyT, hfyx⟩
      exact hf (hTr.1 hyT) hxV hfyx ▸ hyT
    · intro hxT
      exact ⟨hTr.1 hxT, x, hxT, rfl⟩
  · intro S hS
    simp only [mem_coe, mem_transversals] at hS
    obtain ⟨hTr, -⟩ := hS
    ext y
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hfx⟩, rfl⟩; exact hfx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hTr.1 hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-! ### Restriction and Subsumption Elimination -/

/-- Restriction `F^{T₁, ¬T₀}`: delete all clauses intersecting `T₁` and remove all variables of
`T₀` from the remaining clauses, over the remaining variable set `F.vars \ (T₁ ∪ T₀)`. -/
def restrict [DecidableEq α] (F : MonotoneCNF α) (T₁ T₀ : Finset α) : MonotoneCNF α where
  vars := F.vars \ (T₁ ∪ T₀)
  clauses := (F.clauses.filter (fun C ↦ Disjoint C T₁)).image (fun C ↦ C \ T₀)
  clauses_subset := by
    intro D hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    rw [mem_filter] at hC
    intro x hx
    rw [mem_sdiff] at hx ⊢
    refine ⟨F.clauses_subset C hC.1 hx.1, ?_⟩
    rw [mem_union]
    rintro (hx1 | hx0)
    · exact Finset.disjoint_left.mp hC.2 hx.1 hx1
    · exact hx.2 hx0

/-- Variable set of a restricted CNF. -/
@[simp]
theorem restrict_vars [DecidableEq α] (F : MonotoneCNF α) (T₁ T₀ : Finset α) :
    (F.restrict T₁ T₀).vars = F.vars \ (T₁ ∪ T₀) := by
  simp [restrict]

/-- Membership in the clause set of a restricted CNF. -/
theorem mem_restrict_clauses [DecidableEq α] {F : MonotoneCNF α} {T₁ T₀ D : Finset α} :
    D ∈ (F.restrict T₁ T₀).clauses ↔ ∃ C ∈ F.clauses, Disjoint C T₁ ∧ C \ T₀ = D := by
  simp [restrict, and_assoc]

/-- Restriction preserves `IsKCNF`. -/
theorem restrict_isKCNF [DecidableEq α] {F : MonotoneCNF α} {k : ℕ}
    (hk : F.IsKCNF k) (T₁ T₀ : Finset α) : (F.restrict T₁ T₀).IsKCNF k := by
  intro D hD
  obtain ⟨C, hC, -, rfl⟩ := mem_restrict_clauses.mp hD
  exact (card_le_card sdiff_subset).trans (hk C hC)

/-- Restriction preserves the threshold property with threshold lowered by `T₁.card`. -/
theorem restrict_isThreshold [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    (ht : F.IsThreshold t) {T₁ T₀ : Finset α} (hT₁ : T₁ ⊆ F.vars) :
    (F.restrict T₁ T₀).IsThreshold (t - T₁.card) := by
  intro γ' hγ'
  have hdisj : Disjoint γ' T₁ := by
    rw [Finset.disjoint_left]
    intro x hx
    have hxv := hγ'.1 hx
    rw [restrict_vars, mem_sdiff, mem_union] at hxv
    exact fun h1 ↦ hxv.2 (Or.inl h1)
  have hTr : F.IsTransversal (γ' ∪ T₁) := by
    refine ⟨union_subset (hγ'.1.trans (by rw [restrict_vars]; exact sdiff_subset)) hT₁,
      fun C hC ↦ ?_⟩
    by_cases hd : Disjoint C T₁
    · have hmem : C \ T₀ ∈ (F.restrict T₁ T₀).clauses :=
        mem_restrict_clauses.mpr ⟨C, hC, hd, rfl⟩
      obtain ⟨x, hxγ', hxC⟩ := hγ'.2 (C \ T₀) hmem
      exact ⟨x, mem_union_left T₁ hxγ', (mem_sdiff.mp hxC).1⟩
    · rw [Finset.not_disjoint_iff] at hd
      obtain ⟨x, hxC, hx1⟩ := hd
      exact ⟨x, mem_union_right γ' hx1, hxC⟩
  have hcard := ht (γ' ∪ T₁) hTr
  rw [card_union_of_disjoint hdisj] at hcard
  omega

/-- Exact correspondence between `t`-transversals containing `T₁` and avoiding `T₀`, and
`(t - T₁.card)`-transversals of `F.restrict T₁ T₀`. -/
theorem card_transversals_filter_restrict [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    {T₁ T₀ : Finset α} (hT₁ : T₁ ⊆ F.vars) (hdisj : Disjoint T₁ T₀) (hle : T₁.card ≤ t) :
    ((F.transversals t).filter (fun γ ↦ T₁ ⊆ γ ∧ Disjoint T₀ γ)).card =
      (F.restrict T₁ T₀).numTransversals (t - T₁.card) := by
  unfold numTransversals
  refine Finset.card_nbij' (fun γ ↦ γ \ T₁) (fun γ' ↦ γ' ∪ T₁) ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [mem_coe, mem_filter, mem_transversals] at hγ ⊢
    obtain ⟨⟨hTr, hcard⟩, h1, h0⟩ := hγ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rw [mem_sdiff] at hx
      rw [restrict_vars, mem_sdiff, mem_union]
      refine ⟨hTr.1 hx.1, ?_⟩
      rintro (hx1 | hx0)
      · exact hx.2 hx1
      · exact Finset.disjoint_left.mp h0 hx0 hx.1
    · intro D hD
      obtain ⟨C, hC, hd, rfl⟩ := mem_restrict_clauses.mp hD
      obtain ⟨x, hxγ, hxC⟩ := hTr.2 C hC
      refine ⟨x, mem_sdiff.mpr ⟨hxγ, fun hx1 ↦ Finset.disjoint_left.mp hd hxC hx1⟩,
        mem_sdiff.mpr ⟨hxC, fun hx0 ↦ Finset.disjoint_left.mp h0 hx0 hxγ⟩⟩
    · rw [card_sdiff_of_subset h1, hcard]
  · intro γ' hγ'
    simp only [mem_coe, mem_filter, mem_transversals] at hγ' ⊢
    obtain ⟨hTr', hcard'⟩ := hγ'
    have hd1 : Disjoint γ' T₁ := by
      rw [Finset.disjoint_left]
      intro x hx hx1
      exact (mem_sdiff.mp (restrict_vars F T₁ T₀ ▸ hTr'.1 hx)).2 (mem_union_left T₀ hx1)
    have hd0 : Disjoint T₀ γ' := by
      rw [Finset.disjoint_left]
      intro x hx0 hx
      exact (mem_sdiff.mp (restrict_vars F T₁ T₀ ▸ hTr'.1 hx)).2 (mem_union_right T₁ hx0)
    refine ⟨⟨⟨union_subset (hTr'.1.trans (by rw [restrict_vars]; exact sdiff_subset)) hT₁,
      fun C hC ↦ ?_⟩, ?_⟩,
      subset_union_right, Finset.disjoint_union_right.mpr ⟨hd0, hdisj.symm⟩⟩
    · by_cases hCT₁ : Disjoint C T₁
      · have hmem : C \ T₀ ∈ (F.restrict T₁ T₀).clauses :=
          mem_restrict_clauses.mpr ⟨C, hC, hCT₁, rfl⟩
        obtain ⟨x, hxγ', hxC⟩ := hTr'.2 (C \ T₀) hmem
        exact ⟨x, mem_union_left T₁ hxγ', (mem_sdiff.mp hxC).1⟩
      · rw [Finset.not_disjoint_iff] at hCT₁
        obtain ⟨x, hxC, hx1⟩ := hCT₁
        exact ⟨x, mem_union_right γ' hx1, hxC⟩
    · rw [card_union_of_disjoint hd1, hcard']
      omega
  · intro γ hγ
    simp only [mem_coe, mem_filter] at hγ
    exact sdiff_union_of_subset hγ.2.1
  · intro γ' hγ'
    simp only [mem_coe, mem_transversals] at hγ'
    have hd1 : Disjoint γ' T₁ := by
      rw [Finset.disjoint_left]
      intro x hx hx1
      exact (mem_sdiff.mp (restrict_vars F T₁ T₀ ▸ hγ'.1.1 hx)).2 (mem_union_left T₀ hx1)
    exact union_sdiff_cancel_right hd1

/-- If `t < T₁.card`, no `t`-transversal contains `T₁`. -/
theorem card_transversals_filter_eq_zero_of_lt [DecidableEq α] (F : MonotoneCNF α) {t : ℕ}
    {T₁ T₀ : Finset α} (hlt : t < T₁.card) :
    ((F.transversals t).filter (fun γ ↦ T₁ ⊆ γ ∧ Disjoint T₀ γ)).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro γ hγ
  rw [mem_filter, mem_transversals] at hγ
  have hle : T₁.card ≤ γ.card := card_le_card hγ.2.1
  omega

/-- Subsumption elimination: retain only inclusion-minimal clauses of `F`. -/
def minClauses [DecidableEq α] (F : MonotoneCNF α) : MonotoneCNF α where
  vars := F.vars
  clauses := F.clauses.filter (fun C ↦ ∀ C' ∈ F.clauses, C' ⊆ C → C' = C)
  clauses_subset := fun C hC ↦ F.clauses_subset C (mem_filter.mp hC).1

/-- `minClauses` preserves the variable set. -/
@[simp]
theorem minClauses_vars [DecidableEq α] (F : MonotoneCNF α) : F.minClauses.vars = F.vars := by
  simp [minClauses]

/-- Membership in `F.minClauses.clauses`. -/
theorem mem_minClauses [DecidableEq α] {F : MonotoneCNF α} {C : Finset α} :
    C ∈ F.minClauses.clauses ↔ C ∈ F.clauses ∧ ∀ C' ∈ F.clauses, C' ⊆ C → C' = C := by
  simp [minClauses]

/-- `minClauses` is a subset of the original clauses. -/
theorem minClauses_clauses_subset [DecidableEq α] (F : MonotoneCNF α) :
    F.minClauses.clauses ⊆ F.clauses :=
  filter_subset _ _

/-- Every clause of `F` contains an inclusion-minimal clause in `F.minClauses`. -/
theorem exists_minClause_subset [DecidableEq α] {F : MonotoneCNF α} {C : Finset α}
    (hC : C ∈ F.clauses) : ∃ C' ∈ F.minClauses.clauses, C' ⊆ C := by
  let S := F.clauses.filter (fun D ↦ D ⊆ C)
  have hSne : S.Nonempty := ⟨C, mem_filter.mpr ⟨hC, Subset.rfl⟩⟩
  obtain ⟨C', hC'S, hmin⟩ := exists_min_image S Finset.card hSne
  rw [mem_filter] at hC'S
  refine ⟨C', ?_, hC'S.2⟩
  simp only [minClauses, mem_filter]
  refine ⟨hC'S.1, fun D hD hDC' ↦ ?_⟩
  have hDS : D ∈ S := mem_filter.mpr ⟨hD, hDC'.trans hC'S.2⟩
  exact eq_of_subset_of_card_le hDC' (hmin D hDS)

/-- `minClauses` has the exact same transversals as `F`. -/
theorem minClauses_isTransversal_iff [DecidableEq α] (F : MonotoneCNF α) (T : Finset α) :
    F.minClauses.IsTransversal T ↔ F.IsTransversal T := by
  constructor
  · rintro ⟨hsub, hhit⟩
    rw [minClauses_vars] at hsub
    refine ⟨hsub, fun C hC ↦ ?_⟩
    obtain ⟨C', hC', hC'C⟩ := exists_minClause_subset hC
    obtain ⟨x, hxT, hxC'⟩ := hhit C' hC'
    exact ⟨x, hxT, hC'C hxC'⟩
  · rintro ⟨hsub, hhit⟩
    exact ⟨by rw [minClauses_vars]; exact hsub, fun C hC ↦ hhit C (F.minClauses_clauses_subset hC)⟩

/-- `minClauses` preserves `transversals`. -/
@[simp]
theorem minClauses_transversals [DecidableEq α] (F : MonotoneCNF α) (t : ℕ) :
    F.minClauses.transversals t = F.transversals t := by
  ext T
  simp [mem_transversals, minClauses_isTransversal_iff]

/-- `minClauses` preserves `numTransversals`. -/
@[simp]
theorem minClauses_numTransversals [DecidableEq α] (F : MonotoneCNF α) (t : ℕ) :
    F.minClauses.numTransversals t = F.numTransversals t := by
  simp [numTransversals]

/-- `minClauses` preserves `IsThreshold`. -/
theorem minClauses_isThreshold_iff [DecidableEq α] (F : MonotoneCNF α) (t : ℕ) :
    F.minClauses.IsThreshold t ↔ F.IsThreshold t := by
  simp only [IsThreshold, minClauses_isTransversal_iff]

/-- `minClauses` preserves `IsKCNF`. -/
theorem minClauses_isKCNF [DecidableEq α] {F : MonotoneCNF α} {k : ℕ} (hk : F.IsKCNF k) :
    F.minClauses.IsKCNF k :=
  fun C hC ↦ hk C (F.minClauses_clauses_subset hC)

/-- Distinct clauses in `F.minClauses` are incomparable under inclusion. -/
theorem minClauses_antichain [DecidableEq α] {F : MonotoneCNF α} {C₁ C₂ : Finset α}
    (h₁ : C₁ ∈ F.minClauses.clauses) (h₂ : C₂ ∈ F.minClauses.clauses) (hsub : C₁ ⊆ C₂) :
    C₁ = C₂ :=
  (mem_filter.mp h₂).2 C₁ (mem_filter.mp h₁).1 hsub

/-- If `F` has no clauses of size at most `1`, then every 2-clause of `F` survives in
`F.minClauses`. -/
theorem mem_minClauses_of_card_two [DecidableEq α] {F : MonotoneCNF α}
    (hge2 : ∀ C ∈ F.clauses, 2 ≤ C.card) {C : Finset α} (hC : C ∈ F.clauses) (h2 : C.card = 2) :
    C ∈ F.minClauses.clauses := by
  simp only [minClauses, mem_filter]
  refine ⟨hC, fun C' hC' hsub ↦ ?_⟩
  exact eq_of_subset_of_card_le hsub (by rw [h2]; exact hge2 C' hC')

/-! ### Disjoint Sum of Monotone CNFs -/

/-- The disjoint sum `F₁ + F₂` of two monotone CNFs on `α` and `β`, living over `α ⊕ β`. -/
def disjointSum [DecidableEq α] [DecidableEq β]
    (F₁ : MonotoneCNF α) (F₂ : MonotoneCNF β) : MonotoneCNF (α ⊕ β) where
  vars := F₁.vars.image Sum.inl ∪ F₂.vars.image Sum.inr
  clauses :=
    F₁.clauses.image (Finset.image Sum.inl) ∪ F₂.clauses.image (Finset.image Sum.inr)
  clauses_subset := by
    intro D hD
    rw [mem_union] at hD
    rcases hD with h1 | h2
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp h1
      exact (image_subset_image (F₁.clauses_subset C hC)).trans subset_union_left
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp h2
      exact (image_subset_image (F₂.clauses_subset C hC)).trans subset_union_right

/-- Number of variables of a disjoint sum. -/
theorem disjointSum_vars_card [DecidableEq α] [DecidableEq β]
    (F₁ : MonotoneCNF α) (F₂ : MonotoneCNF β) :
    (F₁.disjointSum F₂).vars.card = F₁.vars.card + F₂.vars.card := by
  have hd : Disjoint (F₁.vars.image (Sum.inl : α → α ⊕ β))
      (F₂.vars.image (Sum.inr : β → α ⊕ β)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨a, -, rfl⟩ := mem_image.mp h1
    obtain ⟨b, -, h⟩ := mem_image.mp h2
    exact Sum.inl_ne_inr h.symm
  rw [disjointSum, card_union_of_disjoint hd, card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective]

/-- Disjoint sum preserves `IsUniform`. -/
theorem disjointSum_isUniform [DecidableEq α] [DecidableEq β]
    {F₁ : MonotoneCNF α} {F₂ : MonotoneCNF β} {k : ℕ}
    (h₁ : F₁.IsUniform k) (h₂ : F₂.IsUniform k) :
    (F₁.disjointSum F₂).IsUniform k := by
  intro D hD
  rw [disjointSum, mem_union] at hD
  rcases hD with h1 | h2
  · obtain ⟨C, hC, rfl⟩ := mem_image.mp h1
    rw [card_image_of_injective _ Sum.inl_injective]
    exact h₁ C hC
  · obtain ⟨C, hC, rfl⟩ := mem_image.mp h2
    rw [card_image_of_injective _ Sum.inr_injective]
    exact h₂ C hC

/-- Disjoint sum preserves `IsKCNF`. -/
theorem disjointSum_isKCNF [DecidableEq α] [DecidableEq β]
    {F₁ : MonotoneCNF α} {F₂ : MonotoneCNF β} {k : ℕ}
    (h₁ : F₁.IsKCNF k) (h₂ : F₂.IsKCNF k) :
    (F₁.disjointSum F₂).IsKCNF k := by
  intro D hD
  rw [disjointSum, mem_union] at hD
  rcases hD with h1 | h2
  · obtain ⟨C, hC, rfl⟩ := mem_image.mp h1
    exact card_image_le.trans (h₁ C hC)
  · obtain ⟨C, hC, rfl⟩ := mem_image.mp h2
    exact card_image_le.trans (h₂ C hC)

/-- Threshold of a disjoint sum is at least the sum of thresholds. -/
theorem disjointSum_isThreshold [DecidableEq α] [DecidableEq β]
    {F₁ : MonotoneCNF α} {F₂ : MonotoneCNF β} {t₁ t₂ : ℕ}
    (h₁ : F₁.IsThreshold t₁) (h₂ : F₂.IsThreshold t₂) :
    (F₁.disjointSum F₂).IsThreshold (t₁ + t₂) := by
  intro T hT
  let T₁ := F₁.vars.filter (fun a ↦ Sum.inl a ∈ T)
  let T₂ := F₂.vars.filter (fun b ↦ Sum.inr b ∈ T)
  have hT₁ : F₁.IsTransversal T₁ := by
    refine ⟨filter_subset _ _, fun C hC ↦ ?_⟩
    obtain ⟨x, hxT, hxC⟩ := hT.2 (C.image Sum.inl)
      (mem_union_left _ (mem_image_of_mem _ hC))
    obtain ⟨a, haC, rfl⟩ := mem_image.mp hxC
    exact ⟨a, mem_filter.mpr ⟨F₁.clauses_subset C hC haC, hxT⟩, haC⟩
  have hT₂ : F₂.IsTransversal T₂ := by
    refine ⟨filter_subset _ _, fun C hC ↦ ?_⟩
    obtain ⟨x, hxT, hxC⟩ := hT.2 (C.image Sum.inr)
      (mem_union_right _ (mem_image_of_mem _ hC))
    obtain ⟨b, hbC, rfl⟩ := mem_image.mp hxC
    exact ⟨b, mem_filter.mpr ⟨F₂.clauses_subset C hC hbC, hxT⟩, hbC⟩
  have hsub : T₁.image Sum.inl ∪ T₂.image Sum.inr ⊆ T := by
    intro x hx
    rw [mem_union] at hx
    rcases hx with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h; exact (mem_filter.mp ha).2
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp h; exact (mem_filter.mp hb).2
  have hd : Disjoint (T₁.image (Sum.inl : α → α ⊕ β)) (T₂.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨a, -, rfl⟩ := mem_image.mp h1
    obtain ⟨b, -, h⟩ := mem_image.mp h2
    exact Sum.inl_ne_inr h.symm
  have hcard : T₁.card + T₂.card ≤ T.card := by
    calc T₁.card + T₂.card
        = (T₁.image (Sum.inl : α → α ⊕ β)).card + (T₂.image Sum.inr).card := by
          rw [card_image_of_injective _ Sum.inl_injective,
            card_image_of_injective _ Sum.inr_injective]
      _ = (T₁.image Sum.inl ∪ T₂.image Sum.inr).card := (card_union_of_disjoint hd).symm
      _ ≤ T.card := card_le_card hsub
  have := h₁ T₁ hT₁
  have := h₂ T₂ hT₂
  omega

/-- Multiplicativity of minimum-size transversal counts on a disjoint sum. -/
theorem disjointSum_numTransversals [DecidableEq α] [DecidableEq β]
    {F₁ : MonotoneCNF α} {F₂ : MonotoneCNF β} {t₁ t₂ : ℕ}
    (h₁ : F₁.IsThreshold t₁) (h₂ : F₂.IsThreshold t₂) :
    (F₁.disjointSum F₂).numTransversals (t₁ + t₂) =
      F₁.numTransversals t₁ * F₂.numTransversals t₂ := by
  unfold numTransversals
  rw [← card_product]
  refine Finset.card_nbij'
    (fun T ↦ (F₁.vars.filter (fun a ↦ Sum.inl a ∈ T), F₂.vars.filter (fun b ↦ Sum.inr b ∈ T)))
    (fun p ↦ p.1.image Sum.inl ∪ p.2.image Sum.inr) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_transversals, mem_product] at hT ⊢
    obtain ⟨hTr, hcard⟩ := hT
    set T₁ := F₁.vars.filter (fun a ↦ Sum.inl a ∈ T)
    set T₂ := F₂.vars.filter (fun b ↦ Sum.inr b ∈ T)
    have hT₁ : F₁.IsTransversal T₁ := by
      refine ⟨filter_subset _ _, fun C hC ↦ ?_⟩
      obtain ⟨x, hxT, hxC⟩ := hTr.2 (C.image Sum.inl)
        (mem_union_left _ (mem_image_of_mem _ hC))
      obtain ⟨a, haC, rfl⟩ := mem_image.mp hxC
      exact ⟨a, mem_filter.mpr ⟨F₁.clauses_subset C hC haC, hxT⟩, haC⟩
    have hT₂ : F₂.IsTransversal T₂ := by
      refine ⟨filter_subset _ _, fun C hC ↦ ?_⟩
      obtain ⟨x, hxT, hxC⟩ := hTr.2 (C.image Sum.inr)
        (mem_union_right _ (mem_image_of_mem _ hC))
      obtain ⟨b, hbC, rfl⟩ := mem_image.mp hxC
      exact ⟨b, mem_filter.mpr ⟨F₂.clauses_subset C hC hbC, hxT⟩, hbC⟩
    have heq : T₁.image Sum.inl ∪ T₂.image Sum.inr = T := by
      ext x
      simp only [T₁, T₂, mem_union, mem_image, mem_filter]
      constructor
      · rintro (⟨a, ⟨-, ha⟩, rfl⟩ | ⟨b, ⟨-, hb⟩, rfl⟩) <;> assumption
      · intro hx
        have hxv := hTr.1 hx
        rw [disjointSum, mem_union] at hxv
        rcases hxv with h | h
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp h; exact Or.inl ⟨a, ⟨ha, hx⟩, rfl⟩
        · obtain ⟨b, hb, rfl⟩ := mem_image.mp h; exact Or.inr ⟨b, ⟨hb, hx⟩, rfl⟩
    have hd : Disjoint (T₁.image (Sum.inl : α → α ⊕ β)) (T₂.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x h1' h2'
      obtain ⟨a, -, rfl⟩ := mem_image.mp h1'
      obtain ⟨b, -, h⟩ := mem_image.mp h2'
      exact Sum.inl_ne_inr h.symm
    have hsum : T₁.card + T₂.card = t₁ + t₂ := by
      rw [← hcard, ← heq, card_union_of_disjoint hd,
        card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective]
    have hc1 := h₁ T₁ hT₁
    have hc2 := h₂ T₂ hT₂
    exact ⟨⟨hT₁, by omega⟩, ⟨hT₂, by omega⟩⟩
  · intro p hp
    simp only [mem_coe, mem_product, mem_transversals] at hp ⊢
    obtain ⟨⟨hTr₁, hc₁⟩, ⟨hTr₂, hc₂⟩⟩ := hp
    have hd : Disjoint (p.1.image (Sum.inl : α → α ⊕ β)) (p.2.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x h1' h2'
      obtain ⟨a, -, rfl⟩ := mem_image.mp h1'
      obtain ⟨b, -, h⟩ := mem_image.mp h2'
      exact Sum.inl_ne_inr h.symm
    refine ⟨⟨union_subset ((image_subset_image hTr₁.1).trans subset_union_left)
      ((image_subset_image hTr₂.1).trans subset_union_right), fun D hD ↦ ?_⟩, ?_⟩
    · rw [disjointSum, mem_union] at hD
      rcases hD with h | h
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp h
        obtain ⟨a, ha1, haC⟩ := hTr₁.2 C hC
        exact ⟨Sum.inl a, mem_union_left _ (mem_image_of_mem _ ha1), mem_image_of_mem _ haC⟩
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp h
        obtain ⟨b, hb2, hbC⟩ := hTr₂.2 C hC
        exact ⟨Sum.inr b, mem_union_right _ (mem_image_of_mem _ hb2), mem_image_of_mem _ hbC⟩
    · rw [card_union_of_disjoint hd, card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective, hc₁, hc₂]
  · intro T hT
    simp only [mem_coe, mem_transversals] at hT
    ext x
    simp only [mem_union, mem_image, mem_filter]
    constructor
    · rintro (⟨a, ⟨-, ha⟩, rfl⟩ | ⟨b, ⟨-, hb⟩, rfl⟩) <;> assumption
    · intro hx
      have hxv := hT.1.1 hx
      rw [disjointSum, mem_union] at hxv
      rcases hxv with h | h
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp h; exact Or.inl ⟨a, ⟨ha, hx⟩, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp h; exact Or.inr ⟨b, ⟨hb, hx⟩, rfl⟩
  · intro p hp
    simp only [mem_coe, mem_product, mem_transversals] at hp
    ext a
    · simp only [mem_filter, mem_union, mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
        exists_false, or_false, exists_eq_right]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp.1.1.1 h, h⟩⟩
    · simp only [mem_filter, mem_union, mem_image, reduceCtorEq, and_false, exists_false,
        Sum.inr.injEq, exists_eq_right, false_or]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp.2.1.1 h, h⟩⟩

/-! ### Extremal Functions `Θ(n, t, k)` -/

/-- `maxTransversals n t k` is `Θ(n, t, k)`: the maximum number of `t`-transversals over all
`t`-threshold monotone `k`-CNFs on `n` variables (`Introduction/graphs.tex:64-66`). -/
noncomputable def maxTransversals (n t k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ F : MonotoneCNF (Fin n),
    F.vars = Finset.univ ∧ F.IsKCNF k ∧ F.IsThreshold t ∧ F.numTransversals t = m}

/-- Supremum characterization of `maxTransversals`. -/
theorem maxTransversals_eq_sSup (n t k : ℕ) :
    maxTransversals n t k =
      sSup {m : ℕ | ∃ F : MonotoneCNF (Fin n),
        F.vars = Finset.univ ∧ F.IsKCNF k ∧ F.IsThreshold t ∧ F.numTransversals t = m} := by
  simp [maxTransversals]

/-- The set defining `maxTransversals n t k` is bounded above by `n.choose t`. -/
theorem bddAbove_maxTransversals_set (n t k : ℕ) :
    BddAbove {m : ℕ | ∃ F : MonotoneCNF (Fin n),
      F.vars = Finset.univ ∧ F.IsKCNF k ∧ F.IsThreshold t ∧ F.numTransversals t = m} := by
  refine ⟨n.choose t, ?_⟩
  rintro m ⟨F, hvars, -, -, rfl⟩
  have h := F.numTransversals_le_choose t
  simpa [hvars] using h

/-- Every `t`-threshold monotone `k`-CNF on `n` variables has at most `maxTransversals n t k`
`t`-transversals. -/
theorem numTransversals_le_maxTransversals [DecidableEq α] {F : MonotoneCNF α} {t k : ℕ}
    (hk : F.IsKCNF k) (ht : F.IsThreshold t) :
    F.numTransversals t ≤ maxTransversals F.vars.card t k := by
  by_cases hne : F.vars.Nonempty
  · have hpos : 0 < F.vars.card := card_pos.mpr hne
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (Fintype.card_coe F.vars)
    let f : α → Fin F.vars.card := fun x ↦
      if hx : x ∈ F.vars then e ⟨x, hx⟩ else ⟨0, hpos⟩
    have hfinj : Set.InjOn f F.vars := by
      intro x hx y hy hxy
      have hx' : x ∈ F.vars := mem_coe.mp hx
      have hy' : y ∈ F.vars := mem_coe.mp hy
      simp only [f, hx', hy', ↓reduceDIte] at hxy
      exact congrArg Subtype.val (e.injective hxy)
    have hvars : (F.map f).vars = Finset.univ := by
      apply eq_univ_of_card
      rw [map_numVars hfinj, Fintype.card_fin]
    have hmem : F.numTransversals t ∈ {m : ℕ | ∃ G : MonotoneCNF (Fin F.vars.card),
        G.vars = Finset.univ ∧ G.IsKCNF k ∧ G.IsThreshold t ∧ G.numTransversals t = m} :=
      ⟨F.map f, hvars, map_isKCNF hk f, map_isThreshold ht hfinj, map_numTransversals hfinj t⟩
    exact le_csSup (bddAbove_maxTransversals_set F.vars.card t k) hmem
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfinj : Set.InjOn (fun _ : α ↦ (⟨0, by omega⟩ : Fin 1)) F.vars := by
      intro x hx; simp [hne] at hx
    let G : MonotoneCNF (Fin F.vars.card) :=
      { vars := Finset.univ
        clauses := if F.clauses = ∅ then ∅ else {∅}
        clauses_subset := fun _ _ ↦ subset_univ _ }
    have hGvars : G.vars = Finset.univ := rfl
    have hGk : G.IsKCNF k := by
      intro C hC
      by_cases hemp : F.clauses = ∅
      · simp [G, hemp] at hC
      · simp only [G, hemp, ↓reduceIte, mem_singleton] at hC
        simp [hC]
    have hGnum : G.numTransversals t = F.numTransversals t := by
      by_cases hemp : F.clauses = ∅
      · cases t with
        | zero =>
          rw [numTransversals_zero_of_clauses_empty hemp,
            numTransversals_zero_of_clauses_empty (by simp [G, hemp])]
        | succ t' =>
          have h1 : F.numTransversals (t' + 1) = 0 := by
            have hle := F.numTransversals_le_choose (t' + 1)
            rw [hne, card_empty, Nat.choose_zero_succ] at hle
            omega
          have h2 : G.numTransversals (t' + 1) = 0 := by
            have hle := G.numTransversals_le_choose (t' + 1)
            have hGc : G.vars.card = 0 := by simp [G, hne]
            rw [hGc, Nat.choose_zero_succ] at hle
            omega
          rw [h1, h2]
      · have h0F : ∅ ∈ F.clauses := by
          obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hC0 : C = ∅ := subset_empty.mp (hne ▸ F.clauses_subset C hC)
          exact hC0 ▸ hC
        rw [numTransversals_eq_zero_of_empty_mem h0F,
          numTransversals_eq_zero_of_empty_mem (by simp [G, hemp])]
    have hGt : G.IsThreshold t := by
      by_cases hemp : F.clauses = ∅
      · intro T _
        have hF0 : F.IsTransversal ∅ := by simp [IsTransversal, hemp]
        exact (ht ∅ hF0).trans (Nat.zero_le _)
      · exact isThreshold_of_empty_mem (by simp [G, hemp]) t
    have hmem : F.numTransversals t ∈ {m : ℕ | ∃ H : MonotoneCNF (Fin F.vars.card),
        H.vars = Finset.univ ∧ H.IsKCNF k ∧ H.IsThreshold t ∧ H.numTransversals t = m} :=
      ⟨G, hGvars, hGk, hGt, hGnum⟩
    exact le_csSup (bddAbove_maxTransversals_set F.vars.card t k) hmem

/-- `maxTransversals n t k` is always at most `n.choose t`. -/
theorem maxTransversals_le_choose (n t k : ℕ) : maxTransversals n t k ≤ n.choose t := by
  refine csSup_le ?_ ?_
  · refine ⟨0, ⟨Finset.univ, {∅}, fun _ _ ↦ subset_univ _⟩, rfl, ?_, ?_, ?_⟩
    · intro C hC; rw [mem_singleton.mp hC]; simp
    · exact isThreshold_of_empty_mem (mem_singleton_self ∅) t
    · exact numTransversals_eq_zero_of_empty_mem (mem_singleton_self ∅) t
  · rintro m ⟨F, hvars, -, -, rfl⟩
    simpa [hvars] using F.numTransversals_le_choose t

/-- Existence of an extremal `t`-threshold monotone `k`-CNF on `Fin n` attaining
`maxTransversals n t k`. -/
theorem exists_extremal_fin (n t k : ℕ) :
    ∃ F : MonotoneCNF (Fin n), F.vars = Finset.univ ∧ F.IsKCNF k ∧ F.IsThreshold t ∧
      F.numTransversals t = maxTransversals n t k := by
  have hne : {m : ℕ | ∃ F : MonotoneCNF (Fin n),
      F.vars = Finset.univ ∧ F.IsKCNF k ∧ F.IsThreshold t ∧ F.numTransversals t = m}.Nonempty := by
    refine ⟨0, ⟨Finset.univ, {∅}, fun _ _ ↦ subset_univ _⟩, rfl, ?_, ?_, ?_⟩
    · intro C hC; rw [mem_singleton.mp hC]; simp
    · exact isThreshold_of_empty_mem (mem_singleton_self ∅) t
    · exact numTransversals_eq_zero_of_empty_mem (mem_singleton_self ∅) t
  exact Nat.sSup_mem hne (bddAbove_maxTransversals_set n t k)

/-- A `t`-threshold monotone `k`-CNF `F` is extremal if `θ_t(F) = Θ(n(F), t, k)`
(`Introduction/graphs.tex:56-61`). -/
def IsExtremal [DecidableEq α] (F : MonotoneCNF α) (t k : ℕ) : Prop :=
  F.IsKCNF k ∧ F.IsThreshold t ∧ F.numTransversals t = maxTransversals F.vars.card t k

/-- Characterization of `IsExtremal`. -/
theorem isExtremal_iff [DecidableEq α] {F : MonotoneCNF α} {t k : ℕ} :
    F.IsExtremal t k ↔
      F.IsKCNF k ∧ F.IsThreshold t ∧ F.numTransversals t = maxTransversals F.vars.card t k :=
  Iff.rfl

/-- For `1 ≤ k` and `t ≤ n`, `1 ≤ maxTransversals n t k` (witnessed by `t` unit clauses). -/
theorem one_le_maxTransversals {n t k : ℕ} (hk : 1 ≤ k) (ht : t ≤ n) :
    1 ≤ maxTransversals n t k := by
  cases t with
  | zero =>
    let F : MonotoneCNF (Fin n) := ⟨Finset.univ, ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    have hnum : F.numTransversals 0 = 1 := numTransversals_zero_of_clauses_empty rfl
    have hle := numTransversals_le_maxTransversals (k := k)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) (isThreshold_zero F)
    simpa [F, hnum] using hle
  | succ t' =>
    let T₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < t' + 1)
    have hT₀card : T₀.card = t' + 1 := by
      have hbij : T₀.card = (Finset.univ : Finset (Fin (t' + 1))).card := by
        refine Finset.card_nbij'
          (fun i ↦ if h : i.val < t' + 1 then ⟨i.val, h⟩ else ⟨0, Nat.succ_pos t'⟩)
          (fun j ↦ ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro i _; exact mem_coe.mpr (mem_univ _)
        · intro j _; simp [T₀, Nat.lt_succ_iff.mp j.isLt]
        · intro i hi
          simp only [mem_coe, T₀, mem_filter, mem_univ, true_and] at hi
          ext; simp [hi]
        · intro j _
          ext; simp [j.isLt]
      simpa using hbij
    let F : MonotoneCNF (Fin n) :=
      { vars := Finset.univ
        clauses := T₀.image (fun i ↦ {i})
        clauses_subset := fun _ _ ↦ subset_univ _ }
    have hkF : F.IsKCNF k := by
      intro C hC
      obtain ⟨i, -, rfl⟩ := mem_image.mp hC
      simpa using hk
    have htF : F.IsThreshold (t' + 1) := by
      intro T hT
      have hsub : T₀ ⊆ T := by
        intro i hi
        obtain ⟨x, hxT, hxi⟩ := hT.2 {i} (mem_image_of_mem _ hi)
        rwa [mem_singleton.mp hxi] at hxT
      exact hT₀card ▸ card_le_card hsub
    have hmem : T₀ ∈ F.transversals (t' + 1) := by
      rw [mem_transversals]
      refine ⟨⟨subset_univ _, fun C hC ↦ ?_⟩, hT₀card⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
      exact ⟨i, hi, mem_singleton_self i⟩
    have hpos : 1 ≤ F.numTransversals (t' + 1) := card_pos.mpr ⟨T₀, hmem⟩
    have hle := numTransversals_le_maxTransversals hkF htF
    simpa [F] using hpos.trans hle

/-! ### Configurations (`UpperBounds/upper-bound-head.tex`) -/

/-- Triangle configuration (`UpperBounds/upper-bound-head.tex:10-14`): three clauses
`{a, b, d}`, `{b, c, e}`, `{a, c, f}` where `{a, b, c}` (three distinct variables) is disjoint
from `{d, e, f}`. -/
def ContainsTriangle [DecidableEq α] (F : MonotoneCNF α) : Prop :=
  ∃ a b c d e f : α,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    d ∉ ({a, b, c} : Finset α) ∧ e ∉ ({a, b, c} : Finset α) ∧ f ∉ ({a, b, c} : Finset α) ∧
    {a, b, d} ∈ F.clauses ∧ {b, c, e} ∈ F.clauses ∧ {a, c, f} ∈ F.clauses

/-- Characterization of `ContainsTriangle`. -/
theorem containsTriangle_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.ContainsTriangle ↔
      ∃ a b c d e f : α,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        d ∉ ({a, b, c} : Finset α) ∧ e ∉ ({a, b, c} : Finset α) ∧ f ∉ ({a, b, c} : Finset α) ∧
        {a, b, d} ∈ F.clauses ∧ {b, c, e} ∈ F.clauses ∧ {a, c, f} ∈ F.clauses := by rfl

/-- `∃`-reflected (`\refE`) configuration (`UpperBounds/upper-bound-head.tex:16-19`): four
3-clauses `{a, b, c}` (spine) and `{a, d, e}`, `{b, f, g}`, `{c, h, i}` (arms) with
`{d, e, f, g, h, i}` disjoint from `{a, b, c}` and distinct pairs `(d, e)`, `(f, g)`, `(h, i)`. -/
def ContainsRefE [DecidableEq α] (F : MonotoneCNF α) : Prop :=
  ∃ a b c d e f g h i : α,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ e ∧ f ≠ g ∧ h ≠ i ∧
    Disjoint ({d, e, f, g, h, i} : Finset α) {a, b, c} ∧
    {a, b, c} ∈ F.clauses ∧ {a, d, e} ∈ F.clauses ∧
    {b, f, g} ∈ F.clauses ∧ {c, h, i} ∈ F.clauses

/-- Characterization of `ContainsRefE`. -/
theorem containsRefE_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.ContainsRefE ↔
      ∃ a b c d e f g h i : α,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ e ∧ f ≠ g ∧ h ≠ i ∧
        Disjoint ({d, e, f, g, h, i} : Finset α) {a, b, c} ∧
        {a, b, c} ∈ F.clauses ∧ {a, d, e} ∈ F.clauses ∧
        {b, f, g} ∈ F.clauses ∧ {c, h, i} ∈ F.clauses := by rfl

/-- Path configuration of length `l` of 2-clauses (`UpperBounds/upper-bound-head.tex:21-24`). -/
def ContainsPath [DecidableEq α] (F : MonotoneCNF α) (l : ℕ) : Prop :=
  ∃ v : Fin (l + 1) → α, Function.Injective v ∧
    ∀ i : Fin l, {v i.castSucc, v i.succ} ∈ F.clauses

/-- Characterization of `ContainsPath`. -/
theorem containsPath_iff [DecidableEq α] {F : MonotoneCNF α} {l : ℕ} :
    F.ContainsPath l ↔
      ∃ v : Fin (l + 1) → α, Function.Injective v ∧
        ∀ i : Fin l, {v i.castSucc, v i.succ} ∈ F.clauses := by rfl

/-- Cycle configuration of length `l ≥ 3` of 2-clauses
(`UpperBounds/upper-bound-head.tex:26-29`). -/
def ContainsCycle [DecidableEq α] (F : MonotoneCNF α) (l : ℕ) : Prop :=
  ∃ hl : 3 ≤ l, ∃ v : Fin l → α, Function.Injective v ∧
    ∀ i : Fin l, {v i, v ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩} ∈ F.clauses

/-- Characterization of `ContainsCycle`. -/
theorem containsCycle_iff [DecidableEq α] {F : MonotoneCNF α} {l : ℕ} :
    F.ContainsCycle l ↔
      ∃ hl : 3 ≤ l, ∃ v : Fin l → α, Function.Injective v ∧
        ∀ i : Fin l, {v i, v ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩} ∈ F.clauses := by rfl

end MonotoneCNF

/-! ### Bridge to `Cslib.Logic.PL.CNF`, `Cslib.threshold`, and `Σ_3^k` Circuits -/

open Cslib Cslib.Logic.PL

/-- A propositional CNF `φ : CNF (Fin n)` is monotone if every literal has positive polarity
(`true`). -/
def IsMonotoneCNF {n : ℕ} (φ : CNF (Fin n)) : Prop :=
  ∀ c ∈ φ, ∀ l ∈ c, l.2 = true

/-- A propositional CNF `φ : CNF (Fin n)` is a `k`-CNF if every clause has at most `k` literals. -/
def IsKCNFList {n : ℕ} (k : ℕ) (φ : CNF (Fin n)) : Prop :=
  ∀ c ∈ φ, c.length ≤ k

/-- Convert a propositional `CNF (Fin n)` into a `MonotoneCNF (Fin n)` on `Finset.univ`. -/
def cnfToMonotoneCNF {n : ℕ} (φ : CNF (Fin n)) : MonotoneCNF (Fin n) where
  vars := Finset.univ
  clauses := (φ.map fun c ↦ (c.map Prod.fst).toFinset).toFinset
  clauses_subset := fun _ _ ↦ subset_univ _

/-- Convert a `MonotoneCNF (Fin n)` into a monotone propositional `CNF (Fin n)`. -/
noncomputable def monotoneCNFToCNF {n : ℕ} (F : MonotoneCNF (Fin n)) : CNF (Fin n) :=
  F.clauses.toList.map fun C ↦ C.toList.map fun v ↦ (v, true)

/-- Support set `{i | x i = true}` of a `BitString n`. -/
def bitStringSupport {n : ℕ} (x : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = true

/-- Indicator `BitString n` of a finset `T : Finset (Fin n)`. -/
def finsetToBitString {n : ℕ} (T : Finset (Fin n)) : BitString n :=
  fun i ↦ decide (i ∈ T)

/-- Cardinality of `bitStringSupport x` equals `BitString.weight x`. -/
@[simp]
theorem card_bitStringSupport {n : ℕ} (x : BitString n) :
    (bitStringSupport x).card = BitString.weight x := by
  simp [bitStringSupport, BitString.weight]

/-- Weight of `finsetToBitString T` equals `T.card`. -/
@[simp]
theorem weight_finsetToBitString {n : ℕ} (T : Finset (Fin n)) :
    BitString.weight (finsetToBitString T) = T.card := by
  simp [BitString.weight, finsetToBitString]

/-- `bitStringSupport` and `finsetToBitString` are mutual inverses. -/
@[simp]
theorem bitStringSupport_finsetToBitString {n : ℕ} (T : Finset (Fin n)) :
    bitStringSupport (finsetToBitString T) = T := by
  ext i; simp [bitStringSupport, finsetToBitString]

/-- `finsetToBitString` and `bitStringSupport` are mutual inverses. -/
@[simp]
theorem finsetToBitString_bitStringSupport {n : ℕ} (x : BitString n) :
    finsetToBitString (bitStringSupport x) = x := by
  funext i; simp [bitStringSupport, finsetToBitString]

/-- A monotone `CNF (Fin n)` accepts `x` iff `bitStringSupport x` is a transversal of
`cnfToMonotoneCNF φ`. -/
theorem eval_eq_true_iff_isTransversal {n : ℕ} {φ : CNF (Fin n)} (hmono : IsMonotoneCNF φ)
    (x : BitString n) :
    φ.eval x = true ↔ (cnfToMonotoneCNF φ).IsTransversal (bitStringSupport x) := by
  rw [CNF.eval_eq_true_iff, MonotoneCNF.isTransversal_iff]
  constructor
  · intro heval
    refine ⟨subset_univ _, fun C hC ↦ ?_⟩
    simp only [cnfToMonotoneCNF, List.mem_toFinset, List.mem_map] at hC
    obtain ⟨c, hc, rfl⟩ := hC
    obtain ⟨l, hl, hxl⟩ := (Clause.eval_eq_true_iff x c).mp (heval c hc)
    have hpol := hmono c hc l hl
    refine ⟨l.1, mem_filter.mpr ⟨mem_univ _, hxl.trans hpol⟩,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩
  · rintro ⟨-, hhit⟩ c hc
    rw [Clause.eval_eq_true_iff]
    have hmem : (c.map Prod.fst).toFinset ∈ (cnfToMonotoneCNF φ).clauses :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
    obtain ⟨v, hvx, hvc⟩ := hhit _ hmem
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hvc)
    exact ⟨l, hl, (mem_filter.mp hvx).2.trans (hmono c hc l hl).symm⟩

/-- `cnfToMonotoneCNF` preserves `IsKCNF`. -/
theorem cnfToMonotoneCNF_isKCNF {n k : ℕ} {φ : CNF (Fin n)} (hk : IsKCNFList k φ) :
    (cnfToMonotoneCNF φ).IsKCNF k := by
  intro C hC
  simp only [cnfToMonotoneCNF, List.mem_toFinset, List.mem_map] at hC
  obtain ⟨c, hc, rfl⟩ := hC
  exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans (hk c hc))

/-- `monotoneCNFToCNF F` is always monotone. -/
theorem monotoneCNFToCNF_isMonotone {n : ℕ} (F : MonotoneCNF (Fin n)) :
    IsMonotoneCNF (monotoneCNFToCNF F) := by
  intro c hc l hl
  simp only [monotoneCNFToCNF, List.mem_map] at hc
  obtain ⟨C, -, rfl⟩ := hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
  rfl

/-- `monotoneCNFToCNF` preserves clause width `k`. -/
theorem monotoneCNFToCNF_isKCNFList {n k : ℕ} {F : MonotoneCNF (Fin n)} (hk : F.IsKCNF k) :
    IsKCNFList k (monotoneCNFToCNF F) := by
  intro c hc
  simp only [monotoneCNFToCNF, List.mem_map, Finset.mem_toList] at hc
  obtain ⟨C, hC, rfl⟩ := hc
  rw [List.length_map, Finset.length_toList]
  exact hk C hC

/-- `monotoneCNFToCNF F` accepts `x` iff `bitStringSupport x` is a transversal of `F`
(assuming `F.vars = Finset.univ`). -/
theorem eval_monotoneCNFToCNF_eq_true_iff {n : ℕ} {F : MonotoneCNF (Fin n)}
    (hvars : F.vars = Finset.univ) (x : BitString n) :
    (monotoneCNFToCNF F).eval x = true ↔ F.IsTransversal (bitStringSupport x) := by
  rw [CNF.eval_eq_true_iff, MonotoneCNF.isTransversal_iff, hvars]
  constructor
  · intro heval
    refine ⟨subset_univ _, fun C hC ↦ ?_⟩
    have hc : C.toList.map (fun v ↦ (v, true)) ∈ monotoneCNFToCNF F :=
      List.mem_map.mpr ⟨C, Finset.mem_toList.mpr hC, rfl⟩
    obtain ⟨l, hl, hxl⟩ := (Clause.eval_eq_true_iff x _).mp (heval _ hc)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hxl⟩, Finset.mem_toList.mp hv⟩
  · rintro ⟨-, hhit⟩ c hc
    simp only [monotoneCNFToCNF, List.mem_map, Finset.mem_toList] at hc
    obtain ⟨C, hC, rfl⟩ := hc
    obtain ⟨v, hvx, hvC⟩ := hhit C hC
    rw [Clause.eval_eq_true_iff]
    exact ⟨(v, true), List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hvC, rfl⟩,
      (mem_filter.mp hvx).2⟩

/-- A `Σ_3^k` circuit (top OR of `k`-CNFs `Fs : List (CNF (Fin n))`) computes
`f : BooleanFunction n` (`Introduction/circuits.tex:3-4`). -/
def Sigma3Computes {n : ℕ} (Fs : List (CNF (Fin n))) (f : BooleanFunction n) : Prop :=
  ∀ x : BitString n, (Fs.any fun φ ↦ φ.eval x) = f x

/-- A monotone `Σ_3^k` circuit with bottom fan-in at most `k`. -/
def IsMonotoneSigma3 {n : ℕ} (k : ℕ) (Fs : List (CNF (Fin n))) : Prop :=
  ∀ φ ∈ Fs, IsMonotoneCNF φ ∧ IsKCNFList k φ

/-- A general `Σ_3^k` circuit with bottom fan-in at most `k`. -/
def IsSigma3 {n : ℕ} (k : ℕ) (Fs : List (CNF (Fin n))) : Prop :=
  ∀ φ ∈ Fs, IsKCNFList k φ

/-- Characterization of `IsMonotoneCNF`. -/
theorem isMonotoneCNF_iff {n : ℕ} {φ : CNF (Fin n)} :
    IsMonotoneCNF φ ↔ ∀ c ∈ φ, ∀ l ∈ c, l.2 = true :=
  Iff.rfl

/-- Characterization of `IsKCNFList`. -/
theorem isKCNFList_iff {n k : ℕ} {φ : CNF (Fin n)} :
    IsKCNFList k φ ↔ ∀ c ∈ φ, c.length ≤ k :=
  Iff.rfl

/-- Characterization of `Sigma3Computes`. -/
theorem sigma3Computes_iff {n : ℕ} {Fs : List (CNF (Fin n))} {f : BooleanFunction n} :
    Sigma3Computes Fs f ↔ ∀ x : BitString n, (Fs.any fun φ ↦ φ.eval x) = f x :=
  Iff.rfl

/-- Characterization of `IsMonotoneSigma3`. -/
theorem isMonotoneSigma3_iff {n k : ℕ} {Fs : List (CNF (Fin n))} :
    IsMonotoneSigma3 k Fs ↔ ∀ φ ∈ Fs, IsMonotoneCNF φ ∧ IsKCNFList k φ :=
  Iff.rfl

/-- Characterization of `IsSigma3`. -/
theorem isSigma3_iff {n k : ℕ} {Fs : List (CNF (Fin n))} :
    IsSigma3 k Fs ↔ ∀ φ ∈ Fs, IsKCNFList k φ :=
  Iff.rfl

end Papers.arxiv_2601_04072
