module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "Criteria for existence
   of semigroup homomorphisms and projective rank functions", arXiv:2603.20628,
   https://arxiv.org/abs/2603.20628. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Separability.ZeroExtension
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2603_20628.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

/-!
# Criteria for Existence of Semigroup Homomorphisms

Formalization of the main theorem, its finite-system variant, and the repaired two-equation
reduction for George M. Bergman, *Criteria for existence of semigroup homomorphisms and projective
rank functions* (`arXiv:2603.20628`).

## Main declarations

- `Papers.«arxiv-2603.20628».IsSingleRelationRealizable`: single-relation realizability condition
  for a pair of semigroup homomorphisms `f : P →ₙ* S` and `g : P →ₙ* T` relative to `X ⊆ S`.
- `Papers.«arxiv-2603.20628».IsFiniteSystemRealizable`: finite-system realizability condition.
- `Papers.«arxiv-2603.20628».semigroupRelations`, `Papers.«arxiv-2603.20628».SolvesRelation`:
  the family `Σ` of word equations over `X` induced by `f` and solutions in `T^X`.
- `Papers.«arxiv-2603.20628».exists_mulHom_of_solves_all`: extension of a global solution
  `η : X → T` of `Σ` to a semigroup homomorphism `h : S →ₙ* T` satisfying `h.comp f = g`.
- `Papers.«arxiv-2603.20628».exists_solution_all_of_finite`: Tychonoff compactness passage from
  finite-subsystem solutions to a global solution of `Σ`.
- `Papers.«arxiv-2603.20628».exists_mulHom_comp_eq_iff_finite_realizable`: finite-system
  criterion under divisor finiteness on `Set.range g` without power cancellativity.
- `Papers.«arxiv-2603.20628».exists_combined_relation_same_solutions`: repaired two-equation
  reduction combining `(p, u)` and `(p', u')` via `(p^d * p'^e, u^d * u'^e)`.
- `Papers.«arxiv-2603.20628».exists_mulHom_comp_eq_iff`: main single-relation criterion for the
  existence of `h : S →ₙ* T` with `h.comp f = g` under standard Lean axioms.
- `Papers.«arxiv-2603.20628».counterexample_single_power_combination`: genuine counterexample on
  `FreeCommSemigroup Bool` and `Multiplicative ℕ+` refuting the single-exponent combination
  `g(p^d * p') = u^d * u'` for all `d ≥ 0` while satisfying all standing hypotheses.

## Source correspondence

- `smgp_map.tex` (`arXiv:2603.20628`):
  - `\label{d.realization}`: `IsSingleRelationRealizable`.
  - `\label{d.fpi=wi}`: `IsFiniteSystemRealizable`.
  - `\label{d.Sigma}`: `semigroupRelations`, `SolvesRelation`.
  - `\label{d.eta}`–`\label{d.iff}`: `exists_mulHom_of_solves_all`.
  - `\label{d.u_x}`–`\label{d.in_prod_T_i}`: `exists_solution_all_of_finite`.
  - `\label{C.varThm}`: `exists_mulHom_comp_eq_iff_finite_realizable`.
  - `\label{T.main}`: `exists_mulHom_comp_eq_iff`.

## Formalization notes

In `smgp_map.tex` (`arXiv:2603.20628`, lines 277–339,
`\label{d.uu'}`–`\label{d.u^du'}`), the intermediate step claims that for any two equations
`g(p) = u` and `g(p') = u'` in `Σ`, there exists `d ≥ 0` such that `g(p^d * p') = u^d * u'` has
the same solution set in `T^X`. This intermediate claim is false under the theorem's standing
hypotheses (`counterexample_single_power_combination`). Replacing `u^d * u'` by `u^d * u'^e` with
`6 ≤ d ≤ e ≤ 2 * d` (`exists_combined_relation_same_solutions`) repairs the reduction so the main
theorem (`exists_mulHom_comp_eq_iff`) holds unconditionally as stated; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_20628

/-! ### 1. Realizability Predicates and the Equation System -/

section Realizability

/-- Single-relation realizability: every relation `w(x₁, …, xₙ) = f(p)` in `S` with letters in
`X` admits a specialization `t₁, …, tₙ ∈ T` satisfying `w(t₁, …, tₙ) = g(p)`. -/
def IsSingleRelationRealizable {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S) : Prop :=
  ∀ (p : P) (n : ℕ) (w : FreeSemigroup (Fin n)) (x : Fin n → X),
    FreeSemigroup.lift (fun i ↦ (x i : S)) w = f p →
      ∃ t : Fin n → T, FreeSemigroup.lift t w = g p

/-- Definitional equality for `IsSingleRelationRealizable`. -/
lemma isSingleRelationRealizable_def {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S) :
    IsSingleRelationRealizable f g X =
      ∀ (p : P) (n : ℕ) (w : FreeSemigroup (Fin n)) (x : Fin n → X),
        FreeSemigroup.lift (fun i ↦ (x i : S)) w = f p →
          ∃ t : Fin n → T, FreeSemigroup.lift t w = g p := by
  unfold IsSingleRelationRealizable; rfl

/-- Characterization of `IsSingleRelationRealizable`. -/
lemma isSingleRelationRealizable_iff {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    {f : P →ₙ* S} {g : P →ₙ* T} {X : Set S} :
    IsSingleRelationRealizable f g X ↔
      ∀ (p : P) (n : ℕ) (w : FreeSemigroup (Fin n)) (x : Fin n → X),
        FreeSemigroup.lift (fun i ↦ (x i : S)) w = f p →
          ∃ t : Fin n → T, FreeSemigroup.lift t w = g p := by
  unfold IsSingleRelationRealizable; rfl

/-- Finite-system realizability: every finite family of relations `wᵢ(x₁, …, xₙ) = f(pᵢ)` in `S`
with letters in `X` admits a simultaneous specialization `t₁, …, tₙ ∈ T` satisfying
`wᵢ(t₁, …, tₙ) = g(pᵢ)` for all `i`. -/
def IsFiniteSystemRealizable {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S) : Prop :=
  ∀ (k n : ℕ) (p : Fin k → P) (w : Fin k → FreeSemigroup (Fin n)) (x : Fin n → X),
    (∀ i, FreeSemigroup.lift (fun j ↦ (x j : S)) (w i) = f (p i)) →
      ∃ t : Fin n → T, ∀ i, FreeSemigroup.lift t (w i) = g (p i)

/-- Definitional equality for `IsFiniteSystemRealizable`. -/
lemma isFiniteSystemRealizable_def {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S) :
    IsFiniteSystemRealizable f g X =
      ∀ (k n : ℕ) (p : Fin k → P) (w : Fin k → FreeSemigroup (Fin n)) (x : Fin n → X),
        (∀ i, FreeSemigroup.lift (fun j ↦ (x j : S)) (w i) = f (p i)) →
          ∃ t : Fin n → T, ∀ i, FreeSemigroup.lift t (w i) = g (p i) := by
  unfold IsFiniteSystemRealizable; rfl

/-- Characterization of `IsFiniteSystemRealizable`. -/
lemma isFiniteSystemRealizable_iff {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    {f : P →ₙ* S} {g : P →ₙ* T} {X : Set S} :
    IsFiniteSystemRealizable f g X ↔
      ∀ (k n : ℕ) (p : Fin k → P) (w : Fin k → FreeSemigroup (Fin n)) (x : Fin n → X),
        (∀ i, FreeSemigroup.lift (fun j ↦ (x j : S)) (w i) = f (p i)) →
          ∃ t : Fin n → T, ∀ i, FreeSemigroup.lift t (w i) = g (p i) := by
  unfold IsFiniteSystemRealizable; rfl

/-- The family of relations `(p, w) ∈ P × FreeSemigroup X` whose evaluation in `S` equals `f p`. -/
def semigroupRelations {P S : Type*} [Semigroup P] [Semigroup S]
    (f : P →ₙ* S) (X : Set S) : Set (P × FreeSemigroup X) :=
  {pw | FreeSemigroup.lift Subtype.val pw.2 = f pw.1}

/-- Definitional equality for `semigroupRelations`. -/
lemma semigroupRelations_def {P S : Type*} [Semigroup P] [Semigroup S]
    (f : P →ₙ* S) (X : Set S) :
    semigroupRelations f X = {pw | FreeSemigroup.lift Subtype.val pw.2 = f pw.1} := by
  unfold semigroupRelations; rfl

/-- Membership characterization for `semigroupRelations`. -/
@[simp]
lemma mem_semigroupRelations_iff {P S : Type*} [Semigroup P] [Semigroup S]
    {f : P →ₙ* S} {X : Set S} {pw : P × FreeSemigroup X} :
    pw ∈ semigroupRelations f X ↔ FreeSemigroup.lift Subtype.val pw.2 = f pw.1 := by
  unfold semigroupRelations; rfl

/-- Predicate that an assignment `η : α → T` satisfies the word equation `(p, w)` with target
`g p`. -/
def SolvesRelation {P α T : Type*} [Semigroup P] [Semigroup T]
    (g : P →ₙ* T) (η : α → T) (pw : P × FreeSemigroup α) : Prop :=
  FreeSemigroup.lift η pw.2 = g pw.1

/-- Definitional equality for `SolvesRelation`. -/
lemma solvesRelation_def {P α T : Type*} [Semigroup P] [Semigroup T]
    (g : P →ₙ* T) (η : α → T) (pw : P × FreeSemigroup α) :
    SolvesRelation g η pw = (FreeSemigroup.lift η pw.2 = g pw.1) := by
  unfold SolvesRelation; rfl

/-- Characterization of `SolvesRelation`. -/
@[simp]
lemma solvesRelation_iff {P α T : Type*} [Semigroup P] [Semigroup T]
    {g : P →ₙ* T} {η : α → T} {pw : P × FreeSemigroup α} :
    SolvesRelation g η pw ↔ FreeSemigroup.lift η pw.2 = g pw.1 := by
  unfold SolvesRelation; rfl

private lemma freeSemigroup_lift_map {α β M : Type*} [Semigroup M] (φ : α → β) (f : β → M)
    (w : FreeSemigroup α) :
    FreeSemigroup.lift f (FreeSemigroup.map φ w) = FreeSemigroup.lift (f ∘ φ) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp
  | ih2 a v _ ih => simp [map_mul, ih]

private lemma freeSemigroup_lift_comp_hom {α M N : Type*} [Semigroup M] [Semigroup N]
    (h : M →ₙ* N) (f : α → M) (w : FreeSemigroup α) :
    FreeSemigroup.lift (h ∘ f) w = h (FreeSemigroup.lift f w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp
  | ih2 a v _ ih => simp [map_mul, ih]

private lemma exists_freeSemigroup_subtype {α : Type*} (u : FreeSemigroup α)
    {s : Set α} (hs : ∀ a ∈ wordLetters u, a ∈ s) :
    ∃ u₀ : FreeSemigroup s, FreeSemigroup.map Subtype.val u₀ = u := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 a =>
    exact ⟨FreeSemigroup.of ⟨a, hs a (by simp)⟩, by simp⟩
  | ih2 a v _ ih =>
    obtain ⟨v₀, hv₀⟩ := ih (fun b hb ↦ hs b (by simp [hb]))
    refine ⟨FreeSemigroup.of ⟨a, hs a (by simp)⟩ * v₀, ?_⟩
    simp [map_mul, hv₀]

/-- Equivalence between single-relation realizability and individual solvability of every member of
`semigroupRelations f X` in `T^X`. -/
lemma isSingleRelationRealizable_iff_forall_semigroupRelations
    {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S) :
    IsSingleRelationRealizable f g X ↔
      ∀ pw ∈ semigroupRelations f X, ∃ η : X → T, SolvesRelation g η pw := by
  classical
  rw [isSingleRelationRealizable_iff]
  constructor
  · intro hreal pw hpw
    rw [mem_semigroupRelations_iff] at hpw
    let S_u : Finset X := (wordLetters pw.2).toFinset
    have hmem : ∀ a ∈ wordLetters pw.2, a ∈ (S_u : Set X) :=
      fun a ha ↦ Finset.mem_coe.mpr (List.mem_toFinset.mpr ha)
    obtain ⟨u₀, hu₀⟩ := exists_freeSemigroup_subtype pw.2 hmem
    let e : ↥(S_u : Set X) ≃ Fin S_u.card := S_u.equivFin
    let w : FreeSemigroup (Fin S_u.card) := FreeSemigroup.map e u₀
    let x : Fin S_u.card → X := fun i ↦ (e.symm i).1
    have hw : FreeSemigroup.lift (fun i ↦ (x i : S)) w = f pw.1 := by
      calc FreeSemigroup.lift (fun i ↦ (x i : S)) (FreeSemigroup.map e u₀)
          = FreeSemigroup.lift (fun y : ↥(S_u : Set X) ↦ (x (e y) : S)) u₀ :=
            freeSemigroup_lift_map e _ u₀
        _ = FreeSemigroup.lift (Subtype.val ∘ (Subtype.val : ↥(S_u : Set X) → X)) u₀ := by
            congr 1; ext y; simp [x]
        _ = FreeSemigroup.lift Subtype.val (FreeSemigroup.map Subtype.val u₀) :=
            (freeSemigroup_lift_map Subtype.val Subtype.val u₀).symm
        _ = f pw.1 := by rw [hu₀, hpw]
    obtain ⟨t, ht⟩ := hreal pw.1 S_u.card w x hw
    refine ⟨fun z ↦ if hz : z ∈ (S_u : Set X) then t (e ⟨z, hz⟩) else g pw.1, ?_⟩
    rw [solvesRelation_iff, ← hu₀, freeSemigroup_lift_map]
    have heq : (fun y : ↥(S_u : Set X) ↦
        if hz : y.1 ∈ (S_u : Set X) then t (e ⟨y.1, hz⟩) else g pw.1) = t ∘ e := by
      ext y
      simp [y.2]
    change FreeSemigroup.lift (fun y : ↥(S_u : Set X) ↦
      if hz : y.1 ∈ (S_u : Set X) then t (e ⟨y.1, hz⟩) else g pw.1) u₀ = g pw.1
    rw [heq, ← freeSemigroup_lift_map]
    exact ht
  · intro hrel_all p n w x hw
    let u : FreeSemigroup X := FreeSemigroup.map x w
    have hu : (p, u) ∈ semigroupRelations f X := by
      rw [mem_semigroupRelations_iff, freeSemigroup_lift_map]
      exact hw
    obtain ⟨η, hη⟩ := hrel_all (p, u) hu
    refine ⟨η ∘ x, ?_⟩
    rw [← freeSemigroup_lift_map]
    exact solvesRelation_iff.mp hη

/-- Equivalence between finite-system realizability and solvability of every nonempty finite subset
of `semigroupRelations f X` in `T^X` (together with nonemptiness of `T` when `X` is nonempty). -/
lemma isFiniteSystemRealizable_iff_forall_finset
    {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S) :
    IsFiniteSystemRealizable f g X ↔
      (X.Nonempty → Nonempty T) ∧
        ∀ F : Finset (P × FreeSemigroup X), F.Nonempty →
          (↑F : Set (P × FreeSemigroup X)) ⊆ semigroupRelations f X →
          ∃ η : X → T, ∀ pw ∈ F, SolvesRelation g η pw := by
  classical
  rw [isFiniteSystemRealizable_iff]
  constructor
  · intro hfin_real
    refine ⟨?_, ?_⟩
    · rintro ⟨x₀, hx₀⟩
      obtain ⟨t, _⟩ := hfin_real 0 1 Fin.elim0 Fin.elim0 (fun _ ↦ ⟨x₀, hx₀⟩)
        (fun i ↦ Fin.elim0 i)
      exact ⟨t 0⟩
    · intro F hFne hFsub
      obtain ⟨pw₀, hpw₀⟩ := hFne
      let ef : ↥(F : Set (P × FreeSemigroup X)) ≃ Fin F.card := F.equivFin
      let S_F : Finset X := F.biUnion (fun pw ↦ (wordLetters pw.2).toFinset)
      let ex : ↥(S_F : Set X) ≃ Fin S_F.card := S_F.equivFin
      have hmem : ∀ i : Fin F.card, ∀ a ∈ wordLetters (ef.symm i).1.2, a ∈ (S_F : Set X) := by
        intro i a ha
        exact Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨(ef.symm i).1, (ef.symm i).2, List.mem_toFinset.mpr ha⟩)
      choose u₀ hu₀ using fun i ↦ exists_freeSemigroup_subtype (ef.symm i).1.2 (hmem i)
      let p : Fin F.card → P := fun i ↦ (ef.symm i).1.1
      let w : Fin F.card → FreeSemigroup (Fin S_F.card) := fun i ↦ FreeSemigroup.map ex (u₀ i)
      let x : Fin S_F.card → X := fun j ↦ (ex.symm j).1
      have hw : ∀ i, FreeSemigroup.lift (fun j ↦ (x j : S)) (w i) = f (p i) := by
        intro i
        have hrel : (ef.symm i).1 ∈ semigroupRelations f X := hFsub (ef.symm i).2
        rw [mem_semigroupRelations_iff] at hrel
        calc FreeSemigroup.lift (fun j ↦ (x j : S)) (FreeSemigroup.map ex (u₀ i))
            = FreeSemigroup.lift (fun y : ↥(S_F : Set X) ↦ (x (ex y) : S)) (u₀ i) :=
              freeSemigroup_lift_map ex _ (u₀ i)
          _ = FreeSemigroup.lift (Subtype.val ∘ (Subtype.val : ↥(S_F : Set X) → X)) (u₀ i) := by
              congr 1; ext y; simp [x]
          _ = FreeSemigroup.lift Subtype.val (FreeSemigroup.map Subtype.val (u₀ i)) :=
              (freeSemigroup_lift_map Subtype.val Subtype.val (u₀ i)).symm
          _ = f (p i) := by rw [hu₀ i, hrel]
      obtain ⟨t, ht⟩ := hfin_real F.card S_F.card p w x hw
      refine ⟨fun z ↦ if hz : z ∈ (S_F : Set X) then t (ex ⟨z, hz⟩) else g pw₀.1, ?_⟩
      intro pw hpw
      let i : Fin F.card := ef ⟨pw, hpw⟩
      have hpw_eq : (ef.symm i).1 = pw := by simp [i]
      rw [solvesRelation_iff, ← hpw_eq, ← hu₀ i, freeSemigroup_lift_map]
      have heq : (fun y : ↥(S_F : Set X) ↦
          if hz : y.1 ∈ (S_F : Set X) then t (ex ⟨y.1, hz⟩) else g pw₀.1) = t ∘ ex := by
        ext y
        simp [y.2]
      change FreeSemigroup.lift (fun y : ↥(S_F : Set X) ↦
        if hz : y.1 ∈ (S_F : Set X) then t (ex ⟨y.1, hz⟩) else g pw₀.1) (u₀ i) = g (p i)
      rw [heq, ← freeSemigroup_lift_map]
      exact ht i
  · rintro ⟨hTne, hrel_fin⟩ k n p w x hw
    cases k with
    | zero =>
      cases n with
      | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
      | succ m =>
        obtain ⟨t₀⟩ := hTne ⟨(x 0).1, (x 0).2⟩
        exact ⟨fun _ ↦ t₀, fun i ↦ Fin.elim0 i⟩
    | succ m =>
      let F : Finset (P × FreeSemigroup X) :=
        Finset.univ.image (fun i : Fin (m + 1) ↦ (p i, FreeSemigroup.map x (w i)))
      have hFne : F.Nonempty :=
        ⟨(p 0, FreeSemigroup.map x (w 0)), Finset.mem_image_of_mem _ (by simp)⟩
      have hFsub : (↑F : Set (P × FreeSemigroup X)) ⊆ semigroupRelations f X := by
        intro pw hpw
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hpw) with ⟨i, _, rfl⟩
        rw [mem_semigroupRelations_iff, freeSemigroup_lift_map]
        exact hw i
      obtain ⟨η, hη⟩ := hrel_fin F hFne hFsub
      refine ⟨η ∘ x, fun i ↦ ?_⟩
      rw [← freeSemigroup_lift_map]
      exact solvesRelation_iff.mp (hη (p i, FreeSemigroup.map x (w i))
        (Finset.mem_image_of_mem _ (by simp)))

end Realizability

/-! ### 2. Extension of a Global Solution to a Semigroup Homomorphism -/

section Extension

/-- If `X` generates `S`, every element of `S` divides some element of `Set.range f`, `T` is left
and right cancellative, and `η : X → T` solves every relation in `semigroupRelations f X`, then `η`
extends to a semigroup homomorphism `h : S →ₙ* T` satisfying `h.comp f = g`. -/
lemma exists_mulHom_of_solves_all
    {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S)
    (hX : Subsemigroup.closure X = ⊤)
    (hdiv : ∀ s : S, ∃ p : P, IsSemigroupDivisor s (f p))
    [IsCancelMul T]
    (η : X → T)
    (hη : ∀ pw ∈ semigroupRelations f X, SolvesRelation g η pw) :
    ∃ h : S →ₙ* T, h.comp f = g ∧ ∀ x : X, h x = η x := by
  have hsurj := freeSemigroup_lift_surjective_of_closure_eq_top hX
  have hw_eq : ∀ w₁ w₂ : FreeSemigroup X,
      FreeSemigroup.lift Subtype.val w₁ = FreeSemigroup.lift Subtype.val w₂ →
      FreeSemigroup.lift η w₁ = FreeSemigroup.lift η w₂ := by
    intro w₁ w₂ hw₁₂
    let s : S := FreeSemigroup.lift Subtype.val w₁
    obtain ⟨p, hp⟩ := hdiv s
    rcases isSemigroupDivisor_iff.mp hp with ⟨a, b, hab⟩
    cases a with
    | one =>
      cases b with
      | one =>
        simp only [one_mul, mul_one, WithOne.coe_inj] at hab
        have h₁ : (p, w₁) ∈ semigroupRelations f X :=
          mem_semigroupRelations_iff.mpr hab.symm
        have h₂ : (p, w₂) ∈ semigroupRelations f X :=
          mem_semigroupRelations_iff.mpr (hw₁₂.symm.trans hab.symm)
        exact (solvesRelation_iff.mp (hη _ h₁)).trans (solvesRelation_iff.mp (hη _ h₂)).symm
      | coe b' =>
        simp only [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hab
        obtain ⟨v, hv⟩ := hsurj b'
        have h₁ : (p, w₁ * v) ∈ semigroupRelations f X := by
          rw [mem_semigroupRelations_iff, map_mul, hv]
          exact hab.symm
        have h₂ : (p, w₂ * v) ∈ semigroupRelations f X := by
          rw [mem_semigroupRelations_iff, map_mul, ← hw₁₂, hv]
          exact hab.symm
        have heq := (solvesRelation_iff.mp (hη _ h₁)).trans (solvesRelation_iff.mp (hη _ h₂)).symm
        simp only [map_mul] at heq
        exact mul_right_cancel heq
    | coe a' =>
      cases b with
      | one =>
        simp only [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hab
        obtain ⟨u, hu⟩ := hsurj a'
        have h₁ : (p, u * w₁) ∈ semigroupRelations f X := by
          rw [mem_semigroupRelations_iff, map_mul, hu]
          exact hab.symm
        have h₂ : (p, u * w₂) ∈ semigroupRelations f X := by
          rw [mem_semigroupRelations_iff, map_mul, hu, ← hw₁₂]
          exact hab.symm
        have heq := (solvesRelation_iff.mp (hη _ h₁)).trans (solvesRelation_iff.mp (hη _ h₂)).symm
        simp only [map_mul] at heq
        exact mul_left_cancel heq
      | coe b' =>
        simp only [← WithOne.coe_mul, WithOne.coe_inj] at hab
        obtain ⟨u, hu⟩ := hsurj a'
        obtain ⟨v, hv⟩ := hsurj b'
        have h₁ : (p, u * w₁ * v) ∈ semigroupRelations f X := by
          rw [mem_semigroupRelations_iff, map_mul, map_mul, hu, hv]
          exact hab.symm
        have h₂ : (p, u * w₂ * v) ∈ semigroupRelations f X := by
          rw [mem_semigroupRelations_iff, map_mul, map_mul, hu, ← hw₁₂, hv]
          exact hab.symm
        have heq := (solvesRelation_iff.mp (hη _ h₁)).trans (solvesRelation_iff.mp (hη _ h₂)).symm
        simp only [map_mul] at heq
        exact mul_left_cancel (mul_right_cancel heq)
  let hFun : S → T := fun s ↦ FreeSemigroup.lift η (hsurj s).choose
  have hFun_spec : ∀ (s : S) (w : FreeSemigroup X),
      FreeSemigroup.lift Subtype.val w = s → hFun s = FreeSemigroup.lift η w :=
    fun s w hw ↦ hw_eq _ w ((hsurj s).choose_spec.trans hw.symm)
  let h : S →ₙ* T :=
    { toFun := hFun
      map_mul' := fun s₁ s₂ ↦ by
        let w₁ := (hsurj s₁).choose
        let w₂ := (hsurj s₂).choose
        have hw : FreeSemigroup.lift Subtype.val (w₁ * w₂) = s₁ * s₂ := by
          rw [map_mul, (hsurj s₁).choose_spec, (hsurj s₂).choose_spec]
        rw [hFun_spec (s₁ * s₂) (w₁ * w₂) hw, map_mul] }
  refine ⟨h, ?_, ?_⟩
  · ext p
    let w := (hsurj (f p)).choose
    have hw : (p, w) ∈ semigroupRelations f X :=
      mem_semigroupRelations_iff.mpr (hsurj (f p)).choose_spec
    exact solvesRelation_iff.mp (hη (p, w) hw)
  · intro x
    exact hFun_spec x.1 (FreeSemigroup.of x) (by simp)

end Extension

/-! ### 3. Compactness Passage and the Finite-System Criterion -/

section Compactness

private lemma exists_relation_containing_letter {P S : Type*} [Semigroup P] [Semigroup S]
    (f : P →ₙ* S) {X : Set S} (hX : Subsemigroup.closure X = ⊤)
    (hdiv : ∀ s : S, ∃ p : P, IsSemigroupDivisor s (f p)) (x : X) :
    ∃ (p : P) (u : FreeSemigroup X),
      x ∈ wordLetters u ∧ FreeSemigroup.lift Subtype.val u = f p := by
  have hsurj := freeSemigroup_lift_surjective_of_closure_eq_top hX
  obtain ⟨p, hp⟩ := hdiv x.1
  rcases isSemigroupDivisor_iff.mp hp with ⟨a, b, hab⟩
  cases a with
  | one =>
    cases b with
    | one =>
      simp only [one_mul, mul_one, WithOne.coe_inj] at hab
      exact ⟨p, FreeSemigroup.of x, by simp, by simp [hab]⟩
    | coe b' =>
      simp only [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hab
      obtain ⟨v, hv⟩ := hsurj b'
      exact ⟨p, FreeSemigroup.of x * v, by simp, by simp [map_mul, hv, hab]⟩
  | coe a' =>
    cases b with
    | one =>
      simp only [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hab
      obtain ⟨u, hu⟩ := hsurj a'
      exact ⟨p, u * FreeSemigroup.of x, by simp, by simp [map_mul, hu, hab]⟩
    | coe b' =>
      simp only [← WithOne.coe_mul, WithOne.coe_inj] at hab
      obtain ⟨u, hu⟩ := hsurj a'
      obtain ⟨v, hv⟩ := hsurj b'
      refine ⟨p, u * FreeSemigroup.of x * v, by simp, ?_⟩
      simp [map_mul, hu, hv, hab]

/-- Tychonoff compactness passage: if every element of `Set.range g` has finitely many divisors in
`T` and every nonempty finite subset of `semigroupRelations f X` has a solution in `T^X`, then
there exists a single map `η : X → T` solving all of `semigroupRelations f X`. -/
lemma exists_solution_all_of_finite
    {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S)
    (hX : Subsemigroup.closure X = ⊤)
    (hdiv : ∀ s : S, ∃ p : P, IsSemigroupDivisor s (f p))
    (hfin : HasFiniteDivisorsOn T (Set.range g))
    (hF : ∀ F : Finset (P × FreeSemigroup X), F.Nonempty →
      (↑F : Set (P × FreeSemigroup X)) ⊆ semigroupRelations f X →
      ∃ η : X → T, ∀ pw ∈ F, SolvesRelation g η pw) :
    ∃ η : X → T, ∀ pw ∈ semigroupRelations f X, SolvesRelation g η pw := by
  classical
  by_cases hXne : X.Nonempty
  · choose p_x u_x hx_mem hu_lift using exists_relation_containing_letter f hX hdiv
    let T_x : X → Set T := fun x ↦ semigroupDivisors (g (p_x x))
    have hT_fin : ∀ x : X, (T_x x).Finite :=
      fun x ↦ hasFiniteDivisorsOn_iff.mp hfin (g (p_x x)) ⟨p_x x, rfl⟩
    let TF : ∀ x : X, Finset T := fun x ↦ (hT_fin x).toFinset
    let eT : ∀ x : X, ↥(TF x : Set T) ≃ Fin (TF x).card := fun x ↦ (TF x).equivFin
    let decode : ∀ x : X, Fin (TF x).card → T := fun x i ↦ ((eT x).symm i).1
    have hself_mem : ∀ x : X, g (p_x x) ∈ (TF x : Set T) :=
      fun x ↦ Finset.mem_coe.mpr ((hT_fin x).mem_toFinset.mpr (self_mem_semigroupDivisors _))
    let defaultIdx : ∀ x : X, Fin (TF x).card := fun x ↦ eT x ⟨g (p_x x), hself_mem x⟩
    let Z : semigroupRelations f X → Set (∀ x : X, Fin (TF x).card) :=
      fun pw ↦ {c | SolvesRelation g (fun x ↦ decode x (c x)) pw.1}
    have hZ_closed : ∀ pw : semigroupRelations f X, IsClosed (Z pw) := by
      intro pw
      let S_w : Finset X := (wordLetters pw.1.2).toFinset
      let proj : (∀ x : X, Fin (TF x).card) → (∀ y : S_w, Fin (TF y.1).card) :=
        fun c y ↦ c y.1
      have hproj_cont : Continuous proj := continuous_pi fun y ↦ continuous_apply y.1
      let U : Set (∀ y : S_w, Fin (TF y.1).card) :=
        {d | SolvesRelation g
          (fun x ↦ decode x (if hx : x ∈ S_w then d ⟨x, hx⟩ else defaultIdx x)) pw.1}
      have hU_closed : IsClosed U := isClosed_discrete U
      have hZ_eq : Z pw = proj ⁻¹' U := by
        ext c
        simp only [Z, U, Set.mem_ofPred, Set.mem_preimage, solvesRelation_iff]
        have hl := freeSemigroup_lift_eq_of_eq_on_wordLetters pw.1.2
          (f := fun x ↦ decode x (c x))
          (g := fun x ↦ decode x (if hx : x ∈ S_w then proj c ⟨x, hx⟩ else defaultIdx x))
          (fun x hx ↦ by
            have hxS : x ∈ S_w := List.mem_toFinset.mpr hx
            simp [proj, hxS])
        rw [hl]
      rw [hZ_eq]
      exact hU_closed.preimage hproj_cont
    have h_inter_ne : (⋂ pw : semigroupRelations f X, Z pw).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint (Set.univ : Set (∀ x : X, Fin (TF x).card))
          (⋂ pw : semigroupRelations f X, Z pw) := by
        simp [hempty]
      obtain ⟨F₀, hF₀_disj⟩ :=
        isCompact_univ.elim_finite_subfamily_closed Z hZ_closed hdisj
      by_cases hF₀ : F₀.Nonempty
      · let F_base : Finset (P × FreeSemigroup X) := F₀.image Subtype.val
        let S_vars : Finset X := F_base.biUnion (fun pw ↦ (wordLetters pw.2).toFinset)
        let F_all : Finset (P × FreeSemigroup X) :=
          F_base ∪ S_vars.image (fun x ↦ (p_x x, u_x x))
        have hF_all_ne : F_all.Nonempty := by
          obtain ⟨q, hq⟩ := hF₀
          exact ⟨q.1, Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hq)⟩
        have hF_all_sub : (↑F_all : Set (P × FreeSemigroup X)) ⊆ semigroupRelations f X := by
          intro pw hpw
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hpw) with h₁ | h₂
          · rcases Finset.mem_image.mp h₁ with ⟨q, _, rfl⟩
            exact q.2
          · rcases Finset.mem_image.mp h₂ with ⟨x, _, rfl⟩
            exact mem_semigroupRelations_iff.mpr (hu_lift x)
        obtain ⟨η₁, hη₁⟩ := hF F_all hF_all_ne hF_all_sub
        have hη₁_mem : ∀ x ∈ S_vars, η₁ x ∈ (TF x : Set T) := by
          intro x hx
          have hrel : SolvesRelation g η₁ (p_x x, u_x x) :=
            hη₁ (p_x x, u_x x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
          have hdiv_x : IsSemigroupDivisor (η₁ x) (g (p_x x)) := by
            rw [← solvesRelation_iff.mp hrel]
            exact isSemigroupDivisor_lift_of_mem_wordLetters η₁ (u_x x) (hx_mem x)
          exact Finset.mem_coe.mpr ((hT_fin x).mem_toFinset.mpr
            (mem_semigroupDivisors_iff.mpr hdiv_x))
        let c : ∀ x : X, Fin (TF x).card :=
          fun x ↦ if hx : x ∈ S_vars then eT x ⟨η₁ x, hη₁_mem x hx⟩ else defaultIdx x
        have hc_mem : c ∈ ⋂ pw ∈ F₀, Z pw := by
          rw [Set.mem_iInter₂]
          intro q hq
          rw [Set.mem_ofPred, solvesRelation_iff]
          have hq_base : q.1 ∈ F_base := Finset.mem_image_of_mem Subtype.val hq
          have heq_words : FreeSemigroup.lift (fun x ↦ decode x (c x)) q.1.2 =
              FreeSemigroup.lift η₁ q.1.2 := by
            apply freeSemigroup_lift_eq_of_eq_on_wordLetters
            intro x hx
            have hx_vars : x ∈ S_vars :=
              Finset.mem_biUnion.mpr ⟨q.1, hq_base, List.mem_toFinset.mpr hx⟩
            simp [c, hx_vars, decode]
          rw [heq_words]
          exact solvesRelation_iff.mp (hη₁ q.1 (Finset.mem_union_left _ hq_base))
        exact Set.disjoint_left.mp hF₀_disj (Set.mem_univ c) hc_mem
      · rw [Finset.not_nonempty_iff_eq_empty] at hF₀
        subst hF₀
        exact Set.disjoint_left.mp hF₀_disj (Set.mem_univ defaultIdx) (by simp)
    obtain ⟨c, hc⟩ := h_inter_ne
    refine ⟨fun x ↦ decode x (c x), fun pw hpw ↦ ?_⟩
    exact Set.mem_iInter.mp hc ⟨pw, hpw⟩
  · have hXeq : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hXne
    have hXempty : IsEmpty X := ⟨fun x ↦ by rw [hXeq] at x; exact x.2⟩
    refine ⟨isEmptyElim, fun pw _ ↦ ?_⟩
    exact isEmptyElim pw.2.head

/-- Finite-system criterion for extending semigroup homomorphisms: assuming `X` generates `S`,
every element of `S` divides some element of `Set.range f`, `T` is left and right cancellative,
and every element of `Set.range g` has finitely many divisors in `T`, a homomorphism `h : S →ₙ* T`
satisfying `h.comp f = g` exists if and only if every finite system of relations over `X` is
realizable in `T`. -/
theorem exists_mulHom_comp_eq_iff_finite_realizable
    {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S)
    (hX : Subsemigroup.closure X = ⊤)
    (hdiv : ∀ s : S, ∃ p : P, IsSemigroupDivisor s (f p))
    [IsCancelMul T]
    (hfin : HasFiniteDivisorsOn T (Set.range g)) :
    IsFiniteSystemRealizable f g X ↔ ∃ h : S →ₙ* T, h.comp f = g := by
  constructor
  · intro hreal
    obtain ⟨_, hF⟩ := (isFiniteSystemRealizable_iff_forall_finset f g X).mp hreal
    obtain ⟨η, hη⟩ := exists_solution_all_of_finite f g X hX hdiv hfin hF
    obtain ⟨h, hcomp, _⟩ := exists_mulHom_of_solves_all f g X hX hdiv η hη
    exact ⟨h, hcomp⟩
  · rintro ⟨h, hcomp⟩
    rw [isFiniteSystemRealizable_iff]
    intro k n p w x hw
    refine ⟨fun j ↦ h (x j), fun i ↦ ?_⟩
    calc FreeSemigroup.lift (fun j ↦ h (x j)) (w i)
        = h (FreeSemigroup.lift (fun j ↦ (x j : S)) (w i)) :=
          freeSemigroup_lift_comp_hom h (fun j ↦ (x j : S)) (w i)
      _ = h (f (p i)) := by rw [hw i]
      _ = g (p i) := by rw [← MulHom.comp_apply, hcomp]

end Compactness

/-! ### 4. Repaired Two-Equation Reduction and Main Theorem -/

section MainTheorem

private lemma semigroupPow_mem_powSet_one_to_four {S : Type*} [Semigroup S] (a : S)
    {m r : ℕ+} (hrm : (r : ℕ) ≤ (m : ℕ)) (hm4 : (m : ℕ) ≤ 4 * (r : ℕ)) :
    semigroupPow a m ∈
      semigroupPowSet {semigroupPow a 1, semigroupPow a 2, semigroupPow a 3, semigroupPow a 4}
        r := by
  induction r using PNat.recOn generalizing m with
  | one =>
    rw [semigroupPowSet_one]
    simp only [PNat.one_coe, mul_one] at hrm hm4
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
      cases m with
      | mk v hv =>
        have h : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
          change 1 ≤ v at hrm
          change v ≤ 4 at hm4
          omega
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hm_cases with rfl | rfl | rfl | rfl <;> simp
  | succ r ih =>
    rw [PNat.add_coe, PNat.one_coe] at hrm hm4
    let kv : ℕ := min 4 ((m : ℕ) - (r : ℕ))
    have hkv_pos : 0 < kv := by omega
    have hkv_le4 : kv ≤ 4 := Nat.min_le_left _ _
    let k : ℕ+ := ⟨kv, hkv_pos⟩
    let mv : ℕ := (m : ℕ) - kv
    have hmv_ge : (r : ℕ) ≤ mv := by omega
    have hmv_le : mv ≤ 4 * (r : ℕ) := by omega
    let m' : ℕ+ := ⟨mv, lt_of_lt_of_le r.pos hmv_ge⟩
    have hm_eq : m = m' + k := by
      apply PNat.eq
      rw [PNat.add_coe]
      change (m : ℕ) = mv + kv
      omega
    have hk_mem : semigroupPow a k ∈
        ({semigroupPow a 1, semigroupPow a 2, semigroupPow a 3, semigroupPow a 4} : Set S) := by
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
        have h : kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 := by omega
        rcases h with h1 | h2 | h3 | h4
        · exact Or.inl (PNat.eq h1)
        · exact Or.inr (Or.inl (PNat.eq h2))
        · exact Or.inr (Or.inr (Or.inl (PNat.eq h3)))
        · exact Or.inr (Or.inr (Or.inr (PNat.eq h4)))
      rcases hk_cases with h1 | h2 | h3 | h4
      · rw [h1]; simp
      · rw [h2]; simp
      · rw [h3]; simp
      · rw [h4]; simp
    rw [hm_eq, semigroupPow_add, mem_semigroupPowSet_succ_iff]
    exact ⟨semigroupPow a m', ih hmv_ge hmv_le, semigroupPow a k, hk_mem, rfl⟩

private def fourPowsSet {T : Type*} [Semigroup T] (x y : T) : Set T :=
  {semigroupPow x 1, semigroupPow x 2, semigroupPow x 3, semigroupPow x 4,
   semigroupPow y 1, semigroupPow y 2, semigroupPow y 3, semigroupPow y 4}

private lemma fourPowsSet_finite {T : Type*} [Semigroup T] (x y : T) :
    (fourPowsSet x y).Finite := by
  unfold fourPowsSet
  exact (((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert
    _).insert _

private lemma fourPowsSet_subset_range {P T : Type*} [Semigroup P] [Semigroup T]
    (g : P →ₙ* T) (p p' : P) :
    fourPowsSet (g p) (g p') ⊆ Set.range g := by
  intro t ht
  unfold fourPowsSet at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, map_semigroupPow g _ _⟩

private lemma prod_mem_powSet_fourPowsSet_left {T : Type*} [Semigroup T] (x y : T)
    {d e : ℕ+} (hd6 : 6 ≤ (d : ℕ)) (hde : (d : ℕ) ≤ (e : ℕ)) (hed : (e : ℕ) ≤ 2 * (d : ℕ)) :
    semigroupPow x d * semigroupPow y e ∈ semigroupPowSet (fourPowsSet x y) d := by
  let rv : ℕ := ((d : ℕ) + 3) / 4
  let sv : ℕ := (d : ℕ) - rv
  let r : ℕ+ := ⟨rv, by omega⟩
  let s : ℕ+ := ⟨sv, by omega⟩
  have hrs : r + s = d := by
    apply PNat.eq
    rw [PNat.add_coe]
    change rv + sv = (d : ℕ)
    omega
  have hx : semigroupPow x d ∈ semigroupPowSet (fourPowsSet x y) r := by
    refine semigroupPowSet_mono ?_ r
      (semigroupPow_mem_powSet_one_to_four x (r := r) (by simp [r]; omega) (by simp [r]; omega))
    intro t ht
    unfold fourPowsSet
    rcases ht with rfl | rfl | rfl | rfl <;> simp
  have hy : semigroupPow y e ∈ semigroupPowSet (fourPowsSet x y) s := by
    refine semigroupPowSet_mono ?_ s
      (semigroupPow_mem_powSet_one_to_four y (r := s) (by simp [s]; omega) (by simp [s]; omega))
    intro t ht
    unfold fourPowsSet
    rcases ht with rfl | rfl | rfl | rfl <;> simp
  have hmul := mul_mem_semigroupPowSet hx hy
  rwa [hrs] at hmul

private lemma prod_mem_powSet_fourPowsSet_right {T : Type*} [Semigroup T] (x y : T)
    {d e : ℕ+} (hd6 : 6 ≤ (d : ℕ)) (hde : (d : ℕ) ≤ (e : ℕ)) (hed : (e : ℕ) ≤ 2 * (d : ℕ)) :
    semigroupPow x d * semigroupPow y e ∈ semigroupPowSet (fourPowsSet x y) e := by
  let rv : ℕ := ((d : ℕ) + 3) / 4
  let sv : ℕ := (e : ℕ) - rv
  let r : ℕ+ := ⟨rv, by omega⟩
  let s : ℕ+ := ⟨sv, by omega⟩
  have hrs : r + s = e := by
    apply PNat.eq
    rw [PNat.add_coe]
    change rv + sv = (e : ℕ)
    omega
  have hx : semigroupPow x d ∈ semigroupPowSet (fourPowsSet x y) r := by
    refine semigroupPowSet_mono ?_ r
      (semigroupPow_mem_powSet_one_to_four x (r := r) (by simp [r]; omega) (by simp [r]; omega))
    intro t ht
    unfold fourPowsSet
    rcases ht with rfl | rfl | rfl | rfl <;> simp
  have hy : semigroupPow y e ∈ semigroupPowSet (fourPowsSet x y) s := by
    refine semigroupPowSet_mono ?_ s
      (semigroupPow_mem_powSet_one_to_four y (r := s) (by simp [s]; omega) (by simp [s]; omega))
    intro t ht
    unfold fourPowsSet
    rcases ht with rfl | rfl | rfl | rfl <;> simp
  have hmul := mul_mem_semigroupPowSet hx hy
  rwa [hrs] at hmul

private lemma eq_of_combined_pow_eq_lt {T : Type*} [Semigroup T] [IsCancelMul T]
    (hpwr : IsPowerCancellative T) {x y v v' : T} {d e₁ e₂ : ℕ+}
    (hlt : (e₁ : ℕ) < (e₂ : ℕ))
    (he₁ : semigroupPow v d * semigroupPow v' e₁ = semigroupPow x d * semigroupPow y e₁)
    (he₂ : semigroupPow v d * semigroupPow v' e₂ = semigroupPow x d * semigroupPow y e₂) :
    (v, v') = (x, y) := by
  let c : ℕ+ := ⟨(e₂ : ℕ) - (e₁ : ℕ), by omega⟩
  have hc_eq : e₂ = e₁ + c := by
    apply PNat.eq
    rw [PNat.add_coe]
    change (e₂ : ℕ) = (e₁ : ℕ) + ((e₂ : ℕ) - (e₁ : ℕ))
    omega
  rw [hc_eq, semigroupPow_add, semigroupPow_add, ← mul_assoc, ← mul_assoc, he₁] at he₂
  have hv'_c : semigroupPow v' c = semigroupPow y c := mul_left_cancel he₂
  have hv' : v' = y := isPowerCancellative_iff.mp hpwr v' y c hv'_c
  subst hv'
  have hv_d : semigroupPow v d = semigroupPow x d := mul_right_cancel he₁
  have hv : v = x := isPowerCancellative_iff.mp hpwr v x d hv_d
  exact Prod.ext hv rfl

/-- Repaired two-equation reduction: under left and right cancellativity, power cancellativity,
and weak-divisor finiteness on `Set.range g`, for any two pairs `(p, u)` and `(p', u')` there
exist positive exponents `d, e : ℕ+` such that the single combined equation
`(p^d * p'^e, u^d * u'^e)` has the exact same solution set in `T^α` as the pair of equations
`(p, u)` and `(p', u')`. -/
lemma exists_combined_relation_same_solutions
    {P α T : Type*} [Semigroup P] [Semigroup T]
    (g : P →ₙ* T)
    [IsCancelMul T]
    (hpwr : IsPowerCancellative T)
    (hfin : HasFiniteWeakDivisorsOn T (Set.range g))
    (p p' : P) (u u' : FreeSemigroup α) :
    ∃ d e : ℕ+, ∀ η : α → T,
      SolvesRelation g η (semigroupPow p d * semigroupPow p' e,
        semigroupPow u d * semigroupPow u' e) ↔
        SolvesRelation g η (p, u) ∧ SolvesRelation g η (p', u') := by
  classical
  let A : Set T := fourPowsSet (g p) (g p')
  have hW_fin : (weakDivisors A).Finite :=
    hasFiniteWeakDivisorsOn_iff.mp hfin A (fourPowsSet_finite (g p) (g p'))
      (fourPowsSet_subset_range g p p')
  let Wf : Finset T := hW_fin.toFinset
  let B : Finset (T × T) := (Wf ×ˢ Wf).erase (g p, g p')
  let dv : ℕ := max 6 (B.card + 1)
  let d : ℕ+ := ⟨dv, by omega⟩
  let e_fn : Fin (B.card + 1) → ℕ+ := fun i ↦ ⟨dv + i.1, by omega⟩
  have he_inj : Function.Injective e_fn := by
    intro i j hij
    have hval : dv + i.1 = dv + j.1 := congrArg PNat.val hij
    exact Fin.ext (by omega)
  have hex_good : ∃ i : Fin (B.card + 1), ∀ vv ∈ B,
      semigroupPow vv.1 d * semigroupPow vv.2 (e_fn i) ≠
        semigroupPow (g p) d * semigroupPow (g p') (e_fn i) := by
    by_contra hno
    push Not at hno
    have hbad_ex : ∀ i : Fin (B.card + 1), ∃ vv : ↥B,
        semigroupPow vv.1.1 d * semigroupPow vv.1.2 (e_fn i) =
          semigroupPow (g p) d * semigroupPow (g p') (e_fn i) := by
      intro i
      obtain ⟨vv, hvvB, heq⟩ := hno i
      exact ⟨⟨vv, hvvB⟩, heq⟩
    choose bad hbad using hbad_ex
    have hcard_lt : Fintype.card ↥B < Fintype.card (Fin (B.card + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt bad hcard_lt
    have hj_eq : semigroupPow (bad i).1.1 d * semigroupPow (bad i).1.2 (e_fn j) =
        semigroupPow (g p) d * semigroupPow (g p') (e_fn j) := by
      simpa [← hbij] using hbad j
    have hvv_ne : (bad i).1 ≠ (g p, g p') := (Finset.mem_erase.mp (bad i).2).1
    rcases lt_trichotomy (e_fn i : ℕ) (e_fn j : ℕ) with hlt | heq_nat | hgt
    · exact hvv_ne (eq_of_combined_pow_eq_lt hpwr hlt (hbad i) hj_eq)
    · exact hij (he_inj (PNat.eq heq_nat))
    · exact hvv_ne (eq_of_combined_pow_eq_lt hpwr hgt hj_eq (hbad i))
  obtain ⟨i, hi⟩ := hex_good
  let e : ℕ+ := e_fn i
  have hd6 : 6 ≤ (d : ℕ) := by change 6 ≤ dv; simp [dv]
  have hde : (d : ℕ) ≤ (e : ℕ) := by change dv ≤ dv + i.1; omega
  have hed : (e : ℕ) ≤ 2 * (d : ℕ) := by
    change dv + i.1 ≤ 2 * dv
    simp only [dv]
    omega
  refine ⟨d, e, fun η ↦ ?_⟩
  simp only [solvesRelation_iff, map_mul, map_semigroupPow]
  constructor
  · intro hcomb
    let v : T := FreeSemigroup.lift η u
    let v' : T := FreeSemigroup.lift η u'
    have hv_wk : v ∈ weakDivisors A := by
      rw [mem_weakDivisors_iff, isWeakDivisor_iff]
      refine ⟨d, semigroupPow (g p) d * semigroupPow (g p') e,
        prod_mem_powSet_fourPowsSet_left (g p) (g p') hd6 hde hed, ?_⟩
      rw [← hcomb]
      exact isSemigroupDivisor_mul_right _ _
    have hv'_wk : v' ∈ weakDivisors A := by
      rw [mem_weakDivisors_iff, isWeakDivisor_iff]
      refine ⟨e, semigroupPow (g p) d * semigroupPow (g p') e,
        prod_mem_powSet_fourPowsSet_right (g p) (g p') hd6 hde hed, ?_⟩
      rw [← hcomb]
      exact isSemigroupDivisor_mul_left _ _
    have hmem_prod : (v, v') ∈ Wf ×ˢ Wf :=
      Finset.mem_product.mpr ⟨hW_fin.mem_toFinset.mpr hv_wk, hW_fin.mem_toFinset.mpr hv'_wk⟩
    by_contra hne_pair
    have hne : (v, v') ≠ (g p, g p') := fun h ↦
      hne_pair ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    exact hi (v, v') (Finset.mem_erase.mpr ⟨hne, hmem_prod⟩) hcomb
  · rintro ⟨hu_eq, hu'_eq⟩
    rw [hu_eq, hu'_eq]

/-- Every nonempty finite subset of `semigroupRelations f X` has the same solution set in `T^X`
as a single relation in `semigroupRelations f X`. -/
lemma exists_single_relation_same_solutions_of_finset
    {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S)
    [IsCancelMul T]
    (hpwr : IsPowerCancellative T)
    (hfin : HasFiniteWeakDivisorsOn T (Set.range g))
    (F : Finset (P × FreeSemigroup X)) (hFne : F.Nonempty)
    (hFsub : (↑F : Set (P × FreeSemigroup X)) ⊆ semigroupRelations f X) :
    ∃ pw₀ ∈ semigroupRelations f X,
      ∀ η : X → T, SolvesRelation g η pw₀ ↔ ∀ pw ∈ F, SolvesRelation g η pw := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hFne).elim
  | insert pw F' _ ih =>
    have hpw_rel : pw ∈ semigroupRelations f X :=
      hFsub (Finset.mem_coe.mpr (Finset.mem_insert_self pw F'))
    by_cases hF'ne : F'.Nonempty
    · have hF'sub : (↑F' : Set (P × FreeSemigroup X)) ⊆ semigroupRelations f X :=
        fun q hq ↦ hFsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hq)))
      obtain ⟨pw₁, hpw₁_rel, hpw₁_iff⟩ := ih hF'ne hF'sub
      obtain ⟨d, e, hde⟩ :=
        exists_combined_relation_same_solutions g hpwr hfin pw.1 pw₁.1 pw.2 pw₁.2
      let pw₀ : P × FreeSemigroup X :=
        (semigroupPow pw.1 d * semigroupPow pw₁.1 e, semigroupPow pw.2 d * semigroupPow pw₁.2 e)
      have hpw₀_rel : pw₀ ∈ semigroupRelations f X := by
        rw [mem_semigroupRelations_iff] at hpw_rel hpw₁_rel ⊢
        simp [pw₀, map_mul, map_semigroupPow, hpw_rel, hpw₁_rel]
      refine ⟨pw₀, hpw₀_rel, fun η ↦ ?_⟩
      rw [hde η, hpw₁_iff η]
      constructor
      · rintro ⟨h₁, h₂⟩ q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact h₁
        · exact h₂ q hq'
      · intro hall
        exact ⟨hall pw (Finset.mem_insert_self pw F'),
          fun q hq ↦ hall q (Finset.mem_insert_of_mem hq)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF'ne]
      refine ⟨pw, hpw_rel, fun η ↦ ?_⟩
      simp

/-- Main criterion for existence of a semigroup homomorphism making a commuting triangle: assuming
`X` generates `S`, every element of `S` divides some element of `Set.range f`, `T` is left and
right cancellative and power cancellative, and every finite subset of `Set.range g` has finitely
many weak divisors in `T`, a semigroup homomorphism `h : S →ₙ* T` satisfying `h.comp f = g` exists
if and only if every single relation `w(x₁, …, xₙ) = f(p)` over `X` is realizable in `T`. -/
theorem exists_mulHom_comp_eq_iff
    {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S)
    (hX : Subsemigroup.closure X = ⊤)
    (hdiv : ∀ s : S, ∃ p : P, IsSemigroupDivisor s (f p))
    [IsCancelMul T]
    (hpwr : IsPowerCancellative T)
    (hfin : HasFiniteWeakDivisorsOn T (Set.range g)) :
    IsSingleRelationRealizable f g X ↔ ∃ h : S →ₙ* T, h.comp f = g := by
  constructor
  · intro hreal
    have hsingle := (isSingleRelationRealizable_iff_forall_semigroupRelations f g X).mp hreal
    have hfin_real : IsFiniteSystemRealizable f g X := by
      rw [isFiniteSystemRealizable_iff_forall_finset]
      refine ⟨?_, ?_⟩
      · rintro ⟨x₀, _⟩
        obtain ⟨p₀, _⟩ := hdiv x₀
        exact ⟨g p₀⟩
      · intro F hFne hFsub
        obtain ⟨pw₀, hpw₀_rel, hpw₀_iff⟩ :=
          exists_single_relation_same_solutions_of_finset f g X hpwr hfin F hFne hFsub
        obtain ⟨η, hη⟩ := hsingle pw₀ hpw₀_rel
        exact ⟨η, (hpw₀_iff η).mp hη⟩
    exact (exists_mulHom_comp_eq_iff_finite_realizable f g X hX hdiv hfin.hasFiniteDivisorsOn).mp
      hfin_real
  · rintro ⟨h, hcomp⟩
    rw [isSingleRelationRealizable_iff]
    intro p n w x hw
    refine ⟨fun i ↦ h (x i), ?_⟩
    calc FreeSemigroup.lift (fun i ↦ h (x i)) w
        = h (FreeSemigroup.lift (fun i ↦ (x i : S)) w) :=
          freeSemigroup_lift_comp_hom h (fun i ↦ (x i : S)) w
      _ = h (f p) := by rw [hw]
      _ = g p := by rw [← MulHom.comp_apply, hcomp]

/-- Corollary of the main theorem replacing finite weak divisors on `Set.range g` with the
stronger condition that every finite subset of `T` has only finitely many weak divisors. -/
theorem exists_mulHom_comp_eq_iff_of_hasFiniteWeakDivisorsOn_univ
    {P S T : Type*} [Semigroup P] [Semigroup S] [Semigroup T]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S)
    (hX : Subsemigroup.closure X = ⊤)
    (hdiv : ∀ s : S, ∃ p : P, IsSemigroupDivisor s (f p))
    [IsCancelMul T]
    (hpwr : IsPowerCancellative T)
    (hfin : HasFiniteWeakDivisorsOn T Set.univ) :
    IsSingleRelationRealizable f g X ↔ ∃ h : S →ₙ* T, h.comp f = g :=
  exists_mulHom_comp_eq_iff f g X hX hdiv hpwr (hfin.of_univ (Set.range g))

end MainTheorem

/-! ### 5. Counterexample to Single-Exponent Combination and Non-Vacuity Witnesses -/

section CounterexampleAndNonVacuity

/-- `Multiplicative ℕ+` is left and right cancellative. -/
lemma isCancelMul_multiplicative_pnat : IsCancelMul (Multiplicative ℕ+) := by
  have hL : IsLeftCancelMul (Multiplicative ℕ+) :=
    ⟨fun a b c h ↦ by
      have hval := congrArg (fun z : Multiplicative ℕ+ ↦ (Multiplicative.toAdd z).val) h
      simp only [toAdd_mul, PNat.add_coe] at hval
      exact Multiplicative.toAdd.injective (PNat.eq (by omega))⟩
  have hR : IsRightCancelMul (Multiplicative ℕ+) :=
    ⟨fun a b c h ↦ by
      have hval := congrArg (fun z : Multiplicative ℕ+ ↦ (Multiplicative.toAdd z).val) h
      simp only [toAdd_mul, PNat.add_coe] at hval
      exact Multiplicative.toAdd.injective (PNat.eq (by omega))⟩
  exact ⟨⟩

/-- Every finite subset of `Multiplicative ℕ+` has finitely many weak divisors in
`Multiplicative ℕ+`. -/
lemma hasFiniteWeakDivisorsOn_multiplicative_pnat_univ :
    HasFiniteWeakDivisorsOn (Multiplicative ℕ+) Set.univ := by
  classical
  rw [hasFiniteWeakDivisorsOn_iff]
  intro A hA _
  by_cases hAne : A.Nonempty
  · let Af : Finset (Multiplicative ℕ+) := hA.toFinset
    have hAf_ne : (Af.image Multiplicative.toAdd).Nonempty := by
      obtain ⟨a₀, ha₀⟩ := hAne
      exact ⟨Multiplicative.toAdd a₀, Finset.mem_image_of_mem _ (hA.mem_toFinset.mpr ha₀)⟩
    let M : ℕ+ := (Af.image Multiplicative.toAdd).sup' hAf_ne id
    have hle_M : ∀ a ∈ A, Multiplicative.toAdd a ≤ M := fun a ha ↦
      Finset.le_sup' (f := id) (Finset.mem_image_of_mem _ (hA.mem_toFinset.mpr ha))
    have hpow_le : ∀ (d : ℕ+) (t : Multiplicative ℕ+),
        t ∈ semigroupPowSet A d → Multiplicative.toAdd t ≤ d * M := by
      intro d
      induction d using PNat.recOn with
      | one =>
        intro t ht
        rw [semigroupPowSet_one] at ht
        simpa using hle_M t ht
      | succ k ih =>
        intro t ht
        rw [mem_semigroupPowSet_succ_iff] at ht
        rcases ht with ⟨x, hx, a, ha, rfl⟩
        have hx_le : (Multiplicative.toAdd x).val ≤ k.val * M.val := ih x hx
        have ha_le : (Multiplicative.toAdd a).val ≤ M.val := hle_M a ha
        change (Multiplicative.toAdd (x * a)).val ≤ ((k + 1) * M).val
        rw [toAdd_mul, PNat.add_coe, PNat.mul_coe, PNat.add_coe, PNat.one_coe, Nat.add_mul,
          one_mul]
        omega
    let boundSet : Finset (Multiplicative ℕ+) :=
      (Finset.Icc 1 M.val).image (fun k ↦
        if hk : 0 < k then Multiplicative.ofAdd ⟨k, hk⟩ else Multiplicative.ofAdd 1)
    refine boundSet.finite_toSet.subset ?_
    intro s hs
    rw [mem_weakDivisors_iff, isWeakDivisor_iff] at hs
    rcases hs with ⟨d, t, ht, hdiv⟩
    let sv : ℕ+ := Multiplicative.toAdd s
    let tv : ℕ+ := Multiplicative.toAdd t
    have hs_eq : s = Multiplicative.ofAdd sv := rfl
    have ht_eq : t = Multiplicative.ofAdd tv := rfl
    rw [hs_eq, semigroupPow_multiplicative_pnat, ht_eq,
      isSemigroupDivisor_multiplicative_pnat_iff] at hdiv
    have hdm : (d * sv).val ≤ (d * M).val := le_trans hdiv (hpow_le d t ht)
    rw [PNat.mul_coe, PNat.mul_coe] at hdm
    have hs_le : sv.val ≤ M.val := Nat.le_of_mul_le_mul_left hdm d.pos
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨sv.val, Finset.mem_Icc.mpr ⟨sv.pos, hs_le⟩, ?_⟩
    have hite : (if hk : 0 < sv.val then Multiplicative.ofAdd ⟨sv.val, hk⟩
        else Multiplicative.ofAdd 1) = Multiplicative.ofAdd sv := by
      split_ifs with hk
      · rfl
      · exact (hk sv.pos).elim
    exact hite
  · rw [Set.not_nonempty_iff_eq_empty.mp hAne, weakDivisors_empty]
    exact Set.finite_empty

/-- Counterexample refuting the single-exponent combination intermediate claim: on
`S = FreeCommSemigroup Bool` generated by `X = {of false, of true}` with `f = id` and
`g : S →ₙ* Multiplicative ℕ+` mapping `of false ↦ 2` and `of true ↦ 1`, all standing hypotheses of
the main theorem hold, yet for the two equations `(p, u)` and `(p', u')` corresponding to the two
generators, neither `d = 0` (`(p', u')`) nor any `d : ℕ+` (`(p^d * p', u^d * u')`) has a solution
set contained in that of `(p, u)`. -/
theorem counterexample_single_power_combination :
    let S := FreeCommSemigroup Bool
    let f : S →ₙ* S := MulHom.id S
    let X : Set S := {FreeCommSemigroup.of false, FreeCommSemigroup.of true}
    let T := Multiplicative ℕ+
    let g : S →ₙ* T := FreeCommSemigroup.lift
      (fun b ↦ if b then Multiplicative.ofAdd (1 : ℕ+) else Multiplicative.ofAdd (2 : ℕ+))
    let p : S := FreeCommSemigroup.of false
    let p' : S := FreeCommSemigroup.of true
    let u : FreeSemigroup X := FreeSemigroup.of ⟨p, Or.inl rfl⟩
    let u' : FreeSemigroup X := FreeSemigroup.of ⟨p', Or.inr rfl⟩
    Subsemigroup.closure X = ⊤ ∧
      (∀ s : S, ∃ q : S, IsSemigroupDivisor s (f q)) ∧
      IsCancelMul T ∧
      IsPowerCancellative T ∧
      HasFiniteWeakDivisorsOn T (Set.range g) ∧
      (p, u) ∈ semigroupRelations f X ∧
      (p', u') ∈ semigroupRelations f X ∧
      (∃ η₀ : X → T, SolvesRelation g η₀ (p', u') ∧ ¬ SolvesRelation g η₀ (p, u)) ∧
      (∀ d : ℕ+, ∃ η : X → T,
        SolvesRelation g η (semigroupPow p d * p', semigroupPow u d * u') ∧
          ¬ SolvesRelation g η (p, u)) := by
  intro S f X T g p p' u u'
  have hX : Subsemigroup.closure X = ⊤ := by
    rw [eq_top_iff]
    intro s hs
    clear hs
    induction s using FreeCommSemigroup.inductionOn with
    | of_case b =>
      cases b <;> exact Subsemigroup.subset_closure (by simp [X])
    | mul_case y z hy hz =>
      exact Subsemigroup.mul_mem _ hy hz
  have hgp : g p = Multiplicative.ofAdd (2 : ℕ+) :=
    FreeCommSemigroup.lift_of _ false
  have hgp' : g p' = Multiplicative.ofAdd (1 : ℕ+) :=
    FreeCommSemigroup.lift_of _ true
  have hne_gen : (⟨p, Or.inl rfl⟩ : X) ≠ ⟨p', Or.inr rfl⟩ := by
    intro heq
    have hval : FreeCommSemigroup.of false = FreeCommSemigroup.of true := congrArg Subtype.val heq
    exact Bool.false_ne_true (FreeCommSemigroup.of_injective hval)
  refine ⟨hX, fun s ↦ ⟨s, isSemigroupDivisor_refl s⟩, isCancelMul_multiplicative_pnat,
    isPowerCancellative_multiplicative_pnat,
    hasFiniteWeakDivisorsOn_multiplicative_pnat_univ.of_univ (Set.range g),
    by simp [u, p, f], by simp [u', p', f], ?_, ?_⟩
  · refine ⟨fun _ ↦ Multiplicative.ofAdd (1 : ℕ+), ?_, ?_⟩
    · simp [u', hgp']
    · rw [solvesRelation_iff, FreeSemigroup.lift_of, hgp]
      intro h12
      have hv : (1 : ℕ+) = 2 := Multiplicative.ofAdd.injective h12
      exact absurd (congrArg PNat.val hv) (by decide)
  · intro d
    classical
    let η : X → T := fun z ↦
      if z = ⟨p, Or.inl rfl⟩ then Multiplicative.ofAdd (1 : ℕ+)
      else Multiplicative.ofAdd (d + 1)
    refine ⟨η, ?_, ?_⟩
    · rw [solvesRelation_iff, map_mul, map_semigroupPow, map_mul, map_semigroupPow,
        FreeSemigroup.lift_of, FreeSemigroup.lift_of, hgp, hgp']
      have hη₀ : η ⟨p, Or.inl rfl⟩ = Multiplicative.ofAdd (1 : ℕ+) := by simp [η]
      have hη₁ : η ⟨p', Or.inr rfl⟩ = Multiplicative.ofAdd (d + 1) :=
        ite_eq_right_iff.mpr fun h ↦ (hne_gen h.symm).elim
      rw [hη₀, hη₁, semigroupPow_multiplicative_pnat, semigroupPow_multiplicative_pnat,
        ← ofAdd_add, ← ofAdd_add]
      apply congrArg Multiplicative.ofAdd
      apply PNat.eq
      rw [PNat.add_coe, PNat.mul_coe, PNat.add_coe, PNat.one_coe, PNat.add_coe, PNat.mul_coe,
        PNat.one_coe]
      change d.val * 1 + (d.val + 1) = d.val * 2 + 1
      omega
    · rw [solvesRelation_iff, FreeSemigroup.lift_of, hgp]
      have hη₀ : η ⟨p, Or.inl rfl⟩ = Multiplicative.ofAdd (1 : ℕ+) := by simp [η]
      rw [hη₀]
      intro h12
      have hv : (1 : ℕ+) = 2 := Multiplicative.ofAdd.injective h12
      exact absurd (congrArg PNat.val hv) (by decide)

/-- Non-vacuity witness with a non-surjective homomorphism `f : P →ₙ* S` between infinite
semigroups satisfying all hypotheses of `exists_mulHom_comp_eq_iff` and
`exists_mulHom_comp_eq_iff_finite_realizable` together with `IsSingleRelationRealizable f g X`. -/
theorem nonvacuity_exists_mulHom_comp_eq :
    ∃ (P S T : Type) (_ : Semigroup P) (_ : Semigroup S) (_ : Semigroup T)
      (_ : Infinite P) (_ : Infinite S) (_ : Infinite T)
      (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S) (_ : IsCancelMul T),
      ¬ Function.Surjective f ∧
      Subsemigroup.closure X = ⊤ ∧
      (∀ s : S, ∃ p : P, IsSemigroupDivisor s (f p)) ∧
      IsPowerCancellative T ∧
      HasFiniteWeakDivisorsOn T (Set.range g) ∧
      IsSingleRelationRealizable f g X ∧
      ∃ h : S →ₙ* T, h.comp f = g := by
  let a₀ : FreeCommSemigroup Bool := FreeCommSemigroup.of false
  let a₁ : FreeCommSemigroup Bool := FreeCommSemigroup.of true
  let X : Set (FreeCommSemigroup Bool) := {a₀, a₁}
  let f : Multiplicative ℕ+ →ₙ* FreeCommSemigroup Bool :=
    { toFun := fun c ↦ semigroupPow (a₀ * a₁) (Multiplicative.toAdd c)
      map_mul' := fun c₁ c₂ ↦ by
        change semigroupPow (a₀ * a₁) (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂) = _
        exact semigroupPow_add (a₀ * a₁) _ _ }
  let h : FreeCommSemigroup Bool →ₙ* Multiplicative ℕ+ := FreeCommSemigroup.lift
    (fun b ↦ if b then Multiplicative.ofAdd (1 : ℕ+) else Multiplicative.ofAdd (2 : ℕ+))
  let g : Multiplicative ℕ+ →ₙ* Multiplicative ℕ+ := h.comp f
  have hX : Subsemigroup.closure X = ⊤ := by
    rw [eq_top_iff]
    intro s hs
    clear hs
    induction s using FreeCommSemigroup.inductionOn with
    | of_case b =>
      cases b <;> exact Subsemigroup.subset_closure (by simp [X, a₀, a₁])
    | mul_case y z hy hz =>
      exact Subsemigroup.mul_mem _ hy hz
  have hdiv : ∀ s : FreeCommSemigroup Bool, ∃ p : Multiplicative ℕ+,
      IsSemigroupDivisor s (f p) := by
    intro s
    induction s using FreeCommSemigroup.inductionOn with
    | of_case b =>
      refine ⟨Multiplicative.ofAdd 1, ?_⟩
      change IsSemigroupDivisor (FreeCommSemigroup.of b) (semigroupPow (a₀ * a₁) 1)
      rw [semigroupPow_one]
      cases b
      · exact isSemigroupDivisor_mul_right a₀ a₁
      · exact isSemigroupDivisor_mul_left a₀ a₁
    | mul_case y z hy hz =>
      rcases hy with ⟨c₁, hc₁⟩
      rcases hz with ⟨c₂, hc₂⟩
      refine ⟨c₁ * c₂, ?_⟩
      rw [map_mul]
      exact hc₁.mul_of_comm hc₂
  have hInfS : Infinite (FreeCommSemigroup Bool) :=
    Infinite.of_injective (fun d : ℕ+ ↦ semigroupPow a₀ d) (by
      intro d₁ d₂ hd
      have hval : ∀ k : ℕ+, (semigroupPow a₀ k).toFinsupp false = k.val := by
        intro k
        induction k using PNat.recOn with
        | one => simp [a₀]
        | succ m ih =>
          rw [semigroupPow_succ, FreeCommSemigroup.toFinsupp_mul, Finsupp.add_apply, ih]
          simp [a₀]
      have heq := congrArg (fun x : FreeCommSemigroup Bool ↦ x.toFinsupp false) hd
      rw [hval d₁, hval d₂] at heq
      exact PNat.eq heq)
  have hInfP : Infinite (Multiplicative ℕ+) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  have hcanc : IsCancelMul (Multiplicative ℕ+) := isCancelMul_multiplicative_pnat
  refine ⟨Multiplicative ℕ+, FreeCommSemigroup Bool, Multiplicative ℕ+,
    inferInstance, inferInstance, inferInstance, hInfP, hInfS, hInfP,
    f, g, X, hcanc, ?_, hX, hdiv, isPowerCancellative_multiplicative_pnat,
    hasFiniteWeakDivisorsOn_multiplicative_pnat_univ.of_univ (Set.range g), ?_, ⟨h, rfl⟩⟩
  · intro hsurj
    obtain ⟨c, hc⟩ := hsurj a₀
    have htrue : ∀ k : ℕ+, (semigroupPow (a₀ * a₁) k).toFinsupp true = k.val := by
      intro k
      induction k using PNat.recOn with
      | one =>
        rw [semigroupPow_one, FreeCommSemigroup.toFinsupp_mul, Finsupp.add_apply]
        simp [a₀, a₁]
      | succ m ih =>
        rw [semigroupPow_succ, FreeCommSemigroup.toFinsupp_mul, Finsupp.add_apply, ih,
          FreeCommSemigroup.toFinsupp_mul, Finsupp.add_apply]
        simp [a₀, a₁]
    have heq := congrArg (fun x : FreeCommSemigroup Bool ↦ x.toFinsupp true) hc
    change (semigroupPow (a₀ * a₁) (Multiplicative.toAdd c)).toFinsupp true =
      a₀.toFinsupp true at heq
    rw [htrue (Multiplicative.toAdd c)] at heq
    have hne_tf : (true : Bool) ≠ false := by decide
    rw [show a₀.toFinsupp true = 0 from Finsupp.single_eq_of_ne hne_tf] at heq
    exact Nat.ne_of_gt (Multiplicative.toAdd c).pos heq
  · exact (@exists_mulHom_comp_eq_iff _ _ _ _ _ _ f g X hX hdiv hcanc
      isPowerCancellative_multiplicative_pnat
      (hasFiniteWeakDivisorsOn_multiplicative_pnat_univ.of_univ (Set.range g))).mpr ⟨h, rfl⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2603_20628
