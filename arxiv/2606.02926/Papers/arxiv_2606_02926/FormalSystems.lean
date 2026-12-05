module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Ojaswa Garg,
   Shawn Bowers, Bertram Ludäscher, "Diamonds Are Forever: Stabilization Semantics for
   Unrestricted Aggregation and Recursion in Logica", arXiv:2606.02926,
   https://arxiv.org/abs/2606.02926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.FixedPoints

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin

/-!
# Formal Systems, Nonmonotonic Formal Systems, Thesis Defense Game, and Logica Syntax

This module formalizes Section 2, Sections 3.1–3.5, and Appendix A of Skvortsov et al.,
*Diamonds Are Forever: Stabilization Semantics for Unrestricted Aggregation and Recursion in
Logica* (`arXiv:2606.02926`), under standard Lean axioms.

## Main definitions

- `FormalSystem`, `FormalSystem.IsDerivation`, `FormalSystem.theorems`:
  monotonic Hilbert-style formal systems (Definitions `def:formal-system`, `def:derivation-mono`,
  `def:theorems-mono`).
- `NMFS`, `NMFS.Step`, `NMFS.Reachable`, `NMFS.IsDerivation`, `NMFS.IsState`,
  `NMFS.DerivationGraph`, `NMFS.Holds`, `NMFS.theorems`, `NMFS.antiTheorems`, `NMFS.IsDefinite`:
  nonmonotonic formal systems, derivation graphs, DO truth, and definite formulas
  (Definitions `def:nmfs`–`def:theorem`).
- `NMFS.DefendantStrategy`, `NMFS.OpponentStrategy`:
  the three-turn Thesis Defense game (Definition `def:thesis_defense`).
- `LogicaProgramSpec`, `LogicaProgramSpec.toNMFS`:
  Logica predicate-level rewrite systems (Definition `def:logica-system`).
- `LogicaNumber`, `LogicaLiteral`, `LogicaExpr`, `LogicaAggExpr`, `LogicaProp`, `LogicaRule`,
  `LogicaProgram`, `AggRule`:
  formal syntax of Logica programs and predicate-level aggregation rules
  (Section 2 Definition 1 and Appendix A Definitions S1–S8).

## Main results

- `FormalSystem.theorems_eq_lfp`: the set of theorems of a monotonic formal system equals the
  least fixpoint of its immediate consequence operator (Section 3.1).
- `NMFS.theorem_defence_game`: equivalence of DO truth, Defendant winning strategy, and absence
  of Opponent winning strategy (Theorem `theorem:defence_game`).
- `NMFS.truth_conjunction`: truths are closed under intersection (Lemma `lemma:truth_conjunction`).
- `NMFS.disjoint_theorems_antiTheorems`: no formula is both a theorem and an anti-theorem.
-/

public section

namespace Papers.arxiv_2606_02926

universe u v

/-! ### 1. Monotonic Formal Systems (Section 3.1) -/

/-- An inference rule of finite arity `n` over a formula type `H` (`r : H^n → H`),
from Definition `def:formal-system` (`main.tex:277-280`). -/
@[ext]
structure InferenceRule (H : Type u) where
  /-- Number of premises of the inference rule. -/
  arity : ℕ
  /-- Function producing a conclusion from a tuple of premises. -/
  apply : (Fin arity → H) → H

/-- A monotonic formal system `(H, A, R)` consisting of a set of axioms `A ⊆ H` and a set of
finitary inference rules `R`, from Definition `def:formal-system` (`main.tex:277-280`). -/
@[ext]
structure FormalSystem (H : Type u) where
  /-- Set of axioms `A ⊆ H`. -/
  axioms : Set H
  /-- Set of inference rules `R`. -/
  rules : Set (InferenceRule H)

namespace FormalSystem

variable {H : Type u} (F : FormalSystem H)

/-- Single monotonic derivation step: `T' = T ∪ {r(t₁, ..., tₙ)}` for some `r ∈ R` and premises
`tⱼ ∈ T` (Definition `def:derivation-mono`, `main.tex:284-287`). -/
def Step (T T' : Set H) : Prop :=
  ∃ r ∈ F.rules, ∃ premises : Fin r.arity → H,
    (∀ j, premises j ∈ T) ∧ T' = insert (r.apply premises) T

/-- Characterization of a single monotonic derivation step. -/
theorem step_iff {T T' : Set H} :
    F.Step T T' ↔
      ∃ r ∈ F.rules, ∃ premises : Fin r.arity → H,
        (∀ j, premises j ∈ T) ∧ T' = insert (r.apply premises) T :=
  Iff.rfl

/-- A finite sequence `T 0, ..., T m` of subsets of `H` is a derivation in `F` if `T 0 = A` and
each step applies some inference rule in `F.rules`
(Definition `def:derivation-mono`, `main.tex:284-287`). -/
def IsDerivation {m : ℕ} (seq : Fin (m + 1) → Set H) : Prop :=
  seq 0 = F.axioms ∧
    ∀ (i : ℕ) (hi : i < m),
      F.Step (seq ⟨i, Nat.lt_succ_of_lt hi⟩) (seq ⟨i + 1, Nat.succ_lt_succ hi⟩)

/-- Characterization of a monotonic derivation. -/
theorem isDerivation_iff {m : ℕ} {seq : Fin (m + 1) → Set H} :
    F.IsDerivation seq ↔
      seq 0 = F.axioms ∧
        ∀ (i : ℕ) (hi : i < m),
          F.Step (seq ⟨i, Nat.lt_succ_of_lt hi⟩) (seq ⟨i + 1, Nat.succ_lt_succ hi⟩) :=
  Iff.rfl

/-- The set of theorems of a monotonic formal system `F`: all formulas occurring in some state of
some derivation (Definition `def:theorems-mono`, `main.tex:291-295`). -/
def theorems : Set H :=
  {h | ∃ (m : ℕ) (seq : Fin (m + 1) → Set H), F.IsDerivation seq ∧ ∃ i, h ∈ seq i}

/-- Membership characterization for `F.theorems`. -/
theorem mem_theorems_iff {h : H} :
    h ∈ F.theorems ↔
      ∃ (m : ℕ) (seq : Fin (m + 1) → Set H), F.IsDerivation seq ∧ ∃ i, h ∈ seq i :=
  Iff.rfl

/-- The monotonic immediate consequence operator `T_F(S) = A ∪ S ∪ {r(t) | r ∈ R, t_j ∈ S}`. -/
def immediateConsequence : Set H →o Set H where
  toFun S := F.axioms ∪ S ∪
    {h | ∃ r ∈ F.rules, ∃ premises : Fin r.arity → H, (∀ j, premises j ∈ S) ∧ r.apply premises = h}
  monotone' _ _ hsub x hx := by
    rcases hx with (hx | hx) | ⟨r, hr, p, hp, rfl⟩
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr (hsub hx))
    · exact Or.inr ⟨r, hr, p, fun j ↦ hsub (hp j), rfl⟩

/-- Every state in a monotonic derivation is a subset of the next state. -/
theorem step_subset {T T' : Set H} (hstep : F.Step T T') : T ⊆ T' := by
  rcases hstep with ⟨_, _, _, _, rfl⟩
  exact Set.subset_insert _ _

/-- Reachability along `F.Step` from `F.axioms` is equivalent to occurring as the final state of a
derivation. -/
theorem reflTransGen_step_iff_exists_derivation {T : Set H} :
    Relation.ReflTransGen F.Step F.axioms T ↔
      ∃ (m : ℕ) (seq : Fin (m + 1) → Set H),
        F.IsDerivation seq ∧ seq ⟨m, Nat.lt_succ_self m⟩ = T := by
  constructor
  · intro h
    induction h with
    | refl =>
      refine ⟨0, fun _ ↦ F.axioms, ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨m, seq, ⟨h0, hsteps⟩, hlast⟩
      let seq' : Fin (m + 2) → Set H := fun j ↦
        if hj : j.1 < m + 1 then seq ⟨j.1, hj⟩ else c
      refine ⟨m + 1, seq', ⟨?_, ?_⟩, ?_⟩
      · simp [seq', h0]
      · intro i hi
        by_cases him : i < m
        · have h1 : i < m + 1 := Nat.lt_succ_of_lt him
          have h2 : i + 1 < m + 1 := Nat.succ_lt_succ him
          simpa [seq', h1, h2] using hsteps i him
        · have him_eq : i = m := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt him)
          subst him_eq
          have h1 : i < i + 1 := Nat.lt_succ_self i
          have h2 : ¬ i + 1 < i + 1 := Nat.lt_irrefl _
          simpa [seq', h1, h2, hlast] using hbc
      · simp [seq']
  · rintro ⟨m, seq, ⟨h0, hsteps⟩, hlast⟩
    have hreach : ∀ (k : ℕ) (hk : k ≤ m),
        Relation.ReflTransGen F.Step F.axioms (seq ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [show (⟨0, _⟩ : Fin (m + 1)) = 0 from rfl, h0]
      | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_lt hk)).tail (hsteps k hk)
    simpa [hlast] using hreach m (le_refl m)

private lemma exists_derivation_of_finset_subset {s : Finset H}
    (hs : ∀ x ∈ s, ∃ T, Relation.ReflTransGen F.Step F.axioms T ∧ x ∈ T) :
    ∃ T, Relation.ReflTransGen F.Step F.axioms T ∧ (s : Set H) ⊆ T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨F.axioms, .refl, by simp⟩
  | @insert a s' _ ih =>
    obtain ⟨T₁, hT₁, ha⟩ := hs a (Finset.mem_insert_self a s')
    obtain ⟨T₂, hT₂, hs'⟩ := ih (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
    have hjoin : ∀ {U V : Set H}, Relation.ReflTransGen F.Step F.axioms U →
        Relation.ReflTransGen F.Step F.axioms V →
        ∃ W, Relation.ReflTransGen F.Step F.axioms W ∧ U ⊆ W ∧ V ⊆ W := by
      intro U V hU hV
      induction hV generalizing U with
      | refl =>
        have hsub : F.axioms ⊆ U := by
          induction hU with
          | refl => exact Set.Subset.rfl
          | tail _ hstep ihU => exact ihU.trans (F.step_subset hstep)
        exact ⟨U, hU, Set.Subset.rfl, hsub⟩
      | @tail b c _ hbc ihV =>
        obtain ⟨W, hW, hUW, hbW⟩ := ihV hU
        rcases hbc with ⟨r, hr, p, hp, rfl⟩
        refine ⟨insert (r.apply p) W, hW.tail ⟨r, hr, p, fun j ↦ hbW (hp j), rfl⟩,
          hUW.trans (Set.subset_insert _ _), Set.insert_subset_insert hbW⟩
    obtain ⟨W, hW, h1, h2⟩ := hjoin hT₁ hT₂
    refine ⟨W, hW, ?_⟩
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact h1 ha
    · exact h2 (hs' hx)

/-- The set of theorems of a monotonic formal system coincides with the least fixpoint of its
immediate consequence operator (Section 3.1, `main.tex:297`). -/
theorem theorems_eq_lfp : F.theorems = F.immediateConsequence.lfp := by
  apply Set.Subset.antisymm
  · rintro h ⟨m, seq, ⟨h0, hsteps⟩, i, hi⟩
    have hsub : ∀ (k : ℕ) (hk : k ≤ m),
        seq ⟨k, Nat.lt_succ_of_le hk⟩ ⊆ F.immediateConsequence.lfp := by
      intro k
      induction k with
      | zero =>
        intro _ x hx
        rw [show (⟨0, _⟩ : Fin (m + 1)) = 0 from rfl, h0] at hx
        rw [← F.immediateConsequence.map_lfp]
        exact Or.inl (Or.inl hx)
      | succ k ih =>
        intro hk
        have hkm : k < m := hk
        have ihk := ih (Nat.le_of_lt hkm)
        rcases hsteps k hkm with ⟨r, hr, p, hp, heq⟩
        rw [heq]
        intro x hx
        rw [← F.immediateConsequence.map_lfp]
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact Or.inr ⟨r, hr, p, fun j ↦ ihk (hp j), rfl⟩
        · exact Or.inl (Or.inr (ihk hx'))
    exact hsub i.1 (Nat.lt_succ_iff.mp i.2) hi
  · refine OrderHom.lfp_le _ ?_
    intro h hh
    have hmem_iff : ∀ x, x ∈ F.theorems ↔
        ∃ T, Relation.ReflTransGen F.Step F.axioms T ∧ x ∈ T := by
      intro x
      constructor
      · rintro ⟨m, seq, hder, i, hi⟩
        have hreach : Relation.ReflTransGen F.Step F.axioms (seq i) := by
          have hsub_der : ∀ (k : ℕ) (hk : k ≤ m),
              Relation.ReflTransGen F.Step F.axioms (seq ⟨k, Nat.lt_succ_of_le hk⟩) := by
            intro k
            induction k with
            | zero =>
              intro _
              rw [show (⟨0, _⟩ : Fin (m + 1)) = 0 from rfl, hder.1]
            | succ k ih =>
              intro hk
              exact (ih (Nat.le_of_lt hk)).tail (hder.2 k hk)
          exact hsub_der i.1 (Nat.lt_succ_iff.mp i.2)
        exact ⟨seq i, hreach, hi⟩
      · rintro ⟨T, hT, hx⟩
        obtain ⟨m, seq, hder, hlast⟩ := F.reflTransGen_step_iff_exists_derivation.mp hT
        exact ⟨m, seq, hder, ⟨m, Nat.lt_succ_self m⟩, hlast.symm ▸ hx⟩
    rw [hmem_iff]
    rcases hh with (hax | hth) | ⟨r, hr, p, hp, rfl⟩
    · exact ⟨F.axioms, .refl, hax⟩
    · exact (hmem_iff h).mp hth
    · classical
      let s : Finset H := Finset.univ.image p
      have hs : ∀ x ∈ s, ∃ T, Relation.ReflTransGen F.Step F.axioms T ∧ x ∈ T := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact (hmem_iff _).mp (hp j)
      obtain ⟨T, hT, hsT⟩ := F.exists_derivation_of_finset_subset hs
      have hpT : ∀ j, p j ∈ T := fun j ↦
        hsT (Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_univ j)))
      exact ⟨insert (r.apply p) T, hT.tail ⟨r, hr, p, hpT, rfl⟩, Set.mem_insert _ _⟩

end FormalSystem

/-! ### 2. Nonmonotonic Formal Systems, Derivation Graphs, and DO Truth (Sections 3.2–3.3) -/

/-- A nonmonotonic formal system `(H, A, W)` consisting of a set of axioms `A ⊆ H` and a set of
rewrite rules `W ⊆ (2^H → 2^H)`, from Definition `def:nmfs` (`main.tex:308-311`). -/
@[ext]
structure NMFS (H : Type u) where
  /-- Set of axioms `A ⊆ H`. -/
  axioms : Set H
  /-- Set of rewrite rules `W`, each mapping `Set H → Set H`. -/
  rules : Set (Set H → Set H)

/-- A thesis for a nonmonotonic formal system over `H` is a set of sets of formulas `M ⊆ 2^H`
(Definition `def:thesis`, `main.tex:325-328`). -/
abbrev Thesis (H : Type u) := Set (Set H)

namespace NMFS

variable {H : Type u} (S : NMFS H)

/-- One-step rewrite transition `(T, T')` where `T' = w(T)` for some `w ∈ W`
(Definitions `def:derivation-nm`, `def:derivationgraph`). -/
def Step (T T' : Set H) : Prop :=
  ∃ w ∈ S.rules, T' = w T

/-- Characterization of a single rewrite step. -/
theorem step_iff {T T' : Set H} :
    S.Step T T' ↔ ∃ w ∈ S.rules, T' = w T :=
  Iff.rfl

/-- Reachability in the derivation graph: reflexive-transitive closure of `S.Step`
(`main.tex:344`). -/
def Reachable (T T' : Set H) : Prop :=
  Relation.ReflTransGen S.Step T T'

/-- Reflexivity of reachability. -/
theorem reachable_refl (T : Set H) : S.Reachable T T :=
  .refl

/-- Transitivity of reachability. -/
theorem reachable_trans {T₁ T₂ T₃ : Set H}
    (h₁ : S.Reachable T₁ T₂) (h₂ : S.Reachable T₂ T₃) : S.Reachable T₁ T₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Single-step reachability. -/
theorem reachable_of_step {T T' : Set H} (h : S.Step T T') : S.Reachable T T' :=
  Relation.ReflTransGen.single h

/-- Appending a single step to a reachability chain. -/
theorem reachable_tail {T₁ T₂ T₃ : Set H}
    (h₁ : S.Reachable T₁ T₂) (h₂ : S.Step T₂ T₃) : S.Reachable T₁ T₃ :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Single rule application gives reachability. -/
theorem reachable_rule {T : Set H} {w : Set H → Set H} (hw : w ∈ S.rules) :
    S.Reachable T (w T) :=
  S.reachable_of_step ⟨w, hw, rfl⟩

/-- Induction principle along reachability chains `S.Reachable T T'`. -/
theorem reachable_induction {T : Set H} {motive : ∀ U, S.Reachable T U → Prop}
    (refl : motive T (S.reachable_refl T))
    (tail : ∀ {b c : Set H} (hab : S.Reachable T b) (hbc : S.Step b c),
      motive b hab → motive c (S.reachable_tail hab hbc))
    {U : Set H} (h : S.Reachable T U) : motive U h :=
  Relation.ReflTransGen.rec refl (fun hab hbc ih ↦ tail hab hbc ih) h

/-- Equivalence of `S.Reachable` with `Relation.ReflTransGen S.Step`. -/
theorem reachable_iff_reflTransGen {T T' : Set H} :
    S.Reachable T T' ↔ Relation.ReflTransGen S.Step T T' :=
  Iff.rfl

/-- A sequence `T 0, ..., T m` of subsets of `H` is a derivation in `S` if `T 0 = A` and
`T (i + 1) = w (T i)` for some `w ∈ W` (Definition `def:derivation-nm`, `main.tex:313-316`). -/
def IsDerivation {m : ℕ} (seq : Fin (m + 1) → Set H) : Prop :=
  seq 0 = S.axioms ∧
    ∀ (i : ℕ) (hi : i < m),
      S.Step (seq ⟨i, Nat.lt_succ_of_lt hi⟩) (seq ⟨i + 1, Nat.succ_lt_succ hi⟩)

/-- A set `T ⊆ H` is a state of derivation if there exists a finite derivation ending at `T`
(Definition `def:state`, `main.tex:332-335`). -/
def IsState (T : Set H) : Prop :=
  ∃ (m : ℕ) (seq : Fin (m + 1) → Set H), S.IsDerivation seq ∧ seq ⟨m, Nat.lt_succ_self m⟩ = T

/-- States of derivation are precisely sets reachable from `S.axioms`. -/
theorem isState_iff_reachable {T : Set H} : S.IsState T ↔ S.Reachable S.axioms T := by
  constructor
  · rintro ⟨m, seq, ⟨h0, hsteps⟩, hlast⟩
    have hreach : ∀ (k : ℕ) (hk : k ≤ m),
        S.Reachable S.axioms (seq ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [show (⟨0, _⟩ : Fin (m + 1)) = 0 from rfl, h0]
        exact S.reachable_refl _
      | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_lt hk)).tail (hsteps k hk)
    simpa [hlast] using hreach m (le_refl m)
  · intro h
    induction h with
    | refl =>
      exact ⟨0, fun _ ↦ S.axioms, ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨m, seq, ⟨h0, hsteps⟩, hlast⟩
      let seq' : Fin (m + 2) → Set H := fun j ↦
        if hj : j.1 < m + 1 then seq ⟨j.1, hj⟩ else c
      refine ⟨m + 1, seq', ⟨?_, ?_⟩, ?_⟩
      · simp [seq', h0]
      · intro i hi
        by_cases him : i < m
        · have h1 : i < m + 1 := Nat.lt_succ_of_lt him
          have h2 : i + 1 < m + 1 := Nat.succ_lt_succ him
          simpa [seq', h1, h2] using hsteps i him
        · have him_eq : i = m := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt him)
          subst him_eq
          have h1 : i < i + 1 := Nat.lt_succ_self i
          have h2 : ¬ i + 1 < i + 1 := Nat.lt_irrefl _
          simpa [seq', h1, h2, hlast] using hbc
      · simp [seq']

/-- The axiom set `S.axioms` is always a state of derivation. -/
theorem isState_axioms : S.IsState S.axioms :=
  S.isState_iff_reachable.mpr (S.reachable_refl S.axioms)

/-- Any set reachable from a state of derivation is itself a state of derivation. -/
theorem isState_of_reachable {T T' : Set H} (hT : S.IsState T) (h : S.Reachable T T') :
    S.IsState T' :=
  S.isState_iff_reachable.mpr (S.reachable_trans (S.isState_iff_reachable.mp hT) h)

/-- A directed graph structure for the derivation graph `G(H, A, W)` over the derivation states of
`S` (Definition `def:derivationgraph`, `main.tex:339-342`). -/
structure DerivationGraph where
  /-- Directed edges `(T, T')` between derivation states of `S`. -/
  edge : {T : Set H // S.IsState T} → {T : Set H // S.IsState T} → Prop

/-- The canonical derivation graph `G(H, A, W)` whose vertices are derivation states and whose
edges are rewrite transitions (Definition `def:derivationgraph`, `main.tex:339-342`). -/
@[expose]
def derivationGraph : S.DerivationGraph where
  edge u v := S.Step u.1 v.1

/-- Reachability in `S.derivationGraph` coincides with `S.Reachable` on derivation states. -/
theorem derivationGraph_reachable_iff (u v : {T : Set H // S.IsState T}) :
    Relation.ReflTransGen S.derivationGraph.edge u v ↔ S.Reachable u.1 v.1 := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail hstep
  · intro h
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    dsimp only at h
    induction h with
    | refl => exact .refl
    | @tail b c hab hbc ih =>
      have hb : S.IsState b := S.isState_of_reachable hu hab
      exact (ih hb).tail hbc

/-- Consistency of a formula set `T` with a thesis `M` (Definition `def:thesis`,
`main.tex:325-328`). -/
def ConsistentWith (T : Set H) (M : Thesis H) : Prop :=
  T ∈ M

/-- A thesis `M` holds (is a truth) in `S` if from every derivation state `Tᵢ` one can reach a
state `Tⱼ ∈ M` from which every reachable state `Tₖ` remains in `M`
(Definition `def:truth`, `main.tex:348-351`). -/
def Holds (M : Thesis H) : Prop :=
  ∀ Tᵢ, S.IsState Tᵢ →
    ∃ Tⱼ ∈ M, S.Reachable Tᵢ Tⱼ ∧ ∀ Tₖ, S.Reachable Tⱼ Tₖ → Tₖ ∈ M

/-- Equivalent formulation of `S.Holds M` omitting the redundant `Tⱼ ∈ M` (which follows by
reflexivity of `Reachable`). -/
theorem holds_iff {M : Thesis H} :
    S.Holds M ↔
      ∀ Tᵢ, S.IsState Tᵢ → ∃ Tⱼ, S.Reachable Tᵢ Tⱼ ∧ ∀ Tₖ, S.Reachable Tⱼ Tₖ → Tₖ ∈ M := by
  constructor
  · intro h Tᵢ hTᵢ
    obtain ⟨Tⱼ, _, hreach, hstay⟩ := h Tᵢ hTᵢ
    exact ⟨Tⱼ, hreach, hstay⟩
  · intro h Tᵢ hTᵢ
    obtain ⟨Tⱼ, hreach, hstay⟩ := h Tᵢ hTᵢ
    exact ⟨Tⱼ, hstay Tⱼ (S.reachable_refl Tⱼ), hreach, hstay⟩

/-- Truth is upward closed under thesis inclusion (`main.tex:761-763`). -/
theorem holds_mono {M₁ M₂ : Thesis H} (hsub : M₁ ⊆ M₂) (h₁ : S.Holds M₁) : S.Holds M₂ := by
  intro Tᵢ hTᵢ
  obtain ⟨Tⱼ, hTⱼM, hreach, hstay⟩ := h₁ Tᵢ hTᵢ
  exact ⟨Tⱼ, hsub hTⱼM, hreach, fun Tₖ hjk ↦ hsub (hstay Tₖ hjk)⟩

/-- The universal thesis always holds. -/
theorem holds_univ : S.Holds Set.univ := by
  intro Tᵢ _
  exact ⟨Tᵢ, trivial, S.reachable_refl Tᵢ, fun _ _ ↦ trivial⟩

/-- The empty thesis never holds (`main.tex:362`). -/
theorem not_holds_empty : ¬ S.Holds ∅ := by
  intro h
  obtain ⟨Tⱼ, hmem, _, _⟩ := h S.axioms S.isState_axioms
  exact hmem

/-- Conjunction of truths: if `M₁` and `M₂` hold, then `M₁ ∩ M₂` holds
(Lemma `lemma:truth_conjunction`, `main.tex:423-428`). -/
theorem truth_conjunction {M₁ M₂ : Thesis H} (h₁ : S.Holds M₁) (h₂ : S.Holds M₂) :
    S.Holds (M₁ ∩ M₂) := by
  intro Tᵢ hTᵢ
  obtain ⟨Tⱼ, _, hij, hstay₁⟩ := h₁ Tᵢ hTᵢ
  have hTⱼ : S.IsState Tⱼ := S.isState_of_reachable hTᵢ hij
  obtain ⟨Tₖ, hTₖ₂, hjk, hstay₂⟩ := h₂ Tⱼ hTⱼ
  refine ⟨Tₖ, ⟨hstay₁ Tₖ hjk, hTₖ₂⟩, S.reachable_trans hij hjk, fun Tₗ hkl ↦ ?_⟩
  exact ⟨hstay₁ Tₗ (S.reachable_trans hjk hkl), hstay₂ Tₗ hkl⟩

/-- Finite intersection of truths holds. -/
theorem holds_biInter_finset {ι : Type*} (I : Finset ι) {M : ι → Thesis H}
    (hM : ∀ i ∈ I, S.Holds (M i)) : S.Holds (⋂ i ∈ I, M i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using S.holds_univ
  | @insert a s _ ih =>
    have ha : S.Holds (M a) := hM a (Finset.mem_insert_self a s)
    have hs : S.Holds (⋂ i ∈ s, M i) := ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)
    have hconj := S.truth_conjunction ha hs
    refine S.holds_mono ?_ hconj
    intro T ⟨hTa, hTs⟩
    simp only [Set.mem_iInter, Finset.mem_insert] at hTs ⊢
    rintro i (rfl | hi)
    · exact hTa
    · exact hTs i hi

/-- The set of DO theorems of `S`: formulas `t ∈ H` such that `{T | t ∈ T}` holds
(Definition `def:theorem`, `main.tex:357-360`). -/
def theorems : Set H :=
  {t | S.Holds {T | t ∈ T}}

/-- Characterization of DO theoremhood. -/
theorem mem_theorems_iff {t : H} : t ∈ S.theorems ↔ S.Holds {T | t ∈ T} :=
  Iff.rfl

/-- The set of DO anti-theorems of `S`: formulas `t ∈ H` such that `{T | t ∉ T}` holds
(Definition `def:theorem`, `main.tex:357-360`). -/
def antiTheorems : Set H :=
  {t | S.Holds {T | t ∉ T}}

/-- Characterization of DO anti-theoremhood. -/
theorem mem_antiTheorems_iff {t : H} : t ∈ S.antiTheorems ↔ S.Holds {T | t ∉ T} :=
  Iff.rfl

/-- A formula `t ∈ H` is definite if it is either a theorem or an anti-theorem
(Definition `def:theorem`, `main.tex:357-360`). -/
def IsDefinite (t : H) : Prop :=
  t ∈ S.theorems ∨ t ∈ S.antiTheorems

/-- No formula can be both a theorem and an anti-theorem (`main.tex:362`). -/
theorem disjoint_theorems_antiTheorems : Disjoint S.theorems S.antiTheorems := by
  rw [Set.disjoint_left]
  intro t ht hat
  have hconj := S.truth_conjunction ht hat
  have hempty : ({T : Set H | t ∈ T} ∩ {T : Set H | t ∉ T}) = ∅ := by
    ext T
    simp
  rw [hempty] at hconj
  exact S.not_holds_empty hconj

/-! ### 3. The Thesis Defense Game (Section 3.5) -/

/-- A strategy for the Defendant in the three-turn Thesis Defense game
(Definition `def:thesis_defense`, `main.tex:400-409`): given any state `T₁` chosen by the Opponent
on Turn 1, the Defendant moves to a reachable state `response T₁`. -/
structure DefendantStrategy where
  /-- The Defendant's Turn-2 move from `T₁`. -/
  response : Set H → Set H
  /-- Legality: from every reachable state `T₁`, `response T₁` is reachable from `T₁`. -/
  valid : ∀ T₁, S.IsState T₁ → S.Reachable T₁ (response T₁)

/-- A Defendant strategy wins for thesis `M` if, after any legal Turn-1 move `T₁` and any legal
Turn-3 response `T₃` from `response T₁`, we have `T₃ ∈ M`
(Definition `def:thesis_defense`, `main.tex:400-409`). -/
def DefendantStrategy.IsWinning {S : NMFS H} (σ : S.DefendantStrategy) (M : Thesis H) : Prop :=
  ∀ T₁, S.IsState T₁ → ∀ T₃, S.Reachable (σ.response T₁) T₃ → T₃ ∈ M

/-- A strategy for the Opponent in the three-turn Thesis Defense game
(Definition `def:thesis_defense`, `main.tex:400-409`): an opening Turn-1 state `opening` reachable
from `A`, together with a Turn-3 counter-move `counter T₂` from any Defendant move `T₂` reachable
from `opening`. -/
structure OpponentStrategy where
  /-- The Opponent's Turn-1 opening state. -/
  opening : Set H
  /-- Legality of Turn 1: `opening` is reachable from `A`. -/
  opening_valid : S.IsState opening
  /-- The Opponent's Turn-3 response to Defendant's Turn-2 state `T₂`. -/
  counter : Set H → Set H
  /-- Legality of Turn 3: from any `T₂` reachable from `opening`, `counter T₂` is reachable from
  `T₂`. -/
  counter_valid : ∀ T₂, S.Reachable opening T₂ → S.Reachable T₂ (counter T₂)

/-- An Opponent strategy wins against thesis `M` if, against every legal Defendant move `T₂`
reachable from `opening`, the final state `counter T₂` is inconsistent with `M`
(Definition `def:thesis_defense`, `main.tex:400-409`). -/
def OpponentStrategy.IsWinning {S : NMFS H} (τ : S.OpponentStrategy) (M : Thesis H) : Prop :=
  ∀ T₂, S.Reachable τ.opening T₂ → τ.counter T₂ ∉ M

/-- **Theorem `theorem:defence_game`** (`main.tex:411-418`): for any nonmonotonic formal system
`(H, A, W)` and thesis `M`, the following are equivalent:
1. `M` holds in `(H, A, W)`,
2. the Defendant has a winning strategy in the Thesis Defense game,
3. the Opponent has no winning strategy in the Thesis Defense game. -/
theorem theorem_defence_game (M : Thesis H) :
    (S.Holds M ↔ ∃ σ : S.DefendantStrategy, σ.IsWinning M) ∧
    ((∃ σ : S.DefendantStrategy, σ.IsWinning M) ↔ ¬ ∃ τ : S.OpponentStrategy, τ.IsWinning M) := by
  classical
  have h12 : S.Holds M → ∃ σ : S.DefendantStrategy, σ.IsWinning M := by
    intro hM
    refine ⟨⟨fun T₁ ↦ if h : S.IsState T₁ then (hM T₁ h).choose else T₁, fun T₁ hT₁ ↦ ?_⟩, ?_⟩
    · split_ifs
      exact (hM T₁ hT₁).choose_spec.2.1
    · intro T₁ hT₁ T₃ hT₃
      dsimp only at hT₃
      split_ifs at hT₃
      exact (hM T₁ hT₁).choose_spec.2.2 T₃ hT₃
  have h23 : (∃ σ : S.DefendantStrategy, σ.IsWinning M) →
      ¬ ∃ τ : S.OpponentStrategy, τ.IsWinning M := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩
    have h12' : S.Reachable τ.opening (σ.response τ.opening) := σ.valid τ.opening τ.opening_valid
    have h23' : S.Reachable (σ.response τ.opening) (τ.counter (σ.response τ.opening)) :=
      τ.counter_valid _ h12'
    have hmem : τ.counter (σ.response τ.opening) ∈ M := hσ τ.opening τ.opening_valid _ h23'
    exact hτ (σ.response τ.opening) h12' hmem
  have h31 : (¬ ∃ τ : S.OpponentStrategy, τ.IsWinning M) → S.Holds M := by
    intro hno
    by_contra hnot
    rw [S.holds_iff] at hnot
    push Not at hnot
    obtain ⟨T₁, hT₁, hbad⟩ := hnot
    have hex : ∀ T₂, S.Reachable T₁ T₂ → ∃ T₃, S.Reachable T₂ T₃ ∧ T₃ ∉ M := hbad
    let τ : S.OpponentStrategy :=
      { opening := T₁
        opening_valid := hT₁
        counter := fun T₂ ↦ if h : S.Reachable T₁ T₂ then (hex T₂ h).choose else T₂
        counter_valid := fun T₂ hT₂ ↦ by
          split_ifs
          exact (hex T₂ hT₂).choose_spec.1 }
    have hwin : τ.IsWinning M := fun T₂ hT₂ ↦ by
      have hT₂' : S.Reachable T₁ T₂ := hT₂
      change (if h : S.Reachable T₁ T₂ then (hex T₂ h).choose else T₂) ∉ M
      split_ifs
      exact (hex T₂ hT₂').choose_spec.2
    exact hno ⟨τ, hwin⟩
  exact ⟨⟨h12, fun h ↦ h31 (h23 h)⟩, ⟨h23, fun h ↦ h12 (h31 h)⟩⟩

end NMFS

/-! ### 4. Logica as a Nonmonotonic Formal System (Section 3.4) -/

/-- Specification of a Logica program's semantic rewrite structure over a Herbrand base `H`
partitioned by predicate symbols `Pred` (Definition `def:logica-system`, `main.tex:371-379`). -/
structure LogicaProgramSpec (Pred : Type u) (H : Type v) where
  /-- Predicate symbol of each ground atom in the Herbrand base `H`. -/
  predOf : H → Pred
  /-- Extensional database `D ⊆ H`. -/
  edb : Set H
  /-- Set of intensional predicates defined by rules of the program. -/
  idbPreds : Set Pred
  /-- Snapshot evaluation `eval_P(T)` of all rules defining intensional predicate `P`. -/
  evalPred : Pred → Set H → Set H
  /-- Soundness of predicate typing: `evalPred P T` only produces atoms of predicate `P`. -/
  evalPred_pred : ∀ P T h, h ∈ evalPred P T → predOf h = P

namespace LogicaProgramSpec

variable {Pred : Type u} {H : Type v} (L : LogicaProgramSpec Pred H)

/-- Per-predicate rewrite rule `w_P(T) = (T \ {h ∈ T | predOf h = P}) ∪ eval_P(T)`
(Definition `def:logica-system`, `main.tex:377`). -/
def rewritePred (P : Pred) (T : Set H) : Set H :=
  (T \ {h | L.predOf h = P}) ∪ L.evalPred P T

/-- Membership characterization for `L.rewritePred`. -/
theorem mem_rewritePred_iff {P : Pred} {T : Set H} {h : H} :
    h ∈ L.rewritePred P T ↔ (h ∈ T ∧ L.predOf h ≠ P) ∨ h ∈ L.evalPred P T :=
  Iff.rfl

/-- The nonmonotonic formal system `(H, D, {w_P | P ∈ idbPreds})` corresponding to a Logica
program over EDB `D` (Definition `def:logica-system`, `main.tex:371-379`). -/
def toNMFS : NMFS H where
  axioms := L.edb
  rules := L.rewritePred '' L.idbPreds

/-- The axioms of `L.toNMFS` are `L.edb`. -/
@[simp]
theorem toNMFS_axioms : L.toNMFS.axioms = L.edb := by
  rfl

/-- The rewrite rules of `L.toNMFS` are `{L.rewritePred P | P ∈ L.idbPreds}`. -/
theorem mem_toNMFS_rules_iff {w : Set H → Set H} :
    w ∈ L.toNMFS.rules ↔ ∃ P ∈ L.idbPreds, L.rewritePred P = w := by
  rfl

/-- Applying `w_P` leaves all atoms of predicates `Q ≠ P` unchanged (`main.tex:377`). -/
theorem mem_rewritePred_of_ne {P : Pred} {T : Set H} {h : H} (hne : L.predOf h ≠ P) :
    h ∈ L.rewritePred P T ↔ h ∈ T := by
  constructor
  · rintro (⟨hT, _⟩ | heval)
    · exact hT
    · exact absurd (L.evalPred_pred P T h heval) hne
  · intro hT
    exact Or.inl ⟨hT, hne⟩

/-- Applying `w_P` replaces all `P`-atoms with `evalPred P T` (`main.tex:377`). -/
theorem mem_rewritePred_of_eq {P : Pred} {T : Set H} {h : H} (heq : L.predOf h = P) :
    h ∈ L.rewritePred P T ↔ h ∈ L.evalPred P T := by
  constructor
  · rintro (⟨_, hne⟩ | heval)
    · exact absurd heq hne
    · exact heval
  · intro heval
    exact Or.inr heval

/-- Every EDB fact whose predicate is not intensional persists across all derivation states
(`main.tex:377`). -/
theorem edb_mem_of_isState (hdisj : ∀ h ∈ L.edb, L.predOf h ∉ L.idbPreds)
    {T : Set H} (hT : L.toNMFS.IsState T) {h : H} (hh : h ∈ L.edb) : h ∈ T := by
  have hreach := L.toNMFS.isState_iff_reachable.mp hT
  clear hT
  induction hreach with
  | refl => exact hh
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨w, ⟨P, hP, rfl⟩, rfl⟩
    have hne : L.predOf h ≠ P := fun heq ↦ hdisj h hh (heq ▸ hP)
    exact (L.mem_rewritePred_of_ne hne).mpr ih

end LogicaProgramSpec

/-! ### 5. Predicate-Level Aggregation Rules & Formal Logica Syntax (Section 2 & Appendix A) -/

/-- A rule with predicate-level function value aggregation
`P(t₁, ..., tₙ) ⊙= e :- Body(...)` (Section 2, Definition 1, `main.tex:216-220`), where `agg`
maps finite multisets of candidate values to a single aggregated value. -/
structure AggRule (Pred : Type u) (Val : Type v) where
  /-- Head predicate name `P`. -/
  headPred : Pred
  /-- Key arity `n` of `(t₁, ..., tₙ)`. -/
  keyArity : ℕ
  /-- Aggregation operator `⊙ : Multiset Val → Val`. -/
  agg : Multiset Val → Val
  /-- Candidate values `(k, e)` produced by rule instantiations satisfying `Body` in state `T`. -/
  bodyCandidates : Set (Pred × List Val) → (Fin keyArity → Val) → Multiset Val

/-- Snapshot evaluation of a predicate-level aggregation rule: for each key tuple `k` with a
nonempty multiset of candidate values, produces `(headPred, List.ofFn k ++ [agg candidates])`. -/
def AggRule.eval {Pred : Type u} {Val : Type v} (r : AggRule Pred Val)
    (T : Set (Pred × List Val)) : Set (Pred × List Val) :=
  {a | ∃ k : Fin r.keyArity → Val,
    r.bodyCandidates T k ≠ 0 ∧ a = (r.headPred, List.ofFn k ++ [r.agg (r.bodyCandidates T k)])}

/-- Formal numbers in Logica syntax: integers and decimal reals
(Appendix A, Definition S1, `main.tex:1030-1036`). -/
inductive LogicaNumber where
  /-- An integer literal. -/
  | int (z : ℤ)
  /-- A decimal real literal `mantissa * 10^(-scale)`. -/
  | decimal (mantissa : ℤ) (scale : ℕ)
  deriving DecidableEq, Repr

/-- Arithmetic binary operators `{+, -, *, /, ^}` in Logica expressions
(Appendix A, Definition S4, `main.tex:1059-1061`). -/
inductive LogicaArithOp where
  /-- Addition `+`. -/
  | add
  /-- Subtraction `-`. -/
  | sub
  /-- Multiplication `*`. -/
  | mul
  /-- Division `/`. -/
  | div
  /-- Exponentiation `^`. -/
  | pow
  deriving DecidableEq, Repr

/-- Comparison operators `{=, ≠, <, >, ≤, ≥}` in Logica propositions
(Appendix A, Definition S6, `main.tex:1092-1096`). -/
inductive LogicaCmpOp where
  /-- Equality / unification `=`. -/
  | eq
  /-- Inequality `≠`. -/
  | ne
  /-- Strict less-than `<`. -/
  | lt
  /-- Strict greater-than `>`. -/
  | gt
  /-- Less-than-or-equal `≤`. -/
  | le
  /-- Greater-than-or-equal `≥`. -/
  | ge
  deriving DecidableEq, Repr

/-- Standard aggregation operators in Logica syntax
(Appendix A, Definition S5 `def:agg-expr`, `main.tex:1074-1086`). -/
inductive LogicaAggOp where
  /-- Summation `Sum` / `+=`. -/
  | sum
  /-- Counting `Count`. -/
  | count
  /-- Minimum `Min`. -/
  | min
  /-- Maximum `Max`. -/
  | max
  /-- List aggregation `List`. -/
  | list
  /-- Custom named aggregation operator. -/
  | custom (name : String)
  deriving DecidableEq, Repr

/- Mutual inductive formal syntax of Logica literals, expressions, aggregating expressions, and
propositions (Appendix A, Definitions S2–S6, `main.tex:1038-1105`). -/
mutual
  /-- Literals in Logica (Definition S3, `main.tex:1043-1052`). -/
  inductive LogicaLiteral where
    /-- A numeric literal. -/
    | num (n : LogicaNumber)
    /-- A string literal (Definition S2). -/
    | str (s : String)
    /-- The `nil` literal. -/
    | nil
    /-- A predicate name literal. -/
    | predName (name : String)
    /-- A list literal `[e₁, ..., eₙ]`. -/
    | list (elems : List LogicaExpr)

  /-- Expressions in Logica (Definition S4, `main.tex:1054-1066`). -/
  inductive LogicaExpr where
    /-- A literal expression. -/
    | lit (l : LogicaLiteral)
    /-- A variable identifier. -/
    | var (name : String)
    /-- Binary arithmetic expression `e₁ op e₂`. -/
    | arith (op : LogicaArithOp) (lhs rhs : LogicaExpr)
    /-- Predicate call expression `P(e₁, ..., eₙ)`. -/
    | predCall (pred : String) (args : List LogicaExpr)
    /-- Aggregating expression `Agg{e :- φ}`. -/
    | agg (a : LogicaAggExpr)

  /-- Aggregating expression `Agg{e :- φ}` (Definition S5 `def:agg-expr`, `main.tex:1074-1086`). -/
  inductive LogicaAggExpr where
    /-- Constructor `Agg{expr :- body}`. -/
    | mk (op : LogicaAggOp) (expr : LogicaExpr) (body : LogicaProp)

  /-- Propositions in Logica (Definition S6, `main.tex:1088-1105`). -/
  inductive LogicaProp where
    /-- Truth constant (for omitted rule bodies, `main.tex:1122`). -/
    | true
    /-- Predicate call proposition `P(e₁, ..., eₙ)`. -/
    | predCall (pred : String) (args : List LogicaExpr)
    /-- Comparison `e₁ op e₂`. -/
    | cmp (op : LogicaCmpOp) (lhs rhs : LogicaExpr)
    /-- List membership test `e in E`. -/
    | mem (elem listExpr : LogicaExpr)
    /-- Negation `not φ`. -/
    | not (p : LogicaProp)
    /-- Conjunction `φ₁ ∧ φ₂`. -/
    | and (lhs rhs : LogicaProp)
end

/-- Signature of a predicate in a Logica program (arity, functional/relational kind, and optional
aggregation operator; Appendix A, Definition S8, `main.tex:1127-1136`). -/
inductive LogicaPredSig where
  /-- Relational predicate `P(e₁, ..., eₙ)`. -/
  | relational (arity : ℕ)
  /-- Functional predicate `P(e₁, ..., eₙ) = e`. -/
  | functional (arity : ℕ)
  /-- Aggregated functional predicate `P(e₁, ..., eₙ) ⊙= e`. -/
  | aggregated (arity : ℕ) (op : LogicaAggOp)
  deriving DecidableEq, Repr

/-- A rule in a Logica program: relational, functional, or aggregated functional
(Appendix A, Definition S7, `main.tex:1107-1125`). -/
inductive LogicaRule where
  /-- Relational rule `P(e₁, ..., eₙ) :- φ`. -/
  | relational (pred : String) (args : List LogicaExpr) (body : LogicaProp)
  /-- Functional rule `P(e₁, ..., eₙ) = e :- φ`. -/
  | functional (pred : String) (args : List LogicaExpr) (val : LogicaExpr) (body : LogicaProp)
  /-- Aggregated functional rule `P(e₁, ..., eₙ) ⊙= e :- φ`. -/
  | aggregated (pred : String) (args : List LogicaExpr) (op : LogicaAggOp)
      (val : LogicaExpr) (body : LogicaProp)

/-- Head predicate name of a `LogicaRule`. -/
def LogicaRule.headPred : LogicaRule → String
  | .relational p _ _ => p
  | .functional p _ _ _ => p
  | .aggregated p _ _ _ _ => p

/-- Predicate signature of a `LogicaRule`. -/
def LogicaRule.signature : LogicaRule → LogicaPredSig
  | .relational _ args _ => .relational args.length
  | .functional _ args _ _ => .functional args.length
  | .aggregated _ args op _ _ => .aggregated args.length op

/-- A Logica program: a finite list of rules in which all rules defining the same predicate share
the same signature (Appendix A, Definition S8, `main.tex:1127-1136`). -/
structure LogicaProgram where
  /-- Finite collection of rules. -/
  rules : List LogicaRule
  /-- Signature consistency across rules sharing a head predicate. -/
  sig_consistent : ∀ r₁ ∈ rules, ∀ r₂ ∈ rules,
    r₁.headPred = r₂.headPred → r₁.signature = r₂.signature

end Papers.arxiv_2606_02926
