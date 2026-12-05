module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Costa Martins, Tim Willemse,
   "Minimal and Canonical Quotients for Simulation Equivalences", arXiv:2606.21450,
   https://arxiv.org/abs/2606.21450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Preliminaries for Minimal and Canonical Quotients for Simulation Equivalences

This module formalizes Section 2 (Preliminaries) of Eduardo Costa Martins and Tim A. C. Willemse,
"Minimal and Canonical Quotients for Simulation Equivalences" (`arXiv:2606.21450`).

We build directly on `Cslib.LTS`, `Cslib.HasTau`, `Cslib.LTS.τSTr`, `Cslib.LTS.STr`,
`Cslib.LTS.saturate`, `Cslib.LTS.IsSimulation`, `Cslib.LTS.CanReach`, and
`Cslib.LTS.WeakBisimilarity`.

## Main definitions

* `Papers.arxiv_2606_21450.PointedLTS`: a labelled transition system with an initial state,
  extending `Cslib.LTS`.
* `Papers.arxiv_2606_21450.SimKind`: parameter `x ∈ {S, CS}` selecting weak simulation
  or coupled simulation.
* `Papers.arxiv_2606_21450.IsWeakSimulation`, `IsCoupledSimulation`, `IsSim`:
  weak and coupled simulation relations on a `Cslib.LTS`.
* `Papers.arxiv_2606_21450.SimPreorder`, `SimEquiv`, `SimStrict`: the greatest `x`-simulation
  preorder `⊑_x`, its induced equivalence `≡_x`, and its strict part `⊏_x`.
* `Papers.arxiv_2606_21450.disjointUnion`, `LTSEquiv`: disjoint union of LTSs and equivalence
  `L ≡_x L'` of pointed LTSs.
* `Papers.arxiv_2606_21450.IsInert`, `NoInert`, `IsQuotient`, `IsIso`, `SizeLe`, `IsMinimal`.
* `Papers.arxiv_2606_21450.PointedLTS.reachableSubLTS`: restriction to states reachable from the
  initial state.

## Main results

* `isSim_simPreorder`, `simPreorder_refl`, `simPreorder_trans`, `simEquiv_equivalence`:
  `⊑_x` is the greatest `x`-simulation and a preorder; `≡_x` is an equivalence relation.
* `ltsEquiv_refl`, `ltsEquiv_symm`, `ltsEquiv_trans`: `L ≡_x L'` is an equivalence relation.
* `weakBisimilarity_implies_simEquiv`: weak bisimilarity refines `≡_x`.
* `reachableSubLTS_state_equiv`, `reachableSubLTS_ltsEquiv`: removing unreachable states
  preserves per-state equivalence, quotient status, and absence of inert transitions.
-/

public section

namespace Papers.arxiv_2606_21450

open Cslib Cslib.LTS

universe u v w

/-! ### Pointed Labelled Transition Systems -/

/-- A labelled transition system `L = ⟨S, A_τ, →, ι⟩` with a distinguished initial state `init`,
extending `Cslib.LTS`. (Definition: Labelled Transition System, `main.tex:351-359`.) -/
@[ext]
structure PointedLTS (State : Type u) (Label : Type v) extends Cslib.LTS State Label where
  /-- The initial state `ι ∈ S`. -/
  init : State

namespace PointedLTS

variable {State : Type u} {State' : Type w} {Label : Type v}

/-- The set of transitions `{(p, α, q) | p →^α q}` of a pointed LTS. -/
def trSet (L : PointedLTS State Label) : Set (State × Label × State) :=
  {t | L.Tr t.1 t.2.1 t.2.2}

theorem mem_trSet_iff (L : PointedLTS State Label) {t : State × Label × State} :
    t ∈ L.trSet ↔ L.Tr t.1 t.2.1 t.2.2 := by
  rfl

/-- An LTS has finitely many states and finitely many transitions (`main.tex:361`). -/
structure IsFinite (L : PointedLTS State Label) : Prop where
  /-- The state space is finite. -/
  finite_state : Finite State
  /-- The transition relation is finite. -/
  finite_tr : L.trSet.Finite

/-- Add a set `Y` of transitions to `L`: `L ∪ Y` (`main.tex:372`). -/
def addTransitions (L : PointedLTS State Label) (Y : Set (State × Label × State)) :
    PointedLTS State Label where
  Tr p α q := L.Tr p α q ∨ (p, α, q) ∈ Y
  init := L.init

/-- Remove a set `Y` of transitions from `L`: `L \ Y` (`main.tex:373`). -/
def removeTransitions (L : PointedLTS State Label) (Y : Set (State × Label × State)) :
    PointedLTS State Label where
  Tr p α q := L.Tr p α q ∧ (p, α, q) ∉ Y
  init := L.init

@[simp]
theorem addTransitions_init (L : PointedLTS State Label) (Y : Set (State × Label × State)) :
    (L.addTransitions Y).init = L.init := by
  rfl

theorem addTransitions_tr_iff (L : PointedLTS State Label) (Y : Set (State × Label × State))
    {p q : State} {α : Label} :
    (L.addTransitions Y).Tr p α q ↔ L.Tr p α q ∨ (p, α, q) ∈ Y := by
  rfl

@[simp]
theorem removeTransitions_init (L : PointedLTS State Label) (Y : Set (State × Label × State)) :
    (L.removeTransitions Y).init = L.init := by
  rfl

theorem removeTransitions_tr_iff (L : PointedLTS State Label) (Y : Set (State × Label × State))
    {p q : State} {α : Label} :
    (L.removeTransitions Y).Tr p α q ↔ L.Tr p α q ∧ (p, α, q) ∉ Y := by
  rfl

theorem addTransitions_trSet (L : PointedLTS State Label) (Y : Set (State × Label × State)) :
    (L.addTransitions Y).trSet = L.trSet ∪ Y := by
  rfl

theorem removeTransitions_trSet (L : PointedLTS State Label) (Y : Set (State × Label × State)) :
    (L.removeTransitions Y).trSet = L.trSet \ Y := by
  rfl

theorem IsFinite.addTransitions {L : PointedLTS State Label} (hL : L.IsFinite)
    {Y : Set (State × Label × State)} (hY : Y.Finite) :
    (L.addTransitions Y).IsFinite where
  finite_state := hL.finite_state
  finite_tr := hL.finite_tr.union hY

theorem IsFinite.removeTransitions {L : PointedLTS State Label} (hL : L.IsFinite)
    (Y : Set (State × Label × State)) :
    (L.removeTransitions Y).IsFinite where
  finite_state := hL.finite_state
  finite_tr := hL.finite_tr.sdiff

/-- Number of states `|S|` of `L`. -/
noncomputable def stateCount (_ : PointedLTS State Label) : ℕ :=
  Nat.card State

/-- Number of transitions `|→|` of `L`. -/
noncomputable def trCount (L : PointedLTS State Label) : ℕ :=
  L.trSet.ncard

theorem stateCount_eq_natCard (L : PointedLTS State Label) :
    L.stateCount = Nat.card State := by
  rfl

theorem trCount_eq_ncard (L : PointedLTS State Label) :
    L.trCount = L.trSet.ncard := by
  rfl

/-- Lexicographic size ordering `|L| ≤ |L'|` (`main.tex:449-456`). -/
def SizeLe (L : PointedLTS State Label) (L' : PointedLTS State' Label) : Prop :=
  L.stateCount < L'.stateCount ∨
    (L.stateCount = L'.stateCount ∧ L.trCount ≤ L'.trCount)

theorem sizeLe_iff (L : PointedLTS State Label) (L' : PointedLTS State' Label) :
    L.SizeLe L' ↔
      L.stateCount < L'.stateCount ∨
        (L.stateCount = L'.stateCount ∧ L.trCount ≤ L'.trCount) := by
  rfl

theorem addTransitions_stateCount (L : PointedLTS State Label)
    (Y : Set (State × Label × State)) :
    (L.addTransitions Y).stateCount = L.stateCount := by
  rfl

theorem removeTransitions_stateCount (L : PointedLTS State Label)
    (Y : Set (State × Label × State)) :
    (L.removeTransitions Y).stateCount = L.stateCount := by
  rfl

theorem SizeLe.refl (L : PointedLTS State Label) : L.SizeLe L :=
  Or.inr ⟨rfl, le_rfl⟩

theorem SizeLe.trans {State'' : Type*} {L₁ : PointedLTS State Label}
    {L₂ : PointedLTS State' Label} {L₃ : PointedLTS State'' Label}
    (h₁₂ : L₁.SizeLe L₂) (h₂₃ : L₂.SizeLe L₃) : L₁.SizeLe L₃ := by
  rcases h₁₂ with hlt | ⟨heq, htr⟩
  · rcases h₂₃ with hlt' | ⟨heq', _⟩
    · exact Or.inl (lt_trans hlt hlt')
    · exact Or.inl (heq' ▸ hlt)
  · rcases h₂₃ with hlt' | ⟨heq', htr'⟩
    · exact Or.inl (heq ▸ hlt')
    · exact Or.inr ⟨heq.trans heq', le_trans htr htr'⟩

theorem SizeLe.of_same_states {L₁ L₂ : PointedLTS State Label}
    (h : L₁.trCount ≤ L₂.trCount) : L₁.SizeLe L₂ :=
  Or.inr ⟨rfl, h⟩

/-- Reindexing a pointed LTS along a state equivalence `e : State ≃ State'`. -/
def reindex (L : PointedLTS State Label) (e : State ≃ State') : PointedLTS State' Label where
  Tr p α q := L.Tr (e.symm p) α (e.symm q)
  init := e L.init

@[simp]
theorem reindex_init (L : PointedLTS State Label) (e : State ≃ State') :
    (L.reindex e).init = e L.init := by
  rfl

theorem reindex_tr_iff (L : PointedLTS State Label) (e : State ≃ State')
    {p q : State'} {α : Label} :
    (L.reindex e).Tr p α q ↔ L.Tr (e.symm p) α (e.symm q) := by
  rfl

theorem IsFinite.reindex {L : PointedLTS State Label} (hL : L.IsFinite) (e : State ≃ State') :
    (L.reindex e).IsFinite where
  finite_state := have := hL.finite_state; Finite.of_equiv State e
  finite_tr := by
    have hEq : (L.reindex e).trSet =
        (fun t : State × Label × State => (e t.1, t.2.1, e t.2.2)) '' L.trSet := by
      ext ⟨p, α, q⟩
      simp only [trSet, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, reindex_tr_iff]
      constructor
      · intro h
        exact ⟨e.symm p, α, e.symm q, h, by simp⟩
      · rintro ⟨p', α', q', h, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        simpa using h
    rw [hEq]
    exact hL.finite_tr.image _

/-- Lift a pointed LTS to a higher universe via `ULift`. -/
def ulift (L : PointedLTS State Label) : PointedLTS (ULift.{w} State) Label :=
  L.reindex Equiv.ulift.symm

theorem IsFinite.ulift {L : PointedLTS State Label} (hL : L.IsFinite) :
    (L.ulift : PointedLTS (ULift.{w} State) Label).IsFinite :=
  hL.reindex Equiv.ulift.symm

/-- Isomorphism `L ~ L'` of pointed LTSs (`main.tex:438-445`). -/
structure Iso (L : PointedLTS State Label) (L' : PointedLTS State' Label) where
  /-- Bijection between state spaces. -/
  toEquiv : State ≃ State'
  /-- Preservation of the initial state. -/
  map_init : toEquiv L.init = L'.init
  /-- Preservation and reflection of strong transitions. -/
  map_tr_iff : ∀ p α q, L.Tr p α q ↔ L'.Tr (toEquiv p) α (toEquiv q)

/-- Two pointed LTSs are isomorphic (`L ~ L'`). -/
def IsIso (L : PointedLTS State Label) (L' : PointedLTS State' Label) : Prop :=
  Nonempty (Iso L L')

theorem isIso_iff (L : PointedLTS State Label) (L' : PointedLTS State' Label) :
    IsIso L L' ↔ Nonempty (Iso L L') := by
  rfl

/-- Reflexivity of LTS isomorphism. -/
def Iso.refl (L : PointedLTS State Label) : Iso L L where
  toEquiv := Equiv.refl State
  map_init := rfl
  map_tr_iff _ _ _ := Iff.rfl

/-- Symmetry of LTS isomorphism. -/
def Iso.symm {L : PointedLTS State Label} {L' : PointedLTS State' Label}
    (f : Iso L L') : Iso L' L where
  toEquiv := f.toEquiv.symm
  map_init := by rw [← f.map_init, Equiv.symm_apply_apply]
  map_tr_iff p α q := by
    have h := f.map_tr_iff (f.toEquiv.symm p) α (f.toEquiv.symm q)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Transitivity of LTS isomorphism. -/
def Iso.trans {State'' : Type*} {L₁ : PointedLTS State Label}
    {L₂ : PointedLTS State' Label} {L₃ : PointedLTS State'' Label}
    (f : Iso L₁ L₂) (g : Iso L₂ L₃) : Iso L₁ L₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_init := by simp [f.map_init, g.map_init]
  map_tr_iff p α q := (f.map_tr_iff p α q).trans (g.map_tr_iff _ α _)

theorem IsIso.refl (L : PointedLTS State Label) : IsIso L L := ⟨Iso.refl L⟩

theorem IsIso.symm {L : PointedLTS State Label} {L' : PointedLTS State' Label}
    (h : IsIso L L') : IsIso L' L := h.map Iso.symm

theorem IsIso.trans {State'' : Type*} {L₁ : PointedLTS State Label}
    {L₂ : PointedLTS State' Label} {L₃ : PointedLTS State'' Label}
    (h₁ : IsIso L₁ L₂) (h₂ : IsIso L₂ L₃) : IsIso L₁ L₃ :=
  ⟨h₁.some.trans h₂.some⟩

theorem Iso.stateCount_eq {L : PointedLTS State Label} {L' : PointedLTS State' Label}
    (f : Iso L L') : L.stateCount = L'.stateCount :=
  Nat.card_congr f.toEquiv

theorem Iso.trCount_eq {L : PointedLTS State Label} {L' : PointedLTS State' Label}
    (f : Iso L L') : L.trCount = L'.trCount := by
  let g : State × Label × State ≃ State' × Label × State' :=
    Equiv.prodCongr f.toEquiv (Equiv.prodCongr (Equiv.refl Label) f.toEquiv)
  have hImg : g '' L.trSet = L'.trSet := by
    ext ⟨p', α', q'⟩
    simp only [Set.mem_image, trSet, Set.mem_ofPred_eq, Prod.exists, g, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply]
    constructor
    · rintro ⟨p, α, q, htr, h⟩
      rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact (f.map_tr_iff p α q).mp htr
    · intro htr
      refine ⟨f.toEquiv.symm p', α', f.toEquiv.symm q', ?_, by simp⟩
      exact (f.map_tr_iff _ _ _).mpr (by simpa using htr)
  rw [trCount, trCount, ← hImg, Set.ncard_image_of_injective _ g.injective]

theorem IsIso.sizeLe {L : PointedLTS State Label} {L' : PointedLTS State' Label}
    (h : IsIso L L') : L.SizeLe L' := by
  obtain ⟨f⟩ := h
  exact Or.inr ⟨f.stateCount_eq, f.trCount_eq.le⟩

/-- Reindexing along `e` yields an isomorphic pointed LTS. -/
def reindexIso (L : PointedLTS State Label) (e : State ≃ State') : Iso L (L.reindex e) where
  toEquiv := e
  map_init := rfl
  map_tr_iff p α q := by simp [reindex_tr_iff]

/-- Lifting a pointed LTS to a higher universe yields an isomorphic pointed LTS. -/
def uliftIso (L : PointedLTS State Label) :
    Iso L (L.ulift : PointedLTS (ULift.{w} State) Label) :=
  L.reindexIso Equiv.ulift.symm

/-- Every reachable state of `L` (`Cslib.LTS.CanReach L.toLTS L.init s`). -/
def AllReachable (L : PointedLTS State Label) : Prop :=
  ∀ s : State, L.toLTS.CanReach L.init s

theorem allReachable_iff (L : PointedLTS State Label) :
    L.AllReachable ↔ ∀ s : State, L.toLTS.CanReach L.init s := by
  rfl

/-- The sub-LTS restricted to states reachable from `L.init` (via `Cslib.LTS.generatedBy`). -/
def reachableSubLTS (L : PointedLTS State Label) :
    PointedLTS {s : State // L.toLTS.CanReach L.init s} Label where
  toLTS := L.toLTS.generatedBy L.init
  init := ⟨L.init, CanReach.refl L.toLTS L.init⟩

@[simp]
theorem reachableSubLTS_init (L : PointedLTS State Label) :
    L.reachableSubLTS.init = ⟨L.init, CanReach.refl L.toLTS L.init⟩ := by
  rfl

theorem reachableSubLTS_tr_iff (L : PointedLTS State Label)
    {p q : {s : State // L.toLTS.CanReach L.init s}} {α : Label} :
    L.reachableSubLTS.Tr p α q ↔ L.Tr p.1 α q.1 :=
  ⟨fun h => h.2.2, fun h => ⟨p.2, q.2, h⟩⟩

theorem reachableSubLTS_allReachable (L : PointedLTS State Label) :
    L.reachableSubLTS.AllReachable := by
  rintro ⟨s, hs⟩
  obtain ⟨μs, hmtr⟩ := hs
  refine ⟨μs, ?_⟩
  have aux : ∀ {s₁ s₂ : State} {μs : List Label}
      (h₁ : L.toLTS.CanReach L.init s₁) (h₂ : L.toLTS.CanReach L.init s₂)
      (hm : L.toLTS.MTr s₁ μs s₂),
      L.reachableSubLTS.toLTS.MTr ⟨s₁, h₁⟩ μs ⟨s₂, h₂⟩ := by
    intro s₁ s₂ μs h₁ h₂ hm
    induction hm with
    | refl => exact MTr.refl
    | @stepL a μ b μs' c htr hrest ih =>
      have hb : L.toLTS.CanReach L.init b := by
        obtain ⟨νs, hν⟩ := h₁
        exact ⟨νs ++ [μ], hν.stepR _ htr⟩
      exact MTr.stepL ((reachableSubLTS_tr_iff L).mpr htr) (ih hb h₂)
  exact aux (CanReach.refl L.toLTS L.init) ⟨μs, hmtr⟩ hmtr

theorem IsFinite.reachableSubLTS {L : PointedLTS State Label} (hL : L.IsFinite) :
    L.reachableSubLTS.IsFinite where
  finite_state := have := hL.finite_state; inferInstance
  finite_tr := by
    let emb : ({s : State // L.toLTS.CanReach L.init s} × Label ×
        {s : State // L.toLTS.CanReach L.init s}) → State × Label × State :=
      fun t => (t.1.1, t.2.1, t.2.2.1)
    have hinj : Function.Injective emb := by
      rintro ⟨⟨p₁, _⟩, α₁, ⟨q₁, _⟩⟩ ⟨⟨p₂, _⟩, α₂, ⟨q₂, _⟩⟩ h
      simp only [emb, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    have hsub : emb '' L.reachableSubLTS.trSet ⊆ L.trSet := by
      rintro _ ⟨⟨p, α, q⟩, htr, rfl⟩
      exact (reachableSubLTS_tr_iff L).mp htr
    exact (hL.finite_tr.subset hsub).of_finite_image hinj.injOn

theorem reachableSubLTS_stateCount_le {L : PointedLTS State Label} (hL : L.IsFinite) :
    L.reachableSubLTS.stateCount ≤ L.stateCount := by
  have := hL.finite_state
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem reachableSubLTS_stateCount_eq_iff_allReachable {L : PointedLTS State Label}
    (hL : L.IsFinite) :
    L.reachableSubLTS.stateCount = L.stateCount ↔ L.AllReachable := by
  classical
  have := hL.finite_state
  have hfin : Fintype State := Fintype.ofFinite State
  constructor
  · intro heq s
    have hcard : Fintype.card {x : State // L.toLTS.CanReach L.init x} = Fintype.card State := by
      simpa [stateCount, Nat.card_eq_fintype_card] using heq
    have hbij : Function.Bijective
        (Subtype.val : {x : State // L.toLTS.CanReach L.init x} → State) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := hbij.2 s
    exact hx
  · intro hall
    exact Nat.card_congr ⟨Subtype.val, fun s => ⟨s, hall s⟩, fun _ => rfl, fun _ => rfl⟩

/-- When all states of `L` are reachable, `L.reachableSubLTS` is isomorphic to `L`. -/
def reachableSubLTSIsoOfAllReachable {L : PointedLTS State Label} (h : L.AllReachable) :
    Iso L.reachableSubLTS L where
  toEquiv := ⟨Subtype.val, fun s => ⟨s, h s⟩, fun _ => rfl, fun _ => rfl⟩
  map_init := rfl
  map_tr_iff _ _ _ := reachableSubLTS_tr_iff L

end PointedLTS

/-! ### Weak and Coupled Simulation Preorders and Equivalences -/

/-- Parameter `x ∈ {S, CS}` selecting weak simulation (`weakSim`) or coupled simulation
(`coupledSim`) (`main.tex:416`). -/
inductive SimKind where
  /-- Weak simulation (`x = S`). -/
  | weakSim
  /-- Coupled simulation (`x = CS`). -/
  | coupledSim
  deriving DecidableEq, Repr

section Simulations

variable {State : Type u} {State₁ State₂ : Type u} {Label : Type v} [HasTau Label]

/-- Weak simulation relation on `lts`: a binary relation `R` satisfying the simulation condition
`p →^α p' → ∃ q', q ⇒^α q' ∧ R p' q'`, defined directly via `Cslib.LTS.IsSimulation` and
`Cslib.LTS.saturate` (`main.tex:390-398`). -/
def IsWeakSimulation (lts : Cslib.LTS State Label) (R : State → State → Prop) : Prop :=
  IsSimulation lts lts.saturate R

theorem isWeakSimulation_iff (lts : Cslib.LTS State Label) (R : State → State → Prop) :
    IsWeakSimulation lts R ↔ IsSimulation lts lts.saturate R := by
  rfl

theorem IsWeakSimulation.saturate_left {lts : Cslib.LTS State Label} {R : State → State → Prop}
    (h : IsWeakSimulation lts R) : IsSimulation lts.saturate lts.saturate R :=
  h.isSimulation_saturate_left

theorem IsWeakSimulation.step {lts : Cslib.LTS State Label} {R : State → State → Prop}
    (h : IsWeakSimulation lts R) {p q p' : State} {α : Label}
    (hpq : R p q) (htr : lts.Tr p α p') : ∃ q', lts.STr q α q' ∧ R p' q' :=
  h hpq α p' htr

/-- Coupled simulation relation on `lts`: a weak simulation additionally satisfying the coupling
condition `R p q → ∃ q', q ⇒^τ q' ∧ R q' p` (`main.tex:406-412`). -/
def IsCoupledSimulation (lts : Cslib.LTS State Label) (R : State → State → Prop) : Prop :=
  IsWeakSimulation lts R ∧ ∀ ⦃p q⦄, R p q → ∃ q', lts.τSTr q q' ∧ R q' p

theorem isCoupledSimulation_iff (lts : Cslib.LTS State Label) (R : State → State → Prop) :
    IsCoupledSimulation lts R ↔
      IsWeakSimulation lts R ∧ ∀ ⦃p q⦄, R p q → ∃ q', lts.τSTr q q' ∧ R q' p := by
  rfl

/-- An `x`-simulation on `lts`: a weak simulation when `x = .weakSim` and a coupled simulation
when `x = .coupledSim` (`main.tex:416`). -/
def IsSim (lts : Cslib.LTS State Label) (x : SimKind) (R : State → State → Prop) : Prop :=
  match x with
  | .weakSim => IsWeakSimulation lts R
  | .coupledSim => IsCoupledSimulation lts R

theorem isSim_weakSim_iff (lts : Cslib.LTS State Label) (R : State → State → Prop) :
    IsSim lts .weakSim R ↔ IsWeakSimulation lts R := by
  rfl

theorem isSim_coupledSim_iff (lts : Cslib.LTS State Label) (R : State → State → Prop) :
    IsSim lts .coupledSim R ↔ IsCoupledSimulation lts R := by
  rfl

theorem IsSim.isWeakSimulation {lts : Cslib.LTS State Label} {x : SimKind}
    {R : State → State → Prop} (hR : IsSim lts x R) : IsWeakSimulation lts R := by
  cases x with
  | weakSim => exact hR
  | coupledSim => exact hR.1

theorem IsSim.coupling {lts : Cslib.LTS State Label} {R : State → State → Prop}
    (hR : IsSim lts .coupledSim R) {p q : State} (hpq : R p q) :
    ∃ q', lts.τSTr q q' ∧ R q' p :=
  hR.2 hpq

/-- The `x`-simulation preorder `p ⊑_x q`: there exists an `x`-simulation relating `p` and `q`
(`main.tex:395, 411, 416`). -/
def SimPreorder (lts : Cslib.LTS State Label) (x : SimKind) (p q : State) : Prop :=
  ∃ R : State → State → Prop, IsSim lts x R ∧ R p q

theorem simPreorder_iff (lts : Cslib.LTS State Label) (x : SimKind) (p q : State) :
    SimPreorder lts x p q ↔ ∃ R : State → State → Prop, IsSim lts x R ∧ R p q := by
  rfl

/-- The `x`-simulation equivalence `p ≡_x q`: `p ⊑_x q ∧ q ⊑_x p` (`main.tex:418`). -/
def SimEquiv (lts : Cslib.LTS State Label) (x : SimKind) (p q : State) : Prop :=
  SimPreorder lts x p q ∧ SimPreorder lts x q p

theorem simEquiv_iff (lts : Cslib.LTS State Label) (x : SimKind) (p q : State) :
    SimEquiv lts x p q ↔ SimPreorder lts x p q ∧ SimPreorder lts x q p := by
  rfl

theorem SimEquiv.le {lts : Cslib.LTS State Label} {x : SimKind} {p q : State}
    (h : SimEquiv lts x p q) : SimPreorder lts x p q := h.1

theorem SimEquiv.ge {lts : Cslib.LTS State Label} {x : SimKind} {p q : State}
    (h : SimEquiv lts x p q) : SimPreorder lts x q p := h.2

/-- The strict `x`-simulation order `p ⊏_x q`: `p ⊑_x q ∧ ¬ q ⊑_x p` (`main.tex:419`). -/
def SimStrict (lts : Cslib.LTS State Label) (x : SimKind) (p q : State) : Prop :=
  SimPreorder lts x p q ∧ ¬ SimPreorder lts x q p

theorem simStrict_iff (lts : Cslib.LTS State Label) (x : SimKind) (p q : State) :
    SimStrict lts x p q ↔ SimPreorder lts x p q ∧ ¬ SimPreorder lts x q p := by
  rfl

theorem SimStrict.le {lts : Cslib.LTS State Label} {x : SimKind} {p q : State}
    (h : SimStrict lts x p q) : SimPreorder lts x p q := h.1

theorem SimStrict.not_ge {lts : Cslib.LTS State Label} {x : SimKind} {p q : State}
    (h : SimStrict lts x p q) : ¬ SimPreorder lts x q p := h.2

theorem isWeakSimulation_eq (lts : Cslib.LTS State Label) : IsWeakSimulation lts Eq := by
  rintro p _ rfl α p' htr
  exact ⟨p', STr.single htr, rfl⟩

theorem isSim_eq (lts : Cslib.LTS State Label) (x : SimKind) : IsSim lts x Eq := by
  cases x with
  | weakSim => exact isWeakSimulation_eq lts
  | coupledSim =>
    refine ⟨isWeakSimulation_eq lts, ?_⟩
    rintro p _ rfl
    exact ⟨p, τSTr.refl, rfl⟩

theorem isWeakSimulation_comp {lts : Cslib.LTS State Label} {R₁ R₂ : State → State → Prop}
    (h₁ : IsWeakSimulation lts R₁) (h₂ : IsWeakSimulation lts R₂) :
    IsWeakSimulation lts (Relation.Comp R₁ R₂) := by
  have h₂' : IsSimulation lts.saturate lts.saturate R₂ := h₂.isSimulation_saturate_left
  exact IsSimulation.comp R₁ R₂ h₁ h₂'

theorem isSim_comp_self {lts : Cslib.LTS State Label} {x : SimKind} {R : State → State → Prop}
    (hR : IsSim lts x R) : IsSim lts x (Relation.Comp R R) := by
  cases x with
  | weakSim => exact isWeakSimulation_comp hR hR
  | coupledSim =>
    refine ⟨isWeakSimulation_comp hR.1 hR.1, ?_⟩
    rintro p r ⟨q, hpq, hqr⟩
    obtain ⟨q', hqq', hq'p⟩ := hR.2 hpq
    obtain ⟨r', hrr', hq'r'⟩ := hR.1.follow_internal hqr hqq'
    obtain ⟨r'', hr'r'', hr''q'⟩ := hR.2 hq'r'
    exact ⟨r'', Relation.ReflTransGen.trans hrr' hr'r'', q', hr''q', hq'p⟩

/-- `SimPreorder lts x` is itself an `x`-simulation (the greatest `x`-simulation,
`main.tex:414`). -/
theorem isSim_simPreorder (lts : Cslib.LTS State Label) (x : SimKind) :
    IsSim lts x (SimPreorder lts x) := by
  have hweak : IsWeakSimulation lts (SimPreorder lts x) := by
    rintro p q ⟨R, hR, hpq⟩ α p' htr
    obtain ⟨q', hq'tr, hp'q'⟩ := hR.isWeakSimulation hpq α p' htr
    exact ⟨q', hq'tr, R, hR, hp'q'⟩
  cases x with
  | weakSim => exact hweak
  | coupledSim =>
    refine ⟨hweak, ?_⟩
    rintro p q ⟨R, hR, hpq⟩
    obtain ⟨q', hqq', hq'p⟩ := hR.2 hpq
    exact ⟨q', hqq', R, hR, hq'p⟩

theorem simPreorder_refl (lts : Cslib.LTS State Label) (x : SimKind) (p : State) :
    SimPreorder lts x p p :=
  ⟨Eq, isSim_eq lts x, rfl⟩

theorem simPreorder_trans {lts : Cslib.LTS State Label} {x : SimKind} {p q r : State}
    (hpq : SimPreorder lts x p q) (hqr : SimPreorder lts x q r) :
    SimPreorder lts x p r :=
  ⟨Relation.Comp (SimPreorder lts x) (SimPreorder lts x),
    isSim_comp_self (isSim_simPreorder lts x), q, hpq, hqr⟩

theorem simEquiv_refl (lts : Cslib.LTS State Label) (x : SimKind) (p : State) :
    SimEquiv lts x p p :=
  ⟨simPreorder_refl lts x p, simPreorder_refl lts x p⟩

theorem simEquiv_symm {lts : Cslib.LTS State Label} {x : SimKind} {p q : State}
    (h : SimEquiv lts x p q) : SimEquiv lts x q p := by
  exact ⟨h.2, h.1⟩

theorem simEquiv_trans {lts : Cslib.LTS State Label} {x : SimKind} {p q r : State}
    (hpq : SimEquiv lts x p q) (hqr : SimEquiv lts x q r) : SimEquiv lts x p r :=
  ⟨simPreorder_trans hpq.1 hqr.1, simPreorder_trans hqr.2 hpq.2⟩

theorem simEquiv_equivalence (lts : Cslib.LTS State Label) (x : SimKind) :
    Equivalence (SimEquiv lts x) where
  refl := simEquiv_refl lts x
  symm := simEquiv_symm
  trans := simEquiv_trans

/-- Setoid induced by `SimEquiv lts x` on `State`. -/
@[expose] def simEquivSetoid (lts : Cslib.LTS State Label) (x : SimKind) : Setoid State where
  r := SimEquiv lts x
  iseqv := simEquiv_equivalence lts x

theorem simStrict_irrefl {lts : Cslib.LTS State Label} {x : SimKind} (p : State) :
    ¬ SimStrict lts x p p := by
  intro h
  exact h.2 h.1

theorem simStrict_of_le_of_lt {lts : Cslib.LTS State Label} {x : SimKind} {p q r : State}
    (hpq : SimPreorder lts x p q) (hqr : SimStrict lts x q r) : SimStrict lts x p r :=
  ⟨simPreorder_trans hpq hqr.1, fun hrp => hqr.2 (simPreorder_trans hrp hpq)⟩

theorem simStrict_of_lt_of_le {lts : Cslib.LTS State Label} {x : SimKind} {p q r : State}
    (hpq : SimStrict lts x p q) (hqr : SimPreorder lts x q r) : SimStrict lts x p r :=
  ⟨simPreorder_trans hpq.1 hqr, fun hrp => hpq.2 (simPreorder_trans hqr hrp)⟩

theorem simStrict_trans {lts : Cslib.LTS State Label} {x : SimKind} {p q r : State}
    (hpq : SimStrict lts x p q) (hqr : SimStrict lts x q r) : SimStrict lts x p r :=
  simStrict_of_lt_of_le hpq hqr.1

/-- Weak bisimilarity refines `SimEquiv` (`main.tex:829`, van Glabbeek 1993). -/
theorem weakBisimilarity_implies_simPreorder {lts : Cslib.LTS State Label} {x : SimKind}
    {p q : State} (h : HomWeakBisimilarity lts p q) : SimPreorder lts x p q := by
  obtain ⟨R, hpq, hR⟩ := h
  have hsw : IsSWBisimulation lts lts R := hR.isSwBisimulation
  let S : State → State → Prop := fun a b => R a b ∨ R b a
  have hSweak : IsWeakSimulation lts S := by
    rintro a b (hab | hba) α a' htr
    · obtain ⟨b', hb', hrel⟩ := (hsw hab α).1 a' htr
      exact ⟨b', hb', Or.inl hrel⟩
    · obtain ⟨b', hb', hrel⟩ := (hsw hba α).2 a' htr
      exact ⟨b', hb', Or.inr hrel⟩
  refine ⟨S, ?_, Or.inl hpq⟩
  cases x with
  | weakSim => exact hSweak
  | coupledSim =>
    refine ⟨hSweak, fun a b hab => ⟨b, τSTr.refl, hab.symm⟩⟩

theorem weakBisimilarity_implies_simEquiv {lts : Cslib.LTS State Label} {x : SimKind}
    {p q : State} (h : HomWeakBisimilarity lts p q) : SimEquiv lts x p q :=
  ⟨weakBisimilarity_implies_simPreorder h,
    weakBisimilarity_implies_simPreorder (WeakBisimilarity.symm h)⟩

/-! ### Disjoint Union of LTSs and Equivalence of Pointed LTSs -/

end Simulations

section DisjointUnionBasic

variable {State₁ State₂ : Type u} {Label : Type v}

/-- Disjoint union `lts₁ ⊕ lts₂` of two `Cslib.LTS`s on `State₁ ⊕ State₂`. -/
def disjointUnion (lts₁ : Cslib.LTS State₁ Label) (lts₂ : Cslib.LTS State₂ Label) :
    Cslib.LTS (State₁ ⊕ State₂) Label where
  Tr
    | .inl p, α, .inl q => lts₁.Tr p α q
    | .inr p, α, .inr q => lts₂.Tr p α q
    | _, _, _ => False

theorem disjointUnion_tr_inl_inl (lts₁ : Cslib.LTS State₁ Label) (lts₂ : Cslib.LTS State₂ Label)
    {p q : State₁} {α : Label} :
    (disjointUnion lts₁ lts₂).Tr (.inl p) α (.inl q) ↔ lts₁.Tr p α q := by
  rfl

theorem disjointUnion_tr_inr_inr (lts₁ : Cslib.LTS State₁ Label) (lts₂ : Cslib.LTS State₂ Label)
    {p q : State₂} {α : Label} :
    (disjointUnion lts₁ lts₂).Tr (.inr p) α (.inr q) ↔ lts₂.Tr p α q := by
  rfl

theorem disjointUnion_not_tr_inl_inr (lts₁ : Cslib.LTS State₁ Label) (lts₂ : Cslib.LTS State₂ Label)
    (p : State₁) (α : Label) (q : State₂) :
    ¬ (disjointUnion lts₁ lts₂).Tr (.inl p) α (.inr q) := by
  intro h; exact h

theorem disjointUnion_not_tr_inr_inl (lts₁ : Cslib.LTS State₁ Label) (lts₂ : Cslib.LTS State₂ Label)
    (p : State₂) (α : Label) (q : State₁) :
    ¬ (disjointUnion lts₁ lts₂).Tr (.inr p) α (.inl q) := by
  intro h; exact h

end DisjointUnionBasic

section DisjointUnionSim

variable {State : Type u} {State₁ State₂ : Type u} {Label : Type v} [HasTau Label]

theorem disjointUnion_τSTr_inl_iff {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {p : State₁} {x : State₁ ⊕ State₂} :
    (disjointUnion lts₁ lts₂).τSTr (.inl p) x ↔ ∃ q, x = .inl q ∧ lts₁.τSTr p q := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨p, rfl, τSTr.refl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨q, rfl, hq⟩ := ih
      cases c with
      | inl r =>
        exact ⟨r, rfl, Relation.ReflTransGen.tail hq
          ((disjointUnion_tr_inl_inl lts₁ lts₂).mp hstep)⟩
      | inr r => exact False.elim (disjointUnion_not_tr_inl_inr lts₁ lts₂ _ _ _ hstep)
  · rintro ⟨q, rfl, h⟩
    induction h with
    | refl => exact τSTr.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ((disjointUnion_tr_inl_inl lts₁ lts₂).mpr hstep)

theorem disjointUnion_τSTr_inr_iff {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {p : State₂} {x : State₁ ⊕ State₂} :
    (disjointUnion lts₁ lts₂).τSTr (.inr p) x ↔ ∃ q, x = .inr q ∧ lts₂.τSTr p q := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨p, rfl, τSTr.refl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨q, rfl, hq⟩ := ih
      cases c with
      | inl r => exact False.elim (disjointUnion_not_tr_inr_inl lts₁ lts₂ _ _ _ hstep)
      | inr r =>
        exact ⟨r, rfl, Relation.ReflTransGen.tail hq
          ((disjointUnion_tr_inr_inr lts₁ lts₂).mp hstep)⟩
  · rintro ⟨q, rfl, h⟩
    induction h with
    | refl => exact τSTr.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ((disjointUnion_tr_inr_inr lts₁ lts₂).mpr hstep)

theorem disjointUnion_sTr_inl_iff {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {p : State₁} {α : Label} {x : State₁ ⊕ State₂} :
    (disjointUnion lts₁ lts₂).STr (.inl p) α x ↔ ∃ q, x = .inl q ∧ lts₁.STr p α q := by
  constructor
  · intro h
    cases h with
    | refl => exact ⟨p, rfl, STr.refl⟩
    | tr h₁ htr h₂ =>
      obtain ⟨p', rfl, hp'⟩ := disjointUnion_τSTr_inl_iff.mp h₁
      cases ‹State₁ ⊕ State₂› with
      | inl q' =>
        obtain ⟨q, rfl, hq⟩ := disjointUnion_τSTr_inl_iff.mp h₂
        exact ⟨q, rfl, STr.tr hp' ((disjointUnion_tr_inl_inl lts₁ lts₂).mp htr) hq⟩
      | inr q' => exact False.elim (disjointUnion_not_tr_inl_inr lts₁ lts₂ _ _ _ htr)
  · rintro ⟨q, rfl, h⟩
    cases h with
    | refl => exact STr.refl
    | tr h₁ htr h₂ =>
      exact STr.tr (disjointUnion_τSTr_inl_iff.mpr ⟨_, rfl, h₁⟩)
        ((disjointUnion_tr_inl_inl lts₁ lts₂).mpr htr)
        (disjointUnion_τSTr_inl_iff.mpr ⟨_, rfl, h₂⟩)

theorem disjointUnion_sTr_inr_iff {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {p : State₂} {α : Label} {x : State₁ ⊕ State₂} :
    (disjointUnion lts₁ lts₂).STr (.inr p) α x ↔ ∃ q, x = .inr q ∧ lts₂.STr p α q := by
  constructor
  · intro h
    cases h with
    | refl => exact ⟨p, rfl, STr.refl⟩
    | tr h₁ htr h₂ =>
      obtain ⟨p', rfl, hp'⟩ := disjointUnion_τSTr_inr_iff.mp h₁
      cases ‹State₁ ⊕ State₂› with
      | inl q' => exact False.elim (disjointUnion_not_tr_inr_inl lts₁ lts₂ _ _ _ htr)
      | inr q' =>
        obtain ⟨q, rfl, hq⟩ := disjointUnion_τSTr_inr_iff.mp h₂
        exact ⟨q, rfl, STr.tr hp' ((disjointUnion_tr_inr_inr lts₁ lts₂).mp htr) hq⟩
  · rintro ⟨q, rfl, h⟩
    cases h with
    | refl => exact STr.refl
    | tr h₁ htr h₂ =>
      exact STr.tr (disjointUnion_τSTr_inr_iff.mpr ⟨_, rfl, h₁⟩)
        ((disjointUnion_tr_inr_inr lts₁ lts₂).mpr htr)
        (disjointUnion_τSTr_inr_iff.mpr ⟨_, rfl, h₂⟩)

/-- `SimPreorder` on the left summand of `disjointUnion` agrees with `SimPreorder` on `lts₁`. -/
theorem simPreorder_disjointUnion_inl_iff {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {x : SimKind} {p q : State₁} :
    SimPreorder (disjointUnion lts₁ lts₂) x (.inl p) (.inl q) ↔ SimPreorder lts₁ x p q := by
  constructor
  · rintro ⟨R, hR, hpq⟩
    let R₁ : State₁ → State₁ → Prop := fun a b => R (.inl a) (.inl b)
    have hweak : IsWeakSimulation lts₁ R₁ := by
      intro a b hab α a' htr
      obtain ⟨y, hy, hrel⟩ :=
        hR.isWeakSimulation hab α (.inl a') ((disjointUnion_tr_inl_inl lts₁ lts₂).mpr htr)
      obtain ⟨b', rfl, hb'⟩ := disjointUnion_sTr_inl_iff.mp hy
      exact ⟨b', hb', hrel⟩
    refine ⟨R₁, ?_, hpq⟩
    cases x with
    | weakSim => exact hweak
    | coupledSim =>
      refine ⟨hweak, fun a b hab => ?_⟩
      obtain ⟨y, hy, hrel⟩ := hR.2 hab
      obtain ⟨b', rfl, hb'⟩ := disjointUnion_τSTr_inl_iff.mp hy
      exact ⟨b', hb', hrel⟩
  · rintro ⟨R₁, hR₁, hpq⟩
    let R : (State₁ ⊕ State₂) → (State₁ ⊕ State₂) → Prop
      | .inl a, .inl b => R₁ a b
      | _, _ => False
    have hweak : IsWeakSimulation (disjointUnion lts₁ lts₂) R := by
      intro u v huv α u' htr
      cases u with
      | inr _ => exact False.elim huv
      | inl a =>
        cases v with
        | inr _ => exact False.elim huv
        | inl b =>
          cases u' with
          | inr _ => exact False.elim (disjointUnion_not_tr_inl_inr lts₁ lts₂ _ _ _ htr)
          | inl a' =>
            obtain ⟨b', hb', hrel⟩ :=
              hR₁.isWeakSimulation huv α a' ((disjointUnion_tr_inl_inl lts₁ lts₂).mp htr)
            exact ⟨.inl b', disjointUnion_sTr_inl_iff.mpr ⟨b', rfl, hb'⟩, hrel⟩
    refine ⟨R, ?_, hpq⟩
    cases x with
    | weakSim => exact hweak
    | coupledSim =>
      refine ⟨hweak, fun u v huv => ?_⟩
      cases u with
      | inr _ => exact False.elim huv
      | inl a =>
        cases v with
        | inr _ => exact False.elim huv
        | inl b =>
          obtain ⟨b', hb', hrel⟩ := hR₁.2 huv
          exact ⟨.inl b', disjointUnion_τSTr_inl_iff.mpr ⟨b', rfl, hb'⟩, hrel⟩

/-- `SimPreorder` on the right summand of `disjointUnion` agrees with `SimPreorder` on `lts₂`. -/
theorem simPreorder_disjointUnion_inr_iff {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {x : SimKind} {p q : State₂} :
    SimPreorder (disjointUnion lts₁ lts₂) x (.inr p) (.inr q) ↔ SimPreorder lts₂ x p q := by
  constructor
  · rintro ⟨R, hR, hpq⟩
    let R₂ : State₂ → State₂ → Prop := fun a b => R (.inr a) (.inr b)
    have hweak : IsWeakSimulation lts₂ R₂ := by
      intro a b hab α a' htr
      obtain ⟨y, hy, hrel⟩ :=
        hR.isWeakSimulation hab α (.inr a') ((disjointUnion_tr_inr_inr lts₁ lts₂).mpr htr)
      obtain ⟨b', rfl, hb'⟩ := disjointUnion_sTr_inr_iff.mp hy
      exact ⟨b', hb', hrel⟩
    refine ⟨R₂, ?_, hpq⟩
    cases x with
    | weakSim => exact hweak
    | coupledSim =>
      refine ⟨hweak, fun a b hab => ?_⟩
      obtain ⟨y, hy, hrel⟩ := hR.2 hab
      obtain ⟨b', rfl, hb'⟩ := disjointUnion_τSTr_inr_iff.mp hy
      exact ⟨b', hb', hrel⟩
  · rintro ⟨R₂, hR₂, hpq⟩
    let R : (State₁ ⊕ State₂) → (State₁ ⊕ State₂) → Prop
      | .inr a, .inr b => R₂ a b
      | _, _ => False
    have hweak : IsWeakSimulation (disjointUnion lts₁ lts₂) R := by
      intro u v huv α u' htr
      cases u with
      | inl _ => exact False.elim huv
      | inr a =>
        cases v with
        | inl _ => exact False.elim huv
        | inr b =>
          cases u' with
          | inl _ => exact False.elim (disjointUnion_not_tr_inr_inl lts₁ lts₂ _ _ _ htr)
          | inr a' =>
            obtain ⟨b', hb', hrel⟩ :=
              hR₂.isWeakSimulation huv α a' ((disjointUnion_tr_inr_inr lts₁ lts₂).mp htr)
            exact ⟨.inr b', disjointUnion_sTr_inr_iff.mpr ⟨b', rfl, hb'⟩, hrel⟩
    refine ⟨R, ?_, hpq⟩
    cases x with
    | weakSim => exact hweak
    | coupledSim =>
      refine ⟨hweak, fun u v huv => ?_⟩
      cases u with
      | inl _ => exact False.elim huv
      | inr a =>
        cases v with
        | inl _ => exact False.elim huv
        | inr b =>
          obtain ⟨b', hb', hrel⟩ := hR₂.2 huv
          exact ⟨.inr b', disjointUnion_τSTr_inr_iff.mpr ⟨b', rfl, hb'⟩, hrel⟩

theorem simEquiv_disjointUnion_inl_iff {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {x : SimKind} {p q : State₁} :
    SimEquiv (disjointUnion lts₁ lts₂) x (.inl p) (.inl q) ↔ SimEquiv lts₁ x p q := by
  simp only [SimEquiv, simPreorder_disjointUnion_inl_iff]

theorem simEquiv_disjointUnion_inr_iff {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {x : SimKind} {p q : State₂} :
    SimEquiv (disjointUnion lts₁ lts₂) x (.inr p) (.inr q) ↔ SimEquiv lts₂ x p q := by
  simp only [SimEquiv, simPreorder_disjointUnion_inr_iff]

/-- Cross-LTS `x`-simulation preorder `p ⊑_x q` between `p` in `lts₁` and `q` in `lts₂`. -/
def CrossSimPreorder (lts₁ : Cslib.LTS State₁ Label) (lts₂ : Cslib.LTS State₂ Label)
    (x : SimKind) (p : State₁) (q : State₂) : Prop :=
  SimPreorder (disjointUnion lts₁ lts₂) x (.inl p) (.inr q)

theorem crossSimPreorder_iff (lts₁ : Cslib.LTS State₁ Label) (lts₂ : Cslib.LTS State₂ Label)
    (x : SimKind) (p : State₁) (q : State₂) :
    CrossSimPreorder lts₁ lts₂ x p q ↔
      SimPreorder (disjointUnion lts₁ lts₂) x (.inl p) (.inr q) := by
  rfl

/-- Cross-LTS `x`-simulation equivalence `p ≡_x q` between `p` in `lts₁` and `q` in `lts₂`. -/
def CrossSimEquiv (lts₁ : Cslib.LTS State₁ Label) (lts₂ : Cslib.LTS State₂ Label)
    (x : SimKind) (p : State₁) (q : State₂) : Prop :=
  SimEquiv (disjointUnion lts₁ lts₂) x (.inl p) (.inr q)

theorem crossSimEquiv_iff (lts₁ : Cslib.LTS State₁ Label) (lts₂ : Cslib.LTS State₂ Label)
    (x : SimKind) (p : State₁) (q : State₂) :
    CrossSimEquiv lts₁ lts₂ x p q ↔
      SimEquiv (disjointUnion lts₁ lts₂) x (.inl p) (.inr q) := by
  rfl

/-- Helper: transporting an `x`-simulation along an equivalence preserving/reflecting `Tr`. -/
private theorem isSim_comap_equiv {S S' : Type u} {lts : Cslib.LTS S Label}
    {lts' : Cslib.LTS S' Label} {x : SimKind} (e : S ≃ S')
    (he : ∀ p α q, lts.Tr p α q ↔ lts'.Tr (e p) α (e q))
    {R' : S' → S' → Prop} (hR' : IsSim lts' x R') :
    IsSim lts x (fun p q => R' (e p) (e q)) := by
  have hτ : ∀ {a b}, lts'.τSTr (e a) b ↔ ∃ b', b = e b' ∧ lts.τSTr a b' := by
    intro a b
    constructor
    · intro h
      induction h with
      | refl => exact ⟨a, rfl, τSTr.refl⟩
      | @tail y z _ hstep ih =>
        obtain ⟨y', rfl, hy'⟩ := ih
        have hstep' : lts'.Tr (e y') HasTau.τ z := hstep
        refine ⟨e.symm z, (e.apply_symm_apply z).symm, Relation.ReflTransGen.tail hy' ?_⟩
        exact (he y' HasTau.τ (e.symm z)).mpr (by simpa using hstep')
    · rintro ⟨b', rfl, h⟩
      induction h with
      | refl => exact τSTr.refl
      | tail _ hstep ih =>
        have hstep' : lts.Tr _ HasTau.τ _ := hstep
        exact Relation.ReflTransGen.tail ih ((he _ _ _).mp hstep')
  have hS : ∀ {a α b}, lts'.STr (e a) α b ↔ ∃ b', b = e b' ∧ lts.STr a α b' := by
    intro a α b
    constructor
    · intro h
      cases h with
      | refl => exact ⟨a, rfl, STr.refl⟩
      | @tr _ _ s3 _ h₁ htr h₂ =>
        obtain ⟨u', rfl, hu'⟩ := hτ.mp h₁
        have htr' : lts.Tr u' α (e.symm s3) := (he _ _ _).mpr (by simpa using htr)
        have h₂' : lts'.τSTr (e (e.symm s3)) b := by simpa using h₂
        obtain ⟨v', rfl, hv'⟩ := hτ.mp h₂'
        exact ⟨v', rfl, STr.tr hu' htr' hv'⟩
    · rintro ⟨b', rfl, h⟩
      cases h with
      | refl => exact STr.refl
      | tr h₁ htr h₂ =>
        exact STr.tr (hτ.mpr ⟨_, rfl, h₁⟩) ((he _ _ _).mp htr) (hτ.mpr ⟨_, rfl, h₂⟩)
  have hweak : IsWeakSimulation lts (fun p q => R' (e p) (e q)) := by
    intro p q hpq α p' htr
    obtain ⟨q', hq', hrel⟩ := hR'.isWeakSimulation hpq α (e p') ((he p α p').mp htr)
    obtain ⟨q'', rfl, hq''⟩ := hS.mp hq'
    exact ⟨q'', hq'', hrel⟩
  cases x with
  | weakSim => exact hweak
  | coupledSim =>
    refine ⟨hweak, fun p q hpq => ?_⟩
    obtain ⟨q', hq', hrel⟩ := hR'.2 hpq
    obtain ⟨q'', rfl, hq''⟩ := hτ.mp hq'
    exact ⟨q'', hq'', hrel⟩

theorem crossSimPreorder_symm_iff {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {x : SimKind} {p : State₁} {q : State₂} :
    SimPreorder (disjointUnion lts₁ lts₂) x (.inr q) (.inl p) ↔
      CrossSimPreorder lts₂ lts₁ x q p := by
  have he₁₂ : ∀ u α v, (disjointUnion lts₁ lts₂).Tr u α v ↔
      (disjointUnion lts₂ lts₁).Tr (Equiv.sumComm State₁ State₂ u) α
        (Equiv.sumComm State₁ State₂ v) := by
    intro u α v
    cases u <;> cases v <;> simp [disjointUnion]
  have he₂₁ : ∀ u α v, (disjointUnion lts₂ lts₁).Tr u α v ↔
      (disjointUnion lts₁ lts₂).Tr (Equiv.sumComm State₂ State₁ u) α
        (Equiv.sumComm State₂ State₁ v) := by
    intro u α v
    cases u <;> cases v <;> simp [disjointUnion]
  constructor
  · rintro ⟨R, hR, hpq⟩
    refine ⟨fun u v => R (Equiv.sumComm State₂ State₁ u) (Equiv.sumComm State₂ State₁ v),
      isSim_comap_equiv (Equiv.sumComm State₂ State₁) he₂₁ hR, by simpa using hpq⟩
  · rintro ⟨R, hR, hqp⟩
    refine ⟨fun u v => R (Equiv.sumComm State₁ State₂ u) (Equiv.sumComm State₁ State₂ v),
      isSim_comap_equiv (Equiv.sumComm State₁ State₂) he₁₂ hR, by simpa using hqp⟩

theorem crossSimEquiv_symm {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {x : SimKind} {p : State₁} {q : State₂}
    (h : CrossSimEquiv lts₁ lts₂ x p q) : CrossSimEquiv lts₂ lts₁ x q p :=
  ⟨crossSimPreorder_symm_iff.mp h.2, crossSimPreorder_symm_iff.mpr h.1⟩

/-- Transitivity of `CrossSimPreorder` across three LTSs via a three-way disjoint union. -/
theorem crossSimPreorder_trans {State₃ : Type u} {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {lts₃ : Cslib.LTS State₃ Label} {x : SimKind}
    {p : State₁} {q : State₂} {r : State₃}
    (hpq : CrossSimPreorder lts₁ lts₂ x p q) (hqr : CrossSimPreorder lts₂ lts₃ x q r) :
    CrossSimPreorder lts₁ lts₃ x p r := by
  let U := disjointUnion (disjointUnion lts₁ lts₂) lts₃
  have h12 : SimPreorder U x (.inl (.inl p)) (.inl (.inr q)) :=
    simPreorder_disjointUnion_inl_iff.mpr hpq
  have h23 : SimPreorder U x (.inl (.inr q)) (.inr r) := by
    obtain ⟨R, hR, hrel⟩ := hqr
    let f₂₃ : State₂ ⊕ State₃ → (State₁ ⊕ State₂) ⊕ State₃ :=
      Sum.elim (fun s => .inl (.inr s)) .inr
    have lift_tr : ∀ {a α b}, (disjointUnion lts₂ lts₃).Tr a α b →
        U.Tr (f₂₃ a) α (f₂₃ b) := by
      intro a α b htr
      cases a <;> cases b
      · exact htr
      · exact False.elim htr
      · exact False.elim htr
      · exact htr
    have lift_τ : ∀ {a b}, (disjointUnion lts₂ lts₃).τSTr a b → U.τSTr (f₂₃ a) (f₂₃ b) := by
      intro a b h
      induction h with
      | refl => exact τSTr.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (lift_tr hstep)
    have lift_sTr : ∀ {a α b}, (disjointUnion lts₂ lts₃).STr a α b →
        U.STr (f₂₃ a) α (f₂₃ b) := by
      intro a α b h
      cases h with
      | refl => exact STr.refl
      | tr h₁ htr h₂ => exact STr.tr (lift_τ h₁) (lift_tr htr) (lift_τ h₂)
    let R' : ((State₁ ⊕ State₂) ⊕ State₃) → ((State₁ ⊕ State₂) ⊕ State₃) → Prop
      | .inl (.inr a), .inl (.inr b) => R (.inl a) (.inl b)
      | .inl (.inr a), .inr b => R (.inl a) (.inr b)
      | .inr a, .inl (.inr b) => R (.inr a) (.inl b)
      | .inr a, .inr b => R (.inr a) (.inr b)
      | _, _ => False
    have hweak : IsWeakSimulation U R' := by
      intro u v huv α u' htr
      rcases u with (a | a) | a
      · exact False.elim huv
      · rcases v with (b | b) | b
        · exact False.elim huv
        · rcases u' with (a' | a') | a'
          · exact False.elim htr
          · obtain ⟨w, hw, hrw⟩ := hR.isWeakSimulation huv α (.inl a') htr
            refine ⟨f₂₃ w, lift_sTr hw, ?_⟩
            cases w <;> exact hrw
          · exact False.elim htr
        · rcases u' with (a' | a') | a'
          · exact False.elim htr
          · obtain ⟨w, hw, hrw⟩ := hR.isWeakSimulation huv α (.inl a') htr
            refine ⟨f₂₃ w, lift_sTr hw, ?_⟩
            cases w <;> exact hrw
          · exact False.elim htr
      · rcases v with (b | b) | b
        · exact False.elim huv
        · rcases u' with (a' | a') | a'
          · exact False.elim htr
          · exact False.elim htr
          · obtain ⟨w, hw, hrw⟩ := hR.isWeakSimulation huv α (.inr a') htr
            refine ⟨f₂₃ w, lift_sTr hw, ?_⟩
            cases w <;> exact hrw
        · rcases u' with (a' | a') | a'
          · exact False.elim htr
          · exact False.elim htr
          · obtain ⟨w, hw, hrw⟩ := hR.isWeakSimulation huv α (.inr a') htr
            refine ⟨f₂₃ w, lift_sTr hw, ?_⟩
            cases w <;> exact hrw
    refine ⟨R', ?_, hrel⟩
    cases x with
    | weakSim => exact hweak
    | coupledSim =>
      refine ⟨hweak, fun u v huv => ?_⟩
      rcases u with (a | a) | a
      · exact False.elim huv
      · rcases v with (b | b) | b
        · exact False.elim huv
        · obtain ⟨w, hw, hrw⟩ := hR.2 huv
          refine ⟨f₂₃ w, lift_τ hw, ?_⟩
          cases w <;> exact hrw
        · obtain ⟨w, hw, hrw⟩ := hR.2 huv
          refine ⟨f₂₃ w, lift_τ hw, ?_⟩
          cases w <;> exact hrw
      · rcases v with (b | b) | b
        · exact False.elim huv
        · obtain ⟨w, hw, hrw⟩ := hR.2 huv
          refine ⟨f₂₃ w, lift_τ hw, ?_⟩
          cases w <;> exact hrw
        · obtain ⟨w, hw, hrw⟩ := hR.2 huv
          refine ⟨f₂₃ w, lift_τ hw, ?_⟩
          cases w <;> exact hrw
  have h13 : SimPreorder U x (.inl (.inl p)) (.inr r) := simPreorder_trans h12 h23
  obtain ⟨R, hR, hrel⟩ := h13
  let emb : State₁ ⊕ State₃ → (State₁ ⊕ State₂) ⊕ State₃ := Sum.elim (fun s => .inl (.inl s)) .inr
  let R13 : (State₁ ⊕ State₃) → (State₁ ⊕ State₃) → Prop := fun a b => R (emb a) (emb b)
  have drop_τ : ∀ {a : State₁ ⊕ State₃} {y}, U.τSTr (emb a) y →
      ∃ b, y = emb b ∧ (disjointUnion lts₁ lts₃).τSTr a b := by
    intro a y h
    cases a with
    | inl s =>
      obtain ⟨z, rfl, hz⟩ := disjointUnion_τSTr_inl_iff.mp h
      obtain ⟨s', rfl, hs'⟩ := disjointUnion_τSTr_inl_iff.mp hz
      exact ⟨.inl s', rfl, disjointUnion_τSTr_inl_iff.mpr ⟨s', rfl, hs'⟩⟩
    | inr s =>
      obtain ⟨s', rfl, hs'⟩ := disjointUnion_τSTr_inr_iff.mp h
      exact ⟨.inr s', rfl, disjointUnion_τSTr_inr_iff.mpr ⟨s', rfl, hs'⟩⟩
  have drop_sTr : ∀ {a : State₁ ⊕ State₃} {α y}, U.STr (emb a) α y →
      ∃ b, y = emb b ∧ (disjointUnion lts₁ lts₃).STr a α b := by
    intro a α y h
    cases a with
    | inl s =>
      obtain ⟨z, rfl, hz⟩ := disjointUnion_sTr_inl_iff.mp h
      obtain ⟨s', rfl, hs'⟩ := disjointUnion_sTr_inl_iff.mp hz
      exact ⟨.inl s', rfl, disjointUnion_sTr_inl_iff.mpr ⟨s', rfl, hs'⟩⟩
    | inr s =>
      obtain ⟨s', rfl, hs'⟩ := disjointUnion_sTr_inr_iff.mp h
      exact ⟨.inr s', rfl, disjointUnion_sTr_inr_iff.mpr ⟨s', rfl, hs'⟩⟩
  have hweak : IsWeakSimulation (disjointUnion lts₁ lts₃) R13 := by
    intro a b hab α a' htr
    have htr' : U.Tr (emb a) α (emb a') := by
      cases a <;> cases a'
      · exact htr
      · exact False.elim htr
      · exact False.elim htr
      · exact htr
    obtain ⟨y, hy, hry⟩ := hR.isWeakSimulation hab α (emb a') htr'
    obtain ⟨b', rfl, hb'⟩ := drop_sTr hy
    exact ⟨b', hb', hry⟩
  refine ⟨R13, ?_, hrel⟩
  cases x with
  | weakSim => exact hweak
  | coupledSim =>
    refine ⟨hweak, fun a b hab => ?_⟩
    obtain ⟨y, hy, hry⟩ := hR.2 hab
    obtain ⟨b', rfl, hb'⟩ := drop_τ hy
    exact ⟨b', hb', hry⟩

theorem crossSimEquiv_trans {State₃ : Type u} {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {lts₃ : Cslib.LTS State₃ Label} {x : SimKind}
    {p : State₁} {q : State₂} {r : State₃}
    (hpq : CrossSimEquiv lts₁ lts₂ x p q) (hqr : CrossSimEquiv lts₂ lts₃ x q r) :
    CrossSimEquiv lts₁ lts₃ x p r :=
  ⟨crossSimPreorder_trans hpq.1 hqr.1,
    crossSimPreorder_symm_iff.mpr
      (crossSimPreorder_trans (crossSimPreorder_symm_iff.mp hqr.2)
        (crossSimPreorder_symm_iff.mp hpq.2))⟩

/-- Transfer `SimPreorder` across a per-state cross-equivalence between two LTSs. -/
theorem simPreorder_iff_of_crossSimEquiv {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {x : SimKind} {p₁ q₁ : State₁} {p₂ q₂ : State₂}
    (hp : CrossSimEquiv lts₁ lts₂ x p₁ p₂) (hq : CrossSimEquiv lts₁ lts₂ x q₁ q₂) :
    SimPreorder lts₁ x p₁ q₁ ↔ SimPreorder lts₂ x p₂ q₂ := by
  constructor
  · intro h
    have h1 : SimPreorder (disjointUnion lts₁ lts₂) x (.inl p₁) (.inl q₁) :=
      simPreorder_disjointUnion_inl_iff.mpr h
    have h2 : SimPreorder (disjointUnion lts₁ lts₂) x (.inr p₂) (.inr q₂) :=
      simPreorder_trans hp.2 (simPreorder_trans h1 hq.1)
    exact simPreorder_disjointUnion_inr_iff.mp h2
  · intro h
    have h1 : SimPreorder (disjointUnion lts₁ lts₂) x (.inr p₂) (.inr q₂) :=
      simPreorder_disjointUnion_inr_iff.mpr h
    have h2 : SimPreorder (disjointUnion lts₁ lts₂) x (.inl p₁) (.inl q₁) :=
      simPreorder_trans hp.1 (simPreorder_trans h1 hq.2)
    exact simPreorder_disjointUnion_inl_iff.mp h2

theorem simEquiv_iff_of_crossSimEquiv {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {x : SimKind} {p₁ q₁ : State₁} {p₂ q₂ : State₂}
    (hp : CrossSimEquiv lts₁ lts₂ x p₁ p₂) (hq : CrossSimEquiv lts₁ lts₂ x q₁ q₂) :
    SimEquiv lts₁ x p₁ q₁ ↔ SimEquiv lts₂ x p₂ q₂ := by
  simp only [SimEquiv, simPreorder_iff_of_crossSimEquiv hp hq,
    simPreorder_iff_of_crossSimEquiv hq hp]

theorem simStrict_iff_of_crossSimEquiv {lts₁ : Cslib.LTS State₁ Label}
    {lts₂ : Cslib.LTS State₂ Label} {x : SimKind} {p₁ q₁ : State₁} {p₂ q₂ : State₂}
    (hp : CrossSimEquiv lts₁ lts₂ x p₁ p₂) (hq : CrossSimEquiv lts₁ lts₂ x q₁ q₂) :
    SimStrict lts₁ x p₁ q₁ ↔ SimStrict lts₂ x p₂ q₂ := by
  simp only [SimStrict, simPreorder_iff_of_crossSimEquiv hp hq,
    simPreorder_iff_of_crossSimEquiv hq hp]

/-- Equivalence of pointed LTSs `L ≡_x L'`: their initial states are `≡_x`-equivalent in the
disjoint union of `L` and `L'` (`main.tex:421`). -/
def LTSEquiv (L₁ : PointedLTS State₁ Label) (L₂ : PointedLTS State₂ Label) (x : SimKind) : Prop :=
  CrossSimEquiv L₁.toLTS L₂.toLTS x L₁.init L₂.init

theorem ltsEquiv_iff (L₁ : PointedLTS State₁ Label) (L₂ : PointedLTS State₂ Label) (x : SimKind) :
    LTSEquiv L₁ L₂ x ↔ CrossSimEquiv L₁.toLTS L₂.toLTS x L₁.init L₂.init := by
  rfl

theorem crossSimEquiv_refl (lts : Cslib.LTS State Label) (x : SimKind) (p : State) :
    CrossSimEquiv lts lts x p p := by
  let R : (State ⊕ State) → (State ⊕ State) → Prop
    | .inl a, .inr b => a = b
    | .inr a, .inl b => a = b
    | .inl a, .inl b => a = b
    | .inr a, .inr b => a = b
  have hweak : IsWeakSimulation (disjointUnion lts lts) R := by
    intro u v huv α u' htr
    cases u <;> cases v <;> cases u'
    all_goals try exact False.elim htr
    all_goals cases huv
    · exact ⟨.inl _, disjointUnion_sTr_inl_iff.mpr ⟨_, rfl, STr.single htr⟩, rfl⟩
    · exact ⟨.inr _, disjointUnion_sTr_inr_iff.mpr ⟨_, rfl, STr.single htr⟩, rfl⟩
    · exact ⟨.inl _, disjointUnion_sTr_inl_iff.mpr ⟨_, rfl, STr.single htr⟩, rfl⟩
    · exact ⟨.inr _, disjointUnion_sTr_inr_iff.mpr ⟨_, rfl, STr.single htr⟩, rfl⟩
  have hsim : IsSim (disjointUnion lts lts) x R := by
    cases x with
    | weakSim => exact hweak
    | coupledSim =>
      refine ⟨hweak, fun u v huv => ⟨v, τSTr.refl, ?_⟩⟩
      cases u <;> cases v <;> exact huv.symm
  exact ⟨⟨R, hsim, rfl⟩, ⟨R, hsim, rfl⟩⟩

theorem ltsEquiv_refl (L : PointedLTS State Label) (x : SimKind) : LTSEquiv L L x :=
  crossSimEquiv_refl L.toLTS x L.init

theorem ltsEquiv_symm {L₁ : PointedLTS State₁ Label} {L₂ : PointedLTS State₂ Label} {x : SimKind}
    (h : LTSEquiv L₁ L₂ x) : LTSEquiv L₂ L₁ x :=
  crossSimEquiv_symm h

theorem ltsEquiv_trans {State₃ : Type u} {L₁ : PointedLTS State₁ Label}
    {L₂ : PointedLTS State₂ Label} {L₃ : PointedLTS State₃ Label} {x : SimKind}
    (h₁₂ : LTSEquiv L₁ L₂ x) (h₂₃ : LTSEquiv L₂ L₃ x) : LTSEquiv L₁ L₃ x :=
  crossSimEquiv_trans h₁₂ h₂₃

/-- Isomorphic pointed LTSs are `≡_x`-equivalent (`main.tex:819`). -/
theorem PointedLTS.Iso.crossSimEquiv {L₁ : PointedLTS State₁ Label} {L₂ : PointedLTS State₂ Label}
    (f : PointedLTS.Iso L₁ L₂) (x : SimKind) (p : State₁) :
    CrossSimEquiv L₁.toLTS L₂.toLTS x p (f.toEquiv p) := by
  let R : (State₁ ⊕ State₂) → (State₁ ⊕ State₂) → Prop
    | .inl a, .inr b => f.toEquiv a = b
    | .inr a, .inl b => a = f.toEquiv b
    | .inl a, .inl b => a = b
    | .inr a, .inr b => a = b
  have hweak : IsWeakSimulation (disjointUnion L₁.toLTS L₂.toLTS) R := by
    intro u v huv α u' htr
    cases u <;> cases v <;> cases u'
    all_goals try exact False.elim htr
    all_goals subst huv
    · exact ⟨.inl _, disjointUnion_sTr_inl_iff.mpr ⟨_, rfl, STr.single htr⟩, rfl⟩
    · exact ⟨.inr (f.toEquiv _),
        disjointUnion_sTr_inr_iff.mpr ⟨_, rfl, STr.single ((f.map_tr_iff _ _ _).mp htr)⟩, rfl⟩
    · have htr' : L₂.Tr _ α _ := (disjointUnion_tr_inr_inr L₁.toLTS L₂.toLTS).mp htr
      exact ⟨.inl (f.toEquiv.symm _),
        disjointUnion_sTr_inl_iff.mpr
          ⟨_, rfl, STr.single ((f.map_tr_iff _ _ _).mpr (by simpa using htr'))⟩,
        by simp [R]⟩
    · exact ⟨.inr _, disjointUnion_sTr_inr_iff.mpr ⟨_, rfl, STr.single htr⟩, rfl⟩
  have hsim : IsSim (disjointUnion L₁.toLTS L₂.toLTS) x R := by
    cases x with
    | weakSim => exact hweak
    | coupledSim =>
      refine ⟨hweak, fun u v huv => ⟨v, τSTr.refl, ?_⟩⟩
      cases u <;> cases v <;> simpa [R] using huv.symm
  exact ⟨⟨R, hsim, rfl⟩, ⟨R, hsim, rfl⟩⟩

theorem PointedLTS.IsIso.ltsEquiv {L₁ : PointedLTS State₁ Label} {L₂ : PointedLTS State₂ Label}
    {x : SimKind} (h : PointedLTS.IsIso L₁ L₂) : LTSEquiv L₁ L₂ x := by
  obtain ⟨f⟩ := h
  simpa [LTSEquiv, f.map_init] using f.crossSimEquiv x L₁.init

/-! ### Inert Transitions, Quotient LTSs, and Minimality -/

/-- An inert transition is a `τ`-transition `p →^τ q` with `p ≡_x q` (`main.tex:425`). -/
def IsInert (lts : Cslib.LTS State Label) (x : SimKind) (p q : State) : Prop :=
  lts.Tr p HasTau.τ q ∧ SimEquiv lts x p q

theorem isInert_iff (lts : Cslib.LTS State Label) (x : SimKind) (p q : State) :
    IsInert lts x p q ↔ lts.Tr p HasTau.τ q ∧ SimEquiv lts x p q := by
  rfl

/-- An LTS has no inert transitions (`main.tex:425`). -/
def NoInert (lts : Cslib.LTS State Label) (x : SimKind) : Prop :=
  ∀ p q, ¬ IsInert lts x p q

theorem noInert_iff (lts : Cslib.LTS State Label) (x : SimKind) :
    NoInert lts x ↔ ∀ p q, ¬ IsInert lts x p q := by
  rfl

/-- A quotient LTS has no two distinct `≡_x`-equivalent states (`main.tex:429-432`). -/
def IsQuotient (lts : Cslib.LTS State Label) (x : SimKind) : Prop :=
  ∀ p q : State, SimEquiv lts x p q → p = q

theorem isQuotient_iff (lts : Cslib.LTS State Label) (x : SimKind) :
    IsQuotient lts x ↔ ∀ p q : State, SimEquiv lts x p q → p = q := by
  rfl

/-- A finite LTS `L` is minimal w.r.t. `≡_x` iff `|L| ≤ |L'|` for all finite `L' ≡_x L`
(`main.tex:449-456`). -/
def IsMinimal (L : PointedLTS State Label) (x : SimKind) : Prop :=
  ∀ {State' : Type u} (L' : PointedLTS State' Label),
    L'.IsFinite → LTSEquiv L L' x → L.SizeLe L'

theorem isMinimal_iff (L : PointedLTS State Label) (x : SimKind) :
    IsMinimal L x ↔ ∀ {State' : Type u} (L' : PointedLTS State' Label),
      L'.IsFinite → LTSEquiv L L' x → L.SizeLe L' := by
  rfl

/-- Removing unreachable states preserves per-state `≡_x`-equivalence. -/
theorem reachableSubLTS_state_equiv (L : PointedLTS State Label) (x : SimKind)
    (p : {s : State // L.toLTS.CanReach L.init s}) :
    CrossSimEquiv L.reachableSubLTS.toLTS L.toLTS x p p.1 := by
  let R : ({s : State // L.toLTS.CanReach L.init s} ⊕ State) →
      ({s : State // L.toLTS.CanReach L.init s} ⊕ State) → Prop
    | .inl a, .inr b => a.1 = b
    | .inr a, .inl b => a = b.1
    | .inl a, .inl b => a = b
    | .inr a, .inr b => a = b
  have hweak : IsWeakSimulation (disjointUnion L.reachableSubLTS.toLTS L.toLTS) R := by
    intro u v huv α u' htr
    cases u <;> cases v <;> cases u'
    all_goals try exact False.elim htr
    · subst huv
      exact ⟨.inl _, disjointUnion_sTr_inl_iff.mpr ⟨_, rfl, STr.single htr⟩, rfl⟩
    · rename_i a b a'
      have hab : a.1 = b := huv
      subst hab
      have htr' : L.Tr a.1 α a'.1 :=
        (PointedLTS.reachableSubLTS_tr_iff L).mp
          ((disjointUnion_tr_inl_inl L.reachableSubLTS.toLTS L.toLTS).mp htr)
      exact ⟨.inr a'.1, disjointUnion_sTr_inr_iff.mpr ⟨_, rfl, STr.single htr'⟩, rfl⟩
    · rename_i a b a'
      have hab : a = b.1 := huv
      subst hab
      have htr' : L.Tr b.1 α a' :=
        (disjointUnion_tr_inr_inr L.reachableSubLTS.toLTS L.toLTS).mp htr
      have ha' : L.toLTS.CanReach L.init a' := by
        obtain ⟨μs, hμs⟩ := b.2
        exact ⟨μs ++ [α], hμs.stepR _ htr'⟩
      exact ⟨.inl ⟨a', ha'⟩, disjointUnion_sTr_inl_iff.mpr
        ⟨_, rfl, STr.single ((PointedLTS.reachableSubLTS_tr_iff L).mpr htr')⟩, rfl⟩
    · subst huv
      exact ⟨.inr _, disjointUnion_sTr_inr_iff.mpr ⟨_, rfl, STr.single htr⟩, rfl⟩
  have hsim : IsSim (disjointUnion L.reachableSubLTS.toLTS L.toLTS) x R := by
    cases x with
    | weakSim => exact hweak
    | coupledSim =>
      refine ⟨hweak, fun u v huv => ⟨v, τSTr.refl, ?_⟩⟩
      cases u <;> cases v <;> simpa [R] using huv.symm
  exact ⟨⟨R, hsim, rfl⟩, ⟨R, hsim, rfl⟩⟩

theorem reachableSubLTS_ltsEquiv (L : PointedLTS State Label) (x : SimKind) :
    LTSEquiv L.reachableSubLTS L x :=
  reachableSubLTS_state_equiv L x L.reachableSubLTS.init

theorem reachableSubLTS_isQuotient {L : PointedLTS State Label} {x : SimKind}
    (hq : IsQuotient L.toLTS x) : IsQuotient L.reachableSubLTS.toLTS x := by
  intro p q hpq
  have hpq' : SimEquiv L.toLTS x p.1 q.1 :=
    (simEquiv_iff_of_crossSimEquiv (reachableSubLTS_state_equiv L x p)
      (reachableSubLTS_state_equiv L x q)).mp hpq
  exact Subtype.ext (hq p.1 q.1 hpq')

theorem reachableSubLTS_noInert {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) : NoInert L.reachableSubLTS.toLTS x := by
  rintro p q ⟨htr, heq⟩
  have heq' : SimEquiv L.toLTS x p.1 q.1 :=
    (simEquiv_iff_of_crossSimEquiv (reachableSubLTS_state_equiv L x p)
      (reachableSubLTS_state_equiv L x q)).mp heq
  exact hni p.1 q.1 ⟨(PointedLTS.reachableSubLTS_tr_iff L).mp htr, heq'⟩

end DisjointUnionSim

end Papers.arxiv_2606_21450
