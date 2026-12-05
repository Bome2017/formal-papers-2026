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

public import Papers.arxiv_2606_21450.Defs
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complexity-Theoretic Definitions and Polynomial-Time Set Cover Reduction

This module defines the concrete finite pointed LTS encoding (`FinLTS`, `encFinLTS`), the
simulation-minimisation decision problem (`MinimisationProblem`), proves `NP`-hardness of
unweighted Set Cover (`setCover_npHard`), and constructs and certifies the polynomial-time
reduction `setCoverToMinLTS` from Set Cover to `MinimisationProblem x` (`main.tex:1405-1448`).

## Main definitions

* `Papers.arxiv_2606_21450.NatAction`: concrete action alphabet with silent action `tau` and
  visible actions `vis n` (`n : ℕ`), equipped with `Cslib.HasTau`.
* `Papers.arxiv_2606_21450.FinLTS`, `Papers.arxiv_2606_21450.encFinLTS`: concrete list-based
  finite pointed LTS representation and its framed binary encoding.
* `Papers.arxiv_2606_21450.MinimisationInstance`,
  `Papers.arxiv_2606_21450.MinimisationProblem`: the decision problem for `≡_x`-minimisation
  under the lexicographic size order `(|S'|, |→'|) ≤ (s, t)`.
* `Papers.arxiv_2606_21450.maximalAntichain`, `Papers.arxiv_2606_21450.redFinLTS`,
  `Papers.arxiv_2606_21450.setCoverToMinLTS`: polynomial-time Set Cover normalization and
  gadget LTS reduction.

## Main results

* `Papers.arxiv_2606_21450.setCover_npHard`: unweighted Set Cover (`Cslib.Complexity.SetCover`)
  is `NP`-hard.
* `Papers.arxiv_2606_21450.computableInPolyTime_setCoverToMinLTS`: `setCoverToMinLTS x` is
  computable in polynomial time in the multi-tape Turing machine model.
* `Papers.arxiv_2606_21450.maximalAntichain_normalized`,
  `Papers.arxiv_2606_21450.setCover_iff_maximalAntichain`: antichain normalization preserves
  coverability and optimal cover cardinality.
-/

namespace Papers.arxiv_2606_21450

open Cslib Cslib.LTS Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

public section

/-! ### Concrete finite LTS representation and the minimisation decision problem -/

/-- Concrete action alphabet with silent action `tau` and visible natural-number actions `vis n`. -/
inductive NatAction : Type
  | tau
  | vis (n : ℕ)
  deriving DecidableEq, Repr

instance : HasTau NatAction := ⟨NatAction.tau⟩

/-- Encode `NatAction` into `ℕ` (`tau ↦ 0`, `vis n ↦ n + 1`). -/
def NatAction.toNat : NatAction → ℕ
  | .tau => 0
  | .vis n => n + 1

/-- Decode `ℕ` into `NatAction` (`0 ↦ tau`, `n + 1 ↦ vis n`). -/
def NatAction.ofNat : ℕ → NatAction
  | 0 => .tau
  | n + 1 => .vis n

theorem NatAction.toNat_tau : NatAction.toNat .tau = 0 := by rfl

theorem NatAction.toNat_vis (n : ℕ) : NatAction.toNat (.vis n) = n + 1 := by rfl

theorem NatAction.ofNat_toNat (α : NatAction) : NatAction.ofNat α.toNat = α := by
  cases α <;> rfl

theorem NatAction.toNat_ofNat (n : ℕ) : (NatAction.ofNat n).toNat = n := by
  cases n <;> rfl

theorem NatAction.toNat_injective : Function.Injective NatAction.toNat := by
  intro a b h
  have := congrArg NatAction.ofNat h
  simpa only [ofNat_toNat] using this

theorem NatAction.toNat_eq_zero_iff (α : NatAction) : α.toNat = 0 ↔ α = HasTau.τ := by
  cases α <;> simp [toNat, HasTau.τ]

theorem NatAction.vis_ne_tau (n : ℕ) : NatAction.vis n ≠ (HasTau.τ : NatAction) := by
  intro h; cases h

/-- Concrete list-based representation of a finite pointed LTS over `NatAction`: an initial state
label `init`, a list of additional state labels `states`, and a transition list `(p, a, q)` where
`a = 0` represents `τ` and `a = n + 1` represents `vis n`. -/
structure FinLTS : Type where
  /-- Additional state labels (the state space is `init :: states`). -/
  states : List ℕ
  /-- Initial state label. -/
  init : ℕ
  /-- Transition triples `(src, act, dst)` with `act = α.toNat`. -/
  transitions : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Tuple carrier underlying `encFinLTS`. -/
abbrev FinLTSTuple : Type := (List ℕ × ℕ) × List (ℕ × ℕ × ℕ)

/-- Framed binary encoding of `FinLTSTuple`. -/
abbrev encFinLTSTuple : FinLTSTuple ↪ List Bool :=
  encPair (encPair (encList encNat) encNat)
    (encList (encPair encNat (encPair encNat encNat)))

/-- Convert a `FinLTS` to its underlying tuple representation. -/
def FinLTS.toTuple (G : FinLTS) : FinLTSTuple :=
  ((G.states, G.init), G.transitions)

/-- Reconstruct a `FinLTS` from its underlying tuple representation. -/
def FinLTS.ofTuple (t : FinLTSTuple) : FinLTS :=
  ⟨t.1.1, t.1.2, t.2⟩

/-- Framed binary encoding of `FinLTS`. -/
def encFinLTS : FinLTS ↪ List Bool :=
  ⟨fun G => encFinLTSTuple G.toTuple, fun G₁ G₂ h => by
    have ht := encFinLTSTuple.injective h
    rcases G₁ with ⟨s₁, i₁, t₁⟩
    rcases G₂ with ⟨s₂, i₂, t₂⟩
    simp only [FinLTS.toTuple, Prod.mk.injEq] at ht
    rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
    rfl⟩

theorem encFinLTS_apply (G : FinLTS) :
    encFinLTS G = encFinLTSTuple ((G.states, G.init), G.transitions) := by
  rfl

@[fun_prop] theorem computableInPolyTime_finLTSToTuple :
    ComputableInPolyTime FinLTS.toTuple encFinLTS encFinLTSTuple := by
  exact ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_finLTSOfTuple :
    ComputableInPolyTime FinLTS.ofTuple encFinLTSTuple encFinLTS := by
  exact ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_finLTSStates :
    ComputableInPolyTime FinLTS.states encFinLTS (encList encNat) := by
  exact (ComputableInPolyTime.fst (encList encNat) encNat).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) encNat)
      (encList (encPair encNat (encPair encNat encNat)))).comp
      computableInPolyTime_finLTSToTuple)

@[fun_prop] theorem computableInPolyTime_finLTSInit :
    ComputableInPolyTime FinLTS.init encFinLTS encNat := by
  exact (ComputableInPolyTime.snd (encList encNat) encNat).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) encNat)
      (encList (encPair encNat (encPair encNat encNat)))).comp
      computableInPolyTime_finLTSToTuple)

@[fun_prop] theorem computableInPolyTime_finLTSTransitions :
    ComputableInPolyTime FinLTS.transitions encFinLTS
      (encList (encPair encNat (encPair encNat encNat))) := by
  exact (ComputableInPolyTime.snd (encPair (encList encNat) encNat)
    (encList (encPair encNat (encPair encNat encNat)))).comp
    computableInPolyTime_finLTSToTuple

@[fun_prop] theorem computableInPolyTime_finLTSMk {γ : Type} {enc : γ ↪ List Bool}
    {s : γ → List ℕ} {i : γ → ℕ} {t : γ → List (ℕ × ℕ × ℕ)}
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat)
    (ht : ComputableInPolyTime t enc (encList (encPair encNat (encPair encNat encNat)))) :
    ComputableInPolyTime (fun x => FinLTS.mk (s x) (i x) (t x)) enc encFinLTS := by
  have h := computableInPolyTime_finLTSOfTuple.comp ((hs.prod hi).prod ht)
  exact h

/-- State type of a concrete finite LTS `G`: natural-number labels in `G.init :: G.states`. -/
abbrev FinLTSState (G : FinLTS) : Type := { s : ℕ // s ∈ G.init :: G.states }

/-- Interpret a concrete `FinLTS` as a `PointedLTS` over `NatAction`. -/
def FinLTS.toPointedLTS (G : FinLTS) : PointedLTS (FinLTSState G) NatAction where
  Tr p α q := (p.1, α.toNat, q.1) ∈ G.transitions
  init := ⟨G.init, List.mem_cons_self⟩

theorem FinLTS.toPointedLTS_init (G : FinLTS) :
    G.toPointedLTS.init = ⟨G.init, List.mem_cons_self⟩ := by
  rfl

theorem FinLTS.toPointedLTS_tr_iff (G : FinLTS) (p q : FinLTSState G) (α : NatAction) :
    G.toPointedLTS.Tr p α q ↔ (p.1, α.toNat, q.1) ∈ G.transitions := by
  rfl

/-- Every concrete `FinLTS` denotes a finite `PointedLTS`. -/
theorem FinLTS.toPointedLTS_isFinite (G : FinLTS) : G.toPointedLTS.IsFinite := by
  have hfinS : Finite (FinLTSState G) := by
    have hset : Set.Finite { s : ℕ | s ∈ G.init :: G.states } :=
      (G.init :: G.states).finite_toSet
    exact hset.to_subtype
  refine ⟨hfinS, ?_⟩
  let f : FinLTSState G × NatAction × FinLTSState G → ℕ × ℕ × ℕ :=
    fun t => (t.1.1, t.2.1.toNat, t.2.2.1)
  have hf : Function.Injective f := by
    intro ⟨p₁, α₁, q₁⟩ ⟨p₂, α₂, q₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨hp, hα, hq⟩
    exact Prod.ext (Subtype.ext hp) (Prod.ext (NatAction.toNat_injective hα) (Subtype.ext hq))
  have hsub : f '' G.toPointedLTS.trSet ⊆ { e : ℕ × ℕ × ℕ | e ∈ G.transitions } := by
    rintro _ ⟨⟨p, α, q⟩, hmem, rfl⟩
    exact (PointedLTS.mem_trSet_iff G.toPointedLTS).mp hmem
  exact Set.Finite.of_finite_image (G.transitions.finite_toSet.subset hsub) hf.injOn

/-- Decision-problem instance `(G, s, t)` for simulation minimisation: does `G` admit an equivalent
finite LTS with lexicographic size `(|S'|, |→'|) ≤ (s, t)`? -/
abbrev MinimisationInstance : Type := FinLTS × ℕ × ℕ

/-- Framed binary encoding of `MinimisationInstance`. -/
abbrev encMinimisationInstance : MinimisationInstance ↪ List Bool :=
  encPair encFinLTS (encPair encNat encNat)

/-- Decision version of `≡_x`-minimisation (`main.tex:122-123, 1162`): `(G, s, t)` belongs to
`MinimisationProblem x` iff there exists a finite LTS `L'` equivalent to `G.toPointedLTS` under
`≡_x` whose lexicographic size `(L'.stateCount, L'.trCount)` is at most `(s, t)`. -/
def MinimisationProblem (x : SimKind) : Set MinimisationInstance :=
  { inst | ∃ (State' : Type) (L' : PointedLTS State' NatAction),
      L'.IsFinite ∧ LTSEquiv inst.1.toPointedLTS L' x ∧
      (L'.stateCount < inst.2.1 ∨ (L'.stateCount = inst.2.1 ∧ L'.trCount ≤ inst.2.2)) }

theorem mem_minimisationProblem_iff (x : SimKind) (inst : MinimisationInstance) :
    inst ∈ MinimisationProblem x ↔
      ∃ (State' : Type) (L' : PointedLTS State' NatAction),
        L'.IsFinite ∧ LTSEquiv inst.1.toPointedLTS L' x ∧
        (L'.stateCount < inst.2.1 ∨ (L'.stateCount = inst.2.1 ∧ L'.trCount ≤ inst.2.2)) := by
  rfl

/-! ### NP-hardness of unweighted Set Cover -/

/-- Unweighted Set Cover (`Cslib.Complexity.SetCover`) is `NP`-hard, obtained directly from
`Cslib.Complexity.GapSetCover_npHard` at ratio `2 > 1`. -/
theorem setCover_npHard : NPHard encSetCover SetCover := by
  have hgap : PromiseProblem.NPHard encSetCover (GapSetCover 2) :=
    GapSetCover_npHard (by norm_num : (1 : ℝ) < 2)
  refine hgap.npHard_of_subset ?_ ?_
  · rintro ⟨S, k⟩ hyes
    rw [GapSetCover, mem_yes_GapSetCoverFn] at hyes
    exact mem_SetCover_iff_optCoverSize.mpr hyes
  · refine Set.disjoint_left.mpr fun ⟨S, k⟩ hmem hno => ?_
    rw [mem_SetCover_iff_optCoverSize] at hmem
    rw [GapSetCover, mem_no_GapSetCoverFn] at hno
    have hopt : (S.optCoverSize : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmem.2
    linarith [hno.2.1, hno.2.2]

/-! ### Polynomial-time Set Cover normalization and gadget LTS construction -/

/-- Extra `τ`-edge count per state (`0` for weak simulation, `1` for coupled simulation). -/
def simKindCoupledBit : SimKind → ℕ
  | .weakSim => 0
  | .coupledSim => 1

theorem simKindCoupledBit_weakSim : simKindCoupledBit .weakSim = 0 := by rfl

theorem simKindCoupledBit_coupledSim : simKindCoupledBit .coupledSim = 1 := by rfl

/-- Extra `τ`-edge list from `src` to `⊥` (`1`) for coupled simulation (`[]` for weak simulation).
-/
def simKindTauEdges : SimKind → ℕ → List (ℕ × ℕ × ℕ)
  | .weakSim, _ => []
  | .coupledSim, src => [(src, 0, 1)]

theorem simKindTauEdges_weakSim (src : ℕ) : simKindTauEdges .weakSim src = [] := by rfl

theorem simKindTauEdges_coupledSim (src : ℕ) :
    simKindTauEdges .coupledSim src = [(src, 0, 1)] := by
  rfl

/-- Deduplicate a list of natural numbers in polynomial time. -/
def dedupNat (l : List ℕ) : List ℕ :=
  l.eraseDupsBy fun a b => decide (a = b)

/-- Boolean subset check between two lists of natural numbers. -/
def isSubsetList (A B : List ℕ) : Bool :=
  A.all fun a => decide (a ∈ B)

/-- Normalize a `SetSystem` into an antichain of nonempty duplicate-free subsets of
`dedupNat S.ground`, preserving `optCoverSize` (`main.tex:1407`). -/
def maximalAntichain (S : SetSystem) : List (List ℕ) :=
  let U := dedupNat S.ground
  let raw := (S.sets.map fun A => U.filter fun u => decide (u ∈ A)).filter fun A => !A.isEmpty
  let uniq := raw.eraseDupsBy fun A B => decide (A = B)
  uniq.filter fun A => !(uniq.any fun B => isSubsetList A B && decide (A ≠ B))

/-- Base transition count `m + ∑_i |Ŝ_i|` for the Set Cover reduction gadget. -/
def baseTrCount (x : SimKind) (𝒜 : List (List ℕ)) : ℕ :=
  𝒜.length + (𝒜.map fun A => 2 * A.length + simKindCoupledBit x).sum

theorem baseTrCount_eq (x : SimKind) (𝒜 : List (List ℕ)) :
    baseTrCount x 𝒜 =
      𝒜.length + (𝒜.map fun A => 2 * A.length + simKindCoupledBit x).sum := by
  rfl

/-- Construct the gadget `FinLTS` from a deduplicated ground list `U` and antichain `𝒜`
(`main.tex:1409-1448`): state `0` is `u`, state `1` is `⊥`, and state `i + 2` is `s_i`. -/
def redFinLTS (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ)) : FinLTS :=
  let m := 𝒜.length
  let states := (List.range (m + 1)).map fun i => i + 1
  let bEdges := (List.range m).map fun i => (0, 1, i + 2)
  let uVisEdges := U.flatMap fun a => [(0, 2 * a + 2, 1), (0, 2 * a + 3, 1)]
  let uTauEdges := simKindTauEdges x 0
  let sEdges := 𝒜.zipIdx.flatMap fun p =>
    (p.1.flatMap fun a => [(p.2 + 2, 2 * a + 2, 1), (p.2 + 2, 2 * a + 3, 1)]) ++
      simKindTauEdges x (p.2 + 2)
  ⟨states, 0, bEdges ++ uVisEdges ++ uTauEdges ++ sEdges⟩

theorem redFinLTS_states (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ)) :
    (redFinLTS x U 𝒜).states = (List.range (𝒜.length + 1)).map fun i => i + 1 := by
  rfl

theorem redFinLTS_init (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ)) :
    (redFinLTS x U 𝒜).init = 0 := by
  rfl

theorem redFinLTS_transitions (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ)) :
    (redFinLTS x U 𝒜).transitions =
      ((List.range 𝒜.length).map fun i => (0, 1, i + 2)) ++
      (U.flatMap fun a => [(0, 2 * a + 2, 1), (0, 2 * a + 3, 1)]) ++
      simKindTauEdges x 0 ++
      (𝒜.zipIdx.flatMap fun p =>
        (p.1.flatMap fun a => [(p.2 + 2, 2 * a + 2, 1), (p.2 + 2, 2 * a + 3, 1)]) ++
          simKindTauEdges x (p.2 + 2)) := by
  rfl

/-- Polynomial-time many-one reduction from unweighted Set Cover to `MinimisationProblem x`. -/
def setCoverToMinLTS (x : SimKind) (p : SetSystem × ℕ) : MinimisationInstance :=
  if !p.1.coverableBool then
    (⟨[], 0, []⟩, 0, 0)
  else if p.1.ground.isEmpty then
    (⟨[], 0, []⟩, 1, 0)
  else
    (redFinLTS x (dedupNat p.1.ground) (maximalAntichain p.1),
      (maximalAntichain p.1).length + 2,
      baseTrCount x (maximalAntichain p.1) + p.2)

theorem setCoverToMinLTS_eq (x : SimKind) (p : SetSystem × ℕ) :
    setCoverToMinLTS x p =
      if !p.1.coverableBool then
        (⟨[], 0, []⟩, 0, 0)
      else if p.1.ground.isEmpty then
        (⟨[], 0, []⟩, 1, 0)
      else
        (redFinLTS x (dedupNat p.1.ground) (maximalAntichain p.1),
          (maximalAntichain p.1).length + 2,
          baseTrCount x (maximalAntichain p.1) + p.2) := by
  rfl

/-! ### Polynomial-time computability of the reduction -/

private theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime dedupNat (encList encNat) (encList encNat) := by
  unfold dedupNat
  exact eraseDupsByWithInput id' (decide_eq' (fst _ _).snd' (snd _ _))

private theorem computableInPolyTime_isSubsetList :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => isSubsetList p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold isSubsetList
  have htest : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ => decide (q.2 ∈ q.1.2))
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encBool := by
    fun_prop
  exact allWith htest id' (fst _ _)

private theorem computableInPolyTime_maximalAntichain :
    ComputableInPolyTime maximalAntichain encSetSystem (encList (encList encNat)) := by
  have hU : ComputableInPolyTime (fun S : SetSystem => dedupNat S.ground)
      encSetSystem (encList encNat) :=
    computableInPolyTime_dedupNat.comp computableInPolyTime_setSystemGround
  have hmapped : ComputableInPolyTime
      (fun S : SetSystem =>
        S.sets.map fun A => (dedupNat S.ground).filter fun u => decide (u ∈ A))
      encSetSystem (encList (encList encNat)) := by
    refine mapWithInput computableInPolyTime_setSystemSets ?_
    refine filterWithInput (hU.comp (fst _ _)) ?_
    fun_prop
  have hraw : ComputableInPolyTime
      (fun S : SetSystem =>
        (S.sets.map fun A => (dedupNat S.ground).filter fun u => decide (u ∈ A)).filter
          fun A => !A.isEmpty)
      encSetSystem (encList (encList encNat)) := by
    refine filterWithInput hmapped ?_
    exact bool_not.comp ((listIsEmpty' encNat).comp (snd _ _))
  have huniq : ComputableInPolyTime
      (fun S : SetSystem =>
        ((S.sets.map fun A => (dedupNat S.ground).filter fun u => decide (u ∈ A)).filter
          fun A => !A.isEmpty).eraseDupsBy fun A B => decide (A = B))
      encSetSystem (encList (encList encNat)) :=
    eraseDupsByWithInput hraw (decide_eq' (fst _ _).snd' (snd _ _))
  refine filterWithInput huniq ?_
  refine bool_not.comp (anyWithInput (huniq.comp (fst _ _)) ?_)
  have hsub : ComputableInPolyTime
      (fun q : (SetSystem × List ℕ) × List ℕ => isSubsetList q.1.2 q.2)
      (encPair (encPair encSetSystem (encList encNat)) (encList encNat)) encBool :=
    computableInPolyTime_isSubsetList.comp ((fst _ _).snd'.prod (snd _ _))
  have hne : ComputableInPolyTime
      (fun q : (SetSystem × List ℕ) × List ℕ => decide (q.1.2 ≠ q.2))
      (encPair (encPair encSetSystem (encList encNat)) (encList encNat)) encBool :=
    decide_ne (fst _ _).snd' (snd _ _)
  exact bool_and' hsub hne

private theorem computableInPolyTime_baseTrCount (x : SimKind) :
    ComputableInPolyTime (baseTrCount x) (encList (encList encNat)) encNat := by
  unfold baseTrCount
  have hlen : ComputableInPolyTime (fun 𝒜 : List (List ℕ) => 𝒜.length)
      (encList (encList encNat)) encNat :=
    length_list_binary (encList encNat)
  have hmap : ComputableInPolyTime
      (fun 𝒜 : List (List ℕ) =>
        𝒜.map fun A => 2 * A.length + simKindCoupledBit x)
      (encList (encList encNat)) (encList encNat) := by
    refine mapWithInput id' ?_
    exact binary_add'
      (binary_mul' (const 2) ((length_list_binary encNat).comp (snd _ _)))
      (const (simKindCoupledBit x))
  exact binary_add' hlen (binary_sum.comp hmap)

private theorem computableInPolyTime_simKindTauEdges (x : SimKind) :
    ComputableInPolyTime (simKindTauEdges x) encNat
      (encList (encPair encNat (encPair encNat encNat))) := by
  cases x with
  | weakSim => exact const []
  | coupledSim => exact cons' (id'.prod ((const 0).prod (const 1))) (const [])

private theorem computableInPolyTime_redFinLTS (x : SimKind) :
    ComputableInPolyTime (fun p : List ℕ × List (List ℕ) => redFinLTS x p.1 p.2)
      (encPair (encList encNat) (encList (encList encNat))) encFinLTS := by
  unfold redFinLTS
  let encIn := encPair (encList encNat) (encList (encList encNat))
  let encEdge := encPair encNat (encPair encNat encNat)
  have hU : ComputableInPolyTime (fun p : List ℕ × List (List ℕ) => p.1)
      encIn (encList encNat) := fst _ _
  have h𝒜 : ComputableInPolyTime (fun p : List ℕ × List (List ℕ) => p.2)
      encIn (encList (encList encNat)) := snd _ _
  have hmU : ComputableInPolyTime (fun p : List ℕ × List (List ℕ) => p.2.length)
      encIn encUnary := (length_list (encList encNat)).comp h𝒜
  have hstates : ComputableInPolyTime
      (fun p : List ℕ × List (List ℕ) => (List.range (p.2.length + 1)).map fun i => i + 1)
      encIn (encList encNat) := by
    have hsucc : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add.comp (id'.prod (const 1))
    refine mapWithInput (range.comp (hsucc.comp hmU)) ?_
    exact binary_add' (unary_to_binary.comp (snd _ _)) (const 1)
  have hbEdges : ComputableInPolyTime
      (fun p : List ℕ × List (List ℕ) => (List.range p.2.length).map fun i => (0, 1, i + 2))
      encIn (encList encEdge) := by
    refine mapWithInput (range.comp hmU) ?_
    exact (const 0).prod ((const 1).prod (binary_add' (unary_to_binary.comp (snd _ _)) (const 2)))
  have huVisEdges : ComputableInPolyTime
      (fun p : List ℕ × List (List ℕ) =>
        p.1.flatMap fun a => [(0, 2 * a + 2, 1), (0, 2 * a + 3, 1)])
      encIn (encList encEdge) := by
    refine flatMapWithInput hU ?_
    have he1 : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × ℕ => (0, 2 * q.2 + 2, 1))
        (encPair encIn encNat) encEdge :=
      (const 0).prod ((binary_add' (binary_mul' (const 2) (snd _ _)) (const 2)).prod (const 1))
    have he2 : ComputableInPolyTime
        (fun q : (List ℕ × List (List ℕ)) × ℕ => (0, 2 * q.2 + 3, 1))
        (encPair encIn encNat) encEdge :=
      (const 0).prod ((binary_add' (binary_mul' (const 2) (snd _ _)) (const 3)).prod (const 1))
    exact cons' he1 (cons' he2 (const []))
  have huTauEdges : ComputableInPolyTime
      (fun _ : List ℕ × List (List ℕ) => simKindTauEdges x 0)
      encIn (encList encEdge) :=
    const (simKindTauEdges x 0)
  have hsEdges : ComputableInPolyTime
      (fun p : List ℕ × List (List ℕ) =>
        p.2.zipIdx.flatMap fun q =>
          (q.1.flatMap fun a => [(q.2 + 2, 2 * a + 2, 1), (q.2 + 2, 2 * a + 3, 1)]) ++
            simKindTauEdges x (q.2 + 2))
      encIn (encList encEdge) := by
    have hzip : ComputableInPolyTime
        (fun p : List ℕ × List (List ℕ) => p.2.zipIdx)
        encIn (encList (encPair (encList encNat) encUnary)) :=
      (zipIdx (encList encNat)).comp h𝒜
    refine flatMapWithInput hzip ?_
    let encQ := encPair encIn (encPair (encList encNat) encUnary)
    have hvis : ComputableInPolyTime
        (fun r : (List ℕ × List (List ℕ)) × (List ℕ × ℕ) =>
          r.2.1.flatMap fun a => [(r.2.2 + 2, 2 * a + 2, 1), (r.2.2 + 2, 2 * a + 3, 1)])
        encQ (encList encEdge) := by
      refine flatMapWithInput (snd _ _).fst' ?_
      have hsrc : ComputableInPolyTime
          (fun w : ((List ℕ × List (List ℕ)) × (List ℕ × ℕ)) × ℕ => w.1.2.2 + 2)
          (encPair encQ encNat) encNat :=
        binary_add' (unary_to_binary.comp (fst _ _).snd'.snd') (const 2)
      have he1 : ComputableInPolyTime
          (fun w : ((List ℕ × List (List ℕ)) × (List ℕ × ℕ)) × ℕ =>
            (w.1.2.2 + 2, 2 * w.2 + 2, 1))
          (encPair encQ encNat) encEdge :=
        hsrc.prod ((binary_add' (binary_mul' (const 2) (snd _ _)) (const 2)).prod (const 1))
      have he2 : ComputableInPolyTime
          (fun w : ((List ℕ × List (List ℕ)) × (List ℕ × ℕ)) × ℕ =>
            (w.1.2.2 + 2, 2 * w.2 + 3, 1))
          (encPair encQ encNat) encEdge :=
        hsrc.prod ((binary_add' (binary_mul' (const 2) (snd _ _)) (const 3)).prod (const 1))
      exact cons' he1 (cons' he2 (const []))
    have hsrcQ : ComputableInPolyTime
        (fun r : (List ℕ × List (List ℕ)) × (List ℕ × ℕ) => r.2.2 + 2) encQ encNat :=
      binary_add' (unary_to_binary.comp (snd _ _).snd') (const 2)
    have htau : ComputableInPolyTime
        (fun r : (List ℕ × List (List ℕ)) × (List ℕ × ℕ) => simKindTauEdges x (r.2.2 + 2))
        encQ (encList encEdge) :=
      (computableInPolyTime_simKindTauEdges x).comp hsrcQ
    exact listAppend' hvis htau
  have htr := listAppend' (listAppend' (listAppend' hbEdges huVisEdges) huTauEdges) hsEdges
  exact computableInPolyTime_finLTSMk hstates (const 0) htr

private theorem computableInPolyTime_setCoverMain (x : SimKind) :
    ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (redFinLTS x (dedupNat p.1.ground) (maximalAntichain p.1),
          (maximalAntichain p.1).length + 2,
          baseTrCount x (maximalAntichain p.1) + p.2))
      encSetCover encMinimisationInstance := by
  have hfst : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1) encSetCover encSetSystem :=
    fst encSetSystem encNat
  have hsnd : ComputableInPolyTime (fun p : SetSystem × ℕ => p.2) encSetCover encNat :=
    snd encSetSystem encNat
  have hU : ComputableInPolyTime (fun p : SetSystem × ℕ => dedupNat p.1.ground)
      encSetCover (encList encNat) :=
    (computableInPolyTime_dedupNat.comp (computableInPolyTime_setSystemGround.comp hfst)).of_enc_eq
      fun _ => by simp only [Function.comp_apply]
  have h𝒜 : ComputableInPolyTime (fun p : SetSystem × ℕ => maximalAntichain p.1)
      encSetCover (encList (encList encNat)) :=
    (computableInPolyTime_maximalAntichain.comp hfst).of_enc_eq
      fun _ => by simp only [Function.comp_apply]
  have hG : ComputableInPolyTime
      (fun p : SetSystem × ℕ => redFinLTS x (dedupNat p.1.ground) (maximalAntichain p.1))
      encSetCover encFinLTS :=
    ((computableInPolyTime_redFinLTS x).comp (hU.prod h𝒜)).of_enc_eq
      fun _ => by simp only [Function.comp_apply]
  have h𝒜len : ComputableInPolyTime
      (fun p : SetSystem × ℕ => (maximalAntichain p.1).length)
      encSetCover encNat :=
    ((length_list_binary (encList encNat)).comp h𝒜).of_enc_eq
      fun _ => by simp only [Function.comp_apply]
  have hs : ComputableInPolyTime
      (fun p : SetSystem × ℕ => (maximalAntichain p.1).length + 2)
      encSetCover encNat :=
    binary_add' h𝒜len (const 2)
  have hbase : ComputableInPolyTime
      (fun p : SetSystem × ℕ => baseTrCount x (maximalAntichain p.1))
      encSetCover encNat :=
    ((computableInPolyTime_baseTrCount x).comp h𝒜).of_enc_eq
      fun _ => by simp only [Function.comp_apply]
  have ht : ComputableInPolyTime
      (fun p : SetSystem × ℕ => baseTrCount x (maximalAntichain p.1) + p.2)
      encSetCover encNat :=
    binary_add' hbase hsnd
  exact hG.prod (hs.prod ht)

private theorem computableInPolyTime_setCoverNo :
    ComputableInPolyTime (fun _ : SetSystem × ℕ => ((⟨[], 0, []⟩ : FinLTS), 0, 0))
      encSetCover encMinimisationInstance :=
  (computableInPolyTime_finLTSMk (const []) (const 0) (const [])).prod ((const 0).prod (const 0))

private theorem computableInPolyTime_setCoverYes :
    ComputableInPolyTime (fun _ : SetSystem × ℕ => ((⟨[], 0, []⟩ : FinLTS), 1, 0))
      encSetCover encMinimisationInstance :=
  (computableInPolyTime_finLTSMk (const []) (const 0) (const [])).prod ((const 1).prod (const 0))

/-- The reduction `setCoverToMinLTS x` is computable in polynomial time. -/
theorem computableInPolyTime_setCoverToMinLTS (x : SimKind) :
    ComputableInPolyTime (setCoverToMinLTS x) encSetCover encMinimisationInstance := by
  have hfst : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1) encSetCover encSetSystem :=
    fst encSetSystem encNat
  have hc1 : ComputableInPolyTime (fun p : SetSystem × ℕ => !p.1.coverableBool)
      encSetCover encBool :=
    bool_not.comp (SetSystem.computableInPolyTime_coverableBool.comp hfst)
  have hc2 : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.ground.isEmpty)
      encSetCover encBool :=
    (listIsEmpty' encNat).comp (computableInPolyTime_setSystemGround.comp hfst)
  have hite := ite' hc1 computableInPolyTime_setCoverNo
    (ite' hc2 computableInPolyTime_setCoverYes (computableInPolyTime_setCoverMain x))
  have hfun : (fun p : SetSystem × ℕ =>
      if !p.1.coverableBool then ((⟨[], 0, []⟩ : FinLTS), 0, 0)
      else if p.1.ground.isEmpty then ((⟨[], 0, []⟩ : FinLTS), 1, 0)
      else (redFinLTS x (dedupNat p.1.ground) (maximalAntichain p.1),
        (maximalAntichain p.1).length + 2,
        baseTrCount x (maximalAntichain p.1) + p.2)) = setCoverToMinLTS x :=
    funext fun p => (setCoverToMinLTS_eq x p).symm
  exact hfun ▸ hite

/-! ### Properties of `maximalAntichain` -/

private theorem filter_ext_of_iff {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = true ↔ q a = true) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : p a = q a := by
      cases hp : p a <;> cases hq : q a
      · rfl
      · exfalso
        have := (h a List.mem_cons_self).mpr hq
        rw [hp] at this; exact Bool.false_ne_true this
      · exfalso
        have := (h a List.mem_cons_self).mp hp
        rw [hq] at this; exact Bool.false_ne_true this
      · rfl
    simp only [List.filter_cons, ha]
    split
    · exact congrArg (a :: ·) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    · exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem mem_dedupNat_iff (l : List ℕ) (a : ℕ) : a ∈ dedupNat l ↔ a ∈ l :=
  List.mem_eraseDupsBy_eq

theorem nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup :=
  List.nodup_eraseDupsBy_eq l

private theorem isSubsetList_eq_true_iff (A B : List ℕ) :
    isSubsetList A B = true ↔ ∀ a ∈ A, a ∈ B := by
  simp [isSubsetList]

/-- Invariants of a normalized antichain set system `(U, 𝒜)` produced by `maximalAntichain`. -/
structure NormalizedSystem (U : List ℕ) (𝒜 : List (List ℕ)) : Prop where
  /-- Ground list has no duplicates. -/
  U_nodup : U.Nodup
  /-- Ground list is nonempty. -/
  U_nonempty : U ≠ []
  /-- Family list has no duplicate sets. -/
  𝒜_nodup : 𝒜.Nodup
  /-- Every set in `𝒜` is duplicate-free, nonempty, and contained in `U`. -/
  mem_sub : ∀ A ∈ 𝒜, A.Nodup ∧ A ≠ [] ∧ ∀ a ∈ A, a ∈ U
  /-- Inclusion-incomparability (antichain property). -/
  antichain : ∀ i j : Fin 𝒜.length, (∀ a ∈ 𝒜[i], a ∈ 𝒜[j]) → i = j
  /-- Every element of `U` belongs to at least one set in `𝒜`. -/
  covers : ∀ a ∈ U, ∃ i : Fin 𝒜.length, a ∈ 𝒜[i]

/-- For a coverable set system with nonempty ground set, `(dedupNat S.ground, maximalAntichain S)`
satisfies `NormalizedSystem`. -/
theorem maximalAntichain_normalized {S : SetSystem} (hcov : S.Coverable)
    (hne : S.ground ≠ []) : NormalizedSystem (dedupNat S.ground) (maximalAntichain S) := by
  set U := dedupNat S.ground
  set raw := (S.sets.map fun A => U.filter fun u => decide (u ∈ A)).filter fun A => !A.isEmpty
  set uniq := raw.eraseDupsBy fun A B => decide (A = B)
  have hU_nd : U.Nodup := nodup_dedupNat S.ground
  have hU_ne : U ≠ [] := by
    intro hnil
    rcases List.exists_mem_of_ne_nil S.ground hne with ⟨a, ha⟩
    have haU : a ∈ U := (mem_dedupNat_iff S.ground a).mpr ha
    rw [hnil] at haU
    exact List.not_mem_nil haU
  have huniq_nd : uniq.Nodup := List.nodup_eraseDupsBy_eq raw
  have h𝒜_sub : (maximalAntichain S).Sublist uniq := List.filter_sublist
  have huniq_raw : ∀ A ∈ uniq, A ∈ raw := fun A hA => (List.eraseDupsBy_sublist raw).subset hA
  have hraw_form : ∀ A ∈ raw, (∃ B ∈ S.sets, A = U.filter fun u => decide (u ∈ B)) ∧ A ≠ [] := by
    intro A hA
    rw [List.mem_filter] at hA
    rcases List.mem_map.mp hA.1 with ⟨B, hB, rfl⟩
    refine ⟨⟨B, hB, rfl⟩, ?_⟩
    intro hnil
    simp [hnil] at hA
  have huniq_ext : ∀ A ∈ uniq, ∀ B ∈ uniq, (∀ a ∈ A, a ∈ B) → (∀ a ∈ B, a ∈ A) → A = B := by
    intro A hA B hB hAB hBA
    rcases (hraw_form A (huniq_raw A hA)).1 with ⟨A₀, _, rfl⟩
    rcases (hraw_form B (huniq_raw B hB)).1 with ⟨B₀, _, rfl⟩
    refine filter_ext_of_iff U fun u hu => ?_
    constructor
    · intro huA
      have := hAB u (List.mem_filter.mpr ⟨hu, huA⟩)
      exact (List.mem_filter.mp this).2
    · intro huB
      have := hBA u (List.mem_filter.mpr ⟨hu, huB⟩)
      exact (List.mem_filter.mp this).2
  have huniq_len_lt : ∀ A ∈ uniq, ∀ B ∈ uniq, (∀ a ∈ A, a ∈ B) → A ≠ B → A.length < B.length := by
    intro A hA B hB hsub hneAB
    rcases (hraw_form A (huniq_raw A hA)).1 with ⟨A₀, _, rfl⟩
    rcases (hraw_form B (huniq_raw B hB)).1 with ⟨B₀, _, rfl⟩
    have hAnd : (U.filter fun u => decide (u ∈ A₀)).Nodup := hU_nd.filter _
    have hBnd : (U.filter fun u => decide (u ∈ B₀)).Nodup := hU_nd.filter _
    rw [← List.toFinset_card_of_nodup hAnd, ← List.toFinset_card_of_nodup hBnd]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    · intro heq
      apply hneAB
      refine huniq_ext _ hA _ hB hsub fun a ha => ?_
      exact List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr ha)
  have hex_max : ∀ A ∈ uniq, ∃ M ∈ maximalAntichain S, ∀ a ∈ A, a ∈ M := by
    intro A hA
    let cands : Finset (List ℕ) := uniq.toFinset.filter fun B => ∀ a ∈ A, a ∈ B
    have hcands_ne : cands.Nonempty :=
      ⟨A, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hA, fun _ ha => ha⟩⟩
    obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image cands List.length hcands_ne
    have hMuniq : M ∈ uniq := List.mem_toFinset.mp (Finset.mem_filter.mp hMmem).1
    have hAM : ∀ a ∈ A, a ∈ M := (Finset.mem_filter.mp hMmem).2
    refine ⟨M, ?_, hAM⟩
    change M ∈ uniq.filter fun X => !(uniq.any fun B => isSubsetList X B && decide (X ≠ B))
    rw [List.mem_filter]
    refine ⟨hMuniq, ?_⟩
    rw [Bool.not_eq_true', List.any_eq_false]
    intro B hB
    by_contra htrue
    rw [Bool.and_eq_true, isSubsetList_eq_true_iff, decide_eq_true_eq] at htrue
    have hBcands : B ∈ cands := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hB, fun a ha => htrue.1 a (hAM a ha)⟩
    have hlt := huniq_len_lt M hMuniq B hB htrue.1 htrue.2
    have hle := hMmax B hBcands
    omega
  refine ⟨hU_nd, hU_ne, huniq_nd.sublist h𝒜_sub, ?_, ?_, ?_⟩
  · intro A hA
    have hAraw := huniq_raw A (h𝒜_sub.subset hA)
    rcases hraw_form A hAraw with ⟨⟨B, _, rfl⟩, hAne⟩
    exact ⟨hU_nd.filter _, hAne, fun a ha => (List.mem_filter.mp ha).1⟩
  · intro i j hsub
    have hi_mem : (maximalAntichain S)[i] ∈ maximalAntichain S := List.getElem_mem i.isLt
    have hj_mem : (maximalAntichain S)[j] ∈ maximalAntichain S := List.getElem_mem j.isLt
    have hi_filt := (List.mem_filter.mp hi_mem).2
    have hj_uniq : (maximalAntichain S)[j] ∈ uniq := h𝒜_sub.subset hj_mem
    have heq : (maximalAntichain S)[i] = (maximalAntichain S)[j] := by
      by_contra hneij
      rw [Bool.not_eq_true', List.any_eq_false] at hi_filt
      exact hi_filt _ hj_uniq (by
        rw [Bool.and_eq_true, isSubsetList_eq_true_iff, decide_eq_true_eq]
        exact ⟨hsub, hneij⟩)
    exact Fin.ext ((List.Nodup.getElem_inj_iff (huniq_nd.sublist h𝒜_sub)).mp heq)
  · intro a haU
    obtain ⟨C, hC⟩ := hcov
    obtain ⟨idx, -, ha_idx⟩ := hC a ((mem_dedupNat_iff S.ground a).mp haU)
    let A₀ := U.filter fun u => decide (u ∈ S.sets[idx])
    have haA₀ : a ∈ A₀ := List.mem_filter.mpr ⟨haU, decide_eq_true ha_idx⟩
    have hA₀_raw : A₀ ∈ raw := by
      rw [List.mem_filter]
      refine ⟨List.mem_map.mpr ⟨S.sets[idx], List.getElem_mem idx.isLt, rfl⟩, ?_⟩
      cases hA₀ : A₀ with
      | nil => rw [hA₀] at haA₀; exact False.elim (List.not_mem_nil haA₀)
      | cons _ _ => rfl
    have hA₀_uniq : A₀ ∈ uniq := List.mem_eraseDupsBy_eq.mpr hA₀_raw
    obtain ⟨M, hM, hA₀M⟩ := hex_max A₀ hA₀_uniq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hM
    exact ⟨⟨i, hi⟩, hA₀M a haA₀⟩

/-- `maximalAntichain` preserves the Set Cover decision problem exactly. -/
theorem setCover_iff_maximalAntichain {S : SetSystem} (hcov : S.Coverable)
    (hne : S.ground ≠ []) (k : ℕ) :
    (S, k) ∈ SetCover ↔
      ∃ C : Finset (Fin (maximalAntichain S).length),
        (∀ a ∈ dedupNat S.ground, ∃ i ∈ C, a ∈ (maximalAntichain S)[i]) ∧ C.card ≤ k := by
  classical
  set U := dedupNat S.ground
  set raw := (S.sets.map fun A => U.filter fun u => decide (u ∈ A)).filter fun A => !A.isEmpty
  set uniq := raw.eraseDupsBy fun A B => decide (A = B)
  have hnorm := maximalAntichain_normalized hcov hne
  have h𝒜_sub : (maximalAntichain S).Sublist uniq := List.filter_sublist
  have huniq_raw : ∀ A ∈ uniq, A ∈ raw := fun A hA => (List.eraseDupsBy_sublist raw).subset hA
  constructor
  · rintro ⟨C₀, hC₀cov, hC₀card⟩
    have hsup : ∀ j : Fin S.sets.length, (∃ u ∈ U, u ∈ S.sets[j]) →
        ∃ i : Fin (maximalAntichain S).length, ∀ u ∈ U, u ∈ S.sets[j] →
          u ∈ (maximalAntichain S)[i] := by
      intro j ⟨u₀, hu₀U, hu₀j⟩
      let A₀ := U.filter fun u => decide (u ∈ S.sets[j])
      have hu₀A₀ : u₀ ∈ A₀ := List.mem_filter.mpr ⟨hu₀U, decide_eq_true hu₀j⟩
      have hA₀_raw : A₀ ∈ raw := by
        rw [List.mem_filter]
        refine ⟨List.mem_map.mpr ⟨S.sets[j], List.getElem_mem j.isLt, rfl⟩, ?_⟩
        cases h : A₀ with
        | nil => rw [h] at hu₀A₀; exact False.elim (List.not_mem_nil hu₀A₀)
        | cons _ _ => rfl
      have hA₀_uniq : A₀ ∈ uniq := List.mem_eraseDupsBy_eq.mpr hA₀_raw
      let cands : Finset (List ℕ) := uniq.toFinset.filter fun B => ∀ a ∈ A₀, a ∈ B
      have hcands_ne : cands.Nonempty :=
        ⟨A₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hA₀_uniq, fun _ ha => ha⟩⟩
      obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image cands List.length hcands_ne
      have hMuniq : M ∈ uniq := List.mem_toFinset.mp (Finset.mem_filter.mp hMmem).1
      have hA₀M : ∀ a ∈ A₀, a ∈ M := (Finset.mem_filter.mp hMmem).2
      have hM_in_𝒜 : M ∈ maximalAntichain S := by
        change M ∈ uniq.filter fun X => !(uniq.any fun B => isSubsetList X B && decide (X ≠ B))
        rw [List.mem_filter]
        refine ⟨hMuniq, ?_⟩
        rw [Bool.not_eq_true', List.any_eq_false]
        intro B hB
        by_contra htrue
        rw [Bool.and_eq_true, isSubsetList_eq_true_iff, decide_eq_true_eq] at htrue
        have hBcands : B ∈ cands := Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hB, fun a ha => htrue.1 a (hA₀M a ha)⟩
        have hMform := (List.mem_filter.mp (huniq_raw M hMuniq)).1
        have hBform := (List.mem_filter.mp (huniq_raw B hB)).1
        rcases List.mem_map.mp hMform with ⟨M₀, _, hMeq⟩
        rcases List.mem_map.mp hBform with ⟨B₀, _, hBeq⟩
        have hMnd : M.Nodup := hMeq ▸ hnorm.U_nodup.filter _
        have hBnd : B.Nodup := hBeq ▸ hnorm.U_nodup.filter _
        have hlt : M.length < B.length := by
          rw [← List.toFinset_card_of_nodup hMnd, ← List.toFinset_card_of_nodup hBnd]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro x hx
            exact List.mem_toFinset.mpr (htrue.1 x (List.mem_toFinset.mp hx))
          · intro heq
            apply htrue.2
            rw [← hMeq, ← hBeq]
            refine filter_ext_of_iff U fun u hu => ?_
            have hiff : u ∈ M ↔ u ∈ B := by
              rw [← List.mem_toFinset, ← List.mem_toFinset, heq]
            rw [← hMeq, ← hBeq, List.mem_filter, List.mem_filter] at hiff
            exact ⟨fun h => (hiff.mp ⟨hu, h⟩).2, fun h => (hiff.mpr ⟨hu, h⟩).2⟩
        have hle := hMmax B hBcands
        omega
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hM_in_𝒜
      exact ⟨⟨i, hi⟩, fun u huU huj => hA₀M u (List.mem_filter.mpr ⟨huU, decide_eq_true huj⟩)⟩
    let C₀' := C₀.filter fun j => ∃ u ∈ U, u ∈ S.sets[j]
    have hexU : ∃ u, u ∈ U := List.exists_mem_of_ne_nil U hnorm.U_nonempty
    let i_default : Fin (maximalAntichain S).length :=
      (hnorm.covers hexU.choose hexU.choose_spec).choose
    let f : Fin S.sets.length → Fin (maximalAntichain S).length := fun j =>
      if h : ∃ u ∈ U, u ∈ S.sets[j] then (hsup j h).choose else i_default
    refine ⟨C₀'.image f, ?_, ?_⟩
    · intro a haU
      obtain ⟨j, hjC₀, haj⟩ := hC₀cov a ((mem_dedupNat_iff S.ground a).mp haU)
      have hjne : ∃ u ∈ U, u ∈ S.sets[j] := ⟨a, haU, haj⟩
      have hj' : j ∈ C₀' := Finset.mem_filter.mpr ⟨hjC₀, hjne⟩
      refine ⟨f j, Finset.mem_image_of_mem f hj', ?_⟩
      simp only [f, hjne, ↓reduceDIte]
      exact (hsup j hjne).choose_spec a haU haj
    · exact (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans hC₀card)
  · rintro ⟨C, hCcov, hCcard⟩
    have hpre : ∀ i : Fin (maximalAntichain S).length,
        ∃ j : Fin S.sets.length, ∀ a ∈ (maximalAntichain S)[i], a ∈ S.sets[j] := by
      intro i
      have hi_raw := huniq_raw _ (h𝒜_sub.subset (List.getElem_mem i.isLt))
      rcases List.mem_map.mp (List.mem_filter.mp hi_raw).1 with ⟨B, hB, hBeq⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB
      refine ⟨⟨j, hj⟩, fun a ha => ?_⟩
      simp only [Fin.getElem_fin] at ha ⊢
      rw [← hBeq, List.mem_filter] at ha
      exact of_decide_eq_true ha.2
    let g : Fin (maximalAntichain S).length → Fin S.sets.length := fun i => (hpre i).choose
    refine ⟨C.image g, ?_, Finset.card_image_le.trans hCcard⟩
    intro u hu
    obtain ⟨i, hiC, hui⟩ := hCcov u ((mem_dedupNat_iff S.ground u).mpr hu)
    exact ⟨g i, Finset.mem_image_of_mem g hiC, (hpre i).choose_spec u hui⟩

end

end Papers.arxiv_2606_21450
