module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "How far from the edge
   need a population be to survive? A probability model", arXiv:2602.08712,
   https://arxiv.org/abs/2602.08712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Renewal.Count

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.GeneratingFunction
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Continuous-Time Branching Random Walk Construction and Monotone Couplings

This module constructs under standard Lean axioms the canonical probability space, genealogical
Ulam–Harris dynamics, survival and extinction events, and monotone couplings for the
one-dimensional continuous-time branching random walk on `ℤ` and its restrictions to the finite
intervals `I_N = {-N, -N + 1, ..., N - 1, N}` studied by Rinaldo B. Schinazi (`arXiv:2602.08712`).

Each individual dies at rate `1` and independently gives birth at rate `λ` onto each
nearest-neighbor site `y` with `|x - y| = 1`, with no limit on the number of individuals per site.
When restricted to a spatial domain `S ⊆ ℤ` (in particular `I_N = [-N, N] ∩ ℤ`), births across the
boundary of `S` are suppressed. All processes across all domains `S` and birth rates `λ` are
coupled on a single canonical product probability space of independent exponential lifetimes and
exponential interarrival streams indexed by initial particles and Ulam–Harris genealogical words.

## Main declarations

* `Papers.«arxiv-2602.08712».boxSet`, `Papers.«arxiv-2602.08712».boxFinset`,
  `Papers.«arxiv-2602.08712».dirStep`: the spatial box `I_N = [-N, N] ∩ ℤ`, nearest-neighbor
  steps `±1`, and boundary (`1`) versus interior (`2`) neighbor degrees in `I_N`.
* `Papers.«arxiv-2602.08712».InitParticle`, `Papers.«arxiv-2602.08712».activeInitFinset`,
  `Papers.«arxiv-2602.08712».BrwStep`, `Papers.«arxiv-2602.08712».NodeLocalSample`,
  `Papers.«arxiv-2602.08712».SingleTreeSample`, `Papers.«arxiv-2602.08712».BrwSample`:
  Ulam–Harris sample spaces and canonical product probability measures `clockStreamMeasure`,
  `nodeLocalMeasure`, `singleTreeMeasure`, and `brwMeasure`.
* `Papers.«arxiv-2602.08712».treeShift`, `Papers.«arxiv-2602.08712».nodeLifetime`,
  `Papers.«arxiv-2602.08712».dirStream`, `Papers.«arxiv-2602.08712».partialInterarrivalSum`,
  `Papers.«arxiv-2602.08712».birthArrivalAge`: subtree shifts, local lifetimes and directional
  arrival ages, mutual independence of local clocks, and Poisson count laws.
* `Papers.«arxiv-2602.08712».walkPos`, `Papers.«arxiv-2602.08712».staysIn`,
  `Papers.«arxiv-2602.08712».isBornTree`, `Papers.«arxiv-2602.08712».birthTimeTree`,
  `Papers.«arxiv-2602.08712».isAliveTreeAt`: recursive spatial positions, domain confinement,
  birth predicates, birth times, and alive-at-time-`t` predicates.
* `Papers.«arxiv-2602.08712».aliveParticles`, `Papers.«arxiv-2602.08712».totalAliveParticles`,
  `Papers.«arxiv-2602.08712».bornGenParticles`, `Papers.«arxiv-2602.08712».sitePopCount`,
  `Papers.«arxiv-2602.08712».popCount`, `Papers.«arxiv-2602.08712».boxPopCount`,
  `Papers.«arxiv-2602.08712».survivesOn`, `Papers.«arxiv-2602.08712».diesOutOn`: multi-ancestor
  particle sets, population counts, survival and extinction events, Borel measurability, and
  multi-ancestor product factorization.
* `Papers.«arxiv-2602.08712».CoinSample`, `Papers.«arxiv-2602.08712».coinMeasure`,
  `Papers.«arxiv-2602.08712».isCoinAccepted`,
  `Papers.«arxiv-2602.08712».coinFilteredAliveParticles`,
  `Papers.«arxiv-2602.08712».hasLaw_thinnedStreamCount_poissonMeasure`: domain monotonicity,
  generation-level rate monotonicity, coin-flip birth-filtering domination, and exact Poisson
  thinning for rate-`λ₁` arrivals obtained from a rate-`λ₂` stream (`0 < λ₁ < λ₂`).

## Source correspondence

* Section 1 (lines 58–66) and Section 3 (line 86): spatial lattice `ℤ`, finite interval `I_N`,
  nearest-neighbor transitions `|x - y| = 1`, and minimal two-site boundary `{-N, N}` where each
  boundary site has `1` neighbor inside `I_N` while interior sites have `2`.
* Section 4.1 (lines 91–98): simultaneous graphical construction of the branching random walk on
  `ℤ` and on `I_N` for all `N ≥ 1` from independent rate-`1` exponential lifetimes and two
  independent rate-`λ` Poisson arrival processes per individual.
* Section 4.2 (lines 99–104): monotonicity in `λ` via independent `λ₁ / λ₂` coin-flip birth
  thinning of a rate-`λ₂` process, and monotonicity in `N` (and general domains `S₁ ⊆ S₂`) via
  suppression of births leaving the smaller box.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2602_08712

/-! ### 1. Spatial Box and Nearest-Neighbor Geometry -/

/-- The integer interval `[-N, N] ∩ ℤ` as a subset of `ℤ`. -/
def boxSet (N : ℕ) : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)

/-- Defining unfolding of `boxSet`. -/
theorem boxSet_def (N : ℕ) : boxSet N = Set.Icc (-(N : ℤ)) (N : ℤ) := rfl

/-- The integer interval `[-N, N] ∩ ℤ` as a finite set of integers. -/
def boxFinset (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Defining unfolding of `boxFinset`. -/
theorem boxFinset_def (N : ℕ) : boxFinset N = Finset.Icc (-(N : ℤ)) (N : ℤ) := rfl

/-- Coercing `boxFinset N` to `Set ℤ` yields `boxSet N`. -/
@[simp, grind =]
theorem coe_boxFinset (N : ℕ) : (boxFinset N : Set ℤ) = boxSet N := by
  simp [boxFinset_def, boxSet_def]

/-- Membership in `boxSet N` is boundedness between `-N` and `N`. -/
@[simp, grind =]
theorem mem_boxSet_iff {N : ℕ} {x : ℤ} : x ∈ boxSet N ↔ -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) := by
  simp [boxSet_def]

/-- Membership in `boxFinset N` is boundedness between `-N` and `N`. -/
@[simp, grind =]
theorem mem_boxFinset_iff {N : ℕ} {x : ℤ} : x ∈ boxFinset N ↔ -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) := by
  simp [boxFinset_def]

/-- An integer lies in `boxSet N` if and only if its absolute value is at most `N`. -/
theorem mem_boxSet_iff_natAbs_le {N : ℕ} {x : ℤ} : x ∈ boxSet N ↔ x.natAbs ≤ N := by
  rw [mem_boxSet_iff]; omega

/-- The origin `0` belongs to `boxSet N` for every `N : ℕ`. -/
theorem zero_mem_boxSet (N : ℕ) : (0 : ℤ) ∈ boxSet N := by simp

/-- The spatial boxes `boxSet N` are monotone in the half-width `N`. -/
theorem boxSet_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : boxSet N₁ ⊆ boxSet N₂ := by
  intro x hx; rw [mem_boxSet_iff] at hx ⊢; omega

/-- Every spatial box `boxSet N` is finite. -/
theorem finite_boxSet (N : ℕ) : (boxSet N).Finite := by
  rw [← coe_boxFinset]; exact (boxFinset N).finite_toSet

/-- The finite interval `boxFinset N` has `2 * N + 1` lattice sites. -/
@[simp]
theorem card_boxFinset (N : ℕ) : (boxFinset N).card = 2 * N + 1 := by
  rw [boxFinset_def, Int.card_Icc]; omega

/-- Nearest-neighbor step on `ℤ` indexed by `dir : Bool` (`false` for `-1`, `true` for `+1`). -/
def dirStep (dir : Bool) : ℤ := if dir then 1 else -1

/-- Defining unfolding of `dirStep`. -/
theorem dirStep_def (dir : Bool) : dirStep dir = if dir then 1 else -1 := rfl

/-- Leftward nearest-neighbor displacement. -/
@[simp, grind =]
theorem dirStep_false : dirStep false = -1 := rfl

/-- Rightward nearest-neighbor displacement. -/
@[simp, grind =]
theorem dirStep_true : dirStep true = 1 := rfl

/-- Every directional step has unit integer distance. -/
@[simp]
theorem natAbs_dirStep (dir : Bool) : (dirStep dir).natAbs = 1 := by cases dir <;> rfl

/-- Two integers differ by `±1` iff the second equals `x + dirStep dir` for some `dir : Bool`. -/
theorem eq_sub_one_or_eq_add_one_iff_exists_dirStep (x y : ℤ) :
    (y = x - 1 ∨ y = x + 1) ↔ ∃ dir : Bool, y = x + dirStep dir := by
  simp only [Bool.exists_bool, dirStep_false, dirStep_true]; omega

/-- Nearest-neighbor adjacency `|x - y| = 1` in `ℤ` is equivalent to `y = x + dirStep dir`. -/
theorem natAbs_sub_eq_one_iff_exists_dirStep (x y : ℤ) :
    (x - y).natAbs = 1 ↔ ∃ dir : Bool, y = x + dirStep dir := by
  rw [← eq_sub_one_or_eq_add_one_iff_exists_dirStep]; omega

/-- For `1 ≤ N`, the right boundary site `N` has `1` nearest neighbor inside `boxFinset N`. -/
theorem card_neighbors_boxFinset_right {N : ℕ} (hN : 1 ≤ N) :
    ((boxFinset N).filter fun y ↦ ((N : ℤ) - y).natAbs = 1).card = 1 := by
  have hset : ((boxFinset N).filter fun y ↦ ((N : ℤ) - y).natAbs = 1) = {(N : ℤ) - 1} := by
    ext y; simp only [Finset.mem_filter, mem_boxFinset_iff, Finset.mem_singleton]; omega
  rw [hset, Finset.card_singleton]

/-- For `1 ≤ N`, the left boundary site `-N` has `1` nearest neighbor inside `boxFinset N`. -/
theorem card_neighbors_boxFinset_left {N : ℕ} (hN : 1 ≤ N) :
    ((boxFinset N).filter fun y ↦ (-(N : ℤ) - y).natAbs = 1).card = 1 := by
  have hset : ((boxFinset N).filter fun y ↦ (-(N : ℤ) - y).natAbs = 1) = {-(N : ℤ) + 1} := by
    ext y; simp only [Finset.mem_filter, mem_boxFinset_iff, Finset.mem_singleton]; omega
  rw [hset, Finset.card_singleton]

/-- Every interior site `-N < x < N` has `2` nearest neighbors inside `boxFinset N`. -/
theorem card_neighbors_boxFinset_interior {N : ℕ} {x : ℤ} (hx : -(N : ℤ) < x ∧ x < (N : ℤ)) :
    ((boxFinset N).filter fun y ↦ (x - y).natAbs = 1).card = 2 := by
  have hset : ((boxFinset N).filter fun y ↦ (x - y).natAbs = 1) = {x - 1, x + 1} := by
    ext y
    simp only [Finset.mem_filter, mem_boxFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hset]; exact Finset.card_pair (by omega)

/-! ### 2. Genealogical Ulam–Harris Space and Canonical Probability Measure -/

/-- Index `(x, m)` for a potential ancestor at site `x : ℤ` with multiplicity slot `m : ℕ`. -/
abbrev InitParticle : Type := ℤ × ℕ

/-- Finite set of active initial particles associated with `η₀ : ℤ →₀ ℕ`. -/
def activeInitFinset (η₀ : ℤ →₀ ℕ) : Finset InitParticle :=
  η₀.support.biUnion fun x ↦
    (Finset.range (η₀ x)).map ⟨fun m ↦ (x, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Defining unfolding of `activeInitFinset`. -/
theorem activeInitFinset_def (η₀ : ℤ →₀ ℕ) :
    activeInitFinset η₀ = η₀.support.biUnion fun x ↦
      (Finset.range (η₀ x)).map ⟨fun m ↦ (x, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := rfl

/-- An initial particle slot `p` belongs to `activeInitFinset η₀` iff `p.2 < η₀ p.1`. -/
@[simp, grind =]
theorem mem_activeInitFinset_iff {η₀ : ℤ →₀ ℕ} {p : InitParticle} :
    p ∈ activeInitFinset η₀ ↔ p.2 < η₀ p.1 := by
  rw [activeInitFinset_def, Finset.mem_biUnion]
  refine ⟨fun ⟨_, _, hm⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rcases Finset.mem_map.mp hm with ⟨m, hm', hmp⟩
    cases hmp; exact Finset.mem_range.mp hm'
  · exact ⟨p.1, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hp)),
      Finset.mem_map.mpr ⟨p.2, Finset.mem_range.mpr hp, Prod.ext rfl rfl⟩⟩

/-- The number of active initial particles equals the total initial population size. -/
theorem card_activeInitFinset (η₀ : ℤ →₀ ℕ) :
    (activeInitFinset η₀).card = η₀.sum fun _ n ↦ n := by
  rw [activeInitFinset_def, Finset.card_biUnion]
  · simp [Finsupp.sum]
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun p hpx hpy ↦ hxy ?_
    rcases Finset.mem_map.mp hpx with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hpy with ⟨_, _, h⟩
    exact (Prod.mk.inj h).1.symm

/-- One genealogical reproduction step `(dir, k)` (`dir : Bool`, `0`-based index `k : ℕ`). -/
abbrev BrwStep : Type := Bool × ℕ

/-- Local randomness at a Ulam–Harris node: raw lifetime and left/right interarrival streams. -/
abbrev NodeLocalSample : Type := ℝ × (ℕ → ℝ) × (ℕ → ℝ)

/-- Canonical product law of an infinite sequence of unit-rate exponential variables. -/
def clockStreamMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1

/-- Defining unfolding of `clockStreamMeasure`. -/
theorem clockStreamMeasure_def :
    clockStreamMeasure = Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1 := rfl

/-- `clockStreamMeasure` is a probability measure. -/
instance isProbabilityMeasure_clockStreamMeasure : IsProbabilityMeasure clockStreamMeasure := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one; rw [clockStreamMeasure_def]; infer_instance

/-- Canonical law at a single Ulam–Harris node: product of `expMeasure 1` and two clock streams. -/
def nodeLocalMeasure : Measure NodeLocalSample :=
  (ProbabilityTheory.expMeasure 1).prod (clockStreamMeasure.prod clockStreamMeasure)

/-- Defining unfolding of `nodeLocalMeasure`. -/
theorem nodeLocalMeasure_def :
    nodeLocalMeasure =
      (ProbabilityTheory.expMeasure 1).prod (clockStreamMeasure.prod clockStreamMeasure) := rfl

/-- `nodeLocalMeasure` is a probability measure. -/
instance isProbabilityMeasure_nodeLocalMeasure : IsProbabilityMeasure nodeLocalMeasure := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one; rw [nodeLocalMeasure_def]; infer_instance

/-- Genealogical sample space for the family tree rooted at a single initial individual. -/
abbrev SingleTreeSample : Type := List BrwStep → NodeLocalSample

/-- Canonical product probability measure on `SingleTreeSample`. -/
def singleTreeMeasure : Measure SingleTreeSample :=
  Measure.infinitePi fun _ : List BrwStep ↦ nodeLocalMeasure

/-- Defining unfolding of `singleTreeMeasure`. -/
theorem singleTreeMeasure_def :
    singleTreeMeasure = Measure.infinitePi fun _ : List BrwStep ↦ nodeLocalMeasure := rfl

/-- `singleTreeMeasure` is a probability measure. -/
instance isProbabilityMeasure_singleTreeMeasure : IsProbabilityMeasure singleTreeMeasure := by
  rw [singleTreeMeasure_def]; infer_instance

/-- Full canonical sample space for multi-ancestor branching random walks. -/
abbrev BrwSample : Type := InitParticle → SingleTreeSample

/-- Canonical product probability measure on `BrwSample`. -/
def brwMeasure : Measure BrwSample :=
  Measure.infinitePi fun _ : InitParticle ↦ singleTreeMeasure

/-- Defining unfolding of `brwMeasure`. -/
theorem brwMeasure_def :
    brwMeasure = Measure.infinitePi fun _ : InitParticle ↦ singleTreeMeasure := rfl

/-- `brwMeasure` is a probability measure. -/
instance isProbabilityMeasure_brwMeasure : IsProbabilityMeasure brwMeasure := by
  rw [brwMeasure_def]; infer_instance

/-- Evaluation at `p` preserves measure from `brwMeasure` to `singleTreeMeasure`. -/
theorem measurePreserving_eval_brwMeasure (p : InitParticle) :
    MeasurePreserving (fun ω : BrwSample ↦ ω p) brwMeasure singleTreeMeasure := by
  rw [brwMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : InitParticle ↦ singleTreeMeasure) p

/-- Under `brwMeasure`, the family trees of distinct initial particles are mutually independent. -/
theorem iIndepFun_eval_brwMeasure :
    iIndepFun (fun (p : InitParticle) (ω : BrwSample) ↦ ω p) brwMeasure := by
  rw [brwMeasure_def]
  exact iIndepFun_infinitePi
    (X := fun _ : InitParticle ↦ (id : SingleTreeSample → SingleTreeSample)) fun _ ↦ measurable_id

/-- Subtree shift operator extracting the descendant tree rooted at child step `s`. -/
def treeShift (s : BrwStep) (ω : SingleTreeSample) : SingleTreeSample := fun u ↦ ω (s :: u)

/-- Defining unfolding of `treeShift`. -/
theorem treeShift_def (s : BrwStep) (ω : SingleTreeSample) :
    treeShift s ω = fun u ↦ ω (s :: u) := rfl

/-- Pointwise evaluation of `treeShift`. -/
@[simp, grind =]
theorem treeShift_apply (s : BrwStep) (ω : SingleTreeSample) (u : List BrwStep) :
    treeShift s ω u = ω (s :: u) := rfl

/-- The subtree shift operator `treeShift s` is measurable. -/
@[fun_prop]
theorem measurable_treeShift (s : BrwStep) : Measurable (treeShift s) :=
  Measurable.of_eval fun u ↦ measurable_pi_apply (s :: u)

/-- Each subtree shift `treeShift s` preserves `singleTreeMeasure`. -/
theorem measurePreserving_treeShift (s : BrwStep) :
    MeasurePreserving (treeShift s) singleTreeMeasure singleTreeMeasure := by
  refine ⟨measurable_treeShift s, ?_⟩
  rw [singleTreeMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ (List.cons.inj h).2)

/-- Under `singleTreeMeasure`, `ω []` is independent of `s ↦ treeShift s ω`. -/
theorem indepFun_root_treeShift :
    IndepFun (fun ω : SingleTreeSample ↦ ω [])
      (fun ω : SingleTreeSample ↦ fun s : BrwStep ↦ treeShift s ω) singleTreeMeasure := by
  rw [singleTreeMeasure_def]
  have hST : Disjoint ({[]} : Set (List BrwStep)) {u | u ≠ []} :=
    Set.disjoint_singleton_left.mpr (by simp)
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : List BrwStep ↦ nodeLocalMeasure) hST).comp (measurable_pi_apply ⟨[], rfl⟩)
    (Measurable.of_eval fun s ↦ Measurable.of_eval fun u ↦
      measurable_pi_apply ⟨s :: u, List.cons_ne_nil s u⟩)

/-- Under `singleTreeMeasure`, the shifted subtrees `(treeShift s)_{s : BrwStep}` are mutually
independent. -/
theorem iIndepFun_treeShift : iIndepFun (fun s : BrwStep ↦ treeShift s) singleTreeMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_treeShift]
  simp_rw [(measurePreserving_treeShift _).map_eq]
  let g : (Σ _ : BrwStep, List BrwStep) → List BrwStep := fun p ↦ p.1 :: p.2
  have hg : Function.Injective g := by
    rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ h; rcases List.cons.inj h with ⟨rfl, rfl⟩; rfl
  have hmap : singleTreeMeasure.map (fun ω (p : Σ _ : BrwStep, List BrwStep) ↦ ω (g p)) =
      Measure.infinitePi (fun _ : (Σ _ : BrwStep, List BrwStep) ↦ nodeLocalMeasure) := by
    rw [singleTreeMeasure_def]; exact Measure.map_infinitePi_infinitePi_of_inj hg
  let e := MeasurableEquiv.piCurry (fun (_ : BrwStep) (_ : List BrwStep) ↦ NodeLocalSample)
  have hcurry : (fun ω : SingleTreeSample ↦ fun s : BrwStep ↦ treeShift s ω) =
      e ∘ (fun ω (p : Σ _ : BrwStep, List BrwStep) ↦ ω (g p)) := by
    funext ω s u; simp [e, g, Sigma.curry]
  rw [hcurry, ← Measure.map_map e.measurable (Measurable.of_eval fun p ↦ measurable_pi_apply (g p)),
    hmap]
  exact Measure.infinitePi_map_piCurry (fun (_ : BrwStep) (_ : List BrwStep) ↦ nodeLocalMeasure)

/-- Nonnegative lifetime `max loc.1 0` of a node from its local sample. -/
def nodeLifetime (loc : NodeLocalSample) : ℝ := max loc.1 0

/-- Defining unfolding of `nodeLifetime`. -/
theorem nodeLifetime_def (loc : NodeLocalSample) : nodeLifetime loc = max loc.1 0 := rfl

/-- Every node lifetime is nonnegative. -/
theorem nodeLifetime_nonneg (loc : NodeLocalSample) : 0 ≤ nodeLifetime loc := le_max_right _ _

/-- `nodeLifetime` is measurable. -/
@[fun_prop]
theorem measurable_nodeLifetime : Measurable nodeLifetime := measurable_fst.max measurable_const

/-- Under `nodeLocalMeasure`, `nodeLifetime` has the unit-rate exponential law `expMeasure 1`. -/
theorem hasLaw_nodeLifetime :
    HasLaw nodeLifetime (ProbabilityTheory.expMeasure 1) nodeLocalMeasure := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  have hfst : HasLaw Prod.fst (ProbabilityTheory.expMeasure 1) nodeLocalMeasure := by
    rw [nodeLocalMeasure_def]; exact MeasureTheory.measurePreserving_fst.hasLaw
  refine hfst.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hfst] with loc hloc
  exact max_eq_left hloc.le

/-- Directional interarrival stream of a node (`loc.2.1` for `false`, `loc.2.2` for `true`). -/
def dirStream (loc : NodeLocalSample) (dir : Bool) : ℕ → ℝ := if dir then loc.2.2 else loc.2.1

/-- Defining unfolding of `dirStream`. -/
theorem dirStream_def (loc : NodeLocalSample) (dir : Bool) :
    dirStream loc dir = if dir then loc.2.2 else loc.2.1 := rfl

/-- Leftward interarrival stream `dirStream loc false`. -/
@[simp, grind =]
theorem dirStream_false (loc : NodeLocalSample) : dirStream loc false = loc.2.1 := rfl

/-- Rightward interarrival stream `dirStream loc true`. -/
@[simp, grind =]
theorem dirStream_true (loc : NodeLocalSample) : dirStream loc true = loc.2.2 := rfl

/-- `dirStream · dir` is measurable for each direction `dir`. -/
@[fun_prop]
theorem measurable_dirStream (dir : Bool) :
    Measurable fun loc : NodeLocalSample ↦ dirStream loc dir := by
  cases dir
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd

/-- Projecting `nodeLocalMeasure` onto `dirStream · dir` preserves measure to
`clockStreamMeasure`. -/
theorem measurePreserving_dirStream (dir : Bool) :
    MeasurePreserving (fun loc : NodeLocalSample ↦ dirStream loc dir)
      nodeLocalMeasure clockStreamMeasure := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  rw [nodeLocalMeasure_def]
  cases dir
  · exact MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd
  · exact MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd

/-- Partial sum of the first `n` nonnegative-clamped interarrival times of a stream `w`. -/
def partialInterarrivalSum (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range n, max (w j) 0

/-- Defining unfolding of `partialInterarrivalSum`. -/
theorem partialInterarrivalSum_def (n : ℕ) (w : ℕ → ℝ) :
    partialInterarrivalSum n w = ∑ j ∈ Finset.range n, max (w j) 0 := rfl

/-- The empty partial interarrival sum is zero. -/
@[simp, grind =]
theorem partialInterarrivalSum_zero (w : ℕ → ℝ) : partialInterarrivalSum 0 w = 0 := by
  simp [partialInterarrivalSum_def]

/-- One-step recursion for `partialInterarrivalSum`. -/
@[simp, grind =]
theorem partialInterarrivalSum_succ (n : ℕ) (w : ℕ → ℝ) :
    partialInterarrivalSum (n + 1) w = partialInterarrivalSum n w + max (w n) 0 := by
  simp [partialInterarrivalSum_def, Finset.sum_range_succ]

/-- Every partial interarrival sum is nonnegative. -/
theorem partialInterarrivalSum_nonneg (n : ℕ) (w : ℕ → ℝ) : 0 ≤ partialInterarrivalSum n w :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- `partialInterarrivalSum · w` is monotone in the arrival index `n`. -/
theorem monotone_partialInterarrivalSum (w : ℕ → ℝ) :
    Monotone fun n ↦ partialInterarrivalSum n w :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [partialInterarrivalSum_succ]; exact le_add_of_nonneg_right (le_max_right _ _)

/-- `partialInterarrivalSum n` is measurable on streams `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_partialInterarrivalSum (n : ℕ) : Measurable (partialInterarrivalSum n) := by
  rw [funext (partialInterarrivalSum_def n)]
  exact Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_pi_apply j : Measurable fun w : ℕ → ℝ ↦ w j).max measurable_const

/-- Parent age at the `(k + 1)`-st reproduction attempt in direction `dir` at birth rate `lam`
(`0`-indexed by `k : ℕ`). Returns `-1` when `lam ≤ 0`. -/
def birthArrivalAge (lam : ℝ) (loc : NodeLocalSample) (dir : Bool) (k : ℕ) : ℝ :=
  if 0 < lam then partialInterarrivalSum (k + 1) (dirStream loc dir) / lam else -1

/-- Defining unfolding of `birthArrivalAge`. -/
theorem birthArrivalAge_def (lam : ℝ) (loc : NodeLocalSample) (dir : Bool) (k : ℕ) :
    birthArrivalAge lam loc dir k =
      if 0 < lam then partialInterarrivalSum (k + 1) (dirStream loc dir) / lam else -1 := rfl

/-- For positive birth rate `lam`, `birthArrivalAge` is nonnegative. -/
theorem birthArrivalAge_nonneg {lam : ℝ} (hlam : 0 < lam) (loc : NodeLocalSample) (dir : Bool)
    (k : ℕ) : 0 ≤ birthArrivalAge lam loc dir k := by
  rw [birthArrivalAge_def, ite_eq_left hlam]
  exact div_nonneg (partialInterarrivalSum_nonneg _ _) hlam.le

/-- For `0 < lam₁ ≤ lam₂`, `birthArrivalAge` is antitone in the birth rate. -/
theorem birthArrivalAge_anti_rate {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂)
    (loc : NodeLocalSample) (dir : Bool) (k : ℕ) :
    birthArrivalAge lam₂ loc dir k ≤ birthArrivalAge lam₁ loc dir k := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  rw [birthArrivalAge_def, birthArrivalAge_def, ite_eq_left hlam₂, ite_eq_left hlam₁]
  exact div_le_div_of_nonneg_left (partialInterarrivalSum_nonneg _ _) hlam₁ hlam

/-- `birthArrivalAge lam · dir k` is measurable on `NodeLocalSample`. -/
@[fun_prop]
theorem measurable_birthArrivalAge (lam : ℝ) (dir : Bool) (k : ℕ) :
    Measurable fun loc : NodeLocalSample ↦ birthArrivalAge lam loc dir k := by
  by_cases hlam : 0 < lam
  · have heq : (fun loc : NodeLocalSample ↦ birthArrivalAge lam loc dir k) =
        fun loc ↦ partialInterarrivalSum (k + 1) (dirStream loc dir) / lam := by
      ext loc; rw [birthArrivalAge_def, ite_eq_left hlam]
    rw [heq]
    exact ((measurable_partialInterarrivalSum (k + 1)).comp (measurable_dirStream dir)).div_const _
  · have heq : (fun loc : NodeLocalSample ↦ birthArrivalAge lam loc dir k) = fun _ ↦ -1 := by
      ext loc; rw [birthArrivalAge_def, ite_eq_right hlam]
    rw [heq]; exact measurable_const

/-- Dependent carrier indexing the three local random components at a node (`none` for lifetime,
`some dir` for directional stream). -/
abbrev NodeLocalFactor : Option Bool → Type
  | none => ℝ
  | some _ => ℕ → ℝ

/-- Measurable space structure on `NodeLocalFactor i`. -/
instance instMeasurableSpaceNodeLocalFactor (i : Option Bool) :
    MeasurableSpace (NodeLocalFactor i) := by cases i <;> infer_instance

/-- Family of the three local components `(nodeLifetime, leftStream, rightStream)` of a node. -/
abbrev nodeLocalComponent : (i : Option Bool) → NodeLocalSample → NodeLocalFactor i
  | none => nodeLifetime
  | some dir => fun loc ↦ dirStream loc dir

/-- Mutual independence of `nodeLifetime`, `fun loc ↦ loc.2.1`, and `fun loc ↦ loc.2.2` under
`nodeLocalMeasure`. -/
theorem iIndepFun_nodeLocalComponent : iIndepFun nodeLocalComponent nodeLocalMeasure := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  let raw : (i : Option Bool) → NodeLocalSample → NodeLocalFactor i
    | none => Prod.fst
    | some dir => fun loc ↦ dirStream loc dir
  let clamp : (i : Option Bool) → NodeLocalFactor i → NodeLocalFactor i
    | none => fun x ↦ max x 0
    | some _ => id
  have hraw : iIndepFun raw nodeLocalMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    classical
    let A : (i : Option Bool) → Set (NodeLocalFactor i) :=
      fun i ↦ if i ∈ S then sets i else Set.univ
    have hinter : (⋂ i ∈ S, raw i ⁻¹' sets i) = A none ×ˢ (A (some false) ×ˢ A (some true)) := by
      ext ⟨x, w1, w2⟩; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A]
      refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hx, hw1, hw2⟩ i hi ↦ ?_⟩
      · by_cases h0 : (none : Option Bool) ∈ S <;>
          [exact (ite_eq_left h0).symm ▸ h none h0; simp [h0]]
      · by_cases h1 : some false ∈ S <;>
          [exact (ite_eq_left h1).symm ▸ h (some false) h1; simp [h1]]
      · by_cases h2 : some true ∈ S <;>
          [exact (ite_eq_left h2).symm ▸ h (some true) h2; simp [h2]]
      · rcases i with _ | _ | _ <;> [rwa [ite_eq_left hi] at hx;
          rwa [ite_eq_left hi] at hw1; rwa [ite_eq_left hi] at hw2]
    have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
    have hsub : (∏ i ∈ S, nodeLocalMeasure (raw i ⁻¹' sets i)) =
        ∏ i ∈ (Finset.univ : Finset (Option Bool)),
          if i ∈ S then nodeLocalMeasure (raw i ⁻¹' sets i) else 1 := by
      rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext i; simp) (fun _ _ ↦ rfl)
    rw [hinter, hsub, huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, nodeLocalMeasure_def, Measure.prod_prod, Measure.prod_prod]
    congr 1
    · by_cases h0 : (none : Option Bool) ∈ S
      · rw [ite_eq_left h0, show A none = sets none from ite_eq_left h0, ← nodeLocalMeasure_def]
        exact (by rw [nodeLocalMeasure_def]; exact MeasureTheory.measurePreserving_fst :
          MeasurePreserving Prod.fst nodeLocalMeasure (expMeasure 1)).measure_preimage
          (hsets none h0).nullMeasurableSet |>.symm
      · simp [A, h0]
    · congr 1
      · by_cases h1 : some false ∈ S
        · rw [ite_eq_left h1, show A (some false) = sets (some false) from ite_eq_left h1,
            ← nodeLocalMeasure_def, (measurePreserving_dirStream false).measure_preimage
              (hsets (some false) h1).nullMeasurableSet]
        · simp [A, h1]
      · by_cases h2 : some true ∈ S
        · rw [ite_eq_left h2, show A (some true) = sets (some true) from ite_eq_left h2,
            ← nodeLocalMeasure_def, (measurePreserving_dirStream true).measure_preimage
              (hsets (some true) h2).nullMeasurableSet]
        · simp [A, h2]
  have hcomp : nodeLocalComponent = fun i ↦ clamp i ∘ raw i := by funext i loc; cases i <;> rfl
  rw [hcomp]; refine hraw.comp clamp fun i ↦ ?_
  cases i <;> [exact measurable_id.max measurable_const; exact measurable_id]

/-- Independence of `nodeLifetime` and `fun loc ↦ loc.2.1` under `nodeLocalMeasure`. -/
theorem indepFun_nodeLifetime_leftStream :
    IndepFun nodeLifetime (fun loc : NodeLocalSample ↦ loc.2.1) nodeLocalMeasure :=
  iIndepFun_nodeLocalComponent.indepFun (by decide : (none : Option Bool) ≠ some false)

/-- Independence of `nodeLifetime` and `fun loc ↦ loc.2.2` under `nodeLocalMeasure`. -/
theorem indepFun_nodeLifetime_rightStream :
    IndepFun nodeLifetime (fun loc : NodeLocalSample ↦ loc.2.2) nodeLocalMeasure :=
  iIndepFun_nodeLocalComponent.indepFun (by decide : (none : Option Bool) ≠ some true)

/-- Independence of `fun loc ↦ loc.2.1` and `fun loc ↦ loc.2.2` under `nodeLocalMeasure`. -/
theorem indepFun_leftStream_rightStream :
    IndepFun (fun loc : NodeLocalSample ↦ loc.2.1)
      (fun loc : NodeLocalSample ↦ loc.2.2) nodeLocalMeasure :=
  iIndepFun_nodeLocalComponent.indepFun (by decide : (some false : Option Bool) ≠ some true)

/-- Independence of `nodeLifetime` and `dirStream · dir` under `nodeLocalMeasure`. -/
theorem indepFun_nodeLifetime_dirStream (dir : Bool) :
    IndepFun nodeLifetime (fun loc : NodeLocalSample ↦ dirStream loc dir) nodeLocalMeasure :=
  iIndepFun_nodeLocalComponent.indepFun (by simp : (none : Option Bool) ≠ some dir)

private lemma measurable_scaledCoord (lam : ℝ) (k : ℕ) :
    Measurable fun w : ℕ → ℝ ↦ Real.toNNReal (w k / lam) :=
  ((measurable_pi_apply k : Measurable fun w : ℕ → ℝ ↦ w k).div_const lam).real_toNNReal

private lemma arrival_stream_toNNReal_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (w : ℕ → ℝ) :
    (TauCeti.Probability.arrival
        (fun k (u : ℕ → ℝ) ↦ Real.toNNReal (u k / lam)) n w : ℝ) =
      partialInterarrivalSum n w / lam := by
  rw [TauCeti.Probability.arrival_def, partialInterarrivalSum_def, NNReal.coe_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.coe_toNNReal']
  by_cases hw : 0 ≤ w j
  · rw [max_eq_left (div_nonneg hw hlam.le), max_eq_left hw]
  · push Not at hw
    rw [max_eq_right (div_neg_of_neg_of_pos hw hlam).le, max_eq_right hw.le, zero_div]

private lemma iIndepFun_scaledStream {lam : ℝ} :
    iIndepFun (fun (k : ℕ) (w : ℕ → ℝ) ↦ Real.toNNReal (w k / lam)) clockStreamMeasure := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  rw [clockStreamMeasure_def]
  exact iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)
    (X := fun _ (x : ℝ) ↦ Real.toNNReal (x / lam))
    (fun _ ↦ (measurable_id.div_const lam).real_toNNReal)

private lemma hasLaw_scaledStream_expMeasure {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ ((Real.toNNReal (w k / lam) : ℝ≥0) : ℝ))
      (ProbabilityTheory.expMeasure (Real.toNNReal lam)) clockStreamMeasure := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  have heval : HasLaw (fun w : ℕ → ℝ ↦ w k)
      (ProbabilityTheory.expMeasure 1) clockStreamMeasure := by
    rw [clockStreamMeasure_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) k).hasLaw
  have hscale : HasLaw (fun w : ℕ → ℝ ↦ lam⁻¹ * w k)
      (ProbabilityTheory.expMeasure (Real.toNNReal lam)) clockStreamMeasure := by
    have hmap : HasLaw ((lam⁻¹ * ·) ∘ fun w : ℕ → ℝ ↦ w k)
        ((ProbabilityTheory.expMeasure 1).map (lam⁻¹ * ·)) clockStreamMeasure :=
      (hasLaw_map (measurable_const_mul lam⁻¹).aemeasurable).comp heval
    rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hlam), one_div, inv_inv] at hmap
    rw [Real.coe_toNNReal lam hlam.le]
    exact hmap
  refine hscale.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure heval] with w hw
  have hdiv : w k / lam = lam⁻¹ * w k := by ring
  rw [Real.coe_toNNReal', hdiv]
  exact max_eq_left (mul_pos (inv_pos.mpr hlam) hw).le

/-- Under `clockStreamMeasure`, the renewal count of a unit-rate exponential stream rescaled by
`lam > 0` up to time `t : ℝ≥0` has the `Poisson(lam * t)` distribution. -/
theorem hasLaw_renewalCountNat_clockStreamMeasure {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) :
    HasLaw (TauCeti.Probability.renewalCountNat
        (fun k (w : ℕ → ℝ) ↦ Real.toNNReal (w k / lam)) t)
      (ProbabilityTheory.poissonMeasure (Real.toNNReal lam * t)) clockStreamMeasure :=
  TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure
    iIndepFun_scaledStream (hasLaw_scaledStream_expMeasure hlam) t

/-- Under `clockStreamMeasure`, rescaled exponential arrivals almost surely do not explode. -/
theorem ae_tendsto_arrival_clockStreamMeasure {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ w ∂clockStreamMeasure,
      Tendsto (TauCeti.Probability.arrival
        (fun k (u : ℕ → ℝ) ↦ Real.toNNReal (u k / lam)) · w) atTop atTop :=
  TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
    iIndepFun_scaledStream (hasLaw_scaledStream_expMeasure hlam)

/-- Under `nodeLocalMeasure`, for `0 < lam` and `t : ℝ≥0`, the directional arrival count up to
time `t` has the `Poisson(lam * t)` distribution. -/
theorem hasLaw_dirRenewalCountNat_poissonMeasure {lam : ℝ} (hlam : 0 < lam) (dir : Bool)
    (t : ℝ≥0) :
    HasLaw (TauCeti.Probability.renewalCountNat
        (fun k (loc : NodeLocalSample) ↦ Real.toNNReal (dirStream loc dir k / lam)) t)
      (ProbabilityTheory.poissonMeasure (Real.toNNReal lam * t)) nodeLocalMeasure := by
  have hcomp : TauCeti.Probability.renewalCountNat
        (fun k (loc : NodeLocalSample) ↦ Real.toNNReal (dirStream loc dir k / lam)) t =
      TauCeti.Probability.renewalCountNat
        (fun k (w : ℕ → ℝ) ↦ Real.toNNReal (w k / lam)) t ∘
        (fun loc : NodeLocalSample ↦ dirStream loc dir) := by
    ext loc
    exact TauCeti.Probability.renewalCountNat_comp
      (fun k (w : ℕ → ℝ) ↦ Real.toNNReal (w k / lam))
      (fun loc : NodeLocalSample ↦ dirStream loc dir) t loc
  rw [hcomp]
  exact (hasLaw_renewalCountNat_clockStreamMeasure hlam t).comp
    (measurePreserving_dirStream dir).hasLaw

/-- Deterministic identity equating the `(k + 1)`-st renewal arrival of the rescaled directional
stream with `birthArrivalAge lam loc dir k` whenever `0 < lam`. -/
theorem coe_arrival_dirStream_eq_birthArrivalAge {lam : ℝ} (hlam : 0 < lam)
    (loc : NodeLocalSample) (dir : Bool) (k : ℕ) :
    (TauCeti.Probability.arrival
        (fun j (x : NodeLocalSample) ↦ Real.toNNReal (dirStream x dir j / lam)) (k + 1) loc : ℝ) =
      birthArrivalAge lam loc dir k := by
  rw [TauCeti.Probability.arrival_def,
    ← TauCeti.Probability.arrival_def (fun j (u : ℕ → ℝ) ↦ Real.toNNReal (u j / lam)) (k + 1)
      (dirStream loc dir),
    birthArrivalAge_def, ite_eq_left hlam]
  exact arrival_stream_toNNReal_eq hlam (k + 1) (dirStream loc dir)

/-- Under `nodeLocalMeasure`, for `0 < lam`, almost surely simultaneously for all `t : ℝ≥0` and all
`k : ℕ`, `k < renewalCountNat ... t` holds iff `birthArrivalAge lam loc dir k ≤ t`. -/
theorem ae_lt_dirRenewalCountNat_iff_birthArrivalAge_le {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    ∀ᵐ loc ∂nodeLocalMeasure, ∀ (t : ℝ≥0) (k : ℕ),
      k < TauCeti.Probability.renewalCountNat
          (fun j (x : NodeLocalSample) ↦ Real.toNNReal (dirStream x dir j / lam)) t loc ↔
        birthArrivalAge lam loc dir k ≤ (t : ℝ) := by
  have hae := (measurePreserving_dirStream dir).quasiMeasurePreserving.ae
    (ae_tendsto_arrival_clockStreamMeasure hlam)
  filter_upwards [hae] with loc hloc t k
  have hloc' : Tendsto (fun n ↦ TauCeti.Probability.arrival
      (fun j (x : NodeLocalSample) ↦ Real.toNNReal (dirStream x dir j / lam)) n loc)
      atTop atTop := by simpa only [TauCeti.Probability.arrival_def] using hloc
  rw [← Nat.succ_le_iff, TauCeti.Probability.le_renewalCountNat_iff hloc', ← NNReal.coe_le_coe,
    coe_arrival_dirStream_eq_birthArrivalAge hlam]

/-- Companion `k + 1 ≤ renewalCountNat` form of
`ae_lt_dirRenewalCountNat_iff_birthArrivalAge_le`. -/
theorem ae_succ_le_dirRenewalCountNat_iff_birthArrivalAge_le {lam : ℝ} (hlam : 0 < lam)
    (dir : Bool) :
    ∀ᵐ loc ∂nodeLocalMeasure, ∀ (t : ℝ≥0) (k : ℕ),
      k + 1 ≤ TauCeti.Probability.renewalCountNat
          (fun j (x : NodeLocalSample) ↦ Real.toNNReal (dirStream x dir j / lam)) t loc ↔
        birthArrivalAge lam loc dir k ≤ (t : ℝ) := by
  filter_upwards [ae_lt_dirRenewalCountNat_iff_birthArrivalAge_le hlam dir] with loc hloc t k
  rw [Nat.succ_le_iff, hloc t k]

/-! ### 3. Recursive Lineage Dynamics, Population Counts, and Survival Events -/

/-- Spatial position reached from `x₀ : ℤ` along Ulam–Harris word `u : List BrwStep`. -/
def walkPos (x₀ : ℤ) : List BrwStep → ℤ
  | [] => x₀
  | s :: u => walkPos (x₀ + dirStep s.1) u

/-- Base case of `walkPos` at `[]`. -/
@[simp, grind =]
theorem walkPos_nil (x₀ : ℤ) : walkPos x₀ [] = x₀ := rfl

/-- Cons recursion for `walkPos`. -/
@[simp, grind =]
theorem walkPos_cons (x₀ : ℤ) (s : BrwStep) (u : List BrwStep) :
    walkPos x₀ (s :: u) = walkPos (x₀ + dirStep s.1) u := rfl

/-- Concatenation law for `walkPos` along appended genealogical words. -/
@[simp]
theorem walkPos_append (x₀ : ℤ) (u v : List BrwStep) :
    walkPos x₀ (u ++ v) = walkPos (walkPos x₀ u) v := by
  induction u generalizing x₀ with
  | nil => rfl
  | cons s u ih => exact ih (x₀ + dirStep s.1)

/-- Predicate that every site visited along lineage `u` starting at `x₀` belongs to `S`. -/
def staysIn (S : Set ℤ) (x₀ : ℤ) : List BrwStep → Prop
  | [] => x₀ ∈ S
  | s :: u => x₀ ∈ S ∧ staysIn S (x₀ + dirStep s.1) u

/-- Base case of `staysIn` at `[]`. -/
@[simp, grind =]
theorem staysIn_nil (S : Set ℤ) (x₀ : ℤ) : staysIn S x₀ [] ↔ x₀ ∈ S := Iff.rfl

/-- Cons recursion for `staysIn`. -/
@[simp, grind =]
theorem staysIn_cons (S : Set ℤ) (x₀ : ℤ) (s : BrwStep) (u : List BrwStep) :
    staysIn S x₀ (s :: u) ↔ x₀ ∈ S ∧ staysIn S (x₀ + dirStep s.1) u := Iff.rfl

/-- Every genealogical word satisfies `staysIn Set.univ`. -/
@[simp]
theorem staysIn_univ (x₀ : ℤ) (u : List BrwStep) : staysIn Set.univ x₀ u := by
  induction u generalizing x₀ with
  | nil => trivial
  | cons s u ih => exact ⟨trivial, ih (x₀ + dirStep s.1)⟩

/-- `staysIn` is monotone with respect to domain inclusion `S₁ ⊆ S₂`. -/
theorem staysIn_mono {S₁ S₂ : Set ℤ} (hS : S₁ ⊆ S₂) {x₀ : ℤ} {u : List BrwStep}
    (hu : staysIn S₁ x₀ u) : staysIn S₂ x₀ u := by
  induction u generalizing x₀ with
  | nil => exact hS hu
  | cons s u ih => exact ⟨hS hu.1, ih hu.2⟩

/-- Any genealogical word satisfying `staysIn S x₀ u` ends at `walkPos x₀ u ∈ S`. -/
theorem walkPos_mem_of_staysIn {S : Set ℤ} {x₀ : ℤ} {u : List BrwStep}
    (hu : staysIn S x₀ u) : walkPos x₀ u ∈ S := by
  induction u generalizing x₀ with
  | nil => exact hu
  | cons s u ih => exact ih hu.2

/-- Predicate that Ulam–Harris individual `u` in tree `ω` starting at `x₀` is born on domain `S`
at birth rate `lam`. -/
def isBornTree (S : Set ℤ) (lam : ℝ) (ω : SingleTreeSample) (x₀ : ℤ) : List BrwStep → Prop
  | [] => x₀ ∈ S
  | s :: u =>
      x₀ ∈ S ∧ 0 < lam ∧ birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) ∧
        isBornTree S lam (treeShift s ω) (x₀ + dirStep s.1) u

/-- Base case of `isBornTree` at `[]`. -/
@[simp, grind =]
theorem isBornTree_nil (S : Set ℤ) (lam : ℝ) (ω : SingleTreeSample) (x₀ : ℤ) :
    isBornTree S lam ω x₀ [] ↔ x₀ ∈ S := Iff.rfl

/-- Cons recursion for `isBornTree`. -/
@[simp, grind =]
theorem isBornTree_cons (S : Set ℤ) (lam : ℝ) (ω : SingleTreeSample) (x₀ : ℤ)
    (s : BrwStep) (u : List BrwStep) :
    isBornTree S lam ω x₀ (s :: u) ↔
      x₀ ∈ S ∧ 0 < lam ∧ birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) ∧
        isBornTree S lam (treeShift s ω) (x₀ + dirStep s.1) u := Iff.rfl

/-- Every born lineage in `isBornTree S lam ω x₀ u` remains inside `S` at all steps. -/
theorem staysIn_of_isBornTree {S : Set ℤ} {lam : ℝ} {ω : SingleTreeSample} {x₀ : ℤ}
    {u : List BrwStep} (hu : isBornTree S lam ω x₀ u) : staysIn S x₀ u := by
  induction u generalizing ω x₀ with
  | nil => exact hu
  | cons s u ih => exact ⟨hu.1, ih hu.2.2.2⟩

/-- Every born individual in `isBornTree S lam ω x₀ u` occupies a site `walkPos x₀ u ∈ S`. -/
theorem walkPos_mem_of_isBornTree {S : Set ℤ} {lam : ℝ} {ω : SingleTreeSample} {x₀ : ℤ}
    {u : List BrwStep} (hu : isBornTree S lam ω x₀ u) : walkPos x₀ u ∈ S :=
  walkPos_mem_of_staysIn (staysIn_of_isBornTree hu)

/-- The event `{ω | isBornTree S lam ω x₀ u}` is Borel measurable in `SingleTreeSample`. -/
theorem measurableSet_isBornTree (S : Set ℤ) (lam : ℝ) (x₀ : ℤ) (u : List BrwStep) :
    MeasurableSet {ω : SingleTreeSample | isBornTree S lam ω x₀ u} := by
  induction u generalizing x₀ with
  | nil => exact MeasurableSet.const (x₀ ∈ S)
  | cons s u ih =>
    have hage : MeasurableSet
        {ω : SingleTreeSample | birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω [])} :=
      measurableSet_lt ((measurable_birthArrivalAge lam s.1 s.2).comp (measurable_pi_apply []))
        (measurable_nodeLifetime.comp (measurable_pi_apply []))
    have hsub := (ih (x₀ + dirStep s.1)).preimage (measurable_treeShift s)
    change MeasurableSet ({ω | x₀ ∈ S} ∩ ({ω | 0 < lam} ∩
      ({ω | birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω [])} ∩
        {ω | isBornTree S lam (treeShift s ω) (x₀ + dirStep s.1) u})))
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hage.inter hsub))

/-- `isBornTree` is monotone in the spatial domain `S₁ ⊆ S₂`. -/
theorem isBornTree_mono_domain {S₁ S₂ : Set ℤ} (hS : S₁ ⊆ S₂) {lam : ℝ}
    {ω : SingleTreeSample} {x₀ : ℤ} {u : List BrwStep}
    (hu : isBornTree S₁ lam ω x₀ u) : isBornTree S₂ lam ω x₀ u := by
  induction u generalizing ω x₀ with
  | nil => exact hS hu
  | cons s u ih => exact ⟨hS hu.1, hu.2.1, hu.2.2.1, ih hu.2.2.2⟩

/-- `isBornTree` is monotone in the birth rate `lam₁ ≤ lam₂`. -/
theorem isBornTree_mono_rate {S : Set ℤ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {ω : SingleTreeSample} {x₀ : ℤ} {u : List BrwStep}
    (hu : isBornTree S lam₁ ω x₀ u) : isBornTree S lam₂ ω x₀ u := by
  induction u generalizing ω x₀ with
  | nil => exact hu
  | cons s u ih =>
    rcases hu with ⟨hx₀, hlam₁, hage, hu'⟩
    exact ⟨hx₀, hlam₁.trans_le hlam,
      (birthArrivalAge_anti_rate hlam₁ hlam (ω []) s.1 s.2).trans_lt hage, ih hu'⟩

/-- Calendar birth time of Ulam–Harris word `u` in tree `ω` at birth rate `lam`. -/
def birthTimeTree (lam : ℝ) (ω : SingleTreeSample) : List BrwStep → ℝ
  | [] => 0
  | s :: u =>
      (if 0 < lam then birthArrivalAge lam (ω []) s.1 s.2 else 0) +
        birthTimeTree lam (treeShift s ω) u

/-- Base case of `birthTimeTree` at `[]`. -/
@[simp, grind =]
theorem birthTimeTree_nil (lam : ℝ) (ω : SingleTreeSample) : birthTimeTree lam ω [] = 0 := rfl

/-- Cons recursion for `birthTimeTree`. -/
@[simp, grind =]
theorem birthTimeTree_cons (lam : ℝ) (ω : SingleTreeSample) (s : BrwStep) (u : List BrwStep) :
    birthTimeTree lam ω (s :: u) =
      (if 0 < lam then birthArrivalAge lam (ω []) s.1 s.2 else 0) +
        birthTimeTree lam (treeShift s ω) u := rfl

/-- Every genealogical birth time is nonnegative. -/
theorem birthTimeTree_nonneg (lam : ℝ) (ω : SingleTreeSample) (u : List BrwStep) :
    0 ≤ birthTimeTree lam ω u := by
  induction u generalizing ω with
  | nil => exact le_rfl
  | cons s u ih =>
    rw [birthTimeTree_cons]; refine add_nonneg ?_ (ih (treeShift s ω))
    split_ifs with hlam
    · exact birthArrivalAge_nonneg hlam (ω []) s.1 s.2
    · exact le_rfl

/-- `birthTimeTree lam · u` is measurable on `SingleTreeSample`. -/
@[fun_prop]
theorem measurable_birthTimeTree (lam : ℝ) (u : List BrwStep) :
    Measurable fun ω : SingleTreeSample ↦ birthTimeTree lam ω u := by
  induction u with
  | nil => exact measurable_const
  | cons s u ih =>
    have hstep : Measurable fun ω : SingleTreeSample ↦
        if 0 < lam then birthArrivalAge lam (ω []) s.1 s.2 else 0 := by
      by_cases hlam : 0 < lam
      · simp_rw [ite_eq_left hlam]
        exact (measurable_birthArrivalAge lam s.1 s.2).comp (measurable_pi_apply [])
      · simp_rw [ite_eq_right hlam]; exact measurable_const
    exact hstep.add (ih.comp (measurable_treeShift s))

/-- Predicate that Ulam–Harris individual `u` in tree `ω` starting at `x₀` is alive at time `t` on
domain `S` at birth rate `lam`. -/
def isAliveTreeAt (S : Set ℤ) (lam t : ℝ) (ω : SingleTreeSample) (x₀ : ℤ)
    (u : List BrwStep) : Prop :=
  isBornTree S lam ω x₀ u ∧ birthTimeTree lam ω u ≤ t ∧
    t < birthTimeTree lam ω u + nodeLifetime (ω u)

/-- Defining unfolding of `isAliveTreeAt`. -/
theorem isAliveTreeAt_def (S : Set ℤ) (lam t : ℝ) (ω : SingleTreeSample) (x₀ : ℤ)
    (u : List BrwStep) :
    isAliveTreeAt S lam t ω x₀ u ↔ isBornTree S lam ω x₀ u ∧ birthTimeTree lam ω u ≤ t ∧
      t < birthTimeTree lam ω u + nodeLifetime (ω u) := Iff.rfl

/-- Root characterization of `isAliveTreeAt` at `[]`. -/
@[simp]
theorem isAliveTreeAt_nil_iff (S : Set ℤ) (lam t : ℝ) (ω : SingleTreeSample) (x₀ : ℤ) :
    isAliveTreeAt S lam t ω x₀ [] ↔ x₀ ∈ S ∧ 0 ≤ t ∧ t < nodeLifetime (ω []) := by
  simp [isAliveTreeAt_def]

/-- Recursive subtree characterization of `isAliveTreeAt` on `s :: u`. -/
theorem isAliveTreeAt_cons_iff (S : Set ℤ) (lam t : ℝ) (ω : SingleTreeSample) (x₀ : ℤ)
    (s : BrwStep) (u : List BrwStep) :
    isAliveTreeAt S lam t ω x₀ (s :: u) ↔
      x₀ ∈ S ∧ 0 < lam ∧ birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) ∧
        isAliveTreeAt S lam (t - birthArrivalAge lam (ω []) s.1 s.2)
          (treeShift s ω) (x₀ + dirStep s.1) u := by
  rw [isAliveTreeAt_def, isBornTree_cons, birthTimeTree_cons, isAliveTreeAt_def]
  by_cases hlam : 0 < lam
  · rw [ite_eq_left hlam]
    change (x₀ ∈ S ∧ 0 < lam ∧ birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) ∧
        isBornTree S lam (treeShift s ω) (x₀ + dirStep s.1) u) ∧
      birthArrivalAge lam (ω []) s.1 s.2 + birthTimeTree lam (treeShift s ω) u ≤ t ∧
      t < birthArrivalAge lam (ω []) s.1 s.2 + birthTimeTree lam (treeShift s ω) u +
        nodeLifetime (treeShift s ω u) ↔ _
    exact ⟨fun ⟨⟨hx₀, _, hage, hborn⟩, hle, hlt⟩ ↦
      ⟨hx₀, hlam, hage, hborn, by linarith, by linarith⟩,
      fun ⟨hx₀, _, hage, hborn, hle, hlt⟩ ↦ ⟨⟨hx₀, hlam, hage, hborn⟩, by linarith, by linarith⟩⟩
  · simp [hlam]

/-- The event `{ω | isAliveTreeAt S lam t ω x₀ u}` is Borel measurable in `SingleTreeSample`. -/
theorem measurableSet_isAliveTreeAt (S : Set ℤ) (lam t : ℝ) (x₀ : ℤ) (u : List BrwStep) :
    MeasurableSet {ω : SingleTreeSample | isAliveTreeAt S lam t ω x₀ u} :=
  (measurableSet_isBornTree S lam x₀ u).inter
    ((measurableSet_le (measurable_birthTimeTree lam u) measurable_const).inter
      (measurableSet_lt measurable_const
        ((measurable_birthTimeTree lam u).add
          (measurable_nodeLifetime.comp (measurable_pi_apply u)))))

/-- `isAliveTreeAt` is monotone in the spatial domain `S₁ ⊆ S₂`. -/
theorem isAliveTreeAt_mono_domain {S₁ S₂ : Set ℤ} (hS : S₁ ⊆ S₂) {lam t : ℝ}
    {ω : SingleTreeSample} {x₀ : ℤ} {u : List BrwStep}
    (hu : isAliveTreeAt S₁ lam t ω x₀ u) : isAliveTreeAt S₂ lam t ω x₀ u :=
  ⟨isBornTree_mono_domain hS hu.1, hu.2.1, hu.2.2⟩

/-- Ancestral lifespan connectedness: if `u` is alive at `t₂` and `0 ≤ t₁ ≤ t₂`, then some
ancestor `v` in the same tree is alive at `t₁`. -/
theorem exists_isAliveTreeAt_of_le {S : Set ℤ} {lam t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂)
    {ω : SingleTreeSample} {x₀ : ℤ} {u : List BrwStep}
    (hu : isAliveTreeAt S lam t₂ ω x₀ u) :
    ∃ v : List BrwStep, isAliveTreeAt S lam t₁ ω x₀ v := by
  induction u generalizing ω x₀ t₁ t₂ with
  | nil =>
    rw [isAliveTreeAt_nil_iff] at hu
    exact ⟨[], (isAliveTreeAt_nil_iff S lam t₁ ω x₀).mpr ⟨hu.1, ht₁, ht.trans_lt hu.2.2⟩⟩
  | cons s u ih =>
    rw [isAliveTreeAt_cons_iff] at hu
    rcases hu with ⟨hx₀, hlam, hage, hu'⟩
    by_cases hbefore : t₁ < birthArrivalAge lam (ω []) s.1 s.2
    · exact ⟨[], (isAliveTreeAt_nil_iff S lam t₁ ω x₀).mpr ⟨hx₀, ht₁, hbefore.trans hage⟩⟩
    · push Not at hbefore
      obtain ⟨v, hv⟩ := ih (sub_nonneg.mpr hbefore) (sub_le_sub_right ht _) hu'
      exact ⟨s :: v, (isAliveTreeAt_cons_iff S lam t₁ ω x₀ s v).mpr ⟨hx₀, hlam, hage, hv⟩⟩

/-- Set of genealogical individuals `(p, u)` alive at time `t` at site `x`. -/
def aliveParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ) (x : ℤ) (ω : BrwSample) :
    Set (InitParticle × List BrwStep) :=
  {q | q.1.2 < η₀ q.1.1 ∧ walkPos q.1.1 q.2 = x ∧ isAliveTreeAt S lam t (ω q.1) q.1.1 q.2}

/-- Defining unfolding of `aliveParticles`. -/
theorem aliveParticles_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ) (x : ℤ) (ω : BrwSample) :
    aliveParticles η₀ S lam t x ω =
      {q | q.1.2 < η₀ q.1.1 ∧ walkPos q.1.1 q.2 = x ∧ isAliveTreeAt S lam t (ω q.1) q.1.1 q.2} :=
  rfl

/-- Membership characterization for `aliveParticles`. -/
@[simp, grind =]
theorem mem_aliveParticles_iff {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam t : ℝ} {x : ℤ} {ω : BrwSample}
    {q : InitParticle × List BrwStep} :
    q ∈ aliveParticles η₀ S lam t x ω ↔
      q.1.2 < η₀ q.1.1 ∧ walkPos q.1.1 q.2 = x ∧ isAliveTreeAt S lam t (ω q.1) q.1.1 q.2 :=
  Iff.rfl

/-- Set of all genealogical individuals `(p, u)` alive at time `t` across all sites. -/
def totalAliveParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ) (ω : BrwSample) :
    Set (InitParticle × List BrwStep) :=
  {q | q.1.2 < η₀ q.1.1 ∧ isAliveTreeAt S lam t (ω q.1) q.1.1 q.2}

/-- Defining unfolding of `totalAliveParticles`. -/
theorem totalAliveParticles_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ) (ω : BrwSample) :
    totalAliveParticles η₀ S lam t ω =
      {q | q.1.2 < η₀ q.1.1 ∧ isAliveTreeAt S lam t (ω q.1) q.1.1 q.2} := rfl

/-- Membership characterization for `totalAliveParticles`. -/
@[simp, grind =]
theorem mem_totalAliveParticles_iff {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam t : ℝ} {ω : BrwSample}
    {q : InitParticle × List BrwStep} :
    q ∈ totalAliveParticles η₀ S lam t ω ↔
      q.1.2 < η₀ q.1.1 ∧ isAliveTreeAt S lam t (ω q.1) q.1.1 q.2 := Iff.rfl

/-- `aliveParticles` at any site `x` is contained in `totalAliveParticles`. -/
theorem aliveParticles_subset_totalAliveParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ)
    (x : ℤ) (ω : BrwSample) :
    aliveParticles η₀ S lam t x ω ⊆ totalAliveParticles η₀ S lam t ω :=
  fun _ hq ↦ ⟨hq.1, hq.2.2⟩

/-- `totalAliveParticles` is the union of `aliveParticles` over all sites `x : ℤ`. -/
theorem iUnion_aliveParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ) (ω : BrwSample) :
    (⋃ x : ℤ, aliveParticles η₀ S lam t x ω) = totalAliveParticles η₀ S lam t ω := by
  ext q; simp

/-- No individual is alive at `x ∉ S` in the process restricted to `S`. -/
theorem aliveParticles_eq_empty_of_notMem {η₀ : ℤ →₀ ℕ} {S : Set ℤ} (lam t : ℝ) {x : ℤ}
    (hx : x ∉ S) (ω : BrwSample) : aliveParticles η₀ S lam t x ω = ∅ := by
  ext q; simp only [mem_aliveParticles_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ hpos halive ↦ hx (hpos ▸ walkPos_mem_of_isBornTree halive.1)

/-- Set of genealogical individuals `(p, u)` of generation `n` ever born on `S` at rate `lam`. -/
def bornGenParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) (n : ℕ) (ω : BrwSample) :
    Set (InitParticle × List BrwStep) :=
  {q | q.1.2 < η₀ q.1.1 ∧ q.2.length = n ∧ isBornTree S lam (ω q.1) q.1.1 q.2}

/-- Defining unfolding of `bornGenParticles`. -/
theorem bornGenParticles_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) (n : ℕ) (ω : BrwSample) :
    bornGenParticles η₀ S lam n ω =
      {q | q.1.2 < η₀ q.1.1 ∧ q.2.length = n ∧ isBornTree S lam (ω q.1) q.1.1 q.2} := rfl

/-- Membership characterization for `bornGenParticles`. -/
@[simp, grind =]
theorem mem_bornGenParticles_iff {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam : ℝ} {n : ℕ} {ω : BrwSample}
    {q : InitParticle × List BrwStep} :
    q ∈ bornGenParticles η₀ S lam n ω ↔
      q.1.2 < η₀ q.1.1 ∧ q.2.length = n ∧ isBornTree S lam (ω q.1) q.1.1 q.2 := Iff.rfl

/-- Number of individuals alive at site `x` at time `t` on domain `S`. -/
def sitePopCount (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ) (x : ℤ) (ω : BrwSample) : ℕ :=
  (aliveParticles η₀ S lam t x ω).ncard

/-- Defining unfolding of `sitePopCount`. -/
theorem sitePopCount_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ) (x : ℤ) (ω : BrwSample) :
    sitePopCount η₀ S lam t x ω = (aliveParticles η₀ S lam t x ω).ncard := rfl

/-- Total number of individuals alive at time `t` on domain `S`. -/
def popCount (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ) (ω : BrwSample) : ℕ :=
  (totalAliveParticles η₀ S lam t ω).ncard

/-- Defining unfolding of `popCount`. -/
theorem popCount_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ) (ω : BrwSample) :
    popCount η₀ S lam t ω = (totalAliveParticles η₀ S lam t ω).ncard := rfl

/-- Total number of individuals alive at time `t` in the walk restricted to `boxSet N`. -/
def boxPopCount (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (ω : BrwSample) : ℕ :=
  popCount η₀ (boxSet N) lam t ω

/-- Defining unfolding of `boxPopCount`. -/
theorem boxPopCount_def (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) (ω : BrwSample) :
    boxPopCount η₀ N lam t ω = popCount η₀ (boxSet N) lam t ω := rfl

/-- Event that a single-ancestor tree starting at `x₀` survives forever on `S`. -/
def survivesSingleTree (S : Set ℤ) (lam : ℝ) (x₀ : ℤ) : Set SingleTreeSample :=
  {ω | ∀ t : ℝ, 0 ≤ t → ∃ u : List BrwStep, isAliveTreeAt S lam t ω x₀ u}

/-- Defining unfolding of `survivesSingleTree`. -/
theorem survivesSingleTree_def (S : Set ℤ) (lam : ℝ) (x₀ : ℤ) :
    survivesSingleTree S lam x₀ =
      {ω | ∀ t : ℝ, 0 ≤ t → ∃ u : List BrwStep, isAliveTreeAt S lam t ω x₀ u} := rfl

/-- Membership characterization for `survivesSingleTree`. -/
@[simp, grind =]
theorem mem_survivesSingleTree_iff {S : Set ℤ} {lam : ℝ} {x₀ : ℤ} {ω : SingleTreeSample} :
    ω ∈ survivesSingleTree S lam x₀ ↔
      ∀ t : ℝ, 0 ≤ t → ∃ u : List BrwStep, isAliveTreeAt S lam t ω x₀ u := Iff.rfl

/-- Event that the walk starting from `η₀` on `S` at rate `lam` survives at all `t ≥ 0`. -/
def survivesOn (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) : Set BrwSample :=
  {ω | ∀ t : ℝ, 0 ≤ t → (totalAliveParticles η₀ S lam t ω).Nonempty}

/-- Defining unfolding of `survivesOn`. -/
theorem survivesOn_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    survivesOn η₀ S lam =
      {ω | ∀ t : ℝ, 0 ≤ t → (totalAliveParticles η₀ S lam t ω).Nonempty} := rfl

/-- Membership characterization for `survivesOn`. -/
@[simp, grind =]
theorem mem_survivesOn_iff {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam : ℝ} {ω : BrwSample} :
    ω ∈ survivesOn η₀ S lam ↔
      ∀ t : ℝ, 0 ≤ t → (totalAliveParticles η₀ S lam t ω).Nonempty := Iff.rfl

/-- Extinction event `(survivesOn η₀ S lam)ᶜ`. -/
def diesOutOn (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) : Set BrwSample := (survivesOn η₀ S lam)ᶜ

/-- Defining unfolding of `diesOutOn`. -/
theorem diesOutOn_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    diesOutOn η₀ S lam = (survivesOn η₀ S lam)ᶜ := rfl

/-- Membership in `diesOutOn` is existence of `t ≥ 0` with empty alive population. -/
@[simp, grind =]
theorem mem_diesOutOn_iff {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam : ℝ} {ω : BrwSample} :
    ω ∈ diesOutOn η₀ S lam ↔ ∃ t : ℝ, 0 ≤ t ∧ totalAliveParticles η₀ S lam t ω = ∅ := by
  rw [diesOutOn_def, Set.mem_compl_iff, mem_survivesOn_iff]; push Not; simp

/-- Nonemptiness of `totalAliveParticles` propagates backward across `0 ≤ t₁ ≤ t₂`. -/
theorem totalAliveParticles_nonempty_anti_time {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) {ω : BrwSample}
    (hne : (totalAliveParticles η₀ S lam t₂ ω).Nonempty) :
    (totalAliveParticles η₀ S lam t₁ ω).Nonempty := by
  rcases hne with ⟨⟨p, u⟩, hp, hu⟩
  obtain ⟨v, hv⟩ := exists_isAliveTreeAt_of_le ht₁ ht hu
  exact ⟨(p, v), hp, hv⟩

/-- Survival at all `t ≥ 0` is equivalent to nonemptiness at all integer times `n : ℕ`. -/
theorem mem_survivesOn_iff_nat {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam : ℝ} {ω : BrwSample} :
    ω ∈ survivesOn η₀ S lam ↔ ∀ n : ℕ, (totalAliveParticles η₀ S lam (n : ℝ) ω).Nonempty := by
  rw [mem_survivesOn_iff]
  exact ⟨fun h n ↦ h (n : ℝ) (Nat.cast_nonneg n),
    fun h t ht ↦ totalAliveParticles_nonempty_anti_time ht (Nat.le_ceil t) (h ⌈t⌉₊)⟩

/-- Single-tree survival at all `t ≥ 0` is equivalent to survival at all `n : ℕ`. -/
theorem mem_survivesSingleTree_iff_nat {S : Set ℤ} {lam : ℝ} {x₀ : ℤ} {ω : SingleTreeSample} :
    ω ∈ survivesSingleTree S lam x₀ ↔
      ∀ n : ℕ, ∃ u : List BrwStep, isAliveTreeAt S lam (n : ℝ) ω x₀ u := by
  rw [mem_survivesSingleTree_iff]
  exact ⟨fun h n ↦ h (n : ℝ) (Nat.cast_nonneg n), fun h t ht ↦ by
    obtain ⟨u, hu⟩ := h ⌈t⌉₊; exact exists_isAliveTreeAt_of_le ht (Nat.le_ceil t) hu⟩

/-- `survivesSingleTree S lam x₀` is Borel measurable in `SingleTreeSample`. -/
theorem measurableSet_survivesSingleTree (S : Set ℤ) (lam : ℝ) (x₀ : ℤ) :
    MeasurableSet (survivesSingleTree S lam x₀) := by
  have heq : survivesSingleTree S lam x₀ =
      ⋂ n : ℕ, ⋃ u : List BrwStep, {ω | isAliveTreeAt S lam (n : ℝ) ω x₀ u} := by
    ext ω; rw [mem_survivesSingleTree_iff_nat]; simp
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    MeasurableSet.iUnion fun u ↦ measurableSet_isAliveTreeAt S lam (n : ℝ) x₀ u

/-- Membership of `q` in `totalAliveParticles` is Borel measurable in `BrwSample`. -/
theorem measurableSet_mem_totalAliveParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam t : ℝ)
    (q : InitParticle × List BrwStep) :
    MeasurableSet {ω : BrwSample | q ∈ totalAliveParticles η₀ S lam t ω} :=
  (MeasurableSet.const (q.1.2 < η₀ q.1.1)).inter
    ((measurableSet_isAliveTreeAt S lam t q.1.1 q.2).preimage (measurable_pi_apply q.1))

/-- The survival event `survivesOn η₀ S lam` is Borel measurable in `BrwSample`. -/
theorem measurableSet_survivesOn (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    MeasurableSet (survivesOn η₀ S lam) := by
  have heq : survivesOn η₀ S lam =
      ⋂ n : ℕ, ⋃ q : InitParticle × List BrwStep,
        {ω : BrwSample | q ∈ totalAliveParticles η₀ S lam (n : ℝ) ω} := by
    ext ω; rw [mem_survivesOn_iff_nat]; simp [Set.Nonempty]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    MeasurableSet.iUnion fun q ↦ measurableSet_mem_totalAliveParticles η₀ S lam (n : ℝ) q

/-- The extinction event `diesOutOn η₀ S lam` is Borel measurable in `BrwSample`. -/
theorem measurableSet_diesOutOn (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    MeasurableSet (diesOutOn η₀ S lam) := (measurableSet_survivesOn η₀ S lam).compl

/-- Multi-ancestor survival decomposition over `activeInitFinset η₀`. -/
theorem survivesOn_eq_biUnion_activeInitFinset (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    survivesOn η₀ S lam =
      ⋃ p ∈ activeInitFinset η₀, {ω : BrwSample | ω p ∈ survivesSingleTree S lam p.1} := by
  ext ω
  simp only [mem_survivesOn_iff, Set.mem_iUnion, mem_activeInitFinset_iff, Set.mem_ofPred_eq,
    mem_survivesSingleTree_iff]
  refine ⟨fun hsurv ↦ ?_, fun ⟨p, hp, htree⟩ t ht ↦ ?_⟩
  · classical
    by_contra! hdie
    choose t_fn ht0 hdead using fun p : activeInitFinset η₀ ↦
      hdie p.1 (mem_activeInitFinset_iff.mp p.2)
    let T : ℝ := ∑ p : activeInitFinset η₀, t_fn p
    obtain ⟨⟨p, u⟩, hp, hu⟩ := hsurv T (Finset.sum_nonneg fun q _ ↦ ht0 q)
    let p' : activeInitFinset η₀ := ⟨p, mem_activeInitFinset_iff.mpr hp⟩
    obtain ⟨v, hv⟩ := exists_isAliveTreeAt_of_le (ht0 p')
      (Finset.single_le_sum (fun q _ ↦ ht0 q) (Finset.mem_univ p')) hu
    exact hdead p' v hv
  · obtain ⟨u, hu⟩ := htree t ht; exact ⟨(p, u), hp, hu⟩

/-- Multi-ancestor extinction probability product formula over `activeInitFinset η₀`. -/
theorem measure_diesOutOn_eq_prod (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    brwMeasure (diesOutOn η₀ S lam) =
      ∏ p ∈ activeInitFinset η₀, singleTreeMeasure (survivesSingleTree S lam p.1)ᶜ := by
  have hcompl : diesOutOn η₀ S lam =
      ⋂ p ∈ activeInitFinset η₀,
        (fun ω : BrwSample ↦ ω p) ⁻¹' (survivesSingleTree S lam p.1)ᶜ := by
    rw [diesOutOn_def, survivesOn_eq_biUnion_activeInitFinset, Set.compl_iUnion₂]; rfl
  rw [hcompl, iIndepFun_eval_brwMeasure.measure_inter_preimage_eq_mul (activeInitFinset η₀)
    (fun p _ ↦ (measurableSet_survivesSingleTree S lam p.1).compl)]
  exact Finset.prod_congr rfl fun p _ ↦ (measurePreserving_eval_brwMeasure p).measure_preimage
    (measurableSet_survivesSingleTree S lam p.1).compl.nullMeasurableSet

/-! ### 4. Monotone Couplings in Domain and Birth Rate -/

section MonotoneCouplings

variable {η₀ : ℤ →₀ ℕ} {S S₁ S₂ : Set ℤ} {lam lam₁ lam₂ t : ℝ} {x : ℤ} {ω : BrwSample}

/-- Sitewise alive-particle inclusion under spatial domain expansion `S₁ ⊆ S₂`. -/
theorem aliveParticles_mono_domain (hS : S₁ ⊆ S₂) (lam t : ℝ) (x : ℤ) (ω : BrwSample) :
    aliveParticles η₀ S₁ lam t x ω ⊆ aliveParticles η₀ S₂ lam t x ω :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, isAliveTreeAt_mono_domain hS hq.2.2⟩

/-- Total alive-particle inclusion under spatial domain expansion `S₁ ⊆ S₂`. -/
theorem totalAliveParticles_mono_domain (hS : S₁ ⊆ S₂) (lam t : ℝ) (ω : BrwSample) :
    totalAliveParticles η₀ S₁ lam t ω ⊆ totalAliveParticles η₀ S₂ lam t ω :=
  fun _ hq ↦ ⟨hq.1, isAliveTreeAt_mono_domain hS hq.2⟩

/-- Generation-`n` born-particle inclusion under spatial domain expansion `S₁ ⊆ S₂`. -/
theorem bornGenParticles_mono_domain (hS : S₁ ⊆ S₂) (lam : ℝ) (n : ℕ) (ω : BrwSample) :
    bornGenParticles η₀ S₁ lam n ω ⊆ bornGenParticles η₀ S₂ lam n ω :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, isBornTree_mono_domain hS hq.2.2⟩

/-- Survival event inclusion under spatial domain expansion `S₁ ⊆ S₂`. -/
theorem survivesOn_mono_domain (hS : S₁ ⊆ S₂) (lam : ℝ) :
    survivesOn η₀ S₁ lam ⊆ survivesOn η₀ S₂ lam :=
  fun ω hω t ht ↦ (hω t ht).mono (totalAliveParticles_mono_domain hS lam t ω)

/-- Extinction event antitone inclusion under spatial domain expansion `S₁ ⊆ S₂`. -/
theorem diesOutOn_anti_domain (hS : S₁ ⊆ S₂) (lam : ℝ) :
    diesOutOn η₀ S₂ lam ⊆ diesOutOn η₀ S₁ lam :=
  Set.compl_subset_compl.mpr (survivesOn_mono_domain hS lam)

/-- Extended site population count `Set.encard` is monotone in `S`. -/
theorem encard_aliveParticles_mono_domain (hS : S₁ ⊆ S₂) (lam t : ℝ) (x : ℤ) (ω : BrwSample) :
    (aliveParticles η₀ S₁ lam t x ω).encard ≤ (aliveParticles η₀ S₂ lam t x ω).encard :=
  Set.encard_le_encard (aliveParticles_mono_domain hS lam t x ω)

/-- Extended total population count `Set.encard` is monotone in `S`. -/
theorem encard_totalAliveParticles_mono_domain (hS : S₁ ⊆ S₂) (lam t : ℝ) (ω : BrwSample) :
    (totalAliveParticles η₀ S₁ lam t ω).encard ≤ (totalAliveParticles η₀ S₂ lam t ω).encard :=
  Set.encard_le_encard (totalAliveParticles_mono_domain hS lam t ω)

/-- `sitePopCount` is monotone in `S` whenever the larger site population is finite. -/
theorem sitePopCount_mono_domain (hS : S₁ ⊆ S₂) (hfin : (aliveParticles η₀ S₂ lam t x ω).Finite) :
    sitePopCount η₀ S₁ lam t x ω ≤ sitePopCount η₀ S₂ lam t x ω :=
  Set.ncard_le_ncard (aliveParticles_mono_domain hS lam t x ω) hfin

/-- `popCount` is monotone in `S` whenever the larger alive population is finite. -/
theorem popCount_mono_domain (hS : S₁ ⊆ S₂) (hfin : (totalAliveParticles η₀ S₂ lam t ω).Finite) :
    popCount η₀ S₁ lam t ω ≤ popCount η₀ S₂ lam t ω :=
  Set.ncard_le_ncard (totalAliveParticles_mono_domain hS lam t ω) hfin

/-- `boxPopCount` is monotone in `N₁ ≤ N₂` on finite configurations. -/
theorem boxPopCount_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hfin : (totalAliveParticles η₀ (boxSet N₂) lam t ω).Finite) :
    boxPopCount η₀ N₁ lam t ω ≤ boxPopCount η₀ N₂ lam t ω :=
  popCount_mono_domain (boxSet_mono hN) hfin

/-- `boxPopCount` is bounded above by the unrestricted population count on `ℤ` when finite. -/
theorem boxPopCount_le_popCount_univ (η₀ : ℤ →₀ ℕ) (N : ℕ)
    (hfin : (totalAliveParticles η₀ Set.univ lam t ω).Finite) :
    boxPopCount η₀ N lam t ω ≤ popCount η₀ Set.univ lam t ω :=
  popCount_mono_domain (Set.subset_univ (boxSet N)) hfin

/-- Survival probability under `brwMeasure` is monotone in `S₁ ⊆ S₂`. -/
theorem measure_survivesOn_mono_domain (hS : S₁ ⊆ S₂) (lam : ℝ) :
    brwMeasure (survivesOn η₀ S₁ lam) ≤ brwMeasure (survivesOn η₀ S₂ lam) :=
  measure_mono (survivesOn_mono_domain hS lam)

/-- Survival probability on `boxSet N` is monotone in `N`. -/
theorem measure_survivesOn_boxSet_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (lam : ℝ) :
    brwMeasure (survivesOn η₀ (boxSet N₁) lam) ≤ brwMeasure (survivesOn η₀ (boxSet N₂) lam) :=
  measure_survivesOn_mono_domain (boxSet_mono hN) lam

/-- Survival probability on `boxSet N` is bounded above by survival probability on `ℤ`. -/
theorem measure_survivesOn_boxSet_le_univ (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam : ℝ) :
    brwMeasure (survivesOn η₀ (boxSet N) lam) ≤ brwMeasure (survivesOn η₀ Set.univ lam) :=
  measure_survivesOn_mono_domain (Set.subset_univ (boxSet N)) lam

/-- Generation-level rate monotonicity: `bornGenParticles` grows with `lam₁ ≤ lam₂`. -/
theorem bornGenParticles_mono_rate (hlam : lam₁ ≤ lam₂) (n : ℕ) (ω : BrwSample) :
    bornGenParticles η₀ S lam₁ n ω ⊆ bornGenParticles η₀ S lam₂ n ω :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, isBornTree_mono_rate hlam hq.2.2⟩

/-- Extended generation-`n` count `Set.encard` is monotone in `lam`. -/
theorem encard_bornGenParticles_mono_rate (hlam : lam₁ ≤ lam₂) (n : ℕ) (ω : BrwSample) :
    (bornGenParticles η₀ S lam₁ n ω).encard ≤ (bornGenParticles η₀ S lam₂ n ω).encard :=
  Set.encard_le_encard (bornGenParticles_mono_rate hlam n ω)

end MonotoneCouplings

/-- Clamps an arbitrary real parameter `p` into `unitInterval`. -/
def clampedProb (p : ℝ) : unitInterval :=
  ⟨min (max p 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- Defining unfolding of `clampedProb`. -/
theorem clampedProb_def (p : ℝ) :
    clampedProb p =
      ⟨min (max p 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩ := rfl

/-- When `0 ≤ p ≤ 1`, `clampedProb p` evaluates to `p`. -/
@[simp]
theorem coe_clampedProb_of_mem {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (clampedProb p : ℝ) = p := by simp [clampedProb_def, max_eq_left hp₀, min_eq_left hp₁]

/-- Single-coin Bernoulli probability law on `Bool` with parameter `clampedProb p`. -/
def coinBernoulliMeasure (p : ℝ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (clampedProb p)

/-- Defining unfolding of `coinBernoulliMeasure`. -/
theorem coinBernoulliMeasure_def (p : ℝ) :
    coinBernoulliMeasure p = ProbabilityTheory.bernoulliMeasure true false (clampedProb p) := rfl

/-- `coinBernoulliMeasure p` is a probability measure. -/
instance isProbabilityMeasure_coinBernoulliMeasure (p : ℝ) :
    IsProbabilityMeasure (coinBernoulliMeasure p) := by
  rw [coinBernoulliMeasure_def]; infer_instance

/-- Infinite product law of independent `Bool`-valued Bernoulli(`clampedProb p`) coins. -/
def coinStreamMeasure (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ coinBernoulliMeasure p

/-- Defining unfolding of `coinStreamMeasure`. -/
theorem coinStreamMeasure_def (p : ℝ) :
    coinStreamMeasure p = Measure.infinitePi fun _ : ℕ ↦ coinBernoulliMeasure p := rfl

/-- `coinStreamMeasure p` is a probability measure. -/
instance isProbabilityMeasure_coinStreamMeasure (p : ℝ) :
    IsProbabilityMeasure (coinStreamMeasure p) := by rw [coinStreamMeasure_def]; infer_instance

/-- Sample space of independent Bernoulli acceptance coins across all potential births. -/
abbrev CoinSample : Type := InitParticle → List BrwStep → Bool → ℕ → Bool

/-- Canonical product probability measure on `CoinSample`. -/
def coinMeasure (p : ℝ) : Measure CoinSample :=
  Measure.infinitePi fun _ : InitParticle ↦
    Measure.infinitePi fun _ : List BrwStep ↦
      Measure.infinitePi fun _ : Bool ↦ coinStreamMeasure p

/-- Defining unfolding of `coinMeasure`. -/
theorem coinMeasure_def (p : ℝ) :
    coinMeasure p = Measure.infinitePi fun _ : InitParticle ↦
      Measure.infinitePi fun _ : List BrwStep ↦
        Measure.infinitePi fun _ : Bool ↦ coinStreamMeasure p := rfl

/-- `coinMeasure p` is a probability measure. -/
instance isProbabilityMeasure_coinMeasure (p : ℝ) : IsProbabilityMeasure (coinMeasure p) := by
  rw [coinMeasure_def]; infer_instance

/-- Recursive predicate that every reproduction step along lineage `u` passes its coin flip. -/
def isCoinAccepted (c : List BrwStep → Bool → ℕ → Bool) : List BrwStep → Prop
  | [] => True
  | s :: u => c [] s.1 s.2 = true ∧ isCoinAccepted (fun v ↦ c (s :: v)) u

/-- Base case of `isCoinAccepted` at `[]`. -/
@[simp, grind =]
theorem isCoinAccepted_nil (c : List BrwStep → Bool → ℕ → Bool) :
    isCoinAccepted c [] ↔ True := Iff.rfl

/-- Cons recursion for `isCoinAccepted`. -/
@[simp, grind =]
theorem isCoinAccepted_cons (c : List BrwStep → Bool → ℕ → Bool) (s : BrwStep)
    (u : List BrwStep) :
    isCoinAccepted c (s :: u) ↔ c [] s.1 s.2 = true ∧ isCoinAccepted (fun v ↦ c (s :: v)) u :=
  Iff.rfl

/-- Subset of `aliveParticles η₀ S lam₂ t x ω` whose lineage steps all receive `true` coins. -/
def coinFilteredAliveParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam₂ t : ℝ) (x : ℤ)
    (ω : BrwSample) (coins : CoinSample) : Set (InitParticle × List BrwStep) :=
  {q | q ∈ aliveParticles η₀ S lam₂ t x ω ∧ isCoinAccepted (coins q.1) q.2}

/-- Defining unfolding of `coinFilteredAliveParticles`. -/
theorem coinFilteredAliveParticles_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam₂ t : ℝ) (x : ℤ)
    (ω : BrwSample) (coins : CoinSample) :
    coinFilteredAliveParticles η₀ S lam₂ t x ω coins =
      {q | q ∈ aliveParticles η₀ S lam₂ t x ω ∧ isCoinAccepted (coins q.1) q.2} := rfl

/-- Membership characterization for `coinFilteredAliveParticles`. -/
@[simp, grind =]
theorem mem_coinFilteredAliveParticles_iff {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam₂ t : ℝ} {x : ℤ}
    {ω : BrwSample} {coins : CoinSample} {q : InitParticle × List BrwStep} :
    q ∈ coinFilteredAliveParticles η₀ S lam₂ t x ω coins ↔
      q ∈ aliveParticles η₀ S lam₂ t x ω ∧ isCoinAccepted (coins q.1) q.2 := Iff.rfl

/-- Pathwise birth-filtering domination at every fixed time `t` and site `x`. -/
theorem coinFilteredAliveParticles_subset_aliveParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ)
    (lam₂ t : ℝ) (x : ℤ) (ω : BrwSample) (coins : CoinSample) :
    coinFilteredAliveParticles η₀ S lam₂ t x ω coins ⊆ aliveParticles η₀ S lam₂ t x ω :=
  fun _ hq ↦ hq.1

/-- Pathwise count domination at every fixed time `t` and site `x` on finite configurations. -/
theorem ncard_coinFilteredAliveParticles_le_sitePopCount (η₀ : ℤ →₀ ℕ) (S : Set ℤ)
    (lam₂ t : ℝ) (x : ℤ) (ω : BrwSample) (coins : CoinSample)
    (hfin : (aliveParticles η₀ S lam₂ t x ω).Finite) :
    (coinFilteredAliveParticles η₀ S lam₂ t x ω coins).ncard ≤ sitePopCount η₀ S lam₂ t x ω :=
  Set.ncard_le_ncard (coinFilteredAliveParticles_subset_aliveParticles η₀ S lam₂ t x ω coins) hfin

/-- Number of arrivals of a rate-`lam₂` clock stream up to time `t` accepted by `wc.2`. -/
def thinnedStreamCount (lam₂ t : ℝ) (wc : (ℕ → ℝ) × (ℕ → Bool)) : ℕ :=
  {k : ℕ | partialInterarrivalSum (k + 1) wc.1 / lam₂ ≤ t ∧ wc.2 k = true}.ncard

/-- Defining unfolding of `thinnedStreamCount`. -/
theorem thinnedStreamCount_def (lam₂ t : ℝ) (wc : (ℕ → ℝ) × (ℕ → Bool)) :
    thinnedStreamCount lam₂ t wc =
      {k : ℕ | partialInterarrivalSum (k + 1) wc.1 / lam₂ ≤ t ∧ wc.2 k = true}.ncard := rfl

private lemma measurable_uncurry_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℕ → α → β} (hf : ∀ n, Measurable (f n)) : Measurable fun p : ℕ × α ↦ f p.1 p.2 := by
  intro s hs
  have hpre : (fun p : ℕ × α ↦ f p.1 p.2) ⁻¹' s = ⋃ n : ℕ, {n} ×ˢ (f n ⁻¹' s) := by
    ext ⟨n, a⟩; simp
  rw [hpre]; exact MeasurableSet.iUnion fun n ↦ (measurableSet_singleton n).prod (hf n hs)

/-- Single-stream Poisson thinning: for `0 < lam₁ < lam₂` and `0 ≤ t`, filtering each arrival up to
time `t` of a rate-`lam₂` exponential clock stream independently with acceptance probability
`lam₁ / lam₂` yields a count with the exact `Poisson(lam₁ * t)` law. -/
theorem hasLaw_thinnedStreamCount_poissonMeasure {lam₁ lam₂ t : ℝ}
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (ht : 0 ≤ t) :
    HasLaw (thinnedStreamCount lam₂ t)
      (ProbabilityTheory.poissonMeasure (Real.toNNReal lam₁ * Real.toNNReal t))
      (clockStreamMeasure.prod (coinStreamMeasure (lam₁ / lam₂))) := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam
  let μW := clockStreamMeasure
  let μC := coinStreamMeasure (lam₁ / lam₂)
  let P := μW.prod μC
  let T₂ : ℕ → (ℕ → ℝ) → ℝ≥0 := fun k w ↦ Real.toNNReal (w k / lam₂)
  let t₀ : ℝ≥0 := Real.toNNReal t
  let N : (ℕ → ℝ) → ℕ := TauCeti.Probability.renewalCountNat T₂ t₀
  let B : ℕ → (ℕ → Bool) → ℕ := fun k c ↦ if c k = true then 1 else 0
  let S_thin : (ℕ → ℝ) × (ℕ → Bool) → ℕ := fun wc ↦ ∑ k ∈ Finset.range (N wc.1), B k wc.2
  have hN_meas : Measurable N :=
    TauCeti.Probability.measurable_renewalCountNat (measurable_scaledCoord lam₂) t₀
  have hB_meas (k : ℕ) : Measurable (B k) :=
    Measurable.ite ((measurable_pi_apply k : Measurable fun c : ℕ → Bool ↦ c k)
      (measurableSet_singleton true)) measurable_const measurable_const
  have hS_meas : Measurable S_thin :=
    (measurable_uncurry_nat fun n ↦ Finset.measurable_fun_sum _ fun k _ ↦ hB_meas k).comp
      ((hN_meas.comp measurable_fst).prodMk measurable_snd)
  have hae_eq : thinnedStreamCount lam₂ t =ᵐ[P] S_thin := by
    have haeW := (MeasureTheory.measurePreserving_fst (μ := μW) (ν := μC)).quasiMeasurePreserving.ae
      (ae_tendsto_arrival_clockStreamMeasure hlam₂)
    filter_upwards [haeW] with ⟨w, c⟩ hw
    have hset : {k : ℕ | partialInterarrivalSum (k + 1) w / lam₂ ≤ t ∧ c k = true} =
        (((Finset.range (N w)).filter fun k ↦ c k = true) : Set ℕ) := by
      ext k; simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
      rw [← arrival_stream_toNNReal_eq hlam₂ (k + 1) w, ← Real.coe_toNNReal t ht,
        NNReal.coe_le_coe, ← TauCeti.Probability.le_renewalCountNat_iff hw, Nat.succ_le_iff]
    rw [thinnedStreamCount_def, hset, Set.ncard_coe_finset, Finset.card_filter]
  have hS_law : HasLaw S_thin
      (ProbabilityTheory.poissonMeasure (Real.toNNReal lam₁ * t₀)) P := by
    refine ⟨hS_meas.aemeasurable, TauCeti.Probability.measure_eq_of_pgf_eqOn fun z hz ↦ ?_⟩
    have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
    rw [TauCeti.Probability.pgf_map hS_meas.aemeasurable z, TauCeti.Probability.pgf_def,
      MeasureTheory.integral_prod _
        (TauCeti.Probability.integrable_pow_of_abs_le_one hS_meas.aemeasurable hz_abs)]
    have hB_indep : iIndepFun B μC := by
      dsimp [μC, coinStreamMeasure]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ coinBernoulliMeasure (lam₁ / lam₂))
        (X := fun _ (b : Bool) ↦ if b = true then (1 : ℕ) else 0) (fun _ ↦ Measurable.of_discrete)
    have hB_pgf (k : ℕ) : TauCeti.Probability.pgf (B k) μC z =
        1 - lam₁ / lam₂ + (lam₁ / lam₂) * z := by
      have hp0 : 0 ≤ lam₁ / lam₂ := div_nonneg hlam₁.le hlam₂.le
      have hp1 : lam₁ / lam₂ ≤ 1 := (div_le_one hlam₂).mpr hlam.le
      have heval : HasLaw (fun c : ℕ → Bool ↦ c k)
          (ProbabilityTheory.bernoulliMeasure true false (clampedProb (lam₁ / lam₂))) μC := by
        dsimp [μC]; rw [coinStreamMeasure_def, coinBernoulliMeasure_def]
        exact (measurePreserving_eval_infinitePi
          (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false (clampedProb (lam₁ / lam₂)))
          k).hasLaw
      have hBk : HasLaw (B k)
          (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 (clampedProb (lam₁ / lam₂))) μC := by
        have hmap := (hasLaw_map (X := fun b : Bool ↦ if b = true then (1 : ℕ) else 0)
          Measurable.of_discrete.aemeasurable).comp heval
        rw [ProbabilityTheory.map_bernoulliMeasure] at hmap
        exact hmap
      rw [TauCeti.Probability.HasLaw.pgf_eq hBk z, TauCeti.Probability.pgf_bernoulliMeasure,
        coe_clampedProb_of_mem hp0 hp1]
    have hinner (n : ℕ) : (∫ c, z ^ (∑ k ∈ Finset.range n, B k c) ∂μC) =
        (1 - lam₁ / lam₂ + (lam₁ / lam₂) * z) ^ n := by
      have hsum_fn : (fun c : ℕ → Bool ↦ ∑ k ∈ Finset.range n, B k c) =
          ∑ k ∈ Finset.range n, B k := by ext c; simp
      rw [← TauCeti.Probability.pgf_def (fun c ↦ ∑ k ∈ Finset.range n, B k c) μC z, hsum_fn,
        TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hB_indep (Finset.range n)
          (fun k _ ↦ (hB_meas k).aemeasurable) hz_abs]
      simp_rw [hB_pgf, Finset.prod_const, Finset.card_range]
    rw [show (fun w : ℕ → ℝ ↦ ∫ c, z ^ S_thin (w, c) ∂μC) =
        fun w ↦ (1 - lam₁ / lam₂ + (lam₁ / lam₂) * z) ^ N w from funext fun w ↦ hinner (N w),
      ← TauCeti.Probability.pgf_def N μW (1 - lam₁ / lam₂ + (lam₁ / lam₂) * z),
      TauCeti.Probability.HasLaw.pgf_eq (hasLaw_renewalCountNat_clockStreamMeasure hlam₂ t₀),
      TauCeti.Probability.pgf_poissonMeasure, TauCeti.Probability.pgf_poissonMeasure]
    congr 1; push_cast
    rw [Real.coe_toNNReal lam₂ hlam₂.le, Real.coe_toNNReal lam₁ hlam₁.le]
    have hne : lam₂ ≠ 0 := hlam₂.ne'
    field_simp; ring
  exact hS_law.congr hae_eq

end Papers.arxiv_2602_08712
