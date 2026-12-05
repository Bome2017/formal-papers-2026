module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushan Li, "Learnable Predictions Need Not
   Be Actionable: Proper Repair Dimension for Online Buying", arXiv:2607.22608,
   https://arxiv.org/abs/2607.22608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22608.OnlineBuying
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Component Classes and Actual-Cost Transfer (Section 5 of `arXiv:2607.22608`)

This module formalizes Section 5 (`sec:transfer`) of Yushan Li, *Learnable Predictions Need Not Be
Actionable: Proper Repair Dimension for Online Buying* (`arXiv:2607.22608`).

## Main definitions

* `Papers.arxiv_2607_22608.ComponentizedClass`, `ComponentRequest`, `compVersionSpace`,
  `ValidExecution`: componentized actionable prediction classes and executions (Definition 5.2).
* `Papers.arxiv_2607_22608.servingSet`, `bellmanMinimizers`, `BellmanCompatibleService`:
  serving hypotheses and Bellman-compatible service (Definition 5.3).
* `Papers.arxiv_2607_22608.BellmanTieBreaker`, `bellmanLive`, `activatesAt`,
  `isServiceFailureAt`, `bellmanBought`, `finalBought`, `activationCount`, `serviceFailureCount`:
  Bellman stage repair and service-failure accounting (Definition 5.4).
* `Papers.arxiv_2607_22608.unionRealize`, `terminalBenchmark`: the terminal deduplicated
  benchmark `uOPT_C` (Definition 5.6).
* `Papers.arxiv_2607_22608.HasScaleDistortion`, `maxScaleDistortion`: component scale distortion
  `(α_i, λ_i)` and maximum distortion `λ` (Definition 5.7).
* `Papers.arxiv_2607_22608.prdLoadCongestion`, `unweightedOverlap`: PRD-load congestion `Γ_D`
  and unweighted overlap `Γ_0` (Definition 5.8).
* `Papers.arxiv_2607_22608.ExactService`: exact service for Corollary 5.10.

## Main results

* `Papers.arxiv_2607_22608.prd_load_bound`: Theorem 5.5 (`thm:load`), bounding Bellman
  stage-repair activations in component `i` by `L_i = 1 + D_i + I_i`.
* `Papers.arxiv_2607_22608.prd_transfer_theorem`: Theorem 5.9 (`thm:transfer`), showing
  `cost ≤ λ · Γ_D · uOPT_C`.
* `Papers.arxiv_2607_22608.uniform_corollary`: Corollary 5.10 (`cor:uniform`), showing `I_i = 0`
  and `cost ≤ λ · (1 + D) · Γ_0 · uOPT_C` under exact service and `D_i ≤ D`.
* `Papers.arxiv_2607_22608.component_transfer_nonvacuity_witness`: concrete non-degenerate
  two-component witness with shared resource (`Γ_0 = 2`), nontrivial PRD (`D = 1`), and non-unit
  costs jointly inhabiting all hypotheses of Theorems 5.5, 5.9, and Corollary 5.10.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_22608

universe u v w u'

/-! ### Componentized actionable prediction classes (Definition 5.2) -/

/-- **Definition 5.2 (Componentized actionable prediction class)**: Over a monotone online buying
problem `P = (A, c, R, Serve)`, assigns to each component `i : ι` a finite binary concept class
`H_i ⊆ {0, 1}^{X_i}` and a realization map `ψ_i : H_i → 2^A`. -/
@[ext]
structure ComponentizedClass {A : Type u} {R : Type v} [Fintype A]
    (P : MonotoneBuyingProblem A R) (ι : Type w) [Fintype ι] (X : ι → Type u') where
  /-- The finite binary concept class `H_i` for component `i`. -/
  conceptClass : (i : ι) → Finset (X i → Bool)
  /-- The resource realization map `ψ_i : H_i → 2^A`. -/
  realize : (i : ι) → (X i → Bool) → Finset A

/-- A single time-step request in a componentized execution: target component `comp`, labeled
example `(point, label)` in `X comp × Bool`, and buying request `req ∈ R`. -/
@[ext]
structure ComponentRequest (ι : Type w) (X : ι → Type u') (R : Type v) where
  /-- The component updated at this time step (`ℓ_t`). -/
  comp : ι
  /-- The domain point (`x_t ∈ X_{ℓ_t}`). -/
  point : X comp
  /-- The binary label (`b_t ∈ {0, 1}`). -/
  label : Bool
  /-- The buying request (`r_t ∈ R`). -/
  req : R

section ComponentSetup

variable {A : Type u} {R : Type v} [Fintype A] {P : MonotoneBuyingProblem A R}
variable {ι : Type w} [Fintype ι] {X : ι → Type u'}

/-- Component `i`'s version space after processing request list `reqs`: starts at `H_i` and
restricts by `(req.point, req.label)` whenever `req.comp = i`. -/
noncomputable def compVersionSpace (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) (i : ι) : Finset (X i → Bool) := by
  classical
  exact reqs.foldl
    (fun V req => if h : req.comp = i then restrict V (h ▸ req.point) req.label else V)
    (C.conceptClass i)

/-- At `reqs = []`, `compVersionSpace` is `C.conceptClass i`. -/
@[simp]
theorem compVersionSpace_nil (C : ComponentizedClass P ι X) (i : ι) :
    compVersionSpace C [] i = C.conceptClass i := by
  classical
  simp [compVersionSpace]

/-- Processing one request targeting component `i` restricts component `i`'s version space. -/
theorem compVersionSpace_append_singleton_eq (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) (req : ComponentRequest ι X R)
    {i : ι} (h : req.comp = i) :
    compVersionSpace C (reqs ++ [req]) i =
      restrict (compVersionSpace C reqs i) (h ▸ req.point) req.label := by
  classical
  simp [compVersionSpace, List.foldl_append, h]

/-- Processing one request targeting a component other than `i` leaves component `i` unchanged. -/
theorem compVersionSpace_append_singleton_ne (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) (req : ComponentRequest ι X R)
    {i : ι} (h : req.comp ≠ i) :
    compVersionSpace C (reqs ++ [req]) i = compVersionSpace C reqs i := by
  classical
  simp [compVersionSpace, List.foldl_append, h]

/-- Every updated component version space is a subset of `C.conceptClass i`. -/
theorem compVersionSpace_subset (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) (i : ι) :
    compVersionSpace C reqs i ⊆ C.conceptClass i := by
  classical
  induction reqs using List.reverseRecOn with
  | nil => simp
  | append_singleton reqs req ih =>
    by_cases h : req.comp = i
    · rw [compVersionSpace_append_singleton_eq C reqs req h]
      exact (restrict_subset _ _ _).trans ih
    · rw [compVersionSpace_append_singleton_ne C reqs req h]
      exact ih

/-- Iterated restriction monotonicity: if `compVersionSpace C reqs i` is nonempty, its repair
dimension is at most `PRD(H_i)`. -/
theorem repairDim_compVersionSpace_le (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) (i : ι)
    (hne : (compVersionSpace C reqs i).Nonempty) :
    repairDim (compVersionSpace C reqs i) ≤ prd (C.conceptClass i) := by
  classical
  induction reqs using List.reverseRecOn with
  | nil => rw [compVersionSpace_nil, prd_eq_repairDim]
  | append_singleton reqs req ih =>
    by_cases h : req.comp = i
    · rw [compVersionSpace_append_singleton_eq C reqs req h] at hne ⊢
      have hprev : (compVersionSpace C reqs i).Nonempty := hne.mono (restrict_subset _ _ _)
      exact (repairDim_restrict_le hne).trans (ih hprev)
    · rw [compVersionSpace_append_singleton_ne C reqs req h] at hne ⊢
      exact ih hne

/-- Component `i`'s version space `V_i^t` after the first `t` requests of `reqs`. -/
noncomputable def versionSpaceAt (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) (t : ℕ) (i : ι) : Finset (X i → Bool) :=
  compVersionSpace C (reqs.take t) i

/-- At `t = 0`, `versionSpaceAt` is `C.conceptClass i`. -/
@[simp]
theorem versionSpaceAt_zero (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) (i : ι) :
    versionSpaceAt C reqs 0 i = C.conceptClass i := by
  simp [versionSpaceAt]

/-- At `t = reqs.length`, `versionSpaceAt` equals the terminal version space `compVersionSpace`. -/
theorem versionSpaceAt_length (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) (i : ι) :
    versionSpaceAt C reqs reqs.length i = compVersionSpace C reqs i := by
  simp [versionSpaceAt]

/-- One-step update of `versionSpaceAt` when request `t` updates component `i`. -/
theorem versionSpaceAt_succ_eq (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) {t : Fin reqs.length} {i : ι} (h : reqs[t].comp = i) :
    versionSpaceAt C reqs (t.1 + 1) i =
      restrict (versionSpaceAt C reqs t.1 i) (h ▸ reqs[t].point) reqs[t].label := by
  have htake : reqs.take (t.1 + 1) = reqs.take t.1 ++ [reqs[t]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t.2]
    rfl
  rw [versionSpaceAt, htake, compVersionSpace_append_singleton_eq C (reqs.take t.1) reqs[t] h]
  rfl

/-- One-step invariance of `versionSpaceAt` when request `t` updates another component. -/
theorem versionSpaceAt_succ_ne (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) {t : Fin reqs.length} {i : ι} (h : reqs[t].comp ≠ i) :
    versionSpaceAt C reqs (t.1 + 1) i = versionSpaceAt C reqs t.1 i := by
  have htake : reqs.take (t.1 + 1) = reqs.take t.1 ++ [reqs[t]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t.2]
    rfl
  rw [versionSpaceAt, htake, compVersionSpace_append_singleton_ne C (reqs.take t.1) reqs[t] h]
  rfl

/-- An execution is *valid* (Definition 5.2) if every updated version space remains nonempty. -/
def ValidExecution (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) : Prop :=
  ∀ t : Fin reqs.length, (versionSpaceAt C reqs (t.1 + 1) reqs[t].comp).Nonempty

/-- Component `i` is *active* in `reqs` if at least one request updates component `i`. -/
def IsActiveComponent (reqs : List (ComponentRequest ι X R)) (i : ι) : Prop :=
  ∃ t : Fin reqs.length, reqs[t].comp = i

/-! ### Serving hypotheses and Bellman-compatible service (Definition 5.3) -/

/-- The serving set `G_i^t = {h ∈ V_i^t : ψ_i(h) ∈ Serve(r_t)}` at request step `t`
(Definition 5.3). -/
noncomputable def servingSet (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) (t : Fin reqs.length) :
    Finset (X reqs[t].comp → Bool) := by
  classical
  exact (versionSpaceAt C reqs (t.1 + 1) reqs[t].comp).filter fun h =>
    C.realize reqs[t].comp h ∈ P.serve reqs[t].req

/-- Membership characterization for `servingSet`. -/
theorem mem_servingSet {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} {t : Fin reqs.length} {h : X reqs[t].comp → Bool} :
    h ∈ servingSet C reqs t ↔
      h ∈ versionSpaceAt C reqs (t.1 + 1) reqs[t].comp ∧
        C.realize reqs[t].comp h ∈ P.serve reqs[t].req := by
  classical
  simp only [servingSet, Finset.mem_filter]

/-- The set of Bellman minimizers `argmin_{h ∈ V} D(V, h)` in a version space `V`. -/
noncomputable def bellmanMinimizers {Y : Type*} (V : Finset (Y → Bool)) : Finset (Y → Bool) :=
  V.filter fun h => pairRepairDim V h = repairDim V

/-- Membership characterization for `bellmanMinimizers`. -/
theorem mem_bellmanMinimizers {Y : Type*} {V : Finset (Y → Bool)} {h : Y → Bool} :
    h ∈ bellmanMinimizers V ↔ h ∈ V ∧ pairRepairDim V h = repairDim V :=
  Finset.mem_filter

/-- **Definition 5.3 (Bellman-compatible service)**: At every request step `t`, the serving set
intersects the Bellman minimizers of the updated version space. -/
def BellmanCompatibleService (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) : Prop :=
  ∀ t : Fin reqs.length,
    ∃ h ∈ servingSet C reqs t,
      h ∈ bellmanMinimizers (versionSpaceAt C reqs (t.1 + 1) reqs[t].comp)

/-! ### Bellman stage repair and service failures (Definition 5.4) -/

/-- A valid tie-breaking selector for Bellman stage repair along `reqs`: at each request step `t`,
selects a hypothesis `pick t ∈ G_{ℓ_t}^{t+1} ∩ argmin_{h ∈ V_{ℓ_t}^{t+1}} D(V_{ℓ_t}^{t+1}, h)`. -/
@[ext]
structure BellmanTieBreaker (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) where
  /-- The Bellman-compatible serving minimizer activated if step `t` triggers an activation. -/
  pick : (t : Fin reqs.length) → (X reqs[t].comp → Bool)
  /-- `pick t` lies in the serving set `G_{ℓ_t}^{t+1}`. -/
  pick_mem_serving : ∀ t : Fin reqs.length, pick t ∈ servingSet C reqs t
  /-- `pick t` is a Bellman minimizer in `V_{ℓ_t}^{t+1}`. -/
  pick_mem_minimizer : ∀ t : Fin reqs.length,
    pick t ∈ bellmanMinimizers (versionSpaceAt C reqs (t.1 + 1) reqs[t].comp)

/-- Any `BellmanTieBreaker` witnesses that the execution is valid. -/
theorem BellmanTieBreaker.validExecution {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) :
    ValidExecution C reqs := fun t =>
  ⟨tb.pick t, (mem_bellmanMinimizers.mp (tb.pick_mem_minimizer t)).1⟩

/-- Existence of a `BellmanTieBreaker` is equivalent to `BellmanCompatibleService`. -/
theorem nonempty_bellmanTieBreaker_iff (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) :
    Nonempty (BellmanTieBreaker C reqs) ↔ BellmanCompatibleService C reqs := by
  constructor
  · rintro ⟨tb⟩ t
    exact ⟨tb.pick t, tb.pick_mem_serving t, tb.pick_mem_minimizer t⟩
  · intro hcompat
    choose pick hserv hmin using hcompat
    exact ⟨⟨pick, hserv, hmin⟩⟩

/-- Current live hypothesis of component `i` after processing the first `k` requests under Bellman
stage repair (`none` before the first request to component `i`; `some h` thereafter). -/
noncomputable def bellmanLive {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) :
    ℕ → (i : ι) → Option (X i → Bool)
  | 0, _ => none
  | k + 1, i => by
    classical
    by_cases hk : k < reqs.length
    · let t : Fin reqs.length := ⟨k, hk⟩
      by_cases hcomp : reqs[t].comp = i
      · exact match bellmanLive tb k i with
          | none => some (hcomp ▸ tb.pick t)
          | some h =>
            if hcomp.symm ▸ h ∈ servingSet C reqs t then some h
            else some (hcomp ▸ tb.pick t)
      · exact bellmanLive tb k i
    · exact bellmanLive tb k i

/-- Step `t` triggers an activation in component `reqs[t].comp` iff either component `reqs[t].comp`
has no prior live hypothesis, or its prior live hypothesis does not lie in `G_{ℓ_t}^{t+1}`. -/
def activatesAt {C : ComponentizedClass P ι X} {reqs : List (ComponentRequest ι X R)}
    (tb : BellmanTieBreaker C reqs) (t : Fin reqs.length) : Prop :=
  match bellmanLive tb t.1 reqs[t].comp with
  | none => True
  | some h => h ∉ servingSet C reqs t

/-- **Definition 5.4 (Service failure)**: Step `t` is a service failure for component
`reqs[t].comp` iff there is a previous live hypothesis `h` that remains feasible in
`V_{ℓ_t}^{t+1}` but does not serve request `t`. -/
def isServiceFailureAt {C : ComponentizedClass P ι X} {reqs : List (ComponentRequest ι X R)}
    (tb : BellmanTieBreaker C reqs) (t : Fin reqs.length) : Prop :=
  ∃ h : X reqs[t].comp → Bool,
    bellmanLive tb t.1 reqs[t].comp = some h ∧
      h ∈ versionSpaceAt C reqs (t.1 + 1) reqs[t].comp ∧
      h ∉ servingSet C reqs t

/-- Before any requests arrive, every component has no live hypothesis. -/
@[simp]
theorem bellmanLive_zero {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (i : ι) :
    bellmanLive tb 0 i = none := by
  rfl

/-- Unfolding `bellmanLive` at step `t` when component `reqs[t].comp` had no live hypothesis. -/
theorem bellmanLive_succ_self_none {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (t : Fin reqs.length)
    (hprev : bellmanLive tb t.1 reqs[t].comp = none) :
    bellmanLive tb (t.1 + 1) reqs[t].comp = some (tb.pick t) := by
  classical
  rcases t with ⟨k, hk⟩
  dsimp only at hprev
  simp only [bellmanLive, dite_eq_left hk, ↓reduceDIte]
  rw [hprev]

/-- Unfolding `bellmanLive` at step `t` when the prior live hypothesis still serves. -/
theorem bellmanLive_succ_self_some_serving {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (t : Fin reqs.length)
    {h : X reqs[t].comp → Bool} (hprev : bellmanLive tb t.1 reqs[t].comp = some h)
    (hserv : h ∈ servingSet C reqs t) :
    bellmanLive tb (t.1 + 1) reqs[t].comp = some h := by
  classical
  rcases t with ⟨k, hk⟩
  dsimp only at hprev
  simp only [bellmanLive, dite_eq_left hk, ↓reduceDIte]
  rw [hprev]
  simp [hserv]

/-- Unfolding `bellmanLive` at step `t` when the prior live hypothesis fails to serve. -/
theorem bellmanLive_succ_self_some_not_serving {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (t : Fin reqs.length)
    {h : X reqs[t].comp → Bool} (hprev : bellmanLive tb t.1 reqs[t].comp = some h)
    (hserv : h ∉ servingSet C reqs t) :
    bellmanLive tb (t.1 + 1) reqs[t].comp = some (tb.pick t) := by
  classical
  rcases t with ⟨k, hk⟩
  dsimp only at hprev
  simp only [bellmanLive, dite_eq_left hk, ↓reduceDIte]
  rw [hprev]
  simp [hserv]

/-- Unfolding `bellmanLive` at step `t` for a non-updated component `i ≠ reqs[t].comp`. -/
theorem bellmanLive_succ_ne {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs)
    (t : Fin reqs.length) {i : ι} (hcomp : reqs[t].comp ≠ i) :
    bellmanLive tb (t.1 + 1) i = bellmanLive tb t.1 i := by
  classical
  rcases t with ⟨k, hk⟩
  simp only [bellmanLive, dite_eq_left hk, dite_eq_right hcomp]

/-- Global monotone bought resource set maintained by Bellman stage repair after `k` steps. -/
noncomputable def bellmanBought {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) :
    ℕ → Finset A
  | 0 => ∅
  | k + 1 => by
    classical
    by_cases hk : k < reqs.length
    · let t : Fin reqs.length := ⟨k, hk⟩
      exact if activatesAt tb t then
        bellmanBought tb k ∪ C.realize reqs[t].comp (tb.pick t)
      else bellmanBought tb k
    · exact bellmanBought tb k

/-- Terminal bought resource set of Bellman stage repair after processing all requests in `reqs`. -/
noncomputable def finalBought {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) : Finset A :=
  bellmanBought tb reqs.length

/-- The global bought set is monotone at every step. -/
theorem bellmanBought_mono_step {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (k : ℕ) :
    bellmanBought tb k ⊆ bellmanBought tb (k + 1) := by
  classical
  simp only [bellmanBought]
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.rfl
  · exact Finset.Subset.rfl

/-- Every currently live hypothesis's realized bundle is already contained in `bellmanBought`. -/
theorem realize_subset_bellmanBought {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) :
    ∀ (k : ℕ) (i : ι) (h : X i → Bool),
      bellmanLive tb k i = some h → C.realize i h ⊆ bellmanBought tb k := by
  classical
  intro k
  induction k with
  | zero =>
    intro i h hlive
    simp [bellmanLive] at hlive
  | succ k ih =>
    intro i h hlive
    by_cases hk : k < reqs.length
    · set t : Fin reqs.length := ⟨k, hk⟩
      by_cases hcomp : reqs[t].comp = i
      · subst hcomp
        cases hprev : bellmanLive tb t.1 reqs[t].comp with
        | none =>
          rw [bellmanLive_succ_self_none tb t hprev] at hlive
          injection hlive with heq
          subst heq
          have hact : activatesAt tb t := by rw [activatesAt, hprev]; trivial
          simp only [bellmanBought, dite_eq_left hk]
          rw [ite_eq_left hact]
          exact Finset.subset_union_right
        | some h0 =>
          by_cases hserv : h0 ∈ servingSet C reqs t
          · rw [bellmanLive_succ_self_some_serving tb t hprev hserv] at hlive
            injection hlive with heq
            subst heq
            exact (ih reqs[t].comp h0 hprev).trans (bellmanBought_mono_step tb k)
          · rw [bellmanLive_succ_self_some_not_serving tb t hprev hserv] at hlive
            injection hlive with heq
            subst heq
            have hact : activatesAt tb t := by rw [activatesAt, hprev]; exact hserv
            simp only [bellmanBought, dite_eq_left hk]
            rw [ite_eq_left hact]
            exact Finset.subset_union_right
      · rw [bellmanLive_succ_ne tb t hcomp] at hlive
        exact (ih i h hlive).trans (bellmanBought_mono_step tb k)
    · simp only [bellmanLive, dite_eq_right hk] at hlive
      exact (ih i h hlive).trans (bellmanBought_mono_step tb k)

/-- Bellman stage repair serves every arriving request `t` with its global bought set at step
`t + 1`. -/
theorem bellmanBought_serves {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs)
    (t : Fin reqs.length) :
    bellmanBought tb (t.1 + 1) ∈ P.serve reqs[t].req := by
  classical
  rcases hprev : bellmanLive tb t.1 reqs[t].comp with _ | h0
  · have hlive := bellmanLive_succ_self_none tb t hprev
    have hsub := realize_subset_bellmanBought tb (t.1 + 1) reqs[t].comp (tb.pick t) hlive
    exact P.serve_mono hsub (mem_servingSet.mp (tb.pick_mem_serving t)).2
  · by_cases hserv : h0 ∈ servingSet C reqs t
    · have hlive := bellmanLive_succ_self_some_serving tb t hprev hserv
      have hsub := realize_subset_bellmanBought tb (t.1 + 1) reqs[t].comp h0 hlive
      exact P.serve_mono hsub (mem_servingSet.mp hserv).2
    · have hlive := bellmanLive_succ_self_some_not_serving tb t hprev hserv
      have hsub := realize_subset_bellmanBought tb (t.1 + 1) reqs[t].comp (tb.pick t) hlive
      exact P.serve_mono hsub (mem_servingSet.mp (tb.pick_mem_serving t)).2

/-- `bellmanBought tb k` has cost bounded by the sum of realized bundle costs over all activations
before time `k`. -/
private theorem setCost_bellmanBought_le {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (k : ℕ)
    [DecidablePred fun t : Fin reqs.length => t.1 < k ∧ activatesAt tb t] :
    P.setCost (bellmanBought tb k) ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin reqs.length => t.1 < k ∧ activatesAt tb t),
        P.setCost (C.realize reqs[t].comp (tb.pick t)) := by
  classical
  have hsub :
      bellmanBought tb k ⊆
        (Finset.univ.filter (fun t : Fin reqs.length => t.1 < k ∧ activatesAt tb t)).biUnion
          fun t => C.realize reqs[t].comp (tb.pick t) := by
    have hgen : ∀ m, bellmanBought tb m ⊆
        (Finset.univ.filter (fun t : Fin reqs.length => t.1 < m ∧ activatesAt tb t)).biUnion
          fun t => C.realize reqs[t].comp (tb.pick t) := by
      intro m
      induction m with
      | zero => simp [bellmanBought]
      | succ m ih =>
        simp only [bellmanBought]
        split_ifs with hm hact
        · refine Finset.union_subset ?_ ?_
          · refine ih.trans (Finset.biUnion_subset_biUnion_of_subset_left _ ?_)
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact ⟨Nat.lt_succ_of_lt ht.1, ht.2⟩
          · exact Finset.subset_biUnion_of_mem
              (fun t : Fin reqs.length => C.realize reqs[t].comp (tb.pick t))
              (by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨Nat.lt_succ_self m, hact⟩)
        · refine ih.trans (Finset.biUnion_subset_biUnion_of_subset_left _ ?_)
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ⟨Nat.lt_succ_of_lt ht.1, ht.2⟩
        · refine ih.trans (Finset.biUnion_subset_biUnion_of_subset_left _ ?_)
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ⟨Nat.lt_succ_of_lt ht.1, ht.2⟩
    intro a ha
    have ha' := hgen k ha
    rw [Finset.mem_biUnion] at ha' ⊢
    obtain ⟨t, ht, hat⟩ := ha'
    exact ⟨t, by simpa using ht, hat⟩
  exact (P.setCost_mono hsub).trans (P.setCost_biUnion_le _ _)

/-- Number of activations in component `i` strictly before time `k`. -/
noncomputable def activationCountUpTo {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (k : ℕ) (i : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin reqs.length =>
    t.1 < k ∧ reqs[t].comp = i ∧ activatesAt tb t).card

/-- Number of service-failure activations in component `i` strictly before time `k`. -/
noncomputable def serviceFailureCountUpTo {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (k : ℕ) (i : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin reqs.length =>
    t.1 < k ∧ reqs[t].comp = i ∧ isServiceFailureAt tb t).card

/-- Total number of activations of component `i` during the execution of `reqs`. -/
noncomputable def activationCount {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (i : ι) : ℕ :=
  activationCountUpTo tb reqs.length i

/-- Total number `I_i` of service failures of component `i` during the execution of `reqs`
(Definition 5.4). -/
noncomputable def serviceFailureCount {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (i : ι) : ℕ :=
  serviceFailureCountUpTo tb reqs.length i

/-- Component load `L_i = 1 + PRD(H_i) + I_i` (Theorems 5.5 and 5.9). -/
noncomputable def componentLoad {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (i : ι) : ℕ :=
  1 + prd (C.conceptClass i) + serviceFailureCount tb i

/-- Cardinality characterization of `serviceFailureCount`. -/
theorem serviceFailureCount_eq_card {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (i : ι)
    [d : DecidablePred fun t : Fin reqs.length => reqs[t].comp = i ∧ isServiceFailureAt tb t] :
    serviceFailureCount tb i =
      (@Finset.filter _ (fun t : Fin reqs.length =>
        reqs[t].comp = i ∧ isServiceFailureAt tb t) d Finset.univ).card := by
  classical
  rw [serviceFailureCount, serviceFailureCountUpTo]
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, t.2]

/-- One-step cardinality lemma for prefix filters on `Fin n`. -/
private theorem card_filter_lt_succ {n : ℕ} (Q : Fin n → Prop) [DecidablePred Q]
    {k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun t : Fin n => t.1 < k + 1 ∧ Q t).card =
      (Finset.univ.filter fun t : Fin n => t.1 < k ∧ Q t).card +
        if Q ⟨k, hk⟩ then 1 else 0 := by
  set s := Finset.univ.filter fun t : Fin n => t.1 < k ∧ Q t
  set s' := Finset.univ.filter fun t : Fin n => t.1 < k + 1 ∧ Q t
  by_cases hQ : Q ⟨k, hk⟩
  · have hnotmem : (⟨k, hk⟩ : Fin n) ∉ s := by simp [s]
    have heq : s' = insert ⟨k, hk⟩ s := by
      ext t
      simp only [s, s', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hQt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_val
        · exact Or.inr ⟨hlt', hQt⟩
        · exact Or.inl (Fin.ext heq_val)
      · rintro (rfl | ⟨hlt, hQt⟩)
        · exact ⟨Nat.lt_succ_self k, hQ⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hQt⟩
    rw [heq, Finset.card_insert_of_notMem hnotmem, ite_eq_left hQ]
  · have heq : s' = s := by
      ext t
      simp only [s, s', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hQt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_val
        · exact ⟨hlt', hQt⟩
        · have ht : t = ⟨k, hk⟩ := Fin.ext heq_val
          exact absurd (ht ▸ hQt) hQ
      · rintro ⟨hlt, hQt⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hQt⟩
    rw [heq, ite_eq_right hQ, Nat.add_zero]

/-- One-step recursion for `activationCountUpTo`. -/
private theorem activationCountUpTo_succ {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs)
    (t : Fin reqs.length) (i : ι) :
    activationCountUpTo tb (t.1 + 1) i = activationCountUpTo tb t.1 i +
      by classical exact if reqs[t].comp = i ∧ activatesAt tb t then 1 else 0 := by
  classical
  simpa only [activationCountUpTo] using
    card_filter_lt_succ (fun s : Fin reqs.length => reqs[s].comp = i ∧ activatesAt tb s) t.2

/-- One-step recursion for `serviceFailureCountUpTo`. -/
private theorem serviceFailureCountUpTo_succ {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs)
    (t : Fin reqs.length) (i : ι) :
    serviceFailureCountUpTo tb (t.1 + 1) i = serviceFailureCountUpTo tb t.1 i +
      by classical exact
        if reqs[t].comp = i ∧ isServiceFailureAt tb t then 1 else 0 := by
  classical
  simpa only [serviceFailureCountUpTo] using
    card_filter_lt_succ (fun s : Fin reqs.length => reqs[s].comp = i ∧ isServiceFailureAt tb s) t.2

/-! ### PRD load bound (Theorem 5.5, `thm:load`) -/

/-- Potential-function invariant for Theorem 5.5 across steps `k ≤ reqs.length`. -/
private theorem bellman_potential_invariant {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs)
    (i : ι) (k : ℕ) (hk_le : k ≤ reqs.length) :
    match bellmanLive tb k i with
    | none => activationCountUpTo tb k i = 0 ∧ serviceFailureCountUpTo tb k i = 0
    | some h =>
      h ∈ versionSpaceAt C reqs k i ∧
        activationCountUpTo tb k i + pairRepairDim (versionSpaceAt C reqs k i) h ≤
          1 + prd (C.conceptClass i) + serviceFailureCountUpTo tb k i := by
  classical
  induction k with
  | zero =>
    simp [bellmanLive, activationCountUpTo, serviceFailureCountUpTo]
  | succ k ih =>
    have hk : k < reqs.length := by omega
    have hih := ih (by omega)
    set t : Fin reqs.length := ⟨k, hk⟩
    have htval : t.1 = k := rfl
    have hact_step : activationCountUpTo tb (k + 1) i = activationCountUpTo tb k i +
        if reqs[t].comp = i ∧ activatesAt tb t then 1 else 0 := by
      simpa only [htval] using activationCountUpTo_succ tb t i
    have hsf_step : serviceFailureCountUpTo tb (k + 1) i = serviceFailureCountUpTo tb k i +
        if reqs[t].comp = i ∧ isServiceFailureAt tb t then 1 else 0 := by
      simpa only [htval] using serviceFailureCountUpTo_succ tb t i
    by_cases hcomp : reqs[t].comp = i
    · subst hcomp
      have hmin_pick := mem_bellmanMinimizers.mp (tb.pick_mem_minimizer t)
      rw [htval] at hmin_pick
      have hVsucc_ne : (versionSpaceAt C reqs (k + 1) reqs[t].comp).Nonempty :=
        ⟨tb.pick t, hmin_pick.1⟩
      cases hprev : bellmanLive tb k reqs[t].comp with
      | none =>
        rw [hprev] at hih
        have hprev' : bellmanLive tb t.1 reqs[t].comp = none := hprev
        rw [show bellmanLive tb (k + 1) reqs[t].comp = some (tb.pick t) from
          bellmanLive_succ_self_none tb t hprev']
        have hact_t : activatesAt tb t := by rw [activatesAt, hprev']; trivial
        have hsf_t : ¬ isServiceFailureAt tb t := by
          rintro ⟨h, hh, _⟩
          rw [hprev'] at hh
          cases hh
        have hact_val : activationCountUpTo tb (k + 1) reqs[t].comp = 1 := by
          rw [hact_step, hih.1, ite_eq_left ⟨rfl, hact_t⟩]
        have hsf_val : serviceFailureCountUpTo tb (k + 1) reqs[t].comp = 0 := by
          rw [hsf_step, hih.2, ite_eq_right (fun h => hsf_t h.2), Nat.add_zero]
        have hDle : repairDim (versionSpaceAt C reqs (k + 1) reqs[t].comp) ≤
            prd (C.conceptClass reqs[t].comp) :=
          repairDim_compVersionSpace_le C (reqs.take (k + 1)) reqs[t].comp hVsucc_ne
        refine ⟨hmin_pick.1, ?_⟩
        rw [hact_val, hsf_val, hmin_pick.2]
        omega
      | some h =>
        rw [hprev] at hih
        have hprev' : bellmanLive tb t.1 reqs[t].comp = some h := hprev
        obtain ⟨hhV, hpot⟩ := hih
        by_cases hserv : h ∈ servingSet C reqs t
        · -- Case A: No activation; `h` survives and serves.
          rw [show bellmanLive tb (k + 1) reqs[t].comp = some h from
            bellmanLive_succ_self_some_serving tb t hprev' hserv]
          have hact_t : ¬ activatesAt tb t := by rw [activatesAt, hprev']; exact not_not.mpr hserv
          have hsf_t : ¬ isServiceFailureAt tb t := by
            rintro ⟨h', hh', _, hnot⟩
            rw [hprev'] at hh'
            injection hh' with heq
            exact hnot (heq ▸ hserv)
          have hact_val :
              activationCountUpTo tb (k + 1) reqs[t].comp =
                activationCountUpTo tb k reqs[t].comp := by
            rw [hact_step, ite_eq_right (fun h => hact_t h.2), Nat.add_zero]
          have hsf_val :
              serviceFailureCountUpTo tb (k + 1) reqs[t].comp =
                serviceFailureCountUpTo tb k reqs[t].comp := by
            rw [hsf_step, ite_eq_right (fun h => hsf_t h.2), Nat.add_zero]
          have hhV' : h ∈ versionSpaceAt C reqs (k + 1) reqs[t].comp :=
            (mem_servingSet.mp hserv).1
          have hVeq : versionSpaceAt C reqs (k + 1) reqs[t].comp =
              restrict (versionSpaceAt C reqs k reqs[t].comp) reqs[t].point reqs[t].label :=
            versionSpaceAt_succ_eq C reqs (t := t) rfl
          have hlabel : h reqs[t].point = reqs[t].label := by
            rw [hVeq] at hhV'
            exact (mem_restrict.mp hhV').2
          have hpair_le :
              pairRepairDim (versionSpaceAt C reqs (k + 1) reqs[t].comp) h ≤
                pairRepairDim (versionSpaceAt C reqs k reqs[t].comp) h := by
            rw [hVeq, ← hlabel]
            exact pairRepairDim_restrict_self_le hhV reqs[t].point
          refine ⟨hhV', ?_⟩
          rw [hact_val, hsf_val]
          omega
        · -- Activation occurs: split on service failure vs elimination.
          rw [show bellmanLive tb (k + 1) reqs[t].comp = some (tb.pick t) from
            bellmanLive_succ_self_some_not_serving tb t hprev' hserv]
          have hact_t : activatesAt tb t := by rw [activatesAt, hprev']; exact hserv
          have hact_val :
              activationCountUpTo tb (k + 1) reqs[t].comp =
                activationCountUpTo tb k reqs[t].comp + 1 := by
            rw [hact_step, ite_eq_left ⟨rfl, hact_t⟩]
          have hVeq : versionSpaceAt C reqs (k + 1) reqs[t].comp =
              restrict (versionSpaceAt C reqs k reqs[t].comp) reqs[t].point reqs[t].label :=
            versionSpaceAt_succ_eq C reqs (t := t) rfl
          by_cases hhV' : h ∈ versionSpaceAt C reqs (k + 1) reqs[t].comp
          · -- Case B: Service-failure activation (`h ∈ V^{k+1}`, `h ∉ G^{k+1}`).
            have hsf_t : isServiceFailureAt tb t := ⟨h, hprev', hhV', hserv⟩
            have hsf_val :
                serviceFailureCountUpTo tb (k + 1) reqs[t].comp =
                  serviceFailureCountUpTo tb k reqs[t].comp + 1 := by
              rw [hsf_step, ite_eq_left ⟨rfl, hsf_t⟩]
            have hlabel : h reqs[t].point = reqs[t].label := by
              rw [hVeq] at hhV'
              exact (mem_restrict.mp hhV').2
            have hdrop1 :
                repairDim (versionSpaceAt C reqs (k + 1) reqs[t].comp) ≤
                  pairRepairDim (versionSpaceAt C reqs (k + 1) reqs[t].comp) h :=
              repairDim_le_pairRepairDim hhV'
            have hdrop2 :
                pairRepairDim (versionSpaceAt C reqs (k + 1) reqs[t].comp) h ≤
                  pairRepairDim (versionSpaceAt C reqs k reqs[t].comp) h := by
              rw [hVeq, ← hlabel]
              exact pairRepairDim_restrict_self_le hhV reqs[t].point
            refine ⟨hmin_pick.1, ?_⟩
            rw [hact_val, hsf_val, hmin_pick.2]
            omega
          · -- Case C: Elimination-driven activation (`h ∉ V^{k+1}`).
            have hsf_t : ¬ isServiceFailureAt tb t := by
              rintro ⟨h', hh', hh'V, _⟩
              rw [hprev'] at hh'
              injection hh' with heq
              exact hhV' (heq ▸ hh'V)
            have hsf_val :
                serviceFailureCountUpTo tb (k + 1) reqs[t].comp =
                  serviceFailureCountUpTo tb k reqs[t].comp := by
              rw [hsf_step, ite_eq_right (fun h => hsf_t h.2), Nat.add_zero]
            have hne_label : h reqs[t].point ≠ reqs[t].label := fun heq =>
              hhV' (hVeq ▸ mem_restrict.mpr ⟨hhV, heq⟩)
            have hWmem :
                versionSpaceAt C reqs (k + 1) reqs[t].comp ∈
                  legalEliminations (versionSpaceAt C reqs k reqs[t].comp) h := by
              rw [hVeq]
              exact restrict_mem_legalEliminations hhV hne_label (hVeq ▸ hVsucc_ne)
            have hdrop :
                1 + repairDim (versionSpaceAt C reqs (k + 1) reqs[t].comp) ≤
                  pairRepairDim (versionSpaceAt C reqs k reqs[t].comp) h :=
              succ_repairDim_le_pairRepairDim hWmem
            refine ⟨hmin_pick.1, ?_⟩
            rw [hact_val, hsf_val, hmin_pick.2]
            omega
    · -- Component `i` is not updated at step `t`.
      have hlive_eq : bellmanLive tb (k + 1) i = bellmanLive tb k i :=
        bellmanLive_succ_ne tb t hcomp
      have hV_eq : versionSpaceAt C reqs (k + 1) i = versionSpaceAt C reqs k i :=
        versionSpaceAt_succ_ne C reqs (t := t) hcomp
      have hact_val : activationCountUpTo tb (k + 1) i = activationCountUpTo tb k i := by
        rw [hact_step, ite_eq_right (fun h => hcomp h.1), Nat.add_zero]
      have hsf_val : serviceFailureCountUpTo tb (k + 1) i = serviceFailureCountUpTo tb k i := by
        rw [hsf_step, ite_eq_right (fun h => hcomp h.1), Nat.add_zero]
      rw [hlive_eq]
      cases hprev : bellmanLive tb k i with
      | none =>
        rw [hprev] at hih
        exact ⟨hact_val.trans hih.1, hsf_val.trans hih.2⟩
      | some h =>
        rw [hprev] at hih
        rw [hV_eq, hact_val, hsf_val]
        exact hih

/-- **Theorem 5.5 (PRD load bound, `thm:load`)**: Under Bellman-compatible service, Bellman stage
repair makes at most `L_i = 1 + PRD(H_i) + I_i` activations in every component `i` (and in
particular in every active component `i`). -/
theorem prd_load_bound {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs) (i : ι) :
    activationCount tb i ≤ 1 + prd (C.conceptClass i) + serviceFailureCount tb i := by
  have hinv := bellman_potential_invariant tb i reqs.length le_rfl
  cases hlive : bellmanLive tb reqs.length i with
  | none =>
    rw [hlive] at hinv
    rw [activationCount, hinv.1]
    exact Nat.zero_le _
  | some h =>
    rw [hlive] at hinv
    have := hinv.2
    rw [activationCount, serviceFailureCount]
    omega

/-! ### Terminal benchmark, scale distortion, and PRD-load congestion (Definitions 5.6–5.8) -/

/-- The deduplicated union `⋃_{i ∈ ι} ψ_i(h_i)` of resources realized by a component selector `h`.
-/
noncomputable def unionRealize (C : ComponentizedClass P ι X)
    (h : (i : ι) → X i → Bool) : Finset A := by
  classical
  exact Finset.univ.biUnion fun i => C.realize i (h i)

/-- Membership in `unionRealize C h`. -/
theorem mem_unionRealize {C : ComponentizedClass P ι X} {h : (i : ι) → X i → Bool} {a : A} :
    a ∈ unionRealize C h ↔ ∃ i : ι, a ∈ C.realize i (h i) := by
  classical
  simp [unionRealize]

/-- The finite set of all terminal selectors `(h_i)_{i ∈ ι}` with `h_i ∈ V_i^T` for all `i`. -/
noncomputable def terminalSelectors (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) : Finset ((i : ι) → X i → Bool) := by
  classical
  exact Fintype.piFinset fun i => compVersionSpace C reqs i

/-- Membership in `terminalSelectors`. -/
theorem mem_terminalSelectors {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} {h : (i : ι) → X i → Bool} :
    h ∈ terminalSelectors C reqs ↔ ∀ i, h i ∈ compVersionSpace C reqs i := by
  classical
  simp [terminalSelectors]

/-- **Definition 5.6 (Terminal deduplicated benchmark)**:
`uOPT_C = min_{h_i ∈ V_i^T ∀ i} cost(⋃_i ψ_i(h_i))`, equal to `+∞` (`⊤ : EReal`) if some terminal
version space is empty. -/
noncomputable def terminalBenchmark (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) : EReal := by
  classical
  by_cases hne : (terminalSelectors C reqs).Nonempty
  · exact ((((terminalSelectors C reqs).image fun h =>
        P.setCost (unionRealize C h)).min' (hne.image _) : ℝ) : EReal)
  · exact ⊤

/-- `terminalBenchmark C reqs < ⊤` holds iff every component's terminal version space is nonempty.
-/
theorem terminalBenchmark_lt_top_iff {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} :
    terminalBenchmark C reqs < ⊤ ↔ ∀ i, (compVersionSpace C reqs i).Nonempty := by
  classical
  have hpi : (terminalSelectors C reqs).Nonempty ↔ ∀ i, (compVersionSpace C reqs i).Nonempty := by
    simp only [terminalSelectors, Fintype.piFinset_nonempty]
  by_cases hne : (terminalSelectors C reqs).Nonempty
  · simp only [terminalBenchmark, dite_eq_left hne]
    exact ⟨fun _ => hpi.mp hne, fun _ => EReal.coe_lt_top _⟩
  · simp only [terminalBenchmark, dite_eq_right hne, lt_self_iff_false, false_iff]
    exact fun hall => hne (hpi.mpr hall)

/-- When `uOPT_C < ⊤`, some terminal selector attains `uOPT_C`. -/
theorem exists_terminalSelector_eq_terminalBenchmark {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (huopt : terminalBenchmark C reqs < ⊤) :
    ∃ h : (i : ι) → X i → Bool,
      (∀ i, h i ∈ compVersionSpace C reqs i) ∧
        (P.setCost (unionRealize C h) : EReal) = terminalBenchmark C reqs := by
  classical
  have hall := terminalBenchmark_lt_top_iff.mp huopt
  have hne : (terminalSelectors C reqs).Nonempty := by
    simpa only [terminalSelectors, Fintype.piFinset_nonempty] using hall
  have hmem := Finset.min'_mem
    ((terminalSelectors C reqs).image fun h => P.setCost (unionRealize C h)) (hne.image _)
  obtain ⟨h, hh, heq⟩ := Finset.mem_image.mp hmem
  refine ⟨h, mem_terminalSelectors.mp hh, ?_⟩
  simp only [terminalBenchmark, dite_eq_left hne]
  exact congrArg (fun r : ℝ => (r : EReal)) heq

/-- **Definition 5.7 (Scale distortion)**: Component `i` has scale distortion `(α_i, λ_i)` for
Bellman stage repair `tb` if `α_i > 0`, `λ_i ≥ 1`, every activation in component `i` has realized
cost at most `λ_i * α_i`, and every terminal feasible hypothesis `h ∈ V_i^T` has realized cost at
least `α_i`. -/
def HasScaleDistortion {C : ComponentizedClass P ι X} {reqs : List (ComponentRequest ι X R)}
    (tb : BellmanTieBreaker C reqs) (i : ι) (α lam : ℝ) : Prop :=
  0 < α ∧ 1 ≤ lam ∧
    (∀ (t : Fin reqs.length), reqs[t].comp = i → activatesAt tb t →
      P.setCost (C.realize reqs[t].comp (tb.pick t)) ≤ lam * α) ∧
    (∀ h ∈ compVersionSpace C reqs i, α ≤ P.setCost (C.realize i h))

/-- The maximum scale distortion `λ = max_i λ_i` (defaulting to `1` on an empty index set, where
all `λ_i ≥ 1` ensures `maxScaleDistortion lam = Finset.univ.sup' hne lam` on nonempty `ι`). -/
noncomputable def maxScaleDistortion (lam : ι → ℝ) : ℝ :=
  Finset.univ.fold max 1 lam

/-- `1 ≤ maxScaleDistortion lam`. -/
theorem one_le_maxScaleDistortion (lam : ι → ℝ) : 1 ≤ maxScaleDistortion lam := by
  have hfold : ∀ (s : Finset ι), 1 ≤ s.fold max 1 lam := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.fold_cons ha]
      exact le_max_of_le_right ih
  exact hfold Finset.univ

/-- Every component's `lam i` is bounded by `maxScaleDistortion lam`. -/
theorem le_maxScaleDistortion (lam : ι → ℝ) (i : ι) : lam i ≤ maxScaleDistortion lam := by
  have hfold : ∀ (s : Finset ι), i ∈ s → lam i ≤ s.fold max 1 lam := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      intro hi
      rw [Finset.fold_cons ha]
      rcases Finset.mem_cons.mp hi with rfl | his
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih his)
  exact hfold Finset.univ (Finset.mem_univ i)

/-- When `ι` is nonempty and every `1 ≤ lam i`, `maxScaleDistortion lam` equals `max_i lam i`. -/
theorem maxScaleDistortion_eq_sup' [Nonempty ι] {lam : ι → ℝ} (hlam : ∀ i, 1 ≤ lam i) :
    maxScaleDistortion lam = Finset.univ.sup' Finset.univ_nonempty lam := by
  apply le_antisymm
  · have hfold : ∀ (s : Finset ι) (r : ℝ),
        1 ≤ r → (∀ j ∈ s, lam j ≤ r) → s.fold max 1 lam ≤ r := by
      intro s r h1 hle
      induction s using Finset.cons_induction with
      | empty => simpa using h1
      | cons a s ha ih =>
        rw [Finset.fold_cons ha]
        exact max_le (hle a (Finset.mem_cons_self a s))
          (ih fun j hj => hle j (Finset.mem_cons_of_mem hj))
    refine hfold Finset.univ _ ?_ fun j _ => Finset.le_sup' lam (Finset.mem_univ j)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hlam i₀).trans (Finset.le_sup' lam (Finset.mem_univ i₀))
  · exact Finset.sup'_le _ _ fun i _ => le_maxScaleDistortion lam i

/-- Components whose hypothesis class `H_i` can realize a bundle containing resource `a`. -/
noncomputable def coveringComponents (C : ComponentizedClass P ι X) (a : A) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => ∃ h ∈ C.conceptClass i, a ∈ C.realize i h

/-- **Definition 5.8 (PRD-load congestion)**:
`Γ_D = max_{a ∈ A} ∑_{i : ∃ h ∈ H_i, a ∈ ψ_i(h)} L_i`. -/
noncomputable def prdLoadCongestion (C : ComponentizedClass P ι X) (L : ι → ℕ) : ℕ :=
  Finset.univ.sup fun a : A => ∑ i ∈ coveringComponents C a, L i

/-- **Definition 5.8 (Unweighted overlap parameter)**:
`Γ_0 = max_{a ∈ A} |{i : ∃ h ∈ H_i, a ∈ ψ_i(h)}|`. -/
noncomputable def unweightedOverlap (C : ComponentizedClass P ι X) : ℕ :=
  Finset.univ.sup fun a : A => (coveringComponents C a).card

/-- Every resource's covering load sum is at most `prdLoadCongestion C L`. -/
theorem sum_coveringComponents_le (C : ComponentizedClass P ι X) (L : ι → ℕ) (a : A) :
    ∑ i ∈ coveringComponents C a, L i ≤ prdLoadCongestion C L :=
  Finset.le_sup (f := fun b : A => ∑ i ∈ coveringComponents C b, L i) (Finset.mem_univ a)

/-- If every component load satisfies `L i ≤ B`, then `Γ_D ≤ B * Γ_0`. -/
theorem prdLoadCongestion_le_mul_unweightedOverlap (C : ComponentizedClass P ι X)
    {L : ι → ℕ} {B : ℕ} (hB : ∀ i, L i ≤ B) :
    prdLoadCongestion C L ≤ B * unweightedOverlap C := by
  refine Finset.sup_le fun a _ => ?_
  calc ∑ i ∈ coveringComponents C a, L i
      ≤ ∑ _i ∈ coveringComponents C a, B := Finset.sum_le_sum fun i _ => hB i
    _ = (coveringComponents C a).card * B := by rw [Finset.sum_const, smul_eq_mul]
    _ = B * (coveringComponents C a).card := Nat.mul_comm _ _
    _ ≤ B * unweightedOverlap C :=
        Nat.mul_le_mul_left B
          (Finset.le_sup (f := fun b : A => (coveringComponents C b).card) (Finset.mem_univ a))

/-! ### PRD transfer theorem (Theorem 5.9, `thm:transfer`) and Uniform corollary (Corollary 5.10) -/

/-- Resource-by-resource double-counting bound for Theorem 5.9. -/
private theorem sum_load_mul_setCost_le {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (L : ι → ℕ)
    {h : (i : ι) → X i → Bool} (hh : ∀ i, h i ∈ compVersionSpace C reqs i) :
    ∑ i : ι, (L i : ℝ) * P.setCost (C.realize i (h i)) ≤
      (prdLoadCongestion C L : ℝ) * P.setCost (unionRealize C h) := by
  classical
  have h1 : ∀ i : ι, (L i : ℝ) * P.setCost (C.realize i (h i)) =
      ∑ a : A, if a ∈ C.realize i (h i) then (L i : ℝ) * P.cost a else 0 := by
    intro i
    rw [MonotoneBuyingProblem.setCost_eq_sum, Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter]
  have hexpand :
      ∑ i : ι, (L i : ℝ) * P.setCost (C.realize i (h i)) =
        ∑ a ∈ unionRealize C h,
          P.cost a * ∑ i ∈ Finset.univ.filter (fun i => a ∈ C.realize i (h i)), (L i : ℝ) := by
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 :
        ∑ a : A, ∑ i : ι, (if a ∈ C.realize i (h i) then (L i : ℝ) * P.cost a else 0) =
          ∑ a ∈ unionRealize C h,
            ∑ i : ι, (if a ∈ C.realize i (h i) then (L i : ℝ) * P.cost a else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : a ∉ C.realize i (h i) := fun hmem =>
        ha (mem_unionRealize.mpr ⟨i, hmem⟩)
      simp [hnot]
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hexpand, MonotoneBuyingProblem.setCost_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsub :
      Finset.univ.filter (fun i => a ∈ C.realize i (h i)) ⊆ coveringComponents C a := by
    intro i hi
    simp only [coveringComponents, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨h i, compVersionSpace_subset C reqs i (hh i), hi⟩
  have hinner :
      ∑ i ∈ Finset.univ.filter (fun i => a ∈ C.realize i (h i)), (L i : ℝ) ≤
        (prdLoadCongestion C L : ℝ) := by
    have hnat :
        ∑ i ∈ Finset.univ.filter (fun i => a ∈ C.realize i (h i)), L i ≤
          prdLoadCongestion C L :=
      (Finset.sum_le_sum_of_subset hsub).trans (sum_coveringComponents_le C L a)
    exact_mod_cast hnat
  calc P.cost a * ∑ i ∈ Finset.univ.filter (fun i => a ∈ C.realize i (h i)), (L i : ℝ)
      ≤ P.cost a * (prdLoadCongestion C L : ℝ) :=
        mul_le_mul_of_nonneg_left hinner (P.cost_pos a).le
    _ = (prdLoadCongestion C L : ℝ) * P.cost a := mul_comm _ _

/-- Real-valued form of **Theorem 5.9 (PRD transfer theorem, `thm:transfer`)**: for any terminal
selector `h_i ∈ V_i^T`, Bellman stage repair satisfies
`cost(finalBought) ≤ λ · Γ_D · cost(⋃_i ψ_i(h_i))`. -/
theorem prd_transfer_le_selector {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs)
    {α lam : ι → ℝ} (hscale : ∀ i, HasScaleDistortion tb i (α i) (lam i))
    {h : (i : ι) → X i → Bool} (hh : ∀ i, h i ∈ compVersionSpace C reqs i) :
    P.setCost (finalBought tb) ≤
      maxScaleDistortion lam * (prdLoadCongestion C (componentLoad tb) : ℝ) *
        P.setCost (unionRealize C h) := by
  classical
  -- Step 1: Bound `cost(finalBought)` by `λ * ∑_i L_i * α_i`.
  have hstep1 : P.setCost (finalBought tb) ≤
      maxScaleDistortion lam * ∑ i : ι, (componentLoad tb i : ℝ) * α i := by
    let actSet : Finset (Fin reqs.length) :=
      Finset.univ.filter fun t : Fin reqs.length => t.1 < reqs.length ∧ activatesAt tb t
    let fiber : ι → Finset (Fin reqs.length) := fun i =>
      Finset.univ.filter fun t : Fin reqs.length =>
        t.1 < reqs.length ∧ reqs[t].comp = i ∧ activatesAt tb t
    let stepCost : Fin reqs.length → ℝ := fun t => P.setCost (C.realize reqs[t].comp (tb.pick t))
    have hcost_le : P.setCost (finalBought tb) ≤ ∑ t ∈ actSet, stepCost t :=
      setCost_bellmanBought_le tb reqs.length
    have hfiber : ∑ t ∈ actSet, stepCost t = ∑ i : ι, ∑ t ∈ fiber i, stepCost t := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := actSet) (t := Finset.univ)
        (g := fun t : Fin reqs.length => reqs[t].comp) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [actSet, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hcomp_bound : ∀ i : ι,
        ∑ t ∈ fiber i, stepCost t ≤ maxScaleDistortion lam * ((componentLoad tb i : ℝ) * α i) := by
      intro i
      obtain ⟨hα, hlam1, hact_cost, _⟩ := hscale i
      have hlam_le : lam i ≤ maxScaleDistortion lam := le_maxScaleDistortion lam i
      have hcard_eq : (fiber i).card = activationCount tb i := by
        simp [fiber, activationCount, activationCountUpTo]
      have hload : (activationCount tb i : ℝ) ≤ (componentLoad tb i : ℝ) := by
        exact_mod_cast prd_load_bound tb i
      calc ∑ t ∈ fiber i, stepCost t
          ≤ ∑ _t ∈ fiber i, (lam i * α i) := by
            refine Finset.sum_le_sum fun t ht => ?_
            simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact hact_cost t ht.2.1 ht.2.2
        _ = (activationCount tb i : ℝ) * (lam i * α i) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
        _ ≤ (componentLoad tb i : ℝ) * (lam i * α i) := by
            have hprod_nonneg : 0 ≤ lam i * α i := mul_nonneg (le_trans zero_le_one hlam1) hα.le
            exact mul_le_mul_of_nonneg_right hload hprod_nonneg
        _ ≤ (componentLoad tb i : ℝ) * (maxScaleDistortion lam * α i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam_le hα.le) (Nat.cast_nonneg _)
        _ = maxScaleDistortion lam * ((componentLoad tb i : ℝ) * α i) := by ring
    have hsum_le : ∑ i : ι, ∑ t ∈ fiber i, stepCost t ≤
        ∑ i : ι, maxScaleDistortion lam * ((componentLoad tb i : ℝ) * α i) :=
      Finset.sum_le_sum fun i _ => hcomp_bound i
    rw [← Finset.mul_sum] at hsum_le
    exact (hcost_le.trans_eq hfiber).trans hsum_le
  -- Step 2: Replace `α_i` by `cost(ψ_i(h_i))` and apply the resource congestion bound.
  have hstep2 :
      ∑ i : ι, (componentLoad tb i : ℝ) * α i ≤
        (prdLoadCongestion C (componentLoad tb) : ℝ) * P.setCost (unionRealize C h) := by
    have hlower :
        ∑ i : ι, (componentLoad tb i : ℝ) * α i ≤
          ∑ i : ι, (componentLoad tb i : ℝ) * P.setCost (C.realize i (h i)) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((hscale i).2.2.2 (h i) (hh i)) (Nat.cast_nonneg _)
    exact hlower.trans (sum_load_mul_setCost_le (componentLoad tb) hh)
  -- Step 3: Combine Steps 1 and 2.
  have hlam_nonneg : 0 ≤ maxScaleDistortion lam :=
    le_trans zero_le_one (one_le_maxScaleDistortion lam)
  calc P.setCost (finalBought tb)
      ≤ maxScaleDistortion lam * ∑ i : ι, (componentLoad tb i : ℝ) * α i := hstep1
    _ ≤ maxScaleDistortion lam *
          ((prdLoadCongestion C (componentLoad tb) : ℝ) * P.setCost (unionRealize C h)) :=
        mul_le_mul_of_nonneg_left hstep2 hlam_nonneg
    _ = maxScaleDistortion lam * (prdLoadCongestion C (componentLoad tb) : ℝ) *
          P.setCost (unionRealize C h) := by ring

/-- **Theorem 5.9 (PRD transfer theorem, `thm:transfer`)**: Consider a valid execution of a
componentized actionable prediction class under Bellman stage repair (witnessed by `tb`, whose
existence is equivalent to Bellman-compatible service), with loads `L_i = 1 + PRD(H_i) + I_i`
(`componentLoad tb i`), scale distortion `(α_i, λ_i)` for every component `i`, and `uOPT_C < +∞`.
Then the actual bought-resource cost satisfies `cost ≤ λ · Γ_D · uOPT_C`. -/
theorem prd_transfer_theorem {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (tb : BellmanTieBreaker C reqs)
    {α lam : ι → ℝ} (hscale : ∀ i, HasScaleDistortion tb i (α i) (lam i))
    (huopt : terminalBenchmark C reqs < ⊤) :
    (P.setCost (finalBought tb) : EReal) ≤
      (maxScaleDistortion lam : EReal) * (prdLoadCongestion C (componentLoad tb) : EReal) *
        terminalBenchmark C reqs := by
  obtain ⟨h, hh, hEq⟩ := exists_terminalSelector_eq_terminalBenchmark huopt
  have hreal := prd_transfer_le_selector tb hscale hh
  rw [← hEq]
  have hcast :
      (maxScaleDistortion lam : EReal) * (prdLoadCongestion C (componentLoad tb) : EReal) *
          (P.setCost (unionRealize C h) : EReal) =
        ((maxScaleDistortion lam * (prdLoadCongestion C (componentLoad tb) : ℝ) *
          P.setCost (unionRealize C h) : ℝ) : EReal) := by
    simp [EReal.coe_mul]
  rw [hcast]
  exact EReal.coe_le_coe_iff.mpr hreal

/-! ### Exact service and Uniform corollary (Corollary 5.10, `cor:uniform`) -/

/-- **Exact service (Corollary 5.10)**: For every request step `t`, every feasible hypothesis in
the current updated version space `V_{ℓ_t}^{t+1}` serves request `r_t`. -/
def ExactService (C : ComponentizedClass P ι X)
    (reqs : List (ComponentRequest ι X R)) : Prop :=
  ∀ (t : Fin reqs.length) (h : X reqs[t].comp → Bool),
    h ∈ versionSpaceAt C reqs (t.1 + 1) reqs[t].comp →
      C.realize reqs[t].comp h ∈ P.serve reqs[t].req

/-- On a valid execution, exact service implies Bellman-compatible service. -/
theorem ExactService.bellmanCompatible {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (hvalid : ValidExecution C reqs)
    (hexact : ExactService C reqs) :
    BellmanCompatibleService C reqs := by
  intro t
  obtain ⟨h, hhV, hmin⟩ := exists_bellman_minimizer (hvalid t)
  exact ⟨h, mem_servingSet.mpr ⟨hhV, hexact t h hhV⟩, mem_bellmanMinimizers.mpr ⟨hhV, hmin⟩⟩

/-- Under exact service, every component incurs zero service failures (`I_i = 0`). -/
theorem serviceFailureCount_eq_zero_of_exactService {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (hexact : ExactService C reqs)
    (tb : BellmanTieBreaker C reqs) (i : ι) :
    serviceFailureCount tb i = 0 := by
  classical
  rw [serviceFailureCount, serviceFailureCountUpTo, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨h, _, hhV, hnotserv⟩ := ht.2.2
  exact hnotserv (mem_servingSet.mpr ⟨hhV, hexact t h hhV⟩)

/-- **Corollary 5.10 (Uniform corollary, `cor:uniform`)**: Under exact service and a uniform bound
`PRD(H_i) ≤ D` for every component `i`, every component satisfies `I_i = 0`, and Bellman stage
repair satisfies `cost ≤ λ · (1 + D) · Γ_0 · uOPT_C`. -/
theorem uniform_corollary {C : ComponentizedClass P ι X}
    {reqs : List (ComponentRequest ι X R)} (hexact : ExactService C reqs)
    (tb : BellmanTieBreaker C reqs) {D : ℕ} (hD : ∀ i, prd (C.conceptClass i) ≤ D)
    {α lam : ι → ℝ} (hscale : ∀ i, HasScaleDistortion tb i (α i) (lam i))
    (huopt : terminalBenchmark C reqs < ⊤) :
    (∀ i, serviceFailureCount tb i = 0) ∧
      (P.setCost (finalBought tb) : EReal) ≤
        (maxScaleDistortion lam : EReal) * ((1 + D : ℕ) : EReal) *
          (unweightedOverlap C : EReal) * terminalBenchmark C reqs := by
  have hI : ∀ i, serviceFailureCount tb i = 0 :=
    serviceFailureCount_eq_zero_of_exactService hexact tb
  refine ⟨hI, ?_⟩
  obtain ⟨h, hh, hEq⟩ := exists_terminalSelector_eq_terminalBenchmark huopt
  have hreal := prd_transfer_le_selector tb hscale hh
  have hL_le : ∀ i, componentLoad tb i ≤ 1 + D := fun i => by
    rw [componentLoad, hI i, Nat.add_zero]
    exact Nat.add_le_add_left (hD i) 1
  have hcong : prdLoadCongestion C (componentLoad tb) ≤ (1 + D) * unweightedOverlap C :=
    prdLoadCongestion_le_mul_unweightedOverlap C hL_le
  have hlam_nonneg : 0 ≤ maxScaleDistortion lam :=
    le_trans zero_le_one (one_le_maxScaleDistortion lam)
  have huopt_nonneg : 0 ≤ P.setCost (unionRealize C h) := P.setCost_nonneg _
  have hcong_r :
      (prdLoadCongestion C (componentLoad tb) : ℝ) ≤
        ((1 + D : ℕ) : ℝ) * (unweightedOverlap C : ℝ) := by
    exact_mod_cast hcong
  have hmul :
      maxScaleDistortion lam * (prdLoadCongestion C (componentLoad tb) : ℝ) *
          P.setCost (unionRealize C h) ≤
        maxScaleDistortion lam * ((1 + D : ℕ) : ℝ) * (unweightedOverlap C : ℝ) *
          P.setCost (unionRealize C h) := by
    have hstep :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcong_r hlam_nonneg) huopt_nonneg
    linarith
  have hreal' :
      P.setCost (finalBought tb) ≤
        maxScaleDistortion lam * ((1 + D : ℕ) : ℝ) * (unweightedOverlap C : ℝ) *
          P.setCost (unionRealize C h) :=
    hreal.trans hmul
  rw [← hEq]
  have hcast :
      (maxScaleDistortion lam : EReal) * ((1 + D : ℕ) : EReal) * (unweightedOverlap C : EReal) *
          (P.setCost (unionRealize C h) : EReal) =
        ((maxScaleDistortion lam * ((1 + D : ℕ) : ℝ) * (unweightedOverlap C : ℝ) *
          P.setCost (unionRealize C h) : ℝ) : EReal) := by
    simp [EReal.coe_mul]
  rw [hcast]
  exact EReal.coe_le_coe_iff.mpr hreal'

end ComponentSetup

/-! ### Non-degenerate joint-hypothesis non-vacuity witness -/

/-- Concrete non-degenerate two-component witness jointly inhabiting all hypotheses of Theorem 5.5
(`prd_load_bound`), Theorem 5.9 (`prd_transfer_theorem`), and Corollary 5.10 (`uniform_corollary`):
three resources with distinct non-unit costs `(2, 3, 5)`, two components sharing resource `0`
(`unweightedOverlap = 2`), nontrivial concept classes `C_1` (`PRD = 1`), exact service, scale
distortion `λ = 7 / 2 > 1`, and finite terminal benchmark `uOPT_C < ⊤`. -/
theorem component_transfer_nonvacuity_witness :
    ∃ (P : MonotoneBuyingProblem (Fin 3) (Fin 2))
      (C : ComponentizedClass P (Fin 2) (fun _ => Fin 1))
      (reqs : List (ComponentRequest (Fin 2) (fun _ => Fin 1) (Fin 2)))
      (tb : BellmanTieBreaker C reqs)
      (α lam : Fin 2 → ℝ),
      ValidExecution C reqs ∧
      ExactService C reqs ∧
      BellmanCompatibleService C reqs ∧
      (∀ i, prd (C.conceptClass i) = 1) ∧
      unweightedOverlap C = 2 ∧
      (∀ i, HasScaleDistortion tb i (α i) (lam i)) ∧
      1 < maxScaleDistortion lam ∧
      terminalBenchmark C reqs < ⊤ := by
  classical
  -- Resource costs: c(0) = 2, c(1) = 3, c(2) = 5. Every request is served by any set containing
  -- shared resource `0`.
  let P : MonotoneBuyingProblem (Fin 3) (Fin 2) :=
    { cost := fun a => match a with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5
      cost_pos := fun a => by fin_cases a <;> norm_num
      serve := fun _ => {S : Finset (Fin 3) | (0 : Fin 3) ∈ S}
      serve_upper := fun _ _ _ hST hS => hST hS }
  have hcost0 : P.setCost ({0} : Finset (Fin 3)) = 2 :=
    MonotoneBuyingProblem.setCost_singleton P 0
  have hcost01 : P.setCost ({0, 1} : Finset (Fin 3)) = 5 := by
    rw [MonotoneBuyingProblem.setCost_insert P (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      MonotoneBuyingProblem.setCost_singleton]
    norm_num [P]
  have hcost02 : P.setCost ({0, 2} : Finset (Fin 3)) = 7 := by
    rw [MonotoneBuyingProblem.setCost_insert P (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      MonotoneBuyingProblem.setCost_singleton]
    norm_num [P]
  -- Both components use `C_1` (`PRD = 1`). Component 0 realizes `{0}` (cost 2) or `{0, 1}`
  -- (cost 5); component 1 realizes `{0}` (cost 2) or `{0, 2}` (cost 7).
  let C : ComponentizedClass P (Fin 2) (fun _ => Fin 1) :=
    { conceptClass := fun _ => fullClass 1
      realize := fun i h =>
        if h 0 then (if i = 0 then {0, 1} else {0, 2}) else {0} }
  let r0 : ComponentRequest (Fin 2) (fun _ => Fin 1) (Fin 2) := ⟨0, 0, true, 0⟩
  let r1 : ComponentRequest (Fin 2) (fun _ => Fin 1) (Fin 2) := ⟨1, 0, false, 1⟩
  let reqs : List (ComponentRequest (Fin 2) (fun _ => Fin 1) (Fin 2)) := [r0, r1]
  have hV0_1 : compVersionSpace C [r0] 0 = restrict (fullClass 1) 0 true := by
    simpa [r0, C] using compVersionSpace_append_singleton_eq C [] r0 (i := 0) rfl
  have hV0_2 : compVersionSpace C reqs 0 = restrict (fullClass 1) 0 true := by
    have hstep : compVersionSpace C ([r0] ++ [r1]) 0 = compVersionSpace C [r0] 0 :=
      compVersionSpace_append_singleton_ne C [r0] r1 (by decide)
    exact hstep.trans hV0_1
  have hV1_1 : compVersionSpace C [r0] 1 = fullClass 1 := by
    simpa [r0, C] using compVersionSpace_append_singleton_ne C [] r0 (i := 1) (by decide)
  have hV1_2 : compVersionSpace C reqs 1 = restrict (fullClass 1) 0 false := by
    have hstep :
        compVersionSpace C ([r0] ++ [r1]) 1 =
          restrict (compVersionSpace C [r0] 1) 0 false :=
      compVersionSpace_append_singleton_eq C [r0] r1 (i := 1) rfl
    exact hstep.trans (by rw [hV1_1])
  have hvalid : ValidExecution C reqs := by
    intro t
    fin_cases t
    · refine ⟨fun _ => true, ?_⟩
      change (fun _ : Fin 1 => true) ∈ compVersionSpace C [r0] 0
      rw [hV0_1, mem_restrict]
      exact ⟨mem_fullClass _, rfl⟩
    · refine ⟨fun _ => false, ?_⟩
      change (fun _ : Fin 1 => false) ∈ compVersionSpace C reqs 1
      rw [hV1_2, mem_restrict]
      exact ⟨mem_fullClass _, rfl⟩
  have hexact : ExactService C reqs := by
    intro t h _
    change (0 : Fin 3) ∈ C.realize reqs[t].comp h
    dsimp only [C]
    split_ifs <;> simp
  have hcompat : BellmanCompatibleService C reqs := hexact.bellmanCompatible hvalid
  obtain ⟨tb⟩ := (nonempty_bellmanTieBreaker_iff C reqs).mpr hcompat
  let α : Fin 2 → ℝ := fun _ => 2
  let lam : Fin 2 → ℝ := fun i => if i = 0 then (5 : ℝ) / 2 else 7 / 2
  have hprd : ∀ i : Fin 2, prd (C.conceptClass i) = 1 := fun _ => prd_fullClass 1
  have hoverlap : unweightedOverlap C = 2 := by
    apply le_antisymm
    · refine Finset.sup_le fun a _ => ?_
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    · have hcov0 : coveringComponents C (0 : Fin 3) = Finset.univ := by
        ext i
        simp only [coveringComponents, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨fun _ => false, mem_fullClass _, ?_⟩
        simp [C]
      calc (2 : ℕ) = (coveringComponents C (0 : Fin 3)).card := by
            rw [hcov0, Finset.card_univ, Fintype.card_fin]
        _ ≤ unweightedOverlap C :=
            Finset.le_sup (f := fun a : Fin 3 => (coveringComponents C a).card) (Finset.mem_univ 0)
  have hscale : ∀ i : Fin 2, HasScaleDistortion tb i (α i) (lam i) := by
    intro i
    fin_cases i
    · refine ⟨by norm_num [α], by norm_num [lam], ?_, ?_⟩
      · intro t hcomp _
        rw [hcomp]
        change P.setCost (C.realize 0 (tb.pick t)) ≤ lam 0 * α 0
        dsimp only [C, α, lam]
        split_ifs <;> simp only [hcost0, hcost01, hcost02] <;> norm_num
      · intro h _
        change α 0 ≤ P.setCost (C.realize 0 h)
        dsimp only [C, α]
        split_ifs <;> simp only [hcost0, hcost01, hcost02] <;> norm_num
    · refine ⟨by norm_num [α], by norm_num [lam], ?_, ?_⟩
      · intro t hcomp _
        rw [hcomp]
        change P.setCost (C.realize 1 (tb.pick t)) ≤ lam 1 * α 1
        dsimp only [C, α, lam]
        split_ifs <;> simp only [hcost0, hcost01, hcost02] <;> norm_num
      · intro h _
        change α 1 ≤ P.setCost (C.realize 1 h)
        dsimp only [C, α]
        split_ifs <;> simp only [hcost0, hcost01, hcost02] <;> norm_num
  have hlam_gt : 1 < maxScaleDistortion lam := by
    have hle : lam 0 ≤ maxScaleDistortion lam := le_maxScaleDistortion lam 0
    have hgt : (1 : ℝ) < lam 0 := by norm_num [lam]
    linarith
  have huopt : terminalBenchmark C reqs < ⊤ := by
    rw [terminalBenchmark_lt_top_iff]
    intro i
    fin_cases i
    · refine ⟨fun _ => true, ?_⟩
      change (fun _ : Fin 1 => true) ∈ compVersionSpace C reqs 0
      rw [hV0_2, mem_restrict]
      exact ⟨mem_fullClass _, rfl⟩
    · refine ⟨fun _ => false, ?_⟩
      change (fun _ : Fin 1 => false) ∈ compVersionSpace C reqs 1
      rw [hV1_2, mem_restrict]
      exact ⟨mem_fullClass _, rfl⟩
  exact ⟨P, C, reqs, tb, α, lam, hvalid, hexact, hcompat, hprd, hoverlap, hscale, hlam_gt, huopt⟩

end Papers.arxiv_2607_22608
