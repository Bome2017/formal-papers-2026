module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Min-Sum Set Cover on
   Parallel Machines", arXiv:2604.11388, https://arxiv.org/abs/2604.11388. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11388.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: General Scheme of Approximating `PMSSC`

Formalizes Section 3 (`main.tex:179-213`) of Michał Szyfelbein, *Min-Sum Set Cover on Parallel
Machines* (`arXiv:2604.11388`): given an `α`-approximation oracle for Parallel Densest Subfamily
(`PDS`), the greedy `PMSSC` algorithm produces a feasible schedule of cost at most `4 / α` times
the optimal `PMSSC` cost.

## Main definitions

* `PDSApproxOracle`: an `α`-approximation algorithm/oracle for `PDS` on any residual subinstance
  `(R, avail)`.
* `GreedyStep`, `GreedyTrace`: the sequence of iterations `(F_i, R_i, X_i)` produced by the greedy
  `PMSSC` loop and its induced schedule `GreedyTrace.schedule`.

## Main results

* `pds_prefix_lt_coverage_le_half` and `pds_prefix_floor_coverage_le_half`: the inner prefix
  coverage lemma (`main.tex:200-202`), proved for both arbitrary positive real costs (strict prefix)
  and integer costs (`⌊h_i⌋`).
* `theorem_pmssc_approx`: **Theorem 3.1 (`theorem:PMSSC_approx`, `main.tex:185-187`)**: the greedy
  `PMSSC` algorithm using an `α`-approximation oracle for `PDS` is a `4 / α`-approximation
  algorithm for `PMSSC`.
-/

public section

namespace Papers.arxiv_2604_11388

open Finset

/-! ## PDS Approximation Oracle and Greedy PMSSC Trace -/

/-- An `α`-approximation oracle for Parallel Densest Subfamily (`PDS`) on a `PMSSCInstance`:
given any nonempty subset `R ⊆ inst.elems` and available subfamily `avail ⊆ inst.family` that
covers `R`, it returns a nonempty assignment `F` using sets from `avail` whose density on `R` is
at least `α` times the density of every nonempty assignment using sets from `avail`. -/
structure PDSApproxOracle {U S : Type*} [DecidableEq U] {m : ℕ}
    (inst : PMSSCInstance U S m) (α : ℝ) where
  /-- Approximation ratio `α > 0`. -/
  alpha_pos : 0 < α
  /-- Chosen assignment on residual uncovered set `R` and available sets `avail`. -/
  choose : (R : Finset U) → (avail : Finset S) →
    R ⊆ inst.elems → R.Nonempty → avail ⊆ inst.family →
    (∀ u ∈ R, ∃ s ∈ avail, u ∈ inst.sets s) → Assignment S m
  /-- The chosen assignment uses only available sets. -/
  choose_subset : ∀ R avail hR hRne havail hcov j,
    choose R avail hR hRne havail hcov j ⊆ avail
  /-- The chosen assignment is nonempty. -/
  choose_nonempty : ∀ R avail hR hRne havail hcov,
    (choose R avail hR hRne havail hcov).Nonempty
  /-- `α`-approximation guarantee against every nonempty assignment from `avail`. -/
  choose_approx : ∀ R avail hR hRne havail hcov (G : Assignment S m),
    (∀ j, G j ⊆ avail) → G.Nonempty →
    α * density inst.sets inst.cost G R ≤
      density inst.sets inst.cost (choose R avail hR hRne havail hcov) R

/-- A single recorded iteration of the greedy `PMSSC` while loop (`main.tex:192`). -/
structure GreedyStep (U S : Type*) (m : ℕ) where
  /-- Assignment `F_i` selected in iteration `i`. -/
  assign : Assignment S m
  /-- Uncovered elements `R_i` at the start of iteration `i`. -/
  rem : Finset U
  /-- Available (unscheduled) sets `avail_i` at the start of iteration `i`. -/
  avail : Finset S
  /-- Newly covered elements `X_i = cov(F_i, R_i)`. -/
  covered : Finset U

/-- The execution trace of the greedy `PMSSC` loop: a list of steps `steps` covering the universe
from `R_0 = inst.elems` down to `∅`. -/
structure GreedyTrace {U S : Type*} [DecidableEq U] [DecidableEq S] {m : ℕ}
    (inst : PMSSCInstance U S m) (α : ℝ) where
  /-- Ordered list of greedy iterations. -/
  steps : List (GreedyStep U S m)
  /-- If `steps` is empty, the universe is empty. -/
  empty_of_nil : steps = [] → inst.elems = ∅
  /-- First step starts with `R_0 = inst.elems` and `avail_0 = inst.family`. -/
  head_init : ∀ h : 0 < steps.length,
    (steps[0]'h).rem = inst.elems ∧ (steps[0]'h).avail = inst.family
  /-- Each step chooses valid nonempty `assign ⊆ avail`, covers `covered = cov(assign, rem) ≠ ∅`,
  and satisfies the `α`-approximation PDS guarantee over `avail`. -/
  step_valid : ∀ (i : Fin steps.length),
    let st := steps[i]
    st.rem ⊆ inst.elems ∧ st.rem.Nonempty ∧
    st.avail ⊆ inst.family ∧
    (∀ j, st.assign j ⊆ st.avail) ∧
    st.assign.Nonempty ∧
    st.covered = assignmentCoverage inst.sets st.assign st.rem ∧
    st.covered.Nonempty ∧
    (∀ s ∈ inst.family \ st.avail, Disjoint (inst.sets s) st.rem) ∧
    (∀ G : Assignment S m, (∀ j, G j ⊆ st.avail) → G.Nonempty →
      α * density inst.sets inst.cost G st.rem ≤
        density inst.sets inst.cost st.assign st.rem)
  /-- Successive iterations update `R_{i+1} = R_i \ X_i` and remove scheduled sets from `avail`. -/
  step_next : ∀ (i : ℕ) (hi : i + 1 < steps.length),
    let cur := steps[i]'(Nat.lt_of_succ_lt hi)
    let nxt := steps[i + 1]'hi
    nxt.rem = cur.rem \ cur.covered ∧
    nxt.avail = cur.avail \ (Finset.univ.biUnion cur.assign)
  /-- After the last iteration, no uncovered elements remain. -/
  last_done : ∀ h : 0 < steps.length,
    let last := steps[steps.length - 1]'(Nat.sub_lt h Nat.one_pos)
    last.rem \ last.covered = ∅

/-- Construct the schedule `π` from a `GreedyTrace` by concatenating `(F_i j).toList` on each
machine `j` in iteration order. -/
noncomputable def GreedyTrace.schedule {U S : Type*} [DecidableEq U] [DecidableEq S] {m : ℕ}
    {inst : PMSSCInstance U S m} {α : ℝ} (tr : GreedyTrace inst α) : Schedule S m :=
  fun j ↦ tr.steps.flatMap fun st ↦ (st.assign j).toList

/-! ## Construction and Feasibility of the Greedy PMSSC Trace -/

section GreedyConstruction

variable {U S : Type*} [DecidableEq U] {m : ℕ}

/-- Every nonempty coverable `R` admits a nonempty single-set assignment of positive density. -/
private theorem exists_pos_density_assignment {inst : PMSSCInstance U S m} (hm : 0 < m)
    {R : Finset U} {avail : Finset S} (hRne : R.Nonempty) (havail : avail ⊆ inst.family)
    (hcov : ∀ u ∈ R, ∃ s ∈ avail, u ∈ inst.sets s) :
    ∃ G : Assignment S m, (∀ j, G j ⊆ avail) ∧ G.Nonempty ∧
      0 < density inst.sets inst.cost G R := by
  classical
  obtain ⟨u, huR⟩ := hRne
  obtain ⟨s, hsavail, hus⟩ := hcov u huR
  let j₀ : Fin m := ⟨0, hm⟩
  let G : Assignment S m := fun j ↦ if j = j₀ then {s} else ∅
  have hGne : G.Nonempty := assignment_nonempty_iff.mpr ⟨j₀, ⟨s, by simp [G]⟩⟩
  have hGsub : ∀ j, G j ⊆ avail := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simpa [G] using hsavail
    · simp [G, hj]
  refine ⟨G, hGsub, hGne, ?_⟩
  rw [density_eq_div]
  have hcov_pos : 0 < (assignmentCoverage inst.sets G R).card :=
    Finset.card_pos.mpr ⟨u, mem_assignmentCoverage.mpr ⟨⟨j₀, s, by simp [G], hus⟩, huR⟩⟩
  have hcost_pos : 0 < assignmentCost inst.cost G :=
    assignmentCost_pos (fun j s' hs' ↦ inst.cost_pos s' (havail (hGsub j hs')) j) hGne
  exact div_pos (Nat.cast_pos.mpr hcov_pos) hcost_pos

variable [DecidableEq S]

/-- Recursive builder for the greedy `PMSSC` loop, terminating by `R.card`. -/
private noncomputable def buildGreedySteps (inst : PMSSCInstance U S m) (hm : 0 < m)
    {α : ℝ} (oracle : PDSApproxOracle inst α)
    (R : Finset U) (avail : Finset S)
    (hR : R ⊆ inst.elems) (havail : avail ⊆ inst.family)
    (hdisj : ∀ s ∈ inst.family \ avail, Disjoint (inst.sets s) R)
    (hcov : ∀ u ∈ R, ∃ s ∈ avail, u ∈ inst.sets s) :
    List (GreedyStep U S m) :=
  if hRne : R.Nonempty then
    let F := oracle.choose R avail hR hRne havail hcov
    let X := assignmentCoverage inst.sets F R
    let R' := R \ X
    let avail' := avail \ (Finset.univ.biUnion F)
    have hXne : X.Nonempty := by
      obtain ⟨G, hGsub, hGne, hGpos⟩ := exists_pos_density_assignment hm hRne havail hcov
      have happrox := oracle.choose_approx R avail hR hRne havail hcov G hGsub hGne
      have hFpos : 0 < density inst.sets inst.cost F R :=
        lt_of_lt_of_le (mul_pos oracle.alpha_pos hGpos) happrox
      have hcard_pos : 0 < X.card := by
        by_contra h0
        have hX0 : X.card = 0 := Nat.eq_zero_of_not_pos h0
        have : density inst.sets inst.cost F R = 0 := by rw [density_eq_div]; simp [X, hX0]
        linarith
      exact Finset.card_pos.mp hcard_pos
    have hR'_lt : R'.card < R.card := by
      have hXsub : X ⊆ R := assignmentCoverage_subset inst.sets F R
      obtain ⟨x, hx⟩ := hXne
      exact Finset.card_lt_card (Finset.sdiff_ssubset hXsub ⟨x, hx⟩)
    have hR' : R' ⊆ inst.elems := Finset.sdiff_subset.trans hR
    have havail' : avail' ⊆ inst.family := Finset.sdiff_subset.trans havail
    have hdisj' : ∀ s ∈ inst.family \ avail', Disjoint (inst.sets s) R' := by
      intro s hs
      rw [Finset.mem_sdiff] at hs
      rw [Finset.disjoint_left]
      intro u hus huR'
      rw [Finset.mem_sdiff] at huR'
      by_cases hsavail : s ∈ avail
      · have hsF : s ∈ Finset.univ.biUnion F := by
          by_contra hnot
          exact hs.2 (Finset.mem_sdiff.mpr ⟨hsavail, hnot⟩)
        rw [Finset.mem_biUnion] at hsF
        obtain ⟨j, -, hsFj⟩ := hsF
        exact huR'.2 (mem_assignmentCoverage.mpr ⟨⟨j, s, hsFj, hus⟩, huR'.1⟩)
      · exact Finset.disjoint_left.mp
          (hdisj s (Finset.mem_sdiff.mpr ⟨hs.1, hsavail⟩)) hus huR'.1
    have hcov' : ∀ u ∈ R', ∃ s ∈ avail', u ∈ inst.sets s := by
      intro u huR'
      obtain ⟨s, hsavail, hus⟩ := hcov u (Finset.mem_sdiff.mp huR').1
      refine ⟨s, Finset.mem_sdiff.mpr ⟨hsavail, ?_⟩, hus⟩
      intro hsF
      rw [Finset.mem_biUnion] at hsF
      obtain ⟨j, -, hsFj⟩ := hsF
      exact (Finset.mem_sdiff.mp huR').2
        (mem_assignmentCoverage.mpr ⟨⟨j, s, hsFj, hus⟩, (Finset.mem_sdiff.mp huR').1⟩)
    ⟨F, R, avail, X⟩ :: buildGreedySteps inst hm oracle R' avail' hR' havail' hdisj' hcov'
  else []
termination_by R.card

/-- Helper invariant theorem for `buildGreedySteps`. -/
private theorem buildGreedySteps_spec (inst : PMSSCInstance U S m) (hm : 0 < m)
    {α : ℝ} (oracle : PDSApproxOracle inst α)
    (R : Finset U) (avail : Finset S)
    (hR : R ⊆ inst.elems) (havail : avail ⊆ inst.family)
    (hdisj : ∀ s ∈ inst.family \ avail, Disjoint (inst.sets s) R)
    (hcov : ∀ u ∈ R, ∃ s ∈ avail, u ∈ inst.sets s) :
    let steps := buildGreedySteps inst hm oracle R avail hR havail hdisj hcov
    (steps = [] → R = ∅) ∧
    (∀ h : 0 < steps.length, (steps[0]'h).rem = R ∧ (steps[0]'h).avail = avail) ∧
    (∀ i : Fin steps.length,
      let st := steps[i]
      st.rem ⊆ inst.elems ∧ st.rem.Nonempty ∧
      st.avail ⊆ inst.family ∧
      (∀ j, st.assign j ⊆ st.avail) ∧
      st.assign.Nonempty ∧
      st.covered = assignmentCoverage inst.sets st.assign st.rem ∧
      st.covered.Nonempty ∧
      (∀ s ∈ inst.family \ st.avail, Disjoint (inst.sets s) st.rem) ∧
      (∀ G : Assignment S m, (∀ j, G j ⊆ st.avail) → G.Nonempty →
        α * density inst.sets inst.cost G st.rem ≤
          density inst.sets inst.cost st.assign st.rem)) ∧
    (∀ (i : ℕ) (hi : i + 1 < steps.length),
      let cur := steps[i]'(Nat.lt_of_succ_lt hi)
      let nxt := steps[i + 1]'hi
      nxt.rem = cur.rem \ cur.covered ∧
      nxt.avail = cur.avail \ (Finset.univ.biUnion cur.assign)) ∧
    (∀ h : 0 < steps.length,
      let last := steps[steps.length - 1]'(Nat.sub_lt h Nat.one_pos)
      last.rem \ last.covered = ∅) := by
  induction hn : R.card using Nat.strong_induction_on generalizing R avail with
  | ind k ih =>
    suffices hspec : ∀ steps : List (GreedyStep U S m),
        steps = buildGreedySteps inst hm oracle R avail hR havail hdisj hcov →
        (steps = [] → R = ∅) ∧
        (∀ h : 0 < steps.length, (steps[0]'h).rem = R ∧ (steps[0]'h).avail = avail) ∧
        (∀ i : Fin steps.length,
          let st := steps[i]
          st.rem ⊆ inst.elems ∧ st.rem.Nonempty ∧
          st.avail ⊆ inst.family ∧
          (∀ j, st.assign j ⊆ st.avail) ∧
          st.assign.Nonempty ∧
          st.covered = assignmentCoverage inst.sets st.assign st.rem ∧
          st.covered.Nonempty ∧
          (∀ s ∈ inst.family \ st.avail, Disjoint (inst.sets s) st.rem) ∧
          (∀ G : Assignment S m, (∀ j, G j ⊆ st.avail) → G.Nonempty →
            α * density inst.sets inst.cost G st.rem ≤
              density inst.sets inst.cost st.assign st.rem)) ∧
        (∀ (i : ℕ) (hi : i + 1 < steps.length),
          let cur := steps[i]'(Nat.lt_of_succ_lt hi)
          let nxt := steps[i + 1]'hi
          nxt.rem = cur.rem \ cur.covered ∧
          nxt.avail = cur.avail \ (Finset.univ.biUnion cur.assign)) ∧
        (∀ h : 0 < steps.length,
          let last := steps[steps.length - 1]'(Nat.sub_lt h Nat.one_pos)
          last.rem \ last.covered = ∅) from hspec _ rfl
    intro steps hsteps
    rw [buildGreedySteps] at hsteps
    split_ifs at hsteps with hRne
    · set F := oracle.choose R avail hR hRne havail hcov
      set X := assignmentCoverage inst.sets F R
      set R' := R \ X
      set avail' := avail \ (Finset.univ.biUnion F)
      have hXne : X.Nonempty := by
        obtain ⟨G, hGsub, hGne, hGpos⟩ := exists_pos_density_assignment hm hRne havail hcov
        have happrox := oracle.choose_approx R avail hR hRne havail hcov G hGsub hGne
        have hFpos : 0 < density inst.sets inst.cost F R :=
          lt_of_lt_of_le (mul_pos oracle.alpha_pos hGpos) happrox
        refine Finset.card_pos.mp ?_
        by_contra h0
        have hX0 : X.card = 0 := Nat.eq_zero_of_not_pos h0
        have : density inst.sets inst.cost F R = 0 := by rw [density_eq_div]; simp [X, hX0]
        linarith
      have hR'_lt : R'.card < k := by
        rw [← hn]
        obtain ⟨x, hx⟩ := hXne
        exact Finset.card_lt_card
          (Finset.sdiff_ssubset (assignmentCoverage_subset inst.sets F R) ⟨x, hx⟩)
      have hR' : R' ⊆ inst.elems := Finset.sdiff_subset.trans hR
      have havail' : avail' ⊆ inst.family := Finset.sdiff_subset.trans havail
      have hdisj' : ∀ s ∈ inst.family \ avail', Disjoint (inst.sets s) R' := by
        intro s hs
        rw [Finset.mem_sdiff] at hs
        rw [Finset.disjoint_left]
        intro u hus huR'
        rw [Finset.mem_sdiff] at huR'
        by_cases hsavail : s ∈ avail
        · have hsF : s ∈ Finset.univ.biUnion F := by
            by_contra hnot
            exact hs.2 (Finset.mem_sdiff.mpr ⟨hsavail, hnot⟩)
          rw [Finset.mem_biUnion] at hsF
          obtain ⟨j, -, hsFj⟩ := hsF
          exact huR'.2 (mem_assignmentCoverage.mpr ⟨⟨j, s, hsFj, hus⟩, huR'.1⟩)
        · exact Finset.disjoint_left.mp
            (hdisj s (Finset.mem_sdiff.mpr ⟨hs.1, hsavail⟩)) hus huR'.1
      have hcov' : ∀ u ∈ R', ∃ s ∈ avail', u ∈ inst.sets s := by
        intro u huR'
        obtain ⟨s, hsavail, hus⟩ := hcov u (Finset.mem_sdiff.mp huR').1
        refine ⟨s, Finset.mem_sdiff.mpr ⟨hsavail, ?_⟩, hus⟩
        intro hsF
        rw [Finset.mem_biUnion] at hsF
        obtain ⟨j, -, hsFj⟩ := hsF
        exact (Finset.mem_sdiff.mp huR').2
          (mem_assignmentCoverage.mpr ⟨⟨j, s, hsFj, hus⟩, (Finset.mem_sdiff.mp huR').1⟩)
      obtain ⟨htail_nil, htail_head, htail_valid, htail_next, htail_last⟩ :=
        ih R'.card hR'_lt R' avail' hR' havail' hdisj' hcov' rfl
      set tail := buildGreedySteps inst hm oracle R' avail' hR' havail' hdisj' hcov'
      subst hsteps
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rfl, rfl⟩
      · intro ⟨i, hi⟩
        cases i with
        | zero =>
          exact ⟨hR, hRne, havail,
            oracle.choose_subset R avail hR hRne havail hcov,
            oracle.choose_nonempty R avail hR hRne havail hcov,
            rfl, hXne, hdisj,
            oracle.choose_approx R avail hR hRne havail hcov⟩
        | succ i' =>
          exact htail_valid ⟨i', Nat.lt_of_succ_lt_succ hi⟩
      · intro i hi
        cases i with
        | zero =>
          have hpos : 0 < tail.length := Nat.lt_of_succ_lt_succ hi
          exact htail_head hpos
        | succ i' =>
          exact htail_next i' (Nat.lt_of_succ_lt_succ hi)
      · intro _
        have hstep_last : ∀ (hd0 : GreedyStep U S m) (t : List (GreedyStep U S m)),
            (t = [] → hd0.rem \ hd0.covered = ∅) →
            (∀ ht : 0 < t.length,
              (t[t.length - 1]'(Nat.sub_lt ht Nat.one_pos)).rem \
                (t[t.length - 1]'(Nat.sub_lt ht Nat.one_pos)).covered = ∅) →
            ((hd0 :: t)[(hd0 :: t).length - 1]'(Nat.sub_lt (by simp) Nat.one_pos)).rem \
              ((hd0 :: t)[(hd0 :: t).length - 1]'(Nat.sub_lt (by simp) Nat.one_pos)).covered =
                ∅ := by
          intro hd0 t hnil hcons
          cases t with
          | nil => exact hnil rfl
          | cons a tl => exact hcons (by simp)
        exact hstep_last _ _ htail_nil htail_last
    · have hRemp : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
      subst hsteps
      refine ⟨fun _ ↦ hRemp, by simp, fun i ↦ (Nat.not_lt_zero i.1 i.2).elim,
        fun i hi ↦ (Nat.not_lt_zero _ hi).elim, fun h ↦ (Nat.not_lt_zero 0 h).elim⟩

/-- Execute the greedy `PMSSC` algorithm using an `α`-approximation PDS oracle on a coverable
instance (`∀ u ∈ inst.elems, ∃ s ∈ inst.family, u ∈ inst.sets s`). -/
noncomputable def runGreedyPMSSC (inst : PMSSCInstance U S m) (hm : 0 < m)
    {α : ℝ} (oracle : PDSApproxOracle inst α)
    (hcov : ∀ u ∈ inst.elems, ∃ s ∈ inst.family, u ∈ inst.sets s) : GreedyTrace inst α :=
  let hspec := buildGreedySteps_spec inst hm oracle inst.elems inst.family
    (Finset.Subset.refl _) (Finset.Subset.refl _) (by simp) hcov
  { steps := buildGreedySteps inst hm oracle inst.elems inst.family
      (Finset.Subset.refl _) (Finset.Subset.refl _) (by simp) hcov
    empty_of_nil := hspec.1
    head_init := hspec.2.1
    step_valid := hspec.2.2.1
    step_next := hspec.2.2.2.1
    last_done := hspec.2.2.2.2 }

end GreedyConstruction

/-! ## Cost Upper Bound of the Greedy Schedule (`main.tex:192-194`) -/

section GreedyCostBound

variable {U S : Type*} [DecidableEq U] [DecidableEq S] {m : ℕ}

/-- Every element in `inst.elems` is covered in a unique iteration `i` of a `GreedyTrace`. -/
private theorem greedyTrace_rem_eq_biUnion_covered {inst : PMSSCInstance U S m} {α : ℝ}
    (tr : GreedyTrace inst α) (i : Fin tr.steps.length) :
    tr.steps[i].rem =
      (Finset.univ.filter fun p : Fin tr.steps.length ↦ i.val ≤ p.val).biUnion
        fun p ↦ tr.steps[p].covered := by
  have haux : ∀ d (i : Fin tr.steps.length), tr.steps.length - 1 - i.val = d →
      tr.steps[i].rem =
        (Finset.univ.filter fun p : Fin tr.steps.length ↦ i.val ≤ p.val).biUnion
          fun p ↦ tr.steps[p].covered := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hilast : i.val = tr.steps.length - 1 := by omega
      have hpos : 0 < tr.steps.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      have hdone := tr.last_done hpos
      have hsub : tr.steps[i].covered ⊆ tr.steps[i].rem := by
        rw [(tr.step_valid i).2.2.2.2.2.1]
        exact assignmentCoverage_subset _ _ _
      have hstep_eq :
          tr.steps[i] = tr.steps[tr.steps.length - 1]'(Nat.sub_lt hpos Nat.one_pos) := by
        simp only [Fin.getElem_fin, hilast]
      have hsdiff : tr.steps[i].rem \ tr.steps[i].covered = ∅ := by
        rw [hstep_eq]; exact hdone
      have heq_rem : tr.steps[i].rem = tr.steps[i].covered :=
        Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff) hsub
      have hfilt : (Finset.univ.filter fun p : Fin tr.steps.length ↦ i.val ≤ p.val) = {i} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.singleton_biUnion, heq_rem]
    | succ d ih =>
      intro i hi
      have hi1 : i.val + 1 < tr.steps.length := by omega
      let i' : Fin tr.steps.length := ⟨i.val + 1, hi1⟩
      have hih := ih i' (by simp [i']; omega)
      have hnext := (tr.step_next i.val hi1).1
      have hsub : tr.steps[i].covered ⊆ tr.steps[i].rem := by
        rw [(tr.step_valid i).2.2.2.2.2.1]
        exact assignmentCoverage_subset _ _ _
      have hfilt : (Finset.univ.filter fun p : Fin tr.steps.length ↦ i.val ≤ p.val) =
          insert i (Finset.univ.filter fun p : Fin tr.steps.length ↦ i'.val ≤ p.val) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i']
        omega
      rw [hfilt, Finset.biUnion_insert, ← hih]
      have hnext' : tr.steps[i'].rem = tr.steps[i].rem \ tr.steps[i].covered := by
        simpa only [Fin.getElem_fin, i'] using hnext
      rw [hnext', Finset.union_sdiff_of_subset hsub]
  exact haux (tr.steps.length - 1 - i.val) i rfl

/-- Newly covered sets `X_i` in distinct iterations are pairwise disjoint. -/
private theorem greedyTrace_covered_disjoint {inst : PMSSCInstance U S m} {α : ℝ}
    (tr : GreedyTrace inst α) {i p : Fin tr.steps.length} (hip : i ≠ p) :
    Disjoint tr.steps[i].covered tr.steps[p].covered := by
  suffices hlt : ∀ a b : Fin tr.steps.length, a.val < b.val →
      Disjoint tr.steps[a].covered tr.steps[b].covered by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hip) with h | h
    · exact hlt i p h
    · exact (hlt p i h).symm
  intro a b hab
  have ha1 : a.val + 1 < tr.steps.length := Nat.lt_of_le_of_lt hab b.2
  let a1 : Fin tr.steps.length := ⟨a.val + 1, ha1⟩
  have hb_sub : tr.steps[b].covered ⊆ tr.steps[a1].rem := by
    have h1 := greedyTrace_rem_eq_biUnion_covered tr a1
    rw [h1]
    refine Finset.subset_biUnion_of_mem (fun p : Fin tr.steps.length ↦ tr.steps[p].covered) ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, a1]
    exact hab
  have hnext : tr.steps[a1].rem = tr.steps[a].rem \ tr.steps[a].covered := by
    simpa only [Fin.getElem_fin, a1] using (tr.step_next a.val ha1).1
  rw [hnext] at hb_sub
  exact Finset.disjoint_of_subset_right hb_sub Finset.disjoint_sdiff

/-- The schedule produced by `GreedyTrace` is feasible for `inst`. -/
theorem GreedyTrace.isFeasibleSchedule {inst : PMSSCInstance U S m} {α : ℝ}
    (tr : GreedyTrace inst α) :
    IsFeasibleSchedule inst tr.schedule := by
  rw [isFeasibleSchedule_iff, isValidSchedule_iff]
  refine ⟨?_, ?_⟩
  · intro j s hs
    simp only [GreedyTrace.schedule, List.mem_flatMap, Finset.mem_toList] at hs
    obtain ⟨st, hst, hsj⟩ := hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hst
    exact (tr.step_valid ⟨i, hi⟩).2.2.1 ((tr.step_valid ⟨i, hi⟩).2.2.2.1 j hsj)
  · refine Finset.Subset.antisymm (fun u hu ↦ (mem_scheduleCoverage.mp hu).2) fun u hu ↦ ?_
    rw [mem_scheduleCoverage]
    refine ⟨?_, hu⟩
    by_cases hlen : 0 < tr.steps.length
    · let i0 : Fin tr.steps.length := ⟨0, hlen⟩
      have h0 : tr.steps[i0].rem = inst.elems := by
        simpa only [Fin.getElem_fin, i0] using (tr.head_init hlen).1
      have hrem0 := greedyTrace_rem_eq_biUnion_covered tr i0
      rw [h0] at hrem0
      rw [hrem0, Finset.mem_biUnion] at hu
      obtain ⟨p, -, hup⟩ := hu
      rw [(tr.step_valid p).2.2.2.2.2.1, mem_assignmentCoverage] at hup
      obtain ⟨⟨j, s, hsFp, hus⟩, -⟩ := hup
      refine ⟨j, s, ?_, hus⟩
      simp only [GreedyTrace.schedule, List.mem_flatMap, Finset.mem_toList]
      exact ⟨tr.steps[p], List.getElem_mem p.2, hsFp⟩
    · have hnil : tr.steps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hlen)
      rw [tr.empty_of_nil hnil] at hu
      exact (Finset.notMem_empty u hu).elim

/-- Upper bound on the cost of the greedy schedule (`main.tex:192-194`):
`scheduleCost inst tr.schedule ≤ ∑ i, |R_i| * |F_i|`. -/
theorem GreedyTrace.scheduleCost_le_sum_rem_mul_cost {inst : PMSSCInstance U S m} {α : ℝ}
    (tr : GreedyTrace inst α) :
    scheduleCost inst tr.schedule ≤
      ∑ i : Fin tr.steps.length,
        (tr.steps[i].rem.card : ℝ) * assignmentCost inst.cost tr.steps[i].assign := by
  by_cases hlen : 0 < tr.steps.length
  · have hpart :
        inst.elems = Finset.univ.biUnion fun p : Fin tr.steps.length ↦ tr.steps[p].covered := by
      let i0 : Fin tr.steps.length := ⟨0, hlen⟩
      have h0 : tr.steps[i0].rem = inst.elems := by
        simpa only [Fin.getElem_fin, i0] using (tr.head_init hlen).1
      have hrem0 := greedyTrace_rem_eq_biUnion_covered tr i0
      rw [h0] at hrem0
      rw [hrem0]
      congr 1
      ext p
      simp [i0]
    let ell : Fin tr.steps.length → ℝ := fun p ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin tr.steps.length ↦ i.val ≤ p.val),
        assignmentCost inst.cost tr.steps[i].assign
    have hct_le : ∀ (p : Fin tr.steps.length) (u : U), u ∈ tr.steps[p].covered →
        coveringTime inst.sets inst.cost tr.schedule u ≤ ell p := by
      intro p u hup
      rw [(tr.step_valid p).2.2.2.2.2.1, mem_assignmentCoverage] at hup
      obtain ⟨⟨j, s, hsFp, hus⟩, -⟩ := hup
      let pref : List S := (tr.steps.take (p.val + 1)).flatMap fun st ↦ (st.assign j).toList
      let suff : List S := (tr.steps.drop (p.val + 1)).flatMap fun st ↦ (st.assign j).toList
      have hsplit : tr.schedule j = pref ++ suff := by
        unfold GreedyTrace.schedule
        rw [← List.flatMap_append, List.take_append_drop]
      have hs_pref : s ∈ pref := by
        simp only [pref, List.mem_flatMap, Finset.mem_toList]
        refine ⟨tr.steps[p], ?_, hsFp⟩
        rw [List.mem_iff_getElem]
        refine ⟨p.val, by rw [List.length_take]; omega, ?_⟩
        simp
      obtain ⟨pos, hpos_pref, hget_pref⟩ := List.mem_iff_getElem.mp hs_pref
      have hpos_sched : pos < (tr.schedule j).length := by
        rw [hsplit, List.length_append]; omega
      have hget_sched : (tr.schedule j)[pos]'hpos_sched = s := by
        rw [List.getElem_eq_iff] at hget_pref ⊢
        rw [hsplit, List.getElem?_append_left hpos_pref]
        exact hget_pref
      have hct := coveringTime_le_prefixCost (sets := inst.sets) (cost := inst.cost)
        (σ := tr.schedule) hpos_sched (hget_sched ▸ hus)
      have hpref_sum : prefixCost inst.cost tr.schedule j pos ≤
          (pref.map fun s' ↦ inst.cost s' j).sum := by
        rw [prefixCost_eq_sum]
        have htake_eq : (tr.schedule j).take (pos + 1) = pref.take (pos + 1) := by
          rw [hsplit, List.take_append_of_le_length (by omega)]
        rw [htake_eq]
        conv_rhs => rw [← List.take_append_drop (pos + 1) pref]
        rw [List.map_append, List.sum_append]
        have hdrop : 0 ≤ ((pref.drop (pos + 1)).map fun s' ↦ inst.cost s' j).sum :=
          List.sum_nonneg fun r hr ↦ by
            rcases List.mem_map.mp hr with ⟨s', hs', rfl⟩
            have hs'_mem : s' ∈ pref := List.mem_of_mem_drop hs'
            simp only [pref, List.mem_flatMap, Finset.mem_toList] at hs'_mem
            obtain ⟨st, hst, hs'j⟩ := hs'_mem
            have hst' : st ∈ tr.steps := List.mem_of_mem_take hst
            obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hst'
            exact (inst.cost_pos s' ((tr.step_valid ⟨q, hq⟩).2.2.1
              ((tr.step_valid ⟨q, hq⟩).2.2.2.1 j hs'j)) j).le
        linarith
      have hpref_le_ell : (pref.map fun s' ↦ inst.cost s' j).sum ≤ ell p := by
        have hflat : (pref.map fun s' ↦ inst.cost s' j).sum =
            ((tr.steps.take (p.val + 1)).map fun st ↦
              machineCost inst.cost st.assign j).sum := by
          have haux : ∀ l : List (GreedyStep U S m),
              ((l.flatMap fun st ↦ (st.assign j).toList).map fun s' ↦ inst.cost s' j).sum =
              (l.map fun st ↦ machineCost inst.cost st.assign j).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a tl ih =>
              rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, ih, machineCost_eq_sum]
              congr 1
              rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe,
                Multiset.sum_coe]
          exact haux (tr.steps.take (p.val + 1))
        rw [hflat]
        have hlist_fin : ((tr.steps.take (p.val + 1)).map fun st ↦
            machineCost inst.cost st.assign j).sum =
            ∑ i ∈ Finset.univ.filter (fun i : Fin tr.steps.length ↦ i.val ≤ p.val),
              machineCost inst.cost tr.steps[i].assign j := by
          have hgeneral : ∀ (k : ℕ) (hk : k ≤ tr.steps.length),
              ((tr.steps.take k).map fun st ↦ machineCost inst.cost st.assign j).sum =
              ∑ i ∈ Finset.univ.filter (fun i : Fin tr.steps.length ↦ i.val < k),
                machineCost inst.cost tr.steps[i].assign j := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              have hkl : k < tr.steps.length := Nat.lt_of_succ_le hk
              rw [List.take_succ_eq_append_getElem hkl, List.map_append, List.map_singleton,
                List.sum_append, List.sum_singleton, ih (Nat.le_of_succ_le hk)]
              have hfilt : (Finset.univ.filter fun i : Fin tr.steps.length ↦ i.val < k + 1) =
                  insert ⟨k, hkl⟩
                    (Finset.univ.filter fun i : Fin tr.steps.length ↦ i.val < k) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]
                omega
              have hnotmem : (⟨k, hkl⟩ : Fin tr.steps.length) ∉
                  Finset.univ.filter (fun i : Fin tr.steps.length ↦ i.val < k) := by simp
              rw [hfilt, Finset.sum_insert hnotmem, add_comm]
              rfl
          rw [hgeneral (p.val + 1) p.2]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hlist_fin]
        exact Finset.sum_le_sum fun i _ ↦ machineCost_le_assignmentCost inst.cost _ j
      exact hct.trans (hpref_sum.trans hpref_le_ell)
    rw [scheduleCost_eq_sum, hpart,
      Finset.sum_biUnion (fun a _ b _ hab ↦ greedyTrace_covered_disjoint tr hab)]
    calc ∑ p : Fin tr.steps.length,
            ∑ u ∈ tr.steps[p].covered, coveringTime inst.sets inst.cost tr.schedule u
        ≤ ∑ p : Fin tr.steps.length, ∑ _u ∈ tr.steps[p].covered, ell p :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun u hu ↦ hct_le p u hu
      _ = ∑ p : Fin tr.steps.length, (tr.steps[p].covered.card : ℝ) * ell p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin tr.steps.length,
            (∑ p ∈ Finset.univ.filter (fun p : Fin tr.steps.length ↦ i.val ≤ p.val),
              (tr.steps[p].covered.card : ℝ)) * assignmentCost inst.cost tr.steps[i].assign := by
          simp only [ell, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ i : Fin tr.steps.length,
            (tr.steps[i].rem.card : ℝ) * assignmentCost inst.cost tr.steps[i].assign := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [greedyTrace_rem_eq_biUnion_covered tr i,
            Finset.card_biUnion (fun a _ b _ hab ↦ greedyTrace_covered_disjoint tr hab),
            Nat.cast_sum]
  · have hnil : tr.steps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hlen)
    rw [scheduleCost_eq_sum, tr.empty_of_nil hnil]
    simp [hnil]

end GreedyCostBound

/-! ## Inner Prefix Coverage Lemma (`main.tex:200-202`) -/

section PrefixLemma

variable {U S : Type*} [DecidableEq U] [DecidableEq S] {m : ℕ}

/-- The height parameter `h_i = (α / 2) * (|F_i| * |R_i| / |X_i|)` (`main.tex:199`). -/
noncomputable def stepHeight {inst : PMSSCInstance U S m} {α : ℝ}
    (tr : GreedyTrace inst α) (i : Fin tr.steps.length) : ℝ :=
  (α / 2) * (assignmentCost inst.cost tr.steps[i].assign *
    (tr.steps[i].rem.card : ℝ) / (tr.steps[i].covered.card : ℝ))

omit [DecidableEq U] in
/-- On any machine `j`, the sets in `σ j` whose finish time is `≤ t` have total cost `≤ t`. -/
private theorem machineCost_schedulePrefixLe_le {inst : PMSSCInstance U S m}
    {σ : Schedule S m} (hσ : IsValidSchedule inst σ) {t : ℝ} (ht : 0 ≤ t) (j : Fin m) :
    machineCost inst.cost (schedulePrefixLe inst.cost σ t) j ≤ t := by
  rw [machineCost_eq_sum]
  set Spos := (Finset.range (σ j).length).filter fun pos ↦ prefixCost inst.cost σ j pos ≤ t
  by_cases hne : Spos.Nonempty
  · let pmax := Spos.max' hne
    have hpmax_mem : pmax ∈ Spos := Finset.max'_mem Spos hne
    have hpmax_le : prefixCost inst.cost σ j pmax ≤ t := (Finset.mem_filter.mp hpmax_mem).2
    have hsub : schedulePrefixLe inst.cost σ t j ⊆ ((σ j).take (pmax + 1)).toFinset := by
      intro s hs
      rw [mem_schedulePrefixLe] at hs
      obtain ⟨pos, hpos_lt, hle, rfl⟩ := hs
      have hpos_mem : pos ∈ Spos :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos_lt, hle⟩
      have hpos_le : pos ≤ pmax := Finset.le_max' Spos pos hpos_mem
      rw [List.mem_toFinset, List.mem_iff_getElem]
      refine ⟨pos, by rw [List.length_take]; omega, ?_⟩
      simp
    have hnonneg : ∀ s ∈ ((σ j).take (pmax + 1)).toFinset, 0 ≤ inst.cost s j := fun s hs ↦
      (inst.cost_pos s (isValidSchedule_iff.mp hσ j s
        (List.mem_of_mem_take (List.mem_toFinset.mp hs))) j).le
    have hsum_le : ∑ s ∈ ((σ j).take (pmax + 1)).toFinset, inst.cost s j ≤
        prefixCost inst.cost σ j pmax := by
      rw [prefixCost_eq_sum]
      have hgen : ∀ l : List S, (∀ s ∈ l, 0 ≤ inst.cost s j) →
          ∑ s ∈ l.toFinset, inst.cost s j ≤ (l.map fun s ↦ inst.cost s j).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.toFinset_cons, List.map_cons, List.sum_cons]
          have htl := ih fun s hs ↦ hl s (List.mem_cons_of_mem a hs)
          by_cases ha : a ∈ tl.toFinset
          · rw [Finset.insert_eq_of_mem ha]
            have ha0 : 0 ≤ inst.cost a j := hl a List.mem_cons_self
            linarith
          · rw [Finset.sum_insert ha]
            linarith
      exact hgen _ fun s hs ↦
        (inst.cost_pos s (isValidSchedule_iff.mp hσ j s (List.mem_of_mem_take hs)) j).le
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s hs _ ↦ hnonneg s hs).trans
      (hsum_le.trans hpmax_le)
  · have hemp : schedulePrefixLe inst.cost σ t j = ∅ := by
      ext s
      simp only [mem_schedulePrefixLe, Finset.notMem_empty, iff_false]
      rintro ⟨pos, hpos, hle, -⟩
      exact hne ⟨pos, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, hle⟩⟩
    rw [hemp, Finset.sum_empty]
    exact ht

omit [DecidableEq U] in
/-- On any machine `j`, the sets in `σ j` whose finish time is `< t` have total cost `≤ t`. -/
private theorem machineCost_schedulePrefixLt_le {inst : PMSSCInstance U S m}
    {σ : Schedule S m} (hσ : IsValidSchedule inst σ) {t : ℝ} (ht : 0 ≤ t) (j : Fin m) :
    machineCost inst.cost (schedulePrefixLt inst.cost σ t) j ≤ t := by
  have hsub : schedulePrefixLt inst.cost σ t j ⊆ schedulePrefixLe inst.cost σ t j := by
    intro s hs
    rw [mem_schedulePrefixLt] at hs
    rw [mem_schedulePrefixLe]
    obtain ⟨pos, hpos, hlt, rfl⟩ := hs
    exact ⟨pos, hpos, hlt.le, rfl⟩
  have hnonneg : ∀ s ∈ schedulePrefixLe inst.cost σ t j, 0 ≤ inst.cost s j := by
    intro s hs
    rw [mem_schedulePrefixLe] at hs
    obtain ⟨pos, hpos, -, rfl⟩ := hs
    exact (inst.cost_pos _ (isValidSchedule_iff.mp hσ j _ (List.getElem_mem hpos)) j).le
  rw [machineCost_eq_sum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s hs _ ↦ hnonneg s hs).trans
    (by rw [← machineCost_eq_sum]; exact machineCost_schedulePrefixLe_le hσ ht j)

/-- Generic prefix coverage bound for any threshold `t ≤ h_i`. -/
private theorem prefix_coverage_le_half_aux {inst : PMSSCInstance U S m} {α : ℝ}
    (hα : 0 < α)
    (tr : GreedyTrace inst α) (i : Fin tr.steps.length)
    (P : Assignment S m) (hPvalid : IsValidAssignment inst P)
    (hPcost : assignmentCost inst.cost P ≤ stepHeight tr i) :
    ((assignmentCoverage inst.sets P tr.steps[i].rem).card : ℝ) ≤
      (tr.steps[i].rem.card : ℝ) / 2 := by
  set st := tr.steps[i]
  have hval := tr.step_valid i
  let G : Assignment S m := fun j ↦ P j ∩ st.avail
  have hGsub : ∀ j, G j ⊆ st.avail := fun j ↦ Finset.inter_subset_right
  have hcov_eq : assignmentCoverage inst.sets P st.rem =
      assignmentCoverage inst.sets G st.rem := by
    ext u
    simp only [mem_assignmentCoverage, G, Finset.mem_inter]
    refine and_congr_left fun huR ↦ ⟨?_, ?_⟩
    · rintro ⟨j, s, hsP, hus⟩
      refine ⟨j, s, ⟨hsP, ?_⟩, hus⟩
      by_contra hsnot
      have hsdiff : s ∈ inst.family \ st.avail :=
        Finset.mem_sdiff.mpr ⟨isValidAssignment_iff.mp hPvalid j hsP, hsnot⟩
      exact Finset.disjoint_left.mp (hval.2.2.2.2.2.2.2.1 s hsdiff) hus huR
    · rintro ⟨j, s, ⟨hsP, -⟩, hus⟩
      exact ⟨j, s, hsP, hus⟩
  rw [hcov_eq]
  by_cases hGne : G.Nonempty
  · have hGcost_pos : 0 < assignmentCost inst.cost G :=
      assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (hval.2.2.1 (hGsub j hs)) j) hGne
    have hGcost_le : assignmentCost inst.cost G ≤ stepHeight tr i :=
      (assignmentCost_mono (fun j ↦ Finset.inter_subset_left) fun j s hs ↦
        (inst.cost_pos s (isValidAssignment_iff.mp hPvalid j hs) j).le).trans hPcost
    have happrox := hval.2.2.2.2.2.2.2.2 G hGsub hGne
    rw [density_eq_div, density_eq_div, ← hval.2.2.2.2.2.1] at happrox
    have hFcost_pos : 0 < assignmentCost inst.cost st.assign :=
      assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (hval.2.2.1 (hval.2.2.2.1 j hs)) j)
        hval.2.2.2.2.1
    have hXpos : (0 : ℝ) < (st.covered.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hval.2.2.2.2.2.2.1)
    have hcov_le : ((assignmentCoverage inst.sets G st.rem).card : ℝ) ≤
        (1 / α) * ((st.covered.card : ℝ) / assignmentCost inst.cost st.assign) *
          assignmentCost inst.cost G := by
      have h1 := (div_le_iff₀ hGcost_pos).mp ((le_div_iff₀' hα).mpr happrox)
      calc ((assignmentCoverage inst.sets G st.rem).card : ℝ)
          ≤ (st.covered.card : ℝ) / assignmentCost inst.cost st.assign / α *
              assignmentCost inst.cost G := h1
        _ = (1 / α) * ((st.covered.card : ℝ) / assignmentCost inst.cost st.assign) *
              assignmentCost inst.cost G := by ring
    calc ((assignmentCoverage inst.sets G st.rem).card : ℝ)
        ≤ (1 / α) * ((st.covered.card : ℝ) / assignmentCost inst.cost st.assign) *
            stepHeight tr i :=
          hcov_le.trans (mul_le_mul_of_nonneg_left hGcost_le (by positivity))
      _ = (st.rem.card : ℝ) / 2 := by
          unfold stepHeight
          field_simp [hα.ne', hFcost_pos.ne', hXpos.ne']
          ring
  · have hGemp : ∀ j, G j = ∅ := fun j ↦ by
      by_contra hne
      exact hGne (assignment_nonempty_iff.mpr ⟨j, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    rw [assignmentCoverage_eq_empty_of_empty _ _ _ hGemp]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Lemma 3.2 (`main.tex:200-202`, strict-prefix form for arbitrary positive real costs)**:
for every iteration `i` of the greedy `PMSSC` loop and every valid schedule `σ`,
`|cov(σ[... < h_i], R_i)| ≤ |R_i| / 2`. -/
theorem pds_prefix_lt_coverage_le_half {inst : PMSSCInstance U S m} {α : ℝ}
    (hα : 0 < α) (hm : 0 < m) (tr : GreedyTrace inst α) (i : Fin tr.steps.length)
    {σ : Schedule S m} (hσ : IsValidSchedule inst σ) :
    ((assignmentCoverage inst.sets (schedulePrefixLt inst.cost σ (stepHeight tr i))
        tr.steps[i].rem).card : ℝ) ≤ (tr.steps[i].rem.card : ℝ) / 2 := by
  have hval := tr.step_valid i
  have hh_nonneg : 0 ≤ stepHeight tr i := by
    unfold stepHeight
    have hFnn : 0 ≤ assignmentCost inst.cost tr.steps[i].assign :=
      assignmentCost_nonneg fun j s hs ↦ (inst.cost_pos s (hval.2.2.1 (hval.2.2.2.1 j hs)) j).le
    positivity
  refine prefix_coverage_le_half_aux hα tr i _ ?_ ?_
  · rw [isValidAssignment_iff]
    intro j s hs
    rw [mem_schedulePrefixLt] at hs
    obtain ⟨pos, hpos, -, rfl⟩ := hs
    exact isValidSchedule_iff.mp hσ j _ (List.getElem_mem hpos)
  · rw [assignmentCost_le_iff hm]
    exact machineCost_schedulePrefixLt_le hσ hh_nonneg

/-- **Lemma 3.2 (`main.tex:200-202`, exact integer-floor form)**:
for every iteration `i` of the greedy `PMSSC` loop and every valid schedule `σ`,
`|cov(σ[... ⌊h_i⌋], R_i)| ≤ |R_i| / 2`. -/
theorem pds_prefix_floor_coverage_le_half {inst : PMSSCInstance U S m} {α : ℝ}
    (hα : 0 < α) (hm : 0 < m) (tr : GreedyTrace inst α) (i : Fin tr.steps.length)
    {σ : Schedule S m} (hσ : IsValidSchedule inst σ) :
    ((assignmentCoverage inst.sets (schedulePrefixLe inst.cost σ (⌊stepHeight tr i⌋₊ : ℝ))
        tr.steps[i].rem).card : ℝ) ≤ (tr.steps[i].rem.card : ℝ) / 2 := by
  have hval := tr.step_valid i
  have hh_nonneg : 0 ≤ stepHeight tr i := by
    unfold stepHeight
    have hFnn : 0 ≤ assignmentCost inst.cost tr.steps[i].assign :=
      assignmentCost_nonneg fun j s hs ↦ (inst.cost_pos s (hval.2.2.1 (hval.2.2.2.1 j hs)) j).le
    positivity
  refine prefix_coverage_le_half_aux hα tr i _ ?_ ?_
  · rw [isValidAssignment_iff]
    intro j s hs
    rw [mem_schedulePrefixLe] at hs
    obtain ⟨pos, hpos, -, rfl⟩ := hs
    exact isValidSchedule_iff.mp hσ j _ (List.getElem_mem hpos)
  · rw [assignmentCost_le_iff hm]
    intro j
    exact (machineCost_schedulePrefixLe_le hσ (Nat.cast_nonneg _) j).trans
      (Nat.floor_le hh_nonneg)

end PrefixLemma

/-! ## Theorem 3.1: `4 / α`-Approximation for `PMSSC` (`main.tex:185-213`) -/

section MainTheorem

variable {U S : Type*} [DecidableEq U] [DecidableEq S] {m : ℕ}

/-- Every element covered by `σ` with `coveringTime < t` belongs to `cov(σ[... < t], R)`. -/
private theorem mem_prefixLt_of_coveringTime_lt {inst : PMSSCInstance U S m}
    {σ : Schedule S m} (hσ : IsFeasibleSchedule inst σ) {R : Finset U} (hR : R ⊆ inst.elems)
    {t : ℝ} {u : U} (huR : u ∈ R) (hlt : coveringTime inst.sets inst.cost σ u < t) :
    u ∈ assignmentCoverage inst.sets (schedulePrefixLt inst.cost σ t) R := by
  have hσf := isFeasibleSchedule_iff.mp hσ
  have hu_cov : u ∈ scheduleCoverage inst.sets σ inst.elems := by
    rw [hσf.2]; exact hR huR
  rw [mem_scheduleCoverage] at hu_cov
  obtain ⟨⟨j₀, s₀, hs₀, hus₀⟩, -⟩ := hu_cov
  obtain ⟨pos₀, hpos₀, hget₀⟩ := List.mem_iff_getElem.mp hs₀
  have hne : (coveringFinishTimes inst.sets inst.cost σ u).Nonempty :=
    ⟨prefixCost inst.cost σ j₀ pos₀,
      mem_coveringFinishTimes.mpr ⟨j₀, pos₀, hpos₀, hget₀ ▸ hus₀, rfl⟩⟩
  have hmin_mem := coveringTime_mem_finishTimes hne
  rw [mem_coveringFinishTimes] at hmin_mem
  obtain ⟨j, pos, hpos_lt, hus, hct_eq⟩ := hmin_mem
  rw [mem_assignmentCoverage]
  refine ⟨⟨j, (σ j)[pos]'hpos_lt, ?_, hus⟩, huR⟩
  rw [mem_schedulePrefixLt]
  exact ⟨pos, hpos_lt, hct_eq ▸ hlt, rfl⟩

/-- Histogram approximation inequality for any `GreedyTrace`:
`scheduleCost inst tr.schedule ≤ (4 / α) * scheduleCost inst σ` for every feasible schedule `σ`. -/
private theorem greedyTrace_cost_le_four_div_alpha (inst : PMSSCInstance U S m) (hm : 0 < m)
    {α : ℝ} (hα : 0 < α) (tr : GreedyTrace inst α) {σ : Schedule S m}
    (hσ : IsFeasibleSchedule inst σ) :
    scheduleCost inst tr.schedule ≤ (4 / α) * scheduleCost inst σ := by
  classical
  have hσf := isFeasibleSchedule_iff.mp hσ
  -- Step 1: Sort `inst.elems` in non-decreasing order of `ct(u) = coveringTime ... σ u`.
  let ct : U → ℝ := fun u ↦ coveringTime inst.sets inst.cost σ u
  let leBool : U → U → Bool := fun u v ↦ decide (ct u ≤ ct v)
  let sorted : List U := inst.elems.toList.mergeSort leBool
  have hperm : sorted.Perm inst.elems.toList := List.mergeSort_perm _ _
  have hlen_sorted : sorted.length = inst.elems.card := by
    rw [hperm.length_eq, Finset.length_toList]
  set n := inst.elems.card
  have hsorted_nodup : sorted.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted_mem : ∀ u, u ∈ sorted ↔ u ∈ inst.elems := fun u ↦ by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted_pair : sorted.Pairwise (fun u v ↦ leBool u v = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ by
        simp only [leBool, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b ↦ by
        simp only [leBool, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (ct a) (ct b))
      inst.elems.toList
  have hsorted_mono : ∀ a b : Fin n, a.val ≤ b.val →
      ct (sorted[a.val]'(by omega)) ≤ ct (sorted[b.val]'(by omega)) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with heq | hlt
    · simp [heq]
    · have h := List.pairwise_iff_getElem.mp hsorted_pair a.val b.val (by omega) (by omega) hlt
      simpa [leBool, decide_eq_true_eq] using h
  let t : Fin n → ℝ := fun r ↦ ct (sorted[r.val]'(by omega))
  have hcost_σ : scheduleCost inst σ = ∑ r : Fin n, t r := by
    rw [scheduleCost_eq_sum]
    have htoFin : sorted.toFinset = inst.elems := by
      ext u; simp [hsorted_mem]
    rw [← htoFin, List.sum_toFinset _ hsorted_nodup]
    have hlist_sum : ∀ (l : List U), (l.map ct).sum = ∑ r : Fin l.length, ct l[r] := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
          Fin.val_succ, List.getElem_cons_succ, Fin.getElem_fin]
    rw [hlist_sum sorted]
    let e : Fin sorted.length ≃ Fin n := finCongr hlen_sorted
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun r _ ↦ rfl
  -- Step 2: Half-unit slot histogram bound.
  have htail_ge : ∀ (i : Fin tr.steps.length) (r : Fin n),
      2 * r.val + 1 ≥ 2 * n - tr.steps[i].rem.card → stepHeight tr i ≤ t r := by
    intro i r hr
    by_contra hlt
    push Not at hlt
    have hbad_le : (inst.elems.filter fun u ↦ stepHeight tr i ≤ ct u).card ≤ n - (r.val + 1) := by
      have hgood_ge : r.val + 1 ≤ (inst.elems.filter fun u ↦ ct u < stepHeight tr i).card := by
        let pref : Finset U := (Finset.range (r.val + 1)).image fun k ↦
          if hk : k < n then sorted[k]'(by omega) else sorted[0]'(by omega)
        have hpref_sub : pref ⊆ inst.elems.filter fun u ↦ ct u < stepHeight tr i := by
          intro u hu
          rw [Finset.mem_image] at hu
          obtain ⟨k, hk, rfl⟩ := hu
          have hklt : k < n := by have := Finset.mem_range.mp hk; omega
          rw [dite_eq_left hklt, Finset.mem_filter]
          refine ⟨(hsorted_mem _).mp (List.getElem_mem _), ?_⟩
          have hle := hsorted_mono ⟨k, hklt⟩ r
            (show (⟨k, hklt⟩ : Fin n).val ≤ r.val by dsimp; have := Finset.mem_range.mp hk; omega)
          exact hle.trans_lt hlt
        have hpref_card : pref.card = r.val + 1 := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb hab
          dsimp only at hab
          have halt : a < n := by have := Finset.mem_range.mp ha; omega
          have hblt : b < n := by have := Finset.mem_range.mp hb; omega
          rw [dite_eq_left halt, dite_eq_left hblt] at hab
          exact (List.Nodup.getElem_inj_iff hsorted_nodup).mp hab
        exact hpref_card ▸ Finset.card_le_card hpref_sub
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := inst.elems) (p := fun u ↦ ct u < stepHeight tr i)
      have hneg : inst.elems.filter (fun u ↦ ¬ ct u < stepHeight tr i) =
          inst.elems.filter fun u ↦ stepHeight tr i ≤ ct u := by
        ext u; simp [not_lt]
      rw [hneg] at hcompl
      omega
    have hcov_half := pds_prefix_lt_coverage_le_half hα hm tr i hσf.1
    have hlt_sub : (tr.steps[i].rem.filter fun u ↦ ct u < stepHeight tr i) ⊆
        assignmentCoverage inst.sets (schedulePrefixLt inst.cost σ (stepHeight tr i))
          tr.steps[i].rem := by
      intro u hu
      rw [Finset.mem_filter] at hu
      exact mem_prefixLt_of_coveringTime_lt hσ (tr.step_valid i).1 hu.1 hu.2
    have hlt_card : ((tr.steps[i].rem.filter fun u ↦ ct u < stepHeight tr i).card : ℝ) ≤
        (tr.steps[i].rem.card : ℝ) / 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card hlt_sub)).trans hcov_half
    have hge_sub : (tr.steps[i].rem.filter fun u ↦ stepHeight tr i ≤ ct u) ⊆
        (inst.elems.filter fun u ↦ stepHeight tr i ≤ ct u) :=
      Finset.filter_subset_filter _ (tr.step_valid i).1
    have hge_card : tr.steps[i].rem.card -
        (tr.steps[i].rem.filter fun u ↦ ct u < stepHeight tr i).card ≤
        (inst.elems.filter fun u ↦ stepHeight tr i ≤ ct u).card := by
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := tr.steps[i].rem) (p := fun u ↦ ct u < stepHeight tr i)
      have hneg : tr.steps[i].rem.filter (fun u ↦ ¬ ct u < stepHeight tr i) =
          tr.steps[i].rem.filter fun u ↦ stepHeight tr i ≤ ct u := by
        ext u; simp [not_lt]
      rw [hneg] at hcompl
      have hle := Finset.card_le_card hge_sub
      omega
    have hlt_nat : 2 * (tr.steps[i].rem.filter fun u ↦ ct u < stepHeight tr i).card ≤
        tr.steps[i].rem.card := by
      have : (2 * (tr.steps[i].rem.filter fun u ↦ ct u < stepHeight tr i).card : ℝ) ≤
          (tr.steps[i].rem.card : ℝ) := by linarith
      exact_mod_cast this
    omega
  -- Step 3: Double `scheduleCost inst σ` into `2 * n` half-unit slots and sum disjoint intervals.
  have hslot_sum : 2 * scheduleCost inst σ =
      ∑ q : Fin (2 * n), t ⟨q.val / 2, by omega⟩ := by
    rw [hcost_σ]
    have hpair : ∑ q : Fin (2 * n), t ⟨q.val / 2, by omega⟩ =
        ∑ r : Fin n, (t r + t r) := by
      let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
        { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
          invFun := fun q ↦ (⟨q.val / 2, by omega⟩, ⟨q.val % 2, Nat.mod_lt _ (by norm_num)⟩)
          left_inv := fun ⟨r, b⟩ ↦ by ext <;> simp <;> omega
          right_inv := fun q ↦ by ext; simp; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.sum_univ_two]
      have h0 : (⟨(e (r, 0)).val / 2, by omega⟩ : Fin n) = r := by ext; simp [e]
      have h1 : (⟨(e (r, 1)).val / 2, by omega⟩ : Fin n) = r := by ext; simp [e]; omega
      rw [h0, h1]
    rw [hpair, Finset.sum_add_distrib, two_mul]
  have ht_nonneg : ∀ r : Fin n, 0 ≤ t r := fun r ↦
    coveringTime_nonneg
      (fun j s hs ↦ (inst.cost_pos s (isValidSchedule_iff.mp hσf.1 j s hs) j).le) _
  let slotSet : Fin tr.steps.length → Finset (Fin (2 * n)) := fun i ↦
    Finset.univ.filter fun q : Fin (2 * n) ↦
      2 * n - tr.steps[i].rem.card ≤ q.val ∧
      q.val < 2 * n - tr.steps[i].rem.card + tr.steps[i].covered.card
  have hrem_le : ∀ i : Fin tr.steps.length, tr.steps[i].rem.card ≤ n := fun i ↦
    Finset.card_le_card (tr.step_valid i).1
  have hcov_le_rem : ∀ i : Fin tr.steps.length, tr.steps[i].covered.card ≤ tr.steps[i].rem.card :=
    fun i ↦ Finset.card_le_card (by
      rw [(tr.step_valid i).2.2.2.2.2.1]; exact assignmentCoverage_subset _ _ _)
  have hslot_disj : ∀ a b : Fin tr.steps.length, a ≠ b → Disjoint (slotSet a) (slotSet b) := by
    suffices hlt : ∀ a b : Fin tr.steps.length, a.val < b.val →
        Disjoint (slotSet a) (slotSet b) by
      intro a b hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact hlt a b h
      · exact (hlt b a h).symm
    intro a b hab
    have ha1 : a.val + 1 < tr.steps.length := Nat.lt_of_le_of_lt hab b.2
    let a1 : Fin tr.steps.length := ⟨a.val + 1, ha1⟩
    have hRb_sub : tr.steps[b].rem ⊆ tr.steps[a1].rem := by
      rw [greedyTrace_rem_eq_biUnion_covered tr b,
        greedyTrace_rem_eq_biUnion_covered tr a1]
      exact Finset.biUnion_subset_biUnion_of_subset_left _ (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, a1] at hp ⊢
        omega)
    have hRb_le : tr.steps[b].rem.card ≤ tr.steps[a].rem.card - tr.steps[a].covered.card := by
      have hcard := Finset.card_le_card hRb_sub
      have hnext : tr.steps[a1].rem = tr.steps[a].rem \ tr.steps[a].covered := by
        simpa only [Fin.getElem_fin, a1] using (tr.step_next a.val ha1).1
      rw [hnext, Finset.card_sdiff_of_subset (by
        rw [(tr.step_valid a).2.2.2.2.2.1]; exact assignmentCoverage_subset _ _ _)] at hcard
      exact hcard
    rw [Finset.disjoint_left]
    intro q hqa hqb
    simp only [slotSet, Finset.mem_filter, Finset.mem_univ, true_and] at hqa hqb
    have := hrem_le a
    have := hcov_le_rem a
    omega
  have hslot_card : ∀ i : Fin tr.steps.length, (slotSet i).card = tr.steps[i].covered.card := by
    intro i
    have hreml := hrem_le i
    have hcovl := hcov_le_rem i
    have hbij : (slotSet i).card =
        (Finset.Ico (2 * n - tr.steps[i].rem.card)
          (2 * n - tr.steps[i].rem.card + tr.steps[i].covered.card)).card := by
      refine Finset.card_bij (fun q _ ↦ q.val) ?_ ?_ ?_
      · intro q hq
        simp only [slotSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact Finset.mem_Ico.mpr hq
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [slotSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk
    rw [hbij, Nat.card_Ico]
    omega
  have hslot_ge : ∀ (i : Fin tr.steps.length) (q : Fin (2 * n)), q ∈ slotSet i →
      stepHeight tr i ≤ t ⟨q.val / 2, by omega⟩ := by
    intro i q hq
    simp only [slotSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine htail_ge i ⟨q.val / 2, by omega⟩ ?_
    simp only
    omega
  have hmain : (α / 2) * ∑ i : Fin tr.steps.length,
      (tr.steps[i].rem.card : ℝ) * assignmentCost inst.cost tr.steps[i].assign ≤
      2 * scheduleCost inst σ := by
    rw [hslot_sum]
    calc (α / 2) * ∑ i : Fin tr.steps.length,
            (tr.steps[i].rem.card : ℝ) * assignmentCost inst.cost tr.steps[i].assign
        = ∑ i : Fin tr.steps.length, (tr.steps[i].covered.card : ℝ) * stepHeight tr i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hXpos : (0 : ℝ) < (tr.steps[i].covered.card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr (tr.step_valid i).2.2.2.2.2.2.1)
          unfold stepHeight
          field_simp [hXpos.ne']
      _ = ∑ i : Fin tr.steps.length, ∑ _q ∈ slotSet i, stepHeight tr i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_const, hslot_card i, nsmul_eq_mul]
      _ ≤ ∑ i : Fin tr.steps.length, ∑ q ∈ slotSet i, t ⟨q.val / 2, by omega⟩ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q hq ↦ hslot_ge i q hq
      _ = ∑ q ∈ (Finset.univ.biUnion slotSet), t ⟨q.val / 2, by omega⟩ :=
          (Finset.sum_biUnion fun a _ b _ hab ↦ hslot_disj a b hab).symm
      _ ≤ ∑ q : Fin (2 * n), t ⟨q.val / 2, by omega⟩ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦ ht_nonneg _
  have hpi := tr.scheduleCost_le_sum_rem_mul_cost
  have hstep : (α / 2) * scheduleCost inst tr.schedule ≤ 2 * scheduleCost inst σ :=
    (mul_le_mul_of_nonneg_left hpi (by positivity)).trans hmain
  calc scheduleCost inst tr.schedule
      = (2 / α) * ((α / 2) * scheduleCost inst tr.schedule) := by field_simp [hα.ne']
    _ ≤ (2 / α) * (2 * scheduleCost inst σ) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (4 / α) * scheduleCost inst σ := by ring

/-- **Theorem 3.1 (`theorem:PMSSC_approx`, `main.tex:185-187`)**:
Given an `α`-approximation oracle for `PDS` (`α > 0`), the greedy `PMSSC` algorithm produces a
feasible schedule `π` satisfying `scheduleCost inst π ≤ (4 / α) * scheduleCost inst σ` for every
feasible schedule `σ`. -/
theorem theorem_pmssc_approx (inst : PMSSCInstance U S m) (hm : 0 < m)
    {α : ℝ} (oracle : PDSApproxOracle inst α)
    (hcov : ∀ u ∈ inst.elems, ∃ s ∈ inst.family, u ∈ inst.sets s) :
    let π := (runGreedyPMSSC inst hm oracle hcov).schedule
    IsFeasibleSchedule inst π ∧
      ∀ σ : Schedule S m, IsFeasibleSchedule inst σ →
        scheduleCost inst π ≤ (4 / α) * scheduleCost inst σ :=
  ⟨(runGreedyPMSSC inst hm oracle hcov).isFeasibleSchedule, fun _ hσ ↦
    greedyTrace_cost_le_four_div_alpha inst hm oracle.alpha_pos
      (runGreedyPMSSC inst hm oracle hcov) hσ⟩

end MainTheorem

end Papers.arxiv_2604_11388
