module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12417.TwoFifths
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Reallocation Digraph and Structural Lemmas

This module formalizes all structural definitions and lemmas from Section 3.1 (`main.tex:403-594`)
of Kimon Boehmer, *Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`),
stated at general `(V, τ)` so that every theorem is jointly non-vacuous:

- `IsMinimalFailure` and Lemma 3.6 (`lem_bigger_subset`, `lem:bigger-subset`);
- Lemma 3.7 (`lem_hall`, `lem:hall`) via Mathlib's Hall's Marriage Theorem;
- Reallocation digraph (`reallocSet`, `reallocEdge`, `incomingItems`, `outgoingItems`),
  `bigPlayers` / `smallPlayers`, and Observation 3.8 (`obs_exactly_two`, `obs:exactly-two`);
- Lemmas 3.10 and 3.11 (`lem_give_at_most_two`, `lem_no_more_than_it_gets`);
- Lemma 3.12 (`lem_small_geq_big_charging`, `lem_small_geq_big`, `lem:small-geq-big`), extending
  Case 3 cleanly to arbitrary incoming degree `k ≥ 2`;
- Final average-value bound (`avg_le_three_of_card_big_le_small`, `main.tex:584-593`).

The concrete counterexample witnessing that the additive-item replacement in the proof of
Lemma 3.9 (`lem:no-edge`, `main.tex:484-495`) fails trace preservation is formalized in
`Witnesses.lean`.
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

/-! ### Minimal Failure and Lemma 3.6 (`lem:bigger-subset`) -/

section BiggerSubset

/-- An instance `(P, J, f)` is a minimal failure for `(V, τ)` if there exist an allocation `Astar`
with every bundle of value at least `V` and an unconstrained greedy trace `T` at threshold `τ`
with some player strictly below `τ`, while no nonempty subset of players can be removed (together
with any subset of items `U`) to leave a strictly smaller failing subinstance under `restrictVal`.
-/
@[expose] def IsMinimalFailure (P J : Type*) [Fintype P] [Fintype J] [DecidableEq P] [DecidableEq J]
    (f : Finset J → ℝ) (V τ : ℝ) : Prop :=
  (∃ (Astar : PartialAllocation P J) (T : GreedyTrace P J f τ (Fintype.card J)) (q : P),
    (∀ p, V ≤ f (Astar.bundle p)) ∧ f (T.toAllocation.bundle q) < τ) ∧
  ∀ (Q : Finset P) (U : Finset J), Q.Nonempty →
    let P' := {p : P // p ∉ Q}
    let J' := Finset.univ \ U
    ¬ ∃ (Astar' : PartialAllocation P' {j : J // j ∈ J'})
        (T' : GreedyTrace P' {j : J // j ∈ J'} (restrictVal f J') τ
          (Fintype.card {j : J // j ∈ J'}))
        (q' : P'),
        (∀ p', V ≤ restrictVal f J' (Astar'.bundle p')) ∧
        restrictVal f J' (T'.toAllocation.bundle q') < τ

private theorem list_filterMap_getElem_exists {α β : Type*} (l : List α) (g : α → Option β) :
    ∀ (t' : ℕ) (ht' : t' < (l.filterMap g).length),
      ∃ (t : ℕ) (ht : t < l.length),
        g l[t] = some (l.filterMap g)[t'] ∧
        (l.filterMap g).take t' = (l.take t).filterMap g := by
  induction l with
  | nil =>
    intro t' ht'
    simp at ht'
  | cons a rest ih =>
    intro t' ht'
    cases hga : g a with
    | none =>
      have ht'_rest : t' < (rest.filterMap g).length := by
        simpa [List.filterMap_cons, hga] using ht'
      obtain ⟨t, ht, hgt, htake⟩ := ih t' ht'_rest
      refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, ?_⟩
      · simpa [List.filterMap_cons, hga] using hgt
      · simpa [List.filterMap_cons, hga, List.take_succ_cons] using htake
    | some b =>
      cases t' with
      | zero =>
        refine ⟨0, Nat.succ_pos _, ?_, ?_⟩
        · simp [hga]
        · simp
      | succ t'' =>
        have ht'' : t'' < (rest.filterMap g).length := by
          simpa [List.filterMap_cons, hga] using ht'
        obtain ⟨t, ht, hgt, htake⟩ := ih t'' ht''
        refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, ?_⟩
        · simpa [List.filterMap_cons, hga] using hgt
        · simpa [List.filterMap_cons, hga, List.take_succ_cons] using htake

private noncomputable def restrictGreedyTrace {P J : Type*} [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J] {f : Finset J → ℝ} {τ : ℝ}
    (T : GreedyTrace P J f τ (Fintype.card J)) {q : P}
    (hq : f (T.toAllocation.bundle q) < τ) {Q : Finset P} :
    let U := Q.biUnion T.toAllocation.bundle
    let J' := Finset.univ \ U
    let P' := {p : P // p ∉ Q}
    { T' : GreedyTrace P' {j : J // j ∈ J'} (restrictVal f J') τ
        (Fintype.card {j : J // j ∈ J'}) //
      ∀ p' : P', (T'.toAllocation.bundle p').image Subtype.val =
        T.toAllocation.bundle p'.1 } := by
  intro U J' P'
  have hmem_J' : ∀ {p : P} {j : J}, p ∉ Q → j ∈ T.toAllocation.bundle p → j ∈ J' := by
    intro p j hpQ hjp
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjU ↦ ?_⟩
    obtain ⟨r, hrQ, hjr⟩ := Finset.mem_biUnion.mp hjU
    exact hpQ ((T.toAllocation.eq_of_mem_bundle hjp hjr) ▸ hrQ)
  have hnot_Q_of_J' : ∀ {p : P} {j : J}, j ∈ T.toAllocation.bundle p → j ∈ J' → p ∉ Q := by
    intro p j hjp hjJ' hpQ
    exact (Finset.mem_sdiff.mp hjJ').2 (Finset.mem_biUnion.mpr ⟨p, hpQ, hjp⟩)
  let init' : P' ↪ {j : J // j ∈ J'} :=
    ⟨fun p' ↦ ⟨T.init p'.1, hmem_J' p'.2 (T.init_mem_bundle p'.1)⟩,
      fun p₁ p₂ heq ↦ Subtype.ext (T.init.injective (congrArg Subtype.val heq))⟩
  let filt : J × P → Option ({j : J // j ∈ J'} × P') := fun s ↦
    if h : s.2 ∉ Q ∧ s.1 ∈ J' then some (⟨s.1, h.2⟩, ⟨s.2, h.1⟩) else none
  let steps' : List ({j : J // j ∈ J'} × P') := T.steps.filterMap filt
  have hstep_in_J' : ∀ (t : Fin T.steps.length), T.steps[t.1].2 ∉ Q → T.steps[t.1].1 ∈ J' := by
    intro t hpQ
    have hmem : T.steps[t.1].1 ∈ T.toAllocation.bundle T.steps[t.1].2 :=
      T.mem_bundle_iff.mpr (Or.inr ⟨t, by cases T.steps[t.1]; rfl⟩)
    exact hmem_J' hpQ hmem
  have hprefix_bundle : ∀ t (ht : t ≤ T.steps.length) (p' : P'),
      (bundleAt init' steps' ((T.steps.take t).filterMap filt).length p').image Subtype.val =
        bundleAt T.init T.steps t p'.1 := by
    intro t
    induction t with
    | zero =>
      intro _ p'
      simp only [List.take_zero, List.filterMap_nil, List.length_nil, bundleAt_zero,
        Finset.image_singleton]
      rfl
    | succ t ih =>
      intro ht p'
      have hlt : t < T.steps.length := Nat.lt_of_succ_le ht
      have htake_succ : T.steps.take (t + 1) = T.steps.take t ++ [T.steps[t]] :=
        List.take_succ_eq_append_getElem hlt
      have hfm_succ : (T.steps.take (t + 1)).filterMap filt =
          (T.steps.take t).filterMap filt ++ ([T.steps[t]]).filterMap filt := by
        rw [htake_succ, List.filterMap_append]
      rw [hfm_succ, bundleAt_succ T.init T.steps t hlt p'.1]
      cases hft : filt T.steps[t] with
      | none =>
        have hlen : ((T.steps.take t).filterMap filt ++ ([T.steps[t]]).filterMap filt).length =
            ((T.steps.take t).filterMap filt).length := by
          simp [hft]
        have hneq : T.steps[t].2 ≠ p'.1 := by
          intro heq
          have hpQ : T.steps[t].2 ∉ Q := heq ▸ p'.2
          have hjJ' : T.steps[t].1 ∈ J' := hstep_in_J' ⟨t, hlt⟩ hpQ
          dsimp only [filt] at hft
          rw [dite_eq_left_of_eq_true (eq_true ⟨hpQ, hjJ'⟩)] at hft
          cases hft
        rw [hlen, ite_eq_right hneq]
        exact ih (Nat.le_of_lt hlt) p'
      | some pair =>
        set k' := ((T.steps.take t).filterMap filt).length
        have hlen : ((T.steps.take t).filterMap filt ++ ([T.steps[t]]).filterMap filt).length =
            k' + 1 := by
          simp [k', hft]
        have hsplit : steps' = (T.steps.take t).filterMap filt ++
            pair :: (T.steps.drop (t + 1)).filterMap filt := by
          have hcat : T.steps = T.steps.take t ++ T.steps[t] :: T.steps.drop (t + 1) := by
            rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
          dsimp only [steps']
          conv_lhs => rw [hcat]
          rw [List.filterMap_append, List.filterMap_cons, hft]
        have hk'_lt : k' < steps'.length := by
          rw [hsplit]
          simp [k']
        have hget : steps'[k']'hk'_lt = pair := by
          have h1 : (steps')[k']'hk'_lt =
              ((T.steps.take t).filterMap filt ++
                pair :: (T.steps.drop (t + 1)).filterMap filt)[k']'(hsplit ▸ hk'_lt) := by
            congr 1
          rw [h1, List.getElem_append_right (le_refl k')]
          simp [k']
        have hpair_vals : pair.1.1 = T.steps[t].1 ∧ pair.2.1 = T.steps[t].2 := by
          dsimp only [filt] at hft
          split_ifs at hft with hcond
          · injection hft with heq
            cases heq
            exact ⟨rfl, rfl⟩
        rw [hlen, bundleAt_succ init' steps' k' hk'_lt p', hget]
        by_cases hpeq : pair.2 = p'
        · have hpeq_val : T.steps[t].2 = p'.1 := by
            rw [← hpair_vals.2, hpeq]
          rw [ite_eq_left hpeq, ite_eq_left hpeq_val, Finset.image_insert, hpair_vals.1,
            ih (Nat.le_of_lt hlt) p']
        · have hpeq_val : T.steps[t].2 ≠ p'.1 := fun h ↦
            hpeq (Subtype.ext (hpair_vals.2.trans h))
          rw [ite_eq_right hpeq, ite_eq_right hpeq_val]
          exact ih (Nat.le_of_lt hlt) p'
  have htake_bundle : ∀ (t' : ℕ) (t : ℕ), t' ≤ steps'.length → t ≤ T.steps.length →
      steps'.take t' = (T.steps.take t).filterMap filt →
      ∀ p' : P', (bundleAt init' steps' t' p').image Subtype.val =
        bundleAt T.init T.steps t p'.1 := by
    intro t' t ht' ht htake p'
    have ht'_eq : t' = ((T.steps.take t).filterMap filt).length := by
      have hlen := congrArg List.length htake
      simpa [List.length_take, Nat.min_eq_left ht'] using hlen
    rw [ht'_eq]
    exact hprefix_bundle t ht p'
  have htake_alloc : ∀ (t' : ℕ) (t : ℕ), t' ≤ steps'.length → t ≤ T.steps.length →
      steps'.take t' = (T.steps.take t).filterMap filt →
      ∀ x : {j : J // j ∈ J'},
        x ∈ allocatedAt init' steps' t' ↔ x.1 ∈ allocatedAt T.init T.steps t := by
    intro t' t ht' ht htake x
    rw [mem_allocatedAt_iff, mem_allocatedAt_iff]
    constructor
    · rintro ⟨p', hp'⟩
      refine ⟨p'.1, ?_⟩
      rw [← htake_bundle t' t ht' ht htake p']
      exact Finset.mem_image.mpr ⟨x, hp', rfl⟩
    · rintro ⟨p, hp⟩
      have hfull : x.1 ∈ T.toAllocation.bundle p := by
        rw [T.toAllocation_bundle]
        exact bundleAt_mono T.init T.steps ht p hp
      have hpQ : p ∉ Q := hnot_Q_of_J' hfull x.2
      refine ⟨⟨p, hpQ⟩, ?_⟩
      have himg : x.1 ∈ (bundleAt init' steps' t' ⟨p, hpQ⟩).image Subtype.val := by
        rw [htake_bundle t' t ht' ht htake ⟨p, hpQ⟩]
        exact hp
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
      exact Subtype.ext hyx ▸ hy
  have hinit_top : ∀ (p' : P') (j' : {j : J // j ∈ J'}),
      j' ∉ Finset.univ.image init' →
      restrictVal f J' {j'} ≤ restrictVal f J' {init' p'} := by
    intro p' j' hj'
    simp only [restrictVal_singleton]
    refine T.init_top p'.1 j'.1 fun hmem ↦ ?_
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
    have hrQ : r ∉ Q := hnot_Q_of_J' (hr ▸ T.init_mem_bundle r) j'.2
    exact hj' (Finset.mem_image.mpr ⟨⟨r, hrQ⟩, Finset.mem_univ _, Subtype.ext hr⟩)
  have hstep_fresh : ∀ t' : Fin steps'.length,
      steps'[t'.1].1 ∉ allocatedAt init' steps' t'.1 := by
    intro t'
    obtain ⟨t, ht, hgt, htake⟩ := list_filterMap_getElem_exists T.steps filt t'.1 t'.2
    rw [htake_alloc t'.1 t (Nat.le_of_lt t'.2) (Nat.le_of_lt ht) htake]
    dsimp only [filt] at hgt
    split_ifs at hgt with hcond
    injection hgt with hpair
    have hfst : steps'[t'.1].1.1 = T.steps[t].1 := by
      have := congrArg (fun z : {j : J // j ∈ J'} × P' ↦ z.1.1) hpair
      simpa using this.symm
    rw [hfst]
    exact T.step_fresh ⟨t, ht⟩
  have hstep_elig : ∀ t' : Fin steps'.length,
      restrictVal f J' (bundleAt init' steps' t'.1 steps'[t'.1].2) < τ := by
    intro t'
    obtain ⟨t, ht, hgt, htake⟩ := list_filterMap_getElem_exists T.steps filt t'.1 t'.2
    rw [restrictVal_eq_val_image,
      htake_bundle t'.1 t (Nat.le_of_lt t'.2) (Nat.le_of_lt ht) htake]
    dsimp only [filt] at hgt
    split_ifs at hgt with hcond
    injection hgt with hpair
    have hsnd : steps'[t'.1].2.1 = T.steps[t].2 := by
      have := congrArg (fun z : {j : J // j ∈ J'} × P' ↦ z.2.1) hpair
      simpa using this.symm
    rw [hsnd]
    exact T.step_elig ⟨t, ht⟩
  have hstep_max : ∀ (t' : Fin steps'.length) (j' : {j : J // j ∈ J'}) (p' : P'),
      j' ∉ allocatedAt init' steps' t'.1 →
      restrictVal f J' (bundleAt init' steps' t'.1 p') < τ →
      marginalGain (restrictVal f J') (bundleAt init' steps' t'.1 p') j' ≤
        marginalGain (restrictVal f J') (bundleAt init' steps' t'.1 steps'[t'.1].2)
          steps'[t'.1].1 := by
    intro t' j' p' hj'_fresh hp'_elig
    obtain ⟨t, ht, hgt, htake⟩ := list_filterMap_getElem_exists T.steps filt t'.1 t'.2
    rw [marginalGain_restrictVal, marginalGain_restrictVal,
      htake_bundle t'.1 t (Nat.le_of_lt t'.2) (Nat.le_of_lt ht) htake p',
      htake_bundle t'.1 t (Nat.le_of_lt t'.2) (Nat.le_of_lt ht) htake steps'[t'.1].2]
    have hj_fresh : j'.1 ∉ allocatedAt T.init T.steps t := by
      rwa [← htake_alloc t'.1 t (Nat.le_of_lt t'.2) (Nat.le_of_lt ht) htake j']
    have hp_elig : f (bundleAt T.init T.steps t p'.1) < τ := by
      rwa [restrictVal_eq_val_image,
        htake_bundle t'.1 t (Nat.le_of_lt t'.2) (Nat.le_of_lt ht) htake p'] at hp'_elig
    dsimp only [filt] at hgt
    split_ifs at hgt with hcond
    injection hgt with hpair
    have hfst : steps'[t'.1].1.1 = T.steps[t].1 := by
      have := congrArg (fun z : {j : J // j ∈ J'} × P' ↦ z.1.1) hpair
      simpa using this.symm
    have hsnd : steps'[t'.1].2.1 = T.steps[t].2 := by
      have := congrArg (fun z : {j : J // j ∈ J'} × P' ↦ z.2.1) hpair
      simpa using this.symm
    rw [hfst, hsnd]
    exact T.step_max ⟨t, ht⟩ j'.1 p'.1 hj_fresh hp_elig
  have hcard_alloc : ∀ t' ≤ steps'.length,
      (allocatedAt init' steps' t').card = Fintype.card P' + t' := by
    intro t'
    induction t' with
    | zero =>
      intro _
      simp [allocatedAt_zero, Finset.card_image_of_injective _ init'.injective]
    | succ t' ih =>
      intro ht'
      have hlt : t' < steps'.length := Nat.lt_of_succ_le ht'
      rw [allocatedAt_succ init' steps' t' hlt,
        Finset.card_insert_of_notMem (hstep_fresh ⟨t', hlt⟩), ih (Nat.le_of_lt hlt)]
      omega
  have hcard_le : Fintype.card P' + steps'.length ≤ Fintype.card {j : J // j ∈ J'} := by
    rw [← hcard_alloc steps'.length le_rfl]
    exact Finset.card_le_univ _
  have hcomp : T.toAllocation.IsComplete := T.isComplete_of_lt hq
  have hterm : ∀ j' : {j : J // j ∈ J'}, j' ∈ allocatedAt init' steps' steps'.length := by
    intro j'
    rw [htake_alloc steps'.length T.steps.length le_rfl le_rfl (by simp [steps'])]
    rw [← T.toAllocation_allocated, PartialAllocation.isComplete_iff_allocated_eq_univ.mp hcomp]
    exact Finset.mem_univ j'.1
  refine ⟨⟨init', hinit_top, steps', hstep_fresh, hstep_elig, hstep_max, hcard_le,
    Or.inr (Or.inl hterm)⟩, fun p' ↦ ?_⟩
  rw [GreedyTrace.toAllocation_bundle, T.toAllocation_bundle]
  exact htake_bundle steps'.length T.steps.length le_rfl le_rfl (by simp [steps']) p'

/-- Lemma 3.6 (`lem:bigger-subset`, `main.tex:408-415`): in a minimal failure `(P, J, f)` for
`(V, τ)`, for any nonempty set `Q ⊆ P \ {q}` of players and any set `R ⊆ P` whose optimal bundles
cover `⋃_{p ∈ Q} A_p`, we must have `|Q| < |R|`. -/
theorem lem_bigger_subset {P J : Type*} [Fintype P] [Fintype J] [DecidableEq P] [DecidableEq J]
    {f : Finset J → ℝ} {V τ : ℝ} (hmin : IsMinimalFailure P J f V τ)
    {Astar : PartialAllocation P J} {T : GreedyTrace P J f τ (Fintype.card J)} {q : P}
    (hAstar : ∀ p, V ≤ f (Astar.bundle p)) (hq : f (T.toAllocation.bundle q) < τ)
    {Q R : Finset P} (hQne : Q.Nonempty) (hqQ : q ∉ Q)
    (hcover : Q.biUnion T.toAllocation.bundle ⊆ R.biUnion Astar.bundle) :
    Q.card < R.card := by
  by_contra hnot
  have hRQ : R.card ≤ Q.card := Nat.le_of_not_lt hnot
  let U := Q.biUnion T.toAllocation.bundle
  let J' := Finset.univ \ U
  let P' := {p : P // p ∉ Q}
  let R' := {r : P // r ∉ R}
  have hcard_le : Fintype.card P' ≤ Fintype.card R' := by
    have hP' : Fintype.card P' = Fintype.card P - Q.card := by
      simp [P', Fintype.card_subtype_compl]
    have hR' : Fintype.card R' = Fintype.card P - R.card := by
      simp [R', Fintype.card_subtype_compl]
    omega
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  have hsub_J' : ∀ p' : P', Astar.bundle (σ p').1 ⊆ J' := by
    intro p' j hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjU ↦ ?_⟩
    obtain ⟨r, hrR, hjr⟩ := Finset.mem_biUnion.mp (hcover hjU)
    exact (σ p').2 ((Astar.eq_of_mem_bundle hj hjr) ▸ hrR)
  let Astar' : PartialAllocation P' {j : J // j ∈ J'} :=
    { bundle := fun p' ↦ (Astar.bundle (σ p').1).attach.map
        ⟨fun (x : {j : J // j ∈ Astar.bundle (σ p').1}) ↦
            (⟨x.1, hsub_J' p' x.2⟩ : {j : J // j ∈ J'}),
          fun a b h ↦ Subtype.ext (congrArg (fun z : {j : J // j ∈ J'} ↦ z.1) h)⟩
      pairwiseDisjoint := by
        intro p₁ p₂ hne
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_map] at hx₁ hx₂
        obtain ⟨a, _, ha⟩ := hx₁
        obtain ⟨b, _, hb⟩ := hx₂
        have hval : a.1 = b.1 := (congrArg Subtype.val ha).trans (congrArg Subtype.val hb).symm
        have hpeq : (σ p₁).1 = (σ p₂).1 := Astar.eq_of_mem_bundle a.2 (hval ▸ b.2)
        exact hne (σ.injective (Subtype.ext hpeq)) }
  have hAstar'_val : ∀ p' : P', V ≤ restrictVal f J' (Astar'.bundle p') := by
    intro p'
    rw [restrictVal_eq_val_image]
    have himg : (Astar'.bundle p').image Subtype.val = Astar.bundle (σ p').1 := by
      ext j
      simp only [Astar', Finset.mem_image, Finset.mem_map, Subtype.exists]
      constructor
      · rintro ⟨x, _, ⟨y, hy, _, heq⟩, rfl⟩
        cases heq
        exact hy
      · intro hj
        exact ⟨j, hsub_J' p' hj, ⟨j, hj, Finset.mem_attach _ _, rfl⟩, rfl⟩
    rw [himg]
    exact hAstar (σ p').1
  obtain ⟨T', hT'_bundle⟩ := restrictGreedyTrace T hq (Q := Q)
  have hq'_lt : restrictVal f J' (T'.toAllocation.bundle ⟨q, hqQ⟩) < τ := by
    rw [restrictVal_eq_val_image, hT'_bundle ⟨q, hqQ⟩]
    exact hq
  exact hmin.2 Q U hQne ⟨Astar', T', ⟨q, hqQ⟩, hAstar'_val, hq'_lt⟩

end BiggerSubset

/-! ### Lemma 3.7 (`lem:hall`) via Hall's Marriage Theorem -/

section HallLemma

/-- Lemma 3.7 (`lem:hall`, `main.tex:418-430`): if `Astar` is complete, `A.bundle q` is nonempty,
and every nonempty `Q ⊆ P \ {q}` requires strictly more than `|Q|` optimal bundles to cover
`⋃_{p ∈ Q} A_p`, then there is a permutation `φ : Equiv.Perm P` with `A_p ∩ A*_{φ(p)} ≠ ∅` for
every `p : P`. -/
theorem lem_hall {P J : Type*} [Finite P] [DecidableEq J]
    {A Astar : PartialAllocation P J} {q : P}
    (hAstar_comp : Astar.IsComplete) (hq_ne : (A.bundle q).Nonempty)
    (hbigger : ∀ (Q R : Finset P), Q.Nonempty → q ∉ Q →
      Q.biUnion A.bundle ⊆ R.biUnion Astar.bundle → Q.card < R.card) :
    ∃ φ : Equiv.Perm P, ∀ p : P, (A.bundle p ∩ Astar.bundle (φ p)).Nonempty := by
  classical
  have _ : Fintype P := Fintype.ofFinite P
  let N : P → Finset P := fun p ↦
    Finset.univ.filter fun r ↦ (A.bundle p ∩ Astar.bundle r).Nonempty
  have hhall : ∀ Q : Finset P, Q.card ≤ (Q.biUnion N).card := by
    intro Q
    by_cases hQ : Q.Nonempty
    · by_cases hqQ : q ∈ Q
      · by_cases hQ_eq : Q = {q}
        · subst hQ_eq
          obtain ⟨j, hj⟩ := hq_ne
          obtain ⟨r, hr⟩ := PartialAllocation.isComplete_iff.mp hAstar_comp j
          have hrN : r ∈ ({q} : Finset P).biUnion N := by
            rw [Finset.singleton_biUnion]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨j, Finset.mem_inter.mpr ⟨hj, hr⟩⟩⟩
          simpa using Finset.card_pos.mpr ⟨r, hrN⟩
        · let Q' := Q.erase q
          have hQ'_ne : Q'.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            exact hQ_eq (Finset.eq_singleton_iff_unique_mem.mpr ⟨hqQ, fun x hx ↦ by
              by_contra hne
              have : x ∈ Q' := Finset.mem_erase.mpr ⟨hne, hx⟩
              rw [hempty] at this
              exact Finset.notMem_empty _ this⟩)
          have hqQ' : q ∉ Q' := Finset.notMem_erase q Q
          have hcov : Q'.biUnion A.bundle ⊆ (Q'.biUnion N).biUnion Astar.bundle := by
            intro j hj
            obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.mp hj
            obtain ⟨r, hr⟩ := PartialAllocation.isComplete_iff.mp hAstar_comp j
            refine Finset.mem_biUnion.mpr ⟨r, ?_, hr⟩
            refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨j, Finset.mem_inter.mpr ⟨hjp, hr⟩⟩⟩
          have hlt : Q'.card < (Q'.biUnion N).card := hbigger Q' (Q'.biUnion N) hQ'_ne hqQ' hcov
          have hsub : Q'.biUnion N ⊆ Q.biUnion N :=
            Finset.biUnion_subset_biUnion_of_subset_left N (Finset.erase_subset q Q)
          have hcardQ : Q.card = Q'.card + 1 := (Finset.card_erase_add_one hqQ).symm
          have hle : (Q'.biUnion N).card ≤ (Q.biUnion N).card := Finset.card_le_card hsub
          omega
      · have hcov : Q.biUnion A.bundle ⊆ (Q.biUnion N).biUnion Astar.bundle := by
          intro j hj
          obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.mp hj
          obtain ⟨r, hr⟩ := PartialAllocation.isComplete_iff.mp hAstar_comp j
          refine Finset.mem_biUnion.mpr ⟨r, ?_, hr⟩
          refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨j, Finset.mem_inter.mpr ⟨hjp, hr⟩⟩⟩
        exact Nat.le_of_lt (hbigger Q (Q.biUnion N) hQ hqQ hcov)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hQ]
      simp
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hhall
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), fun p ↦ ?_⟩
  exact (Finset.mem_filter.mp (hgmem p)).2

end HallLemma

/-! ### Reallocation Digraph, Big/Small Players, and `obs:exactly-two` -/

section ReallocationGraph

variable {P J : Type*} [DecidableEq J]

/-- Items transferred from player `p` to player `r` when moving from `A` to `Astar`:
`A_{p → r} := A_p ∩ A*_r` (`main.tex:432`). -/
@[expose] def reallocSet (A Astar : PartialAllocation P J) (p r : P) : Finset J :=
  A.bundle p ∩ Astar.bundle r

/-- Membership characterization of `reallocSet`. -/
theorem mem_reallocSet {A Astar : PartialAllocation P J} {p r : P} {j : J} :
    j ∈ reallocSet A Astar p r ↔ j ∈ A.bundle p ∧ j ∈ Astar.bundle r := by
  simp [reallocSet]

/-- Directed arc `(p, r) ∈ E` in the reallocation digraph iff `A_{p → r} ≠ ∅` (`main.tex:433`). -/
def reallocEdge (A Astar : PartialAllocation P J) (p r : P) : Prop :=
  (reallocSet A Astar p r).Nonempty

/-- Set `V_p` of items reallocated to player `p` from other players (`main.tex:510`, `540`):
when `A` is complete, `V_p = A*_p \ A_p`. -/
@[expose] def incomingItems (A Astar : PartialAllocation P J) (p : P) : Finset J :=
  Astar.bundle p \ A.bundle p

/-- Set `W_p` of items reallocated from player `p` to other players (`main.tex:510`, `518`, `540`):
when `Astar` is complete, `W_p = A_p \ A*_p`. -/
@[expose] def outgoingItems (A Astar : PartialAllocation P J) (p : P) : Finset J :=
  A.bundle p \ Astar.bundle p

theorem incomingItems_eq_biUnion [Fintype P] [DecidableEq P] {A Astar : PartialAllocation P J}
    (hA : A.IsComplete) (p : P) :
    incomingItems A Astar p =
      (Finset.univ.erase p).biUnion fun r ↦ reallocSet A Astar r p := by
  ext j
  simp only [incomingItems, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase,
    Finset.mem_univ, and_true, reallocSet, Finset.mem_inter]
  constructor
  · rintro ⟨hjAstar, hjnotA⟩
    obtain ⟨r, hjr⟩ := PartialAllocation.isComplete_iff.mp hA j
    exact ⟨r, fun h ↦ hjnotA (h ▸ hjr), hjr, hjAstar⟩
  · rintro ⟨r, hrp, hjr, hjAstar⟩
    exact ⟨hjAstar, fun hjp ↦ hrp (A.eq_of_mem_bundle hjr hjp)⟩

theorem outgoingItems_eq_biUnion [Fintype P] [DecidableEq P] {A Astar : PartialAllocation P J}
    (hAstar : Astar.IsComplete) (p : P) :
    outgoingItems A Astar p =
      (Finset.univ.erase p).biUnion fun r ↦ reallocSet A Astar p r := by
  ext j
  simp only [outgoingItems, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase,
    Finset.mem_univ, and_true, reallocSet, Finset.mem_inter]
  constructor
  · rintro ⟨hjA, hjnotAstar⟩
    obtain ⟨r, hjr⟩ := PartialAllocation.isComplete_iff.mp hAstar j
    exact ⟨r, fun h ↦ hjnotAstar (h ▸ hjr), hjA, hjr⟩
  · rintro ⟨r, hrp, hjA, hjr⟩
    exact ⟨hjA, fun hjp ↦ hrp (Astar.eq_of_mem_bundle hjr hjp)⟩

end ReallocationGraph

section BigSmallPartition

variable {P J : Type*} [Fintype P]

/-- The set `B` of big players: `f (A_p) > 2 * τ - β` (equals `4 - β` at `τ = 2`,
`main.tex:436`). -/
noncomputable def bigPlayers (f : Finset J → ℝ) (A : PartialAllocation P J)
    (τ β : ℝ) : Finset P := by
  classical
  exact Finset.univ.filter fun p ↦ 2 * τ - β < f (A.bundle p)

/-- The set `S` of small players: `f (A_p) ≤ 2 * τ - β` (equals `4 - β` at `τ = 2`,
`main.tex:437`). -/
noncomputable def smallPlayers (f : Finset J → ℝ) (A : PartialAllocation P J)
    (τ β : ℝ) : Finset P := by
  classical
  exact Finset.univ.filter fun p ↦ f (A.bundle p) ≤ 2 * τ - β

theorem mem_bigPlayers {f : Finset J → ℝ} {A : PartialAllocation P J}
    {τ β : ℝ} {p : P} :
    p ∈ bigPlayers f A τ β ↔ 2 * τ - β < f (A.bundle p) := by
  classical
  simp [bigPlayers]

theorem mem_smallPlayers {f : Finset J → ℝ} {A : PartialAllocation P J}
    {τ β : ℝ} {p : P} :
    p ∈ smallPlayers f A τ β ↔ f (A.bundle p) ≤ 2 * τ - β := by
  classical
  simp [smallPlayers]

theorem disjoint_bigPlayers_smallPlayers (f : Finset J → ℝ)
    (A : PartialAllocation P J) (τ β : ℝ) :
    Disjoint (bigPlayers f A τ β) (smallPlayers f A τ β) := by
  rw [Finset.disjoint_left]
  intro p hB hS
  linarith [mem_bigPlayers.mp hB, mem_smallPlayers.mp hS]

theorem bigPlayers_union_smallPlayers [DecidableEq P] (f : Finset J → ℝ)
    (A : PartialAllocation P J) (τ β : ℝ) :
    bigPlayers f A τ β ∪ smallPlayers f A τ β = Finset.univ := by
  ext p
  simp only [Finset.mem_union, mem_bigPlayers, mem_smallPlayers, Finset.mem_univ, iff_true]
  exact lt_or_ge _ _

/-- Observation 3.8 (`obs:exactly-two`, `main.tex:441-449`): if every singleton satisfies `f {j}
< τ`,
then every big player `p ∈ B` (with `f (A_p) > 2 * τ - β`) receives exactly `2` items. -/
theorem obs_exactly_two [DecidableEq P] [DecidableEq J] {f : Finset J → ℝ} {τ : ℝ} {k : ℕ}
    (T : GreedyTrace P J f τ k) (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0)
    (hsmall : ∀ j : J, f {j} < τ) {p : P}
    (hpB : p ∈ bigPlayers f T.toAllocation τ (maxPhase2Margin T)) :
    (T.toAllocation.bundle p).card = 2 := by
  have hgt : 2 * τ - maxPhase2Margin T < f (T.toAllocation.bundle p) := mem_bigPlayers.mp hpB
  have hβ_le_init : maxPhase2Margin T ≤ f {T.init p} :=
    maxPhase2Margin_le_init_val T hf hmono h0 p
  have hβ_lt_τ : maxPhase2Margin T < τ := lt_of_le_of_lt hβ_le_init (hsmall (T.init p))
  have hcard_ge1 : 1 ≤ (T.toAllocation.bundle p).card :=
    Finset.card_pos.mpr ⟨T.init p, T.init_mem_bundle p⟩
  have hne1 : (T.toAllocation.bundle p).card ≠ 1 := by
    intro h1
    have hEq : T.toAllocation.bundle p = {T.init p} :=
      (Finset.card_eq_one.mp h1).elim fun j hj ↦ by
        have hmem := T.init_mem_bundle p
        rw [hj, Finset.mem_singleton] at hmem
        rw [hj, hmem]
    rw [hEq] at hgt
    linarith [hsmall (T.init p)]
  have hnot_ge3 : ¬ (3 ≤ (T.toAllocation.bundle p).card) := by
    intro h3
    have hsum := (player_card_ge_three_margins T hf hmono h0 h3).2
    have htele : f (T.toAllocation.bundle p) =
        f {T.init p} + ∑ j ∈ (T.toAllocation.bundle p).erase (T.init p),
          marginalGain f (T.beforeBundle p j) j := by
      rw [← T.sum_marginalGain_beforeBundle h0 p,
        ← Finset.add_sum_erase _ _ (T.init_mem_bundle p),
        T.beforeBundle_init, marginalGain_empty_of_map_empty h0]
    linarith
  omega

end BigSmallPartition

/-! ### Lemmas 3.10 and 3.11 (`lem:give-at-most-two`, `lem:no-more-than-it-gets`) -/

section GiveAndReceive

variable {P J : Type*} [Fintype P] [DecidableEq P] [DecidableEq J]
  {f : Finset J → ℝ} {τ : ℝ} {k : ℕ}

/-- Lemma 3.10 (`lem:give-at-most-two`, `main.tex:511-530`): if `f (A_q) < τ`, `0 < τ`, and
player `p` retains at least one item `k ∈ A_p ∩ A*_p`, then the sum of marginal gains (wrt `A_q`)
of all items reallocated from `p` satisfies `∑ j ∈ W_p, Δ_f(j | A_q) < τ`. -/
theorem lem_give_at_most_two (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) (hτ : 0 < τ) {Astar : PartialAllocation P J}
    {q p : P} (hq : f (T.toAllocation.bundle q) < τ)
    (hfixed : (T.toAllocation.bundle p ∩ Astar.bundle p).Nonempty) :
    ∑ j ∈ outgoingItems T.toAllocation Astar p,
        marginalGain f (T.toAllocation.bundle q) j < τ := by
  obtain ⟨k0, hk0⟩ := hfixed
  have hk0_A : k0 ∈ T.toAllocation.bundle p := (Finset.mem_inter.mp hk0).1
  have hk0_Astar : k0 ∈ Astar.bundle p := (Finset.mem_inter.mp hk0).2
  have hsubW : outgoingItems T.toAllocation Astar p ⊆ (T.toAllocation.bundle p).erase k0 := by
    intro j hj
    have hjA := (Finset.mem_sdiff.mp hj).1
    have hjnotAstar := (Finset.mem_sdiff.mp hj).2
    exact Finset.mem_erase.mpr ⟨fun h ↦ hjnotAstar (h ▸ hk0_Astar), hjA⟩
  have hnonneg : ∀ j : J, 0 ≤ marginalGain f (T.toAllocation.bundle q) j :=
    fun j ↦ marginalGain_nonneg_of_monotone hmono _ j
  have hW_le : ∑ j ∈ outgoingItems T.toAllocation Astar p,
        marginalGain f (T.toAllocation.bundle q) j ≤
      ∑ j ∈ (T.toAllocation.bundle p).erase k0,
        marginalGain f (T.toAllocation.bundle q) j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubW fun j _ _ ↦ hnonneg j
  by_cases hcard2 : 2 ≤ (T.toAllocation.bundle p).card
  · obtain ⟨tLast, htLast_p, htLast_max⟩ := T.exists_last_step_of_card_ge_two hcard2
    let ℓ := T.steps[tLast.1].1
    have hℓ_mem : ℓ ∈ T.toAllocation.bundle p :=
      T.mem_bundle_iff.mpr (Or.inr ⟨tLast, by cases h : T.steps[tLast.1]; simp_all [ℓ]⟩)
    have hbef_last : bundleAt T.init T.steps tLast.1 p = (T.toAllocation.bundle p).erase ℓ :=
      T.bundleAt_last_step_eq_erase htLast_p htLast_max
    have hval_erase_lt : f ((T.toAllocation.bundle p).erase ℓ) < τ := by
      rw [← hbef_last]
      have h := T.step_elig tLast
      rwa [htLast_p] at h
    have hsum_erase_eq : ∑ j ∈ (T.toAllocation.bundle p).erase ℓ,
        marginalGain f (T.beforeBundle p j) j = f ((T.toAllocation.bundle p).erase ℓ) := by
      rw [← hbef_last]
      exact T.sum_marginalGain_bundleAt h0 p tLast.1 (Nat.le_of_lt tLast.2)
    by_cases hkℓ : k0 = ℓ
    · rw [hkℓ] at hW_le
      calc ∑ j ∈ outgoingItems T.toAllocation Astar p,
              marginalGain f (T.toAllocation.bundle q) j
          ≤ ∑ j ∈ (T.toAllocation.bundle p).erase ℓ,
              marginalGain f (T.toAllocation.bundle q) j := hW_le
        _ ≤ ∑ j ∈ (T.toAllocation.bundle p).erase ℓ,
              marginalGain f (T.beforeBundle p j) j :=
            Finset.sum_le_sum fun j hj ↦
              T.marginalGain_le_beforeBundle hf hmono hq (Finset.mem_of_mem_erase hj)
        _ = f ((T.toAllocation.bundle p).erase ℓ) := hsum_erase_eq
        _ < τ := hval_erase_lt
    · -- `k0 ≠ ℓ`: bound `Δ_f(ℓ | A_q) ≤ Δ_f(k0 | A_p^{(k0)})` via greedy optimality at `k0`.
      have hℓ_le_k0 : marginalGain f (T.toAllocation.bundle q) ℓ ≤
          marginalGain f (T.beforeBundle p k0) k0 := by
        have hstep1 : marginalGain f (T.toAllocation.bundle q) ℓ ≤
            marginalGain f (T.beforeBundle p ℓ) ℓ :=
          T.marginalGain_le_beforeBundle hf hmono hq hℓ_mem
        have hbef_ℓ : T.beforeBundle p ℓ = bundleAt T.init T.steps tLast.1 p := by
          have h := T.beforeBundle_step tLast
          rwa [htLast_p] at h
        rw [hbef_ℓ] at hstep1
        rcases T.mem_bundle_iff.mp hk0_A with rfl | ⟨tk, htk⟩
        · rw [T.beforeBundle_init, marginalGain_empty_of_map_empty h0]
          have h1 : marginalGain f (bundleAt T.init T.steps tLast.1 p) ℓ ≤ f {ℓ} := by
            have := hf.marginalGain_le_of_monotone hmono ℓ
              (Finset.empty_subset (bundleAt T.init T.steps tLast.1 p))
            rwa [marginalGain_empty_of_map_empty h0] at this
          have hℓ_not_init : ℓ ∉ Finset.univ.image T.init := fun hmem ↦ by
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
            exact T.step_ne_init tLast r hr.symm
          exact hstep1.trans (h1.trans (T.init_top p ℓ hℓ_not_init))
        · have htk_j : T.steps[tk.1].1 = k0 := congrArg Prod.fst htk
          have htk_p : T.steps[tk.1].2 = p := congrArg Prod.snd htk
          have hbef_k : T.beforeBundle p k0 = bundleAt T.init T.steps tk.1 p := by
            have h := T.beforeBundle_step tk
            rwa [htk_j, htk_p] at h
          rw [hbef_k]
          have htk_le : tk.1 ≤ tLast.1 := htLast_max tk htk_p
          have htk_lt : tk.1 < tLast.1 := by
            refine lt_of_le_of_ne htk_le fun heq ↦ hkℓ ?_
            have : tk = tLast := Fin.ext heq
            rw [← htk_j, this]
          have hsub_k : bundleAt T.init T.steps tk.1 p ⊆ bundleAt T.init T.steps tLast.1 p :=
            bundleAt_mono T.init T.steps (Nat.le_of_lt htk_lt) p
          have hsubmod : marginalGain f (bundleAt T.init T.steps tLast.1 p) ℓ ≤
              marginalGain f (bundleAt T.init T.steps tk.1 p) ℓ :=
            hf.marginalGain_le_of_monotone hmono ℓ hsub_k
          have hℓ_fresh_k : ℓ ∉ allocatedAt T.init T.steps tk.1 := fun hmem ↦
            T.step_fresh tLast (allocatedAt_mono T.init T.steps (Nat.le_of_lt htk_lt) hmem)
          have hpk_elig : f (bundleAt T.init T.steps tk.1 p) < τ := by
            have h := T.step_elig tk
            rwa [htk_p] at h
          have hmax_k : marginalGain f (bundleAt T.init T.steps tk.1 p) ℓ ≤
              marginalGain f (bundleAt T.init T.steps tk.1 p) k0 := by
            have h := T.step_max tk ℓ p hℓ_fresh_k hpk_elig
            rwa [htk_j, htk_p] at h
          exact hstep1.trans (hsubmod.trans hmax_k)
      have hℓ_in_er_k : ℓ ∈ (T.toAllocation.bundle p).erase k0 :=
        Finset.mem_erase.mpr ⟨Ne.symm hkℓ, hℓ_mem⟩
      have hk_in_er_ℓ : k0 ∈ (T.toAllocation.bundle p).erase ℓ :=
        Finset.mem_erase.mpr ⟨hkℓ, hk0_A⟩
      have her_comm : ((T.toAllocation.bundle p).erase k0).erase ℓ =
          ((T.toAllocation.bundle p).erase ℓ).erase k0 :=
        Finset.erase_right_comm
      calc ∑ j ∈ outgoingItems T.toAllocation Astar p,
              marginalGain f (T.toAllocation.bundle q) j
          ≤ ∑ j ∈ (T.toAllocation.bundle p).erase k0,
              marginalGain f (T.toAllocation.bundle q) j := hW_le
        _ = marginalGain f (T.toAllocation.bundle q) ℓ +
              ∑ j ∈ ((T.toAllocation.bundle p).erase k0).erase ℓ,
                marginalGain f (T.toAllocation.bundle q) j :=
            (Finset.add_sum_erase _ _ hℓ_in_er_k).symm
        _ ≤ marginalGain f (T.beforeBundle p k0) k0 +
              ∑ j ∈ ((T.toAllocation.bundle p).erase ℓ).erase k0,
                marginalGain f (T.beforeBundle p j) j := by
            rw [her_comm]
            refine add_le_add hℓ_le_k0 (Finset.sum_le_sum fun j hj ↦ ?_)
            exact T.marginalGain_le_beforeBundle hf hmono hq
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
        _ = ∑ j ∈ (T.toAllocation.bundle p).erase ℓ,
              marginalGain f (T.beforeBundle p j) j :=
            Finset.add_sum_erase ((T.toAllocation.bundle p).erase ℓ)
              (fun j ↦ marginalGain f (T.beforeBundle p j) j) hk_in_er_ℓ
        _ = f ((T.toAllocation.bundle p).erase ℓ) := hsum_erase_eq
        _ < τ := hval_erase_lt
  · -- `|A_p| = 1`: `A_p \ {k0} = ∅`, so `∑_{W_p} = 0 < τ`.
    have hcard1 : (T.toAllocation.bundle p).card = 1 := by
      have hge1 : 1 ≤ (T.toAllocation.bundle p).card := Finset.card_pos.mpr ⟨k0, hk0_A⟩
      omega
    have her_empty : (T.toAllocation.bundle p).erase k0 = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hk0_A, hcard1]
    rw [her_empty, Finset.sum_empty] at hW_le
    exact lt_of_le_of_lt hW_le hτ

/-- Lemma 3.11 (`lem:no-more-than-it-gets`, `main.tex:532-543`): for any player `p`,
`∑ j ∈ V_p, Δ_f(j | A_q) ≥ (V - τ) + ∑ j ∈ W_p, Δ_f(j | A_q) - f (A_p)` (equals `3 + ...` when
`V = 5, τ = 2`). -/
theorem lem_no_more_than_it_gets (T : GreedyTrace P J f τ k) (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) {Astar : PartialAllocation P J} {V : ℝ}
    {q p : P} (hq : f (T.toAllocation.bundle q) < τ) (hV : V ≤ f (Astar.bundle p)) :
    (V - τ) + ∑ j ∈ outgoingItems T.toAllocation Astar p,
        marginalGain f (T.toAllocation.bundle q) j - f (T.toAllocation.bundle p) ≤
      ∑ j ∈ incomingItems T.toAllocation Astar p,
        marginalGain f (T.toAllocation.bundle q) j := by
  let d : J → ℝ := fun j ↦ marginalGain f (T.toAllocation.bundle q) j
  have h1 : V - τ ≤ ∑ j ∈ Astar.bundle p, d j := by
    have hsub := val_sub_le_sum_marginalGain hf hmono (Astar.bundle p) (T.toAllocation.bundle q)
    linarith
  have h2 : ∑ j ∈ T.toAllocation.bundle p, d j ≤ f (T.toAllocation.bundle p) :=
    T.sum_marginalGain_bundle_le hf hmono h0 hq p
  have hAstar_split : ∑ j ∈ Astar.bundle p, d j =
      ∑ j ∈ incomingItems T.toAllocation Astar p, d j +
        ∑ j ∈ T.toAllocation.bundle p ∩ Astar.bundle p, d j := by
    have h := Finset.sum_sdiff (s₁ := T.toAllocation.bundle p ∩ Astar.bundle p)
      (s₂ := Astar.bundle p) (f := d) Finset.inter_subset_right
    have hsdiff : Astar.bundle p \ (T.toAllocation.bundle p ∩ Astar.bundle p) =
        incomingItems T.toAllocation Astar p := by
      ext j; simp [incomingItems]
    rw [hsdiff] at h
    exact h.symm
  have hA_split : ∑ j ∈ T.toAllocation.bundle p, d j =
      ∑ j ∈ outgoingItems T.toAllocation Astar p, d j +
        ∑ j ∈ T.toAllocation.bundle p ∩ Astar.bundle p, d j := by
    have h := Finset.sum_sdiff (s₁ := T.toAllocation.bundle p ∩ Astar.bundle p)
      (s₂ := T.toAllocation.bundle p) (f := d) Finset.inter_subset_left
    have hsdiff : T.toAllocation.bundle p \ (T.toAllocation.bundle p ∩ Astar.bundle p) =
        outgoingItems T.toAllocation Astar p := by
      ext j; simp [outgoingItems]
    rw [hsdiff] at h
    exact h.symm
  linarith

end GiveAndReceive

/-! ### Lemma 3.12 (`lem:small-geq-big`) and Final Average Bound (`main.tex:544-593`) -/

section SmallGeqBig

variable {P J : Type*} [Fintype P]

/-- Net reallocation imbalance `g(p) := ∑_{j ∈ W_p} Δ_f(j | Q) - ∑_{j ∈ V_p} Δ_f(j | Q)`
(`main.tex:551`). -/
def reallocImbalance [DecidableEq J] (f : Finset J → ℝ) (Q : Finset J)
    (A Astar : PartialAllocation P J) (p : P) : ℝ :=
  ∑ j ∈ outgoingItems A Astar p, marginalGain f Q j -
    ∑ j ∈ incomingItems A Astar p, marginalGain f Q j

/-- Conservation identity (`main.tex:552`): when `A` and `Astar` are complete,
`∑ p : P, g(p) = 0`. -/
theorem sum_reallocImbalance_eq_zero [DecidableEq J] (f : Finset J → ℝ) (Q : Finset J)
    {A Astar : PartialAllocation P J} (hA : A.IsComplete) (hAstar : Astar.IsComplete) :
    ∑ p : P, reallocImbalance f Q A Astar p = 0 := by
  classical
  let d : J → ℝ := fun j ↦ marginalGain f Q j
  have hW : ∑ p : P, ∑ j ∈ outgoingItems A Astar p, d j =
      ∑ p : P, ∑ r ∈ Finset.univ.erase p, ∑ j ∈ reallocSet A Astar p r, d j := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [outgoingItems_eq_biUnion hAstar p, Finset.sum_biUnion]
    intro r₁ _ r₂ _ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (Astar.pairwiseDisjoint hne)
  have hV : ∑ p : P, ∑ j ∈ incomingItems A Astar p, d j =
      ∑ p : P, ∑ r ∈ Finset.univ.erase p, ∑ j ∈ reallocSet A Astar r p, d j := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [incomingItems_eq_biUnion hA p, Finset.sum_biUnion]
    intro r₁ _ r₂ _ hne
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (A.pairwiseDisjoint hne)
  have hswap :
      ∑ p : P, ∑ r ∈ Finset.univ.erase p, ∑ j ∈ reallocSet A Astar p r, d j =
        ∑ p : P, ∑ r ∈ Finset.univ.erase p, ∑ j ∈ reallocSet A Astar r p, d j := by
    have hL : ∀ p : P, ∑ r ∈ Finset.univ.erase p, ∑ j ∈ reallocSet A Astar p r, d j =
        ∑ r : P, if r ≠ p then ∑ j ∈ reallocSet A Astar p r, d j else 0 := fun p ↦ by
      rw [← Finset.sum_filter]
      congr 1
      ext r
      simp
    have hR : ∀ p : P, ∑ r ∈ Finset.univ.erase p, ∑ j ∈ reallocSet A Astar r p, d j =
        ∑ r : P, if r ≠ p then ∑ j ∈ reallocSet A Astar r p, d j else 0 := fun p ↦ by
      rw [← Finset.sum_filter]
      congr 1
      ext r
      simp
    simp_rw [hL, hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : r = p
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [reallocImbalance, Finset.sum_sub_distrib]
  change (∑ p : P, ∑ j ∈ outgoingItems A Astar p, d j) -
    (∑ p : P, ∑ j ∈ incomingItems A Astar p, d j) = 0
  rw [hW, hV, hswap, sub_self]

/-- Core charging argument of Lemma 3.12 (`lem:small-geq-big`, `main.tex:544-583`), generalizing
Case 3 cleanly to arbitrary incoming degree `k ≥ 2`: if `B` and `S` partition `P`, every `b ∈ B`
maps to a small recipient `dest b ∈ S`, and the charging inequalities hold under `0 ≤ τ`,
`5 * τ ≤ 2 * V`, and `3 * τ - V ≤ β`, then no small player receives from two or more big players
(`S_{≥ 2} = ∅`), and consequently `|B| ≤ |S|`. -/
theorem lem_small_geq_big_charging [DecidableEq P] {B S : Finset P} {dest : P → P} {g w : P → ℝ}
    {V τ β : ℝ} (hdisj : Disjoint B S) (hcover : B ∪ S = Finset.univ)
    (hdest : ∀ b ∈ B, dest b ∈ S) (hsum_nonneg : 0 ≤ ∑ p : P, g p)
    (hτ : 0 ≤ τ) (hratio : 5 * τ ≤ 2 * V) (hβ : 3 * τ - V ≤ β)
    (hgs : ∀ s ∈ S, g s ≤ 3 * τ - V - β)
    (hgb1 : ∀ b ∈ B, g b ≤ 2 * τ - V + β)
    (hgb2 : ∀ b ∈ B, g b ≤ w b - (V - 2 * τ))
    (hgs_lt : ∀ s ∈ S, g s < τ - ∑ b ∈ B.filter (fun b ↦ dest b = s), w b) :
    (∀ s ∈ S, (B.filter (fun b ↦ dest b = s)).card ≤ 1) ∧ B.card ≤ S.card := by
  let fiber : P → Finset P := fun s ↦ B.filter (fun b ↦ dest b = s)
  let block : P → ℝ := fun s ↦ g s + ∑ b ∈ fiber s, g b
  have hB_fiber : ∑ b ∈ B, g b = ∑ s ∈ S, ∑ b ∈ fiber s, g b :=
    (Finset.sum_fiberwise_of_maps_to hdest g).symm
  have hsum_blocks : ∑ p : P, g p = ∑ s ∈ S, block s := by
    rw [← hcover, Finset.sum_union hdisj, hB_fiber, add_comm, ← Finset.sum_add_distrib]
  have hblock_ge2_lt : ∀ s ∈ S, 2 ≤ (fiber s).card → block s < 0 := by
    intro s hs hge2
    have hsum_gb : ∑ b ∈ fiber s, g b ≤
        (∑ b ∈ fiber s, w b) - ((fiber s).card : ℝ) * (V - 2 * τ) := by
      calc ∑ b ∈ fiber s, g b
          ≤ ∑ b ∈ fiber s, (w b - (V - 2 * τ)) :=
            Finset.sum_le_sum fun b hb ↦ hgb2 b (Finset.mem_filter.mp hb).1
        _ = (∑ b ∈ fiber s, w b) - ((fiber s).card : ℝ) * (V - 2 * τ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hgs_bound := hgs_lt s hs
    have hV2τ : 0 ≤ V - 2 * τ := by linarith
    have hk_real : (2 : ℝ) ≤ ((fiber s).card : ℝ) := by exact_mod_cast hge2
    have hmul : 2 * (V - 2 * τ) ≤ ((fiber s).card : ℝ) * (V - 2 * τ) :=
      mul_le_mul_of_nonneg_right hk_real hV2τ
    dsimp only [block]
    linarith
  have hblock_le : ∀ s ∈ S, block s ≤ 0 := by
    intro s hs
    by_cases h0 : (fiber s).card = 0
    · have hempty : fiber s = ∅ := Finset.card_eq_zero.mp h0
      simp only [block, hempty, Finset.sum_empty, add_zero]
      linarith [hgs s hs]
    · by_cases h1 : (fiber s).card = 1
      · obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h1
        have hbB : b ∈ B := (Finset.mem_filter.mp (hb_eq ▸ Finset.mem_singleton_self b)).1
        simp only [block, hb_eq, Finset.sum_singleton]
        linarith [hgs s hs, hgb1 b hbB]
      · exact le_of_lt (hblock_ge2_lt s hs (by omega))
  have hfiber_le1 : ∀ s ∈ S, (fiber s).card ≤ 1 := by
    intro s hs
    by_contra hgt1
    have hblock_lt : block s < 0 := hblock_ge2_lt s hs (by omega)
    have hsum_lt : ∑ t ∈ S, block t < 0 := by
      rw [← Finset.add_sum_erase _ _ hs]
      have hrest : ∑ t ∈ S.erase s, block t ≤ 0 :=
        Finset.sum_nonpos fun t ht ↦ hblock_le t (Finset.mem_of_mem_erase ht)
      linarith
    linarith
  have hcard : B.card ≤ S.card := by
    have hfib_card : B.card = ∑ s ∈ S, (fiber s).card := by
      simpa [fiber] using (Finset.card_eq_sum_card_fiberwise hdest)
    rw [hfib_card]
    calc ∑ s ∈ S, (fiber s).card ≤ ∑ _s ∈ S, 1 :=
          Finset.sum_le_sum fun s hs ↦ hfiber_le1 s hs
      _ = S.card := by simp
  exact ⟨hfiber_le1, hcard⟩

/-- Lemma 3.12 (`lem:small-geq-big`, `main.tex:544-583`) on a reallocation digraph: given complete
allocations `A, Astar`, reference bundle `Q` with `f Q ≤ τ`, and the structural properties
established by `lem:hall`, `obs:exactly-two`, `lem:no-edge`, `lem:give-at-most-two`, and
`lem:no-more-than-it-gets`, we have `|B| ≤ |S|`. -/
theorem lem_small_geq_big [DecidableEq J] {f : Finset J → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (h0 : f ∅ = 0) {Q : Finset J} {A Astar : PartialAllocation P J}
    {V τ β : ℝ} (hA : A.IsComplete) (hAstar : Astar.IsComplete)
    (hτ : 0 ≤ τ) (hQ : f Q ≤ τ) (hV : ∀ p : P, V ≤ f (Astar.bundle p))
    (hratio : 5 * τ ≤ 2 * V) (hβ : 3 * τ - V ≤ β)
    (hdelta_le : ∀ p : P, ∑ j ∈ A.bundle p, marginalGain f Q j ≤ f (A.bundle p))
    (hgive : ∀ s ∈ smallPlayers f A τ β,
      ∑ j ∈ outgoingItems A Astar s, marginalGain f Q j < τ)
    (hbig_struct : ∀ b ∈ bigPlayers f A τ β,
      ∃ (xb yb : J) (s : P), s ∈ smallPlayers f A τ β ∧
        xb ≠ yb ∧ A.bundle b = {xb, yb} ∧ xb ∈ Astar.bundle b ∧ yb ∈ Astar.bundle s ∧
        f {xb} ≤ τ ∧ f (A.bundle b) ≤ τ + β) :
    (bigPlayers f A τ β).card ≤ (smallPlayers f A τ β).card := by
  classical
  let B := bigPlayers f A τ β
  let S := smallPlayers f A τ β
  let d : J → ℝ := fun j ↦ marginalGain f Q j
  let g : P → ℝ := fun p ↦ reallocImbalance f Q A Astar p
  let dest : P → P := fun b ↦
    if h : b ∈ B then (hbig_struct b h).choose_spec.choose_spec.choose else b
  let w : P → ℝ := fun b ↦
    if h : b ∈ B then d (hbig_struct b h).choose_spec.choose else 0
  have hdest_mem : ∀ b ∈ B, dest b ∈ S := by
    intro b hb
    simp only [dest, dite_eq_left_of_eq_true (eq_true hb)]
    exact (hbig_struct b hb).choose_spec.choose_spec.choose_spec.1
  have hgs : ∀ s ∈ S, g s ≤ 3 * τ - V - β := by
    intro s hs
    have hAs : f (A.bundle s) ≤ 2 * τ - β := mem_smallPlayers.mp hs
    have h1 : V - τ ≤ ∑ j ∈ Astar.bundle s, d j := by
      have hsub := val_sub_le_sum_marginalGain hf hmono (Astar.bundle s) Q
      linarith [hV s]
    have h2 : ∑ j ∈ A.bundle s, d j ≤ f (A.bundle s) := hdelta_le s
    have hAstar_split : ∑ j ∈ Astar.bundle s, d j =
        ∑ j ∈ incomingItems A Astar s, d j + ∑ j ∈ A.bundle s ∩ Astar.bundle s, d j := by
      have h := Finset.sum_sdiff (s₁ := A.bundle s ∩ Astar.bundle s)
        (s₂ := Astar.bundle s) (f := d) Finset.inter_subset_right
      have hsdiff : Astar.bundle s \ (A.bundle s ∩ Astar.bundle s) = incomingItems A Astar s := by
        ext j; simp [incomingItems]
      rw [hsdiff] at h
      exact h.symm
    have hA_split : ∑ j ∈ A.bundle s, d j =
        ∑ j ∈ outgoingItems A Astar s, d j + ∑ j ∈ A.bundle s ∩ Astar.bundle s, d j := by
      have h := Finset.sum_sdiff (s₁ := A.bundle s ∩ Astar.bundle s)
        (s₂ := A.bundle s) (f := d) Finset.inter_subset_left
      have hsdiff : A.bundle s \ (A.bundle s ∩ Astar.bundle s) = outgoingItems A Astar s := by
        ext j; simp [outgoingItems]
      rw [hsdiff] at h
      exact h.symm
    dsimp only [g, reallocImbalance]
    linarith
  have hgb1 : ∀ b ∈ B, g b ≤ 2 * τ - V + β := by
    intro b hb
    obtain ⟨xb, yb, s, _, _, _, _, _, _, hfb⟩ := hbig_struct b hb
    have h1 : V - τ ≤ ∑ j ∈ Astar.bundle b, d j := by
      have hsub := val_sub_le_sum_marginalGain hf hmono (Astar.bundle b) Q
      linarith [hV b]
    have h2 : ∑ j ∈ A.bundle b, d j ≤ f (A.bundle b) := hdelta_le b
    have hAstar_split : ∑ j ∈ Astar.bundle b, d j =
        ∑ j ∈ incomingItems A Astar b, d j + ∑ j ∈ A.bundle b ∩ Astar.bundle b, d j := by
      have h := Finset.sum_sdiff (s₁ := A.bundle b ∩ Astar.bundle b)
        (s₂ := Astar.bundle b) (f := d) Finset.inter_subset_right
      have hsdiff : Astar.bundle b \ (A.bundle b ∩ Astar.bundle b) = incomingItems A Astar b := by
        ext j; simp [incomingItems]
      rw [hsdiff] at h
      exact h.symm
    have hA_split : ∑ j ∈ A.bundle b, d j =
        ∑ j ∈ outgoingItems A Astar b, d j + ∑ j ∈ A.bundle b ∩ Astar.bundle b, d j := by
      have h := Finset.sum_sdiff (s₁ := A.bundle b ∩ Astar.bundle b)
        (s₂ := A.bundle b) (f := d) Finset.inter_subset_left
      have hsdiff : A.bundle b \ (A.bundle b ∩ Astar.bundle b) = outgoingItems A Astar b := by
        ext j; simp [outgoingItems]
      rw [hsdiff] at h
      exact h.symm
    dsimp only [g, reallocImbalance]
    linarith
  have hgb2 : ∀ b ∈ B, g b ≤ w b - (V - 2 * τ) := by
    intro b hb
    set xb := (hbig_struct b hb).choose
    set yb := (hbig_struct b hb).choose_spec.choose
    set s := (hbig_struct b hb).choose_spec.choose_spec.choose
    have spec := (hbig_struct b hb).choose_spec.choose_spec.choose_spec
    have hsS : s ∈ S := spec.1
    have hAb : A.bundle b = {xb, yb} := spec.2.2.1
    have hxb : xb ∈ Astar.bundle b := spec.2.2.2.1
    have hyb : yb ∈ Astar.bundle s := spec.2.2.2.2.1
    have hfxb : f {xb} ≤ τ := spec.2.2.2.2.2.1
    have hbs_ne : b ≠ s := fun h ↦
      Finset.disjoint_left.mp (disjoint_bigPlayers_smallPlayers f A τ β) hb (h ▸ hsS)
    have hyb_not_Ab : yb ∉ Astar.bundle b := fun h ↦
      hbs_ne (Astar.eq_of_mem_bundle h hyb)
    have hWb : outgoingItems A Astar b = {yb} := by
      ext j
      simp only [outgoingItems, Finset.mem_sdiff, hAb, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · exact absurd hxb hnot
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hyb_not_Ab⟩
    have hVb_union : Astar.bundle b ⊆ incomingItems A Astar b ∪ {xb} := by
      intro j hj
      by_cases hjA : j ∈ A.bundle b
      · rw [hAb] at hjA
        rcases Finset.mem_insert.mp hjA with rfl | hjy
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.mp hjy] at hj
          exact absurd hj hyb_not_Ab
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hjA⟩)
    have hVb_ge : V - 2 * τ ≤ ∑ j ∈ incomingItems A Astar b, d j := by
      have hsub1 : f (Astar.bundle b) - f ({xb} ∪ Q) ≤
          ∑ j ∈ incomingItems A Astar b, marginalGain f ({xb} ∪ Q) j := by
        have hmono_le : f (Astar.bundle b) ≤ f (({xb} ∪ Q) ∪ incomingItems A Astar b) :=
          hmono (hVb_union.trans (by
            intro j hj
            rcases Finset.mem_union.mp hj with h | h
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        have hsm := setMarginal_le_sum_marginalGain hf (incomingItems A Astar b) ({xb} ∪ Q)
        have hval := val_union_eq_add_setMarginal f ({xb} ∪ Q) (incomingItems A Astar b)
        linarith
      have hsub2 : ∑ j ∈ incomingItems A Astar b, marginalGain f ({xb} ∪ Q) j ≤
          ∑ j ∈ incomingItems A Astar b, d j :=
        Finset.sum_le_sum fun j _ ↦
          hf.marginalGain_le_of_monotone hmono j Finset.subset_union_right
      have hux : f ({xb} ∪ Q) ≤ f {xb} + f Q := val_union_le_add hf hmono h0 {xb} Q
      linarith [hV b]
    have hwb_eq : w b = d yb := by
      dsimp only [w]
      rw [dite_eq_left_of_eq_true (eq_true hb)]
    dsimp only [g, reallocImbalance]
    rw [hWb, Finset.sum_singleton, hwb_eq]
    linarith
  have hgs_lt : ∀ s ∈ S, g s < τ - ∑ b ∈ B.filter (fun b ↦ dest b = s), w b := by
    intro s hs
    let fib := B.filter (fun b ↦ dest b = s)
    let yOf : {b : P // b ∈ fib} → J := fun x ↦
      (hbig_struct x.1 (Finset.mem_filter.mp x.2).1).choose_spec.choose
    have hy_in_Ab : ∀ x : {b : P // b ∈ fib}, yOf x ∈ A.bundle x.1 := by
      intro x
      have hbB : x.1 ∈ B := (Finset.mem_filter.mp x.2).1
      have hspec := (hbig_struct x.1 hbB).choose_spec.choose_spec.choose_spec
      have hmem : yOf x ∈ ({(hbig_struct x.1 hbB).choose, yOf x} : Finset J) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact hspec.2.2.1.symm ▸ hmem
    have hy_in_Vs : ∀ x : {b : P // b ∈ fib}, yOf x ∈ incomingItems A Astar s := by
      intro x
      have hbB : x.1 ∈ B := (Finset.mem_filter.mp x.2).1
      have hdest_eq : dest x.1 = s := (Finset.mem_filter.mp x.2).2
      have hspec := (hbig_struct x.1 hbB).choose_spec.choose_spec.choose_spec
      have hd_eq : (hbig_struct x.1 hbB).choose_spec.choose_spec.choose = s := by
        simpa [dest, hbB] using hdest_eq
      refine Finset.mem_sdiff.mpr ⟨hd_eq ▸ hspec.2.2.2.2.1, fun hyAs ↦ ?_⟩
      have hbs : x.1 = s := A.eq_of_mem_bundle (hy_in_Ab x) hyAs
      exact Finset.disjoint_left.mp (disjoint_bigPlayers_smallPlayers f A τ β) hbB (hbs ▸ hs)
    have hy_inj : Function.Injective yOf := by
      intro x₁ x₂ heq
      exact Subtype.ext (A.eq_of_mem_bundle (hy_in_Ab x₁) (heq ▸ hy_in_Ab x₂))
    have hsum_le : ∑ b ∈ fib, w b ≤ ∑ j ∈ incomingItems A Astar s, d j := by
      have h1 : ∑ b ∈ fib, w b = ∑ x ∈ fib.attach, d (yOf x) := by
        rw [← Finset.sum_attach fib w]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hbB : x.1 ∈ B := (Finset.mem_filter.mp x.2).1
        dsimp only [w, yOf]
        rw [dite_eq_left_of_eq_true (eq_true hbB)]
      rw [h1, ← Finset.sum_image (fun a _ b _ h ↦ hy_inj h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun x _ ↦ hy_in_Vs x) ?_
      intro j _ _
      exact marginalGain_nonneg_of_monotone hmono Q j
    dsimp only [g, reallocImbalance]
    linarith [hgive s hs]
  have hsum_zero : 0 ≤ ∑ p : P, g p := by
    rw [sum_reallocImbalance_eq_zero f Q hA hAstar]
  exact (lem_small_geq_big_charging (disjoint_bigPlayers_smallPlayers f A τ β)
    (bigPlayers_union_smallPlayers f A τ β) hdest_mem hsum_zero hτ hratio hβ
    hgs hgb1 hgb2 hgs_lt).2

/-- Final average bound (`main.tex:584-593`): if `|B| ≤ |S|`, `τ ≤ 2 * β`, every big player has
`f (A_b) ≤ τ + β`, and every small player has `f (A_s) ≤ 2 * τ - β`, then the average bundle value
is at most `(3 / 2) * τ` (which equals `3` when `τ = 2`). -/
theorem avg_le_three_of_card_big_le_small [Nonempty P] {f : Finset J → ℝ}
    {A : PartialAllocation P J} {τ β : ℝ}
    (hcard : (bigPlayers f A τ β).card ≤ (smallPlayers f A τ β).card)
    (hβ : τ ≤ 2 * β)
    (hbig : ∀ b ∈ bigPlayers f A τ β, f (A.bundle b) ≤ τ + β)
    (hsmall : ∀ s ∈ smallPlayers f A τ β, f (A.bundle s) ≤ 2 * τ - β) :
    (∑ p : P, f (A.bundle p)) / (Fintype.card P : ℝ) ≤ (3 / 2) * τ := by
  classical
  let B := bigPlayers f A τ β
  let S := smallPlayers f A τ β
  have hm_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := P)
  have hcard_sum : B.card + S.card = Fintype.card P := by
    rw [← Finset.card_union_of_disjoint (disjoint_bigPlayers_smallPlayers f A τ β),
      bigPlayers_union_smallPlayers, Finset.card_univ]
  have hsum : ∑ p : P, f (A.bundle p) ≤ (B.card : ℝ) * (τ + β) + (S.card : ℝ) * (2 * τ - β) := by
    rw [← bigPlayers_union_smallPlayers f A τ β,
      Finset.sum_union (disjoint_bigPlayers_smallPlayers f A τ β)]
    refine add_le_add ?_ ?_
    · calc ∑ b ∈ B, f (A.bundle b) ≤ ∑ _b ∈ B, (τ + β) := Finset.sum_le_sum hbig
        _ = (B.card : ℝ) * (τ + β) := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ s ∈ S, f (A.bundle s) ≤ ∑ _s ∈ S, (2 * τ - β) := Finset.sum_le_sum hsmall
        _ = (S.card : ℝ) * (2 * τ - β) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBS_real : (B.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  have hsum_real : (B.card : ℝ) + (S.card : ℝ) = (Fintype.card P : ℝ) := by
    exact_mod_cast hcard_sum
  have hbound : (B.card : ℝ) * (τ + β) + (S.card : ℝ) * (2 * τ - β) ≤
      (3 / 2) * τ * (Fintype.card P : ℝ) := by
    have hdiff : 0 ≤ ((S.card : ℝ) - (B.card : ℝ)) * (2 * β - τ) :=
      mul_nonneg (by linarith) (by linarith)
    have hident : (B.card : ℝ) * (τ + β) + (S.card : ℝ) * (2 * τ - β) +
        ((S.card : ℝ) - (B.card : ℝ)) * (2 * β - τ) / 2 =
        (3 / 2) * τ * ((B.card : ℝ) + (S.card : ℝ)) := by ring
    rw [hsum_real] at hident
    linarith
  rw [div_le_iff₀ hm_pos]
  linarith

end SmallGeqBig

end Papers.arxiv_2604_12417
