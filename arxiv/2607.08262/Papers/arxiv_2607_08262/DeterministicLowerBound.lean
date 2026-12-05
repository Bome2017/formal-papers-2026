module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Alex Turoczy,
   "Primal-Dual Online Algorithms for the Parking Permit Problem", arXiv:2607.08262,
   https://arxiv.org/abs/2607.08262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08262.Defs
public import Papers.arxiv_2607_08262.DeterministicAlg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Nat

/-!
# Deterministic Lower Bound and Exact Competitive Ratio for the PPP

This module formalizes Section 2.2 (`lem:detalglowerbound`) and Theorem 1 (`thm:deterministic`)
of Christian Coester and Alex Turoczy,
*Primal-Dual Online Algorithms for the Parking Permit Problem* (`arXiv:2607.08262`).

## Main definitions

* `detLowerSpec`: the adversarial permit catalog `C_k = N^{k-1}`, `D_k = N^{2(k-1)}`.

## Main results

* `exists_spec_not_detCompetitive_of_lt`, `not_isDetCompetitive_of_lt`: Lemma 2
  (`lem:detalglowerbound`), proving that no deterministic online algorithm achieves competitive
  ratio strictly below `K`.
* `isLeast_detCompetitiveRatio`: Theorem 1 (`thm:deterministic`), establishing that the
  deterministic competitive ratio for the online PPP with `K ≥ 1` permits is exactly `K`.
-/

open scoped BigOperators
open Filter Topology

public section

namespace Papers.arxiv_2607_08262

/-- A lazy single-permit deterministic online algorithm is completely specified by a decision rule
`choose : List Bool → Fin K` selecting one permit type on each uncovered rainy day. -/
private def lazyStep {K : ℕ} (spec : PermitSpec K) (choose : List Bool → Fin K)
    (st : ℕ × List Bool × List (Option (Fin K))) (b : Bool) :
    ℕ × List Bool × List (Option (Fin K)) :=
  let (exp, past, choices) := st
  if b = true ∧ exp ≤ past.length then
    let k := choose past
    (past.length + spec.duration k, past ++ [b], choices ++ [some k])
  else
    (exp, past ++ [b], choices ++ [none])

private def lazyRun {K : ℕ} (spec : PermitSpec K) (choose : List Bool → Fin K)
    (σ : List Bool) : ℕ × List Bool × List (Option (Fin K)) :=
  σ.foldl (lazyStep spec choose) (0, [], [])

private theorem lazyRun_snoc {K : ℕ} (spec : PermitSpec K) (choose : List Bool → Fin K)
    (σ : List Bool) (b : Bool) :
    lazyRun spec choose (σ ++ [b]) = lazyStep spec choose (lazyRun spec choose σ) b := by
  simp [lazyRun, List.foldl_append]

private theorem lazyRun_past_and_len {K : ℕ} (spec : PermitSpec K) (choose : List Bool → Fin K)
    (σ : List Bool) :
    (lazyRun spec choose σ).2.1 = σ ∧ (lazyRun spec choose σ).2.2.length = σ.length := by
  induction σ using List.reverseRecOn with
  | nil => simp [lazyRun]
  | append_singleton σ b ih =>
    rw [lazyRun_snoc]
    unfold lazyStep
    dsimp only
    split_ifs <;> simp [ih.1, ih.2]

/-- Extract a lazy single-permit decision rule from an arbitrary deterministic online algorithm
without increasing cost on any input sequence. -/
private noncomputable def extractLazyChoose {K : ℕ} (_hK : 0 < K) {spec : PermitSpec K}
    (alg : DetOnlineAlg spec) (past : List Bool) : Fin K :=
  have hfeas := (isIntegralFeasible_iff spec _ _).mp (alg.feasible (past ++ [true]))
    ⟨past.length, by simp⟩ (by simp)
  Classical.choose hfeas

/-- Witness `(k, s)` certifying that `alg` covers day `past.length` when `past ++ [true]`
arrives. -/
private noncomputable def extractLazyWitnessDay {K : ℕ} (_hK : 0 < K) {spec : PermitSpec K}
    (alg : DetOnlineAlg spec) (past : List Bool) : Fin (past ++ [true]).length :=
  have hfeas := (isIntegralFeasible_iff spec _ _).mp (alg.feasible (past ++ [true]))
    ⟨past.length, by simp⟩ (by simp)
  Classical.choose (Classical.choose_spec hfeas)

private theorem extractLazy_spec {K : ℕ} (hK : 0 < K) {spec : PermitSpec K}
    (alg : DetOnlineAlg spec) (past : List Bool) :
    covers spec (extractLazyChoose hK alg past) (extractLazyWitnessDay hK alg past).val
        past.length ∧
      0 < alg.run (past ++ [true]) (extractLazyWitnessDay hK alg past)
        (extractLazyChoose hK alg past) := by
  have hfeas := (isIntegralFeasible_iff spec _ _).mp (alg.feasible (past ++ [true]))
    ⟨past.length, by simp⟩ (by simp)
  simpa [extractLazyChoose, extractLazyWitnessDay, DetOnlineAlg.run_apply] using
    Classical.choose_spec (Classical.choose_spec hfeas)

private theorem lazyRun_separated {K : ℕ} (spec : PermitSpec K) (choose : List Bool → Fin K)
    (σ : List Bool) :
    (∀ (s : Fin σ.length) (k : Fin K),
        (lazyRun spec choose σ).2.2[s.val]'(by
            rw [(lazyRun_past_and_len spec choose σ).2]; exact s.isLt) =
          some k → s.val + spec.duration k ≤ (lazyRun spec choose σ).1) ∧
      (∀ (s₁ s₂ : Fin σ.length) (k₁ k₂ : Fin K),
        (lazyRun spec choose σ).2.2[s₁.val]'(by
            rw [(lazyRun_past_and_len spec choose σ).2]; exact s₁.isLt) =
          some k₁ →
        (lazyRun spec choose σ).2.2[s₂.val]'(by
            rw [(lazyRun_past_and_len spec choose σ).2]; exact s₂.isLt) =
          some k₂ →
        s₁.val < s₂.val → s₁.val + spec.duration k₁ ≤ s₂.val) ∧
      (∀ (s : Fin σ.length) (k : Fin K),
        (lazyRun spec choose σ).2.2[s.val]'(by
            rw [(lazyRun_past_and_len spec choose σ).2]; exact s.isLt) =
          some k → σ[s] = true ∧ k = choose (σ.take s.val)) := by
  induction σ using List.reverseRecOn with
  | nil => exact ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩
  | append_singleton σ b ih =>
    rcases ih with ⟨ih_exp, ih_sep, ih_ch⟩
    have hpast := (lazyRun_past_and_len spec choose σ).1
    have hlen := (lazyRun_past_and_len spec choose σ).2
    by_cases hbuy : b = true ∧ (lazyRun spec choose σ).1 ≤ (lazyRun spec choose σ).2.1.length
    · have hstep : lazyRun spec choose (σ ++ [b]) =
          ((lazyRun spec choose σ).2.1.length +
              spec.duration (choose (lazyRun spec choose σ).2.1),
            (lazyRun spec choose σ).2.1 ++ [b],
            (lazyRun spec choose σ).2.2 ++ [some (choose (lazyRun spec choose σ).2.1)]) := by
        rw [lazyRun_snoc]; unfold lazyStep; dsimp only; simp [hbuy]
      rcases hbuy with ⟨hb, hexp⟩
      refine ⟨?_, ?_, ?_⟩
      · intro s k hch
        rw [hstep]
        by_cases hs : s.val < σ.length
        · have hlt : s.val < (lazyRun spec choose σ).2.2.length := by omega
          have hch' : (lazyRun spec choose σ).2.2[s.val]'hlt = some k := by
            simpa [hstep, List.getElem_append_left hlt] using hch
          have h1 := ih_exp ⟨s.val, hs⟩ k hch'
          dsimp only at h1
          have h2 := spec.duration_pos (choose (lazyRun spec choose σ).2.1)
          omega
        · have hseq : s.val = σ.length := by have := s.isLt; simp at this; omega
          have hge : (lazyRun spec choose σ).2.2.length ≤ s.val := by omega
          have hsub : s.val - (lazyRun spec choose σ).2.2.length = 0 := by omega
          have hkeq : k = choose (lazyRun spec choose σ).2.1 := by
            have : some (choose (lazyRun spec choose σ).2.1) = some k := by
              simpa [hstep, List.getElem_append_right hge, hsub] using hch
            exact (Option.some.inj this).symm
          subst hkeq
          dsimp only
          rw [hpast]
          omega
      · intro s₁ s₂ k₁ k₂ hch₁ hch₂ hlt
        by_cases hs₂ : s₂.val < σ.length
        · have hs₁ : s₁.val < σ.length := by omega
          have hlt₁ : s₁.val < (lazyRun spec choose σ).2.2.length := by omega
          have hlt₂ : s₂.val < (lazyRun spec choose σ).2.2.length := by omega
          have hch₁' : (lazyRun spec choose σ).2.2[s₁.val]'hlt₁ = some k₁ := by
            simpa [hstep, List.getElem_append_left hlt₁] using hch₁
          have hch₂' : (lazyRun spec choose σ).2.2[s₂.val]'hlt₂ = some k₂ := by
            simpa [hstep, List.getElem_append_left hlt₂] using hch₂
          exact ih_sep ⟨s₁.val, hs₁⟩ ⟨s₂.val, hs₂⟩ k₁ k₂ hch₁' hch₂' hlt
        · have hs₂eq : s₂.val = σ.length := by have := s₂.isLt; simp at this; omega
          have hs₁ : s₁.val < σ.length := by omega
          have hlt₁ : s₁.val < (lazyRun spec choose σ).2.2.length := by omega
          have hch₁' : (lazyRun spec choose σ).2.2[s₁.val]'hlt₁ = some k₁ := by
            simpa [hstep, List.getElem_append_left hlt₁] using hch₁
          have h1 := ih_exp ⟨s₁.val, hs₁⟩ k₁ hch₁'
          dsimp only at h1
          rw [hpast] at hexp
          omega
      · intro s k hch
        by_cases hs : s.val < σ.length
        · have hlt : s.val < (lazyRun spec choose σ).2.2.length := by omega
          have hch' : (lazyRun spec choose σ).2.2[s.val]'hlt = some k := by
            simpa [hstep, List.getElem_append_left hlt] using hch
          have ⟨hr, hc⟩ := ih_ch ⟨s.val, hs⟩ k hch'
          refine ⟨?_, ?_⟩
          · simpa [List.getElem_append_left hs] using hr
          · rw [List.take_append_of_le_length (le_of_lt hs)]
            exact hc
        · have hseq : s.val = σ.length := by have := s.isLt; simp at this; omega
          have hge : (lazyRun spec choose σ).2.2.length ≤ s.val := by omega
          have hsub : s.val - (lazyRun spec choose σ).2.2.length = 0 := by omega
          have hkeq : k = choose (lazyRun spec choose σ).2.1 := by
            have : some (choose (lazyRun spec choose σ).2.1) = some k := by
              simpa [hstep, List.getElem_append_right hge, hsub] using hch
            exact (Option.some.inj this).symm
          refine ⟨?_, ?_⟩
          · have hge' : σ.length ≤ s.val := by omega
            have hsub' : s.val - σ.length = 0 := by omega
            change (σ ++ [b])[s.val] = true
            simp [List.getElem_append_right hge', hsub', hb]
          · rw [hseq, List.take_left, ← hpast]
            exact hkeq
    · have hstep : lazyRun spec choose (σ ++ [b]) =
          ((lazyRun spec choose σ).1,
            (lazyRun spec choose σ).2.1 ++ [b],
            (lazyRun spec choose σ).2.2 ++ [none]) := by
        rw [lazyRun_snoc]; unfold lazyStep; dsimp only; simp [hbuy]
      refine ⟨?_, ?_, ?_⟩
      · intro s k hch
        rw [hstep]
        by_cases hs : s.val < σ.length
        · have hlt : s.val < (lazyRun spec choose σ).2.2.length := by omega
          have hch' : (lazyRun spec choose σ).2.2[s.val]'hlt = some k := by
            simpa [hstep, List.getElem_append_left hlt] using hch
          exact ih_exp ⟨s.val, hs⟩ k hch'
        · exfalso
          have hseq : s.val = σ.length := by have := s.isLt; simp at this; omega
          have hge : (lazyRun spec choose σ).2.2.length ≤ s.val := by omega
          have hsub : s.val - (lazyRun spec choose σ).2.2.length = 0 := by omega
          simp [hstep, List.getElem_append_right hge, hsub] at hch
      · intro s₁ s₂ k₁ k₂ hch₁ hch₂ hlt
        by_cases hs₂ : s₂.val < σ.length
        · have hs₁ : s₁.val < σ.length := by omega
          have hlt₁ : s₁.val < (lazyRun spec choose σ).2.2.length := by omega
          have hlt₂ : s₂.val < (lazyRun spec choose σ).2.2.length := by omega
          have hch₁' : (lazyRun spec choose σ).2.2[s₁.val]'hlt₁ = some k₁ := by
            simpa [hstep, List.getElem_append_left hlt₁] using hch₁
          have hch₂' : (lazyRun spec choose σ).2.2[s₂.val]'hlt₂ = some k₂ := by
            simpa [hstep, List.getElem_append_left hlt₂] using hch₂
          exact ih_sep ⟨s₁.val, hs₁⟩ ⟨s₂.val, hs₂⟩ k₁ k₂ hch₁' hch₂' hlt
        · exfalso
          have hs₂eq : s₂.val = σ.length := by have := s₂.isLt; simp at this; omega
          have hge : (lazyRun spec choose σ).2.2.length ≤ s₂.val := by omega
          have hsub : s₂.val - (lazyRun spec choose σ).2.2.length = 0 := by omega
          simp [hstep, List.getElem_append_right hge, hsub] at hch₂
      · intro s k hch
        by_cases hs : s.val < σ.length
        · have hlt : s.val < (lazyRun spec choose σ).2.2.length := by omega
          have hch' : (lazyRun spec choose σ).2.2[s.val]'hlt = some k := by
            simpa [hstep, List.getElem_append_left hlt] using hch
          have ⟨hr, hc⟩ := ih_ch ⟨s.val, hs⟩ k hch'
          refine ⟨?_, ?_⟩
          · simpa [List.getElem_append_left hs] using hr
          · rw [List.take_append_of_le_length (le_of_lt hs)]
            exact hc
        · exfalso
          have hseq : s.val = σ.length := by have := s.isLt; simp at this; omega
          have hge : (lazyRun spec choose σ).2.2.length ≤ s.val := by omega
          have hsub : s.val - (lazyRun spec choose σ).2.2.length = 0 := by omega
          simp [hstep, List.getElem_append_right hge, hsub] at hch

/-- Total cost of running a lazy single-permit decision rule on `σ`. -/
private def lazyCost {K : ℕ} (spec : PermitSpec K) (choose : List Bool → Fin K)
    (σ : List Bool) : ℝ :=
  ∑ t : Fin σ.length,
    match (lazyRun spec choose σ).2.2[t.val]'(by
        rw [(lazyRun_past_and_len spec choose σ).2]; exact t.isLt) with
    | some k => spec.cost k
    | none => 0

/-- WLOG reduction: the lazy single-permit extraction costs no more than the original algorithm. -/
private theorem lazyCost_extractLazy_le {K : ℕ} (hK : 0 < K) {spec : PermitSpec K}
    (alg : DetOnlineAlg spec) (σ : List Bool) :
    lazyCost spec (extractLazyChoose hK alg) σ ≤ alg.cost σ := by
  let choose := extractLazyChoose hK alg
  have hlen := (lazyRun_past_and_len spec choose σ).2
  have ⟨_, hsep, hch_spec⟩ := lazyRun_separated spec choose σ
  let P : Finset (Fin σ.length) :=
    Finset.univ.filter fun t => (lazyRun spec choose σ).2.2[t.val]'(by omega) ≠ none
  let mapDay : Fin σ.length → Fin σ.length × Fin K := fun t =>
    let w := extractLazyWitnessDay hK alg (σ.take t.val)
    have hlt : w.val < σ.length := by
      have hw : w.val < (σ.take t.val ++ [true]).length := w.isLt
      have htlen : (σ.take t.val).length = t.val := List.length_take_of_le (le_of_lt t.isLt)
      simp only [List.length_append, List.length_singleton, htlen] at hw
      omega
    (⟨w.val, hlt⟩, choose (σ.take t.val))
  have hinj : Set.InjOn mapDay (P : Set (Fin σ.length)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hne₁ : (lazyRun spec choose σ).2.2[t₁.val]'(by omega) ≠ none :=
      (Finset.mem_filter.mp ht₁).2
    have hne₂ : (lazyRun spec choose σ).2.2[t₂.val]'(by omega) ≠ none :=
      (Finset.mem_filter.mp ht₂).2
    obtain ⟨k₁, hk₁⟩ := Option.ne_none_iff_exists'.mp hne₁
    obtain ⟨k₂, hk₂⟩ := Option.ne_none_iff_exists'.mp hne₂
    have hk₁_eq : k₁ = extractLazyChoose hK alg (σ.take t₁.val) := (hch_spec t₁ k₁ hk₁).2
    have hk₂_eq : k₂ = extractLazyChoose hK alg (σ.take t₂.val) := (hch_spec t₂ k₂ hk₂).2
    have hspec₁ := (extractLazy_spec hK alg (σ.take t₁.val)).1
    have hspec₂ := (extractLazy_spec hK alg (σ.take t₂.val)).1
    have htlen₁ : (σ.take t₁.val).length = t₁.val := List.length_take_of_le (le_of_lt t₁.isLt)
    have htlen₂ : (σ.take t₂.val).length = t₂.val := List.length_take_of_le (le_of_lt t₂.isLt)
    rw [htlen₁, ← hk₁_eq] at hspec₁
    rw [htlen₂, ← hk₂_eq] at hspec₂
    have hday_eq : (extractLazyWitnessDay hK alg (σ.take t₁.val)).val =
        (extractLazyWitnessDay hK alg (σ.take t₂.val)).val := by
      have h1 := congr_arg (fun p => p.1.val) heq
      simpa [mapDay] using h1
    have hk_eq : k₁ = k₂ := by
      have h2 := congr_arg Prod.snd heq
      rw [hk₁_eq, hk₂_eq]
      exact h2
    by_contra hne_t
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_t) with hlt | hgt
    · have hsep₁₂ := hsep t₁ t₂ k₁ k₂ hk₁ hk₂ hlt
      have := covers_le hspec₁; have := covers_lt hspec₂; subst hk_eq; omega
    · have hsep₂₁ := hsep t₂ t₁ k₂ k₁ hk₂ hk₁ hgt
      have := covers_le hspec₂; have := covers_lt hspec₁; subst hk_eq; omega
  have hterm_le : ∀ t ∈ P,
      (match (lazyRun spec choose σ).2.2[t.val]'(by omega) with
        | some k => spec.cost k
        | none => 0) ≤
        spec.cost (mapDay t).2 * (alg.run σ (mapDay t).1 (mapDay t).2 : ℝ) := by
    intro t ht
    have hne : (lazyRun spec choose σ).2.2[t.val]'(by omega) ≠ none :=
      (Finset.mem_filter.mp ht).2
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
    have ⟨htrain, hkeq⟩ := hch_spec t k hk
    have hkeq' : k = extractLazyChoose hK alg (σ.take t.val) := hkeq
    rw [hk]
    dsimp only [mapDay]
    rw [← hkeq]
    have hpos := (extractLazy_spec hK alg (σ.take t.val)).2
    rw [← hkeq'] at hpos
    have hrun_eq : alg.run σ ⟨(extractLazyWitnessDay hK alg (σ.take t.val)).val, by
          have hw := (extractLazyWitnessDay hK alg (σ.take t.val)).isLt
          have htlen : (σ.take t.val).length = t.val := List.length_take_of_le (le_of_lt t.isLt)
          simp only [List.length_append, List.length_singleton, htlen] at hw
          omega⟩ k =
        alg.run (σ.take t.val ++ [true]) (extractLazyWitnessDay hK alg (σ.take t.val)) k := by
      rw [DetOnlineAlg.run_apply, DetOnlineAlg.run_apply]
      set w := extractLazyWitnessDay hK alg (σ.take t.val)
      have hw_le : w.val ≤ t.val := by
        have h1 := covers_le (extractLazy_spec hK alg (σ.take t.val)).1
        have htlen : (σ.take t.val).length = t.val := List.length_take_of_le (le_of_lt t.isLt)
        omega
      have htake_eq : σ.take w.val = (σ.take t.val ++ [true]).take w.val := by
        have htlen : (σ.take t.val).length = t.val := List.length_take_of_le (le_of_lt t.isLt)
        rw [List.take_append_of_le_length (by omega), List.take_take, min_eq_left hw_le]
      have hget_eq : σ[w.val]'(by omega) = (σ.take t.val ++ [true])[w] := by
        by_cases hlt : w.val < t.val
        · have htlen : (σ.take t.val).length = t.val := List.length_take_of_le (le_of_lt t.isLt)
          have hlt' : w.val < (σ.take t.val).length := by omega
          change σ[w.val]'(by omega) = (σ.take t.val ++ [true])[w.val]
          rw [List.getElem_append_left hlt']
          simp [List.getElem_take]
        · have hweq : w.val = t.val := by omega
          have htlen : (σ.take t.val).length = t.val := List.length_take_of_le (le_of_lt t.isLt)
          have hge : (σ.take t.val).length ≤ w.val := by omega
          have hrhs : (σ.take t.val ++ [true])[w] = true := by
            change (σ.take t.val ++ [true])[w.val] = true
            rw [List.getElem_append_right hge]
            simp [htlen, hweq]
          rw [hrhs]
          simpa [hweq] using htrain
      rw [htake_eq]
      congr 1
    rw [hrun_eq]
    have h1 : (1 : ℝ) ≤ (alg.run (σ.take t.val ++ [true])
        (extractLazyWitnessDay hK alg (σ.take t.val)) k : ℝ) := by
      exact_mod_cast hpos
    nlinarith [spec.cost_pos k]
  calc
    lazyCost spec choose σ
      = ∑ t ∈ P, match (lazyRun spec choose σ).2.2[t.val]'(by omega) with
          | some k => spec.cost k
          | none => 0 := by
        unfold lazyCost
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun t : Fin σ.length => (lazyRun spec choose σ).2.2[t.val]'(by omega) ≠ none)]
        have h2 : (∑ t ∈ Finset.univ.filter (fun t : Fin σ.length =>
            ¬ (lazyRun spec choose σ).2.2[t.val]'(by omega) ≠ none),
            match (lazyRun spec choose σ).2.2[t.val]'(by omega) with
            | some k => spec.cost k
            | none => 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have hnone : (lazyRun spec choose σ).2.2[t.val]'(by omega) = none := by
            simpa using (Finset.mem_filter.mp ht).2
          simp [hnone]
        rw [h2, add_zero]
    _ ≤ ∑ t ∈ P, spec.cost (mapDay t).2 * (alg.run σ (mapDay t).1 (mapDay t).2 : ℝ) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ p ∈ P.image mapDay, spec.cost p.2 * (alg.run σ p.1 p.2 : ℝ) :=
        (Finset.sum_image (f := fun p : Fin σ.length × Fin K =>
          spec.cost p.2 * (alg.run σ p.1 p.2 : ℝ)) (g := mapDay)
          (fun a ha b hb hab => hinj ha hb hab)).symm
    _ ≤ ∑ p : Fin σ.length × Fin K, spec.cost p.2 * (alg.run σ p.1 p.2 : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun p =>
          mul_nonneg (le_of_lt (spec.cost_pos p.2)) (Nat.cast_nonneg _)
    _ = alg.cost σ := by
        rw [DetOnlineAlg.cost_eq, integralCost_eq, Fintype.sum_prod_type]

/-- Adversarial permit catalog `C_k = N^{k-1}`, `D_k = N^{2(k-1)}` for Lemma 2. -/
def detLowerSpec (K N : ℕ) (hN : 1 ≤ N) : PermitSpec K where
  duration k := N ^ (2 * k.val)
  cost k := (N : ℝ) ^ k.val
  duration_pos k := Nat.pow_pos (by omega)
  cost_pos k := pow_pos (by exact_mod_cast (by omega : 0 < N)) k.val

/-- Recurrence for the deterministic lower bound ratio achieved at scale parameter `N`. -/
private noncomputable def detLowerRatio : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | K + 2, N =>
      min (N : ℝ) ((detLowerRatio (K + 1) N + 1) / (1 + detLowerRatio (K + 1) N / (N : ℝ)))

private theorem detLowerRatio_nonneg (K N : ℕ) : 0 ≤ detLowerRatio K N := by
  induction K with
  | zero => simp [detLowerRatio]
  | succ K ih =>
    cases K with
    | zero => simp [detLowerRatio]
    | succ K =>
      simp only [detLowerRatio]
      refine le_min (Nat.cast_nonneg N) ?_
      have hnum : 0 ≤ detLowerRatio (K + 1) N + 1 := by linarith
      have hden : 0 ≤ 1 + detLowerRatio (K + 1) N / (N : ℝ) := by positivity
      exact div_nonneg hnum hden

private theorem tendsto_detLowerRatio (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (fun N : ℕ => detLowerRatio K N) atTop (𝓝 (K : ℝ)) := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero =>
      simp [detLowerRatio]
    | succ K =>
      have ih' := ih (by omega)
      have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hdiv : Tendsto (fun N : ℕ => detLowerRatio (K + 1) N / (N : ℝ)) atTop (𝓝 0) :=
        ih'.div_atTop hN
      have hden : Tendsto (fun N : ℕ => 1 + detLowerRatio (K + 1) N / (N : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hdiv
      have hnum : Tendsto (fun N : ℕ => detLowerRatio (K + 1) N + 1) atTop
          (𝓝 (((K + 1 : ℕ) : ℝ) + 1)) := ih'.add tendsto_const_nhds
      have hfrac : Tendsto
          (fun N : ℕ => (detLowerRatio (K + 1) N + 1) / (1 + detLowerRatio (K + 1) N / (N : ℝ)))
          atTop (𝓝 ((K + 2 : ℕ) : ℝ)) := by
        have h := hnum.div hden one_ne_zero
        have hlim : (((K + 1 : ℕ) : ℝ) + 1) / 1 = ((K + 2 : ℕ) : ℝ) := by push_cast; ring
        rwa [hlim] at h
      have hev : ∀ᶠ N : ℕ in atTop,
          detLowerRatio (K + 2) N =
            (detLowerRatio (K + 1) N + 1) / (1 + detLowerRatio (K + 1) N / (N : ℝ)) := by
        have hlt : ∀ᶠ N : ℕ in atTop,
            (detLowerRatio (K + 1) N + 1) / (1 + detLowerRatio (K + 1) N / (N : ℝ)) ≤ (N : ℝ) := by
          have h1 : ∀ᶠ N : ℕ in atTop,
              (detLowerRatio (K + 1) N + 1) / (1 + detLowerRatio (K + 1) N / (N : ℝ)) <
                ((K + 2 : ℕ) : ℝ) + 1 :=
            hfrac.eventually (gt_mem_nhds (by linarith))
          have h2 : ∀ᶠ N : ℕ in atTop, ((K + 2 : ℕ) : ℝ) + 1 ≤ (N : ℝ) :=
            hN.eventually_ge_atTop _
          filter_upwards [h1, h2] with N h1N h2N
          linarith
        filter_upwards [hlt] with N hle
        simp [detLowerRatio, min_eq_right hle]
      exact hfrac.congr' (hev.mono fun _ h => h.symm)

/-- A single permit burst for permit type `k`: one rainy day followed by `D_k - 1` dry days. -/
private def permitBurst {K : ℕ} (spec : PermitSpec K) (k : Fin K) : List Bool :=
  true :: List.replicate (spec.duration k - 1) false

private theorem permitBurst_length {K : ℕ} (spec : PermitSpec K) (k : Fin K) :
    (permitBurst spec k).length = spec.duration k := by
  have hpos := spec.duration_pos k
  simp [permitBurst]
  omega

/-- Running `lazyStep` on a list of dry days does not change `expiry` and adds zero cost. -/
private theorem lazyRun_append_replicate_false {K : ℕ} (spec : PermitSpec K)
    (choose : List Bool → Fin K) (σ : List Bool) (m : ℕ) :
    (lazyRun spec choose (σ ++ List.replicate m false)).1 = (lazyRun spec choose σ).1 ∧
    lazyCost spec choose (σ ++ List.replicate m false) = lazyCost spec choose σ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : σ ++ List.replicate (m + 1) false = (σ ++ List.replicate m false) ++ [false] := by
      rw [List.replicate_succ', List.append_assoc]
    rw [heq]
    have hlen := (lazyRun_past_and_len spec choose (σ ++ List.replicate m false)).2
    have hstep : lazyRun spec choose ((σ ++ List.replicate m false) ++ [false]) =
        ((lazyRun spec choose (σ ++ List.replicate m false)).1,
          (lazyRun spec choose (σ ++ List.replicate m false)).2.1 ++ [false],
          (lazyRun spec choose (σ ++ List.replicate m false)).2.2 ++ [none]) := by
      rw [lazyRun_snoc]
      unfold lazyStep
      simp
    refine ⟨by rw [hstep]; exact ih.1, ?_⟩
    rw [← ih.2]
    unfold lazyCost
    have hlen' : ((σ ++ List.replicate m false) ++ [false]).length =
        (σ ++ List.replicate m false).length + 1 := by
      rw [List.length_append, List.length_singleton]
    have h1 := Fintype.sum_equiv (finCongr hlen')
      (fun t : Fin ((σ ++ List.replicate m false) ++ [false]).length =>
        match (lazyRun spec choose ((σ ++ List.replicate m false) ++ [false])).2.2[t.val]'(by
          rw [(lazyRun_past_and_len _ _ _).2]; exact t.isLt) with
        | some k => spec.cost k
        | none => 0)
      (fun t : Fin ((σ ++ List.replicate m false).length + 1) =>
        match (lazyRun spec choose ((σ ++ List.replicate m false) ++ [false])).2.2[t.val]'(by
          rw [(lazyRun_past_and_len _ _ _).2, hlen']; exact t.isLt) with
        | some k => spec.cost k
        | none => 0)
      (fun _ => rfl)
    rw [h1, Fin.sum_univ_castSucc]
    have hlast : (match (lazyRun spec choose ((σ ++ List.replicate m false) ++ [false])).2.2[
        (Fin.last (σ ++ List.replicate m false).length).val]'(by
          rw [(lazyRun_past_and_len _ _ _).2, hlen']; simp) with
        | some k => spec.cost k
        | none => 0) = 0 := by
      have hge : (lazyRun spec choose (σ ++ List.replicate m false)).2.2.length ≤
          (σ ++ List.replicate m false).length := by omega
      have hsub : (σ ++ List.replicate m false).length -
          (lazyRun spec choose (σ ++ List.replicate m false)).2.2.length = 0 := by omega
      have hget : (lazyRun spec choose ((σ ++ List.replicate m false) ++ [false])).2.2[
          (Fin.last (σ ++ List.replicate m false).length).val]'(by
            rw [(lazyRun_past_and_len _ _ _).2, hlen']; simp) = none := by
        simp only [hstep, Fin.val_last]
        rw [List.getElem_append_right hge]
        simp only [hsub, List.getElem_cons_zero]
      rw [hget]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hlt : t.val < (lazyRun spec choose (σ ++ List.replicate m false)).2.2.length := by omega
    have hget : (lazyRun spec choose ((σ ++ List.replicate m false) ++ [false])).2.2[
        (Fin.castSucc t).val]'(by
          rw [(lazyRun_past_and_len _ _ _).2, hlen']; exact (Fin.castSucc t).isLt) =
        (lazyRun spec choose (σ ++ List.replicate m false)).2.2[t.val]'hlt := by
      simp only [hstep, Fin.val_castSucc]
      exact List.getElem_append_left hlt
    rw [hget]

/-- Appending `permitBurst spec (choose σ)` to an uncovered prefix `σ` buys exactly `choose σ`,
leaves the end uncovered (`expiry = length`), and adds `spec.cost (choose σ)` to `lazyCost`. -/
private theorem lazyRun_append_burst {K : ℕ} (spec : PermitSpec K) (choose : List Bool → Fin K)
    (σ : List Bool) (huncov : (lazyRun spec choose σ).1 ≤ σ.length) :
    (lazyRun spec choose (σ ++ permitBurst spec (choose σ))).1 =
      (σ ++ permitBurst spec (choose σ)).length ∧
    lazyCost spec choose (σ ++ permitBurst spec (choose σ)) =
      lazyCost spec choose σ + spec.cost (choose σ) := by
  have heq : σ ++ permitBurst spec (choose σ) =
      (σ ++ [true]) ++ List.replicate (spec.duration (choose σ) - 1) false := by
    simp [permitBurst]
  rw [heq]
  have hdry := lazyRun_append_replicate_false spec choose (σ ++ [true])
    (spec.duration (choose σ) - 1)
  have hpast := (lazyRun_past_and_len spec choose σ).1
  have hlen := (lazyRun_past_and_len spec choose σ).2
  have hstep : lazyRun spec choose (σ ++ [true]) =
      (σ.length + spec.duration (choose σ),
        σ ++ [true],
        (lazyRun spec choose σ).2.2 ++ [some (choose σ)]) := by
    rw [lazyRun_snoc]
    unfold lazyStep
    dsimp only
    simp [hpast, huncov]
  refine ⟨?_, ?_⟩
  · rw [hdry.1, hstep]
    have hpos := spec.duration_pos (choose σ)
    simp
    omega
  · rw [hdry.2]
    unfold lazyCost
    have hlen' : (σ ++ [true]).length = σ.length + 1 := by simp
    have h1 := Fintype.sum_equiv (finCongr hlen')
      (fun t : Fin (σ ++ [true]).length =>
        match (lazyRun spec choose (σ ++ [true])).2.2[t.val]'(by
          rw [(lazyRun_past_and_len _ _ _).2]; exact t.isLt) with
        | some k => spec.cost k
        | none => 0)
      (fun t : Fin (σ.length + 1) =>
        match (lazyRun spec choose (σ ++ [true])).2.2[t.val]'(by
          rw [(lazyRun_past_and_len _ _ _).2, hlen']; exact t.isLt) with
        | some k => spec.cost k
        | none => 0)
      (fun _ => rfl)
    rw [h1, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hlt : t.val < (lazyRun spec choose σ).2.2.length := by omega
      simp [hstep, List.getElem_append_left hlt]
    · have hge : (lazyRun spec choose σ).2.2.length ≤ σ.length := by omega
      have hsub : σ.length - (lazyRun spec choose σ).2.2.length = 0 := by omega
      simp [hstep, List.getElem_append_right hge, hsub]

/-- If every rainy day in `σ` occurs strictly before `D_k`, then a single permit of type `k` on
day `0` covers `σ`, so `optInt spec σ ≤ C_k`. -/
private theorem optInt_le_cost_of_rainy_lt {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (k : Fin K) (hrain : ∀ t : Fin σ.length, σ[t] = true → t.val < spec.duration k) :
    optInt spec σ ≤ spec.cost k := by
  by_cases h0 : σ.length = 0
  · let x : Fin σ.length → Fin K → ℕ := fun t => Fin.elim0 (h0 ▸ t)
    have hx : IsIntegralFeasible spec σ x :=
      (isIntegralFeasible_iff spec σ x).mpr (fun t => Fin.elim0 (h0 ▸ t))
    have hcost : integralCost spec x = 0 := by
      rw [integralCost_eq]
      exact Finset.sum_eq_zero fun t _ => Fin.elim0 (h0 ▸ t)
    calc optInt spec σ ≤ integralCost spec x := optInt_le_of_feasible spec hx
      _ = 0 := hcost
      _ ≤ spec.cost k := le_of_lt (spec.cost_pos k)
  · have hpos : 0 < σ.length := Nat.pos_of_ne_zero h0
    let x : Fin σ.length → Fin K → ℕ := fun t j => if t.val = 0 ∧ j = k then 1 else 0
    have hx : IsIntegralFeasible spec σ x :=
      (isIntegralFeasible_iff spec σ x).mpr fun t ht =>
        ⟨k, ⟨0, hpos⟩, (covers_iff spec k 0 t.val).mpr
          ⟨Nat.zero_le _, by simpa using hrain t ht⟩, by simp [x]⟩
    have hcost : integralCost spec x = spec.cost k := by
      rw [integralCost_eq, Finset.sum_eq_single ⟨0, hpos⟩]
      · rw [Finset.sum_eq_single k]
        · simp [x]
        · intro j _ hjk; simp [x, hjk]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      · intro t _ ht
        refine Finset.sum_eq_zero fun j _ => ?_
        have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
        simp [x, ht0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    calc optInt spec σ ≤ integralCost spec x := optInt_le_of_feasible spec hx
      _ = spec.cost k := hcost

/-- A finite sequence of bursts generated against `choose`: `(ks, σ)` where `ks` is the list of
permits bought and `σ` is the concatenation of their bursts. -/
private def burstsSeq {K : ℕ} (spec : PermitSpec K) : List (Fin K) → List Bool
  | [] => []
  | k :: ks => permitBurst spec k ++ burstsSeq spec ks

private theorem burstsSeq_append {K : ℕ} (spec : PermitSpec K) (ks₁ ks₂ : List (Fin K)) :
    burstsSeq spec (ks₁ ++ ks₂) = burstsSeq spec ks₁ ++ burstsSeq spec ks₂ := by
  induction ks₁ with
  | nil => simp [burstsSeq]
  | cons k ks₁ ih => simp [burstsSeq, ih, List.append_assoc]

private theorem burstsSeq_length {K : ℕ} (spec : PermitSpec K) (ks : List (Fin K)) :
    (burstsSeq spec ks).length = (ks.map spec.duration).sum := by
  induction ks with
  | nil => simp [burstsSeq]
  | cons k ks ih =>
    simp [burstsSeq, permitBurst_length, ih]

private theorem burstsSeq_rainy_lt {K : ℕ} (spec : PermitSpec K) (ks : List (Fin K))
    (k : Fin K) :
    ∀ t : Fin (burstsSeq spec (ks ++ [k])).length,
      (burstsSeq spec (ks ++ [k]))[t] = true → t.val ≤ (burstsSeq spec ks).length := by
  intro t ht
  by_cases hlt : t.val < (burstsSeq spec ks).length
  · omega
  · have hge : (burstsSeq spec ks).length ≤ t.val := Nat.le_of_not_lt hlt
    have hgt : t.val = (burstsSeq spec ks).length := by
      by_contra hne
      have hpos : 0 < t.val - (burstsSeq spec ks).length := by omega
      have hlen_app : (burstsSeq spec (ks ++ [k])).length =
          (burstsSeq spec ks).length + (burstsSeq spec [k]).length := by
        rw [burstsSeq_append, List.length_append]
      have ht_lt_add : t.val < (burstsSeq spec ks).length + (burstsSeq spec [k]).length := by
        have h1 := t.isLt
        omega
      have hget : (burstsSeq spec ks ++ burstsSeq spec [k])[t.val]'(by
            rw [← burstsSeq_append]; exact t.isLt) =
          (burstsSeq spec [k])[t.val - (burstsSeq spec ks).length]'(by omega) :=
        List.getElem_append_right hge
      have hfalse : (burstsSeq spec [k])[t.val - (burstsSeq spec ks).length]'(by omega) =
          false := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (by omega : t.val - (burstsSeq spec ks).length ≠ 0)
        simp only [burstsSeq, List.append_nil, permitBurst, hm, List.getElem_cons_succ,
          List.getElem_replicate]
      have ht' : (burstsSeq spec ks ++ burstsSeq spec [k])[t.val]'(by
          rw [← burstsSeq_append]; exact t.isLt) = true := by
        simpa [burstsSeq_append] using ht
      rw [hget, hfalse] at ht'
      cases ht'
    omega

/-- Predicate that a burst list `ks` follows `choose` starting from prefix `hist`. -/
private def IsBurstTrace {K : ℕ} (spec : PermitSpec K) (choose : List Bool → Fin K)
    (hist : List Bool) : List (Fin K) → Prop
  | [] => True
  | k :: ks => k = choose hist ∧ IsBurstTrace spec choose (hist ++ permitBurst spec k) ks

private theorem isBurstTrace_append {K : ℕ} (spec : PermitSpec K) (choose : List Bool → Fin K)
    (hist : List Bool) (ks₁ ks₂ : List (Fin K)) :
    IsBurstTrace spec choose hist (ks₁ ++ ks₂) ↔
      IsBurstTrace spec choose hist ks₁ ∧
        IsBurstTrace spec choose (hist ++ burstsSeq spec ks₁) ks₂ := by
  induction ks₁ generalizing hist with
  | nil => simp [IsBurstTrace, burstsSeq]
  | cons k ks₁ ih =>
    simp only [List.cons_append, IsBurstTrace, burstsSeq, ← List.append_assoc]
    rw [ih (hist ++ permitBurst spec k)]
    tauto

private theorem lazyCost_burstsSeq_of_trace {K : ℕ} (spec : PermitSpec K)
    (choose : List Bool → Fin K) (ks : List (Fin K))
    (htr : IsBurstTrace spec choose [] ks) :
    (lazyRun spec choose (burstsSeq spec ks)).1 = (burstsSeq spec ks).length ∧
      lazyCost spec choose (burstsSeq spec ks) = (ks.map spec.cost).sum := by
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [burstsSeq, lazyRun], ?_⟩
    unfold lazyCost
    simp only [List.map_nil, List.sum_nil]
    refine Finset.sum_eq_zero fun t _ => Fin.elim0 (by simpa [burstsSeq] using t)
  | append_singleton ks k ih =>
    rw [isBurstTrace_append] at htr
    rcases htr with ⟨htr_ks, htr_k⟩
    simp only [IsBurstTrace, List.nil_append] at htr_k
    obtain ⟨hexp, hcost⟩ := ih htr_ks
    rw [burstsSeq_append]
    have hsingle : burstsSeq spec [k] = permitBurst spec k := by simp [burstsSeq]
    rw [hsingle, htr_k.1]
    have hstep := lazyRun_append_burst spec choose (burstsSeq spec ks) (le_of_eq hexp)
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2, hcost, ← htr_k.1]
    simp

/-- Running the burst adversary from prefix `hist` with budget `limit` days and stopping when
either `elapsed ≥ limit` or permit `Fin.last _` is chosen. -/
private def advBursts {K : ℕ} (hK : 1 ≤ K) (N : ℕ) (hN : 1 ≤ N)
    (choose : List Bool → Fin K) (hist : List Bool) : ℕ → List (Fin K)
  | 0 => []
  | fuel + 1 =>
      let k := choose hist
      if k.val + 1 = K then [k]
      else
        let d := (detLowerSpec K N hN).duration k
        have _hd : 0 < d := (detLowerSpec K N hN).duration_pos k
        if fuel + 1 ≤ d then [k]
        else k :: advBursts hK N hN choose (hist ++ permitBurst (detLowerSpec K N hN) k)
          (fuel + 1 - d)
termination_by fuel => fuel

private theorem advBursts_spec {K : ℕ} (hK : 1 ≤ K) (N : ℕ) (hN : 1 ≤ N)
    (choose : List Bool → Fin K) (fuel : ℕ) (hfuel : 0 < fuel) (hist : List Bool) :
    let ks := advBursts hK N hN choose hist fuel
    IsBurstTrace (detLowerSpec K N hN) choose hist ks ∧
    ks ≠ [] ∧
    (∀ t : Fin (burstsSeq (detLowerSpec K N hN) ks).length,
      (burstsSeq (detLowerSpec K N hN) ks)[t] = true → t.val < fuel) ∧
    (fuel ≤ (burstsSeq (detLowerSpec K N hN) ks).length ∨
      ∃ ks₀, ks = ks₀ ++ [⟨K - 1, by omega⟩] ∧ ∀ j ∈ ks₀, j.val + 1 < K) ∧
    (∀ ks₀ k_last, ks = ks₀ ++ [k_last] → ∀ j ∈ ks₀, j.val + 1 < K) := by
  induction fuel using Nat.strong_induction_on generalizing hist with
  | ind fuel ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      dsimp only
      set k := choose hist
      set d := (detLowerSpec K N hN).duration k
      have hd_pos : 0 < d := (detLowerSpec K N hN).duration_pos k
      have hks_def : advBursts hK N hN choose hist (fuel + 1) =
          if k.val + 1 = K then [k]
          else if fuel + 1 ≤ d then [k]
          else k :: advBursts hK N hN choose
            (hist ++ permitBurst (detLowerSpec K N hN) k) (fuel + 1 - d) := by
        conv_lhs => unfold advBursts
      let P : List (Fin K) → Prop := fun ks =>
        IsBurstTrace (detLowerSpec K N hN) choose hist ks ∧
        ks ≠ [] ∧
        (∀ t : Fin (burstsSeq (detLowerSpec K N hN) ks).length,
          (burstsSeq (detLowerSpec K N hN) ks)[t] = true → t.val < fuel + 1) ∧
        (fuel + 1 ≤ (burstsSeq (detLowerSpec K N hN) ks).length ∨
          ∃ ks₀, ks = ks₀ ++ [⟨K - 1, by omega⟩] ∧ ∀ j ∈ ks₀, j.val + 1 < K) ∧
        (∀ ks₀ k_last, ks = ks₀ ++ [k_last] → ∀ j ∈ ks₀, j.val + 1 < K)
      change P (advBursts hK N hN choose hist (fuel + 1))
      rw [hks_def]
      split_ifs with hlast hdone
      · dsimp only [P]
        refine ⟨⟨rfl, trivial⟩, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · intro t ht
          have hle := burstsSeq_rainy_lt (detLowerSpec K N hN) [] k
            ⟨t.val, t.isLt⟩ ht
          simp [burstsSeq] at hle
          omega
        · right
          refine ⟨[], ?_, fun _ hj => by simp at hj⟩
          have hk : k = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp only [List.nil_append, hk]
        · intro ks₀ k_last heq j hj
          have h1 := congr_arg List.length heq
          simp only [List.length_singleton, List.length_append] at h1
          have hnil : ks₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; simp at hj
      · dsimp only [P]
        refine ⟨⟨rfl, trivial⟩, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · intro t ht
          have hle := burstsSeq_rainy_lt (detLowerSpec K N hN) [] k
            ⟨t.val, t.isLt⟩ ht
          simp [burstsSeq] at hle
          omega
        · left
          rw [burstsSeq_length]
          simpa [d] using hdone
        · intro ks₀ k_last heq j hj
          have h1 := congr_arg List.length heq
          simp only [List.length_singleton, List.length_append] at h1
          have hnil : ks₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; simp at hj
      · dsimp only [P]
        have hlt : fuel + 1 - d < fuel + 1 := by omega
        have hpos : 0 < fuel + 1 - d := by omega
        set tail := advBursts hK N hN choose
          (hist ++ permitBurst (detLowerSpec K N hN) k) (fuel + 1 - d)
        obtain ⟨htr_tail, hne_tail, hrain_tail, hstop_tail, hsmall_tail⟩ :=
          ih (fuel + 1 - d) hlt hpos (hist ++ permitBurst (detLowerSpec K N hN) k)
        refine ⟨⟨rfl, htr_tail⟩, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · intro t ht
          have hlen_k : (permitBurst (detLowerSpec K N hN) k).length = d :=
            permitBurst_length _ k
          by_cases hlt_d : t.val < d
          · omega
          · have hge_d : d ≤ t.val := Nat.le_of_not_lt hlt_d
            have hlen_cons : (burstsSeq (detLowerSpec K N hN) (k :: tail)).length =
                d + (burstsSeq (detLowerSpec K N hN) tail).length := by
              simp only [burstsSeq, List.length_append, hlen_k]
            have ht_sub : t.val - d < (burstsSeq (detLowerSpec K N hN) tail).length := by
              have h1 : t.val < (burstsSeq (detLowerSpec K N hN) (k :: tail)).length := t.isLt
              omega
            have ht' : (burstsSeq (detLowerSpec K N hN) tail)[t.val - d]'ht_sub = true := by
              have hget : (permitBurst (detLowerSpec K N hN) k ++
                  burstsSeq (detLowerSpec K N hN) tail)[t.val]'(by
                    rw [List.length_append, hlen_k]; omega) =
                  (burstsSeq (detLowerSpec K N hN) tail)[t.val - d]'ht_sub := by
                have hge' : (permitBurst (detLowerSpec K N hN) k).length ≤ t.val := by omega
                simpa only [hlen_k] using List.getElem_append_right hge'
              have ht1 : (permitBurst (detLowerSpec K N hN) k ++
                  burstsSeq (detLowerSpec K N hN) tail)[t.val]'(by
                    rw [List.length_append, hlen_k]; omega) = true := ht
              rw [hget] at ht1
              exact ht1
            have hbound := hrain_tail ⟨t.val - d, ht_sub⟩ ht'
            dsimp only at hbound
            omega
        · rcases hstop_tail with hfull | ⟨ks₀, hks₀, hsmall₀⟩
          · left
            have hfull' : fuel + 1 - d ≤ (burstsSeq (detLowerSpec K N hN) tail).length := hfull
            have hlen_k : (permitBurst (detLowerSpec K N hN) k).length = d :=
              permitBurst_length _ k
            simp only [burstsSeq, List.length_append, hlen_k]
            omega
          · right
            have hks₀' : tail = ks₀ ++ [⟨K - 1, by omega⟩] := hks₀
            refine ⟨k :: ks₀, ?_, ?_⟩
            · simp only [List.cons_append, hks₀']
            · intro j hj
              simp only [List.mem_cons] at hj
              rcases hj with rfl | hj
              · omega
              · exact hsmall₀ j hj
        · intro ks₀ k_last heq j hj
          cases ks₀ with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            exact False.elim (hne_tail heq.2)
          | cons k' ks₀' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, htail⟩
            simp only [List.mem_cons] at hj
            rcases hj with rfl | hj
            · omega
            · exact hsmall_tail ks₀' k_last htail j hj

/-- Embedding a `K`-permit catalog into `(K + 1)`-permit catalog does not increase `optInt`. -/
private theorem optInt_detLowerSpec_succ_le (K : ℕ) (hK : 1 ≤ K) (N : ℕ) (hN : 1 ≤ N)
    (σ : List Bool) :
    optInt (detLowerSpec (K + 1) N hN) σ ≤ optInt (detLowerSpec K N hN) σ := by
  refine le_optInt_of_forall (by omega) (detLowerSpec K N hN) fun x hx => ?_
  let x' : Fin σ.length → Fin (K + 1) → ℕ :=
    fun t k => if h : k.val < K then x t ⟨k.val, h⟩ else 0
  have hx' : IsIntegralFeasible (detLowerSpec (K + 1) N hN) σ x' := by
    rw [isIntegralFeasible_iff]
    intro t ht
    obtain ⟨k, s, hcov, hpos⟩ := (isIntegralFeasible_iff _ _ _).mp hx t ht
    refine ⟨k.castSucc, s, ?_, ?_⟩
    · rw [covers_iff] at hcov ⊢
      simpa [detLowerSpec] using hcov
    · simpa [x', k.isLt] using hpos
  have hcost : integralCost (detLowerSpec (K + 1) N hN) x' =
      integralCost (detLowerSpec K N hN) x := by
    rw [integralCost_eq, integralCost_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_castSucc]
    have hlast : (detLowerSpec (K + 1) N hN).cost (Fin.last K) * (x' t (Fin.last K) : ℝ) = 0 := by
      simp [x']
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [x', k.isLt, detLowerSpec]
  calc optInt (detLowerSpec (K + 1) N hN) σ
      ≤ integralCost (detLowerSpec (K + 1) N hN) x' := optInt_le_of_feasible _ hx'
    _ = integralCost (detLowerSpec K N hN) x := hcost

private theorem burstsSeq_map_castSucc (K N : ℕ) (hN : 1 ≤ N) (ks : List (Fin (K + 1))) :
    burstsSeq (detLowerSpec (K + 2) N hN) (ks.map Fin.castSucc) =
      burstsSeq (detLowerSpec (K + 1) N hN) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, burstsSeq, permitBurst]
    rw [ih]
    rfl

private theorem map_cost_castSucc (K N : ℕ) (hN : 1 ≤ N) (ks : List (Fin (K + 1))) :
    ((ks.map Fin.castSucc).map (detLowerSpec (K + 2) N hN).cost).sum =
      (ks.map (detLowerSpec (K + 1) N hN).cost).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    rfl

/-- Prefix-or-short dichotomy comparing an all-small burst trace `ks₀` against `advBursts` at
level `K + 1`. -/
private theorem advBursts_prefix_or_short (K N : ℕ) (hN : 1 ≤ N)
    (choose : List Bool → Fin (K + 2)) (fuel : ℕ) (hfuel : 0 < fuel) :
    ∀ (hist : List Bool) (ks₀ : List (Fin (K + 2))),
      IsBurstTrace (detLowerSpec (K + 2) N hN) choose hist ks₀ →
      (∀ j ∈ ks₀, j.val < K + 1) →
      let chooseS : List Bool → Fin (K + 1) :=
        fun s => if h : (choose s).val < K + 1 then ⟨(choose s).val, h⟩ else ⟨0, by omega⟩
      let ksS := advBursts (by omega) N hN chooseS hist fuel
      (∃ rem, ks₀ = ksS.map Fin.castSucc ++ rem) ∨
        (burstsSeq (detLowerSpec (K + 2) N hN) ks₀).length < fuel := by
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro hist ks₀ htr hsmall
    cases fuel with
    | zero => omega
    | succ fuel =>
      dsimp only
      cases ks₀ with
      | nil =>
        right
        simp [burstsSeq]
      | cons k ks₀' =>
        have hk_small : k.val < K + 1 := hsmall k (List.mem_cons_self)
        rcases htr with ⟨rfl, htr'⟩
        set chooseS : List Bool → Fin (K + 1) :=
          fun s => if h : (choose s).val < K + 1 then ⟨(choose s).val, h⟩ else ⟨0, by omega⟩
        have hcs : chooseS hist = ⟨(choose hist).val, hk_small⟩ := by
          dsimp only [chooseS]; simp only [hk_small, ↓reduceDIte]
        have hcast : Fin.castSucc (chooseS hist) = choose hist := by
          apply Fin.ext; simp [hcs]
        rw [advBursts]
        dsimp only
        set d := (detLowerSpec (K + 1) N hN).duration (chooseS hist)
        have hd_eq : (detLowerSpec (K + 2) N hN).duration (choose hist) = d := by
          simp [d, detLowerSpec, hcs]
        have hd_pos : 0 < d := (detLowerSpec (K + 1) N hN).duration_pos (chooseS hist)
        have hburst_eq : permitBurst (detLowerSpec (K + 1) N hN) (chooseS hist) =
            permitBurst (detLowerSpec (K + 2) N hN) (choose hist) := by
          simp [permitBurst, hd_eq, d]
        split_ifs with hlast hdone
        · left
          exact ⟨ks₀', by simp [hcast]⟩
        · left
          exact ⟨ks₀', by simp [hcast]⟩
        · have hlt : fuel + 1 - d < fuel + 1 := by omega
          have hpos : 0 < fuel + 1 - d := by omega
          have hrec := ih (fuel + 1 - d) hlt hpos
            (hist ++ permitBurst (detLowerSpec (K + 2) N hN) (choose hist)) ks₀' htr'
            (fun j hj => hsmall j (List.mem_cons_of_mem _ hj))
          dsimp only at hrec
          rw [hburst_eq]
          rcases hrec with ⟨rem, hrem⟩ | hshort
          · left
            refine ⟨rem, ?_⟩
            dsimp only [chooseS] at hcast ⊢
            rw [hrem]
            simp only [List.map_cons, List.cons_append, hcast]
          · right
            simp only [burstsSeq, List.length_append, permitBurst_length, hd_eq]
            omega

/-- Case 2 block decomposition bound: charging complete `I_{K+1}` blocks inside `ks₀` via the
inductive hypothesis and bounding the trailing incomplete block by `C_{K+1}`. -/
private theorem detLowerBound_case2_blocks (K N : ℕ) (hN : 1 ≤ N)
    (choose : List Bool → Fin (K + 2))
    (ih : ∀ (chooseS : List Bool → Fin (K + 1)) (hist : List Bool),
      let ksS := advBursts (by omega) N hN chooseS hist
        ((detLowerSpec (K + 1) N hN).duration ⟨K, by omega⟩)
      (ksS.map (detLowerSpec (K + 1) N hN).cost).sum ≥
        detLowerRatio (K + 1) N *
          optInt (detLowerSpec (K + 1) N hN) (burstsSeq (detLowerSpec (K + 1) N hN) ksS))
    (n : ℕ) :
    ∀ (hist : List Bool) (ks₀ : List (Fin (K + 2))),
      ks₀.length ≤ n →
      IsBurstTrace (detLowerSpec (K + 2) N hN) choose hist ks₀ →
      (∀ j ∈ ks₀, j.val < K + 1) →
      (ks₀.map (detLowerSpec (K + 2) N hN).cost).sum ≥
        detLowerRatio (K + 1) N *
          (optInt (detLowerSpec (K + 2) N hN)
            (burstsSeq (detLowerSpec (K + 2) N hN) (ks₀ ++ [⟨K + 1, by omega⟩])) -
            (detLowerSpec (K + 2) N hN).cost ⟨K, by omega⟩) := by
  induction n with
  | zero =>
    intro hist ks₀ hlen _ _
    have hnil : ks₀ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have hopt : optInt (detLowerSpec (K + 2) N hN)
        (burstsSeq (detLowerSpec (K + 2) N hN) [⟨K + 1, by omega⟩]) ≤
        (detLowerSpec (K + 2) N hN).cost ⟨K, by omega⟩ := by
      refine optInt_le_cost_of_rainy_lt _ _ ⟨K, by omega⟩ fun t ht => ?_
      have hle := burstsSeq_rainy_lt (detLowerSpec (K + 2) N hN) [] ⟨K + 1, by omega⟩ t
        (by simpa using ht)
      have hpos := (detLowerSpec (K + 2) N hN).duration_pos ⟨K, by omega⟩
      simp [burstsSeq] at hle
      omega
    have hρ : 0 ≤ detLowerRatio (K + 1) N := detLowerRatio_nonneg (K + 1) N
    simp only [List.nil_append, List.map_nil, List.sum_nil]
    nlinarith
  | succ n ih_n =>
    intro hist ks₀ hlen htr hsmall
    set D_small := (detLowerSpec (K + 1) N hN).duration ⟨K, by omega⟩
    have hD_pos : 0 < D_small := (detLowerSpec (K + 1) N hN).duration_pos ⟨K, by omega⟩
    have hdich := advBursts_prefix_or_short K N hN choose D_small hD_pos hist ks₀ htr hsmall
    dsimp only at hdich
    set chooseS : List Bool → Fin (K + 1) :=
      fun s => if h : (choose s).val < K + 1 then ⟨(choose s).val, h⟩ else ⟨0, by omega⟩
    set ksS := advBursts (by omega) N hN chooseS hist D_small
    rcases hdich with ⟨rem, hrem⟩ | hshort
    · have hS_spec := advBursts_spec (by omega) N hN chooseS D_small hD_pos hist
      have hS_ne : ksS ≠ [] := hS_spec.2.1
      have hS_len_pos : 0 < ksS.length := List.length_pos_iff.mpr hS_ne
      have hrem_len : rem.length ≤ n := by
        have := congr_arg List.length hrem
        simp only [List.length_append, List.length_map] at this
        omega
      rw [hrem] at htr hsmall
      rw [isBurstTrace_append] at htr
      have hrem_tr : IsBurstTrace (detLowerSpec (K + 2) N hN) choose
          (hist ++ burstsSeq (detLowerSpec (K + 2) N hN) (ksS.map Fin.castSucc)) rem := htr.2
      have hrem_small : ∀ j ∈ rem, j.val < K + 1 :=
        fun j hj => hsmall j (List.mem_append_right _ hj)
      have hrem_bound := ih_n
        (hist ++ burstsSeq (detLowerSpec (K + 2) N hN) (ksS.map Fin.castSucc))
        rem hrem_len hrem_tr hrem_small
      have hblock_ih := ih chooseS hist
      have hopt_emb : optInt (detLowerSpec (K + 2) N hN)
          (burstsSeq (detLowerSpec (K + 1) N hN) ksS) ≤
          optInt (detLowerSpec (K + 1) N hN) (burstsSeq (detLowerSpec (K + 1) N hN) ksS) :=
        optInt_detLowerSpec_succ_le (K + 1) (by omega) N hN _
      have hρ : 0 ≤ detLowerRatio (K + 1) N := detLowerRatio_nonneg (K + 1) N
      have hcost_split :
          ((ks₀).map (detLowerSpec (K + 2) N hN).cost).sum =
            (ksS.map (detLowerSpec (K + 1) N hN).cost).sum +
              (rem.map (detLowerSpec (K + 2) N hN).cost).sum := by
        rw [hrem, List.map_append, List.sum_append, map_cost_castSucc]
      have hseq_split :
          burstsSeq (detLowerSpec (K + 2) N hN) (ks₀ ++ [⟨K + 1, by omega⟩]) =
            burstsSeq (detLowerSpec (K + 1) N hN) ksS ++
              burstsSeq (detLowerSpec (K + 2) N hN) (rem ++ [⟨K + 1, by omega⟩]) := by
        rw [hrem, List.append_assoc, burstsSeq_append, burstsSeq_map_castSucc]
      have hsub := optInt_append_le (by omega) (detLowerSpec (K + 2) N hN)
        (burstsSeq (detLowerSpec (K + 1) N hN) ksS)
        (burstsSeq (detLowerSpec (K + 2) N hN) (rem ++ [⟨K + 1, by omega⟩]))
      rw [hcost_split, hseq_split]
      nlinarith
    · have hopt : optInt (detLowerSpec (K + 2) N hN)
          (burstsSeq (detLowerSpec (K + 2) N hN) (ks₀ ++ [⟨K + 1, by omega⟩])) ≤
          (detLowerSpec (K + 2) N hN).cost ⟨K, by omega⟩ := by
        refine optInt_le_cost_of_rainy_lt _ _ ⟨K, by omega⟩ fun t ht => ?_
        have hle := burstsSeq_rainy_lt (detLowerSpec (K + 2) N hN) ks₀ ⟨K + 1, by omega⟩ t ht
        have hDeq : (detLowerSpec (K + 2) N hN).duration ⟨K, by omega⟩ = D_small := rfl
        omega
      have hcost_nn : 0 ≤ (ks₀.map (detLowerSpec (K + 2) N hN).cost).sum :=
        List.sum_nonneg fun c hc => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
          exact le_of_lt ((detLowerSpec (K + 2) N hN).cost_pos j)
      have hρ : 0 ≤ detLowerRatio (K + 1) N := detLowerRatio_nonneg (K + 1) N
      nlinarith

/-- Final algebraic step of Case 2 in Lemma 2. -/
private theorem detLowerBound_case2_finish (K N : ℕ) (hN : 1 ≤ N)
    (choose : List Bool → Fin (K + 2)) (hist : List Bool)
    (ih : ∀ (chooseS : List Bool → Fin (K + 1)) (hist : List Bool),
      let ksS := advBursts (by omega) N hN chooseS hist
        ((detLowerSpec (K + 1) N hN).duration ⟨K, by omega⟩)
      (ksS.map (detLowerSpec (K + 1) N hN).cost).sum ≥
        detLowerRatio (K + 1) N *
          optInt (detLowerSpec (K + 1) N hN) (burstsSeq (detLowerSpec (K + 1) N hN) ksS))
    (ks₀ : List (Fin (K + 2)))
    (htr : IsBurstTrace (detLowerSpec (K + 2) N hN) choose hist ks₀)
    (hsmall : ∀ j ∈ ks₀, j.val < K + 1)
    (hopt_le_big : optInt (detLowerSpec (K + 2) N hN)
        (burstsSeq (detLowerSpec (K + 2) N hN) (ks₀ ++ [⟨K + 1, by omega⟩])) ≤
        (detLowerSpec (K + 2) N hN).cost ⟨K + 1, by omega⟩) :
    ((ks₀ ++ [(⟨K + 1, by omega⟩ : Fin (K + 2))]).map (detLowerSpec (K + 2) N hN).cost).sum ≥
      detLowerRatio (K + 2) N *
        optInt (detLowerSpec (K + 2) N hN)
          (burstsSeq (detLowerSpec (K + 2) N hN) (ks₀ ++ [⟨K + 1, by omega⟩])) := by
  set specBig := detLowerSpec (K + 2) N hN
  set lastK : Fin (K + 2) := ⟨K + 1, by omega⟩
  set algVal := ((ks₀ ++ [lastK]).map specBig.cost).sum
  set optVal := optInt specBig (burstsSeq specBig (ks₀ ++ [lastK]))
  set ρ := detLowerRatio (K + 1) N
  have hρ_nn : 0 ≤ ρ := detLowerRatio_nonneg (K + 1) N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hblocks := detLowerBound_case2_blocks K N hN choose ih ks₀.length hist ks₀ le_rfl htr hsmall
  have halg_split : algVal = (ks₀.map specBig.cost).sum + specBig.cost lastK := by
    simp [algVal]
  have hks₀_nn : 0 ≤ (ks₀.map specBig.cost).sum :=
    List.sum_nonneg fun c hc => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      exact le_of_lt (specBig.cost_pos j)
  have hcost_ratio : specBig.cost ⟨K + 1, by omega⟩ = (N : ℝ) * specBig.cost ⟨K, by omega⟩ := by
    simp [specBig, detLowerSpec, pow_succ']
  have halg_ge_big : specBig.cost ⟨K + 1, by omega⟩ ≤ algVal := by linarith
  have hCK_le : specBig.cost ⟨K, by omega⟩ ≤ algVal / (N : ℝ) := by
    rw [le_div_iff₀ hNpos]
    linarith
  have hkey : algVal + ρ * specBig.cost ⟨K, by omega⟩ ≥ (ρ + 1) * optVal := by
    linarith
  have hmul : algVal * (1 + ρ / (N : ℝ)) ≥ (ρ + 1) * optVal := by
    have h1 : ρ * specBig.cost ⟨K, by omega⟩ ≤ algVal * (ρ / (N : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left hCK_le hρ_nn
      calc ρ * specBig.cost ⟨K, by omega⟩
          ≤ ρ * (algVal / (N : ℝ)) := h2
        _ = algVal * (ρ / (N : ℝ)) := by ring
    linarith
  have hden_pos : 0 < 1 + ρ / (N : ℝ) := by positivity
  have hdiv : algVal ≥ ((ρ + 1) / (1 + ρ / (N : ℝ))) * optVal := by
    rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  have hopt_nn : 0 ≤ optVal := optInt_nonneg (by omega) specBig _
  have hmin : detLowerRatio (K + 2) N ≤ (ρ + 1) / (1 + ρ / (N : ℝ)) := by
    simp [detLowerRatio, ρ]
  nlinarith

/-- Inductive deterministic lower bound on `detLowerSpec K N`: for every `K ≥ 1`, `N ≥ 1`, and
every lazy decision rule `choose : List Bool → Fin K`, the burst sequence `advBursts` achieves
cost at least `detLowerRatio K N * optInt`. -/
private theorem detLowerBound_induction (K : ℕ) (hK : 1 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    ∀ (choose : List Bool → Fin K) (hist : List Bool),
      let ks := advBursts hK N hN choose hist ((detLowerSpec K N hN).duration ⟨K - 1, by omega⟩)
      (ks.map (detLowerSpec K N hN).cost).sum ≥
        detLowerRatio K N * optInt (detLowerSpec K N hN) (burstsSeq (detLowerSpec K N hN) ks) := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero =>
      intro choose hist
      dsimp only [detLowerRatio]
      rw [one_mul]
      set ks := advBursts (by omega) N hN choose hist
        ((detLowerSpec 1 N hN).duration ⟨0, by omega⟩)
      have hspec := advBursts_spec (by omega) N hN choose 1 (by omega) hist
      have hne : ks ≠ [] := hspec.2.1
      have hcost : (ks.map (detLowerSpec 1 N hN).cost).sum ≥ 1 := by
        cases hks : ks with
        | nil => exact False.elim (hne hks)
        | cons k ks' =>
          have hge0 : 0 ≤ (ks'.map (detLowerSpec 1 N hN).cost).sum :=
            List.sum_nonneg fun c hc => by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
              exact le_of_lt ((detLowerSpec 1 N hN).cost_pos j)
          have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
          have hck : (detLowerSpec 1 N hN).cost k = 1 := by simp [detLowerSpec, hk0]
          simp [hck]
          linarith
      have hopt : optInt (detLowerSpec 1 N hN) (burstsSeq (detLowerSpec 1 N hN) ks) ≤ 1 := by
        have hle := optInt_le_cost_of_rainy_lt (detLowerSpec 1 N hN)
          (burstsSeq (detLowerSpec 1 N hN) ks) ⟨0, by omega⟩ hspec.2.2.1
        simpa [detLowerSpec] using hle
      linarith
    | succ K =>
      intro choose hist
      set specBig := detLowerSpec (K + 2) N hN
      set D_big := specBig.duration ⟨K + 1, by omega⟩
      have hD_big_pos : 0 < D_big := specBig.duration_pos ⟨K + 1, by omega⟩
      set ks := advBursts (by omega) N hN choose hist D_big
      have hspec := advBursts_spec (by omega) N hN choose D_big hD_big_pos hist
      have hopt_le_big : optInt specBig (burstsSeq specBig ks) ≤ specBig.cost ⟨K + 1, by omega⟩ :=
        optInt_le_cost_of_rainy_lt specBig (burstsSeq specBig ks) ⟨K + 1, by omega⟩ hspec.2.2.1
      rcases hspec.2.2.2.1 with hfull | ⟨ks₀, hks_eq, hsmall⟩
      · by_cases hasBig : (⟨K + 1, by omega⟩ : Fin (K + 2)) ∈ ks
        · have hne : ks ≠ [] := hspec.2.1
          set ks₀ := ks.dropLast
          set k_last := ks.getLast hne
          have hks_eq : ks = ks₀ ++ [k_last] := (List.dropLast_append_getLast hne).symm
          have hsmall' := hspec.2.2.2.2 ks₀ k_last hks_eq
          have hk_last : k_last = ⟨K + 1, by omega⟩ := by
            rw [hks_eq, List.mem_append, List.mem_singleton] at hasBig
            rcases hasBig with hmem | hEq
            · exact False.elim (by have h := hsmall' _ hmem; dsimp only at h; omega)
            · exact hEq.symm
          have hks_eq' : ks = ks₀ ++ [⟨K + 1, by omega⟩] := by rw [hks_eq, hk_last]
          have htr : IsBurstTrace specBig choose hist ks := hspec.1
          rw [hks_eq', isBurstTrace_append] at htr
          have hopt' : optInt specBig (burstsSeq specBig (ks₀ ++ [⟨K + 1, by omega⟩])) ≤
              specBig.cost ⟨K + 1, by omega⟩ := by rwa [← hks_eq']
          change (ks.map specBig.cost).sum ≥
            detLowerRatio (K + 2) N * optInt specBig (burstsSeq specBig ks)
          rw [hks_eq']
          exact detLowerBound_case2_finish K N hN choose hist (ih (by omega)) ks₀ htr.1
            (fun j hj => by have := hsmall' j hj; omega) hopt'
        · have hall_small : ∀ k ∈ ks, k.val ≤ K := by
            intro k hk
            by_contra hgt
            have hklt := k.isLt
            have heq : k = ⟨K + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact hasBig (heq ▸ hk)
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hper_day : ∀ k ∈ ks,
              ((specBig.duration k : ℕ) : ℝ) ≤ (N : ℝ) ^ K * specBig.cost k := by
            intro k hk
            have hk_le : k.val ≤ K := hall_small k hk
            simp only [specBig, detLowerSpec, Nat.cast_pow]
            rw [← pow_add]
            exact pow_le_pow_right₀ hN1 (by omega)
          have hsum_dur : ((burstsSeq specBig ks).length : ℝ) ≤
              (N : ℝ) ^ K * (ks.map specBig.cost).sum := by
            rw [burstsSeq_length]
            suffices ∀ l : List (Fin (K + 2)),
                (∀ k ∈ l, ((specBig.duration k : ℕ) : ℝ) ≤ (N : ℝ) ^ K * specBig.cost k) →
                ((l.map specBig.duration).sum : ℝ) ≤ (N : ℝ) ^ K * (l.map specBig.cost).sum from
              this ks hper_day
            intro l hl
            induction l with
            | nil => simp
            | cons k l' ih_l =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add]
              have h1 := hl k List.mem_cons_self
              have h2 := ih_l (fun j hj => hl j (List.mem_cons_of_mem _ hj))
              linarith
          have hD_le_len : (N : ℝ) ^ (2 * (K + 1)) ≤ ((burstsSeq specBig ks).length : ℝ) := by
            have h1 : N ^ (2 * (K + 1)) ≤ (burstsSeq specBig ks).length := hfull
            exact_mod_cast h1
          have hcost_ge : (N : ℝ) * specBig.cost ⟨K + 1, by omega⟩ ≤ (ks.map specBig.cost).sum := by
            have hpow : (N : ℝ) ^ (2 * (K + 1)) = (N : ℝ) ^ K * ((N : ℝ) * (N : ℝ) ^ (K + 1)) := by
              rw [← pow_succ', ← pow_add]
              congr 1; omega
            have hNk_pos : (0 : ℝ) < (N : ℝ) ^ K := pow_pos hNpos K
            have hmul : (N : ℝ) ^ K * ((N : ℝ) * specBig.cost ⟨K + 1, by omega⟩) ≤
                (N : ℝ) ^ K * (ks.map specBig.cost).sum := by
              have hcost_eq : specBig.cost ⟨K + 1, by omega⟩ = (N : ℝ) ^ (K + 1) := rfl
              rw [hcost_eq, ← hpow]
              exact le_trans hD_le_len hsum_dur
            exact le_of_mul_le_mul_left hmul hNk_pos
          have hratio_le : detLowerRatio (K + 2) N ≤ (N : ℝ) := by
            simp [detLowerRatio]
          have hopt_nonneg : 0 ≤ optInt specBig (burstsSeq specBig ks) :=
            optInt_nonneg (by omega) specBig _
          have hstep1 : detLowerRatio (K + 2) N * optInt specBig (burstsSeq specBig ks) ≤
              (N : ℝ) * optInt specBig (burstsSeq specBig ks) :=
            mul_le_mul_of_nonneg_right hratio_le hopt_nonneg
          have hstep2 : (N : ℝ) * optInt specBig (burstsSeq specBig ks) ≤
              (N : ℝ) * specBig.cost ⟨K + 1, by omega⟩ :=
            mul_le_mul_of_nonneg_left hopt_le_big (le_of_lt hNpos)
          change (ks.map specBig.cost).sum ≥
            detLowerRatio (K + 2) N * optInt specBig (burstsSeq specBig ks)
          linarith
      · have hlast_eq : (⟨K + 2 - 1, by omega⟩ : Fin (K + 2)) = ⟨K + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hks_eq' : ks = ks₀ ++ [⟨K + 1, by omega⟩] := by
          simpa [hlast_eq] using hks_eq
        have htr : IsBurstTrace specBig choose hist ks := hspec.1
        rw [hks_eq', isBurstTrace_append] at htr
        have hopt' : optInt specBig (burstsSeq specBig (ks₀ ++ [⟨K + 1, by omega⟩])) ≤
            specBig.cost ⟨K + 1, by omega⟩ := by rwa [← hks_eq']
        change (ks.map specBig.cost).sum ≥
          detLowerRatio (K + 2) N * optInt specBig (burstsSeq specBig ks)
        rw [hks_eq']
        exact detLowerBound_case2_finish K N hN choose hist (ih (by omega)) ks₀ htr.1
          (fun j hj => by have := hsmall j hj; omega) hopt'

/-- Lemma 2 (`lem:detalglowerbound`): for every `K ≥ 1` and `ρ < K`, there exists a permit catalog
of size `K` on which no deterministic online algorithm is `ρ`-competitive. -/
theorem exists_spec_not_detCompetitive_of_lt {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ : ρ < (K : ℝ)) :
    ∃ spec : PermitSpec K, ∀ alg : DetOnlineAlg spec, ¬ alg.IsCompetitive ρ := by
  have htend := tendsto_detLowerRatio K hK
  have hev : ∀ᶠ N : ℕ in atTop, ρ < detLowerRatio K N :=
    htend.eventually (lt_mem_nhds hρ)
  obtain ⟨N, hN1, hNρ⟩ := (eventually_ge_atTop 1 |>.and hev).exists
  refine ⟨detLowerSpec K N hN1, fun alg hcomp => ?_⟩
  let choose := extractLazyChoose (by omega) alg
  set D_top := (detLowerSpec K N hN1).duration ⟨K - 1, by omega⟩
  have hD_pos : 0 < D_top := (detLowerSpec K N hN1).duration_pos ⟨K - 1, by omega⟩
  set ks := advBursts hK N hN1 choose [] D_top
  set σ := burstsSeq (detLowerSpec K N hN1) ks
  have hspec := advBursts_spec hK N hN1 choose D_top hD_pos []
  have htr : IsBurstTrace (detLowerSpec K N hN1) choose [] ks := hspec.1
  have hne : ks ≠ [] := hspec.2.1
  have hlazy_eq := (lazyCost_burstsSeq_of_trace (detLowerSpec K N hN1) choose ks htr).2
  have hlazy_le := lazyCost_extractLazy_le (by omega) alg σ
  have hind := detLowerBound_induction K hK N hN1 choose []
  have hopt_pos : 0 < optInt (detLowerSpec K N hN1) σ := by
    cases hks : ks with
    | nil => exact False.elim (hne hks)
    | cons k ks' =>
      have hσ_eq : σ = true :: (List.replicate ((detLowerSpec K N hN1).duration k - 1) false ++
          burstsSeq (detLowerSpec K N hN1) ks') := by
        simp [σ, hks, burstsSeq, permitBurst]
      have hlen_pos : 0 < σ.length := by rw [hσ_eq]; simp
      have h0 : σ[0]'hlen_pos = true := by simp [hσ_eq]
      have hmin : ∀ j : Fin K, (1 : ℝ) ≤ (detLowerSpec K N hN1).cost j := by
        intro j
        have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        simpa [detLowerSpec] using one_le_pow₀ hN1R (n := j.val)
      have hle := le_trans
        (le_optFrac_of_rainy (by omega) (detLowerSpec K N hN1) (t₀ := ⟨0, hlen_pos⟩) h0 hmin)
        (optFrac_le_optInt (by omega) (detLowerSpec K N hN1) σ)
      linarith
  have hcomp_σ := (DetOnlineAlg.isCompetitive_iff alg ρ).mp hcomp σ
  have hcost_ge : detLowerRatio K N * optInt (detLowerSpec K N hN1) σ ≤ alg.cost σ := by
    linarith
  nlinarith

/-- Lemma 2 (`lem:detalglowerbound`, global form): no deterministic competitive ratio strictly
below `K` is achievable for the `K`-permit PPP. -/
theorem not_isDetCompetitive_of_lt {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ : ρ < (K : ℝ)) :
    ¬ IsDetCompetitive K ρ := by
  intro h
  obtain ⟨spec, hno⟩ := exists_spec_not_detCompetitive_of_lt hK hρ
  obtain ⟨alg, halg⟩ := (isDetCompetitive_iff K ρ).mp h spec
  exact hno alg halg

/-- Theorem 1 (`thm:deterministic`): the deterministic competitive ratio for the online Parking
Permit Problem with `K ≥ 1` permits is exactly `K`. -/
theorem isLeast_detCompetitiveRatio {K : ℕ} (hK : 1 ≤ K) :
    IsLeast { ρ : ℝ | IsDetCompetitive K ρ } (K : ℝ) := by
  refine ⟨(isDetCompetitive_iff K (K : ℝ)).mpr
    (fun spec => ⟨detPrimalDualAlg (by omega) spec, detPrimalDualAlg_isCompetitive _ spec⟩), ?_⟩
  intro ρ hρ
  by_contra hlt
  push Not at hlt
  exact not_isDetCompetitive_of_lt hK hlt hρ

end Papers.arxiv_2607_08262

