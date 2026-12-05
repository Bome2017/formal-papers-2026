module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Yamada, "Forman--Ricci Curvature on
   Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes", arXiv:2605.15685,
   https://arxiv.org/abs/2605.15685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15685.Monotonicity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity and Hypothesis Sharpness for Persistent-Simplex Monotonicity

Concrete contact-sequence constructions establishing joint non-vacuity of both the strict-inequality
and equality regimes of `prop_monotonicity`, together with compiling sharpness counterexamples
showing that vertex-order compatibility cannot be omitted from `\label{prop:monotonicity}` and why
the literal map $\Phi$ written in the source proof must swap the shared vertex (`prismPhi`), from
Taiki Yamada, *Forman--Ricci Curvature on Contact-Sequence Temporal Networks via Spatiotemporal
Prism Complexes* (`arXiv:2605.15685`), under standard Lean axioms.

## Main declarations

- `completeWitnessCS`, `completeWitnessCS_def`, `strictWitnessCS`, `eqWitnessCS`.
- `monotonicity_nonvacuity_strict_and_eq`.
- `prop_monotonicity_counterexample_without_orderCompat`.
- `literal_prism_phi_not_parallel`.

## Source correspondence

- `main.tex`:
  - Joint non-vacuity of strict (`> 0`) and equality (`= 0`) regimes:
    `monotonicity_nonvacuity_strict_and_eq`.
  - Sharpness counterexample when an intermediate vertex `u < w < v` persists:
    `prop_monotonicity_counterexample_without_orderCompat`.
  - Non-parallelism of edges sharing a `2`-simplex (explaining the swap in `prismPhi`):
    `literal_prism_phi_not_parallel`.

## Formalization Notes

- Verifies the counterexamples documented in `README.md#formalization-notes` for
  `\label{prop:monotonicity}`.
-/

public section

namespace Papers.arxiv_2605_15685

open PreAbstractSimplicialComplex ContactSequence

section SharpnessAndWitnesses

/-- Complete contact sequence on `Fin n` over active times `0, 1, 2`. -/
def completeWitnessCS (n : ℕ) : ContactSequence (Fin n) where
  contacts := {p : Fin n × Fin n × ℝ | p.2.2 ∈ ({0, 1, 2} : Set ℝ) ∧ p.1 ≠ p.2.1}
  finite_contacts :=
    (Set.finite_univ.prod (Set.finite_univ.prod
      ((Set.finite_singleton 2).insert 1 |>.insert 0))).subset
      fun _ hp ↦ ⟨trivial, trivial, hp.1⟩
  loopless hp := hp.2

/-- Definitional equation for `completeWitnessCS`. -/
lemma completeWitnessCS_def (n : ℕ) :
    completeWitnessCS n =
      { contacts := {p : Fin n × Fin n × ℝ | p.2.2 ∈ ({0, 1, 2} : Set ℝ) ∧ p.1 ≠ p.2.1}
        finite_contacts :=
          (Set.finite_univ.prod (Set.finite_univ.prod
            ((Set.finite_singleton 2).insert 1 |>.insert 0))).subset
            fun _ hp ↦ ⟨trivial, trivial, hp.1⟩
        loopless := fun hp ↦ hp.2 } :=
  (rfl)

/-- Complete-triangle contact sequence on `Fin 3` over active times `0, 1, 2`. -/
abbrev strictWitnessCS : ContactSequence (Fin 3) := completeWitnessCS 3

/-- Persistent single-edge contact sequence on `Fin 2` over active times `0, 1, 2`. -/
abbrev eqWitnessCS : ContactSequence (Fin 2) := completeWitnessCS 2

private lemma prodMk_snd_inj {V : Type*} (t : ℝ) : Function.Injective (fun x : V ↦ (x, t)) :=
  fun _ _ h ↦ (Prod.ext_iff.mp h).1

private lemma image_pair_eq {V : Type*} [DecidableEq V] (u v : V) (t : ℝ) :
    ({u, v} : Finset V).image (fun x ↦ (x, t)) = {(u, t), (v, t)} := by simp

private lemma mem_spacetimeFlag_image {V : Type*} [DecidableEq V] {C : ContactSequence V}
    {t : ℝ} {σ : Finset V} (hσ : σ ∈ C.spatialFlagComplex t) :
    σ.image (fun x ↦ (x, t)) ∈ C.spacetimeFlagComplex t := by
  rw [mem_spacetimeFlagComplex_iff]
  refine ⟨?_, fun p hp ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp; rfl⟩
  have himg : (σ.image (fun x ↦ (x, t))).image Prod.fst = σ := by ext x; simp
  rwa [himg]

private lemma mem_prismStack_of_distinct_times {V : Type*} [LinearOrder V]
    {C : ContactSequence V} {K : ℕ} {τ : Finset (V × ℝ)}
    (hτ : τ ∈ C.spatiotemporalPrismComplex K)
    {p q : V × ℝ} (hp : p ∈ τ) (hq : q ∈ τ) (hpq : p.2 < q.2) :
    (p.2, q.2) ∈ C.activeTimePairs K ∧ τ ∈ C.prismStack p.2 q.2 := by
  rcases mem_spatiotemporalPrismComplex_iff.mp hτ with ⟨s, _, hτs⟩ | ⟨⟨s₁, s₂⟩, hs, hτp⟩
  · have hps := (mem_spacetimeFlagComplex_iff.mp hτs).2 p hp
    have hqs := (mem_spacetimeFlagComplex_iff.mp hτs).2 q hq
    exact absurd (hps.trans hqs.symm) hpq.ne
  · obtain ⟨σ, _, hτh⟩ := mem_prismStack_iff.mp hτp
    have hs_lt := C.lt_of_mem_activeTimePairs hs
    rcases snd_subset_pair_of_mem_hatcherPrism hτh hp with hp2 | hp2 <;>
      rcases snd_subset_pair_of_mem_hatcherPrism hτh hq with hq2 | hq2
    · exact absurd (hp2.trans hq2.symm) hpq.ne
    · rw [hp2, hq2]; exact ⟨hs, hτp⟩
    · rw [hp2, hq2] at hpq; exact absurd hs_lt (not_lt.mpr hpq.le)
    · exact absurd (hp2.trans hq2.symm) hpq.ne

private lemma fst_le_of_mem_hatcherPrism_pair {V : Type*} [LinearOrder V]
    {σ : Finset V} {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    {τ : Finset (V × ℝ)} (hτ : τ ∈ hatcherPrism σ s₁ s₂) {p q : V × ℝ}
    (hp : p ∈ τ) (hq : q ∈ τ) (hp2 : p.2 = s₁) (hq2 : q.2 = s₂) : p.1 ≤ q.1 := by
  obtain ⟨-, k, _, hsub⟩ := mem_hatcherPrism_iff.mp hτ
  have hmem {r : V × ℝ} (hr : r ∈ τ) : (r.1 ≤ k ∧ r.2 = s₁) ∨ (k ≤ r.1 ∧ r.2 = s₂) := by
    rcases Finset.mem_union.mp (hsub hr) with h | h <;>
      obtain ⟨_, hv, hveq⟩ := Finset.mem_image.mp h <;> [left; right] <;>
      exact ⟨(congrArg Prod.fst hveq) ▸ (Finset.mem_filter.mp hv).2,
        (congrArg Prod.snd hveq).symm⟩
  exact ((hmem hp).elim (·.1) (fun h ↦ absurd (hp2.symm.trans h.2) hs.ne)).trans
    ((hmem hq).elim (fun h ↦ absurd (hq2.symm.trans h.2) hs.ne.symm) (·.1))

private lemma triple_mem_hatcherPrism_left {V : Type*} [LinearOrder V]
    {σ : Finset V} {u v w : V} {t t' : ℝ}
    (hu : u ∈ σ) (hv : v ∈ σ) (hw : w ∈ σ) (huv : u ≤ v) (hvw : v ≤ w) :
    ({(u, t), (v, t), (w, t')} : Finset (V × ℝ)) ∈ hatcherPrism σ t t' := by
  refine mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, v, hv, fun p hp ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩, rfl⟩)
  · exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hvw⟩, rfl⟩)

private lemma triple_mem_hatcherPrism_right {V : Type*} [LinearOrder V]
    {σ : Finset V} {w u v : V} {t' t : ℝ}
    (hw : w ∈ σ) (hu : u ∈ σ) (hv : v ∈ σ) (hwu : w ≤ u) (huv : u ≤ v) :
    ({(w, t'), (u, t), (v, t)} : Finset (V × ℝ)) ∈ hatcherPrism σ t' t := by
  refine mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, u, hu, fun p hp ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwu⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, le_rfl⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩, rfl⟩)

private lemma singleton_mem_hatcherPrism_pair {V : Type*} [LinearOrder V]
    {σ : Finset V} {w : V} (hw : w ∈ σ) (s₁ s₂ : ℝ) :
    ({(w, s₁), (w, s₂)} : Finset (V × ℝ)) ∈ hatcherPrism σ s₁ s₂ := by
  refine mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, w, hw, fun p hp ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, le_rfl⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, le_rfl⟩, rfl⟩)

private lemma completeWitnessCS_mem_activeTimes {n : ℕ} (hn : 2 ≤ n) {t : ℝ} :
    t ∈ (completeWitnessCS n).activeTimes ↔ t = 0 ∨ t = 1 ∨ t = 2 := by
  simp only [mem_activeTimes_iff, completeWitnessCS_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, ht, _⟩ ↦ ht, fun ht ↦ ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ht, ?_⟩⟩
  simp

private lemma activeTimesList_eq_012 {V : Type*} {C : ContactSequence V}
    (hmem : ∀ t, t ∈ C.activeTimes ↔ t = 0 ∨ t = 1 ∨ t = 2) :
    C.activeTimesList = [0, 1, 2] := by
  have hfin : C.activeTimesFinset = ({0, 1, 2} : Finset ℝ) := by
    ext t; simp only [mem_activeTimesFinset_iff, hmem, Finset.mem_insert, Finset.mem_singleton]
  have hlen : C.activeTimesList.length = 3 := by
    rw [activeTimesList_def, Finset.length_sort, hfin,
      Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  have hsort := C.activeTimesList_sortedLT
  have hmemL : ∀ t : ℝ, t ∈ C.activeTimesList ↔ t = 0 ∨ t = 1 ∨ t = 2 :=
    fun t ↦ by rw [mem_activeTimesList_iff, hmem]
  match hL : C.activeTimesList with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rw [hL] at hlen; simp at hlen
  | [a, b, c] =>
    rw [hL] at hsort hmemL
    have hab : [a, b, c][0] < [a, b, c][1] := hsort.getElem_lt_getElem_iff.mpr (by decide)
    have hbc : [a, b, c][1] < [a, b, c][2] := hsort.getElem_lt_getElem_iff.mpr (by decide)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hab hbc
    have ha := (hmemL a).mp (by simp)
    have hb := (hmemL b).mp (by simp)
    have hc := (hmemL c).mp (by simp)
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> first | rfl | linarith

private lemma witness_activeTimePairs {V : Type*} {C : ContactSequence V}
    (hmem : ∀ t, t ∈ C.activeTimes ↔ t = 0 ∨ t = 1 ∨ t = 2) :
    ∀ t₁ t₂ : ℝ, (t₁, t₂) ∈ C.activeTimePairs 1 ↔ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 2) := by
  have hlist := activeTimesList_eq_012 hmem
  have hlen : C.activeTimesList.length = 3 := by rw [hlist]; rfl
  have hget (k : ℕ) (hk : k < C.activeTimesList.length) (hk3 : k < 3) :
      C.activeTimesList[k] = ([0, 1, 2] : List ℝ)[k] :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem hk, hlist, List.getElem?_eq_getElem hk3])
  intro t₁ t₂; rw [mem_activeTimePairs_iff]; constructor
  · rintro ⟨i, j, hi, hj, hpos, hle, heq⟩
    have hi3 : i < 3 := hlen ▸ hi
    have hj3 : j < 3 := hlen ▸ hj
    rw [hget i hi hi3, hget j hj hj3] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨0, 1, by omega, by omega, by omega, by omega, ?_⟩
      simp [hget 0 (by omega) (by omega), hget 1 (by omega) (by omega)]
    · refine ⟨1, 2, by omega, by omega, by omega, by omega, ?_⟩
      simp [hget 1 (by omega) (by omega), hget 2 (by omega) (by omega)]

private lemma completeWitnessCS_spatialFlag_iff {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t = 0 ∨ t = 1 ∨ t = 2) {σ : Finset (Fin n)} :
    σ ∈ (completeWitnessCS n).spatialFlagComplex t ↔ σ.Nonempty := by
  rw [mem_spatialFlagComplex_iff]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun x _ ↦ ?_, fun x _ y _ hxy ↦ ?_⟩⟩
  · rw [mem_activeVerticesAt_iff]
    by_cases hx : x.1 = 0
    · refine ⟨⟨1, by omega⟩, instantaneousGraph_adj.mpr (Or.inl ?_)⟩
      rw [completeWitnessCS_def]
      exact ⟨ht, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    · refine ⟨⟨0, by omega⟩, instantaneousGraph_adj.mpr (Or.inl ?_)⟩
      rw [completeWitnessCS_def]
      exact ⟨ht, fun h ↦ hx (congrArg Fin.val h)⟩
  · rw [instantaneousGraph_adj, completeWitnessCS_def]
    exact Or.inl ⟨ht, hxy⟩

private lemma univ_A2 {V : Type*} [Fintype V] [LinearOrder V] {C : ContactSequence V}
    (hpairs : ∀ t₁ t₂ : ℝ, (t₁, t₂) ∈ C.activeTimePairs 1 ↔
      (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 2))
    (huniv0 : (Finset.univ : Finset V) ∈ C.spatialFlagComplex 0)
    (huniv1 : (Finset.univ : Finset V) ∈ C.spatialFlagComplex 1)
    (huniv2 : (Finset.univ : Finset V) ∈ C.spatialFlagComplex 2)
    {e : Finset V} (he2 : e.card = 2) :
    ∀ e' ∈ parallelPrism C 1 1 e,
      ∃ t' : ℝ, ((1, t') ∈ C.activeTimePairs 1 ∨ (t', 1) ∈ C.activeTimePairs 1) ∧
        ∃ σ ∈ C.spatialFlagComplex 1 ⊓ C.spatialFlagComplex t',
          e ⊆ σ ∧ (e' ∈ hatcherPrism σ 1 t' ∨ e' ∈ hatcherPrism σ t' 1) := by
  intro e' he'
  rw [mem_parallelPrism] at he'; obtain ⟨hpar, he'not⟩ := he'
  have hest2 : (e.image (fun x ↦ (x, (1 : ℝ)))).card = 2 := by
    rw [Finset.card_image_of_injective _ (prodMk_snd_inj 1), he2]
  have he'2 : e'.card = 2 := by rw [← hpar.card_eq, hest2]
  have hest_mem := C.spacetimeFlagComplex_le_spatiotemporalPrismComplex 1 1
    (mem_spacetimeFlag_image (((C.spatialFlagComplex 1).isRelLowerSet_faces huniv1).2
      (Finset.subset_univ _) (Finset.card_pos.mp (by rw [he2]; decide))))
  have hred := (isParallel_one_simplex_iff hest_mem hpar.mem_right hest2 he'2 hpar.ne').mp hpar
  obtain ⟨p, hp⟩ := hred.1; rw [Finset.mem_inter] at hp
  have hp2 : p.2 = 1 := by
    obtain ⟨x, _, hpx⟩ := Finset.mem_image.mp hp.1; exact (congrArg Prod.snd hpx).symm
  rcases mem_spatiotemporalPrismComplex_iff.mp hpar.mem_right with
    ⟨s, _, he's⟩ | ⟨⟨s₁, s₂⟩, hs, he'p⟩
  · exact absurd (((mem_spacetimeFlagComplex_iff.mp he's).2 p hp.2).symm.trans hp2 ▸ he's) he'not
  · obtain ⟨σ, _, he'h⟩ := mem_prismStack_iff.mp he'p
    have he'u := hatcherPrism_mono (Finset.subset_univ σ) s₁ s₂ he'h
    rcases (hpairs s₁ s₂).mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, Or.inr ((hpairs 0 1).mpr (Or.inl ⟨rfl, rfl⟩)), Finset.univ, ⟨huniv1, huniv0⟩,
        Finset.subset_univ _, Or.inr he'u⟩
    · exact ⟨2, Or.inl ((hpairs 1 2).mpr (Or.inr ⟨rfl, rfl⟩)), Finset.univ, ⟨huniv1, huniv2⟩,
        Finset.subset_univ _, Or.inl he'u⟩

private lemma cof₂Prism_one_subset {V : Type*} [LinearOrder V] {C : ContactSequence V}
    (hpairs : ∀ t₁ t₂ : ℝ, (t₁, t₂) ∈ C.activeTimePairs 1 ↔
      (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 2))
    {u v : V} (huv : u < v) {T : Finset (V × ℝ)} (hT : T ∈ cof₂Prism C 1 1 {u, v}) :
    ∃ r : V × ℝ, T = {(u, (1 : ℝ)), (v, (1 : ℝ)), r} ∧
      ((r.2 = 0 ∧ r.1 ≤ u) ∨ (r.2 = 2 ∧ v ≤ r.1)) := by
  rw [mem_cof₂Prism] at hT; obtain ⟨hTK, heT, hT3, hTnot⟩ := hT
  have hut : (u, (1 : ℝ)) ∈ T := heT.subset (Finset.mem_image_of_mem _ (by simp))
  have hvt : (v, (1 : ℝ)) ∈ T := heT.subset (Finset.mem_image_of_mem _ (by simp))
  have hne : ∃ r ∈ T, r.2 ≠ (1 : ℝ) := by
    by_contra hnone; push Not at hnone
    exact hTnot (mem_spacetimeFlagComplex_of_forall_snd_eq hTK hnone)
  obtain ⟨r, hrT, hr2⟩ := hne
  have hTeq : T = {(u, (1 : ℝ)), (v, (1 : ℝ)), r} := by
    have hsub : {(u, (1 : ℝ)), (v, (1 : ℝ)), r} ⊆ T := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hnot1 : (u, (1 : ℝ)) ∉ ({(v, (1 : ℝ)), r} : Finset (V × ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact huv.ne h1
      · exact hr2 h2.symm
    have hcard3 : ({(u, (1 : ℝ)), (v, (1 : ℝ)), r} : Finset (V × ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnot1,
        Finset.card_pair (fun h ↦ hr2 (congrArg Prod.snd h).symm)]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨r, hTeq, ?_⟩
  rcases lt_or_gt_of_ne hr2 with hlt | hgt
  · obtain ⟨hpair, hstack⟩ := mem_prismStack_of_distinct_times hTK hrT hut hlt
    have hr0 : r.2 = 0 := by
      rcases (hpairs r.2 1).mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · norm_num at h2
    obtain ⟨σ, _, hTh⟩ := mem_prismStack_iff.mp hstack
    exact Or.inl ⟨hr0, fst_le_of_mem_hatcherPrism_pair hlt hTh hrT hut rfl rfl⟩
  · obtain ⟨hpair, hstack⟩ := mem_prismStack_of_distinct_times hTK hvt hrT hgt
    have hr2' : r.2 = 2 := by
      rcases (hpairs 1 r.2).mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · norm_num at h1
      · exact h2
    obtain ⟨σ, _, hTh⟩ := mem_prismStack_iff.mp hstack
    exact Or.inr ⟨hr2', fst_le_of_mem_hatcherPrism_pair hgt hTh hvt hrT rfl rfl⟩

private lemma mem_cof₂Prism_univ_0 {V : Type*} [Fintype V] [LinearOrder V] {C : ContactSequence V}
    (hp01 : ((0 : ℝ), (1 : ℝ)) ∈ C.activeTimePairs 1)
    (huniv0 : (Finset.univ : Finset V) ∈ C.spatialFlagComplex 0)
    (huniv1 : (Finset.univ : Finset V) ∈ C.spatialFlagComplex 1)
    {w u v : V} (hwu : w ≤ u) (huv : u < v) :
    ({(u, (1 : ℝ)), (v, (1 : ℝ)), (w, (0 : ℝ))} : Finset (V × ℝ)) ∈ cof₂Prism C 1 1 {u, v} := by
  rw [mem_cof₂Prism]
  refine ⟨C.prismStack_le_spatiotemporalPrismComplex 1 hp01
      (mem_prismStack_iff.mpr ⟨Finset.univ, ⟨huniv0, huniv1⟩, ?_⟩), ?_, ?_, ?_⟩
  · have heq : ({(u, (1 : ℝ)), (v, (1 : ℝ)), (w, (0 : ℝ))} : Finset (V × ℝ)) =
        {(w, (0 : ℝ)), (u, (1 : ℝ)), (v, (1 : ℝ))} := by ext x; simp; tauto
    rw [heq]
    exact triple_mem_hatcherPrism_right (Finset.mem_univ w) (Finset.mem_univ u)
      (Finset.mem_univ v) hwu huv.le
  · rw [image_pair_eq, Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ by simp at hx ⊢; tauto, fun heq ↦ ?_⟩
    have hm : (w, (0 : ℝ)) ∈ ({(u, (1 : ℝ)), (v, (1 : ℝ))} : Finset (V × ℝ)) := by rw [heq]; simp
    simp at hm
  · have hnot : (u, (1 : ℝ)) ∉ ({(v, (1 : ℝ)), (w, (0 : ℝ))} : Finset (V × ℝ)) := by
      simp [huv.ne]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (by simp)]
  · intro hm
    have h0 := (mem_spacetimeFlagComplex_iff.mp hm).2 (w, (0 : ℝ)) (by simp)
    norm_num at h0

private lemma mem_cof₂Prism_univ_2 {V : Type*} [Fintype V] [LinearOrder V] {C : ContactSequence V}
    (hp12 : ((1 : ℝ), (2 : ℝ)) ∈ C.activeTimePairs 1)
    (huniv1 : (Finset.univ : Finset V) ∈ C.spatialFlagComplex 1)
    (huniv2 : (Finset.univ : Finset V) ∈ C.spatialFlagComplex 2)
    {u v w : V} (huv : u < v) (hvw : v ≤ w) :
    ({(u, (1 : ℝ)), (v, (1 : ℝ)), (w, (2 : ℝ))} : Finset (V × ℝ)) ∈ cof₂Prism C 1 1 {u, v} := by
  rw [mem_cof₂Prism]
  refine ⟨C.prismStack_le_spatiotemporalPrismComplex 1 hp12
      (mem_prismStack_iff.mpr ⟨Finset.univ, ⟨huniv1, huniv2⟩,
        triple_mem_hatcherPrism_left (Finset.mem_univ u) (Finset.mem_univ v)
          (Finset.mem_univ w) huv.le hvw⟩), ?_, ?_, ?_⟩
  · rw [image_pair_eq, Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ by simp at hx ⊢; tauto, fun heq ↦ ?_⟩
    have hm : (w, (2 : ℝ)) ∈ ({(u, (1 : ℝ)), (v, (1 : ℝ))} : Finset (V × ℝ)) := by rw [heq]; simp
    simp at hm
  · have hnot : (u, (1 : ℝ)) ∉ ({(v, (1 : ℝ)), (w, (2 : ℝ))} : Finset (V × ℝ)) := by
      simp [huv.ne]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (by simp)]
  · intro hm
    have h0 := (mem_spacetimeFlagComplex_iff.mp hm).2 (w, (2 : ℝ)) (by simp)
    norm_num at h0

private lemma witness_A1 {V : Type*} {C : ContactSequence V}
    (hmem : ∀ t, t ∈ C.activeTimes ↔ t = 0 ∨ t = 1 ∨ t = 2)
    {e : Finset V} (he0 : e ∈ C.spatialFlagComplex 0) (he1 : e ∈ C.spatialFlagComplex 1)
    (he2 : e ∈ C.spatialFlagComplex 2) :
    ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 1 ∧ ∃ k₀ : Fin C.activeTimesList.length,
      C.activeTimesList[k₀] = 1 ∧ ∀ j : Fin C.activeTimesList.length,
        (j.1 ≤ k₀.1 → k₀.1 - j.1 ≤ δ → e ∈ C.spatialFlagComplex C.activeTimesList[j]) ∧
        (k₀.1 ≤ j.1 → j.1 - k₀.1 ≤ δ → e ∈ C.spatialFlagComplex C.activeTimesList[j]) := by
  have hlist := activeTimesList_eq_012 hmem
  have hlen : 1 < C.activeTimesList.length := by rw [hlist]; simp
  have hget1 : C.activeTimesList[1] = 1 := Option.some.inj
    (by rw [← List.getElem?_eq_getElem hlen, hlist]; rfl)
  refine ⟨1, le_rfl, le_rfl, ⟨1, hlen⟩, hget1, fun j ↦ ?_⟩
  have hj : C.activeTimesList[j] = 0 ∨ C.activeTimesList[j] = 1 ∨ C.activeTimesList[j] = 2 :=
    (hmem _).mp (mem_activeTimesList_iff.mp (List.getElem_mem j.2))
  constructor <;> intro _ _ <;> (rcases hj with h | h | h <;> rw [h] <;> assumption)

private lemma strictWitness_univ_0 :
    (Finset.univ : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 0 :=
  (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inl rfl)).mpr Finset.univ_nonempty

private lemma strictWitness_univ_1 :
    (Finset.univ : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 1 :=
  (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inr (Or.inl rfl))).mpr
    Finset.univ_nonempty

private lemma strictWitness_univ_2 :
    (Finset.univ : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 2 :=
  (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inr (Or.inr rfl))).mpr
    Finset.univ_nonempty

private lemma strictWitness_pairs (t₁ t₂ : ℝ) :
    (t₁, t₂) ∈ strictWitnessCS.activeTimePairs 1 ↔
      (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 2) :=
  witness_activeTimePairs (fun _ ↦ completeWitnessCS_mem_activeTimes (n := 3) (by decide)) t₁ t₂

private lemma cof₂Prism_strictWitness_01 :
    cof₂Prism strictWitnessCS 1 1 {0, 1} =
      {{(0, (1 : ℝ)), (1, (1 : ℝ)), (0, (0 : ℝ))},
       {(0, (1 : ℝ)), (1, (1 : ℝ)), (1, (2 : ℝ))},
       {(0, (1 : ℝ)), (1, (1 : ℝ)), (2, (2 : ℝ))}} := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have hp01 := (strictWitness_pairs 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have hp12 := (strictWitness_pairs 1 2).mpr (Or.inr ⟨rfl, rfl⟩)
  ext T; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · intro hT
    obtain ⟨⟨r1, r2⟩, rfl, ⟨hr2, hr1⟩ | ⟨hr2, hr1⟩⟩ :=
      cof₂Prism_one_subset strictWitness_pairs h01 hT
    · subst hr2; fin_cases r1 <;> [exact Or.inl rfl; exact absurd hr1 (by decide);
        exact absurd hr1 (by decide)]
    · subst hr2; fin_cases r1 <;> [exact absurd hr1 (by decide); exact Or.inr (Or.inl rfl);
        exact Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl)
    · exact mem_cof₂Prism_univ_0 hp01 strictWitness_univ_0 strictWitness_univ_1 le_rfl h01
    · exact mem_cof₂Prism_univ_2 hp12 strictWitness_univ_1 strictWitness_univ_2 h01 le_rfl
    · exact mem_cof₂Prism_univ_2 hp12 strictWitness_univ_1 strictWitness_univ_2 h01 (by decide)

private lemma parallelPrism_strictWitness_01 :
    parallelPrism strictWitnessCS 1 1 {0, 1} =
      {{(0, (1 : ℝ)), (0, (2 : ℝ))}, {(1, (0 : ℝ)), (1, (1 : ℝ))}} := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have he1 : ({0, 1} : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 1 :=
    (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inr (Or.inl rfl))).mpr
      (Finset.insert_nonempty _ _)
  have hA2 := univ_A2 strictWitness_pairs strictWitness_univ_0 strictWitness_univ_1
    strictWitness_univ_2 (Finset.card_pair h01.ne)
  have hOrd : ∀ t' : ℝ, ((1, t') ∈ strictWitnessCS.activeTimePairs 1 ∨
      (t', 1) ∈ strictWitnessCS.activeTimePairs 1) →
      ∀ σ ∈ strictWitnessCS.spatialFlagComplex 1 ⊓ strictWitnessCS.spatialFlagComplex t',
        ({0, 1} : Finset (Fin 3)) ⊆ σ → ∀ w ∈ σ, ¬ (0 < w ∧ w < 1) :=
    fun _ _ _ _ _ ⟨w, _⟩ _ ⟨h0, h1⟩ ↦ by omega
  have hp01 := (strictWitness_pairs 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have hp12 := (strictWitness_pairs 1 2).mpr (Or.inr ⟨rfl, rfl⟩)
  have hest_K := strictWitnessCS.spacetimeFlagComplex_le_spatiotemporalPrismComplex 1 1
    (mem_spacetimeFlag_image he1)
  have hest2 : (({0, 1} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ)))).card = 2 := by
    rw [image_pair_eq, Finset.card_pair (by simp)]
  have hno_cof {e' : Finset (Fin 3 × ℝ)} {r : Fin 3 × ℝ} (hre' : r ∈ e') (hr2 : r.2 ≠ 1)
      (hrnot : r ∉ ({(0, (0 : ℝ)), (1, (2 : ℝ)), (2, (2 : ℝ))} : Finset (Fin 3 × ℝ))) :
      ¬ ∃ T ∈ strictWitnessCS.spatiotemporalPrismComplex 1,
        T.card = 3 ∧ ({0, 1} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ))) ⊂ T ∧ e' ⊂ T := by
    rintro ⟨T, hTK, hT3, heT, he'T⟩
    have hTcof : T ∈ cof₂Prism strictWitnessCS 1 1 {0, 1} := mem_cof₂Prism.mpr ⟨hTK, heT, hT3,
      fun hm ↦ hr2 ((mem_spacetimeFlagComplex_iff.mp hm).2 r (he'T.subset hre'))⟩
    rw [cof₂Prism_strictWitness_01] at hTcof
    have hrT := he'T.subset hre'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hTcof
    rcases hTcof with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrT hrnot <;>
      rcases hrT with rfl | rfl | rfl <;> first | exact hr2 rfl | exact hrnot (by simp)
  ext e'; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · intro he'
    obtain ⟨_, ht⟩ := parallelPrism_mem_eq_temporal h01 he1 hA2 hOrd he'
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · rcases (strictWitness_pairs 1 t').mp ht' with ⟨h1, _⟩ | ⟨_, rfl⟩
      · norm_num at h1
      · exact Or.inl rfl
    · rcases (strictWitness_pairs t' 1).mp ht' with ⟨rfl, _⟩ | ⟨_, h2⟩
      · exact Or.inr rfl
      · norm_num at h2
  · rintro (rfl | rfl)
    · rw [mem_parallelPrism]
      have he'K := strictWitnessCS.prismStack_le_spatiotemporalPrismComplex 1 hp12
        (mem_prismStack_iff.mpr ⟨Finset.univ, ⟨strictWitness_univ_1, strictWitness_univ_2⟩,
          singleton_mem_hatcherPrism_pair (Finset.mem_univ 0) 1 2⟩)
      have hene : ({0, 1} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ))) ≠
          {(0, (1 : ℝ)), (0, (2 : ℝ))} := fun heq ↦ by
        have hm : (0, (2 : ℝ)) ∈ ({(0, (1 : ℝ)), (1, (1 : ℝ))} : Finset (Fin 3 × ℝ)) := by
          rw [← image_pair_eq, heq]; simp
        simp at hm
      refine ⟨(isParallel_one_simplex_iff hest_K he'K hest2 (Finset.card_pair (by simp)) hene).mpr
          ⟨⟨(0, (1 : ℝ)), Finset.mem_inter.mpr ⟨by rw [image_pair_eq]; simp, by simp⟩⟩,
            hno_cof (r := (0, (2 : ℝ))) (by simp) (by norm_num) (by simp)⟩,
        fun hm ↦ by
          have h0 := (mem_spacetimeFlagComplex_iff.mp hm).2 (0, (2 : ℝ)) (by simp)
          norm_num at h0⟩
    · rw [mem_parallelPrism]
      have he'K := strictWitnessCS.prismStack_le_spatiotemporalPrismComplex 1 hp01
        (mem_prismStack_iff.mpr ⟨Finset.univ, ⟨strictWitness_univ_0, strictWitness_univ_1⟩,
          singleton_mem_hatcherPrism_pair (Finset.mem_univ 1) 0 1⟩)
      have hene : ({0, 1} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ))) ≠
          {(1, (0 : ℝ)), (1, (1 : ℝ))} := fun heq ↦ by
        have hm : (1, (0 : ℝ)) ∈ ({(0, (1 : ℝ)), (1, (1 : ℝ))} : Finset (Fin 3 × ℝ)) := by
          rw [← image_pair_eq, heq]; simp
        simp at hm
      refine ⟨(isParallel_one_simplex_iff hest_K he'K hest2 (Finset.card_pair (by simp)) hene).mpr
          ⟨⟨(1, (1 : ℝ)), Finset.mem_inter.mpr ⟨by rw [image_pair_eq]; simp, by simp⟩⟩,
            hno_cof (r := (1, (0 : ℝ))) (by simp) (by norm_num) (by simp)⟩,
        fun hm ↦ by
          have h0 := (mem_spacetimeFlagComplex_iff.mp hm).2 (1, (0 : ℝ)) (by simp)
          norm_num at h0⟩

/-- Joint non-vacuity witness showing that all hypotheses of `prop_monotonicity` are jointly
satisfied both by `strictWitnessCS` (on `Fin 3` with `e = {0, 1}` at `t = 1`, `K = 1`, yielding
strictly positive curvature shift `1 > 0`) and by `eqWitnessCS` (on `Fin 2` with `e = {0, 1}` at
`t = 1`, `K = 1`, yielding zero curvature shift `= 0`). -/
theorem monotonicity_nonvacuity_strict_and_eq :
    ((0 : Fin 3) < 1 ∧ (1 : ℝ) ∈ strictWitnessCS.activeTimes ∧
      ({0, 1} : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 1 ∧
      (∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 1 ∧ ∃ k₀ : Fin strictWitnessCS.activeTimesList.length,
        strictWitnessCS.activeTimesList[k₀] = 1 ∧
          ∀ j : Fin strictWitnessCS.activeTimesList.length,
            (j.1 ≤ k₀.1 → k₀.1 - j.1 ≤ δ →
              ({0, 1} : Finset (Fin 3)) ∈
                strictWitnessCS.spatialFlagComplex strictWitnessCS.activeTimesList[j]) ∧
            (k₀.1 ≤ j.1 → j.1 - k₀.1 ≤ δ →
              ({0, 1} : Finset (Fin 3)) ∈
                strictWitnessCS.spatialFlagComplex strictWitnessCS.activeTimesList[j])) ∧
      (∀ e' ∈ parallelPrism strictWitnessCS 1 1 {0, 1},
        ∃ t' : ℝ, ((1, t') ∈ strictWitnessCS.activeTimePairs 1 ∨
            (t', 1) ∈ strictWitnessCS.activeTimePairs 1) ∧
          ∃ σ ∈ strictWitnessCS.spatialFlagComplex 1 ⊓
              strictWitnessCS.spatialFlagComplex t',
            ({0, 1} : Finset (Fin 3)) ⊆ σ ∧
              (e' ∈ hatcherPrism σ 1 t' ∨ e' ∈ hatcherPrism σ t' 1)) ∧
      (∀ t' : ℝ, ((1, t') ∈ strictWitnessCS.activeTimePairs 1 ∨
          (t', 1) ∈ strictWitnessCS.activeTimePairs 1) →
        ∀ σ ∈ strictWitnessCS.spatialFlagComplex 1 ⊓ strictWitnessCS.spatialFlagComplex t',
          ({0, 1} : Finset (Fin 3)) ⊆ σ → ∀ w ∈ σ, ¬ ((0 : Fin 3) < w ∧ w < 1)) ∧
      0 < formanCurvature (strictWitnessCS.spatiotemporalPrismComplex 1) (fun _ ↦ 1)
          (({0, 1} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ)))) -
        formanCurvature (strictWitnessCS.spatialFlagComplex 1) (fun _ ↦ 1) {0, 1}) ∧
    ((0 : Fin 2) < 1 ∧ (1 : ℝ) ∈ eqWitnessCS.activeTimes ∧
      ({0, 1} : Finset (Fin 2)) ∈ eqWitnessCS.spatialFlagComplex 1 ∧
      (∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 1 ∧ ∃ k₀ : Fin eqWitnessCS.activeTimesList.length,
        eqWitnessCS.activeTimesList[k₀] = 1 ∧
          ∀ j : Fin eqWitnessCS.activeTimesList.length,
            (j.1 ≤ k₀.1 → k₀.1 - j.1 ≤ δ →
              ({0, 1} : Finset (Fin 2)) ∈
                eqWitnessCS.spatialFlagComplex eqWitnessCS.activeTimesList[j]) ∧
            (k₀.1 ≤ j.1 → j.1 - k₀.1 ≤ δ →
              ({0, 1} : Finset (Fin 2)) ∈
                eqWitnessCS.spatialFlagComplex eqWitnessCS.activeTimesList[j])) ∧
      (∀ e' ∈ parallelPrism eqWitnessCS 1 1 {0, 1},
        ∃ t' : ℝ, ((1, t') ∈ eqWitnessCS.activeTimePairs 1 ∨
            (t', 1) ∈ eqWitnessCS.activeTimePairs 1) ∧
          ∃ σ ∈ eqWitnessCS.spatialFlagComplex 1 ⊓ eqWitnessCS.spatialFlagComplex t',
            ({0, 1} : Finset (Fin 2)) ⊆ σ ∧
              (e' ∈ hatcherPrism σ 1 t' ∨ e' ∈ hatcherPrism σ t' 1)) ∧
      (∀ t' : ℝ, ((1, t') ∈ eqWitnessCS.activeTimePairs 1 ∨
          (t', 1) ∈ eqWitnessCS.activeTimePairs 1) →
        ∀ σ ∈ eqWitnessCS.spatialFlagComplex 1 ⊓ eqWitnessCS.spatialFlagComplex t',
          ({0, 1} : Finset (Fin 2)) ⊆ σ → ∀ w ∈ σ, ¬ ((0 : Fin 2) < w ∧ w < 1)) ∧
      formanCurvature (eqWitnessCS.spatiotemporalPrismComplex 1) (fun _ ↦ 1)
          (({0, 1} : Finset (Fin 2)).image (fun x ↦ (x, (1 : ℝ)))) -
        formanCurvature (eqWitnessCS.spatialFlagComplex 1) (fun _ ↦ 1) {0, 1} = 0) := by
  have hmem3 := fun t : ℝ ↦ completeWitnessCS_mem_activeTimes (n := 3) (by decide) (t := t)
  have hmem2 := fun t : ℝ ↦ completeWitnessCS_mem_activeTimes (n := 2) (by decide) (t := t)
  have he1_0 : ({0, 1} : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 0 :=
    (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inl rfl)).mpr
      (Finset.insert_nonempty _ _)
  have he1_1 : ({0, 1} : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 1 :=
    (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inr (Or.inl rfl))).mpr
      (Finset.insert_nonempty _ _)
  have he1_2 : ({0, 1} : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 2 :=
    (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inr (Or.inr rfl))).mpr
      (Finset.insert_nonempty _ _)
  have huniv3_0 := (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inl rfl)).mpr
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
  have huniv3_1 :=
    (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inr (Or.inl rfl))).mpr
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
  have huniv3_2 :=
    (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inr (Or.inr rfl))).mpr
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
  have hstrict_diff :
      0 < formanCurvature (strictWitnessCS.spatiotemporalPrismComplex 1) (fun _ ↦ 1)
          (({0, 1} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ)))) -
        formanCurvature (strictWitnessCS.spatialFlagComplex 1) (fun _ ↦ 1) {0, 1} := by
    rw [formanCurvature_spatialEdge_sub_eq_card_sub strictWitnessCS 1 he1_1
        (Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)),
      cof₂Prism_strictWitness_01, parallelPrism_strictWitness_01]
    have hc3 : ({({(0, (1 : ℝ)), (1, (1 : ℝ)), (0, (0 : ℝ))} : Finset (Fin 3 × ℝ)),
        {(0, (1 : ℝ)), (1, (1 : ℝ)), (1, (2 : ℝ))},
        {(0, (1 : ℝ)), (1, (1 : ℝ)), (2, (2 : ℝ))}} :
        Finset (Finset (Fin 3 × ℝ))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have hm : (1, (2 : ℝ)) ∈ ({(0, (1 : ℝ)), (1, (1 : ℝ)), (2, (2 : ℝ))} :
            Finset (Fin 3 × ℝ)) := by rw [← h]; simp
        simp at hm
      · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
        · have hm : (0, (0 : ℝ)) ∈ ({(0, (1 : ℝ)), (1, (1 : ℝ)), (1, (2 : ℝ))} :
              Finset (Fin 3 × ℝ)) := by rw [← h]; simp
          simp at hm
        · have hm : (0, (0 : ℝ)) ∈ ({(0, (1 : ℝ)), (1, (1 : ℝ)), (2, (2 : ℝ))} :
              Finset (Fin 3 × ℝ)) := by rw [← h]; simp
          simp at hm
    have hc2 : ({({(0, (1 : ℝ)), (0, (2 : ℝ))} : Finset (Fin 3 × ℝ)),
        {(1, (0 : ℝ)), (1, (1 : ℝ))}} : Finset (Finset (Fin 3 × ℝ))).card = 2 := by
      rw [Finset.card_pair]; intro h
      have hm : (0, (2 : ℝ)) ∈ ({(1, (0 : ℝ)), (1, (1 : ℝ))} : Finset (Fin 3 × ℝ)) := by
        rw [← h]; simp
      simp at hm
    rw [hc3, hc2]; norm_num
  have he2_0 : ({0, 1} : Finset (Fin 2)) ∈ eqWitnessCS.spatialFlagComplex 0 :=
    (completeWitnessCS_spatialFlag_iff (n := 2) (by decide) (Or.inl rfl)).mpr
      (Finset.insert_nonempty _ _)
  have he2_1 : ({0, 1} : Finset (Fin 2)) ∈ eqWitnessCS.spatialFlagComplex 1 :=
    (completeWitnessCS_spatialFlag_iff (n := 2) (by decide) (Or.inr (Or.inl rfl))).mpr
      (Finset.insert_nonempty _ _)
  have he2_2 : ({0, 1} : Finset (Fin 2)) ∈ eqWitnessCS.spatialFlagComplex 2 :=
    (completeWitnessCS_spatialFlag_iff (n := 2) (by decide) (Or.inr (Or.inr rfl))).mpr
      (Finset.insert_nonempty _ _)
  have huniv2_0 := (completeWitnessCS_spatialFlag_iff (n := 2) (by decide) (Or.inl rfl)).mpr
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
  have huniv2_1 :=
    (completeWitnessCS_spatialFlag_iff (n := 2) (by decide) (Or.inr (Or.inl rfl))).mpr
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
  have huniv2_2 :=
    (completeWitnessCS_spatialFlag_iff (n := 2) (by decide) (Or.inr (Or.inr rfl))).mpr
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
  have hpairs2 := witness_activeTimePairs hmem2
  have hA2_eq := univ_A2 hpairs2 huniv2_0 huniv2_1 huniv2_2
    (Finset.card_pair (by decide : (0 : Fin 2) ≠ 1))
  have hOrd_eq : ∀ t' : ℝ, ((1, t') ∈ eqWitnessCS.activeTimePairs 1 ∨
      (t', 1) ∈ eqWitnessCS.activeTimePairs 1) →
      ∀ σ ∈ eqWitnessCS.spatialFlagComplex 1 ⊓ eqWitnessCS.spatialFlagComplex t',
        ({0, 1} : Finset (Fin 2)) ⊆ σ → ∀ w ∈ σ, ¬ ((0 : Fin 2) < w ∧ w < 1) :=
    fun _ _ _ _ _ ⟨w, _⟩ _ ⟨h0, h1⟩ ↦ by omega
  have hp01_2 := (hpairs2 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have hp12_2 := (hpairs2 1 2).mpr (Or.inr ⟨rfl, rfl⟩)
  have heq_cof : cof₂Prism eqWitnessCS 1 1 {0, 1} =
      {{(0, (1 : ℝ)), (1, (1 : ℝ)), (0, (0 : ℝ))},
       {(0, (1 : ℝ)), (1, (1 : ℝ)), (1, (2 : ℝ))}} := by
    ext T; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hT
      obtain ⟨⟨r1, r2⟩, rfl, ⟨hr2, hr1⟩ | ⟨hr2, hr1⟩⟩ :=
        cof₂Prism_one_subset hpairs2 (by decide : (0 : Fin 2) < 1) hT
      · subst hr2; fin_cases r1 <;> [exact Or.inl rfl; exact absurd hr1 (by decide)]
      · subst hr2; fin_cases r1 <;> [exact absurd hr1 (by decide); exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact mem_cof₂Prism_univ_0 hp01_2 huniv2_0 huniv2_1 le_rfl (by decide)
      · exact mem_cof₂Prism_univ_2 hp12_2 huniv2_1 huniv2_2 (by decide) le_rfl
  have heq_zero :
      formanCurvature (eqWitnessCS.spatiotemporalPrismComplex 1) (fun _ ↦ 1)
          (({0, 1} : Finset (Fin 2)).image (fun x ↦ (x, (1 : ℝ)))) -
        formanCurvature (eqWitnessCS.spatialFlagComplex 1) (fun _ ↦ 1) {0, 1} = 0 := by
    rw [monotonicity_eq_zero_iff (by decide : (0 : Fin 2) < 1) he2_1 hA2_eq hOrd_eq, heq_cof]
    intro T hT; simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · refine ⟨{(0, (0 : ℝ)), (0, (1 : ℝ))}, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair (by simp)⟩,
        isTemporalEdge_iff.mpr ⟨0, 0, 1, hp01_2, ?_, ?_, rfl⟩⟩ <;>
        · rw [mem_activeVerticesAt_iff]
          refine ⟨1, instantaneousGraph_adj.mpr (Or.inl ?_)⟩
          dsimp only [eqWitnessCS]; rw [completeWitnessCS_def]; exact ⟨by simp, by decide⟩
    · refine ⟨{(1, (1 : ℝ)), (1, (2 : ℝ))}, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair (by simp)⟩,
        isTemporalEdge_iff.mpr ⟨1, 1, 2, hp12_2, ?_, ?_, rfl⟩⟩ <;>
        · rw [mem_activeVerticesAt_iff]
          refine ⟨0, instantaneousGraph_adj.mpr (Or.inl ?_)⟩
          dsimp only [eqWitnessCS]; rw [completeWitnessCS_def]; exact ⟨by simp, by decide⟩
  refine ⟨⟨by decide, (hmem3 1).mpr (Or.inr (Or.inl rfl)), he1_1,
      witness_A1 hmem3 he1_0 he1_1 he1_2,
      univ_A2 (witness_activeTimePairs hmem3) huniv3_0 huniv3_1 huniv3_2
        (Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)),
      fun _ _ _ _ _ ⟨w, _⟩ _ ⟨h0, h1⟩ ↦ by omega, hstrict_diff⟩,
    ⟨by decide, (hmem2 1).mpr (Or.inr (Or.inl rfl)), he2_1,
      witness_A1 hmem2 he2_0 he2_1 he2_2, hA2_eq, hOrd_eq, heq_zero⟩⟩

/-- Counterexample demonstrating that without vertex-order compatibility, a spatial edge
satisfying `(A1)` and `(A2)` can have strictly negative curvature shift: on `strictWitnessCS`
(`Fin 3` over active times `0, 1, 2` with `K = 1`), the edge `{0, 2}` at time `t = 1`
satisfies `(A1)` and `(A2)` yet has `2` prism-origin `2`-cofaces and at least `4` prism-origin
parallel edges, giving curvature shift `< 0`. -/
theorem prop_monotonicity_counterexample_without_orderCompat :
    (0 : Fin 3) < 2 ∧ (1 : ℝ) ∈ strictWitnessCS.activeTimes ∧
      ({0, 2} : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 1 ∧
      (∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 1 ∧ ∃ k₀ : Fin strictWitnessCS.activeTimesList.length,
        strictWitnessCS.activeTimesList[k₀] = 1 ∧
          ∀ j : Fin strictWitnessCS.activeTimesList.length,
            (j.1 ≤ k₀.1 → k₀.1 - j.1 ≤ δ →
              ({0, 2} : Finset (Fin 3)) ∈
                strictWitnessCS.spatialFlagComplex strictWitnessCS.activeTimesList[j]) ∧
            (k₀.1 ≤ j.1 → j.1 - k₀.1 ≤ δ →
              ({0, 2} : Finset (Fin 3)) ∈
                strictWitnessCS.spatialFlagComplex strictWitnessCS.activeTimesList[j])) ∧
      (∀ e' ∈ parallelPrism strictWitnessCS 1 1 {0, 2},
        ∃ t' : ℝ, ((1, t') ∈ strictWitnessCS.activeTimePairs 1 ∨
            (t', 1) ∈ strictWitnessCS.activeTimePairs 1) ∧
          ∃ σ ∈ strictWitnessCS.spatialFlagComplex 1 ⊓
              strictWitnessCS.spatialFlagComplex t',
            ({0, 2} : Finset (Fin 3)) ⊆ σ ∧
              (e' ∈ hatcherPrism σ 1 t' ∨ e' ∈ hatcherPrism σ t' 1)) ∧
      formanCurvature (strictWitnessCS.spatiotemporalPrismComplex 1) (fun _ ↦ 1)
          (({0, 2} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ)))) -
        formanCurvature (strictWitnessCS.spatialFlagComplex 1) (fun _ ↦ 1) {0, 2} < 0 := by
  have hmem3 := fun t : ℝ ↦ completeWitnessCS_mem_activeTimes (n := 3) (by decide) (t := t)
  have h02 : (0 : Fin 3) < 2 := by decide
  have he0 : ({0, 2} : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 0 :=
    (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inl rfl)).mpr
      (Finset.insert_nonempty _ _)
  have he1 : ({0, 2} : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 1 :=
    (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inr (Or.inl rfl))).mpr
      (Finset.insert_nonempty _ _)
  have he2 : ({0, 2} : Finset (Fin 3)) ∈ strictWitnessCS.spatialFlagComplex 2 :=
    (completeWitnessCS_spatialFlag_iff (n := 3) (by decide) (Or.inr (Or.inr rfl))).mpr
      (Finset.insert_nonempty _ _)
  have huniv0 := strictWitness_univ_0
  have huniv1 := strictWitness_univ_1
  have huniv2 := strictWitness_univ_2
  have hpairs := strictWitness_pairs
  have hp01 := (hpairs 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have hp12 := (hpairs 1 2).mpr (Or.inr ⟨rfl, rfl⟩)
  have hcof_02 :
      cof₂Prism strictWitnessCS 1 1 {0, 2} =
        {{(0, (1 : ℝ)), (2, (1 : ℝ)), (0, (0 : ℝ))},
         {(0, (1 : ℝ)), (2, (1 : ℝ)), (2, (2 : ℝ))}} := by
    ext T; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hT
      obtain ⟨⟨r1, r2⟩, rfl, ⟨hr2, hr1⟩ | ⟨hr2, hr1⟩⟩ := cof₂Prism_one_subset hpairs h02 hT
      · subst hr2; fin_cases r1 <;> [exact Or.inl rfl; exact absurd hr1 (by decide);
          exact absurd hr1 (by decide)]
      · subst hr2; fin_cases r1 <;> [exact absurd hr1 (by decide); exact absurd hr1 (by decide);
          exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact mem_cof₂Prism_univ_0 hp01 huniv0 huniv1 le_rfl h02
      · exact mem_cof₂Prism_univ_2 hp12 huniv1 huniv2 h02 le_rfl
  have hest_K := strictWitnessCS.spacetimeFlagComplex_le_spatiotemporalPrismComplex 1 1
    (mem_spacetimeFlag_image he1)
  have hest2 : (({0, 2} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ)))).card = 2 := by
    rw [image_pair_eq, Finset.card_pair (by simp)]
  have hmk_par {e' : Finset (Fin 3 × ℝ)} {r s : Fin 3 × ℝ} (hr : r ∈ e') (hs : s ∈ e')
      (hs_est : s ∈ ({(0, (1 : ℝ)), (2, (1 : ℝ))} : Finset (Fin 3 × ℝ)))
      (hr2 : r.2 ≠ 1) (hrnot : r ≠ (0, (0 : ℝ)) ∧ r ≠ (2, (2 : ℝ)))
      (he'K : e' ∈ strictWitnessCS.spatiotemporalPrismComplex 1) (he'2 : e'.card = 2) :
      e' ∈ parallelPrism strictWitnessCS 1 1 {0, 2} := by
    rw [mem_parallelPrism]
    have hene : ({0, 2} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ))) ≠ e' := fun heq ↦ by
      have hm : r ∈ ({(0, (1 : ℝ)), (2, (1 : ℝ))} : Finset (Fin 3 × ℝ)) := by
        rw [← image_pair_eq, heq]; exact hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact hr2 rfl
    refine ⟨(isParallel_one_simplex_iff hest_K he'K hest2 he'2 hene).mpr
        ⟨⟨s, Finset.mem_inter.mpr ⟨by rw [image_pair_eq]; exact hs_est, hs⟩⟩, ?_⟩,
      fun hm ↦ hr2 ((mem_spacetimeFlagComplex_iff.mp hm).2 r hr)⟩
    rintro ⟨T, hTK, hT3, heT, he'T⟩
    have hTcof : T ∈ cof₂Prism strictWitnessCS 1 1 {0, 2} := mem_cof₂Prism.mpr ⟨hTK, heT, hT3,
      fun hm ↦ hr2 ((mem_spacetimeFlagComplex_iff.mp hm).2 r (he'T.subset hr))⟩
    rw [hcof_02] at hTcof
    have hrT := he'T.subset hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hTcof
    rcases hTcof with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrT <;>
      rcases hrT with rfl | rfl | rfl <;>
      first | exact hr2 rfl | exact hrnot.1 rfl | exact hrnot.2 rfl
  have hpar1 : ({(1, (0 : ℝ)), (2, (1 : ℝ))} : Finset (Fin 3 × ℝ)) ∈
      parallelPrism strictWitnessCS 1 1 {0, 2} := by
    refine hmk_par (r := (1, (0 : ℝ))) (s := (2, (1 : ℝ))) (by simp) (by simp) (by simp)
      (by norm_num) ⟨by simp, by simp⟩ ?_ (Finset.card_pair (by simp))
    refine strictWitnessCS.prismStack_le_spatiotemporalPrismComplex 1 hp01
      (mem_prismStack_iff.mpr ⟨Finset.univ, ⟨huniv0, huniv1⟩, mem_hatcherPrism_iff.mpr
        ⟨Finset.insert_nonempty _ _, 1, Finset.mem_univ 1, fun p hp ↦ ?_⟩⟩)
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
    · rw [Finset.mem_singleton.mp hp']
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, rfl⟩)
  have hpar2 : ({(2, (0 : ℝ)), (2, (1 : ℝ))} : Finset (Fin 3 × ℝ)) ∈
      parallelPrism strictWitnessCS 1 1 {0, 2} :=
    hmk_par (r := (2, (0 : ℝ))) (s := (2, (1 : ℝ))) (by simp) (by simp) (by simp)
      (by norm_num) ⟨by simp, by simp⟩
      (strictWitnessCS.prismStack_le_spatiotemporalPrismComplex 1 hp01
        (mem_prismStack_iff.mpr ⟨Finset.univ, ⟨huniv0, huniv1⟩,
          singleton_mem_hatcherPrism_pair (Finset.mem_univ 2) 0 1⟩))
      (Finset.card_pair (by simp))
  have hpar3 : ({(0, (1 : ℝ)), (0, (2 : ℝ))} : Finset (Fin 3 × ℝ)) ∈
      parallelPrism strictWitnessCS 1 1 {0, 2} :=
    hmk_par (r := (0, (2 : ℝ))) (s := (0, (1 : ℝ))) (by simp) (by simp) (by simp)
      (by norm_num) ⟨by simp, by simp⟩
      (strictWitnessCS.prismStack_le_spatiotemporalPrismComplex 1 hp12
        (mem_prismStack_iff.mpr ⟨Finset.univ, ⟨huniv1, huniv2⟩,
          singleton_mem_hatcherPrism_pair (Finset.mem_univ 0) 1 2⟩))
      (Finset.card_pair (by simp))
  have hpar4 : ({(0, (1 : ℝ)), (1, (2 : ℝ))} : Finset (Fin 3 × ℝ)) ∈
      parallelPrism strictWitnessCS 1 1 {0, 2} := by
    refine hmk_par (r := (1, (2 : ℝ))) (s := (0, (1 : ℝ))) (by simp) (by simp) (by simp)
      (by norm_num) ⟨by simp, by simp⟩ ?_ (Finset.card_pair (by simp))
    refine strictWitnessCS.prismStack_le_spatiotemporalPrismComplex 1 hp12
      (mem_prismStack_iff.mpr ⟨Finset.univ, ⟨huniv1, huniv2⟩, mem_hatcherPrism_iff.mpr
        ⟨Finset.insert_nonempty _ _, 0, Finset.mem_univ 0, fun p hp ↦ ?_⟩⟩)
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
    · rw [Finset.mem_singleton.mp hp']
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, rfl⟩)
  have hcard4 : 4 ≤ (parallelPrism strictWitnessCS 1 1 {0, 2}).card := by
    have hsub : ({({(1, (0 : ℝ)), (2, (1 : ℝ))} : Finset (Fin 3 × ℝ)),
        {(2, (0 : ℝ)), (2, (1 : ℝ))}, {(0, (1 : ℝ)), (0, (2 : ℝ))},
        {(0, (1 : ℝ)), (1, (2 : ℝ))}} : Finset (Finset (Fin 3 × ℝ))) ⊆
        parallelPrism strictWitnessCS 1 1 {0, 2} := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      have hm : (0, (2 : ℝ)) ∈ ({(0, (1 : ℝ)), (1, (2 : ℝ))} : Finset (Fin 3 × ℝ)) := by
        rw [← h]; simp
      simp at hm
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
      · have hm : (2, (0 : ℝ)) ∈ ({(0, (1 : ℝ)), (0, (2 : ℝ))} : Finset (Fin 3 × ℝ)) := by
          rw [← h]; simp
        simp at hm
      · have hm : (2, (0 : ℝ)) ∈ ({(0, (1 : ℝ)), (1, (2 : ℝ))} : Finset (Fin 3 × ℝ)) := by
          rw [← h]; simp
        simp at hm
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h)
      · have hm : (1, (0 : ℝ)) ∈ ({(2, (0 : ℝ)), (2, (1 : ℝ))} : Finset (Fin 3 × ℝ)) := by
          rw [← h]; simp
        simp at hm
      · have hm : (1, (0 : ℝ)) ∈ ({(0, (1 : ℝ)), (0, (2 : ℝ))} : Finset (Fin 3 × ℝ)) := by
          rw [← h]; simp
        simp at hm
      · have hm : (1, (0 : ℝ)) ∈ ({(0, (1 : ℝ)), (1, (2 : ℝ))} : Finset (Fin 3 × ℝ)) := by
          rw [← h]; simp
        simp at hm
  have hcof_le : (cof₂Prism strictWitnessCS 1 1 {0, 2}).card ≤ 2 := by
    rw [hcof_02]; exact Finset.card_le_two
  have hneg :
      formanCurvature (strictWitnessCS.spatiotemporalPrismComplex 1) (fun _ ↦ 1)
          (({0, 2} : Finset (Fin 3)).image (fun x ↦ (x, (1 : ℝ)))) -
        formanCurvature (strictWitnessCS.spatialFlagComplex 1) (fun _ ↦ 1) {0, 2} < 0 := by
    rw [formanCurvature_spatialEdge_sub_eq_card_sub strictWitnessCS 1 he1
      (Finset.card_pair h02.ne)]
    have hle' : ((cof₂Prism strictWitnessCS 1 1 {0, 2}).card : ℝ) ≤ 2 := by exact_mod_cast hcof_le
    have hge' : (4 : ℝ) ≤ (parallelPrism strictWitnessCS 1 1 {0, 2}).card := by
      exact_mod_cast hcard4
    linarith
  exact ⟨h02, (hmem3 1).mpr (Or.inr (Or.inl rfl)), he1, witness_A1 hmem3 he0 he1 he2,
    univ_A2 hpairs huniv0 huniv1 huniv2 (Finset.card_pair h02.ne), hneg⟩

/-- No `1`-simplex `e'` can be parallel to `e` if both lie inside a common `2`-simplex `T ∈ K`:
in particular, the literal triangle `{(u, t_k), (v, t_k), (w_*, t_{k+s_*})}` written in the proof
of `\label{prop:monotonicity}` cannot lie in `K_ST` when `w_* = u` and `e' = {(u, t_k), (u, t')}`
is parallel to `{(u, t_k), (v, t_k)}`. -/
theorem literal_prism_phi_not_parallel {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {e e' T : Finset ι}
    (hTK : T ∈ K) (hT3 : T.card = 3) (he2 : e.card = 2) (he'2 : e'.card = 2)
    (heT : e ⊆ T) (he'T : e' ⊆ T) : ¬ IsParallel K e e' := by
  classical
  intro hpar
  have hred := (isParallel_one_simplex_iff hpar.mem_left hpar.mem_right he2 he'2 hpar.ne').mp hpar
  refine hred.2 ⟨T, hTK, hT3, ?_, ?_⟩
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨heT,
      fun h ↦ by have := congrArg Finset.card h; omega⟩
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨he'T,
      fun h ↦ by have := congrArg Finset.card h; omega⟩

end SharpnessAndWitnesses

end Papers.arxiv_2605_15685

end
