module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24056.HittingTimes

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic

/-!
# Hitting-Time Mean Spacings and Stopped Support Estimates (`lemma:mean_spacings`)

Establishes the discrete strong Markov property at the hitting ring index of level `n`, the unit
increment bound `0 ≤ μ_{n+1} - μ_n ≤ 1`, the `O((n+1)^d)` stopped support expectation bound
(`eq:expected_support_size`), and the mean spacing lower bound `lemma:mean_spacings`
(`eq:mu_spacing_lower_bound`).

## Main declarations

* `Papers.«arxiv-2609.24056».hittingPrefixPred`, `Papers.«arxiv-2609.24056».hittingIndex`,
  `Papers.«arxiv-2609.24056».hitLevelSlice`
* `Papers.«arxiv-2609.24056».meanHittingTime_seed_mono_succ`,
  `Papers.«arxiv-2609.24056».meanHittingTime_seed_succ_sub_le_one`
* `Papers.«arxiv-2609.24056».measureReal_naUnifRadius_stopped_ge_le`,
  `Papers.«arxiv-2609.24056».expected_support_size_le`
* `Papers.«arxiv-2609.24056».mean_spacings`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`), L360–422.
-/

public section

open SimpleGraph Combinatorics.Grid Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_24056

/-! ### Discrete hitting index and almost-sure strong Markov property -/

section DiscreteStrongMarkov

/-- Prefix predicate asserting that `m` updates from `v` bring `f` to height at least `n`. -/
def hittingPrefixPred {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) (f : ↥Λ → WithBot ℕ)
    (m : ℕ) (v : Fin m → ℝ × ↥Λ) : Prop :=
  (n : WithBot ℕ) ≤
    Finset.univ.sup (applyUpdates (subBoxAdj Λ) (List.ofFn fun i : Fin m ↦ (v i).2) f)

/-- Definitional expansion of `hittingPrefixPred`. -/
theorem hittingPrefixPred_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) (f : ↥Λ → WithBot ℕ)
    (m : ℕ) (v : Fin m → ℝ × ↥Λ) :
    hittingPrefixPred Λ n f m v ↔ (n : WithBot ℕ) ≤ Finset.univ.sup
      (applyUpdates (subBoxAdj Λ) (List.ofFn fun i : Fin m ↦ (v i).2) f) := by rfl

/-- First discrete ring count `m` at which `naUnifState Λ f · u` reaches height `n` (`0` if
never reached). -/
noncomputable def hittingIndex {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) : ℕ :=
  @dite ℕ (∃ m : ℕ, hittingPrefixPred Λ n f m (fun i ↦ u i.1))
    (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional expansion of `hittingIndex`. -/
theorem hittingIndex_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) (f : ↥Λ → WithBot ℕ)
    (u : UnifSample ↥Λ) :
    hittingIndex Λ n f u = @dite ℕ (∃ m : ℕ, hittingPrefixPred Λ n f m (fun i ↦ u i.1))
      (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  rfl

/-- Level slice where `u` reaches height `n` at discrete ring index `m` and not earlier. -/
def hitLevelSlice {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) (f : ↥Λ → WithBot ℕ) (m : ℕ) :
    Set (UnifSample ↥Λ) :=
  {u : UnifSample ↥Λ | hittingIndex Λ n f u = m ∧ hittingPrefixPred Λ n f m (fun i ↦ u i.1)}

/-- Definitional expansion of `hitLevelSlice`. -/
theorem hitLevelSlice_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) (f : ↥Λ → WithBot ℕ)
    (m : ℕ) :
    hitLevelSlice Λ n f m = {u : UnifSample ↥Λ |
      hittingIndex Λ n f u = m ∧ hittingPrefixPred Λ n f m (fun i ↦ u i.1)} := by rfl

private theorem eq_of_mem_hitLevelSlice {d : ℕ} {Λ : Finset (Fin d → ℤ)} {n : ℕ}
    {f : ↥Λ → WithBot ℕ} {m : ℕ} {u : UnifSample ↥Λ} (hu : u ∈ hitLevelSlice Λ n f m) :
    hittingIndex Λ n f u = m := (hitLevelSlice_def Λ n f m ▸ hu).1

/-- Membership characterization for `hitLevelSlice`. -/
theorem mem_hitLevelSlice_iff {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) (f : ↥Λ → WithBot ℕ)
    (m : ℕ) (u : UnifSample ↥Λ) :
    u ∈ hitLevelSlice Λ n f m ↔ hittingPrefixPred Λ n f m (fun i ↦ u i.1) ∧
      ∀ k : Fin m, ¬ hittingPrefixPred Λ n f k.1 (fun j ↦ u j.1) := by
  classical
  rw [hitLevelSlice_def, Set.mem_ofPred_eq, hittingIndex_def]
  refine ⟨fun ⟨hidx, hm⟩ ↦ ⟨hm, fun k ↦ ?_⟩, fun ⟨hm, hmin⟩ ↦ ⟨?_, hm⟩⟩ <;>
    split_ifs at * with hex <;> try exact absurd ⟨m, hm⟩ hex
  · exact Nat.find_min hex (hidx ▸ k.2)
  · exact (Nat.find_eq_iff hex).mpr ⟨hm, fun k hk ↦ hmin ⟨k, hk⟩⟩

private theorem measurable_snd_prefix {V : Type*} [MeasurableSpace V] (m : ℕ) :
    Measurable fun (v : Fin m → ℝ × V) (i : Fin m) ↦ (v i).2 :=
  measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)

private def hittingPrefixSet {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (m : ℕ) : Set (Fin m → ℝ × ↥Λ) :=
  {v | hittingPrefixPred Λ n f m v ∧
    ∀ k : Fin m, ¬ hittingPrefixPred Λ n f k.1 (fun j : Fin k.1 ↦ v (Fin.castLE k.2.le j))}

private theorem measurableSet_hittingPrefixSet {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (m : ℕ) : MeasurableSet (hittingPrefixSet Λ n f m) :=
  let S : Set (Fin m → ↥Λ) := {w |
    (n : WithBot ℕ) ≤ Finset.univ.sup (applyUpdates (subBoxAdj Λ) (List.ofFn w) f) ∧
    ∀ k : Fin m, ¬ ((n : WithBot ℕ) ≤ Finset.univ.sup (applyUpdates (subBoxAdj Λ)
      (List.ofFn fun j : Fin k.1 ↦ w (Fin.castLE k.2.le j)) f))}
  (show hittingPrefixSet Λ n f m = (fun v i ↦ (v i).2) ⁻¹' S by ext v; rfl) ▸
    (measurable_snd_prefix m) (Set.Finite.measurableSet (Set.toFinite S))

private theorem hitLevelSlice_eq_preimage {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (m : ℕ) :
    hitLevelSlice Λ n f m = (fun u (i : Fin m) ↦ u i.1) ⁻¹' hittingPrefixSet Λ n f m := by
  ext u; rw [mem_hitLevelSlice_iff, Set.mem_preimage]; rfl

/-- Each slice `hitLevelSlice Λ n f m` is measurable in `UnifSample ↥Λ`. -/
theorem measurableSet_hitLevelSlice {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (m : ℕ) : MeasurableSet (hitLevelSlice Λ n f m) :=
  hitLevelSlice_eq_preimage Λ n f m ▸ (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    (measurableSet_hittingPrefixSet Λ n f m)

/-- Measurability of the discrete hitting index `hittingIndex Λ n f`. -/
theorem measurable_hittingIndex {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) : Measurable (hittingIndex Λ n f) := by
  classical
  have hsucc : ∀ m, hittingIndex Λ n f ⁻¹' {m + 1} = hitLevelSlice Λ n f (m + 1) := fun m ↦
    Set.ext fun u ↦ ⟨fun h ↦ ⟨h, by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hittingIndex_def] at h
      split_ifs at h with hex; exact h ▸ Nat.find_spec hex⟩, And.left⟩
  refine measurable_to_countable' fun m ↦ match m with
    | m + 1 => hsucc m ▸ measurableSet_hitLevelSlice Λ n f (m + 1)
    | 0 => (show hittingIndex Λ n f ⁻¹' {0} = (⋃ k : ℕ, hitLevelSlice Λ n f (k + 1))ᶜ by
        ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_iUnion, ← hsucc]
        exact ⟨fun h0 ⟨k, hk⟩ ↦ by omega, fun hne ↦ by
          cases hx : hittingIndex Λ n f u with
          | zero => rfl | succ k => exact absurd ⟨k, hx⟩ hne⟩)
        ▸ (MeasurableSet.iUnion fun k ↦ measurableSet_hitLevelSlice Λ n f (k + 1)).compl

private theorem pairwise_disjoint_hitLevelSlice {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) : Pairwise (Function.onFun Disjoint (hitLevelSlice Λ n f)) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne ((eq_of_mem_hitLevelSlice h1).symm.trans (eq_of_mem_hitLevelSlice h2))

private theorem unifCount_arrival_eq {V : Type*} {u : UnifSample V} (hpos : ∀ k : ℕ, 0 < (u k).1)
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) (m : ℕ) :
    unifCount (arrival unifWaitNN m u) u = m := by
  rw [unifCount_def, renewalCountNat_eq_iff ht, arrival_succ, unifWaitNN_apply]
  exact ⟨le_rfl, lt_add_of_pos_right _ (Real.toNNReal_pos.mpr (hpos m))⟩

private theorem unifMarkList_arrival_eq {V : Type*} {u : UnifSample V}
    (hpos : ∀ k : ℕ, 0 < (u k).1)
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) (m : ℕ) :
    unifMarkList (arrival unifWaitNN m u) u = List.ofFn fun i : Fin m ↦ (u i.1).2 := by
  rw [unifMarkList_def, unifCount_arrival_eq hpos ht m]

/-- On `hitLevelSlice Λ n f m`, `hittingTimeENN Λ n f u` equals the `m`-th arrival time. -/
theorem hittingTimeENN_eq_arrival_of_mem_hitLevelSlice {d : ℕ} (Λ : Finset (Fin d → ℤ)) {n : ℕ}
    {f : ↥Λ → WithBot ℕ} {m : ℕ} {u : UnifSample ↥Λ} (hu : u ∈ hitLevelSlice Λ n f m)
    (hpos : ∀ k : ℕ, 0 < (u k).1)
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) :
    hittingTimeENN Λ n f u = (arrival unifWaitNN m u : ℝ≥0∞) := by
  classical
  have hmem := (mem_hitLevelSlice_iff Λ n f m u).mp hu
  have hex : ∃ k : ℕ, hittingPrefixPred Λ n f k (fun i ↦ u i.1) := ⟨m, hmem.1⟩
  have hfind := (Nat.find_eq_iff hex).mpr ⟨hmem.1, fun k hk ↦ hmem.2 ⟨k, hk⟩⟩
  refine le_antisymm (by rw [hittingTimeENN_le_iff, naUnifState_def,
    unifMarkList_arrival_eq hpos ht m]; exact hmem.1) ?_
  rw [hittingTimeENN_def]; refine le_sInf fun _ ⟨r, hr, hsup⟩ ↦ ?_
  rw [naUnifState_def, unifMarkList_def] at hsup
  exact hr ▸ ENNReal.coe_le_coe.mpr
    ((le_renewalCountNat_iff ht).mp (unifCount_def r u ▸ hfind ▸ Nat.find_min' hex hsup))

/-- On `hitLevelSlice Λ n f m`, `hittingTimeNN Λ n f u` equals `arrival unifWaitNN m u`. -/
theorem hittingTimeNN_eq_arrival_of_mem_hitLevelSlice {d : ℕ} (Λ : Finset (Fin d → ℤ)) {n : ℕ}
    {f : ↥Λ → WithBot ℕ} {m : ℕ} {u : UnifSample ↥Λ} (hu : u ∈ hitLevelSlice Λ n f m)
    (hpos : ∀ k : ℕ, 0 < (u k).1)
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) :
    hittingTimeNN Λ n f u = arrival unifWaitNN m u := by
  rw [hittingTimeNN_def, hittingTimeENN_eq_arrival_of_mem_hitLevelSlice Λ hu hpos ht,
    ENNReal.toNNReal_coe]

/-- On `hitLevelSlice Λ n f m`, the stopped state equals `applyUpdates` over the first `m`
marks. -/
theorem naUnifState_stopped_eq_prefix_of_mem_hitLevelSlice {d : ℕ} (Λ : Finset (Fin d → ℤ))
    {n : ℕ} {f : ↥Λ → WithBot ℕ} {m : ℕ} {u : UnifSample ↥Λ} (hu : u ∈ hitLevelSlice Λ n f m)
    (hpos : ∀ k : ℕ, 0 < (u k).1)
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) :
    naUnifState Λ f (hittingTimeNN Λ n f u) u =
      applyUpdates (subBoxAdj Λ) (List.ofFn fun i : Fin m ↦ (u i.1).2) f := by
  rw [hittingTimeNN_eq_arrival_of_mem_hitLevelSlice Λ hu hpos ht, naUnifState_def,
    unifMarkList_arrival_eq hpos ht m]

private theorem naUpdate_le_of_lt {V : Type*} [DecidableEq V] (adj : V → Finset V) (y : V)
    {n : ℕ} {g : V → WithBot ℕ} (hg : ∀ z : V, g z < (n : WithBot ℕ)) (x : V) :
    naUpdate adj y g x ≤ (n : WithBot ℕ) := by
  by_cases hxy : x = y
  · subst hxy; rw [naUpdate_self]
    cases hx : g x with | bot => simp | coe k =>
      exact WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp (hx ▸ hg x)))
  · by_cases hadj : x ∈ adj y
    · rw [naUpdate_def, ite_eq_right hxy, ite_eq_left hadj]; exact max_le (hg x).le (hg y).le
    · rw [naUpdate_of_notMem adj hxy hadj]; exact (hg x).le

/-- Every site in the prefix state at `hitLevelSlice Λ n f m` has height at most `n` whenever the
initial profile has height at most `n`. -/
theorem naUnifState_stopped_le_of_mem_hitLevelSlice {d : ℕ} (Λ : Finset (Fin d → ℤ))
    {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf_sup : Finset.univ.sup f ≤ (n : WithBot ℕ)) {m : ℕ}
    {u : UnifSample ↥Λ} (hu : u ∈ hitLevelSlice Λ n f m) :
    ∀ x : ↥Λ, applyUpdates (subBoxAdj Λ) (List.ofFn fun i : Fin m ↦ (u i.1).2) f x ≤
      (n : WithBot ℕ) := by
  cases m with
  | zero => intro x; simp only [List.ofFn_zero, applyUpdates_nil]
            exact (Finset.le_sup (Finset.mem_univ x)).trans hf_sup
  | succ k =>
    have hlt : Finset.univ.sup (applyUpdates (subBoxAdj Λ)
        (List.ofFn fun i : Fin k ↦ (u i.1).2) f) < (n : WithBot ℕ) := lt_of_not_ge (by
      simpa [hittingPrefixPred_def] using ((mem_hitLevelSlice_iff Λ n f (k + 1) u).mp hu).2
        ⟨k, Nat.lt_succ_self k⟩)
    rw [List.ofFn_succ', List.concat_eq_append, applyUpdates_concat]
    exact naUpdate_le_of_lt (subBoxAdj Λ) _ fun z ↦
      (Finset.le_sup (Finset.mem_univ z)).trans_lt hlt

/-- At the `m`-th arrival time, the continuous-time renewal shift coincides with `shiftUnif m`. -/
theorem unifShiftAtTime_arrival_eq_shiftUnif {V : Type*} {u : UnifSample V}
    (hpos : ∀ k : ℕ, 0 < (u k).1)
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) (m : ℕ) :
    unifShiftAtTime (arrival unifWaitNN m u) u = shiftUnif m u := by
  have hcnt := unifCount_arrival_eq hpos ht m
  funext k; rw [unifShiftAtTime_apply, shiftUnif_apply, hcnt]; refine Prod.ext ?_ rfl
  cases k with
  | zero => rw [renewalRestart_zero, renewalExcess_def, ← unifCount_def, hcnt, arrival_succ,
      add_tsub_cancel_left, unifWaitNN_apply, Real.coe_toNNReal _ (hpos m).le, add_zero]
  | succ k => rw [renewalRestart_succ, ← unifCount_def, hcnt, unifWaitNN_apply,
      Real.coe_toNNReal _ (hpos _).le, Nat.add_assoc]

/-- Almost surely under `unifClockMeasure ↥Λ`, `u ∈ ⋃ m, hitLevelSlice Λ n f m` when
`NonemptySupport f`. -/
theorem ae_mem_iUnion_hitLevelSlice {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) :
    ∀ᵐ u ∂(unifClockMeasure ↥Λ), u ∈ ⋃ m : ℕ, hitLevelSlice Λ n f m := by
  classical
  filter_upwards [ae_hittingTimeENN_lt_top Λ n hf] with u hu
  have hne : {t : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = t ∧
      (n : WithBot ℕ) ≤ Finset.univ.sup (naUnifState Λ f r u)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [hittingTimeENN_def, h, sInf_empty] at hu; exact lt_irrefl ⊤ hu
  obtain ⟨_, r, rfl, hr⟩ := hne; rw [naUnifState_def, unifMarkList_def] at hr
  have hex : ∃ m : ℕ, hittingPrefixPred Λ n f m (fun i ↦ u i.1) := ⟨unifCount r u, hr⟩
  exact Set.mem_iUnion.mpr ⟨Nat.find hex, by
    rw [hitLevelSlice_def, Set.mem_ofPred_eq, hittingIndex_def]; split_ifs
    exact ⟨rfl, Nat.find_spec hex⟩⟩

/-- The hitting slices `hitLevelSlice Λ n f m` have total measure `1` when `NonemptySupport f`. -/
theorem measure_iUnion_hitLevelSlice_eq_one {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) :
    unifClockMeasure ↥Λ (⋃ m : ℕ, hitLevelSlice Λ n f m) = 1 :=
  (prob_compl_eq_zero_iff (MeasurableSet.iUnion (measurableSet_hitLevelSlice Λ n f))).mp
    (ae_iff.mp (ae_mem_iUnion_hitLevelSlice Λ n hf))

private theorem measure_eq_measure_inter_iUnion_hitLevelSlice {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f)
    (E : Set (UnifSample ↥Λ)) :
    unifClockMeasure ↥Λ E = unifClockMeasure ↥Λ (E ∩ ⋃ m : ℕ, hitLevelSlice Λ n f m) :=
  measure_congr (by filter_upwards [ae_mem_iUnion_hitLevelSlice Λ n hf] with u hu; simp [hu])

/-- Any functional `F` agreeing with a measurable function of the `m`-step prefix on each
`hitLevelSlice Λ n f m` is `AEMeasurable` under `unifClockMeasure ↥Λ`. -/
theorem aemeasurable_of_hitLevelSlice {d : ℕ} {β : Type*} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) [MeasurableSpace β]
    {F : UnifSample ↥Λ → β}
    (hF : ∀ m : ℕ, ∃ g : (Fin m → ℝ × ↥Λ) → β, Measurable g ∧
      ∀ u ∈ hitLevelSlice Λ n f m, F u = g (fun i ↦ u i.1)) :
    AEMeasurable F (unifClockMeasure ↥Λ) := by
  classical
  choose g hg_meas hg_eq using hF
  refine (measurable_of_stoppedPrefix (measurable_hittingIndex Λ n f) fun m ↦ ⟨g m, hg_meas m,
    fun u hu ↦ congrArg (fun k ↦ g k (fun i : Fin k ↦ u i.1)) hu⟩).aemeasurable.congr ?_
  filter_upwards [ae_mem_iUnion_hitLevelSlice Λ n hf] with u hu
  rcases Set.mem_iUnion.mp hu with ⟨m, hm⟩
  exact (congrArg (fun k ↦ g k (fun i : Fin k ↦ u i.1))
    (eq_of_mem_hitLevelSlice hm)).trans (hg_eq m u hm).symm

private theorem measure_inter_shiftUnif_hittingIndex {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f)
    {E C : Set (UnifSample ↥Λ)} (hC : MeasurableSet C)
    (hE : ∀ m : ℕ, ∃ B : Set (Fin m → ℝ × ↥Λ), MeasurableSet B ∧
      hitLevelSlice Λ n f m ∩ E = (fun u (i : Fin m) ↦ u i.1) ⁻¹' B) :
    unifClockMeasure ↥Λ (E ∩ (fun u ↦ shiftUnif (hittingIndex Λ n f u) u) ⁻¹' C) =
      unifClockMeasure ↥Λ E * unifClockMeasure ↥Λ C := by
  classical
  let μ := unifClockMeasure ↥Λ; choose B hB hEB using hE
  have hsm : ∀ m, MeasurableSet (hitLevelSlice Λ n f m ∩ E) := fun m ↦
    hEB m ▸ (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (hB m)
  have hdisj : Pairwise (Function.onFun Disjoint fun m ↦ hitLevelSlice Λ n f m ∩ E) :=
    fun _ _ h ↦ (pairwise_disjoint_hitLevelSlice Λ n f h).mono
      Set.inter_subset_left Set.inter_subset_left
  have hinter : E ∩ (fun u ↦ shiftUnif (hittingIndex Λ n f u) u) ⁻¹' C ∩
      ⋃ m : ℕ, hitLevelSlice Λ n f m =
      ⋃ m : ℕ, (hitLevelSlice Λ n f m ∩ E) ∩ shiftUnif m ⁻¹' C := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    exact ⟨fun ⟨⟨h1, h2⟩, m, hm⟩ ↦ ⟨m, ⟨hm, h1⟩, by rwa [← eq_of_mem_hitLevelSlice hm]⟩,
      fun ⟨m, ⟨hm, h1⟩, h2⟩ ↦ ⟨⟨h1, by rwa [eq_of_mem_hitLevelSlice hm]⟩, m, hm⟩⟩
  rw [measure_eq_measure_inter_iUnion_hitLevelSlice Λ hf _, hinter, measure_iUnion
    (fun _ _ h ↦ (hdisj h).mono Set.inter_subset_left Set.inter_subset_left)
    fun m ↦ (hsm m).inter ((measurable_shiftUnif m) hC)]
  have hsumE : ∑' m : ℕ, μ (hitLevelSlice Λ n f m ∩ E) = μ E := by
    rw [← measure_iUnion hdisj hsm, ← Set.iUnion_inter, Set.inter_comm,
      ← measure_eq_measure_inter_iUnion_hitLevelSlice Λ (n := n) hf E]
  refine (tsum_congr fun m ↦ ?_).trans (ENNReal.tsum_mul_right.trans (congrArg (· * μ C) hsumE))
  rw [hEB m, (indepFun_iff_measure_inter_preimage_eq_mul.mp (indepFun_prefix_shiftUnif ↥Λ m))
    (B m) C (hB m) hC, ← Measure.map_apply (measurable_shiftUnif m) hC,
    (measurePreserving_shiftUnif ↥Λ m).map_eq, ← hEB m]

/-- **Almost-sure discrete strong Markov stationarity**: `u ↦ shiftUnif (hittingIndex Λ n f u) u`
preserves `unifClockMeasure ↥Λ` when `NonemptySupport f`. -/
theorem measurePreserving_shiftUnif_hittingIndex {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) :
    MeasurePreserving (fun u ↦ shiftUnif (hittingIndex Λ n f u) u)
      (unifClockMeasure ↥Λ) (unifClockMeasure ↥Λ) := by
  refine ⟨measurable_shiftUnif_stopped (measurable_hittingIndex Λ n f), ?_⟩
  ext C hC
  rw [Measure.map_apply (measurable_shiftUnif_stopped (measurable_hittingIndex Λ n f)) hC]
  simpa using measure_inter_shiftUnif_hittingIndex Λ hf (E := Set.univ) hC fun m ↦
    ⟨hittingPrefixSet Λ n f m, measurableSet_hittingPrefixSet Λ n f m,
      by rw [Set.inter_univ, hitLevelSlice_eq_preimage]⟩

/-- **Almost-sure discrete strong Markov independence**: any functional `F` agreeing with a
measurable function of the `m`-step prefix on each `hitLevelSlice Λ n f m` is independent of
`u ↦ shiftUnif (hittingIndex Λ n f u) u` under `unifClockMeasure ↥Λ`. -/
theorem indepFun_hitLevelSlice_shiftUnif {d : ℕ} {β : Type*} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f)
    [MeasurableSpace β] {F : UnifSample ↥Λ → β}
    (hF : ∀ m : ℕ, ∃ g : (Fin m → ℝ × ↥Λ) → β, Measurable g ∧
      ∀ u ∈ hitLevelSlice Λ n f m, F u = g (fun i ↦ u i.1)) :
    IndepFun F (fun u ↦ shiftUnif (hittingIndex Λ n f u) u) (unifClockMeasure ↥Λ) := by
  classical
  have hmp := measurePreserving_shiftUnif_hittingIndex Λ (n := n) hf
  choose g hg_meas hg_eq using hF
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A C hA hC
  have hE := measure_inter_shiftUnif_hittingIndex Λ (n := n) hf (E := F ⁻¹' A) hC fun m ↦
    ⟨hittingPrefixSet Λ n f m ∩ g m ⁻¹' A,
      (measurableSet_hittingPrefixSet Λ n f m).inter ((hg_meas m) hA), by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage]
      have hmem : u ∈ hitLevelSlice Λ n f m ↔ (fun i ↦ u i.1) ∈ hittingPrefixSet Λ n f m :=
        hitLevelSlice_eq_preimage Λ n f m ▸ Iff.rfl
      exact ⟨fun ⟨hm, hFA⟩ ↦ ⟨hmem.mp hm, by simpa [hg_eq m u hm] using hFA⟩,
        fun ⟨hm', hgA⟩ ↦ let hm := hmem.mpr hm'; ⟨hm, by simpa [hg_eq m u hm] using hgA⟩⟩⟩
  rw [hE, ← Measure.map_apply hmp.measurable hC, hmp.map_eq]

private noncomputable def stoppedPrefixState {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) : ↥Λ → WithBot ℕ :=
  applyUpdates (subBoxAdj Λ) (List.ofFn fun i : Fin (hittingIndex Λ n f u) ↦ (u i.1).2) f

private theorem stoppedPrefixState_eq_of_mem {d : ℕ} {Λ : Finset (Fin d → ℤ)} {n : ℕ}
    {f : ↥Λ → WithBot ℕ} {m : ℕ} {u : UnifSample ↥Λ} (hm : u ∈ hitLevelSlice Λ n f m) :
    stoppedPrefixState Λ n f u =
      applyUpdates (subBoxAdj Λ) (List.ofFn fun i : Fin m ↦ (u i.1).2) f :=
  congrArg (fun k ↦ applyUpdates (subBoxAdj Λ) (List.ofFn fun i : Fin k ↦ (u i.1).2) f)
    (eq_of_mem_hitLevelSlice hm)

private theorem prefixDep_of_fun {d : ℕ} {β : Type*} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) [MeasurableSpace β] (φ : (↥Λ → WithBot ℕ) → β) (m : ℕ) :
    ∃ g : (Fin m → ℝ × ↥Λ) → β, Measurable g ∧
      ∀ u, hittingIndex Λ n f u = m → φ (stoppedPrefixState Λ n f u) = g (fun i ↦ u i.1) :=
  ⟨fun v ↦ φ (applyUpdates (subBoxAdj Λ) (List.ofFn fun i ↦ (v i).2) f),
    (measurable_of_countable fun w : Fin m → ↥Λ ↦ φ (applyUpdates (subBoxAdj Λ) (List.ofFn w) f))
      |>.comp (measurable_snd_prefix m),
    fun u hm ↦ congrArg (fun k ↦ φ (applyUpdates (subBoxAdj Λ)
      (List.ofFn fun i : Fin k ↦ (u i.1).2) f)) hm⟩

private theorem naUnifState_arrival_add {d : ℕ} (Λ : Finset (Fin d → ℤ)) {n : ℕ}
    {f : ↥Λ → WithBot ℕ} {m : ℕ} {u : UnifSample ↥Λ} (hm : u ∈ hitLevelSlice Λ n f m)
    (hpos : ∀ k : ℕ, 0 < (u k).1)
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) (r : ℝ≥0) :
    naUnifState Λ f (arrival unifWaitNN m u + r) u =
      applyUpdates (subBoxAdj Λ) (unifMarkList r (shiftUnif m u))
        (stoppedPrefixState Λ n f u) := by
  rw [naUnifState_def, unifMarkList_add_eq ht, unifShiftAtTime_arrival_eq_shiftUnif hpos ht m,
    applyUpdates_append, unifMarkList_arrival_eq hpos ht m, stoppedPrefixState_eq_of_mem hm]

end DiscreteStrongMarkov

/-! ### Mean hitting-time monotonicity and `μ_{n+1} - μ_n ≤ 1` -/

section MeanHittingTimeBounds

/-- Expected hitting time `μ_n(f)` is monotone in `n` whenever `NonemptySupport f`. -/
theorem meanHittingTime_mono_level {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) {m n : ℕ} (hmn : m ≤ n) :
    meanHittingTime Λ m f ≤ meanHittingTime Λ n f := by
  rw [meanHittingTime_def, meanHittingTime_def]
  refine integral_mono_ae (integrable_hittingTime Λ m f) (integrable_hittingTime Λ n f) ?_
  filter_upwards [ae_hittingTimeENN_lt_top Λ n hf] with u hu
  rw [hittingTime_def, hittingTime_def]; refine ENNReal.toReal_mono hu.ne ?_
  rw [hittingTimeENN_def, hittingTimeENN_def]
  exact sInf_le_sInf fun t ⟨r, hr, hsup⟩ ↦ ⟨r, hr, (WithBot.coe_le_coe.mpr hmn).trans hsup⟩

/-- Monotonicity of seed mean hitting times: `μ_n(δ_{x₀}) ≤ μ_{n+1}(δ_{x₀})`. -/
theorem meanHittingTime_seed_mono_succ {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (x₀ : ↥Λ) (n : ℕ) :
    meanHittingTime Λ n (seedProfile x₀) ≤ meanHittingTime Λ (n + 1) (seedProfile x₀) :=
  meanHittingTime_mono_level Λ (nonemptySupport_seedProfile x₀) (Nat.le_succ n)

private noncomputable def maxSite {d : ℕ} {Λ : Finset (Fin d → ℤ)} [Nonempty ↥Λ]
    (g : ↥Λ → WithBot ℕ) : ↥Λ :=
  Classical.choose (Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g)

private theorem sup_eq_maxSite {d : ℕ} {Λ : Finset (Fin d → ℤ)} [Nonempty ↥Λ]
    (g : ↥Λ → WithBot ℕ) : Finset.univ.sup g = g (maxSite g) :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g)).2

/-- Unit increment upper bound `μ_{n+1}(δ_{x₀}) - μ_n(δ_{x₀}) ≤ 1`. -/
theorem meanHittingTime_seed_succ_sub_le_one {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (x₀ : ↥Λ) (n : ℕ) :
    meanHittingTime Λ (n + 1) (seedProfile x₀) - meanHittingTime Λ n (seedProfile x₀) ≤ 1 := by
  classical
  let μ := unifClockMeasure ↥Λ; let f : ↥Λ → WithBot ℕ := seedProfile x₀
  have hf : NonemptySupport f := nonemptySupport_seedProfile x₀
  let xStar : UnifSample ↥Λ → ↥Λ := fun u ↦ maxSite (stoppedPrefixState Λ n f u)
  let σ : UnifSample ↥Λ → UnifSample ↥Λ := fun u ↦ shiftUnif (hittingIndex Λ n f u) u
  have hxDep : ∀ m, ∃ g : (Fin m → ℝ × ↥Λ) → ↥Λ, Measurable g ∧
      ∀ u ∈ hitLevelSlice Λ n f m, xStar u = g (fun i ↦ u i.1) := fun m ↦
    let ⟨g, hg, heq⟩ := prefixDep_of_fun Λ n f (maxSite (Λ := Λ)) m
    ⟨g, hg, fun u hu ↦ heq u (eq_of_mem_hitLevelSlice hu)⟩
  have hmp := measurePreserving_shiftUnif_hittingIndex Λ (n := n) hf
  have hae_top1 : ∀ᵐ u ∂μ, ∀ x : ↥Λ, hittingTimeENN Λ 1 (seedProfile x) (σ u) < ⊤ :=
    ae_all_iff.mpr fun x ↦ hmp.quasiMeasurePreserving.ae
      (ae_hittingTimeENN_lt_top Λ 1 (nonemptySupport_seedProfile x))
  have hae_le_enn : ∀ᵐ u ∂μ, hittingTimeENN Λ (n + 1) f u ≤
      hittingTimeENN Λ n f u + hittingTimeENN Λ 1 (seedProfile (xStar u)) (σ u) := by
    filter_upwards [ae_mem_iUnion_hitLevelSlice Λ n hf, ae_pos_unifClockMeasure ↥Λ,
      ae_tendsto_unifArrival ↥Λ] with u hu hpos ht
    rcases Set.mem_iUnion.mp hu with ⟨m, hm⟩
    have hshift : σ u = shiftUnif m u := by simp [σ, eq_of_mem_hitLevelSlice hm]
    by_cases hinf : hittingTimeENN Λ 1 (seedProfile (xStar u)) (σ u) = ⊤
    · rw [hinf, add_top]; exact le_top
    let t₂ := hittingTimeNN Λ 1 (seedProfile (xStar u)) (σ u)
    have ht₂ : (t₂ : ℝ≥0∞) = hittingTimeENN Λ 1 (seedProfile (xStar u)) (σ u) := by
      dsimp [t₂]; rw [hittingTimeNN_def, ENNReal.coe_toNNReal hinf]
    have hmax : (n : WithBot ℕ) ≤ stoppedPrefixState Λ n f u (xStar u) := by
      rw [← sup_eq_maxSite (stoppedPrefixState Λ n f u), stoppedPrefixState_eq_of_mem hm]
      exact ((mem_hitLevelSlice_iff Λ n f m u).mp hm).1
    have hprof : (fun y : ↥Λ ↦ seedProfile (α := ℕ) (xStar u) y + (n : WithBot ℕ)) ≤
        stoppedPrefixState Λ n f u := fun y ↦ by by_cases hy : y = xStar u <;> simp [hy, hmax]
    obtain ⟨z, _, hze⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (naUnifState Λ (seedProfile (xStar u)) t₂ (shiftUnif m u))
    have hz₁ : ((1 : ℕ) : WithBot ℕ) ≤
        naUnifState Λ (seedProfile (xStar u)) t₂ (shiftUnif m u) z := by
      rw [← hze, ← hittingTimeENN_le_iff, ← hshift, ht₂]
    have hmono := applyUpdates_mono (subBoxAdj Λ) (unifMarkList t₂ (shiftUnif m u)) hprof z
    rw [← naUnifState_arrival_add Λ hm hpos ht t₂, applyUpdates_add_const, ← naUnifState_def]
      at hmono
    rw [hittingTimeENN_eq_arrival_of_mem_hitLevelSlice Λ hm hpos ht, ← ht₂,
      ← ENNReal.coe_add (arrival unifWaitNN m u) t₂, hittingTimeENN_le_iff]
    exact ((by norm_cast; ring : ((n + 1 : ℕ) : WithBot ℕ) = ((1 : ℕ) : WithBot ℕ) + n).trans_le
      ((add_le_add hz₁ le_rfl).trans hmono)).trans (Finset.le_sup (Finset.mem_univ z))
  let X (x : ↥Λ) (u : UnifSample ↥Λ) : ℝ := if xStar u = x then 1 else 0
  let Y (x : ↥Λ) (u : UnifSample ↥Λ) : ℝ := hittingTime Λ 1 (seedProfile x) (σ u)
  have hXm (x : ↥Λ) : Measurable fun y : ↥Λ ↦ if y = x then (1 : ℝ) else 0 :=
    measurable_of_countable _
  have hX_int (x : ↥Λ) : Integrable (X x) μ := Integrable.of_bound
    ((hXm x).aemeasurable.comp_aemeasurable
      (aemeasurable_of_hitLevelSlice Λ hf hxDep)).aestronglyMeasurable
    1 (Eventually.of_forall fun u ↦ by dsimp [X]; split_ifs <;> norm_num)
  have hY_int (x : ↥Λ) : Integrable (Y x) μ := (hmp.integrable_comp
    (measurable_hittingTime Λ 1 (seedProfile x)).aestronglyMeasurable).mpr
    (integrable_hittingTime Λ 1 (seedProfile x))
  have hXY_indep (x : ↥Λ) : IndepFun (X x) (Y x) μ := (indepFun_hitLevelSlice_shiftUnif
    Λ hf hxDep).comp (hXm x) (measurable_hittingTime Λ 1 (seedProfile x))
  have hXY_int (x : ↥Λ) := (hXY_indep x).integrable_mul (hX_int x) (hY_int x)
  have hae_real : ∀ᵐ u ∂μ, hittingTime Λ (n + 1) f u ≤
      hittingTime Λ n f u + ∑ x : ↥Λ, X x u * Y x u := by
    filter_upwards [hae_le_enn, ae_hittingTimeENN_lt_top Λ n hf, hae_top1] with u hle htn ht1
    rw [show ∑ x : ↥Λ, X x u * Y x u = hittingTime Λ 1 (seedProfile (xStar u)) (σ u) by
        simp [X, Y], hittingTime_def, hittingTime_def, hittingTime_def,
      ← ENNReal.toReal_add htn.ne (ht1 (xStar u)).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htn.ne, (ht1 (xStar u)).ne⟩) hle
  have hsum_le : ∑ x : ↥Λ, ∫ u, X x u * Y x u ∂μ ≤ 1 := by
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq
      ((integral_finsetSum Finset.univ fun x _ ↦ hX_int x).symm.trans (by simp [X]))
    rw [(hXY_indep x).integral_fun_mul_eq_mul_integral
      (hX_int x).aestronglyMeasurable (hY_int x).aestronglyMeasurable]
    have h1 := integral_map (μ := μ) hmp.measurable.aemeasurable
      (measurable_hittingTime Λ 1 (seedProfile x)).aestronglyMeasurable
    rw [hmp.map_eq, ← meanHittingTime_def] at h1
    exact (mul_le_mul_of_nonneg_left (h1.symm.le.trans ((meanHittingTime_le Λ 1
      (nonemptySupport_seedProfile x)).trans_eq Nat.cast_one))
      (integral_nonneg fun u ↦ by dsimp [X]; split_ifs <;> norm_num)).trans_eq (mul_one _)
  have hbound := integral_mono_ae (integrable_hittingTime Λ (n + 1) f)
    ((integrable_hittingTime Λ n f).add (integrable_finsetSum _ fun x _ ↦ hXY_int x)) hae_real
  simp only [Pi.add_apply] at hbound
  rw [integral_add (integrable_hittingTime Λ n f) (integrable_finsetSum _ fun x _ ↦ hXY_int x),
    integral_finsetSum _ fun x _ ↦ hXY_int x, ← meanHittingTime_def, ← meanHittingTime_def]
    at hbound
  simp only [Pi.mul_apply] at hbound
  dsimp only [f] at hbound
  exact sub_le_iff_le_add'.mpr (by linarith)

end MeanHittingTimeBounds

/-! ### Stopped radius tail and expected support size `eq:expected_support_size` -/

section StoppedSupportEstimate

private theorem card_naUnifSupport_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) (f : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) :
    (naUnifSupport Λ f t u).card ≤ (2 * naUnifRadius Λ f t u + 1) ^ d := by
  have himg : (supportFinset Finset.univ (naUnifState Λ f t u)).image Subtype.val =
      supportFinset Λ (extendSubProfile Λ (naUnifState Λ f t u)) := by
    ext z; simp only [Finset.mem_image, mem_supportFinset_iff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ ⟨w.2, by simpa [w.2] using hw⟩,
      fun ⟨hz, hle⟩ ↦ ⟨⟨z, hz⟩, by simpa [hz] using hle, rfl⟩⟩
  rw [naUnifSupport_def, naUnifRadius_def, ← Finset.card_image_of_injective _
    Subtype.val_injective, himg]; exact card_supportFinset_le Λ _

private theorem measurable_stopped_eval {d : ℕ} {β : Type*} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) [MeasurableSpace β] (g : (↥Λ → WithBot ℕ) → β) :
    Measurable fun u : UnifSample ↥Λ ↦ g (naUnifState Λ f (hittingTimeNN Λ n f u) u) := by
  intro S _
  rw [show (fun u ↦ g (naUnifState Λ f (hittingTimeNN Λ n f u) u)) ⁻¹' S =
      (fun u ↦ (hittingTimeNN Λ n f u, u)) ⁻¹' {p : ℝ≥0 × UnifSample ↥Λ |
        unifMarkList p.1 p.2 ∈ {xs : List ↥Λ | g (applyUpdates (subBoxAdj Λ) xs f) ∈ S}} by
    ext u; simp [naUnifState_def]]
  exact ((measurable_hittingTimeNN Λ n f).prodMk measurable_id)
    (measurableSet_prod_unifMarkList _)

/-- Exponential tail bound on the stopped support radius `R_{T_n}`:
`P(R_{T_n} ≥ r) ≤ 2^n * exp(-κ r / 2) + exp(-r / 2)` for `1 ≤ r`, where
`κ = 1 / (2 * (2d + 1) * e)`. -/
theorem measureReal_naUnifRadius_stopped_ge_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (h0 : (0 : Fin d → ℤ) ∈ Λ) (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (unifClockMeasure ↥Λ).real
        {u | r ≤ naUnifRadius Λ (seedProfile ⟨0, h0⟩)
          (hittingTimeNN Λ n (seedProfile ⟨0, h0⟩) u) u} ≤
      (2 : ℝ) ^ n * Real.exp (-(1 / (2 * (2 * d + 1 : ℝ) * Real.exp 1) * r / 2)) +
        Real.exp (-(r : ℝ) / 2) := by
  let μ := unifClockMeasure ↥Λ; let f : ↥Λ → WithBot ℕ := seedProfile ⟨0, h0⟩
  have hf : NonemptySupport f := nonemptySupport_seedProfile (⟨0, h0⟩ : ↥Λ)
  let κ : ℝ := 1 / (2 * (2 * d + 1 : ℝ) * Real.exp 1)
  cases n with
  | zero =>
    have hae0 : ∀ᵐ u ∂μ, naUnifRadius Λ f (hittingTimeNN Λ 0 f u) u = 0 := by
      filter_upwards [ae_pos_unifClockMeasure ↥Λ, ae_tendsto_unifArrival ↥Λ] with u hpos ht
      have hcnt0 : unifCount 0 u = 0 := by
        rw [unifCount_def, renewalCountNat_eq_iff ht, arrival_zero, arrival_succ, arrival_zero,
          zero_add, unifWaitNN_apply]; exact ⟨le_rfl, Real.toNNReal_pos.mpr (hpos 0)⟩
      rw [hittingTimeNN_def, hittingTimeENN_zero_of_nonemptySupport Λ hf u, ENNReal.toNNReal_zero,
        naUnifRadius_def, naUnifState_def, unifMarkList_def, hcnt0, List.ofFn_zero,
        applyUpdates_nil, extendSubProfile_seedProfile, supportRadius_def]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun z hz ↦ by
        have hzx : z = 0 := by_contra fun hne ↦ by
          rw [mem_supportFinset_iff, seedProfile_of_ne hne] at hz; simp at hz
        subst hzx; simp)
    rw [Measure.real_def, measure_mono_null (fun u hu ↦ show ¬ naUnifRadius Λ f
      (hittingTimeNN Λ 0 f u) u = 0 from fun h0' ↦ by rw [Set.mem_ofPred_eq, h0'] at hu; omega)
      (ae_iff.mp hae0), ENNReal.toReal_zero]; positivity
  | succ m =>
    let t : ℝ≥0 := Real.toNNReal (κ * (r : ℝ)); have hκ_pos : 0 < κ := by positivity
    have ht_real : (t : ℝ) = κ * (r : ℝ) := Real.coe_toNNReal _ (by positivity)
    have hsub : {u : UnifSample ↥Λ | r ≤ naUnifRadius Λ f (hittingTimeNN Λ (m + 1) f u) u} ⊆
        {u | hittingTimeENN Λ (m + 1) f u = ⊤} ∪
          ({u | (t : ℝ) < hittingTime Λ (m + 1) f u} ∪ {u | r ≤ naUnifRadius Λ f t u}) := by
      intro u hu; rw [Set.mem_ofPred_eq] at hu
      by_cases htop : hittingTimeENN Λ (m + 1) f u = ⊤; · exact Or.inl htop
      right; by_cases hgt : (t : ℝ) < hittingTime Λ (m + 1) f u; · exact Or.inl hgt
      right; refine hu.trans (naUnifRadius_mono_time Λ f ?_ u)
      rw [← ENNReal.coe_le_coe, hittingTimeNN_def, ENNReal.coe_toNNReal htop]
      exact (ENNReal.toReal_le_toReal htop ENNReal.coe_ne_top).mp
        (by simpa [hittingTime_def] using not_lt.mp hgt)
    have hgam : μ.real {u : UnifSample ↥Λ | (t : ℝ) < hittingTime Λ (m + 1) f u} ≤
        (2 : ℝ) ^ (m + 1) * Real.exp (-(κ * r / 2)) := by
      let ν := gammaMeasure ((m + 1 : ℕ) : ℝ) 1
      have _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
      have hm := mgf_id_gammaMeasure (a := ((m + 1 : ℕ) : ℝ)) (r := 1) (by positivity) one_pos
        (t := 1 / 2) (by norm_num)
      rw [mgf] at hm; simp only [id_eq, div_one] at hm
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.rpow_neg (by norm_num),
        Real.inv_rpow (by norm_num), inv_inv, Real.rpow_natCast] at hm
      have hmul : Real.exp ((1 / 2 : ℝ) * (t : ℝ)) * ν.real (Set.Ioi (t : ℝ)) ≤
          (2 : ℝ) ^ (m + 1) := (mul_le_mul_of_nonneg_left (measureReal_mono
          (show Set.Ioi (t : ℝ) ⊆ {x : ℝ | Real.exp ((1 / 2 : ℝ) * (t : ℝ)) ≤
            Real.exp ((1 / 2 : ℝ) * x)} from fun _ hx ↦ Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hx.le (by norm_num))))
          (Real.exp_pos _).le).trans ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
            fun _ ↦ (Real.exp_pos _).le) (integrable_exp_mul_id_gammaMeasure (by positivity)
            one_pos (by norm_num)) _).trans_eq hm)
      refine (measureReal_hittingTime_gt_le_gamma Λ (Nat.le_add_left 1 m) hf t.coe_nonneg).trans
        (((le_div_iff₀' (Real.exp_pos _)).mpr hmul).trans_eq ?_)
      rw [div_eq_mul_inv, ← Real.exp_neg, ht_real]; ring_nf
    have hrad : μ.real {u : UnifSample ↥Λ | r ≤ naUnifRadius Λ f t u} ≤
        Real.exp (-(r : ℝ) / 2) := by
      have hexp : Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - r = -(r : ℝ) / 2 := by
        rw [ht_real]; have : (2 * d + 1 : ℝ) ≠ 0 := by positivity
        have := Real.exp_ne_zero 1; dsimp only [κ]; field_simp; ring
      simpa only [hexp] using measureReal_naUnifRadius_seed_ge_le Λ h0 t hr
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((add_le_add le_rfl (measureReal_union_le _ _)).trans ?_))
    rw [Measure.real_def, measure_mono_null (fun u hu ↦ show ¬ hittingTimeENN Λ (m + 1) f u < ⊤
      from fun hlt ↦ by rw [Set.mem_ofPred_eq] at hu; exact lt_irrefl ⊤ (hu ▸ hlt))
      (ae_iff.mp (ae_hittingTimeENN_lt_top Λ (m + 1) hf)), ENNReal.toReal_zero, zero_add]
    exact add_le_add hgam hrad

/-- **Support expectation bound (`eq:expected_support_size`)**: there exists `C_d ≥ 1` depending
only on `d` such that `𝔼[|S_{T_n}|] ≤ C_d (n + 1)^d` for every box `Λ` containing `0` and every
`n : ℕ`. -/
theorem expected_support_size_le (d : ℕ) :
    ∃ C_d : ℝ, 1 ≤ C_d ∧ ∀ (Λ : Finset (Fin d → ℤ)) (h0 : (0 : Fin d → ℤ) ∈ Λ) (n : ℕ),
      let _ : Nonempty ↥Λ := ⟨⟨0, h0⟩⟩
      ∫ u, ((naUnifSupport Λ (seedProfile ⟨0, h0⟩)
          (hittingTimeNN Λ n (seedProfile ⟨0, h0⟩) u) u).card : ℝ)
        ∂(unifClockMeasure ↥Λ) ≤ C_d * ((n + 1 : ℕ) : ℝ) ^ d := by
  let κ : ℝ := 1 / (2 * (2 * d + 1 : ℝ) * Real.exp 1); have hκ_pos : 0 < κ := by positivity
  have hκ_le : κ ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two
    (by nlinarith [show (1 : ℝ) ≤ 2 * d + 1 by norm_cast; omega, Real.one_le_exp zero_le_one])
  let q : ℝ := Real.exp (-κ / 4)
  have hq_norm : ‖q‖ < 1 := (Real.norm_of_nonneg (Real.exp_pos _).le).symm ▸
    Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_q := summable_pow_mul_geometric_of_norm_lt_one d hq_norm
  let T_d : ℝ := 2 * (3 : ℝ) ^ d * ∑' r : ℕ, (r : ℝ) ^ d * q ^ r
  have hT_nonneg : 0 ≤ T_d := mul_nonneg (by positivity)
    (tsum_nonneg fun r ↦ mul_nonneg (by positivity) (pow_nonneg (Real.exp_pos _).le r))
  refine ⟨max 1 ((8 / κ + 3) ^ d + T_d), le_max_left _ _, fun Λ h0 n ↦ ?_⟩
  let _ : Nonempty ↥Λ := ⟨⟨0, h0⟩⟩; let μ := unifClockMeasure ↥Λ
  let f : ↥Λ → WithBot ℕ := seedProfile ⟨0, h0⟩
  let R : UnifSample ↥Λ → ℕ := fun u ↦ naUnifRadius Λ f (hittingTimeNN Λ n f u) u
  let S : UnifSample ↥Λ → Finset ↥Λ := fun u ↦ naUnifSupport Λ f (hittingTimeNN Λ n f u) u
  have hR_meas : Measurable R := (show R = _ from funext fun _ ↦ naUnifRadius_def _ _ _ _) ▸
    measurable_stopped_eval Λ n f fun η ↦ supportRadius Λ (extendSubProfile Λ η)
  have hS_meas : Measurable S := (show S = _ from funext fun _ ↦ naUnifSupport_def _ _ _ _) ▸
    measurable_stopped_eval Λ n f fun η ↦ supportFinset Finset.univ η
  let M : ℕ := Nat.ceil (4 * ((n + 1 : ℕ) : ℝ) / κ)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_ge : 4 * ((n + 1 : ℕ) : ℝ) / κ ≤ (M : ℝ) := Nat.le_ceil _
  let g (r : ℕ) (u : UnifSample ↥Λ) : ℝ≥0∞ := if M ≤ r then
    ENNReal.ofReal (((2 * r + 1 : ℕ) : ℝ) ^ d) * (R ⁻¹' {r}).indicator (fun _ ↦ 1) u else 0
  have hg_meas : ∀ r : ℕ, Measurable (g r) := fun r ↦ by
    by_cases hr : M ≤ r <;> simp only [g, hr, ↓reduceIte]
    · exact measurable_const.mul
        (measurable_const.indicator (hR_meas (measurableSet_singleton r)))
    · exact measurable_const
  have hterm_le : ∀ r : ℕ,
      ∫⁻ u, g r u ∂μ ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ d * ((r : ℝ) ^ d * q ^ r)) := fun r ↦ by
    by_cases hMr : M ≤ r
    · have hr1 : 1 ≤ r := hM_pos.trans_le hMr; have hmr := hR_meas (measurableSet_singleton r)
      have hqr : Real.exp ((r : ℝ) * (-κ / 4)) = q ^ r := by dsimp [q]; rw [← Real.exp_nat_mul]
      have hprob_le : μ (R ⁻¹' {r}) ≤ ENNReal.ofReal (2 * q ^ r) := by
        have hkr : 4 * ((n + 1 : ℕ) : ℝ) ≤ κ * r := ((div_le_iff₀' hκ_pos).mp hM_ge).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hMr) hκ_pos.le)
        have hn_log : (n : ℝ) * Real.log 2 ≤ κ * r / 4 := (mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos zero_lt_two] : Real.log 2 ≤ 1)
          (Nat.cast_nonneg n)).trans
          (by linarith [show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from by norm_cast; omega])
        have ht1 : (2 : ℝ) ^ n * Real.exp (-(κ * r / 2)) ≤ q ^ r := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2),
            ← Real.exp_add, ← hqr]; exact Real.exp_le_exp.mpr (by linarith)
        have ht2 : Real.exp (-(r : ℝ) / 2) ≤ q ^ r := (Real.exp_le_exp.mpr
          (by nlinarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r])).trans_eq hqr
        rw [← ofReal_measureReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal ((measureReal_mono (show R ⁻¹' {r} ⊆ {u | r ≤ R u} from
          fun _ (hu : R _ = r) ↦ hu.ge) (measure_ne_top μ _)).trans
          ((measureReal_naUnifRadius_stopped_ge_le Λ h0 n hr1).trans (by linarith)))
      have hpoly : ((2 * r + 1 : ℕ) : ℝ) ^ d ≤ (3 : ℝ) ^ d * (r : ℝ) ^ d := by
        rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d
        push_cast; linarith [show (1 : ℝ) ≤ r from by exact_mod_cast hr1]
      simp only [g, hMr, ↓reduceIte]
      rw [lintegral_const_mul _ (measurable_const.indicator hmr), lintegral_indicator_const hmr,
        one_mul]
      refine (mul_le_mul_of_nonneg_left hprob_le bot_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (by linarith [mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ 2 * q ^ r)])
    · simp only [g, hMr, ↓reduceIte, lintegral_zero]; exact bot_le
  have htail_lint : ∫⁻ u, (∑' r : ℕ, g r u) ∂μ ≤ ENNReal.ofReal T_d := by
    rw [lintegral_tsum fun r ↦ (hg_meas r).aemeasurable]
    exact (tsum_le_tsum hterm_le).trans_eq (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_q.mul_left _),
        tsum_mul_left])
  have hS_lint : ∫⁻ u, ENNReal.ofReal ((S u).card : ℝ) ∂μ ≤
      ENNReal.ofReal (((2 * M + 1 : ℕ) : ℝ) ^ d + T_d) := by
    refine (lintegral_mono
      (g := fun u ↦ ENNReal.ofReal (((2 * M + 1 : ℕ) : ℝ) ^ d) + ∑' r : ℕ, g r u)
      fun u ↦ ?_).trans ?_
    · have h1 := ENNReal.ofReal_le_ofReal (show ((S u).card : ℝ) ≤ ((2 * R u + 1 : ℕ) : ℝ) ^ d
        from by exact_mod_cast card_naUnifSupport_le Λ f (hittingTimeNN Λ n f u) u)
      by_cases hlt : R u < M
      · exact h1.trans ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (by omega : 2 * R u + 1 ≤ 2 * M + 1)) d)).trans le_self_add)
      · exact h1.trans ((show ENNReal.ofReal (((2 * R u + 1 : ℕ) : ℝ) ^ d) ≤ g (R u) u by
          simp [g, not_lt.mp hlt]).trans ((le_tsum (fun r ↦ g r u) (R u)).trans le_add_self))
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        ENNReal.ofReal_add (by positivity) hT_nonneg]; exact add_le_add le_rfl htail_lint
  have hhead : ((2 * M + 1 : ℕ) : ℝ) ^ d ≤ (8 / κ + 3) ^ d * ((n + 1 : ℕ) : ℝ) ^ d := by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hM_lt : (M : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) / κ + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d
    have h8 : 8 / κ * ((n + 1 : ℕ) : ℝ) = 2 * (4 * ((n + 1 : ℕ) : ℝ) / κ) := by ring
    push_cast at hM_lt h8 hn1 ⊢; nlinarith
  have hT_bd : T_d ≤ T_d * ((n + 1 : ℕ) : ℝ) ^ d := (mul_one T_d).symm.le.trans
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_cast; omega)) hT_nonneg)
  have hS_eq : ∫ u, ((S u).card : ℝ) ∂μ = (∫⁻ u, ENNReal.ofReal ((S u).card : ℝ) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      ((measurable_of_countable fun s : Finset ↥Λ ↦ (s.card : ℝ)).comp
        hS_meas).aestronglyMeasurable
  change ∫ u, ((S u).card : ℝ) ∂μ ≤ max 1 ((8 / κ + 3) ^ d + T_d) * ((n + 1 : ℕ) : ℝ) ^ d
  rw [hS_eq]; refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_lint).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact ((add_le_add hhead hT_bd).trans_eq (add_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end StoppedSupportEstimate

/-! ### Hitting-time mean spacings (`lemma:mean_spacings`) -/

section MeanSpacings

private noncomputable def stoppedSupport {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) : Finset ↥Λ :=
  supportFinset Finset.univ (stoppedPrefixState Λ n f u)

private theorem stoppedSupport_nonempty {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (u : UnifSample ↥Λ) :
    (stoppedSupport Λ n f u).Nonempty :=
  let ⟨y, hy⟩ := (nonemptySupport_iff _).mp (nonemptySupport_applyUpdates (subBoxAdj Λ)
    (List.ofFn fun i : Fin (hittingIndex Λ n f u) ↦ (u i.1).2) hf)
  ⟨y, mem_supportFinset_iff.mpr ⟨Finset.mem_univ y, hy⟩⟩

private theorem stoppedPrefixState_le_flatBoxProfile_add {d : ℕ} (Λ : Finset (Fin d → ℤ))
    {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf_sup : Finset.univ.sup f ≤ (n : WithBot ℕ))
    {m : ℕ} {u : UnifSample ↥Λ} (hu : u ∈ hitLevelSlice Λ n f m) :
    stoppedPrefixState Λ n f u ≤
      fun y ↦ flatBoxProfile (α := ℕ) (stoppedSupport Λ n f u) y + (n : WithBot ℕ) := fun y ↦ by
  by_cases hy : y ∈ stoppedSupport Λ n f u
  · simp [hy, stoppedPrefixState_eq_of_mem hu ▸
      naUnifState_stopped_le_of_mem_hitLevelSlice Λ hf_sup hu y]
  · simp [WithBot.lt_zero_iff_eq_bot.mp
      (lt_of_not_ge fun h0 ↦ hy (mem_supportFinset_iff.mpr ⟨Finset.mem_univ y, h0⟩))]

/-- **Hitting Time Mean Spacings (`lemma:mean_spacings`, `eq:mu_spacing_lower_bound`)**: there
exist constants `C_d ≥ 1` and `c_d > 0` depending only on `d` such that for every finite box `Λ`
containing `0` and all `n ≥ 0`, `k ≥ 1`,
`μ_{n+k} - μ_n ≥ c_d (k - (log (2 C_d) + d log (n + 1)))` and `0 ≤ μ_{n+1} - μ_n ≤ 1`. -/
theorem mean_spacings (d : ℕ) :
    ∃ C_d c_d : ℝ, 1 ≤ C_d ∧ 0 < c_d ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (h0 : (0 : Fin d → ℤ) ∈ Λ),
        let _ : Nonempty ↥Λ := ⟨⟨0, h0⟩⟩
        (∀ n k : ℕ, 1 ≤ k →
          c_d * ((k : ℝ) - (Real.log (2 * C_d) + (d : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
            meanHittingTime Λ (n + k) (seedProfile ⟨0, h0⟩) -
              meanHittingTime Λ n (seedProfile ⟨0, h0⟩)) ∧
        (∀ n : ℕ,
          0 ≤ meanHittingTime Λ (n + 1) (seedProfile ⟨0, h0⟩) -
                meanHittingTime Λ n (seedProfile ⟨0, h0⟩) ∧
          meanHittingTime Λ (n + 1) (seedProfile ⟨0, h0⟩) -
                meanHittingTime Λ n (seedProfile ⟨0, h0⟩) ≤ 1) := by
  obtain ⟨C_d, hC_ge, hExp_sup⟩ := expected_support_size_le d
  let c_d : ℝ := 1 / (2 * Real.exp 1 * (2 * d + 1 : ℝ))
  refine ⟨C_d, c_d, hC_ge, by positivity, fun Λ h0 ↦ ?_⟩
  let _ : Nonempty ↥Λ := ⟨⟨0, h0⟩⟩; let μ := unifClockMeasure ↥Λ
  let x₀ : ↥Λ := ⟨0, h0⟩; let f : ↥Λ → WithBot ℕ := seedProfile x₀
  have hf : NonemptySupport f := nonemptySupport_seedProfile x₀
  have hf_sup : ∀ n : ℕ, Finset.univ.sup f ≤ (n : WithBot ℕ) := fun _ ↦
    Finset.sup_le fun y _ ↦ by by_cases hy : y = x₀ <;> simp [f, hy]
  refine ⟨fun n k hk ↦ ?_, fun n ↦ ⟨sub_nonneg.mpr (meanHittingTime_seed_mono_succ Λ x₀ n),
    meanHittingTime_seed_succ_sub_le_one Λ x₀ n⟩⟩
  let L_n : ℝ := Real.log (2 * C_d) + (d : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)
  by_cases hkL : (k : ℝ) ≤ L_n
  · linarith [meanHittingTime_mono_level Λ hf (Nat.le_add_right n k),
      mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ c_d) (sub_nonpos.mpr hkL)]
  let s : ℝ≥0 := Real.toNNReal (((k : ℝ) - L_n) / (Real.exp 1 * (2 * d + 1 : ℝ)))
  have hs_real : (s : ℝ) = ((k : ℝ) - L_n) / (Real.exp 1 * (2 * d + 1 : ℝ)) :=
    Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr (not_le.mp hkL).le) (by positivity))
  let S := stoppedSupport Λ n f
  let σ : UnifSample ↥Λ → UnifSample ↥Λ := fun u ↦ shiftUnif (hittingIndex Λ n f u) u
  have hS_eq := prefixDep_of_fun Λ n f (supportFinset (Finset.univ : Finset ↥Λ))
  have hS_meas : Measurable S := measurable_of_stoppedPrefix (measurable_hittingIndex Λ n f) hS_eq
  have hS_indep : IndepFun S σ μ := indepFun_hitLevelSlice_shiftUnif Λ hf fun m ↦
    let ⟨g, hg, heq⟩ := hS_eq m; ⟨g, hg, fun u hu ↦ heq u (eq_of_mem_hitLevelSlice hu)⟩
  have hmp := measurePreserving_shiftUnif_hittingIndex Λ (n := n) hf
  have hae_add : ∀ᵐ u ∂μ, hittingTimeENN Λ n f u +
      hittingTimeENN Λ k (flatBoxProfile (S u)) (σ u) ≤ hittingTimeENN Λ (n + k) f u := by
    filter_upwards [ae_mem_iUnion_hitLevelSlice Λ n hf, ae_pos_unifClockMeasure ↥Λ,
      ae_tendsto_unifArrival ↥Λ] with u hu hpos ht
    rcases Set.mem_iUnion.mp hu with ⟨m, hm⟩
    have hshift : σ u = shiftUnif m u := by simp [σ, eq_of_mem_hitLevelSlice hm]
    by_cases hinf : hittingTimeENN Λ (n + k) f u = ⊤; · rw [hinf]; exact le_top
    let t₃ := hittingTimeNN Λ (n + k) f u
    have ht₃ : (t₃ : ℝ≥0∞) = hittingTimeENN Λ (n + k) f u := by
      dsimp [t₃]; rw [hittingTimeNN_def, ENNReal.coe_toNNReal hinf]
    have hle_enn : arrival unifWaitNN m u ≤ t₃ := ENNReal.coe_le_coe.mp (by
      rw [← hittingTimeENN_eq_arrival_of_mem_hitLevelSlice Λ hm hpos ht, ht₃,
        hittingTimeENN_def, hittingTimeENN_def]
      exact sInf_le_sInf fun t ⟨r, hr, hsup⟩ ↦
        ⟨r, hr, (WithBot.coe_le_coe.mpr (Nat.le_add_right n k)).trans hsup⟩)
    let r : ℝ≥0 := t₃ - arrival unifWaitNN m u
    obtain ⟨z, _, hz_eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (naUnifState Λ f t₃ u)
    have hmono := applyUpdates_mono (subBoxAdj Λ) (unifMarkList r (shiftUnif m u))
      (stoppedPrefixState_le_flatBoxProfile_add Λ (hf_sup n) hm) z
    rw [← naUnifState_arrival_add Λ hm hpos ht r, add_tsub_cancel_of_le hle_enn,
      applyUpdates_add_const, ← naUnifState_def (η₀ := flatBoxProfile (S u))] at hmono
    have hnk : ((n + k : ℕ) : WithBot ℕ) ≤ naUnifState Λ f t₃ u z :=
      ((hittingTimeENN_le_iff Λ (n + k) f u t₃).mp ht₃.ge).trans_eq hz_eq
    have hk_le : hittingTimeENN Λ k (flatBoxProfile (S u)) (σ u) ≤ (r : ℝ≥0∞) := by
      rw [hshift, hittingTimeENN_le_iff]
      exact ((WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp
        ((by norm_cast; ring : (k : WithBot ℕ) + n = _).trans_le (hnk.trans hmono))).trans
        (Finset.le_sup (Finset.mem_univ z))
    rw [hittingTimeENN_eq_arrival_of_mem_hitLevelSlice Λ hm hpos ht, ← ht₃,
      ← add_tsub_cancel_of_le hle_enn, ENNReal.coe_add]; exact add_le_add le_rfl hk_le
  have hae_sub_ge : ∀ᵐ u ∂μ, hittingTime Λ k (flatBoxProfile (S u)) (σ u) ≤
      hittingTime Λ (n + k) f u - hittingTime Λ n f u := by
    filter_upwards [hae_add, ae_hittingTimeENN_lt_top Λ (n + k) hf] with u hadd htop
    have hreal := ENNReal.toReal_mono htop.ne hadd
    rw [ENNReal.toReal_add (lt_of_le_of_lt (le_self_add.trans hadd) htop).ne
      (lt_of_le_of_lt (le_add_self.trans hadd) htop).ne] at hreal
    rw [hittingTime_def, hittingTime_def, hittingTime_def]; linarith
  let D : UnifSample ↥Λ → ℝ := fun u ↦ hittingTime Λ (n + k) f u - hittingTime Λ n f u
  have hpiece : ∀ A : Finset ↥Λ,
      μ.real (S ⁻¹' {A} ∩ {u | hittingTime Λ k (flatBoxProfile A) (σ u) ≤ (s : ℝ)}) ≤
        μ.real (S ⁻¹' {A}) *
          ((A.card : ℝ) * Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (s : ℝ) - k)) := fun A ↦ by
    by_cases hA : A.Nonempty
    · have hm : MeasurableSet {w : UnifSample ↥Λ | hittingTime Λ k (flatBoxProfile A) w ≤ s} :=
        (measurable_hittingTime Λ k (flatBoxProfile A)) measurableSet_Iic
      have hpre : μ (S ⁻¹' {A} ∩ {u | hittingTime Λ k (flatBoxProfile A) (σ u) ≤ (s : ℝ)}) =
          μ (S ⁻¹' {A}) * μ {w | hittingTime Λ k (flatBoxProfile A) w ≤ (s : ℝ)} := by
        rw [show {u | hittingTime Λ k (flatBoxProfile A) (σ u) ≤ (s : ℝ)} =
            σ ⁻¹' {w | hittingTime Λ k (flatBoxProfile A) w ≤ (s : ℝ)} from rfl,
          (indepFun_iff_measure_inter_preimage_eq_mul.mp hS_indep) {A} _
            (measurableSet_singleton A) hm, ← Measure.map_apply hmp.measurable hm, hmp.map_eq]
      have hhit : μ {w | hittingTime Λ k (flatBoxProfile A) w ≤ (s : ℝ)} =
          μ {w | k ≤ naUnifHeight Λ (flatBoxProfile A) s w} := measure_congr (by
        filter_upwards [ae_hittingTimeENN_lt_top Λ k (nonemptySupport_flatBoxProfile hA)]
          with w hw
        rw [hittingTime_def, ← ENNReal.coe_toReal (r := s), ENNReal.toReal_le_toReal hw.ne
          ENNReal.coe_ne_top, hittingTimeENN_le_iff, naUnifHeight_def, le_boxHeightSup_iff hk])
      rw [Measure.real_def, hpre, hhit, ENNReal.toReal_mul, ← Measure.real_def,
        ← Measure.real_def]
      exact mul_le_mul_of_nonneg_left (measureReal_naUnifHeight_flat_ge_le Λ A s hk)
        ENNReal.toReal_nonneg
    · rw [Finset.not_nonempty_iff_eq_empty] at hA; subst hA
      rw [show (S ⁻¹' {∅} : Set (UnifSample ↥Λ)) = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        fun u (hu : S u = ∅) ↦ (stoppedSupport_nonempty Λ n hf u).ne_empty hu]; simp
  have hS_int_eq : ∑ A : Finset ↥Λ, (A.card : ℝ) * μ.real (S ⁻¹' {A}) =
      ∫ u, ((naUnifSupport Λ f (hittingTimeNN Λ n f u) u).card : ℝ) ∂μ := by
    have hsum_int : ∑ A : Finset ↥Λ, (A.card : ℝ) * μ.real (S ⁻¹' {A}) =
        ∫ u, ∑ A : Finset ↥Λ, (A.card : ℝ) * (S ⁻¹' {A}).indicator (fun _ ↦ 1) u ∂μ := by
      rw [integral_finsetSum Finset.univ fun A _ ↦ ((integrable_const (1 : ℝ)).indicator
        (hS_meas (measurableSet_singleton A))).const_mul _]
      refine Finset.sum_congr rfl fun A _ ↦ ?_; rw [integral_const_mul]
      exact congrArg ((A.card : ℝ) * ·)
        ((integral_indicator_one (hS_meas (measurableSet_singleton A))).symm.trans rfl)
    refine hsum_int.trans (integral_congr_ae ?_)
    filter_upwards [ae_mem_iUnion_hitLevelSlice Λ n hf, ae_pos_unifClockMeasure ↥Λ,
      ae_tendsto_unifArrival ↥Λ] with u hu hpos ht
    rcases Set.mem_iUnion.mp hu with ⟨m, hm⟩
    rw [Finset.sum_eq_single (S u) (fun A _ hne ↦ by
        rw [Set.indicator_of_notMem (by simpa using Ne.symm hne), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem (by simp), mul_one]
    dsimp only [S]; rw [stoppedSupport, stoppedPrefixState_eq_of_mem hm, naUnifSupport_def,
      naUnifState_stopped_eq_prefix_of_mem_hitLevelSlice Λ hm hpos ht]
  have hexp : Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (s : ℝ) - k) =
      1 / (2 * C_d * ((n + 1 : ℕ) : ℝ) ^ d) := by
    have : Real.exp 1 * (2 * d + 1 : ℝ) ≠ 0 := by positivity
    rw [show Real.exp 1 * (2 * d + 1 : ℝ) * (s : ℝ) - k = -L_n by
        rw [hs_real]; field_simp; ring, Real.exp_neg,
      show L_n = Real.log (2 * C_d) + (d : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) from rfl,
      Real.exp_add, Real.exp_log (by positivity), mul_comm (d : ℝ),
      ← Real.rpow_def_of_pos (by positivity), Real.rpow_natCast, one_div]
  have htail_prob_le : μ.real {u | D u ≤ (s : ℝ)} ≤ 1 / 2 := by
    calc μ.real {u | D u ≤ (s : ℝ)}
        ≤ μ.real {u | hittingTime Λ k (flatBoxProfile (S u)) (σ u) ≤ (s : ℝ)} :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae
            (hae_sub_ge.mono fun _ hu (hle : D _ ≤ (s : ℝ)) ↦ hu.trans hle))
      _ ≤ ∑ A ∈ (Finset.univ : Finset (Finset ↥Λ)), μ.real
            (S ⁻¹' {A} ∩ {u | hittingTime Λ k (flatBoxProfile A) (σ u) ≤ (s : ℝ)}) := by
          refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
            (measureReal_biUnion_finset_le _ _)
          exact fun u hu ↦ Set.mem_iUnion₂.mpr ⟨S u, Finset.mem_univ _, rfl, hu⟩
      _ ≤ (∑ A : Finset ↥Λ, (A.card : ℝ) * μ.real (S ⁻¹' {A})) *
            Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (s : ℝ) - k) :=
          (Finset.sum_le_sum fun A _ ↦ hpiece A).trans_eq
            (by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ ≤ (C_d * ((n + 1 : ℕ) : ℝ) ^ d) * (1 / (2 * C_d * ((n + 1 : ℕ) : ℝ) ^ d)) := by
          rw [hS_int_eq, hexp]; exact mul_le_mul_of_nonneg_right (hExp_sup Λ h0 n) (by positivity)
      _ = 1 / 2 := by
          have : C_d ≠ 0 := by linarith
          have : ((n + 1 : ℕ) : ℝ) ^ d ≠ 0 := by positivity
          field_simp
  have hD_ge : 1 / 2 ≤ μ.real {u | (s : ℝ) ≤ D u} := by
    have hcomp := measureReal_compl (μ := μ) (((measurable_hittingTime Λ (n + k) f).sub
      (measurable_hittingTime Λ n f)) (measurableSet_Ici (a := (s : ℝ))))
    rw [show μ.real (Set.univ : Set (UnifSample ↥Λ)) = 1 by simp [Measure.real_def]] at hcomp
    change μ.real ({u | (s : ℝ) ≤ D u}ᶜ) = 1 - μ.real {u | (s : ℝ) ≤ D u} at hcomp
    linarith [measureReal_mono (show ({u : UnifSample ↥Λ | (s : ℝ) ≤ D u})ᶜ ⊆
      {u | D u ≤ (s : ℝ)} from fun _ (hu : ¬ (s : ℝ) ≤ D _) ↦ (not_le.mp hu).le)
      (measure_ne_top μ _)]
  calc c_d * ((k : ℝ) - L_n)
      = (s : ℝ) * (1 / 2) := by
        rw [hs_real]; dsimp only [c_d]
        have : Real.exp 1 * (2 * (d : ℝ) + 1) ≠ 0 := by positivity
        field_simp
    _ ≤ (s : ℝ) * μ.real {u | (s : ℝ) ≤ D u} := mul_le_mul_of_nonneg_left hD_ge s.coe_nonneg
    _ ≤ ∫ u, D u ∂μ := mul_meas_ge_le_integral_of_nonneg
        (hae_sub_ge.mono fun _ hu ↦ (hittingTime_def _ _ _ _ ▸ ENNReal.toReal_nonneg).trans hu)
        ((integrable_hittingTime Λ (n + k) f).sub (integrable_hittingTime Λ n f)) (s : ℝ)
    _ = meanHittingTime Λ (n + k) f - meanHittingTime Λ n f := by
        rw [integral_sub (integrable_hittingTime Λ (n + k) f) (integrable_hittingTime Λ n f),
          meanHittingTime_def, meanHittingTime_def]

end MeanSpacings

end Papers.arxiv_2609_24056
