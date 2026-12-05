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

public import Papers.arxiv_2609_24056.ClockMerging

/-!
# Pathwise Coincidence of Site-Clock and Uniformized Ring Lists

This module constructs deterministic chronological clock-ring lists on `(0, t]` directly from
site-indexed Poisson clocks `SiteClockSample V` and proves that under `GoodSiteClocks V ω` (hence
almost surely under `siteClockMeasure V`), they agree identically with the uniformized merged
stream `latToUnif ω`:

* `boxRingSet`, `boxClockRings`, `boxMarkList`: finite-box chronological `(time, site)` ring list
  and mark list on `(0, t]`, together with strict monotonicity `validRingTimes_boxClockRings` and
  membership characterization `mem_boxClockRings_iff`.
* `latNext_eq_postRingClock`, `goodSiteClocks_latNext`, `tendsto_arrival_latToUnif`: coincidence of
  `latNext` with `postRingClock`, invariance of `GoodSiteClocks V` under `latNext`, and
  nonexplosion of merged arrival times.
* `unifRings_latToUnif_eq`, `unifMarkList_latToUnif_eq`, `ae_unifRings_latToUnif_eq`,
  `ae_unifMarkList_latToUnif_eq`: pathwise and almost-sure identity between site-clock and
  uniformized ring/mark lists.

## Main declarations

* `Papers.«arxiv-2609.24056».boxRingSet`, `Papers.«arxiv-2609.24056».boxClockRings`,
  `Papers.«arxiv-2609.24056».boxMarkList`
* `Papers.«arxiv-2609.24056».validRingTimes_boxClockRings`,
  `Papers.«arxiv-2609.24056».latNext_eq_postRingClock`,
  `Papers.«arxiv-2609.24056».goodSiteClocks_latNext`,
  `Papers.«arxiv-2609.24056».tendsto_arrival_latToUnif`
* `Papers.«arxiv-2609.24056».unifRings_latToUnif_eq`,
  `Papers.«arxiv-2609.24056».unifMarkList_latToUnif_eq`,
  `Papers.«arxiv-2609.24056».ae_unifRings_latToUnif_eq`,
  `Papers.«arxiv-2609.24056».ae_unifMarkList_latToUnif_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- Pathwise equivalence between rate-1 site clocks on finite `Λ ⊂ ℤ^d` and the rate-`|Λ|` marked
  uniform Poisson clock process (L30–35, L85–107, L189–197).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_24056

/-! ### Pathwise coincidence with deterministic site-clock ring lists -/

section RingCoincidence

/-- Finset of all `(time, site)` clock rings occurring in `(0, t]` across all sites in `V`. -/
noncomputable def boxRingSet {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℝ≥0) (ω : SiteClockSample V) : Finset (ℝ × V) :=
  let _ := Classical.decEq ℝ
  Finset.univ.biUnion fun x : V ↦
    (Finset.range (renewalCountNat streamNNReal t (ω x))).image
      fun m ↦ (streamArrival 1 m (ω x), x)

/-- Definitional expansion of `boxRingSet`. -/
theorem boxRingSet_def {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℝ≥0) (ω : SiteClockSample V) :
    boxRingSet t ω =
      let _ := Classical.decEq ℝ
      Finset.univ.biUnion fun x : V ↦
        (Finset.range (renewalCountNat streamNNReal t (ω x))).image
          fun m ↦ (streamArrival 1 m (ω x), x) := by rfl

/-- Membership characterization for `boxRingSet t ω`. -/
theorem mem_boxRingSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℝ≥0) (ω : SiteClockSample V) (τ : ℝ) (x : V) :
    (τ, x) ∈ boxRingSet t ω ↔
      ∃ m < renewalCountNat streamNNReal t (ω x), streamArrival 1 m (ω x) = τ := by
  classical
  rw [boxRingSet_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq, true_and]
  exact ⟨fun ⟨w, m, hm, h1, h2⟩ ↦ ⟨m, h2 ▸ hm, h2 ▸ h1⟩,
    fun ⟨m, hm, h1⟩ ↦ ⟨x, m, hm, h1, rfl⟩⟩

private noncomputable def boxSiteAt {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℝ≥0) (ω : SiteClockSample V) (τ : ℝ) : Option V :=
  let _ : ∀ x, Decidable ((τ, x) ∈ boxRingSet t ω) := fun _ ↦ Classical.propDecidable _
  (Finset.univ : Finset V).toList.find? fun x ↦ decide ((τ, x) ∈ boxRingSet t ω)

private theorem boxSiteAt_some_iff_mem {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℝ≥0) (ω : SiteClockSample V) {τ : ℝ} {y : V}
    (h : boxSiteAt t ω τ = some y) : (τ, y) ∈ boxRingSet t ω := by
  dsimp only [boxSiteAt] at h
  have hdec := List.find?_some h
  exact @of_decide_eq_true _ (Classical.propDecidable _) hdec

private theorem boxSiteAt_ne_none_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℝ≥0} {ω : SiteClockSample V} {τ : ℝ} {x : V} (hx : (τ, x) ∈ boxRingSet t ω) :
    boxSiteAt t ω τ ≠ none := by
  let _ : ∀ z, Decidable ((τ, z) ∈ boxRingSet t ω) := fun _ ↦ Classical.propDecidable _
  intro hnone
  have hfalse := List.find?_eq_none.mp hnone x (Finset.mem_toList.mpr (Finset.mem_univ x))
  exact hfalse (decide_eq_true hx)

/-- Chronological list of `(time, site)` clock rings in `(0, t]` extracted from `ω`. -/
noncomputable def boxClockRings {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℝ≥0) (ω : SiteClockSample V) : List (ℝ × V) :=
  let _ := Classical.decEq ℝ
  (((boxRingSet t ω).image Prod.fst).sort (· ≤ ·)).filterMap fun τ ↦
    (boxSiteAt t ω τ).map fun x ↦ (τ, x)

/-- Chronological list of mark sites in `(0, t]` extracted from `ω`. -/
noncomputable def boxMarkList {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℝ≥0) (ω : SiteClockSample V) : List V :=
  (boxClockRings t ω).map Prod.snd

/-- Definitional expansion of `boxMarkList`. -/
theorem boxMarkList_def {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℝ≥0) (ω : SiteClockSample V) : boxMarkList t ω = (boxClockRings t ω).map Prod.snd := by rfl

private theorem streamArrival_one_eq (m : ℕ) (w : ℕ → ℝ) :
    streamArrival 1 m w = streamPartialSum (m + 1) w := by
  rw [streamArrival_def, ite_eq_left one_pos, div_one]

private theorem le_streamArrival_one_of_nonneg {w : ℕ → ℝ} (hw : 0 ≤ w 0) (m : ℕ) :
    w 0 ≤ streamArrival 1 m w := by
  rw [streamArrival_one_eq]
  induction m with
  | zero => simp [streamPartialSum_succ, max_eq_left hw]
  | succ m ih =>
    rw [streamPartialSum_succ (m + 1)]
    exact ih.trans (le_add_of_nonneg_right (le_max_right _ 0))

private theorem streamArrival_one_zero_of_nonneg {w : ℕ → ℝ} (hw : 0 ≤ w 0) :
    streamArrival 1 0 w = w 0 := by
  rw [streamArrival_one_eq]; simp [streamPartialSum_succ, max_eq_left hw]

private theorem coe_streamNNReal_eq {w : ℕ → ℝ} {k : ℕ} (hk : 0 ≤ w k) :
    (streamNNReal k w : ℝ) = w k := by
  have h1 : (arrival streamNNReal (k + 1) w : ℝ) =
      (arrival streamNNReal k w : ℝ) + (streamNNReal k w : ℝ) := by
    rw [arrival_succ, NNReal.coe_add]
  have h2 : (arrival streamNNReal (k + 1) w : ℝ) =
      (arrival streamNNReal k w : ℝ) + max (w k) 0 := by
    rw [arrival_streamNNReal_eq_streamPartialSum, arrival_streamNNReal_eq_streamPartialSum,
      streamPartialSum_succ]
  linarith [max_eq_left hk]

private theorem streamNNReal_shiftStream (r : ℝ≥0) (k : ℕ) (w : ℕ → ℝ) :
    streamNNReal k (shiftStream r w) = renewalRestart streamNNReal r k w :=
  Real.toNNReal_coe

private theorem map_fst_filterMap_of_forall {α β : Type*} (l : List α)
    (f : α → Option (α × β)) (hf : ∀ a ∈ l, ∃ b, f a = some (a, b)) :
    (l.filterMap f).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b, hb⟩ := hf a List.mem_cons_self
    rw [List.filterMap_cons, hb]
    simp only [List.map_cons]
    congr 1; exact ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)

private theorem mem_boxClockRings_iff_mem_boxRingSet {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℝ≥0) {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) (τ : ℝ) (x : V) :
    (τ, x) ∈ boxClockRings t ω ↔ (τ, x) ∈ boxRingSet t ω := by
  classical
  have hno := ((goodSiteClocks_iff ω).mp hω).2.2
  dsimp [boxClockRings]; rw [List.mem_filterMap]
  constructor
  · rintro ⟨τ', _, hopt⟩
    cases hfind : boxSiteAt t ω τ' with
    | none => rw [hfind] at hopt; cases hopt
    | some y =>
      rw [hfind, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hopt
      rcases hopt with ⟨rfl, rfl⟩
      exact boxSiteAt_some_iff_mem t ω hfind
  · intro hmem
    have hτ : τ ∈ (((boxRingSet t ω).image Prod.fst).sort (· ≤ ·)) := by
      rw [Finset.mem_sort]; exact Finset.mem_image.mpr ⟨(τ, x), hmem, rfl⟩
    refine ⟨τ, hτ, ?_⟩
    cases hfind : boxSiteAt t ω τ with
    | none => exact absurd hfind (boxSiteAt_ne_none_of_mem hmem)
    | some y =>
      have hdec : (τ, y) ∈ boxRingSet t ω := boxSiteAt_some_iff_mem t ω hfind
      have hyx : y = x := by
        by_contra hne
        obtain ⟨m₁, _, hm₁⟩ := (mem_boxRingSet_iff t ω τ y).mp hdec
        obtain ⟨m₂, _, hm₂⟩ := (mem_boxRingSet_iff t ω τ x).mp hmem
        exact hno y x m₁ m₂ hne (hm₁.trans hm₂.symm)
      subst hyx; simp

/-- Under `GoodSiteClocks V ω`, every ring in `boxClockRings t ω` lies in `(0, t]` and the
timestamps are strictly increasing. -/
theorem validRingTimes_boxClockRings {V : Type*} [Fintype V] [DecidableEq V] (t : ℝ≥0)
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) :
    (∀ r ∈ boxClockRings t ω, 0 < r.1 ∧ r.1 ≤ (t : ℝ)) ∧
      ((boxClockRings t ω).map Prod.fst).Pairwise (· < ·) := by
  classical
  have hgood := (goodSiteClocks_iff ω).mp hω
  let ts := ((boxRingSet t ω).image Prod.fst).sort (· ≤ ·)
  have hfst : (boxClockRings t ω).map Prod.fst = ts := by
    refine map_fst_filterMap_of_forall ts _ fun τ hτ ↦ ?_
    rw [Finset.mem_sort, Finset.mem_image] at hτ
    rcases hτ with ⟨⟨τ', x⟩, hmem, rfl⟩
    cases hfind : boxSiteAt t ω τ' with
    | none => exact absurd hfind (boxSiteAt_ne_none_of_mem hmem)
    | some y => exact ⟨y, by simp⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, x⟩ hr
    rw [mem_boxClockRings_iff_mem_boxRingSet t hω] at hr
    obtain ⟨m, hm, rfl⟩ := (mem_boxRingSet_iff t ω τ x).mp hr
    refine ⟨(hgood.1 x 0).trans_le (le_streamArrival_one_of_nonneg (hgood.1 x 0).le m), ?_⟩
    have hle : arrival streamNNReal (m + 1) (ω x) ≤ t :=
      (le_renewalCountNat_iff (hgood.2.1 x)).mp (Nat.succ_le_of_lt hm)
    rw [streamArrival_one_eq, ← arrival_streamNNReal_eq_streamPartialSum]
    exact_mod_cast hle
  · rw [hfst]; exact (((boxRingSet t ω).image Prod.fst).sortedLT_sort).pairwise

/-- Membership characterization for `boxClockRings t ω` under `GoodSiteClocks V ω`. -/
theorem mem_boxClockRings_iff {V : Type*} [Fintype V] [DecidableEq V] (t : ℝ≥0)
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) (τ : ℝ) (x : V) :
    (τ, x) ∈ boxClockRings t ω ↔
      (0 < τ ∧ τ ≤ (t : ℝ)) ∧ ∃ m : ℕ, streamArrival 1 m (ω x) = τ := by
  have hgood := (goodSiteClocks_iff ω).mp hω
  rw [mem_boxClockRings_iff_mem_boxRingSet t hω, mem_boxRingSet_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨⟨(hgood.1 x 0).trans_le (le_streamArrival_one_of_nonneg (hgood.1 x 0).le m), ?_⟩,
      m, rfl⟩
    rw [streamArrival_one_eq, ← arrival_streamNNReal_eq_streamPartialSum]
    exact_mod_cast (le_renewalCountNat_iff (hgood.2.1 x)).mp (Nat.succ_le_of_lt hm)
  · rintro ⟨⟨_, hτt⟩, m, rfl⟩
    refine ⟨m, Nat.lt_of_succ_le ((le_renewalCountNat_iff (hgood.2.1 x)).mpr ?_), rfl⟩
    rw [streamArrival_one_eq, ← arrival_streamNNReal_eq_streamPartialSum] at hτt
    exact_mod_cast hτt

/-- On `GoodSiteClocks V ω`, `latNext ω` coincides with `postRingClock (firstSite V ω) ω`. -/
theorem latNext_eq_postRingClock {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) :
    latNext ω = postRingClock (firstSite V ω) ω := by
  have hgood := (goodSiteClocks_iff ω).mp hω
  let x₀ := firstSite V ω
  funext x k
  by_cases hx : x = x₀
  · rw [hx, latNext_self, postRingClock_self]
  · have hx0_pos : 0 < ω x₀ 0 := hgood.1 x₀ 0
    have hmin : ω x₀ 0 ≤ ω x 0 := by
      have hm := firstSite_min ω x
      rwa [max_eq_left hx0_pos.le, max_eq_left (hgood.1 x 0).le] at hm
    have hne : ω x₀ 0 ≠ ω x 0 := by
      have h1 := hgood.2.2 x₀ x 0 0 (Ne.symm hx)
      rwa [streamArrival_one_zero_of_nonneg hx0_pos.le,
        streamArrival_one_zero_of_nonneg (hgood.1 x 0).le] at h1
    have hlt : ω x₀ 0 < ω x 0 := lt_of_le_of_ne hmin hne
    let r : ℝ≥0 := Real.toNNReal (ω x₀ 0)
    have hr : (r : ℝ) = ω x₀ 0 := Real.coe_toNNReal _ hx0_pos.le
    have hcnt : renewalCountNat streamNNReal r (ω x) = 0 := by
      refine (renewalCountNat_eq_iff (hgood.2.1 x)).mpr ⟨by simp [arrival_zero], ?_⟩
      change r < arrival streamNNReal 1 (ω x)
      rw [← NNReal.coe_lt_coe, hr, arrival_streamNNReal_eq_streamPartialSum,
        streamPartialSum_succ, streamPartialSum_zero, zero_add,
        max_eq_left (hgood.1 x 0).le]
      exact hlt
    rw [postRingClock_of_ne hx]
    cases k with
    | zero =>
      rw [latNext_of_ne_zero hx, max_eq_left (hgood.1 x 0).le, max_eq_left hx0_pos.le]
      change _ = (renewalRestart streamNNReal r 0 (ω x) : ℝ)
      rw [renewalRestart_zero, renewalExcess_def, hcnt, zero_add]
      have hle_arr : r ≤ arrival streamNNReal 1 (ω x) := by
        rw [← NNReal.coe_le_coe, hr, arrival_streamNNReal_eq_streamPartialSum,
          streamPartialSum_succ, streamPartialSum_zero, zero_add,
          max_eq_left (hgood.1 x 0).le]
        exact hlt.le
      rw [NNReal.coe_sub hle_arr, hr, arrival_streamNNReal_eq_streamPartialSum,
        streamPartialSum_succ, streamPartialSum_zero, zero_add, max_eq_left (hgood.1 x 0).le]
    | succ k =>
      rw [latNext_of_ne_succ hx]
      change _ = (renewalRestart streamNNReal r (k + 1) (ω x) : ℝ)
      rw [renewalRestart_succ, hcnt, zero_add, coe_streamNNReal_eq (hgood.1 x (k + 1)).le]

/-- First ring `(ω x₀ 0, x₀)` of `latToUnif ω` under `GoodSiteClocks V ω` when
`firstSite V ω = x₀`. -/
theorem latToUnif_zero_of_firstSite {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) {x₀ : V} (hx₀ : firstSite V ω = x₀) :
    latToUnif ω 0 = (ω x₀ 0, x₀) := by
  rw [latToUnif_zero, hx₀, max_eq_left (((goodSiteClocks_iff ω).mp hω).1 x₀ 0).le]

/-- Shift relation between `latToUnif ω` and `latToUnif (postRingClock x₀ ω)` under
`GoodSiteClocks V ω` when `firstSite V ω = x₀`. -/
theorem latToUnif_succ_of_firstSite {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) {x₀ : V} (hx₀ : firstSite V ω = x₀) :
    (fun k ↦ latToUnif ω (k + 1)) = latToUnif (postRingClock x₀ ω) := by
  funext k; rw [latToUnif_succ, latNext_eq_postRingClock hω, hx₀]

/-- `GoodSiteClocks V` is preserved by `latNext`. -/
theorem goodSiteClocks_latNext {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) :
    GoodSiteClocks V (latNext ω) := by
  have hgood := (goodSiteClocks_iff ω).mp hω
  let x₀ := firstSite V ω
  have hpost := latNext_eq_postRingClock hω
  rw [goodSiteClocks_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x k
    by_cases hx : x = x₀
    · rw [hx, latNext_self]; exact hgood.1 x₀ (k + 1)
    · cases k with
      | zero =>
        rw [latNext_of_ne_zero hx, max_eq_left (hgood.1 x 0).le, max_eq_left (hgood.1 x₀ 0).le]
        have hmin := firstSite_min ω x
        rw [max_eq_left (hgood.1 x₀ 0).le, max_eq_left (hgood.1 x 0).le] at hmin
        have hne : ω x₀ 0 ≠ ω x 0 := by
          have h1 := hgood.2.2 x₀ x 0 0 (Ne.symm hx)
          rwa [streamArrival_one_zero_of_nonneg (hgood.1 x₀ 0).le,
            streamArrival_one_zero_of_nonneg (hgood.1 x 0).le] at h1
        exact sub_pos.mpr (lt_of_le_of_ne hmin hne)
      | succ k => rw [latNext_of_ne_succ hx]; exact hgood.1 x (k + 1)
  · intro x
    rw [hpost]
    by_cases hx : x = x₀
    · rw [hx]
      have hps : ∀ n : ℕ, (arrival streamNNReal n (postRingClock x₀ ω x₀) : ℝ) + ω x₀ 0 =
          (arrival streamNNReal (n + 1) (ω x₀) : ℝ) := fun n ↦ by
        rw [arrival_streamNNReal_eq_streamPartialSum, arrival_streamNNReal_eq_streamPartialSum]
        induction n with
        | zero => simp [streamPartialSum_succ, max_eq_left (hgood.1 x₀ 0).le]
        | succ n ih =>
          rw [streamPartialSum_succ n, postRingClock_self, add_right_comm, ih,
            streamPartialSum_succ (n + 1)]
      rw [tendsto_atTop]
      intro b
      filter_upwards [tendsto_atTop.mp (hgood.2.1 x₀) (b + Real.toNNReal (ω x₀ 0))] with n hn
      have hmono : arrival streamNNReal n (ω x₀) ≤ arrival streamNNReal (n + 1) (ω x₀) :=
        monotone_arrival streamNNReal (ω x₀) (Nat.le_succ n)
      have hcoe : ((b + Real.toNNReal (ω x₀ 0) : ℝ≥0) : ℝ) ≤
          (arrival streamNNReal (n + 1) (ω x₀) : ℝ) := by
        exact_mod_cast hn.trans hmono
      have hpsn := hps n
      rw [NNReal.coe_add, Real.coe_toNNReal _ (hgood.1 x₀ 0).le] at hcoe
      exact_mod_cast (by linarith :
        (b : ℝ) ≤ (arrival streamNNReal n (postRingClock x₀ ω x₀) : ℝ))
    · rw [postRingClock_of_ne hx]
      have harr_eq : ∀ n : ℕ,
          arrival streamNNReal n (shiftStream (Real.toNNReal (ω x₀ 0)) (ω x)) =
            arrival (renewalRestart streamNNReal (Real.toNNReal (ω x₀ 0))) n (ω x) :=
        fun n ↦ by simp only [arrival_def, streamNNReal_shiftStream]
      simpa only [harr_eq] using
        tendsto_arrival_renewalRestart (hgood.2.1 x) (Real.toNNReal (ω x₀ 0))
  · intro x y n₁ n₂ hxy heq
    rw [hpost] at heq
    change streamArrival 1 n₁ (postRingClock x₀ ω x) =
      streamArrival 1 n₂ (postRingClock x₀ ω y) at heq
    have hpos_x : 0 ≤ streamArrival 1 n₁ (postRingClock x₀ ω x) := by
      rw [streamArrival_one_eq]; exact streamPartialSum_nonneg _ _
    have hx₀_nonneg : 0 ≤ ω x₀ 0 := (hgood.1 x₀ 0).le
    by_cases hx : x = x₀
    · have hy : y ≠ x₀ := hx ▸ hxy.symm
      have h1 := streamArrival_postRingClock_self hx₀_nonneg n₁
      rw [hx] at heq hpos_x
      obtain ⟨m, hm⟩ := (mem_range_streamArrival_postRingClock_ne_iff hy hω hpos_x).mp
        ⟨n₂, heq.symm⟩
      exact hgood.2.2 y x₀ m (n₁ + 1) hy (hm.trans h1)
    · by_cases hy : y = x₀
      · have h1 := streamArrival_postRingClock_self hx₀_nonneg n₂
        rw [hy] at heq
        rw [← heq] at h1
        obtain ⟨m, hm⟩ := (mem_range_streamArrival_postRingClock_ne_iff hx hω hpos_x).mp ⟨n₁, rfl⟩
        exact hgood.2.2 x x₀ m (n₂ + 1) hx (hm.trans h1)
      · obtain ⟨m₁, hm₁⟩ := (mem_range_streamArrival_postRingClock_ne_iff hx hω hpos_x).mp ⟨n₁, rfl⟩
        obtain ⟨m₂, hm₂⟩ := (mem_range_streamArrival_postRingClock_ne_iff hy hω hpos_x).mp
          ⟨n₂, heq.symm⟩
        exact hgood.2.2 x y m₁ m₂ hxy (hm₁.trans hm₂.symm)

private theorem goodSiteClocks_latNext_iterate {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) (n : ℕ) :
    GoodSiteClocks V (latNext^[n] ω) := by
  induction n with
  | zero => exact hω
  | succ n ih => rw [Function.iterate_succ_apply']; exact goodSiteClocks_latNext ih

private theorem latToUnif_fst_pos {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) (n : ℕ) : 0 < (latToUnif ω n).1 := by
  rw [latToUnif_def, latStep_fst]
  exact lt_max_of_lt_left (((goodSiteClocks_iff _).mp (goodSiteClocks_latNext_iterate hω n)).1 _ 0)

private theorem coe_unifWaitNN_latToUnif {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) (n : ℕ) :
    (unifWaitNN n (latToUnif ω) : ℝ) = (latToUnif ω n).1 := by
  rw [unifWaitNN_apply]; exact Real.coe_toNNReal _ (latToUnif_fst_pos hω n).le

private theorem range_streamArrival_latStep_inv {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) (τ : ℝ) (x : V) :
    (∃ m : ℕ, streamArrival 1 m (ω x) = τ) ↔
      (τ = ω (firstSite V ω) 0 ∧ x = firstSite V ω) ∨
      (∃ n : ℕ, streamArrival 1 n (latNext ω x) = τ - ω (firstSite V ω) 0) := by
  let x₀ := firstSite V ω
  let t₁ := ω x₀ 0
  have hgood := (goodSiteClocks_iff ω).mp hω
  have ht₁_pos : 0 < t₁ := hgood.1 x₀ 0
  have hnext := latNext_eq_postRingClock hω
  constructor
  · rintro ⟨m, rfl⟩
    by_cases hx : x = x₀
    · rw [hx]
      cases m with
      | zero => exact Or.inl ⟨streamArrival_one_zero_of_nonneg ht₁_pos.le, rfl⟩
      | succ n =>
        refine Or.inr ⟨n, ?_⟩
        rw [hnext]; linarith [streamArrival_postRingClock_self ht₁_pos.le n]
    · right
      have hmin : t₁ ≤ ω x 0 := by
        have := firstSite_min ω x
        rwa [max_eq_left ht₁_pos.le, max_eq_left (hgood.1 x 0).le] at this
      have hτ : 0 ≤ streamArrival 1 m (ω x) - t₁ :=
        sub_nonneg.mpr (hmin.trans (le_streamArrival_one_of_nonneg (hgood.1 x 0).le m))
      rw [hnext]
      refine (mem_range_streamArrival_postRingClock_ne_iff hx hω hτ).mpr ⟨m, ?_⟩
      dsimp [t₁, x₀]; ring
  · rintro (⟨rfl, rfl⟩ | ⟨n, hn⟩)
    · exact ⟨0, streamArrival_one_zero_of_nonneg ht₁_pos.le⟩
    · have hpos_n : 0 < streamArrival 1 n (latNext ω x) := by
        have hgn := ((goodSiteClocks_iff _).mp (goodSiteClocks_latNext hω)).1 x
        exact (hgn 0).trans_le (le_streamArrival_one_of_nonneg (hgn 0).le n)
      have hτ : 0 ≤ τ - t₁ := (hpos_n.trans_eq hn).le
      by_cases hx : x = x₀
      · rw [hx] at hn ⊢
        refine ⟨n + 1, ?_⟩
        rw [hnext] at hn; linarith [streamArrival_postRingClock_self ht₁_pos.le n]
      · rw [hnext] at hn
        obtain ⟨m, hm⟩ := (mem_range_streamArrival_postRingClock_ne_iff hx hω hτ).mp ⟨n, hn⟩
        exact ⟨m, by linarith⟩

private theorem range_streamArrival_latToUnif_inv {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) (N : ℕ) (τ : ℝ) (x : V) :
    (∃ m : ℕ, streamArrival 1 m (ω x) = τ) ↔
      (∃ j < N, ((arrival unifWaitNN (j + 1) (latToUnif ω) : ℝ), (latToUnif ω j).2) = (τ, x)) ∨
      (∃ m : ℕ, streamArrival 1 m (latNext^[N] ω x) =
        τ - (arrival unifWaitNN N (latToUnif ω) : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih]
    have hωN := goodSiteClocks_latNext_iterate hω N
    have hgoodN := (goodSiteClocks_iff (latNext^[N] ω)).mp hωN
    have h0_val : (latNext^[N] ω) (firstSite V (latNext^[N] ω)) 0 =
        (unifWaitNN N (latToUnif ω) : ℝ) := by
      have h := coe_unifWaitNN_latToUnif hω N
      rw [latToUnif_def, latStep_fst, max_eq_left (hgoodN.1 _ 0).le] at h
      exact h.symm
    have hsite : firstSite V (latNext^[N] ω) = (latToUnif ω N).2 := by
      rw [latToUnif_def, latStep_fst]
    have harr_succ : (arrival unifWaitNN (N + 1) (latToUnif ω) : ℝ) =
        (arrival unifWaitNN N (latToUnif ω) : ℝ) + (unifWaitNN N (latToUnif ω) : ℝ) := by
      rw [arrival_succ, NNReal.coe_add]
    rw [range_streamArrival_latStep_inv hωN (τ - (arrival unifWaitNN N (latToUnif ω) : ℝ)) x,
      Function.iterate_succ_apply']
    constructor
    · rintro (⟨j, hj, hj_eq⟩ | ⟨heq_t, heq_x⟩ | ⟨m, hm⟩)
      · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hj_eq⟩
      · refine Or.inl ⟨N, Nat.lt_succ_self N, Prod.ext ?_ (hsite.symm.trans heq_x.symm)⟩
        rw [harr_succ, ← h0_val]; linarith
      · exact Or.inr ⟨m, by rw [hm, harr_succ, ← h0_val]; ring⟩
    · rintro (⟨j, hj, hj_eq⟩ | ⟨m, hm⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inl ⟨j, hlt, hj_eq⟩
        · refine Or.inr (Or.inl ⟨?_, (congrArg Prod.snd hj_eq).symm.trans hsite.symm⟩)
          have h1 := congrArg Prod.fst hj_eq; dsimp only at h1
          rw [harr_succ, ← h0_val] at h1; linarith
      · exact Or.inr (Or.inr ⟨m, by rw [hm, harr_succ, ← h0_val]; ring⟩)

private theorem strictMono_arrival_latToUnif {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) :
    StrictMono fun j ↦ arrival unifWaitNN (j + 1) (latToUnif ω) :=
  strictMono_arrival_succ (T := unifWaitNN) (ω := latToUnif ω) fun n ↦ by
    rw [← NNReal.coe_pos, coe_unifWaitNN_latToUnif hω]; exact latToUnif_fst_pos hω (n + 1)

/-- Under `GoodSiteClocks V ω`, the merged arrival times of `latToUnif ω` tend to `∞`. -/
theorem tendsto_arrival_latToUnif {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) :
    Tendsto (fun n ↦ arrival unifWaitNN n (latToUnif ω)) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro t
  let N : ℕ := ∑ x : V, renewalCountNat streamNNReal t (ω x)
  have hgt : t < arrival unifWaitNN (N + 1) (latToUnif ω) := by
    by_contra hle
    have hle' : arrival unifWaitNN (N + 1) (latToUnif ω) ≤ t := not_lt.mp hle
    let f : ℕ → ℝ × V := fun j ↦
      ((arrival unifWaitNN (j + 1) (latToUnif ω) : ℝ), (latToUnif ω j).2)
    have hsub : (Finset.range (N + 1)).image f ⊆ boxRingSet t ω := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      have hj_le : arrival unifWaitNN (j + 1) (latToUnif ω) ≤ t :=
        (monotone_arrival unifWaitNN (latToUnif ω) hj).trans hle'
      obtain ⟨m, hm⟩ := (range_streamArrival_latToUnif_inv hω (N + 1) _ _).mpr
        (Or.inl ⟨j, hj, rfl⟩)
      refine (mem_boxRingSet_iff t ω _ _).mpr ⟨m, ?_, hm⟩
      refine Nat.lt_of_succ_le ((le_renewalCountNat_iff (((goodSiteClocks_iff ω).mp hω).2.1 _)).mpr
        ?_)
      have hm' : (arrival streamNNReal (m + 1) (ω (latToUnif ω j).2) : ℝ) ≤ (t : ℝ) := by
        rw [arrival_streamNNReal_eq_streamPartialSum, ← streamArrival_one_eq, hm]
        exact_mod_cast hj_le
      exact_mod_cast hm'
    have hinj : Set.InjOn f (Finset.range (N + 1)) := fun j₁ _ j₂ _ heq ↦ by
      have hfst := congrArg Prod.fst heq
      dsimp only [f] at hfst
      exact (strictMono_arrival_latToUnif hω).injective (by exact_mod_cast hfst)
    have hcard_img : ((Finset.range (N + 1)).image f).card = N + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hcard_box : (boxRingSet t ω).card ≤ N := by
      rw [boxRingSet_def]
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
        Finset.card_image_le.trans (Finset.card_range _).le)
    have hcard_le := Finset.card_le_card hsub
    omega
  exact ⟨N + 1, fun n hn ↦ hgt.le.trans (monotone_arrival unifWaitNN (latToUnif ω) hn)⟩

private theorem eq_of_pairwise_lt_of_mem_iff {β : Type*} {l₁ l₂ : List (ℝ × β)}
    (hp₁ : (l₁.map Prod.fst).Pairwise (· < ·)) (hp₂ : (l₂.map Prod.fst).Pairwise (· < ·))
    (hmem : ∀ r : ℝ × β, r ∈ l₁ ↔ r ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact False.elim ((hmem b).mpr List.mem_cons_self |> List.not_mem_nil)
  | cons a as ih =>
    cases l₂ with
    | nil => exact False.elim ((hmem a).mp List.mem_cons_self |> List.not_mem_nil)
    | cons b bs =>
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb_as
          · rfl
          · have hba : b.1 < a.1 :=
              (List.pairwise_cons.mp hp₂).1 a.1 (List.mem_map.mpr ⟨a, ha_bs, rfl⟩)
            have hab' : a.1 < b.1 :=
              (List.pairwise_cons.mp hp₁).1 b.1 (List.mem_map.mpr ⟨b, hb_as, rfl⟩)
            exact False.elim (hba.trans hab' |>.false)
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2 fun r ↦ ?_
      by_cases hra : r = a
      · subst hra
        exact iff_of_false
          (fun h ↦ (List.pairwise_cons.mp hp₁).1 r.1 (List.mem_map.mpr ⟨r, h, rfl⟩) |>.false)
          (fun h ↦ (List.pairwise_cons.mp hp₂).1 r.1 (List.mem_map.mpr ⟨r, h, rfl⟩) |>.false)
      · simpa [hra] using hmem r

/-- Under `GoodSiteClocks V ω`, the uniform-process rings `unifRings t (latToUnif ω)` agree
identically with the chronological site-clock ring list `boxClockRings t ω`. -/
theorem unifRings_latToUnif_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (t : ℝ≥0) {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) :
    unifRings t (latToUnif ω) = boxClockRings t ω := by
  have ht := tendsto_arrival_latToUnif hω
  have hstrict := strictMono_arrival_latToUnif hω
  have hp_unif : ((unifRings t (latToUnif ω)).map Prod.fst).Pairwise (· < ·) := by
    rw [unifRings_def, List.map_ofFn, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn, List.getElem_ofFn, Function.comp_apply] at hi hj ⊢
    exact_mod_cast hstrict hij
  refine eq_of_pairwise_lt_of_mem_iff hp_unif (validRingTimes_boxClockRings t hω).2 ?_
  rintro ⟨τ, x⟩
  rw [unifRings_def, List.mem_ofFn, mem_boxClockRings_iff t hω]
  constructor
  · rintro ⟨i, heq⟩
    have hi_lt : i.1 < renewalCountNat unifWaitNN t (latToUnif ω) := by
      simpa [unifCount_def] using i.2
    have hi_le : arrival unifWaitNN (i.1 + 1) (latToUnif ω) ≤ t :=
      (le_renewalCountNat_iff ht).mp (Nat.succ_le_of_lt hi_lt)
    have h0_pos : 0 < arrival unifWaitNN (i.1 + 1) (latToUnif ω) := by
      have hpos0 : 0 < unifWaitNN 0 (latToUnif ω) := by
        rw [← NNReal.coe_pos, coe_unifWaitNN_latToUnif hω]; exact latToUnif_fst_pos hω 0
      have hle0 := monotone_arrival unifWaitNN (latToUnif ω) (Nat.succ_le_succ (Nat.zero_le i.1))
      change arrival unifWaitNN (0 + 1) (latToUnif ω) ≤ _ at hle0
      rw [arrival_succ, arrival_zero, zero_add] at hle0
      exact hpos0.trans_le hle0
    have hτ : τ = (arrival unifWaitNN (i.1 + 1) (latToUnif ω) : ℝ) :=
      (congrArg Prod.fst heq).symm
    have hx : x = (latToUnif ω i.1).2 := (congrArg Prod.snd heq).symm
    refine ⟨⟨by rw [hτ]; exact_mod_cast h0_pos, by rw [hτ]; exact_mod_cast hi_le⟩,
      (range_streamArrival_latToUnif_inv hω (i.1 + 1) τ x).mpr
        (Or.inl ⟨i.1, Nat.lt_succ_self i.1, Prod.ext hτ.symm hx.symm⟩)⟩
  · rintro ⟨⟨_, hτt⟩, m, hm⟩
    let N := unifCount t (latToUnif ω)
    rcases (range_streamArrival_latToUnif_inv hω N τ x).mp ⟨m, hm⟩ with ⟨j, hj, hj_eq⟩ | ⟨m', hm'⟩
    · exact ⟨⟨j, hj⟩, hj_eq⟩
    · exfalso
      have hωN := goodSiteClocks_latNext_iterate hω N
      have hgoodN := (goodSiteClocks_iff (latNext^[N] ω)).mp hωN
      have h0_eq : (unifWaitNN N (latToUnif ω) : ℝ) =
          (latNext^[N] ω) (firstSite V (latNext^[N] ω)) 0 := by
        have h := coe_unifWaitNN_latToUnif hω N
        rw [latToUnif_def, latStep_fst] at h
        dsimp only at h
        rw [max_eq_left (hgoodN.1 _ 0).le] at h
        exact h
      have hle1 : (latNext^[N] ω) (firstSite V (latNext^[N] ω)) 0 ≤ (latNext^[N] ω) x 0 := by
        have h := firstSite_min (latNext^[N] ω) x
        rwa [max_eq_left (hgoodN.1 _ 0).le, max_eq_left (hgoodN.1 x 0).le] at h
      have hle2 := le_streamArrival_one_of_nonneg (hgoodN.1 x 0).le m'
      have hlt_t : (t : ℝ) < (arrival unifWaitNN (N + 1) (latToUnif ω) : ℝ) := by
        have hlt := lt_arrival_renewalCountNat_succ ht t
        rw [← unifCount_def] at hlt
        exact_mod_cast hlt
      rw [arrival_succ, NNReal.coe_add] at hlt_t
      linarith

/-- Under `GoodSiteClocks V ω`, the uniform-process mark list `unifMarkList t (latToUnif ω)`
equals `boxMarkList t ω`. -/
theorem unifMarkList_latToUnif_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (t : ℝ≥0) {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) :
    unifMarkList t (latToUnif ω) = boxMarkList t ω := by
  rw [← unifRings_map_snd, unifRings_latToUnif_eq t hω, boxMarkList_def]

/-- Almost surely under `siteClockMeasure V`, `unifRings t (latToUnif ω) = boxClockRings t ω`. -/
theorem ae_unifRings_latToUnif_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (t : ℝ≥0) :
    ∀ᵐ ω ∂(siteClockMeasure V), unifRings t (latToUnif ω) = boxClockRings t ω := by
  filter_upwards [ae_goodSiteClocks] with ω hω
  exact unifRings_latToUnif_eq t hω

/-- Almost surely under `siteClockMeasure V`, `unifMarkList t (latToUnif ω) = boxMarkList t ω`. -/
theorem ae_unifMarkList_latToUnif_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (t : ℝ≥0) :
    ∀ᵐ ω ∂(siteClockMeasure V), unifMarkList t (latToUnif ω) = boxMarkList t ω := by
  filter_upwards [ae_goodSiteClocks] with ω hω
  exact unifMarkList_latToUnif_eq t hω

end RingCoincidence

end Papers.arxiv_2609_24056
