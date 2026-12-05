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

public import Papers.arxiv_2609_24056.LPPPaths
public import Papers.arxiv_2609_24056.PathBounds
public import Papers.arxiv_2609_24056.RingCoincidence

import Mathlib.Probability.Independence.Integration

/-!
# Finite-Box Continuous-Time Ballistic Deposition, Penrose Duality, and Delayed Seed Identity

This module constructs the continuous-time finite-box ballistic deposition and next-arrival
processes on `SiteClockSample ↥Λ` and `UnifSample ↥Λ`, connects them to continuous-time LPP paths
(`eq:LPP_characterization`) and autonomous dynamics (`prop:next_arrival_markov`), and proves
finite-box Penrose duality (`eq:duality_penrose`, `eq:duality_reexpressed`) as well as the full
process-level delayed seed identity (`lemma:delayed_seed_identity`):

* `bdBoxState`, `bdBoxHeightAt`, `naBoxState`, `naBoxHeight`, `naBoxRadius`, `naBoxSupport`:
  finite-box continuous-time ballistic deposition and next-arrival observables on site clocks.
* `bdUnifState`, `bdUnifHeightAt`, `naUnifSupport`: uniform-clock ballistic deposition and support
  observables matching `PathBounds`.
* `identDistrib_naBoxHeight_naUnifHeight`, `identDistrib_naBoxRadius_naUnifRadius`,
  `identDistrib_bdBoxHeightAt_bdUnifHeightAt`: exact law transfer between `siteClockMeasure ↥Λ`
  and `unifClockMeasure ↥Λ`.
* `nextArrivalSurface_bdBoxState`, `naBoxState_seed_eq_sSup_latticePath`: continuous-time
  `prop:next_arrival_markov` and `eq:LPP_characterization`.
* `identDistrib_bdBoxHeightAt_naBoxHeight`, `delayedHeight`,
  `identDistrib_naBoxHeight_delayed`, `identDistrib_bdBoxHeightAt_delayed`: finite-box
  `eq:duality_reexpressed`, `lemma:delayed_seed_identity`, and `eq:duality_penrose`.

## Main declarations

* `Papers.«arxiv-2609.24056».bdBoxState`, `Papers.«arxiv-2609.24056».bdBoxHeightAt`,
  `Papers.«arxiv-2609.24056».naBoxState`, `Papers.«arxiv-2609.24056».naBoxHeight`,
  `Papers.«arxiv-2609.24056».naBoxRadius`, `Papers.«arxiv-2609.24056».naBoxSupport`
* `Papers.«arxiv-2609.24056».bdUnifState`, `Papers.«arxiv-2609.24056».bdUnifHeightAt`,
  `Papers.«arxiv-2609.24056».naUnifSupport`
* `Papers.«arxiv-2609.24056».nextArrivalSurface_bdBoxState`,
  `Papers.«arxiv-2609.24056».naBoxState_seed_eq_sSup_latticePath`
* `Papers.«arxiv-2609.24056».identDistrib_bdBoxHeightAt_naBoxHeight`,
  `Papers.«arxiv-2609.24056».delayedHeight`,
  `Papers.«arxiv-2609.24056».identDistrib_naBoxHeight_delayed`,
  `Papers.«arxiv-2609.24056».identDistrib_bdBoxHeightAt_delayed`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- `eq:duality_penrose` (L85–92), `eq:duality_reexpressed` (L104–107),
  `prop:next_arrival_markov` (L135–155), `lemma:delayed_seed_identity` (L159–182),
  `eq:LPP_characterization` (L205–211).
-/

public section

open SimpleGraph Combinatorics.Grid Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_24056

/-! ### Finite-box continuous-time observables and monotonicity -/

section BoxProcesses

/-- Finite-box ballistic deposition state at time `t` on `SiteClockSample ↥Λ` started from
`ξ₀`. -/
noncomputable def bdBoxState {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) : ↥Λ → WithBot ℕ :=
  applyBDUpdates (subBoxAdj Λ) (boxMarkList t ω) ξ₀

/-- Definitional expansion of `bdBoxState`. -/
theorem bdBoxState_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    bdBoxState Λ ξ₀ t ω = applyBDUpdates (subBoxAdj Λ) (boxMarkList t ω) ξ₀ := by rfl

/-- Pointwise evaluation of `bdBoxState`. -/
@[simp]
theorem bdBoxState_apply {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) (x : ↥Λ) :
    bdBoxState Λ ξ₀ t ω x = applyBDUpdates (subBoxAdj Λ) (boxMarkList t ω) ξ₀ x := by rfl

/-- Natural-number height of `bdBoxState Λ ξ₀ t ω` at a site `x : ↥Λ` (returning `0` at `⊥`). -/
noncomputable def bdBoxHeightAt {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) (x : ↥Λ) : ℕ :=
  (bdBoxState Λ ξ₀ t ω x).unbotD 0

/-- Definitional expansion of `bdBoxHeightAt`. -/
theorem bdBoxHeightAt_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) (x : ↥Λ) :
    bdBoxHeightAt Λ ξ₀ t ω x = (bdBoxState Λ ξ₀ t ω x).unbotD 0 := by rfl

/-- Finite-box autonomous next-arrival state at time `t` on `SiteClockSample ↥Λ` started from
`η₀`. -/
noncomputable def naBoxState {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) : ↥Λ → WithBot ℕ :=
  applyUpdates (subBoxAdj Λ) (boxMarkList t ω) η₀

/-- Definitional expansion of `naBoxState`. -/
theorem naBoxState_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    naBoxState Λ η₀ t ω = applyUpdates (subBoxAdj Λ) (boxMarkList t ω) η₀ := by rfl

/-- Pointwise evaluation of `naBoxState`. -/
@[simp]
theorem naBoxState_apply {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) (x : ↥Λ) :
    naBoxState Λ η₀ t ω x = applyUpdates (subBoxAdj Λ) (boxMarkList t ω) η₀ x := by rfl

/-- Maximum height observable `H_t` of `naBoxState` on `↥Λ`. -/
noncomputable def naBoxHeight {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) : ℕ :=
  boxHeightSup Finset.univ (naBoxState Λ η₀ t ω)

/-- Definitional expansion of `naBoxHeight`. -/
theorem naBoxHeight_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    naBoxHeight Λ η₀ t ω = boxHeightSup Finset.univ (naBoxState Λ η₀ t ω) := by rfl

/-- Active support finset `S_t` of `naBoxState` on `↥Λ`. -/
noncomputable def naBoxSupport {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) : Finset ↥Λ :=
  supportFinset Finset.univ (naBoxState Λ η₀ t ω)

/-- Definitional expansion of `naBoxSupport`. -/
theorem naBoxSupport_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    naBoxSupport Λ η₀ t ω = supportFinset Finset.univ (naBoxState Λ η₀ t ω) := by rfl

/-- `ℓ^1` support radius observable `R_t` of `naBoxState` on `Λ`. -/
noncomputable def naBoxRadius {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) : ℕ :=
  supportRadius Λ (extendSubProfile Λ (naBoxState Λ η₀ t ω))

/-- Definitional expansion of `naBoxRadius`. -/
theorem naBoxRadius_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    naBoxRadius Λ η₀ t ω = supportRadius Λ (extendSubProfile Λ (naBoxState Λ η₀ t ω)) := by rfl

/-- Finite-box ballistic deposition state at time `t` on `UnifSample ↥Λ` started from `ξ₀`. -/
noncomputable def bdUnifState {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) : ↥Λ → WithBot ℕ :=
  applyBDUpdates (subBoxAdj Λ) (unifMarkList t u) ξ₀

/-- Definitional expansion of `bdUnifState`. -/
theorem bdUnifState_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) :
    bdUnifState Λ ξ₀ t u = applyBDUpdates (subBoxAdj Λ) (unifMarkList t u) ξ₀ := by rfl

/-- Pointwise evaluation of `bdUnifState`. -/
@[simp]
theorem bdUnifState_apply {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) (x : ↥Λ) :
    bdUnifState Λ ξ₀ t u x = applyBDUpdates (subBoxAdj Λ) (unifMarkList t u) ξ₀ x := by rfl

/-- Natural-number height of `bdUnifState Λ ξ₀ t u` at site `x : ↥Λ`. -/
noncomputable def bdUnifHeightAt {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) (x : ↥Λ) : ℕ :=
  (bdUnifState Λ ξ₀ t u x).unbotD 0

/-- Definitional expansion of `bdUnifHeightAt`. -/
theorem bdUnifHeightAt_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (ξ₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) (x : ↥Λ) :
    bdUnifHeightAt Λ ξ₀ t u x = (bdUnifState Λ ξ₀ t u x).unbotD 0 := by rfl

/-- Active support finset `S_t` of `naUnifState` on `↥Λ`. -/
noncomputable def naUnifSupport {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) : Finset ↥Λ :=
  supportFinset Finset.univ (naUnifState Λ η₀ t u)

/-- Definitional expansion of `naUnifSupport`. -/
theorem naUnifSupport_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) :
    naUnifSupport Λ η₀ t u = supportFinset Finset.univ (naUnifState Λ η₀ t u) := by rfl

/-- Monotonicity of `bdBoxState` in the initial configuration `ξ₀`. -/
theorem bdBoxState_mono {d : ℕ} (Λ : Finset (Fin d → ℤ)) {ξ₁ ξ₂ : ↥Λ → WithBot ℕ}
    (h : ξ₁ ≤ ξ₂) (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    bdBoxState Λ ξ₁ t ω ≤ bdBoxState Λ ξ₂ t ω :=
  applyBDUpdates_mono (subBoxAdj Λ) (boxMarkList t ω) h

/-- Monotonicity of `naBoxState` in the initial configuration `η₀`. -/
theorem naBoxState_mono {d : ℕ} (Λ : Finset (Fin d → ℤ)) {η₁ η₂ : ↥Λ → WithBot ℕ}
    (h : η₁ ≤ η₂) (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    naBoxState Λ η₁ t ω ≤ naBoxState Λ η₂ t ω :=
  applyUpdates_mono (subBoxAdj Λ) (boxMarkList t ω) h

/-- Monotonicity of `naBoxHeight` in the initial configuration `η₀`. -/
theorem naBoxHeight_mono {d : ℕ} (Λ : Finset (Fin d → ℤ)) {η₁ η₂ : ↥Λ → WithBot ℕ}
    (h : η₁ ≤ η₂) (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    naBoxHeight Λ η₁ t ω ≤ naBoxHeight Λ η₂ t ω :=
  boxHeightSup_mono Finset.Subset.rfl (naBoxState_mono Λ h t ω)

/-- Monotonicity of `naBoxRadius` in the initial configuration `η₀`. -/
theorem naBoxRadius_mono {d : ℕ} (Λ : Finset (Fin d → ℤ)) {η₁ η₂ : ↥Λ → WithBot ℕ}
    (h : η₁ ≤ η₂) (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    naBoxRadius Λ η₁ t ω ≤ naBoxRadius Λ η₂ t ω :=
  supportRadius_mono Finset.Subset.rfl (extendSubProfile_mono Λ (naBoxState_mono Λ h t ω))

/-- `unifMarkList t₁ u` is a prefix of `unifMarkList t₂ u` whenever `t₁ ≤ t₂`. -/
theorem unifMarkList_prefix_of_le {V : Type*} {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) (u : UnifSample V) :
    unifMarkList t₁ u <+: unifMarkList t₂ u := by
  have hcnt : unifCount t₁ u ≤ unifCount t₂ u := by
    rw [unifCount_def, unifCount_def]
    exact monotone_renewalCountNat unifWaitNN u h
  refine ⟨List.ofFn fun i : Fin (unifCount t₂ u - unifCount t₁ u) ↦ (u (unifCount t₁ u + i.1)).2,
    List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_⟩
  · simp only [length_unifMarkList, List.length_append, List.length_ofFn]; omega
  · by_cases hi : i < unifCount t₁ u
    · have hi' : i < (unifMarkList t₁ u).length := by simpa [length_unifMarkList] using hi
      rw [List.getElem_append_left hi', getElem_unifMarkList t₁ u i hi',
        getElem_unifMarkList t₂ u i hi2]
    · have hi' : (unifMarkList t₁ u).length ≤ i := by
        simpa [length_unifMarkList] using not_lt.mp hi
      rw [List.getElem_append_right hi', List.getElem_ofFn, getElem_unifMarkList t₂ u i hi2]
      congr 2
      dsimp only
      rw [length_unifMarkList]
      omega

/-- Monotonicity of `naUnifState` in time `t`. -/
theorem naUnifState_mono_time {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) (u : UnifSample ↥Λ) :
    naUnifState Λ η₀ t₁ u ≤ naUnifState Λ η₀ t₂ u := by
  obtain ⟨ys, hys⟩ := unifMarkList_prefix_of_le h u
  rw [naUnifState_def, naUnifState_def, ← hys]
  exact applyUpdates_prefix_le (Nat.zero_le 1) (subBoxAdj Λ) _ ys η₀

/-- Monotonicity of `naUnifHeight` in time `t`. -/
theorem naUnifHeight_mono_time {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) (u : UnifSample ↥Λ) :
    naUnifHeight Λ η₀ t₁ u ≤ naUnifHeight Λ η₀ t₂ u := by
  rw [naUnifHeight_def, naUnifHeight_def]
  exact boxHeightSup_mono Finset.Subset.rfl (naUnifState_mono_time Λ η₀ h u)

/-- Monotonicity of `naUnifRadius` in time `t`. -/
theorem naUnifRadius_mono_time {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) (u : UnifSample ↥Λ) :
    naUnifRadius Λ η₀ t₁ u ≤ naUnifRadius Λ η₀ t₂ u := by
  rw [naUnifRadius_def, naUnifRadius_def]
  exact supportRadius_mono Finset.Subset.rfl
    (extendSubProfile_mono Λ (naUnifState_mono_time Λ η₀ h u))

/-- Monotonicity of `naUnifSupport` in time `t`. -/
theorem naUnifSupport_mono_time {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) (u : UnifSample ↥Λ) :
    naUnifSupport Λ η₀ t₁ u ⊆ naUnifSupport Λ η₀ t₂ u :=
  supportFinset_mono Finset.univ (naUnifState_mono_time Λ η₀ h u)

/-- Monotonicity of `naBoxState` in time `t` under `GoodSiteClocks ↥Λ ω`. -/
theorem naBoxState_mono_time {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (η₀ : ↥Λ → WithBot ℕ)
    {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) {ω : SiteClockSample ↥Λ} (hω : GoodSiteClocks ↥Λ ω) :
    naBoxState Λ η₀ t₁ ω ≤ naBoxState Λ η₀ t₂ ω := by
  rw [naBoxState_def, naBoxState_def, ← unifMarkList_latToUnif_eq t₁ hω,
    ← unifMarkList_latToUnif_eq t₂ hω, ← naUnifState_def, ← naUnifState_def]
  exact naUnifState_mono_time Λ η₀ h (latToUnif ω)

/-- Monotonicity of `naBoxHeight` in time `t` under `GoodSiteClocks ↥Λ ω`. -/
theorem naBoxHeight_mono_time {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (η₀ : ↥Λ → WithBot ℕ)
    {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) {ω : SiteClockSample ↥Λ} (hω : GoodSiteClocks ↥Λ ω) :
    naBoxHeight Λ η₀ t₁ ω ≤ naBoxHeight Λ η₀ t₂ ω :=
  boxHeightSup_mono Finset.Subset.rfl (naBoxState_mono_time Λ η₀ h hω)

/-- Monotonicity of `naBoxRadius` in time `t` under `GoodSiteClocks ↥Λ ω`. -/
theorem naBoxRadius_mono_time {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (η₀ : ↥Λ → WithBot ℕ)
    {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) {ω : SiteClockSample ↥Λ} (hω : GoodSiteClocks ↥Λ ω) :
    naBoxRadius Λ η₀ t₁ ω ≤ naBoxRadius Λ η₀ t₂ ω :=
  supportRadius_mono Finset.Subset.rfl (extendSubProfile_mono Λ (naBoxState_mono_time Λ η₀ h hω))

end BoxProcesses

/-! ### Measurability, `RingCoincidence` bridge, and law transfers -/

section LawTransfer

/-- Every preimage `{u | bdUnifState Λ ξ₀ t u ∈ S}` is measurable in `UnifSample ↥Λ`. -/
theorem measurableSet_bdUnifState {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (ξ₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) (S : Set (↥Λ → WithBot ℕ)) :
    MeasurableSet {u : UnifSample ↥Λ | bdUnifState Λ ξ₀ t u ∈ S} := by
  have heq : {u : UnifSample ↥Λ | bdUnifState Λ ξ₀ t u ∈ S} =
      {u : UnifSample ↥Λ | unifMarkList t u ∈
        {xs : List ↥Λ | applyBDUpdates (subBoxAdj Λ) xs ξ₀ ∈ S}} := by
    ext u; simp [bdUnifState_def]
  rw [heq]
  exact measurableSet_comp_unifMarkList t _

/-- Measurability of `bdUnifHeightAt Λ ξ₀ t · x₀`. -/
theorem measurable_bdUnifHeightAt {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (ξ₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) (x₀ : ↥Λ) :
    Measurable fun u : UnifSample ↥Λ ↦ bdUnifHeightAt Λ ξ₀ t u x₀ := by
  intro S _
  have heq : (fun u : UnifSample ↥Λ ↦ bdUnifHeightAt Λ ξ₀ t u x₀) ⁻¹' S =
      {u : UnifSample ↥Λ | unifMarkList t u ∈
        {xs : List ↥Λ | (applyBDUpdates (subBoxAdj Λ) xs ξ₀ x₀).unbotD 0 ∈ S}} := by
    ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, bdUnifHeightAt_def, bdUnifState_def]
  rw [heq]
  exact measurableSet_comp_unifMarkList t _

/-- Joint measurability of `(t, u) ↦ unifMarkList t u ∈ S` on `ℝ≥0 × UnifSample V`. -/
theorem measurableSet_prod_unifMarkList {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (S : Set (List V)) :
    MeasurableSet {p : ℝ≥0 × UnifSample V | unifMarkList p.1 p.2 ∈ S} := by
  have heq : {p : ℝ≥0 × UnifSample V | unifMarkList p.1 p.2 ∈ S} =
      ⋃ m : ℕ, {p : ℝ≥0 × UnifSample V | unifCount p.1 p.2 = m} ∩
        {p : ℝ≥0 × UnifSample V | List.ofFn (fun i : Fin m ↦ (p.2 i.1).2) ∈ S} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hp; refine ⟨unifCount p.1 p.2, rfl, ?_⟩; rw [unifMarkList_def] at hp; exact hp
    · rintro ⟨m, rfl, hp⟩; rw [unifMarkList_def]; exact hp
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hcnt : Measurable fun p : ℝ≥0 × UnifSample V ↦ unifCount p.1 p.2 := by
    simpa only [unifCount_def] using measurable_renewalCountNat_prod measurable_unifWaitNN
  refine (hcnt (measurableSet_singleton m)).inter ?_
  have hm' : Measurable fun (p : ℝ≥0 × UnifSample V) (i : Fin m) ↦ (p.2 i.1).2 :=
    measurable_pi_iff.mpr fun i ↦
      measurable_snd.comp ((measurable_pi_apply i.1).comp measurable_snd)
  change MeasurableSet ((fun (p : ℝ≥0 × UnifSample V) (i : Fin m) ↦ (p.2 i.1).2) ⁻¹'
    {v : Fin m → V | List.ofFn v ∈ S})
  exact hm' (Set.Finite.measurableSet (Set.toFinite _))

/-- Joint measurability of `(t, u) ↦ naUnifHeight Λ η₀ t u` on `ℝ≥0 × UnifSample ↥Λ`. -/
theorem measurable_prod_naUnifHeight {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ) :
    Measurable fun p : ℝ≥0 × UnifSample ↥Λ ↦ naUnifHeight Λ η₀ p.1 p.2 := by
  intro S _
  have heq : (fun p : ℝ≥0 × UnifSample ↥Λ ↦ naUnifHeight Λ η₀ p.1 p.2) ⁻¹' S =
      {p : ℝ≥0 × UnifSample ↥Λ | unifMarkList p.1 p.2 ∈
        {xs : List ↥Λ | boxHeightSup Finset.univ (applyUpdates (subBoxAdj Λ) xs η₀) ∈ S}} := by
    ext p; simp [naUnifHeight_def, naUnifState_def]
  rw [heq]
  exact measurableSet_prod_unifMarkList _

/-- Under `GoodSiteClocks ↥Λ ω`, `bdBoxState`, `naBoxState`, `naBoxHeight`, and `naBoxRadius`
coincide identically with the uniform-clock observables at `latToUnif ω` for all `t : ℝ≥0`. -/
theorem naBoxHeight_eq_naUnifHeight_latToUnif {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) {ω : SiteClockSample ↥Λ} (hω : GoodSiteClocks ↥Λ ω) :
    naBoxHeight Λ η₀ t ω = naUnifHeight Λ η₀ t (latToUnif ω) := by
  simp only [naBoxHeight_def, naBoxState_def, naUnifHeight_def, naUnifState_def,
    unifMarkList_latToUnif_eq t hω]

/-- Under `GoodSiteClocks ↥Λ ω`, `naBoxRadius` coincides with `naUnifRadius` at `latToUnif ω`. -/
theorem naBoxRadius_eq_naUnifRadius_latToUnif {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) {ω : SiteClockSample ↥Λ} (hω : GoodSiteClocks ↥Λ ω) :
    naBoxRadius Λ η₀ t ω = naUnifRadius Λ η₀ t (latToUnif ω) := by
  simp only [naBoxRadius_def, naBoxState_def, naUnifRadius_def, naUnifState_def,
    unifMarkList_latToUnif_eq t hω]

/-- Under `GoodSiteClocks ↥Λ ω`, `bdBoxHeightAt` coincides with `bdUnifHeightAt` at `latToUnif ω`.
-/
theorem bdBoxHeightAt_eq_bdUnifHeightAt_latToUnif {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (ξ₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) (x₀ : ↥Λ) {ω : SiteClockSample ↥Λ}
    (hω : GoodSiteClocks ↥Λ ω) :
    bdBoxHeightAt Λ ξ₀ t ω x₀ = bdUnifHeightAt Λ ξ₀ t (latToUnif ω) x₀ := by
  simp only [bdBoxHeightAt_def, bdBoxState_def, bdUnifHeightAt_def, bdUnifState_def,
    unifMarkList_latToUnif_eq t hω]

/-- AE-measurability of `naBoxHeight Λ η₀ t` under `siteClockMeasure ↥Λ`. -/
theorem aemeasurable_naBoxHeight {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) :
    AEMeasurable (naBoxHeight Λ η₀ t) (siteClockMeasure ↥Λ) := by
  refine ((measurable_naUnifHeight Λ η₀ t).comp measurable_latToUnif).aemeasurable.congr ?_
  filter_upwards [ae_goodSiteClocks] with ω hω
  exact (naBoxHeight_eq_naUnifHeight_latToUnif Λ η₀ t hω).symm

/-- AE-measurability of `naBoxRadius Λ η₀ t` under `siteClockMeasure ↥Λ`. -/
theorem aemeasurable_naBoxRadius {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) :
    AEMeasurable (naBoxRadius Λ η₀ t) (siteClockMeasure ↥Λ) := by
  refine ((measurable_naUnifRadius Λ η₀ t).comp measurable_latToUnif).aemeasurable.congr ?_
  filter_upwards [ae_goodSiteClocks] with ω hω
  exact (naBoxRadius_eq_naUnifRadius_latToUnif Λ η₀ t hω).symm

/-- AE-measurability of `bdBoxHeightAt Λ ξ₀ t · x₀` under `siteClockMeasure ↥Λ`. -/
theorem aemeasurable_bdBoxHeightAt {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (ξ₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) (x₀ : ↥Λ) :
    AEMeasurable (fun ω ↦ bdBoxHeightAt Λ ξ₀ t ω x₀) (siteClockMeasure ↥Λ) := by
  refine ((measurable_bdUnifHeightAt Λ ξ₀ t x₀).comp measurable_latToUnif).aemeasurable.congr ?_
  filter_upwards [ae_goodSiteClocks] with ω hω
  exact (bdBoxHeightAt_eq_bdUnifHeightAt_latToUnif Λ ξ₀ t x₀ hω).symm

private theorem identDistrib_comp_latToUnif {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {γ : Type*} [MeasurableSpace γ] {g : UnifSample ↥Λ → γ} (hg : Measurable g) :
    IdentDistrib (g ∘ latToUnif) g (siteClockMeasure ↥Λ) (unifClockMeasure ↥Λ) :=
  ⟨(hg.comp measurable_latToUnif).aemeasurable, hg.aemeasurable, by
    rw [← Measure.map_map hg measurable_latToUnif, (measurePreserving_latToUnif ↥Λ).map_eq]⟩

/-- Exact distributional coincidence between `naBoxHeight` and `naUnifHeight`. -/
theorem identDistrib_naBoxHeight_naUnifHeight {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) :
    IdentDistrib (naBoxHeight Λ η₀ t) (naUnifHeight Λ η₀ t)
      (siteClockMeasure ↥Λ) (unifClockMeasure ↥Λ) := by
  have h1 : IdentDistrib (naBoxHeight Λ η₀ t) (fun ω ↦ naUnifHeight Λ η₀ t (latToUnif ω))
      (siteClockMeasure ↥Λ) (siteClockMeasure ↥Λ) := by
    refine ⟨aemeasurable_naBoxHeight Λ η₀ t,
      ((measurable_naUnifHeight Λ η₀ t).comp measurable_latToUnif).aemeasurable, ?_⟩
    refine Measure.map_congr ?_
    filter_upwards [ae_goodSiteClocks] with ω hω
    exact naBoxHeight_eq_naUnifHeight_latToUnif Λ η₀ t hω
  exact h1.trans (identDistrib_comp_latToUnif Λ (measurable_naUnifHeight Λ η₀ t))

/-- Full process-level distributional coincidence between `(naBoxHeight Λ η₀ t)_{t ≥ 0}` and
`(naUnifHeight Λ η₀ t)_{t ≥ 0}`. -/
theorem identDistrib_naBoxHeight_process_naUnifHeight {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] (η₀ : ↥Λ → WithBot ℕ) :
    IdentDistrib (fun ω t ↦ naBoxHeight Λ η₀ t ω) (fun u t ↦ naUnifHeight Λ η₀ t u)
      (siteClockMeasure ↥Λ) (unifClockMeasure ↥Λ) := by
  have hm_unif : Measurable (fun u (t : ℝ≥0) ↦ naUnifHeight Λ η₀ t u) :=
    measurable_pi_iff.mpr fun t ↦ measurable_naUnifHeight Λ η₀ t
  have hae : (fun ω (t : ℝ≥0) ↦ naBoxHeight Λ η₀ t ω) =ᵐ[siteClockMeasure ↥Λ]
      fun ω (t : ℝ≥0) ↦ naUnifHeight Λ η₀ t (latToUnif ω) := by
    filter_upwards [ae_goodSiteClocks] with ω hω
    funext t
    exact naBoxHeight_eq_naUnifHeight_latToUnif Λ η₀ t hω
  have h1 : IdentDistrib (fun ω t ↦ naBoxHeight Λ η₀ t ω)
      (fun ω t ↦ naUnifHeight Λ η₀ t (latToUnif ω))
      (siteClockMeasure ↥Λ) (siteClockMeasure ↥Λ) :=
    ⟨(hm_unif.comp measurable_latToUnif).aemeasurable.congr hae.symm,
      (hm_unif.comp measurable_latToUnif).aemeasurable, Measure.map_congr hae⟩
  exact h1.trans (identDistrib_comp_latToUnif Λ hm_unif)

/-- Exact distributional coincidence between `naBoxRadius` and `naUnifRadius`. -/
theorem identDistrib_naBoxRadius_naUnifRadius {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) :
    IdentDistrib (naBoxRadius Λ η₀ t) (naUnifRadius Λ η₀ t)
      (siteClockMeasure ↥Λ) (unifClockMeasure ↥Λ) := by
  have h1 : IdentDistrib (naBoxRadius Λ η₀ t) (fun ω ↦ naUnifRadius Λ η₀ t (latToUnif ω))
      (siteClockMeasure ↥Λ) (siteClockMeasure ↥Λ) := by
    refine ⟨aemeasurable_naBoxRadius Λ η₀ t,
      ((measurable_naUnifRadius Λ η₀ t).comp measurable_latToUnif).aemeasurable, ?_⟩
    refine Measure.map_congr ?_
    filter_upwards [ae_goodSiteClocks] with ω hω
    exact naBoxRadius_eq_naUnifRadius_latToUnif Λ η₀ t hω
  exact h1.trans (identDistrib_comp_latToUnif Λ (measurable_naUnifRadius Λ η₀ t))

/-- Exact distributional coincidence between `bdBoxHeightAt` and `bdUnifHeightAt`. -/
theorem identDistrib_bdBoxHeightAt_bdUnifHeightAt {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (ξ₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) (x₀ : ↥Λ) :
    IdentDistrib (fun ω ↦ bdBoxHeightAt Λ ξ₀ t ω x₀) (fun u ↦ bdUnifHeightAt Λ ξ₀ t u x₀)
      (siteClockMeasure ↥Λ) (unifClockMeasure ↥Λ) := by
  have h1 : IdentDistrib (fun ω ↦ bdBoxHeightAt Λ ξ₀ t ω x₀)
      (fun ω ↦ bdUnifHeightAt Λ ξ₀ t (latToUnif ω) x₀)
      (siteClockMeasure ↥Λ) (siteClockMeasure ↥Λ) := by
    refine ⟨aemeasurable_bdBoxHeightAt Λ ξ₀ t x₀,
      ((measurable_bdUnifHeightAt Λ ξ₀ t x₀).comp measurable_latToUnif).aemeasurable, ?_⟩
    refine Measure.map_congr ?_
    filter_upwards [ae_goodSiteClocks] with ω hω
    exact bdBoxHeightAt_eq_bdUnifHeightAt_latToUnif Λ ξ₀ t x₀ hω
  exact h1.trans (identDistrib_comp_latToUnif Λ (measurable_bdUnifHeightAt Λ ξ₀ t x₀))

/-- Site-clock path bound for `naBoxHeight`: `P(H_t ≥ k) ≤ exp (e (2d + 1) t - k)`. -/
theorem measureReal_naBoxHeight_seed_ge_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (x₀ : ↥Λ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (siteClockMeasure ↥Λ).real {ω | k ≤ naBoxHeight Λ (seedProfile x₀) t ω} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  have hmem := (identDistrib_naBoxHeight_naUnifHeight Λ (seedProfile x₀) t).measure_mem_eq
    (measurableSet_Ici (a := k))
  change (siteClockMeasure ↥Λ) {ω | k ≤ naBoxHeight Λ (seedProfile x₀) t ω} =
    (unifClockMeasure ↥Λ) {u | k ≤ naUnifHeight Λ (seedProfile x₀) t u} at hmem
  have hreal : (siteClockMeasure ↥Λ).real {ω | k ≤ naBoxHeight Λ (seedProfile x₀) t ω} =
      (unifClockMeasure ↥Λ).real {u | k ≤ naUnifHeight Λ (seedProfile x₀) t u} := by
    simp only [Measure.real_def, hmem]
  rw [hreal]
  exact measureReal_naUnifHeight_seed_ge_le Λ x₀ t hk

/-- Site-clock path bound for `naBoxRadius`: `P(R_t ≥ k) ≤ exp (e (2d + 1) t - k)`. -/
theorem measureReal_naBoxRadius_seed_ge_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (h0 : (0 : Fin d → ℤ) ∈ Λ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (siteClockMeasure ↥Λ).real {ω | k ≤ naBoxRadius Λ (seedProfile ⟨0, h0⟩) t ω} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  have hmem := (identDistrib_naBoxRadius_naUnifRadius Λ (seedProfile ⟨0, h0⟩) t).measure_mem_eq
    (measurableSet_Ici (a := k))
  change (siteClockMeasure ↥Λ) {ω | k ≤ naBoxRadius Λ (seedProfile ⟨0, h0⟩) t ω} =
    (unifClockMeasure ↥Λ) {u | k ≤ naUnifRadius Λ (seedProfile ⟨0, h0⟩) t u} at hmem
  have hreal : (siteClockMeasure ↥Λ).real {ω | k ≤ naBoxRadius Λ (seedProfile ⟨0, h0⟩) t ω} =
      (unifClockMeasure ↥Λ).real {u | k ≤ naUnifRadius Λ (seedProfile ⟨0, h0⟩) t u} := by
    simp only [Measure.real_def, hmem]
  rw [hreal]
  exact measureReal_naUnifRadius_seed_ge_le Λ h0 t hk

end LawTransfer

/-! ### Continuous-time autonomous dynamics, LPP paths, and Penrose duality -/

section ContinuousDuality

/-- **Finite-box Proposition 2.1 (`prop:next_arrival_markov`)**: the next-arrival surface of
continuous-time finite-box ballistic deposition evolves autonomously via `naBoxState`. -/
theorem nextArrivalSurface_bdBoxState {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (ξ₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) (ω : SiteClockSample ↥Λ) :
    nextArrivalSurface (subBoxAdj Λ) (bdBoxState Λ ξ₀ t ω) =
      naBoxState Λ (nextArrivalSurface (subBoxAdj Λ) ξ₀) t ω :=
  nextArrivalSurface_applyBDUpdates (Nat.zero_le 1) (subBoxAdj Λ) (self_not_mem_subBoxAdj Λ)
    (fun _ _ ↦ subBoxAdj_symm Λ) (boxMarkList t ω) ξ₀

/-- **Continuous-time LPP characterization (`eq:LPP_characterization`)** on `SiteClockSample ↥Λ`:
under `GoodSiteClocks ↥Λ ω`, `naBoxState Λ (seedProfile u) t ω v` equals the supremum of path
weights over continuous-time piecewise-constant paths `LatticePath` in `(0, t]`. -/
theorem naBoxState_seed_eq_sSup_latticePath {d : ℕ} (Λ : Finset (Fin d → ℤ)) (u v : ↥Λ)
    (t : ℝ≥0) {ω : SiteClockSample ↥Λ} (hω : GoodSiteClocks ↥Λ ω) :
    naBoxState Λ (seedProfile u) t ω v =
      sSup (Set.range fun γ : LatticePath (subBoxAdj Λ) (boxClockRings t ω) (t : ℝ) u v ↦
        (γ.weight : WithBot ℕ)) := by
  rw [naBoxState_def, boxMarkList_def]
  exact applyUpdates_seedProfile_eq_sSup_latticePath (self_not_mem_subBoxAdj Λ) t.coe_nonneg
    ((validRingTimes_iff _ _).mpr (validRingTimes_boxClockRings t hω)) u v

/-- **Continuous-time LPP characterization (`eq:LPP_characterization`)** on `UnifSample ↥Λ`:
almost surely under `unifClockMeasure ↥Λ`, `naUnifState Λ (seedProfile u) t u' v` equals the
supremum of path weights over `LatticePath` along `unifRings t u'`. -/
theorem ae_naUnifState_seed_eq_sSup_latticePath {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (u v : ↥Λ) (t : ℝ≥0) :
    ∀ᵐ ω ∂(unifClockMeasure ↥Λ),
      naUnifState Λ (seedProfile u) t ω v =
        sSup (Set.range fun γ : LatticePath (subBoxAdj Λ) (unifRings t ω) (t : ℝ) u v ↦
          (γ.weight : WithBot ℕ)) := by
  filter_upwards [ae_valid_unifRings ↥Λ t] with ω hω
  rw [naUnifState_def, ← unifRings_map_snd]
  exact applyUpdates_seedProfile_eq_sSup_latticePath (self_not_mem_subBoxAdj Λ) t.coe_nonneg
    ((validRingTimes_iff _ _).mpr hω) u v

/-- Deterministic pathwise Penrose duality on `UnifSample ↥Λ`: `bdUnifHeightAt` from flat initial
configuration equals the supremum height of `naUnifState` along `(unifMarkList t u).reverse`. -/
theorem bdUnifHeightAt_flat_eq_reverse {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (t : ℝ≥0) (u : UnifSample ↥Λ) (x₀ : ↥Λ) :
    bdUnifHeightAt Λ (flatBoxProfile Finset.univ) t u x₀ =
      naUnifHeight Λ (seedProfile x₀) t (reverseAtTime t u) := by
  have hdual : bdUnifState Λ (flatBoxProfile Finset.univ) t u x₀ =
      Finset.univ.sup (applyUpdates (subBoxAdj Λ) (unifMarkList t u).reverse (seedProfile x₀)) := by
    rw [bdUnifState_def]
    exact applyBDUpdates_flat_eval_eq_sup_reverse (subBoxAdj Λ) (self_not_mem_subBoxAdj Λ)
      (fun _ _ _ _ ↦ Finset.mem_univ _) (unifMarkList t u) (fun _ _ ↦ Finset.mem_univ _)
      (Finset.mem_univ x₀)
  rw [bdUnifHeightAt_def, hdual, naUnifHeight_def, naUnifState_def, unifMarkList_reverseAtTime,
    boxHeightSup_def]

/-- **Re-expressed Penrose duality on a finite box (`eq:duality_reexpressed`)** on `UnifSample ↥Λ`:
the ballistic deposition height at `x₀` started from a flat box has the same law as `H_t` started
from `seedProfile x₀`. -/
theorem identDistrib_bdUnifHeightAt_naUnifHeight {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (t : ℝ≥0) (x₀ : ↥Λ) :
    IdentDistrib (fun u ↦ bdUnifHeightAt Λ (flatBoxProfile Finset.univ) t u x₀)
      (naUnifHeight Λ (seedProfile x₀) t) (unifClockMeasure ↥Λ) (unifClockMeasure ↥Λ) := by
  have hfun : (fun u ↦ bdUnifHeightAt Λ (flatBoxProfile Finset.univ) t u x₀) =
      (naUnifHeight Λ (seedProfile x₀) t) ∘ reverseAtTime t := by
    funext u; exact bdUnifHeightAt_flat_eq_reverse Λ t u x₀
  rw [hfun]
  have hm := measurable_naUnifHeight Λ (seedProfile x₀) t
  have hmp := measurePreserving_reverseAtTime ↥Λ t
  exact ⟨(hm.comp hmp.measurable).aemeasurable, hm.aemeasurable, by
    rw [← Measure.map_map hm hmp.measurable, hmp.map_eq]⟩

/-- **Re-expressed Penrose duality on a finite box (`eq:duality_reexpressed`)** on
`SiteClockSample ↥Λ`: `f^Λ(t, x₀) =^{(d)} H_t^Λ`. -/
theorem identDistrib_bdBoxHeightAt_naBoxHeight {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (t : ℝ≥0) (x₀ : ↥Λ) :
    IdentDistrib (fun ω ↦ bdBoxHeightAt Λ (flatBoxProfile Finset.univ) t ω x₀)
      (naBoxHeight Λ (seedProfile x₀) t) (siteClockMeasure ↥Λ) (siteClockMeasure ↥Λ) :=
  ((identDistrib_bdBoxHeightAt_bdUnifHeightAt Λ _ t x₀).trans
    (identDistrib_bdUnifHeightAt_naUnifHeight Λ t x₀)).trans
    (identDistrib_naBoxHeight_naUnifHeight Λ (seedProfile x₀) t).symm

end ContinuousDuality

/-! ### Finite-box delayed dual identity (`lemma:delayed_seed_identity`, `eq:duality_penrose`) -/

section DelayedSeedIdentity

/-- Delayed process `Ĥ_t^0 = 0` for `t < E` and `H_{t - E}^0` for `t ≥ E`. -/
noncomputable def delayedHeight {Ω : Type*} (H : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (p : ℝ × Ω) : ℕ :=
  if (t : ℝ) < p.1 then 0 else H (t - Real.toNNReal p.1) p.2

/-- Definitional expansion of `delayedHeight`. -/
theorem delayedHeight_def {Ω : Type*} (H : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (p : ℝ × Ω) :
    delayedHeight H t p = if (t : ℝ) < p.1 then 0 else H (t - Real.toNNReal p.1) p.2 := by rfl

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

private theorem goodSiteClocks_postRingClock {V : Type*} [DecidableEq V] (x₀ : V)
    {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) :
    GoodSiteClocks V (postRingClock x₀ ω) := by
  have hgood := (goodSiteClocks_iff ω).mp hω
  have hx₀_pos : 0 < ω x₀ 0 := hgood.1 x₀ 0
  let r : ℝ≥0 := Real.toNNReal (ω x₀ 0)
  have hr : (r : ℝ) = ω x₀ 0 := Real.coe_toNNReal _ hx₀_pos.le
  rw [goodSiteClocks_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x k
    by_cases hx : x = x₀
    · rw [hx, postRingClock_self]; exact hgood.1 x₀ (k + 1)
    · rw [postRingClock_of_ne hx]
      cases k with
      | zero =>
        change 0 < (renewalRestart streamNNReal r 0 (ω x) : ℝ)
        rw [renewalRestart_zero, renewalExcess_def, NNReal.coe_pos]
        exact tsub_pos_of_lt (lt_arrival_renewalCountNat_succ (hgood.2.1 x) r)
      | succ k =>
        change 0 < (renewalRestart streamNNReal r (k + 1) (ω x) : ℝ)
        rw [renewalRestart_succ, coe_streamNNReal_eq (hgood.1 x _).le]
        exact hgood.1 x _
  · intro x
    by_cases hx : x = x₀
    · rw [hx]
      have hps : ∀ n : ℕ, (arrival streamNNReal n (postRingClock x₀ ω x₀) : ℝ) + ω x₀ 0 =
          (arrival streamNNReal (n + 1) (ω x₀) : ℝ) := fun n ↦ by
        rw [arrival_streamNNReal_eq_streamPartialSum, arrival_streamNNReal_eq_streamPartialSum]
        induction n with
        | zero => simp [streamPartialSum_succ, max_eq_left hx₀_pos.le]
        | succ n ih =>
          rw [streamPartialSum_succ n, postRingClock_self, add_right_comm, ih,
            streamPartialSum_succ (n + 1)]
      rw [tendsto_atTop]
      intro b
      filter_upwards [tendsto_atTop.mp (hgood.2.1 x₀) (b + r)] with n hn
      have hmono : arrival streamNNReal n (ω x₀) ≤ arrival streamNNReal (n + 1) (ω x₀) :=
        monotone_arrival streamNNReal (ω x₀) (Nat.le_succ n)
      have hcoe : ((b + r : ℝ≥0) : ℝ) ≤ (arrival streamNNReal (n + 1) (ω x₀) : ℝ) := by
        exact_mod_cast hn.trans hmono
      have hpsn := hps n
      rw [NNReal.coe_add, hr] at hcoe
      exact_mod_cast (by linarith :
        (b : ℝ) ≤ (arrival streamNNReal n (postRingClock x₀ ω x₀) : ℝ))
    · rw [postRingClock_of_ne hx]
      have harr_eq : ∀ n : ℕ,
          arrival streamNNReal n (shiftStream r (ω x)) =
            arrival (renewalRestart streamNNReal r) n (ω x) := fun n ↦ by
        simp only [arrival_def]
        congr 1; funext k
        exact streamNNReal_shiftStream r k (ω x)
      change Tendsto (fun n ↦ arrival streamNNReal n (shiftStream r (ω x))) atTop atTop
      simpa only [harr_eq] using tendsto_arrival_renewalRestart (hgood.2.1 x) r
  · intro x y n₁ n₂ hxy heq
    change streamArrival 1 n₁ (postRingClock x₀ ω x) =
      streamArrival 1 n₂ (postRingClock x₀ ω y) at heq
    have hpos_x : 0 ≤ streamArrival 1 n₁ (postRingClock x₀ ω x) := by
      rw [streamArrival_one_eq]; exact streamPartialSum_nonneg _ _
    by_cases hx : x = x₀
    · have hy : y ≠ x₀ := hx ▸ hxy.symm
      have h1 := streamArrival_postRingClock_self hx₀_pos.le n₁
      rw [hx] at heq hpos_x
      obtain ⟨m, hm⟩ := (mem_range_streamArrival_postRingClock_ne_iff hy hω hpos_x).mp
        ⟨n₂, heq.symm⟩
      exact hgood.2.2 y x₀ m (n₁ + 1) hy (hm.trans h1)
    · by_cases hy : y = x₀
      · have h1 := streamArrival_postRingClock_self hx₀_pos.le n₂
        rw [hy] at heq
        rw [← heq] at h1
        obtain ⟨m, hm⟩ := (mem_range_streamArrival_postRingClock_ne_iff hx hω hpos_x).mp ⟨n₁, rfl⟩
        exact hgood.2.2 x x₀ m (n₂ + 1) hx (hm.trans h1)
      · obtain ⟨m₁, hm₁⟩ := (mem_range_streamArrival_postRingClock_ne_iff hx hω hpos_x).mp ⟨n₁, rfl⟩
        obtain ⟨m₂, hm₂⟩ := (mem_range_streamArrival_postRingClock_ne_iff hy hω hpos_x).mp
          ⟨n₂, heq.symm⟩
        exact hgood.2.2 x y m₁ m₂ hxy (hm₁.trans hm₂.symm)

private theorem list_split_on_pairwise_lt {β : Type*}
    {l : List (ℝ × β)} (hp : (l.map Prod.fst).Pairwise (· < ·)) {a : ℝ} {x₀ : β}
    (ha : (a, x₀) ∈ l) :
    l = l.filter (fun q ↦ decide (q.1 < a)) ++ [(a, x₀)] ++
      l.filter (fun q ↦ decide (a < q.1)) := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    have hp_bs : (bs.map Prod.fst).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
    have hlt_bs : ∀ q ∈ bs, b.1 < q.1 := fun q hq ↦
      (List.pairwise_cons.mp hp).1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rcases List.mem_cons.mp ha with h_eq | ha_bs
    · have hba : b = (a, x₀) := h_eq.symm
      rw [hba] at hlt_bs ⊢
      have hf1 : bs.filter (fun q ↦ decide (q.1 < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [decide_eq_true_eq, not_lt]
        exact (hlt_bs q hq).le
      have hf2 : bs.filter (fun q ↦ decide (a < q.1)) = bs := by
        rw [List.filter_eq_self]
        intro q hq
        simp only [decide_eq_true_eq]
        exact hlt_bs q hq
      simp only [List.filter_cons, decide_eq_true_eq, lt_irrefl, ↓reduceIte, hf1, hf2,
        List.nil_append]
      rfl
    · have hba : b.1 < a := hlt_bs (a, x₀) ha_bs
      have ih' := ih hp_bs ha_bs
      have hn : ¬ a < b.1 := not_lt_of_gt hba
      simp only [List.filter_cons, decide_eq_true_eq, hba, hn, ↓reduceIte, List.cons_append]
      exact congrArg (b :: ·) ih'

private theorem eq_of_pairwise_lt_of_mem_iff' {β : Type*} {l₁ l₂ : List (ℝ × β)}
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

private theorem applyUpdates_seedProfile_eq_of_notMem {V α : Type*} [DecidableEq V]
    [AddCommMonoid α] [One α] [LinearOrder α] (adj : V → Finset V) {x₀ : V} {xs : List V}
    (hxs : ∀ x ∈ xs, x ≠ x₀) :
    applyUpdates adj xs (seedProfile (α := α) x₀) = seedProfile (α := α) x₀ := by
  induction xs with
  | nil => rw [applyUpdates_nil]
  | cons x xs ih =>
    rw [applyUpdates_cons,
      naUpdate_seedProfile_of_ne adj (hxs x List.mem_cons_self)]
    exact ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)

private theorem naUpdate_seedProfile_self {V α : Type*} [DecidableEq V] [AddCommMonoid α]
    [One α] [LinearOrder α] (adj : V → Finset V) (hirr : ∀ x, x ∉ adj x)
    (hsymm : ∀ x y, y ∈ adj x ↔ x ∈ adj y) (x₀ : V) :
    naUpdate adj x₀ (seedProfile (α := α) x₀) =
      nextArrivalSurface adj (seedProfile (α := α) x₀) := by
  ext z
  by_cases hzx : z = x₀
  · subst hzx
    have hbot : (adj z).sup (seedProfile (α := α) z) = ⊥ := by
      rw [← le_bot_iff]
      refine Finset.sup_le fun y hy ↦ ?_
      have hyz : y ≠ z := fun h ↦ hirr z (h ▸ hy)
      simp [hyz]
    rw [naUpdate_self, nextArrivalSurface_def, hbot, max_eq_left bot_le]
  · by_cases hadj : z ∈ adj x₀
    · rw [naUpdate_of_mem adj hirr hadj, seedProfile_of_ne hzx, seedProfile_self,
        max_eq_right bot_le, nextArrivalSurface_def, seedProfile_of_ne hzx]
      have hx₀_mem : x₀ ∈ adj z := (hsymm x₀ z).mp hadj
      have hsup : (adj z).sup (seedProfile (α := α) x₀) = (0 : WithBot α) := by
        apply le_antisymm
        · refine Finset.sup_le fun y _ ↦ ?_
          by_cases hyx : y = x₀
          · subst hyx; simp
          · simp [hyx]
        · calc (0 : WithBot α) = seedProfile x₀ x₀ := (seedProfile_self x₀).symm
            _ ≤ (adj z).sup (seedProfile (α := α) x₀) := Finset.le_sup hx₀_mem
      rw [hsup]; simp
    · have hx₀_not : x₀ ∉ adj z := fun h ↦ hadj ((hsymm z x₀).mp h)
      have hbot : (adj z).sup (seedProfile (α := α) x₀) = ⊥ := by
        rw [← le_bot_iff]
        refine Finset.sup_le fun y hy ↦ ?_
        have hyx : y ≠ x₀ := fun h ↦ hx₀_not (h ▸ hy)
        simp [hyx]
      rw [naUpdate_of_notMem adj hzx hadj, nextArrivalSurface_def, seedProfile_of_ne hzx, hbot]
      simp

private theorem boxMarkList_split_firstRing {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℝ≥0} {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) {x₀ : V}
    (hle : Real.toNNReal (ω x₀ 0) ≤ t) :
    ∃ pre : List V, (∀ x ∈ pre, x ≠ x₀) ∧
      boxMarkList t ω = pre ++ [x₀] ++ boxMarkList (t - Real.toNNReal (ω x₀ 0))
        (postRingClock x₀ ω) := by
  have hgood := (goodSiteClocks_iff ω).mp hω
  have hx₀_pos : 0 < ω x₀ 0 := hgood.1 x₀ 0
  let E : ℝ≥0 := Real.toNNReal (ω x₀ 0)
  have hE : (E : ℝ) = ω x₀ 0 := Real.coe_toNNReal _ hx₀_pos.le
  have hEt : (E : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
  have ha_mem : (ω x₀ 0, x₀) ∈ boxClockRings t ω := by
    rw [mem_boxClockRings_iff t hω]
    exact ⟨⟨hx₀_pos, hE ▸ hEt⟩, 0, streamArrival_one_zero_of_nonneg hx₀_pos.le⟩
  let preR := (boxClockRings t ω).filter (fun q ↦ decide (q.1 < ω x₀ 0))
  let postR := (boxClockRings t ω).filter (fun q ↦ decide (ω x₀ 0 < q.1))
  have hsplit : boxClockRings t ω = preR ++ [(ω x₀ 0, x₀)] ++ postR :=
    list_split_on_pairwise_lt (validRingTimes_boxClockRings t hω).2 ha_mem
  have hpre_ne : ∀ x ∈ preR.map Prod.snd, x ≠ x₀ := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨τ, y⟩, hy, rfl⟩
    rw [List.mem_filter] at hy
    have hτ_lt : τ < ω x₀ 0 := of_decide_eq_true hy.2
    rintro rfl
    obtain ⟨_, m, hm⟩ := (mem_boxClockRings_iff t hω τ y).mp hy.1
    have hge := le_streamArrival_one_of_nonneg hx₀_pos.le m
    linarith
  have hω' := goodSiteClocks_postRingClock x₀ hω
  have hpost_eq : postR.map (fun q ↦ (q.1 - ω x₀ 0, q.2)) =
      boxClockRings (t - E) (postRingClock x₀ ω) := by
    have hp_post : ((postR.map fun q ↦ (q.1 - ω x₀ 0, q.2)).map Prod.fst).Pairwise (· < ·) := by
      have hp1 : (postR.map Prod.fst).Pairwise (· < ·) :=
        (validRingTimes_boxClockRings t hω).2.sublist (List.filter_sublist.map Prod.fst)
      rw [show ((postR.map fun q ↦ (q.1 - ω x₀ 0, q.2)).map Prod.fst) =
          (postR.map Prod.fst).map (· - ω x₀ 0) by
        rw [List.map_map, List.map_map]; rfl]
      exact hp1.map _ fun _ _ hab ↦ sub_lt_sub_right hab _
    refine eq_of_pairwise_lt_of_mem_iff' hp_post (validRingTimes_boxClockRings (t - E) hω').2
      fun ⟨τ', y⟩ ↦ ?_
    rw [mem_boxClockRings_iff (t - E) hω', List.mem_map]
    simp only [postR, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨τ, z⟩, ⟨hz, hτ_gt⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      have hz' := (mem_boxClockRings_iff t hω τ z).mp hz
      have hτ_pos : 0 < τ - ω x₀ 0 := sub_pos.mpr hτ_gt
      have hτ_le : τ - ω x₀ 0 ≤ ((t - E : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hle, hE]; linarith [hz'.1.2]
      refine ⟨⟨hτ_pos, hτ_le⟩, ?_⟩
      obtain ⟨m, hm⟩ := hz'.2
      by_cases hy : z = x₀
      · subst hy
        cases m with
        | zero =>
          rw [streamArrival_one_zero_of_nonneg hx₀_pos.le] at hm
          linarith
        | succ n =>
          refine ⟨n, ?_⟩
          have hs := streamArrival_postRingClock_self hx₀_pos.le n
          linarith
      · exact (mem_range_streamArrival_postRingClock_ne_iff hy hω hτ_pos.le).mpr
          ⟨m, by rw [hm]; ring⟩
    · rintro ⟨⟨hτ_pos, hτ_le⟩, n, hn⟩
      refine ⟨(τ' + ω x₀ 0, y), ⟨(mem_boxClockRings_iff t hω _ _).mpr ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · linarith
      · rw [NNReal.coe_sub hle, hE] at hτ_le; linarith
      · by_cases hy : y = x₀
        · subst hy
          refine ⟨n + 1, ?_⟩
          have hs := streamArrival_postRingClock_self hx₀_pos.le n
          linarith
        · obtain ⟨m, hm⟩ := (mem_range_streamArrival_postRingClock_ne_iff hy hω hτ_pos.le).mp
            ⟨n, hn⟩
          exact ⟨m, by rw [hm]; ring⟩
      · dsimp only; linarith
      · dsimp only; ext <;> [ring; rfl]
  refine ⟨preR.map Prod.snd, hpre_ne, ?_⟩
  rw [boxMarkList_def, hsplit, List.map_append, List.map_append, List.map_singleton]
  congr 1
  rw [boxMarkList_def, ← hpost_eq, List.map_map]
  rfl

/-- Pathwise delayed-seed identity for `naBoxState` under `GoodSiteClocks ↥Λ ω`. -/
theorem naBoxState_seed_eq_splitOriginClock {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (x₀ : ↥Λ) (t : ℝ≥0) {ω : SiteClockSample ↥Λ} (hω : GoodSiteClocks ↥Λ ω) :
    naBoxState Λ (seedProfile x₀) t ω =
      if (t : ℝ) < ω x₀ 0 then seedProfile x₀
      else naBoxState Λ (nextArrivalSurface (subBoxAdj Λ) (seedProfile x₀))
        (t - Real.toNNReal (ω x₀ 0)) (postRingClock x₀ ω) := by
  have hgood := (goodSiteClocks_iff ω).mp hω
  have hx₀_pos : 0 < ω x₀ 0 := hgood.1 x₀ 0
  let E : ℝ≥0 := Real.toNNReal (ω x₀ 0)
  have hE : (E : ℝ) = ω x₀ 0 := Real.coe_toNNReal _ hx₀_pos.le
  by_cases hlt : (t : ℝ) < ω x₀ 0
  · rw [ite_eq_left hlt, naBoxState_def]
    refine applyUpdates_seedProfile_eq_of_notMem (subBoxAdj Λ) fun y hy hyx ↦ ?_
    subst hyx
    rw [boxMarkList_def, List.mem_map] at hy
    rcases hy with ⟨⟨τ, z⟩, hz, hzx⟩
    dsimp only at hzx; subst hzx
    obtain ⟨⟨_, hτt⟩, m, hm⟩ := (mem_boxClockRings_iff t hω τ z).mp hz
    have hge := le_streamArrival_one_of_nonneg hx₀_pos.le m
    linarith
  · rw [ite_eq_right hlt]
    have hEt : E ≤ t := by
      rw [← NNReal.coe_le_coe, hE]
      exact not_lt.mp hlt
    obtain ⟨pre, hpre, hmarks⟩ := boxMarkList_split_firstRing hω hEt
    rw [naBoxState_def, hmarks, applyUpdates_append, applyUpdates_append,
      applyUpdates_seedProfile_eq_of_notMem (subBoxAdj Λ) hpre, applyUpdates_cons,
      applyUpdates_nil, naUpdate_seedProfile_self (subBoxAdj Λ) (self_not_mem_subBoxAdj Λ)
      (fun _ _ ↦ subBoxAdj_symm Λ) x₀, ← naBoxState_def]

/-- Pathwise delayed-seed identity for `naBoxHeight` under `GoodSiteClocks ↥Λ ω`. -/
theorem naBoxHeight_seed_eq_delayedHeight {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x₀ : ↥Λ) (t : ℝ≥0)
    {ω : SiteClockSample ↥Λ} (hω : GoodSiteClocks ↥Λ ω) :
    naBoxHeight Λ (seedProfile x₀) t ω =
      delayedHeight (naBoxHeight Λ (nextArrivalSurface (subBoxAdj Λ) (seedProfile x₀))) t
        (splitOriginClock x₀ ω) := by
  rw [delayedHeight_def, splitOriginClock_fst, splitOriginClock_snd, naBoxHeight_def,
    naBoxState_seed_eq_splitOriginClock Λ x₀ t hω]
  by_cases hlt : (t : ℝ) < ω x₀ 0
  · rw [ite_eq_left hlt, ite_eq_left hlt, boxHeightSup_def]
    have hsup0 : Finset.univ.sup (seedProfile (α := ℕ) x₀) = (0 : WithBot ℕ) := by
      apply le_antisymm
      · refine Finset.sup_le fun z _ ↦ ?_
        by_cases hzx : z = x₀ <;> simp [hzx]
      · calc (0 : WithBot ℕ) = seedProfile x₀ x₀ := (seedProfile_self x₀).symm
          _ ≤ Finset.univ.sup (seedProfile (α := ℕ) x₀) := Finset.le_sup (Finset.mem_univ x₀)
    rw [hsup0]
    change WithBot.unbotD 0 ((0 : ℕ) : WithBot ℕ) = 0
    exact WithBot.unbotD_coe 0 0
  · rw [ite_eq_right hlt, ite_eq_right hlt, naBoxHeight_def]

/-- **Finite-box Delayed Dual Identity (`lemma:delayed_seed_identity`)**: as processes indexed by
`t : ℝ≥0`, `(naBoxHeight Λ (seedProfile x₀) t)_{t ≥ 0}` has the same law as
`(delayedHeight (naBoxHeight Λ (nextArrivalSurface (subBoxAdj Λ) (seedProfile x₀))) t)_{t ≥ 0}`
under `(expMeasure 1).prod (siteClockMeasure ↥Λ)`. -/
theorem identDistrib_naBoxHeight_delayed {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (x₀ : ↥Λ) :
    IdentDistrib (fun ω t ↦ naBoxHeight Λ (seedProfile x₀) t ω)
      (fun p t ↦
        delayedHeight (naBoxHeight Λ (nextArrivalSurface (subBoxAdj Λ) (seedProfile x₀))) t p)
      (siteClockMeasure ↥Λ) ((expMeasure 1).prod (siteClockMeasure ↥Λ)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let η₀ := nextArrivalSurface (subBoxAdj Λ) (seedProfile (α := ℕ) x₀)
  let Φu : ℝ × SiteClockSample ↥Λ → ℝ≥0 → ℕ := fun p t ↦
    if (t : ℝ) < p.1 then 0 else naUnifHeight Λ η₀ (t - Real.toNNReal p.1) (latToUnif p.2)
  have hΦu_meas : Measurable Φu := by
    refine measurable_pi_iff.mpr fun t ↦ ?_
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const ?_
    have hmap : Measurable fun p : ℝ × SiteClockSample ↥Λ ↦
        (t - Real.toNNReal p.1, latToUnif p.2) :=
      (measurable_const.sub measurable_fst.real_toNNReal).prodMk
        (measurable_latToUnif.comp measurable_snd)
    exact (measurable_prod_naUnifHeight Λ η₀).comp hmap
  have hae_unif : Φu =ᵐ[(expMeasure 1).prod (siteClockMeasure ↥Λ)]
      fun p t ↦ delayedHeight (naBoxHeight Λ η₀) t p := by
    have hae_snd : ∀ᵐ p : ℝ × SiteClockSample ↥Λ ∂((expMeasure 1).prod (siteClockMeasure ↥Λ)),
        GoodSiteClocks ↥Λ p.2 := by
      refine ae_of_ae_map measurable_snd.aemeasurable ?_
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      exact ae_goodSiteClocks
    filter_upwards [hae_snd] with ⟨e, ω⟩ hω
    funext t
    dsimp only [Φu, delayedHeight]
    by_cases hlt : (t : ℝ) < e
    · simp [hlt]
    · simp [hlt, naBoxHeight_eq_naUnifHeight_latToUnif Λ η₀ _ hω]
  have hpush : IdentDistrib (Φu ∘ splitOriginClock x₀) Φu
      (siteClockMeasure ↥Λ) ((expMeasure 1).prod (siteClockMeasure ↥Λ)) :=
    ⟨(hΦu_meas.comp (measurable_splitOriginClock x₀)).aemeasurable, hΦu_meas.aemeasurable, by
      rw [← Measure.map_map hΦu_meas (measurable_splitOriginClock x₀),
        (measurePreserving_splitOriginClock x₀).map_eq]⟩
  have hleft : (fun ω t ↦ naBoxHeight Λ (seedProfile x₀) t ω) =ᵐ[siteClockMeasure ↥Λ]
      Φu ∘ splitOriginClock x₀ := by
    filter_upwards [ae_goodSiteClocks] with ω hω
    funext t
    rw [naBoxHeight_seed_eq_delayedHeight Λ x₀ t hω]
    dsimp only [Function.comp_apply, Φu, delayedHeight, splitOriginClock_fst, splitOriginClock_snd]
    by_cases hlt : (t : ℝ) < ω x₀ 0
    · simp [hlt]
    · rw [splitOriginClock_fst, splitOriginClock_snd, ite_eq_right hlt, ite_eq_right hlt]
      exact naBoxHeight_eq_naUnifHeight_latToUnif Λ η₀ _
        (goodSiteClocks_postRingClock x₀ hω)
  have h1 : IdentDistrib (fun ω t ↦ naBoxHeight Λ (seedProfile x₀) t ω) (Φu ∘ splitOriginClock x₀)
      (siteClockMeasure ↥Λ) (siteClockMeasure ↥Λ) :=
    ⟨((hΦu_meas.comp (measurable_splitOriginClock x₀)).aemeasurable).congr hleft.symm,
      (hΦu_meas.comp (measurable_splitOriginClock x₀)).aemeasurable, Measure.map_congr hleft⟩
  have h2 : IdentDistrib Φu (fun p t ↦ delayedHeight (naBoxHeight Λ η₀) t p)
      ((expMeasure 1).prod (siteClockMeasure ↥Λ)) ((expMeasure 1).prod (siteClockMeasure ↥Λ)) :=
    ⟨hΦu_meas.aemeasurable, hΦu_meas.aemeasurable.congr hae_unif, Measure.map_congr hae_unif⟩
  exact (h1.trans hpush).trans h2

/-- **Finite-box Penrose duality (`eq:duality_penrose`)**: at any time `t : ℝ≥0`, the height
`f^Λ(t, x₀)` of ballistic deposition from a flat box equals in distribution the delayed
next-arrival supremum `Ĥ_t^0`. -/
theorem identDistrib_bdBoxHeightAt_delayed {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (x₀ : ↥Λ) (t : ℝ≥0) :
    IdentDistrib (fun ω ↦ bdBoxHeightAt Λ (flatBoxProfile Finset.univ) t ω x₀)
      (delayedHeight (naBoxHeight Λ (nextArrivalSurface (subBoxAdj Λ) (seedProfile x₀))) t)
      (siteClockMeasure ↥Λ) ((expMeasure 1).prod (siteClockMeasure ↥Λ)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have heval := (identDistrib_naBoxHeight_delayed Λ x₀).comp
    (measurable_pi_apply t : Measurable fun f : ℝ≥0 → ℕ ↦ f t)
  exact (identDistrib_bdBoxHeightAt_naBoxHeight Λ t x₀).trans heval

end DelayedSeedIdentity

end Papers.arxiv_2609_24056
