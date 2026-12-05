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
public import Papers.arxiv_2609_24056.UniformClock

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Finite-Box LPP Observables and Exponential Path Bounds (`lemma:path_bounds`)

This module defines the extension of finite-box sub-profiles to `ℤ^d`, the continuous-time
next-arrival observables `naUnifState`, `naUnifHeight`, and `naUnifRadius` on `UnifSample ↥Λ`, and
proves the exponential tail bounds on height and support radius (`lemma:path_bounds`, both the
single-seed and multi-source flat-box versions):

* `extendSubProfile`, `extendSubProfile_seedProfile`, `extendSubProfile_flatBoxProfile`,
  `extendSubProfile_applyUpdates`: canonical extension of `↥Λ → WithBot α` to `Fin d → ℤ` and
  intertwining with `applyUpdates`.
* `naUnifState`, `naUnifHeight`, `naUnifRadius`: finite-box autonomous next-arrival state, maximum
  height, and `ℓ^1` support radius under the uniform marked clock process, with measurability.
* `validSiteSeqFinset`, `card_validSiteSeqFinset_le`, `unifMarkMeasure_cylinder_eq`,
  `measureReal_unifMark_hitChain_le`, `measureReal_unifMarkChainEvent_le`: combinatorial chain
  counting, uniform mark cylinder probability, and Poisson factorial-moment summation.
* `measureReal_naUnifHeight_seed_ge_le`, `measureReal_naUnifRadius_seed_ge_le`,
  `unif_path_bounds`, `measureReal_naUnifHeight_flat_ge_le`: `lemma:path_bounds` (L214–232) and
  its multi-source flat-box version (L405–415).

## Main declarations

* `Papers.«arxiv-2609.24056».extendSubProfile`,
  `Papers.«arxiv-2609.24056».extendSubProfile_applyUpdates`
* `Papers.«arxiv-2609.24056».naUnifState`, `Papers.«arxiv-2609.24056».naUnifHeight`,
  `Papers.«arxiv-2609.24056».naUnifRadius`
* `Papers.«arxiv-2609.24056».validSiteSeqFinset`,
  `Papers.«arxiv-2609.24056».measureReal_unifMarkChainEvent_le`
* `Papers.«arxiv-2609.24056».measureReal_naUnifHeight_seed_ge_le`,
  `Papers.«arxiv-2609.24056».measureReal_naUnifRadius_seed_ge_le`,
  `Papers.«arxiv-2609.24056».unif_path_bounds`,
  `Papers.«arxiv-2609.24056».measureReal_naUnifHeight_flat_ge_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- `lemma:path_bounds` (L214–232)
- Multi-source flat-box path bound in `lemma:mean_spacings` (L405–415).

## Formalization notes

None.
-/

public section

open SimpleGraph Combinatorics.Grid Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2609_24056

/-! ### Sub-profile extension and finite-box observables -/

section SubProfileAndObservables

/-- Canonical extension of a sub-box profile `f : ↥Λ → WithBot α` to `Fin d → ℤ`, setting sites
outside `Λ` to `⊥`. -/
def extendSubProfile {d : ℕ} {α : Type*} (Λ : Finset (Fin d → ℤ)) (f : ↥Λ → WithBot α)
    (x : Fin d → ℤ) : WithBot α :=
  if h : x ∈ Λ then f ⟨x, h⟩ else ⊥

/-- Definitional expansion of `extendSubProfile`. -/
theorem extendSubProfile_def {d : ℕ} {α : Type*} (Λ : Finset (Fin d → ℤ))
    (f : ↥Λ → WithBot α) (x : Fin d → ℤ) :
    extendSubProfile Λ f x = if h : x ∈ Λ then f ⟨x, h⟩ else ⊥ := by rfl

/-- Evaluation of `extendSubProfile` on a site `x ∈ Λ`. -/
@[simp]
theorem extendSubProfile_of_mem {d : ℕ} {α : Type*} (Λ : Finset (Fin d → ℤ))
    (f : ↥Λ → WithBot α) {x : Fin d → ℤ} (hx : x ∈ Λ) :
    extendSubProfile Λ f x = f ⟨x, hx⟩ := by
  rw [extendSubProfile_def, dite_eq_left hx]

/-- Evaluation of `extendSubProfile` on a site `x ∉ Λ`. -/
@[simp]
theorem extendSubProfile_of_notMem {d : ℕ} {α : Type*} (Λ : Finset (Fin d → ℤ))
    (f : ↥Λ → WithBot α) {x : Fin d → ℤ} (hx : x ∉ Λ) :
    extendSubProfile Λ f x = ⊥ := by
  rw [extendSubProfile_def, dite_eq_right hx]

/-- `extendSubProfile Λ` is monotone in `f`. -/
theorem extendSubProfile_mono {d : ℕ} {α : Type*} [LE α] (Λ : Finset (Fin d → ℤ))
    {f g : ↥Λ → WithBot α} (h : f ≤ g) :
    extendSubProfile Λ f ≤ extendSubProfile Λ g := fun x ↦ by
  by_cases hx : x ∈ Λ
  · simp [hx, h ⟨x, hx⟩]
  · simp [hx]

/-- Extending a sub-box `seedProfile x₀` yields `seedProfile x₀.1` on `ℤ^d`. -/
theorem extendSubProfile_seedProfile {d : ℕ} {α : Type*} [Zero α]
    (Λ : Finset (Fin d → ℤ)) (x₀ : ↥Λ) :
    extendSubProfile Λ (seedProfile (α := α) x₀) = seedProfile (α := α) x₀.1 := by
  ext z
  by_cases hz : z ∈ Λ
  · by_cases hzx : z = x₀.1
    · subst hzx
      simp [hz]
    · have hne : (⟨z, hz⟩ : ↥Λ) ≠ x₀ := fun h ↦ hzx (congrArg Subtype.val h)
      simp [hz, hzx, hne]
  · have hzx : z ≠ x₀.1 := fun h ↦ hz (h ▸ x₀.2)
    simp [hz, hzx]

/-- Extending a sub-box `flatBoxProfile A` yields `flatBoxProfile (A.image Subtype.val)` on
`ℤ^d`. -/
theorem extendSubProfile_flatBoxProfile {d : ℕ} {α : Type*} [Zero α]
    (Λ : Finset (Fin d → ℤ)) (A : Finset ↥Λ) :
    extendSubProfile Λ (flatBoxProfile (α := α) A) =
      flatBoxProfile (α := α) (A.image Subtype.val) := by
  ext z
  by_cases hz : z ∈ Λ
  · by_cases hzA : (⟨z, hz⟩ : ↥Λ) ∈ A
    · have him : z ∈ A.image Subtype.val := Finset.mem_image.mpr ⟨⟨z, hz⟩, hzA, rfl⟩
      simp [hz, hzA, him]
    · have him : z ∉ A.image Subtype.val := by
        intro him
        rw [Finset.mem_image] at him
        rcases him with ⟨w, hwA, rfl⟩
        exact hzA hwA
      simp [hz, hzA, him]
  · have him : z ∉ A.image Subtype.val := by
      intro him
      rw [Finset.mem_image] at him
      rcases him with ⟨w, _, rfl⟩
      exact hz w.2
    simp [hz, him]

/-- `extendSubProfile Λ` intertwines `naUpdate (subBoxAdj Λ)` and `naUpdate (boxAdj Λ)`. -/
theorem extendSubProfile_naUpdate {d : ℕ} {α : Type*} [Add α] [One α] [LinearOrder α]
    (Λ : Finset (Fin d → ℤ)) (x₀ : ↥Λ) (η : ↥Λ → WithBot α) :
    extendSubProfile Λ (naUpdate (subBoxAdj Λ) x₀ η) =
      naUpdate (boxAdj Λ) x₀.1 (extendSubProfile Λ η) := by
  ext z
  by_cases hz : z ∈ Λ
  · rw [extendSubProfile_of_mem Λ _ hz]
    by_cases hzx : z = x₀.1
    · subst hzx
      have heq : (⟨x₀.1, hz⟩ : ↥Λ) = x₀ := Subtype.ext rfl
      rw [heq, naUpdate_self, naUpdate_self, extendSubProfile_of_mem Λ η x₀.2]
    · have hne : (⟨z, hz⟩ : ↥Λ) ≠ x₀ := fun h ↦ hzx (congrArg Subtype.val h)
      by_cases hadj : (⟨z, hz⟩ : ↥Λ) ∈ subBoxAdj Λ x₀
      · have hadj' : z ∈ boxAdj Λ x₀.1 :=
          mem_boxAdj_iff.mpr ⟨x₀.2, hz, mem_subBoxAdj_iff.mp hadj⟩
        rw [naUpdate_of_mem (subBoxAdj Λ) (self_not_mem_subBoxAdj Λ) hadj,
          naUpdate_of_mem (boxAdj Λ) (self_not_mem_boxAdj Λ) hadj',
          extendSubProfile_of_mem Λ η hz, extendSubProfile_of_mem Λ η x₀.2]
      · have hadj' : z ∉ boxAdj Λ x₀.1 := fun h ↦
          hadj (mem_subBoxAdj_iff.mpr (mem_boxAdj_iff.mp h).2.2)
        rw [naUpdate_of_notMem (subBoxAdj Λ) hne hadj,
          naUpdate_of_notMem (boxAdj Λ) hzx hadj',
          extendSubProfile_of_mem Λ η hz]
  · rw [extendSubProfile_of_notMem Λ _ hz]
    have hne : z ≠ x₀.1 := fun h ↦ hz (h ▸ x₀.2)
    have hadj' : z ∉ boxAdj Λ x₀.1 := fun h ↦ hz (mem_of_mem_boxAdj h)
    rw [naUpdate_of_notMem (boxAdj Λ) hne hadj', extendSubProfile_of_notMem Λ η hz]

/-- `extendSubProfile Λ` intertwines `applyUpdates (subBoxAdj Λ)` and
`applyUpdates (boxAdj Λ)`. -/
theorem extendSubProfile_applyUpdates {d : ℕ} {α : Type*} [Add α] [One α] [LinearOrder α]
    (Λ : Finset (Fin d → ℤ)) (xs : List ↥Λ) (η₀ : ↥Λ → WithBot α) :
    extendSubProfile Λ (applyUpdates (subBoxAdj Λ) xs η₀) =
      applyUpdates (boxAdj Λ) (xs.map Subtype.val) (extendSubProfile Λ η₀) := by
  induction xs generalizing η₀ with
  | nil => simp [applyUpdates_nil]
  | cons x xs ih =>
    rw [List.map_cons, applyUpdates_cons, applyUpdates_cons, ih, extendSubProfile_naUpdate]

/-- Finite-box autonomous next-arrival state at time `t` on `UnifSample ↥Λ` started from `η₀`. -/
noncomputable def naUnifState {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) : ↥Λ → WithBot ℕ :=
  applyUpdates (subBoxAdj Λ) (unifMarkList t u) η₀

/-- Definitional expansion of `naUnifState`. -/
theorem naUnifState_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) :
    naUnifState Λ η₀ t u = applyUpdates (subBoxAdj Λ) (unifMarkList t u) η₀ := by rfl

/-- Pointwise evaluation of `naUnifState`. -/
@[simp]
theorem naUnifState_apply {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) (x : ↥Λ) :
    naUnifState Λ η₀ t u x = applyUpdates (subBoxAdj Λ) (unifMarkList t u) η₀ x := by rfl

/-- Monotonicity of `naUnifState` in the initial configuration `η₀`. -/
theorem naUnifState_mono {d : ℕ} (Λ : Finset (Fin d → ℤ)) {η₁ η₂ : ↥Λ → WithBot ℕ}
    (h : η₁ ≤ η₂) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    naUnifState Λ η₁ t u ≤ naUnifState Λ η₂ t u :=
  applyUpdates_mono (subBoxAdj Λ) (unifMarkList t u) h

/-- Maximum height observable `H_t` of `naUnifState` on `↥Λ`. -/
noncomputable def naUnifHeight {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) : ℕ :=
  boxHeightSup Finset.univ (naUnifState Λ η₀ t u)

/-- Definitional expansion of `naUnifHeight`. -/
theorem naUnifHeight_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) :
    naUnifHeight Λ η₀ t u = boxHeightSup Finset.univ (naUnifState Λ η₀ t u) := by rfl

/-- Monotonicity of `naUnifHeight` in the initial configuration `η₀`. -/
theorem naUnifHeight_mono {d : ℕ} (Λ : Finset (Fin d → ℤ)) {η₁ η₂ : ↥Λ → WithBot ℕ}
    (h : η₁ ≤ η₂) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    naUnifHeight Λ η₁ t u ≤ naUnifHeight Λ η₂ t u :=
  boxHeightSup_mono Finset.Subset.rfl (naUnifState_mono Λ h t u)

/-- `ℓ^1` support radius observable `R_t` of `naUnifState` on `Λ`. -/
noncomputable def naUnifRadius {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) : ℕ :=
  supportRadius Λ (extendSubProfile Λ (naUnifState Λ η₀ t u))

/-- Definitional expansion of `naUnifRadius`. -/
theorem naUnifRadius_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) (u : UnifSample ↥Λ) :
    naUnifRadius Λ η₀ t u = supportRadius Λ (extendSubProfile Λ (naUnifState Λ η₀ t u)) := by rfl

/-- Monotonicity of `naUnifRadius` in the initial configuration `η₀`. -/
theorem naUnifRadius_mono {d : ℕ} (Λ : Finset (Fin d → ℤ)) {η₁ η₂ : ↥Λ → WithBot ℕ}
    (h : η₁ ≤ η₂) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    naUnifRadius Λ η₁ t u ≤ naUnifRadius Λ η₂ t u :=
  supportRadius_mono Finset.Subset.rfl (extendSubProfile_mono Λ (naUnifState_mono Λ h t u))

/-- Every preimage `{u | naUnifState Λ η₀ t u ∈ S}` is measurable in `UnifSample ↥Λ`. -/
theorem measurableSet_naUnifState {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) (S : Set (↥Λ → WithBot ℕ)) :
    MeasurableSet {u : UnifSample ↥Λ | naUnifState Λ η₀ t u ∈ S} := by
  have heq : {u : UnifSample ↥Λ | naUnifState Λ η₀ t u ∈ S} =
      {u : UnifSample ↥Λ | unifMarkList t u ∈
        {xs : List ↥Λ | applyUpdates (subBoxAdj Λ) xs η₀ ∈ S}} := by
    ext u
    simp [naUnifState_def]
  rw [heq]
  exact measurableSet_comp_unifMarkList t _

/-- Measurability of `naUnifState Λ η₀ t` with respect to any measurable space structure on
`↥Λ → WithBot ℕ`. -/
theorem measurable_naUnifState {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η₀ : ↥Λ → WithBot ℕ)
    (t : ℝ≥0) {m : MeasurableSpace (↥Λ → WithBot ℕ)} :
    @Measurable (UnifSample ↥Λ) (↥Λ → WithBot ℕ) _ m (naUnifState Λ η₀ t) :=
  fun S _ ↦ measurableSet_naUnifState Λ η₀ t S

/-- Measurability of `naUnifHeight Λ η₀ t`. -/
theorem measurable_naUnifHeight {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) :
    Measurable (naUnifHeight Λ η₀ t) := by
  intro S _
  have heq : naUnifHeight Λ η₀ t ⁻¹' S =
      {u : UnifSample ↥Λ | unifMarkList t u ∈
        {xs : List ↥Λ | boxHeightSup Finset.univ (applyUpdates (subBoxAdj Λ) xs η₀) ∈ S}} := by
    ext u
    simp [naUnifHeight_def, naUnifState_def]
  rw [heq]
  exact measurableSet_comp_unifMarkList t _

/-- Measurability of `naUnifRadius Λ η₀ t`. -/
theorem measurable_naUnifRadius {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) :
    Measurable (naUnifRadius Λ η₀ t) := by
  intro S _
  have heq : naUnifRadius Λ η₀ t ⁻¹' S =
      {u : UnifSample ↥Λ | unifMarkList t u ∈
        {xs : List ↥Λ |
          supportRadius Λ (extendSubProfile Λ (applyUpdates (subBoxAdj Λ) xs η₀)) ∈ S}} := by
    ext u
    simp [naUnifRadius_def, naUnifState_def]
  rw [heq]
  exact measurableSet_comp_unifMarkList t _

/-- Measurability of the height threshold event `{u | k ≤ naUnifHeight Λ η₀ t u}`. -/
theorem measurableSet_le_naUnifHeight {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) (k : ℕ) :
    MeasurableSet {u : UnifSample ↥Λ | k ≤ naUnifHeight Λ η₀ t u} :=
  (measurable_naUnifHeight Λ η₀ t) measurableSet_Ici

/-- Measurability of the support-radius threshold event `{u | k ≤ naUnifRadius Λ η₀ t u}`. -/
theorem measurableSet_le_naUnifRadius {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (η₀ : ↥Λ → WithBot ℕ) (t : ℝ≥0) (k : ℕ) :
    MeasurableSet {u : UnifSample ↥Λ | k ≤ naUnifRadius Λ η₀ t u} :=
  (measurable_naUnifRadius Λ η₀ t) measurableSet_Ici

end SubProfileAndObservables

/-! ### Hit-chain counting and path bounds (`lemma:path_bounds`) -/

section HitChainCounting

/-- Finset of valid `k`-step site sequences `(x_0, …, x_{k-1})` in `V` starting at `x₀` such that
`x_{i+1} ∈ insert x_i (adj x_i)` for all `i + 1 < k`. -/
def validSiteSeqFinset {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → Finset V) (x₀ : V) (k : ℕ) : Finset (Fin k → V) :=
  Finset.univ.filter fun seq : Fin k → V ↦
    (if hk : 0 < k then seq ⟨0, hk⟩ = x₀ else True) ∧
    (∀ i : Fin (k - 1),
      seq ⟨i.1 + 1, by omega⟩ ∈ insert (seq ⟨i.1, by omega⟩) (adj (seq ⟨i.1, by omega⟩)))

/-- Definitional expansion of `validSiteSeqFinset`. -/
theorem validSiteSeqFinset_def {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → Finset V) (x₀ : V) (k : ℕ) :
    validSiteSeqFinset adj x₀ k =
      Finset.univ.filter fun seq : Fin k → V ↦
        (if hk : 0 < k then seq ⟨0, hk⟩ = x₀ else True) ∧
        (∀ i : Fin (k - 1),
          seq ⟨i.1 + 1, by omega⟩ ∈
            insert (seq ⟨i.1, by omega⟩) (adj (seq ⟨i.1, by omega⟩))) := by
  rfl

/-- Membership characterization for `validSiteSeqFinset`. -/
@[simp]
theorem mem_validSiteSeqFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → Finset V} {x₀ : V} {k : ℕ} {seq : Fin k → V} :
    seq ∈ validSiteSeqFinset adj x₀ k ↔
      ((hk : 0 < k) → seq ⟨0, hk⟩ = x₀) ∧
      (∀ i : ℕ, (hi : i + 1 < k) →
        seq ⟨i + 1, hi⟩ ∈
          insert (seq ⟨i, Nat.lt_of_succ_lt hi⟩) (adj (seq ⟨i, Nat.lt_of_succ_lt hi⟩))) := by
  rw [validSiteSeqFinset_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0, hstep⟩
    refine ⟨fun hk ↦ ?_, fun i hi ↦ ?_⟩
    · simpa [hk] using h0
    · exact hstep ⟨i, by omega⟩
  · rintro ⟨h0, hstep⟩
    refine ⟨?_, fun i ↦ hstep i.1 (by omega)⟩
    split_ifs with hk
    exact h0 hk

/-- Cardinality bound `(validSiteSeqFinset adj x₀ k).card ≤ (M + 1) ^ (k - 1)` when every site
has `(adj s).card ≤ M`. -/
theorem card_validSiteSeqFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → Finset V) {M : ℕ} (hM : ∀ s : V, (adj s).card ≤ M) (x₀ : V) :
    ∀ {k : ℕ}, 1 ≤ k → (validSiteSeqFinset adj x₀ k).card ≤ (M + 1) ^ (k - 1)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    have hsub : validSiteSeqFinset adj x₀ 1 ⊆ {fun _ ↦ x₀} := fun seq hseq ↦ by
      rw [Finset.mem_singleton]
      ext i
      rw [Fin.eq_zero i]
      exact ((mem_validSiteSeqFinset_iff.mp hseq).1 Nat.zero_lt_one)
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  | m + 2, _ => by
    have ih := card_validSiteSeqFinset_le adj hM x₀ (k := m + 1) (by omega)
    let splitSigma : (Fin (m + 2) → V) → Σ _ : (Fin (m + 1) → V), V :=
      fun seq ↦ ⟨fun i ↦ seq i.castSucc, seq (Fin.last (m + 1))⟩
    have hinj : Function.Injective splitSigma := by
      intro s₁ s₂ h
      rcases Sigma.ext_iff.mp h with ⟨hinit, hlast⟩
      have hinit' : (fun i : Fin (m + 1) ↦ s₁ i.castSucc) = fun i ↦ s₂ i.castSucc := hinit
      have hlast' : s₁ (Fin.last (m + 1)) = s₂ (Fin.last (m + 1)) := eq_of_heq hlast
      ext j
      refine Fin.lastCases ?_ (fun i ↦ congrFun hinit' i) j
      exact hlast'
    let target : Finset (Σ _ : (Fin (m + 1) → V), V) :=
      (validSiteSeqFinset adj x₀ (m + 1)).sigma fun init ↦
        insert (init (Fin.last m)) (adj (init (Fin.last m)))
    have himg : (validSiteSeqFinset adj x₀ (m + 2)).image splitSigma ⊆ target := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨seq, hseq, rfl⟩
      obtain ⟨h0, hstep⟩ := mem_validSiteSeqFinset_iff.mp hseq
      rw [Finset.mem_sigma]
      refine ⟨mem_validSiteSeqFinset_iff.mpr ⟨fun hk ↦ h0 (by omega), fun i hi ↦ ?_⟩, ?_⟩
      · exact hstep i (by omega)
      · exact hstep m (by omega)
    have hcard_le : (validSiteSeqFinset adj x₀ (m + 2)).card ≤ target.card :=
      (Finset.card_image_of_injective _ hinj).symm.trans_le (Finset.card_le_card himg)
    have htarget : target.card ≤ (validSiteSeqFinset adj x₀ (m + 1)).card * (M + 1) := by
      rw [Finset.card_sigma]
      calc ∑ init ∈ validSiteSeqFinset adj x₀ (m + 1),
              (insert (init (Fin.last m)) (adj (init (Fin.last m)))).card
          ≤ ∑ _init ∈ validSiteSeqFinset adj x₀ (m + 1), (M + 1) := by
            refine Finset.sum_le_sum fun init _ ↦ ?_
            exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hM _) 1)
        _ = (validSiteSeqFinset adj x₀ (m + 1)).card * (M + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
    calc (validSiteSeqFinset adj x₀ (m + 2)).card
        ≤ target.card := hcard_le
      _ ≤ (validSiteSeqFinset adj x₀ (m + 1)).card * (M + 1) := htarget
      _ ≤ (M + 1) ^ ((m + 1) - 1) * (M + 1) := Nat.mul_le_mul_right (M + 1) ih
      _ = (M + 1) ^ ((m + 2) - 1) := by
          rw [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, pow_succ]

/-- For `subBoxAdj Λ`, `validSiteSeqFinset (subBoxAdj Λ) x₀ k` has cardinality at most
`(2 * d + 1) ^ (k - 1)` when `1 ≤ k`. -/
theorem card_validSiteSeqFinset_subBoxAdj_le {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (x₀ : ↥Λ) {k : ℕ} (hk : 1 ≤ k) :
    (validSiteSeqFinset (subBoxAdj Λ) x₀ k).card ≤ (2 * d + 1) ^ (k - 1) :=
  card_validSiteSeqFinset_le (subBoxAdj Λ) (card_subBoxAdj_le Λ) x₀ hk

/-- Extracting an ordered index subset `I` of size `k` and a valid site sequence `seq` from any
`HitChain adj x₀ (List.ofFn v) k`. -/
theorem exists_mem_powersetCard_mem_validSiteSeqFinset_of_hitChain {V : Type*} [Fintype V]
    [DecidableEq V] {adj : V → Finset V} {x₀ : V} {m k : ℕ} {v : Fin m → V}
    (h : HitChain adj x₀ (List.ofFn v) k) :
    ∃ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∃ hI : I.card = k, ∃ seq ∈ validSiteSeqFinset adj x₀ k,
        ∀ i : Fin k, v ((I.orderEmbOfFin hI) i) = seq i := by
  let idx : Fin k → Fin m := fun i ↦ Fin.cast List.length_ofFn (h.indices i)
  have hmono : StrictMono idx := fun i j hij ↦ h.strictMono hij
  let I : Finset (Fin m) := Finset.univ.image idx
  have hI : I.card = k := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  have hImem : I ∈ (Finset.univ : Finset (Fin m)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩
  have hord : idx = ⇑(I.orderEmbOfFin hI) :=
    Finset.orderEmbOfFin_unique hI (fun i ↦ Finset.mem_image_of_mem idx (Finset.mem_univ i)) hmono
  have hseq : h.sites ∈ validSiteSeqFinset adj x₀ k :=
    mem_validSiteSeqFinset_iff.mpr ⟨h.head_eq, h.step_mem⟩
  refine ⟨I, hImem, hI, h.sites, hseq, fun i ↦ ?_⟩
  have hget := h.get_eq i
  rw [List.get_eq_getElem, List.getElem_ofFn] at hget
  rw [← hord]
  exact hget

/-- Cylinder probability under `unifMarkMeasure V` at any injective finite index tuple `idx` and
target sequence `seq`. -/
theorem unifMarkMeasure_cylinder_eq (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {k : ℕ} {idx : Fin k → ℕ}
    (hidx : Function.Injective idx) (seq : Fin k → V) :
    unifMarkMeasure V {ms : ℕ → V | ∀ i : Fin k, ms (idx i) = seq i} =
      ((Fintype.card V : ℝ≥0∞)⁻¹) ^ k := by
  let s : Finset ℕ := Finset.univ.image idx
  let t (n : ℕ) : Set V := ⋂ (i : Fin k) (_ : idx i = n), {seq i}
  have hset : {ms : ℕ → V | ∀ i : Fin k, ms (idx i) = seq i} = (s : Set ℕ).pi t := by
    ext ms
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and, t, Set.mem_iInter, Set.mem_singleton_iff, s]
    constructor
    · intro hms n ⟨i, hi⟩ j hj
      have hij : i = j := hidx (hi.trans hj.symm)
      subst hij
      rw [← hi]
      exact hms i
    · intro hpi i
      exact hpi (idx i) ⟨i, rfl⟩ i rfl
  have hmt : ∀ n ∈ s, MeasurableSet (t n) := fun n _ ↦
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_singleton (seq i)
  rw [hset, unifMarkMeasure_def, Measure.infinitePi_pi _ hmt,
    Finset.prod_image (fun i _ j _ hij ↦ hidx hij)]
  have hfib : ∀ i : Fin k, t (idx i) = {seq i} := fun i ↦ by
    ext x
    simp only [t, Set.mem_iInter, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h i rfl, fun hx j hj ↦ (hidx hj) ▸ hx⟩
  simp_rw [hfib]
  have hsingle : ∀ x : V, (PMF.uniformFintype V).toMeasure {x} = (Fintype.card V : ℝ≥0∞)⁻¹ :=
    fun x ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformFintype_apply]
  simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Fixed-length union bound under `unifMarkMeasure ↥Λ` for the existence of a `k`-step
`HitChain` in `m` uniform marks. -/
theorem measureReal_unifMark_hitChain_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (x₀ : ↥Λ) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (unifMarkMeasure ↥Λ).real
        {ms : ℕ → ↥Λ | Nonempty (HitChain (subBoxAdj Λ) x₀
          (List.ofFn fun i : Fin m ↦ ms i.1) k)} ≤
      (m.choose k : ℝ) * (2 * d + 1 : ℝ) ^ (k - 1) * ((Fintype.card ↥Λ : ℝ)⁻¹) ^ k := by
  let E : Set (ℕ → ↥Λ) :=
    {ms | Nonempty (HitChain (subBoxAdj Λ) x₀ (List.ofFn fun i : Fin m ↦ ms i.1) k)}
  let P := (Finset.univ : Finset (Fin m)).powersetCard k
  let Q := validSiteSeqFinset (subBoxAdj Λ) x₀ k
  let idxFinset := P.attach ×ˢ Q
  let A : {I // I ∈ P} × (Fin k → ↥Λ) → Set (ℕ → ↥Λ) := fun p ↦
    {ms | ∀ i : Fin k,
      ms ((p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2) i).1 = p.2 i}
  have hsub : E ⊆ ⋃ p ∈ idxFinset, A p := by
    intro ms hms
    rcases hms with ⟨hc⟩
    obtain ⟨I, hImem, hIcard, seq, hseq, heq⟩ :=
      exists_mem_powersetCard_mem_validSiteSeqFinset_of_hitChain hc
    refine Set.mem_iUnion₂.mpr ⟨(⟨I, hImem⟩, seq), Finset.mem_product.mpr
      ⟨Finset.mem_attach P ⟨I, hImem⟩, hseq⟩, fun i ↦ ?_⟩
    simpa only [A, Set.mem_ofPred_eq] using heq i
  have hA_meas : ∀ p ∈ idxFinset,
      unifMarkMeasure ↥Λ (A p) = ((Fintype.card ↥Λ : ℝ≥0∞)⁻¹) ^ k := fun p _ ↦ by
    have hinj : Function.Injective fun i : Fin k ↦
        ((p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2) i).1 :=
      Fin.val_injective.comp (p.1.1.orderEmbOfFin _).injective
    exact unifMarkMeasure_cylinder_eq ↥Λ hinj p.2
  have hbound_enn : unifMarkMeasure ↥Λ E ≤
      ((m.choose k * (2 * d + 1) ^ (k - 1) : ℕ) : ℝ≥0∞) *
        ((Fintype.card ↥Λ : ℝ≥0∞)⁻¹) ^ k := by
    calc unifMarkMeasure ↥Λ E
        ≤ unifMarkMeasure ↥Λ (⋃ p ∈ idxFinset, A p) := measure_mono hsub
      _ ≤ ∑ p ∈ idxFinset, unifMarkMeasure ↥Λ (A p) := measure_biUnion_finset_le idxFinset A
      _ = ∑ _p ∈ idxFinset, ((Fintype.card ↥Λ : ℝ≥0∞)⁻¹) ^ k := Finset.sum_congr rfl hA_meas
      _ = (idxFinset.card : ℝ≥0∞) * ((Fintype.card ↥Λ : ℝ≥0∞)⁻¹) ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m.choose k * (2 * d + 1) ^ (k - 1) : ℕ) : ℝ≥0∞) *
            ((Fintype.card ↥Λ : ℝ≥0∞)⁻¹) ^ k := by
          gcongr
          rw [Finset.card_product, Finset.card_attach]
          have hP : P.card = m.choose k := by
            simp [P, Finset.card_powersetCard]
          have hQ : Q.card ≤ (2 * d + 1) ^ (k - 1) :=
            card_validSiteSeqFinset_subBoxAdj_le Λ x₀ hk
          rw [hP]
          exact Nat.mul_le_mul_left _ hQ
  have hcard_ne : (Fintype.card ↥Λ : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv_ne : (Fintype.card ↥Λ : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hcard_ne
  have hrhs_ne : ((m.choose k * (2 * d + 1) ^ (k - 1) : ℕ) : ℝ≥0∞) *
      ((Fintype.card ↥Λ : ℝ≥0∞)⁻¹) ^ k ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hinv_ne)
  have hreal := ENNReal.toReal_mono hrhs_ne hbound_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast] at hreal
  change (unifMarkMeasure ↥Λ).real E ≤ _
  refine hreal.trans_eq ?_
  push_cast
  ring

private noncomputable def unifTimeCount (t : ℝ≥0) (ts : ℕ → ℝ) : ℕ :=
  renewalCountNat (fun n w ↦ Real.toNNReal (w n)) t ts

private theorem unifCount_eq_unifTimeCount {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    unifCount t u = unifTimeCount t (unifTimes u) := by
  have harr : ∀ n, arrival unifWaitNN n u =
      arrival (fun n w ↦ Real.toNNReal (w n)) n (unifTimes u) := fun n ↦ by
    simp [arrival_def, unifWaitNN_apply, unifTimes_apply]
  have hfun : (fun n ↦ arrival unifWaitNN n u) =
      fun n ↦ arrival (fun n w ↦ Real.toNNReal (w n)) n (unifTimes u) := funext harr
  rw [unifCount_def, unifTimeCount, renewalCountNat_def, renewalCountNat_def,
    renewalCount_def, renewalCount_def]
  simp only [harr]
  rw [hfun]

private theorem measurable_unifTimeCount (t : ℝ≥0) : Measurable (unifTimeCount t) :=
  measurable_renewalCountNat (fun n ↦ (measurable_pi_apply n).real_toNNReal) t

private theorem unifTimeMeasure_preimage_unifTimeCount (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] (t : ℝ≥0) (m : ℕ) :
    unifTimeMeasure V {ts : ℕ → ℝ | unifTimeCount t ts = m} =
      poissonMeasure ((Fintype.card V : ℝ≥0) * t) {m} := by
  have hm_tc : Measurable (unifTimeCount t) := measurable_unifTimeCount t
  have hm_times : Measurable (unifTimes (V := V)) := by
    have hfun : (unifTimes (V := V)) = fun u k ↦ (u k).1 :=
      funext fun u ↦ funext fun k ↦ unifTimes_apply u k
    rw [hfun]
    exact measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hpre : unifTimes (V := V) ⁻¹' {ts : ℕ → ℝ | unifTimeCount t ts = m} =
      {u : UnifSample V | unifCount t u = m} := by
    ext u
    simp [unifCount_eq_unifTimeCount]
  calc unifTimeMeasure V {ts : ℕ → ℝ | unifTimeCount t ts = m}
      = ((unifClockMeasure V).map unifTimes) (unifTimeCount t ⁻¹' {m}) := by
        rw [(hasLaw_unifTimes V).map_eq]; rfl
    _ = unifClockMeasure V {u : UnifSample V | unifCount t u = m} := by
        rw [Measure.map_apply hm_times (hm_tc (measurableSet_singleton m))]
        exact congrArg _ hpre
    _ = ((unifClockMeasure V).map (unifCount t)) {m} := by
        rw [Measure.map_apply (measurable_unifCount t) (measurableSet_singleton m)]
        rfl
    _ = poissonMeasure ((Fintype.card V : ℝ≥0) * t) {m} := by
        rw [(hasLaw_unifCount_poissonMeasure V t).map_eq]

/-- **Continuous-time hit-chain exponential bound**: under `unifClockMeasure ↥Λ`, the probability
that `unifMarkList t u` contains a `k`-step hit chain starting at `x₀` is at most
`exp (exp 1 * (2 * d + 1) * t - k)` for `1 ≤ k`. -/
theorem measureReal_unifMarkChainEvent_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (x₀ : ↥Λ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (unifClockMeasure ↥Λ).real
        {u : UnifSample ↥Λ | Nonempty (HitChain (subBoxAdj Λ) x₀ (unifMarkList t u) k)} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  let _ := isProbabilityMeasure_unifTimeMeasure ↥Λ
  let B (m : ℕ) : Set (UnifSample ↥Λ) :=
    {u | unifCount t u = m} ∩
      {u | Nonempty (HitChain (subBoxAdj Λ) x₀ (List.ofFn fun i : Fin m ↦ (u i.1).2) k)}
  let T (m : ℕ) : Set (ℕ → ℝ) := {ts | unifTimeCount t ts = m}
  let M (m : ℕ) : Set (ℕ → ↥Λ) :=
    {ms | Nonempty (HitChain (subBoxAdj Λ) x₀ (List.ofFn fun i : Fin m ↦ ms i.1) k)}
  have hsplit : {u : UnifSample ↥Λ | Nonempty (HitChain (subBoxAdj Λ) x₀ (unifMarkList t u) k)} =
      ⋃ m : ℕ, B m := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, B, Set.mem_inter_iff]
    constructor
    · intro hu
      refine ⟨unifCount t u, rfl, ?_⟩
      simpa only [unifMarkList_def] using hu
    · rintro ⟨m, rfl, hu⟩
      simpa only [unifMarkList_def] using hu
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
      simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq] at hu1 hu2
      exact hne (hu1.1.symm.trans hu2.1)
  have hT_meas : ∀ m, MeasurableSet (T m) := fun m ↦
    (measurable_unifTimeCount t) (measurableSet_singleton m)
  have hM_meas : ∀ m, MeasurableSet (M m) := fun m ↦ by
    have hm' : Measurable fun (ms : ℕ → ↥Λ) (i : Fin m) ↦ ms i.1 :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    change MeasurableSet ((fun (ms : ℕ → ↥Λ) (i : Fin m) ↦ ms i.1) ⁻¹'
      {v : Fin m → ↥Λ | Nonempty (HitChain (subBoxAdj Λ) x₀ (List.ofFn v) k)})
    exact hm' (Set.Finite.measurableSet (Set.toFinite _))
  have hpre : ∀ m, B m = (unifToProdEquiv ↥Λ) ⁻¹' (T m ×ˢ M m) := fun m ↦ by
    ext u
    simp only [B, T, M, Set.mem_inter_iff, Set.mem_preimage, unifToProdEquiv_apply,
      Set.mem_prod, Set.mem_ofPred_eq, unifCount_eq_unifTimeCount, unifMarks_apply]
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦ by
    rw [hpre m]
    exact (unifToProdEquiv ↥Λ).measurable ((hT_meas m).prod (hM_meas m))
  let N : ℕ := Fintype.card ↥Λ
  let r : ℝ≥0 := (N : ℝ≥0) * t
  let c : ℝ := (2 * d + 1 : ℝ) ^ (k - 1) / (k ! : ℝ) * ((N : ℝ)⁻¹) ^ k
  let g (m : ℕ) : ℝ := c * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / m ! * (m.descFactorial k : ℝ))
  have hc_nonneg : 0 ≤ c := by positivity
  have hB_eq : ∀ m, unifClockMeasure ↥Λ (B m) = poissonMeasure r {m} * unifMarkMeasure ↥Λ (M m) :=
    fun m ↦ by
      rw [hpre m, (measurePreserving_unifToProd ↥Λ).measure_preimage
          ((hT_meas m).prod (hM_meas m)).nullMeasurableSet,
        Measure.prod_prod, unifTimeMeasure_preimage_unifTimeCount]
  have hB_le : ∀ m, unifClockMeasure ↥Λ (B m) ≤ ENNReal.ofReal (g m) := fun m ↦ by
    rw [hB_eq m, poissonMeasure_singleton, ← ofReal_measureReal (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm_le := measureReal_unifMark_hitChain_le Λ x₀ m hk
    have hmul := mul_le_mul_of_nonneg_left hm_le (a := Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / m !)
      (by positivity)
    refine hmul.trans_eq ?_
    have hfac : (m.descFactorial k : ℝ) = (k ! : ℝ) * (m.choose k : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [g, c, N]
    rw [hfac]
    field_simp
  have hsum : HasSum g (c * (r : ℝ) ^ k) :=
    (hasSum_descFactorial_poissonMeasure r k).mul_left c
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m ↦ mul_nonneg hc_nonneg (by positivity)
  have henn_bound : unifClockMeasure ↥Λ
      {u : UnifSample ↥Λ | Nonempty (HitChain (subBoxAdj Λ) x₀ (unifMarkList t u) k)} ≤
      ENNReal.ofReal (c * (r : ℝ) ^ k) := by
    rw [hsplit, measure_iUnion hdisj hB_meas]
    calc ∑' m : ℕ, unifClockMeasure ↥Λ (B m)
        ≤ ∑' m : ℕ, ENNReal.ofReal (g m) := tsum_le_tsum hB_le
      _ = ENNReal.ofReal (∑' m : ℕ, g m) :=
          (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hsum.summable).symm
      _ = ENNReal.ofReal (c * (r : ℝ) ^ k) := by rw [hsum.tsum_eq]
  have hreal_bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn_bound
  rw [ENNReal.toReal_ofReal (mul_nonneg hc_nonneg (by positivity))] at hreal_bound
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcr_eq : c * (r : ℝ) ^ k = (2 * d + 1 : ℝ) ^ (k - 1) * (t : ℝ) ^ k / (k ! : ℝ) := by
    have hr_cast : (r : ℝ) = (N : ℝ) * (t : ℝ) := by simp [r]
    dsimp only [c]
    rw [hr_cast, mul_pow, inv_pow]
    field_simp
  have hstep1 : (2 * d + 1 : ℝ) ^ (k - 1) * (t : ℝ) ^ k / (k ! : ℝ) ≤
      ((2 * d + 1 : ℝ) * (t : ℝ)) ^ k / (k ! : ℝ) := by
    have hpow : (2 * d + 1 : ℝ) ^ (k - 1) ≤ (2 * d + 1 : ℝ) ^ k :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le k 1)
    rw [mul_pow]
    gcongr
  have hstep2 : ((2 * d + 1 : ℝ) * (t : ℝ)) ^ k / (k ! : ℝ) =
      Real.exp (-(k : ℝ)) * ((Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ)) ^ k / (k ! : ℝ)) := by
    have hexp_k : (Real.exp 1) ^ k * Real.exp (-(k : ℝ)) = 1 := by
      rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ((2 * d + 1 : ℝ) * (t : ℝ)) ^ k / (k ! : ℝ)
        = ((Real.exp 1) ^ k * Real.exp (-(k : ℝ))) *
            (((2 * d + 1 : ℝ) * (t : ℝ)) ^ k / (k ! : ℝ)) := by rw [hexp_k, one_mul]
      _ = Real.exp (-(k : ℝ)) *
            ((Real.exp 1 * ((2 * d + 1 : ℝ) * (t : ℝ))) ^ k / (k ! : ℝ)) := by
          rw [mul_pow (Real.exp 1)]; ring
      _ = Real.exp (-(k : ℝ)) *
            ((Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ)) ^ k / (k ! : ℝ)) := by
          rw [mul_assoc (Real.exp 1)]
  have hstep3 : Real.exp (-(k : ℝ)) *
        ((Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ)) ^ k / (k ! : ℝ)) ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
    have hexp_le := Real.pow_div_factorial_le_exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ))
      (by positivity) k
    calc Real.exp (-(k : ℝ)) * ((Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ)) ^ k / (k ! : ℝ))
        ≤ Real.exp (-(k : ℝ)) * Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
          rw [← Real.exp_add, add_comm, ← sub_eq_add_neg]
  change (unifClockMeasure ↥Λ).real _ ≤ _
  exact hreal_bound.trans (hcr_eq.symm ▸ hstep1.trans (hstep2.trans_le hstep3))

/-- **Height tail bound (`lemma:path_bounds`, height part)**: for `x₀ : ↥Λ`, `t : ℝ≥0`, and
`k ≥ 1`, `P(H_t ≥ k) ≤ exp (e (2d + 1) t - k)`. -/
theorem measureReal_naUnifHeight_seed_ge_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (x₀ : ↥Λ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (unifClockMeasure ↥Λ).real {u | k ≤ naUnifHeight Λ (seedProfile x₀) t u} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  have hsub : {u : UnifSample ↥Λ | k ≤ naUnifHeight Λ (seedProfile x₀) t u} ⊆
      {u : UnifSample ↥Λ | Nonempty (HitChain (subBoxAdj Λ) x₀ (unifMarkList t u) k)} := by
    intro u hu
    rw [Set.mem_ofPred_eq, naUnifHeight_def, naUnifState_def, le_boxHeightSup_iff hk] at hu
    obtain ⟨v, _, hveq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (applyUpdates (subBoxAdj Λ) (unifMarkList t u) (seedProfile (α := ℕ) x₀))
    have hvle : (k : WithBot ℕ) ≤
        applyUpdates (subBoxAdj Λ) (unifMarkList t u) (seedProfile (α := ℕ) x₀) v := by
      simpa only [hveq] using hu
    obtain ⟨p, hp⟩ :=
      (le_applyUpdates_seedProfile_iff (self_not_mem_subBoxAdj Λ) _ x₀ v k).mp hvle
    exact p.exists_hitChain_of_le_weight hp
  exact (measureReal_mono hsub).trans (measureReal_unifMarkChainEvent_le Λ x₀ t hk)

/-- **Support-radius tail bound (`lemma:path_bounds`, radius part)**: when `0 ∈ Λ`, for `t : ℝ≥0`
and `k ≥ 1`, `P(R_t ≥ k) ≤ exp (e (2d + 1) t - k)`. -/
theorem measureReal_naUnifRadius_seed_ge_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (h0 : (0 : Fin d → ℤ) ∈ Λ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (unifClockMeasure ↥Λ).real {u | k ≤ naUnifRadius Λ (seedProfile ⟨0, h0⟩) t u} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  let x₀ : ↥Λ := ⟨0, h0⟩
  have hsub : {u : UnifSample ↥Λ | k ≤ naUnifRadius Λ (seedProfile x₀) t u} ⊆
      {u : UnifSample ↥Λ | Nonempty (HitChain (subBoxAdj Λ) x₀ (unifMarkList t u) k)} := by
    intro u hu
    rw [Set.mem_ofPred_eq, naUnifRadius_def, naUnifState_def, supportRadius_def] at hu
    let state := applyUpdates (subBoxAdj Λ) (unifMarkList t u) (seedProfile (α := ℕ) x₀)
    change k ≤ (supportFinset Λ (extendSubProfile Λ state)).sup intL1Norm at hu
    have hne : (supportFinset Λ (extendSubProfile Λ state)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.sup_empty] at hu
      change k ≤ 0 at hu
      omega
    obtain ⟨z, hz, hzeq⟩ :=
      Finset.exists_mem_eq_sup (supportFinset Λ (extendSubProfile Λ state)) hne intL1Norm
    have hzmem := mem_supportFinset_iff.mp hz
    have hzΛ : z ∈ Λ := hzmem.1
    have h0le : (0 : WithBot ℕ) ≤ state ⟨z, hzΛ⟩ := by
      simpa only [extendSubProfile_of_mem Λ state hzΛ] using hzmem.2
    obtain ⟨p, _⟩ :=
      (le_applyUpdates_seedProfile_iff (self_not_mem_subBoxAdj Λ) _ x₀ ⟨z, hzΛ⟩ 0).mp h0le
    have hdist_le : k ≤ intL1Dist x₀.1 z := by
      have hk_norm : k ≤ intL1Norm z := by simpa only [hzeq] using hu
      simpa only [x₀, intL1Dist_zero_left] using hk_norm
    exact p.exists_hitChain_of_le_dist (fun a b ↦ intL1Dist a.1 b.1)
      (fun a ↦ intL1Dist_self a.1) (fun a b c ↦ intL1Dist_triangle a.1 b.1 c.1)
      (fun a b hab ↦
        (intLatticeGraph_adj_iff_intL1Dist_eq_one.mp (mem_subBoxAdj_iff.mp hab)).le) hdist_le
  exact (measureReal_mono hsub).trans (measureReal_unifMarkChainEvent_le Λ x₀ t hk)

/-- **Path bounds (`lemma:path_bounds`)**: for `0 ∈ Λ`, `t : ℝ≥0`, and `k ≥ 1`,
`max (P(R_t ≥ k)) (P(H_t ≥ k)) ≤ exp (e (2d + 1) t - k)`. -/
theorem unif_path_bounds {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (h0 : (0 : Fin d → ℤ) ∈ Λ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    max ((unifClockMeasure ↥Λ).real {u | k ≤ naUnifRadius Λ (seedProfile ⟨0, h0⟩) t u})
        ((unifClockMeasure ↥Λ).real {u | k ≤ naUnifHeight Λ (seedProfile ⟨0, h0⟩) t u}) ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) :=
  max_le (measureReal_naUnifRadius_seed_ge_le Λ h0 t hk)
    (measureReal_naUnifHeight_seed_ge_le Λ ⟨0, h0⟩ t hk)

/-- **Multi-source path bound (Paper L405–415)**: starting from a flat initial configuration
`flatBoxProfile A` supported on `A : Finset ↥Λ`, for `t : ℝ≥0` and `k ≥ 1`,
`P(H_t ≥ k) ≤ |A| * exp (e (2d + 1) t - k)`. -/
theorem measureReal_naUnifHeight_flat_ge_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (A : Finset ↥Λ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (unifClockMeasure ↥Λ).real {u | k ≤ naUnifHeight Λ (flatBoxProfile A) t u} ≤
      (A.card : ℝ) * Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  have hsub : {u : UnifSample ↥Λ | k ≤ naUnifHeight Λ (flatBoxProfile A) t u} ⊆
      ⋃ a ∈ A, {u : UnifSample ↥Λ | k ≤ naUnifHeight Λ (seedProfile a) t u} := by
    intro u hu
    rw [Set.mem_ofPred_eq, naUnifHeight_def, naUnifState_def, le_boxHeightSup_iff hk,
      flatBoxProfile_eq_sup_seedProfile, applyUpdates_finset_sup] at hu
    obtain ⟨v, _, hveq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (A.sup fun a ↦ applyUpdates (subBoxAdj Λ) (unifMarkList t u) (seedProfile (α := ℕ) a))
    have hvle : (k : WithBot ℕ) ≤ A.sup (fun a ↦
        applyUpdates (subBoxAdj Λ) (unifMarkList t u) (seedProfile (α := ℕ) a) v) := by
      simpa only [hveq, Finset.sup_apply] using hu
    have hAne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.sup_empty] at hvle
      exact absurd hvle (by simp)
    obtain ⟨a, haA, haeq⟩ := Finset.exists_mem_eq_sup A hAne
      (fun a ↦ applyUpdates (subBoxAdj Λ) (unifMarkList t u) (seedProfile (α := ℕ) a) v)
    have halev : (k : WithBot ℕ) ≤
        applyUpdates (subBoxAdj Λ) (unifMarkList t u) (seedProfile (α := ℕ) a) v := by
      simpa only [haeq] using hvle
    have hale : (k : WithBot ℕ) ≤ Finset.univ.sup
        (applyUpdates (subBoxAdj Λ) (unifMarkList t u) (seedProfile (α := ℕ) a)) :=
      halev.trans (Finset.le_sup (Finset.mem_univ v))
    refine Set.mem_iUnion₂.mpr ⟨a, haA, ?_⟩
    rw [Set.mem_ofPred_eq, naUnifHeight_def, naUnifState_def, le_boxHeightSup_iff hk]
    exact hale
  calc (unifClockMeasure ↥Λ).real {u | k ≤ naUnifHeight Λ (flatBoxProfile A) t u}
      ≤ (unifClockMeasure ↥Λ).real
          (⋃ a ∈ A, {u : UnifSample ↥Λ | k ≤ naUnifHeight Λ (seedProfile a) t u}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ a ∈ A,
          (unifClockMeasure ↥Λ).real {u | k ≤ naUnifHeight Λ (seedProfile a) t u} :=
        measureReal_biUnion_finset_le A _
    _ ≤ ∑ _a ∈ A, Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) :=
        Finset.sum_le_sum fun a _ ↦ measureReal_naUnifHeight_seed_ge_le Λ a t hk
    _ = (A.card : ℝ) * Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end HitChainCounting

end Papers.arxiv_2609_24056
