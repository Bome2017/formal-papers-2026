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

public import Papers.arxiv_2609_24056.PoissonClock
public import Papers.arxiv_2609_24056.UniformClock

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonMerge

/-!
# Competing-Exponential Clock Step and Site-Clock Factorization

This module defines the deterministic next-ring selection and residual clock maps on
`SiteClockSample V` for a finite nonempty vertex type `V`, establishes their measurability, and
proves the head–tail product factorization and Lebesgue-density bridge for `siteClockMeasure V`:

* `firstSite`, `latStep`, `latNext`, `latToUnif`: next-ring site selector (breaking ties via
  `Fintype.equivFin V`), single-step residual clock, iterated step, and uniformized marked stream,
  together with full measurability.
* `siteClockMeasure_eq_pi`, `splitSiteClock`, `consSiteClock`, `measurePreserving_consSiteClock`,
  `measurePreserving_splitSiteClock`: bijection between `SiteClockSample V` and
  `(V → ℝ) × SiteClockSample V` preserving `(Measure.pi (fun _ ↦ expMeasure 1)).prod`.
* `lintegral_expMeasure_one`, `lintegral_pi_expMeasure_one`, `ae_good_pi_expMeasure_one`:
  density evaluation on `{u | ∀ x, 0 < u x}` and almost-sure strict positivity and distinctness of
  the initial site wait times.

## Main declarations

* `Papers.«arxiv-2609.24056».firstSite`, `Papers.«arxiv-2609.24056».latStep`,
  `Papers.«arxiv-2609.24056».latNext`, `Papers.«arxiv-2609.24056».latToUnif`
* `Papers.«arxiv-2609.24056».measurable_firstSite`,
  `Papers.«arxiv-2609.24056».measurable_latStep`, `Papers.«arxiv-2609.24056».measurable_latNext`,
  `Papers.«arxiv-2609.24056».measurable_latToUnif`
* `Papers.«arxiv-2609.24056».splitSiteClock`, `Papers.«arxiv-2609.24056».consSiteClock`,
  `Papers.«arxiv-2609.24056».measurePreserving_consSiteClock`,
  `Papers.«arxiv-2609.24056».measurePreserving_splitSiteClock`
* `Papers.«arxiv-2609.24056».lintegral_expMeasure_one`,
  `Papers.«arxiv-2609.24056».lintegral_pi_expMeasure_one`,
  `Papers.«arxiv-2609.24056».ae_good_pi_expMeasure_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- Competing-exponential next-ring step and initial wait-time decomposition on finite `Λ ⊂ ℤ^d`
  (L30–35, L85–107, L189–197).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_24056

/-! ### Next-ring site selection and one-step clock residual -/

section NextRingStep

private noncomputable def siteScore {V : Type*} [Fintype V] (ω : SiteClockSample V) (x : V) :
    ℝ ×ₗ Fin (Fintype.card V) :=
  toLex (max (ω x 0) 0, Fintype.equivFin V x)

private theorem siteScore_injective {V : Type*} [Fintype V] (ω : SiteClockSample V) :
    Function.Injective (siteScore ω) := fun _ _ hxy ↦
  (Fintype.equivFin V).injective (congrArg (fun z : ℝ ×ₗ Fin _ ↦ (ofLex z).2) hxy)

/-- Deterministic choice of a site minimizing `x ↦ max (ω x 0) 0`, breaking ties via
`Fintype.equivFin V`. -/
noncomputable def firstSite (V : Type*) [Fintype V] [Nonempty V] (ω : SiteClockSample V) : V :=
  (Finset.exists_min_image Finset.univ (siteScore ω) Finset.univ_nonempty).choose

private theorem firstSite_le_score {V : Type*} [Fintype V] [Nonempty V]
    (ω : SiteClockSample V) (y : V) : siteScore ω (firstSite V ω) ≤ siteScore ω y :=
  (Finset.exists_min_image Finset.univ (siteScore ω) Finset.univ_nonempty).choose_spec.2
    y (Finset.mem_univ y)

/-- `firstSite V ω` attains the minimum initial clamped wait `max (ω x 0) 0`. -/
theorem firstSite_min {V : Type*} [Fintype V] [Nonempty V] (ω : SiteClockSample V) (y : V) :
    max (ω (firstSite V ω) 0) 0 ≤ max (ω y 0) 0 := by
  have h := firstSite_le_score ω y
  rw [siteScore, siteScore, Prod.Lex.toLex_le_toLex] at h
  rcases h with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

/-- Characterization of `firstSite V ω = x` via lexicographic tie-breaking comparisons. -/
theorem firstSite_eq_iff {V : Type*} [Fintype V] [Nonempty V] (ω : SiteClockSample V) (x : V) :
    firstSite V ω = x ↔
      ∀ y : V, max (ω x 0) 0 < max (ω y 0) 0 ∨
        (max (ω x 0) 0 = max (ω y 0) 0 ∧ Fintype.equivFin V x ≤ Fintype.equivFin V y) := by
  constructor
  · rintro rfl y
    have h := firstSite_le_score ω y
    rwa [siteScore, siteScore, Prod.Lex.toLex_le_toLex] at h
  · intro h
    have hx_le : ∀ y : V, siteScore ω x ≤ siteScore ω y := fun y ↦ by
      rw [siteScore, siteScore, Prod.Lex.toLex_le_toLex]; exact h y
    exact siteScore_injective ω (le_antisymm (firstSite_le_score ω x) (hx_le _))

/-- Any strict minimizer of `y ↦ max (ω y 0) 0` equals `firstSite V ω`. -/
theorem firstSite_eq_of_strict_min {V : Type*} [Fintype V] [Nonempty V] {ω : SiteClockSample V}
    {x : V} (hx : ∀ y : V, y ≠ x → max (ω x 0) 0 < max (ω y 0) 0) : firstSite V ω = x := by
  refine (firstSite_eq_iff ω x).mpr fun y ↦ ?_
  by_cases hyx : y = x
  · subst hyx; exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (hx y hyx)

/-- Single competing-exponential step extracting `((t₁, x₀), rest)` from `ω : SiteClockSample V`.
-/
noncomputable def latStep {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) : (ℝ × V) × SiteClockSample V :=
  let x₀ := firstSite V ω
  let t₁ := max (ω x₀ 0) 0
  ((t₁, x₀), fun x ↦
    if x = x₀ then fun k ↦ ω x₀ (k + 1)
    else consStream (max (ω x 0) 0 - t₁, fun k ↦ ω x (k + 1)))

/-- Definitional expansion of `latStep`. -/
theorem latStep_def {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) :
    latStep ω =
      ((max (ω (firstSite V ω) 0) 0, firstSite V ω), fun x ↦
        if x = firstSite V ω then fun k ↦ ω (firstSite V ω) (k + 1)
        else consStream (max (ω x 0) 0 - max (ω (firstSite V ω) 0) 0, fun k ↦ ω x (k + 1))) := by
  rfl

/-- First coordinate `(t₁, x₀)` of `latStep ω`. -/
@[simp]
theorem latStep_fst {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) : (latStep ω).1 = (max (ω (firstSite V ω) 0) 0, firstSite V ω) := by
  rfl

/-- Residual clock at the winning site `firstSite V ω` after `latStep`. -/
@[simp]
theorem latStep_snd_self {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) (k : ℕ) :
    (latStep ω).2 (firstSite V ω) k = ω (firstSite V ω) (k + 1) := by
  dsimp [latStep]; rw [ite_eq_left rfl]

/-- Residual first increment at a non-winning site `x ≠ firstSite V ω` after `latStep`. -/
@[simp]
theorem latStep_snd_of_ne_zero {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} {x : V} (hx : x ≠ firstSite V ω) :
    (latStep ω).2 x 0 = max (ω x 0) 0 - max (ω (firstSite V ω) 0) 0 := by
  dsimp [latStep]; rw [ite_eq_right hx]; rfl

/-- Residual tail increments at a non-winning site `x ≠ firstSite V ω` after `latStep`. -/
@[simp]
theorem latStep_snd_of_ne_succ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} {x : V} (hx : x ≠ firstSite V ω) (k : ℕ) :
    (latStep ω).2 x (k + 1) = ω x (k + 1) := by
  dsimp [latStep]; rw [ite_eq_right hx]; rfl

/-- Residual site-clock configuration after one competing-exponential step. -/
noncomputable def latNext {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) : SiteClockSample V :=
  (latStep ω).2

/-- Definitional expansion of `latNext`. -/
theorem latNext_def {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) : latNext ω = (latStep ω).2 := by rfl

/-- Residual clock at the winning site `firstSite V ω` under `latNext`. -/
@[simp]
theorem latNext_self {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) (k : ℕ) :
    latNext ω (firstSite V ω) k = ω (firstSite V ω) (k + 1) := by
  rw [latNext_def, latStep_snd_self]

/-- Residual first increment at `x ≠ firstSite V ω` under `latNext`. -/
@[simp]
theorem latNext_of_ne_zero {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} {x : V} (hx : x ≠ firstSite V ω) :
    latNext ω x 0 = max (ω x 0) 0 - max (ω (firstSite V ω) 0) 0 := by
  rw [latNext_def, latStep_snd_of_ne_zero hx]

/-- Residual tail increments at `x ≠ firstSite V ω` under `latNext`. -/
@[simp]
theorem latNext_of_ne_succ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {ω : SiteClockSample V} {x : V} (hx : x ≠ firstSite V ω) (k : ℕ) :
    latNext ω x (k + 1) = ω x (k + 1) := by
  rw [latNext_def, latStep_snd_of_ne_succ hx]

/-- Marked uniform Poisson stream obtained by iterating `latStep` on `ω : SiteClockSample V`. -/
noncomputable def latToUnif {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) (n : ℕ) : ℝ × V :=
  (latStep (latNext^[n] ω)).1

/-- Definitional expansion of `latToUnif`. -/
theorem latToUnif_def {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) (n : ℕ) :
    latToUnif ω n = (latStep (latNext^[n] ω)).1 := by rfl

/-- Initial `(time, site)` ring of `latToUnif ω`. -/
@[simp]
theorem latToUnif_zero {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) :
    latToUnif ω 0 = (max (ω (firstSite V ω) 0) 0, firstSite V ω) := by
  rw [latToUnif_def, Function.iterate_zero, id_eq, latStep_fst]

/-- Shift relation for `latToUnif ω (n + 1)`. -/
@[simp]
theorem latToUnif_succ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (ω : SiteClockSample V) (n : ℕ) :
    latToUnif ω (n + 1) = latToUnif (latNext ω) n := by
  rw [latToUnif_def, Function.iterate_succ_apply, ← latToUnif_def]

/-- Measurability of `firstSite V`. -/
theorem measurable_firstSite {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] :
    Measurable (firstSite V) := by
  classical
  intro S _
  let S' : Finset V := Finset.univ.filter fun x ↦ x ∈ S
  have hpre : firstSite V ⁻¹' S = ⋃ x ∈ S', {ω | firstSite V ω = x} := by ext ω; simp [S']
  rw [hpre]
  refine Finset.measurableSet_biUnion S' fun x _ ↦ ?_
  have heq : {ω : SiteClockSample V | firstSite V ω = x} =
      ⋂ y : V,
        ({ω | max (ω x 0) 0 < max (ω y 0) 0} ∪
         ({ω | max (ω x 0) 0 = max (ω y 0) 0} ∩
          {ω | Fintype.equivFin V x ≤ Fintype.equivFin V y})) := by
    ext ω; simp [firstSite_eq_iff]
  rw [heq]
  refine MeasurableSet.iInter fun y ↦ ?_
  have hx0 : Measurable fun ω : SiteClockSample V ↦ max (ω x 0) 0 :=
    ((measurable_pi_apply 0).comp (measurable_pi_apply x)).max measurable_const
  have hy0 : Measurable fun ω : SiteClockSample V ↦ max (ω y 0) 0 :=
    ((measurable_pi_apply 0).comp (measurable_pi_apply y)).max measurable_const
  refine (measurableSet_lt hx0 hy0).union ((measurableSet_eq_fun hx0 hy0).inter ?_)
  by_cases hle : Fintype.equivFin V x ≤ Fintype.equivFin V y <;> simp [hle]

private theorem measurable_apply_of_countable {Ω α V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {s : Ω → V} (hs : Measurable s) {g : V → Ω → α} (hg : ∀ x : V, Measurable (g x)) :
    Measurable fun ω ↦ g (s ω) ω := by
  intro B hB
  have hpre : (fun ω ↦ g (s ω) ω) ⁻¹' B = ⋃ x : V, (s ⁻¹' {x}) ∩ (g x ⁻¹' B) := by ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun x ↦ (hs (measurableSet_singleton x)).inter (hg x hB)

/-- Measurability of `latStep`. -/
theorem measurable_latStep {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] : Measurable (latStep (V := V)) := by
  let g : V → SiteClockSample V → (ℝ × V) × SiteClockSample V := fun x₀ ω ↦
    ((max (ω x₀ 0) 0, x₀), fun x ↦
      if x = x₀ then fun k ↦ ω x₀ (k + 1)
      else consStream (max (ω x 0) 0 - max (ω x₀ 0) 0, fun k ↦ ω x (k + 1)))
  have hg : ∀ x₀ : V, Measurable (g x₀) := fun x₀ ↦ by
    have ht0 : Measurable fun ω : SiteClockSample V ↦ max (ω x₀ 0) 0 :=
      ((measurable_pi_apply 0).comp (measurable_pi_apply x₀)).max measurable_const
    refine (ht0.prodMk measurable_const).prodMk (measurable_pi_iff.mpr fun x ↦ ?_)
    by_cases hxx : x = x₀
    · subst hxx; simp only [↓reduceIte]
      exact measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k + 1)).comp (measurable_pi_apply x)
    · simp only [hxx, ↓reduceIte]
      have hx0 : Measurable fun ω : SiteClockSample V ↦ max (ω x 0) 0 :=
        ((measurable_pi_apply 0).comp (measurable_pi_apply x)).max measurable_const
      have hxt : Measurable fun ω : SiteClockSample V ↦ fun k ↦ ω x (k + 1) :=
        measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k + 1)).comp (measurable_pi_apply x)
      exact measurable_consStream.comp ((hx0.sub ht0).prodMk hxt)
  exact measurable_apply_of_countable measurable_firstSite hg

/-- Measurability of `latNext`. -/
theorem measurable_latNext {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] : Measurable (latNext (V := V)) :=
  measurable_snd.comp measurable_latStep

/-- Measurability of `latToUnif`. -/
theorem measurable_latToUnif {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] : Measurable (latToUnif (V := V)) :=
  measurable_pi_iff.mpr fun n ↦
    (measurable_fst.comp measurable_latStep).comp (measurable_latNext.iterate n)

end NextRingStep

/-! ### Site-clock head–tail splitting and product exponential density -/

section SiteClockFactorization

/-- For finite `V`, `siteClockMeasure V` coincides with `Measure.pi`. -/
theorem siteClockMeasure_eq_pi (V : Type*) [Fintype V] :
    siteClockMeasure V = Measure.pi fun _ : V ↦ poissonStreamMeasure := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [siteClockMeasure_def, ← Finset.coe_univ, Measure.infinitePi_pi _ fun x _ ↦ hs x]

/-- Split a site clock sample into initial site waits and tail streams. -/
def splitSiteClock {V : Type*} (ω : SiteClockSample V) : (V → ℝ) × SiteClockSample V :=
  (fun x ↦ ω x 0, fun x k ↦ ω x (k + 1))

/-- Definitional expansion of `splitSiteClock`. -/
theorem splitSiteClock_def {V : Type*} (ω : SiteClockSample V) :
    splitSiteClock ω = (fun x ↦ ω x 0, fun x k ↦ ω x (k + 1)) := by rfl

/-- First coordinate of `splitSiteClock ω`. -/
@[simp]
theorem splitSiteClock_fst {V : Type*} (ω : SiteClockSample V) (x : V) :
    (splitSiteClock ω).1 x = ω x 0 := by rfl

/-- Second coordinate of `splitSiteClock ω`. -/
@[simp]
theorem splitSiteClock_snd {V : Type*} (ω : SiteClockSample V) (x : V) (k : ℕ) :
    (splitSiteClock ω).2 x k = ω x (k + 1) := by rfl

/-- Prepend initial site waits onto tail site streams. -/
def consSiteClock {V : Type*} (p : (V → ℝ) × SiteClockSample V) : SiteClockSample V :=
  fun x ↦ consStream (p.1 x, p.2 x)

/-- Definitional expansion of `consSiteClock`. -/
theorem consSiteClock_def {V : Type*} (p : (V → ℝ) × SiteClockSample V) :
    consSiteClock p = fun x ↦ consStream (p.1 x, p.2 x) := by rfl

/-- Initial wait at `x` under `consSiteClock (u, v)`. -/
@[simp]
theorem consSiteClock_apply_zero {V : Type*} (u : V → ℝ) (v : SiteClockSample V) (x : V) :
    consSiteClock (u, v) x 0 = u x := by rfl

/-- Tail wait `k + 1` at `x` under `consSiteClock (u, v)`. -/
@[simp]
theorem consSiteClock_apply_succ {V : Type*} (u : V → ℝ) (v : SiteClockSample V) (x : V)
    (k : ℕ) : consSiteClock (u, v) x (k + 1) = v x k := by rfl

/-- Measurability of `splitSiteClock`. -/
theorem measurable_splitSiteClock {V : Type*} :
    Measurable (splitSiteClock (V := V)) :=
  (measurable_pi_iff.mpr fun x ↦
      (measurable_pi_apply 0).comp (measurable_pi_apply x)).prodMk
    (measurable_pi_iff.mpr fun x ↦ measurable_pi_iff.mpr fun k ↦
      (measurable_pi_apply (k + 1)).comp (measurable_pi_apply x))

/-- Measurability of `consSiteClock`. -/
theorem measurable_consSiteClock {V : Type*} :
    Measurable (consSiteClock (V := V)) :=
  measurable_pi_iff.mpr fun x ↦ measurable_consStream.comp
    (((measurable_pi_apply x).comp measurable_fst).prodMk
      ((measurable_pi_apply x).comp measurable_snd))

/-- Left inverse identity `splitSiteClock (consSiteClock p) = p`. -/
@[simp]
theorem splitSiteClock_consSiteClock {V : Type*} (p : (V → ℝ) × SiteClockSample V) :
    splitSiteClock (consSiteClock p) = p := by
  rcases p with ⟨u, v⟩
  refine Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ funext fun _ ↦ rfl)

/-- Right inverse identity `consSiteClock (splitSiteClock ω) = ω`. -/
@[simp]
theorem consSiteClock_splitSiteClock {V : Type*} (ω : SiteClockSample V) :
    consSiteClock (splitSiteClock ω) = ω :=
  funext fun _ ↦ funext fun k ↦ by cases k <;> rfl

/-- `consSiteClock` pushes `(Measure.pi (fun _ ↦ expMeasure 1)).prod (siteClockMeasure V)` to
`siteClockMeasure V`. -/
theorem measurePreserving_consSiteClock (V : Type*) [Fintype V] :
    MeasurePreserving (consSiteClock (V := V))
      ((Measure.pi fun _ : V ↦ expMeasure 1).prod (siteClockMeasure V)) (siteClockMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have he1 := (measurePreserving_arrowProdEquivProdArrow ℝ (ℕ → ℝ) V
    (fun _ ↦ expMeasure 1) (fun _ ↦ poissonStreamMeasure)).symm
  have he2 : MeasurePreserving (fun (z : V → ℝ × (ℕ → ℝ)) x ↦ consStream (z x))
      (Measure.pi fun _ : V ↦ (expMeasure 1).prod poissonStreamMeasure)
      (Measure.pi fun _ : V ↦ poissonStreamMeasure) :=
    measurePreserving_pi (fun _ : V ↦ (expMeasure 1).prod poissonStreamMeasure)
      (fun _ : V ↦ poissonStreamMeasure) (fun _ ↦ measurePreserving_consStream)
  rw [siteClockMeasure_eq_pi]
  exact he2.comp he1

/-- `splitSiteClock` pushes `siteClockMeasure V` to
`(Measure.pi (fun _ ↦ expMeasure 1)).prod (siteClockMeasure V)`. -/
theorem measurePreserving_splitSiteClock (V : Type*) [Fintype V] :
    MeasurePreserving (splitSiteClock (V := V))
      (siteClockMeasure V) ((Measure.pi fun _ : V ↦ expMeasure 1).prod (siteClockMeasure V)) where
  measurable := measurable_splitSiteClock
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    calc (siteClockMeasure V).map splitSiteClock
        = (((Measure.pi fun _ : V ↦ expMeasure 1).prod (siteClockMeasure V)).map
            consSiteClock).map splitSiteClock := by rw [(measurePreserving_consSiteClock V).map_eq]
      _ = ((Measure.pi fun _ : V ↦ expMeasure 1).prod (siteClockMeasure V)).map
            (splitSiteClock ∘ consSiteClock) :=
          Measure.map_map measurable_splitSiteClock measurable_consSiteClock
      _ = (Measure.pi fun _ : V ↦ expMeasure 1).prod (siteClockMeasure V) := by
          rw [show (splitSiteClock (V := V)) ∘ consSiteClock = id from
            funext splitSiteClock_consSiteClock, Measure.map_id]

private theorem measurable_expPDF (r : ℝ) : Measurable (exponentialPDF r) := by
  have heq : exponentialPDF r =
      fun x ↦ ENNReal.ofReal (if 0 ≤ x then r * Real.exp (-(r * x)) else 0) :=
    funext fun x ↦ exponentialPDF_eq r x
  rw [heq]
  exact ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_neg.comp (measurable_const.mul measurable_id)))) measurable_const)

/-- Lebesgue integration formula for `expMeasure 1`. -/
theorem lintegral_expMeasure_one {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(expMeasure 1) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) * g x := by
  rw [expMeasure_eq_withDensity_restrict_Ioi 1,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_expPDF 1) hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  simp [exponentialPDF_eq, hx.le]

/-- Measurability of `{u : W → ℝ | ∀ y, 0 < u y}` for countable `W`. -/
theorem measurableSet_all_pos (W : Type*) [Countable W] :
    MeasurableSet {u : W → ℝ | ∀ y : W, 0 < u y} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun y ↦ measurableSet_lt measurable_const (measurable_pi_apply y)

private theorem measurable_prod_exp_neg (W : Type*) [Fintype W] :
    Measurable fun u : W → ℝ ↦ ∏ y : W, ENNReal.ofReal (Real.exp (-u y)) :=
  Finset.measurable_prod Finset.univ fun y _ ↦ ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_neg.comp (measurable_pi_apply y)))

private theorem lintegral_pi_expMeasure_one_fin (n : ℕ) {F : (Fin n → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ u : Fin n → ℝ, F u ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1) =
      ∫⁻ u in {u : Fin n → ℝ | ∀ i : Fin n, 0 < u i},
        (∏ i : Fin n, ENNReal.ofReal (Real.exp (-u i))) * F u
        ∂(Measure.pi fun _ : Fin n ↦ volume) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  induction n with
  | zero =>
    have hset : {u : Fin 0 → ℝ | ∀ i : Fin 0, 0 < u i} = Set.univ := by ext u; simp
    have hmul : (fun u : Fin 0 → ℝ ↦ (∏ i : Fin 0, ENNReal.ofReal (Real.exp (-u i))) * F u) =
        F := funext fun u ↦ by simp
    rw [hset, Measure.restrict_univ, Measure.pi_of_empty (fun _ ↦ expMeasure 1) Fin.elim0,
      Measure.pi_of_empty (fun _ ↦ (volume : Measure ℝ)) Fin.elim0, hmul]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have he_exp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ expMeasure 1) 0
    have he_vol := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let G : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun u ↦
      if ∀ i : Fin (n + 1), 0 < u i then
        (∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (-u i))) * F u else 0
    have hG_meas : Measurable G :=
      Measurable.ite (measurableSet_all_pos (Fin (n + 1)))
        ((measurable_prod_exp_neg (Fin (n + 1))).mul hF) measurable_const
    have hG_eq : {u : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 < u i}.indicator
        (fun u ↦ (∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (-u i))) * F u) = G := by
      ext u; by_cases hu : ∀ i, 0 < u i <;> simp [G, hu]
    have hRHS : ∫⁻ u in {u : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 < u i},
          (∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (-u i))) * F u
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ volume) =
        ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ u' : Fin n → ℝ,
          (if ∀ j : Fin n, 0 < u' j then
            (∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (-(e.symm (x, u') i)))) *
              F (e.symm (x, u')) else 0)
          ∂(Measure.pi fun _ : Fin n ↦ volume) ∂volume := by
      rw [← lintegral_indicator (measurableSet_all_pos (Fin (n + 1))), hG_eq]
      have hvol1 : (∫⁻ a : Fin (n + 1) → ℝ, G a ∂(Measure.pi fun _ ↦ volume)) =
          ∫⁻ x : ℝ, ∫⁻ u' : Fin n → ℝ, G (e.symm (x, u'))
            ∂(Measure.pi fun _ : Fin n ↦ volume) ∂volume := by
        change ∫⁻ a : Fin (n + 1) → ℝ, G a ∂volume = _
        rw [← he_vol.symm.lintegral_comp_emb e.symm.measurableEmbedding G]
        change ∫⁻ z : ℝ × (Fin n → ℝ), G (e.symm z) ∂(volume.prod volume) = _
        rw [lintegral_prod (fun z ↦ G (e.symm z)) (hG_meas.comp e.symm.measurable).aemeasurable]
        rfl
      rw [hvol1, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem hx]
        refine lintegral_congr fun u' ↦ ?_
        have hiff : (∀ i : Fin (n + 1), 0 < e.symm (x, u') i) ↔ ∀ j : Fin n, 0 < u' j := by
          rw [Fin.forall_fin_succ]
          have h0 : e.symm (x, u') 0 = x := by simp [e]
          have hs : ∀ j : Fin n, e.symm (x, u') j.succ = u' j := fun j ↦ by simp [e]
          simp [h0, hs, hx]
        by_cases hu' : ∀ j : Fin n, 0 < u' j
        · simp [G, hu', hiff.mpr hu']
        · simp [G, hu', mt hiff.mp hu']
      · rw [Set.indicator_of_notMem hx]
        have hm_G : Measurable fun u' : Fin n → ℝ ↦ G (e.symm (x, u')) :=
          hG_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_eq_zero_iff hm_G]
        refine ae_of_all _ fun u' ↦ ?_
        have hnot : ¬ ∀ i : Fin (n + 1), 0 < e.symm (x, u') i := fun h ↦ by
          have h0 : e.symm (x, u') 0 = x := by simp [e]
          exact hx (h0 ▸ h 0)
        simp [G, hnot]
    have hm_uncurry :
        Measurable (Function.uncurry fun (x : ℝ) (u' : Fin n → ℝ) ↦ F (e.symm (x, u'))) :=
      hF.comp e.symm.measurable
    rw [hRHS, ← he_exp.symm.lintegral_comp_emb e.symm.measurableEmbedding F,
      lintegral_prod (fun z ↦ F (e.symm z)) (hF.comp e.symm.measurable).aemeasurable,
      lintegral_expMeasure_one hm_uncurry.lintegral_prod_right]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hFx : Measurable fun u' : Fin n → ℝ ↦ F (e.symm (x, u')) :=
      hF.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hm_ind : Measurable ({u : Fin n → ℝ | ∀ y : Fin n, 0 < u y}.indicator
        fun u ↦ (∏ i : Fin n, ENNReal.ofReal (Real.exp (-u i))) * F (e.symm (x, u))) :=
      ((measurable_prod_exp_neg (Fin n)).mul hFx).indicator (measurableSet_all_pos (Fin n))
    rw [ih hFx, ← lintegral_indicator (measurableSet_all_pos (Fin n)),
      ← lintegral_const_mul (ENNReal.ofReal (Real.exp (-x))) hm_ind]
    refine lintegral_congr fun u' ↦ ?_
    by_cases hu' : ∀ j : Fin n, 0 < u' j
    · rw [Set.indicator_of_mem (show u' ∈ _ from hu'), ite_eq_left hu', ← mul_assoc]
      congr 1
      rw [Fin.prod_univ_succ]
      have h0 : e.symm (x, u') 0 = x := by simp [e]
      have hs : ∀ j : Fin n, e.symm (x, u') j.succ = u' j := fun j ↦ by simp [e]
      simp only [h0, hs]
    · simp [hu']

/-- Finite-product Lebesgue integral representation for i.i.d. unit-rate exponentials. -/
theorem lintegral_pi_expMeasure_one (W : Type*) [Fintype W] {F : (W → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ u : W → ℝ, F u ∂(Measure.pi fun _ : W ↦ expMeasure 1) =
      ∫⁻ u in {u : W → ℝ | ∀ y : W, 0 < u y},
        (∏ y : W, ENNReal.ofReal (Real.exp (-u y))) * F u
        ∂(Measure.pi fun _ : W ↦ volume) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : W ↦ ℝ) e
  have heqv_apply : ∀ (u : Fin (Fintype.card W) → ℝ) (i : Fin (Fintype.card W)),
      eqv u (e i) = u i := fun u i ↦
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e u i
  have heqv_symm : ∀ (u : Fin (Fintype.card W) → ℝ) (y : W),
      eqv u y = u (e.symm y) := fun u y ↦ by
    simpa only [Equiv.apply_symm_apply] using heqv_apply u (e.symm y)
  have he_exp := measurePreserving_piCongrLeft (fun _ : W ↦ expMeasure 1) e
  have he_vol := volume_measurePreserving_piCongrLeft (fun _ : W ↦ ℝ) e
  let G : (W → ℝ) → ℝ≥0∞ := {u : W → ℝ | ∀ y : W, 0 < u y}.indicator
    (fun u ↦ (∏ y : W, ENNReal.ofReal (Real.exp (-u y))) * F u)
  have hm_F : Measurable fun u : Fin (Fintype.card W) → ℝ ↦ F (eqv u) := hF.comp eqv.measurable
  rw [(he_exp.lintegral_comp_emb eqv.measurableEmbedding F).symm,
    lintegral_pi_expMeasure_one_fin (Fintype.card W) hm_F,
    ← lintegral_indicator (measurableSet_all_pos (Fin (Fintype.card W))),
    ← lintegral_indicator (measurableSet_all_pos W)]
  have hRHS_eq : ∫⁻ u : Fin (Fintype.card W) → ℝ,
        {u : Fin (Fintype.card W) → ℝ | ∀ i, 0 < u i}.indicator
          (fun u ↦ (∏ i, ENNReal.ofReal (Real.exp (-u i))) * F (eqv u)) u ∂volume =
      ∫⁻ u : Fin (Fintype.card W) → ℝ, G (eqv u) ∂volume := by
    refine lintegral_congr fun u ↦ ?_
    have hiff : (∀ y : W, 0 < eqv u y) ↔ ∀ i : Fin (Fintype.card W), 0 < u i :=
      ⟨fun h i ↦ by simpa only [heqv_apply] using h (e i),
       fun h y ↦ by simpa only [heqv_symm] using h (e.symm y)⟩
    by_cases hu : ∀ i : Fin (Fintype.card W), 0 < u i
    · rw [Set.indicator_of_mem (show u ∈ _ from hu)]
      dsimp only [G]
      rw [Set.indicator_of_mem (show eqv u ∈ _ from hiff.mpr hu)]
      congr 1
      calc ∏ i : Fin (Fintype.card W), ENNReal.ofReal (Real.exp (-u i))
          = ∏ i : Fin (Fintype.card W), ENNReal.ofReal (Real.exp (-(eqv u (e i)))) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [heqv_apply]
        _ = ∏ y : W, ENNReal.ofReal (Real.exp (-(eqv u y))) :=
            Equiv.prod_comp e fun y ↦ ENNReal.ofReal (Real.exp (-(eqv u y)))
    · simp [G, hu, mt hiff.mp hu]
  change ∫⁻ u : Fin (Fintype.card W) → ℝ, _ ∂volume = ∫⁻ u : W → ℝ, G u ∂volume
  exact hRHS_eq.trans (he_vol.lintegral_comp_emb eqv.measurableEmbedding G)

/-- Almost every vector of i.i.d. `Exp(1)` initial wait times is strictly positive and pairwise
distinct. -/
theorem ae_good_pi_expMeasure_one (V : Type*) [Fintype V] :
    ∀ᵐ u ∂(Measure.pi fun _ : V ↦ expMeasure 1),
      (∀ x : V, 0 < u x) ∧ ∀ x y : V, x ≠ y → u x ≠ u y := by
  classical
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hpos : ∀ᵐ u ∂(Measure.pi fun _ : V ↦ expMeasure 1), ∀ x : V, 0 < u x := by
    refine ae_all_iff.mpr fun x ↦ ?_
    have hm := (MeasureTheory.measurePreserving_eval (fun _ : V ↦ expMeasure 1) x).map_eq
    have h1 := ae_pos_expMeasure 1
    rw [← hm] at h1
    exact ae_of_ae_map (measurable_pi_apply x).aemeasurable h1
  have hne : ∀ᵐ u ∂(Measure.pi fun _ : V ↦ expMeasure 1),
      ∀ x y : V, x ≠ y → u x ≠ u y := by
    refine ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦ ?_
    by_cases hxy : x = y
    · exact ae_of_all _ fun _ h ↦ absurd hxy h
    · rw [ae_iff, show {u : V → ℝ | ¬ (x ≠ y → u x ≠ u y)} = {u : V → ℝ | u x = u y} from by
        ext u; simp [hxy]]
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun z ↦ z = x)
      have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : V ↦ expMeasure 1) (fun z ↦ z = x)
      have hm_eq : MeasurableSet {u : V → ℝ | u x = u y} :=
        measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply y)
      rw [← hmp.symm.measure_preimage hm_eq.nullMeasurableSet,
        Measure.prod_apply (e.symm.measurable hm_eq)]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_left (e.symm.measurable hm_eq))
        |>.mpr (ae_of_all _ fun u₀ ↦ ?_)
      have hpre : Prod.mk u₀ ⁻¹' (e.symm ⁻¹' {u : V → ℝ | u x = u y}) =
          {u' : {z : V // z ≠ x} → ℝ | u' ⟨y, Ne.symm hxy⟩ = u₀ ⟨x, rfl⟩} := by
        ext u'
        have h_x : e.symm (u₀, u') x = u₀ ⟨x, rfl⟩ := by simp [e]
        have h_y : e.symm (u₀, u') y = u' ⟨y, Ne.symm hxy⟩ := by simp [e, Ne.symm hxy]
        change e.symm (u₀, u') x = e.symm (u₀, u') y ↔ u' ⟨y, Ne.symm hxy⟩ = u₀ ⟨x, rfl⟩
        rw [h_x, h_y, eq_comm]
      dsimp only
      rw [hpre]
      exact Measure.pi_hyperplane (fun _ : {z : V // z ≠ x} ↦ expMeasure 1)
        ⟨y, Ne.symm hxy⟩ (u₀ ⟨x, rfl⟩)
  filter_upwards [hpos, hne] with u hp hn
  exact ⟨hp, hn⟩

end SiteClockFactorization

end Papers.arxiv_2609_24056
