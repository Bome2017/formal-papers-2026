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

public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonShift
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic

import PaperLib.Probability.ContactProcessPhaseTransition.PoissonMerge
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Site-Indexed Poisson Clocks and Origin-Ring Splitting

This module establishes the site-indexed continuous-time Poisson clock spaces and the origin-ring
splitting symmetry on lattice graphs and finite boxes `Λ ⊂ ℤ^d`:

* `SiteClockSample`, `siteClockMeasure`, `LatticeSample`, `latticeClockMeasure`, and
  `restrictSiteClock`: independent rate-1 Poisson clocks at every site, box restriction, and
  almost-sure absence of simultaneous clock rings on countable vertex sets (`GoodSiteClocks`).
* `measurable_renewalCountNat_prod`, `measurable_shiftStream_prod`: joint measurability of
  parameterized renewal counts and time-shifted streams.
* `postRingClock`, `splitOriginClock`, `measurePreserving_splitOriginClock`: exact independence
  of the first clock ring `E ~ Exp(1)` at a fixed site `x₀` and the post-ring shifted clocks
  (for `lemma:delayed_seed_identity`).

## Main declarations

* `Papers.«arxiv-2609.24056».SiteClockSample`, `Papers.«arxiv-2609.24056».siteClockMeasure`,
  `Papers.«arxiv-2609.24056».LatticeSample`, `Papers.«arxiv-2609.24056».latticeClockMeasure`
* `Papers.«arxiv-2609.24056».restrictSiteClock`,
  `Papers.«arxiv-2609.24056».measurePreserving_restrictSiteClock`,
  `Papers.«arxiv-2609.24056».GoodSiteClocks`,
  `Papers.«arxiv-2609.24056».ae_goodSiteClocks`
* `Papers.«arxiv-2609.24056».postRingClock`, `Papers.«arxiv-2609.24056».splitOriginClock`,
  `Papers.«arxiv-2609.24056».measurePreserving_splitOriginClock`,
  `Papers.«arxiv-2609.24056».hasLaw_firstRing_siteClockMeasure`,
  `Papers.«arxiv-2609.24056».indepFun_firstRing_postRingClock`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- Site Poisson clocks on `ℤ^d` and `Λ` (L30–35, L189–197)
- Origin clock restart for `lemma:delayed_seed_identity` (L171–182).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_24056

/-! ### Site-indexed independent rate-1 Poisson clocks -/

section SiteClocks

/-- Sample space of site-indexed inter-arrival clock streams on `V`. -/
abbrev SiteClockSample (V : Type*) := V → ℕ → ℝ

/-- Infinite-product probability measure of i.i.d. unit-rate Poisson clock streams indexed by
`V`. -/
noncomputable def siteClockMeasure (V : Type*) : Measure (SiteClockSample V) :=
  Measure.infinitePi fun _ : V ↦ poissonStreamMeasure

/-- Definitional expansion of `siteClockMeasure`. -/
theorem siteClockMeasure_def (V : Type*) :
    siteClockMeasure V = Measure.infinitePi fun _ : V ↦ poissonStreamMeasure := by rfl

/-- `siteClockMeasure V` is a probability measure for every vertex type `V`. -/
instance instIsProbabilityMeasureSiteClockMeasure (V : Type*) :
    IsProbabilityMeasure (siteClockMeasure V) := by
  rw [siteClockMeasure]; infer_instance

/-- Infinite-volume clock sample space on `ℤ^d`. -/
abbrev LatticeSample (d : ℕ) := SiteClockSample (Fin d → ℤ)

/-- Infinite-volume product Poisson clock measure on `ℤ^d`. -/
noncomputable def latticeClockMeasure (d : ℕ) : Measure (LatticeSample d) :=
  siteClockMeasure (Fin d → ℤ)

/-- Definitional expansion of `latticeClockMeasure`. -/
theorem latticeClockMeasure_def (d : ℕ) :
    latticeClockMeasure d = siteClockMeasure (Fin d → ℤ) := by rfl

/-- `latticeClockMeasure d` is a probability measure for every `d : ℕ`. -/
instance instIsProbabilityMeasureLatticeClockMeasure (d : ℕ) :
    IsProbabilityMeasure (latticeClockMeasure d) := by
  rw [latticeClockMeasure]; infer_instance

/-- Contravariant restriction of a `SiteClockSample V` along `f : W → V`. -/
def comapSiteClock {W V : Type*} (f : W → V) (ω : SiteClockSample V) : SiteClockSample W :=
  fun w ↦ ω (f w)

/-- Pointwise evaluation of `comapSiteClock`. -/
@[simp, grind =]
theorem comapSiteClock_apply {W V : Type*} (f : W → V) (ω : SiteClockSample V) (w : W) :
    comapSiteClock f ω w = ω (f w) := by rfl

/-- Measurability of `comapSiteClock f`. -/
theorem measurable_comapSiteClock {W V : Type*} (f : W → V) :
    Measurable (comapSiteClock f) :=
  measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (f w)

/-- Pulling back `siteClockMeasure V` along any injective map `f : W → V` yields
`siteClockMeasure W`. -/
theorem measurePreserving_comapSiteClock {W V : Type*} {f : W → V} (hf : Function.Injective f) :
    MeasurePreserving (comapSiteClock f) (siteClockMeasure V) (siteClockMeasure W) where
  measurable := measurable_comapSiteClock f
  map_eq := by
    rw [siteClockMeasure, siteClockMeasure]
    exact Measure.map_infinitePi_infinitePi_of_inj hf

/-- Restriction of a site clock configuration from `V` to a finite subset `Λ : Finset V`. -/
def restrictSiteClock {V : Type*} (Λ : Finset V) (ω : SiteClockSample V) : SiteClockSample ↥Λ :=
  comapSiteClock Subtype.val ω

/-- Pointwise evaluation of `restrictSiteClock`. -/
@[simp, grind =]
theorem restrictSiteClock_apply {V : Type*} (Λ : Finset V) (ω : SiteClockSample V) (x : ↥Λ) :
    restrictSiteClock Λ ω x = ω x.1 := by rfl

/-- `restrictSiteClock Λ` preserves `siteClockMeasure`. -/
theorem measurePreserving_restrictSiteClock {V : Type*} (Λ : Finset V) :
    MeasurePreserving (restrictSiteClock Λ) (siteClockMeasure V) (siteClockMeasure ↥Λ) :=
  measurePreserving_comapSiteClock Subtype.val_injective

/-- Under `siteClockMeasure V` for countable `V`, almost every sample has strictly positive
inter-arrival times at all sites and indices. -/
theorem ae_pos_siteClockMeasure {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(siteClockMeasure V), ∀ (x : V) (k : ℕ), 0 < ω x k := by
  refine ae_all_iff.mpr fun x ↦ ?_
  have hmap : (siteClockMeasure V).map (fun ω : SiteClockSample V ↦ ω x) =
      poissonStreamMeasure := by
    rw [siteClockMeasure, Measure.infinitePi_map_eval]
  have hpos := ae_pos_poissonStreamMeasure
  rw [← hmap] at hpos
  exact ae_of_ae_map (measurable_pi_apply x).aemeasurable hpos

/-- Under `siteClockMeasure V` for countable `V`, almost every site clock diverges to `+∞`. -/
theorem ae_tendsto_arrival_siteClockMeasure {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(siteClockMeasure V), ∀ x : V,
      Tendsto (fun n ↦ arrival streamNNReal n (ω x)) atTop atTop := by
  refine ae_all_iff.mpr fun x ↦ ?_
  have hmap : (siteClockMeasure V).map (fun ω : SiteClockSample V ↦ ω x) =
      poissonStreamMeasure := by
    rw [siteClockMeasure, Measure.infinitePi_map_eval]
  have ht := ae_tendsto_arrival_streamNNReal
  rw [← hmap] at ht
  exact ae_of_ae_map (measurable_pi_apply x).aemeasurable ht

private theorem ae_ne_of_infinitePi_null_const {ι α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {i j : ι} (hij : i ≠ j)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hnull : ∀ c : ℝ, P {y | g y = c} = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ι ↦ P), f (ω i) ≠ g (ω j) := by
  rw [ae_iff]
  have hset : {ω : ι → α | ¬ f (ω i) ≠ g (ω j)} =
      (fun ω ↦ (ω i, ω j)) ⁻¹' {p : α × α | f p.1 = g p.2} := by
    ext ω; simp
  have hmeas_pair : Measurable fun ω : ι → α ↦ (ω i, ω j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hm_eq : MeasurableSet {p : α × α | f p.1 = g p.2} :=
    measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)
  rw [hset, ← Measure.map_apply hmeas_pair hm_eq, Measure.infinitePi_map_eval_prod hij,
    Measure.prod_apply hm_eq]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hm_eq) |>.mpr ?_
  refine ae_of_all _ fun x ↦ ?_
  dsimp only
  have hpre : Prod.mk x ⁻¹' {p : α × α | f p.1 = g p.2} = {y : α | g y = f x} := by
    ext y; simp [eq_comm]
  rw [hpre]
  exact hnull (f x)

/-- Almost surely under `siteClockMeasure V` (`[Countable V]`), no two distinct sites have
simultaneous clock rings. -/
theorem ae_noSimultaneous_siteClockMeasure {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(siteClockMeasure V), ∀ (x y : V) (n₁ n₂ : ℕ), x ≠ y →
      streamArrival 1 n₁ (ω x) ≠ streamArrival 1 n₂ (ω y) := by
  refine ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦
    ae_all_iff.mpr fun n₁ ↦ ae_all_iff.mpr fun n₂ ↦ ?_
  by_cases hxy : x = y
  · exact ae_of_all _ fun _ hne ↦ absurd hxy hne
  · rw [siteClockMeasure]
    exact (ae_ne_of_infinitePi_null_const hxy (measurable_streamArrival 1 n₁)
      (measurable_streamArrival 1 n₂) (poissonStreamMeasure_streamArrival_eq_zero one_pos n₂)).mono
      fun _ h _ ↦ h

/-- Almost surely under `siteClockMeasure V` (`[Countable V]`), no clock rings at fixed time
`t`. -/
theorem ae_noMarkAt_siteClockMeasure {V : Type*} [Countable V] (t : ℝ) :
    ∀ᵐ ω ∂(siteClockMeasure V), ∀ (x : V) (n : ℕ), streamArrival 1 n (ω x) ≠ t := by
  refine ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun n ↦ ?_
  rw [ae_iff]
  have hset : {ω : SiteClockSample V | ¬ streamArrival 1 n (ω x) ≠ t} =
      (fun ω ↦ ω x) ⁻¹' {w | streamArrival 1 n w = t} := by
    ext ω; simp
  rw [hset, ← Measure.map_apply (measurable_pi_apply x)
    (measurable_streamArrival 1 n (measurableSet_singleton t)),
    siteClockMeasure, Measure.infinitePi_map_eval]
  exact poissonStreamMeasure_streamArrival_eq_zero one_pos n t

/-- Full-measure regularity predicate for `SiteClockSample V`: strictly positive increments,
nonexplosion at all sites, and no simultaneous rings at distinct sites. -/
def GoodSiteClocks (V : Type*) (ω : SiteClockSample V) : Prop :=
  (∀ (x : V) (k : ℕ), 0 < ω x k) ∧
  (∀ x : V, Tendsto (fun n ↦ arrival streamNNReal n (ω x)) atTop atTop) ∧
  (∀ (x y : V) (n₁ n₂ : ℕ), x ≠ y → streamArrival 1 n₁ (ω x) ≠ streamArrival 1 n₂ (ω y))

/-- Unfolding characterization of `GoodSiteClocks V`. -/
theorem goodSiteClocks_iff {V : Type*} (ω : SiteClockSample V) :
    GoodSiteClocks V ω ↔
      (∀ (x : V) (k : ℕ), 0 < ω x k) ∧
      (∀ x : V, Tendsto (fun n ↦ arrival streamNNReal n (ω x)) atTop atTop) ∧
      (∀ (x y : V) (n₁ n₂ : ℕ), x ≠ y → streamArrival 1 n₁ (ω x) ≠ streamArrival 1 n₂ (ω y)) := by
  rfl

/-- Almost every sample under `siteClockMeasure V` (`[Countable V]`) satisfies
`GoodSiteClocks V`. -/
theorem ae_goodSiteClocks {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(siteClockMeasure V), GoodSiteClocks V ω := by
  filter_upwards [ae_pos_siteClockMeasure, ae_tendsto_arrival_siteClockMeasure,
    ae_noSimultaneous_siteClockMeasure] with ω hpos ht hno
  exact ⟨hpos, ht, hno⟩

end SiteClocks

/-! ### Joint measurability of parameterized renewal counts and shifted streams -/

section JointMeasurability

/-- Joint measurability of `(t, ω) ↦ renewalCountNat T t ω` when each increment `T n` is
measurable. -/
theorem measurable_renewalCountNat_prod {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n)) :
    Measurable fun p : ℝ≥0 × Ω ↦ renewalCountNat T p.1 p.2 := by
  classical
  let T' : ℕ → ℝ≥0 × Ω → ℝ≥0 := fun n p ↦ T n p.2
  have hT' : ∀ n, Measurable (T' n) := fun n ↦ (hT n).comp measurable_snd
  have hdef : (fun p : ℝ≥0 × Ω ↦ renewalCountNat T p.1 p.2) =
      fun p ↦ if Tendsto (fun k ↦ arrival T' k p) atTop atTop then
        ⌊(∑' n : ℕ, if arrival T' (n + 1) p ≤ p.1 then (1 : ℝ≥0∞) else 0).toReal⌋₊
      else 0 := by
    funext p
    simp only [renewalCountNat_def, renewalCount_def, T', arrival_def]
  rw [hdef]
  refine Measurable.ite (measurableSet_tendsto atTop (measurable_arrival hT')) ?_ measurable_const
  refine (Measurable.tsum fun n ↦ ?_).ennreal_toReal.nat_floor
  exact Measurable.ite (measurableSet_le (measurable_arrival hT' (n + 1)) measurable_fst)
    measurable_const measurable_const

/-- Joint measurability of `(t, w) ↦ shiftStream t w`. -/
theorem measurable_shiftStream_prod :
    Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ shiftStream p.1 p.2 := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  have hcnt : Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ renewalCountNat streamNNReal p.1 p.2 :=
    measurable_renewalCountNat_prod measurable_streamNNReal
  cases n with
  | zero =>
    have h0 : (fun p : ℝ≥0 × (ℕ → ℝ) ↦ shiftStream p.1 p.2 0) =
        fun p ↦ ((arrival streamNNReal (renewalCountNat streamNNReal p.1 p.2 + 1) p.2 - p.1 :
          ℝ≥0) : ℝ) := by
      funext p
      change (renewalRestart streamNNReal p.1 0 p.2 : ℝ) = _
      rw [renewalRestart_zero, renewalExcess_def]
    rw [h0]
    have harr : Measurable fun (w : ℕ → ℝ) k ↦ arrival streamNNReal k w :=
      measurable_pi_iff.mpr fun k ↦ measurable_arrival measurable_streamNNReal k
    exact (((harr.comp measurable_snd).eval_index (hcnt.add_const 1)).sub
      measurable_fst).coe_nnreal_real
  | succ n =>
    have hs : (fun p : ℝ≥0 × (ℕ → ℝ) ↦ shiftStream p.1 p.2 (n + 1)) =
        fun p ↦ (streamNNReal (renewalCountNat streamNNReal p.1 p.2 + n + 1) p.2 : ℝ) := by
      funext p
      change (renewalRestart streamNNReal p.1 (n + 1) p.2 : ℝ) = _
      rw [renewalRestart_succ]
    rw [hs]
    have hstr : Measurable fun (w : ℕ → ℝ) k ↦ streamNNReal k w :=
      measurable_pi_iff.mpr fun k ↦ measurable_streamNNReal k
    exact ((hstr.comp measurable_snd).eval_index
      ((hcnt.add_const n).add_const 1)).coe_nnreal_real

end JointMeasurability

/-! ### Splitting and restarting at the first clock ring of a fixed site -/

section OriginSplit

private def glueSiteClock {V : Type*} [DecidableEq V] (x₀ : V)
    (p : (ℕ → ℝ) × SiteClockSample {y : V // y ≠ x₀}) : SiteClockSample V :=
  fun x ↦ if h : x = x₀ then p.1 else p.2 ⟨x, h⟩

private theorem measurable_glueSiteClock {V : Type*} [DecidableEq V] (x₀ : V) :
    Measurable (glueSiteClock x₀) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  dsimp [glueSiteClock]
  split_ifs
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

private theorem measurePreserving_glueSiteClock {V : Type*} [DecidableEq V] (x₀ : V) :
    MeasurePreserving (glueSiteClock x₀)
      (poissonStreamMeasure.prod (siteClockMeasure {y : V // y ≠ x₀})) (siteClockMeasure V) where
  measurable := measurable_glueSiteClock x₀
  map_eq := by
    nth_rw 2 [siteClockMeasure]
    refine Measure.eq_infinitePi (fun _ : V ↦ poissonStreamMeasure) fun s A hA ↦ ?_
    classical
    let s' : Finset {y : V // y ≠ x₀} :=
      (s.erase x₀).preimage Subtype.val Subtype.val_injective.injOn
    let A0 : Set (ℕ → ℝ) := if x₀ ∈ s then A x₀ else Set.univ
    have hpre : glueSiteClock x₀ ⁻¹' (s : Set V).pi A =
        A0 ×ˢ ((s' : Set {y : V // y ≠ x₀}).pi fun y ↦ A y.1) := by
      ext ⟨w₀, ω'⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A0, s',
        Finset.mem_preimage, glueSiteClock]
      constructor
      · intro h
        refine ⟨?_, fun y hy ↦ ?_⟩
        · by_cases hx0 : x₀ ∈ s
          · simpa [hx0] using h x₀ hx0
          · simp [hx0]
        · obtain ⟨hne, hys⟩ := Finset.mem_erase.mp hy
          simpa [hne] using h y.1 hys
      · rintro ⟨hw0, hω'⟩ x hx
        by_cases hxx : x = x₀
        · subst hxx
          simpa [hx] using hw0
        · simpa [hxx] using hω' ⟨x, hxx⟩ (Finset.mem_erase.mpr ⟨hxx, hx⟩)
    rw [Measure.map_apply (measurable_glueSiteClock x₀)
        (MeasurableSet.pi s.countable_toSet fun x _ ↦ hA x),
      hpre, Measure.prod_prod, siteClockMeasure, Measure.infinitePi_pi _ fun y _ ↦ hA y.1]
    have hprod_s' : ∏ y ∈ s', poissonStreamMeasure (A y.1) =
        ∏ x ∈ s.erase x₀, poissonStreamMeasure (A x) := by
      refine Finset.prod_bij (fun y _ ↦ y.1)
        (fun y hy ↦ Finset.mem_preimage.mp hy)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_preimage.mpr hx, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hprod_s']
    by_cases hx0 : x₀ ∈ s
    · simp only [A0, hx0, ↓reduceIte]
      exact Finset.mul_prod_erase s (fun x ↦ poissonStreamMeasure (A x)) hx0
    · simp only [A0, hx0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem hx0]

private def unsplitSiteClock {V : Type*} (x₀ : V) (ω : SiteClockSample V) :
    (ℕ → ℝ) × SiteClockSample {y : V // y ≠ x₀} :=
  (ω x₀, fun y ↦ ω y.1)

private theorem measurable_unsplitSiteClock {V : Type*} (x₀ : V) :
    Measurable (unsplitSiteClock x₀) :=
  (measurable_pi_apply x₀).prodMk (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply y.1)

private theorem measurePreserving_unsplitSiteClock {V : Type*} (x₀ : V) :
    MeasurePreserving (unsplitSiteClock x₀)
      (siteClockMeasure V) (poissonStreamMeasure.prod (siteClockMeasure {y : V // y ≠ x₀})) where
  measurable := measurable_unsplitSiteClock x₀
  map_eq := by
    classical
    have hcomp : unsplitSiteClock x₀ ∘ glueSiteClock x₀ = id := by
      funext ⟨w₀, ω'⟩
      refine Prod.ext (by simp [unsplitSiteClock, glueSiteClock]) (funext fun y ↦ ?_)
      simp [unsplitSiteClock, glueSiteClock, y.2]
    calc (siteClockMeasure V).map (unsplitSiteClock x₀)
        = ((poissonStreamMeasure.prod (siteClockMeasure {y : V // y ≠ x₀})).map
            (glueSiteClock x₀)).map (unsplitSiteClock x₀) := by
          rw [(measurePreserving_glueSiteClock x₀).map_eq]
      _ = (poissonStreamMeasure.prod (siteClockMeasure {y : V // y ≠ x₀})).map
            (unsplitSiteClock x₀ ∘ glueSiteClock x₀) :=
          Measure.map_map (measurable_unsplitSiteClock x₀) (measurable_glueSiteClock x₀)
      _ = poissonStreamMeasure.prod (siteClockMeasure {y : V // y ≠ x₀}) := by
          rw [hcomp, Measure.map_id]

private theorem measurePreserving_siteShift (W : Type*) (r : ℝ≥0) :
    MeasurePreserving (fun (ω : SiteClockSample W) y ↦ shiftStream r (ω y))
      (siteClockMeasure W) (siteClockMeasure W) where
  measurable :=
    measurable_pi_iff.mpr fun y ↦ (measurable_shiftStream r).comp (measurable_pi_apply y)
  map_eq := by
    rw [siteClockMeasure, Measure.infinitePi_map_pi _ fun _ ↦ measurable_shiftStream r]
    congr 1; funext y
    exact (measurePreserving_shiftStream r).map_eq

/-- Post-ring site clocks restarted immediately after the first clock ring at `x₀`. -/
noncomputable def postRingClock {V : Type*} [DecidableEq V] (x₀ : V) (ω : SiteClockSample V) :
    SiteClockSample V :=
  fun x ↦ if x = x₀ then fun k ↦ ω x₀ (k + 1)
    else shiftStream (Real.toNNReal (ω x₀ 0)) (ω x)

/-- Evaluation of `postRingClock x₀ ω` at `x₀`. -/
@[simp]
theorem postRingClock_self {V : Type*} [DecidableEq V] (x₀ : V) (ω : SiteClockSample V)
    (k : ℕ) : postRingClock x₀ ω x₀ k = ω x₀ (k + 1) := by
  simp [postRingClock]

/-- Evaluation of `postRingClock x₀ ω` at `x ≠ x₀`. -/
@[simp]
theorem postRingClock_of_ne {V : Type*} [DecidableEq V] {x₀ x : V} (hx : x ≠ x₀)
    (ω : SiteClockSample V) :
    postRingClock x₀ ω x = shiftStream (Real.toNNReal (ω x₀ 0)) (ω x) := by
  simp [postRingClock, hx]

/-- Measurability of `postRingClock x₀`. -/
theorem measurable_postRingClock {V : Type*} [DecidableEq V] (x₀ : V) :
    Measurable (postRingClock x₀) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  dsimp [postRingClock]
  split_ifs
  · exact measurable_pi_iff.mpr fun k ↦
      (measurable_pi_apply (k + 1)).comp (measurable_pi_apply x₀)
  · exact measurable_shiftStream_prod.comp
      ((((measurable_pi_apply 0).comp (measurable_pi_apply x₀)).real_toNNReal).prodMk
        (measurable_pi_apply x))

/-- Joint map extracting `(ω x₀ 0, postRingClock x₀ ω)`: the first clock ring at `x₀` paired
with the restarted post-ring clocks on all of `V`. -/
noncomputable def splitOriginClock {V : Type*} [DecidableEq V] (x₀ : V) (ω : SiteClockSample V) :
    ℝ × SiteClockSample V :=
  (ω x₀ 0, postRingClock x₀ ω)

/-- First coordinate of `splitOriginClock x₀ ω`. -/
@[simp]
theorem splitOriginClock_fst {V : Type*} [DecidableEq V] (x₀ : V) (ω : SiteClockSample V) :
    (splitOriginClock x₀ ω).1 = ω x₀ 0 := by rfl

/-- Second coordinate of `splitOriginClock x₀ ω`. -/
@[simp]
theorem splitOriginClock_snd {V : Type*} [DecidableEq V] (x₀ : V) (ω : SiteClockSample V) :
    (splitOriginClock x₀ ω).2 = postRingClock x₀ ω := by rfl

/-- Measurability of `splitOriginClock x₀`. -/
theorem measurable_splitOriginClock {V : Type*} [DecidableEq V] (x₀ : V) :
    Measurable (splitOriginClock x₀) :=
  ((measurable_pi_apply 0).comp (measurable_pi_apply x₀)).prodMk (measurable_postRingClock x₀)

/-- **Origin-ring splitting theorem**: `(ω x₀ 0, postRingClock x₀ ω)` pushes `siteClockMeasure V`
to `(expMeasure 1).prod (siteClockMeasure V)`. -/
theorem measurePreserving_splitOriginClock {V : Type*} [DecidableEq V] (x₀ : V) :
    MeasurePreserving (splitOriginClock x₀) (siteClockMeasure V)
      ((expMeasure 1).prod (siteClockMeasure V)) where
  measurable := measurable_splitOriginClock x₀
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let W := {y : V // y ≠ x₀}
    let P₀ := poissonStreamMeasure
    let PW := siteClockMeasure W
    let E := expMeasure 1
    let step1 : MeasurePreserving (unsplitSiteClock x₀) (siteClockMeasure V) (P₀.prod PW) :=
      measurePreserving_unsplitSiteClock x₀
    let step2 : MeasurePreserving (Prod.map splitStream id) (P₀.prod PW) ((E.prod P₀).prod PW) :=
      measurePreserving_splitStream.prod (MeasurePreserving.id PW)
    let assoc : (ℝ × (ℕ → ℝ)) × SiteClockSample W → ℝ × ((ℕ → ℝ) × SiteClockSample W) :=
      fun z ↦ (z.1.1, (z.1.2, z.2))
    have hassoc_meas : Measurable assoc :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hassoc : MeasurePreserving assoc ((E.prod P₀).prod PW) (E.prod (P₀.prod PW)) := by
      refine ⟨hassoc_meas, ?_⟩
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hassoc_meas (hA.prod hB),
        Measure.prod_apply (hassoc_meas (hA.prod hB))]
      have hsec : ∀ p : ℝ × (ℕ → ℝ),
          PW (Prod.mk p ⁻¹' (assoc ⁻¹' (A ×ˢ B))) =
            A.indicator 1 p.1 * PW (Prod.mk p.2 ⁻¹' B) := fun ⟨s, w₀⟩ ↦ by
        by_cases hs : s ∈ A
        · simp only [Set.indicator_of_mem hs, Pi.one_apply, one_mul]
          congr 1; ext ω'; simp [assoc, hs]
        · simp only [Set.indicator_of_notMem hs, zero_mul]
          have he : Prod.mk (s, w₀) ⁻¹' (assoc ⁻¹' (A ×ˢ B)) = ∅ := by ext ω'; simp [assoc, hs]
          rw [he, measure_empty]
      simp_rw [hsec]
      have hm_f : Measurable fun p : ℝ × (ℕ → ℝ) ↦
          A.indicator (1 : ℝ → ℝ≥0∞) p.1 * PW (Prod.mk p.2 ⁻¹' B) :=
        ((measurable_one.indicator hA).comp measurable_fst).mul
          ((measurable_measure_prodMk_left hB).comp measurable_snd)
      rw [MeasureTheory.lintegral_prod _ hm_f.aemeasurable]
      have hinner : ∀ s : ℝ, ∫⁻ w₀, A.indicator 1 s * PW (Prod.mk w₀ ⁻¹' B) ∂P₀ =
          A.indicator 1 s * (P₀.prod PW) B := fun s ↦ by
        rw [lintegral_const_mul _ (measurable_measure_prodMk_left hB), ← Measure.prod_apply hB]
      simp_rw [hinner, lintegral_mul_const _ (measurable_one.indicator hA),
        lintegral_indicator_one hA]
    let shiftFiber : ℝ × ((ℕ → ℝ) × SiteClockSample W) → ℝ × ((ℕ → ℝ) × SiteClockSample W) :=
      fun ⟨s, w₀, ω'⟩ ↦ (s, (w₀, fun y ↦ shiftStream (Real.toNNReal s) (ω' y)))
    have hshift_meas : Measurable shiftFiber :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun y ↦ measurable_shiftStream_prod.comp
          (measurable_fst.real_toNNReal.prodMk
            ((measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)))))
    have hshift : MeasurePreserving shiftFiber
        (E.prod (P₀.prod PW)) (E.prod (P₀.prod PW)) := by
      refine ⟨hshift_meas, ?_⟩
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hshift_meas (hA.prod hB),
        Measure.prod_apply (hshift_meas (hA.prod hB))]
      have hsec : ∀ s : ℝ,
          (P₀.prod PW) (Prod.mk s ⁻¹' (shiftFiber ⁻¹' (A ×ˢ B))) =
            A.indicator 1 s * (P₀.prod PW) B := fun s ↦ by
        by_cases hs : s ∈ A
        · simp only [Set.indicator_of_mem hs, Pi.one_apply, one_mul]
          let f_s := Prod.map (id : (ℕ → ℝ) → (ℕ → ℝ))
            (fun (ω' : SiteClockSample W) y ↦ shiftStream (Real.toNNReal s) (ω' y))
          have hf_s : MeasurePreserving f_s (P₀.prod PW) (P₀.prod PW) :=
            (MeasurePreserving.id P₀).prod (measurePreserving_siteShift W (Real.toNNReal s))
          have hpre : Prod.mk s ⁻¹' (shiftFiber ⁻¹' (A ×ˢ B)) = f_s ⁻¹' B := by
            ext ⟨w₀, ω'⟩; simp [shiftFiber, f_s, hs]
          rw [hpre, ← Measure.map_apply hf_s.measurable hB, hf_s.map_eq]
        · simp only [Set.indicator_of_notMem hs, zero_mul]
          have he : Prod.mk s ⁻¹' (shiftFiber ⁻¹' (A ×ˢ B)) = ∅ := by
            ext ⟨w₀, ω'⟩; simp [shiftFiber, hs]
          rw [he, measure_empty]
      simp_rw [hsec, lintegral_mul_const _ (measurable_one.indicator hA),
        lintegral_indicator_one hA]
    let step4 : MeasurePreserving (Prod.map id (glueSiteClock x₀))
        (E.prod (P₀.prod PW)) (E.prod (siteClockMeasure V)) :=
      (MeasurePreserving.id E).prod (measurePreserving_glueSiteClock x₀)
    have hcomp : splitOriginClock x₀ =
        Prod.map id (glueSiteClock x₀) ∘ shiftFiber ∘ assoc ∘
          Prod.map splitStream id ∘ unsplitSiteClock x₀ := by
      funext ω
      refine Prod.ext rfl (funext fun x ↦ ?_)
      dsimp only [splitOriginClock, postRingClock, Function.comp_apply, Prod.map_apply, id_eq,
        shiftFiber, assoc, unsplitSiteClock, glueSiteClock]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [hcomp]
    exact (step4.comp (hshift.comp (hassoc.comp (step2.comp step1)))).map_eq

/-- Under `siteClockMeasure V`, the first clock ring at `x₀` has `Exp(1)` distribution. -/
theorem hasLaw_firstRing_siteClockMeasure {V : Type*} (x₀ : V) :
    HasLaw (fun ω : SiteClockSample V ↦ ω x₀ 0) (expMeasure 1) (siteClockMeasure V) := by
  classical
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h1 := (MeasureTheory.measurePreserving_fst (μ := expMeasure 1)
    (ν := siteClockMeasure V)).comp (measurePreserving_splitOriginClock x₀)
  exact ⟨h1.measurable.aemeasurable, h1.map_eq⟩

/-- Under `siteClockMeasure V`, the first clock ring `ω x₀ 0` is independent of
`postRingClock x₀ ω`. -/
theorem indepFun_firstRing_postRingClock {V : Type*} [DecidableEq V] (x₀ : V) :
    IndepFun (fun ω : SiteClockSample V ↦ ω x₀ 0) (postRingClock x₀) (siteClockMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmp := measurePreserving_splitOriginClock (V := V) x₀
  have h1 := (MeasureTheory.measurePreserving_fst (μ := expMeasure 1)
    (ν := siteClockMeasure V)).comp hmp
  have h2 := (MeasureTheory.measurePreserving_snd (μ := expMeasure 1)
    (ν := siteClockMeasure V)).comp hmp
  refine (indepFun_iff_map_prod_eq_prod_map_map
    ((measurable_pi_apply 0).comp (measurable_pi_apply x₀)).aemeasurable
    (measurable_postRingClock x₀).aemeasurable).mpr ?_
  change (siteClockMeasure V).map (splitOriginClock x₀) =
    ((siteClockMeasure V).map (Prod.fst ∘ splitOriginClock x₀)).prod
      ((siteClockMeasure V).map (Prod.snd ∘ splitOriginClock x₀))
  rw [hmp.map_eq, h1.map_eq, h2.map_eq]

/-- Under `siteClockMeasure V`, `postRingClock x₀` has identical distribution to `id`. -/
theorem identDistrib_postRingClock {V : Type*} [DecidableEq V] (x₀ : V) :
    IdentDistrib (postRingClock x₀) id (siteClockMeasure V) (siteClockMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h2 := (MeasureTheory.measurePreserving_snd (μ := expMeasure 1)
    (ν := siteClockMeasure V)).comp (measurePreserving_splitOriginClock x₀)
  exact ⟨(measurable_postRingClock x₀).aemeasurable, aemeasurable_id,
    h2.map_eq.trans Measure.map_id.symm⟩

/-- Arrival times at `x₀` in `postRingClock x₀ ω` shift the subsequent rings at `x₀` by
`ω x₀ 0`. -/
theorem streamArrival_postRingClock_self {V : Type*} [DecidableEq V] {x₀ : V}
    {ω : SiteClockSample V} (hpos : 0 ≤ ω x₀ 0) (n : ℕ) :
    ω x₀ 0 + streamArrival 1 n (postRingClock x₀ ω x₀) = streamArrival 1 (n + 1) (ω x₀) := by
  have hps : ∀ m : ℕ, streamPartialSum m (fun k ↦ ω x₀ (k + 1)) + max (ω x₀ 0) 0 =
      streamPartialSum (m + 1) (ω x₀) := fun m ↦ by
    induction m with
    | zero => simp [streamPartialSum_succ]
    | succ m ih =>
      rw [streamPartialSum_succ m, add_right_comm, ih, streamPartialSum_succ (m + 1)]
  simp only [postRingClock, ↓reduceIte, streamArrival_def, one_pos, div_one]
  rw [← hps (n + 1), max_eq_left hpos]; ring

/-- For `y ≠ x₀` and `τ ≥ 0`, `τ` is a ring time at `y` in `postRingClock x₀ ω` if and only if
`ω x₀ 0 + τ` is a ring time at `y` in `ω` (under `GoodSiteClocks V ω`). -/
theorem mem_range_streamArrival_postRingClock_ne_iff {V : Type*} [DecidableEq V] {x₀ y : V}
    (hy : y ≠ x₀) {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∃ n : ℕ, streamArrival 1 n (postRingClock x₀ ω y) = τ) ↔
      ∃ m : ℕ, streamArrival 1 m (ω y) = ω x₀ 0 + τ := by
  let E : ℝ≥0 := Real.toNNReal (ω x₀ 0)
  have hE : (E : ℝ) = ω x₀ 0 := Real.coe_toNNReal (ω x₀ 0) (hω.1 x₀ 0).le
  have hno : ∀ n : ℕ, streamArrival 1 n (ω y) ≠ (E : ℝ) := fun n h ↦ by
    rw [hE] at h
    have hx₀ : streamArrival 1 0 (ω x₀) = ω x₀ 0 := by
      simp [streamArrival_def, streamPartialSum_succ, max_eq_left (hω.1 x₀ 0).le]
    exact hω.2.2 y x₀ n 0 hy (h.trans hx₀.symm)
  have heq := mem_range_streamArrival_shiftStream_iff (hω.2.1 y) one_pos E hno hτ
  simp only [Real.toNNReal_one, one_mul, hE] at heq
  simpa [postRingClock, hy] using heq

end OriginSplit

end Papers.arxiv_2609_24056
