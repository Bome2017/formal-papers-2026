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

public import Papers.arxiv_2609_24056.FiniteDuality

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Infinite-Volume `ℤ^d` Ballistic Deposition, Stabilization, and Penrose Duality

This module constructs the infinite-volume continuous-time ballistic deposition and autonomous
next-arrival processes on `ℤ^d` (`Fin d → ℤ`) via monotone finite-box truncations
`Λ_L = latticeBox d L`, establishes finite-box duality and path bounds for `seedInfProfile`,
proves box and time monotonicity, and establishes almost-sure stabilization of the coupled
infinite-volume processes `naInfState`, `bdInfState`, `naInfHeight`, `naInfRadius`, and
`bdInfHeightAt` (together with their `AEMeasurable` properties).

## Main declarations

* `Papers.«arxiv-2609.24056».seedInfProfile`, `Papers.«arxiv-2609.24056».flatInfProfile`,
  `Papers.«arxiv-2609.24056».naTruncState`, `Papers.«arxiv-2609.24056».bdTruncState`,
  `Papers.«arxiv-2609.24056».naTruncHeight`, `Papers.«arxiv-2609.24056».naTruncRadius`,
  `Papers.«arxiv-2609.24056».bdTruncHeightAt`
* `Papers.«arxiv-2609.24056».limAtTopNat`, `Papers.«arxiv-2609.24056».limAtTopNatNat`,
  `Papers.«arxiv-2609.24056».naInfState`, `Papers.«arxiv-2609.24056».bdInfState`,
  `Papers.«arxiv-2609.24056».naInfHeight`, `Papers.«arxiv-2609.24056».naInfRadius`,
  `Papers.«arxiv-2609.24056».bdInfHeightAt`
* `Papers.«arxiv-2609.24056».naTruncState_mono_box`,
  `Papers.«arxiv-2609.24056».bdTruncState_mono_box`,
  `Papers.«arxiv-2609.24056».naTruncState_stabilizes_of_radius_lt`,
  `Papers.«arxiv-2609.24056».ae_stabilizes_naTruncState_and_bdTruncState`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- `eq:seed_initial_configuration` (L62–69)
- Truncated finite-box coupling and `ℤ^d` stabilization construction (L468–479).
-/

public section

open SimpleGraph Combinatorics.Grid Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_24056

/-! ### Canonical `ℤ^d` initial profiles and finite-box truncations -/

section TruncatedProcesses

/-- Infinite-volume seed initial configuration `ξ^0(0, ·)` on `ℤ^d` (`0` at `0`, `⊥` off `0`). -/
def seedInfProfile (d : ℕ) : (Fin d → ℤ) → WithBot ℕ := seedProfile (0 : Fin d → ℤ)

/-- Definitional expansion of `seedInfProfile`. -/
theorem seedInfProfile_def (d : ℕ) :
    seedInfProfile d = seedProfile (0 : Fin d → ℤ) := by rfl

/-- Pointwise evaluation of `seedInfProfile`. -/
@[simp] theorem seedInfProfile_apply (d : ℕ) (x : Fin d → ℤ) :
    seedInfProfile d x = seedProfile (0 : Fin d → ℤ) x := by rfl

/-- Infinite-volume flat initial configuration equal to `0` at every site of `ℤ^d`. -/
def flatInfProfile (d : ℕ) : (Fin d → ℤ) → WithBot ℕ := fun _ ↦ (0 : WithBot ℕ)

/-- Definitional expansion of `flatInfProfile`. -/
theorem flatInfProfile_def (d : ℕ) : flatInfProfile d = fun _ ↦ (0 : WithBot ℕ) := by rfl

/-- Pointwise evaluation of `flatInfProfile`. -/
@[simp] theorem flatInfProfile_apply (d : ℕ) (x : Fin d → ℤ) :
    flatInfProfile d x = (0 : WithBot ℕ) := by rfl

/-- Finite-box truncation of the next-arrival state at radius `L` (`Λ_L`) on `LatticeSample d`. -/
noncomputable def naTruncState (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) : (Fin d → ℤ) → WithBot ℕ :=
  extendSubProfile (latticeBox d L)
    (naBoxState (latticeBox d L) (fun x ↦ η₀ x.1) t (restrictSiteClock (latticeBox d L) ω))

/-- Definitional expansion of `naTruncState`. -/
theorem naTruncState_def (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) :
    naTruncState d η₀ L t ω = extendSubProfile (latticeBox d L)
      (naBoxState (latticeBox d L) (fun x ↦ η₀ x.1) t
        (restrictSiteClock (latticeBox d L) ω)) := by rfl

/-- Pointwise evaluation of `naTruncState`. -/
@[simp] theorem naTruncState_apply (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) (z : Fin d → ℤ) :
    naTruncState d η₀ L t ω z = extendSubProfile (latticeBox d L)
      (naBoxState (latticeBox d L) (fun x ↦ η₀ x.1) t
        (restrictSiteClock (latticeBox d L) ω)) z := by rfl

/-- Finite-box truncation of ballistic deposition at radius `L` (`Λ_L`) on `LatticeSample d`. -/
noncomputable def bdTruncState (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) : (Fin d → ℤ) → WithBot ℕ :=
  extendSubProfile (latticeBox d L)
    (bdBoxState (latticeBox d L) (fun x ↦ ξ₀ x.1) t (restrictSiteClock (latticeBox d L) ω))

/-- Definitional expansion of `bdTruncState`. -/
theorem bdTruncState_def (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) :
    bdTruncState d ξ₀ L t ω = extendSubProfile (latticeBox d L)
      (bdBoxState (latticeBox d L) (fun x ↦ ξ₀ x.1) t
        (restrictSiteClock (latticeBox d L) ω)) := by rfl

/-- Pointwise evaluation of `bdTruncState`. -/
@[simp] theorem bdTruncState_apply (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) (z : Fin d → ℤ) :
    bdTruncState d ξ₀ L t ω z = extendSubProfile (latticeBox d L)
      (bdBoxState (latticeBox d L) (fun x ↦ ξ₀ x.1) t
        (restrictSiteClock (latticeBox d L) ω)) z := by rfl

/-- Finite-box truncation maximum height `H_t^{Λ_L}` coupled on `LatticeSample d`. -/
noncomputable def naTruncHeight (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) : ℕ :=
  naBoxHeight (latticeBox d L) (fun x ↦ η₀ x.1) t (restrictSiteClock (latticeBox d L) ω)

/-- Definitional expansion of `naTruncHeight`. -/
theorem naTruncHeight_def (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) :
    naTruncHeight d η₀ L t ω = naBoxHeight (latticeBox d L) (fun x ↦ η₀ x.1) t
      (restrictSiteClock (latticeBox d L) ω) := by rfl

/-- Finite-box truncation `ℓ^1` support radius `R_t^{Λ_L}` coupled on `LatticeSample d`. -/
noncomputable def naTruncRadius (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) : ℕ :=
  naBoxRadius (latticeBox d L) (fun x ↦ η₀ x.1) t (restrictSiteClock (latticeBox d L) ω)

/-- Definitional expansion of `naTruncRadius`. -/
theorem naTruncRadius_def (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) :
    naTruncRadius d η₀ L t ω = naBoxRadius (latticeBox d L) (fun x ↦ η₀ x.1) t
      (restrictSiteClock (latticeBox d L) ω) := by rfl

/-- Finite-box truncation ballistic deposition height `f^{Λ_L}(t, x)` (`0` at `⊥`). -/
noncomputable def bdTruncHeightAt (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) (x : Fin d → ℤ) : ℕ :=
  (bdTruncState d ξ₀ L t ω x).unbotD 0

/-- Definitional expansion of `bdTruncHeightAt`. -/
theorem bdTruncHeightAt_def (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) (x : Fin d → ℤ) :
    bdTruncHeightAt d ξ₀ L t ω x = (bdTruncState d ξ₀ L t ω x).unbotD 0 := by rfl

private theorem restrict_seedInfProfile_eq (d L : ℕ) :
    (fun x : ↥(latticeBox d L) ↦ seedInfProfile d x.1) =
      seedProfile ⟨0, zero_mem_latticeBox d L⟩ := by
  ext x; by_cases hx : x.1 = 0
  · obtain rfl : x = ⟨0, zero_mem_latticeBox d L⟩ := Subtype.ext hx; simp
  · simp [hx, show x ≠ ⟨0, zero_mem_latticeBox d L⟩ from fun h ↦ hx (congrArg Subtype.val h)]

private theorem restrict_flatInfProfile_eq (d L : ℕ) :
    (fun x : ↥(latticeBox d L) ↦ flatInfProfile d x.1) =
      flatBoxProfile (Finset.univ : Finset ↥(latticeBox d L)) := by ext x; simp

private noncomputable def latToUnifBox (d L : ℕ) (ω : LatticeSample d) :
    UnifSample ↥(latticeBox d L) :=
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  latToUnif (restrictSiteClock (latticeBox d L) ω)

private theorem measurable_latToUnifBox (d L : ℕ) : Measurable (latToUnifBox d L) :=
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  measurable_latToUnif.comp (measurePreserving_restrictSiteClock (latticeBox d L)).measurable

/-- Restricting a `GoodSiteClocks (Fin d → ℤ)` sample to `Λ` yields `GoodSiteClocks ↥Λ`. -/
theorem goodSiteClocks_restrictSiteClock {V : Type*} (Λ : Finset V) {ω : SiteClockSample V}
    (hω : GoodSiteClocks V ω) : GoodSiteClocks ↥Λ (restrictSiteClock Λ ω) := by
  have h := (goodSiteClocks_iff ω).mp hω
  refine (goodSiteClocks_iff _).mpr ⟨fun x k ↦ ?_, fun x ↦ ?_, fun x y n₁ n₂ hxy ↦ ?_⟩
  · simpa only [restrictSiteClock_apply] using h.1 x.1 k
  · simpa only [restrictSiteClock_apply] using h.2.1 x.1
  · simpa only [restrictSiteClock_apply] using h.2.2 x.1 y.1 n₁ n₂ (fun hv ↦ hxy (Subtype.ext hv))

private theorem aemeasurable_of_unif {d L : ℕ} {γ : Type*} [MeasurableSpace γ]
    {f : LatticeSample d → γ} {g : UnifSample ↥(latticeBox d L) → γ}
    (hg : Measurable g) (heq : ∀ ω, GoodSiteClocks (Fin d → ℤ) ω → f ω = g (latToUnifBox d L ω)) :
    AEMeasurable f (latticeClockMeasure d) := by
  refine (hg.comp (measurable_latToUnifBox d L)).aemeasurable.congr ?_
  rw [latticeClockMeasure_def]; exact ae_goodSiteClocks.mono fun ω hω ↦ (heq ω hω).symm

/-- AE-measurability of `naTruncHeight d η₀ L t` under `latticeClockMeasure d`. -/
theorem aemeasurable_naTruncHeight (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ) (t : ℝ≥0) :
    AEMeasurable (naTruncHeight d η₀ L t) (latticeClockMeasure d) :=
  aemeasurable_of_unif (measurable_naUnifHeight (latticeBox d L) _ t) fun _ hω ↦
    let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
    naBoxHeight_eq_naUnifHeight_latToUnif (latticeBox d L) _ t
      (goodSiteClocks_restrictSiteClock _ hω)

/-- AE-measurability of `naTruncRadius d η₀ L t` under `latticeClockMeasure d`. -/
theorem aemeasurable_naTruncRadius (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ) (t : ℝ≥0) :
    AEMeasurable (naTruncRadius d η₀ L t) (latticeClockMeasure d) :=
  aemeasurable_of_unif (measurable_naUnifRadius (latticeBox d L) _ t) fun _ hω ↦
    let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
    naBoxRadius_eq_naUnifRadius_latToUnif (latticeBox d L) _ t
      (goodSiteClocks_restrictSiteClock _ hω)

/-- AE-measurability of `bdTruncHeightAt d ξ₀ L t · 0` under `latticeClockMeasure d`. -/
theorem aemeasurable_bdTruncHeightAt_zero (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ)
    (L : ℕ) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ bdTruncHeightAt d ξ₀ L t ω 0) (latticeClockMeasure d) :=
  aemeasurable_of_unif
    (measurable_bdUnifHeightAt (latticeBox d L) _ t ⟨0, zero_mem_latticeBox d L⟩) fun ω hω ↦ by
      let x₀ : ↥(latticeBox d L) := ⟨0, zero_mem_latticeBox d L⟩
      let _ : Nonempty ↥(latticeBox d L) := ⟨x₀⟩
      rw [bdTruncHeightAt_def, bdTruncState_def, extendSubProfile_of_mem _ _ x₀.2,
        show (⟨0, x₀.2⟩ : ↥(latticeBox d L)) = x₀ from rfl, ← bdBoxHeightAt_def]
      exact bdBoxHeightAt_eq_bdUnifHeightAt_latToUnif (latticeBox d L) _ t x₀
        (goodSiteClocks_restrictSiteClock _ hω)

private theorem identDistrib_restrict_box {d L : ℕ} {γ : Type*} [MeasurableSpace γ]
    {f : LatticeSample d → γ} {g h : SiteClockSample ↥(latticeBox d L) → γ}
    (hf : f = g ∘ restrictSiteClock (latticeBox d L))
    (hg_ae : g =ᵐ[siteClockMeasure ↥(latticeBox d L)] h) (hm : Measurable h) :
    IdentDistrib f g (latticeClockMeasure d) (siteClockMeasure ↥(latticeBox d L)) := by
  have hmp := measurePreserving_restrictSiteClock (V := Fin d → ℤ) (latticeBox d L)
  have hfd : f =ᵐ[latticeClockMeasure d] h ∘ restrictSiteClock (latticeBox d L) := by
    rw [hf, latticeClockMeasure_def]; exact hmp.quasiMeasurePreserving.ae hg_ae
  refine ⟨(hm.comp hmp.measurable).aemeasurable.congr hfd.symm,
    hm.aemeasurable.congr hg_ae.symm, ?_⟩
  rw [Measure.map_congr hfd, Measure.map_congr hg_ae,
    ← Measure.map_map hm hmp.measurable, latticeClockMeasure_def, hmp.map_eq]

private theorem identDistrib_naBox_lattice (d L : ℕ) (t : ℝ≥0) :
    IdentDistrib (naTruncHeight d (seedInfProfile d) L t)
      (naBoxHeight (latticeBox d L) (seedProfile ⟨0, zero_mem_latticeBox d L⟩) t)
      (latticeClockMeasure d) (siteClockMeasure ↥(latticeBox d L)) :=
  let Λ := latticeBox d L; let x₀ : ↥Λ := ⟨0, zero_mem_latticeBox d L⟩
  let _ : Nonempty ↥Λ := ⟨x₀⟩
  identDistrib_restrict_box (h := fun ω' ↦ naUnifHeight Λ (seedProfile x₀) t (latToUnif ω'))
    (funext fun _ ↦ by rw [Function.comp_apply, naTruncHeight_def, restrict_seedInfProfile_eq])
    (ae_goodSiteClocks.mono fun _ hω ↦ naBoxHeight_eq_naUnifHeight_latToUnif Λ _ t hω)
    ((measurable_naUnifHeight Λ _ t).comp measurable_latToUnif)

private theorem identDistrib_naRadius_lattice (d L : ℕ) (t : ℝ≥0) :
    IdentDistrib (naTruncRadius d (seedInfProfile d) L t)
      (naBoxRadius (latticeBox d L) (seedProfile ⟨0, zero_mem_latticeBox d L⟩) t)
      (latticeClockMeasure d) (siteClockMeasure ↥(latticeBox d L)) :=
  let Λ := latticeBox d L; let x₀ : ↥Λ := ⟨0, zero_mem_latticeBox d L⟩
  let _ : Nonempty ↥Λ := ⟨x₀⟩
  identDistrib_restrict_box (h := fun ω' ↦ naUnifRadius Λ (seedProfile x₀) t (latToUnif ω'))
    (funext fun _ ↦ by rw [Function.comp_apply, naTruncRadius_def, restrict_seedInfProfile_eq])
    (ae_goodSiteClocks.mono fun _ hω ↦ naBoxRadius_eq_naUnifRadius_latToUnif Λ _ t hω)
    ((measurable_naUnifRadius Λ _ t).comp measurable_latToUnif)

/-- Finite-box seed height tail bound on `LatticeSample d`. -/
theorem measureReal_naTruncHeight_seed_ge_le (d L : ℕ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (latticeClockMeasure d).real {ω | k ≤ naTruncHeight d (seedInfProfile d) L t ω} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  let x₀ : ↥(latticeBox d L) := ⟨0, zero_mem_latticeBox d L⟩
  let _ : Nonempty ↥(latticeBox d L) := ⟨x₀⟩
  have hm := (identDistrib_naBox_lattice d L t).measure_mem_eq (measurableSet_Ici (a := k))
  change (latticeClockMeasure d) {ω | k ≤ naTruncHeight d (seedInfProfile d) L t ω} =
    (siteClockMeasure ↥(latticeBox d L))
      {ω' | k ≤ naBoxHeight (latticeBox d L) (seedProfile x₀) t ω'} at hm
  simpa only [Measure.real_def, hm] using
    measureReal_naBoxHeight_seed_ge_le (latticeBox d L) x₀ t hk

/-- Finite-box seed support-radius tail bound on `LatticeSample d`. -/
theorem measureReal_naTruncRadius_seed_ge_le (d L : ℕ) (t : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (latticeClockMeasure d).real {ω | k ≤ naTruncRadius d (seedInfProfile d) L t ω} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - k) := by
  let x₀ : ↥(latticeBox d L) := ⟨0, zero_mem_latticeBox d L⟩
  let _ : Nonempty ↥(latticeBox d L) := ⟨x₀⟩
  have hm := (identDistrib_naRadius_lattice d L t).measure_mem_eq (measurableSet_Ici (a := k))
  change (latticeClockMeasure d) {ω | k ≤ naTruncRadius d (seedInfProfile d) L t ω} =
    (siteClockMeasure ↥(latticeBox d L))
      {ω' | k ≤ naBoxRadius (latticeBox d L) (seedProfile x₀) t ω'} at hm
  simpa only [Measure.real_def, hm] using
    measureReal_naBoxRadius_seed_ge_le (latticeBox d L) (zero_mem_latticeBox d L) t hk

/-- Finite-box Penrose duality inherited on `LatticeSample d`. -/
theorem identDistrib_bdTruncHeightAt_naTruncHeight (d L : ℕ) (t : ℝ≥0) :
    IdentDistrib (fun ω ↦ bdTruncHeightAt d (flatInfProfile d) L t ω 0)
      (naTruncHeight d (seedInfProfile d) L t)
      (latticeClockMeasure d) (latticeClockMeasure d) := by
  let Λ := latticeBox d L; let x₀ : ↥Λ := ⟨0, zero_mem_latticeBox d L⟩
  let _ : Nonempty ↥Λ := ⟨x₀⟩
  have hid1 : IdentDistrib (fun ω ↦ bdTruncHeightAt d (flatInfProfile d) L t ω 0)
      (fun ω' ↦ bdBoxHeightAt Λ (flatBoxProfile Finset.univ) t ω' x₀)
      (latticeClockMeasure d) (siteClockMeasure ↥Λ) :=
    identDistrib_restrict_box
      (h := fun ω' ↦ bdUnifHeightAt Λ (flatBoxProfile Finset.univ) t (latToUnif ω') x₀)
      (funext fun _ ↦ by
        rw [Function.comp_apply, bdTruncHeightAt_def, bdTruncState_def,
          extendSubProfile_of_mem _ _ x₀.2, restrict_flatInfProfile_eq, bdBoxHeightAt_def])
      (ae_goodSiteClocks.mono fun _ hω ↦ bdBoxHeightAt_eq_bdUnifHeightAt_latToUnif Λ _ t x₀ hω)
      ((measurable_bdUnifHeightAt Λ _ t x₀).comp measurable_latToUnif)
  exact (hid1.trans (identDistrib_bdBoxHeightAt_naBoxHeight Λ t x₀)).trans
    (identDistrib_naBox_lattice d L t).symm

/-- Finite-box delayed seed identity inherited on `LatticeSample d`. -/
theorem identDistrib_naTruncHeight_delayed (d L : ℕ) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ naTruncHeight d (seedInfProfile d) L t ω)
      (fun p (t : ℝ≥0) ↦ delayedHeight
        (fun s ω ↦ naBoxHeight (latticeBox d L)
          (nextArrivalSurface (subBoxAdj (latticeBox d L))
            (seedProfile ⟨0, zero_mem_latticeBox d L⟩))
          s (restrictSiteClock (latticeBox d L) ω)) t p)
      (latticeClockMeasure d) ((expMeasure 1).prod (latticeClockMeasure d)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Λ := latticeBox d L; let x₀ : ↥Λ := ⟨0, zero_mem_latticeBox d L⟩
  let _ : Nonempty ↥Λ := ⟨x₀⟩
  let η₀ := nextArrivalSurface (subBoxAdj Λ) (seedProfile (α := ℕ) x₀)
  have hmp := measurePreserving_restrictSiteClock (V := Fin d → ℤ) Λ
  have hid1 : IdentDistrib (fun ω (t : ℝ≥0) ↦ naTruncHeight d (seedInfProfile d) L t ω)
      (fun ω' t ↦ naBoxHeight Λ (seedProfile x₀) t ω')
      (latticeClockMeasure d) (siteClockMeasure ↥Λ) :=
    identDistrib_restrict_box (h := fun ω' t ↦ naUnifHeight Λ (seedProfile x₀) t (latToUnif ω'))
      (funext fun _ ↦ funext fun _ ↦ by
        rw [Function.comp_apply, naTruncHeight_def, restrict_seedInfProfile_eq])
      (ae_goodSiteClocks.mono fun _ hω ↦ funext fun _ ↦
        naBoxHeight_eq_naUnifHeight_latToUnif Λ _ _ hω)
      (measurable_pi_iff.mpr fun t ↦ (measurable_naUnifHeight Λ _ t).comp measurable_latToUnif)
  let Φu : ℝ × SiteClockSample ↥Λ → ℝ≥0 → ℕ := fun p t ↦
    if (t : ℝ) < p.1 then 0 else naUnifHeight Λ η₀ (t - Real.toNNReal p.1) (latToUnif p.2)
  have hΦu_meas : Measurable Φu := measurable_pi_iff.mpr fun _ ↦
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
      ((measurable_prod_naUnifHeight Λ η₀).comp ((measurable_const.sub
        measurable_fst.real_toNNReal).prodMk (measurable_latToUnif.comp measurable_snd)))
  have hae_del : (fun p t ↦ delayedHeight (naBoxHeight Λ η₀) t p) =ᵐ[(expMeasure 1).prod
      (siteClockMeasure ↥Λ)] Φu := by
    refine (ae_of_ae_map measurable_snd.aemeasurable (by
      rw [Measure.map_snd_prod, measure_univ, one_smul]; exact ae_goodSiteClocks)).mono ?_
    rintro ⟨e, ω'⟩ hω'; funext t; dsimp only [Φu]; rw [delayedHeight_def]
    split_ifs <;> [rfl; exact naBoxHeight_eq_naUnifHeight_latToUnif Λ η₀ _ hω']
  have hmp_prod : MeasurePreserving (Prod.map id (restrictSiteClock Λ))
      ((expMeasure 1).prod (latticeClockMeasure d))
      ((expMeasure 1).prod (siteClockMeasure ↥Λ)) :=
    (MeasurePreserving.id (expMeasure 1)).prod (by simpa [latticeClockMeasure_def] using hmp)
  have hae_del_d : (fun (p : ℝ × LatticeSample d) (t : ℝ≥0) ↦ delayedHeight
      (fun s ω ↦ naBoxHeight Λ η₀ s (restrictSiteClock Λ ω)) t p) =ᵐ[(expMeasure 1).prod
      (latticeClockMeasure d)] Φu ∘ Prod.map id (restrictSiteClock Λ) := by
    rw [show (fun (p : ℝ × LatticeSample d) (t : ℝ≥0) ↦ delayedHeight
        (fun s ω ↦ naBoxHeight Λ η₀ s (restrictSiteClock Λ ω)) t p) =
        (fun p t ↦ delayedHeight (naBoxHeight Λ η₀) t p) ∘ Prod.map id (restrictSiteClock Λ) from
      funext fun ⟨_, _⟩ ↦ funext fun _ ↦ by
        simp only [Function.comp_apply, Prod.map_apply, id_eq, delayedHeight_def]]
    exact hmp_prod.quasiMeasurePreserving.ae hae_del
  have hid2 : IdentDistrib
      (fun (p : ℝ × LatticeSample d) (t : ℝ≥0) ↦ delayedHeight
        (fun s ω ↦ naBoxHeight Λ η₀ s (restrictSiteClock Λ ω)) t p)
      (fun p t ↦ delayedHeight (naBoxHeight Λ η₀) t p)
      ((expMeasure 1).prod (latticeClockMeasure d)) ((expMeasure 1).prod (siteClockMeasure ↥Λ)) :=
    ⟨(hΦu_meas.comp hmp_prod.measurable).aemeasurable.congr hae_del_d.symm,
      hΦu_meas.aemeasurable.congr hae_del.symm, by
      rw [Measure.map_congr hae_del_d, Measure.map_congr hae_del,
        ← Measure.map_map hΦu_meas hmp_prod.measurable, hmp_prod.map_eq]⟩
  exact (hid1.trans (identDistrib_naBoxHeight_delayed Λ x₀)).trans hid2.symm

end TruncatedProcesses

/-! ### Monotonicity in the box radius `L` and time `t` -/

section BoxMonotonicity

private theorem eq_of_pairwise_lt_of_mem_iff_prod {β : Type*} {l₁ l₂ : List (ℝ × β)}
    (hp₁ : (l₁.map Prod.fst).Pairwise (· < ·)) (hp₂ : (l₂.map Prod.fst).Pairwise (· < ·))
    (hmem : ∀ r : ℝ × β, r ∈ l₁ ↔ r ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => rfl | cons b _ => exact absurd ((hmem b).mpr (.head _)) (by simp)
  | cons a as ih => cases l₂ with
    | nil => exact absurd ((hmem a).mp (.head _)) (by simp)
    | cons b bs =>
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp (.head _)) with rfl | ha
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr (.head _)) with rfl | hb
          · rfl
          · have h1 := (List.pairwise_cons.mp hp₂).1 a.1 (List.mem_map.mpr ⟨a, ha, rfl⟩)
            have h2 := (List.pairwise_cons.mp hp₁).1 b.1 (List.mem_map.mpr ⟨b, hb, rfl⟩)
            exact absurd (h1.trans h2) (lt_irrefl _)
      subst hab; congr 1
      refine ih (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2 fun r ↦ ?_
      by_cases hra : r = a
      · subst hra; exact iff_of_false
          (fun h ↦ ((List.pairwise_cons.mp hp₁).1 r.1 (List.mem_map.mpr ⟨r, h, rfl⟩)).false)
          (fun h ↦ ((List.pairwise_cons.mp hp₂).1 r.1 (List.mem_map.mpr ⟨r, h, rfl⟩)).false)
      · simpa [hra] using hmem r

/-- Under `GoodSiteClocks (Fin d → ℤ) ω` and `L₁ ≤ L₂`, the mapped clock rings of `Λ_{L₁}` equal
the filter of the mapped clock rings of `Λ_{L₂}` onto `Λ_{L₁}`. -/
theorem boxClockRings_restrict_latticeBox_eq {d L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (t : ℝ≥0) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    (boxClockRings t (restrictSiteClock (latticeBox d L₁) ω)).map (Prod.map id Subtype.val) =
      ((boxClockRings t (restrictSiteClock (latticeBox d L₂) ω)).map
        (Prod.map id Subtype.val)).filter (fun p ↦ decide (p.2 ∈ latticeBox d L₁)) := by
  let Λ₁ := latticeBox d L₁; let Λ₂ := latticeBox d L₂
  have hω₁ := goodSiteClocks_restrictSiteClock Λ₁ hω
  have hω₂ := goodSiteClocks_restrictSiteClock Λ₂ hω
  have hp₁ : (((boxClockRings t (restrictSiteClock Λ₁ ω)).map
      (Prod.map id Subtype.val)).map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_map]; simpa [Function.comp_def] using (validRingTimes_boxClockRings t hω₁).2
  have hp₂ : ((((boxClockRings t (restrictSiteClock Λ₂ ω)).map
      (Prod.map id Subtype.val)).filter
      (fun p ↦ decide (p.2 ∈ Λ₁))).map Prod.fst).Pairwise (· < ·) := by
    refine List.Pairwise.sublist (List.filter_sublist.map Prod.fst) ?_
    rw [List.map_map]; simpa [Function.comp_def] using (validRingTimes_boxClockRings t hω₂).2
  refine eq_of_pairwise_lt_of_mem_iff_prod hp₁ hp₂ fun ⟨τ, x⟩ ↦ ?_
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨τ', y⟩, hy_mem, h⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, hyx⟩ := h
    refine ⟨⟨⟨τ', ⟨x, hyx ▸ latticeBox_mono hL y.2⟩⟩,
      (mem_boxClockRings_iff t hω₂ τ' _).mpr ?_, rfl⟩, hyx ▸ y.2⟩
    simpa only [restrictSiteClock_apply, hyx] using
      (mem_boxClockRings_iff t hω₁ τ' y).mp hy_mem
  · rintro ⟨⟨⟨τ', y⟩, hy_mem, h⟩, hx₁⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, hyx⟩ := h
    refine ⟨⟨τ', ⟨x, hx₁⟩⟩, (mem_boxClockRings_iff t hω₁ τ' _).mpr ?_, rfl⟩
    simpa only [restrictSiteClock_apply, hyx] using
      (mem_boxClockRings_iff t hω₂ τ' y).mp hy_mem

/-- Under `GoodSiteClocks (Fin d → ℤ) ω` and `L₁ ≤ L₂`,
`(boxMarkList t (restrictSiteClock Λ_{L₁} ω)).map Subtype.val` equals
`(boxMarkList t (restrictSiteClock Λ_{L₂} ω)).map Subtype.val` filtered onto `Λ_{L₁}`. -/
theorem boxMarkList_restrict_latticeBox_eq {d L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (t : ℝ≥0) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    (boxMarkList t (restrictSiteClock (latticeBox d L₁) ω)).map Subtype.val =
      ((boxMarkList t (restrictSiteClock (latticeBox d L₂) ω)).map Subtype.val).filter
        (fun x ↦ decide (x ∈ latticeBox d L₁)) := by
  simpa only [boxMarkList_def, List.map_map, List.filter_map, Function.comp_def, Prod.map_snd]
    using congrArg (List.map Prod.snd) (boxClockRings_restrict_latticeBox_eq hL t hω)

/-- Under `GoodSiteClocks (Fin d → ℤ) ω` and `L₁ ≤ L₂`, the mapped mark list of `Λ_{L₁}` is a
sublist of the mapped mark list of `Λ_{L₂}`. -/
theorem boxMarkList_restrict_sublist {d L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (t : ℝ≥0) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    List.Sublist
      ((boxMarkList t (restrictSiteClock (latticeBox d L₁) ω)).map Subtype.val)
      ((boxMarkList t (restrictSiteClock (latticeBox d L₂) ω)).map Subtype.val) := by
  rw [boxMarkList_restrict_latticeBox_eq hL t hω]; exact List.filter_sublist

/-- `extendSubProfile Λ` intertwines `bdUpdate (subBoxAdj Λ)` and `bdUpdate (boxAdj Λ)`. -/
theorem extendSubProfile_bdUpdate {d : ℕ} {α : Type*} [Add α] [One α] [LinearOrder α]
    (Λ : Finset (Fin d → ℤ)) (x₀ : ↥Λ) (ξ : ↥Λ → WithBot α) :
    extendSubProfile Λ (bdUpdate (subBoxAdj Λ) x₀ ξ) =
      bdUpdate (boxAdj Λ) x₀.1 (extendSubProfile Λ ξ) := by
  ext z; by_cases hz : z ∈ Λ
  · rw [extendSubProfile_of_mem Λ _ hz]
    by_cases hzx : z = x₀.1
    · subst hzx
      rw [show (⟨x₀.1, hz⟩ : ↥Λ) = x₀ from Subtype.ext rfl, bdUpdate_self, bdUpdate_self,
        nextArrivalSurface_def, nextArrivalSurface_def, extendSubProfile_of_mem Λ ξ x₀.2]
      congr 1; refine le_antisymm (Finset.sup_le fun y hy ↦ ?_) (Finset.sup_le fun w hw ↦ ?_)
      · have hle : extendSubProfile Λ ξ y.1 ≤ (boxAdj Λ x₀.1).sup (extendSubProfile Λ ξ) :=
          Finset.le_sup (mem_boxAdj_iff.mpr ⟨x₀.2, y.2, mem_subBoxAdj_iff.mp hy⟩)
        rwa [extendSubProfile_of_mem Λ ξ y.2] at hle
      · have hw' := mem_of_mem_boxAdj hw
        have hle : ξ ⟨w, hw'⟩ ≤ (subBoxAdj Λ x₀).sup ξ :=
          Finset.le_sup (mem_subBoxAdj_iff.mpr (mem_boxAdj_iff.mp hw).2.2)
        rwa [extendSubProfile_of_mem Λ ξ hw']
    · rw [bdUpdate_of_ne (subBoxAdj Λ) (fun h ↦ hzx (congrArg Subtype.val h)),
        bdUpdate_of_ne (boxAdj Λ) hzx, extendSubProfile_of_mem Λ ξ hz]
  · rw [extendSubProfile_of_notMem Λ _ hz,
      bdUpdate_of_ne (boxAdj Λ) (by rintro rfl; exact hz x₀.2), extendSubProfile_of_notMem Λ ξ hz]

/-- `extendSubProfile Λ` intertwines `applyBDUpdates (subBoxAdj Λ)` and
`applyBDUpdates (boxAdj Λ)`. -/
theorem extendSubProfile_applyBDUpdates {d : ℕ} {α : Type*} [Add α] [One α] [LinearOrder α]
    (Λ : Finset (Fin d → ℤ)) (xs : List ↥Λ) (ξ₀ : ↥Λ → WithBot α) :
    extendSubProfile Λ (applyBDUpdates (subBoxAdj Λ) xs ξ₀) =
      applyBDUpdates (boxAdj Λ) (xs.map Subtype.val) (extendSubProfile Λ ξ₀) := by
  induction xs generalizing ξ₀ with
  | nil => simp [applyBDUpdates_nil]
  | cons x xs ih =>
    rw [List.map_cons, applyBDUpdates_cons, applyBDUpdates_cons, ih, extendSubProfile_bdUpdate]

/-- `applyUpdates` is monotone under taking a `List.Sublist` of clock updates when `0 ≤ 1`. -/
theorem applyUpdates_mono_sublist {V α : Type*} [DecidableEq V] [AddMonoid α] [One α]
    [LinearOrder α] [AddLeftMono α] [AddRightMono α] (h01 : (0 : α) ≤ 1)
    (adj : V → Finset V) {xs ys : List V} (hsub : List.Sublist xs ys)
    {η₁ η₂ : V → WithBot α} (hη : η₁ ≤ η₂) :
    applyUpdates adj xs η₁ ≤ applyUpdates adj ys η₂ := by
  induction hsub generalizing η₁ η₂ with
  | slnil => simpa only [applyUpdates_nil] using hη
  | cons a _ ih => rw [applyUpdates_cons]; exact ih (hη.trans (le_naUpdate h01 adj a η₂))
  | cons_cons a _ ih =>
    rw [applyUpdates_cons, applyUpdates_cons]; exact ih (naUpdate_mono adj a hη)

/-- `applyBDUpdates` is monotone under taking a `List.Sublist` of clock updates when `0 ≤ 1`. -/
theorem applyBDUpdates_mono_sublist {V α : Type*} [DecidableEq V] [AddMonoid α] [One α]
    [LinearOrder α] [AddLeftMono α] [AddRightMono α] (h01 : (0 : α) ≤ 1)
    (adj : V → Finset V) {xs ys : List V} (hsub : List.Sublist xs ys)
    {ξ₁ ξ₂ : V → WithBot α} (hξ : ξ₁ ≤ ξ₂) :
    applyBDUpdates adj xs ξ₁ ≤ applyBDUpdates adj ys ξ₂ := by
  induction hsub generalizing ξ₁ ξ₂ with
  | slnil => simpa only [applyBDUpdates_nil] using hξ
  | cons a _ ih => rw [applyBDUpdates_cons]; exact ih (hξ.trans (le_bdUpdate h01 adj a ξ₂))
  | cons_cons a _ ih =>
    rw [applyBDUpdates_cons, applyBDUpdates_cons]; exact ih (bdUpdate_mono adj a hξ)

private theorem extendSubProfile_restrict_mono {d : ℕ} {α : Type*} [Preorder α]
    {Λ₁ Λ₂ : Finset (Fin d → ℤ)} (hΛ : Λ₁ ⊆ Λ₂) (f : (Fin d → ℤ) → WithBot α) :
    extendSubProfile Λ₁ (fun x ↦ f x.1) ≤ extendSubProfile Λ₂ (fun x ↦ f x.1) := fun z ↦ by
  by_cases hz : z ∈ Λ₁
  · rw [extendSubProfile_of_mem Λ₁ _ hz, extendSubProfile_of_mem Λ₂ _ (hΛ hz)]
  · rw [extendSubProfile_of_notMem Λ₁ _ hz]; exact bot_le

/-- Monotonicity of `naTruncState` in the box radius `L₁ ≤ L₂` under `GoodSiteClocks`. -/
theorem naTruncState_mono_box {d : ℕ} (η₀ : (Fin d → ℤ) → WithBot ℕ) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (t : ℝ≥0) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    naTruncState d η₀ L₁ t ω ≤ naTruncState d η₀ L₂ t ω := by
  rw [naTruncState_def, naTruncState_def, naBoxState_def, naBoxState_def,
    extendSubProfile_applyUpdates, extendSubProfile_applyUpdates]
  exact (applyUpdates_mono_adj (boxAdj_subset_of_subset (latticeBox_mono hL)) _ le_rfl).trans
    (applyUpdates_mono_sublist (Nat.zero_le 1) (boxAdj (latticeBox d L₂))
      (boxMarkList_restrict_sublist hL t hω)
      (extendSubProfile_restrict_mono (latticeBox_mono (d := d) hL) η₀))

/-- Monotonicity of `bdTruncState` in the box radius `L₁ ≤ L₂` under `GoodSiteClocks`. -/
theorem bdTruncState_mono_box {d : ℕ} (ξ₀ : (Fin d → ℤ) → WithBot ℕ) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (t : ℝ≥0) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    bdTruncState d ξ₀ L₁ t ω ≤ bdTruncState d ξ₀ L₂ t ω := by
  rw [bdTruncState_def, bdTruncState_def, bdBoxState_def, bdBoxState_def,
    extendSubProfile_applyBDUpdates, extendSubProfile_applyBDUpdates]
  exact (applyBDUpdates_mono_adj (boxAdj_subset_of_subset (latticeBox_mono hL)) _ le_rfl).trans
    (applyBDUpdates_mono_sublist (Nat.zero_le 1) (boxAdj (latticeBox d L₂))
      (boxMarkList_restrict_sublist hL t hω)
      (extendSubProfile_restrict_mono (latticeBox_mono (d := d) hL) ξ₀))

private theorem boxHeightSup_extendSubProfile {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (f : ↥Λ → WithBot ℕ) :
    boxHeightSup Finset.univ f = boxHeightSup Λ (extendSubProfile Λ f) := by
  rw [boxHeightSup_def, boxHeightSup_def]; congr 1
  refine le_antisymm (Finset.sup_le fun x _ ↦ ?_) (Finset.sup_le fun z hz ↦ ?_)
  · simpa [extendSubProfile_of_mem Λ f x.2] using Finset.le_sup (f := extendSubProfile Λ f) x.2
  · rw [extendSubProfile_of_mem Λ f hz]; exact Finset.le_sup (Finset.mem_univ (⟨z, hz⟩ : ↥Λ))

/-- Monotonicity of `naTruncHeight` in the box radius `L₁ ≤ L₂` under `GoodSiteClocks`. -/
theorem naTruncHeight_mono_box {d : ℕ} (η₀ : (Fin d → ℤ) → WithBot ℕ) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (t : ℝ≥0) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    naTruncHeight d η₀ L₁ t ω ≤ naTruncHeight d η₀ L₂ t ω := by
  rw [naTruncHeight_def, naTruncHeight_def, naBoxHeight_def, naBoxHeight_def,
    boxHeightSup_extendSubProfile, boxHeightSup_extendSubProfile]
  exact boxHeightSup_mono (latticeBox_mono hL) (naTruncState_mono_box η₀ hL t hω)

/-- Monotonicity of `naTruncRadius` in the box radius `L₁ ≤ L₂` under `GoodSiteClocks`. -/
theorem naTruncRadius_mono_box {d : ℕ} (η₀ : (Fin d → ℤ) → WithBot ℕ) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (t : ℝ≥0) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    naTruncRadius d η₀ L₁ t ω ≤ naTruncRadius d η₀ L₂ t ω := by
  rw [naTruncRadius_def, naTruncRadius_def, naBoxRadius_def, naBoxRadius_def]
  exact supportRadius_mono (latticeBox_mono hL) (naTruncState_mono_box η₀ hL t hω)

/-- Monotonicity of `bdTruncHeightAt` in the box radius `L₁ ≤ L₂` under `GoodSiteClocks`. -/
theorem bdTruncHeightAt_mono_box {d : ℕ} (ξ₀ : (Fin d → ℤ) → WithBot ℕ) {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) (t : ℝ≥0) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω)
    (x : Fin d → ℤ) :
    bdTruncHeightAt d ξ₀ L₁ t ω x ≤ bdTruncHeightAt d ξ₀ L₂ t ω x := by
  rw [bdTruncHeightAt_def, bdTruncHeightAt_def]
  have h := bdTruncState_mono_box ξ₀ hL t hω x
  cases h1 : bdTruncState d ξ₀ L₁ t ω x <;> cases h2 : bdTruncState d ξ₀ L₂ t ω x <;> simp_all

/-- Monotonicity of `naTruncState` in time `t₁ ≤ t₂` under `GoodSiteClocks`. -/
theorem naTruncState_mono_time {d : ℕ} (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    naTruncState d η₀ L t₁ ω ≤ naTruncState d η₀ L t₂ ω :=
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  extendSubProfile_mono (latticeBox d L)
    (naBoxState_mono_time (latticeBox d L) _ ht (goodSiteClocks_restrictSiteClock _ hω))

/-- Monotonicity of `naTruncHeight` in time `t₁ ≤ t₂` under `GoodSiteClocks`. -/
theorem naTruncHeight_mono_time {d : ℕ} (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    naTruncHeight d η₀ L t₁ ω ≤ naTruncHeight d η₀ L t₂ ω :=
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  naBoxHeight_mono_time (latticeBox d L) _ ht (goodSiteClocks_restrictSiteClock _ hω)

/-- Monotonicity of `naTruncRadius` in time `t₁ ≤ t₂` under `GoodSiteClocks`. -/
theorem naTruncRadius_mono_time {d : ℕ} (η₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    naTruncRadius d η₀ L t₁ ω ≤ naTruncRadius d η₀ L t₂ ω :=
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  naBoxRadius_mono_time (latticeBox d L) _ ht (goodSiteClocks_restrictSiteClock _ hω)

end BoxMonotonicity

/-! ### Almost-sure stabilization and `ℤ^d` infinite-volume processes -/

section StabilizationAndInfiniteVolume

private noncomputable def limAtTopGen {α : Type*} (dflt : α) (f : ℕ → α) : α :=
  let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
  if h : ∃ L₀ : ℕ, ∀ L ≥ L₀, f L = f L₀ then f h.choose else dflt

private theorem limAtTopGen_eq_of_eventually_eq {α : Type*} {dflt : α} {f : ℕ → α} {L₀ : ℕ}
    (h : ∀ L ≥ L₀, f L = f L₀) : limAtTopGen dflt f = f L₀ := by
  have hex : ∃ L₁ : ℕ, ∀ L ≥ L₁, f L = f L₁ := ⟨L₀, h⟩
  dsimp only [limAtTopGen]; rw [dite_eq_left hex]
  exact (hex.choose_spec (max L₀ hex.choose) (le_max_right _ _)).symm.trans
    (h (max L₀ hex.choose) (le_max_left _ _))

private theorem measurableSet_limAtTopGen_eq {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    {dflt : α} {f : ℕ → Ω → α} (hf : ∀ L c', MeasurableSet {ω | f L ω = c'}) (c : α) :
    MeasurableSet {ω | limAtTopGen dflt (fun L ↦ f L ω) = c} := by
  let S (c' : α) : Set Ω := ⋃ L₀ : ℕ, ⋂ (L : ℕ) (_ : L₀ ≤ L), {ω | f L ω = c'}
  have hS : ∀ c', MeasurableSet (S c') :=
    fun c' ↦ .iUnion fun _ ↦ .iInter fun L ↦ .iInter fun _ ↦ hf L c'
  let E : Set Ω := ⋃ c' : α, S c'
  have hlim : ∀ {ω c'}, ω ∈ S c' → limAtTopGen dflt (fun L ↦ f L ω) = c' := fun {ω c'} hω ↦ by
    rcases Set.mem_iUnion.mp hω with ⟨L₀, hL₀⟩
    have hc' : ∀ L ≥ L₀, f L ω = c' := fun L hL ↦ by simpa using (Set.mem_iInter₂.mp hL₀ L hL)
    exact (limAtTopGen_eq_of_eventually_eq
      fun L hL ↦ (hc' L hL).trans (hc' L₀ le_rfl).symm).trans (hc' L₀ le_rfl)
  have hnot_eq : ∀ {ω}, ω ∉ E → limAtTopGen dflt (fun L ↦ f L ω) = dflt := fun {ω} hnE ↦ by
    have hnot : ¬ ∃ L₀ : ℕ, ∀ L ≥ L₀, f L ω = f L₀ ω := fun ⟨L₀, hL₀⟩ ↦
      hnE (Set.mem_iUnion.mpr ⟨f L₀ ω, Set.mem_iUnion.mpr ⟨L₀, Set.mem_iInter₂.mpr hL₀⟩⟩)
    dsimp only [limAtTopGen]; rw [dite_eq_right hnot]
  by_cases hc : c = dflt
  · subst hc
    rw [show {ω | limAtTopGen c (fun L ↦ f L ω) = c} = S c ∪ Eᶜ by
      ext ω; refine ⟨fun h ↦ ?_, fun h ↦ h.elim hlim hnot_eq⟩
      by_cases hEω : ω ∈ E
      · rcases Set.mem_iUnion.mp hEω with ⟨c', hc'⟩
        exact Or.inl (((hlim hc').symm.trans h) ▸ hc')
      · exact Or.inr hEω]
    exact (hS c).union (MeasurableSet.iUnion hS).compl
  · rw [show {ω | limAtTopGen dflt (fun L ↦ f L ω) = c} = S c by
      ext ω; refine ⟨fun h ↦ ?_, hlim⟩
      by_cases hEω : ω ∈ E
      · rcases Set.mem_iUnion.mp hEω with ⟨c', hc'⟩; exact ((hlim hc').symm.trans h) ▸ hc'
      · exact absurd ((hnot_eq hEω).symm.trans h).symm hc]
    exact hS c

/-- Eventual constant value of `f : ℕ → WithBot ℕ` (`⊥` if not eventually constant). -/
noncomputable def limAtTopNat (f : ℕ → WithBot ℕ) : WithBot ℕ := limAtTopGen (⊥ : WithBot ℕ) f

/-- Definitional expansion of `limAtTopNat`. -/
theorem limAtTopNat_def (f : ℕ → WithBot ℕ) :
    limAtTopNat f =
      let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
      if h : ∃ L₀ : ℕ, ∀ L ≥ L₀, f L = f L₀ then f h.choose else (⊥ : WithBot ℕ) := by rfl

/-- If `f : ℕ → WithBot ℕ` is constant from `L₀` onward, then `limAtTopNat f = f L₀`. -/
theorem limAtTopNat_eq_of_eventually_eq {f : ℕ → WithBot ℕ} {L₀ : ℕ}
    (h : ∀ L ≥ L₀, f L = f L₀) : limAtTopNat f = f L₀ := limAtTopGen_eq_of_eventually_eq h

/-- Eventual constant value of `g : ℕ → ℕ` (`0` if not eventually constant). -/
noncomputable def limAtTopNatNat (g : ℕ → ℕ) : ℕ := limAtTopGen 0 g

/-- Definitional expansion of `limAtTopNatNat`. -/
theorem limAtTopNatNat_def (g : ℕ → ℕ) :
    limAtTopNatNat g =
      let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
      if h : ∃ L₀ : ℕ, ∀ L ≥ L₀, g L = g L₀ then g h.choose else 0 := by rfl

/-- If `g : ℕ → ℕ` is constant from `L₀` onward, then `limAtTopNatNat g = g L₀`. -/
theorem limAtTopNatNat_eq_of_eventually_eq {g : ℕ → ℕ} {L₀ : ℕ}
    (h : ∀ L ≥ L₀, g L = g L₀) : limAtTopNatNat g = g L₀ := limAtTopGen_eq_of_eventually_eq h

/-- Level sets `{ω | limAtTopNat (fun L ↦ f L ω) = c}` are measurable when `{ω | f L ω = c'}`
are measurable. -/
theorem measurableSet_limAtTopNat_eq {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → WithBot ℕ} (hf : ∀ L c', MeasurableSet {ω | f L ω = c'}) (c : WithBot ℕ) :
    MeasurableSet {ω | limAtTopNat (fun L ↦ f L ω) = c} := measurableSet_limAtTopGen_eq hf c

/-- Strict measurability of `fun ω ↦ limAtTopNat (fun L ↦ f L ω)` for any measurable space on
`WithBot ℕ`. -/
theorem measurable_limAtTopNat {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → WithBot ℕ}
    (hf : ∀ L c', MeasurableSet {ω | f L ω = c'}) {m : MeasurableSpace (WithBot ℕ)} :
    @Measurable Ω (WithBot ℕ) _ m (fun ω ↦ limAtTopNat (fun L ↦ f L ω)) := fun A _ ↦ by
  rw [show (fun ω ↦ limAtTopNat (fun L ↦ f L ω)) ⁻¹' A =
      ⋃ c ∈ A, {ω | limAtTopNat (fun L ↦ f L ω) = c} by ext ω; simp]
  exact MeasurableSet.biUnion A.to_countable fun c _ ↦ measurableSet_limAtTopNat_eq hf c

/-- Strict measurability of `fun ω ↦ limAtTopNatNat (fun L ↦ g L ω)` when each `g L` is
measurable. -/
theorem measurable_limAtTopNatNat {Ω : Type*} [MeasurableSpace Ω] {g : ℕ → Ω → ℕ}
    (hg : ∀ L, Measurable (g L)) :
    Measurable (fun ω ↦ limAtTopNatNat (fun L ↦ g L ω)) := fun A _ ↦ by
  rw [show (fun ω ↦ limAtTopNatNat (fun L ↦ g L ω)) ⁻¹' A =
      ⋃ c ∈ A, {ω | limAtTopNatNat (fun L ↦ g L ω) = c} by ext ω; simp]
  exact MeasurableSet.biUnion A.to_countable fun c _ ↦
    measurableSet_limAtTopGen_eq (fun L c' ↦ (hg L) (measurableSet_singleton c')) c

/-- Infinite-volume autonomous next-arrival state `η(t, z)` on `ℤ^d` on `LatticeSample d`. -/
noncomputable def naInfState (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (ω : LatticeSample d) (z : Fin d → ℤ) : WithBot ℕ :=
  limAtTopNat (fun L ↦ naTruncState d η₀ L t ω z)

/-- Definitional expansion of `naInfState`. -/
theorem naInfState_def (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0) (ω : LatticeSample d) :
    naInfState d η₀ t ω = fun z ↦ limAtTopNat (fun L ↦ naTruncState d η₀ L t ω z) := by rfl

/-- Pointwise evaluation of `naInfState`. -/
@[simp] theorem naInfState_apply (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (ω : LatticeSample d) (z : Fin d → ℤ) :
    naInfState d η₀ t ω z = limAtTopNat (fun L ↦ naTruncState d η₀ L t ω z) := by rfl

/-- Infinite-volume ballistic deposition state `ξ(t, z)` on `ℤ^d` on `LatticeSample d`. -/
noncomputable def bdInfState (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (ω : LatticeSample d) (z : Fin d → ℤ) : WithBot ℕ :=
  limAtTopNat (fun L ↦ bdTruncState d ξ₀ L t ω z)

/-- Definitional expansion of `bdInfState`. -/
theorem bdInfState_def (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0) (ω : LatticeSample d) :
    bdInfState d ξ₀ t ω = fun z ↦ limAtTopNat (fun L ↦ bdTruncState d ξ₀ L t ω z) := by rfl

/-- Pointwise evaluation of `bdInfState`. -/
@[simp] theorem bdInfState_apply (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (ω : LatticeSample d) (z : Fin d → ℤ) :
    bdInfState d ξ₀ t ω z = limAtTopNat (fun L ↦ bdTruncState d ξ₀ L t ω z) := by rfl

/-- Infinite-volume maximum height `H_t^{\mathbb{Z}^d}` coupled on `LatticeSample d`. -/
noncomputable def naInfHeight (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (ω : LatticeSample d) : ℕ :=
  limAtTopNatNat (fun L ↦ naTruncHeight d η₀ L t ω)

/-- Definitional expansion of `naInfHeight`. -/
theorem naInfHeight_def (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0) (ω : LatticeSample d) :
    naInfHeight d η₀ t ω = limAtTopNatNat (fun L ↦ naTruncHeight d η₀ L t ω) := by rfl

/-- Infinite-volume `ℓ^1` support radius `R_t^{\mathbb{Z}^d}` coupled on `LatticeSample d`. -/
noncomputable def naInfRadius (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (ω : LatticeSample d) : ℕ :=
  limAtTopNatNat (fun L ↦ naTruncRadius d η₀ L t ω)

/-- Definitional expansion of `naInfRadius`. -/
theorem naInfRadius_def (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0) (ω : LatticeSample d) :
    naInfRadius d η₀ t ω = limAtTopNatNat (fun L ↦ naTruncRadius d η₀ L t ω) := by rfl

/-- Infinite-volume ballistic deposition height `f(t, x)` as a natural number (`0` at `⊥`). -/
noncomputable def bdInfHeightAt (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (ω : LatticeSample d) (x : Fin d → ℤ) : ℕ :=
  (bdInfState d ξ₀ t ω x).unbotD 0

/-- Definitional expansion of `bdInfHeightAt`. -/
theorem bdInfHeightAt_def (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (ω : LatticeSample d) (x : Fin d → ℤ) :
    bdInfHeightAt d ξ₀ t ω x = (bdInfState d ξ₀ t ω x).unbotD 0 := by rfl

private noncomputable def naInfUnifHeight (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (ω : LatticeSample d) : ℕ :=
  limAtTopNatNat fun L ↦ naUnifHeight (latticeBox d L) (fun x ↦ η₀ x.1) t (latToUnifBox d L ω)

private theorem measurable_naInfUnifHeight (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0) :
    Measurable (naInfUnifHeight d η₀ t) :=
  measurable_limAtTopNatNat fun L ↦
    (measurable_naUnifHeight (latticeBox d L) _ t).comp (measurable_latToUnifBox d L)

private theorem naInfUnifHeight_eq_of_good {d : ℕ} {η₀ : (Fin d → ℤ) → WithBot ℕ} {t : ℝ≥0}
    {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω) :
    naInfUnifHeight d η₀ t ω = naInfHeight d η₀ t ω := by
  simp only [naInfUnifHeight, naInfHeight_def]; congr 1; funext L
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  exact (naBoxHeight_eq_naUnifHeight_latToUnif (latticeBox d L) _ t
    (goodSiteClocks_restrictSiteClock _ hω)).symm

/-- AE-measurability of `naInfHeight d η₀ t` under `latticeClockMeasure d`. -/
theorem aemeasurable_naInfHeight (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0) :
    AEMeasurable (naInfHeight d η₀ t) (latticeClockMeasure d) :=
  (measurable_naInfUnifHeight d η₀ t).aemeasurable.congr (by
    rw [latticeClockMeasure_def]
    exact ae_goodSiteClocks.mono fun _ hω ↦ naInfUnifHeight_eq_of_good hω)

/-- AE-measurability of `naInfRadius d η₀ t` under `latticeClockMeasure d`. -/
theorem aemeasurable_naInfRadius (d : ℕ) (η₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0) :
    AEMeasurable (naInfRadius d η₀ t) (latticeClockMeasure d) := by
  refine (measurable_limAtTopNatNat fun L ↦ (measurable_naUnifRadius (latticeBox d L)
    (fun x ↦ η₀ x.1) t).comp (measurable_latToUnifBox d L)).aemeasurable.congr ?_
  rw [latticeClockMeasure_def]; refine ae_goodSiteClocks.mono fun ω hω ↦ ?_
  rw [naInfRadius_def]; dsimp only [Function.comp_apply]; congr 1; funext L
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  exact (naBoxRadius_eq_naUnifRadius_latToUnif (latticeBox d L) _ t
    (goodSiteClocks_restrictSiteClock _ hω)).symm

private noncomputable def bdTruncUnifState (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (L : ℕ)
    (t : ℝ≥0) (ω : LatticeSample d) (z : Fin d → ℤ) : WithBot ℕ :=
  extendSubProfile (latticeBox d L)
    (bdUnifState (latticeBox d L) (fun x ↦ ξ₀ x.1) t (latToUnifBox d L ω)) z

private theorem measurableSet_bdTruncUnifState_eq (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ)
    (L : ℕ) (t : ℝ≥0) (x : Fin d → ℤ) (c : WithBot ℕ) :
    MeasurableSet {ω | bdTruncUnifState d ξ₀ L t ω x = c} := by
  by_cases hx : x ∈ latticeBox d L
  · rw [show {ω | bdTruncUnifState d ξ₀ L t ω x = c} = (latToUnifBox d L) ⁻¹'
        {u | bdUnifState (latticeBox d L) (fun y ↦ ξ₀ y.1) t u ∈ {f | f ⟨x, hx⟩ = c}} by
      ext ω; simp [bdTruncUnifState, extendSubProfile_of_mem _ _ hx]]
    exact (measurableSet_bdUnifState _ _ t _).preimage (measurable_latToUnifBox d L)
  · rw [show {ω | bdTruncUnifState d ξ₀ L t ω x = c} = {ω | (⊥ : WithBot ℕ) = c} by
      ext ω; simp [bdTruncUnifState, extendSubProfile_of_notMem _ _ hx]]
    exact MeasurableSet.const _

/-- AE-measurability of `bdInfHeightAt d ξ₀ t · x` under `latticeClockMeasure d`. -/
theorem aemeasurable_bdInfHeightAt (d : ℕ) (ξ₀ : (Fin d → ℤ) → WithBot ℕ) (t : ℝ≥0)
    (x : Fin d → ℤ) :
    AEMeasurable (fun ω ↦ bdInfHeightAt d ξ₀ t ω x) (latticeClockMeasure d) := by
  let g (ω : LatticeSample d) : ℕ := (limAtTopNat fun L ↦ bdTruncUnifState d ξ₀ L t ω x).unbotD 0
  have hg : Measurable g := (show @Measurable (WithBot ℕ) ℕ ⊤ inferInstance (·.unbotD 0) from
    fun _ _ ↦ trivial).comp (measurable_limAtTopNat (m := ⊤)
      (fun L c ↦ measurableSet_bdTruncUnifState_eq d ξ₀ L t x c))
  refine hg.aemeasurable.congr ?_
  rw [latticeClockMeasure_def]; refine ae_goodSiteClocks.mono fun ω hω ↦ ?_
  simp only [g, bdInfHeightAt_def, bdInfState_apply]; congr 2; funext L
  let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
  have hm := unifMarkList_latToUnif_eq t (goodSiteClocks_restrictSiteClock (latticeBox d L) hω)
  dsimp only [bdTruncUnifState, latToUnifBox]
  rw [bdTruncState_apply, bdBoxState_def, ← hm, ← bdUnifState_def]

/-- Updating at a site `x` where `η x = ⊥` leaves `η` unchanged. -/
theorem naUpdate_eq_self_of_apply_eq_bot {V α : Type*} [DecidableEq V] [Add α] [One α]
    [LinearOrder α] (adj : V → Finset V) {x : V} {η : V → WithBot α} (hx : η x = ⊥) :
    naUpdate adj x η = η := by
  ext z; by_cases hzx : z = x
  · subst hzx; simp [hx]
  · by_cases hadj : z ∈ adj x
    · simp [naUpdate_def, hzx, hadj, hx]
    · exact naUpdate_of_notMem adj hzx hadj η

private theorem eq_bot_of_not_zero_le {a : WithBot ℕ} (h : ¬ (0 : WithBot ℕ) ≤ a) : a = ⊥ := by
  cases a with | bot => rfl | coe n => exact absurd (WithBot.coe_le_coe.mpr (Nat.zero_le n)) h

private theorem filter_cons_mem {α : Type*} [DecidableEq α] (S : Finset α) {a : α} (as : List α)
    (h : a ∈ S) :
    (a :: as).filter (fun x ↦ decide (x ∈ S)) = a :: as.filter (fun x ↦ decide (x ∈ S)) := by
  simp [h]

private theorem filter_cons_notMem {α : Type*} [DecidableEq α] (S : Finset α) {a : α} (as : List α)
    (h : a ∉ S) :
    (a :: as).filter (fun x ↦ decide (x ∈ S)) = as.filter (fun x ↦ decide (x ∈ S)) := by
  simp [h]

private theorem applyUpdates_filter_eq_of_support_subset {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) (hL : L₀ ≤ L)
    (xs : List (Fin d → ℤ)) (η : (Fin d → ℤ) → WithBot ℕ)
    (hsupp : ∀ z, (0 : WithBot ℕ) ≤ applyUpdates (boxAdj (latticeBox d L₀))
      (xs.filter (fun x ↦ decide (x ∈ latticeBox d L₀))) η z → z ∈ latticeBox d (L₀ - 1)) :
    applyUpdates (boxAdj (latticeBox d L)) xs η = applyUpdates (boxAdj (latticeBox d L₀))
      (xs.filter (fun x ↦ decide (x ∈ latticeBox d L₀))) η := by
  induction xs generalizing η with
  | nil => simp [applyUpdates_nil]
  | cons x xs ih =>
    by_cases hxL₀ : x ∈ latticeBox d L₀
    · rw [filter_cons_mem _ _ hxL₀, applyUpdates_cons, applyUpdates_cons]
      by_cases hxint : x ∈ latticeBox d (L₀ - 1)
      · have hadj : boxAdj (latticeBox d L) x = boxAdj (latticeBox d L₀) x := by
          rw [boxAdj_latticeBox_eq hxint hL₀,
            boxAdj_latticeBox_eq (latticeBox_mono (by omega) hxint) (by omega)]
        rw [show naUpdate (boxAdj (latticeBox d L)) x η =
            naUpdate (boxAdj (latticeBox d L₀)) x η by ext z; simp only [naUpdate_def, hadj]]
        exact ih _ fun z hz ↦ hsupp z (by
          rw [filter_cons_mem _ _ hxL₀, applyUpdates_cons]; exact hz)
      · have hbot : η x = ⊥ := eq_bot_of_not_zero_le fun h0 ↦ hxint (hsupp x (by
          rw [filter_cons_mem _ _ hxL₀, applyUpdates_cons]
          exact (le_applyUpdates (Nat.zero_le 1) _ _ _ x).trans'
            (h0.trans (le_naUpdate (Nat.zero_le 1) _ _ _ x))))
        rw [naUpdate_eq_self_of_apply_eq_bot _ hbot, naUpdate_eq_self_of_apply_eq_bot _ hbot]
        exact ih η fun z hz ↦ hsupp z (by
          rw [filter_cons_mem _ _ hxL₀, applyUpdates_cons,
            naUpdate_eq_self_of_apply_eq_bot _ hbot]; exact hz)
    · rw [filter_cons_notMem _ _ hxL₀, applyUpdates_cons]
      have hbot : η x = ⊥ := eq_bot_of_not_zero_le fun h0 ↦
        hxL₀ (latticeBox_mono (Nat.sub_le L₀ 1) (hsupp x (by
          rw [filter_cons_notMem _ _ hxL₀]
          exact (le_applyUpdates (Nat.zero_le 1) _ _ η x).trans' h0)))
      rw [naUpdate_eq_self_of_apply_eq_bot _ hbot]
      exact ih η fun z hz ↦ hsupp z (by
        rw [filter_cons_notMem _ _ hxL₀]; exact hz)

private theorem extendSubProfile_restrict_eq_self {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    {η₀ : (Fin d → ℤ) → WithBot ℕ} (hinit : ∀ z, (0 : WithBot ℕ) ≤ η₀ z → z ∈ Λ) :
    extendSubProfile Λ (fun x ↦ η₀ x.1) = η₀ := by
  ext z; by_cases hz : z ∈ Λ
  · rw [extendSubProfile_of_mem Λ _ hz]
  · rw [extendSubProfile_of_notMem Λ _ hz]
    exact (eq_bot_of_not_zero_le fun h0 ↦ hz (hinit z h0)).symm

/-- Localization stabilization: if `η₀` is supported in `Λ_{L₀}` (`1 ≤ L₀`) and
`naTruncRadius d η₀ L₀ t ω < L₀`, then `naTruncState d η₀ L s ω = naTruncState d η₀ L₀ s ω`
for all `L ≥ L₀` and `s ≤ t`. -/
theorem naTruncState_stabilizes_of_radius_lt {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) (hL : L₀ ≤ L)
    {η₀ : (Fin d → ℤ) → WithBot ℕ} (hinit : ∀ z, (0 : WithBot ℕ) ≤ η₀ z → z ∈ latticeBox d L₀)
    {s t : ℝ≥0} (hs : s ≤ t) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω)
    (hrad : naTruncRadius d η₀ L₀ t ω < L₀) :
    naTruncState d η₀ L s ω = naTruncState d η₀ L₀ s ω := by
  have hinitL : ∀ z, (0 : WithBot ℕ) ≤ η₀ z → z ∈ latticeBox d L :=
    fun z hz ↦ latticeBox_mono hL (hinit z hz)
  rw [naTruncState_def, naTruncState_def, naBoxState_def, naBoxState_def,
    extendSubProfile_applyUpdates, extendSubProfile_applyUpdates,
    extendSubProfile_restrict_eq_self hinit, extendSubProfile_restrict_eq_self hinitL,
    boxMarkList_restrict_latticeBox_eq hL s hω]
  refine applyUpdates_filter_eq_of_support_subset hL₀ hL _ η₀ fun z hz ↦ ?_
  have hz' : (0 : WithBot ℕ) ≤ naTruncState d η₀ L₀ s ω z := by
    rw [naTruncState_def, naBoxState_def, extendSubProfile_applyUpdates,
      extendSubProfile_restrict_eq_self hinit, boxMarkList_restrict_latticeBox_eq hL s hω]
    exact hz
  have hzt := hz'.trans (naTruncState_mono_time η₀ L₀ hs hω z)
  have hzmem : z ∈ latticeBox d L₀ := by
    by_contra hnot; rw [naTruncState_apply, extendSubProfile_of_notMem _ _ hnot] at hzt
    exact absurd hzt (by simp)
  rw [naTruncRadius_def, naBoxRadius_def, supportRadius_def, ← naTruncState_def] at hrad
  exact mem_latticeBox_sub_one_of_intL1Norm_lt ((Finset.le_sup (f := intL1Norm)
    (mem_supportFinset_iff.mpr ⟨hzmem, hzt⟩)).trans_lt hrad)

/-- Localization stabilization for `naTruncHeight`. -/
theorem naTruncHeight_stabilizes_of_radius_lt {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) (hL : L₀ ≤ L)
    {η₀ : (Fin d → ℤ) → WithBot ℕ} (hinit : ∀ z, (0 : WithBot ℕ) ≤ η₀ z → z ∈ latticeBox d L₀)
    {s t : ℝ≥0} (hs : s ≤ t) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω)
    (hrad : naTruncRadius d η₀ L₀ t ω < L₀) :
    naTruncHeight d η₀ L s ω = naTruncHeight d η₀ L₀ s ω := by
  have hst := naTruncState_stabilizes_of_radius_lt hL₀ hL hinit hs hω hrad
  rw [naTruncHeight_def, naTruncHeight_def, naBoxHeight_def, naBoxHeight_def,
    boxHeightSup_extendSubProfile, boxHeightSup_extendSubProfile, ← naTruncState_def,
    ← naTruncState_def, hst, boxHeightSup_def, boxHeightSup_def]
  congr 1; exact le_antisymm (Finset.sup_le fun z _ ↦ by
      by_cases hz₀ : z ∈ latticeBox d L₀
      · exact Finset.le_sup hz₀
      · rw [naTruncState_apply, extendSubProfile_of_notMem _ _ hz₀]; exact bot_le)
    (Finset.sup_le fun z hz ↦ Finset.le_sup (latticeBox_mono hL hz))

/-- Localization stabilization for `naTruncRadius`. -/
theorem naTruncRadius_stabilizes_of_radius_lt {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) (hL : L₀ ≤ L)
    {η₀ : (Fin d → ℤ) → WithBot ℕ} (hinit : ∀ z, (0 : WithBot ℕ) ≤ η₀ z → z ∈ latticeBox d L₀)
    {s t : ℝ≥0} (hs : s ≤ t) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω)
    (hrad : naTruncRadius d η₀ L₀ t ω < L₀) :
    naTruncRadius d η₀ L s ω = naTruncRadius d η₀ L₀ s ω := by
  have hst := naTruncState_stabilizes_of_radius_lt hL₀ hL hinit hs hω hrad
  rw [naTruncRadius_def, naTruncRadius_def, naBoxRadius_def, naBoxRadius_def,
    ← naTruncState_def, ← naTruncState_def, hst, supportRadius_def, supportRadius_def]
  congr 1; ext z; simp only [mem_supportFinset_iff]
  exact ⟨fun ⟨_, hz0⟩ ↦ ⟨by_contra fun hn ↦ by
      rw [naTruncState_apply, extendSubProfile_of_notMem _ _ hn] at hz0; simp at hz0, hz0⟩,
    fun ⟨hz, hz0⟩ ↦ ⟨latticeBox_mono hL hz, hz0⟩⟩

private theorem seedInfProfile_support_subset {d L : ℕ} :
    ∀ z, (0 : WithBot ℕ) ≤ seedInfProfile d z → z ∈ latticeBox d L := fun z hz ↦ by
  by_cases hz0 : z = 0 <;> [exact hz0 ▸ zero_mem_latticeBox d L; simp [hz0] at hz]

/-- Seed stabilization for `naTruncState` when
`naTruncRadius d (seedInfProfile d) L₀ t ω < L₀`. -/
theorem naTruncState_seed_stabilizes {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) (hL : L₀ ≤ L)
    {s t : ℝ≥0} (hs : s ≤ t) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω)
    (hrad : naTruncRadius d (seedInfProfile d) L₀ t ω < L₀) :
    naTruncState d (seedInfProfile d) L s ω = naTruncState d (seedInfProfile d) L₀ s ω :=
  naTruncState_stabilizes_of_radius_lt hL₀ hL seedInfProfile_support_subset hs hω hrad

/-- Seed stabilization for `naTruncHeight` when
`naTruncRadius d (seedInfProfile d) L₀ t ω < L₀`. -/
theorem naTruncHeight_seed_stabilizes {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) (hL : L₀ ≤ L)
    {s t : ℝ≥0} (hs : s ≤ t) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω)
    (hrad : naTruncRadius d (seedInfProfile d) L₀ t ω < L₀) :
    naTruncHeight d (seedInfProfile d) L s ω = naTruncHeight d (seedInfProfile d) L₀ s ω :=
  naTruncHeight_stabilizes_of_radius_lt hL₀ hL seedInfProfile_support_subset hs hω hrad

/-- Seed stabilization for `naTruncRadius` when
`naTruncRadius d (seedInfProfile d) L₀ t ω < L₀`. -/
theorem naTruncRadius_seed_stabilizes {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) (hL : L₀ ≤ L)
    {s t : ℝ≥0} (hs : s ≤ t) {ω : LatticeSample d} (hω : GoodSiteClocks (Fin d → ℤ) ω)
    (hrad : naTruncRadius d (seedInfProfile d) L₀ t ω < L₀) :
    naTruncRadius d (seedInfProfile d) L s ω = naTruncRadius d (seedInfProfile d) L₀ s ω :=
  naTruncRadius_stabilizes_of_radius_lt hL₀ hL seedInfProfile_support_subset hs hω hrad

private def HitChain.take {V : Type*} [DecidableEq V] {adj : V → Finset V} {u : V}
    {xs : List V} {m k : ℕ} (hk : k ≤ m) (hc : HitChain adj u xs m) : HitChain adj u xs k where
  indices i := hc.indices (Fin.castLE hk i); sites i := hc.sites (Fin.castLE hk i)
  strictMono _ _ hij := hc.strictMono hij; get_eq i := hc.get_eq (Fin.castLE hk i)
  head_eq hk0 := hc.head_eq (lt_of_lt_of_le hk0 hk)
  step_mem i hi := hc.step_mem i (lt_of_lt_of_le hi hk)

private def HitChain.append_right {V : Type*} [DecidableEq V] {adj : V → Finset V} {u : V}
    {xs ys : List V} {m : ℕ} (hc : HitChain adj u xs m) : HitChain adj u (xs ++ ys) m where
  indices i := ⟨(hc.indices i).1, lt_of_lt_of_le (hc.indices i).2 (by simp)⟩; sites := hc.sites
  strictMono _ _ hij := hc.strictMono hij
  get_eq i := by
    rw [List.get_eq_getElem, List.getElem_append_left (hc.indices i).2]; exact hc.get_eq i
  head_eq := hc.head_eq; step_mem := hc.step_mem

private def HitChain.appendLast {V : Type*} [DecidableEq V] {adj : V → Finset V} {w x : V}
    {xs : List V} {m : ℕ} (hm : 1 ≤ m) (hc : HitChain adj w xs m)
    (hstep : x ∈ insert (hc.sites ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
      (adj (hc.sites ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))) :
    HitChain adj w (xs ++ [x]) (m + 1) where
  indices := Fin.lastCases ⟨xs.length, by simp⟩
    fun i ↦ ⟨(hc.indices i).1, lt_of_lt_of_le (hc.indices i).2 (by simp)⟩
  sites := Fin.lastCases x hc.sites
  strictMono i j hij := by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.lt_def] at hij ⊢
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (not_lt.mpr (Fin.le_last _))
    · exact (hc.indices _).2
    · exact hc.strictMono (Fin.lt_def.mpr hij)
  get_eq i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      simpa only [Fin.lastCases_castSucc, List.get_eq_getElem,
        List.getElem_append_left (hc.indices i).2] using hc.get_eq i
  head_eq _ := by
    change Fin.lastCases x hc.sites (Fin.castSucc ⟨0, hm⟩) = w
    rw [Fin.lastCases_castSucc]; exact hc.head_eq hm
  step_mem i hi := by
    by_cases him : i + 1 < m
    · have h1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨i, Nat.lt_of_succ_lt him⟩ := rfl
      have h2 : (⟨i + 1, hi⟩ : Fin (m + 1)) = Fin.castSucc ⟨i + 1, him⟩ := rfl
      change Fin.lastCases x hc.sites ⟨i + 1, hi⟩ ∈
        insert (Fin.lastCases x hc.sites ⟨i, Nat.lt_of_succ_lt hi⟩)
          (adj (Fin.lastCases x hc.sites ⟨i, Nat.lt_of_succ_lt hi⟩))
      rw [h1, h2, Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact hc.step_mem i him
    · obtain rfl : i = m - 1 := by omega
      have h1 : (⟨m - 1, Nat.lt_of_succ_lt hi⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := rfl
      have h2 : (⟨m - 1 + 1, hi⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
      change Fin.lastCases x hc.sites ⟨m - 1 + 1, hi⟩ ∈
        insert (Fin.lastCases x hc.sites ⟨m - 1, Nat.lt_of_succ_lt hi⟩)
          (adj (Fin.lastCases x hc.sites ⟨m - 1, Nat.lt_of_succ_lt hi⟩))
      rw [h1, h2, Fin.lastCases_castSucc, Fin.lastCases_last]; exact hstep

private theorem exists_reverse_hitChain_of_updatePath {V : Type*} [DecidableEq V]
    {adj : V → Finset V} (hsymm : ∀ x y, y ∈ adj x ↔ x ∈ adj y)
    (distFun : V → V → ℕ) (htri : ∀ x y z, distFun x z ≤ distFun x y + distFun y z)
    (hadj : ∀ x y, y ∈ adj x → distFun x y ≤ 1) :
    ∀ {u : V} {xs : List V} {v : V} (_p : UpdatePath adj u xs v),
      u = v ∨ ∃ (m : ℕ) (hm : 1 ≤ m), distFun u v ≤ m ∧
        ∃ w ∈ insert v (adj v), ∃ hc : HitChain adj w xs.reverse m,
          hc.sites ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = u
  | _, _, _, .nil => Or.inl rfl
  | _, _ :: _, _, .idle _ r =>
    (exists_reverse_hitChain_of_updatePath hsymm distFun htri hadj r).imp_right
      fun ⟨m, hm, hd, w, hw, hc, hl⟩ ↦ by
        rw [List.reverse_cons]; exact ⟨m, hm, hd, w, hw, hc.append_right, hl⟩
  | _, _ :: _, _, .pass r =>
    (exists_reverse_hitChain_of_updatePath hsymm distFun htri hadj r).imp_right
      fun ⟨m, hm, hd, w, hw, hc, hl⟩ ↦ by
        rw [List.reverse_cons]; exact ⟨m, hm, hd, w, hw, hc.append_right, hl⟩
  | x, _ :: xs', v, .jump (y := y) hy rest => by
    rw [List.reverse_cons]
    rcases exists_reverse_hitChain_of_updatePath hsymm distFun htri hadj rest with
      rfl | ⟨m, hm, hd, w, hw, hc, hlast⟩
    · exact Or.inr ⟨1, le_rfl, hadj x y hy, x, Finset.mem_insert_of_mem ((hsymm x y).mp hy),
        ⟨fun _ ↦ ⟨xs'.reverse.length, by simp⟩, fun _ ↦ x, fun _ _ hij ↦ absurd hij (by omega),
          fun _ ↦ by simp, fun _ ↦ rfl, fun _ hi ↦ absurd hi (by omega)⟩, rfl⟩
    · refine Or.inr ⟨m + 1, by omega, (htri x y v).trans (by have := hadj x y hy; omega), w, hw,
        hc.appendLast hm (by rw [hlast]; exact Finset.mem_insert_of_mem ((hsymm x y).mp hy)), ?_⟩
      dsimp only [HitChain.appendLast]
      rw [show (⟨m + 1 - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (m + 1)) =
          Fin.last m by ext; simp]
      exact Fin.lastCases_last

private def UpdatePath.allSitesIn {V : Type*} {adj : V → Finset V} (S : Finset V) :
    {u : V} → {xs : List V} → {v : V} → UpdatePath adj u xs v → Prop
  | u, _, _, .nil => u ∈ S | x, _, _, .pass r => x ∈ S ∧ r.allSitesIn S
  | _, _, _, .idle _ r => r.allSitesIn S | x, _, _, .jump _ r => x ∈ S ∧ r.allSitesIn S

private theorem updatePath_allSitesIn_start {V : Type*} {adj : V → Finset V} {S : Finset V} :
    ∀ {u : V} {xs : List V} {v : V} (p : UpdatePath adj u xs v), p.allSitesIn S → u ∈ S
  | _, _, _, .nil, h => h | _, _, _, .pass _, h => h.1
  | _, _, _, .idle _ r, h => updatePath_allSitesIn_start r h | _, _, _, .jump _ _, h => h.1

private theorem updatePath_allSitesIn_end {V : Type*} {adj : V → Finset V} {S : Finset V} :
    ∀ {u : V} {xs : List V} {v : V} (p : UpdatePath adj u xs v), p.allSitesIn S → v ∈ S
  | _, _, _, .nil, h => h | _, _, _, .pass r, h => updatePath_allSitesIn_end r h.2
  | _, _, _, .idle _ r, h => updatePath_allSitesIn_end r h
  | _, _, _, .jump _ r, h => updatePath_allSitesIn_end r h.2

private theorem restrict_updatePath_of_allSitesIn {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) :
    ∀ {u : Fin d → ℤ} {xs : List (Fin d → ℤ)} {v : Fin d → ℤ}
      (p : UpdatePath (boxAdj (latticeBox d L)) u xs v), p.allSitesIn (latticeBox d (L₀ - 1)) →
      ∃ p' : UpdatePath (boxAdj (latticeBox d L₀)) u
          (xs.filter (fun x ↦ decide (x ∈ latticeBox d L₀))) v, p'.weight = p.weight
  | _, _, _, .nil, _ => ⟨.nil, by simp⟩
  | x, _, _, .pass r, h => by
    obtain ⟨r', hw⟩ := restrict_updatePath_of_allSitesIn hL₀ r h.2
    rw [filter_cons_mem _ _ (latticeBox_mono (Nat.sub_le L₀ 1) h.1)]
    exact ⟨.pass r', by simp [hw]⟩
  | _, x :: _, _, .idle hux r, h => by
    obtain ⟨r', hw⟩ := restrict_updatePath_of_allSitesIn hL₀ r h
    by_cases hx : x ∈ latticeBox d L₀
    · rw [filter_cons_mem _ _ hx]; exact ⟨.idle hux r', by simp [hw]⟩
    · rw [filter_cons_notMem _ _ hx]; exact ⟨r', by simp [hw]⟩
  | x, _, _, .jump hy r, h => by
    obtain ⟨r', hw⟩ := restrict_updatePath_of_allSitesIn hL₀ r h.2
    have hx := latticeBox_mono (Nat.sub_le L₀ 1) h.1
    rw [filter_cons_mem _ _ hx]
    exact ⟨.jump (mem_boxAdj_iff.mpr ⟨hx, latticeBox_mono (Nat.sub_le L₀ 1)
      (updatePath_allSitesIn_start r h.2), adj_of_mem_boxAdj hy⟩) r', by simp [hw]⟩

private def HitChain.cons_filter_reverse {α : Type*} [DecidableEq α] (S : Finset α)
    {adj : α → Finset α} {w : α} {k : ℕ} (x : α) {xs : List α}
    (hc : HitChain adj w ((xs.filter (fun y ↦ decide (y ∈ S))).reverse) k) :
    HitChain adj w (((x :: xs).filter (fun y ↦ decide (y ∈ S))).reverse) k := by
  by_cases hx : x ∈ S
  · rw [filter_cons_mem _ _ hx, List.reverse_cons]; exact hc.append_right
  · rw [filter_cons_notMem _ _ hx]; exact hc

private theorem extract_hitChain_of_not_allSitesIn_end {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) :
    ∀ {u : Fin d → ℤ} {xs : List (Fin d → ℤ)} {v : Fin d → ℤ}
      (p : UpdatePath (boxAdj (latticeBox d L)) u xs v),
      v ∈ latticeBox d (L₀ - 1) → ¬ p.allSitesIn (latticeBox d (L₀ - 1)) →
      ∀ {k : ℕ}, 1 ≤ k → (∀ x ∉ latticeBox d (L₀ - 1), k ≤ intL1Dist x v) →
      ∃ w ∈ insert v (intLatticeNeighbors v), Nonempty (HitChain (boxAdj (latticeBox d L₀)) w
        ((xs.filter (fun x ↦ decide (x ∈ latticeBox d L₀))).reverse) k)
  | _, _, _, .nil, hv, hnot, _, _, _ => absurd hv hnot
  | _, x :: _, v, .idle _ r, hv, hnot, _, hk1, hdist =>
    let ⟨w, hw, ⟨hc⟩⟩ := extract_hitChain_of_not_allSitesIn_end hL₀ r hv hnot hk1 hdist
    ⟨w, hw, ⟨hc.cons_filter_reverse (latticeBox d L₀) x⟩⟩
  | _, x :: _, v, .pass r, hv, hnot, _, hk1, hdist =>
    let ⟨w, hw, ⟨hc⟩⟩ := extract_hitChain_of_not_allSitesIn_end hL₀ r hv
      (fun hr ↦ hnot ⟨updatePath_allSitesIn_start r hr, hr⟩) hk1 hdist
    ⟨w, hw, ⟨hc.cons_filter_reverse (latticeBox d L₀) x⟩⟩
  | x, _ :: xs, v, .jump hy rest, hv, hnot, _, hk1, hdist => by
    by_cases hr : rest.allSitesIn (latticeBox d (L₀ - 1))
    · have hxnot : x ∉ latticeBox d (L₀ - 1) := fun hx ↦ hnot ⟨hx, hr⟩
      have hy_int := updatePath_allSitesIn_start rest hr
      have hx_box := intLatticeNeighbors_subset_latticeBox hy_int hL₀
        (mem_intLatticeNeighbors.mpr (adj_of_mem_boxAdj hy).symm)
      obtain ⟨rest', _⟩ := restrict_updatePath_of_allSitesIn hL₀ rest hr
      have hp' : UpdatePath (boxAdj (latticeBox d L₀)) x
          ((x :: xs).filter (fun z ↦ decide (z ∈ latticeBox d L₀))) v := by
        rw [filter_cons_mem _ _ hx_box]
        exact .jump (mem_boxAdj_iff.mpr
          ⟨hx_box, latticeBox_mono (Nat.sub_le L₀ 1) hy_int, adj_of_mem_boxAdj hy⟩) rest'
      rcases exists_reverse_hitChain_of_updatePath (fun _ _ ↦ boxAdj_symm (latticeBox d L₀))
          intL1Dist intL1Dist_triangle (fun a b hab ↦
            (intLatticeGraph_adj_iff_intL1Dist_eq_one.mp (adj_of_mem_boxAdj hab)).le) hp' with
        rfl | ⟨_, _, hd, w, hw, hc, _⟩
      · exact absurd hv hxnot
      · refine ⟨w, ?_, ⟨hc.take ((hdist x hxnot).trans hd)⟩⟩
        rcases Finset.mem_insert.mp hw with rfl | hwa
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (mem_intLatticeNeighbors.mpr (adj_of_mem_boxAdj hwa))
    · obtain ⟨w, hw, ⟨hc⟩⟩ := extract_hitChain_of_not_allSitesIn_end hL₀ rest hv hr hk1 hdist
      exact ⟨w, hw, ⟨hc.cons_filter_reverse (latticeBox d L₀) x⟩⟩

private theorem extract_prefix_updatePath_of_not_allSitesIn {d L₀ L : ℕ} (hL₀ : 1 ≤ L₀) :
    ∀ {s : Fin d → ℤ} {ys : List (Fin d → ℤ)} {u : Fin d → ℤ}
      (q : UpdatePath (boxAdj (latticeBox d L)) s ys u),
      s ∈ latticeBox d (L₀ - 1) → ¬ q.allSitesIn (latticeBox d (L₀ - 1)) →
      ∃ (x : Fin d → ℤ) (pre : List (Fin d → ℤ)), x ∉ latticeBox d (L₀ - 1) ∧
        List.IsPrefix pre (ys.filter (fun a ↦ decide (a ∈ latticeBox d L₀))) ∧
        Nonempty (UpdatePath (boxAdj (latticeBox d L₀)) s pre x)
  | _, _, _, .nil, hs, hnot => absurd hs hnot
  | s, a :: _, _, .idle hsa r, hs, hnot => by
    obtain ⟨x, pre, hx, ⟨suf, hsuf⟩, ⟨q'⟩⟩ :=
      extract_prefix_updatePath_of_not_allSitesIn hL₀ r hs hnot
    by_cases ha : a ∈ latticeBox d L₀
    · rw [filter_cons_mem _ _ ha]
      exact ⟨x, a :: pre, hx, ⟨suf, by simp [hsuf]⟩, ⟨.idle hsa q'⟩⟩
    · rw [filter_cons_notMem _ _ ha]; exact ⟨x, pre, hx, ⟨suf, hsuf⟩, ⟨q'⟩⟩
  | s, _ :: _, _, .pass r, hs, hnot => by
    obtain ⟨x, pre, hx, ⟨suf, hsuf⟩, ⟨q'⟩⟩ :=
      extract_prefix_updatePath_of_not_allSitesIn hL₀ r hs (fun hr ↦ hnot ⟨hs, hr⟩)
    rw [filter_cons_mem _ _ (latticeBox_mono (Nat.sub_le L₀ 1) hs)]
    exact ⟨x, s :: pre, hx, ⟨suf, by simp [hsuf]⟩, ⟨.pass q'⟩⟩
  | s, _ :: _, _, .jump (y := y) hy r, hs, hnot => by
    have hs_box := latticeBox_mono (Nat.sub_le L₀ 1) hs
    rw [filter_cons_mem _ _ hs_box]
    by_cases hy_int : y ∈ latticeBox d (L₀ - 1)
    · obtain ⟨x, pre, hx, ⟨suf, hsuf⟩, ⟨q'⟩⟩ :=
        extract_prefix_updatePath_of_not_allSitesIn hL₀ r hy_int (fun hr ↦ hnot ⟨hs, hr⟩)
      exact ⟨x, s :: pre, hx, ⟨suf, by simp [hsuf]⟩, ⟨.jump (mem_boxAdj_iff.mpr
        ⟨hs_box, latticeBox_mono (Nat.sub_le L₀ 1) hy_int, adj_of_mem_boxAdj hy⟩) q'⟩⟩
    · have hy_box := intLatticeNeighbors_subset_latticeBox hs hL₀
        (mem_intLatticeNeighbors.mpr (adj_of_mem_boxAdj hy))
      exact ⟨y, [s], hy_int, ⟨_, rfl⟩,
        ⟨.jump (mem_boxAdj_iff.mpr ⟨hs_box, hy_box, adj_of_mem_boxAdj hy⟩) .nil⟩⟩

private theorem extendSubProfile_eq_finset_sup {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (f : (Fin d → ℤ) → WithBot ℕ) :
    extendSubProfile Λ (fun x ↦ f x.1) = Λ.sup fun u ↦ (fun w ↦ seedProfile u w + f u) := by
  ext w; rw [Finset.sup_apply]
  by_cases hw : w ∈ Λ
  · rw [extendSubProfile_of_mem Λ _ hw]
    refine le_antisymm ((show f w = seedProfile (α := ℕ) w w + f w by cases f w <;> simp).trans_le
      (Finset.le_sup (f := fun u ↦ seedProfile u w + f u) hw)) ?_
    exact Finset.sup_le fun u _ ↦ by by_cases huw : w = u <;> [(subst huw; simp); simp [huw]]
  · rw [extendSubProfile_of_notMem Λ _ hw, eq_comm, ← le_bot_iff]
    exact Finset.sup_le fun u hu ↦ by simp [show w ≠ u from fun h ↦ hw (h ▸ hu)]

private theorem hitChain_boxAdj_to_subBoxAdj {d : ℕ} (Λ : Finset (Fin d → ℤ))
    {w : Fin d → ℤ} (hw : w ∈ Λ) {xs : List ↥Λ} {k : ℕ}
    (hc : HitChain (boxAdj Λ) w (xs.map Subtype.val) k) :
    Nonempty (HitChain (subBoxAdj Λ) ⟨w, hw⟩ xs k) := by
  refine ⟨⟨fun i ↦ ⟨(hc.indices i).1, by simpa using (hc.indices i).2⟩,
    fun i ↦ xs[(hc.indices i).1]'(by simpa using (hc.indices i).2),
    fun _ _ hij ↦ hc.strictMono hij, fun _ ↦ List.get_eq_getElem, fun hk0 ↦ Subtype.ext ?_,
    fun i hi ↦ ?_⟩⟩
  · have hg := hc.get_eq ⟨0, hk0⟩
    rw [List.get_eq_getElem, List.getElem_map] at hg; exact hg.trans (hc.head_eq hk0)
  · have h1 := hc.get_eq ⟨i, Nat.lt_of_succ_lt hi⟩; have h2 := hc.get_eq ⟨i + 1, hi⟩
    rw [List.get_eq_getElem, List.getElem_map] at h1 h2
    have hmem := hc.step_mem i hi; rw [← h1, ← h2] at hmem
    rcases Finset.mem_insert.mp hmem with heq | hadj
    · rw [Subtype.ext heq]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_subBoxAdj_iff.mpr (adj_of_mem_boxAdj hadj))

private theorem naTruncState_eq_sup_applyUpdates {d : ℕ} (η₀ : (Fin d → ℤ) → WithBot ℕ)
    (L : ℕ) (t : ℝ≥0) (ω : LatticeSample d) (z : Fin d → ℤ) :
    naTruncState d η₀ L t ω z = (latticeBox d L).sup fun u ↦
      applyUpdates (boxAdj (latticeBox d L))
        ((boxMarkList t (restrictSiteClock (latticeBox d L) ω)).map Subtype.val)
        (seedProfile u) z + η₀ u := by
  rw [naTruncState_apply, naBoxState_def, extendSubProfile_applyUpdates,
    extendSubProfile_eq_finset_sup, applyUpdates_finset_sup]
  simp_rw [applyUpdates_add_const, Finset.sup_apply]

private theorem dist_ge_of_not_mem_latticeBox {d L₀ : ℕ} {z x : Fin d → ℤ}
    (hx : x ∉ latticeBox d (L₀ - 1)) : L₀ ≤ intL1Norm z + intL1Dist x z := by
  rw [mem_latticeBox_iff] at hx
  have h1 := siteInfNorm_le_intL1Norm x; have htr := intL1Dist_triangle 0 z x
  rw [intL1Dist_zero_left, intL1Dist_zero_left, intL1Dist_comm] at htr; omega

private theorem insert_intLatticeNeighbors_subset {d L₀ : ℕ} {z w : Fin d → ℤ}
    (hw : w ∈ insert z (intLatticeNeighbors z)) (hL : intL1Norm z + 1 ≤ L₀) :
    w ∈ latticeBox d L₀ := by
  rw [mem_latticeBox_iff]; have h1 := siteInfNorm_le_intL1Norm w
  rcases Finset.mem_insert.mp hw with rfl | hwn
  · omega
  · have hdzw := intLatticeGraph_adj_iff_intL1Dist_eq_one.mp (mem_intLatticeNeighbors.mp hwn)
    have htr := intL1Dist_triangle 0 z w
    rw [intL1Dist_zero_left, intL1Dist_zero_left] at htr; omega

private theorem bdTruncState_eq_sup_applyUpdates {d : ℕ} (ξ₀ : (Fin d → ℤ) → WithBot ℕ)
    (L : ℕ) (t : ℝ≥0) (ω : LatticeSample d) {z : Fin d → ℤ} (hz : z ∈ latticeBox d L) :
    bdTruncState d ξ₀ L t ω z = (latticeBox d L).sup fun u ↦
      applyUpdates (boxAdj (latticeBox d L))
        ((boxMarkList t (restrictSiteClock (latticeBox d L) ω)).map Subtype.val).reverse
        (seedProfile z) u + ξ₀ u := by
  let Λ := latticeBox d L; let xs := (boxMarkList t (restrictSiteClock Λ ω)).map Subtype.val
  have htp := tropicalPair_seedProfile_left hz
    (applyBDUpdates (boxAdj Λ) xs (extendSubProfile Λ (fun x ↦ ξ₀ x.1)))
  rw [bdTruncState_apply, bdBoxState_def, extendSubProfile_applyBDUpdates, ← htp,
    tropicalPair_applyBDUpdates_eq (boxAdj Λ) (self_not_mem_boxAdj Λ)
      (fun _ _ _ hy ↦ mem_of_mem_boxAdj hy) xs
      (fun _ hx ↦ let ⟨y, _, hy⟩ := List.mem_map.mp hx; hy ▸ y.2), tropicalPair_def]
  exact Finset.sup_congr rfl fun u hu ↦ by rw [extendSubProfile_of_mem Λ _ hu]

private theorem nat_of_add_lt {a b c : WithBot ℕ} (h : c < a + b) :
    ∃ m : ℕ, a = (m : WithBot ℕ) := by
  cases a with | bot => simp at h | coe m => exact ⟨m, rfl⟩

private theorem truncState_lt_implies_hitChain {d k L : ℕ} (hk1 : 1 ≤ k) {z : Fin d → ℤ}
    (hL : intL1Norm z + 1 + k ≤ L) {t : ℝ≥0} {ω : LatticeSample d}
    (hω : GoodSiteClocks (Fin d → ℤ) ω) (η₀ ξ₀ : (Fin d → ℤ) → WithBot ℕ)
    (hlt : naTruncState d η₀ (intL1Norm z + 1 + k) t ω z < naTruncState d η₀ L t ω z ∨
           bdTruncState d ξ₀ (intL1Norm z + 1 + k) t ω z < bdTruncState d ξ₀ L t ω z) :
    ∃ w ∈ insert z (intLatticeNeighbors z), ∃ hw : w ∈ latticeBox d (intL1Norm z + 1 + k),
      Nonempty (HitChain (subBoxAdj (latticeBox d (intL1Norm z + 1 + k))) ⟨w, hw⟩
        (boxMarkList t (restrictSiteClock (latticeBox d (intL1Norm z + 1 + k)) ω)).reverse
          k) := by
  let L₀ := intL1Norm z + 1 + k; let Λ₀ := latticeBox d L₀; let Λ := latticeBox d L
  let xs₀ := (boxMarkList t (restrictSiteClock Λ₀ ω)).map Subtype.val
  let xs := (boxMarkList t (restrictSiteClock Λ ω)).map Subtype.val
  have hxs₀ : xs₀ = xs.filter (fun x ↦ decide (x ∈ Λ₀)) :=
    boxMarkList_restrict_latticeBox_eq hL t hω
  have hz_int : z ∈ latticeBox d (L₀ - 1) := by
    rw [mem_latticeBox_iff]; have := siteInfNorm_le_intL1Norm z; omega
  have hz_box : z ∈ Λ₀ := latticeBox_mono (Nat.sub_le L₀ 1) hz_int
  rcases hlt with hna | hbd
  · obtain ⟨u, _, hueq⟩ := Finset.exists_mem_eq_sup Λ ⟨0, zero_mem_latticeBox d L⟩
      (fun u ↦ applyUpdates (boxAdj Λ) xs (seedProfile (α := ℕ) u) z + η₀ u)
    have hlt_u : naTruncState d η₀ L₀ t ω z <
        applyUpdates (boxAdj Λ) xs (seedProfile (α := ℕ) u) z + η₀ u := by
      rw [← hueq, ← naTruncState_eq_sup_applyUpdates]; exact hna
    obtain ⟨m, hm⟩ := nat_of_add_lt hlt_u
    obtain ⟨p, hp⟩ := (le_applyUpdates_seedProfile_iff (self_not_mem_boxAdj Λ) xs u z m).mp
      (by rw [hm])
    have hnot : ¬ p.allSitesIn (latticeBox d (L₀ - 1)) := fun hall ↦ by
      have hu0 := latticeBox_mono (Nat.sub_le L₀ 1) (updatePath_allSitesIn_start p hall)
      obtain ⟨p', hp'⟩ := restrict_updatePath_of_allSitesIn (by omega : 1 ≤ L₀) p hall
      have hle' := (le_applyUpdates_seedProfile_iff (self_not_mem_boxAdj Λ₀) xs₀ u z m).mpr
        (hxs₀ ▸ ⟨p', hp.trans_eq hp'.symm⟩)
      refine not_lt_of_ge ?_ hlt_u
      rw [hm, naTruncState_eq_sup_applyUpdates]
      exact (add_le_add_left hle' (η₀ u)).trans (Finset.le_sup (f := fun v ↦
        applyUpdates (boxAdj Λ₀) xs₀ (seedProfile (α := ℕ) v) z + η₀ v) hu0)
    obtain ⟨w, hw, ⟨hc⟩⟩ := extract_hitChain_of_not_allSitesIn_end (by omega : 1 ≤ L₀) p hz_int
      hnot hk1 fun x hx ↦ by have := @dist_ge_of_not_mem_latticeBox d L₀ z x hx; omega
    rw [← hxs₀, ← List.map_reverse] at hc
    have hw₀ : w ∈ Λ₀ := insert_intLatticeNeighbors_subset hw (by omega)
    exact ⟨w, hw, hw₀, hitChain_boxAdj_to_subBoxAdj Λ₀ hw₀ hc⟩
  · obtain ⟨u, _, hueq⟩ := Finset.exists_mem_eq_sup Λ ⟨0, zero_mem_latticeBox d L⟩
      (fun u ↦ applyUpdates (boxAdj Λ) xs.reverse (seedProfile (α := ℕ) z) u + ξ₀ u)
    have hlt_u : bdTruncState d ξ₀ L₀ t ω z <
        applyUpdates (boxAdj Λ) xs.reverse (seedProfile (α := ℕ) z) u + ξ₀ u := by
      rw [← hueq, ← bdTruncState_eq_sup_applyUpdates ξ₀ L t ω (latticeBox_mono hL hz_box)]
      exact hbd
    obtain ⟨m, hm⟩ := nat_of_add_lt hlt_u
    obtain ⟨q, hq⟩ := (le_applyUpdates_seedProfile_iff (self_not_mem_boxAdj Λ)
      xs.reverse z u m).mp (by rw [hm])
    have hnot : ¬ q.allSitesIn (latticeBox d (L₀ - 1)) := fun hall ↦ by
      have hu0 := latticeBox_mono (Nat.sub_le L₀ 1) (updatePath_allSitesIn_end q hall)
      obtain ⟨q', hq'⟩ := restrict_updatePath_of_allSitesIn (by omega : 1 ≤ L₀) q hall
      obtain ⟨q'', hq''⟩ : ∃ q'' : UpdatePath (boxAdj Λ₀) z xs₀.reverse u,
          q''.weight = q.weight := by
        rw [show xs₀.reverse = (xs.filter (fun x ↦ decide (x ∈ Λ₀))).reverse from
          congrArg List.reverse hxs₀, ← List.filter_reverse]; exact ⟨q', hq'⟩
      have hle' := (le_applyUpdates_seedProfile_iff (self_not_mem_boxAdj Λ₀)
        xs₀.reverse z u m).mpr ⟨q'', hq.trans_eq hq''.symm⟩
      refine not_lt_of_ge ?_ hlt_u
      rw [hm, bdTruncState_eq_sup_applyUpdates ξ₀ L₀ t ω hz_box]
      exact (add_le_add_left hle' (ξ₀ u)).trans (Finset.le_sup (f := fun v ↦
        applyUpdates (boxAdj Λ₀) xs₀.reverse (seedProfile (α := ℕ) z) v + ξ₀ v) hu0)
    obtain ⟨x, pre, hx, ⟨suf, hsuf⟩, ⟨q'⟩⟩ :=
      extract_prefix_updatePath_of_not_allSitesIn (by omega : 1 ≤ L₀) q hz_int hnot
    obtain ⟨hc⟩ := q'.exists_hitChain_of_le_dist intL1Dist intL1Dist_self intL1Dist_triangle
      (fun a b hab ↦ (intLatticeGraph_adj_iff_intL1Dist_eq_one.mp (adj_of_mem_boxAdj hab)).le)
      (k := k) (by rw [intL1Dist_comm]; have := @dist_ge_of_not_mem_latticeBox d L₀ z x hx; omega)
    rw [List.filter_reverse, ← hxs₀] at hsuf
    have hc' : HitChain (boxAdj Λ₀) z
        ((boxMarkList t (restrictSiteClock Λ₀ ω)).reverse.map Subtype.val) k := by
      dsimp only [xs₀] at hsuf; rw [← List.map_reverse] at hsuf; exact hsuf ▸ hc.append_right
    exact ⟨z, Finset.mem_insert_self z _, hz_box, hitChain_boxAdj_to_subBoxAdj Λ₀ hz_box hc'⟩

private theorem summable_exp_sub (c d₀ : ℝ) :
    Summable fun k : ℕ ↦ c * Real.exp (d₀ - ((k + 1 : ℕ) : ℝ)) := by
  have hgeo : Summable fun k : ℕ ↦ (Real.exp (-1 : ℝ)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [show (fun k : ℕ ↦ c * Real.exp (d₀ - ((k + 1 : ℕ) : ℝ))) =
      fun k ↦ (c * Real.exp (d₀ - 1)) * (Real.exp (-1 : ℝ)) ^ k by
    ext k; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring]
  exact hgeo.mul_left _

private theorem ae_eventually_not_hitChain_family {d : ℕ} (t : ℝ≥0) (R : ℕ → ℕ)
    (W : Finset (Fin d → ℤ)) (hW : ∀ k (w : {x // x ∈ W}), w.1 ∈ latticeBox d (R k))
    (f : ∀ k, LatticeSample d → UnifSample ↥(latticeBox d (R k)))
    (hmp : ∀ k, let _ : Nonempty ↥(latticeBox d (R k)) := ⟨⟨0, zero_mem_latticeBox d (R k)⟩⟩
      MeasurePreserving (f k) (latticeClockMeasure d) (unifClockMeasure ↥(latticeBox d (R k)))) :
    ∀ᵐ ω ∂(latticeClockMeasure d), GoodSiteClocks (Fin d → ℤ) ω ∧ ∃ K : ℕ, ∀ k ≥ K,
      ∀ w : {x // x ∈ W}, ¬ Nonempty (HitChain (subBoxAdj (latticeBox d (R k)))
        ⟨w.1, hW k w⟩ (unifMarkList t (f k ω)) (k + 1)) := by
  let c₀ : ℝ := Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ)
  let A (k : ℕ) : Set (LatticeSample d) := ⋃ w ∈ W.attach, (f k) ⁻¹' {u | Nonempty
    (HitChain (subBoxAdj (latticeBox d (R k))) ⟨w.1, hW k w⟩ (unifMarkList t u) (k + 1))}
  have hA_le : ∀ k, latticeClockMeasure d (A k) ≤
      ENNReal.ofReal ((W.card : ℝ) * Real.exp (c₀ - ((k + 1 : ℕ) : ℝ))) := fun k ↦ by
    let Λ := latticeBox d (R k); let _ : Nonempty ↥Λ := ⟨⟨0, zero_mem_latticeBox d (R k)⟩⟩
    have hp : ∀ w ∈ W.attach, latticeClockMeasure d ((f k) ⁻¹' {u | Nonempty (HitChain
        (subBoxAdj Λ) ⟨w.1, hW k w⟩ (unifMarkList t u) (k + 1))}) ≤
        ENNReal.ofReal (Real.exp (c₀ - ((k + 1 : ℕ) : ℝ))) := fun w _ ↦ by
      have hG : MeasurableSet {u : UnifSample ↥Λ | Nonempty (HitChain (subBoxAdj Λ) ⟨w.1, hW k w⟩
          (unifMarkList t u) (k + 1))} := measurableSet_comp_unifMarkList t {xs |
        Nonempty (HitChain (subBoxAdj Λ) ⟨w.1, hW k w⟩ xs (k + 1))}
      rw [(hmp k).measure_preimage hG.nullMeasurableSet,
        ← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (measureReal_unifMarkChainEvent_le Λ _ t (by omega))
    calc latticeClockMeasure d (A k) ≤ ∑ w ∈ W.attach, _ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _w ∈ W.attach, ENNReal.ofReal (Real.exp (c₀ - ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hp
      _ = ENNReal.ofReal ((W.card : ℝ) * Real.exp (c₀ - ((k + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have htsum : (∑' k : ℕ, latticeClockMeasure d (A k)) ≠ ∞ := ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top ((tsum_le_tsum hA_le).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_exp_sub _ c₀)).symm)
  have hae : ∀ᵐ ω ∂(latticeClockMeasure d), GoodSiteClocks (Fin d → ℤ) ω := by
    rw [latticeClockMeasure_def]; exact ae_goodSiteClocks
  filter_upwards [hae, ae_eventually_notMem htsum] with ω hω hev
  exact ⟨hω, (eventually_atTop.mp hev).imp fun K hK k hk w hhc ↦
    hK k hk (Set.mem_iUnion₂.mpr ⟨w, Finset.mem_attach W w, hhc⟩)⟩

/-- Almost surely under `latticeClockMeasure d`, both `naTruncState d η₀ L t ω z` and
`bdTruncState d ξ₀ L t ω z` stabilize for all sufficiently large `L`. -/
theorem ae_stabilizes_naTruncState_and_bdTruncState (d : ℕ) (z : Fin d → ℤ) (t : ℝ≥0) :
    ∀ᵐ ω ∂(latticeClockMeasure d), ∀ η₀ ξ₀ : (Fin d → ℤ) → WithBot ℕ,
      ∃ L₀ : ℕ, ∀ L ≥ L₀,
        naTruncState d η₀ L t ω z = naTruncState d η₀ L₀ t ω z ∧
        bdTruncState d ξ₀ L t ω z = bdTruncState d ξ₀ L₀ t ω z := by
  let R (k : ℕ) := intL1Norm z + 1 + (k + 1)
  have hae := ae_eventually_not_hitChain_family t R (insert z (intLatticeNeighbors z))
    (fun k w ↦ insert_intLatticeNeighbors_subset w.2 (by dsimp [R]; omega))
    (fun k ω ↦ reverseAtTime t (latToUnifBox d (R k) ω)) (fun k ↦ by
      let _ : Nonempty ↥(latticeBox d (R k)) := ⟨⟨0, zero_mem_latticeBox d (R k)⟩⟩
      refine (measurePreserving_reverseAtTime _ t).comp ((measurePreserving_latToUnif _).comp ?_)
      rw [latticeClockMeasure_def]; exact measurePreserving_restrictSiteClock (latticeBox d (R k)))
  filter_upwards [hae] with ω ⟨hω, K, hK⟩ η₀ ξ₀
  let _ : Nonempty ↥(latticeBox d (R K)) := ⟨⟨0, zero_mem_latticeBox d (R K)⟩⟩
  have hm : (boxMarkList t (restrictSiteClock (latticeBox d (R K)) ω)).reverse =
      unifMarkList t (reverseAtTime t (latToUnifBox d (R K) ω)) := by
    dsimp only [latToUnifBox]
    rw [unifMarkList_reverseAtTime,
      unifMarkList_latToUnif_eq t (goodSiteClocks_restrictSiteClock _ hω)]
  refine ⟨R K, fun L hL ↦ ⟨le_antisymm ?_ (naTruncState_mono_box η₀ hL t hω z),
      le_antisymm ?_ (bdTruncState_mono_box ξ₀ hL t hω z)⟩⟩
  · by_contra! hlt
    rcases truncState_lt_implies_hitChain (by omega) hL hω η₀ ξ₀ (Or.inl hlt) with ⟨w, hw, _, ⟨hc⟩⟩
    exact hK K le_rfl ⟨w, hw⟩ ⟨hm ▸ hc⟩
  · by_contra! hlt
    rcases truncState_lt_implies_hitChain (by omega) hL hω η₀ ξ₀ (Or.inr hlt) with ⟨w, hw, _, ⟨hc⟩⟩
    exact hK K le_rfl ⟨w, hw⟩ ⟨hm ▸ hc⟩

end StabilizationAndInfiniteVolume

end Papers.arxiv_2609_24056
