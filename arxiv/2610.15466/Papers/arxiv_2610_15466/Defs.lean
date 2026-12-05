module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Henrique M. Oliveira,
   "Temporal invariance of evolutionary entropy and comparative demographic analysis",
   arXiv:2610.15466 (v1), https://arxiv.org/abs/2610.15466. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Demographic, Temporal Aggregation, and Reconstruction Definitions

Core continuous and discrete age-structured demographic definitions for `arXiv:2610.15466v1`
under standard Lean axioms: net reproductive functions, the continuous Euler–Lotka equation,
reproductive-age densities and their induced measures, generation time, reference-dependent
continuous cycle entropy, evolutionary entropy, reproductive potential, linear time-unit scaling
operators, age-class temporal partitions (at zero and translated origins), within-class
conditional densities, entropies, mean ages, displacements, nested mesh splitting and refinement
entropies, and piecewise uniform continuous reconstructions.

## Main declarations

- `Papers.arxiv_2610_15466.netReproductiveFunction`,
  `Papers.arxiv_2610_15466.IsEulerLotkaRate`,
  `Papers.arxiv_2610_15466.normalizedReproductiveDensity`,
  `Papers.arxiv_2610_15466.reproductiveDensity`,
  `Papers.arxiv_2610_15466.ageDensityMeasure`.
- `Papers.arxiv_2610_15466.generationTime`,
  `Papers.arxiv_2610_15466.cycleEntropy`,
  `Papers.arxiv_2610_15466.evolutionaryEntropy`,
  `Papers.arxiv_2610_15466.reproductivePotential`,
  `Papers.arxiv_2610_15466.uniformWindowDensity`.
- `Papers.arxiv_2610_15466.scaleSurvivorship`,
  `Papers.arxiv_2610_15466.scaleFertility`,
  `Papers.arxiv_2610_15466.scaleNetReproductive`,
  `Papers.arxiv_2610_15466.scaleRate`,
  `Papers.arxiv_2610_15466.scaleDensity`,
  `Papers.arxiv_2610_15466.scaleReference`.
- `Papers.arxiv_2610_15466.translatedAgeClass`,
  `Papers.arxiv_2610_15466.ageClass`,
  `Papers.arxiv_2610_15466.translatedClassProb`,
  `Papers.arxiv_2610_15466.classProb`,
  `Papers.arxiv_2610_15466.translatedCondClassDensity`,
  `Papers.arxiv_2610_15466.condClassDensity`,
  `Papers.arxiv_2610_15466.discreteShannonEntropy`,
  `Papers.arxiv_2610_15466.classShannonEntropy`,
  `Papers.arxiv_2610_15466.translatedWithinClassEntropy`,
  `Papers.arxiv_2610_15466.withinClassEntropy`,
  `Papers.arxiv_2610_15466.translatedCondMeanAge`,
  `Papers.arxiv_2610_15466.condMeanAge`,
  `Papers.arxiv_2610_15466.translatedWithinClassDisplacement`,
  `Papers.arxiv_2610_15466.withinClassDisplacement`,
  `Papers.arxiv_2610_15466.classUnitGenerationTime`.
- `Papers.arxiv_2610_15466.reconstructedCycleEntropy`,
  `Papers.arxiv_2610_15466.reconstructedGenerationTime`,
  `Papers.arxiv_2610_15466.reconstructedEvolutionaryEntropy`,
  `Papers.arxiv_2610_15466.reconstructedPotential`,
  `Papers.arxiv_2610_15466.splittingCoeff`,
  `Papers.arxiv_2610_15466.refinementEntropy`.
- `Papers.arxiv_2610_15466.uniformReconstruction`,
  `Papers.arxiv_2610_15466.withinClassKLDefect`,
  `Papers.arxiv_2610_15466.ageDensityKLDiv`,
  `Papers.arxiv_2610_15466.midpointGenerationTime`,
  `Papers.arxiv_2610_15466.uniformEvolutionaryEntropy`,
  `Papers.arxiv_2610_15466.uniformNetReproductive`,
  `Papers.arxiv_2610_15466.uniformPotential`.

## Source correspondence

In `temporal_invariance_theory_REV_SUBMISSION_CLEAN.tex`
(`arXiv:2610.15466v1`):
- `\label{eq:net_reproductive_function}`: `netReproductiveFunction`.
- `\label{eq:euler_lotka_continuous}`: `IsEulerLotkaRate`.
- `\label{eq:continuous_reproductive_density}`: `normalizedReproductiveDensity`,
  `reproductiveDensity`.
- `\label{eq:continuous_cycle_entropy}`: `generationTime`, `cycleEntropy`,
  `evolutionaryEntropy`, `reproductivePotential`.
- `\label{rem:differential_entropy_sign}`: `uniformWindowDensity`.
- `\label{eq:S_scale_change}`, `\label{eq:time_unit_reference_scale}`:
  `scaleSurvivorship`, `scaleFertility`, `scaleNetReproductive`, `scaleRate`, `scaleDensity`,
  `scaleReference`.
- `\label{rem:translated_temporal_grids}`, `\label{eq:potential_exact_reconstruction}`:
  `translatedAgeClass`, `ageClass`, `translatedClassProb`, `classProb`,
  `translatedCondClassDensity`, `condClassDensity`, `discreteShannonEntropy`,
  `classShannonEntropy`, `translatedWithinClassEntropy`, `withinClassEntropy`,
  `translatedCondMeanAge`, `condMeanAge`, `translatedWithinClassDisplacement`,
  `withinClassDisplacement`, `classUnitGenerationTime`, `reconstructedCycleEntropy`,
  `reconstructedGenerationTime`, `reconstructedEvolutionaryEntropy`, `reconstructedPotential`.
- `\label{sec:change_temporal_mesh}`: `splittingCoeff`, `refinementEntropy`.
- `\label{sec:unresolved_within_class_structure}`: `uniformReconstruction`,
  `withinClassKLDefect`, `ageDensityKLDiv`, `midpointGenerationTime`,
  `uniformEvolutionaryEntropy`, `uniformNetReproductive`, `uniformPotential`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_15466

open MeasureTheory Set

/-! ### Continuous reproductive-age quantities -/

/-- The net reproductive function `V(a) = l(a) m(a)` formed as the pointwise product of
survivorship `l` and age-specific fertility rate `m`. -/
def netReproductiveFunction (l m : ℝ → ℝ) (a : ℝ) : ℝ :=
  l a * m a

theorem netReproductiveFunction_def (l m : ℝ → ℝ) :
    netReproductiveFunction l m = fun a ↦ l a * m a := by rfl

@[simp, grind =]
theorem netReproductiveFunction_apply (l m : ℝ → ℝ) (a : ℝ) :
    netReproductiveFunction l m a = l a * m a := by rfl

/-- The continuous Euler–Lotka growth-rate condition
`∫ a in Ici 0, exp (-r * a) * V a = 1` (together with Lebesgue integrability on `[0, ∞)`). -/
def IsEulerLotkaRate (V : ℝ → ℝ) (r : ℝ) : Prop :=
  IntegrableOn (fun a ↦ Real.exp (-r * a) * V a) (Ici 0) volume ∧
    ∫ a in Ici (0 : ℝ), Real.exp (-r * a) * V a = 1

theorem isEulerLotkaRate_def (V : ℝ → ℝ) (r : ℝ) :
    IsEulerLotkaRate V r ↔
      IntegrableOn (fun a ↦ Real.exp (-r * a) * V a) (Ici 0) volume ∧
        ∫ a in Ici (0 : ℝ), Real.exp (-r * a) * V a = 1 := by rfl

@[simp, grind =]
theorem isEulerLotkaRate_iff {V : ℝ → ℝ} {r : ℝ} :
    IsEulerLotkaRate V r ↔
      IntegrableOn (fun a ↦ Real.exp (-r * a) * V a) (Ici 0) volume ∧
        ∫ a in Ici (0 : ℝ), Real.exp (-r * a) * V a = 1 := by rfl

/-- Because Bochner integrals of non-integrable functions vanish, the integral identity
`∫ a in Ici 0, exp (-r * a) * V a = 1` is equivalent to `IsEulerLotkaRate V r`. -/
theorem isEulerLotkaRate_iff_integral_eq_one {V : ℝ → ℝ} {r : ℝ} :
    IsEulerLotkaRate V r ↔ ∫ a in Ici (0 : ℝ), Real.exp (-r * a) * V a = 1 := by
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  by_contra hnot
  rw [integral_undef hnot] at h
  exact zero_ne_one h

/-- The normalized reproductive-age density `p_r(a) = exp (-r * a) * V a / ∫_0^∞ exp (-r * s) V s`
associated with `V` at parameter `r`. -/
noncomputable def normalizedReproductiveDensity (V : ℝ → ℝ) (r a : ℝ) : ℝ :=
  (Real.exp (-r * a) * V a) / ∫ s in Ici (0 : ℝ), Real.exp (-r * s) * V s

theorem normalizedReproductiveDensity_def (V : ℝ → ℝ) (r : ℝ) :
    normalizedReproductiveDensity V r =
      fun a ↦ (Real.exp (-r * a) * V a) / ∫ s in Ici (0 : ℝ), Real.exp (-r * s) * V s := by rfl

@[simp, grind =]
theorem normalizedReproductiveDensity_apply (V : ℝ → ℝ) (r a : ℝ) :
    normalizedReproductiveDensity V r a =
      (Real.exp (-r * a) * V a) / ∫ s in Ici (0 : ℝ), Real.exp (-r * s) * V s := by rfl

/-- The Euler–Lotka reproductive-age density `p(a) = exp (-r * a) * V a`. -/
noncomputable def reproductiveDensity (V : ℝ → ℝ) (r a : ℝ) : ℝ :=
  Real.exp (-r * a) * V a

theorem reproductiveDensity_def (V : ℝ → ℝ) (r : ℝ) :
    reproductiveDensity V r = fun a ↦ Real.exp (-r * a) * V a := by rfl

@[simp, grind =]
theorem reproductiveDensity_apply (V : ℝ → ℝ) (r a : ℝ) :
    reproductiveDensity V r a = Real.exp (-r * a) * V a := by rfl

/-- The Borel measure on `ℝ` supported on `[0, ∞)` with density `p` relative to Lebesgue
measure restricted to `[0, ∞)`. -/
noncomputable def ageDensityMeasure (p : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici (0 : ℝ))).withDensity fun a ↦ ENNReal.ofReal (p a)

theorem ageDensityMeasure_def (p : ℝ → ℝ) :
    ageDensityMeasure p =
      (volume.restrict (Ici (0 : ℝ))).withDensity fun a ↦ ENNReal.ofReal (p a) := by rfl

/-- Generation time (mean reproductive age) `T = ∫_0^∞ a * p(a) da`. -/
noncomputable def generationTime (p : ℝ → ℝ) : ℝ :=
  ∫ a in Ici (0 : ℝ), a * p a

theorem generationTime_def (p : ℝ → ℝ) :
    generationTime p = ∫ a in Ici (0 : ℝ), a * p a := by rfl

/-- Continuous cycle entropy `S_τ = -∫_0^∞ p(a) * log (τ * p(a)) da` at reference duration `τ`. -/
noncomputable def cycleEntropy (τ : ℝ) (p : ℝ → ℝ) : ℝ :=
  -∫ a in Ici (0 : ℝ), p a * Real.log (τ * p a)

theorem cycleEntropy_def (τ : ℝ) (p : ℝ → ℝ) :
    cycleEntropy τ p = -∫ a in Ici (0 : ℝ), p a * Real.log (τ * p a) := by rfl

/-- Evolutionary entropy `H_τ = S_τ / T` at reference duration `τ`. -/
noncomputable def evolutionaryEntropy (τ : ℝ) (p : ℝ → ℝ) : ℝ :=
  cycleEntropy τ p / generationTime p

theorem evolutionaryEntropy_def (τ : ℝ) (p : ℝ → ℝ) :
    evolutionaryEntropy τ p = cycleEntropy τ p / generationTime p := by rfl

/-- Reproductive potential `Φ_τ = (∫_0^∞ p(a) * log (τ * V(a)) da) / T`, where the integrand
vanishes automatically wherever `p(a) = 0`. -/
noncomputable def reproductivePotential (τ : ℝ) (V p : ℝ → ℝ) : ℝ :=
  (∫ a in Ici (0 : ℝ), p a * Real.log (τ * V a)) / generationTime p

theorem reproductivePotential_def (τ : ℝ) (V p : ℝ → ℝ) :
    reproductivePotential τ V p =
      (∫ a in Ici (0 : ℝ), p a * Real.log (τ * V a)) / generationTime p := by rfl

/-- The uniform probability density equal to `1 / ε` on `[a₀, a₀ + ε]` and `0` elsewhere. -/
noncomputable def uniformWindowDensity (a₀ ε a : ℝ) : ℝ :=
  if a ∈ Icc a₀ (a₀ + ε) then 1 / ε else 0

theorem uniformWindowDensity_def (a₀ ε : ℝ) :
    uniformWindowDensity a₀ ε = fun a ↦ if a ∈ Icc a₀ (a₀ + ε) then 1 / ε else 0 := by rfl

@[simp, grind =]
theorem uniformWindowDensity_apply (a₀ ε a : ℝ) :
    uniformWindowDensity a₀ ε a = if a ∈ Icc a₀ (a₀ + ε) then 1 / ε else 0 := by rfl

/-! ### Change of temporal unit -/

/-- Survivorship expressed in rescaled age coordinates `ã = c * a`, namely `l̃(ã) = l(ã / c)`. -/
noncomputable def scaleSurvivorship (c : ℝ) (l : ℝ → ℝ) (a : ℝ) : ℝ :=
  l (a / c)

theorem scaleSurvivorship_def (c : ℝ) (l : ℝ → ℝ) :
    scaleSurvivorship c l = fun a ↦ l (a / c) := by rfl

@[simp, grind =]
theorem scaleSurvivorship_apply (c : ℝ) (l : ℝ → ℝ) (a : ℝ) :
    scaleSurvivorship c l a = l (a / c) := by rfl

/-- Fertility rate expressed in rescaled age coordinates `ã = c * a`,
namely `m̃(ã) = (1 / c) * m(ã / c)`. -/
noncomputable def scaleFertility (c : ℝ) (m : ℝ → ℝ) (a : ℝ) : ℝ :=
  (1 / c) * m (a / c)

theorem scaleFertility_def (c : ℝ) (m : ℝ → ℝ) :
    scaleFertility c m = fun a ↦ (1 / c) * m (a / c) := by rfl

@[simp, grind =]
theorem scaleFertility_apply (c : ℝ) (m : ℝ → ℝ) (a : ℝ) :
    scaleFertility c m a = (1 / c) * m (a / c) := by rfl

/-- Net reproductive function expressed in rescaled age coordinates `ã = c * a`,
namely `Ṽ(ã) = (1 / c) * V(ã / c)`. -/
noncomputable def scaleNetReproductive (c : ℝ) (V : ℝ → ℝ) (a : ℝ) : ℝ :=
  (1 / c) * V (a / c)

theorem scaleNetReproductive_def (c : ℝ) (V : ℝ → ℝ) :
    scaleNetReproductive c V = fun a ↦ (1 / c) * V (a / c) := by rfl

@[simp, grind =]
theorem scaleNetReproductive_apply (c : ℝ) (V : ℝ → ℝ) (a : ℝ) :
    scaleNetReproductive c V a = (1 / c) * V (a / c) := by rfl

/-- Growth rate expressed in rescaled time units `ã = c * a`, namely `r̃ = r / c`. -/
noncomputable def scaleRate (c r : ℝ) : ℝ :=
  r / c

theorem scaleRate_def : scaleRate = fun c r ↦ r / c := by rfl

@[simp, grind =]
theorem scaleRate_apply (c r : ℝ) : scaleRate c r = r / c := by rfl

/-- Reproductive-age density expressed in rescaled age coordinates `ã = c * a`,
namely `p̃(ã) = (1 / c) * p(ã / c)`. -/
noncomputable def scaleDensity (c : ℝ) (p : ℝ → ℝ) (a : ℝ) : ℝ :=
  (1 / c) * p (a / c)

theorem scaleDensity_def (c : ℝ) (p : ℝ → ℝ) :
    scaleDensity c p = fun a ↦ (1 / c) * p (a / c) := by rfl

@[simp, grind =]
theorem scaleDensity_apply (c : ℝ) (p : ℝ → ℝ) (a : ℝ) :
    scaleDensity c p a = (1 / c) * p (a / c) := by rfl

/-- Reference duration numerical value in rescaled time units `ã = c * a`, namely `τ̃ = c * τ`. -/
def scaleReference (c τ : ℝ) : ℝ :=
  c * τ

theorem scaleReference_def : scaleReference = fun c τ ↦ c * τ := by rfl

@[simp, grind =]
theorem scaleReference_apply (c τ : ℝ) : scaleReference c τ = c * τ := by rfl

/-! ### Temporal aggregation, reconstruction, and mesh refinement -/

/-- The `j`-th half-open temporal age class `[a₀ + j * h, a₀ + (j + 1) * h)` of width `h`
anchored at origin `a₀`. -/
def translatedAgeClass (a₀ h : ℝ) (j : ℕ) : Set ℝ :=
  Ico (a₀ + (j : ℝ) * h) (a₀ + ((j : ℝ) + 1) * h)

theorem translatedAgeClass_def (a₀ h : ℝ) (j : ℕ) :
    translatedAgeClass a₀ h j = Ico (a₀ + (j : ℝ) * h) (a₀ + ((j : ℝ) + 1) * h) := by rfl

/-- The `j`-th half-open temporal age class `[j * h, (j + 1) * h)` of width `h`. -/
def ageClass (h : ℝ) (j : ℕ) : Set ℝ :=
  Ico ((j : ℝ) * h) (((j : ℝ) + 1) * h)

theorem ageClass_def (h : ℝ) (j : ℕ) :
    ageClass h j = Ico ((j : ℝ) * h) (((j : ℝ) + 1) * h) := by rfl

@[simp]
theorem translatedAgeClass_zero (h : ℝ) (j : ℕ) :
    translatedAgeClass 0 h j = ageClass h j := by
  simp [translatedAgeClass_def, ageClass_def]

@[simp]
theorem mem_ageClass_iff {h a : ℝ} {j : ℕ} :
    a ∈ ageClass h j ↔ (j : ℝ) * h ≤ a ∧ a < ((j : ℝ) + 1) * h := by rfl

@[simp]
theorem mem_translatedAgeClass_iff {a₀ h a : ℝ} {j : ℕ} :
    a ∈ translatedAgeClass a₀ h j ↔
      a₀ + (j : ℝ) * h ≤ a ∧ a < a₀ + ((j : ℝ) + 1) * h := by rfl

/-- Reproductive probability `∫_{I_j^(h, a₀)} p(a) da` assigned to the `j`-th translated class. -/
noncomputable def translatedClassProb (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) : ℝ :=
  ∫ a in translatedAgeClass a₀ h j, p a

theorem translatedClassProb_def (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedClassProb a₀ p h j = ∫ a in translatedAgeClass a₀ h j, p a := by rfl

/-- Reproductive probability `P_j^(h) = ∫_{I_j^(h)} p(a) da` assigned to the `j`-th class. -/
noncomputable def classProb (p : ℝ → ℝ) (h : ℝ) (j : ℕ) : ℝ :=
  ∫ a in ageClass h j, p a

theorem classProb_def (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    classProb p h j = ∫ a in ageClass h j, p a := by rfl

@[simp]
theorem translatedClassProb_zero (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedClassProb 0 p h j = classProb p h j := by
  simp [translatedClassProb_def, classProb_def]

/-- Conditional within-class reproductive density `p(a) / P_j^(h, a₀)` on the `j`-th translated
temporal class anchored at `a₀`. -/
noncomputable def translatedCondClassDensity
    (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) (a : ℝ) : ℝ :=
  p a / translatedClassProb a₀ p h j

theorem translatedCondClassDensity_def (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedCondClassDensity a₀ p h j = fun a ↦ p a / translatedClassProb a₀ p h j := by rfl

@[simp, grind =]
theorem translatedCondClassDensity_apply (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) (a : ℝ) :
    translatedCondClassDensity a₀ p h j a = p a / translatedClassProb a₀ p h j := by rfl

/-- Conditional within-class reproductive density `φ_j^(h)(a) = p(a) / P_j^(h)`. -/
noncomputable def condClassDensity (p : ℝ → ℝ) (h : ℝ) (j : ℕ) (a : ℝ) : ℝ :=
  p a / classProb p h j

theorem condClassDensity_def (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    condClassDensity p h j = fun a ↦ p a / classProb p h j := by rfl

@[simp, grind =]
theorem condClassDensity_apply (p : ℝ → ℝ) (h : ℝ) (j : ℕ) (a : ℝ) :
    condClassDensity p h j a = p a / classProb p h j := by rfl

@[simp]
theorem translatedCondClassDensity_zero (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedCondClassDensity 0 p h j = condClassDensity p h j := by
  ext a
  simp

/-- Discrete Shannon entropy `∑' j, -P j * log (P j)` of a countable sequence `P : ℕ → ℝ`
using `Real.negMulLog` (with `0 * log 0 = 0`). -/
noncomputable def discreteShannonEntropy (P : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, Real.negMulLog (P j)

theorem discreteShannonEntropy_def (P : ℕ → ℝ) :
    discreteShannonEntropy P = ∑' j : ℕ, Real.negMulLog (P j) := by rfl

/-- Equivalent form `-∑' j, P j * log (P j)` of `discreteShannonEntropy`. -/
theorem discreteShannonEntropy_eq_neg_tsum (P : ℕ → ℝ) :
    discreteShannonEntropy P = -∑' j : ℕ, P j * Real.log (P j) := by
  rw [discreteShannonEntropy_def, ← tsum_neg]
  congr 1
  ext j
  simp [Real.negMulLog]

/-- Discrete Shannon entropy `S_h = -∑' j, P_j^(h) * log P_j^(h)` of the age-class
probabilities associated with `p` at mesh width `h`. -/
noncomputable def classShannonEntropy (p : ℝ → ℝ) (h : ℝ) : ℝ :=
  discreteShannonEntropy (classProb p h)

theorem classShannonEntropy_def (p : ℝ → ℝ) (h : ℝ) :
    classShannonEntropy p h = discreteShannonEntropy (classProb p h) := by rfl

/-- Within-class cycle entropy on the `j`-th translated temporal class `I_j^(h, a₀)` at
reference duration `τ`. -/
noncomputable def translatedWithinClassEntropy
    (a₀ τ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) : ℝ :=
  -∫ a in translatedAgeClass a₀ h j,
    translatedCondClassDensity a₀ p h j a * Real.log (τ * translatedCondClassDensity a₀ p h j a)

theorem translatedWithinClassEntropy_def (a₀ τ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedWithinClassEntropy a₀ τ p h j =
      -∫ a in translatedAgeClass a₀ h j,
        translatedCondClassDensity a₀ p h j a *
          Real.log (τ * translatedCondClassDensity a₀ p h j a) := by rfl

/-- Within-class cycle entropy `C_j^(h) = -∫_{I_j^(h)} φ_j^(h)(a) * log (τ * φ_j^(h)(a)) da`
at reference duration `τ`. -/
noncomputable def withinClassEntropy (τ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) : ℝ :=
  -∫ a in ageClass h j, condClassDensity p h j a * Real.log (τ * condClassDensity p h j a)

theorem withinClassEntropy_def (τ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    withinClassEntropy τ p h j =
      -∫ a in ageClass h j,
        condClassDensity p h j a * Real.log (τ * condClassDensity p h j a) := by rfl

@[simp]
theorem translatedWithinClassEntropy_zero (τ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedWithinClassEntropy 0 τ p h j = withinClassEntropy τ p h j := by
  simp [translatedWithinClassEntropy_def, withinClassEntropy_def]

/-- Conditional mean reproductive age `(∫_{I_j^(h, a₀)} a * p(a) da) / P_j^(h, a₀)` in the
`j`-th translated temporal class. -/
noncomputable def translatedCondMeanAge (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) : ℝ :=
  (∫ a in translatedAgeClass a₀ h j, a * p a) / translatedClassProb a₀ p h j

theorem translatedCondMeanAge_def (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedCondMeanAge a₀ p h j =
      (∫ a in translatedAgeClass a₀ h j, a * p a) / translatedClassProb a₀ p h j := by rfl

/-- Conditional mean reproductive age `ā_j^(h) = (∫_{I_j^(h)} a * p(a) da) / P_j^(h)` in the
`j`-th temporal class. -/
noncomputable def condMeanAge (p : ℝ → ℝ) (h : ℝ) (j : ℕ) : ℝ :=
  (∫ a in ageClass h j, a * p a) / classProb p h j

theorem condMeanAge_def (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    condMeanAge p h j = (∫ a in ageClass h j, a * p a) / classProb p h j := by rfl

@[simp]
theorem translatedCondMeanAge_zero (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedCondMeanAge 0 p h j = condMeanAge p h j := by
  simp [translatedCondMeanAge_def, condMeanAge_def]

/-- Mean within-class age displacement `∫_{I_j^(h, a₀)} (a - a_j^rep) * φ_j^(h, a₀)(a) da`
on the `j`-th translated temporal class relative to representative ages `aRep`. -/
noncomputable def translatedWithinClassDisplacement
    (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (aRep : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∫ a in translatedAgeClass a₀ h j, (a - aRep j) * translatedCondClassDensity a₀ p h j a

theorem translatedWithinClassDisplacement_def
    (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (aRep : ℕ → ℝ) (j : ℕ) :
    translatedWithinClassDisplacement a₀ p h aRep j =
      ∫ a in translatedAgeClass a₀ h j, (a - aRep j) * translatedCondClassDensity a₀ p h j a := by
  rfl

/-- Mean within-class age displacement `δ_j^(h) = ∫_{I_j^(h)} (a - a_j^rep) * φ_j^(h)(a) da`
relative to representative class ages `aRep`. -/
noncomputable def withinClassDisplacement
    (p : ℝ → ℝ) (h : ℝ) (aRep : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∫ a in ageClass h j, (a - aRep j) * condClassDensity p h j a

theorem withinClassDisplacement_def (p : ℝ → ℝ) (h : ℝ) (aRep : ℕ → ℝ) (j : ℕ) :
    withinClassDisplacement p h aRep j =
      ∫ a in ageClass h j, (a - aRep j) * condClassDensity p h j a := by rfl

@[simp]
theorem translatedWithinClassDisplacement_zero
    (p : ℝ → ℝ) (h : ℝ) (aRep : ℕ → ℝ) (j : ℕ) :
    translatedWithinClassDisplacement 0 p h aRep j = withinClassDisplacement p h aRep j := by
  simp [translatedWithinClassDisplacement_def, withinClassDisplacement_def]

/-- Generation time in class units `T_h^class = ∑' j, P_j^(h) * (n_j + δ_j^(h) / h)` where
`nRep j` is the representative age of class `j` in class units (`a_j^rep = h * n_j`). -/
noncomputable def classUnitGenerationTime
    (p : ℝ → ℝ) (h : ℝ) (nRep : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ,
    classProb p h j * (nRep j + withinClassDisplacement p h (fun k ↦ h * nRep k) j / h)

theorem classUnitGenerationTime_def (p : ℝ → ℝ) (h : ℝ) (nRep : ℕ → ℝ) :
    classUnitGenerationTime p h nRep =
      ∑' j : ℕ,
        classProb p h j *
          (nRep j + withinClassDisplacement p h (fun k ↦ h * nRep k) j / h) := by rfl

/-- Cycle entropy `S_h^rec = S_h + ∑' j, P_j^(h) * C_j^(h)` reconstructed from a temporal mesh
of width `h` at reference duration `τ`. -/
noncomputable def reconstructedCycleEntropy (τ : ℝ) (p : ℝ → ℝ) (h : ℝ) : ℝ :=
  classShannonEntropy p h + ∑' j : ℕ, classProb p h j * withinClassEntropy τ p h j

theorem reconstructedCycleEntropy_def (τ : ℝ) (p : ℝ → ℝ) (h : ℝ) :
    reconstructedCycleEntropy τ p h =
      classShannonEntropy p h + ∑' j : ℕ, classProb p h j * withinClassEntropy τ p h j := by rfl

/-- Physical generation time `T_h = ∑' j, P_j^(h) * ā_j^(h)` reconstructed from a temporal
mesh of width `h`. -/
noncomputable def reconstructedGenerationTime (p : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∑' j : ℕ, classProb p h j * condMeanAge p h j

theorem reconstructedGenerationTime_def (p : ℝ → ℝ) (h : ℝ) :
    reconstructedGenerationTime p h = ∑' j : ℕ, classProb p h j * condMeanAge p h j := by rfl

/-- Evolutionary entropy `(1 / h) * (S_h^rec / T_h^class)` reconstructed in physical time units
from a mesh of width `h`. -/
noncomputable def reconstructedEvolutionaryEntropy
    (τ : ℝ) (p : ℝ → ℝ) (h : ℝ) (nRep : ℕ → ℝ) : ℝ :=
  (1 / h) * (reconstructedCycleEntropy τ p h / classUnitGenerationTime p h nRep)

theorem reconstructedEvolutionaryEntropy_def
    (τ : ℝ) (p : ℝ → ℝ) (h : ℝ) (nRep : ℕ → ℝ) :
    reconstructedEvolutionaryEntropy τ p h nRep =
      (1 / h) * (reconstructedCycleEntropy τ p h / classUnitGenerationTime p h nRep) := by rfl

/-- Reproductive potential `Φ_h^rec = r - S_h^rec / (h * T_h^class)` reconstructed from a mesh
of width `h` retaining Euler–Lotka rate `r`. -/
noncomputable def reconstructedPotential
    (τ r : ℝ) (p : ℝ → ℝ) (h : ℝ) (nRep : ℕ → ℝ) : ℝ :=
  r - reconstructedCycleEntropy τ p h / (h * classUnitGenerationTime p h nRep)

theorem reconstructedPotential_def (τ r : ℝ) (p : ℝ → ℝ) (h : ℝ) (nRep : ℕ → ℝ) :
    reconstructedPotential τ r p h nRep =
      r - reconstructedCycleEntropy τ p h / (h * classUnitGenerationTime p h nRep) := by rfl

/-- Splitting coefficient `α_{j,s} = P_{j * m + s}^(h_f) / P_j^(m * h_f)` allocating the `j`-th
coarse class of width `h_c = m * h_f` into its `s`-th fine subclass of width `h_f`. -/
noncomputable def splittingCoeff (p : ℝ → ℝ) (h_f : ℝ) (m j s : ℕ) : ℝ :=
  classProb p h_f (j * m + s) / classProb p ((m : ℝ) * h_f) j

theorem splittingCoeff_def (p : ℝ → ℝ) (h_f : ℝ) (m j s : ℕ) :
    splittingCoeff p h_f m j s =
      classProb p h_f (j * m + s) / classProb p ((m : ℝ) * h_f) j := by rfl

/-- Refinement entropy `E_j^(h_c, h_f) = -∑_{s = 0}^{m - 1} α_{j,s} * log α_{j,s}` of the `j`-th
coarse class subdivided into `m` subclasses of width `h_f`. -/
noncomputable def refinementEntropy (p : ℝ → ℝ) (h_f : ℝ) (m j : ℕ) : ℝ :=
  ∑ s ∈ Finset.range m, Real.negMulLog (splittingCoeff p h_f m j s)

theorem refinementEntropy_def (p : ℝ → ℝ) (h_f : ℝ) (m j : ℕ) :
    refinementEntropy p h_f m j =
      ∑ s ∈ Finset.range m, Real.negMulLog (splittingCoeff p h_f m j s) := by rfl

/-! ### Piecewise uniform continuous reconstruction -/

/-- Piecewise constant continuous reconstruction `p_h^unif(a) = P_{⌊a / h⌋_ℕ}^(h) / h` on
`[0, ∞)` (and `0` on `(-∞, 0)`). -/
noncomputable def uniformReconstruction (p : ℝ → ℝ) (h a : ℝ) : ℝ :=
  if 0 ≤ a then classProb p h (Nat.floor (a / h)) / h else 0

theorem uniformReconstruction_def (p : ℝ → ℝ) (h : ℝ) :
    uniformReconstruction p h =
      fun a ↦ if 0 ≤ a then classProb p h (Nat.floor (a / h)) / h else 0 := by rfl

@[simp, grind =]
theorem uniformReconstruction_apply (p : ℝ → ℝ) (h a : ℝ) :
    uniformReconstruction p h a =
      if 0 ≤ a then classProb p h (Nat.floor (a / h)) / h else 0 := by rfl

/-- Within-class relative entropy `D_j^(h) = ∫_{I_j^(h)} φ_j^(h)(a) * log (h * φ_j^(h)(a)) da`
with respect to the uniform density `1 / h` on `I_j^(h)`. -/
noncomputable def withinClassKLDefect (p : ℝ → ℝ) (h : ℝ) (j : ℕ) : ℝ :=
  ∫ a in ageClass h j, condClassDensity p h j a * Real.log (h * condClassDensity p h j a)

theorem withinClassKLDefect_def (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    withinClassKLDefect p h j =
      ∫ a in ageClass h j,
        condClassDensity p h j a * Real.log (h * condClassDensity p h j a) := by rfl

/-- Real-valued Kullback–Leibler divergence integral
`D_KL(p ‖ q) = ∫_0^∞ p(a) * log (p(a) / q(a)) da` of densities on `[0, ∞)`. -/
noncomputable def ageDensityKLDiv (p q : ℝ → ℝ) : ℝ :=
  ∫ a in Ici (0 : ℝ), p a * Real.log (p a / q a)

theorem ageDensityKLDiv_def (p q : ℝ → ℝ) :
    ageDensityKLDiv p q = ∫ a in Ici (0 : ℝ), p a * Real.log (p a / q a) := by rfl

/-- Midpoint generation time `T_h^unif = ∑' j, P_j^(h) * ((j + 1 / 2) * h)` of the piecewise
uniform reconstruction. -/
noncomputable def midpointGenerationTime (p : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∑' j : ℕ, classProb p h j * (((j : ℝ) + 1 / 2) * h)

theorem midpointGenerationTime_def (p : ℝ → ℝ) (h : ℝ) :
    midpointGenerationTime p h = ∑' j : ℕ, classProb p h j * (((j : ℝ) + 1 / 2) * h) := by rfl

/-- Evolutionary entropy `H_h^unif = (S_h + log h) / T_h^unif` of the piecewise uniform
reconstruction (with unit reference duration). -/
noncomputable def uniformEvolutionaryEntropy (p : ℝ → ℝ) (h : ℝ) : ℝ :=
  (classShannonEntropy p h + Real.log h) / midpointGenerationTime p h

theorem uniformEvolutionaryEntropy_def (p : ℝ → ℝ) (h : ℝ) :
    uniformEvolutionaryEntropy p h =
      (classShannonEntropy p h + Real.log h) / midpointGenerationTime p h := by rfl

/-- Net reproductive function `V_h^unif(a) = exp (r * a) * p_h^unif(a)` associated with the
piecewise uniform reconstruction at Euler–Lotka rate `r`. -/
noncomputable def uniformNetReproductive (r : ℝ) (p : ℝ → ℝ) (h a : ℝ) : ℝ :=
  Real.exp (r * a) * uniformReconstruction p h a

theorem uniformNetReproductive_def (r : ℝ) (p : ℝ → ℝ) (h : ℝ) :
    uniformNetReproductive r p h = fun a ↦ Real.exp (r * a) * uniformReconstruction p h a := by rfl

@[simp, grind =]
theorem uniformNetReproductive_apply (r : ℝ) (p : ℝ → ℝ) (h a : ℝ) :
    uniformNetReproductive r p h a = Real.exp (r * a) * uniformReconstruction p h a := by rfl

/-- Reconstructed reproductive potential `Φ_h^unif = r - H_h^unif` of the piecewise uniform
reconstruction at Euler–Lotka rate `r`. -/
noncomputable def uniformPotential (r : ℝ) (p : ℝ → ℝ) (h : ℝ) : ℝ :=
  r - uniformEvolutionaryEntropy p h

theorem uniformPotential_def (r : ℝ) (p : ℝ → ℝ) (h : ℝ) :
    uniformPotential r p h = r - uniformEvolutionaryEntropy p h := by rfl

end Papers.arxiv_2610_15466
