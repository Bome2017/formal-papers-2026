module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.BochnerErgodic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2608_03353.SettingAndOverlap
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.Stationary
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Canonical Markov Chain, Ergodicity, and Ergodic Laws of Large Numbers

Formalizes the canonical Markov chain on `ℕ → 𝓧`, Birkhoff's pointwise and `L^r` ergodic
theorems, strict shift invariance of Cesàro convergence sets, ergodicity of the stationary chain
under pointwise total-variation convergence, the strong law of large numbers on path space and
arbitrary `HasLaw` realizations, and the direct `L²` weak law without Birkhoff's theorem.

## Main declarations & source correspondence

* `\label{def:pathspace}`, `\label{thm:canonical}`: `pathCoord`, `pathRectangle`,
  `iteratedKernelFrom`, `iteratedKernelRect`, `markovChainLaw_pathRectangle`,
  `eq_markovChainLaw_of_pathRectangle`, `markovChainLaw_apply_eq_lintegral_dirac`,
  `condExp_shift_iterate_markovChainLaw_of_bounded`, `markovChainLaw_map_pathCoord`,
  `measurePreserving_shift_markovChainLaw_invariant`.
* `\label{def:ergodic}`, `\label{thm:birkhoff}`: `ergodic_iff_strictInvariant_zero_or_one`,
  `birkhoff_ae_tendsto_condExp`, `birkhoff_tendsto_integral_abs_sub_condExp`,
  `birkhoff_ergodic_ae_tendsto_integral`, `birkhoff_ergodic_tendsto_integral_abs_sub_integral`,
  `birkhoff_tendsto_eLpNorm_sub_condExp`, `birkhoff_ergodic_tendsto_eLpNorm_sub_integral`,
  `birkhoff_ergodic_tendsto_integral_rpow`.
* `\label{lem:cesaroinvariant}`: `cesaroConvSet`, `measurableSet_cesaroConvSet`,
  `preimage_shift_cesaroConvSet`.
* `\label{rem:ergodichyp}`, `\label{prop:ergodic}`:
  `ergodic_shift_markovChainLaw_of_pointwise_tendsto`, `ergodic_shift_markovChainLaw_of_UR`.
* `\label{cor:lln}`, `\label{cor:llnintro}`: `ae_tendsto_cesaro_markovChainLaw_*`,
  `tendsto_eLpNorm_cesaro_markovChainLaw_*`, `tendsto_integral_rpow_cesaro_markovChainLaw_*`,
  and `*_of_hasLaw_*` / `*_of_UR`.
* `\label{prop:weaklaw}`, `\label{eq:weaklawbound}`: `kernelObsIter`,
  `integral_sq_cesaro_le_explicit_bound`, `tendsto_sq_integral_cesaro_markovChainLaw_*`,
  `tendsto_eLpNorm_two_cesaro_markovChainLaw_*`, `tendstoInMeasure_cesaro_markovChainLaw_*`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology symmDiff

/-! ### Path Space, Coordinate Process, and Canonical Markov Chain -/

section PathSpace

variable {𝓧 : Type*}

/-- The `n`-th coordinate map `ω ↦ ω n` on one-sided path space `ℕ → 𝓧`. -/
def pathCoord (n : ℕ) (ω : ℕ → 𝓧) : 𝓧 := ω n

theorem pathCoord_def (n : ℕ) (ω : ℕ → 𝓧) : pathCoord n ω = ω n := rfl

@[simp, grind =]
theorem pathCoord_apply (n : ℕ) (ω : ℕ → 𝓧) : pathCoord n ω = ω n := rfl

/-- Shifting a path `k` times shifts the `n`-th coordinate map to `pathCoord (n + k)`. -/
theorem pathCoord_comp_shift_iterate (n k : ℕ) :
    pathCoord (𝓧 := 𝓧) n ∘ (shift 𝓧)^[k] = pathCoord (n + k) :=
  funext fun ω ↦ shift_iterate_apply k n ω

@[grind =]
theorem pathCoord_shift_iterate_apply (n k : ℕ) (ω : ℕ → 𝓧) :
    pathCoord n ((shift 𝓧)^[k] ω) = ω (n + k) := shift_iterate_apply k n ω

/-- The finite-dimensional rectangle `{ω : ℕ → 𝓧 | ∀ i : Fin (m + 1), ω i.1 ∈ A i}`. -/
def pathRectangle (m : ℕ) (A : Fin (m + 1) → Set 𝓧) : Set (ℕ → 𝓧) :=
  {ω : ℕ → 𝓧 | ∀ i : Fin (m + 1), ω i.1 ∈ A i}

theorem pathRectangle_def (m : ℕ) (A : Fin (m + 1) → Set 𝓧) :
    pathRectangle m A = {ω : ℕ → 𝓧 | ∀ i : Fin (m + 1), ω i.1 ∈ A i} := rfl

@[simp, grind =]
theorem mem_pathRectangle_iff (m : ℕ) (A : Fin (m + 1) → Set 𝓧) (ω : ℕ → 𝓧) :
    ω ∈ pathRectangle m A ↔ ∀ i : Fin (m + 1), ω i.1 ∈ A i := Iff.rfl

private theorem pathRectangle_zero_eq_preimage (A : Fin 1 → Set 𝓧) :
    pathRectangle 0 A = pathCoord 0 ⁻¹' A 0 := by
  ext ω; exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

private theorem pathRectangle_succ_eq_inter (m : ℕ) (A : Fin (m + 2) → Set 𝓧) :
    pathRectangle (m + 1) A = pathCoord 0 ⁻¹' A 0 ∩ shift 𝓧 ⁻¹' pathRectangle m (Fin.tail A) := by
  ext ω; simp only [mem_pathRectangle_iff, mem_inter_iff, mem_preimage, pathCoord_apply,
    shift_apply]; rw [Fin.forall_fin_succ]
  exact and_congr Iff.rfl (forall_congr' fun j ↦ by simp only [Fin.val_succ, Fin.tail])

@[fun_prop]
theorem measurable_pathCoord [MeasurableSpace 𝓧] (n : ℕ) :
    Measurable (pathCoord (𝓧 := 𝓧) n) := measurable_pi_apply n

@[measurability]
theorem measurableSet_pathRectangle [MeasurableSpace 𝓧] {m : ℕ} {A : Fin (m + 1) → Set 𝓧}
    (hA : ∀ i, MeasurableSet (A i)) : MeasurableSet (pathRectangle m A) := by
  rw [pathRectangle, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ (hA i).preimage (measurable_pi_apply i.1)

theorem birkhoffAverage_shift_pathCoord_zero (f : 𝓧 → ℝ) (n : ℕ) (ω : ℕ → 𝓧) :
    birkhoffAverage ℝ (shift 𝓧) (f ∘ pathCoord 0) n ω =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Function.comp_apply,
    pathCoord_shift_iterate_apply, Nat.zero_add]

end PathSpace

section CanonicalMarkovChain

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Recursive kernel integral tail for evaluating a finite-dimensional rectangle from `x`. -/
noncomputable def iteratedKernelFrom (T : Kernel 𝓧 𝓧) :
    (m : ℕ) → (Fin (m + 1) → Set 𝓧) → 𝓧 → ℝ≥0∞
  | 0, A, x => T x (A 0)
  | m + 1, A, x => ∫⁻ y in A 0, iteratedKernelFrom T m (Fin.tail A) y ∂T x

theorem iteratedKernelFrom_zero (T : Kernel 𝓧 𝓧) (A : Fin 1 → Set 𝓧) (x : 𝓧) :
    iteratedKernelFrom T 0 A x = T x (A 0) := rfl

theorem iteratedKernelFrom_succ (T : Kernel 𝓧 𝓧) (m : ℕ) (A : Fin (m + 2) → Set 𝓧) (x : 𝓧) :
    iteratedKernelFrom T (m + 1) A x =
      ∫⁻ y in A 0, iteratedKernelFrom T m (Fin.tail A) y ∂T x := rfl

/-- Backward iterated kernel integral `∫_{A_0} ⋯ ∫_{A_m} T(dx_m | x_{m-1}) ⋯ μ(dx_0)`. -/
noncomputable def iteratedKernelRect (T : Kernel 𝓧 𝓧) (μ : Measure 𝓧) :
    (m : ℕ) → (Fin (m + 1) → Set 𝓧) → ℝ≥0∞
  | 0, A => μ (A 0)
  | m + 1, A => ∫⁻ x in A 0, iteratedKernelFrom T m (Fin.tail A) x ∂μ

theorem iteratedKernelRect_zero (T : Kernel 𝓧 𝓧) (μ : Measure 𝓧) (A : Fin 1 → Set 𝓧) :
    iteratedKernelRect T μ 0 A = μ (A 0) := rfl

theorem iteratedKernelRect_succ (T : Kernel 𝓧 𝓧) (μ : Measure 𝓧) (m : ℕ)
    (A : Fin (m + 2) → Set 𝓧) : iteratedKernelRect T μ (m + 1) A =
    ∫⁻ x in A 0, iteratedKernelFrom T m (Fin.tail A) x ∂μ := rfl

theorem iteratedKernelRect_kernel (T : Kernel 𝓧 𝓧) (x : 𝓧) (m : ℕ) (A : Fin (m + 1) → Set 𝓧) :
    iteratedKernelRect T (T x) m A = iteratedKernelFrom T m A x := by cases m <;> rfl

private theorem markovChainLaw_dirac_inter_shift (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (x : 𝓧) {A₀ : Set 𝓧} (hA₀ : MeasurableSet A₀) {B : Set (ℕ → 𝓧)} (hB : MeasurableSet B) :
    markovChainLaw (Measure.dirac x) T (pathCoord 0 ⁻¹' A₀ ∩ shift 𝓧 ⁻¹' B) =
      A₀.indicator (fun z ↦ markovChainLaw (T z) T B) x := by
  by_cases hx : x ∈ A₀
  · rw [indicator_of_mem hx]
    have hH : MeasurableSet (pathCoord (𝓧 := 𝓧) 0 ⁻¹' A₀) := hA₀.preimage (measurable_pathCoord 0)
    have hcomp0 : (markovChainLaw (Measure.dirac x) T) (pathCoord 0 ⁻¹' A₀)ᶜ = 0 := by
      rw [← preimage_compl, ← Measure.map_apply (measurable_pathCoord 0) hA₀.compl]
      change ((markovChainLaw (Measure.dirac x) T).map (fun ω ↦ ω 0)) A₀ᶜ = 0
      rw [markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hA₀.compl, indicator_of_notMem]
      simp [hx]
    have hsplit := measure_inter_add_sdiff (μ := markovChainLaw (Measure.dirac x) T)
      (shift 𝓧 ⁻¹' B) hH
    have hdiff0 : (markovChainLaw (Measure.dirac x) T) (shift 𝓧 ⁻¹' B \ pathCoord 0 ⁻¹' A₀) =
        0 := measure_mono_null (fun _ h ↦ h.2) hcomp0
    rw [hdiff0, add_zero, Set.inter_comm] at hsplit
    rw [hsplit, ← Measure.map_apply measurable_shift hB]
    simpa only [Function.iterate_one, pow_one, Measure.dirac_bind T.measurable] using
      congrArg (fun ν : Measure (ℕ → 𝓧) ↦ ν B)
        (Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) T 1)
  · rw [indicator_of_notMem hx]
    refine le_antisymm ((measure_mono Set.inter_subset_left).trans_eq ?_) zero_le
    rw [← Measure.map_apply (measurable_pathCoord 0) hA₀]
    change ((markovChainLaw (Measure.dirac x) T).map (fun ω ↦ ω 0)) A₀ = 0
    rw [markovChainLaw_map_eval_zero]; simp [Measure.dirac_apply' _ hA₀, hx]

/-- Evaluation of `markovChainLaw μ T` on every measurable rectangle `pathRectangle m A`. -/
theorem markovChainLaw_pathRectangle (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (μ : Measure 𝓧)
    (m : ℕ) (A : Fin (m + 1) → Set 𝓧) (hA : ∀ i, MeasurableSet (A i)) :
    markovChainLaw μ T (pathRectangle m A) = iteratedKernelRect T μ m A := by
  induction m generalizing μ with
  | zero =>
    rw [pathRectangle_zero_eq_preimage, iteratedKernelRect_zero,
      ← Measure.map_apply (measurable_pathCoord 0) (hA 0)]
    exact congrArg (fun ν : Measure 𝓧 ↦ ν (A 0)) (markovChainLaw_map_eval_zero μ T)
  | succ m ih =>
    have hrect : MeasurableSet (pathRectangle m (Fin.tail A)) :=
      measurableSet_pathRectangle fun i ↦ hA i.succ
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply (measurableSet_pathRectangle hA) T.markovChainKernel.aemeasurable]
    have hcongr : ∀ x : 𝓧, T.markovChainKernel x (pathRectangle (m + 1) A) =
        (A 0).indicator (iteratedKernelFrom T m (Fin.tail A)) x := fun x ↦ by
      rw [Kernel.markovChainKernel_apply, pathRectangle_succ_eq_inter,
        markovChainLaw_dirac_inter_shift T x (hA 0) hrect]
      by_cases hx : x ∈ A 0
      · rw [indicator_of_mem hx, indicator_of_mem hx,
          ih (T x) (Fin.tail A) fun i ↦ hA i.succ, iteratedKernelRect_kernel]
      · simp [indicator_of_notMem hx]
    rw [lintegral_congr hcongr, lintegral_indicator (hA 0), iteratedKernelRect_succ]

private theorem squareCylinders_measurable_eq_pathRectangle :
    squareCylinders (fun _ : ℕ ↦ {s : Set 𝓧 | MeasurableSet s}) =
      {R : Set (ℕ → 𝓧) | ∃ (m : ℕ) (A : Fin (m + 1) → Set 𝓧),
        (∀ i, MeasurableSet (A i)) ∧ R = pathRectangle m A} := by
  ext R; constructor
  · rintro ⟨s, t, ht, rfl⟩
    refine ⟨s.sup id, fun i ↦ if i.1 ∈ s then t i.1 else Set.univ, fun i ↦ ?_, ?_⟩
    · dsimp only; split_ifs; exacts [ht i.1 (Set.mem_univ _), MeasurableSet.univ]
    · ext ω; simp only [Set.mem_pi, Finset.mem_coe, mem_pathRectangle_iff]; exact
        ⟨fun h i ↦ by split_ifs with hi; exacts [h i.1 hi, Set.mem_univ _],
         fun h k hk ↦ by simpa [hk] using h ⟨k, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩⟩
  · rintro ⟨m, A, hA, rfl⟩
    refine ⟨Finset.range (m + 1), fun k ↦ if hk : k < m + 1 then A ⟨k, hk⟩ else Set.univ,
      fun k _ ↦ by dsimp only; split_ifs with hk; exacts [hA ⟨k, hk⟩, MeasurableSet.univ], ?_⟩
    ext ω; simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_pathRectangle_iff]; exact
      ⟨fun h k hk ↦ by split_ifs; exact h ⟨k, hk⟩,
       fun h i ↦ by have hi := h i.1 i.isLt; split_ifs at hi; exacts [hi, absurd i.isLt ‹_›]⟩

/-- **Uniqueness of the canonical Markov chain law**: any probability measure on `ℕ → 𝓧`
assigning `iteratedKernelRect T μ m A` to every measurable rectangle equals `markovChainLaw μ T`. -/
theorem eq_markovChainLaw_of_pathRectangle (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] (P : Measure (ℕ → 𝓧)) [IsProbabilityMeasure P]
    (hP : ∀ (m : ℕ) (A : Fin (m + 1) → Set 𝓧), (∀ i, MeasurableSet (A i)) →
      P (pathRectangle m A) = iteratedKernelRect T μ m A) : P = markovChainLaw μ T := by
  let C : Set (Set (ℕ → 𝓧)) := squareCylinders fun _ : ℕ ↦ {s : Set 𝓧 | MeasurableSet s}
  refine ext_of_generate_finite C generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ _ hS _ hT _ ↦ hS.inter hT) fun _ ↦ MeasurableSet.univ)
    (fun R hR ↦ ?_) (by simp)
  dsimp only [C] at hR; rw [squareCylinders_measurable_eq_pathRectangle] at hR
  obtain ⟨m, A, hA, rfl⟩ := hR; rw [hP m A hA, markovChainLaw_pathRectangle T μ m A hA]

/-- Measurability of `x ↦ markovChainLaw (Measure.dirac x) T B` for measurable `B`. -/
@[scoped fun_prop]
theorem measurable_markovChainLaw_dirac_apply (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {B : Set (ℕ → 𝓧)} (hB : MeasurableSet B) :
    Measurable fun x : 𝓧 ↦ markovChainLaw (Measure.dirac x) T B := by
  rw [show (fun x : 𝓧 ↦ markovChainLaw (Measure.dirac x) T B) =
    fun x : 𝓧 ↦ T.markovChainKernel x B from by ext x; rw [Kernel.markovChainKernel_apply]]
  exact T.markovChainKernel.measurable_coe hB

/-- Measurability of `x ↦ (markovChainLaw (Measure.dirac x) T).real B` for measurable `B`. -/
@[scoped fun_prop]
theorem measurable_markovChainLaw_dirac_real_apply (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {B : Set (ℕ → 𝓧)} (hB : MeasurableSet B) :
    Measurable fun x : 𝓧 ↦ (markovChainLaw (Measure.dirac x) T).real B :=
  (measurable_markovChainLaw_dirac_apply T hB).ennreal_toReal

/-- Mixture representation `(markovChainLaw μ T) B = ∫⁻ x, markovChainLaw (dirac x) T B ∂μ`. -/
theorem markovChainLaw_apply_eq_lintegral_dirac (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (μ : Measure 𝓧) {B : Set (ℕ → 𝓧)} (hB : MeasurableSet B) :
    markovChainLaw μ T B = ∫⁻ x, markovChainLaw (Measure.dirac x) T B ∂μ := by
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hB T.markovChainKernel.aemeasurable]
  exact lintegral_congr fun x ↦ by rw [Kernel.markovChainKernel_apply]

/-- Bochner mixture representation `(markovChainLaw μ T).real B = ∫ x, (ℙ_x).real B ∂μ`. -/
theorem markovChainLaw_real_apply_eq_integral_dirac (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (μ : Measure 𝓧) {B : Set (ℕ → 𝓧)} (hB : MeasurableSet B) :
    (markovChainLaw μ T).real B = ∫ x, (markovChainLaw (Measure.dirac x) T).real B ∂μ := by
  rw [Measure.real, markovChainLaw_apply_eq_lintegral_dirac T μ hB,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (measurable_markovChainLaw_dirac_real_apply T hB).aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun x ↦ (ofReal_measureReal).symm)

/-- **Markov property** of the canonical chain for bounded measurable path observables `F`. -/
theorem condExp_shift_iterate_markovChainLaw_of_bounded (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (m : ℕ) {F : (ℕ → 𝓧) → ℝ} (hF : Measurable F)
    (hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C) :
    (markovChainLaw μ T)[F ∘ (shift 𝓧)^[m] | Filtration.piLE m] =ᵐ[markovChainLaw μ T]
      fun ω ↦ ∫ ω', F ω' ∂markovChainLaw (Measure.dirac (ω m)) T :=
  let ⟨C, hC⟩ := hF_bdd
  Measure.condExp_shift_iterate_markovChainLaw μ T m <| (integrable_const C).mono'
    hF.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using hC ω)

/-- The time-`n` marginal law of `markovChainLaw μ T` is `(T ^ n) ∘ₘ μ`. -/
theorem markovChainLaw_map_pathCoord (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (μ : Measure 𝓧)
    (n : ℕ) : (markovChainLaw μ T).map (pathCoord n) = (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ :=
  Measure.markovChainLaw_map_eval μ T n

/-- Starting from an invariant probability measure `π` makes `shift 𝓧` measure-preserving. -/
theorem measurePreserving_shift_markovChainLaw_invariant (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) :
    MeasurePreserving (shift 𝓧) (markovChainLaw π T) (markovChainLaw π T) :=
  hπ.measurePreserving_shift_markovChainLaw

end CanonicalMarkovChain

/-! ### Invariant Events and Birkhoff's Pointwise and `L^r` Ergodic Theorems -/

section ErgodicAndBirkhoff

private theorem birkhoffAverage_real_apply {𝓩 : Type*} (ϑ : 𝓩 → 𝓩) (F : 𝓩 → ℝ) (n : ℕ) (z : 𝓩) :
    birkhoffAverage ℝ ϑ F n z = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F (ϑ^[k] z) := rfl

private theorem eLpNorm_toReal_rpow_eq_integral_abs_rpow {𝓩 : Type*} [MeasurableSpace 𝓩]
    {P : Measure 𝓩} {u : 𝓩 → ℝ} {r : ℝ} (hr : 0 < r) (hu : MemLp u (ENNReal.ofReal r) P) :
    ∫ z, |u z| ^ r ∂P = ((eLpNorm u (ENNReal.ofReal r) P).toReal) ^ r := by
  rw [hu.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]
  have hint_nn : 0 ≤ ∫ z, |u z| ^ r ∂P := integral_nonneg fun _ ↦ by positivity
  simp only [Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn r⁻¹), ← Real.rpow_mul hint_nn,
    inv_mul_cancel₀ hr.ne', Real.rpow_one]

private theorem tendsto_integral_abs_rpow_of_tendsto_eLpNorm {𝓩 : Type*} [MeasurableSpace 𝓩]
    {P : Measure 𝓩} {u : ℕ → 𝓩 → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal r) P)
    (htend : Tendsto (fun n ↦ eLpNorm (u n) (ENNReal.ofReal r) P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, |u n z| ^ r ∂P) atTop (𝓝 0) := by
  have hrpow := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend).rpow_const (Or.inr hr.le)
  rw [ENNReal.toReal_zero, Real.zero_rpow hr.ne'] at hrpow
  exact hrpow.congr fun n ↦ (eLpNorm_toReal_rpow_eq_integral_abs_rpow hr (hu n)).symm

private theorem tendsto_eLpNorm_of_tendsto_integral_abs_rpow {𝓩 : Type*} [MeasurableSpace 𝓩]
    {P : Measure 𝓩} {u : ℕ → 𝓩 → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal r) P)
    (htend : Tendsto (fun n ↦ ∫ z, |u n z| ^ r ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (u n) (ENNReal.ofReal r) P) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n ↦ ENNReal.ofReal ((∫ z, |u n z| ^ r ∂P) ^ r⁻¹)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (inv_ne_zero hr.ne')] using
      ENNReal.tendsto_ofReal (htend.rpow_const (Or.inr (inv_nonneg.mpr hr.le)))
  refine hrpow.congr fun n ↦ ?_
  rw [(hu n).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  simp only [Real.norm_eq_abs]

private lemma memLp_birkhoffAverage {𝓩 : Type*} [MeasurableSpace 𝓩] {P : Measure 𝓩}
    {ϑ : 𝓩 → 𝓩} (hϑ : MeasurePreserving ϑ P P) {p : ℝ≥0∞} {F : 𝓩 → ℝ}
    (hF : MemLp F p P) (n : ℕ) : MemLp (birkhoffAverage ℝ ϑ F n) p P := by
  rw [show birkhoffAverage ℝ ϑ F n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, F ∘ ϑ^[k] from by
    ext z; simp [birkhoffAverage, birkhoffSum]]
  suffices MemLp (∑ k ∈ Finset.range n, F ∘ ϑ^[k]) p P from this.const_smul _
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]; refine ih.add ?_
    rw [memLp_iff, eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (hϑ.iterate k)]
    exact hF.eLpNorm_lt_top

section ProbabilitySpace

variable {𝓩 : Type*} [MeasurableSpace 𝓩] {P : Measure 𝓩} [IsProbabilityMeasure P]

/-- On a probability space, `ϑ` is ergodic iff every strictly invariant measurable set has
measure `0` or `1`. -/
theorem ergodic_iff_strictInvariant_zero_or_one {ϑ : 𝓩 → 𝓩} (hϑ : MeasurePreserving ϑ P P) :
    Ergodic ϑ P ↔ ∀ B : Set 𝓩, MeasurableSet B → ϑ ⁻¹' B = B → P B = 0 ∨ P B = 1 := by
  refine ⟨fun h B hB hinv ↦ h.prob_eq_zero_or_one hB.nullMeasurableSet (by simp [hinv]),
    fun H ↦ Ergodic.of_preimage_eq hϑ fun B hB hinv ↦ ?_⟩
  rcases H B hB hinv with h0 | h1
  · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr h0))
  · exact eventuallyEmptyOrUniv_iff'.mpr
      (Or.inr (ae_eq_univ.mpr ((prob_compl_eq_zero_iff hB).mpr h1)))

/-- **Birkhoff's pointwise ergodic theorem**. -/
theorem birkhoff_ae_tendsto_condExp {ϑ : 𝓩 → 𝓩} (hϑ : MeasurePreserving ϑ P P)
    {F : 𝓩 → ℝ} (hF : Integrable F P) : ∀ᵐ z ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, F (ϑ^[k] z)) atTop (𝓝 (P[F | MeasurableSpace.invariants ϑ] z)) :=
  hϑ.ae_tendsto_bochner_birkhoffAverage_condExp hF

/-- **Birkhoff's `L¹` ergodic theorem**. -/
theorem birkhoff_tendsto_integral_abs_sub_condExp {ϑ : 𝓩 → 𝓩} (hϑ : MeasurePreserving ϑ P P)
    {F : 𝓩 → ℝ} (hF : Integrable F P) : Tendsto (fun n : ℕ ↦ ∫ z, |(n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, F (ϑ^[k] z) - P[F | MeasurableSpace.invariants ϑ] z| ∂P) atTop (𝓝 0) :=
  by simpa only [birkhoffAverage_real_apply, Real.norm_eq_abs] using
    hϑ.tendsto_integral_norm_birkhoffAverage_sub_condExp hF

/-- **Birkhoff's pointwise ergodic theorem (ergodic case)**. -/
theorem birkhoff_ergodic_ae_tendsto_integral {ϑ : 𝓩 → 𝓩} (hϑ : Ergodic ϑ P)
    {F : 𝓩 → ℝ} (hF : Integrable F P) : ∀ᵐ z ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, F (ϑ^[k] z)) atTop (𝓝 (∫ z', F z' ∂P)) :=
  hϑ.ae_tendsto_bochner_birkhoffAverage_integral hF

/-- **Birkhoff's `L¹` ergodic theorem (ergodic case)**. -/
theorem birkhoff_ergodic_tendsto_integral_abs_sub_integral {ϑ : 𝓩 → 𝓩} (hϑ : Ergodic ϑ P)
    {F : 𝓩 → ℝ} (hF : Integrable F P) : Tendsto (fun n : ℕ ↦ ∫ z, |(n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, F (ϑ^[k] z) - ∫ z', F z' ∂P| ∂P) atTop (𝓝 0) := by
  simpa only [birkhoffAverage_real_apply, Real.norm_eq_abs] using
    hϑ.tendsto_integral_norm_birkhoffAverage_sub_integral hF

/-- **Birkhoff's `L^r` mean ergodic theorem** (`1 ≤ r < ∞`) in `eLpNorm` form. -/
theorem birkhoff_tendsto_eLpNorm_sub_condExp {ϑ : 𝓩 → 𝓩} (hϑ : MeasurePreserving ϑ P P)
    {r : ℝ} (hr : 1 ≤ r) {F : 𝓩 → ℝ} (hF : MemLp F (ENNReal.ofReal r) P) : Tendsto (fun n ↦
      eLpNorm (birkhoffAverage ℝ ϑ F n - P[F | MeasurableSpace.invariants ϑ])
        (ENNReal.ofReal r) P) atTop (𝓝 0) :=
  hϑ.tendsto_eLpNorm_bochner_birkhoffAverage_sub_condExp
    (ENNReal.one_le_ofReal.mpr hr) ENNReal.ofReal_ne_top hF

/-- **Birkhoff's `L^r` mean ergodic theorem (ergodic case)** in `eLpNorm` form. -/
theorem birkhoff_ergodic_tendsto_eLpNorm_sub_integral {ϑ : 𝓩 → 𝓩} (hϑ : Ergodic ϑ P)
    {r : ℝ} (hr : 1 ≤ r) {F : 𝓩 → ℝ} (hF : MemLp F (ENNReal.ofReal r) P) : Tendsto (fun n ↦
      eLpNorm (birkhoffAverage ℝ ϑ F n - fun _ ↦ ∫ z', F z' ∂P) (ENNReal.ofReal r) P) atTop
      (𝓝 0) := by
  have hce : P[F | MeasurableSpace.invariants ϑ] =ᵐ[P] Function.const 𝓩 (∫ z', F z' ∂P) := by
    simpa only [average_eq_integral] using
      hϑ.condExp_invariants_bochner_ae_eq_average (hF.integrable (ENNReal.one_le_ofReal.mpr hr))
  refine (birkhoff_tendsto_eLpNorm_sub_condExp hϑ.toMeasurePreserving hr hF).congr fun n ↦
    eLpNorm_congr_ae ?_
  filter_upwards [hce] with z hcz
  simp only [Pi.sub_apply, Function.const_apply] at hcz ⊢; rw [hcz]

/-- **Birkhoff's `L^r` mean ergodic theorem (ergodic case)** as convergence of `∫ |avg - ∫ F|^r`. -/
theorem birkhoff_ergodic_tendsto_integral_rpow {ϑ : 𝓩 → 𝓩} (hϑ : Ergodic ϑ P)
    {r : ℝ} (hr : 1 ≤ r) {F : 𝓩 → ℝ} (hF : MemLp F (ENNReal.ofReal r) P) : Tendsto (fun (n : ℕ) ↦
      ∫ z, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F (ϑ^[k] z) - ∫ z', F z' ∂P| ^ r ∂P) atTop
      (𝓝 0) :=
  (tendsto_integral_abs_rpow_of_tendsto_eLpNorm (zero_lt_one.trans_le hr)
    (fun n ↦ (memLp_birkhoffAverage hϑ.toMeasurePreserving hF n).sub (memLp_const _))
    (birkhoff_ergodic_tendsto_eLpNorm_sub_integral hϑ hr hF)).congr fun _ ↦ rfl

end ProbabilitySpace

end ErgodicAndBirkhoff

/-! ### Strict Shift-Invariance of Cesàro Convergence Sets -/

section CesaroInvariant

variable {𝓧 : Type*}

/-- The event `{ω | n⁻¹ ∑_{k<n} f(ω k) → L}` on path space `ℕ → 𝓧`. -/
def cesaroConvSet (f : 𝓧 → ℝ) (L : ℝ) : Set (ℕ → 𝓧) :=
  {ω : ℕ → 𝓧 | Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (𝓝 L)}

theorem cesaroConvSet_def (f : 𝓧 → ℝ) (L : ℝ) : cesaroConvSet f L =
    {ω : ℕ → 𝓧 | Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (𝓝 L)} :=
  rfl

@[simp, grind =]
theorem mem_cesaroConvSet_iff (f : 𝓧 → ℝ) (L : ℝ) (ω : ℕ → 𝓧) : ω ∈ cesaroConvSet f L ↔
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (𝓝 L) := Iff.rfl

/-- Measurability of `cesaroConvSet f L` for any measurable observable `f : 𝓧 → ℝ`. -/
@[measurability]
theorem measurableSet_cesaroConvSet [MeasurableSpace 𝓧] {f : 𝓧 → ℝ} (hf : Measurable f)
    (L : ℝ) : MeasurableSet (cesaroConvSet f L) :=
  measurableSet_tendsto (𝓝 L) fun _ ↦
    measurable_const.mul (Finset.measurable_fun_sum _ fun k _ ↦ hf.comp (measurable_pi_apply k))

/-- **Strict shift invariance of Cesàro convergence sets**: `(shift 𝓧) ⁻¹' cesaroConvSet f L`
equals `cesaroConvSet f L` as sets. -/
theorem preimage_shift_cesaroConvSet (f : 𝓧 → ℝ) (L : ℝ) :
    shift 𝓧 ⁻¹' cesaroConvSet f L = cesaroConvSet f L := by
  ext ω; simp only [mem_preimage, mem_cesaroConvSet_iff, shift_apply]
  let A : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)
  let B : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω (k + 1))
  change Tendsto B atTop (𝓝 L) ↔ Tendsto A atTop (𝓝 L)
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnat1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := hnat.atTop_add tendsto_const_nhds
  have hratio1_base : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hnat)
  have hratio1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) :=
    hratio1_base.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp)
  have hratio2_base : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hnat1)
  have hratio2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    hratio2_base.congr fun n ↦ by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
  have hvan1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * f (ω 0)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hnat).mul_const (f (ω 0))
  have hvan2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * f (ω 0)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hnat1).mul_const (f (ω 0))
  have hstep : ∀ n : ℕ, 1 ≤ n → A (n + 1) = ((n : ℝ) + 1)⁻¹ * f (ω 0) +
      ((n : ℝ) / ((n : ℝ) + 1)) * B n := fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [A, B, Finset.sum_range_succ']; push_cast; field_simp [hn0, hn1]; ring
  constructor
  · intro hB; rw [← tendsto_add_atTop_iff_nat 1]
    exact (by simpa only [zero_add, one_mul] using hvan2.add (hratio2.mul hB) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * f (ω 0) + ((n : ℝ) / ((n : ℝ) + 1)) * B n)
        atTop (𝓝 L)).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hstep n hn).symm)
  · intro hA
    refine (by simpa only [one_mul, sub_zero] using
      (hratio1.mul ((tendsto_add_atTop_iff_nat 1).mpr hA)).sub hvan1 :
      Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) * A (n + 1) - (n : ℝ)⁻¹ * f (ω 0))
        atTop (𝓝 L)).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hstep n hn]; field_simp [hn0, hn1]; ring

end CesaroInvariant

/-! ### Ergodicity and Laws of Large Numbers via Pointwise Convergence -/

section Helpers

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem abs_integral_sub_integral_le_two_mul_supTVDist {α β : Measure 𝓧}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] {φ : 𝓧 → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ x, |φ x| ≤ C) : |∫ x, φ x ∂α - ∫ x, φ x ∂β| ≤ 2 * C * supTVDist α β := by
  set s : SignedMeasure 𝓧 := α.toSignedMeasure - β.toSignedMeasure
  have hs0 : s Set.univ = 0 := by rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]; simp
  set p := s.toJordanDecomposition.posPart; set q := s.toJordanDecomposition.negPart
  have hadd : α + q = β + p := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp <| by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    exact (sub_eq_sub_iff_add_eq_add.mp s.toSignedMeasure_toJordanDecomposition.symm).trans
      (add_comm _ _)
  have hint : ∀ (ν : Measure 𝓧) [IsFiniteMeasure ν], Integrable φ ν := fun ν _ ↦
    (integrable_const C).mono' hφ.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)
  have hsum : ∫ x, φ x ∂α + ∫ x, φ x ∂q = ∫ x, φ x ∂β + ∫ x, φ x ∂p := by
    rw [← integral_add_measure (hint α) (hint q), hadd, integral_add_measure (hint β) (hint p)]
  have hbd : ∀ (ν : Measure 𝓧) [IsFiniteMeasure ν],
      ν.real Set.univ = supTVDist α β → |∫ x, φ x ∂ν| ≤ C * supTVDist α β := fun ν _ hm ↦
    abs_integral_le_integral_abs.trans <| (integral_mono (hint ν).abs (integrable_const C)
      hC).trans_eq (by rw [integral_const, smul_eq_mul, hm, mul_comm])
  have hp_bd := hbd p ((posPart_real_univ_eq_signedSupNorm hs0).trans
    (supTVDist_eq_signedSupNorm_sub α β).symm)
  have hq_bd := hbd q ((negPart_real_univ_eq_signedSupNorm hs0).trans
    (supTVDist_eq_signedSupNorm_sub α β).symm)
  rw [show ∫ x, φ x ∂α - ∫ x, φ x ∂β = ∫ x, φ x ∂p - ∫ x, φ x ∂q by linarith]
  exact (abs_sub _ _).trans (by linarith)

private theorem abs_measureReal_sub_le_measureReal_symmDiff {𝓩 : Type*} [MeasurableSpace 𝓩]
    {P : Measure 𝓩} [IsFiniteMeasure P] {S T : Set 𝓩} :
    |P.real S - P.real T| ≤ P.real (S ∆ T) := by
  classical
  have hST : P.real S - P.real T ≤ P.real (S ∆ T) := sub_le_iff_le_add'.mpr <|
    (measureReal_mono (fun x hx ↦ if hxT : x ∈ T then Or.inl hxT else Or.inr ⟨hx, hxT⟩)).trans <|
      (measureReal_union_le T (S \ T)).trans <|
        add_le_add le_rfl (measureReal_mono subset_union_left)
  have hTS : P.real T - P.real S ≤ P.real (S ∆ T) := sub_le_iff_le_add'.mpr <|
    (measureReal_mono (fun x hx ↦ if hxS : x ∈ S then Or.inl hxS else Or.inr ⟨hx, hxS⟩)).trans <|
      (measureReal_union_le S (T \ S)).trans <|
        add_le_add le_rfl (measureReal_mono subset_union_right)
  exact abs_le.mpr ⟨by linarith, hST⟩

private lemma measurable_cesaro_sub {f : 𝓧 → ℝ} (hf_meas : Measurable f) (n : ℕ) (L : ℝ) :
    Measurable fun ω : ℕ → 𝓧 ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - L :=
  (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ ↦
    hf_meas.comp (measurable_pi_apply k))).sub measurable_const

omit [MeasurableSpace 𝓧] in
private lemma abs_cesaro_le_of_bdd {f : 𝓧 → ℝ} {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C)
    (hC_nn : 0 ≤ C) (n : ℕ) (ω : ℕ → 𝓧) :
    |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)| ≤ C := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using hC_nn
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ hf_bdd (ω k))) (by positivity)).trans_eq
      (by simp [hn_pos.ne'])

private lemma memLp_cesaro_sub_of_bounded {P : Measure (ℕ → 𝓧)} [IsProbabilityMeasure P]
    {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C)
    (L r : ℝ) (n : ℕ) :
    MemLp (fun ω : ℕ → 𝓧 ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - L)
      (ENNReal.ofReal r) P :=
  MemLp.of_bound (measurable_cesaro_sub hf_meas n L).aestronglyMeasurable
    (max C 0 + |L|) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (abs_cesaro_le_of_bdd
        (fun x ↦ (hf_bdd x).trans (le_max_left C 0)) (le_max_right C 0) n ω) le_rfl))

private theorem pointwise_tendsto_of_UR {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π) :
    ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) :=
  fun x ↦ by
    simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable] using
      (tendsto_supTVDist_and_unique_of_UR hπ hU hR).1 (Measure.dirac x) inferInstance

end Helpers

section ErgodicityOfChain

variable {𝓧 : Type*} [MeasurableSpace 𝓧]
variable (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]

private theorem tendsto_measureReal_inter_shift_of_pointwise
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    {m : ℕ} {A B : Set (ℕ → 𝓧)} (hA : MeasurableSet[Filtration.piLE m] A)
    (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ (markovChainLaw π T).real (A ∩ (shift 𝓧)^[n] ⁻¹' B))
      atTop (𝓝 ((markovChainLaw π T).real A * (markovChainLaw π T).real B)) := by
  set P := markovChainLaw π T
  set g : 𝓧 → ℝ := fun x ↦ (markovChainLaw (Measure.dirac x) T).real B
  have hg_meas : Measurable g := measurable_markovChainLaw_dirac_real_apply T hB
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun _ ↦
    (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  have hg_int : ∫ x, g x ∂π = P.real B :=
    (markovChainLaw_real_apply_eq_integral_dirac T π hB).symm
  set h : ℕ → 𝓧 → ℝ := fun k x ↦ ∫ y, g y ∂((T ^ k : Kernel 𝓧 𝓧) x)
  have hh_bdd : ∀ k x, |h k x| ≤ 1 := fun k x ↦ by
    have hint : Integrable g ((T ^ k : Kernel 𝓧 𝓧) x) := (integrable_const (1 : ℝ)).mono'
      hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hg_bdd y)
    exact abs_integral_le_integral_abs.trans <|
      (integral_mono hint.abs (integrable_const 1) hg_bdd).trans_eq (by simp)
  have hstep_eq : ∀ n : ℕ, m ≤ n →
      P.real (A ∩ (shift 𝓧)^[n] ⁻¹' B) = ∫ ω in A, h (n - m) (ω m) ∂P := fun n hmn ↦ by
    classical
    set k := n - m; have hkn : k + m = n := Nat.sub_add_cancel hmn
    set F : (ℕ → 𝓧) → ℝ := ((shift 𝓧)^[k] ⁻¹' B).indicator fun _ ↦ (1 : ℝ)
    have hcomp : F ∘ (shift 𝓧)^[m] = ((shift 𝓧)^[n] ⁻¹' B).indicator fun _ ↦ (1 : ℝ) := by
      ext ω; dsimp only [F, Function.comp_apply]
      rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, Set.mem_preimage,
        ← Function.iterate_add_apply (shift 𝓧) k m ω, hkn]
    have hFm_int : Integrable (F ∘ (shift 𝓧)^[m]) P := by
      rw [hcomp]
      exact (integrable_const (1 : ℝ)).indicator (hB.preimage (measurable_shift_iterate n))
    have hmarkov := condExp_shift_iterate_markovChainLaw_of_bounded T π m
      (F := F) (measurable_const.indicator (hB.preimage (measurable_shift_iterate k)))
      ⟨1, fun ω ↦ by by_cases hω : ω ∈ (shift 𝓧)^[k] ⁻¹' B <;> simp [F, hω]⟩
    have hint_A : P.real (A ∩ (shift 𝓧)^[n] ⁻¹' B) =
        ∫ ω in A, (F ∘ (shift 𝓧)^[m]) ω ∂P := by
      rw [hcomp, integral_indicator (hB.preimage (measurable_shift_iterate n)),
        Measure.restrict_restrict (hB.preimage (measurable_shift_iterate n)),
        setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    have hdirac_eq : ∀ x : 𝓧,
        (∫ ω', F ω' ∂markovChainLaw (Measure.dirac x) T) = h k x := fun x ↦ by
      rw [integral_indicator (hB.preimage (measurable_shift_iterate k)), setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, ← Measure.map_apply (measurable_shift_iterate k) hB,
        Measure.markovChainLaw_map_shift_iterate,
        Measure.dirac_bind (T ^ k : Kernel 𝓧 𝓧).measurable]
      exact markovChainLaw_real_apply_eq_integral_dirac T ((T ^ k : Kernel 𝓧 𝓧) x) hB
    rw [hint_A, ← setIntegral_condExp (Filtration.le _ m) hFm_int hA]
    refine setIntegral_congr_ae (Filtration.le _ m A hA) ?_
    filter_upwards [hmarkov] with ω hω _; rw [hω, hdirac_eq]
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ ω in A, h (n - m) (ω m) ∂P)
      atTop (𝓝 (∫ _ω in A, P.real B ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hg_meas.stronglyMeasurable.integral_kernel.measurable.comp
        (measurable_pi_apply m)).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using hh_bdd (n - m) (ω m))
      (Eventually.of_forall fun ω ↦ ?_)
    have hpt : Tendsto (fun k ↦ h k (ω m)) atTop (𝓝 (P.real B)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (hconv (ω m)).const_mul 2)
      rw [Real.norm_eq_abs, ← hg_int]
      simpa only [mul_one] using abs_integral_sub_integral_le_two_mul_supTVDist hg_meas
        (C := 1) hg_bdd (α := (T ^ k : Kernel 𝓧 𝓧) (ω m)) (β := π)
    exact hpt.comp (tendsto_sub_atTop_nat m)
  rw [setIntegral_const, smul_eq_mul] at hlim_int
  exact hlim_int.congr' ((eventually_ge_atTop m).mono fun n hn ↦ (hstep_eq n hn).symm)

/-- **Ergodicity of the stationary canonical Markov chain** under pointwise convergence
`∀ x, supTVDist ((T ^ n) x) π → 0`. -/
theorem ergodic_shift_markovChainLaw_of_pointwise_tendsto (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) :
    Ergodic (shift 𝓧) (markovChainLaw π T) := by
  set P := markovChainLaw π T
  refine (ergodic_iff_strictInvariant_zero_or_one
    (measurePreserving_shift_markovChainLaw_invariant T hπ)).mpr fun B hB hB_inv ↦ ?_
  suffices hsq : P.real B = (P.real B) ^ 2 by
    rcases mul_eq_zero.mp (show P.real B * (1 - P.real B) = 0 by linarith) with h0 | h1
    · left; rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top P B)
    · right; rw [← ofReal_measureReal (μ := P) (s := B), show P.real B = 1 by linarith,
        ENNReal.ofReal_one]
  suffices hdiff : ∀ ε : ℝ, 0 < ε → |P.real B - (P.real B) ^ 2| ≤ 2 * ε by
    have hle : |P.real B - (P.real B) ^ 2| ≤ 0 := le_of_forall_pos_le_add fun δ hδ ↦ by
      simpa only [zero_add, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
        hdiff (δ / 2) (half_pos hδ)
    linarith [sub_eq_zero.mp (abs_nonpos_iff.mp hle)]
  intro ε hε
  obtain ⟨A, hA_cyl, hA_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := P)
    isSetRing_measurableCylinders ⟨{Set.univ}, countable_singleton _,
      Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm hB (ENNReal.ofReal_pos.mpr hε)
  have hA_real : P.real (A ∆ B) ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hA_lt.le
  rw [measurableCylinders_nat] at hA_cyl
  simp only [mem_iUnion, exists_prop, mem_singleton_iff] at hA_cyl
  obtain ⟨m, S, hS_meas, hA_eq⟩ := hA_cyl
  have hA_filt : MeasurableSet[Filtration.piLE m] A := by
    rw [hA_eq, Filtration.piLE_eq_comap_prefix]
    refine ⟨(fun (w : Fin (m + 1) → 𝓧) (j : ↥(Finset.Iic m)) ↦
      w ⟨j.1, Nat.lt_succ_of_le (Finset.mem_Iic.1 j.2)⟩) ⁻¹' S,
      hS_meas.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _), rfl⟩
  have hAB_eq : P.real (A ∩ B) = P.real A * P.real B :=
    tendsto_nhds_unique (tendsto_const_nhds (x := P.real (A ∩ B)))
      ((tendsto_measureReal_inter_shift_of_pointwise T hconv hA_filt hB).congr fun n ↦ by
        rw [Function.IsFixedPt.preimage_iterate hB_inv n])
  have hB_approx : |P.real B - P.real (A ∩ B)| ≤ P.real (A ∆ B) :=
    abs_measureReal_sub_le_measureReal_symmDiff.trans <| measureReal_mono fun ω hω ↦ by
      rcases hω with ⟨hωB, hωAB⟩ | ⟨⟨_, hωB⟩, hωnB⟩
      · exact Or.inr ⟨hωB, fun hωA ↦ hωAB ⟨hωA, hωB⟩⟩
      · exact False.elim (hωnB hωB)
  calc |P.real B - (P.real B) ^ 2|
      = |(P.real B - P.real (A ∩ B)) + (P.real A - P.real B) * P.real B| := by
        rw [hAB_eq]; ring_nf
    _ ≤ |P.real B - P.real (A ∩ B)| + |P.real A - P.real B| * P.real B :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg measureReal_nonneg])
    _ ≤ P.real (A ∆ B) + P.real (A ∆ B) * 1 := by
        gcongr; exacts [abs_measureReal_sub_le_measureReal_symmDiff, measureReal_le_one]
    _ ≤ ε + ε * 1 := by gcongr
    _ = 2 * ε := by ring

/-- **Ergodicity of the stationary canonical Markov chain** under `(U) + (R)`. -/
theorem ergodic_shift_markovChainLaw_of_UR (hπ : T.Invariant π) (hU : HasUniformOverlap T π)
    (hR : HasRegularisation T π) : Ergodic (shift 𝓧) (markovChainLaw π T) :=
  ergodic_shift_markovChainLaw_of_pointwise_tendsto T hπ (pointwise_tendsto_of_UR hπ hU hR)

end ErgodicityOfChain

/-! ### Strong Law of Large Numbers on Path Space and Arbitrary Realizations -/

section StrongLLN

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem exists_minorant_of_supTVDist_le {α π : Measure 𝓧}
    [IsProbabilityMeasure α] [IsProbabilityMeasure π] {ε : ℝ} (hdist : supTVDist α π ≤ ε) :
    ∃ σ : Measure 𝓧, σ ≤ α ∧ σ ≤ π ∧ 1 - ε ≤ σ.real Set.univ := by
  set s : SignedMeasure 𝓧 := α.toSignedMeasure - π.toSignedMeasure
  have hs0 : s Set.univ = 0 := by rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]; simp
  obtain ⟨E, hE, hs_pos, hs_neg, -, -, hE_val⟩ := exists_hahnSet_of_univ_eq_zero hs0
  have hE_eq : s E = supTVDist α π := hE_val.trans (supTVDist_eq_signedSupNorm_sub α π).symm
  refine ⟨α.restrict Eᶜ + π.restrict E, Measure.le_iff.mpr fun A hA ↦ ?_,
    Measure.le_iff.mpr fun A hA ↦ ?_, ?_⟩
  · rw [add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
    have hsAE := hs_pos (A ∩ E) (hA.inter hE) Set.inter_subset_right
    rw [Measure.toSignedMeasure_sub_apply (hA.inter hE)] at hsAE
    have hpi : π (A ∩ E) ≤ α (A ∩ E) := by
      rw [← ofReal_measureReal (μ := π), ← ofReal_measureReal (μ := α)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (add_le_add le_rfl hpi).trans_eq
      (by rw [add_comm, ← Set.sdiff_eq, measure_inter_add_sdiff A hE])
  · rw [add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
    have hsAEc := hs_neg (A ∩ Eᶜ) (hA.inter hE.compl) Set.inter_subset_right
    rw [Measure.toSignedMeasure_sub_apply (hA.inter hE.compl)] at hsAEc
    have hα : α (A ∩ Eᶜ) ≤ π (A ∩ Eᶜ) := by
      rw [← ofReal_measureReal (μ := α), ← ofReal_measureReal (μ := π)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (add_le_add hα le_rfl).trans_eq
      (by rw [add_comm, ← Set.sdiff_eq, measure_inter_add_sdiff A hE])
  · rw [Measure.real, add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    change α.real Eᶜ + π.real E ≥ 1 - ε
    have hcompl : α.real E + α.real Eᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl hE (μ := α)
    rw [Measure.toSignedMeasure_sub_apply hE] at hE_eq; linarith

variable (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]

/-- **Strong law of large numbers (almost sure convergence)** for any initial probability measure
`μ` and any `π`-integrable measurable observable `f`. -/
theorem ae_tendsto_cesaro_markovChainLaw_of_pointwise_tendsto (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f π) : ∀ᵐ ω ∂(markovChainLaw μ T),
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (𝓝 (∫ x, f x ∂π)) := by
  set L : ℝ := ∫ x, f x ∂π; set Γ : Set (ℕ → 𝓧) := cesaroConvSet f L
  have hΓ_meas : MeasurableSet Γ := measurableSet_cesaroConvSet hf_meas L
  have hF_int : Integrable (f ∘ pathCoord (𝓧 := 𝓧) 0) (markovChainLaw π T) := by
    refine (integrable_map_measure hf_meas.aestronglyMeasurable
      (measurable_pathCoord 0).aemeasurable).mp ?_
    rwa [markovChainLaw_map_pathCoord, pow_zero, Kernel.one_def, Measure.id_comp]
  have hF_eq_int : ∫ ω, (f ∘ pathCoord (𝓧 := 𝓧) 0) ω ∂(markovChainLaw π T) = L := by
    change ∫ ω, f (pathCoord (𝓧 := 𝓧) 0 ω) ∂(markovChainLaw π T) = L
    rw [← integral_map (measurable_pathCoord 0).aemeasurable hf_meas.aestronglyMeasurable,
      markovChainLaw_map_pathCoord, pow_zero, Kernel.one_def, Measure.id_comp]
  have hae_pi : ∀ᵐ ω ∂(markovChainLaw π T), ω ∈ Γ := by
    filter_upwards [birkhoff_ergodic_ae_tendsto_integral
      (ergodic_shift_markovChainLaw_of_pointwise_tendsto T hπ hconv) hF_int] with ω hω
    simp only [Function.comp_apply, pathCoord_shift_iterate_apply, Nat.zero_add] at hω
    rwa [mem_cesaroConvSet_iff, ← hF_eq_int]
  have hae_dirac : ∀ᵐ x ∂π, (markovChainLaw (Measure.dirac x) T) Γᶜ = 0 := by
    have hpi_compl : markovChainLaw π T Γᶜ = 0 := ae_iff.mp hae_pi
    rw [markovChainLaw_apply_eq_lintegral_dirac T π hΓ_meas.compl] at hpi_compl
    exact (lintegral_eq_zero_iff (measurable_markovChainLaw_dirac_apply T hΓ_meas.compl)).mp
      hpi_compl
  suffices hμ_ge : ∀ ε : ℝ, 0 < ε → ε < 1 → 1 - ε ≤ (markovChainLaw μ T).real Γ by
    have hreal1 : (markovChainLaw μ T).real Γ = 1 :=
      le_antisymm measureReal_le_one (le_of_forall_pos_le_add fun δ hδ ↦ by
        linarith [hμ_ge (min (δ / 2) (1 / 2)) (lt_min (half_pos hδ) (by norm_num))
          ((min_le_right _ _).trans_lt (by norm_num)), min_le_left (δ / 2) (1 / 2)])
    refine ae_iff.mpr ((prob_compl_eq_zero_iff hΓ_meas).mpr ?_)
    rw [← ofReal_measureReal (μ := markovChainLaw μ T) (s := Γ), hreal1, ENNReal.ofReal_one]
  intro ε hε₀ _
  obtain ⟨n₁, hn₁⟩ := ((tendsto_order.mp (tendsto_supTVDist_of_forall_pointwise μ hconv)).2
    ε hε₀).exists
  obtain ⟨σ, hσα, hσπ, hσ_mass⟩ := exists_minorant_of_supTVDist_le hn₁.le
  have hσ_ae : ∀ᵐ x ∂σ, (markovChainLaw (Measure.dirac x) T).real Γ = 1 := by
    filter_upwards [hae_dirac.filter_mono (ae_mono hσπ)] with x hx
    simp [Measure.real, (prob_compl_eq_zero_iff hΓ_meas).mp hx]
  have hα_int_le := integral_mono_measure hσα (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((integrable_const (1 : ℝ)).mono'
      (measurable_markovChainLaw_dirac_real_apply T hΓ_meas).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
  rw [integral_congr_ae hσ_ae, integral_const, smul_eq_mul, mul_one] at hα_int_le
  have hμ_eq_α : (markovChainLaw μ T).real Γ =
      (markovChainLaw ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ μ) T).real Γ := by
    have hpre : (shift 𝓧)^[n₁] ⁻¹' Γ = Γ :=
      Function.IsFixedPt.preimage_iterate (preimage_shift_cesaroConvSet f L) n₁
    rw [Measure.real]; nth_rw 1 [← hpre]
    rw [← Measure.map_apply (measurable_shift_iterate n₁) hΓ_meas,
      Measure.markovChainLaw_map_shift_iterate]; rfl
  rw [hμ_eq_α, markovChainLaw_real_apply_eq_integral_dirac T _ hΓ_meas]; linarith

/-- **Strong law of large numbers (`L^r` integral convergence for bounded observables)**. -/
theorem tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto
    (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) : Tendsto (fun (n : ℕ) ↦ ∫ ω,
      |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T))
      atTop (𝓝 0) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hf_int : Integrable f π := (integrable_const C).mono' hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hf_bdd x)
  have hC_nn : 0 ≤ C := by
    obtain ⟨x₀⟩ := Measure.nonempty_of_neZero π; exact (abs_nonneg (f x₀)).trans (hf_bdd x₀)
  have hL_le : |∫ x, f x ∂π| ≤ C := abs_integral_le_integral_abs.trans <|
    (integral_mono hf_int.abs (integrable_const C) hf_bdd).trans_eq (by simp)
  have hpt : ∀ᵐ ω ∂(markovChainLaw μ T), Tendsto (fun n : ℕ ↦
      |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π| ^ r) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_tendsto_cesaro_markovChainLaw_of_pointwise_tendsto T hπ hconv μ hf_meas
      hf_int] with ω hω
    simpa only [sub_self, abs_zero, Real.zero_rpow hr_pos.ne'] using
      (hω.sub_const (∫ x, f x ∂π)).abs.rpow_const (Or.inr hr_pos.le)
  have hm : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦
      |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π| ^ r) (markovChainLaw μ T) :=
    fun n ↦ ((continuous_abs.measurable.comp
      (measurable_cesaro_sub hf_meas n _)).pow_const r).aestronglyMeasurable
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ ↦ (2 * C) ^ r) hm (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans
        ((add_le_add (abs_cesaro_le_of_bdd hf_bdd hC_nn n ω) hL_le).trans_eq (two_mul C).symm))
        hr_pos.le) hpt

/-- **Strong law of large numbers (`L^r` convergence for bounded observables)**. -/
theorem tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) : Tendsto (fun n : ℕ ↦ eLpNorm
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π)
      (ENNReal.ofReal r) (markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_of_tendsto_integral_abs_rpow (zero_lt_one.trans_le hr)
    (fun n ↦ memLp_cesaro_sub_of_bounded hf_meas hf_bdd _ r n)
    (tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ hconv μ
      hf_meas hf_bdd hr)

private theorem markovChainLaw_le_smul_of_le {π μ : Measure 𝓧} {M : ℝ}
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) :
    markovChainLaw μ T ≤ ENNReal.ofReal M • markovChainLaw π T := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [markovChainLaw_apply_eq_lintegral_dirac T μ hB, smul_apply, smul_eq_mul,
    markovChainLaw_apply_eq_lintegral_dirac T π hB]
  exact (lintegral_mono' hμ_dom le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])

private lemma eLpNorm_cesaro_sub_le_of_dominated {π μ : Measure 𝓧} {M r : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) (hr : 1 ≤ r) (f : 𝓧 → ℝ) (n : ℕ) :
    eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π)
        (ENNReal.ofReal r) (markovChainLaw μ T) ≤ (ENNReal.ofReal M) ^ r⁻¹ *
      eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π)
        (ENNReal.ofReal r) (markovChainLaw π T) := by
  refine (eLpNorm_mono_measure _ (markovChainLaw_le_smul_of_le T hμ_dom)).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)),
    smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal (zero_le_one.trans hr)]

private lemma memLp_pathCoord_zero {π : Measure 𝓧} {r : ℝ} {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    MemLp (f ∘ pathCoord (𝓧 := 𝓧) 0) (ENNReal.ofReal r) (markovChainLaw π T) := by
  refine (memLp_map_measure_iff hf_meas.aestronglyMeasurable
    (measurable_pathCoord 0).aemeasurable).mp ?_
  rwa [markovChainLaw_map_pathCoord, pow_zero, Kernel.one_def, Measure.id_comp]

/-- **Strong law of large numbers (`L^r` convergence for `M • π`-dominated initial laws)**. -/
theorem tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw μ T)) atTop (𝓝 0) := by
  have hF_eq_int : ∫ ω, (f ∘ pathCoord (𝓧 := 𝓧) 0) ω ∂(markovChainLaw π T) = ∫ x, f x ∂π := by
    change ∫ ω, f (pathCoord (𝓧 := 𝓧) 0 ω) ∂(markovChainLaw π T) = ∫ x, f x ∂π
    rw [← integral_map (measurable_pathCoord 0).aemeasurable hf_meas.aestronglyMeasurable,
      markovChainLaw_map_pathCoord, pow_zero, Kernel.one_def, Measure.id_comp]
  have hpi_conv : Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      f (ω k) - ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw π T)) atTop (𝓝 0) := by
    refine (birkhoff_ergodic_tendsto_eLpNorm_sub_integral
      (ergodic_shift_markovChainLaw_of_pointwise_tendsto T hπ hconv) hr
      (memLp_pathCoord_zero T hf_meas hf_mem)).congr fun n ↦ ?_
    rw [hF_eq_int]; congr 1; ext ω; simp [birkhoffAverage_shift_pathCoord_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hpi_conv (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hr))
        ENNReal.ofReal_ne_top)))
    (fun _ ↦ zero_le) (fun n ↦ eLpNorm_cesaro_sub_le_of_dominated T hM hμ_dom hr f n)

/-- **Strong law of large numbers (`L^r` integral convergence for `M • π`-dominated laws)**. -/
theorem tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto
    (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_mem : MemLp f (ENNReal.ofReal r) π) : Tendsto (fun (n : ℕ) ↦ ∫ ω,
      |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T))
      atTop (𝓝 0) := by
  have hmem_μ : ∀ n : ℕ, MemLp (fun ω : ℕ → 𝓧 ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw μ T) := fun n ↦ by
    have hmem_pi : MemLp (fun ω : ℕ → 𝓧 ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
        ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw π T) := by
      rw [show (fun ω : ℕ → 𝓧 ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π) =
          birkhoffAverage ℝ (shift 𝓧) (f ∘ pathCoord 0) n - fun _ ↦ ∫ x, f x ∂π from by
            ext ω; simp [birkhoffAverage_shift_pathCoord_zero]]
      exact (memLp_birkhoffAverage (measurePreserving_shift_markovChainLaw_invariant T hπ)
        (memLp_pathCoord_zero T hf_meas hf_mem) n).sub (memLp_const _)
    rw [memLp_iff]
    exact (eLpNorm_cesaro_sub_le_of_dominated T hM hμ_dom hr f n).trans_lt <| ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hr))
        ENNReal.ofReal_ne_top) hmem_pi.eLpNorm_lt_top
  exact tendsto_integral_abs_rpow_of_tendsto_eLpNorm (zero_lt_one.trans_le hr) hmem_μ
    (tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ hconv hM hμ_dom
      hr hf_meas hf_mem)

section HasLawTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → 𝓧}

private lemma hasLaw_cesaro_eLpNorm_eq {μ : Measure 𝓧}
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (L r : ℝ) (n : ℕ) : eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) - L)
      (ENNReal.ofReal r) P = eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - L)
        (ENNReal.ofReal r) (markovChainLaw μ T) := by
  have h := eLpNorm_map_measure (p := ENNReal.ofReal r)
    (measurable_cesaro_sub hf_meas n L).aestronglyMeasurable hX.aemeasurable
  rw [hX.map_eq] at h; exact h.symm

private lemma hasLaw_cesaro_integral_rpow_eq {μ : Measure 𝓧}
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (L r : ℝ) (n : ℕ) : ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) - L| ^ r ∂P =
      ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - L| ^ r ∂(markovChainLaw μ T) := by
  have h := integral_map (φ := fun ω n ↦ X n ω) hX.aemeasurable
    ((continuous_abs.measurable.comp (measurable_cesaro_sub hf_meas n L)).pow_const
      r).aestronglyMeasurable
  rw [hX.map_eq] at h; exact h.symm

/-- **Strong law of large numbers (a.s.)** transferred to any `HasLaw` realization. -/
theorem ae_tendsto_cesaro_of_hasLaw_of_pointwise_tendsto (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {f : 𝓧 → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f π) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω))
      atTop (𝓝 (∫ x, f x ∂π)) := by
  have hnull : (markovChainLaw μ T) (cesaroConvSet f (∫ x, f x ∂π))ᶜ = 0 :=
    ae_iff.mp (ae_tendsto_cesaro_markovChainLaw_of_pointwise_tendsto T hπ hconv μ hf_meas hf_int)
  rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable
    (measurableSet_cesaroConvSet hf_meas _).compl] at hnull
  exact ae_iff.mpr hnull

/-- **Strong law of large numbers (`L^r` `eLpNorm`, bounded)** on any `HasLaw` realization. -/
theorem tendsto_eLpNorm_cesaro_of_bounded_of_hasLaw_of_pointwise_tendsto (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) P) atTop (𝓝 0) :=
  (tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ hconv μ hf_meas
    hf_bdd hr).congr fun n ↦ (hasLaw_cesaro_eLpNorm_eq T hX hf_meas _ r n).symm

/-- **Strong law of large numbers (`L^r` integral, bounded)** on any `HasLaw` realization. -/
theorem tendsto_integral_rpow_cesaro_of_bounded_of_hasLaw_of_pointwise_tendsto (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π| ^ r ∂P) atTop (𝓝 0) :=
  (tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ hconv μ
    hf_meas hf_bdd hr).congr fun n ↦ (hasLaw_cesaro_integral_rpow_eq T hX hf_meas _ r n).symm

/-- **Strong law of large numbers (`L^r` `eLpNorm`, dominated)** on a `HasLaw` realization. -/
theorem tendsto_eLpNorm_cesaro_of_dominated_of_hasLaw_of_pointwise_tendsto (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_mem : MemLp f (ENNReal.ofReal r) π) : Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (X k ω) - ∫ x, f x ∂π) (ENNReal.ofReal r) P) atTop (𝓝 0) :=
  (tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ hconv hM hμ_dom
    hr hf_meas hf_mem).congr fun n ↦ (hasLaw_cesaro_eLpNorm_eq T hX hf_meas _ r n).symm

/-- **Strong law of large numbers (`L^r` integral, dominated)** on a `HasLaw` realization. -/
theorem tendsto_integral_rpow_cesaro_of_dominated_of_hasLaw_of_pointwise_tendsto
    (hπ : T.Invariant π)
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_mem : MemLp f (ENNReal.ofReal r) π) : Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (X k ω) - ∫ x, f x ∂π| ^ r ∂P) atTop (𝓝 0) :=
  (tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ hconv hM
    hμ_dom hr hf_meas hf_mem).congr fun n ↦ (hasLaw_cesaro_integral_rpow_eq T hX hf_meas _ r n).symm

end HasLawTransfer

section URStrongLLN

/-- Almost sure ergodic law of large numbers under `(U) + (R)`. -/
theorem ae_tendsto_cesaro_markovChainLaw_of_UR (hπ : T.Invariant π) (hU : HasUniformOverlap T π)
    (hR : HasRegularisation T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f π) : ∀ᵐ ω ∂(markovChainLaw μ T),
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (𝓝 (∫ x, f x ∂π)) :=
  ae_tendsto_cesaro_markovChainLaw_of_pointwise_tendsto T hπ (pointwise_tendsto_of_UR hπ hU hR) μ
    hf_meas hf_int

/-- `L^r` (`eLpNorm`) law of large numbers for bounded observables under `(U) + (R)`. -/
theorem tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_UR (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) : Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π) (ENNReal.ofReal r)
      (markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_UR hπ hU hR) μ hf_meas hf_bdd hr

/-- `L^r` integral law of large numbers for bounded observables under `(U) + (R)`. -/
theorem tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_UR (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) : Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_UR hπ hU hR) μ hf_meas hf_bdd hr

/-- `L^r` (`eLpNorm`) law of large numbers for `M • π`-dominated laws under `(U) + (R)`. -/
theorem tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_UR (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π) {μ : Measure 𝓧}
    {M : ℝ} (hM : 1 ≤ M) (hμ_dom : μ ≤ ENNReal.ofReal M • π)
    {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_mem : MemLp f (ENNReal.ofReal r) π) : Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw μ T))
      atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_UR hπ hU hR) hM hμ_dom hr hf_meas hf_mem

/-- `L^r` integral law of large numbers for `M • π`-dominated laws under `(U) + (R)`. -/
theorem tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_UR (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π) {μ : Measure 𝓧}
    {M : ℝ} (hM : 1 ≤ M) (hμ_dom : μ ≤ ENNReal.ofReal M • π)
    {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_mem : MemLp f (ENNReal.ofReal r) π) : Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_UR hπ hU hR) hM hμ_dom hr hf_meas hf_mem

/-- Almost sure ergodic law of large numbers for a `HasLaw` realization under `(U) + (R)`. -/
theorem ae_tendsto_cesaro_of_hasLaw_of_UR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hU : HasUniformOverlap T π)
    (hR : HasRegularisation T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f π) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (X k ω)) atTop (𝓝 (∫ x, f x ∂π)) :=
  ae_tendsto_cesaro_of_hasLaw_of_pointwise_tendsto T hπ (pointwise_tendsto_of_UR hπ hU hR) μ hX
    hf_meas hf_int

/-- `L^r` (`eLpNorm`, bounded) law of large numbers on a `HasLaw` realization under `(U) + (R)`. -/
theorem tendsto_eLpNorm_cesaro_of_bounded_of_hasLaw_of_UR {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hU : HasUniformOverlap T π)
    (hR : HasRegularisation T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) : Tendsto (fun n : ℕ ↦ eLpNorm
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) - ∫ x, f x ∂π)
      (ENNReal.ofReal r) P) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_of_bounded_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_UR hπ hU hR) μ hX hf_meas hf_bdd hr

/-- `L^r` (`eLpNorm`, dominated) law of large numbers on a `HasLaw` realization under `(U)+(R)`. -/
theorem tendsto_eLpNorm_cesaro_of_dominated_of_hasLaw_of_UR {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hU : HasUniformOverlap T π)
    (hR : HasRegularisation T π) {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_mem : MemLp f (ENNReal.ofReal r) π) : Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (X k ω) - ∫ x, f x ∂π) (ENNReal.ofReal r) P) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_of_dominated_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_UR hπ hU hR) hM hμ_dom hX hr hf_meas hf_mem

end URStrongLLN

end StrongLLN

/-! ### Weak Law of Large Numbers without Birkhoff's Theorem -/

section WeakLLN

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The `m`-step kernel action `(T^m f)(x) := ∫ y, f y ∂((T ^ m) x)` on a real observable `f`. -/
noncomputable def kernelObsIter (T : Kernel 𝓧 𝓧) (m : ℕ) (f : 𝓧 → ℝ) (x : 𝓧) : ℝ :=
  ∫ y, f y ∂((T ^ m : Kernel 𝓧 𝓧) x)

theorem kernelObsIter_def (T : Kernel 𝓧 𝓧) (m : ℕ) (f : 𝓧 → ℝ) (x : 𝓧) :
    kernelObsIter T m f x = ∫ y, f y ∂((T ^ m : Kernel 𝓧 𝓧) x) := rfl

@[fun_prop]
theorem measurable_kernelObsIter (T : Kernel 𝓧 𝓧) (m : ℕ) {f : 𝓧 → ℝ} (hf : Measurable f) :
    Measurable (kernelObsIter T m f) := hf.stronglyMeasurable.integral_kernel.measurable

theorem abs_kernelObsIter_le (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (m : ℕ) {f : 𝓧 → ℝ}
    (hf : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) (x : 𝓧) :
    |kernelObsIter T m f x| ≤ C := by
  have hint : Integrable f ((T ^ m : Kernel 𝓧 𝓧) x) := (integrable_const C).mono'
    hf.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bdd y)
  exact abs_integral_le_integral_abs.trans <|
    (integral_mono hint.abs (integrable_const C) hf_bdd).trans_eq (by simp)

private theorem integral_eval_mul_eval_add_markovChainLaw (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) (j m : ℕ) :
    ∫ ω, f (ω j) * f (ω (j + m)) ∂(markovChainLaw μ T) =
      ∫ x, f x * kernelObsIter T m f x ∂((T ^ j : Kernel 𝓧 𝓧) ∘ₘ μ) := by
  set P := markovChainLaw μ T; set g₁ : (ℕ → 𝓧) → ℝ := fun ω ↦ f (ω j)
  set F : (ℕ → 𝓧) → ℝ := fun ω ↦ f (ω m)
  have hg₁_meas : Measurable[Filtration.piLE j] g₁ := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact hf_meas.comp ((measurable_pi_apply (Fin.last j)).comp
      (comap_measurable (fun (ω : ℕ → 𝓧) (i : Fin (j + 1)) ↦ ω i.1)))
  have hF_comp : F ∘ (shift 𝓧)^[j] = fun ω ↦ f (ω (j + m)) := by ext ω; simp [F, Nat.add_comm]
  have hFj_int : Integrable (F ∘ (shift 𝓧)^[j]) P := by
    rw [hF_comp]; exact (integrable_const C).mono'
      (hf_meas.comp (measurable_pathCoord (j + m))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hf_bdd (ω (j + m)))
  have hg₁F_int : Integrable (g₁ * (F ∘ (shift 𝓧)^[j])) P := by
    rw [hF_comp]
    refine (integrable_const (C * C)).mono' ((hf_meas.comp (measurable_pathCoord j)).mul
      (hf_meas.comp (measurable_pathCoord (j + m)))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bdd (ω j)) (hf_bdd (ω (j + m))) (abs_nonneg _)
          ((abs_nonneg _).trans (hf_bdd (ω j))))
  have hpull := condExp_mul_of_stronglyMeasurable_left hg₁_meas.stronglyMeasurable hg₁F_int hFj_int
  have hmarkov := condExp_shift_iterate_markovChainLaw_of_bounded T μ j
    (F := F) (hf_meas.comp (measurable_pathCoord m)) ⟨C, fun ω ↦ hf_bdd (ω m)⟩
  have hdirac_eq : ∀ x : 𝓧,
      (∫ ω', F ω' ∂markovChainLaw (Measure.dirac x) T) = kernelObsIter T m f x := fun x ↦ by
    have hmap : (markovChainLaw (Measure.dirac x) T).map (pathCoord m) =
        (T ^ m : Kernel 𝓧 𝓧) x := by
      rw [markovChainLaw_map_pathCoord, Measure.dirac_bind (T ^ m : Kernel 𝓧 𝓧).measurable]
    dsimp only [kernelObsIter]
    rw [← hmap, integral_map (measurable_pathCoord m).aemeasurable hf_meas.aestronglyMeasurable]
    rfl
  calc ∫ ω, f (ω j) * f (ω (j + m)) ∂P
      = ∫ ω, (g₁ * (F ∘ (shift 𝓧)^[j])) ω ∂P := by simp [g₁, hF_comp]
    _ = ∫ ω, P[g₁ * (F ∘ (shift 𝓧)^[j]) | Filtration.piLE j] ω ∂P :=
        (integral_condExp (Filtration.le _ j)).symm
    _ = ∫ ω, (fun x ↦ f x * kernelObsIter T m f x) (pathCoord j ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hmarkov] with ω hp hm; rw [hp, Pi.mul_apply, hm, hdirac_eq]; rfl
    _ = ∫ x, f x * kernelObsIter T m f x ∂((T ^ j : Kernel 𝓧 𝓧) ∘ₘ μ) := by
        have hmap := integral_map (measurable_pathCoord (𝓧 := 𝓧) j).aemeasurable
          (hf_meas.mul (measurable_kernelObsIter T m hf_meas)).aestronglyMeasurable (μ := P)
        rw [markovChainLaw_map_pathCoord] at hmap; exact hmap.symm

private theorem sum_Ico_sub_apply {n : ℕ} (b : ℕ → ℝ) :
    ∑ m ∈ Finset.Ico 1 (n + 1), b (n - m) = ∑ j ∈ Finset.range n, b j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    show (fun k ↦ b (n - (1 + k))) = fun k ↦ b (n - 1 - k) from by ext k; congr 1; omega,
    Finset.sum_range_reflect]

private theorem sum_range_double_symm (a : ℕ → ℕ → ℝ) (hsymm : ∀ j k, a j k = a k j) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, a j k = (∑ j ∈ Finset.range n, a j j) +
      2 * ∑ m ∈ Finset.Ico 1 n, ∑ j ∈ Finset.range (n - m), a j (j + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), a j k =
        (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, a j k) +
          2 * (∑ j ∈ Finset.range n, a j n) + a n n := by
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun k _ ↦ hsymm n k]; ring
    have hoff : ∑ m ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.range (n + 1 - m), a j (j + m) =
        (∑ m ∈ Finset.Ico 1 n, ∑ j ∈ Finset.range (n - m), a j (j + m)) +
          ∑ j ∈ Finset.range n, a j n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        rw [Finset.sum_Ico_succ_top hn1]
        have hmain : ∑ m ∈ Finset.Ico 1 n, ∑ j ∈ Finset.range (n + 1 - m), a j (j + m) =
            (∑ m ∈ Finset.Ico 1 n, ∑ j ∈ Finset.range (n - m), a j (j + m)) +
              ∑ m ∈ Finset.Ico 1 n, a (n - m) n := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmn : m < n := (Finset.mem_Ico.mp hm).2
          rw [show n + 1 - m = (n - m) + 1 by omega, Finset.sum_range_succ,
            Nat.sub_add_cancel hmn.le]
        rw [hmain, show ∑ j ∈ Finset.range (n + 1 - n), a j (j + n) = a (n - n) n by simp,
          add_assoc, ← Finset.sum_Ico_succ_top hn1, sum_Ico_sub_apply (fun j ↦ a j n)]
    rw [hsplit, ih, hoff, Finset.sum_range_succ]; ring

variable (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]

/-- **Explicit variance bound** for bounded observables (`|f| ≤ 1`). -/
theorem integral_sq_cesaro_le_explicit_bound (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    {f : 𝓧 → ℝ} (hf_meas : Measurable f) (hf_le : ∀ x, |f x| ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) ^ 2 ∂(markovChainLaw μ T) ≤
      1 / (n : ℝ) + (2 / (n : ℝ)) * ∑ m ∈ Finset.Ico 1 n, (∫ x, |kernelObsIter T m f x| ∂π) +
        (4 / (n : ℝ)) * ∑ j ∈ Finset.range n, supTVDist ((T ^ j : Kernel 𝓧 𝓧) ∘ₘ μ) π := by
  set P := markovChainLaw μ T
  let u : ℕ → ℝ := fun m ↦ ∫ x, |kernelObsIter T m f x| ∂π
  let v : ℕ → ℝ := fun j ↦ supTVDist ((T ^ j : Kernel 𝓧 𝓧) ∘ₘ μ) π
  have hint_prod : ∀ j k : ℕ, Integrable (fun ω : ℕ → 𝓧 ↦ f (ω j) * f (ω k)) P := fun j k ↦
    (integrable_const (1 : ℝ)).mono' ((hf_meas.comp (measurable_pathCoord j)).mul
      (hf_meas.comp (measurable_pathCoord k))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hf_le _) (hf_le _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hdiag : ∀ j : ℕ, ∫ ω, f (ω j) * f (ω j) ∂P ≤ 1 := fun j ↦
    (integral_mono (hint_prod j j) (integrable_const 1) fun ω ↦ by
      rw [← sq, ← sq_abs]; nlinarith [abs_nonneg (f (ω j)), hf_le (ω j)]).trans_eq (by simp)
  have hoff : ∀ j m : ℕ, ∫ ω, f (ω j) * f (ω (j + m)) ∂P ≤ u m + 2 * v j := fun j m ↦ by
    rw [integral_eval_mul_eval_add_markovChainLaw T μ hf_meas hf_le j m]
    let φ : 𝓧 → ℝ := fun x ↦ f x * kernelObsIter T m f x
    have hφ_meas : Measurable φ := hf_meas.mul (measurable_kernelObsIter T m hf_meas)
    have hφ_bdd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
      rw [abs_mul]; exact (mul_le_mul (hf_le x) (abs_kernelObsIter_le T m hf_meas hf_le x)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have htv := abs_integral_sub_integral_le_two_mul_supTVDist hφ_meas hφ_bdd
      (α := (T ^ j : Kernel 𝓧 𝓧) ∘ₘ μ) (β := π)
    rw [mul_one] at htv
    have hpi_le : |∫ x, φ x ∂π| ≤ u m := abs_integral_le_integral_abs.trans <|
      integral_mono ((integrable_const (1 : ℝ)).mono' hφ_meas.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hφ_bdd x)).abs
        ((integrable_const (1 : ℝ)).mono' (continuous_abs.measurable.comp
          (measurable_kernelObsIter T m hf_meas)).aestronglyMeasurable (Eventually.of_forall fun x ↦
            by simpa only [Real.norm_eq_abs, Function.comp_apply, abs_abs] using
              abs_kernelObsIter_le T m hf_meas hf_le x))
        fun x ↦ by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf_le x)
    linarith [le_abs_self (∫ x, φ x ∂((T ^ j : Kernel 𝓧 𝓧) ∘ₘ μ) - ∫ x, φ x ∂π),
      le_abs_self (∫ x, φ x ∂π)]
  rw [show (fun ω : ℕ → 𝓧 ↦ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, f (ω j) * f (ω k) from
        by ext ω; rw [mul_pow, sq (∑ k ∈ Finset.range n, f (ω k)), Finset.sum_mul_sum],
    integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      hint_prod j k,
    show (∑ j ∈ Finset.range n, ∫ ω, ∑ k ∈ Finset.range n, f (ω j) * f (ω k) ∂P) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∫ ω, f (ω j) * f (ω k) ∂P from
        Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hint_prod j k,
    sum_range_double_symm _ (fun j k ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)) n]
  have hdiag_sum : ∑ j ∈ Finset.range n, ∫ ω, f (ω j) * f (ω j) ∂P ≤ (n : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ hdiag j).trans_eq (by simp)
  have hv_nn : ∀ j, 0 ≤ v j := fun j ↦ supTVDist_nonneg _ _
  have hoff_sum : ∑ m ∈ Finset.Ico 1 n, ∑ j ∈ Finset.range (n - m),
        ∫ ω, f (ω j) * f (ω (j + m)) ∂P ≤
      (n : ℝ) * ∑ m ∈ Finset.Ico 1 n, u m + 2 * (n : ℝ) * ∑ j ∈ Finset.range n, v j := by
    have hoff_m : ∀ m ∈ Finset.Ico 1 n, ∑ j ∈ Finset.range (n - m),
        ∫ ω, f (ω j) * f (ω (j + m)) ∂P ≤ (n : ℝ) * u m + 2 * ∑ j ∈ Finset.range n, v j := by
      intro m _; refine (Finset.sum_le_sum fun j _ ↦ hoff j m).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n m))
          (integral_nonneg fun _ ↦ abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le n m)) fun j _ _ ↦ hv_nn j) zero_le_two)
    refine (Finset.sum_le_sum hoff_m).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hV : 0 ≤ ∑ j ∈ Finset.range n, v j := Finset.sum_nonneg fun j _ ↦ hv_nn j
    nlinarith [show ((n - 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.mpr (Nat.sub_le n 1)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (mul_le_mul_of_nonneg_left (add_le_add hdiag_sum
    (mul_le_mul_of_nonneg_left hoff_sum zero_le_two)) (sq_nonneg (n : ℝ)⁻¹)).trans_eq ?_
  field_simp [hn_pos.ne']; ring

/-- **Weak law of large numbers** in `L²(markovChainLaw μ T)` integral form, proved directly
from the Markov property without Birkhoff's theorem. -/
theorem tendsto_sq_integral_cesaro_markovChainLaw_of_pointwise_tendsto
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) : Tendsto (fun n : ℕ ↦ ∫ ω, ((n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π) ^ 2 ∂(markovChainLaw μ T)) atTop (𝓝 0) := by
  let L : ℝ := ∫ x, f x ∂π; let C₀ : ℝ := max C 0 + |L| + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let g : 𝓧 → ℝ := fun x ↦ (f x - L) / C₀
  have hg_meas : Measurable g := (hf_meas.sub measurable_const).div_const C₀
  have hg_zero : ∫ x, g x ∂π = 0 := by
    simp only [g, div_eq_inv_mul, integral_const_mul]
    rw [integral_sub ((integrable_const C).mono' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hf_bdd x))
      (integrable_const L), integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hg_le : ∀ x, |g x| ≤ 1 := fun x ↦ by
    rw [abs_div, abs_of_pos hC₀_pos, div_le_one hC₀_pos]
    exact (abs_sub _ _).trans (by linarith [hf_bdd x, le_max_left C 0])
  let u : ℕ → ℝ := fun m ↦ ∫ x, |kernelObsIter T m g x| ∂π
  let v : ℕ → ℝ := fun j ↦ supTVDist ((T ^ j : Kernel 𝓧 𝓧) ∘ₘ μ) π
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hpt : ∀ x : 𝓧, Tendsto (fun m : ℕ ↦ |kernelObsIter T m g x|) atTop (𝓝 0) := fun x ↦ by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) (by simpa using (hconv x).const_mul 2)
      dsimp only [kernelObsIter]
      simpa only [hg_zero, sub_zero, mul_one] using abs_integral_sub_integral_le_two_mul_supTVDist
        hg_meas (C := 1) hg_le (α := (T ^ m : Kernel 𝓧 𝓧) x) (β := π)
    have hm : ∀ m, AEStronglyMeasurable (fun x ↦ |kernelObsIter T m g x|) π := fun m ↦
      (continuous_abs.measurable.comp (measurable_kernelObsIter T m hg_meas)).aestronglyMeasurable
    simpa only [u, integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hm (integrable_const 1) (fun m ↦ Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs, abs_abs] using abs_kernelObsIter_le T m hg_meas hg_le x)
      (Eventually.of_forall hpt)
  have hu_ces : Tendsto (fun n : ℕ ↦ (2 / (n : ℝ)) * ∑ m ∈ Finset.Ico 1 n, u m) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun m _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
      ((eventually_ge_atTop 1).mono fun n _ ↦ ?_) (by simpa using (hu_tendsto.cesaro).const_mul 2)
    rw [show (2 / (n : ℝ)) * ∑ m ∈ Finset.Ico 1 n, u m =
      2 * ((n : ℝ)⁻¹ * ∑ m ∈ Finset.Ico 1 n, u m) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ Finset.mem_range.mpr
        (Finset.mem_Ico.mp hm).2) fun _ _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (by positivity)) zero_le_two
  have hv_ces : Tendsto (fun n : ℕ ↦ (4 / (n : ℝ)) * ∑ j ∈ Finset.range n, v j) atTop (𝓝 0) :=
    (by simpa [mul_zero] using ((tendsto_supTVDist_of_forall_pointwise μ hconv).cesaro).const_mul 4
      : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, v j)) atTop (𝓝 0)).congr
      fun n ↦ by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) (by
      simpa only [add_zero, mul_zero] using (((tendsto_const_nhds.div_atTop
        tendsto_natCast_atTop_atTop).add hu_ces).add hv_ces).const_mul (C₀ ^ 2) :
      Tendsto (fun n : ℕ ↦ C₀ ^ 2 * (1 / (n : ℝ) + (2 / (n : ℝ)) * ∑ m ∈ Finset.Ico 1 n, u m +
        (4 / (n : ℝ)) * ∑ j ∈ Finset.range n, v j)) atTop (𝓝 0))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq_int : ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - L) ^ 2 ∂(markovChainLaw μ T) =
      C₀ ^ 2 * ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)) ^ 2 ∂(markovChainLaw μ T) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [show (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - L =
      C₀ * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)) from by
        simp only [g, sub_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.sum_div, mul_sub]; field_simp [hn0, hC₀_pos.ne'], mul_pow]
  change ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) - L) ^ 2 ∂(markovChainLaw μ T) ≤ _
  rw [heq_int]
  exact mul_le_mul_of_nonneg_left
    (integral_sq_cesaro_le_explicit_bound T μ hg_meas hg_le hn) (sq_nonneg C₀)

/-- **Weak law of large numbers** in `L²(markovChainLaw μ T)` `eLpNorm` form. -/
theorem tendsto_eLpNorm_two_cesaro_markovChainLaw_of_pointwise_tendsto
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) : Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π) 2 (markovChainLaw μ T)) atTop (𝓝 0) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  refine tendsto_eLpNorm_of_tendsto_integral_abs_rpow zero_lt_two
    (fun n ↦ memLp_cesaro_sub_of_bounded hf_meas hf_bdd _ 2 n) ?_
  simpa only [Real.rpow_two, sq_abs] using
    tendsto_sq_integral_cesaro_markovChainLaw_of_pointwise_tendsto T hconv μ hf_meas hf_bdd

/-- **Weak law of large numbers** in `markovChainLaw μ T`-probability (`TendstoInMeasure`). -/
theorem tendstoInMeasure_cesaro_markovChainLaw_of_pointwise_tendsto
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) : TendstoInMeasure (markovChainLaw μ T)
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (fun _ ↦ ∫ x, f x ∂π) :=
  tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (tendsto_eLpNorm_two_cesaro_markovChainLaw_of_pointwise_tendsto T hconv μ hf_meas hf_bdd)

/-- Weak law of large numbers in `L²` integral form under `(U) + (R)`. -/
theorem tendsto_sq_integral_cesaro_markovChainLaw_of_UR (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ C) : Tendsto (fun n : ℕ ↦ ∫ ω, ((n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π) ^ 2 ∂(markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_sq_integral_cesaro_markovChainLaw_of_pointwise_tendsto T
    (pointwise_tendsto_of_UR hπ hU hR) μ hf_meas hf_bdd

/-- Weak law of large numbers in `L²` `eLpNorm` form under `(U) + (R)`. -/
theorem tendsto_eLpNorm_two_cesaro_markovChainLaw_of_UR (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ C) : Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, f (ω k) - ∫ x, f x ∂π) 2 (markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_two_cesaro_markovChainLaw_of_pointwise_tendsto T
    (pointwise_tendsto_of_UR hπ hU hR) μ hf_meas hf_bdd

/-- Weak law of large numbers in probability under `(U) + (R)`. -/
theorem tendstoInMeasure_cesaro_markovChainLaw_of_UR (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ C) : TendstoInMeasure (markovChainLaw μ T)
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (fun _ ↦ ∫ x, f x ∂π) :=
  tendstoInMeasure_cesaro_markovChainLaw_of_pointwise_tendsto T
    (pointwise_tendsto_of_UR hπ hU hR) μ hf_meas hf_bdd

end WeakLLN
end Papers.arxiv_2608_03353
