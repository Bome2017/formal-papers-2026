module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# State Spaces, Target Mixture Density, Assumptions, Lyapunov Function, and Weighted Metrics

Core definitions and analytic foundations for switching Hamiltonian Monte Carlo on finite
mixtures of Boltzmann-Gibbs distributions:

1. State spaces (`PhaseSpace`, `RegimeState`), norm inequalities, and reference measure
   `refMeasure` with `SFinite`/`SigmaFinite` instances and Fubini identities.
2. Mixture Boltzmann-Gibbs target (`boltzmannUnnorm`, `partitionZ`, `boltzmannDensity`,
   `targetMeasure`).
3. Regularity and coercivity assumptions (`IsMarkovSwitchingMatrix`, `IsAssumption1`,
   `IsAssumption2`), Hessian and ray-FTC bounds, integrability of the Gibbs density and moments,
   `partitionZ_pos`, `isProbabilityMeasure_targetMeasure`, `SatisfiesDetailedBalance`,
   `IsStationarySwitching`, and `LambdaCondition`.
4. Quadratic Lyapunov function (`lyapunovQuad`, `lyapunovW`), coercivity, compact sublevels,
   unit-ball growth, smoothness, and measurability.
5. Higher-order decay (`derivPolyFactor`, `IsAssumption3`), weighted norms (`normLInfV`,
   `InLInfV`, `normL1V`, `InL1V`), duality pairing, and probability metrics (`weightedTVDistV`,
   `tvDistNorm`, `boundedLipschitzDist`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_13234

private lemma continuous_finset_sum_aux {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. State Spaces and Reference Measure -/

section StateSpaces

/-- Phase space `(x, v) ∈ ℝᵈ × ℝᵈ` modeled on `EuclideanSpace ℝ (Fin d)`. -/
abbrev PhaseSpace (d : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Extended regime-switching state space `(x, v, i) ∈ ℝ²ᵈ × Fin m`. -/
abbrev RegimeState (d m : ℕ) := PhaseSpace d × Fin m

variable {d m : ℕ}

/-- The product norm on `PhaseSpace d` equals `max ‖p.1‖ ‖p.2‖`. -/
theorem norm_phase_eq_max (p : PhaseSpace d) : ‖p‖ = max ‖p.1‖ ‖p.2‖ := rfl
/-- The position norm is bounded above by the phase-space norm. -/
theorem norm_fst_le_phase (p : PhaseSpace d) : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
/-- The velocity norm is bounded above by the phase-space norm. -/
theorem norm_snd_le_phase (p : PhaseSpace d) : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
/-- The phase-space norm is bounded above by `‖p.1‖ + ‖p.2‖`. -/
theorem norm_phase_le_add (p : PhaseSpace d) : ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ :=
  max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
/-- The squared phase-space norm is bounded above by `‖p.1‖ ^ 2 + ‖p.2‖ ^ 2`. -/
theorem norm_phase_sq_le (p : PhaseSpace d) : ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [norm_phase_eq_max]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg ‖p.1‖]
  · rw [max_eq_left h]; linarith [sq_nonneg ‖p.2‖]
/-- Sum of squared position and velocity norms is at most `2 * ‖p‖ ^ 2`. -/
theorem sum_sq_le_two_mul_norm_phase_sq (p : PhaseSpace d) :
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg p.1, norm_nonneg p]) (norm_fst_le_phase p)
  have h2 : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg p.2, norm_nonneg p]) (norm_snd_le_phase p)
  linarith
/-- Cauchy-Schwarz inequality on `EuclideanSpace ℝ (Fin d)`. -/
theorem abs_inner_phase_le (x v : EuclideanSpace ℝ (Fin d)) : |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ :=
  abs_real_inner_le_norm x v

/-- Product reference measure `volume.prod Measure.count` on `RegimeState d m`. -/
def refMeasure (d m : ℕ) : Measure (RegimeState d m) := volume.prod Measure.count
/-- Definitional unfolding of `refMeasure`. -/
theorem refMeasure_def (d m : ℕ) : refMeasure d m = volume.prod Measure.count := rfl

/-- `refMeasure d m` is `SFinite`. -/
instance instSFiniteRefMeasure (d m : ℕ) : SFinite (refMeasure d m) := by
  rw [refMeasure_def]; infer_instance

/-- `refMeasure d m` is `SigmaFinite`. -/
instance instSigmaFiniteRefMeasure (d m : ℕ) : SigmaFinite (refMeasure d m) := by
  rw [refMeasure_def]; infer_instance

/-- A map on `RegimeState d m` is measurable iff each regime slice is measurable. -/
theorem measurable_regimeState_iff {β : Type*} [MeasurableSpace β] (f : RegimeState d m → β) :
    Measurable f ↔ ∀ i : Fin m, Measurable (fun p : PhaseSpace d ↦ f (p, i)) := by
  refine ⟨fun hf i ↦ hf.comp (measurable_id.prodMk measurable_const), fun h s hs ↦ ?_⟩
  have hpre : f ⁻¹' s =
      ⋃ i : Fin m, ((fun p : PhaseSpace d ↦ f (p, i)) ⁻¹' s) ×ˢ ({i} : Set (Fin m)) := by
    ext ⟨p, j⟩; simp
  rw [hpre]; exact MeasurableSet.iUnion fun i ↦ (h i hs).prod (MeasurableSet.singleton i)

/-- A function on `RegimeState d m` is integrable against `refMeasure d m` iff every slice is
integrable on `PhaseSpace d`. -/
theorem integrable_refMeasure_iff {f : RegimeState d m → ℝ} :
    Integrable f (refMeasure d m) ↔
      ∀ i : Fin m, Integrable (fun p : PhaseSpace d ↦ f (p, i)) volume := by
  refine ⟨fun hf i ↦ ?_, fun hf ↦ ?_⟩
  · have hae : ∀ᵐ j ∂(Measure.count : Measure (Fin m)),
        Integrable (fun p : PhaseSpace d ↦ f (p, j)) volume :=
      (refMeasure_def d m ▸ hf).prod_left_ae
    rw [ae_iff] at hae; by_contra hnot
    have hpos : (0 : ℝ≥0∞) < Measure.count ({i} : Set (Fin m)) := by simp
    exact (lt_of_lt_of_le hpos (hae ▸ measure_mono (Set.singleton_subset_iff.mpr hnot))).false
  · have hsum : (fun z : RegimeState d m ↦ ∑ i : Fin m,
        (fun p : PhaseSpace d ↦ f (p, i)) z.1 * (if z.2 = i then (1 : ℝ) else 0)) = f := by
      ext ⟨p, j⟩; simp
    rw [← hsum, refMeasure_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (hf i).mul_prod (Integrable.of_finite : Integrable (fun j : Fin m ↦
        if j = i then (1 : ℝ) else 0) Measure.count)

/-- Fubini theorem for `refMeasure d m`. -/
theorem integral_refMeasure {f : RegimeState d m → ℝ} (hf : Integrable f (refMeasure d m)) :
    ∫ z, f z ∂refMeasure d m = ∑ i : Fin m, ∫ p : PhaseSpace d, f (p, i) := by
  rw [refMeasure_def] at hf ⊢; rw [integral_prod_symm _ hf, integral_count]

/-- Tonelli theorem for `refMeasure d m`. -/
theorem lintegral_refMeasure {f : RegimeState d m → ℝ≥0∞}
    (hf : AEMeasurable f (refMeasure d m)) :
    ∫⁻ z, f z ∂refMeasure d m = ∑ i : Fin m, ∫⁻ p : PhaseSpace d, f (p, i) := by
  rw [refMeasure_def] at hf ⊢; rw [lintegral_prod_symm _ hf, lintegral_count, tsum_fintype]

/-- Fubini theorem on `PhaseSpace d`. -/
theorem integral_phaseSpace {g : PhaseSpace d → ℝ} (hg : Integrable g volume) :
    ∫ p : PhaseSpace d, g p =
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ v : EuclideanSpace ℝ (Fin d), g (x, v) := by
  rw [Measure.volume_eq_prod] at hg ⊢; exact integral_prod g hg

/-- Symmetric Fubini theorem on `PhaseSpace d`. -/
theorem integral_phaseSpace_symm {g : PhaseSpace d → ℝ} (hg : Integrable g volume) :
    ∫ p : PhaseSpace d, g p =
      ∫ v : EuclideanSpace ℝ (Fin d), ∫ x : EuclideanSpace ℝ (Fin d), g (x, v) := by
  rw [Measure.volume_eq_prod] at hg ⊢; exact integral_prod_symm g hg

end StateSpaces

/-! ### 2. Mixture Boltzmann-Gibbs Density and Target Measure -/

section TargetMeasure

variable {d m : ℕ}

/-- Unnormalized mixture Boltzmann-Gibbs density `w_i exp (-U(x; i) - ‖v‖^2 / 2)`. -/
def boltzmannUnnorm (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ)
    (z : RegimeState d m) : ℝ := w z.2 * Real.exp (-U z.2 z.1.1 - ‖z.1.2‖ ^ 2 / 2)
/-- Definitional unfolding of `boltzmannUnnorm`. -/
theorem boltzmannUnnorm_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ)
    (z : RegimeState d m) :
    boltzmannUnnorm U w z = w z.2 * Real.exp (-U z.2 z.1.1 - ‖z.1.2‖ ^ 2 / 2) := rfl
/-- Pointwise evaluation of `boltzmannUnnorm`. -/
@[simp, grind =] theorem boltzmannUnnorm_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin m → ℝ) (z : RegimeState d m) :
    boltzmannUnnorm U w z = w z.2 * Real.exp (-U z.2 z.1.1 - ‖z.1.2‖ ^ 2 / 2) := rfl

/-- Factorization of `boltzmannUnnorm` into position and Gaussian velocity factors. -/
theorem boltzmannUnnorm_eq_mul (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    boltzmannUnnorm U w ((x, v), i) = (w i * Real.exp (-U i x)) * Real.exp (-‖v‖ ^ 2 / 2) := by
  rw [boltzmannUnnorm_apply, sub_eq_add_neg, ← neg_div, Real.exp_add, mul_assoc]
/-- Nonnegativity of `boltzmannUnnorm` under nonnegative weights. -/
theorem boltzmannUnnorm_nonneg (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (z : RegimeState d m) : 0 ≤ boltzmannUnnorm U w z :=
  mul_nonneg (hw z.2) (Real.exp_pos _).le
/-- Strict positivity of `boltzmannUnnorm` under strictly positive weights. -/
theorem boltzmannUnnorm_pos (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (z : RegimeState d m) : 0 < boltzmannUnnorm U w z :=
  mul_pos (hw z.2) (Real.exp_pos _)

/-- Continuity of each regime slice of `boltzmannUnnorm` when potentials are continuous. -/
theorem continuous_boltzmannUnnorm_slice {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ∀ i, Continuous (U i)) (w : Fin m → ℝ) (i : Fin m) :
    Continuous (fun p : PhaseSpace d ↦ boltzmannUnnorm U w (p, i)) := by
  simp only [boltzmannUnnorm_apply]
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  exact ((hU i).comp continuous_fst).neg.sub
    (((continuous_norm.comp (continuous_snd : Continuous (Prod.snd : PhaseSpace d → _))).pow
      2).div_const 2)

/-- Measurability of `boltzmannUnnorm` when potentials are measurable. -/
theorem measurable_boltzmannUnnorm {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ∀ i, Measurable (U i)) (w : Fin m → ℝ) : Measurable (boltzmannUnnorm U w) := by
  refine (measurable_regimeState_iff _).mpr fun i ↦
    (Real.continuous_exp.measurable.comp ?_).const_mul (w i)
  exact ((hU i).comp measurable_fst).neg.sub
    (((continuous_norm.measurable.comp
      (measurable_snd : Measurable (Prod.snd : PhaseSpace d → _))).pow_const 2).div_const 2)

/-- Normalization constant `Z = ∑ i, ∫ p, boltzmannUnnorm U w (p, i)`. -/
def partitionZ (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∫ p : PhaseSpace d, boltzmannUnnorm U w (p, i)
/-- Definitional unfolding of `partitionZ`. -/
theorem partitionZ_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ) :
    partitionZ U w = ∑ i : Fin m, ∫ p : PhaseSpace d, boltzmannUnnorm U w (p, i) := rfl
/-- Nonnegativity of `partitionZ` under nonnegative weights. -/
theorem partitionZ_nonneg (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ partitionZ U w :=
  Finset.sum_nonneg fun i _ ↦ integral_nonneg fun p ↦ boltzmannUnnorm_nonneg U hw (p, i)
/-- `partitionZ U w` equals the integral of `boltzmannUnnorm U w` against `refMeasure d m`. -/
theorem partitionZ_eq_integral_refMeasure {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {w : Fin m → ℝ} (hint : Integrable (boltzmannUnnorm U w) (refMeasure d m)) :
    partitionZ U w = ∫ z, boltzmannUnnorm U w z ∂refMeasure d m := (integral_refMeasure hint).symm

/-- Normalized mixture Boltzmann-Gibbs density `boltzmannUnnorm U w z / partitionZ U w`. -/
def boltzmannDensity (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ)
    (z : RegimeState d m) : ℝ := boltzmannUnnorm U w z / partitionZ U w
/-- Definitional unfolding of `boltzmannDensity`. -/
theorem boltzmannDensity_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ)
    (z : RegimeState d m) : boltzmannDensity U w z = boltzmannUnnorm U w z / partitionZ U w := rfl
/-- Pointwise evaluation of `boltzmannDensity`. -/
@[simp, grind =] theorem boltzmannDensity_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin m → ℝ) (z : RegimeState d m) :
    boltzmannDensity U w z = boltzmannUnnorm U w z / partitionZ U w := rfl
/-- Nonnegativity of `boltzmannDensity` under nonnegative weights. -/
theorem boltzmannDensity_nonneg (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (z : RegimeState d m) : 0 ≤ boltzmannDensity U w z :=
  div_nonneg (boltzmannUnnorm_nonneg U hw z) (partitionZ_nonneg U hw)
/-- Measurability of `boltzmannDensity` when potentials are measurable. -/
theorem measurable_boltzmannDensity {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ∀ i, Measurable (U i)) (w : Fin m → ℝ) : Measurable (boltzmannDensity U w) :=
  (measurable_boltzmannUnnorm hU w).div_const _

/-- Mixture Boltzmann-Gibbs target measure on `RegimeState d m`. -/
def targetMeasure (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ) :
    Measure (RegimeState d m) :=
  (refMeasure d m).withDensity (fun z ↦ ENNReal.ofReal (boltzmannDensity U w z))
/-- Definitional unfolding of `targetMeasure`. -/
theorem targetMeasure_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ) :
    targetMeasure U w =
      (refMeasure d m).withDensity (fun z ↦ ENNReal.ofReal (boltzmannDensity U w z)) := rfl
/-- `targetMeasure U w` is absolutely continuous with respect to `refMeasure d m`. -/
theorem targetMeasure_absolutelyContinuous (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin m → ℝ) : targetMeasure U w ≪ refMeasure d m := withDensity_absolutelyContinuous _ _

end TargetMeasure

/-! ### 3. Assumptions, Coercivity, Integrability, Detailed Balance, and Rate Condition -/

section Assumptions

variable {d m : ℕ}

/-- A family `Q : ℝᵈ → Matrix (Fin m) (Fin m) ℝ` is a Markov switching matrix if `Q x` is a
Markov generator at every `x`. -/
def IsMarkovSwitchingMatrix
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ x, (Q x).IsMarkovGenerator
/-- Definitional unfolding of `IsMarkovSwitchingMatrix`. -/
theorem isMarkovSwitchingMatrix_def (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) :
    IsMarkovSwitchingMatrix Q ↔ ∀ x, (Q x).IsMarkovGenerator := Iff.rfl
/-- Characterization equivalence for `IsMarkovSwitchingMatrix`. -/
theorem isMarkovSwitchingMatrix_iff {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} :
    IsMarkovSwitchingMatrix Q ↔ ∀ x, (Q x).IsMarkovGenerator := Iff.rfl

/-- First regularity assumption on `U` and `Q`: `U k` is `C²` with `L`-Lipschitz gradient, and
`Q x` is a Markov generator with `Lq`-Lipschitz off-diagonal entries bounded by `qBound`. -/
def IsAssumption1 (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (L Lq qBound : ℝ) : Prop :=
  0 < L ∧ 0 < Lq ∧ 0 ≤ qBound ∧ (∀ k, ContDiff ℝ 2 (U k)) ∧
    (∀ k x y, ‖gradient (U k) x - gradient (U k) y‖ ≤ L * ‖x - y‖) ∧
    (∀ x, (Q x).IsMarkovGenerator) ∧ (∀ k l x y, k ≠ l → |Q x k l - Q y k l| ≤ Lq * ‖x - y‖) ∧
    (∀ k l x, |Q x k l| ≤ qBound)
/-- Definitional unfolding of `IsAssumption1`. -/
theorem isAssumption1_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (L Lq qBound : ℝ) :
    IsAssumption1 U Q L Lq qBound ↔
      0 < L ∧ 0 < Lq ∧ 0 ≤ qBound ∧ (∀ k, ContDiff ℝ 2 (U k)) ∧
        (∀ k x y, ‖gradient (U k) x - gradient (U k) y‖ ≤ L * ‖x - y‖) ∧
        (∀ x, (Q x).IsMarkovGenerator) ∧
        (∀ k l x y, k ≠ l → |Q x k l - Q y k l| ≤ Lq * ‖x - y‖) ∧
        (∀ k l x, |Q x k l| ≤ qBound) := Iff.rfl
/-- Equivalence characterization for `IsAssumption1`. -/
theorem isAssumption1_iff {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {L Lq qBound : ℝ} :
    IsAssumption1 U Q L Lq qBound ↔
      0 < L ∧ 0 < Lq ∧ 0 ≤ qBound ∧ (∀ k, ContDiff ℝ 2 (U k)) ∧
        (∀ k x y, ‖gradient (U k) x - gradient (U k) y‖ ≤ L * ‖x - y‖) ∧
        (∀ x, (Q x).IsMarkovGenerator) ∧
        (∀ k l x y, k ≠ l → |Q x k l - Q y k l| ≤ Lq * ‖x - y‖) ∧
        (∀ k l x, |Q x k l| ≤ qBound) := Iff.rfl

namespace IsAssumption1

variable {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {L Lq qBound : ℝ}

/-- Extract `0 < L` from `IsAssumption1`. -/
theorem L_pos (h : IsAssumption1 U Q L Lq qBound) : 0 < L := h.1
/-- Extract `0 < Lq` from `IsAssumption1`. -/
theorem Lq_pos (h : IsAssumption1 U Q L Lq qBound) : 0 < Lq := h.2.1
/-- Extract `0 ≤ qBound` from `IsAssumption1`. -/
theorem qBound_nonneg (h : IsAssumption1 U Q L Lq qBound) : 0 ≤ qBound := h.2.2.1
/-- Extract `ContDiff ℝ 2 (U k)` from `IsAssumption1`. -/
theorem contDiff (h : IsAssumption1 U Q L Lq qBound) (k : Fin m) : ContDiff ℝ 2 (U k) := h.2.2.2.1 k
/-- Continuity of `U k` under `IsAssumption1`. -/
theorem continuous_potential (h : IsAssumption1 U Q L Lq qBound) (k : Fin m) : Continuous (U k) :=
  (h.contDiff k).continuous
/-- Differentiability of `U k` under `IsAssumption1`. -/
theorem differentiable_potential (h : IsAssumption1 U Q L Lq qBound) (k : Fin m) :
    Differentiable ℝ (U k) := (h.contDiff k).differentiable (by norm_num)
/-- Global gradient Lipschitzness under `IsAssumption1`. -/
theorem grad_lipschitz (h : IsAssumption1 U Q L Lq qBound) (k : Fin m)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (U k) x - gradient (U k) y‖ ≤ L * ‖x - y‖ := h.2.2.2.2.1 k x y
/-- Continuity of `gradient (U k)` under `IsAssumption1`. -/
theorem continuous_gradient (h : IsAssumption1 U Q L Lq qBound) (k : Fin m) :
    Continuous (gradient (U k)) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε h.L_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖gradient (U k) y - gradient (U k) x‖
      ≤ L * ‖y - x‖ := h.grad_lipschitz k y x
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy h.L_pos
    _ = ε := mul_div_cancel₀ ε h.L_pos.ne'
/-- Extract `IsMarkovSwitchingMatrix Q` from `IsAssumption1`. -/
theorem isMarkovSwitchingMatrix (h : IsAssumption1 U Q L Lq qBound) :
    IsMarkovSwitchingMatrix Q := h.2.2.2.2.2.1
/-- Extract off-diagonal Lipschitzness of `Q` from `IsAssumption1`. -/
theorem Q_offDiag_lipschitz (h : IsAssumption1 U Q L Lq qBound) {k l : Fin m} (hkl : k ≠ l)
    (x y : EuclideanSpace ℝ (Fin d)) : |Q x k l - Q y k l| ≤ Lq * ‖x - y‖ :=
  h.2.2.2.2.2.2.1 k l x y hkl
/-- Extract uniform entrywise bound on `Q` from `IsAssumption1`. -/
theorem Q_bound (h : IsAssumption1 U Q L Lq qBound) (k l : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) : |Q x k l| ≤ qBound := h.2.2.2.2.2.2.2 k l x
/-- Every entry `x ↦ Q x k l` is continuous under `IsAssumption1`. -/
theorem continuous_Q (h : IsAssumption1 U Q L Lq qBound) (k l : Fin m) :
    Continuous (fun x ↦ Q x k l) := by
  have hoff : ∀ a b, a ≠ b → Continuous (fun x ↦ Q x a b) := fun a b hab ↦
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / Lq, div_pos hε h.Lq_pos, fun y hy ↦ by
      rw [Real.dist_eq]; rw [dist_eq_norm] at hy
      calc |Q y a b - Q x a b| ≤ Lq * ‖y - x‖ := h.Q_offDiag_lipschitz hab y x
        _ < Lq * (ε / Lq) := mul_lt_mul_of_pos_left hy h.Lq_pos
        _ = ε := mul_div_cancel₀ ε h.Lq_pos.ne'⟩
  by_cases hkl : k = l
  · subst hkl
    have hdiag : (fun x ↦ Q x k k) = fun x ↦ -∑ j ∈ Finset.univ.erase k, Q x k j := by
      ext x; exact (h.isMarkovSwitchingMatrix x).diag_eq_neg_departureRate k
    rw [hdiag]
    exact (continuous_finset_sum_aux _ fun j hj ↦ hoff k j (Finset.ne_of_mem_erase hj).symm).neg
  · exact hoff k l hkl

end IsAssumption1

/-- Second assumption on `U` and `Q`: dissipativity `-⟪x, ∇U_i(x)⟫ ≤ -κ‖x‖^2 + ℓ` with
`κ > 0`, and strict off-diagonal positivity `Q(x)_{ij} > 0` for `i ≠ j`. -/
def IsAssumption2 (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (κ ℓ : ℝ) : Prop :=
  0 < κ ∧ (∀ i x, -⟪x, gradient (U i) x⟫_ℝ ≤ -κ * ‖x‖ ^ 2 + ℓ) ∧ (∀ i j x, i ≠ j → 0 < Q x i j)
/-- Definitional unfolding of `IsAssumption2`. -/
theorem isAssumption2_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (κ ℓ : ℝ) :
    IsAssumption2 U Q κ ℓ ↔
      0 < κ ∧ (∀ i x, -⟪x, gradient (U i) x⟫_ℝ ≤ -κ * ‖x‖ ^ 2 + ℓ) ∧
        (∀ i j x, i ≠ j → 0 < Q x i j) := Iff.rfl
/-- Characterization equivalence for `IsAssumption2`. -/
@[simp, grind =] theorem isAssumption2_iff {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {κ ℓ : ℝ} :
    IsAssumption2 U Q κ ℓ ↔
      0 < κ ∧ (∀ i x, -⟪x, gradient (U i) x⟫_ℝ ≤ -κ * ‖x‖ ^ 2 + ℓ) ∧
        (∀ i j x, i ≠ j → 0 < Q x i j) := Iff.rfl

namespace IsAssumption2

variable {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {κ ℓ : ℝ}

/-- Extract `0 < κ` from `IsAssumption2`. -/
theorem kappa_pos (h : IsAssumption2 U Q κ ℓ) : 0 < κ := h.1
/-- Extract the dissipativity bound from `IsAssumption2`. -/
theorem dissipative (h : IsAssumption2 U Q κ ℓ) (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    -⟪x, gradient (U i) x⟫_ℝ ≤ -κ * ‖x‖ ^ 2 + ℓ := h.2.1 i x
/-- Extract strict off-diagonal positivity of `Q` from `IsAssumption2`. -/
theorem Q_offDiag_pos (h : IsAssumption2 U Q κ ℓ) {i j : Fin m} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < Q x i j := h.2.2 i j x hij
/-- Evaluating dissipativity at `x = 0` gives `0 ≤ ℓ` when `m ≠ 0`. -/
theorem ell_nonneg [NeZero m] (h : IsAssumption2 U Q κ ℓ) : 0 ≤ ℓ := by
  have hd := h.dissipative 0 (0 : EuclideanSpace ℝ (Fin d)); simpa using hd

end IsAssumption2

section Consequences

variable {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {L Lq qBound κ ℓ : ℝ}

/-- Hessian operator norm bound `‖fderiv ℝ (gradient (U k)) x‖ ≤ L` from `IsAssumption1`. -/
theorem norm_hessian_le_of_isAssumption1 (h1 : IsAssumption1 U Q L Lq qBound)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ (gradient (U k)) x‖ ≤ L :=
  norm_fderiv_le_of_lip' ℝ h1.L_pos.le (Eventually.of_forall fun y ↦ h1.grad_lipschitz k y x)

/-- Linear growth bound on `gradient (U k)` from `IsAssumption1`. -/
theorem norm_gradient_le_of_isAssumption1 (h1 : IsAssumption1 U Q L Lq qBound)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (U k) x‖ ≤ L * ‖x‖ + ‖gradient (U k) 0‖ := by
  calc ‖gradient (U k) x‖
      = ‖(gradient (U k) x - gradient (U k) 0) + gradient (U k) 0‖ := by abel_nf
    _ ≤ ‖gradient (U k) x - gradient (U k) 0‖ + ‖gradient (U k) 0‖ := norm_add_le _ _
    _ ≤ L * ‖x - 0‖ + ‖gradient (U k) 0‖ := by gcongr; exact h1.grad_lipschitz k x 0
    _ = L * ‖x‖ + ‖gradient (U k) 0‖ := by rw [sub_zero]

/-- Quadratic growth bound `‖gradient (U k) x‖^2 ≤ 2 L^2 ‖x‖^2 + 2 ‖gradient (U k) 0‖^2`. -/
theorem norm_gradient_sq_le_of_isAssumption1 (h1 : IsAssumption1 U Q L Lq qBound)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (U k) x‖ ^ 2 ≤ 2 * L ^ 2 * ‖x‖ ^ 2 + 2 * ‖gradient (U k) 0‖ ^ 2 := by
  have hsq : ‖gradient (U k) x‖ ^ 2 ≤ (L * ‖x‖ + ‖gradient (U k) 0‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_le_of_isAssumption1 h1 k x) 2
  nlinarith [sq_nonneg (L * ‖x‖ - ‖gradient (U k) 0‖)]

private lemma hasDerivAt_potential_ray (h1 : IsAssumption1 U Q L Lq qBound)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ U k (u • x)) ⟪gradient (U k) (t • x), x⟫_ℝ t := by
  have hline : HasDerivAt (fun u : ℝ ↦ u • x) x t := by
    simpa using ((hasDerivAt_id t).smul_const x)
  simpa [Function.comp_def] using
    (h1.differentiable_potential k (t • x)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline

private lemma continuous_inner_gradient_ray (h1 : IsAssumption1 U Q L Lq qBound)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ ↦ ⟪gradient (U k) (t • x), x⟫_ℝ) :=
  ((h1.continuous_gradient k).comp (continuous_id.smul continuous_const)).inner continuous_const

/-- Quantitative Lipschitz-gradient bound `|U k x - U k 0| ≤ ‖∇U_k(0)‖‖x‖ + (L/2)‖x‖²`. -/
theorem potential_sub_zero_abs_le_of_isAssumption1 (h1 : IsAssumption1 U Q L Lq qBound)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    |U k x - U k 0| ≤ ‖gradient (U k) 0‖ * ‖x‖ + (L / 2) * ‖x‖ ^ 2 := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient (U k) (t • x), x⟫_ℝ) volume 0 1 :=
    (continuous_inner_gradient_ray h1 k x).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_potential_ray h1 k x t) hint
  simp only [one_smul, zero_smul] at hftc
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖⟪gradient (U k) (t • x), x⟫_ℝ‖ ≤ ‖gradient (U k) 0‖ * ‖x‖ + (L * ‖x‖ ^ 2) * t := by
    intro t ht; rw [Real.norm_eq_abs]
    calc |⟪gradient (U k) (t • x), x⟫_ℝ|
        ≤ ‖gradient (U k) (t • x)‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * ‖t • x‖ + ‖gradient (U k) 0‖) * ‖x‖ := by
          gcongr; exact norm_gradient_le_of_isAssumption1 h1 k (t • x)
      _ = ‖gradient (U k) 0‖ * ‖x‖ + (L * ‖x‖ ^ 2) * |t| := by
          rw [norm_smul, Real.norm_eq_abs]; ring
      _ = ‖gradient (U k) 0‖ * ‖x‖ + (L * ‖x‖ ^ 2) * t := by rw [abs_of_nonneg ht.1.le]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hpt)
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable
      (μ := volume) 0 1)
  have hcalc : ∫ t in (0 : ℝ)..1, (‖gradient (U k) 0‖ * ‖x‖ + (L * ‖x‖ ^ 2) * t) =
      ‖gradient (U k) 0‖ * ‖x‖ + (L / 2) * ‖x‖ ^ 2 := by
    have hanti : ∀ t : ℝ, HasDerivAt
        (fun u : ℝ ↦ (‖gradient (U k) 0‖ * ‖x‖) * u + (L * ‖x‖ ^ 2 / 2) * u ^ 2)
        (‖gradient (U k) 0‖ * ‖x‖ + (L * ‖x‖ ^ 2) * t) t := fun t ↦
      ((((hasDerivAt_id t).const_mul (‖gradient (U k) 0‖ * ‖x‖)).add
        ((hasDerivAt_pow 2 t).const_mul (L * ‖x‖ ^ 2 / 2))) :
          HasDerivAt (fun u : ℝ ↦ (‖gradient (U k) 0‖ * ‖x‖) * u + (L * ‖x‖ ^ 2 / 2) * u ^ 2)
            _ t).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hanti t)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable
        (μ := volume) 0 1)]; ring
  rw [hftc, Real.norm_eq_abs] at hbound; linarith

/-- Quadratic upper bound on `U k x` from `IsAssumption1`. -/
theorem potential_le_of_isAssumption1 (h1 : IsAssumption1 U Q L Lq qBound)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    U k x ≤ U k 0 + ‖gradient (U k) 0‖ * ‖x‖ + (L / 2) * ‖x‖ ^ 2 := by
  linarith [(abs_le.mp (potential_sub_zero_abs_le_of_isAssumption1 h1 k x)).2]

/-- Uniform quadratic lower coercivity `(κ / 4) * ‖x‖^2 - C_low ≤ U k x` from `IsAssumption1`
and `IsAssumption2`. -/
theorem exists_lower_bound_potential_of_isAssumption1_2
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ) :
    ∃ C_low : ℝ, ∀ k x, (κ / 4) * ‖x‖ ^ 2 - C_low ≤ U k x := by
  by_cases hm : m = 0
  · subst hm; exact ⟨0, fun k ↦ Fin.elim0 k⟩
  · have : NeZero m := ⟨hm⟩
    have hκ : 0 < κ := h2.kappa_pos; have hℓ : 0 ≤ ℓ := h2.ell_nonneg
    let c : ℝ := κ / (2 * (ℓ + 1)); have hc_pos : 0 < c := div_pos hκ (by linarith)
    let M₀ : ℝ := ∑ j : Fin m, (|U j 0| + ‖gradient (U j) 0‖)
    let C_log : ℝ := max 0 (ℓ * (-1 - Real.log c) / 2)
    refine ⟨M₀ + L / 2 + κ / 2 + C_log, fun k x ↦ ?_⟩
    have hk_le : |U k 0| + ‖gradient (U k) 0‖ ≤ M₀ :=
      Finset.single_le_sum (f := fun j ↦ |U j 0| + ‖gradient (U j) 0‖)
        (fun j _ ↦ by positivity) (Finset.mem_univ k)
    by_cases hx : ‖x‖ ≤ 1
    · have habs := (abs_le.mp (potential_sub_zero_abs_le_of_isAssumption1 h1 k x)).1
      have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      have hgrad_mul : ‖gradient (U k) 0‖ * ‖x‖ ≤ ‖gradient (U k) 0‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hx
      have hL_mul : (L / 2) * ‖x‖ ^ 2 ≤ L / 2 :=
        mul_le_of_le_one_right (by linarith [h1.L_pos]) hxsq
      have hκ_mul : (κ / 4) * ‖x‖ ^ 2 ≤ κ / 4 := mul_le_of_le_one_right (by positivity) hxsq
      linarith [neg_abs_le (U k 0), le_max_left (0 : ℝ) (ℓ * (-1 - Real.log c) / 2)]
    · push Not at hx
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
      let a : ℝ := ‖x‖⁻¹; have ha_pos : 0 < a := inv_pos.mpr hx_pos
      have ha_le : a ≤ 1 := inv_le_one_of_one_le₀ hx.le
      have hint_ray : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient (U k) (t • x), x⟫_ℝ) volume a 1 :=
        (continuous_inner_gradient_ray h1 k x).intervalIntegrable a 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_potential_ray h1 k x t) hint_ray
      rw [one_smul] at hftc
      have hlow_integrand : ∀ t ∈ Set.Icc a 1,
          (κ * ‖x‖ ^ 2) * t - ℓ * t⁻¹ ≤ ⟪gradient (U k) (t • x), x⟫_ℝ := fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
        have hdis := h2.dissipative k (t • x)
        rw [real_inner_comm, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht_pos.le, mul_pow] at hdis
        have hdiv := mul_le_mul_of_nonneg_right
          (by linarith : (κ * ‖x‖ ^ 2) * t ^ 2 - ℓ ≤ t * ⟪gradient (U k) (t • x), x⟫_ℝ)
          (inv_nonneg.mpr ht_pos.le)
        rw [show ((κ * ‖x‖ ^ 2) * t ^ 2 - ℓ) * t⁻¹ = (κ * ‖x‖ ^ 2) * t - ℓ * t⁻¹ by
          field_simp [ht_pos.ne'],
          show (t * ⟪gradient (U k) (t • x), x⟫_ℝ) * t⁻¹ = ⟪gradient (U k) (t • x), x⟫_ℝ by
          field_simp [ht_pos.ne']] at hdiv
        exact hdiv
      have hzero_not : (0 : ℝ) ∉ Set.uIcc a 1 := by
        rw [Set.uIcc_of_le ha_le]; exact fun h0 ↦ absurd h0.1 (not_le.mpr ha_pos)
      have hint_inv : IntervalIntegrable (fun t : ℝ ↦ ℓ * t⁻¹) volume a 1 :=
        (continuousOn_const.mul
          (continuousOn_inv₀.mono fun t ht h0 ↦ hzero_not (h0 ▸ ht))).intervalIntegrable
      have hint_lin : IntervalIntegrable (fun t : ℝ ↦ (κ * ‖x‖ ^ 2) * t) volume a 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable a 1
      have hmono := intervalIntegral.integral_mono_on ha_le (hint_lin.sub hint_inv)
        hint_ray hlow_integrand
      rw [intervalIntegral.integral_sub hint_lin hint_inv] at hmono
      have hint1 : ∫ t in a..1, (κ * ‖x‖ ^ 2) * t = (κ / 2) * (‖x‖ ^ 2 - 1) := by
        have hanti : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (κ * ‖x‖ ^ 2 / 2) * u ^ 2)
            ((κ * ‖x‖ ^ 2) * t) t := fun t ↦ by
          convert (hasDerivAt_pow 2 t).const_mul (κ * ‖x‖ ^ 2 / 2) using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hanti t) hint_lin]
        have ha2 : ‖x‖ ^ 2 * a ^ 2 = 1 := by dsimp [a]; field_simp [hx_pos.ne']
        nlinarith
      have hint2 : ∫ t in a..1, ℓ * t⁻¹ = ℓ * Real.log ‖x‖ := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha_pos zero_lt_one,
          one_div, Real.log_inv, show a = ‖x‖⁻¹ from rfl, Real.log_inv, neg_neg]
      rw [hint1, hint2, hftc] at hmono
      have ha_norm : ‖a • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg ha_pos.le]; exact inv_mul_cancel₀ hx_pos.ne'
      have hbase_abs := (abs_le.mp (potential_sub_zero_abs_le_of_isAssumption1 h1 k (a • x))).1
      rw [ha_norm, mul_one, one_pow, mul_one] at hbase_abs
      have hlog_step := Real.log_le_sub_one_of_pos (mul_pos hc_pos (sq_pos_of_pos hx_pos))
      rw [Real.log_mul hc_pos.ne' (sq_pos_of_pos hx_pos).ne', Real.log_pow] at hlog_step
      push_cast at hlog_step
      have hmul_log : ℓ * Real.log ‖x‖ ≤ (ℓ * c / 2) * ‖x‖ ^ 2 + ℓ * (-1 - Real.log c) / 2 := by
        nlinarith
      have hcoeff : ℓ * c / 2 ≤ κ / 4 := by
        have hfrac : ℓ / (ℓ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        rw [show ℓ * c / 2 = (ℓ / (ℓ + 1)) * (κ / 4) by
          dsimp [c]; field_simp [show ℓ + 1 ≠ 0 by linarith]; ring]
        nlinarith
      have hlog_quad : ℓ * Real.log ‖x‖ ≤ (κ / 4) * ‖x‖ ^ 2 + C_log := by
        have h1' : (ℓ * c / 2) * ‖x‖ ^ 2 ≤ (κ / 4) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        linarith [le_max_right (0 : ℝ) (ℓ * (-1 - Real.log c) / 2)]
      linarith [neg_abs_le (U k 0)]

private lemma integrable_rexp_neg_mul_norm_sq {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-α * ‖x‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) (b := (α : ℂ)) (by simpa using hα) 0 0
  refine hc.norm.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
  simp [Complex.mul_re, ← Complex.ofReal_pow]

private lemma integrable_norm_pow_mul_exp_neg_mul_norm_sq (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * Real.exp (-α * ‖x‖ ^ 2)) volume := by
  have hhalf : 0 < α / 2 := half_pos hα
  refine ((integrable_rexp_neg_mul_norm_sq hhalf).const_mul
    (1 + (k.factorial : ℝ) / (α / 2) ^ k)).mono'
    (((continuous_norm.pow k).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le)]
  have hu : 0 ≤ (α / 2) * ‖x‖ ^ 2 := mul_nonneg hhalf.le (sq_nonneg _)
  have hexp_ge := Real.pow_div_factorial_le_exp _ hu k
  have hpow_le : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ (2 * k) := by
    by_cases hx : ‖x‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg x) hx).trans
        (by linarith [pow_nonneg (norm_nonneg x) (2 * k)])
    · push Not at hx
      exact (pow_le_pow_right₀ hx.le (Nat.le_mul_of_pos_left k two_pos)).trans (by linarith)
  have h2k : ‖x‖ ^ (2 * k) ≤ ((k.factorial : ℝ) / (α / 2) ^ k) *
      Real.exp ((α / 2) * ‖x‖ ^ 2) := by
    rw [show ‖x‖ ^ (2 * k) = (‖x‖ ^ 2) ^ k by rw [← pow_mul, mul_comm], div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos hhalf k), mul_comm _ ((α / 2) ^ k), ← mul_pow]
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp_ge]
  have hpoly : ‖x‖ ^ k ≤ (1 + (k.factorial : ℝ) / (α / 2) ^ k) *
      Real.exp ((α / 2) * ‖x‖ ^ 2) := by linarith [Real.one_le_exp hu]
  have hsplit : Real.exp (-α * ‖x‖ ^ 2) =
      Real.exp (-(α / 2) * ‖x‖ ^ 2) * Real.exp (-(α / 2) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcancel : Real.exp ((α / 2) * ‖x‖ ^ 2) * Real.exp (-(α / 2) * ‖x‖ ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(α / 2) * ‖x‖ ^ 2)).le
  rw [mul_assoc, hcancel, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(α / 2) * ‖x‖ ^ 2)).le
  rwa [mul_assoc, ← hsplit] at h2

/-- Integrability of `x ↦ exp (-U k x)` under `IsAssumption1` and `IsAssumption2`. -/
theorem integrable_exp_neg_potential
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ) (k : Fin m) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-U k x)) volume := by
  obtain ⟨C_low, hlow⟩ := exists_lower_bound_potential_of_isAssumption1_2 h1 h2
  have hκ4 : 0 < κ / 4 := by linarith [h2.kappa_pos]
  refine ((integrable_rexp_neg_mul_norm_sq hκ4).const_mul (Real.exp C_low)).mono'
    (Real.continuous_exp.comp (h1.continuous_potential k).neg).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hlow k x])

/-- Integrability of polynomial moments `x ↦ ‖x‖^N * exp (-U k x)`. -/
theorem integrable_norm_pow_mul_exp_neg_potential
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    (N : ℕ) (k : Fin m) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ N * Real.exp (-U k x)) volume := by
  obtain ⟨C_low, hlow⟩ := exists_lower_bound_potential_of_isAssumption1_2 h1 h2
  have hκ4 : 0 < κ / 4 := by linarith [h2.kappa_pos]
  refine ((integrable_norm_pow_mul_exp_neg_mul_norm_sq N hκ4).const_mul (Real.exp C_low)).mono'
    ((continuous_norm.pow N).mul
      (Real.continuous_exp.comp (h1.continuous_potential k).neg)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) N) (Real.exp_pos _).le)]
  have hexp : Real.exp (-U k x) ≤ Real.exp C_low * Real.exp (-(κ / 4) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hlow k x])
  nlinarith [pow_nonneg (norm_nonneg x) N]

/-- Integrability of the unnormalized Gaussian velocity weight `v ↦ exp (-‖v‖^2 / 2)`. -/
theorem integrable_gaussian_velocity :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖v‖ ^ 2 / 2)) volume := by
  convert integrable_rexp_neg_mul_norm_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 2) using 2 with v
  ring_nf

/-- Strict positivity of the Gaussian velocity normalizing integral. -/
theorem integral_gaussian_velocity_pos :
    0 < ∫ v : EuclideanSpace ℝ (Fin d), Real.exp (-‖v‖ ^ 2 / 2) :=
  integral_pos_of_integrable_nonneg_ne_zero
    (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2))
    integrable_gaussian_velocity (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'

/-- Integrability of `boltzmannUnnorm U w` against `refMeasure d m`. -/
theorem integrable_boltzmannUnnorm
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ) (w : Fin m → ℝ) :
    Integrable (boltzmannUnnorm U w) (refMeasure d m) := by
  rw [integrable_refMeasure_iff]; intro i
  have heq : (fun p : PhaseSpace d ↦ boltzmannUnnorm U w (p, i)) =
      fun p : PhaseSpace d ↦ (w i * Real.exp (-U i p.1)) * Real.exp (-‖p.2‖ ^ 2 / 2) := by
    ext ⟨x, v⟩; exact boltzmannUnnorm_eq_mul U w x v i
  rw [heq, Measure.volume_eq_prod]
  exact ((integrable_exp_neg_potential h1 h2 i).const_mul (w i)).mul_prod
    integrable_gaussian_velocity

/-- Strict positivity of `partitionZ U w` under `[NeZero m]` and strictly positive weights. -/
theorem partitionZ_pos [NeZero m]
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) : 0 < partitionZ U w := by
  rw [partitionZ_def]
  have hint := integrable_refMeasure_iff.mp (integrable_boltzmannUnnorm h1 h2 w)
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  exact integral_pos_of_integrable_nonneg_ne_zero
    (continuous_boltzmannUnnorm_slice h1.continuous_potential w i) (hint i)
    (fun p ↦ boltzmannUnnorm_nonneg U (fun j ↦ (hw j).le) (p, i))
    (x := (0, 0)) (boltzmannUnnorm_pos U hw ((0, 0), i)).ne'

/-- Integrability of `boltzmannDensity U w` against `refMeasure d m`. -/
theorem integrable_boltzmannDensity
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ) (w : Fin m → ℝ) :
    Integrable (boltzmannDensity U w) (refMeasure d m) :=
  (integrable_boltzmannUnnorm h1 h2 w).div_const _

/-- Total integral of `boltzmannDensity U w` against `refMeasure d m` equals `1`. -/
theorem integral_boltzmannDensity_eq_one [NeZero m]
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    ∫ z, boltzmannDensity U w z ∂refMeasure d m = 1 := by
  have hZ := partitionZ_pos h1 h2 hw
  simp_rw [boltzmannDensity_def, div_eq_mul_inv]
  rw [integral_mul_const, ← partitionZ_eq_integral_refMeasure (integrable_boltzmannUnnorm h1 h2 w),
    mul_inv_cancel₀ hZ.ne']

/-- Under `IsAssumption1`, `IsAssumption2`, `[NeZero m]`, and positive weights,
`targetMeasure U w` is a probability measure. -/
theorem isProbabilityMeasure_targetMeasure [NeZero m]
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    IsProbabilityMeasure (targetMeasure U w) := by
  refine ⟨?_⟩
  rw [targetMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_boltzmannDensity h1 h2 w)
      (ae_of_all _ fun z ↦ boltzmannDensity_nonneg U (fun i ↦ (hw i).le) z),
    integral_boltzmannDensity_eq_one h1 h2 hw, ENNReal.ofReal_one]

end Consequences

/-! #### Detailed Balance, Stationarity, and Rate Condition -/

section BalanceAndRate

/-- Detailed balance of `Q(x)` with respect to unnormalized regime weights `w_i exp(-U(x; i))`. -/
def SatisfiesDetailedBalance (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ x i j, i ≠ j → Q x j i * (w j * Real.exp (-U j x)) = Q x i j * (w i * Real.exp (-U i x))
/-- Definitional unfolding of `SatisfiesDetailedBalance`. -/
theorem satisfiesDetailedBalance_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) :
    SatisfiesDetailedBalance U w Q ↔ ∀ x i j, i ≠ j →
      Q x j i * (w j * Real.exp (-U j x)) = Q x i j * (w i * Real.exp (-U i x)) := Iff.rfl
/-- Characterization equivalence for `SatisfiesDetailedBalance`. -/
@[simp, grind =] theorem satisfiesDetailedBalance_iff
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {w : Fin m → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} :
    SatisfiesDetailedBalance U w Q ↔ ∀ x i j, i ≠ j →
      Q x j i * (w j * Real.exp (-U j x)) = Q x i j * (w i * Real.exp (-U i x)) := Iff.rfl

/-- Ratio characterization of detailed balance against `boltzmannUnnorm`. -/
theorem satisfiesDetailedBalance_ratio_iff
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {w : Fin m → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hw : ∀ k, w k ≠ 0) (hQ : ∀ x i j, i ≠ j → Q x i j ≠ 0) :
    SatisfiesDetailedBalance U w Q ↔
      ∀ x (v : EuclideanSpace ℝ (Fin d)) i j, i ≠ j →
        Q x j i / Q x i j =
          boltzmannUnnorm U w ((x, v), i) / boltzmannUnnorm U w ((x, v), j) := by
  have hratio : ∀ (x v : EuclideanSpace ℝ (Fin d)) (i j : Fin m),
      boltzmannUnnorm U w ((x, v), i) / boltzmannUnnorm U w ((x, v), j) =
        (w i * Real.exp (-U i x)) / (w j * Real.exp (-U j x)) := fun x v i j ↦ by
    rw [boltzmannUnnorm_eq_mul, boltzmannUnnorm_eq_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  constructor
  · intro hdb x v i j hij
    rw [hratio, div_eq_div_iff (hQ x i j hij) (mul_ne_zero (hw j) (Real.exp_pos _).ne'),
      mul_comm _ (Q x i j)]
    exact hdb x i j hij
  · intro h x i j hij
    have h0 := h x 0 i j hij
    rw [hratio, div_eq_div_iff (hQ x i j hij) (mul_ne_zero (hw j) (Real.exp_pos _).ne'),
      mul_comm _ (Q x i j)] at h0
    exact h0

/-- Stationarity of the switching generator: `∑ j, Q(x)_{ji} w_j e^{-U_j(x)} = 0`. -/
def IsStationarySwitching (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ x i, ∑ j : Fin m, Q x j i * (w j * Real.exp (-U j x)) = 0
/-- Definitional unfolding of `IsStationarySwitching`. -/
theorem isStationarySwitching_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : Fin m → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) :
    IsStationarySwitching U w Q ↔
      ∀ x i, ∑ j : Fin m, Q x j i * (w j * Real.exp (-U j x)) = 0 := Iff.rfl
/-- Characterization equivalence for `IsStationarySwitching`. -/
@[simp, grind =] theorem isStationarySwitching_iff
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {w : Fin m → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} :
    IsStationarySwitching U w Q ↔
      ∀ x i, ∑ j : Fin m, Q x j i * (w j * Real.exp (-U j x)) = 0 := Iff.rfl

/-- Equivalent formulation of `IsStationarySwitching` directly in terms of `boltzmannUnnorm`. -/
theorem isStationarySwitching_iff_boltzmannUnnorm
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {w : Fin m → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} :
    IsStationarySwitching U w Q ↔
      ∀ x (v : EuclideanSpace ℝ (Fin d)) i,
        ∑ j : Fin m, Q x j i * boltzmannUnnorm U w ((x, v), j) = 0 := by
  have hfac : ∀ x v i, (∑ j : Fin m, Q x j i * boltzmannUnnorm U w ((x, v), j)) =
      (∑ j : Fin m, Q x j i * (w j * Real.exp (-U j x))) * Real.exp (-‖v‖ ^ 2 / 2) := by
    intro x v i; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [boltzmannUnnorm_eq_mul]; ring
  refine ⟨fun h x v i ↦ by rw [hfac, h x i, zero_mul], fun h x i ↦ ?_⟩
  exact (mul_eq_zero.mp (by simpa only [hfac] using h x 0 i)).resolve_right (Real.exp_pos _).ne'

/-- Detailed balance combined with `IsMarkovSwitchingMatrix` implies `IsStationarySwitching`. -/
theorem SatisfiesDetailedBalance.isStationarySwitching
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {w : Fin m → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsMarkovSwitchingMatrix Q) (hdb : SatisfiesDetailedBalance U w Q) :
    IsStationarySwitching U w Q := by
  classical
  intro x i
  have hdiag : Q x i i = -∑ j ∈ Finset.univ.erase i, Q x i j :=
    (hQ x).diag_eq_neg_departureRate i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, neg_mul, add_comm,
    ← sub_eq_add_neg, sub_eq_zero, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ hdb x i j (Finset.ne_of_mem_erase hj).symm

/-- Velocity refreshment angle and rate condition guaranteeing geometric ergodicity:
`0 < φ ≤ π / 2` and `max (2 √2 L / √κ / sin^2 φ, √2 L / √κ / (2 (1 - cos φ))) < λ`. -/
def LambdaCondition (L κ φ lam : ℝ) : Prop :=
  0 < φ ∧ φ ≤ Real.pi / 2 ∧
    max (2 * Real.sqrt 2 * L / Real.sqrt κ / Real.sin φ ^ 2)
      (Real.sqrt 2 * L / Real.sqrt κ / (2 * (1 - Real.cos φ))) < lam
/-- Definitional unfolding of `LambdaCondition`. -/
theorem lambdaCondition_def (L κ φ lam : ℝ) :
    LambdaCondition L κ φ lam ↔ 0 < φ ∧ φ ≤ Real.pi / 2 ∧
      max (2 * Real.sqrt 2 * L / Real.sqrt κ / Real.sin φ ^ 2)
        (Real.sqrt 2 * L / Real.sqrt κ / (2 * (1 - Real.cos φ))) < lam := Iff.rfl
/-- Characterization equivalence for `LambdaCondition`. -/
@[simp, grind =] theorem lambdaCondition_iff {L κ φ lam : ℝ} :
    LambdaCondition L κ φ lam ↔ 0 < φ ∧ φ ≤ Real.pi / 2 ∧
      max (2 * Real.sqrt 2 * L / Real.sqrt κ / Real.sin φ ^ 2)
        (Real.sqrt 2 * L / Real.sqrt κ / (2 * (1 - Real.cos φ))) < lam := Iff.rfl

namespace LambdaCondition

variable {L κ φ lam : ℝ}

/-- Extract `0 < φ` from `LambdaCondition`. -/
theorem phi_pos (h : LambdaCondition L κ φ lam) : 0 < φ := h.1
/-- Extract `φ ≤ π / 2` from `LambdaCondition`. -/
theorem phi_le_pi_div_two (h : LambdaCondition L κ φ lam) : φ ≤ Real.pi / 2 := h.2.1
/-- Under `LambdaCondition`, `0 < sin φ`. -/
theorem sin_phi_pos (h : LambdaCondition L κ φ lam) : 0 < Real.sin φ :=
  Real.sin_pos_of_pos_of_lt_pi h.phi_pos
    (lt_of_le_of_lt h.phi_le_pi_div_two (by linarith [Real.pi_pos]))
/-- Under `LambdaCondition`, `0 ≤ cos φ`. -/
theorem cos_phi_nonneg (h : LambdaCondition L κ φ lam) : 0 ≤ Real.cos φ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.phi_pos, Real.pi_pos], h.phi_le_pi_div_two⟩
/-- Under `LambdaCondition`, `0 < 1 - cos φ`. -/
theorem one_sub_cos_phi_pos (h : LambdaCondition L κ φ lam) : 0 < 1 - Real.cos φ := by
  have hlt : Real.cos φ < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨h.phi_pos.le, h.phi_le_pi_div_two.trans (by linarith [Real.pi_pos])⟩ h.phi_pos
  rw [Real.cos_zero] at hlt; linarith
/-- Under `LambdaCondition` with `0 ≤ L` and `0 < κ`, `0 < lam`. -/
theorem lam_pos (h : LambdaCondition L κ φ lam) (hL : 0 ≤ L) (hκ : 0 < κ) : 0 < lam :=
  lt_of_le_of_lt ((show 0 ≤ 2 * Real.sqrt 2 * L / Real.sqrt κ / Real.sin φ ^ 2 by
    positivity).trans (le_max_left _ _)) h.2.2
/-- Cleared-denominator form of the first branch of `LambdaCondition`. -/
theorem two_mul_lt_lam_mul_sin_sq (h : LambdaCondition L κ φ lam) :
    2 * Real.sqrt 2 * L / Real.sqrt κ < lam * Real.sin φ ^ 2 :=
  (div_lt_iff₀ (sq_pos_of_pos h.sin_phi_pos)).mp (lt_of_le_of_lt (le_max_left _ _) h.2.2)
/-- Cleared-denominator form of the second branch of `LambdaCondition`. -/
theorem lt_two_mul_lam_mul_one_sub_cos (h : LambdaCondition L κ φ lam) :
    Real.sqrt 2 * L / Real.sqrt κ < 2 * lam * (1 - Real.cos φ) := by
  have hlt := (div_lt_iff₀ (mul_pos zero_lt_two h.one_sub_cos_phi_pos)).mp
    (lt_of_le_of_lt (le_max_right _ _) h.2.2)
  linarith

end LambdaCondition

end BalanceAndRate

end Assumptions

/-! ### 4. Quadratic Lyapunov Function -/

section Lyapunov

variable {d : ℕ}

/-- Quadratic Lyapunov component `V(x, v) = a ‖x‖^2 + b ‖v‖^2 + c ⟪x, v⟫`. -/
def lyapunovQuad (a b c : ℝ) (p : PhaseSpace d) : ℝ :=
  a * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2 + c * ⟪p.1, p.2⟫_ℝ
/-- Definitional unfolding of `lyapunovQuad`. -/
theorem lyapunovQuad_def (a b c : ℝ) (p : PhaseSpace d) :
    lyapunovQuad a b c p = a * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2 + c * ⟪p.1, p.2⟫_ℝ := rfl
/-- Pointwise evaluation of `lyapunovQuad`. -/
@[simp, grind =] theorem lyapunovQuad_apply (a b c : ℝ) (p : PhaseSpace d) :
    lyapunovQuad a b c p = a * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2 + c * ⟪p.1, p.2⟫_ℝ := rfl

/-- Shifted Lyapunov function `W(x, v) = 1 + V(x, v)`. -/
def lyapunovW (a b c : ℝ) (p : PhaseSpace d) : ℝ := 1 + lyapunovQuad a b c p
/-- Definitional unfolding of `lyapunovW`. -/
theorem lyapunovW_def (a b c : ℝ) (p : PhaseSpace d) :
    lyapunovW a b c p = 1 + lyapunovQuad a b c p := rfl
/-- Pointwise evaluation of `lyapunovW`. -/
@[simp, grind =] theorem lyapunovW_apply (a b c : ℝ) (p : PhaseSpace d) :
    lyapunovW a b c p = 1 + lyapunovQuad a b c p := rfl

/-- Smoothness of `lyapunovQuad a b c` of any order `n`. -/
theorem contDiff_lyapunovQuad {n : WithTop ℕ∞} (a b c : ℝ) :
    ContDiff ℝ n (lyapunovQuad (d := d) a b c) :=
  ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))).add
    (contDiff_const.mul contDiff_inner)
/-- Smoothness of `lyapunovW a b c` of any order `n`. -/
theorem contDiff_lyapunovW {n : WithTop ℕ∞} (a b c : ℝ) :
    ContDiff ℝ n (lyapunovW (d := d) a b c) := contDiff_const.add (contDiff_lyapunovQuad a b c)
/-- Continuity of `lyapunovQuad a b c`. -/
theorem continuous_lyapunovQuad (a b c : ℝ) : Continuous (lyapunovQuad (d := d) a b c) :=
  (contDiff_lyapunovQuad (n := 0) a b c).continuous
/-- Continuity of `lyapunovW a b c`. -/
theorem continuous_lyapunovW (a b c : ℝ) : Continuous (lyapunovW (d := d) a b c) :=
  (contDiff_lyapunovW (n := 0) a b c).continuous
/-- Measurability of `lyapunovQuad a b c`. -/
theorem measurable_lyapunovQuad (a b c : ℝ) : Measurable (lyapunovQuad (d := d) a b c) :=
  (continuous_lyapunovQuad a b c).measurable
/-- Measurability of `lyapunovW a b c`. -/
theorem measurable_lyapunovW (a b c : ℝ) : Measurable (lyapunovW (d := d) a b c) :=
  (continuous_lyapunovW a b c).measurable

/-- Coercive lower and upper quadratic bounds on `lyapunovQuad a b c`. -/
theorem lyapunovQuad_coercive {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ p : PhaseSpace d,
      c_lo * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ lyapunovQuad a b c p ∧
        lyapunovQuad a b c p ≤ c_hi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  let c_lo : ℝ := (a * b - c ^ 2 / 4) / (a + b)
  let c_hi : ℝ := max a b + |c| / 2
  have hab : 0 < a + b := add_pos ha hb
  refine ⟨c_lo, div_pos (sub_pos.mpr hdisc) hab, c_hi, by dsimp [c_hi]; positivity,
    fun p ↦ ⟨?_, ?_⟩⟩
  · have ha' : 0 < a - c_lo := by
      rw [show a - c_lo = (a ^ 2 + c ^ 2 / 4) / (a + b) by dsimp [c_lo]; field_simp; ring]
      positivity
    have hquad : 4 * (a - c_lo) * (b - c_lo) - c ^ 2 = 4 * c_lo ^ 2 := by
      dsimp [c_lo]; field_simp; ring
    have hnonneg : 0 ≤ (2 * (a - c_lo) * ‖p.1‖ - |c| * ‖p.2‖) ^ 2 +
        (4 * (a - c_lo) * (b - c_lo) - c ^ 2) * ‖p.2‖ ^ 2 := by rw [hquad]; positivity
    have hmul : 0 ≤ 4 * (a - c_lo) *
        ((a - c_lo) * ‖p.1‖ ^ 2 + (b - c_lo) * ‖p.2‖ ^ 2 - |c| * (‖p.1‖ * ‖p.2‖)) := by
      have hsq : |c| ^ 2 = c ^ 2 := sq_abs c; nlinarith
    have hform : 0 ≤ (a - c_lo) * ‖p.1‖ ^ 2 + (b - c_lo) * ‖p.2‖ ^ 2 - |c| * (‖p.1‖ * ‖p.2‖) := by
      nlinarith
    have hcs : -(c * ⟪p.1, p.2⟫_ℝ) ≤ |c| * (‖p.1‖ * ‖p.2‖) :=
      (neg_le_abs _).trans <| (abs_mul _ _).trans_le <|
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c)
    rw [lyapunovQuad_apply]; linarith
  · have hcs : c * ⟪p.1, p.2⟫_ℝ ≤ |c| * (‖p.1‖ * ‖p.2‖) :=
      (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c)
    have hcross : |c| * (‖p.1‖ * ‖p.2‖) ≤ (|c| / 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖), abs_nonneg c]
    rw [lyapunovQuad_apply]; dsimp [c_hi]
    nlinarith [le_max_left a b, le_max_right a b, sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

/-- Nonnegativity of `lyapunovQuad a b c` under positive-definiteness conditions. -/
theorem lyapunovQuad_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (p : PhaseSpace d) : 0 ≤ lyapunovQuad a b c p := by
  obtain ⟨c_lo, hc_lo, _, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
  exact (mul_nonneg hc_lo.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hcoer p).1

/-- `1 ≤ lyapunovW a b c p` under positive-definiteness conditions. -/
theorem one_le_lyapunovW {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (p : PhaseSpace d) : 1 ≤ lyapunovW a b c p := by
  rw [lyapunovW_apply]; linarith [lyapunovQuad_nonneg (d := d) ha hb hdisc p]

/-- Strict positivity of `lyapunovW a b c p` under positive-definiteness conditions. -/
theorem lyapunovW_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (p : PhaseSpace d) : 0 < lyapunovW a b c p :=
  lt_of_lt_of_le zero_lt_one (one_le_lyapunovW ha hb hdisc p)

/-- Compactness of every sublevel set `{p : PhaseSpace d | lyapunovW a b c p ≤ R}`. -/
theorem isCompact_lyapunovSublevel {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b) (R : ℝ) :
    IsCompact {p : PhaseSpace d | lyapunovW a b c p ≤ R} := by
  obtain ⟨c_lo, hc_lo, _, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
  let rad : ℝ := 1 + max ((R - 1) / c_lo) 0
  have hsub : {p : PhaseSpace d | lyapunovW a b c p ≤ R} ⊆
      Metric.closedBall (0 : PhaseSpace d) rad := fun p hp ↦ by
    rw [Set.mem_ofPred_eq, lyapunovW_apply] at hp; rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖p‖ ^ 2 ≤ (R - 1) / c_lo :=
      (le_div_iff₀ hc_lo).mpr (by nlinarith [(hcoer p).1, norm_phase_sq_le p])
    have hnorm_le : ‖p‖ ≤ 1 + ‖p‖ ^ 2 := by
      rcases le_or_gt ‖p‖ 1 with h1 | h1 <;> [linarith [sq_nonneg ‖p‖]; nlinarith]
    exact hnorm_le.trans (by
      dsimp [rad]; linarith [hnorm_sq.trans (le_max_left ((R - 1) / c_lo) 0)])
  exact (isCompact_closedBall (0 : PhaseSpace d) rad).of_isClosed_subset
    (isClosed_le (continuous_lyapunovW a b c) continuous_const) hsub

/-- Unit-ball growth control `1 + V q ≤ C * (1 + V p)` for `‖p - q‖ ≤ 1`. -/
theorem lyapunovQuad_ball_growth {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b) :
    ∃ C > 0, ∀ p q : PhaseSpace d, ‖p - q‖ ≤ 1 →
      1 + lyapunovQuad a b c q ≤ C * (1 + lyapunovQuad a b c p) := by
  obtain ⟨c_lo, hc_lo, c_hi, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
  let C : ℝ := max (1 + 4 * c_hi) (2 * c_hi / c_lo)
  refine ⟨C, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun p q hpq ↦ ?_⟩
  have hq1 : ‖q.1‖ ≤ ‖p.1‖ + 1 := by
    calc ‖q.1‖ = ‖p.1 - (p.1 - q.1)‖ := by abel_nf
      _ ≤ ‖p.1‖ + ‖p.1 - q.1‖ := norm_sub_le _ _
      _ ≤ ‖p.1‖ + ‖p - q‖ := by gcongr; exact norm_fst_le_phase (p - q)
      _ ≤ ‖p.1‖ + 1 := by linarith
  have hq2 : ‖q.2‖ ≤ ‖p.2‖ + 1 := by
    calc ‖q.2‖ = ‖p.2 - (p.2 - q.2)‖ := by abel_nf
      _ ≤ ‖p.2‖ + ‖p.2 - q.2‖ := norm_sub_le _ _
      _ ≤ ‖p.2‖ + ‖p - q‖ := by gcongr; exact norm_snd_le_phase (p - q)
      _ ≤ ‖p.2‖ + 1 := by linarith
  have hq1_sq : ‖q.1‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hq1 2, sq_nonneg (‖p.1‖ - 1)]
  have hq2_sq : ‖q.2‖ ^ 2 ≤ 2 * ‖p.2‖ ^ 2 + 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hq2 2, sq_nonneg (‖p.2‖ - 1)]
  have hquad_p : 2 * c_hi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ (2 * c_hi / c_lo) * lyapunovQuad a b c p := by
    have hmul := mul_le_mul_of_nonneg_left (hcoer p).1
      (div_nonneg (show 0 ≤ 2 * c_hi by linarith) hc_lo.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hc_lo.ne'] at hmul; exact hmul
  have hVp : 0 ≤ lyapunovQuad a b c p := lyapunovQuad_nonneg ha hb hdisc p
  nlinarith [(hcoer q).2, le_max_left (1 + 4 * c_hi) (2 * c_hi / c_lo),
    le_max_right (1 + 4 * c_hi) (2 * c_hi / c_lo)]

/-- Linear norm dominance `‖p‖ ≤ C * lyapunovW a b c p`. -/
theorem norm_phase_le_mul_lyapunovW {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b) :
    ∃ C > 0, ∀ p : PhaseSpace d, ‖p‖ ≤ C * lyapunovW a b c p := by
  obtain ⟨c_lo, hc_lo, _, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
  refine ⟨max 1 c_lo⁻¹, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun p ↦ ?_⟩
  have hnorm : ‖p‖ ≤ 1 + ‖p‖ ^ 2 := by
    rcases le_or_gt ‖p‖ 1 with h1 | h1 <;> [linarith [sq_nonneg ‖p‖]; nlinarith]
  have hsq : ‖p‖ ^ 2 ≤ c_lo⁻¹ * lyapunovQuad a b c p := by
    have hmul := mul_le_mul_of_nonneg_left (hcoer p).1 (inv_nonneg.mpr hc_lo.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc_lo.ne', one_mul] at hmul
    exact (norm_phase_sq_le p).trans hmul
  have hVp : 0 ≤ lyapunovQuad a b c p := lyapunovQuad_nonneg ha hb hdisc p
  rw [lyapunovW_apply]; nlinarith [le_max_left (1 : ℝ) c_lo⁻¹, le_max_right (1 : ℝ) c_lo⁻¹]

end Lyapunov

/-! ### 5. Higher-Order Decay Assumption, Weighted Spaces, and Probability Metrics -/

section WeightedSpacesAndMetrics

variable {d m : ℕ}

/-- Polynomial-and-derivative growth factor combining `1 + ‖x‖ + ‖v‖` and iterated Fréchet
derivatives of `U j` and `Q · a b` up to order `8`. -/
def derivPolyFactor (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (p : PhaseSpace d) : ℝ :=
  1 + ‖p.1‖ + ‖p.2‖ + ∑ k ∈ Finset.range 9,
    ((∑ j : Fin m, ‖iteratedFDeriv ℝ k (U j) p.1‖) +
      ∑ a : Fin m, ∑ b : Fin m, ‖iteratedFDeriv ℝ k (fun x ↦ Q x a b) p.1‖)
/-- Definitional unfolding of `derivPolyFactor`. -/
theorem derivPolyFactor_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (p : PhaseSpace d) :
    derivPolyFactor U Q p = 1 + ‖p.1‖ + ‖p.2‖ + ∑ k ∈ Finset.range 9,
      ((∑ j : Fin m, ‖iteratedFDeriv ℝ k (U j) p.1‖) +
        ∑ a : Fin m, ∑ b : Fin m, ‖iteratedFDeriv ℝ k (fun x ↦ Q x a b) p.1‖) := rfl

private lemma sum_deriv_terms_nonneg (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (p : PhaseSpace d) :
    0 ≤ ∑ k ∈ Finset.range 9,
      ((∑ j : Fin m, ‖iteratedFDeriv ℝ k (U j) p.1‖) +
        ∑ a : Fin m, ∑ b : Fin m, ‖iteratedFDeriv ℝ k (fun x ↦ Q x a b) p.1‖) :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- `1 ≤ derivPolyFactor U Q p` everywhere. -/
theorem one_le_derivPolyFactor (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (p : PhaseSpace d) :
    1 ≤ derivPolyFactor U Q p := by
  rw [derivPolyFactor_def]
  linarith [norm_nonneg p.1, norm_nonneg p.2, sum_deriv_terms_nonneg U Q p]
/-- Strict positivity of `derivPolyFactor U Q p`. -/
theorem derivPolyFactor_pos (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (p : PhaseSpace d) :
    0 < derivPolyFactor U Q p := lt_of_lt_of_le zero_lt_one (one_le_derivPolyFactor U Q p)
/-- Position norm is bounded above by `derivPolyFactor U Q p`. -/
theorem norm_fst_le_derivPolyFactor (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (p : PhaseSpace d) :
    ‖p.1‖ ≤ derivPolyFactor U Q p := by
  rw [derivPolyFactor_def]; linarith [norm_nonneg p.2, sum_deriv_terms_nonneg U Q p]
/-- Velocity norm is bounded above by `derivPolyFactor U Q p`. -/
theorem norm_snd_le_derivPolyFactor (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (p : PhaseSpace d) :
    ‖p.2‖ ≤ derivPolyFactor U Q p := by
  rw [derivPolyFactor_def]; linarith [norm_nonneg p.1, sum_deriv_terms_nonneg U Q p]

private lemma deriv_k_le_derivPolyFactor (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (p : PhaseSpace d) {k : ℕ} (hk : k ≤ 8) :
    (∑ i : Fin m, ‖iteratedFDeriv ℝ k (U i) p.1‖) +
      ∑ a : Fin m, ∑ b : Fin m, ‖iteratedFDeriv ℝ k (fun x ↦ Q x a b) p.1‖ ≤
        derivPolyFactor U Q p := by
  have hsum_le := Finset.single_le_sum (f := fun k' ↦
      (∑ i : Fin m, ‖iteratedFDeriv ℝ k' (U i) p.1‖) +
        ∑ a : Fin m, ∑ b : Fin m, ‖iteratedFDeriv ℝ k' (fun x ↦ Q x a b) p.1‖)
    (fun _ _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [derivPolyFactor_def]; linarith [norm_nonneg p.1, norm_nonneg p.2]

/-- Any iterated derivative of `U j` of order `k ≤ 8` is bounded in norm by `derivPolyFactor`. -/
theorem norm_iteratedFDeriv_U_le_derivPolyFactor
    (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (p : PhaseSpace d) {k : ℕ} (hk : k ≤ 8) (j : Fin m) :
    ‖iteratedFDeriv ℝ k (U j) p.1‖ ≤ derivPolyFactor U Q p := by
  have hj := Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ k (U i) p.1‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  have hq : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, ‖iteratedFDeriv ℝ k (fun x ↦ Q x a b) p.1‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith [deriv_k_le_derivPolyFactor U Q p hk]

/-- Any iterated derivative of `x ↦ Q x a b` of order `k ≤ 8` is bounded in norm by
`derivPolyFactor`. -/
theorem norm_iteratedFDeriv_Q_le_derivPolyFactor
    (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (p : PhaseSpace d) {k : ℕ} (hk : k ≤ 8) (a b : Fin m) :
    ‖iteratedFDeriv ℝ k (fun x ↦ Q x a b) p.1‖ ≤ derivPolyFactor U Q p := by
  have hb := Finset.single_le_sum (f := fun b' ↦ ‖iteratedFDeriv ℝ k (fun x ↦ Q x a b') p.1‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)
  have ha := Finset.single_le_sum
    (f := fun a' ↦ ∑ b' : Fin m, ‖iteratedFDeriv ℝ k (fun x ↦ Q x a' b') p.1‖)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
  have hu : 0 ≤ ∑ i : Fin m, ‖iteratedFDeriv ℝ k (U i) p.1‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith [deriv_k_le_derivPolyFactor U Q p hk]

/-- Continuity of `derivPolyFactor U Q` when `U i` and `Q · i j` are `C⁸`. -/
theorem continuous_derivPolyFactor {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ i, ContDiff ℝ 8 (U i)) (hQ : ∀ i j, ContDiff ℝ 8 (fun x ↦ Q x i j)) :
    Continuous (derivPolyFactor U Q) := by
  unfold derivPolyFactor
  refine (((continuous_const.add (continuous_norm.comp continuous_fst)).add
    (continuous_norm.comp continuous_snd))).add (continuous_finset_sum_aux _ fun k hk ↦ ?_)
  have hk8 : k ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (continuous_finset_sum_aux _ fun j _ ↦ ?_).add
    (continuous_finset_sum_aux _ fun a _ ↦ continuous_finset_sum_aux _ fun b _ ↦ ?_)
  · exact (((hU j).continuous_iteratedFDeriv (mod_cast hk8)).comp continuous_fst).norm
  · exact (((hQ a b).continuous_iteratedFDeriv (mod_cast hk8)).comp continuous_fst).norm

/-- Eighth-order regularity and polynomial-Lyapunov decay assumption. -/
def IsAssumption3 (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (a b c : ℝ) : Prop :=
  (∀ i, ContDiff ℝ 8 (U i)) ∧ (∀ i j, ContDiff ℝ 8 (fun x ↦ Q x i j)) ∧
    ∀ (N : ℕ) (i : Fin m), Integrable (fun p : PhaseSpace d ↦
      derivPolyFactor U Q p ^ N * lyapunovW a b c p * Real.exp (-U i p.1 - ‖p.2‖ ^ 2 / 2))
      volume
/-- Definitional unfolding of `IsAssumption3`. -/
theorem isAssumption3_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (a b c : ℝ) :
    IsAssumption3 U Q a b c ↔ (∀ i, ContDiff ℝ 8 (U i)) ∧
      (∀ i j, ContDiff ℝ 8 (fun x ↦ Q x i j)) ∧ ∀ (N : ℕ) (i : Fin m),
        Integrable (fun p : PhaseSpace d ↦ derivPolyFactor U Q p ^ N * lyapunovW a b c p *
          Real.exp (-U i p.1 - ‖p.2‖ ^ 2 / 2)) volume := Iff.rfl
/-- Characterization equivalence for `IsAssumption3`. -/
theorem isAssumption3_iff {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {a b c : ℝ} :
    IsAssumption3 U Q a b c ↔ (∀ i, ContDiff ℝ 8 (U i)) ∧
      (∀ i j, ContDiff ℝ 8 (fun x ↦ Q x i j)) ∧ ∀ (N : ℕ) (i : Fin m),
        Integrable (fun p : PhaseSpace d ↦ derivPolyFactor U Q p ^ N * lyapunovW a b c p *
          Real.exp (-U i p.1 - ‖p.2‖ ^ 2 / 2)) volume := Iff.rfl

namespace IsAssumption3

variable {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {a b c : ℝ}

/-- Extract `C⁸` regularity of potentials from `IsAssumption3`. -/
theorem contDiff_U (h : IsAssumption3 U Q a b c) (i : Fin m) : ContDiff ℝ 8 (U i) := h.1 i
/-- Extract `C⁸` regularity of switching rates from `IsAssumption3`. -/
theorem contDiff_Q (h : IsAssumption3 U Q a b c) (i j : Fin m) :
    ContDiff ℝ 8 (fun x ↦ Q x i j) := h.2.1 i j
/-- Extract polynomial-Lyapunov weighted integrability from `IsAssumption3`. -/
theorem integrable_derivPolyFactor_pow (h : IsAssumption3 U Q a b c) (N : ℕ) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦
      derivPolyFactor U Q p ^ N * lyapunovW a b c p * Real.exp (-U i p.1 - ‖p.2‖ ^ 2 / 2))
      volume := h.2.2 N i
/-- Specializing `N = 0` gives integrability of `lyapunovW` against the regime Gibbs weight. -/
theorem integrable_lyapunovW_mul_exp (h : IsAssumption3 U Q a b c) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦
      lyapunovW a b c p * Real.exp (-U i p.1 - ‖p.2‖ ^ 2 / 2)) volume := by
  simpa using h.integrable_derivPolyFactor_pow 0 i

end IsAssumption3

/-- Weighted supremum norm `‖φ‖_{L^∞_V} = sup_z |φ z| / (1 + V z.1)`. -/
def normLInfV (V : PhaseSpace d → ℝ) (φ : RegimeState d m → ℝ) : ℝ :=
  sSup (Set.range fun z ↦ |φ z| / (1 + V z.1))
/-- Definitional unfolding of `normLInfV`. -/
theorem normLInfV_def (V : PhaseSpace d → ℝ) (φ : RegimeState d m → ℝ) :
    normLInfV V φ = sSup (Set.range fun z ↦ |φ z| / (1 + V z.1)) := rfl
/-- Membership predicate `φ ∈ L^∞_V`. -/
def InLInfV (V : PhaseSpace d → ℝ) (φ : RegimeState d m → ℝ) : Prop :=
  Measurable φ ∧ BddAbove (Set.range fun z ↦ |φ z| / (1 + V z.1))
/-- Definitional unfolding of `InLInfV`. -/
theorem inLInfV_def (V : PhaseSpace d → ℝ) (φ : RegimeState d m → ℝ) :
    InLInfV V φ ↔ Measurable φ ∧ BddAbove (Set.range fun z ↦ |φ z| / (1 + V z.1)) := Iff.rfl
/-- Characterization equivalence for `InLInfV`. -/
@[simp, grind =] theorem inLInfV_iff {V : PhaseSpace d → ℝ} {φ : RegimeState d m → ℝ} :
    InLInfV V φ ↔ Measurable φ ∧ BddAbove (Set.range fun z ↦ |φ z| / (1 + V z.1)) := Iff.rfl

/-- Nonnegativity of `normLInfV` whenever `0 ≤ V p`. -/
theorem normLInfV_nonneg {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p)
    (φ : RegimeState d m → ℝ) : 0 ≤ normLInfV V φ :=
  Real.sSup_nonneg fun _ ⟨z, hz⟩ ↦ hz ▸ div_nonneg (abs_nonneg _) (by linarith [hV z.1])

/-- Pointwise bound `|φ z| ≤ normLInfV V φ * (1 + V z.1)` for `φ ∈ L^∞_V`. -/
theorem abs_apply_le_normLInfV_mul {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p)
    {φ : RegimeState d m → ℝ} (hφ : InLInfV V φ) (z : RegimeState d m) :
    |φ z| ≤ normLInfV V φ * (1 + V z.1) :=
  (div_le_iff₀ (by linarith [hV z.1])).mp (le_csSup hφ.2 ⟨z, rfl⟩)

/-- A measurable function satisfying `|φ z| ≤ C * (1 + V z.1)` belongs to `L^∞_V` with norm
at most `C`. -/
theorem inLInfV_and_normLInfV_le_of_forall {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p)
    {φ : RegimeState d m → ℝ} (hm : Measurable φ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ z, |φ z| ≤ C * (1 + V z.1)) :
    InLInfV V φ ∧ normLInfV V φ ≤ C := by
  have hdiv : ∀ z : RegimeState d m, |φ z| / (1 + V z.1) ≤ C := fun z ↦
    (div_le_iff₀ (by linarith [hV z.1])).mpr (hle z)
  exact ⟨⟨hm, C, fun _ ⟨z, hz⟩ ↦ hz ▸ hdiv z⟩, Real.sSup_le (fun _ ⟨z, hz⟩ ↦ hz ▸ hdiv z) hC⟩

/-- Weighted `L^1` norm `‖g‖_{L^{1,V}} = ∑ i, ∫ p, |g (p, i)| * (1 + V p)`. -/
def normL1V (V : PhaseSpace d → ℝ) (g : RegimeState d m → ℝ) : ℝ :=
  ∑ i : Fin m, ∫ p : PhaseSpace d, |g (p, i)| * (1 + V p)
/-- Definitional unfolding of `normL1V`. -/
theorem normL1V_def (V : PhaseSpace d → ℝ) (g : RegimeState d m → ℝ) :
    normL1V V g = ∑ i : Fin m, ∫ p : PhaseSpace d, |g (p, i)| * (1 + V p) := rfl
/-- Membership predicate `g ∈ L^{1,V}`. -/
def InL1V (V : PhaseSpace d → ℝ) (g : RegimeState d m → ℝ) : Prop :=
  ∀ i : Fin m, Integrable (fun p : PhaseSpace d ↦ |g (p, i)| * (1 + V p)) volume
/-- Definitional unfolding of `InL1V`. -/
theorem inL1V_def (V : PhaseSpace d → ℝ) (g : RegimeState d m → ℝ) :
    InL1V V g ↔ ∀ i : Fin m, Integrable (fun p : PhaseSpace d ↦ |g (p, i)| * (1 + V p)) volume :=
  Iff.rfl
/-- Characterization equivalence for `InL1V`. -/
@[simp, grind =] theorem inL1V_iff {V : PhaseSpace d → ℝ} {g : RegimeState d m → ℝ} :
    InL1V V g ↔ ∀ i : Fin m, Integrable (fun p : PhaseSpace d ↦ |g (p, i)| * (1 + V p)) volume :=
  Iff.rfl

/-- Nonnegativity of `normL1V` when `0 ≤ V p`. -/
theorem normL1V_nonneg {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p) (g : RegimeState d m → ℝ) :
    0 ≤ normL1V V g :=
  Finset.sum_nonneg fun i _ ↦ integral_nonneg fun p ↦
    mul_nonneg (abs_nonneg _) (by linarith [hV p])

/-- `normL1V V g` equals the `refMeasure d m` integral of `|g z| * (1 + V z.1)`. -/
theorem normL1V_eq_integral_refMeasure {V : PhaseSpace d → ℝ} {g : RegimeState d m → ℝ}
    (hg : InL1V V g) : normL1V V g = ∫ z, |g z| * (1 + V z.1) ∂refMeasure d m :=
  (integral_refMeasure ((integrable_refMeasure_iff
    (f := fun z : RegimeState d m ↦ |g z| * (1 + V z.1))).mpr (inL1V_iff.mp hg))).symm

/-- Integrability of `φ (p, i) * g (p, i)` for `φ ∈ L^∞_V` and measurable `g ∈ L^{1,V}`. -/
theorem integrable_mul_of_inLInfV_inL1V {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p)
    {φ g : RegimeState d m → ℝ} (hφ : InLInfV V φ) (hg : InL1V V g)
    (hg_meas : ∀ i, AEStronglyMeasurable (fun p : PhaseSpace d ↦ g (p, i)) volume) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦ φ (p, i) * g (p, i)) volume := by
  refine ((inL1V_iff.mp hg i).const_mul (normLInfV V φ)).mono'
    ((hφ.1.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul (hg_meas i))
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |φ (p, i)| * |g (p, i)|
      ≤ (normLInfV V φ * (1 + V p)) * |g (p, i)| :=
        mul_le_mul_of_nonneg_right (abs_apply_le_normLInfV_mul hV hφ (p, i)) (abs_nonneg _)
    _ = normLInfV V φ * (|g (p, i)| * (1 + V p)) := by ring

/-- Duality pairing bound `|∑ i, ∫ p, φ (p, i) * g (p, i)| ≤ normLInfV V φ * normL1V V g`. -/
theorem abs_sum_integral_mul_le_normLInfV_mul_normL1V {V : PhaseSpace d → ℝ}
    (hV : ∀ p, 0 ≤ V p) {φ g : RegimeState d m → ℝ} (hφ : InLInfV V φ) (hg : InL1V V g)
    (hg_meas : ∀ i, AEStronglyMeasurable (fun p : PhaseSpace d ↦ g (p, i)) volume) :
    |∑ i : Fin m, ∫ p : PhaseSpace d, φ (p, i) * g (p, i)| ≤ normLInfV V φ * normL1V V g := by
  calc |∑ i : Fin m, ∫ p : PhaseSpace d, φ (p, i) * g (p, i)|
      ≤ ∑ i : Fin m, |∫ p : PhaseSpace d, φ (p, i) * g (p, i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∫ p : PhaseSpace d, |φ (p, i) * g (p, i)| :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun p : PhaseSpace d ↦ φ (p, i) * g (p, i))
    _ ≤ ∑ i : Fin m, ∫ p : PhaseSpace d, normLInfV V φ * (|g (p, i)| * (1 + V p)) :=
        Finset.sum_le_sum fun i _ ↦ integral_mono
          (integrable_mul_of_inLInfV_inL1V hV hφ hg hg_meas i).abs
          ((inL1V_iff.mp hg i).const_mul _) fun p ↦ by
            rw [abs_mul]
            calc |φ (p, i)| * |g (p, i)|
                ≤ (normLInfV V φ * (1 + V p)) * |g (p, i)| :=
                  mul_le_mul_of_nonneg_right
                    (abs_apply_le_normLInfV_mul hV hφ (p, i)) (abs_nonneg _)
              _ = normLInfV V φ * (|g (p, i)| * (1 + V p)) := by ring
    _ = normLInfV V φ * normL1V V g := by
        simp_rw [integral_const_mul, ← Finset.mul_sum, normL1V_def]

/-- Weighted total variation distance associated with `V`. -/
def weightedTVDistV (V : PhaseSpace d → ℝ) (μ ν : Measure (RegimeState d m)) : ℝ :=
  sSup {r : ℝ | ∃ φ : RegimeState d m → ℝ,
    InLInfV V φ ∧ normLInfV V φ ≤ 1 ∧ r = |∫ z, φ z ∂μ - ∫ z, φ z ∂ν|}
/-- Definitional unfolding of `weightedTVDistV`. -/
theorem weightedTVDistV_def (V : PhaseSpace d → ℝ) (μ ν : Measure (RegimeState d m)) :
    weightedTVDistV V μ ν = sSup {r : ℝ | ∃ φ : RegimeState d m → ℝ,
      InLInfV V φ ∧ normLInfV V φ ≤ 1 ∧ r = |∫ z, φ z ∂μ - ∫ z, φ z ∂ν|} := rfl

/-- When `0 ≤ V p`, `weightedTVDistV V μ ν` equals
`ProbabilityTheory.weightedTVDist (fun z ↦ 1 + V z.1) μ ν`. -/
theorem weightedTVDistV_eq_weightedTVDist {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p)
    (μ ν : Measure (RegimeState d m)) :
    weightedTVDistV V μ ν = ProbabilityTheory.weightedTVDist (fun z ↦ 1 + V z.1) μ ν := by
  rw [weightedTVDistV_def, ProbabilityTheory.weightedTVDist_def]; congr 1; ext r
  constructor
  · rintro ⟨φ, hφ, hnorm, rfl⟩
    refine ⟨φ, hφ.1, fun z ↦ ?_, rfl⟩
    calc |φ z| ≤ normLInfV V φ * (1 + V z.1) := abs_apply_le_normLInfV_mul hV hφ z
      _ ≤ 1 * (1 + V z.1) := mul_le_mul_of_nonneg_right hnorm (by linarith [hV z.1])
      _ = 1 + V z.1 := one_mul _
  · rintro ⟨h, hm, hle, rfl⟩
    have hres := inLInfV_and_normLInfV_le_of_forall hV hm zero_le_one (fun z ↦ by simpa using hle z)
    exact ⟨h, hres.1, hres.2, rfl⟩

/-- Nonnegativity of `weightedTVDistV`. -/
@[simp] theorem weightedTVDistV_nonneg (V : PhaseSpace d → ℝ) (μ ν : Measure (RegimeState d m)) :
    0 ≤ weightedTVDistV V μ ν := Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
/-- Self-distance vanishes for `weightedTVDistV`. -/
@[simp] theorem weightedTVDistV_self (V : PhaseSpace d → ℝ) (μ : Measure (RegimeState d m)) :
    weightedTVDistV V μ μ = 0 := by
  refine le_antisymm ?_ (weightedTVDistV_nonneg V μ μ)
  rw [weightedTVDistV_def]; exact Real.sSup_le (fun _ ⟨_, _, _, hr⟩ ↦ by simp [hr]) le_rfl
/-- Symmetry of `weightedTVDistV`. -/
theorem weightedTVDistV_symm (V : PhaseSpace d → ℝ) (μ ν : Measure (RegimeState d m)) :
    weightedTVDistV V μ ν = weightedTVDistV V ν μ := by
  simp only [weightedTVDistV_def, abs_sub_comm]

/-- Jordan-Hahn integral representation of `weightedTVDistV`. -/
theorem weightedTVDistV_eq_integral_sub_inf {V : PhaseSpace d → ℝ}
    (hVm : Measurable V) (hV : ∀ p, 0 ≤ V p) {μ ν : Measure (RegimeState d m)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hVμ : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) μ)
    (hVν : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) ν) :
    weightedTVDistV V μ ν =
      ∫ z, (1 + V z.1) ∂(μ - μ ⊓ ν) + ∫ z, (1 + V z.1) ∂(ν - μ ⊓ ν) := by
  rw [weightedTVDistV_eq_weightedTVDist hV]
  exact ProbabilityTheory.weightedTVDist_eq_integral_sub_inf
    (measurable_const.add (hVm.comp measurable_fst)) (fun z ↦ by linarith [hV z.1]) hVμ hVν

/-- Triangle inequality for `weightedTVDistV`. -/
theorem weightedTVDistV_triangle {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p)
    {μ₁ μ₂ μ₃ : Measure (RegimeState d m)}
    (h1 : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) μ₁)
    (h2 : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) μ₂)
    (h3 : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) μ₃) :
    weightedTVDistV V μ₁ μ₃ ≤ weightedTVDistV V μ₁ μ₂ + weightedTVDistV V μ₂ μ₃ := by
  simp_rw [weightedTVDistV_eq_weightedTVDist hV]
  exact ProbabilityTheory.weightedTVDist_triangle h1 h2 h3

/-- Observable difference bound for `weightedTVDistV`. -/
theorem abs_integral_sub_le_weightedTVDistV {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p)
    {μ ν : Measure (RegimeState d m)}
    (hμ : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) μ)
    (hν : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) ν)
    {φ : RegimeState d m → ℝ} (hφ : InLInfV V φ) (hnorm : normLInfV V φ ≤ 1) :
    |∫ z, φ z ∂μ - ∫ z, φ z ∂ν| ≤ weightedTVDistV V μ ν := by
  rw [weightedTVDistV_eq_weightedTVDist hV]
  refine ProbabilityTheory.abs_integral_sub_le_weightedTVDist hμ hν hφ.1 fun z ↦ ?_
  calc |φ z| ≤ normLInfV V φ * (1 + V z.1) := abs_apply_le_normLInfV_mul hV hφ z
    _ ≤ 1 * (1 + V z.1) := mul_le_mul_of_nonneg_right hnorm (by linarith [hV z.1])
    _ = 1 + V z.1 := one_mul _

/-- Total variation norm `‖μ - ν‖_TV = sup { |∫ φ dμ - ∫ φ dν| : φ measurable, |φ| ≤ 1 }`. -/
def tvDistNorm (μ ν : Measure (RegimeState d m)) : ℝ :=
  sSup {r : ℝ | ∃ φ : RegimeState d m → ℝ,
    Measurable φ ∧ (∀ z, |φ z| ≤ 1) ∧ r = |∫ z, φ z ∂μ - ∫ z, φ z ∂ν|}
/-- Definitional unfolding of `tvDistNorm`. -/
theorem tvDistNorm_def (μ ν : Measure (RegimeState d m)) :
    tvDistNorm μ ν = sSup {r : ℝ | ∃ φ : RegimeState d m → ℝ,
      Measurable φ ∧ (∀ z, |φ z| ≤ 1) ∧ r = |∫ z, φ z ∂μ - ∫ z, φ z ∂ν|} := rfl
/-- `tvDistNorm μ ν` equals `ProbabilityTheory.weightedTVDist (fun _ ↦ 1) μ ν`. -/
theorem tvDistNorm_eq_weightedTVDist_one (μ ν : Measure (RegimeState d m)) :
    tvDistNorm μ ν = ProbabilityTheory.weightedTVDist (fun _ ↦ 1) μ ν := rfl
/-- On finite measures, `tvDistNorm μ ν` coincides with `MeasureTheory.tvDist μ ν`. -/
theorem tvDistNorm_eq_tvDist (μ ν : Measure (RegimeState d m))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDistNorm μ ν = MeasureTheory.tvDist μ ν := ProbabilityTheory.weightedTVDist_one μ ν
/-- Nonnegativity of `tvDistNorm`. -/
@[simp] theorem tvDistNorm_nonneg (μ ν : Measure (RegimeState d m)) : 0 ≤ tvDistNorm μ ν :=
  ProbabilityTheory.weightedTVDist_nonneg _ μ ν
/-- Self-distance vanishes for `tvDistNorm`. -/
@[simp] theorem tvDistNorm_self (μ : Measure (RegimeState d m)) : tvDistNorm μ μ = 0 :=
  ProbabilityTheory.weightedTVDist_self _ μ
/-- Symmetry of `tvDistNorm`. -/
theorem tvDistNorm_symm (μ ν : Measure (RegimeState d m)) : tvDistNorm μ ν = tvDistNorm ν μ :=
  ProbabilityTheory.weightedTVDist_symm _ μ ν

/-- `tvDistNorm` is dominated by `weightedTVDistV V`. -/
theorem tvDistNorm_le_weightedTVDistV {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p)
    {μ ν : Measure (RegimeState d m)}
    (hμ : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) μ)
    (hν : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) ν) :
    tvDistNorm μ ν ≤ weightedTVDistV V μ ν := by
  rw [tvDistNorm_eq_weightedTVDist_one, weightedTVDistV_eq_weightedTVDist hV]
  refine ProbabilityTheory.weightedTVDist_mono_weight
    (hμ.mono' aestronglyMeasurable_const (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg zero_le_one]; linarith [hV z.1]))
    (hν.mono' aestronglyMeasurable_const (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg zero_le_one]; linarith [hV z.1]))
    hμ hν fun z ↦ by linarith [hV z.1]

/-- Every `K`-Lipschitz real function on `RegimeState d m` is measurable. -/
theorem measurable_of_lipschitzWith_regimeState [PseudoMetricSpace (Fin m)] {K : NNReal}
    {φ : RegimeState d m → ℝ} (hφ : LipschitzWith K φ) : Measurable φ := by
  refine (measurable_regimeState_iff φ).mpr fun i ↦ ?_
  have hslice : LipschitzWith K (fun p : PhaseSpace d ↦ φ (p, i)) := fun p q ↦
    (hφ.edist_le_mul (p, i) (q, i)).trans_eq (by simp [Prod.edist_eq])
  exact hslice.continuous.measurable

/-- Bounded-Lipschitz distance `d_BL(μ, ν) = sup { |∫ φ dμ - ∫ φ dν| : |φ| ≤ 1, Lip(φ) ≤ 1 }`. -/
def boundedLipschitzDist [PseudoMetricSpace (Fin m)] (μ ν : Measure (RegimeState d m)) : ℝ :=
  sSup {r : ℝ | ∃ φ : RegimeState d m → ℝ,
    (∀ z, |φ z| ≤ 1) ∧ LipschitzWith 1 φ ∧ r = |∫ z, φ z ∂μ - ∫ z, φ z ∂ν|}
/-- Definitional unfolding of `boundedLipschitzDist`. -/
theorem boundedLipschitzDist_def [PseudoMetricSpace (Fin m)] (μ ν : Measure (RegimeState d m)) :
    boundedLipschitzDist μ ν = sSup {r : ℝ | ∃ φ : RegimeState d m → ℝ,
      (∀ z, |φ z| ≤ 1) ∧ LipschitzWith 1 φ ∧ r = |∫ z, φ z ∂μ - ∫ z, φ z ∂ν|} := rfl

/-- Equivalent presentation of `boundedLipschitzDist` explicitly requiring `Measurable φ`. -/
theorem boundedLipschitzDist_eq_sSup_measurable [PseudoMetricSpace (Fin m)]
    (μ ν : Measure (RegimeState d m)) :
    boundedLipschitzDist μ ν = sSup {r : ℝ | ∃ φ : RegimeState d m → ℝ,
      Measurable φ ∧ (∀ z, |φ z| ≤ 1) ∧ LipschitzWith 1 φ ∧
        r = |∫ z, φ z ∂μ - ∫ z, φ z ∂ν|} := by
  rw [boundedLipschitzDist_def]; congr 1; ext r
  exact ⟨fun ⟨φ, h1, hlip, hr⟩ ↦ ⟨φ, measurable_of_lipschitzWith_regimeState hlip, h1, hlip, hr⟩,
    fun ⟨φ, _, h1, hlip, hr⟩ ↦ ⟨φ, h1, hlip, hr⟩⟩

/-- Nonnegativity of `boundedLipschitzDist`. -/
@[simp] theorem boundedLipschitzDist_nonneg [PseudoMetricSpace (Fin m)]
    (μ ν : Measure (RegimeState d m)) : 0 ≤ boundedLipschitzDist μ ν :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
/-- Self-distance vanishes for `boundedLipschitzDist`. -/
@[simp] theorem boundedLipschitzDist_self [PseudoMetricSpace (Fin m)]
    (μ : Measure (RegimeState d m)) : boundedLipschitzDist μ μ = 0 := by
  refine le_antisymm ?_ (boundedLipschitzDist_nonneg μ μ)
  rw [boundedLipschitzDist_def]; exact Real.sSup_le (fun _ ⟨_, _, _, hr⟩ ↦ by simp [hr]) le_rfl
/-- Symmetry of `boundedLipschitzDist`. -/
theorem boundedLipschitzDist_symm [PseudoMetricSpace (Fin m)]
    (μ ν : Measure (RegimeState d m)) :
    boundedLipschitzDist μ ν = boundedLipschitzDist ν μ := by
  simp only [boundedLipschitzDist_def, abs_sub_comm]

/-- Bounded-Lipschitz distance is bounded above by `tvDistNorm` for finite measures. -/
theorem boundedLipschitzDist_le_tvDistNorm [PseudoMetricSpace (Fin m)]
    (μ ν : Measure (RegimeState d m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    boundedLipschitzDist μ ν ≤ tvDistNorm μ ν := by
  rw [boundedLipschitzDist_def]
  refine Real.sSup_le (fun r ⟨φ, h1, hlip, hr⟩ ↦ ?_) (tvDistNorm_nonneg μ ν)
  rw [hr, tvDistNorm_eq_weightedTVDist_one]
  exact ProbabilityTheory.abs_integral_sub_le_weightedTVDist
    (integrable_const 1) (integrable_const 1) (measurable_of_lipschitzWith_regimeState hlip) h1

/-- Bounded-Lipschitz distance is dominated by `weightedTVDistV V` for finite measures. -/
theorem boundedLipschitzDist_le_weightedTVDistV [PseudoMetricSpace (Fin m)]
    {V : PhaseSpace d → ℝ} (hV : ∀ p, 0 ≤ V p)
    {μ ν : Measure (RegimeState d m)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) μ)
    (hν : Integrable (fun z : RegimeState d m ↦ 1 + V z.1) ν) :
    boundedLipschitzDist μ ν ≤ weightedTVDistV V μ ν :=
  (boundedLipschitzDist_le_tvDistNorm μ ν).trans (tvDistNorm_le_weightedTVDistV hV hμ hν)

end WeightedSpacesAndMetrics

end Papers.arxiv_2606_13234
