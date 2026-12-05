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

public import Papers.arxiv_2608_03353.ConvergenceCriterion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Atom-Plus-Density Convergence (`(A)` and `(M)`) and Reference-Measure Formulation

This module formalizes assumption `(M)` (a transition density plus an atom at the starting
point), the moving/holding probability remark, the lemma that symmetry implies invariance and
reversibility, the quantitative singular-mass bound and convergence theorem under `(A)` and `(M)`,
and the reference-measure and detailed-balance formulations.

## Main declarations

* `Papers.arxiv_2608_03353.movingProb` and `Papers.arxiv_2608_03353.holdingProb`: moving
  probability `θ(x) = ∫ k(x, y) dπ(y)` and holding probability `r(x) = 1 - θ(x)`.
* `Papers.arxiv_2608_03353.HasAtomPlusDensityWith` and
  `Papers.arxiv_2608_03353.HasAtomPlusDensity`: assumption `(M)` of an absolutely continuous
  transition density plus an atom at the starting point.
* `Papers.arxiv_2608_03353.unit_dirac_holdingProb_representation_and_gt_one`,
  `Papers.arxiv_2608_03353.movingProb_le_one_of_nullSingletonClass`: the moving-probability
  bound remark.
* `Papers.arxiv_2608_03353.invariant_and_isReversible_of_ae_symm`: almost-everywhere symmetry
  of `k` implies reversibility and invariance without presupposing invariance.
* `Papers.arxiv_2608_03353.singularMass_comp_pow_le_integral_holdingProb_pow`,
  `Papers.arxiv_2608_03353.HasAtomPlusDensity.hasAsymptoticAbsCont`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_hasAtomPlusDensity`: quantitative
  singular-mass bound and convergence theorem under `(A)` and `(M)`.
* `Papers.arxiv_2608_03353.atomRefKernel`,
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_atomRefDensity`,
  `Papers.arxiv_2608_03353.ae_lintegral_mul_eq_of_detailed_balance`, and
  `Papers.arxiv_2608_03353.atomRef_isReversible_of_detailed_balance`: reference-measure
  and detailed-balance formulations.

## Source correspondence

* `\label{ass:M}` — `movingProb`, `holdingProb`, `HasAtomPlusDensityWith`, `HasAtomPlusDensity`.
* `\label{rem:thetabound}` — `unit_dirac_holdingProb_representation_and_gt_one`,
  `movingProb_le_one_of_nullSingletonClass`, `movingProb_le_one_of_nullSingletonClass_real`.
* `\label{lem:symmetry}` — `invariant_and_isReversible_of_ae_symm`.
* `\label{thm:mh}` — `HasAtomPlusDensity.hasMinorantDensity`,
  `singularMass_comp_pow_le_integral_holdingProb_pow`, `tendsto_integral_holdingProb_pow`,
  `HasAtomPlusDensity.hasAsymptoticAbsCont`, and
  `tendsto_supTVDist_and_unique_of_hasAtomPlusDensity`.
* `\label{cor:mhreference}` — `atomRefKernel`, `tendsto_supTVDist_and_unique_of_atomRefDensity`,
  `tendsto_supTVDist_and_unique_of_atomRefKernel`, and
  `tendsto_supTVDist_and_unique_of_ae_pos_atomRefDensity`.
* `\label{rem:detailedbalance}` — `ae_lintegral_mul_eq_of_detailed_balance` and
  `atomRef_isReversible_of_detailed_balance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Assumption (M), Moving Probability Bound, and Symmetry -/

section AssumptionMAndSymmetry

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The one-step moving probability `θ(x) = ∫⁻ y, (k x y : ℝ≥0∞) ∂π`. -/
noncomputable def movingProb (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) (x : 𝓧) : ℝ≥0∞ :=
  ∫⁻ y, (k x y : ℝ≥0∞) ∂π

theorem movingProb_def (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) (x : 𝓧) :
    movingProb π k x = ∫⁻ y, (k x y : ℝ≥0∞) ∂π := rfl

/-- The one-step holding (rejection) probability `r(x) = 1 - θ(x).toReal`. -/
noncomputable def holdingProb (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) (x : 𝓧) : ℝ :=
  1 - (movingProb π k x).toReal

theorem holdingProb_def (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) (x : 𝓧) :
    holdingProb π k x = 1 - (∫⁻ y, (k x y : ℝ≥0∞) ∂π).toReal := rfl

@[fun_prop]
theorem measurable_movingProb {π : Measure 𝓧} [SFinite π] {k : 𝓧 → 𝓧 → ℝ≥0}
    (hk : Measurable (Function.uncurry k)) : Measurable (movingProb π k) :=
  hk.coe_nnreal_ennreal.lintegral_prod_right

@[fun_prop]
theorem measurable_holdingProb {π : Measure 𝓧} [SFinite π] {k : 𝓧 → 𝓧 → ℝ≥0}
    (hk : Measurable (Function.uncurry k)) : Measurable (holdingProb π k) :=
  measurable_const.sub (measurable_movingProb hk).ennreal_toReal

/-- Specification of assumption `(M)` for a fixed nonnegative kernel density `k`:
`k` is jointly measurable, `(a)` `movingProb π k x ≤ 1` and `T x` decomposes into the
`π`-density `k x` plus a Dirac atom of weight `holdingProb π k x` at `x`, `(b)`
`0 < movingProb π k x` everywhere, and `(c)` `0 < k q.1 q.2` `(π.prod π)`-almost everywhere. -/
def HasAtomPlusDensityWith (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) : Prop :=
  Measurable (Function.uncurry k) ∧
    (∀ x : 𝓧, movingProb π k x ≤ 1) ∧
    (∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      T x A = (∫⁻ y in A, (k x y : ℝ≥0∞) ∂π) +
        ENNReal.ofReal (holdingProb π k x) * A.indicator 1 x) ∧
    (∀ x : 𝓧, 0 < movingProb π k x) ∧
    (∀ᵐ q ∂(π.prod π), 0 < k q.1 q.2)

theorem hasAtomPlusDensityWith_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) :
    HasAtomPlusDensityWith T π k =
      (Measurable (Function.uncurry k) ∧
        (∀ x : 𝓧, movingProb π k x ≤ 1) ∧
        (∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
          T x A = (∫⁻ y in A, (k x y : ℝ≥0∞) ∂π) +
            ENNReal.ofReal (holdingProb π k x) * A.indicator 1 x) ∧
        (∀ x : 𝓧, 0 < movingProb π k x) ∧
        (∀ᵐ q ∂(π.prod π), 0 < k q.1 q.2)) := rfl

theorem hasAtomPlusDensityWith_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} {k : 𝓧 → 𝓧 → ℝ≥0} :
    HasAtomPlusDensityWith T π k ↔
      Measurable (Function.uncurry k) ∧
        (∀ x : 𝓧, movingProb π k x ≤ 1) ∧
        (∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
          T x A = (∫⁻ y in A, (k x y : ℝ≥0∞) ∂π) +
            ENNReal.ofReal (holdingProb π k x) * A.indicator 1 x) ∧
        (∀ x : 𝓧, 0 < movingProb π k x) ∧
        (∀ᵐ q ∂(π.prod π), 0 < k q.1 q.2) := Iff.rfl

/-- Assumption `(M)`: `T` admits a representation `k` satisfying `HasAtomPlusDensityWith T π k`. -/
def HasAtomPlusDensity (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∃ k : 𝓧 → 𝓧 → ℝ≥0, HasAtomPlusDensityWith T π k

theorem hasAtomPlusDensity_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasAtomPlusDensity T π = (∃ k : 𝓧 → 𝓧 → ℝ≥0, HasAtomPlusDensityWith T π k) := rfl

theorem hasAtomPlusDensity_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasAtomPlusDensity T π ↔ ∃ k : 𝓧 → 𝓧 → ℝ≥0, HasAtomPlusDensityWith T π k := Iff.rfl

theorem HasAtomPlusDensityWith.measurable {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {k : 𝓧 → 𝓧 → ℝ≥0} (h : HasAtomPlusDensityWith T π k) :
    Measurable (Function.uncurry k) := h.1

theorem HasAtomPlusDensityWith.movingProb_le_one {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {k : 𝓧 → 𝓧 → ℝ≥0} (h : HasAtomPlusDensityWith T π k) (x : 𝓧) :
    movingProb π k x ≤ 1 := h.2.1 x

theorem HasAtomPlusDensityWith.movingProb_pos {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {k : 𝓧 → 𝓧 → ℝ≥0} (h : HasAtomPlusDensityWith T π k) (x : 𝓧) :
    0 < movingProb π k x := h.2.2.2.1 x

theorem HasAtomPlusDensityWith.apply_eq {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {k : 𝓧 → 𝓧 → ℝ≥0} (h : HasAtomPlusDensityWith T π k) (x : 𝓧) {A : Set 𝓧}
    (hA : MeasurableSet A) :
    T x A = (∫⁻ y in A, (k x y : ℝ≥0∞) ∂π) +
      ENNReal.ofReal (holdingProb π k x) * A.indicator 1 x := h.2.2.1 x A hA

theorem HasAtomPlusDensityWith.ae_pos {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {k : 𝓧 → 𝓧 → ℝ≥0} (h : HasAtomPlusDensityWith T π k) :
    ∀ᵐ q ∂(π.prod π), 0 < k q.1 q.2 := h.2.2.2.2

theorem HasAtomPlusDensityWith.measure_eq {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {k : 𝓧 → 𝓧 → ℝ≥0} (h : HasAtomPlusDensityWith T π k) (x : 𝓧) :
    T x = π.withDensity (fun y ↦ (k x y : ℝ≥0∞)) +
      ENNReal.ofReal (holdingProb π k x) • Measure.dirac x := by
  ext A hA
  rw [h.apply_eq x hA, add_apply, withDensity_apply _ hA, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]

theorem holdingProb_nonneg_of_movingProb_le_one {π : Measure 𝓧} {k : 𝓧 → 𝓧 → ℝ≥0}
    {x : 𝓧} (hθ : movingProb π k x ≤ 1) : 0 ≤ holdingProb π k x := by
  rw [holdingProb, sub_nonneg]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hθ

theorem holdingProb_lt_one_of_movingProb_pos_le_one {π : Measure 𝓧} {k : 𝓧 → 𝓧 → ℝ≥0}
    {x : 𝓧} (hpos : 0 < movingProb π k x) (hθ : movingProb π k x ≤ 1) :
    holdingProb π k x < 1 := by
  have hne_top : movingProb π k x ≠ ⊤ := (hθ.trans_lt ENNReal.one_lt_top).ne
  have hreal_pos : 0 < (movingProb π k x).toReal := ENNReal.toReal_pos hpos.ne' hne_top
  rw [holdingProb]
  linarith

theorem HasAtomPlusDensityWith.holdingProb_nonneg {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {k : 𝓧 → 𝓧 → ℝ≥0} (h : HasAtomPlusDensityWith T π k) (x : 𝓧) :
    0 ≤ holdingProb π k x :=
  holdingProb_nonneg_of_movingProb_le_one (h.movingProb_le_one x)

theorem HasAtomPlusDensityWith.holdingProb_lt_one {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {k : 𝓧 → 𝓧 → ℝ≥0} (h : HasAtomPlusDensityWith T π k) (x : 𝓧) :
    holdingProb π k x < 1 :=
  holdingProb_lt_one_of_movingProb_pos_le_one (h.movingProb_pos x) (h.movingProb_le_one x)

theorem HasAtomPlusDensityWith.holdingProb_mem_Ico {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {k : 𝓧 → 𝓧 → ℝ≥0} (h : HasAtomPlusDensityWith T π k) (x : 𝓧) :
    holdingProb π k x ∈ Set.Ico 0 1 :=
  ⟨h.holdingProb_nonneg x, h.holdingProb_lt_one x⟩

theorem ennreal_ofReal_holdingProb_eq {π : Measure 𝓧} {k : 𝓧 → 𝓧 → ℝ≥0} {x : 𝓧}
    (hθ : movingProb π k x ≤ 1) :
    ENNReal.ofReal (holdingProb π k x) = 1 - movingProb π k x := by
  have hne_top : movingProb π k x ≠ ⊤ := (hθ.trans_lt ENNReal.one_lt_top).ne
  rw [holdingProb, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hne_top]

/-- One-point witness showing that the real-valued atom-plus-density representation does not
by itself imply `movingProb ≤ 1`: on `Unit` with `π = δ ()`, `T = Kernel.id`, and `k _ _ = 2`,
the representation holds for all sets `A`, while `movingProb π k () = 2 > 1` and
`holdingProb π k () = -1`. -/
theorem unit_dirac_holdingProb_representation_and_gt_one :
    let π : Measure Unit := Measure.dirac ()
    let T : Kernel Unit Unit := Kernel.id
    let k : Unit → Unit → ℝ≥0 := fun _ _ ↦ 2
    IsProbabilityMeasure π ∧ IsMarkovKernel T ∧
      (∀ x : Unit, ∀ A : Set Unit,
        (T x).real A = (∫ y in A, (k x y : ℝ) ∂π) +
          (1 - ∫ y, (k x y : ℝ) ∂π) * A.indicator (1 : Unit → ℝ) x) ∧
      1 < movingProb π k () ∧ holdingProb π k () = -1 := by
  refine ⟨inferInstance, inferInstance, fun x A ↦ ?_, ?_, ?_⟩
  · have hx : x = () := rfl
    subst hx
    by_cases hA : () ∈ A
    · have hA1 : A.indicator (1 : Unit → ℝ) () = 1 := indicator_of_mem hA _
      have hdir : (Measure.dirac ()).restrict A = Measure.dirac () := by
        ext B _
        by_cases hB : () ∈ B <;> simp [hA, hB]
      have hI1 : ∫ y in A, ((2 : ℝ≥0) : ℝ) ∂Measure.dirac () = 2 := by
        rw [hdir]; simp
      have hI2 : ∫ y, ((2 : ℝ≥0) : ℝ) ∂Measure.dirac () = 2 := by simp
      simp only [Kernel.id_apply, Measure.real, Measure.dirac_apply_of_mem hA,
        ENNReal.toReal_one, hA1, mul_one, hI1, hI2]
      norm_num
    · have hA0 : A.indicator (1 : Unit → ℝ) () = 0 := indicator_of_notMem hA _
      have hdir : (Measure.dirac ()).restrict A = 0 := by
        ext B _
        by_cases hB : () ∈ B <;> simp [hA, hB]
      have hI1 : ∫ y in A, ((2 : ℝ≥0) : ℝ) ∂Measure.dirac () = 0 := by
        rw [hdir, integral_zero_measure]
      have hda : (Measure.dirac ()) A = 0 := by simp [hA]
      simp only [Kernel.id_apply, Measure.real, hda, ENNReal.toReal_zero, hA0, mul_zero,
        add_zero, hI1]
  · simp [movingProb]
  · simp only [holdingProb, movingProb, lintegral_dirac]
    norm_num

/-- When singletons are measurable and `π` assigns zero mass to every singleton, any Markov
kernel `T` admitting an `ENNReal`-valued representation
`T x A = (∫⁻ y in A, k x y ∂π) + r x * A.indicator 1 x` automatically satisfies
`movingProb π k x ≤ 1` for every `x`. -/
theorem movingProb_le_one_of_nullSingletonClass [MeasurableSingletonClass 𝓧]
    {π : Measure 𝓧} [NullSingletonClass π] {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {k : 𝓧 → 𝓧 → ℝ≥0} {r : 𝓧 → ℝ≥0∞}
    (hrep : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      T x A = (∫⁻ y in A, (k x y : ℝ≥0∞) ∂π) + r x * A.indicator 1 x) :
    ∀ x : 𝓧, movingProb π k x ≤ 1 := fun x ↦ by
  have hcompl : MeasurableSet ({x}ᶜ : Set 𝓧) := (measurableSet_singleton x).compl
  have hind : ({x}ᶜ : Set 𝓧).indicator (1 : 𝓧 → ℝ≥0∞) x = 0 :=
    indicator_of_notMem (by simp) _
  have hT_eq := hrep x ({x}ᶜ) hcompl
  change (T x) {x}ᶜ = (∫⁻ y in {x}ᶜ, (k x y : ℝ≥0∞) ∂π) +
    r x * ({x}ᶜ : Set 𝓧).indicator (1 : 𝓧 → ℝ≥0∞) x at hT_eq
  rw [hind, mul_zero, add_zero] at hT_eq
  calc
    movingProb π k x = ∫⁻ y, (k x y : ℝ≥0∞) ∂(π.restrict ({x}ᶜ : Set 𝓧)) := by
      rw [movingProb, restrict_compl_singleton (μ := π) x]
    _ = T x ({x}ᶜ) := hT_eq.symm
    _ ≤ 1 := prob_le_one

/-- When singletons are measurable and `π` assigns zero mass to every singleton, any Markov
kernel `T` admitting a real-valued representation `(T x).real A = (∫ y in A, k x y ∂π) + r x *
A.indicator 1 x` with `Integrable (fun y ↦ (k x y : ℝ)) π` automatically satisfies
`movingProb π k x ≤ 1` for every `x`. -/
theorem movingProb_le_one_of_nullSingletonClass_real [MeasurableSingletonClass 𝓧]
    {π : Measure 𝓧} [NullSingletonClass π] {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {k : 𝓧 → 𝓧 → ℝ≥0} (hint : ∀ x : 𝓧, Integrable (fun y ↦ (k x y : ℝ)) π)
    {r : 𝓧 → ℝ}
    (hrep : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      (T x).real A = (∫ y in A, (k x y : ℝ) ∂π) + r x * A.indicator (1 : 𝓧 → ℝ) x) :
    ∀ x : 𝓧, movingProb π k x ≤ 1 := fun x ↦ by
  have hcompl : MeasurableSet ({x}ᶜ : Set 𝓧) := (measurableSet_singleton x).compl
  have hind : ({x}ᶜ : Set 𝓧).indicator (1 : 𝓧 → ℝ) x = 0 := indicator_of_notMem (by simp) _
  have hreal_eq : (T x).real ({x}ᶜ) = ∫ y in ({x}ᶜ : Set 𝓧), (k x y : ℝ) ∂π := by
    simpa [hind] using hrep x {x}ᶜ hcompl
  have hlin_compl : movingProb π k x =
      ENNReal.ofReal (∫ y in ({x}ᶜ : Set 𝓧), (k x y : ℝ) ∂π) := by
    have hof := ofReal_integral_eq_lintegral_ofReal (μ := π.restrict ({x}ᶜ : Set 𝓧))
      (hint x).restrict (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
    have hres : ∫⁻ y, ENNReal.ofReal (k x y : ℝ) ∂(π.restrict ({x}ᶜ : Set 𝓧)) =
        movingProb π k x := by
      simp only [ENNReal.ofReal_coe_nnreal, restrict_compl_singleton (μ := π) x, movingProb]
    exact (hof.trans hres).symm
  rw [hlin_compl, ← hreal_eq]
  exact ENNReal.ofReal_le_one.mpr measureReal_le_one

/-- **Symmetry implies invariance and reversibility**: under `[IsProbabilityMeasure π]`,
`[IsMarkovKernel T]`, assumption `(M)(a)`, and `(π.prod π)`-a.e. symmetry of `k` (without
presupposing invariance), `T` is reversible with respect to `π` and `π` is invariant for `T`. -/
theorem invariant_and_isReversible_of_ae_symm {π : Measure 𝓧} [IsProbabilityMeasure π]
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {k : 𝓧 → 𝓧 → ℝ≥0}
    (hk : Measurable (Function.uncurry k))
    (_hθ : ∀ x : 𝓧, movingProb π k x ≤ 1)
    (hrep : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      T x A = (∫⁻ y in A, (k x y : ℝ≥0∞) ∂π) +
        ENNReal.ofReal (holdingProb π k x) * A.indicator 1 x)
    (hsymm : ∀ᵐ q ∂(π.prod π), k q.1 q.2 = k q.2 q.1) :
    T.IsReversible π ∧ T.Invariant π := by
  have hk_enn : Measurable fun q : 𝓧 × 𝓧 ↦ (k q.1 q.2 : ℝ≥0∞) := hk.coe_nnreal_ennreal
  have hrev : T.IsReversible π := by
    intro A B hA hB
    have hmeas_AB : Measurable fun x : 𝓧 ↦ ∫⁻ y in B, (k x y : ℝ≥0∞) ∂π :=
      hk_enn.lintegral_prod_right
    have hmeas_BA : Measurable fun y : 𝓧 ↦ ∫⁻ x in A, (k y x : ℝ≥0∞) ∂π :=
      hk_enn.lintegral_prod_right
    have hleft : ∫⁻ x in A, T x B ∂π =
        (∫⁻ q in A ×ˢ B, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π)) +
          ∫⁻ x in A ∩ B, ENNReal.ofReal (holdingProb π k x) ∂π := by
      calc
        ∫⁻ x in A, T x B ∂π = ∫⁻ x in A, ((∫⁻ y in B, (k x y : ℝ≥0∞) ∂π) +
            ENNReal.ofReal (holdingProb π k x) * B.indicator 1 x) ∂π :=
          setLIntegral_congr_fun hA fun x _ ↦ hrep x B hB
        _ = (∫⁻ x in A, (∫⁻ y in B, (k x y : ℝ≥0∞) ∂π) ∂π) +
            ∫⁻ x in A, ENNReal.ofReal (holdingProb π k x) * B.indicator 1 x ∂π :=
          lintegral_add_left hmeas_AB _
        _ = (∫⁻ q in A ×ˢ B, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π)) +
            ∫⁻ x in A ∩ B, ENNReal.ofReal (holdingProb π k x) ∂π := by
          congr 1
          · exact (setLIntegral_prod (fun q : 𝓧 × 𝓧 ↦ (k q.1 q.2 : ℝ≥0∞))
              hk_enn.aemeasurable).symm
          · have hsplit : (fun x ↦ ENNReal.ofReal (holdingProb π k x) * B.indicator 1 x) =
                B.indicator (fun x ↦ ENNReal.ofReal (holdingProb π k x)) := by
              ext x; by_cases hx : x ∈ B <;> simp [hx]
            rw [hsplit, lintegral_indicator hB, Measure.restrict_restrict hB, Set.inter_comm]
    have hright : ∫⁻ y in B, T y A ∂π =
        (∫⁻ q in B ×ˢ A, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π)) +
          ∫⁻ x in B ∩ A, ENNReal.ofReal (holdingProb π k x) ∂π := by
      calc
        ∫⁻ y in B, T y A ∂π = ∫⁻ y in B, ((∫⁻ x in A, (k y x : ℝ≥0∞) ∂π) +
            ENNReal.ofReal (holdingProb π k y) * A.indicator 1 y) ∂π :=
          setLIntegral_congr_fun hB fun y _ ↦ hrep y A hA
        _ = (∫⁻ y in B, (∫⁻ x in A, (k y x : ℝ≥0∞) ∂π) ∂π) +
            ∫⁻ y in B, ENNReal.ofReal (holdingProb π k y) * A.indicator 1 y ∂π :=
          lintegral_add_left hmeas_BA _
        _ = (∫⁻ q in B ×ˢ A, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π)) +
            ∫⁻ x in B ∩ A, ENNReal.ofReal (holdingProb π k x) ∂π := by
          congr 1
          · exact (setLIntegral_prod (fun q : 𝓧 × 𝓧 ↦ (k q.1 q.2 : ℝ≥0∞))
              hk_enn.aemeasurable).symm
          · have hsplit : (fun y ↦ ENNReal.ofReal (holdingProb π k y) * A.indicator 1 y) =
                A.indicator (fun y ↦ ENNReal.ofReal (holdingProb π k y)) := by
              ext y; by_cases hy : y ∈ A <;> simp [hy]
            rw [hsplit, lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_comm]
    have hprod_eq : ∫⁻ q in A ×ˢ B, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) =
        ∫⁻ q in B ×ˢ A, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) := by
      have hk_swap_enn : Measurable fun q : 𝓧 × 𝓧 ↦ (k q.2 q.1 : ℝ≥0∞) :=
        (hk.comp measurable_swap).coe_nnreal_ennreal
      have hae_res : (fun q : 𝓧 × 𝓧 ↦ (k q.1 q.2 : ℝ≥0∞)) =ᵐ[(π.prod π).restrict (A ×ˢ B)]
          fun q : 𝓧 × 𝓧 ↦ (k q.2 q.1 : ℝ≥0∞) :=
        ae_restrict_of_ae (hsymm.mono fun q hq ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hq)
      calc
        ∫⁻ q in A ×ˢ B, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) =
            ∫⁻ q in A ×ˢ B, (k q.2 q.1 : ℝ≥0∞) ∂(π.prod π) := lintegral_congr_ae hae_res
        _ = ∫⁻ y in B, (∫⁻ x in A, (k y x : ℝ≥0∞) ∂π) ∂π :=
          setLIntegral_prod_symm (fun q : 𝓧 × 𝓧 ↦ (k q.2 q.1 : ℝ≥0∞)) hk_swap_enn.aemeasurable
        _ = ∫⁻ q in B ×ˢ A, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) :=
          (setLIntegral_prod (fun q : 𝓧 × 𝓧 ↦ (k q.1 q.2 : ℝ≥0∞)) hk_enn.aemeasurable).symm
    rw [hleft, hright, hprod_eq, Set.inter_comm A B]
  exact ⟨hrev, hrev.invariant⟩

end AssumptionMAndSymmetry

/-! ### Convergence under `(A)` and `(M)` -/

section ConvergenceUnderM

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Assumption `(M)` implies assumption `(P)` (eventual positive minorant density) at `N = 1`. -/
theorem HasAtomPlusDensityWith.hasMinorantDensity {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    [IsProbabilityMeasure π] {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k) :
    HasMinorantDensity T π := by
  intro ε hε₀ _
  set Z : Set (𝓧 × 𝓧) := {q : 𝓧 × 𝓧 | k q.1 q.2 = 0}
  have hZ : MeasurableSet Z := hM.measurable (measurableSet_singleton 0)
  set Y' : Set 𝓧 := {y : 𝓧 | π {x : 𝓧 | k x y = 0} = 0}
  have hY' : MeasurableSet Y' := (measurable_measure_prodMk_right hZ) (measurableSet_singleton 0)
  have hlt_meas : MeasurableSet {q : 𝓧 × 𝓧 | 0 < k q.1 q.2} :=
    measurableSet_lt measurable_const hM.measurable
  have hae_swap : ∀ᵐ y ∂π, ∀ᵐ x ∂π, 0 < k x y :=
    (Measure.ae_ae_comm hlt_meas).mp ((Measure.ae_prod_iff_ae_ae hlt_meas).mp hM.ae_pos)
  have hY'_ae : ∀ᵐ y ∂π, y ∈ Y' := by
    filter_upwards [hae_swap] with y hy
    change π {x : 𝓧 | k x y = 0} = 0
    rw [show {x : 𝓧 | k x y = 0} = {x : 𝓧 | ¬ 0 < k x y} by
      ext x; simp [pos_iff_ne_zero], ← ae_iff]
    exact hy
  have hY'c : π.real Y'ᶜ ≤ ε := by
    have hnull : π Y'ᶜ = 0 := ae_iff.mp hY'_ae
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    exact hε₀.le
  refine ⟨1, le_rfl, Set.univ, Y', MeasurableSet.univ, hY', k, hM.measurable,
    by simpa using hε₀.le, hY'c, ?_, ?_⟩
  · intro x _ A hA
    rw [pow_one, hM.apply_eq x hA]
    exact le_self_add
  · intro y hy
    have hy0 : π {x ∈ (Set.univ : Set 𝓧) | k x y = 0} = 0 := by simpa [Y'] using hy
    rw [Measure.real, hy0, ENNReal.toReal_zero]
    exact hε₀.le

/-- Assumption `(M)` implies assumption `(P)`. -/
theorem HasAtomPlusDensity.hasMinorantDensity {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    [IsProbabilityMeasure π] (hM : HasAtomPlusDensity T π) :
    HasMinorantDensity T π :=
  let ⟨_, hk⟩ := hM; hk.hasMinorantDensity

private theorem setLIntegral_lintegral_swap_curried {μ ν : Measure 𝓧} [SFinite μ] [SFinite ν]
    {f : 𝓧 → 𝓧 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {A : Set 𝓧} :
    ∫⁻ x, (∫⁻ y in A, f x y ∂ν) ∂μ = ∫⁻ y in A, (∫⁻ x, f x y ∂μ) ∂ν := by
  have h1 : ∫⁻ x, (∫⁻ y in A, f x y ∂ν) ∂μ = ∫⁻ x in Set.univ, (∫⁻ y in A, f x y ∂ν) ∂μ := by
    rw [Measure.restrict_univ]
  rw [h1, ← setLIntegral_prod (fun q : 𝓧 × 𝓧 ↦ f q.1 q.2) hf.aemeasurable,
    setLIntegral_prod_symm (fun q : 𝓧 × 𝓧 ↦ f q.1 q.2) hf.aemeasurable,
    Measure.restrict_univ]

private theorem comp_pow_eq_add_ac_of_atom {T : Kernel 𝓧 𝓧}
    {π : Measure 𝓧} [IsProbabilityMeasure π] {k : 𝓧 → 𝓧 → ℝ≥0}
    (hM : HasAtomPlusDensityWith T π k) (hπ : T.Invariant π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (n : ℕ) :
    ∃ σ : Measure 𝓧, σ ≪ π ∧
      (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ =
        μ.withDensity (fun x ↦ ENNReal.ofReal ((holdingProb π k x) ^ n)) + σ := by
  have hr_meas : Measurable (holdingProb π k) := measurable_holdingProb hM.measurable
  have hk_enn : Measurable fun q : 𝓧 × 𝓧 ↦ (k q.1 q.2 : ℝ≥0∞) :=
    hM.measurable.coe_nnreal_ennreal
  induction n with
  | zero =>
    refine ⟨0, Measure.AbsolutelyContinuous.zero _, ?_⟩
    rw [pow_zero, Kernel.one_def, Measure.id_comp, add_zero]
    ext A hA
    rw [withDensity_apply _ hA]
    simp
  | succ n ih =>
    obtain ⟨σ, hσ_ac, hpow_n⟩ := ih
    let ν : Measure 𝓧 := μ.withDensity fun x ↦ ENNReal.ofReal ((holdingProb π k x) ^ n)
    have hν_fin : IsFiniteMeasure ν := by
      have hle : ν ≤ μ := Measure.le_iff.mpr fun A hA ↦ by
        rw [withDensity_apply _ hA, ← setLIntegral_one A]
        refine setLIntegral_mono' hA fun x _ ↦ ENNReal.ofReal_le_one.mpr ?_
        exact pow_le_one₀ (hM.holdingProb_nonneg x) (hM.holdingProb_lt_one x).le
      exact isFiniteMeasure_of_le μ hle
    let f₁ : 𝓧 → ℝ≥0∞ := fun y ↦ ∫⁻ x, (k x y : ℝ≥0∞) ∂ν
    let γ : Measure 𝓧 := π.withDensity f₁
    have hTν : T ∘ₘ ν = γ +
        μ.withDensity (fun x ↦ ENNReal.ofReal ((holdingProb π k x) ^ (n + 1))) := by
      ext A hA
      have hν_next : μ.withDensity (fun x ↦ ENNReal.ofReal ((holdingProb π k x) ^ (n + 1))) A =
          ∫⁻ x in A, ENNReal.ofReal (holdingProb π k x) ∂ν := by
        rw [withDensity_apply _ hA]
        dsimp only [ν]
        rw [setLIntegral_withDensity_eq_setLIntegral_mul _
          (hr_meas.pow_const n).ennreal_ofReal hr_meas.ennreal_ofReal hA]
        refine setLIntegral_congr_fun hA fun x _ ↦ ?_
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (pow_nonneg (hM.holdingProb_nonneg x) n),
          pow_succ]
      have hsplit : (fun x ↦ ENNReal.ofReal (holdingProb π k x) * A.indicator 1 x) =
          A.indicator (fun x ↦ ENNReal.ofReal (holdingProb π k x)) := by
        ext x; by_cases hx : x ∈ A <;> simp [hx]
      calc
        (T ∘ₘ ν) A = ∫⁻ x, T x A ∂ν := Measure.bind_apply hA T.aemeasurable
        _ = ∫⁻ x, ((∫⁻ y in A, (k x y : ℝ≥0∞) ∂π) +
              ENNReal.ofReal (holdingProb π k x) * A.indicator 1 x) ∂ν :=
          lintegral_congr fun x ↦ hM.apply_eq x hA
        _ = (∫⁻ x, (∫⁻ y in A, (k x y : ℝ≥0∞) ∂π) ∂ν) +
            ∫⁻ x, ENNReal.ofReal (holdingProb π k x) * A.indicator 1 x ∂ν :=
          lintegral_add_left (hk_enn.lintegral_prod_right) _
        _ = (∫⁻ y in A, f₁ y ∂π) +
            ∫⁻ x in A, ENNReal.ofReal (holdingProb π k x) ∂ν := by
          congr 1
          · exact setLIntegral_lintegral_swap_curried hk_enn
          · rw [hsplit, lintegral_indicator hA]
        _ = (γ + μ.withDensity (fun x ↦ ENNReal.ofReal ((holdingProb π k x) ^ (n + 1)))) A := by
          rw [add_apply, withDensity_apply _ hA, hν_next]
    refine ⟨γ + T ∘ₘ σ, (withDensity_absolutelyContinuous π f₁).add_left
      (ac_comp_of_invariant hπ hσ_ac), ?_⟩
    have hstep : (T ^ (n + 1) : Kernel 𝓧 𝓧) ∘ₘ μ = T ∘ₘ ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) := by
      rw [Nat.add_comm n 1, ProbabilityTheory.Kernel.pow_add, pow_one, ← Measure.comp_assoc]
    rw [hstep, hpow_n, Measure.comp_add, hTν]
    abel

/-- Quantitative singular-mass bound under `(A)` and `(M)`:
`singularMass ((T ^ n) ∘ₘ μ) π ≤ ∫ x, (holdingProb π k x) ^ n ∂μ`. -/
theorem singularMass_comp_pow_le_integral_holdingProb_pow {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (n : ℕ) :
    singularMass ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π ≤ ∫ x, (holdingProb π k x) ^ n ∂μ := by
  obtain ⟨σ, hσ_ac, hdecomp⟩ := comp_pow_eq_add_ac_of_atom hM hπ μ n
  have hσ_le : σ ≤ (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ := by
    rw [hdecomp]; exact Measure.le_iff.mpr fun A _ ↦ by rw [add_apply]; exact le_add_self
  have hν_le : (μ.withDensity fun x ↦ ENNReal.ofReal ((holdingProb π k x) ^ n)) ≤
      (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ := by
    rw [hdecomp]; exact Measure.le_iff.mpr fun A _ ↦ by rw [add_apply]; exact le_self_add
  have hσ_mem : σ.real Set.univ ∈ singularMassAdmissible ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π :=
    ⟨σ, ⟨hσ_le, hσ_ac⟩, rfl⟩
  have hσ_le_sup : σ.real Set.univ ≤
      sSup (singularMassAdmissible ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) :=
    le_csSup (bddAbove_singularMassAdmissible _ _) hσ_mem
  have hν_eq : (μ.withDensity (fun x ↦ ENNReal.ofReal ((holdingProb π k x) ^ n))).real Set.univ =
      ∫ x, (holdingProb π k x) ^ n ∂μ := by
    have hr_pow_meas : Measurable fun x ↦ (holdingProb π k x) ^ n :=
      (measurable_holdingProb hM.measurable).pow_const n
    have hnn : ∀ x : 𝓧, 0 ≤ (holdingProb π k x) ^ n := fun x ↦
      pow_nonneg (hM.holdingProb_nonneg x) n
    have hle1 : ∀ x : 𝓧, ‖(holdingProb π k x) ^ n‖ ≤ 1 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      exact pow_le_one₀ (hM.holdingProb_nonneg x) (hM.holdingProb_lt_one x).le
    have hint : Integrable (fun x ↦ (holdingProb π k x) ^ n) μ :=
      (integrable_const (1 : ℝ)).mono' hr_pow_meas.aestronglyMeasurable
        (Eventually.of_forall hle1)
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]
  have htot : ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).real Set.univ =
      (μ.withDensity (fun x ↦ ENNReal.ofReal ((holdingProb π k x) ^ n))).real Set.univ +
        σ.real Set.univ := by
    let _ : IsFiniteMeasure σ := isFiniteMeasure_of_le ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) hσ_le
    let _ : IsFiniteMeasure
        (μ.withDensity fun x ↦ ENNReal.ofReal ((holdingProb π k x) ^ n)) :=
      isFiniteMeasure_of_le ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) hν_le
    rw [hdecomp, Measure.real, add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  rw [singularMass_def]
  linarith

/-- Dominated convergence for the expected holding probability: `∫ x, (holdingProb π k x) ^ n ∂μ`
converges to `0` as `n → ∞` for every probability measure `μ`. -/
theorem tendsto_integral_holdingProb_pow {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    [SFinite π] {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ ∫ x, (holdingProb π k x) ^ n ∂μ) atTop (𝓝 0) := by
  have hr_meas : Measurable (holdingProb π k) := measurable_holdingProb hM.measurable
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ (holdingProb π k x) ^ n) μ := fun n ↦
    (hr_meas.pow_const n).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖(holdingProb π k x) ^ n‖ ≤ (1 : ℝ) := fun n ↦
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hM.holdingProb_nonneg x) n)]
      exact pow_le_one₀ (hM.holdingProb_nonneg x) (hM.holdingProb_lt_one x).le
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (holdingProb π k x) ^ n) atTop (𝓝 (0 : ℝ)) :=
    Eventually.of_forall fun x ↦
      tendsto_pow_atTop_nhds_zero_of_lt_one (hM.holdingProb_nonneg x) (hM.holdingProb_lt_one x)
  simpa using tendsto_integral_of_dominated_convergence (fun _ : 𝓧 ↦ (1 : ℝ))
    hF_meas (integrable_const (1 : ℝ)) hbound hlim

/-- Under `(A)` and `(M)`, `HasAsymptoticAbsContAt T π μ` holds at every probability measure `μ`.
-/
theorem HasAtomPlusDensityWith.hasAsymptoticAbsContAt {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    HasAsymptoticAbsContAt T π μ :=
  squeeze_zero (fun _ ↦ singularMass_nonneg _ _)
    (singularMass_comp_pow_le_integral_holdingProb_pow hπ hM μ)
    (tendsto_integral_holdingProb_pow hM μ)

/-- Under `(A)` and `(M)`, pointwise asymptotic absolute continuity `(S)` holds. -/
theorem HasAtomPlusDensityWith.hasAsymptoticAbsCont {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k) :
    HasAsymptoticAbsCont T π := by
  rw [hasAsymptoticAbsCont_iff_forall_dirac]
  exact fun x ↦ hM.hasAsymptoticAbsContAt hπ (Measure.dirac x)

/-- Assumption `(M)` together with `(A)` implies assumption `(S)`. -/
theorem HasAtomPlusDensity.hasAsymptoticAbsCont {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hM : HasAtomPlusDensity T π) :
    HasAsymptoticAbsCont T π :=
  let ⟨_, hk⟩ := hM; hk.hasAsymptoticAbsCont hπ

/-- **Convergence under `(A)` and `(M)`**: if `T` leaves the probability measure `π` invariant and
satisfies `HasAtomPlusDensity T π`, then `(T ^ n) ∘ₘ μ` converges in total variation to `π` for
every initial probability measure `μ`, and `π` is the unique invariant probability measure of
`T`. -/
theorem tendsto_supTVDist_and_unique_of_hasAtomPlusDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hM : HasAtomPlusDensity T π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) :=
  tendsto_supTVDist_and_unique_of_PS hπ hM.hasMinorantDensity (hM.hasAsymptoticAbsCont hπ)

end ConvergenceUnderM

/-! ### Reference-Measure Formulation and Detailed Balance -/

section ReferenceMeasureFormulation

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The canonical Markov kernel `T(A | x) = ∫_A κ(x, y) dλ(y) + (1 - θ(x)) δ_x(A)` built
from a jointly measurable sub-probability density `κ` with respect to an `s`-finite reference
measure `lam`. -/
noncomputable def atomRefKernel (lam : Measure 𝓧) [SFinite lam] (κ : 𝓧 → 𝓧 → ℝ≥0)
    (hκ : Measurable (Function.uncurry κ))
    (_hθ : ∀ x : 𝓧, ∫⁻ y, (κ x y : ℝ≥0∞) ∂lam ≤ 1) : Kernel 𝓧 𝓧 where
  toFun x := lam.withDensity (fun y ↦ (κ x y : ℝ≥0∞)) +
    ENNReal.ofReal (holdingProb lam κ x) • Measure.dirac x
  measurable' := by
    have hm1 : Measurable fun x ↦ lam.withDensity (fun y ↦ (κ x y : ℝ≥0∞)) :=
      measurable_withDensity hκ.coe_nnreal_ennreal
    have hm2 : Measurable fun x ↦ ENNReal.ofReal (holdingProb lam κ x) • Measure.dirac x := by
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      exact (measurable_holdingProb hκ).ennreal_ofReal.mul
        (measurable_const.indicator hA)
    exact hm1.add hm2

theorem atomRefKernel_def (lam : Measure 𝓧) [SFinite lam] (κ : 𝓧 → 𝓧 → ℝ≥0)
    (hκ : Measurable (Function.uncurry κ)) (hθ : ∀ x : 𝓧, ∫⁻ y, (κ x y : ℝ≥0∞) ∂lam ≤ 1)
    (x : 𝓧) :
    atomRefKernel lam κ hκ hθ x = lam.withDensity (fun y ↦ (κ x y : ℝ≥0∞)) +
      ENNReal.ofReal (holdingProb lam κ x) • Measure.dirac x := rfl

theorem atomRefKernel_apply_measurable (lam : Measure 𝓧) [SFinite lam] (κ : 𝓧 → 𝓧 → ℝ≥0)
    (hκ : Measurable (Function.uncurry κ)) (hθ : ∀ x : 𝓧, ∫⁻ y, (κ x y : ℝ≥0∞) ∂lam ≤ 1)
    (x : 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    atomRefKernel lam κ hκ hθ x A =
      (∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) +
        ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x := by
  rw [atomRefKernel_def, add_apply, withDensity_apply _ hA, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]

instance instIsMarkovKernelAtomRefKernel (lam : Measure 𝓧) [SFinite lam] (κ : 𝓧 → 𝓧 → ℝ≥0)
    (hκ : Measurable (Function.uncurry κ)) (hθ : ∀ x : 𝓧, ∫⁻ y, (κ x y : ℝ≥0∞) ∂lam ≤ 1) :
    IsMarkovKernel (atomRefKernel lam κ hκ hθ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [atomRefKernel_apply_measurable lam κ hκ hθ x MeasurableSet.univ, Measure.restrict_univ,
    indicator_univ, Pi.one_apply, mul_one, ennreal_ofReal_holdingProb_eq (hθ x)]
  exact add_tsub_cancel_of_le (hθ x)

/-- Quotient of measurable nonnegative real-valued functions is measurable. -/
theorem measurable_nnreal_div {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a / g a) := by
  have hreal : Measurable (fun a ↦ Real.toNNReal ((f a : ℝ) / (g a : ℝ))) :=
    (hf.coe_nnreal_real.div hg.coe_nnreal_real).real_toNNReal
  convert hreal using 1
  ext a
  rw [NNReal.coe_div, Real.coe_toNNReal _ (div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]

private theorem comp_withDensity_atomRef_eq_withDensity {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) {κ : 𝓧 → 𝓧 → ℝ≥0}
    (hκ : Measurable (Function.uncurry κ)) {T : Kernel 𝓧 𝓧}
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      T x A = (∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) +
        ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x) :
    T ∘ₘ (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) =
      lam.withDensity fun y ↦
        (∫⁻ x, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam) +
          ENNReal.ofReal (holdingProb lam κ y) * (p y : ℝ≥0∞) := by
  ext A hA
  rw [Measure.bind_apply hA T.aemeasurable, withDensity_apply _ hA]
  have hκ_enn : Measurable fun q : 𝓧 × 𝓧 ↦ (κ q.1 q.2 : ℝ≥0∞) := hκ.coe_nnreal_ennreal
  have hr_meas : Measurable fun x ↦ ENNReal.ofReal (holdingProb lam κ x) :=
    (measurable_holdingProb hκ).ennreal_ofReal
  have hinner : Measurable fun x ↦
      (∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) +
        ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x :=
    (hκ_enn.lintegral_prod_right).add (hr_meas.mul (measurable_const.indicator hA))
  have hswap : Measurable (Function.uncurry fun x y : 𝓧 ↦ (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞)) :=
    hκ_enn.mul (hp.coe_nnreal_ennreal.comp measurable_fst)
  calc
    ∫⁻ x, T x A ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) =
        ∫⁻ x, ((∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) +
          ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x)
          ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) :=
      lintegral_congr fun x ↦ hker x A hA
    _ = ∫⁻ x, (p x : ℝ≥0∞) * ((∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) +
          ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x) ∂lam :=
      lintegral_withDensity_eq_lintegral_mul lam hp.coe_nnreal_ennreal hinner
    _ = ∫⁻ x, ((p x : ℝ≥0∞) * (∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) +
          (p x : ℝ≥0∞) * (ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x)) ∂lam :=
      lintegral_congr fun x ↦ mul_add _ _ _
    _ = (∫⁻ x, (p x : ℝ≥0∞) * (∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) ∂lam) +
        ∫⁻ x, (p x : ℝ≥0∞) * (ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x) ∂lam :=
      lintegral_add_left (hp.coe_nnreal_ennreal.mul hκ_enn.lintegral_prod_right) _
    _ = (∫⁻ y in A, (∫⁻ x, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam) ∂lam) +
        ∫⁻ y in A, ENNReal.ofReal (holdingProb lam κ y) * (p y : ℝ≥0∞) ∂lam := by
      congr 1
      · calc
          ∫⁻ x, (p x : ℝ≥0∞) * (∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) ∂lam =
              ∫⁻ x, (∫⁻ y in A, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam) ∂lam :=
            lintegral_congr fun x ↦ by
              have hκx : Measurable fun y ↦ (κ x y : ℝ≥0∞) :=
                (hκ.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
              exact (lintegral_const_mul (p x : ℝ≥0∞) hκx).symm.trans
                (lintegral_congr fun y ↦ mul_comm _ _)
          _ = ∫⁻ y in A, (∫⁻ x, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam) ∂lam :=
            setLIntegral_lintegral_swap_curried hswap
      · have hsplit : (fun x ↦ (p x : ℝ≥0∞) *
              (ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x)) =
            A.indicator (fun x ↦ ENNReal.ofReal (holdingProb lam κ x) * (p x : ℝ≥0∞)) := by
          ext x; by_cases hx : x ∈ A <;> simp [hx, mul_comm]
        rw [hsplit, lintegral_indicator hA]
    _ = ∫⁻ y in A, ((∫⁻ x, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam) +
          ENNReal.ofReal (holdingProb lam κ y) * (p y : ℝ≥0∞)) ∂lam :=
      (lintegral_add_left (hswap.lintegral_prod_left) _).symm

/-- **Convergence with an atom, stated with a reference measure**: given a sigma-finite reference
measure `lam`, probability density `p`, target `π := lam.withDensity p`, sub-probability density
`κ` with moving probability `θ(x) ≤ 1`, and kernel `T` represented by `κ` plus holding probability
`1 - θ(x)` at `x`, hypotheses `(i)` `0 < θ(x)` everywhere, `(ii)` invariance
`∫⁻ x, κ x y * p x ∂lam = θ(y) * p(y)` a.e., `(iii)` non-exit from `{p > 0}`, and `(iv)`
`(lam.prod lam)`-a.e. positivity on `{p > 0} ×ˢ {p > 0}` imply `IsProbabilityMeasure π`,
`T.Invariant π`, uniqueness of `π`, and total-variation convergence from every initial
probability measure `μ`. -/
theorem tendsto_supTVDist_and_unique_of_atomRefDensity {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    {κ : 𝓧 → 𝓧 → ℝ≥0} (hκ : Measurable (Function.uncurry κ))
    (hθ : ∀ x : 𝓧, movingProb lam κ x ≤ 1)
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      T x A = (∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) +
        ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x)
    (hi : ∀ x : 𝓧, 0 < movingProb lam κ x)
    (hii : ∀ᵐ y ∂lam,
      ∫⁻ x, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = movingProb lam κ y * (p y : ℝ≥0∞))
    (hiii : ∀ x : 𝓧, ∀ᵐ y ∂lam, p y = 0 → κ x y = 0)
    (hiv : ∀ᵐ q ∂((lam.prod lam).restrict ({y : 𝓧 | 0 < p y} ×ˢ {y : 𝓧 | 0 < p y})),
      0 < κ q.1 q.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  set π : Measure 𝓧 := lam.withDensity fun x ↦ (p x : ℝ≥0∞)
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_withDensity hp_int
  have hπ_inv : T.Invariant π := by
    change T ∘ₘ π = π
    rw [comp_withDensity_atomRef_eq_withDensity hp hκ hker]
    refine withDensity_congr_ae ?_
    filter_upwards [hii] with y hy
    rw [hy, ennreal_ofReal_holdingProb_eq (hθ y), ← add_mul,
      add_tsub_cancel_of_le (hθ y), one_mul]
  set k : 𝓧 → 𝓧 → ℝ≥0 := fun x y ↦ if p y = 0 then 0 else κ x y / p y
  have hk_meas : Measurable (Function.uncurry k) :=
    Measurable.ite ((hp.comp measurable_snd) (measurableSet_singleton 0)) measurable_const
      (measurable_nnreal_div hκ (hp.comp measurable_snd))
  have hk_int : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      ∫⁻ y in A, (k x y : ℝ≥0∞) ∂π = ∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam := fun x A hA ↦ by
    have hkx : Measurable fun y ↦ (k x y : ℝ≥0∞) :=
      (hk_meas.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hp.coe_nnreal_ennreal hkx hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hiii x] with y hy
    by_cases hpy : p y = 0
    · simp [k, hpy, hy hpy]
    · simp only [Pi.mul_apply, k, ite_eq_right hpy]
      rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hpy]
  have hmoving_eq : ∀ x : 𝓧, movingProb π k x = movingProb lam κ x := fun x ↦ by
    simpa [movingProb, Measure.restrict_univ] using hk_int x Set.univ MeasurableSet.univ
  have hholding_eq : ∀ x : 𝓧, holdingProb π k x = holdingProb lam κ x := fun x ↦ by
    simp only [holdingProb, hmoving_eq x]
  have hk_le : ∀ x : 𝓧, movingProb π k x ≤ 1 := fun x ↦
    (hmoving_eq x).symm ▸ hθ x
  have hk_pos : ∀ x : 𝓧, 0 < movingProb π k x := fun x ↦
    (hmoving_eq x).symm ▸ hi x
  have hk_rep : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      T x A = (∫⁻ y in A, (k x y : ℝ≥0∞) ∂π) +
        ENNReal.ofReal (holdingProb π k x) * A.indicator 1 x := fun x A hA ↦ by
    rw [hker x A hA, hk_int x A hA, hholding_eq x]
  have hXp_meas : MeasurableSet ({y : 𝓧 | 0 < p y} ×ˢ {y : 𝓧 | 0 < p y}) :=
    (measurableSet_lt measurable_const hp).prod (measurableSet_lt measurable_const hp)
  have hk_ae_pos : ∀ᵐ q ∂(π.prod π), 0 < k q.1 q.2 := by
    rw [show π.prod π = (lam.prod lam).withDensity (fun q : 𝓧 × 𝓧 ↦
        (p q.1 : ℝ≥0∞) * (p q.2 : ℝ≥0∞)) from
      prod_withDensity hp.coe_nnreal_ennreal hp.coe_nnreal_ennreal]
    have hpp : Measurable fun q : 𝓧 × 𝓧 ↦ (p q.1 : ℝ≥0∞) * (p q.2 : ℝ≥0∞) :=
      (hp.coe_nnreal_ennreal.comp measurable_fst).mul
        (hp.coe_nnreal_ennreal.comp measurable_snd)
    rw [ae_withDensity_iff hpp]
    rw [ae_restrict_iff' hXp_meas] at hiv
    filter_upwards [hiv] with q hq hmul
    have hp1 : p q.1 ≠ 0 := fun h ↦ hmul (by simp [h])
    have hp2 : p q.2 ≠ 0 := fun h ↦ hmul (by simp [h])
    have hp1_pos : 0 < p q.1 := pos_iff_ne_zero.mpr hp1
    have hp2_pos : 0 < p q.2 := pos_iff_ne_zero.mpr hp2
    have hκ_pos : 0 < κ q.1 q.2 := hq ⟨hp1_pos, hp2_pos⟩
    simp only [k, ite_eq_right hp2]
    exact div_pos hκ_pos hp2_pos
  have hM : HasAtomPlusDensity T π :=
    ⟨k, hk_meas, hk_le, hk_rep, hk_pos, hk_ae_pos⟩
  obtain ⟨hconv, huniq⟩ := tendsto_supTVDist_and_unique_of_hasAtomPlusDensity hπ_inv hM
  exact ⟨hπ_prob, hπ_inv, hconv, huniq⟩

/-- Specialization of `tendsto_supTVDist_and_unique_of_atomRefDensity` directly to
`atomRefKernel lam κ hκ hθ`. -/
theorem tendsto_supTVDist_and_unique_of_atomRefKernel {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    {κ : 𝓧 → 𝓧 → ℝ≥0} (hκ : Measurable (Function.uncurry κ))
    (hθ : ∀ x : 𝓧, movingProb lam κ x ≤ 1)
    (hi : ∀ x : 𝓧, 0 < movingProb lam κ x)
    (hii : ∀ᵐ y ∂lam,
      ∫⁻ x, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = movingProb lam κ y * (p y : ℝ≥0∞))
    (hiii : ∀ x : 𝓧, ∀ᵐ y ∂lam, p y = 0 → κ x y = 0)
    (hiv : ∀ᵐ q ∂((lam.prod lam).restrict ({y : 𝓧 | 0 < p y} ×ˢ {y : 𝓧 | 0 < p y})),
      0 < κ q.1 q.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (atomRefKernel lam κ hκ hθ).Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((atomRefKernel lam κ hκ hθ) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (atomRefKernel lam κ hκ hθ).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  let _ : IsMarkovKernel (atomRefKernel lam κ hκ hθ) :=
    instIsMarkovKernelAtomRefKernel lam κ hκ hθ
  exact tendsto_supTVDist_and_unique_of_atomRefDensity hp hp_int hκ hθ
    (fun x _ hA ↦ atomRefKernel_apply_measurable lam κ hκ hθ x hA) hi hii hiii hiv

/-- Almost-everywhere positive reference target specialization: when `0 < p y` for
`lam`-almost every `y`, condition `(iii)` of `tendsto_supTVDist_and_unique_of_atomRefDensity`
is vacuous. -/
theorem tendsto_supTVDist_and_unique_of_ae_pos_atomRefDensity {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_ae : ∀ᵐ y ∂lam, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    {κ : 𝓧 → 𝓧 → ℝ≥0} (hκ : Measurable (Function.uncurry κ))
    (hθ : ∀ x : 𝓧, movingProb lam κ x ≤ 1)
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      T x A = (∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) +
        ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x)
    (hi : ∀ x : 𝓧, 0 < movingProb lam κ x)
    (hii : ∀ᵐ y ∂lam,
      ∫⁻ x, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = movingProb lam κ y * (p y : ℝ≥0∞))
    (hiv : ∀ᵐ q ∂(lam.prod lam), 0 < κ q.1 q.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  have hiii : ∀ x : 𝓧, ∀ᵐ y ∂lam, p y = 0 → κ x y = 0 := fun _ ↦
    hp_ae.mono fun y hy hpy ↦ absurd hpy hy.ne'
  exact tendsto_supTVDist_and_unique_of_atomRefDensity hp hp_int hκ hθ hker hi hii hiii
    (ae_restrict_of_ae hiv)

/-- **Detailed balance implies stationarity**: if `(p q.1) * (κ q.1 q.2) = (p q.2) * (κ q.2 q.1)`
for `(lam.prod lam)`-almost every `q`, then hypothesis `(ii)` holds:
`∫⁻ x, κ x y * p x ∂lam = movingProb lam κ y * p y` for `lam`-almost every `y`. -/
theorem ae_lintegral_mul_eq_of_detailed_balance {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) {κ : 𝓧 → 𝓧 → ℝ≥0}
    (hκ : Measurable (Function.uncurry κ))
    (hdb : ∀ᵐ q ∂(lam.prod lam),
      (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) = (p q.2 : ℝ≥0∞) * (κ q.2 q.1 : ℝ≥0∞)) :
    ∀ᵐ y ∂lam,
      ∫⁻ x, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = movingProb lam κ y * (p y : ℝ≥0∞) := by
  have hmeas_eq : MeasurableSet {q : 𝓧 × 𝓧 |
      (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) = (p q.2 : ℝ≥0∞) * (κ q.2 q.1 : ℝ≥0∞)} := by
    refine measurableSet_eq_fun
      ((hp.coe_nnreal_ennreal.comp measurable_fst).mul hκ.coe_nnreal_ennreal)
      ((hp.coe_nnreal_ennreal.comp measurable_snd).mul
        ((hκ.comp measurable_swap).coe_nnreal_ennreal))
  have hae_xy : ∀ᵐ y ∂lam, ∀ᵐ x ∂lam,
      (p x : ℝ≥0∞) * (κ x y : ℝ≥0∞) = (p y : ℝ≥0∞) * (κ y x : ℝ≥0∞) :=
    (Measure.ae_ae_comm hmeas_eq).mp ((Measure.ae_prod_iff_ae_ae hmeas_eq).mp hdb)
  filter_upwards [hae_xy] with y hy
  calc
    ∫⁻ x, (κ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam =
        ∫⁻ x, (p x : ℝ≥0∞) * (κ x y : ℝ≥0∞) ∂lam :=
      lintegral_congr fun x ↦ mul_comm _ _
    _ = ∫⁻ x, (p y : ℝ≥0∞) * (κ y x : ℝ≥0∞) ∂lam := lintegral_congr_ae hy
    _ = (p y : ℝ≥0∞) * movingProb lam κ y := by
      have hκy : Measurable fun x ↦ (κ y x : ℝ≥0∞) :=
        (hκ.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
      exact lintegral_const_mul (p y : ℝ≥0∞) hκy
    _ = movingProb lam κ y * (p y : ℝ≥0∞) := mul_comm _ _

/-- Detailed balance `(p q.1) * (κ q.1 q.2) = (p q.2) * (κ q.2 q.1)` a.e. implies that `T` is
reversible with respect to `π := lam.withDensity p` (and hence leaves `π` invariant). -/
theorem atomRef_isReversible_of_detailed_balance {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) {κ : 𝓧 → 𝓧 → ℝ≥0}
    (hκ : Measurable (Function.uncurry κ)) {T : Kernel 𝓧 𝓧}
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      T x A = (∫⁻ y in A, (κ x y : ℝ≥0∞) ∂lam) +
        ENNReal.ofReal (holdingProb lam κ x) * A.indicator 1 x)
    (hdb : ∀ᵐ q ∂(lam.prod lam),
      (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) = (p q.2 : ℝ≥0∞) * (κ q.2 q.1 : ℝ≥0∞)) :
    T.IsReversible (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  intro A B hA hB
  have hκ_enn : Measurable fun q : 𝓧 × 𝓧 ↦ (κ q.1 q.2 : ℝ≥0∞) := hκ.coe_nnreal_ennreal
  have hf_meas : Measurable (Function.uncurry fun x y : 𝓧 ↦ (p x : ℝ≥0∞) * (κ x y : ℝ≥0∞)) :=
    (hp.coe_nnreal_ennreal.comp measurable_fst).mul hκ_enn
  have hleft : ∫⁻ x in A, T x B ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) =
      (∫⁻ q in A ×ˢ B, (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) ∂(lam.prod lam)) +
        ∫⁻ x in A ∩ B, (p x : ℝ≥0∞) * ENNReal.ofReal (holdingProb lam κ x) ∂lam := by
    have hinner : Measurable fun x ↦
        (∫⁻ y in B, (κ x y : ℝ≥0∞) ∂lam) +
          ENNReal.ofReal (holdingProb lam κ x) * B.indicator 1 x :=
      (hκ_enn.lintegral_prod_right).add
        ((measurable_holdingProb hκ).ennreal_ofReal.mul (measurable_const.indicator hB))
    have hmul_int : ∀ x : 𝓧,
        (p x : ℝ≥0∞) * (∫⁻ y in B, (κ x y : ℝ≥0∞) ∂lam) =
          ∫⁻ y in B, (p x : ℝ≥0∞) * (κ x y : ℝ≥0∞) ∂lam := fun x ↦ by
      have hκx : Measurable fun y ↦ (κ x y : ℝ≥0∞) :=
        (hκ.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
      exact (lintegral_const_mul (p x : ℝ≥0∞) hκx).symm
    calc
      ∫⁻ x in A, T x B ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) =
          ∫⁻ x in A, ((∫⁻ y in B, (κ x y : ℝ≥0∞) ∂lam) +
            ENNReal.ofReal (holdingProb lam κ x) * B.indicator 1 x)
            ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) :=
        setLIntegral_congr_fun hA fun x _ ↦ hker x B hB
      _ = ∫⁻ x in A, (p x : ℝ≥0∞) * ((∫⁻ y in B, (κ x y : ℝ≥0∞) ∂lam) +
            ENNReal.ofReal (holdingProb lam κ x) * B.indicator 1 x) ∂lam :=
        setLIntegral_withDensity_eq_setLIntegral_mul _ hp.coe_nnreal_ennreal hinner hA
      _ = (∫⁻ x in A, (p x : ℝ≥0∞) * (∫⁻ y in B, (κ x y : ℝ≥0∞) ∂lam) ∂lam) +
          ∫⁻ x in A, (p x : ℝ≥0∞) *
            (ENNReal.ofReal (holdingProb lam κ x) * B.indicator 1 x) ∂lam := by
        simp_rw [mul_add]
        exact lintegral_add_left (hp.coe_nnreal_ennreal.mul hκ_enn.lintegral_prod_right) _
      _ = (∫⁻ q in A ×ˢ B, (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) ∂(lam.prod lam)) +
          ∫⁻ x in A ∩ B, (p x : ℝ≥0∞) * ENNReal.ofReal (holdingProb lam κ x) ∂lam := by
        congr 1
        · simp_rw [hmul_int]
          exact (setLIntegral_prod (fun q : 𝓧 × 𝓧 ↦ (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞))
            hf_meas.aemeasurable).symm
        · have hsplit : (fun x ↦ (p x : ℝ≥0∞) *
                (ENNReal.ofReal (holdingProb lam κ x) * B.indicator 1 x)) =
              B.indicator (fun x ↦ (p x : ℝ≥0∞) * ENNReal.ofReal (holdingProb lam κ x)) := by
            ext x; by_cases hx : x ∈ B <;> simp [hx]
          rw [hsplit, lintegral_indicator hB, Measure.restrict_restrict hB, Set.inter_comm]
  have hright : ∫⁻ y in B, T y A ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) =
      (∫⁻ q in B ×ˢ A, (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) ∂(lam.prod lam)) +
        ∫⁻ x in B ∩ A, (p x : ℝ≥0∞) * ENNReal.ofReal (holdingProb lam κ x) ∂lam := by
    have hinner : Measurable fun y ↦
        (∫⁻ x in A, (κ y x : ℝ≥0∞) ∂lam) +
          ENNReal.ofReal (holdingProb lam κ y) * A.indicator 1 y :=
      (hκ_enn.lintegral_prod_right).add
        ((measurable_holdingProb hκ).ennreal_ofReal.mul (measurable_const.indicator hA))
    have hmul_int : ∀ y : 𝓧,
        (p y : ℝ≥0∞) * (∫⁻ x in A, (κ y x : ℝ≥0∞) ∂lam) =
          ∫⁻ x in A, (p y : ℝ≥0∞) * (κ y x : ℝ≥0∞) ∂lam := fun y ↦ by
      have hκy : Measurable fun x ↦ (κ y x : ℝ≥0∞) :=
        (hκ.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
      exact (lintegral_const_mul (p y : ℝ≥0∞) hκy).symm
    calc
      ∫⁻ y in B, T y A ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) =
          ∫⁻ y in B, ((∫⁻ x in A, (κ y x : ℝ≥0∞) ∂lam) +
            ENNReal.ofReal (holdingProb lam κ y) * A.indicator 1 y)
            ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) :=
        setLIntegral_congr_fun hB fun y _ ↦ hker y A hA
      _ = ∫⁻ y in B, (p y : ℝ≥0∞) * ((∫⁻ x in A, (κ y x : ℝ≥0∞) ∂lam) +
            ENNReal.ofReal (holdingProb lam κ y) * A.indicator 1 y) ∂lam :=
        setLIntegral_withDensity_eq_setLIntegral_mul _ hp.coe_nnreal_ennreal hinner hB
      _ = (∫⁻ y in B, (p y : ℝ≥0∞) * (∫⁻ x in A, (κ y x : ℝ≥0∞) ∂lam) ∂lam) +
          ∫⁻ y in B, (p y : ℝ≥0∞) *
            (ENNReal.ofReal (holdingProb lam κ y) * A.indicator 1 y) ∂lam := by
        simp_rw [mul_add]
        exact lintegral_add_left (hp.coe_nnreal_ennreal.mul hκ_enn.lintegral_prod_right) _
      _ = (∫⁻ q in B ×ˢ A, (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) ∂(lam.prod lam)) +
          ∫⁻ x in B ∩ A, (p x : ℝ≥0∞) * ENNReal.ofReal (holdingProb lam κ x) ∂lam := by
        congr 1
        · simp_rw [hmul_int]
          exact (setLIntegral_prod (fun q : 𝓧 × 𝓧 ↦ (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞))
            hf_meas.aemeasurable).symm
        · have hsplit : (fun y ↦ (p y : ℝ≥0∞) *
                (ENNReal.ofReal (holdingProb lam κ y) * A.indicator 1 y)) =
              A.indicator (fun y ↦ (p y : ℝ≥0∞) * ENNReal.ofReal (holdingProb lam κ y)) := by
            ext y; by_cases hy : y ∈ A <;> simp [hy]
          rw [hsplit, lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_comm]
  have hprod_eq :
      ∫⁻ q in A ×ˢ B, (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) ∂(lam.prod lam) =
        ∫⁻ q in B ×ˢ A, (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) ∂(lam.prod lam) := by
    have hf_swap : Measurable (fun q : 𝓧 × 𝓧 ↦ (p q.2 : ℝ≥0∞) * (κ q.2 q.1 : ℝ≥0∞)) :=
      hf_meas.comp measurable_swap
    calc
      ∫⁻ q in A ×ˢ B, (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) ∂(lam.prod lam) =
          ∫⁻ q in A ×ˢ B, (p q.2 : ℝ≥0∞) * (κ q.2 q.1 : ℝ≥0∞) ∂(lam.prod lam) :=
        lintegral_congr_ae (ae_restrict_of_ae hdb)
      _ = ∫⁻ y in B, (∫⁻ x in A, (p y : ℝ≥0∞) * (κ y x : ℝ≥0∞) ∂lam) ∂lam :=
        setLIntegral_prod_symm (fun q : 𝓧 × 𝓧 ↦ (p q.2 : ℝ≥0∞) * (κ q.2 q.1 : ℝ≥0∞))
          hf_swap.aemeasurable
      _ = ∫⁻ q in B ×ˢ A, (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞) ∂(lam.prod lam) :=
        (setLIntegral_prod (fun q : 𝓧 × 𝓧 ↦ (p q.1 : ℝ≥0∞) * (κ q.1 q.2 : ℝ≥0∞))
          hf_meas.aemeasurable).symm
  rw [hleft, hright, hprod_eq, Set.inter_comm A B]

end ReferenceMeasureFormulation

end Papers.arxiv_2608_03353
