module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songita Das, Gourab Ghatak, Chen Quan,
   Geethu Joseph, "Information Age-Controllability Trade-offs in Communication-Constrained
   Networks", arXiv:2605.28399 (v1), https://arxiv.org/abs/2605.28399. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import PaperLib.Probability.StochasticGeometry.PalmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2605_28399.ControlSystem
public import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Stochastic Geometry, Poisson Colouring, and SINR Outage Analysis

This module formalizes the spatial point-process thinning and conditional SINR slot-success
analysis of Section III.A (`\eqref{lambdas}` and Lemma 1) of Songita Das,
Gourab Ghatak, Chen Quan, and Geethu Joseph, *Information Age-Controllability Trade-offs in
Communication-Constrained Networks* (`arXiv:2605.28399v1`).

## Main declarations

- `Papers.arxiv_2605_28399.lambdaB`, `Papers.arxiv_2605_28399.lambdaS`,
  `Papers.arxiv_2605_28399.lambdaC`, `Papers.arxiv_2605_28399.lambdaEff`,
  `Papers.arxiv_2605_28399.effectiveAccessProb`: effective spatial densities `λ_{B_k}`,
  `λ_{S_k}`, `λ_{C_k}`, and `λ_eff` of active interferers (`\eqref{lambdas}`).
- `Papers.arxiv_2605_28399.modeMarkMeasure`, `Papers.arxiv_2605_28399.thinnedModeProcess`,
  `Papers.arxiv_2605_28399.activeInterfererProcess`,
  `Papers.arxiv_2605_28399.iIndepFun_thinnedModeProcess`,
  `Papers.arxiv_2605_28399.isPoissonRandomMeasure_thinnedModeProcess`,
  `Papers.arxiv_2605_28399.isPoissonRandomMeasure_activeInterfererProcess`,
  `Papers.arxiv_2605_28399.isReducedPalmKernel_activeInterfererProcess`: four-way independent
  Poisson colouring of controllers into block-access (`Φ_B`), pre-controllability slot-access
  (`Φ_S`), post-controllability slot-access (`Φ_C`), and silent transmitters, superposition of
  active interferers with intensity `λ_eff`, and Slivnyak reduced Palm invariance at the typical
  actuator.
- `Papers.arxiv_2605_28399.interfENNReal`, `Papers.arxiv_2605_28399.interfReal`,
  `Papers.arxiv_2605_28399.condSlotSuccessProb`,
  `Papers.arxiv_2605_28399.prob_ackIndicator_sinr_eq_condSlotSuccessProb`,
  `Papers.arxiv_2605_28399.condSlotSuccessProb_strictAnti_lamEff`,
  `Papers.arxiv_2605_28399.exists_coupled_sinr_ppp_model`: Rayleigh-faded Poisson shot-noise
  interference and closed-form conditional slot transmission success probability `ϱ_k` (Lemma 1),
  strict monotonicity in `λ_eff`, and canonical coupled probability-space realization.

## Source correspondence

- `main.tex` (`arXiv:2605.28399v1`):
  - Section III.A, `\eqref{lambdas}` — `lambdaB`, `lambdaS`, `lambdaC`, `lambdaEff`,
    `effectiveAccessProb`, `lambdaEff_eq_effectiveAccessProb_mul`.
  - Section II & Section III.A (Poisson dipole / Slivnyak thinning) — `modeMarkMeasure`,
    `thinnedModeProcess`, `activeInterfererProcess`, `iIndepFun_thinnedModeProcess`,
    `isPoissonRandomMeasure_activeInterfererProcess`,
    `isReducedPalmKernel_activeInterfererProcess`.
  - Section III.A, Lemma 1 & Appendix A —
    `interfENNReal`, `interfReal`, `condSlotSuccessProb`,
    `prob_ackIndicator_sinr_eq_condSlotSuccessProb`.

## Formalization Notes

None in Section III.A (`\eqref{lambdas}`) or Lemma 1.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_28399

/-! ### Effective spatial interferer densities (`\eqref{lambdas}`) -/

section EffectiveDensities

/-- Effective spatial density `λ_{B_k} = (1 - P_{O_{k-1}}) δ_{B_k} λ` of block-access
transmitters (`\eqref{lambdas}`). -/
def lambdaB (pO δB lam : ℝ) : ℝ :=
  (1 - pO) * δB * lam

/-- Defining equation for `lambdaB`. -/
theorem lambdaB_def (pO δB lam : ℝ) : lambdaB pO δB lam = (1 - pO) * δB * lam := rfl

/-- Effective spatial density `λ_{S_k} = (1 - P_{O_{k-1}}) (1 - δ_{B_k}) δ_{S_k} λ` of
pre-controllability slot-access transmitters (`\eqref{lambdas}`). -/
def lambdaS (pO δB δS lam : ℝ) : ℝ :=
  (1 - pO) * (1 - δB) * δS * lam

/-- Defining equation for `lambdaS`. -/
theorem lambdaS_def (pO δB δS lam : ℝ) :
    lambdaS pO δB δS lam = (1 - pO) * (1 - δB) * δS * lam := rfl

/-- Effective spatial density `λ_{C_k} = P_{O_{k-1}} δ_{C_k} λ` of post-controllability
slot-access transmitters (`\eqref{lambdas}`). -/
def lambdaC (pO δC lam : ℝ) : ℝ :=
  pO * δC * lam

/-- Defining equation for `lambdaC`. -/
theorem lambdaC_def (pO δC lam : ℝ) : lambdaC pO δC lam = pO * δC * lam := rfl

/-- Total effective spatial density `λ_eff = λ_{B_k} + λ_{S_k} + λ_{C_k}` of transmitting
controllers in any slot of block `k`. -/
def lambdaEff (pO δB δS δC lam : ℝ) : ℝ :=
  lambdaB pO δB lam + lambdaS pO δB δS lam + lambdaC pO δC lam

/-- Defining equation for `lambdaEff`. -/
theorem lambdaEff_def (pO δB δS δC lam : ℝ) :
    lambdaEff pO δB δS δC lam =
      lambdaB pO δB lam + lambdaS pO δB δS lam + lambdaC pO δC lam := rfl

/-- Aggregate per-slot channel-access probability
`(1 - P_{O_{k-1}})(δ_B + (1 - δ_B) δ_S) + P_{O_{k-1}} δ_C` of an arbitrary controller. -/
def effectiveAccessProb (pO δB δS δC : ℝ) : ℝ :=
  (1 - pO) * (δB + (1 - δB) * δS) + pO * δC

/-- Defining equation for `effectiveAccessProb`. -/
theorem effectiveAccessProb_def (pO δB δS δC : ℝ) :
    effectiveAccessProb pO δB δS δC = (1 - pO) * (δB + (1 - δB) * δS) + pO * δC := rfl

/-- Factorization `λ_eff = ((1 - P_{O_{k-1}})(δ_B + (1 - δ_B) δ_S) + P_{O_{k-1}} δ_C) λ`. -/
theorem lambdaEff_eq_effectiveAccessProb_mul (pO δB δS δC lam : ℝ) :
    lambdaEff pO δB δS δC lam = effectiveAccessProb pO δB δS δC * lam := by
  simp only [lambdaEff_def, lambdaB_def, lambdaS_def, lambdaC_def, effectiveAccessProb_def]
  ring

@[simp]
theorem lambdaB_zero_cumControl (δB lam : ℝ) : lambdaB 0 δB lam = δB * lam := by
  simp [lambdaB_def]

@[simp]
theorem lambdaS_zero_cumControl (δB δS lam : ℝ) :
    lambdaS 0 δB δS lam = (1 - δB) * δS * lam := by
  simp [lambdaS_def]

@[simp]
theorem lambdaC_zero_cumControl (δC lam : ℝ) : lambdaC 0 δC lam = 0 := by
  simp [lambdaC_def]

@[simp]
theorem lambdaEff_zero_cumControl (δB δS δC lam : ℝ) :
    lambdaEff 0 δB δS δC lam = (δB + (1 - δB) * δS) * lam := by
  rw [lambdaEff_eq_effectiveAccessProb_mul, effectiveAccessProb_def]
  ring

theorem lambdaB_nonneg {pO δB lam : ℝ} (hp1 : pO ≤ 1) (hB0 : 0 ≤ δB) (hlam : 0 ≤ lam) :
    0 ≤ lambdaB pO δB lam := by
  rw [lambdaB_def]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hB0) hlam

theorem lambdaS_nonneg {pO δB δS lam : ℝ} (hp1 : pO ≤ 1) (hB1 : δB ≤ 1) (hS0 : 0 ≤ δS)
    (hlam : 0 ≤ lam) : 0 ≤ lambdaS pO δB δS lam := by
  rw [lambdaS_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hB1)) hS0) hlam

theorem lambdaC_nonneg {pO δC lam : ℝ} (hp0 : 0 ≤ pO) (hC0 : 0 ≤ δC) (hlam : 0 ≤ lam) :
    0 ≤ lambdaC pO δC lam := by
  rw [lambdaC_def]
  exact mul_nonneg (mul_nonneg hp0 hC0) hlam

theorem effectiveAccessProb_nonneg {pO δB δS δC : ℝ} (hp0 : 0 ≤ pO) (hp1 : pO ≤ 1)
    (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1) (hS0 : 0 ≤ δS) (hC0 : 0 ≤ δC) :
    0 ≤ effectiveAccessProb pO δB δS δC := by
  rw [effectiveAccessProb_def]
  have h1 : 0 ≤ (1 - pO) * (δB + (1 - δB) * δS) :=
    mul_nonneg (sub_nonneg.mpr hp1) (add_nonneg hB0 (mul_nonneg (sub_nonneg.mpr hB1) hS0))
  exact add_nonneg h1 (mul_nonneg hp0 hC0)

theorem effectiveAccessProb_le_one {pO δB δS δC : ℝ} (hp0 : 0 ≤ pO) (hp1 : pO ≤ 1)
    (hB1 : δB ≤ 1) (hS1 : δS ≤ 1) (hC1 : δC ≤ 1) :
    effectiveAccessProb pO δB δS δC ≤ 1 := by
  rw [effectiveAccessProb_def]
  have h1 : δB + (1 - δB) * δS ≤ 1 := by nlinarith
  have h2 : (1 - pO) * (δB + (1 - δB) * δS) ≤ (1 - pO) * 1 :=
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1)
  have h3 : pO * δC ≤ pO * 1 := mul_le_mul_of_nonneg_left hC1 hp0
  linarith

theorem lambdaEff_nonneg {pO δB δS δC lam : ℝ} (hp0 : 0 ≤ pO) (hp1 : pO ≤ 1)
    (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1) (hS0 : 0 ≤ δS) (hC0 : 0 ≤ δC) (hlam : 0 ≤ lam) :
    0 ≤ lambdaEff pO δB δS δC lam := by
  rw [lambdaEff_eq_effectiveAccessProb_mul]
  exact mul_nonneg (effectiveAccessProb_nonneg hp0 hp1 hB0 hB1 hS0 hC0) hlam

end EffectiveDensities

/-! ### Four-way Poisson colouring, superposition, and Slivnyak Palm invariance -/

section PoissonColouring

/-- Four-outcome categorical mark distribution on `Fin 4` assigning probabilities `pB`, `pS`, `pC`,
and `1 - (pB + pS + pC)` to modes `Φ_B` (`0`), `Φ_S` (`1`), `Φ_C` (`2`), and silent (`3`). -/
def modeMarkMeasure (pB pS pC : ℝ) : Measure (Fin 4) :=
  ENNReal.ofReal pB • Measure.dirac 0 +
    ENNReal.ofReal pS • Measure.dirac 1 +
    ENNReal.ofReal pC • Measure.dirac 2 +
    ENNReal.ofReal (1 - (pB + pS + pC)) • Measure.dirac 3

/-- Defining equation for `modeMarkMeasure`. -/
theorem modeMarkMeasure_def (pB pS pC : ℝ) :
    modeMarkMeasure pB pS pC =
      ENNReal.ofReal pB • Measure.dirac 0 +
        ENNReal.ofReal pS • Measure.dirac 1 +
        ENNReal.ofReal pC • Measure.dirac 2 +
        ENNReal.ofReal (1 - (pB + pS + pC)) • Measure.dirac 3 := rfl

@[simp]
theorem modeMarkMeasure_singleton_zero (pB pS pC : ℝ) :
    modeMarkMeasure pB pS pC {0} = ENNReal.ofReal pB := by
  simp [modeMarkMeasure_def]

@[simp]
theorem modeMarkMeasure_singleton_one (pB pS pC : ℝ) :
    modeMarkMeasure pB pS pC {1} = ENNReal.ofReal pS := by
  simp [modeMarkMeasure_def]

@[simp]
theorem modeMarkMeasure_singleton_two (pB pS pC : ℝ) :
    modeMarkMeasure pB pS pC {2} = ENNReal.ofReal pC := by
  simp [modeMarkMeasure_def]

@[simp]
theorem modeMarkMeasure_singleton_three (pB pS pC : ℝ) :
    modeMarkMeasure pB pS pC {3} = ENNReal.ofReal (1 - (pB + pS + pC)) := by
  simp [modeMarkMeasure_def]

theorem isProbabilityMeasure_modeMarkMeasure {pB pS pC : ℝ} (hpB : 0 ≤ pB) (hpS : 0 ≤ pS)
    (hpC : 0 ≤ pC) (hsum : pB + pS + pC ≤ 1) :
    IsProbabilityMeasure (modeMarkMeasure pB pS pC) where
  measure_univ := by
    have huniv : (Set.univ : Set (Fin 4)) = {0, 1, 2, 3} := by
      ext i; fin_cases i <;> simp
    have hsum_single :
        modeMarkMeasure pB pS pC {0, 1, 2, 3} =
          modeMarkMeasure pB pS pC {0} + modeMarkMeasure pB pS pC {1} +
            modeMarkMeasure pB pS pC {2} + modeMarkMeasure pB pS pC {3} := by
      have h0 : Disjoint ({0} : Set (Fin 4)) {1, 2, 3} := by
        rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
      have h1 : Disjoint ({1} : Set (Fin 4)) {2, 3} := by
        rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
      have h2 : Disjoint ({2} : Set (Fin 4)) {3} := by simp
      rw [Set.insert_eq, measure_union h0 .of_discrete, Set.insert_eq,
        measure_union h1 .of_discrete, Set.insert_eq, measure_union h2 .of_discrete]
      abel
    rw [huniv, hsum_single, modeMarkMeasure_singleton_zero, modeMarkMeasure_singleton_one,
      modeMarkMeasure_singleton_two, modeMarkMeasure_singleton_three,
      ← ENNReal.ofReal_add hpB hpS, ← ENNReal.ofReal_add (add_nonneg hpB hpS) hpC,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hpB hpS) hpC) (sub_nonneg.mpr hsum)]
    simp

/-- Ground-projected point process of controllers in mode `m : Fin 4` extracted from a
4-way marked point process `M` on `ℝ² × Fin 4`. -/
def thinnedModeProcess {Ω : Type*} (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4))
    (m : Fin 4) (ω : Ω) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((M ω).restrict {q | q.2 = m}).map Prod.fst

/-- Defining equation for `thinnedModeProcess`. -/
theorem thinnedModeProcess_def {Ω : Type*}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4)) (m : Fin 4) (ω : Ω) :
    thinnedModeProcess M m ω = ((M ω).restrict {q | q.2 = m}).map Prod.fst := rfl

/-- Superposition of all actively transmitting interferer processes (`Φ_B`, `Φ_S`, `Φ_C`) in a
slot. -/
def activeInterfererProcess {Ω : Type*} (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4))
    (ω : Ω) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  thinnedModeProcess M 0 ω + thinnedModeProcess M 1 ω + thinnedModeProcess M 2 ω

/-- Defining equation for `activeInterfererProcess`. -/
theorem activeInterfererProcess_def {Ω : Type*}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4)) (ω : Ω) :
    activeInterfererProcess M ω =
      thinnedModeProcess M 0 ω + thinnedModeProcess M 1 ω + thinnedModeProcess M 2 ω := rfl

/-- Pathwise identity equating `activeInterfererProcess M ω` with the ground projection of all
points carrying an active mode mark `m ≠ 3`. -/
theorem activeInterfererProcess_eq_restrict_ne_three {Ω : Type*}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4)) (ω : Ω) :
    activeInterfererProcess M ω = ((M ω).restrict {q | q.2 ≠ 3}).map Prod.fst := by
  have hunion : ({q : EuclideanSpace ℝ (Fin 2) × Fin 4 | q.2 = 0} ∪
      {q | q.2 = 1} ∪ {q | q.2 = 2}) = {q | q.2 ≠ 3} := by
    ext ⟨x, m⟩; fin_cases m <;> simp
  have hd01 : Disjoint ({q : EuclideanSpace ℝ (Fin 2) × Fin 4 | q.2 = 0}) {q | q.2 = 1} := by
    rw [Set.disjoint_left]; intro q h0 h1; simp_all
  have hd012 : Disjoint ({q : EuclideanSpace ℝ (Fin 2) × Fin 4 | q.2 = 0} ∪ {q | q.2 = 1})
      {q | q.2 = 2} := by
    rw [Set.disjoint_left]; rintro q (h0 | h1) h2 <;> simp_all
  have hm1 : MeasurableSet ({q : EuclideanSpace ℝ (Fin 2) × Fin 4 | q.2 = 1}) :=
    measurable_snd (measurableSet_singleton 1)
  have hm2 : MeasurableSet ({q : EuclideanSpace ℝ (Fin 2) × Fin 4 | q.2 = 2}) :=
    measurable_snd (measurableSet_singleton 2)
  rw [activeInterfererProcess_def, thinnedModeProcess_def, thinnedModeProcess_def,
    thinnedModeProcess_def, ← Measure.map_add _ _ measurable_fst,
    ← Measure.map_add _ _ measurable_fst, ← Measure.restrict_union hd01 hm1,
    ← Measure.restrict_union hd012 hm2, hunion]

private def modeIntensity (pO δB δS δC lam : ℝ) : Fin 4 → Measure (EuclideanSpace ℝ (Fin 2))
  | 0 => ENNReal.ofReal (lambdaB pO δB lam) • volume
  | 1 => ENNReal.ofReal (lambdaS pO δB δS lam) • volume
  | 2 => ENNReal.ofReal (lambdaC pO δC lam) • volume
  | 3 => ENNReal.ofReal ((1 - effectiveAccessProb pO δB δS δC) * lam) • volume

private lemma colouring_thinnedModeProcess_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pO δB δS δC lam : ℝ} (hp0 : 0 ≤ pO) (hp1 : pO ≤ 1) (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1)
    (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1) (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1) (hlam : 0 ≤ lam)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4)}
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • volume).prod
        (modeMarkMeasure ((1 - pO) * δB) ((1 - pO) * (1 - δB) * δS) (pO * δC)))) :
    iIndepFun (fun m ω ↦ thinnedModeProcess M m ω) P ∧
      ∀ m : Fin 4, IsPoissonRandomMeasure P (thinnedModeProcess M m)
        (modeIntensity pO δB δS δC lam m) := by
  let pB := (1 - pO) * δB
  let pS := (1 - pO) * (1 - δB) * δS
  let pC := pO * δC
  have hpB : 0 ≤ pB := mul_nonneg (sub_nonneg.mpr hp1) hB0
  have hpS : 0 ≤ pS := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hB1)) hS0
  have hpC : 0 ≤ pC := mul_nonneg hp0 hC0
  have hp_sum : pB + pS + pC = effectiveAccessProb pO δB δS δC := by
    simp only [pB, pS, pC, effectiveAccessProb_def]; ring
  have hsum_le : pB + pS + pC ≤ 1 :=
    hp_sum.le.trans (effectiveAccessProb_le_one hp0 hp1 hB1 hS1 hC1)
  have : IsProbabilityMeasure (modeMarkMeasure pB pS pC) :=
    isProbabilityMeasure_modeMarkMeasure hpB hpS hpC hsum_le
  let Λ : Measure (EuclideanSpace ℝ (Fin 2)) := ENNReal.ofReal lam • volume
  have hM' : IsPoissonRandomMeasure P M (Λ ⊗ₘ Kernel.const _ (modeMarkMeasure pB pS pC)) := by
    rwa [Measure.compProd_const]
  let A : Fin 4 → Set (EuclideanSpace ℝ (Fin 2) × Fin 4) := fun m ↦ {q | q.2 = m}
  have hA : ∀ m : Fin 4, MeasurableSet (A m) := fun m ↦
    measurable_snd (measurableSet_singleton m)
  have hd : Pairwise (Disjoint on A) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro q h1 h2
    exact hne (h1.symm.trans h2)
  obtain ⟨hind, hpois⟩ := hM'.colouring_of_compProd hA hd
  refine ⟨hind, fun m ↦ ?_⟩
  have hsec (x : EuclideanSpace ℝ (Fin 2)) :
      (Kernel.const (EuclideanSpace ℝ (Fin 2)) (modeMarkMeasure pB pS pC)) x
        (Prod.mk x ⁻¹' A m) =
        modeMarkMeasure pB pS pC {m} := by
    rw [Kernel.const_apply]
    congr 1
  have hint_eq :
      (Λ.withDensity fun x ↦
        (Kernel.const (EuclideanSpace ℝ (Fin 2)) (modeMarkMeasure pB pS pC)) x
          (Prod.mk x ⁻¹' A m)) = modeIntensity pO δB δS δC lam m := by
    simp_rw [hsec]
    rw [withDensity_const]
    dsimp only [Λ]
    rw [smul_smul, mul_comm]
    fin_cases m
    · change (ENNReal.ofReal lam * modeMarkMeasure pB pS pC {0}) • volume =
          ENNReal.ofReal (lambdaB pO δB lam) • volume
      rw [modeMarkMeasure_singleton_zero, ← ENNReal.ofReal_mul hlam, mul_comm lam pB]
      dsimp only [pB]
      rw [lambdaB_def]
    · change (ENNReal.ofReal lam * modeMarkMeasure pB pS pC {1}) • volume =
          ENNReal.ofReal (lambdaS pO δB δS lam) • volume
      rw [modeMarkMeasure_singleton_one, ← ENNReal.ofReal_mul hlam, mul_comm lam pS]
      dsimp only [pS]
      rw [lambdaS_def]
    · change (ENNReal.ofReal lam * modeMarkMeasure pB pS pC {2}) • volume =
          ENNReal.ofReal (lambdaC pO δC lam) • volume
      rw [modeMarkMeasure_singleton_two, ← ENNReal.ofReal_mul hlam, mul_comm lam pC]
      dsimp only [pC]
      rw [lambdaC_def]
    · change (ENNReal.ofReal lam * modeMarkMeasure pB pS pC {3}) • volume =
          ENNReal.ofReal ((1 - effectiveAccessProb pO δB δS δC) * lam) • volume
      rw [modeMarkMeasure_singleton_three, hp_sum, ← ENNReal.ofReal_mul hlam, mul_comm lam]
  have hm := hpois m
  rw [hint_eq] at hm
  exact hm

/-- The four thinned mode processes (`Φ_B`, `Φ_S`, `Φ_C`, and silent) are mutually independent
random measures on `ℝ²`. -/
theorem iIndepFun_thinnedModeProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pO δB δS δC lam : ℝ} (hp0 : 0 ≤ pO) (hp1 : pO ≤ 1) (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1)
    (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1) (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1) (hlam : 0 ≤ lam)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4)}
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • volume).prod
        (modeMarkMeasure ((1 - pO) * δB) ((1 - pO) * (1 - δB) * δS) (pO * δC)))) :
    iIndepFun (fun m ω ↦ thinnedModeProcess M m ω) P :=
  (colouring_thinnedModeProcess_aux hp0 hp1 hB0 hB1 hS0 hS1 hC0 hC1 hlam hM).1

/-- Each thinned active mode process (`Φ_B`, `Φ_S`, `Φ_C`) is a homogeneous Poisson random measure
on `ℝ²` with spatial density `λ_{B_k}`, `λ_{S_k}`, or `λ_{C_k}` (`\eqref{lambdas}`). -/
theorem isPoissonRandomMeasure_thinnedModeProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pO δB δS δC lam : ℝ} (hp0 : 0 ≤ pO) (hp1 : pO ≤ 1) (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1)
    (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1) (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1) (hlam : 0 ≤ lam)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4)}
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • volume).prod
        (modeMarkMeasure ((1 - pO) * δB) ((1 - pO) * (1 - δB) * δS) (pO * δC)))) :
    IsPoissonRandomMeasure P (thinnedModeProcess M 0)
        (ENNReal.ofReal (lambdaB pO δB lam) • volume) ∧
      IsPoissonRandomMeasure P (thinnedModeProcess M 1)
        (ENNReal.ofReal (lambdaS pO δB δS lam) • volume) ∧
      IsPoissonRandomMeasure P (thinnedModeProcess M 2)
        (ENNReal.ofReal (lambdaC pO δC lam) • volume) := by
  have h := (colouring_thinnedModeProcess_aux hp0 hp1 hB0 hB1 hS0 hS1 hC0 hC1 hlam hM).2
  exact ⟨h 0, h 1, h 2⟩

/-- **Active interferer superposition (`\eqref{lambdas}`).** The superposition
`activeInterfererProcess M` of active transmitters in `Φ_B`, `Φ_S`, and `Φ_C` is a homogeneous
Poisson random measure on `ℝ²` with intensity `λ_eff • volume`. -/
theorem isPoissonRandomMeasure_activeInterfererProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {pO δB δS δC lam : ℝ} (hp0 : 0 ≤ pO) (hp1 : pO ≤ 1) (hB0 : 0 ≤ δB)
    (hB1 : δB ≤ 1) (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1) (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1)
    (hlam : 0 ≤ lam)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4)}
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • volume).prod
        (modeMarkMeasure ((1 - pO) * δB) ((1 - pO) * (1 - δB) * δS) (pO * δC)))) :
    IsPoissonRandomMeasure P (activeInterfererProcess M)
      (ENNReal.ofReal (lambdaEff pO δB δS δC lam) • volume) := by
  obtain ⟨hind, hpois⟩ :=
    colouring_thinnedModeProcess_aux hp0 hp1 hB0 hB1 hS0 hS1 hC0 hC1 hlam hM
  let s : Finset (Fin 4) := {0, 1, 2}
  have hind_s : iIndepFun (fun i : s ↦ thinnedModeProcess M i.1) P :=
    hind.precomp Subtype.val_injective
  have hsup := isPoissonRandomMeasure_finsetSum (s := s) (fun i _ ↦ hpois i) hind_s
  have hsum_fun :
      (fun ω ↦ ∑ i ∈ s, thinnedModeProcess M i ω) = activeInterfererProcess M := by
    ext ω
    have h01 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
    have h12 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    simp only [s, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
      activeInterfererProcess_def, add_assoc]
  have hsum_int :
      (∑ i ∈ s, modeIntensity pO δB δS δC lam i) =
        ENNReal.ofReal (lambdaEff pO δB δS δC lam) • volume := by
    have h01 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
    have h12 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    simp only [s, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
      modeIntensity]
    rw [← add_assoc, ← add_smul, ← add_smul,
      ← ENNReal.ofReal_add (lambdaB_nonneg hp1 hB0 hlam) (lambdaS_nonneg hp1 hB1 hS0 hlam),
      ← ENNReal.ofReal_add
        (add_nonneg (lambdaB_nonneg hp1 hB0 hlam) (lambdaS_nonneg hp1 hB1 hS0 hlam))
        (lambdaC_nonneg hp0 hC0 hlam),
      lambdaEff_def]
  rwa [hsum_fun, hsum_int] at hsup

/-- **Slivnyak reduced Palm invariance.** The constant kernel
`Kernel.const (EuclideanSpace ℝ (Fin 2)) (P.map (activeInterfererProcess M))` is a reduced Palm
kernel of `activeInterfererProcess M` relative to `ENNReal.ofReal λ_eff • volume` (in particular,
conditioning on the typical actuator at the origin leaves the interferer PPP law invariant). -/
theorem isReducedPalmKernel_activeInterfererProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {pO δB δS δC lam : ℝ} (hp0 : 0 ≤ pO) (hp1 : pO ≤ 1) (hB0 : 0 ≤ δB)
    (hB1 : δB ≤ 1) (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1) (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1)
    (hlam : 0 ≤ lam)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4)}
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • volume).prod
        (modeMarkMeasure ((1 - pO) * δB) ((1 - pO) * (1 - δB) * δS) (pO * δC)))) :
    IsReducedPalmKernel P (activeInterfererProcess M)
      (ENNReal.ofReal (lambdaEff pO δB δS δC lam) • volume)
      (Kernel.const _ (P.map (activeInterfererProcess M))) := by
  have : IsFiniteMeasureOnCompacts (ENNReal.ofReal (lambdaEff pO δB δS δC lam) •
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  exact (isPoissonRandomMeasure_activeInterfererProcess hp0 hp1 hB0 hB1 hS0 hS1 hC0 hC1 hlam hM)
    |>.isReducedPalmKernel_const_map

end PoissonColouring

/-! ### Conditional slot transmission success probability `ϱ_k` (Lemma 1) -/

section ConditionalSlotSuccess

/-- Shot-noise response kernel `h((x, g), ()) = ENNReal.ofReal (ξ max(g, 0) ‖x‖^{-α})` for an
interferer at location `x ∈ ℝ²` with fast-fading power gain `g`. -/
def interfKernel (ξ α : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ → Unit → ℝ≥0∞ :=
  fun p _ ↦ ENNReal.ofReal (ξ * max p.2 0 * ‖p.1‖ ^ (-α))

/-- Defining equation for `interfKernel`. -/
theorem interfKernel_def (ξ α : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) (u : Unit) :
    interfKernel ξ α p u = ENNReal.ofReal (ξ * max p.2 0 * ‖p.1‖ ^ (-α)) := rfl

@[fun_prop]
theorem measurable_interfKernel (ξ α : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ interfKernel ξ α p () := by
  unfold interfKernel
  refine ENNReal.measurable_ofReal.comp ?_
  refine (measurable_const.mul (measurable_snd.max measurable_const)).mul ?_
  exact (continuous_norm.comp continuous_fst).measurable.pow_const (-α)

/-- Extended-nonnegative aggregate interference power `∑_{j ∈ Φ̄_t} ξ |h_j(t)|² r_j^{-α}`
represented as a Poisson shot-noise functional. -/
def interfENNReal {Ω : Type*} (ξ α : ℝ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) : ℝ≥0∞ :=
  ennrealShotNoise N (interfKernel ξ α) ω ()

/-- Defining equation for `interfENNReal`. -/
theorem interfENNReal_def {Ω : Type*} (ξ α : ℝ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) :
    interfENNReal ξ α N ω = ennrealShotNoise N (interfKernel ξ α) ω () := rfl

@[fun_prop]
theorem measurable_interfENNReal {Ω : Type*} [MeasurableSpace Ω] (ξ α : ℝ)
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hN : Measurable N) :
    Measurable (interfENNReal ξ α N) :=
  measurable_ennrealShotNoise hN (measurable_interfKernel ξ α)

/-- Real-valued aggregate interference power at the typical actuator. -/
def interfReal {Ω : Type*} (ξ α : ℝ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) : ℝ :=
  (interfENNReal ξ α N ω).toReal

/-- Defining equation for `interfReal`. -/
theorem interfReal_def {Ω : Type*} (ξ α : ℝ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) :
    interfReal ξ α N ω = (interfENNReal ξ α N ω).toReal := rfl

theorem interfReal_nonneg {Ω : Type*} (ξ α : ℝ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) :
    0 ≤ interfReal ξ α N ω :=
  ENNReal.toReal_nonneg

@[fun_prop]
theorem measurable_interfReal {Ω : Type*} [MeasurableSpace Ω] (ξ α : ℝ)
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hN : Measurable N) :
    Measurable (interfReal ξ α N) :=
  (measurable_interfENNReal ξ α hN).ennreal_toReal

/-- Closed-form conditional slot transmission success probability `ϱ_k` from Lemma 1:
`ϱ_k = exp(- γ N_o / (ξ r_0^{-α})) exp(- 2π λ_eff ∫_0^∞ (γ r^{-α} / (r_0^{-α} + γ r^{-α})) r dr)`.
-/
def condSlotSuccessProb (ξ N₀ r₀ α γ lamEff : ℝ) : ℝ :=
  Real.exp (-(γ * N₀ / (ξ * r₀ ^ (-α)))) *
    Real.exp
      (-(2 * Real.pi * lamEff *
        ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r))

/-- Defining equation for `condSlotSuccessProb`. -/
theorem condSlotSuccessProb_def (ξ N₀ r₀ α γ lamEff : ℝ) :
    condSlotSuccessProb ξ N₀ r₀ α γ lamEff =
      Real.exp (-(γ * N₀ / (ξ * r₀ ^ (-α)))) *
        Real.exp
          (-(2 * Real.pi * lamEff *
            ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r)) := rfl

/-- Any two access policies with the same `effectiveAccessProb` produce the same `lambdaEff` and
hence identical conditional slot success probabilities `ϱ_k`. -/
theorem condSlotSuccessProb_eq_of_same_effectiveAccessProb (ξ N₀ r₀ α γ lam : ℝ)
    {pO₁ δB₁ δS₁ δC₁ pO₂ δB₂ δS₂ δC₂ : ℝ}
    (heq : effectiveAccessProb pO₁ δB₁ δS₁ δC₁ = effectiveAccessProb pO₂ δB₂ δS₂ δC₂) :
    condSlotSuccessProb ξ N₀ r₀ α γ (lambdaEff pO₁ δB₁ δS₁ δC₁ lam) =
      condSlotSuccessProb ξ N₀ r₀ α γ (lambdaEff pO₂ δB₂ δS₂ δC₂ lam) := by
  rw [lambdaEff_eq_effectiveAccessProb_mul, lambdaEff_eq_effectiveAccessProb_mul, heq]

private lemma expNeg_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  lift x to ℝ≥0 using hx
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.expNeg_coe,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le, ENNReal.coe_inj]
  ext
  simp [Real.coe_toNNReal _ (Real.exp_pos _).le]

private lemma lintegral_expMeasure_one_sub_expNeg {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ g : ℝ, (1 - (ENNReal.expNeg (ENNReal.ofReal (max g 0 * u)) : ℝ≥0∞)) ∂(expMeasure 1)) =
      ENNReal.ofReal (u / (1 + u)) := by
  have hexp_eq : expMeasure 1 =
      (volume : Measure ℝ).withDensity (fun g ↦ ENNReal.ofReal (exponentialPDFReal 1 g)) := rfl
  rw [hexp_eq, lintegral_withDensity_eq_lintegral_mul _
    (measurable_exponentialPDFReal 1).ennreal_ofReal
    (g := fun g : ℝ ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (max g 0 * u)) : ℝ≥0∞))
    (by fun_prop)]
  change (∫⁻ g : ℝ,
      exponentialPDF 1 g * (1 - (ENNReal.expNeg (ENNReal.ofReal (max g 0 * u)) : ℝ≥0∞))) =
    ENNReal.ofReal (u / (1 + u))
  have hsplit := lintegral_add_compl (μ := volume)
    (fun g : ℝ ↦ exponentialPDF 1 g * (1 - (ENNReal.expNeg (ENNReal.ofReal (max g 0 * u)) : ℝ≥0∞)))
    (measurableSet_Ici (a := (0 : ℝ)))
  rw [← hsplit, compl_Ici]
  have hleft :
      (∫⁻ g in Set.Iio (0 : ℝ),
        exponentialPDF 1 g * (1 - (ENNReal.expNeg (ENNReal.ofReal (max g 0 * u)) : ℝ≥0∞))) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ ↦ (0 : ℝ≥0∞))]
    · simp
    · intro g (hg : g < 0)
      dsimp only
      rw [exponentialPDF_of_neg hg, zero_mul]
  have hright_integrand :
      (fun g : ℝ ↦ exponentialPDF 1 g *
        (1 - (ENNReal.expNeg (ENNReal.ofReal (max g 0 * u)) : ℝ≥0∞))) =ᶠ[
          ae (volume.restrict (Set.Ici 0))]
      fun g : ℝ ↦ ENNReal.ofReal (Real.exp (-g) - Real.exp (-(1 + u) * g)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with g (hg : 0 ≤ g)
    have hmax : max g 0 = g := max_eq_left hg
    have hgu : 0 ≤ g * u := mul_nonneg hg hu
    rw [exponentialPDF_of_nonneg hg, one_mul, one_mul, hmax, expNeg_ofReal_of_nonneg hgu,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hexp_prod : Real.exp (-g) * Real.exp (-(g * u)) = Real.exp (-(1 + u) * g) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hint1 : IntegrableOn (fun g : ℝ ↦ Real.exp (-g)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hint2 : IntegrableOn (fun g : ℝ ↦ Real.exp (-(1 + u) * g)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (a := -(1 + u)) (by linarith) 0
  have hint_sub :
      IntegrableOn (fun g : ℝ ↦ Real.exp (-g) - Real.exp (-(1 + u) * g)) (Set.Ioi 0) :=
    hint1.sub hint2
  have hnonneg :
      (fun _ : ℝ ↦ (0 : ℝ)) ≤ᶠ[ae (volume.restrict (Set.Ici 0))]
        fun g : ℝ ↦ Real.exp (-g) - Real.exp (-(1 + u) * g) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with g hg
    have hg0 : 0 ≤ g := hg
    rw [sub_nonneg]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [hleft, add_zero, lintegral_congr_ae hright_integrand,
    ← ofReal_integral_eq_lintegral_ofReal
      (hint_sub.congr_set_ae Ioi_ae_eq_Ici.symm) hnonneg,
    integral_Ici_eq_integral_Ioi,
    show (∫ g in Set.Ioi (0 : ℝ), (Real.exp (-g) - Real.exp (-(1 + u) * g))) =
      (∫ g in Set.Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * g)) -
        ∫ g in Set.Ioi (0 : ℝ), Real.exp (-(1 + u) * g) by
      simp_rw [neg_one_mul]
      exact integral_sub hint1 hint2,
    integral_exp_mul_Ioi (a := -1) (by norm_num) 0,
    integral_exp_mul_Ioi (a := -(1 + u)) (by linarith) 0]
  have hu1 : (1 + u : ℝ) ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero]
  congr 1
  field_simp [hu1]
  ring

private lemma integrableOn_radial_rational {c α : ℝ} (hc : 0 ≤ c) (hα : 2 < α) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 - 1) • ((c * r ^ (-α)) / (1 + c * r ^ (-α))))
      (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc])
      (by fun_prop) (M := 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have hnum0 : 0 ≤ c * r ^ (-α) := mul_nonneg hc (Real.rpow_nonneg hr0.le _)
    have hfrac : (c * r ^ (-α)) / (1 + c * r ^ (-α)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hprod_nonneg : 0 ≤ r ^ (2 - 1) • ((c * r ^ (-α)) / (1 + c * r ^ (-α))) := by
      simp only [Nat.reduceSub, pow_one, smul_eq_mul]
      exact mul_nonneg hr0.le (div_nonneg hnum0 (by linarith))
    rw [Real.norm_of_nonneg hprod_nonneg]
    simp only [Nat.reduceSub, pow_one, smul_eq_mul]
    nlinarith
  · have hdom : IntegrableOn (fun r : ℝ ↦ c * r ^ (1 - α)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul c
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hnum0 : 0 ≤ c * r ^ (-α) := mul_nonneg hc (Real.rpow_nonneg hr0.le _)
    have hprod_nonneg : 0 ≤ r ^ (2 - 1) • ((c * r ^ (-α)) / (1 + c * r ^ (-α))) := by
      simp only [Nat.reduceSub, pow_one, smul_eq_mul]
      exact mul_nonneg hr0.le (div_nonneg hnum0 (by linarith))
    rw [Real.norm_of_nonneg hprod_nonneg]
    simp only [Nat.reduceSub, pow_one, smul_eq_mul]
    have hdiv_le : (c * r ^ (-α)) / (1 + c * r ^ (-α)) ≤ c * r ^ (-α) :=
      div_le_self hnum0 (by linarith)
    calc
      r * ((c * r ^ (-α)) / (1 + c * r ^ (-α))) ≤ r * (c * r ^ (-α)) :=
        mul_le_mul_of_nonneg_left hdiv_le hr0.le
      _ = c * (r ^ (1 : ℝ) * r ^ (-α)) := by rw [Real.rpow_one]; ring
      _ = c * r ^ (1 - α) := by rw [← Real.rpow_add hr0, sub_eq_add_neg]

private lemma lintegral_prod_one_sub_expNeg {ξ α lamEff s : ℝ} (hξ : 0 < ξ) (hα : 2 < α)
    (hlam : 0 ≤ lamEff) (hs : 0 ≤ s) :
    (∫⁻ p : EuclideanSpace ℝ (Fin 2) × ℝ,
      (1 - (ENNReal.expNeg (ENNReal.ofReal s * interfKernel ξ α p ()) : ℝ≥0∞))
        ∂((ENNReal.ofReal lamEff • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
          (expMeasure 1))) =
      ENNReal.ofReal (2 * Real.pi * lamEff *
        ∫ r in Set.Ioi (0 : ℝ), ((s * ξ * r ^ (-α)) / (1 + s * ξ * r ^ (-α))) * r) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (1 - (ENNReal.expNeg (ENNReal.ofReal s * interfKernel ξ α p ()) : ℝ≥0∞)) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul (measurable_interfKernel ξ α))))
  rw [lintegral_prod _ hm.aemeasurable]
  have hinner (x : EuclideanSpace ℝ (Fin 2)) :
      (∫⁻ g : ℝ,
        (1 - (ENNReal.expNeg (ENNReal.ofReal s * interfKernel ξ α (x, g) ()) : ℝ≥0∞))
          ∂(expMeasure 1)) =
        ENNReal.ofReal ((s * ξ * ‖x‖ ^ (-α)) / (1 + s * ξ * ‖x‖ ^ (-α))) := by
    have hmul (g : ℝ) :
        ENNReal.ofReal s * interfKernel ξ α (x, g) () =
          ENNReal.ofReal (max g 0 * (s * ξ * ‖x‖ ^ (-α))) := by
      rw [interfKernel_def, ← ENNReal.ofReal_mul hs]
      congr 1
      ring
    simp_rw [hmul]
    exact lintegral_expMeasure_one_sub_expNeg
      (mul_nonneg (mul_nonneg hs hξ.le) (Real.rpow_nonneg (norm_nonneg x) _))
  simp_rw [hinner]
  rw [lintegral_smul_measure, smul_eq_mul]
  let f : ℝ → ℝ := fun r ↦ (s * ξ * r ^ (-α)) / (1 + s * ξ * r ^ (-α))
  have hint_rad : IntegrableOn (fun r : ℝ ↦ r ^ (2 - 1) • f r) (Set.Ioi 0) :=
    integrableOn_radial_rational (mul_nonneg hs hξ.le) hα
  have hint_eucl : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))]
    simpa [finrank_euclideanSpace_fin] using hint_rad
  have hf_nonneg : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ f ‖x‖ := fun x ↦ by
    dsimp only [f]
    have hnum : 0 ≤ s * ξ * ‖x‖ ^ (-α) :=
      mul_nonneg (mul_nonneg hs hξ.le) (Real.rpow_nonneg (norm_nonneg x) _)
    exact div_nonneg hnum (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_eucl (Eventually.of_forall hf_nonneg),
    integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) f]
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [finrank_euclideanSpace_fin, hball, ← ENNReal.ofReal_mul hlam]
  congr 1
  simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hcomm :
      (∫ r in Set.Ioi (0 : ℝ), r * f r) =
        ∫ r in Set.Ioi (0 : ℝ), ((s * ξ * r ^ (-α)) / (1 + s * ξ * r ^ (-α))) * r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [f]
    ring
  rw [hcomm]
  ring

/-- **Almost-sure finiteness of aggregate interference (`2 < α`).** For path-loss exponent
`α > 2` and finite spatial density `λ_eff ≥ 0`, the Poisson shot-noise interference power
`interfENNReal ξ α N ω` is almost surely finite. -/
theorem ae_interfENNReal_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ α lamEff : ℝ} (hξ : 0 < ξ) (hα : 2 < α) (hlam : 0 ≤ lamEff)
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hN : IsPoissonRandomMeasure P N
      ((ENNReal.ofReal lamEff • volume).prod (expMeasure 1))) :
    ∀ᵐ ω ∂P, interfENNReal ξ α N ω < ⊤ := by
  let Λ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (ENNReal.ofReal lamEff • volume).prod (expMeasure 1)
  let F : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞ := fun n p ↦
    1 - (ENNReal.expNeg (ENNReal.ofReal (1 / (n + 1 : ℝ)) * interfKernel ξ α p ()) : ℝ≥0∞)
  let bound : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞ := F 0
  have hF_meas (n : ℕ) : Measurable (F n) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul (measurable_interfKernel ξ α))))
  have hF_bound (n : ℕ) : F n ≤ᵐ[Λ] bound := by
    refine Eventually.of_forall fun p ↦ ?_
    dsimp only [F, bound]
    refine ENNReal.monotone_one_sub_expNeg
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa using one_div_le_one_div_of_le zero_lt_one hn
  have hbound_fin : ∫⁻ p, bound p ∂Λ ≠ ⊤ := by
    dsimp only [bound, F, Λ]
    rw [Nat.cast_zero, zero_add, div_one, lintegral_prod_one_sub_expNeg hξ hα hlam zero_le_one]
    exact ENNReal.ofReal_ne_top
  have hF_lim : ∀ᵐ p ∂Λ, Tendsto (fun n ↦ F n p) atTop (𝓝 0) := by
    refine Eventually.of_forall fun p ↦ ?_
    dsimp only [F]
    have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ)) * interfKernel ξ α p ())
        atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have henn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      have hfin : interfKernel ξ α p () ≠ ⊤ := ENNReal.ofReal_ne_top
      simpa using ENNReal.Tendsto.mul_const henn (Or.inr hfin)
    have hexp : Tendsto (fun n : ℕ ↦
        (ENNReal.expNeg (ENNReal.ofReal (1 / (n + 1 : ℝ)) * interfKernel ξ α p ()) : ℝ≥0∞))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, tsub_self] using
      (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp hexp
  have hlim_int : Tendsto (fun n ↦ ∫⁻ p, F n p ∂Λ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence bound hF_meas hF_bound hbound_fin hF_lim
  let G : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    (ENNReal.expNeg (ENNReal.ofReal (1 / (n + 1 : ℝ)) * interfENNReal ξ α N ω) : ℝ≥0∞)
  have hG_meas (n : ℕ) : Measurable (G n) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_const.mul (measurable_interfENNReal ξ α hN.measurable)))
  have hG_bound (n : ℕ) : G n ≤ᵐ[P] fun _ ↦ (1 : ℝ≥0∞) :=
    Eventually.of_forall fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  have h1_fin : (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) ≠ ⊤ := by simp
  let S : Set Ω := {ω | interfENNReal ξ α N ω < ⊤}
  have hS_meas : MeasurableSet S := measurableSet_lt (measurable_interfENNReal ξ α hN.measurable)
    measurable_const
  have hG_lim :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ G n ω) atTop (𝓝 (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hω : interfENNReal ξ α N ω < ⊤
    · have hmem : ω ∈ S := hω
      simp only [hmem, indicator_of_mem, G]
      have hreal : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have henn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      have ht := ENNReal.Tendsto.mul_const henn (Or.inr hω.ne)
      rw [zero_mul] at ht
      simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp ht
    · have hnot : ω ∉ S := hω
      have htop : interfENNReal ξ α N ω = ⊤ := top_unique (not_lt.mp hω)
      simp only [hnot, indicator_of_notMem, not_false_eq_true, G, htop]
      have hconst : (fun n : ℕ ↦
          (ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ⊤) : ℝ≥0∞)) = fun _ ↦ 0 := by
        ext n
        have hpos : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        rw [ENNReal.mul_top hpos, ENNReal.expNeg_top, ENNReal.coe_zero]
      rw [hconst]
      exact tendsto_const_nhds
  have hlim_G : Tendsto (fun n ↦ ∫⁻ ω, G n ω ∂P) atTop (𝓝 (P S)) := by
    simpa [lintegral_indicator hS_meas] using
      tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) hG_meas hG_bound h1_fin hG_lim
  have hG_eq (n : ℕ) : ∫⁻ ω, G n ω ∂P = (ENNReal.expNeg (∫⁻ p, F n p ∂Λ) : ℝ≥0∞) := by
    dsimp only [G, F, Λ, interfENNReal]
    exact hN.lintegral_expNeg_ennrealShotNoise (measurable_interfKernel ξ α) _
  have hlim_rhs : Tendsto (fun n ↦ ∫⁻ ω, G n ω ∂P) atTop (𝓝 1) := by
    simp_rw [hG_eq]
    simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using
      (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp hlim_int
  have hPS : P S = 1 := tendsto_nhds_unique hlim_G hlim_rhs
  rw [ae_iff]
  have hcompl : {ω | ¬ interfENNReal ξ α N ω < ⊤} = Sᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hS_meas, hPS, tsub_self]

/-- **Lemma 1.** Conditional on the typical controller accessing the channel
(`access₀ = true`) in block `k` under any mode `φ`, when the typical fast-fading power gain
`h₀_sq = |h₀(t)|²` has law `Exp(1)` independent of the Rayleigh-faded active interferer Poisson
point process `N` of intensity `(λ_eff • volume) × Exp(1)`, the slot transmission success
probability `ℙ(G(t) = 1 | S_t = 1, φ)` equals `condSlotSuccessProb ξ N₀ r₀ α γ lamEff`. -/
theorem prob_ackIndicator_sinr_eq_condSlotSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ N₀ r₀ α γ lamEff : ℝ}
    (hξ : 0 < ξ) (hN₀ : 0 < N₀) (hr₀ : 0 < r₀) (hα : 2 < α) (hγ : 0 < γ) (hlam : 0 ≤ lamEff)
    {h₀_sq : Ω → ℝ} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hh₀_law : HasLaw h₀_sq (expMeasure 1) P)
    (hN : IsPoissonRandomMeasure P N ((ENNReal.ofReal lamEff • volume).prod (expMeasure 1)))
    (hindep : IndepFun h₀_sq N P) :
    P.real {ω | ackIndicator true
      (sinr true ξ (h₀_sq ω) r₀ α N₀ (interfReal ξ α N ω)) γ = true} =
      condSlotSuccessProb ξ N₀ r₀ α γ lamEff := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hr₀_pow : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀ (-α)
  have hsig : 0 < ξ * r₀ ^ (-α) := mul_pos hξ hr₀_pow
  let c₀ : ℝ := γ * N₀ / (ξ * r₀ ^ (-α))
  let s : ℝ := γ / (ξ * r₀ ^ (-α))
  have hc₀ : 0 < c₀ := div_pos (mul_pos hγ hN₀) hsig
  have hs : 0 < s := div_pos hγ hsig
  let Y : Ω → ℝ := fun ω ↦ c₀ + s * interfReal ξ α N ω
  have hY_meas : Measurable Y :=
    measurable_const.add (measurable_const.mul (measurable_interfReal ξ α hN.measurable))
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω ↦
    add_nonneg hc₀.le (mul_nonneg hs.le (interfReal_nonneg ξ α N ω))
  have hevent :
      {ω | ackIndicator true (sinr true ξ (h₀_sq ω) r₀ α N₀ (interfReal ξ α N ω)) γ = true} =
        {ω | Y ω < h₀_sq ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    have hden : 0 < N₀ + interfReal ξ α N ω := add_pos_of_pos_of_nonneg hN₀
      (interfReal_nonneg ξ α N ω)
    rw [ackIndicator_sinr_true_iff hden]
    dsimp only [Y, c₀, s]
    constructor
    · intro hgt
      have hdiv : γ * (N₀ + interfReal ξ α N ω) / (ξ * r₀ ^ (-α)) < h₀_sq ω :=
        (div_lt_iff₀ hsig).mpr (by linarith)
      convert hdiv using 1
      ring
    · intro hlt
      have hmul : (γ * N₀ / (ξ * r₀ ^ (-α)) + γ / (ξ * r₀ ^ (-α)) * interfReal ξ α N ω) *
          (ξ * r₀ ^ (-α)) < h₀_sq ω * (ξ * r₀ ^ (-α)) :=
        mul_lt_mul_of_pos_right hlt hsig
      have heq : (γ * N₀ / (ξ * r₀ ^ (-α)) + γ / (ξ * r₀ ^ (-α)) * interfReal ξ α N ω) *
          (ξ * r₀ ^ (-α)) = γ * (N₀ + interfReal ξ α N ω) := by
        field_simp [hsig.ne']
      linarith
  have hY_ind : IndepFun h₀_sq Y P := by
    let φ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ := fun ν ↦
      c₀ + s * (ennrealShotNoise id (interfKernel ξ α) ν ()).toReal
    have hφ : Measurable φ :=
      measurable_const.add (measurable_const.mul
        ((measurable_ennrealShotNoise measurable_id (measurable_interfKernel ξ α)).ennreal_toReal))
    have hY_eq : Y = φ ∘ N := by
      ext ω
      simp only [Y, φ, Function.comp_apply, interfReal_def, interfENNReal_def,
        ennrealShotNoise_def, id_eq]
    rw [hY_eq]
    exact hindep.comp measurable_id hφ
  have hpair_meas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hmap_pair : P.map (fun ω ↦ (h₀_sq ω, Y ω)) = (expMeasure 1).prod (P.map Y) := by
    rw [hY_ind.map_prod_eq_prod_map_map hh₀_law.aemeasurable hY_meas.aemeasurable,
      hh₀_law.map_eq]
  have hexp_Ioi (y : ℝ) (hy : 0 ≤ y) :
      expMeasure 1 (Set.Ioi y) = (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) := by
    have hcompl : Set.Ioi y = (Set.Iic y)ᶜ := Set.compl_Iic.symm
    have hcdf : cdf (expMeasure 1) y = ((expMeasure 1) (Set.Iic y)).toReal := by
      rw [cdf_eq_real, measureReal_def]
    have hle1 : ENNReal.ofReal (Real.exp (-(1 * y))) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic,
      ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Set.Iic y)), ← hcdf,
      cdf_expMeasure_eq zero_lt_one y]
    simp only [hy, ↓reduceIte]
    rw [ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hle1, one_mul, expNeg_ofReal_of_nonneg hy]
  have hprob_enn :
      P {ω | Y ω < h₀_sq ω} =
        ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (Y ω)) : ℝ≥0∞) ∂P := by
    have hpre :
        (fun ω ↦ (h₀_sq ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.2 < p.1} = {ω | Y ω < h₀_sq ω} := rfl
    rw [← hpre,
      ← Measure.map_apply_of_aemeasurable
        (hh₀_law.aemeasurable.prodMk hY_meas.aemeasurable) hpair_meas,
      hmap_pair, Measure.prod_apply_symm hpair_meas]
    have hsec_eq :
        (fun y : ℝ ↦ expMeasure 1 ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.2 < p.1})) =
          fun y : ℝ ↦ expMeasure 1 (Set.Ioi y) := rfl
    have hsec_meas : Measurable fun y : ℝ ↦ expMeasure 1 (Set.Ioi y) :=
      Antitone.measurable fun _ _ hab ↦ measure_mono (Set.Ioi_subset_Ioi hab)
    rw [hsec_eq, lintegral_map hsec_meas hY_meas]
    exact lintegral_congr fun ω ↦ hexp_Ioi (Y ω) (hY_nonneg ω)
  have hae_fin : ∀ᵐ ω ∂P, interfENNReal ξ α N ω < ⊤ :=
    ae_interfENNReal_lt_top hξ hα hlam hN
  have hsplit_ae :
      (fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal (Y ω)) : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal c₀) : ℝ≥0∞) *
          (ENNReal.expNeg (ENNReal.ofReal s * interfENNReal ξ α N ω) : ℝ≥0∞) := by
    filter_upwards [hae_fin] with ω hω
    dsimp only [Y]
    rw [ENNReal.ofReal_add hc₀.le (mul_nonneg hs.le (interfReal_nonneg ξ α N ω)),
      ENNReal.expNeg_add, ENNReal.coe_mul, interfReal_def,
      ENNReal.ofReal_mul hs.le, ENNReal.ofReal_toReal hω.ne]
  have hlaplace :
      (∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal s * interfENNReal ξ α N ω) : ℝ≥0∞) ∂P) =
        ENNReal.ofReal (Real.exp (-(2 * Real.pi * lamEff *
          ∫ r in Set.Ioi (0 : ℝ), ((s * ξ * r ^ (-α)) / (1 + s * ξ * r ^ (-α))) * r))) := by
    dsimp only [interfENNReal]
    rw [hN.lintegral_expNeg_ennrealShotNoise (measurable_interfKernel ξ α) (ENNReal.ofReal s),
      lintegral_prod_one_sub_expNeg hξ hα hlam hs.le,
      expNeg_ofReal_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hlam)
        (setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦ by
          have hnum : 0 ≤ s * ξ * r ^ (-α) :=
            mul_nonneg (mul_nonneg hs.le hξ.le) (Real.rpow_nonneg hr.le _)
          exact mul_nonneg (div_nonneg hnum (by linarith)) hr.le))]
  have hintegrand_eq :
      (∫ r in Set.Ioi (0 : ℝ), ((s * ξ * r ^ (-α)) / (1 + s * ξ * r ^ (-α))) * r) =
        ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    dsimp only [s]
    have hden1 : r₀ ^ (-α) + γ * r ^ (-α) ≠ 0 := by
      have : 0 ≤ γ * r ^ (-α) := mul_nonneg hγ.le (Real.rpow_nonneg hr0.le _)
      linarith
    have hden2 : 1 + γ / (ξ * r₀ ^ (-α)) * ξ * r ^ (-α) ≠ 0 := by
      have h1 : γ / (ξ * r₀ ^ (-α)) * ξ * r ^ (-α) = (γ * r ^ (-α)) / r₀ ^ (-α) := by
        field_simp [hξ.ne', hr₀_pow.ne']
      rw [h1]
      have : 0 ≤ (γ * r ^ (-α)) / r₀ ^ (-α) :=
        div_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg hr0.le _)) hr₀_pow.le
      linarith
    field_simp [hξ.ne', hr₀_pow.ne', hden1, hden2]
  have hm_exp : Measurable fun a : Ω ↦
      (ENNReal.expNeg (ENNReal.ofReal s * interfENNReal ξ α N a) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp
        (measurable_const.mul (measurable_interfENNReal ξ α hN.measurable)))
  rw [hevent, measureReal_def, hprob_enn, lintegral_congr_ae hsplit_ae,
    lintegral_const_mul _ hm_exp, hlaplace, hintegrand_eq, expNeg_ofReal_of_nonneg hc₀.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, condSlotSuccessProb_def]

private lemma radial_integral_pos {r₀ α γ : ℝ} (hr₀ : 0 < r₀) (hα : 2 < α) (hγ : 0 < γ) :
    0 < ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r := by
  have hr₀_pow : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀ (-α)
  have hint_rad :
      IntegrableOn
        (fun r : ℝ ↦ r ^ (2 - 1) • (((γ / r₀ ^ (-α)) * r ^ (-α)) /
          (1 + (γ / r₀ ^ (-α)) * r ^ (-α))))
        (Set.Ioi 0) :=
    integrableOn_radial_rational (div_nonneg hγ.le hr₀_pow.le) hα
  have hint :
      IntegrableOn (fun r : ℝ ↦ ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r) (Set.Ioi 0) := by
    refine hint_rad.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    simp only [Nat.reduceSub, pow_one, smul_eq_mul]
    have hden1 : r₀ ^ (-α) + γ * r ^ (-α) ≠ 0 := by
      have : 0 ≤ γ * r ^ (-α) := mul_nonneg hγ.le (Real.rpow_nonneg hr0.le _)
      linarith
    have hden2 : 1 + γ / r₀ ^ (-α) * r ^ (-α) ≠ 0 := by
      have : 0 ≤ γ / r₀ ^ (-α) * r ^ (-α) :=
        mul_nonneg (div_nonneg hγ.le hr₀_pow.le) (Real.rpow_nonneg hr0.le _)
      linarith
    field_simp [hr₀_pow.ne', hden1, hden2]
  let c : ℝ := (γ * (2 : ℝ) ^ (-α)) / (r₀ ^ (-α) + γ)
  have hc : 0 < c := div_pos (mul_pos hγ (Real.rpow_pos_of_pos two_pos (-α))) (by linarith)
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun r hr ↦ zero_lt_one.trans_le hr.1
  have hmono := setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      have hnum : 0 ≤ γ * r ^ (-α) := mul_nonneg hγ.le (Real.rpow_nonneg hr.le _)
      exact mul_nonneg (div_nonneg hnum (by linarith)) hr.le)
    (Eventually.of_forall hsub)
  have hint_Icc :
      IntegrableOn (fun r : ℝ ↦ ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r)
        (Set.Icc 1 2) :=
    hint.mono_set hsub
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc 1 2) :=
    integrableOn_const (hs := by simp [Real.volume_Icc])
  have hlower :
      (∫ _ : ℝ in Set.Icc 1 2, c) ≤
        ∫ r in Set.Icc 1 2, ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r := by
    refine setIntegral_mono_on hconst_int hint_Icc measurableSet_Icc fun r hr ↦ ?_
    have hr1 : 1 ≤ r := hr.1
    have hr2 : r ≤ 2 := hr.2
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hpow_ge : (2 : ℝ) ^ (-α) ≤ r ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hr_pos hr2 (by linarith)
    have hpow_le : r ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
    have hnum_le : γ * (2 : ℝ) ^ (-α) ≤ γ * r ^ (-α) := mul_le_mul_of_nonneg_left hpow_ge hγ.le
    have hden_le : r₀ ^ (-α) + γ * r ^ (-α) ≤ r₀ ^ (-α) + γ := by nlinarith
    have hden_pos : 0 < r₀ ^ (-α) + γ * r ^ (-α) := by
      have : 0 ≤ γ * r ^ (-α) := mul_nonneg hγ.le (Real.rpow_nonneg hr_pos.le _)
      linarith
    have hdiv_le : c ≤ (γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α)) :=
      div_le_div₀ (mul_nonneg hγ.le (Real.rpow_nonneg hr_pos.le _)) hnum_le hden_pos hden_le
    calc
      c = c * 1 := (mul_one c).symm
      _ ≤ ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r :=
        mul_le_mul hdiv_le hr1 zero_le_one
          (div_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg hr_pos.le _)) hden_pos.le)
  have hconst_val : (∫ _ : ℝ in Set.Icc (1 : ℝ) 2, c) = c := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc]
    norm_num
  linarith

/-- For positive physical parameters (`ξ, N₀, r₀, γ > 0`, `α > 2`), `0 < ϱ_k`. -/
theorem condSlotSuccessProb_pos (ξ N₀ r₀ α γ lamEff : ℝ) :
    0 < condSlotSuccessProb ξ N₀ r₀ α γ lamEff := by
  rw [condSlotSuccessProb_def]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- For `ξ, r₀ > 0`, `N₀, γ, lamEff ≥ 0`, `condSlotSuccessProb ≤ 1`. -/
theorem condSlotSuccessProb_le_one {ξ N₀ r₀ α γ lamEff : ℝ} (hξ : 0 < ξ) (hN₀ : 0 ≤ N₀)
    (hr₀ : 0 < r₀) (hγ : 0 ≤ γ) (hlam : 0 ≤ lamEff) :
    condSlotSuccessProb ξ N₀ r₀ α γ lamEff ≤ 1 := by
  have hr₀_pow : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀ (-α)
  have h1 : Real.exp (-(γ * N₀ / (ξ * r₀ ^ (-α)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (mul_nonneg hγ hN₀) (mul_pos hξ hr₀_pow).le))
  have hint_nonneg :
      0 ≤ ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r := by
    refine setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnum : 0 ≤ γ * r ^ (-α) := mul_nonneg hγ (Real.rpow_nonneg hr.le _)
    exact mul_nonneg (div_nonneg hnum (by linarith)) hr.le
  have h2 : Real.exp (-(2 * Real.pi * lamEff *
      ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hlam) hint_nonneg))
  rw [condSlotSuccessProb_def]
  nlinarith [Real.exp_pos (-(γ * N₀ / (ξ * r₀ ^ (-α)))),
    Real.exp_pos (-(2 * Real.pi * lamEff *
      ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r))]

/-- Under positive noise `N₀ > 0` and positive SINR threshold `γ > 0`, `condSlotSuccessProb < 1`. -/
theorem condSlotSuccessProb_lt_one {ξ N₀ r₀ α γ lamEff : ℝ} (hξ : 0 < ξ) (hN₀ : 0 < N₀)
    (hr₀ : 0 < r₀) (hγ : 0 < γ) (hlam : 0 ≤ lamEff) :
    condSlotSuccessProb ξ N₀ r₀ α γ lamEff < 1 := by
  have hr₀_pow : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀ (-α)
  have h1 : Real.exp (-(γ * N₀ / (ξ * r₀ ^ (-α)))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos hγ hN₀) (mul_pos hξ hr₀_pow)))
  have hint_nonneg :
      0 ≤ ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r := by
    refine setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnum : 0 ≤ γ * r ^ (-α) := mul_nonneg hγ.le (Real.rpow_nonneg hr.le _)
    exact mul_nonneg (div_nonneg hnum (by linarith)) hr.le
  have h2 : Real.exp (-(2 * Real.pi * lamEff *
      ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hlam) hint_nonneg))
  rw [condSlotSuccessProb_def]
  have hexp2 : 0 < Real.exp (-(2 * Real.pi * lamEff *
      ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r)) := Real.exp_pos _
  nlinarith

/-- Increasing the effective interferer density `λ_eff` strictly decreases `ϱ_k`. -/
theorem condSlotSuccessProb_strictAnti_lamEff {ξ N₀ r₀ α γ lam₁ lam₂ : ℝ}
    (hr₀ : 0 < r₀) (hα : 2 < α) (hγ : 0 < γ) (hlam : lam₁ < lam₂) :
    condSlotSuccessProb ξ N₀ r₀ α γ lam₂ < condSlotSuccessProb ξ N₀ r₀ α γ lam₁ := by
  have hint := radial_integral_pos hr₀ hα hγ
  rw [condSlotSuccessProb_def, condSlotSuccessProb_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (Real.exp_pos _)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlam hpi) hint
  linarith

/-- **Canonical coupled probability-space realization.** For any valid physical and protocol
parameters (`ξ, N₀, r₀, γ > 0`, `α > 2`, `λ ≥ 0`, `P_{O_{k-1}}, δ_B, δ_S, δ_C ∈ [0, 1]`), there
exists a probability space `(Ω, P)` supporting a 4-way marked PPP `M`, typical link fading `h₀_sq`,
and Rayleigh-faded active interferer PPP `N` whose ground projection equals
`activeInterfererProcess M` pathwise and whose SINR acknowledgment probability equals
`condSlotSuccessProb`. -/
theorem exists_coupled_sinr_ppp_model {ξ N₀ r₀ α γ lam pO δB δS δC : ℝ}
    (hξ : 0 < ξ) (hN₀ : 0 < N₀) (hr₀ : 0 < r₀) (hα : 2 < α) (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hp0 : 0 ≤ pO) (hp1 : pO ≤ 1) (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1)
    (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1) (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4))
      (h₀_sq : Ω → ℝ) (N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      IsPoissonRandomMeasure P M
        ((ENNReal.ofReal lam • volume).prod
          (modeMarkMeasure ((1 - pO) * δB) ((1 - pO) * (1 - δB) * δS) (pO * δC))) ∧
      HasLaw h₀_sq (expMeasure 1) P ∧
      IsPoissonRandomMeasure P N
        ((ENNReal.ofReal (lambdaEff pO δB δS δC lam) • volume).prod (expMeasure 1)) ∧
      IndepFun h₀_sq N P ∧
      (∀ ω, (N ω).map Prod.fst = activeInterfererProcess M ω) ∧
      P.real {ω | ackIndicator true
        (sinr true ξ (h₀_sq ω) r₀ α N₀ (interfReal ξ α N ω)) γ = true} =
        condSlotSuccessProb ξ N₀ r₀ α γ (lambdaEff pO δB δS δC lam) := by
  let pB := (1 - pO) * δB
  let pS := (1 - pO) * (1 - δB) * δS
  let pC := pO * δC
  have hpB : 0 ≤ pB := mul_nonneg (sub_nonneg.mpr hp1) hB0
  have hpS : 0 ≤ pS := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hB1)) hS0
  have hpC : 0 ≤ pC := mul_nonneg hp0 hC0
  have hp_sum : pB + pS + pC = effectiveAccessProb pO δB δS δC := by
    simp only [pB, pS, pC, effectiveAccessProb_def]; ring
  have hsum_le : pB + pS + pC ≤ 1 :=
    hp_sum.le.trans (effectiveAccessProb_le_one hp0 hp1 hB1 hS1 hC1)
  have : IsProbabilityMeasure (modeMarkMeasure pB pS pC) :=
    isProbabilityMeasure_modeMarkMeasure hpB hpS hpC hsum_le
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsFiniteMeasureOnCompacts (ENNReal.ofReal lam •
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasureOnCompacts (ENNReal.ofReal (lambdaEff pO δB δS δC lam) •
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  let Λ_mark : Measure (EuclideanSpace ℝ (Fin 2) × Fin 4) :=
    (ENNReal.ofReal lam • volume).prod (modeMarkMeasure pB pS pC)
  have : SigmaFinite Λ_mark := by dsimp only [Λ_mark]; infer_instance
  let Λ_ext : Measure ((EuclideanSpace ℝ (Fin 2) × Fin 4) × ℝ) :=
    Λ_mark.prod (expMeasure 1)
  have : SigmaFinite Λ_ext := by dsimp only [Λ_ext]; infer_instance
  let Ω := ℝ × Measure ((EuclideanSpace ℝ (Fin 2) × Fin 4) × ℝ)
  let P : Measure Ω := (expMeasure 1).prod Λ_ext.poissonLaw
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let M_ext : Ω → Measure ((EuclideanSpace ℝ (Fin 2) × Fin 4) × ℝ) := fun ω ↦ ω.2
  let M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4) := fun ω ↦ (M_ext ω).map Prod.fst
  let A : Set ((EuclideanSpace ℝ (Fin 2) × Fin 4) × ℝ) := {q | q.1.2 ≠ 3}
  let f : (EuclideanSpace ℝ (Fin 2) × Fin 4) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun q ↦ (q.1.1, q.2)
  let N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := fun ω ↦ ((M_ext ω).restrict A).map f
  have hA_meas : MeasurableSet A :=
    (measurable_snd.comp measurable_fst) (measurableSet_singleton 3).compl
  have hf_meas : Measurable f := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hM_ext : IsPoissonRandomMeasure P M_ext Λ_ext :=
    (isPoissonRandomMeasure_poissonLaw Λ_ext).of_identDistrib measurable_snd
      { aemeasurable_fst := measurable_id.aemeasurable
        aemeasurable_snd := measurable_snd.aemeasurable
        map_eq := by
          dsimp only [M_ext, P]
          rw [Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul] }
  have hM : IsPoissonRandomMeasure P M Λ_mark := by
    have hmap := hM_ext.map measurable_fst
    have hint : Λ_ext.map Prod.fst = Λ_mark := by
      dsimp only [Λ_ext]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rwa [hint] at hmap
  have hN :
      IsPoissonRandomMeasure P N
        ((ENNReal.ofReal (lambdaEff pO δB δS δC lam) • volume).prod (expMeasure 1)) := by
    have hmap := (hM_ext.restrict hA_meas).map hf_meas
    have hint :
        (Λ_ext.restrict A).map f =
          (ENNReal.ofReal (lambdaEff pO δB δS δC lam) • volume).prod (expMeasure 1) := by
      refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
      rw [Measure.map_apply hf_meas (hU.prod hV), Measure.restrict_apply (hf_meas (hU.prod hV))]
      have hpre : f ⁻¹' (U ×ˢ V) ∩ A = (U ×ˢ {m : Fin 4 | m ≠ 3}) ×ˢ V := by
        ext ⟨⟨x, m⟩, g⟩
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq, f, A]
        tauto
      have hm_ne : MeasurableSet ({m : Fin 4 | m ≠ 3}) := (measurableSet_singleton 3).compl
      have hmark_ne :
          modeMarkMeasure pB pS pC {m : Fin 4 | m ≠ 3} =
            ENNReal.ofReal (effectiveAccessProb pO δB δS δC) := by
        have hset : ({m : Fin 4 | m ≠ 3}) = ({0, 1, 2} : Set (Fin 4)) := by
          ext m; fin_cases m <;> simp
        have h0 : Disjoint ({0} : Set (Fin 4)) {1, 2} := by
          rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
        have h1 : Disjoint ({1} : Set (Fin 4)) {2} := by simp
        rw [hset, Set.insert_eq, measure_union h0 .of_discrete, Set.insert_eq,
          measure_union h1 .of_discrete, modeMarkMeasure_singleton_zero,
          modeMarkMeasure_singleton_one, modeMarkMeasure_singleton_two,
          ← ENNReal.ofReal_add hpS hpC, ← ENNReal.ofReal_add hpB (add_nonneg hpS hpC),
          ← add_assoc, hp_sum]
      rw [hpre]
      dsimp only [Λ_ext, Λ_mark]
      rw [Measure.prod_prod, Measure.prod_prod, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        hmark_ne, mul_right_comm (ENNReal.ofReal lam) ((volume : Measure _) U),
        ← ENNReal.ofReal_mul hlam, mul_comm lam,
        ← lambdaEff_eq_effectiveAccessProb_mul]
    rwa [hint] at hmap
  have hindep : IndepFun Prod.fst N P := by
    have hφ : Measurable fun μ : Measure ((EuclideanSpace ℝ (Fin 2) × Fin 4) × ℝ) ↦
        (μ.restrict A).map f := by
      refine Measure.measurable_measure.mpr fun s hs ↦ ?_
      have heq : (fun μ : Measure ((EuclideanSpace ℝ (Fin 2) × Fin 4) × ℝ) ↦
          ((μ.restrict A).map f) s) = fun μ ↦ μ (f ⁻¹' s ∩ A) := by
        ext μ; rw [Measure.map_apply hf_meas hs, Measure.restrict_apply (hf_meas hs)]
      rw [heq]
      exact Measure.measurable_coe ((hf_meas hs).inter hA_meas)
    exact (indepFun_prod measurable_id measurable_id).comp measurable_id hφ
  have hcouple : ∀ ω : Ω, (N ω).map Prod.fst = activeInterfererProcess M ω := by
    intro ω
    have hcomp : Prod.fst ∘ f = (Prod.fst ∘ Prod.fst :
        (EuclideanSpace ℝ (Fin 2) × Fin 4) × ℝ → EuclideanSpace ℝ (Fin 2)) := rfl
    have hpreA : A = Prod.fst ⁻¹' {q : EuclideanSpace ℝ (Fin 2) × Fin 4 | q.2 ≠ 3} := rfl
    have hq_meas : MeasurableSet {q : EuclideanSpace ℝ (Fin 2) × Fin 4 | q.2 ≠ 3} :=
      measurable_snd (measurableSet_singleton 3).compl
    dsimp only [N, M]
    rw [Measure.map_map measurable_fst hf_meas, hcomp,
      ← Measure.map_map measurable_fst measurable_fst, hpreA,
      ← Measure.restrict_map measurable_fst hq_meas, activeInterfererProcess_eq_restrict_ne_three]
  refine ⟨Ω, inferInstance, P, inferInstance, M, Prod.fst, N, hM,
    measurePreserving_fst.hasLaw, hN, hindep, hcouple,
    prob_ackIndicator_sinr_eq_condSlotSuccessProb hξ hN₀ hr₀ hα hγ
      (lambdaEff_nonneg hp0 hp1 hB0 hB1 hS0 hC0 hlam) measurePreserving_fst.hasLaw hN hindep⟩

end ConditionalSlotSuccess

end Papers.arxiv_2605_28399
