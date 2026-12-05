module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.ReverseDuality
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Stationary Processes, Canonical Finite-State CTMCs, and Explicit Generators

Strict-sense stationary processes and mean-square continuity on `ℝ`, the canonical stationary
continuous-time finite-state Markov chain constructed on `ℚ → S` via
`MeasureTheory.projectiveLimitExtension` and Borel–Cantelli right-dyadic limits, the cyclic
counterexample
generator (`cyclicGenerator`), the 128-state positive-covariance generator
(`positiveCovGenerator`), and the spectral covariance representation for irreducible reversible
continuous-time Markov chains.

## Main declarations

* `Papers.«arxiv-2609.25084».IsStationaryProcess`,
  `Papers.«arxiv-2609.25084».IsMeanSquareContinuous`.
* `Papers.«arxiv-2609.25084».ctmcPathMeasure`, `Papers.«arxiv-2609.25084».ctmcProcess`.
* `Papers.«arxiv-2609.25084».cyclicGenerator`, `Papers.«arxiv-2609.25084».cyclicObservable`.
* `Papers.«arxiv-2609.25084».positiveCovGenerator`,
  `Papers.«arxiv-2609.25084».positiveCovObservable`.

## Source correspondence

`main.tex` (`arXiv:2609.25084v1`):
* Section `\label{sec:cycle}` (`\eqref{eq:generator}`, `\label{lem:cycle}`): `cyclicGenerator`,
  `cyclicObservable`, and cyclic covariance/irreducibility lemmas.
* Section `\label{sec:positive}` (`\eqref{eq:positivegenerator}`, `\eqref{eq:positiveF}`,
  `\label{lem:positivecov}`): `positiveCovGenerator`, `positiveCovObservable`, and positive
  autocovariance lemmas.
* Section `\label{sec:variance}` (`\eqref{eq:revcov}`):
  `exists_spectral_covariance_of_isReversibleMeasure`.

## Formalization notes

None.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2609_25084

/-! ### 1. Strict-sense stationary processes and mean-square continuity -/

section StationaryAndMeanSquare

public section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued stochastic process `F : ℝ → Ω → ℝ` is strict-sense stationary under `P` if it
is jointly measurable (`ℝ × Ω → ℝ`) and every time-shift `t ↦ F (t + h)` has the same law on
`ℝ → ℝ` as `t ↦ F t`. -/
@[expose] def IsStationaryProcess (P : Measure Ω) (F : ℝ → Ω → ℝ) : Prop :=
  Measurable (Function.uncurry F) ∧
    ∀ h : ℝ, IdentDistrib (fun ω t ↦ F (t + h) ω) (fun ω t ↦ F t ω) P P

/-- Definitional expansion of `IsStationaryProcess`. -/
theorem isStationaryProcess_def (P : Measure Ω) (F : ℝ → Ω → ℝ) :
    IsStationaryProcess P F = (Measurable (Function.uncurry F) ∧
      ∀ h : ℝ, IdentDistrib (fun ω t ↦ F (t + h) ω) (fun ω t ↦ F t ω) P P) := rfl

/-- Characterization of `IsStationaryProcess`. -/
@[simp, grind =]
theorem isStationaryProcess_iff {P : Measure Ω} {F : ℝ → Ω → ℝ} :
    IsStationaryProcess P F ↔ Measurable (Function.uncurry F) ∧
      ∀ h : ℝ, IdentDistrib (fun ω t ↦ F (t + h) ω) (fun ω t ↦ F t ω) P P := Iff.rfl

/-- Joint measurability of a stationary process. -/
theorem IsStationaryProcess.measurable {P : Measure Ω} {F : ℝ → Ω → ℝ}
    (hF : IsStationaryProcess P F) : Measurable (Function.uncurry F) := hF.1

/-- Time-slice measurability `ω ↦ F t ω` of a stationary process. -/
theorem IsStationaryProcess.measurable_eval {P : Measure Ω} {F : ℝ → Ω → ℝ}
    (hF : IsStationaryProcess P F) (t : ℝ) : Measurable (F t) :=
  hF.1.comp (measurable_const.prodMk measurable_id)

/-- Time-shifted laws coincide for a stationary process. -/
theorem IsStationaryProcess.identDistrib_shift {P : Measure Ω} {F : ℝ → Ω → ℝ}
    (hF : IsStationaryProcess P F) (h : ℝ) :
    IdentDistrib (fun ω t ↦ F (t + h) ω) (fun ω t ↦ F t ω) P P := hF.2 h

/-- Marginal distributions of a stationary process agree at any two times `t` and `s`. -/
theorem IsStationaryProcess.identDistrib_apply {P : Measure Ω} {F : ℝ → Ω → ℝ}
    (hF : IsStationaryProcess P F) (t s : ℝ) : IdentDistrib (F t) (F s) P P := by
  have h1 : IdentDistrib (F t) (F 0) P P := by
    simpa only [Function.comp_def, zero_add] using (hF.2 t).comp (measurable_pi_apply 0)
  have h2 : IdentDistrib (F s) (F 0) P P := by
    simpa only [Function.comp_def, zero_add] using (hF.2 s).comp (measurable_pi_apply 0)
  exact h1.trans h2.symm

/-- Constant mean of a strict-sense stationary process: `∫ ω, F t ω ∂P = ∫ ω, F 0 ω ∂P`. -/
theorem IsStationaryProcess.integral_eq {P : Measure Ω} {F : ℝ → Ω → ℝ}
    (hF : IsStationaryProcess P F) (t : ℝ) : ∫ ω, F t ω ∂P = ∫ ω, F 0 ω ∂P :=
  (hF.identDistrib_apply t 0).integral_eq

/-- Shift invariance of two-time product expectations for a stationary process. -/
theorem IsStationaryProcess.integral_mul_eq {P : Measure Ω} {F : ℝ → Ω → ℝ}
    (hF : IsStationaryProcess P F) (s t : ℝ) :
    ∫ ω, F s ω * F t ω ∂P = ∫ ω, F 0 ω * F (t - s) ω ∂P := by
  have hm : Measurable (fun g : ℝ → ℝ ↦ g 0 * g (t - s)) :=
    (measurable_pi_apply 0).mul (measurable_pi_apply (t - s))
  simpa only [Function.comp_def, zero_add, sub_add_cancel] using ((hF.2 s).comp hm).integral_eq

/-- Shift invariance of two-time covariance for a stationary process. -/
theorem IsStationaryProcess.covariance_eq {P : Measure Ω} {F : ℝ → Ω → ℝ}
    (hF : IsStationaryProcess P F) (s t : ℝ) :
    cov[F s, F t; P] = cov[F 0, F (t - s); P] := by
  have hm : Measurable (fun g : ℝ → ℝ ↦ (g 0 - P[F 0]) * (g (t - s) - P[F 0])) :=
    ((measurable_pi_apply 0).sub measurable_const).mul
      ((measurable_pi_apply (t - s)).sub measurable_const)
  have hid := ((hF.2 s).comp hm).integral_eq
  simp only [Function.comp_def, zero_add, sub_add_cancel] at hid
  rw [ProbabilityTheory.covariance, ProbabilityTheory.covariance, hF.integral_eq s,
    hF.integral_eq t, hF.integral_eq (t - s)]
  exact hid

/-- Symmetry of the autocovariance function of a strict-sense stationary process. -/
theorem IsStationaryProcess.covariance_neg {P : Measure Ω} {F : ℝ → Ω → ℝ}
    (hF : IsStationaryProcess P F) (t : ℝ) :
    cov[F 0, F (-t); P] = cov[F 0, F t; P] := by
  have h1 := hF.covariance_eq t 0
  rw [zero_sub] at h1
  rw [← h1, ProbabilityTheory.covariance_comm]

/-- A process `F : ℝ → Ω → ℝ` is mean-square continuous under `P` if
`∫ ω, (F t ω - F t₀ ω) ^ 2 ∂P → 0` as `t → t₀` for every `t₀ : ℝ`. -/
@[expose] def IsMeanSquareContinuous (P : Measure Ω) (F : ℝ → Ω → ℝ) : Prop :=
  ∀ t₀ : ℝ, Tendsto (fun t : ℝ ↦ ∫ ω, (F t ω - F t₀ ω) ^ 2 ∂P) (𝓝 t₀) (𝓝 0)

/-- Definitional expansion of `IsMeanSquareContinuous`. -/
theorem isMeanSquareContinuous_def (P : Measure Ω) (F : ℝ → Ω → ℝ) :
    IsMeanSquareContinuous P F =
      ∀ t₀ : ℝ, Tendsto (fun t : ℝ ↦ ∫ ω, (F t ω - F t₀ ω) ^ 2 ∂P) (𝓝 t₀) (𝓝 0) := rfl

/-- Characterization of `IsMeanSquareContinuous`. -/
@[simp, grind =]
theorem isMeanSquareContinuous_iff {P : Measure Ω} {F : ℝ → Ω → ℝ} :
    IsMeanSquareContinuous P F ↔
      ∀ t₀ : ℝ, Tendsto (fun t : ℝ ↦ ∫ ω, (F t ω - F t₀ ω) ^ 2 ∂P) (𝓝 t₀) (𝓝 0) := Iff.rfl

/-- Continuity of the autocovariance `t ↦ cov[F 0, F t; P]` for a square-integrable, stationary,
mean-square-continuous process. -/
theorem IsStationaryProcess.continuous_covariance_of_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℝ → Ω → ℝ} (hF : IsStationaryProcess P F) (hC : IsMeanSquareContinuous P F)
    (hL2 : MemLp (F 0) 2 P) : Continuous (fun t : ℝ ↦ cov[F 0, F t; P]) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hL2_all (t : ℝ) : MemLp (F t) 2 P := (hF.identDistrib_apply 0 t).memLp_snd hL2
  have hC0 : MemLp (fun ω ↦ F 0 ω - P[F 0]) 2 P := hL2.sub (memLp_const _)
  set V0 : ℝ := ∫ ω, (F 0 ω - P[F 0]) ^ 2 ∂P
  have hV0_nn : 0 ≤ V0 := integral_nonneg fun _ ↦ sq_nonneg _
  set r : ℝ := ε / (V0 + 1)
  have hr_pos : 0 < r := div_pos hε (by linarith)
  filter_upwards [(Metric.tendsto_nhds.mp (hC t₀)) (ε * r) (mul_pos hε hr_pos)] with t ht
  have hsub : cov[F 0, F t; P] - cov[F 0, F t₀; P] =
      cov[F 0, fun ω ↦ F t ω - F t₀ ω; P] := by
    simpa [Pi.sub_def] using
      (ProbabilityTheory.covariance_sub_right hL2 (hL2_all t) (hL2_all t₀)).symm
  have hmean : P[fun ω ↦ F t ω - F t₀ ω] = 0 := by
    rw [integral_sub ((hL2_all t).integrable (by simp)) ((hL2_all t₀).integrable (by simp)),
      hF.integral_eq t, hF.integral_eq t₀, sub_self]
  have hdt := (hL2_all t).sub (hL2_all t₀)
  have hint_prod := hC0.integrable_mul hdt
  have hint_sq0 : Integrable (fun ω ↦ (F 0 ω - P[F 0]) ^ 2) P := by
    convert hC0.integrable_mul hC0 using 1; ext ω; simp [sq]
  have hint_sqd : Integrable (fun ω ↦ (F t ω - F t₀ ω) ^ 2) P := by
    convert hdt.integrable_mul hdt using 1; ext ω; simp [sq]
  have hpt (ω : Ω) : |(F 0 ω - P[F 0]) * (F t ω - F t₀ ω)| ≤
      (r / 2) * (F 0 ω - P[F 0]) ^ 2 + (1 / (2 * r)) * (F t ω - F t₀ ω) ^ 2 := by
    have hmul : 2 * r * |(F 0 ω - P[F 0]) * (F t ω - F t₀ ω)| ≤
        r ^ 2 * (F 0 ω - P[F 0]) ^ 2 + (F t ω - F t₀ ω) ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (r * |F 0 ω - P[F 0]| - |F t ω - F t₀ ω|),
        sq_abs (F 0 ω - P[F 0]), sq_abs (F t ω - F t₀ ω)]
    calc |(F 0 ω - P[F 0]) * (F t ω - F t₀ ω)|
        ≤ (r ^ 2 * (F 0 ω - P[F 0]) ^ 2 + (F t ω - F t₀ ω) ^ 2) / (2 * r) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ = (r / 2) * (F 0 ω - P[F 0]) ^ 2 + (1 / (2 * r)) * (F t ω - F t₀ ω) ^ 2 := by
          field_simp [hr_pos.ne']
  have hbound : |cov[F 0, F t; P] - cov[F 0, F t₀; P]| ≤
      (r / 2) * V0 + (1 / (2 * r)) * ∫ ω, (F t ω - F t₀ ω) ^ 2 ∂P := by
    rw [hsub, ProbabilityTheory.covariance, hmean]
    simp only [sub_zero]
    have hnorm := norm_integral_le_integral_norm (μ := P)
      (fun ω ↦ (F 0 ω - P[F 0]) * (F t ω - F t₀ ω))
    simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    refine (integral_mono hint_prod.abs ((hint_sq0.const_mul _).add (hint_sqd.const_mul _))
      hpt).trans_eq ?_
    change ∫ ω, (r / 2 * (F 0 ω - P[F 0]) ^ 2 + 1 / (2 * r) * (F t ω - F t₀ ω) ^ 2) ∂P = _
    rw [integral_add (hint_sq0.const_mul _) (hint_sqd.const_mul _),
      integral_const_mul, integral_const_mul]
  have ht_lt : ∫ ω, (F t ω - F t₀ ω) ^ 2 ∂P < ε * r := by
    have hnn : 0 ≤ ∫ ω, (F t ω - F t₀ ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg hnn] using ht
  have h1 : (r / 2) * V0 < ε / 2 := by
    have hmul : (r / 2) * V0 = (ε / 2) * (V0 / (V0 + 1)) := by dsimp only [r]; ring
    rw [hmul]
    exact (mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith))
      (half_pos hε)).trans_eq (mul_one _)
  have h2 : (1 / (2 * r)) * ∫ ω, (F t ω - F t₀ ω) ^ 2 ∂P < ε / 2 :=
    (mul_lt_mul_of_pos_left ht_lt (by positivity)).trans_eq (by field_simp [hr_pos.ne'])
  rw [Real.dist_eq]; linarith

/-- Continuity of `t ↦ cov[F 0, F t; P]` for a bounded, stationary, mean-square-continuous
process. -/
theorem IsStationaryProcess.continuous_covariance_of_bounded {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → Ω → ℝ} (hF : IsStationaryProcess P F)
    (hC : IsMeanSquareContinuous P F) {M : ℝ} (hM : ∀ t ω, |F t ω| ≤ M) :
    Continuous (fun t : ℝ ↦ cov[F 0, F t; P]) :=
  hF.continuous_covariance_of_memLp hC
    (MemLp.of_bound (hF.measurable_eval 0).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM 0 ω))

end

end StationaryAndMeanSquare

/-! ### 2. Canonical stationary continuous-time finite-state Markov chain -/

section CanonicalCTMC

section ListMarginals

variable {S : Type*} [Fintype S]

/-- Product of transition probabilities `∏ exp((q_{i+1} - q_i) • Q)_{y(q_i), y(q_{i+1})}` along a
list of rational times `l`. -/
@[expose] public noncomputable def ctmcTransProd [DecidableEq S] (Q : Matrix S S ℝ) :
    List ℚ → (ℚ → S) → ℝ
  | [], _ => 1
  | [_], _ => 1
  | q₀ :: q₁ :: qs, y =>
      NormedSpace.exp (((q₁ - q₀ : ℚ) : ℝ) • Q) (y q₀) (y q₁) *
        ctmcTransProd Q (q₁ :: qs) y

/-- Joint finite-dimensional weight `π(y(q_0)) * ctmcTransProd Q (q_0 :: qs) y` along a list of
rational times. -/
@[expose] public noncomputable def ctmcListWeight [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ) :
    List ℚ → (ℚ → S) → ℝ
  | [], _ => 1
  | q₀ :: qs, y => π (y q₀) * ctmcTransProd Q (q₀ :: qs) y

@[simp] public theorem ctmcListWeight_nil [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
    (y : ℚ → S) :
    ctmcListWeight Q π [] y = 1 := rfl

@[simp] public theorem ctmcListWeight_cons [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
    (q₀ : ℚ) (qs : List ℚ) (y : ℚ → S) :
    ctmcListWeight Q π (q₀ :: qs) y = π (y q₀) * ctmcTransProd Q (q₀ :: qs) y := rfl

private lemma ctmcTransProd_congr [DecidableEq S] (Q : Matrix S S ℝ) {l : List ℚ} {y₁ y₂ : ℚ → S}
    (h : ∀ q ∈ l, y₁ q = y₂ q) : ctmcTransProd Q l y₁ = ctmcTransProd Q l y₂ := by
  match l with
  | [] | [_] => rfl
  | q₀ :: q₁ :: qs =>
    simp only [ctmcTransProd]
    rw [h q₀ (by simp), h q₁ (by simp), ctmcTransProd_congr Q fun q hq ↦ h q (by simp [hq])]

private lemma ctmcListWeight_congr [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
    {l : List ℚ} {y₁ y₂ : ℚ → S} (h : ∀ q ∈ l, y₁ q = y₂ q) :
    ctmcListWeight Q π l y₁ = ctmcListWeight Q π l y₂ := by
  match l with
  | [] => rfl
  | q₀ :: qs =>
    simp only [ctmcListWeight]
    rw [h q₀ (by simp), ctmcTransProd_congr Q h]

private lemma ctmcTransProd_nonneg [DecidableEq S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    ∀ {l : List ℚ}, l.SortedLT → ∀ y : ℚ → S, 0 ≤ ctmcTransProd Q l y
  | [], _, _ | [_], _, _ => zero_le_one
  | q₀ :: q₁ :: qs, hl, y => by
    have hlt : q₀ < q₁ := (List.sortedLT_cons.mp hl).1 q₁ (by simp)
    have ht : 0 ≤ ((q₁ - q₀ : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hlt.le
    exact mul_nonneg ((Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg (y q₀) (y q₁))
      (ctmcTransProd_nonneg hQ (List.sortedLT_cons.mp hl).2 y)

/-- Nonnegativity of `ctmcListWeight` along strictly increasing rational lists. -/
public theorem ctmcListWeight_nonneg [DecidableEq S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) :
    ∀ {l : List ℚ}, l.SortedLT → ∀ y : ℚ → S, 0 ≤ ctmcListWeight Q π l y
  | [], _, _ => zero_le_one
  | q₀ :: _, hl, y => mul_nonneg (hπ_prob.nonneg (y q₀)) (ctmcTransProd_nonneg hQ hl y)

private def insertSortedℚ (a : ℚ) : List ℚ → List ℚ
  | [] => [a]
  | q :: qs => if a < q then a :: q :: qs else q :: insertSortedℚ a qs

private lemma mem_insertSortedℚ (a : ℚ) :
    ∀ l : List ℚ, ∀ b, b ∈ insertSortedℚ a l ↔ b = a ∨ b ∈ l
  | [], b => by simp [insertSortedℚ]
  | q :: qs, b => by
    simp only [insertSortedℚ]
    split_ifs <;> simp [mem_insertSortedℚ a qs b, or_left_comm]

private lemma sortedLT_insertSortedℚ {a : ℚ} :
    ∀ {l : List ℚ}, l.SortedLT → a ∉ l → (insertSortedℚ a l).SortedLT
  | [], _, _ => by simp [insertSortedℚ, List.sortedLT_iff_pairwise]
  | q :: qs, hl, ha => by
    have hq_mem : a ≠ q := fun h ↦ ha (by simp [h])
    have ha_qs : a ∉ qs := fun h ↦ ha (by simp [h])
    have hq_lt := (List.sortedLT_cons.mp hl).1
    simp only [insertSortedℚ]
    split_ifs with hlt
    · refine List.sortedLT_cons.mpr ⟨fun b hb ↦ ?_, hl⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hlt
      · exact hlt.trans (hq_lt b hb)
    · have hqa : q < a := lt_of_le_of_ne (not_lt.mp hlt) hq_mem.symm
      refine List.sortedLT_cons.mpr ⟨fun b hb ↦ ?_,
        sortedLT_insertSortedℚ (List.sortedLT_cons.mp hl).2 ha_qs⟩
      rcases (mem_insertSortedℚ a qs b).mp hb with rfl | hb
      · exact hqa
      · exact hq_lt b hb

private lemma sort_insert_eq_insertSortedℚ (a : ℚ) (J : Finset ℚ) (ha : a ∉ J) :
    (insert a J).sort = insertSortedℚ a J.sort := by
  refine (Finset.sortedLT_sort _).eq_of_mem_iff
    (sortedLT_insertSortedℚ (Finset.sortedLT_sort J) (by simpa [Finset.mem_sort] using ha))
    fun b ↦ by rw [Finset.mem_sort, Finset.mem_insert, mem_insertSortedℚ, Finset.mem_sort]

private lemma sum_ctmcTransProd_insertSortedℚ [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) :
    ∀ (qs : List ℚ) (q₀ a : ℚ), (q₀ :: qs).SortedLT → q₀ < a → a ∉ qs → ∀ y : ℚ → S,
      ∑ s : S, ctmcTransProd Q (q₀ :: insertSortedℚ a qs) (Function.update y a s) =
        ctmcTransProd Q (q₀ :: qs) y
  | [], q₀, a, _, hqa, _, y => by
    simp only [insertSortedℚ, ctmcTransProd, mul_one, Function.update_self]
    simp_rw [Function.update_of_ne hqa.ne]
    exact Matrix.sum_exp_smul_row_eq_one hQ.row_sum (((a - q₀ : ℚ) : ℝ)) (y q₀)
  | q₁ :: qs, q₀, a, hl, hqa, ha, y => by
    have hq₁_ne : q₁ ≠ a := fun h ↦ ha (by simp [h])
    have ha_qs : a ∉ qs := fun h ↦ ha (by simp [h])
    simp only [insertSortedℚ]
    split_ifs with haq₁
    · simp only [ctmcTransProd]
      have hrest (s : S) :
          ctmcTransProd Q (q₁ :: qs) (Function.update y a s) = ctmcTransProd Q (q₁ :: qs) y :=
        ctmcTransProd_congr Q fun q hq ↦
          Function.update_of_ne (fun heq ↦ ha (by simpa [heq] using hq)) s y
      simp_rw [Function.update_self, Function.update_of_ne hqa.ne, Function.update_of_ne hq₁_ne,
        hrest, ← mul_assoc, ← Finset.sum_mul]
      have hmul := congrArg (fun M : Matrix S S ℝ ↦ M (y q₀) (y q₁))
        (Matrix.exp_add_smul Q ((a - q₀ : ℚ) : ℝ) ((q₁ - a : ℚ) : ℝ))
      rw [show ((a - q₀ : ℚ) : ℝ) + ((q₁ - a : ℚ) : ℝ) = ((q₁ - q₀ : ℚ) : ℝ) from by
        push_cast; ring] at hmul
      rw [show ∑ s : S, NormedSpace.exp (((a - q₀ : ℚ) : ℝ) • Q) (y q₀) s *
          NormedSpace.exp (((q₁ - a : ℚ) : ℝ) • Q) s (y q₁) =
          NormedSpace.exp (((q₁ - q₀ : ℚ) : ℝ) • Q) (y q₀) (y q₁) from by
        simpa [Matrix.mul_apply] using hmul.symm]
    · simp only [ctmcTransProd]
      simp_rw [Function.update_of_ne hqa.ne, Function.update_of_ne hq₁_ne, ← Finset.mul_sum]
      rw [sum_ctmcTransProd_insertSortedℚ hQ qs q₁ a (List.sortedLT_cons.mp hl).2
        (lt_of_le_of_ne (not_lt.mp haq₁) hq₁_ne) ha_qs y]

private lemma sum_ctmcListWeight_insertSortedℚ [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0)
    (l : List ℚ) (hl : l.SortedLT) (a : ℚ) (ha : a ∉ l) (y : ℚ → S) :
    ∑ s : S, ctmcListWeight Q π (insertSortedℚ a l) (Function.update y a s) =
      ctmcListWeight Q π l y := by
  cases l with
  | nil =>
    simp only [insertSortedℚ, ctmcListWeight, ctmcTransProd, mul_one, Function.update_self]
    exact hπ_prob.sum_eq_one
  | cons q₀ qs =>
    have hq₀_ne : q₀ ≠ a := fun h ↦ ha (by simp [h])
    simp only [insertSortedℚ]
    split_ifs with haq₀
    · simp only [ctmcListWeight, ctmcTransProd, Function.update_self]
      have hrest (s : S) :
          ctmcTransProd Q (q₀ :: qs) (Function.update y a s) = ctmcTransProd Q (q₀ :: qs) y :=
        ctmcTransProd_congr Q fun q hq ↦
          Function.update_of_ne (fun heq ↦ ha (by simpa [heq] using hq)) s y
      simp_rw [Function.update_of_ne hq₀_ne, hrest, ← mul_assoc, ← Finset.sum_mul]
      have hstat := congr_fun
        (Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ ((q₀ - a : ℚ) : ℝ)) (y q₀)
      simpa [Matrix.vecMul, dotProduct] using congrArg (· * ctmcTransProd Q (q₀ :: qs) y) hstat
    · simp only [ctmcListWeight]
      simp_rw [Function.update_of_ne hq₀_ne, ← Finset.mul_sum]
      rw [sum_ctmcTransProd_insertSortedℚ hQ qs q₀ a hl
        (lt_of_le_of_ne (not_lt.mp haq₀) hq₀_ne) (fun h ↦ ha (by simp [h])) y]

private noncomputable def ctmcFinsetWeight [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
    (J : Finset ℚ) (x : ∀ _ : J, S) : ℝ :=
  if hJ : J.Nonempty then
    ctmcListWeight Q π J.sort
      (fun q ↦ if hq : q ∈ J then x ⟨q, hq⟩ else x ⟨hJ.choose, hJ.choose_spec⟩)
  else 1

private lemma ctmcFinsetWeight_restrict [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
    (J : Finset ℚ) (y : ℚ → S) :
    ctmcFinsetWeight Q π J (J.restrict y) = ctmcListWeight Q π J.sort y := by
  by_cases hJ : J.Nonempty
  · simp only [ctmcFinsetWeight, hJ, ↓reduceDIte]
    exact ctmcListWeight_congr Q π fun q hq ↦ by
      have hqJ : q ∈ J := (Finset.mem_sort (r := (· ≤ ·))).mp hq
      simp [hqJ]
  · simp only [ctmcFinsetWeight, hJ, ↓reduceDIte]
    rw [Finset.not_nonempty_iff_eq_empty.mp hJ]; simp [ctmcListWeight]

private lemma ctmcFinsetWeight_nonneg [DecidableEq S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (J : Finset ℚ) (x : ∀ _ : J, S) :
    0 ≤ ctmcFinsetWeight Q π J x := by
  by_cases hJ : J.Nonempty
  · simp only [ctmcFinsetWeight, hJ, ↓reduceDIte]
    exact ctmcListWeight_nonneg hQ hπ_prob (Finset.sortedLT_sort J) _
  · simp only [ctmcFinsetWeight, hJ, ↓reduceDIte]; exact zero_le_one

end ListMarginals

section ProjectiveConstruction

private lemma restrict_update_eq {S : Type*} (a : ℚ) (J : Finset ℚ) (ha : a ∉ J)
    (y : ℚ → S) (s : S) :
    Finset.restrict₂ (π := fun _ : ℚ ↦ S) (Finset.subset_insert a J)
      ((insert a J).restrict (Function.update y a s)) = J.restrict y := by
  ext ⟨q, hq⟩
  have hqa : q ≠ a := fun h ↦ ha (h ▸ hq)
  simp [Function.update_of_ne hqa]

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Finite-dimensional cylinder marginal measure on `∀ _ : J, S` for the stationary Markov chain
with generator `Q` and initial distribution `π`. -/
public noncomputable def ctmcFinsetMarginal [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
    (J : Finset ℚ) : Measure (∀ _ : J, S) :=
  Measure.sum fun x : ∀ _ : J, S ↦ ENNReal.ofReal (ctmcFinsetWeight Q π J x) • Measure.dirac x

private lemma ctmcFinsetMarginal_singleton [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
    (J : Finset ℚ) (x : ∀ _ : J, S) :
    ctmcFinsetMarginal Q π J {x} = ENNReal.ofReal (ctmcFinsetWeight Q π J x) := by
  classical
  rw [ctmcFinsetMarginal, Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype,
    Finset.sum_eq_single x]
  · simp [Measure.dirac_apply']
  · intro y _ hy; simp [Measure.dirac_apply', hy]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma ctmcFinsetMarginal_insert [DecidableEq S] {Q : Matrix S S ℝ} (hQ :
  Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (a : ℚ) (J : Finset ℚ) (ha : a ∉ J) :
    ctmcFinsetMarginal Q π J =
      (ctmcFinsetMarginal Q π (insert a J)).map
        (Finset.restrict₂ (π := fun _ : ℚ ↦ S) (Finset.subset_insert a J)) := by
  classical
  have hSne : Nonempty S := hπ_prob.nonempty
  have hm : Measurable (Finset.restrict₂ (π := fun _ : ℚ ↦ S) (Finset.subset_insert a J)) :=
    Finset.measurable_restrict₂ _
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton x), ctmcFinsetMarginal_singleton,
    ctmcFinsetMarginal, Measure.sum_apply _ (hm (measurableSet_singleton x)), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hm (measurableSet_singleton x)),
    Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, mul_ite,
    mul_one, mul_zero, ← Finset.sum_filter]
  let y₀ : ℚ → S := fun q ↦ if hq : q ∈ J then x ⟨q, hq⟩ else Classical.arbitrary S
  have hy₀_eq : J.restrict y₀ = x := by ext ⟨q, hq⟩; simp [y₀, hq]
  let φ : S → (∀ _ : ↥(insert a J), S) := fun s ↦ (insert a J).restrict (Function.update y₀ a s)
  have hsum_eq : ∑ y ∈ Finset.univ.filter (fun y : (∀ _ : ↥(insert a J), S) ↦
        Finset.restrict₂ (π := fun _ : ℚ ↦ S) (Finset.subset_insert a J) y = x),
      ENNReal.ofReal (ctmcFinsetWeight Q π (insert a J) y) =
      ∑ s : S, ENNReal.ofReal (ctmcFinsetWeight Q π (insert a J) (φ s)) := by
    refine (Finset.sum_bij (fun s _ ↦ φ s)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [φ]; rw [restrict_update_eq a J ha y₀ s, hy₀_eq]⟩)
      (fun s₁ _ s₂ _ h ↦ by
        have h' := congrFun h ⟨a, Finset.mem_insert_self a J⟩
        simpa [φ] using h')
      (fun y hy ↦ ⟨y ⟨a, Finset.mem_insert_self a J⟩, Finset.mem_univ _, by
        ext ⟨q, hq⟩
        rcases Finset.mem_insert.mp hq with rfl | hqJ
        · simp [φ]
        · have hqa : q ≠ a := fun h ↦ ha (h ▸ hqJ)
          have hq_eq := congrFun (Finset.mem_filter.mp hy).2 ⟨q, hqJ⟩
          simpa [φ, Function.update_of_ne hqa, y₀, hqJ] using hq_eq.symm⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum_eq]
  have hw (s : S) : ctmcFinsetWeight Q π (insert a J) (φ s) =
      ctmcListWeight Q π (insertSortedℚ a J.sort) (Function.update y₀ a s) := by
    rw [ctmcFinsetWeight_restrict, sort_insert_eq_insertSortedℚ a J ha]
  simp_rw [hw]
  have hnn (s : S) : 0 ≤ ctmcListWeight Q π (insertSortedℚ a J.sort) (Function.update y₀ a s) :=
    ctmcListWeight_nonneg hQ hπ_prob
      (sortedLT_insertSortedℚ (Finset.sortedLT_sort J) (by simpa [Finset.mem_sort] using ha)) _
  have hsum_ins := sum_ctmcListWeight_insertSortedℚ hQ hπ_prob hπ J.sort
    (Finset.sortedLT_sort J) a (by simpa [Finset.mem_sort] using ha) y₀
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hnn s), hsum_ins,
    ← ctmcFinsetWeight_restrict Q π J y₀, hy₀_eq]

omit [DiscreteMeasurableSpace S] in
private lemma ctmcFinsetMarginal_cast [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
    {J I₁ I₂ : Finset ℚ} (h : I₁ = I₂) (hsub₁ : J ⊆ I₁) (hsub₂ : J ⊆ I₂) :
    (ctmcFinsetMarginal Q π I₁).map (Finset.restrict₂ (π := fun _ : ℚ ↦ S) hsub₁) =
      (ctmcFinsetMarginal Q π I₂).map (Finset.restrict₂ (π := fun _ : ℚ ↦ S) hsub₂) := by
  subst h; rfl

public lemma isProjectiveMeasureFamily_ctmcFinsetMarginal [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) :
    IsProjectiveMeasureFamily (α := fun _ : ℚ ↦ S) (ctmcFinsetMarginal Q π) := by
  intro I J hJI
  have haux : ∀ D : Finset ℚ, Disjoint D J → ∀ hsub : J ⊆ D ∪ J,
      ctmcFinsetMarginal Q π J =
        (ctmcFinsetMarginal Q π (D ∪ J)).map (Finset.restrict₂ (π := fun _ : ℚ ↦ S) hsub) := by
    intro D
    induction D using Finset.induction with
    | empty =>
      intro _ hsub
      rw [ctmcFinsetMarginal_cast Q π (Finset.empty_union J) hsub (subset_refl J)]
      have hid : Finset.restrict₂ (π := fun _ : ℚ ↦ S) (subset_refl J) = id := by ext y _; rfl
      rw [hid, Measure.map_id]
    | insert a D haD ih =>
      intro hDJ hsub
      have hdisj : Disjoint D J := (Finset.disjoint_insert_left.mp hDJ).2
      have haJ : a ∉ J := Finset.disjoint_left.mp hDJ (Finset.mem_insert_self a D)
      have haDJ : a ∉ D ∪ J := by simp [haD, haJ]
      have hsub1 : J ⊆ D ∪ J := Finset.subset_union_right
      have hsub2 : D ∪ J ⊆ insert a (D ∪ J) := Finset.subset_insert a (D ∪ J)
      have hsub' : J ⊆ insert a (D ∪ J) := hsub1.trans hsub2
      have hm1 : Measurable (Finset.restrict₂ (π := fun _ : ℚ ↦ S) hsub1) :=
        Finset.measurable_restrict₂ _
      have hm2 : Measurable (Finset.restrict₂ (π := fun _ : ℚ ↦ S) hsub2) :=
        Finset.measurable_restrict₂ _
      have hcomp : Finset.restrict₂ (π := fun _ : ℚ ↦ S) hsub' =
          Finset.restrict₂ (π := fun _ : ℚ ↦ S) hsub1 ∘
            Finset.restrict₂ (π := fun _ : ℚ ↦ S) hsub2 := by
        ext y _; rfl
      rw [ctmcFinsetMarginal_cast Q π (Finset.insert_union a D J) hsub hsub', hcomp,
        ← Measure.map_map hm1 hm2, ← ctmcFinsetMarginal_insert hQ hπ_prob hπ a (D ∪ J) haDJ]
      exact ih hdisj hsub1
  rw [haux (I \ J) disjoint_sdiff_self_left Finset.subset_union_right]
  exact ctmcFinsetMarginal_cast Q π (Finset.sdiff_union_of_subset hJI) _ hJI

public lemma isProbabilityMeasure_ctmcFinsetMarginal [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0)
    (J : Finset ℚ) : IsProbabilityMeasure (ctmcFinsetMarginal Q π J) := by
  refine ⟨?_⟩
  rw [(isProjectiveMeasureFamily_ctmcFinsetMarginal hQ hπ_prob hπ).measure_univ_eq J ∅]
  have huniv : (Set.univ : Set (∀ _ : (∅ : Finset ℚ), S)) =
      {fun q ↦ False.elim (Finset.notMem_empty q.1 q.2)} := by
    ext x; simp only [Set.mem_singleton_iff]
    exact ⟨fun _ ↦ funext fun ⟨q, hq⟩ ↦ False.elim (Finset.notMem_empty q hq), fun _ ↦ trivial⟩
  rw [huniv, ctmcFinsetMarginal_singleton]
  simp only [ctmcFinsetWeight, Finset.not_nonempty_empty, ↓reduceDIte, ENNReal.ofReal_one]

private lemma projectiveLimit_ctmcFinsetMarginal_congr (d₁ d₂ : DecidableEq S)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ : π ᵥ* Q = 0) :
    @MeasureTheory.projectiveLimitExtension ℚ (fun _ ↦ S) _ _
      (@ctmcFinsetMarginal S _ _ d₁ Q π)
      (fun J ↦ have := @isProbabilityMeasure_ctmcFinsetMarginal S _ _ _ d₁ Q hQ π hπ_prob hπ J
        inferInstance)
      (@isProjectiveMeasureFamily_ctmcFinsetMarginal S _ _ _ d₁ Q hQ π hπ_prob hπ) =
    @MeasureTheory.projectiveLimitExtension ℚ (fun _ ↦ S) _ _
      (@ctmcFinsetMarginal S _ _ d₂ Q π)
      (fun J ↦ have := @isProbabilityMeasure_ctmcFinsetMarginal S _ _ _ d₂ Q hQ π hπ_prob hπ J
        inferInstance)
      (@isProjectiveMeasureFamily_ctmcFinsetMarginal S _ _ _ d₂ Q hQ π hπ_prob hπ) := by
  obtain rfl := Subsingleton.elim d₁ d₂; rfl

public section

/-- The canonical stationary Markov chain path measure on `ℚ → S` with generator `Q` and
stationary distribution `π`, constructed via Kolmogorov's projective extension theorem
(`MeasureTheory.projectiveLimitExtension`). -/
noncomputable def ctmcPathMeasure (Q : Matrix S S ℝ) (π : S → ℝ) : Measure (ℚ → S) := by
  classical
  exact if h : Q.IsMarkovGenerator ∧ IsProbDist π ∧ π ᵥ* Q = 0 then
    let _ : ∀ J, IsFiniteMeasure (ctmcFinsetMarginal Q π J) := fun J ↦
      have := isProbabilityMeasure_ctmcFinsetMarginal h.1 h.2.1 h.2.2 J
      inferInstance
    MeasureTheory.projectiveLimitExtension (ctmcFinsetMarginal Q π)
      (isProjectiveMeasureFamily_ctmcFinsetMarginal h.1 h.2.1 h.2.2)
  else 0

/-- Identification of `ctmcPathMeasure Q π` as the canonical
`MeasureTheory.projectiveLimitExtension`
of the Markov finite-dimensional marginals. -/
theorem ctmcPathMeasure_eq_projectiveLimit [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) :
    let _ : ∀ J, IsFiniteMeasure (ctmcFinsetMarginal Q π J) := fun J ↦
      have := isProbabilityMeasure_ctmcFinsetMarginal hQ hπ_prob hπ J
      inferInstance
    ctmcPathMeasure Q π =
      MeasureTheory.projectiveLimitExtension (ctmcFinsetMarginal Q π)
        (isProjectiveMeasureFamily_ctmcFinsetMarginal hQ hπ_prob hπ) := by
  classical
  dsimp only
  simp only [ctmcPathMeasure, hQ, hπ_prob, hπ, and_self, ↓reduceDIte]
  exact projectiveLimit_ctmcFinsetMarginal_congr _ _ hQ hπ_prob hπ

/-- Pushing `ctmcPathMeasure Q π` forward along `J.restrict` recovers `ctmcFinsetMarginal Q π J`.
-/
theorem map_restrict_ctmcPathMeasure [DecidableEq S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (J : Finset ℚ) :
    (ctmcPathMeasure Q π).map J.restrict = ctmcFinsetMarginal Q π J := by
  have _ : ∀ K, IsFiniteMeasure (ctmcFinsetMarginal Q π K) := fun K ↦
    have := isProbabilityMeasure_ctmcFinsetMarginal hQ hπ_prob hπ K
    inferInstance
  rw [ctmcPathMeasure_eq_projectiveLimit hQ hπ_prob hπ, map_restrict_projectiveLimit]

/-- `ctmcPathMeasure Q π` is a probability measure whenever `Q` is a Markov generator and `π` is
a stationary probability distribution for `Q`. -/
theorem isProbabilityMeasure_ctmcPathMeasure {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) :
    IsProbabilityMeasure (ctmcPathMeasure Q π) := by
  classical
  have _ : ∀ J, IsProbabilityMeasure (ctmcFinsetMarginal Q π J) :=
    fun J ↦ isProbabilityMeasure_ctmcFinsetMarginal hQ hπ_prob hπ J
  rw [ctmcPathMeasure_eq_projectiveLimit hQ hπ_prob hπ]
  exact MeasureTheory.instIsProbabilityMeasureProjectiveLimit _ _

end

end ProjectiveConstruction

section SamplePathConstruction

section GridJumpCount

variable {S : Type*}

/-- Number of jumps along a finite list of rational sample times `qs`. -/
@[expose] public def ctmcGridJumpCount [DecidableEq S] : List ℚ → (ℚ → S) → ℕ
  | [], _ => 0
  | [_], _ => 0
  | q₀ :: q₁ :: qs, ω => (if ω q₀ ≠ ω q₁ then 1 else 0) + ctmcGridJumpCount (q₁ :: qs) ω

/-- Definitional equation for `ctmcGridJumpCount` on empty list. -/
@[simp] public theorem ctmcGridJumpCount_nil [DecidableEq S] (ω : ℚ → S) :
    ctmcGridJumpCount [] ω = 0 := rfl

/-- Definitional equation for `ctmcGridJumpCount` on singleton list. -/
@[simp] public theorem ctmcGridJumpCount_singleton [DecidableEq S] (q : ℚ) (ω : ℚ → S) :
    ctmcGridJumpCount [q] ω = 0 := rfl

/-- Definitional equation for `ctmcGridJumpCount` on two or more times. -/
@[simp] public theorem ctmcGridJumpCount_cons_cons [DecidableEq S] (q₀ q₁ : ℚ) (qs : List ℚ)
    (ω : ℚ → S) :
    ctmcGridJumpCount (q₀ :: q₁ :: qs) ω =
      (if ω q₀ ≠ ω q₁ then 1 else 0) + ctmcGridJumpCount (q₁ :: qs) ω := rfl

private def gridEdges : List ℚ → List (ℚ × ℚ)
  | [] | [_] => []
  | q₀ :: q₁ :: qs => (q₀, q₁) :: gridEdges (q₁ :: qs)

private def listPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (a, ·) ++ listPairs as

private lemma gridJumpCount_ge_one [DecidableEq S] :
    ∀ {qs : List ℚ} {ω : ℚ → S}, 1 ≤ ctmcGridJumpCount qs ω →
      ∃ e ∈ gridEdges qs, ω e.1 ≠ ω e.2
  | [], _, h | [_], _, h => by simp at h
  | q₀ :: q₁ :: qs, ω, h => by
    simp only [ctmcGridJumpCount_cons_cons] at h
    by_cases hne : ω q₀ ≠ ω q₁
    · exact ⟨(q₀, q₁), by simp [gridEdges], hne⟩
    · simp only [hne, ↓reduceIte, zero_add] at h
      obtain ⟨e, he, hne'⟩ := gridJumpCount_ge_one h
      exact ⟨e, by simp [gridEdges, he], hne'⟩

private lemma gridJumpCount_ge_two [DecidableEq S] :
    ∀ {qs : List ℚ} {ω : ℚ → S}, 2 ≤ ctmcGridJumpCount qs ω →
      ∃ p ∈ listPairs (gridEdges qs), ω p.1.1 ≠ ω p.1.2 ∧ ω p.2.1 ≠ ω p.2.2
  | [], _, h | [_], _, h => by simp at h
  | q₀ :: q₁ :: qs, ω, h => by
    simp only [ctmcGridJumpCount_cons_cons] at h
    split_ifs at h with hne
    · rw [Nat.one_add] at h
      obtain ⟨e, he, he_ne⟩ := gridJumpCount_ge_one (qs := q₁ :: qs) (Nat.le_of_succ_le_succ h)
      exact ⟨((q₀, q₁), e), List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩)),
        hne, he_ne⟩
    · rw [zero_add] at h
      obtain ⟨p, hp, hp1, hp2⟩ := gridJumpCount_ge_two h
      exact ⟨p, List.mem_append.mpr (Or.inr hp), hp1, hp2⟩

private lemma gridEdges_fst_ge_head :
    ∀ {q₀ : ℚ} {qs : List ℚ}, (q₀ :: qs).SortedLT → ∀ e ∈ gridEdges (q₀ :: qs), q₀ ≤ e.1
  | _, [], _, e, he => by simp [gridEdges] at he
  | q₀, q₁ :: qs, hl, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact le_rfl
    · exact ((List.sortedLT_cons.mp hl).1 q₁ (by simp)).le.trans
        (gridEdges_fst_ge_head (List.sortedLT_cons.mp hl).2 e he)

private lemma gridEdges_bounds :
    ∀ {qs : List ℚ}, qs.SortedLT →
      (∀ e ∈ gridEdges qs, e.1 < e.2) ∧
        (∀ p ∈ listPairs (gridEdges qs), p.1.1 < p.1.2 ∧ p.1.2 ≤ p.2.1 ∧ p.2.1 < p.2.2)
  | [], _ | [_], _ => ⟨fun _ h ↦ by simp [gridEdges] at h,
      fun _ h ↦ by simp [gridEdges, listPairs] at h⟩
  | q₀ :: q₁ :: qs, hl => by
    have hlt : q₀ < q₁ := (List.sortedLT_cons.mp hl).1 q₁ (by simp)
    have htail := (List.sortedLT_cons.mp hl).2
    have ih := gridEdges_bounds htail
    refine ⟨fun e he ↦ ?_, fun p hp ↦ ?_⟩
    · rcases List.mem_cons.mp he with rfl | he <;> [exact hlt; exact ih.1 e he]
    · simp only [gridEdges, listPairs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨e, he, rfl⟩ | hp
      · exact ⟨hlt, gridEdges_fst_ge_head htail e he, ih.1 e he⟩
      · exact ih.2 p hp

private lemma sum_listPairs_le_sq :
    ∀ es : List (ℚ × ℚ), (∀ e ∈ es, 0 ≤ ((e.2 - e.1 : ℚ) : ℝ)) →
      ((listPairs es).map (fun p ↦ ((p.1.2 - p.1.1 : ℚ) : ℝ) * ((p.2.2 - p.2.1 : ℚ) : ℝ))).sum ≤
        (es.map (fun e ↦ ((e.2 - e.1 : ℚ) : ℝ))).sum ^ 2
  | [], _ => by simp [listPairs]
  | e :: es, hes => by
    have he0 : 0 ≤ ((e.2 - e.1 : ℚ) : ℝ) := hes e (by simp)
    have hes' : ∀ e' ∈ es, 0 ≤ ((e'.2 - e'.1 : ℚ) : ℝ) := fun e' he' ↦ hes e' (by simp [he'])
    have ih := sum_listPairs_le_sq es hes'
    have hS0 : 0 ≤ (es.map (fun e' ↦ ((e'.2 - e'.1 : ℚ) : ℝ))).sum :=
      List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨e', he', rfl⟩; exact hes' e' he')
    have hmap : ((es.map (e, ·)).map
          (fun p ↦ ((p.1.2 - p.1.1 : ℚ) : ℝ) * ((p.2.2 - p.2.1 : ℚ) : ℝ))).sum =
        ((e.2 - e.1 : ℚ) : ℝ) * (es.map (fun e' ↦ ((e'.2 - e'.1 : ℚ) : ℝ))).sum := by
      simp only [List.map_map, Function.comp_def, List.sum_map_mul_left]
    simp only [listPairs, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hmap]
    nlinarith

private lemma sum_gridEdges_eq :
    ∀ {r : List ℚ} {q : ℚ}, (q :: r).SortedLT →
      ((gridEdges (q :: r)).map (fun e ↦ ((e.2 - e.1 : ℚ) : ℝ))).sum =
        (((q :: r).getLast (by simp) : ℚ) : ℝ) - (q : ℝ)
  | [], q, _ => by simp [gridEdges]
  | q' :: r', q, hqr => by
    have ih := sum_gridEdges_eq (List.sortedLT_cons.mp hqr).2
    simp only [gridEdges, List.map_cons, List.sum_cons, ih]
    have hlast : (q :: q' :: r').getLast (by simp) = (q' :: r').getLast (by simp) := rfl
    rw [hlast]; push_cast; ring

private lemma sum_gridEdges_le {a b : ℝ} (hab : a ≤ b) :
    ∀ {qs : List ℚ}, qs.SortedLT → (∀ q ∈ qs, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b) →
      ((gridEdges qs).map (fun e ↦ ((e.2 - e.1 : ℚ) : ℝ))).sum ≤ b - a
  | [], _, _ | [_], _, _ => by simp [gridEdges]; linarith
  | q₀ :: q₁ :: qs, hl, hqs => by
    rw [sum_gridEdges_eq hl]
    have hlast := (hqs ((q₀ :: q₁ :: qs).getLast (by simp)) (List.getLast_mem (by simp))).2
    linarith [(hqs q₀ (by simp)).1, hlast]

end GridJumpCount

section TwoJumpBound

private lemma sum_exp_smul_ne_le {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    ∑ y ∈ Finset.univ.erase x, NormedSpace.exp (t • Q) x y ≤
      (Q.maxDepartureRate + 1) * t := by
  have hΛ0 : 0 ≤ Q.maxDepartureRate + 1 := by
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hdiag := Matrix.exp_smul_ge_exp_neg_mul_one hQ hΛ0
    (fun i ↦ by linarith [Matrix.departureRate_le_maxDepartureRate Q i]) ht x x
  simp only [Matrix.one_apply_eq, mul_one] at hdiag
  have hrow := Matrix.sum_exp_smul_row_eq_one hQ.row_sum t x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hrow
  linarith [Real.add_one_le_exp (-((Q.maxDepartureRate + 1) * t))]

private lemma twoStepSum_le {S : Type*} [Fintype S] [DecidableEq S] {π : S → ℝ} (hπ : IsProbDist π)
    {P₁ P₂ P₃ : Matrix S S ℝ} (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂)
    {b₁ b₃ : ℝ} (hb₃ : 0 ≤ b₃) (h1 : ∀ x, ∑ y ∈ Finset.univ.erase x, P₁ x y ≤ b₁)
    (h3 : ∀ x, ∑ y ∈ Finset.univ.erase x, P₃ x y ≤ b₃) :
    ∑ x₁ : S, ∑ x₂ ∈ Finset.univ.erase x₁, ∑ x₃ : S, ∑ x₄ ∈ Finset.univ.erase x₃,
      π x₁ * P₁ x₁ x₂ * P₂ x₂ x₃ * P₃ x₃ x₄ ≤ b₁ * b₃ := by
  have hstep1 : ∑ x₁ : S, ∑ x₂ ∈ Finset.univ.erase x₁, ∑ x₃ : S, ∑ x₄ ∈ Finset.univ.erase x₃,
      π x₁ * P₁ x₁ x₂ * P₂ x₂ x₃ * P₃ x₃ x₄ ≤
      ∑ x₁ : S, ∑ x₂ ∈ Finset.univ.erase x₁, ∑ x₃ : S, (π x₁ * P₁ x₁ x₂ * P₂ x₂ x₃) * b₃ := by
    refine Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦
      Finset.sum_le_sum fun x₃ _ ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h3 x₃)
      (mul_nonneg (mul_nonneg (hπ.nonneg x₁) (hP₁.nonneg x₁ x₂)) (hP₂.nonneg x₂ x₃))
  have hmid (x₁ : S) : ∑ x₂ ∈ Finset.univ.erase x₁, ∑ x₃ : S, (π x₁ * P₁ x₁ x₂ * P₂ x₂ x₃) * b₃ =
      π x₁ * (∑ x₂ ∈ Finset.univ.erase x₁, P₁ x₁ x₂) * b₃ := by
    have h2 (x₂ : S) : ∑ x₃ : S, (π x₁ * P₁ x₁ x₂ * P₂ x₂ x₃) * b₃ = π x₁ * P₁ x₁ x₂ * b₃ := by
      have hs : ∀ x₃ : S, (π x₁ * P₁ x₁ x₂ * P₂ x₂ x₃) * b₃ =
          (π x₁ * P₁ x₁ x₂ * b₃) * P₂ x₂ x₃ := fun x₃ ↦ by ring
      simp_rw [hs, ← Finset.mul_sum, hP₂.row_sum x₂, mul_one]
    simp_rw [h2, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
  refine hstep1.trans ?_
  simp_rw [hmid]
  calc ∑ x₁ : S, π x₁ * (∑ x₂ ∈ Finset.univ.erase x₁, P₁ x₁ x₂) * b₃
      ≤ ∑ x₁ : S, π x₁ * b₁ * b₃ := Finset.sum_le_sum fun x₁ _ ↦
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 x₁) (hπ.nonneg x₁)) hb₃
    _ = b₁ * b₃ := by simp_rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma ctmcPathMeasure_restrict_mem_finset [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0)
    (J : Finset ℚ) (A : Finset (∀ _ : J, S)) :
    ctmcPathMeasure Q π {ω : ℚ → S | J.restrict ω ∈ A} =
      ENNReal.ofReal (∑ x ∈ A, ctmcFinsetWeight Q π J x) := by
  rw [show {ω : ℚ → S | J.restrict ω ∈ A} = J.restrict ⁻¹' (A : Set (∀ _ : J, S)) from rfl,
    ← Measure.map_apply (Finset.measurable_restrict J) A.measurableSet,
    map_restrict_ctmcPathMeasure hQ hπ_prob hπ J,
    show (A : Set (∀ _ : J, S)) = ⋃ x ∈ A, ({x} : Set (∀ _ : J, S)) from by ext y; simp,
    measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      fun x _ ↦ measurableSet_singleton x]
  simp_rw [ctmcFinsetMarginal_singleton]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ ctmcFinsetWeight_nonneg hQ hπ_prob J x]

/-- Cylinder probability under `ctmcPathMeasure Q π` along a strictly increasing rational list. -/
public theorem ctmcPathMeasure_list_eq [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0)
    {l : List ℚ} (hl : l.SortedLT) (y : ℚ → S) :
    ctmcPathMeasure Q π {ω : ℚ → S | ∀ q ∈ l, ω q = y q} =
      ENNReal.ofReal (ctmcListWeight Q π l y) := by
  set J : Finset ℚ := l.toFinset
  have hsort : J.sort = l := (Finset.sortedLT_sort J).eq_of_mem_iff hl fun q ↦ by simp [J]
  have hset : {ω : ℚ → S | ∀ q ∈ l, ω q = y q} =
      {ω : ℚ → S | J.restrict ω ∈ ({J.restrict y} : Finset (∀ _ : J, S))} := by
    ext ω
    simp [Set.mem_ofPred_eq, funext_iff, Finset.restrict_def, Subtype.forall, J]
  rw [hset, ctmcPathMeasure_restrict_mem_finset hQ hπ_prob hπ J {J.restrict y},
    Finset.sum_singleton, ctmcFinsetWeight_restrict, hsort]

private lemma ctmcPathMeasure_cylinder_sum [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0)
    {l : List ℚ} (hl : l.SortedLT) {ι : Type*} (A : Finset ι) (φ : ι → ℚ → S)
    (hφ_inj : ∀ a ∈ A, ∀ b ∈ A, (∀ q ∈ l, φ a q = φ b q) → a = b)
    {S_set : Set (ℚ → S)} (hS : ∀ ω, ω ∈ S_set ↔ ∃ a ∈ A, ∀ q ∈ l, ω q = φ a q) :
    ctmcPathMeasure Q π S_set = ENNReal.ofReal (∑ a ∈ A, ctmcListWeight Q π l (φ a)) := by
  have hU : S_set = ⋃ a ∈ A, {ω : ℚ → S | ∀ q ∈ l, ω q = φ a q} := by ext ω; simp [hS]
  have hdisj : (A : Set ι).PairwiseDisjoint fun a ↦ {ω : ℚ → S | ∀ q ∈ l, ω q = φ a q} := by
    intro a ha b hb hab
    exact Set.disjoint_left.mpr fun ω hωa hωb ↦
      hab (hφ_inj a ha b hb fun q hq ↦ (hωa q hq).symm.trans (hωb q hq))
  have hmeas (a : ι) : MeasurableSet {ω : ℚ → S | ∀ q ∈ l, ω q = φ a q} := by
    rw [show {ω : ℚ → S | ∀ q ∈ l, ω q = φ a q} =
        ⋂ q ∈ l.toFinset, (fun ω : ℚ → S ↦ ω q) ⁻¹' {φ a q} from by ext ω; simp]
    exact Finset.measurableSet_biInter _ fun q _ ↦
      (measurable_pi_apply q) (measurableSet_singleton _)
  rw [hU, measure_biUnion_finset hdisj fun a _ ↦ hmeas a]
  simp_rw [ctmcPathMeasure_list_eq hQ hπ_prob hπ hl]
  exact (ENNReal.ofReal_sum_of_nonneg fun a _ ↦ ctmcListWeight_nonneg hQ hπ_prob hl _).symm

private lemma ctmcPathMeasure_pair_jump_le [DecidableEq S] [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0)
    {t₁ t₂ t₃ t₄ : ℚ} (h12 : t₁ < t₂) (h23 : t₂ ≤ t₃) (h34 : t₃ < t₄) :
    ctmcPathMeasure Q π {ω : ℚ → S | ω t₁ ≠ ω t₂ ∧ ω t₃ ≠ ω t₄} ≤
      ENNReal.ofReal ((Q.maxDepartureRate + 1) ^ 2 *
        ((t₂ - t₁ : ℚ) : ℝ) * ((t₄ - t₃ : ℚ) : ℝ)) := by
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛ0 : 0 ≤ Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have ht12 : 0 ≤ ((t₂ - t₁ : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr h12.le
  have ht34 : 0 ≤ ((t₄ - t₃ : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr h34.le
  have h1 := sum_exp_smul_ne_le hQ ht12
  have h3 := sum_exp_smul_ne_le hQ ht34
  rcases eq_or_lt_of_le h23 with rfl | hlt23
  · let φ (v : S × S × S) (q : ℚ) : S := if q = t₁ then v.1 else if q = t₂ then v.2.1 else v.2.2
    let A : Finset (S × S × S) := Finset.univ.filter fun v ↦ v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2
    have hsort : ([t₁, t₂, t₄] : List ℚ).SortedLT := by
      simp [List.sortedLT_iff_pairwise, h12, h34, h12.trans h34]
    have hcyl := ctmcPathMeasure_cylinder_sum
      (S_set := {ω : ℚ → S | ω t₁ ≠ ω t₂ ∧ ω t₂ ≠ ω t₄}) hQ hπ_prob hπ hsort A φ
      (fun v _ w _ h ↦ by
        have h1' := h t₁ (by simp)
        have h2' := h t₂ (by simp)
        have h4' := h t₄ (by simp)
        simp only [φ, h12.ne.symm, (h12.trans h34).ne.symm, h34.ne.symm, ↓reduceIte] at h1' h2' h4'
        ext <;> simp [h1', h2', h4'])
      (fun ω ↦ ⟨fun ⟨ha, hb⟩ ↦ ⟨(ω t₁, ω t₂, ω t₄), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha,
          hb⟩, by simp [φ, h12.ne.symm, (h12.trans h34).ne.symm, h34.ne.symm]⟩,
          fun ⟨v, hv, hω⟩ ↦ by
            have hv' := (Finset.mem_filter.mp hv).2
            have h1' := hω t₁ (by simp); have h2' := hω t₂ (by simp); have h4' := hω t₄ (by simp)
            simp only [φ, h12.ne.symm, (h12.trans h34).ne.symm, h34.ne.symm,
              ↓reduceIte] at h1' h2' h4'
            change ω t₁ ≠ ω t₂ ∧ ω t₂ ≠ ω t₄; rw [h1', h2', h4']; exact hv'⟩)
    rw [hcyl]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_eq : ∑ v ∈ A, ctmcListWeight Q π [t₁, t₂, t₄] (φ v) =
        ∑ x₁ : S, ∑ x₂ ∈ Finset.univ.erase x₁, ∑ x₃ : S, ∑ x₄ ∈ Finset.univ.erase x₃,
          π x₁ * NormedSpace.exp (((t₂ - t₁ : ℚ) : ℝ) • Q) x₁ x₂ * (1 : Matrix S S ℝ) x₂ x₃ *
            NormedSpace.exp (((t₄ - t₂ : ℚ) : ℝ) • Q) x₃ x₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Fintype.sum_prod_type]
      have hf1 : Finset.univ.filter (fun x₂ : S ↦ x₁ ≠ x₂) = Finset.univ.erase x₁ := by
        ext x₂; simp [ne_comm]
      calc ∑ x₂ : S, ∑ x₄ : S, (if x₁ ≠ x₂ ∧ x₂ ≠ x₄ then
              ctmcListWeight Q π [t₁, t₂, t₄] (φ (x₁, x₂, x₄)) else 0)
          = ∑ x₂ ∈ Finset.univ.erase x₁, ∑ x₄ ∈ Finset.univ.erase x₂,
              π x₁ * NormedSpace.exp (((t₂ - t₁ : ℚ) : ℝ) • Q) x₁ x₂ *
                NormedSpace.exp (((t₄ - t₂ : ℚ) : ℝ) • Q) x₂ x₄ := by
            have hite (x : S) : ∑ y : S,
                (if x₁ ≠ x ∧ x ≠ y then
                  ctmcListWeight Q π [t₁, t₂, t₄] (φ (x₁, x, y)) else 0) =
                if x₁ ≠ x then ∑ y : S, (if x ≠ y then
                  ctmcListWeight Q π [t₁, t₂, t₄] (φ (x₁, x, y)) else 0) else 0 := by
              by_cases h12' : x₁ ≠ x <;> simp [h12']
            simp_rw [hite, ← Finset.sum_filter, ← hf1, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
            split_ifs with h12'
            · have hf2 : Finset.univ.filter (fun x₄ : S ↦ x₂ ≠ x₄) = Finset.univ.erase x₂ := by
                ext x₄; simp [ne_comm]
              rw [← Finset.sum_filter, hf2]
              refine Finset.sum_congr rfl fun x₄ _ ↦ ?_
              simp [ctmcListWeight, ctmcTransProd, φ, h12.ne.symm, (h12.trans h34).ne.symm,
                h34.ne.symm, mul_assoc]
            · rfl
        _ = _ := Finset.sum_congr rfl fun x₂ _ ↦ by
            have hf (x₃ : S) :
                Finset.univ.filter (fun x₄ : S ↦ x₃ ≠ x₄) = Finset.univ.erase x₃ := by
              ext x₄; simp [ne_comm]
            symm
            simp_rw [← hf, Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₄ _ ↦ ?_
            rw [Finset.sum_eq_single x₂ (fun x₃ _ hne ↦ by simp [Matrix.one_apply_ne hne.symm])
              (fun h ↦ absurd (Finset.mem_univ x₂) h)]
            simp [Matrix.one_apply_eq]
    rw [hsum_eq]
    calc _ ≤ (Λ * ((t₂ - t₁ : ℚ) : ℝ)) * (Λ * ((t₄ - t₂ : ℚ) : ℝ)) :=
          twoStepSum_le hπ_prob (Matrix.isStochasticMatrix_exp_smul hQ ht12)
            isStochasticMatrix_one (mul_nonneg hΛ0 ht34) h1 h3
      _ = Λ ^ 2 * ((t₂ - t₁ : ℚ) : ℝ) * ((t₄ - t₂ : ℚ) : ℝ) := by ring
  · have ht23 : 0 ≤ ((t₃ - t₂ : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hlt23.le
    let φ (v : S × S × S × S) (q : ℚ) : S :=
      if q = t₁ then v.1 else if q = t₂ then v.2.1 else if q = t₃ then v.2.2.1 else v.2.2.2
    let A : Finset (S × S × S × S) := Finset.univ.filter fun v ↦ v.1 ≠ v.2.1 ∧ v.2.2.1 ≠ v.2.2.2
    have hsort : ([t₁, t₂, t₃, t₄] : List ℚ).SortedLT := by
      simp [List.sortedLT_iff_pairwise, h12, hlt23, h34, h12.trans hlt23,
        (h12.trans hlt23).trans h34, hlt23.trans h34]
    have hne_all : t₂ ≠ t₁ ∧ t₃ ≠ t₁ ∧ t₄ ≠ t₁ ∧ t₃ ≠ t₂ ∧ t₄ ≠ t₂ ∧ t₄ ≠ t₃ :=
      ⟨h12.ne.symm, (h12.trans hlt23).ne.symm, ((h12.trans hlt23).trans h34).ne.symm,
        hlt23.ne.symm, (hlt23.trans h34).ne.symm, h34.ne.symm⟩
    have hcyl := ctmcPathMeasure_cylinder_sum
      (S_set := {ω : ℚ → S | ω t₁ ≠ ω t₂ ∧ ω t₃ ≠ ω t₄}) hQ hπ_prob hπ hsort A φ
      (fun v _ w _ h ↦ by
        have h1' := h t₁ (by simp); have h2' := h t₂ (by simp)
        have h3' := h t₃ (by simp); have h4' := h t₄ (by simp)
        simp only [φ, hne_all, ↓reduceIte] at h1' h2' h3' h4'
        ext <;> simp [h1', h2', h3', h4'])
      (fun ω ↦ ⟨fun ⟨ha, hb⟩ ↦ ⟨(ω t₁, ω t₂, ω t₃, ω t₄), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ha, hb⟩, by simp [φ, hne_all]⟩,
        fun ⟨v, hv, hω⟩ ↦ by
          have hv' := (Finset.mem_filter.mp hv).2
          have h1' := hω t₁ (by simp); have h2' := hω t₂ (by simp)
          have h3' := hω t₃ (by simp); have h4' := hω t₄ (by simp)
          simp only [φ, hne_all, ↓reduceIte] at h1' h2' h3' h4'
          change ω t₁ ≠ ω t₂ ∧ ω t₃ ≠ ω t₄; rw [h1', h2', h3', h4']; exact hv'⟩)
    rw [hcyl]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_eq : ∑ v ∈ A, ctmcListWeight Q π [t₁, t₂, t₃, t₄] (φ v) =
        ∑ x₁ : S, ∑ x₂ ∈ Finset.univ.erase x₁, ∑ x₃ : S, ∑ x₄ ∈ Finset.univ.erase x₃,
          π x₁ * NormedSpace.exp (((t₂ - t₁ : ℚ) : ℝ) • Q) x₁ x₂ *
            NormedSpace.exp (((t₃ - t₂ : ℚ) : ℝ) • Q) x₂ x₃ *
            NormedSpace.exp (((t₄ - t₃ : ℚ) : ℝ) • Q) x₃ x₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Fintype.sum_prod_type]
      have hf1 : Finset.univ.filter (fun x₂ : S ↦ x₁ ≠ x₂) = Finset.univ.erase x₁ := by
        ext x₂; simp [ne_comm]
      dsimp only
      have hite (x : S) : ∑ y : S × S,
          (if x₁ ≠ x ∧ y.1 ≠ y.2 then
            ctmcListWeight Q π [t₁, t₂, t₃, t₄] (φ (x₁, x, y)) else 0) =
          if x₁ ≠ x then ∑ y : S × S, (if y.1 ≠ y.2 then
            ctmcListWeight Q π [t₁, t₂, t₃, t₄] (φ (x₁, x, y)) else 0) else 0 := by
        by_cases h12' : x₁ ≠ x <;> simp [h12']
      simp_rw [hite, ← Finset.sum_filter, ← hf1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      split_ifs with h12'
      · rw [Fintype.sum_prod_type]
        dsimp only
        refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
        have hf2 : Finset.univ.filter (fun x₄ : S ↦ x₃ ≠ x₄) = Finset.univ.erase x₃ := by
          ext x₄; simp [ne_comm]
        simp only [← Finset.sum_filter, hf2]
        refine Finset.sum_congr rfl fun x₄ _ ↦ ?_
        simp [ctmcListWeight, ctmcTransProd, φ, hne_all, mul_assoc]
      · rfl
    rw [hsum_eq]
    calc _ ≤ (Λ * ((t₂ - t₁ : ℚ) : ℝ)) * (Λ * ((t₄ - t₃ : ℚ) : ℝ)) :=
          twoStepSum_le hπ_prob (Matrix.isStochasticMatrix_exp_smul hQ ht12)
            (Matrix.isStochasticMatrix_exp_smul hQ ht23) (mul_nonneg hΛ0 ht34) h1 h3
      _ = Λ ^ 2 * ((t₂ - t₁ : ℚ) : ℝ) * ((t₄ - t₃ : ℚ) : ℝ) := by ring

private lemma measure_list_union_le {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ l : List (Set α), μ (⋃ s ∈ l, s) ≤ (l.map μ).sum
  | [] => by simp
  | s :: l => by
    have hu : (⋃ t ∈ (s :: l), t) = s ∪ ⋃ t ∈ l, t := by ext x; simp
    rw [hu, List.map_cons, List.sum_cons]
    exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_list_union_le μ l))

private lemma list_map_sum_le {α : Type*} (f g : α → ℝ≥0∞) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (list_map_sum_le f g l fun b hb ↦ h b (by simp [hb]))

private lemma ennreal_ofReal_list_map_sum {α : Type*} (f : α → ℝ) :
    ∀ l : List α, (∀ a ∈ l, 0 ≤ f a) →
      (l.map fun a ↦ ENNReal.ofReal (f a)).sum = ENNReal.ofReal (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    have hnn : 0 ≤ (l.map f).sum := List.sum_nonneg
      (by simp only [List.mem_map]; rintro _ ⟨b, hb, rfl⟩; exact h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons,
      ennreal_ofReal_list_map_sum f l fun b hb ↦ h b (by simp [hb])]
    rw [ENNReal.ofReal_add (h a (by simp)) hnn]

public section

/-- Finite-grid two-jump probability bound on `[a, b]`: for any sorted list `qs` of rational
times in `[a, b]`, the probability of observing at least two jumps along `qs` is at most
`(Q.maxDepartureRate + 1) ^ 2 * (b - a) ^ 2`. -/
theorem ctmcPathMeasure_twoJump_le [DecidableEq S] [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0)
    {a b : ℝ} (hab : a ≤ b) {qs : List ℚ} (hsort : qs.SortedLT)
    (hqs : ∀ q ∈ qs, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b) :
    ctmcPathMeasure Q π {ω : ℚ → S | 2 ≤ ctmcGridJumpCount qs ω} ≤
      ENNReal.ofReal ((Q.maxDepartureRate + 1) ^ 2 * (b - a) ^ 2) := by
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛ0 : 0 ≤ Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hsub : {ω : ℚ → S | 2 ≤ ctmcGridJumpCount qs ω} ⊆
      ⋃ p ∈ listPairs (gridEdges qs), {ω : ℚ → S | ω p.1.1 ≠ ω p.1.2 ∧ ω p.2.1 ≠ ω p.2.2} :=
    fun ω hω ↦ by obtain ⟨p, hp, h1, h2⟩ := gridJumpCount_ge_two hω; exact Set.mem_iUnion₂.mpr ⟨p,
      hp, h1, h2⟩
  have hu : (⋃ p ∈ listPairs (gridEdges qs),
        {ω : ℚ → S | ω p.1.1 ≠ ω p.1.2 ∧ ω p.2.1 ≠ ω p.2.2}) =
      ⋃ s ∈ ((listPairs (gridEdges qs)).map
        fun p ↦ {ω : ℚ → S | ω p.1.1 ≠ ω p.1.2 ∧ ω p.2.1 ≠ ω p.2.2}), s := by
    ext ω
    simp only [Set.mem_iUnion, List.mem_map, exists_prop]
    exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨_, ⟨p, hp, rfl⟩, h⟩, fun ⟨_, ⟨p, hp, rfl⟩, h⟩ ↦ ⟨p, hp, h⟩⟩
  have h1 : ctmcPathMeasure Q π {ω : ℚ → S | 2 ≤ ctmcGridJumpCount qs ω} ≤
      ((listPairs (gridEdges qs)).map fun p ↦
        ctmcPathMeasure Q π {ω : ℚ → S | ω p.1.1 ≠ ω p.1.2 ∧ ω p.2.1 ≠ ω p.2.2}).sum := by
    refine (measure_mono hsub).trans ?_
    rw [hu]
    simpa [List.map_map, Function.comp_def] using measure_list_union_le (ctmcPathMeasure Q π)
      ((listPairs (gridEdges qs)).map fun p ↦ {ω : ℚ → S | ω p.1.1 ≠ ω p.1.2 ∧ ω p.2.1 ≠ ω p.2.2})
  have hbounds := gridEdges_bounds hsort
  have h2 := list_map_sum_le
    (fun p ↦ ctmcPathMeasure Q π {ω : ℚ → S | ω p.1.1 ≠ ω p.1.2 ∧ ω p.2.1 ≠ ω p.2.2})
    (fun p ↦ ENNReal.ofReal (Λ ^ 2 * ((p.1.2 - p.1.1 : ℚ) : ℝ) * ((p.2.2 - p.2.1 : ℚ) : ℝ)))
    (listPairs (gridEdges qs)) fun p hp ↦
      have hp' := hbounds.2 p hp
      ctmcPathMeasure_pair_jump_le hQ hπ_prob hπ hp'.1 hp'.2.1 hp'.2.2
  have hnn : ∀ p ∈ listPairs (gridEdges qs),
      0 ≤ Λ ^ 2 * ((p.1.2 - p.1.1 : ℚ) : ℝ) * ((p.2.2 - p.2.1 : ℚ) : ℝ) := fun p hp ↦ by
    have hp' := hbounds.2 p hp
    have h12 : (0 : ℝ) ≤ ((p.1.2 - p.1.1 : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hp'.1.le
    have h34 : (0 : ℝ) ≤ ((p.2.2 - p.2.1 : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hp'.2.2.le
    positivity
  have hsum_eq : ((listPairs (gridEdges qs)).map fun p ↦
        Λ ^ 2 * ((p.1.2 - p.1.1 : ℚ) : ℝ) * ((p.2.2 - p.2.1 : ℚ) : ℝ)).sum =
      Λ ^ 2 * ((listPairs (gridEdges qs)).map fun p ↦
        ((p.1.2 - p.1.1 : ℚ) : ℝ) * ((p.2.2 - p.2.1 : ℚ) : ℝ)).sum := by
    rw [← List.sum_map_mul_left]; congr 1; simp [mul_assoc]
  have hes : ∀ e ∈ gridEdges qs, (0 : ℝ) ≤ ((e.2 - e.1 : ℚ) : ℝ) := fun e he ↦ by
    exact_mod_cast sub_nonneg.mpr (hbounds.1 e he).le
  have hS0 : 0 ≤ ((gridEdges qs).map fun e ↦ ((e.2 - e.1 : ℚ) : ℝ)).sum :=
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨e, he, rfl⟩; exact hes e he)
  have h3 := (sum_listPairs_le_sq (gridEdges qs) hes).trans
    (sq_le_sq' (by linarith [sub_nonneg.mpr hab]) (sum_gridEdges_le hab hsort hqs))
  refine (h1.trans h2).trans ?_
  rw [ennreal_ofReal_list_map_sum _ _ hnn, hsum_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h3 (sq_nonneg Λ))

end

end TwoJumpBound

end SamplePathConstruction

end CanonicalCTMC

end Papers.arxiv_2609_25084
