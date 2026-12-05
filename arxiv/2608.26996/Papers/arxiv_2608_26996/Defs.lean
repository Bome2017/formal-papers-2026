module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Yehudayoff, "A note on shifting
   distributions via Poisson races", arXiv:2608.26996, https://arxiv.org/abs/2608.26996.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Renewal.ArrivalMeasure
import PaperLib.Probability.PointProcess.ArrivalTimeChange

/-!
# Core Definitions for Distribution Shifting via Poisson Races

This module establishes the foundational definitions and API for formalizing Amir Yehudayoff's
note *"A note on shifting distributions via Poisson races"* (`arXiv:2608.26996`).

## Main declarations

- `klDivBase2`: base-2 Kullback–Leibler divergence $D(Q \| P) = \sum_x Q(x) \log_2(Q(x)/P(x))$
  on finite distributions (`PMF X`), along with `klDivBase2ENNReal` and bridges to
  `InformationTheory.klDiv`.
- `l1Dist`: $\ell_1$ distance $\|Q - P\|_1 = \sum_x |Q(x) - P(x)|$, bridged to
  `MeasureTheory.tvDist`.
- `IsSimulator`: predicate stating that a 1-indexed random index $I : \Omega \to \mathbb{N}$
  ($I \ge 1$ a.s.) selects $X_I \sim Q$ from i.i.d. samples $X_1, X_2, \ldots \sim P$.
- `simulatorCostENNReal` and `simulatorCost`: expected base-2 logarithmic cost
  $\mathbb{E}[\log_2 I]$.
- `IsUnitPoissonArrivals`: characterization of a rate-1 Poisson arrival sequence
  $0 < T_1 < T_2 < \ldots$ via i.i.d. $\mathrm{Exp}(1)$ interarrival times.
- `likelihoodRatio`, `scaledArrival`, and `poissonRaceIndex`: the Poisson-race dilation
  $S_i = T_i / R(X_i)$ (with $S_i = \infty$ when $Q(X_i) = 0$) and winning index
  $I = \mathrm{argmin}_i S_i$.

## Source correspondence

- `Correlation_Expo.tex`, Sections 1–3 (`L145-L334`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_26996

section Divergences

variable {X : Type*}

/-- Base-2 Kullback–Leibler divergence $D(Q \| P) = \sum_{x \in X} Q(x) \log_2 \frac{Q(x)}{P(x)}$
for distributions `Q P : PMF X`, with `0 * log_2(0 / p) = 0`. -/
def klDivBase2 [Fintype X] (Q P : PMF X) : ℝ :=
  ∑ x : X, (Q x).toReal * Real.logb 2 ((Q x).toReal / (P x).toReal)

/-- Unfolding lemma for `klDivBase2`. -/
theorem klDivBase2_def [Fintype X] (Q P : PMF X) :
    klDivBase2 Q P = ∑ x : X, (Q x).toReal * Real.logb 2 ((Q x).toReal / (P x).toReal) := by
  unfold klDivBase2
  rfl

/-- Extended nonnegative base-2 Kullback–Leibler divergence, equal to `∞` when
`¬ Q.support ⊆ P.support` and `ENNReal.ofReal (klDivBase2 Q P)` otherwise. -/
def klDivBase2ENNReal [MeasurableSpace X] (Q P : PMF X) : ℝ≥0∞ :=
  InformationTheory.klDiv Q.toMeasure P.toMeasure / ENNReal.ofReal (Real.log 2)

/-- Unfolding lemma for `klDivBase2ENNReal`. -/
theorem klDivBase2ENNReal_def [MeasurableSpace X] (Q P : PMF X) :
    klDivBase2ENNReal Q P =
      InformationTheory.klDiv Q.toMeasure P.toMeasure / ENNReal.ofReal (Real.log 2) := by
  unfold klDivBase2ENNReal
  rfl

private theorem klDiv_measure_ne_top_iff [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (Q P : PMF X) :
    InformationTheory.klDiv Q.toMeasure P.toMeasure ≠ ∞ ↔ Q.support ⊆ P.support := by
  rw [InformationTheory.klDiv_ne_top_iff]
  simp only [Integrable.of_finite, and_true]
  constructor
  · intro hac x hx
    rw [PMF.mem_support_iff] at hx ⊢
    intro hPx
    have hQ0 : Q.toMeasure {x} = 0 :=
      hac (by simp [PMF.toMeasure_apply_singleton, hPx])
    rw [Q.toMeasure_apply_singleton x MeasurableSet.of_discrete] at hQ0
    exact hx hQ0
  · intro hsub
    refine Measure.AbsolutelyContinuous.mk fun s _ hPs => ?_
    rw [P.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete] at hPs
    rw [Q.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete]
    exact hPs.mono_left hsub

/-- Finiteness of `klDivBase2ENNReal Q P` is equivalent to support inclusion
`Q.support ⊆ P.support`. -/
theorem klDivBase2ENNReal_ne_top_iff [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (Q P : PMF X) :
    klDivBase2ENNReal Q P ≠ ∞ ↔ Q.support ⊆ P.support := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ne_zero : ENNReal.ofReal (Real.log 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hlog_pos).ne'
  rw [klDivBase2ENNReal_def, ne_eq, ENNReal.div_eq_top]
  simp only [hlog_ne_zero, and_false, false_or, ne_eq, not_and]
  refine ⟨fun h => (klDiv_measure_ne_top_iff Q P).mp fun htop =>
    h htop ENNReal.ofReal_ne_top,
    fun hsub htop _ => (klDiv_measure_ne_top_iff Q P).mpr hsub htop⟩

private theorem sum_pmf_toReal [Fintype X] (P : PMF X) :
    ∑ x : X, (P x).toReal = 1 := by
  have h := congrArg ENNReal.toReal P.tsum_coe
  rw [tsum_fintype, ENNReal.toReal_sum (fun x _ => P.apply_ne_top x)] at h
  simpa using h

private theorem toReal_klDiv_div_log_two_eq [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {Q P : PMF X} (hsub : Q.support ⊆ P.support) :
    (InformationTheory.klDiv Q.toMeasure P.toMeasure).toReal / Real.log 2 = klDivBase2 Q P := by
  have hne_top : InformationTheory.klDiv Q.toMeasure P.toMeasure ≠ ∞ :=
    (klDiv_measure_ne_top_iff Q P).mpr hsub
  have hac : Q.toMeasure ≪ P.toMeasure :=
    (InformationTheory.klDiv_ne_top_iff.mp hne_top).1
  rw [InformationTheory.toReal_klDiv_eq_integral_klFun hac,
    integral_fintype, klDivBase2_def]
  swap
  · exact Integrable.of_finite
  have hsum_eq :
      ∑ i : X, P.toMeasure.real {i} •
        InformationTheory.klFun ((Q.toMeasure.rnDeriv P.toMeasure i).toReal) =
        ∑ i : X, ((Q i).toReal * Real.log ((Q i).toReal / (P i).toReal) +
          (P i).toReal - (Q i).toReal) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hPm : P.toMeasure.real {x} = (P x).toReal := by
      rw [Measure.real, P.toMeasure_apply_singleton x MeasurableSet.of_discrete]
    rw [smul_eq_mul, hPm]
    by_cases hQx : Q x = 0
    · by_cases hPx : P x = 0
      · simp [hQx, hPx]
      · have hwd : (P.toMeasure.withDensity (Q.toMeasure.rnDeriv P.toMeasure)) {x} =
            Q.toMeasure {x} := by
          rw [Measure.withDensity_rnDeriv_eq Q.toMeasure P.toMeasure hac]
        rw [withDensity_apply _ (MeasurableSet.singleton x), lintegral_singleton,
          Q.toMeasure_apply_singleton x MeasurableSet.of_discrete,
          P.toMeasure_apply_singleton x MeasurableSet.of_discrete, hQx] at hwd
        have hrn_zero : Q.toMeasure.rnDeriv P.toMeasure x = 0 :=
          (mul_eq_zero.mp hwd).resolve_right hPx
        simp [hQx, hrn_zero, InformationTheory.klFun]
    · have hPx : P x ≠ 0 := by
        have hmem : x ∈ Q.support := (PMF.mem_support_iff Q x).mpr hQx
        exact (PMF.mem_support_iff P x).mp (hsub hmem)
      have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
      have hwd : P x * Q.toMeasure.rnDeriv P.toMeasure x = Q x := by
        have h : (P.toMeasure.withDensity (Q.toMeasure.rnDeriv P.toMeasure)) {x} =
            Q.toMeasure {x} := by
          rw [Measure.withDensity_rnDeriv_eq Q.toMeasure P.toMeasure hac]
        rw [withDensity_apply _ (MeasurableSet.singleton x), lintegral_singleton,
          Q.toMeasure_apply_singleton x MeasurableSet.of_discrete,
          P.toMeasure_apply_singleton x MeasurableSet.of_discrete, mul_comm] at h
        exact h
      have hrn : (Q.toMeasure.rnDeriv P.toMeasure x).toReal = (Q x).toReal / (P x).toReal := by
        have hreal := congrArg ENNReal.toReal hwd
        rw [ENNReal.toReal_mul] at hreal
        exact eq_div_of_mul_eq hPpos.ne' (by linarith)
      simp only [InformationTheory.klFun, hrn]
      have hmul : (P x).toReal * ((Q x).toReal / (P x).toReal) = (Q x).toReal :=
        mul_div_cancel₀ _ hPpos.ne'
      calc (P x).toReal * ((Q x).toReal / (P x).toReal *
              Real.log ((Q x).toReal / (P x).toReal) + 1 - (Q x).toReal / (P x).toReal)
        _ = ((P x).toReal * ((Q x).toReal / (P x).toReal)) *
              Real.log ((Q x).toReal / (P x).toReal) + (P x).toReal -
              (P x).toReal * ((Q x).toReal / (P x).toReal) := by ring
        _ = (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal) +
              (P x).toReal - (Q x).toReal := by rw [hmul]
  calc (∑ i, P.toMeasure.real {i} • InformationTheory.klFun
        ((Q.toMeasure.rnDeriv P.toMeasure i).toReal)) / Real.log 2
    _ = (∑ i : X, ((Q i).toReal * Real.log ((Q i).toReal / (P i).toReal) +
          (P i).toReal - (Q i).toReal)) / Real.log 2 := by rw [hsum_eq]
    _ = (∑ i : X, (Q i).toReal * Real.log ((Q i).toReal / (P i).toReal)) / Real.log 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_pmf_toReal P, sum_pmf_toReal Q]
      simp only [add_sub_cancel_right]
    _ = ∑ x : X, (Q x).toReal * Real.logb 2 ((Q x).toReal / (P x).toReal) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.logb, mul_div_assoc]

/-- When `Q.support ⊆ P.support`, `klDivBase2ENNReal Q P` equals
`ENNReal.ofReal (klDivBase2 Q P)`. -/
theorem klDivBase2ENNReal_eq_ofReal [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {Q P : PMF X} (hsub : Q.support ⊆ P.support) :
    klDivBase2ENNReal Q P = ENNReal.ofReal (klDivBase2 Q P) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne_top : InformationTheory.klDiv Q.toMeasure P.toMeasure ≠ ∞ :=
    (klDiv_measure_ne_top_iff Q P).mpr hsub
  rw [klDivBase2ENNReal_def, ← ENNReal.ofReal_toReal hne_top,
    ← ENNReal.ofReal_div_of_pos hlog_pos, toReal_klDiv_div_log_two_eq hsub]

/-- Nonnegativity of `klDivBase2 Q P` when `Q.support ⊆ P.support`. -/
theorem klDivBase2_nonneg [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {Q P : PMF X} (hsub : Q.support ⊆ P.support) :
    0 ≤ klDivBase2 Q P := by
  rw [← toReal_klDiv_div_log_two_eq hsub]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le

/-- The $\ell_1$ distance $\|Q - P\|_1 = \sum_{x \in X} |Q(x) - P(x)|$ between two
distributions `Q P : PMF X`. -/
def l1Dist [Fintype X] (Q P : PMF X) : ℝ :=
  ∑ x : X, |(Q x).toReal - (P x).toReal|

/-- Unfolding lemma for `l1Dist`. -/
theorem l1Dist_def [Fintype X] (Q P : PMF X) :
    l1Dist Q P = ∑ x : X, |(Q x).toReal - (P x).toReal| := by
  unfold l1Dist
  rfl

/-- Symmetry of `l1Dist`. -/
theorem l1Dist_comm [Fintype X] (Q P : PMF X) : l1Dist Q P = l1Dist P Q := by
  simp only [l1Dist_def, abs_sub_comm]

/-- Nonnegativity of `l1Dist`. -/
theorem l1Dist_nonneg [Fintype X] (Q P : PMF X) : 0 ≤ l1Dist Q P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma finpartition_sum_abs_le_l1Dist [Fintype X] [MeasurableSpace X]
    (Q P : PMF X)
    (part : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := X)))) :
    ∑ s ∈ part.parts, |Q.toMeasure.real s.1 - P.toMeasure.real s.1| ≤ l1Dist Q P := by
  classical
  calc ∑ s ∈ part.parts, |Q.toMeasure.real s.1 - P.toMeasure.real s.1|
    _ = ∑ s ∈ part.parts,
        |∑ x ∈ s.1.toFinset, ((Q x).toReal - (P x).toReal)| := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hQ : Q.toMeasure.real s.1 = ∑ x ∈ s.1.toFinset, (Q x).toReal := by
        rw [Measure.real, Q.toMeasure_apply s.2,
          tsum_eq_sum (s := s.1.toFinset) (fun x hx => by
            simp [Set.mem_toFinset.not.mp hx]),
          ENNReal.toReal_sum (fun x _ => by
            by_cases hmem : x ∈ s.1 <;> simp [hmem, Q.apply_ne_top x])]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [Set.mem_toFinset.mp hx]
      have hP : P.toMeasure.real s.1 = ∑ x ∈ s.1.toFinset, (P x).toReal := by
        rw [Measure.real, P.toMeasure_apply s.2,
          tsum_eq_sum (s := s.1.toFinset) (fun x hx => by
            simp [Set.mem_toFinset.not.mp hx]),
          ENNReal.toReal_sum (fun x _ => by
            by_cases hmem : x ∈ s.1 <;> simp [hmem, P.apply_ne_top x])]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [Set.mem_toFinset.mp hx]
      rw [hQ, hP, ← Finset.sum_sub_distrib]
    _ ≤ ∑ s ∈ part.parts, ∑ x ∈ s.1.toFinset, |(Q x).toReal - (P x).toReal| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ l1Dist Q P := by
      rw [l1Dist_def, ← Finset.sum_biUnion]
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => abs_nonneg _)
      · intro s hs t ht hst
        refine Finset.disjoint_left.mpr fun x hxs hxt => ?_
        have hdisj : s ⊓ t = ⊥ := disjoint_iff.mp (part.disjoint hs ht hst)
        have hmem : x ∈ (s ⊓ t).1 := ⟨Set.mem_toFinset.mp hxs, Set.mem_toFinset.mp hxt⟩
        rw [hdisj] at hmem
        exact hmem

/-- Connection between `l1Dist` and Mathlib's `MeasureTheory.tvDist`: on a finite discrete space,
the total variation norm `tvDist Q.toMeasure P.toMeasure` equals `l1Dist Q P`. -/
theorem tvDist_eq_l1Dist [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (Q P : PMF X) :
    MeasureTheory.tvDist Q.toMeasure P.toMeasure = l1Dist Q P := by
  classical
  rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
  apply le_antisymm
  · exact ciSup_le fun part => finpartition_sum_abs_le_l1Dist Q P part
  · let topElem : Subtype (MeasurableSet (α := X)) := ⟨Set.univ, MeasurableSet.univ⟩
    let mkPart : X → Subtype (MeasurableSet (α := X)) := fun x => ⟨{x}, MeasurableSet.of_discrete⟩
    let finPart : Finpartition topElem :=
      { parts := Finset.univ.image mkPart
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
          have hxy : x ≠ y := fun h => hab (by subst h; rfl)
          change Disjoint (mkPart x) (mkPart y)
          rw [disjoint_iff]
          apply Subtype.ext
          ext z
          simp [mkPart, hxy]
        sup_parts := by
          apply Subtype.ext
          ext x
          have hmem : mkPart x ∈ Finset.univ.image mkPart :=
            Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
          have hle : mkPart x ≤ (Finset.univ.image mkPart).sup id := Finset.le_sup (f := id) hmem
          change (mkPart x).1 ⊆ ((Finset.univ.image mkPart).sup id).1 at hle
          exact iff_of_true (hle (Set.mem_singleton x)) trivial
        bot_notMem := by
          intro hbot
          rcases Finset.mem_image.mp hbot with ⟨x, _, hx⟩
          have : ({x} : Set X) = ∅ := congrArg Subtype.val hx
          exact Set.singleton_ne_empty x this }
    have hle : ∑ s ∈ finPart.parts, |Q.toMeasure.real s.1 - P.toMeasure.real s.1| ≤
        ⨆ part : Finpartition topElem,
          ∑ s ∈ part.parts, |Q.toMeasure.real s.1 - P.toMeasure.real s.1| := by
      refine le_ciSup (f := fun part : Finpartition topElem =>
        ∑ s ∈ part.parts, |Q.toMeasure.real s.1 - P.toMeasure.real s.1|) ?_ finPart
      refine ⟨l1Dist Q P, ?_⟩
      rintro _ ⟨part, rfl⟩
      exact finpartition_sum_abs_le_l1Dist Q P part
    have hsum : ∑ s ∈ finPart.parts, |Q.toMeasure.real s.1 - P.toMeasure.real s.1| =
        l1Dist Q P := by
      dsimp only [finPart]
      rw [Finset.sum_image (fun x _ y _ hxy =>
        Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val hxy)), l1Dist_def]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [mkPart]
      rw [Measure.real, Measure.real, Q.toMeasure_apply_singleton x MeasurableSet.of_discrete,
        P.toMeasure_apply_singleton x MeasurableSet.of_discrete]
    rwa [hsum] at hle

/-- The overlap identity $\sum_{x \in X} \min(P(x), Q(x)) = 1 - \frac{\|Q - P\|_1}{2}$. -/
theorem sum_min_eq_one_sub_half_l1Dist [Fintype X] (Q P : PMF X) :
    ∑ x : X, min (P x).toReal (Q x).toReal = 1 - l1Dist Q P / 2 := by
  have hmin (a b : ℝ) : min a b = (a + b - |b - a|) / 2 := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]
      ring
    · rw [min_eq_right hba, abs_of_nonpos (sub_nonpos.mpr hba)]
      ring
  simp_rw [hmin]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_pmf_toReal P, sum_pmf_toReal Q, ← l1Dist_def]
  ring

end Divergences

section SimulatorDefinitions

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A 1-indexed random variable `I : Ω → ℕ` (`I ≥ 1` almost surely) is a `P` to `Q` simulator
with respect to an i.i.d. sample sequence `X : ℕ → Ω → X` from `P` if `X (I ω - 1) ω` has
distribution `Q`. -/
def IsSimulator (P Q : PMF X) (μ : Measure Ω) (X : ℕ → Ω → X) (I : Ω → ℕ) : Prop :=
  iIndepFun X μ ∧
    (∀ n : ℕ, HasLaw (X n) P.toMeasure μ) ∧
    Measurable I ∧
    (∀ᵐ ω ∂μ, 1 ≤ I ω) ∧
    HasLaw (fun ω => X (I ω - 1) ω) Q.toMeasure μ

/-- Unfolding lemma for `IsSimulator`. -/
theorem isSimulator_iff (P Q : PMF X) (μ : Measure Ω) (X : ℕ → Ω → X) (I : Ω → ℕ) :
    IsSimulator P Q μ X I ↔
      iIndepFun X μ ∧
        (∀ n : ℕ, HasLaw (X n) P.toMeasure μ) ∧
        Measurable I ∧
        (∀ᵐ ω ∂μ, 1 ≤ I ω) ∧
        HasLaw (fun ω => X (I ω - 1) ω) Q.toMeasure μ :=
  Iff.rfl

/-- Extended nonnegative expected base-2 logarithmic cost $\mathbb{E}[\log_2 I] \in [0, \infty]$. -/
def simulatorCostENNReal (μ : Measure Ω) (I : Ω → ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.logb 2 (I ω)) ∂μ

/-- Unfolding lemma for `simulatorCostENNReal`. -/
theorem simulatorCostENNReal_def (μ : Measure Ω) (I : Ω → ℕ) :
    simulatorCostENNReal μ I = ∫⁻ ω, ENNReal.ofReal (Real.logb 2 (I ω)) ∂μ := by
  unfold simulatorCostENNReal
  rfl

/-- Real-valued expected base-2 logarithmic cost $\mathbb{E}[\log_2 I]$. -/
def simulatorCost (μ : Measure Ω) (I : Ω → ℕ) : ℝ :=
  ∫ ω, Real.logb 2 (I ω) ∂μ

/-- Unfolding lemma for `simulatorCost`. -/
theorem simulatorCost_def (μ : Measure Ω) (I : Ω → ℕ) :
    simulatorCost μ I = ∫ ω, Real.logb 2 (I ω) ∂μ := by
  unfold simulatorCost
  rfl

/-- When `1 ≤ I` almost surely and `logb 2 I` is Bochner integrable, `simulatorCostENNReal`
equals `ENNReal.ofReal (simulatorCost μ I)`. -/
theorem simulatorCostENNReal_eq_ofReal {μ : Measure Ω} {I : Ω → ℕ}
    (hI : ∀ᵐ ω ∂μ, 1 ≤ I ω)
    (hint : Integrable (fun ω => Real.logb 2 (I ω)) μ) :
    simulatorCostENNReal μ I = ENNReal.ofReal (simulatorCost μ I) := by
  rw [simulatorCostENNReal_def, simulatorCost_def, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [hI] with ω hω
  exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hω)

end SimulatorDefinitions

section PoissonRaceDefinitions

variable {Ω X : Type*}

/-- A sequence of arrival times `T : ℕ → Ω → ℝ≥0` (`0 < T_0 < T_1 < ...`) is a rate-1 Poisson
process on `(0, ∞)` if `T n ω = TauCeti.Probability.arrival τ (n + 1) ω` for an i.i.d.
sequence `τ : ℕ → Ω → ℝ≥0` of `Exp(1)` interarrival times. -/
def IsUnitPoissonArrivals [MeasurableSpace Ω] (μ : Measure Ω) (T : ℕ → Ω → ℝ≥0) : Prop :=
  ∃ τ : ℕ → Ω → ℝ≥0,
    (∀ n : ℕ, Measurable (τ n)) ∧
    iIndepFun τ μ ∧
    (∀ n : ℕ, HasLaw (fun ω => (τ n ω : ℝ)) (expMeasure 1) μ) ∧
    (∀ n : ℕ, T n = TauCeti.Probability.arrival τ (n + 1))

/-- Unfolding lemma for `IsUnitPoissonArrivals`. -/
theorem isUnitPoissonArrivals_iff [MeasurableSpace Ω] (μ : Measure Ω) (T : ℕ → Ω → ℝ≥0) :
    IsUnitPoissonArrivals μ T ↔
      ∃ τ : ℕ → Ω → ℝ≥0,
        (∀ n : ℕ, Measurable (τ n)) ∧
        iIndepFun τ μ ∧
        (∀ n : ℕ, HasLaw (fun ω => (τ n ω : ℝ)) (expMeasure 1) μ) ∧
        (∀ n : ℕ, T n = TauCeti.Probability.arrival τ (n + 1)) :=
  Iff.rfl

/-- Likelihood ratio $R(x) = Q(x) / P(x)$ for `Q P : PMF X`. -/
def likelihoodRatio (Q P : PMF X) (x : X) : ℝ :=
  (Q x).toReal / (P x).toReal

/-- Unfolding lemma for `likelihoodRatio`. -/
theorem likelihoodRatio_def (Q P : PMF X) (x : X) :
    likelihoodRatio Q P x = (Q x).toReal / (P x).toReal := by
  unfold likelihoodRatio
  rfl

/-- Positivity of `likelihoodRatio Q P x` when `x ∈ Q.support` and `Q.support ⊆ P.support`. -/
theorem likelihoodRatio_pos {Q P : PMF X} (hsub : Q.support ⊆ P.support) {x : X}
    (hx : x ∈ Q.support) :
    0 < likelihoodRatio Q P x := by
  have hxP : x ∈ P.support := hsub hx
  have hQ : 0 < (Q x).toReal :=
    ENNReal.toReal_pos (PMF.mem_support_iff Q x |>.mp hx) (Q.apply_ne_top x)
  have hP : 0 < (P x).toReal :=
    ENNReal.toReal_pos (PMF.mem_support_iff P x |>.mp hxP) (P.apply_ne_top x)
  exact div_pos hQ hP

/-- Scaled arrival time $S_i = T_i / R(X_i) \in [0, \infty]$ in the Poisson race, equal to `∞`
when $Q(X_i) = 0$. -/
def scaledArrival (Q P : PMF X) (X : ℕ → Ω → X) (T : ℕ → Ω → ℝ≥0)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if Q (X n ω) = 0 then ∞ else ENNReal.ofReal ((T n ω : ℝ) / likelihoodRatio Q P (X n ω))

/-- Unfolding lemma for `scaledArrival`. -/
theorem scaledArrival_def (Q P : PMF X) (X : ℕ → Ω → X) (T : ℕ → Ω → ℝ≥0)
    (n : ℕ) (ω : Ω) :
    scaledArrival Q P X T n ω =
      if Q (X n ω) = 0 then ∞ else ENNReal.ofReal ((T n ω : ℝ) / likelihoodRatio Q P (X n ω)) := by
  unfold scaledArrival
  rfl

/-- Evaluation of `scaledArrival` when `Q (X n ω) = 0`. -/
@[simp]
theorem scaledArrival_of_eq_zero {Q P : PMF X} {X : ℕ → Ω → X} {T : ℕ → Ω → ℝ≥0}
    {n : ℕ} {ω : Ω} (h0 : Q (X n ω) = 0) :
    scaledArrival Q P X T n ω = ∞ :=
  ite_eq_left h0

/-- Evaluation of `scaledArrival` when `Q (X n ω) ≠ 0`. -/
@[simp]
theorem scaledArrival_of_ne_zero {Q P : PMF X} {X : ℕ → Ω → X} {T : ℕ → Ω → ℝ≥0}
    {n : ℕ} {ω : Ω} (hne : Q (X n ω) ≠ 0) :
    scaledArrival Q P X T n ω = ENNReal.ofReal ((T n ω : ℝ) / likelihoodRatio Q P (X n ω)) :=
  ite_eq_right hne

/-- The 1-indexed winning sample index $I = \mathrm{argmin}_{i \ge 1} S_i$ of the Poisson
race, defined as `1 + k` where `k : ℕ` is the least 0-based index attaining
`⨅ n, scaledArrival Q P X T n ω` (defaulting to `1` if no index attains the infimum). -/
def poissonRaceIndex (Q P : PMF X) (X : ℕ → Ω → X) (T : ℕ → Ω → ℝ≥0) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, scaledArrival Q P X T n ω = ⨅ m : ℕ, scaledArrival Q P X T m ω then
    Nat.find h + 1
  else
    1

/-- Unfolding lemma for `poissonRaceIndex`. -/
theorem poissonRaceIndex_def (Q P : PMF X) (X : ℕ → Ω → X) (T : ℕ → Ω → ℝ≥0) (ω : Ω) :
    poissonRaceIndex Q P X T ω = by
      classical
      exact if h : ∃ n : ℕ, scaledArrival Q P X T n ω = ⨅ m : ℕ, scaledArrival Q P X T m ω then
        Nat.find h + 1
      else
        1 := by
  unfold poissonRaceIndex
  rfl

/-- `poissonRaceIndex` is always at least `1`. -/
theorem one_le_poissonRaceIndex (Q P : PMF X) (X : ℕ → Ω → X) (T : ℕ → Ω → ℝ≥0) (ω : Ω) :
    1 ≤ poissonRaceIndex Q P X T ω := by
  classical
  rw [poissonRaceIndex_def]
  split_ifs <;> omega

end PoissonRaceDefinitions

end Papers.arxiv_2608_26996
