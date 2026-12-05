module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Core Definitions and Information-Theoretic Bounds for Average Mixing Time Lower Bounds

Core definitions and general statistical/information-theoretic lower bounds for estimating the
average mixing time of a stationary finite-state Markov chain from a single trajectory:
* $\beta$-mixing coefficient `betaMixingCoeff`, average mixing time `averageMixingTime`,
  uniform ergodicity `isUniformlyErgodicMatrix`, and multiplicative tolerance band
  `toleranceBand`;
* stationary $s$-step joint transition law `stationaryPairLaw`, lag-$s$ effective support
  `lagEffectiveSupport`, and effective-support envelope `effectiveSupportEnvelope`;
* stationary $m$-step trajectory law `trajectoryLaw` on `Fin m → S` with its explicit product
  formula `trajectoryLaw_singleton`, and randomized estimator failure probability
  `estimatorFailureProb`;
* Bernoulli Kullback–Leibler divergence `bernoulliKL`, Rademacher KL upper bound
  `bernoulliKL_rademacher_le`, confidence log refinement `lem_confidence_log_refinement`,
  Markov trajectory KL chain rule `toReal_klDiv_trajectoryLaw_le`, and two-point
  Bretagnolle–Huber and Le Cam estimator lower bounds.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. $\beta$-mixing coefficient, average mixing time, and tolerance band -/

section AverageMixing

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The $\beta$-mixing coefficient at lag $t$ of a finite-state transition matrix $P$ with
respect to a distribution $\pi$:
$\beta(t) = \sum_{x \in S} \pi(x) \|P^t(x, \cdot) - \pi\|_{\mathrm{TV}}$. -/
noncomputable def betaMixingCoeff (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ℝ :=
  ∑ x : S, π x * tvDistVec ((P ^ t) x) π

lemma betaMixingCoeff_def (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    betaMixingCoeff P π t = ∑ x : S, π x * tvDistVec ((P ^ t) x) π := by
  rw [betaMixingCoeff]

lemma betaMixingCoeff_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (P : Matrix S S ℝ) (t : ℕ) :
    0 ≤ betaMixingCoeff P π t := by
  rw [betaMixingCoeff_def]
  exact sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (tvDistVec_nonneg _ _)

/-- The $\beta$-mixing coefficient is bounded above by the worst-case TV distance `maxTvDist`. -/
theorem betaMixingCoeff_le_maxTvDist (P : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π)
    (t : ℕ) : betaMixingCoeff P π t ≤ P.maxTvDist π t := by
  have : Nonempty S := hπ.nonempty
  rw [betaMixingCoeff_def, Matrix.maxTvDist_eq_sup']
  set M := univ.sup' univ_nonempty (fun x : S ↦ tvDistVec ((P ^ t) x) π)
  calc ∑ x : S, π x * tvDistVec ((P ^ t) x) π
      ≤ ∑ x : S, π x * M := sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (le_sup' (f := fun y : S ↦ tvDistVec ((P ^ t) y) π)
          (mem_univ x)) (hπ.nonneg x)
    _ = M := by rw [← sum_mul, hπ.sum_eq_one, one_mul]

/-- The $\beta$-mixing coefficient is bounded above by `mixingDist`. -/
theorem betaMixingCoeff_le_mixingDist (P : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π)
    (t : ℕ) : betaMixingCoeff P π t ≤ mixingDist P π t := by
  rw [betaMixingCoeff_def]
  calc ∑ x : S, π x * tvDistVec ((P ^ t) x) π
      ≤ ∑ x : S, π x * mixingDist P π t := sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (tvDistVec_pow_le_mixingDist P π t x) (hπ.nonneg x)
    _ = mixingDist P π t := by rw [← sum_mul, hπ.sum_eq_one, one_mul]

/-- For a stochastic matrix $P$ and probability distribution $\pi$, $\beta(t) \le 1$. -/
theorem betaMixingCoeff_le_one {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hπ : IsProbDist π) (t : ℕ) : betaMixingCoeff P π t ≤ 1 := by
  rw [betaMixingCoeff_def]
  have hPt := hP.pow t
  calc ∑ x : S, π x * tvDistVec ((P ^ t) x) π
      ≤ ∑ x : S, π x * 1 := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (tvDistVec_le_one ⟨hPt.nonneg x, hPt.row_sum x⟩ hπ) (hπ.nonneg x)
    _ = 1 := by rw [← sum_mul, hπ.sum_eq_one, one_mul]

private lemma tvDistVec_row_pow_succ_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (x : S) (t : ℕ) :
    tvDistVec ((P ^ (t + 1)) x) π ≤ ∑ y : S, P x y * tvDistVec ((P ^ t) y) π := by
  rw [tvDistVec_apply]
  have hrow (z : S) : (P ^ (t + 1)) x z - π z =
      ∑ y : S, P x y * ((P ^ t) y z - π z) := by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hP.row_sum x, one_mul]
  calc (1 / 2 : ℝ) * ∑ z : S, |(P ^ (t + 1)) x z - π z|
      ≤ (1 / 2 : ℝ) * ∑ z : S, ∑ y : S, |P x y * ((P ^ t) y z - π z)| := by
        simp_rw [hrow]; gcongr with z; exact abs_sum_le_sum_abs _ _
    _ = ∑ y : S, P x y * tvDistVec ((P ^ t) y) π := by
        simp_rw [abs_mul, abs_of_nonneg (hP.nonneg _ _)]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [tvDistVec_apply, ← mul_sum]; ring

/-- For a stationary stochastic chain $(P, \pi)$, $t \mapsto \beta(t)$ is antitone. -/
theorem betaMixingCoeff_antitone {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ : IsStationaryMeasure P π) :
    Antitone (betaMixingCoeff P π) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [betaMixingCoeff_def, betaMixingCoeff_def]
  calc ∑ x : S, π x * tvDistVec ((P ^ (t + 1)) x) π
      ≤ ∑ x : S, π x * ∑ y : S, P x y * tvDistVec ((P ^ t) y) π :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (tvDistVec_row_pow_succ_le hP x t)
          (hπ_nonneg x)
    _ = ∑ y : S, (∑ x : S, π x * P x y) * tvDistVec ((P ^ t) y) π := by
        simp_rw [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sum_mul]; refine sum_congr rfl fun x _ ↦ by ring
    _ = ∑ y : S, π y * tvDistVec ((P ^ t) y) π := by
        refine sum_congr rfl fun y _ ↦ ?_
        have hstat_y : ∑ x : S, π x * P x y = π y := by
          simpa [Matrix.vecMul, dotProduct] using congr_fun ((isStationaryMeasure_iff P π).mp hπ) y
        rw [hstat_y]

/-- The average mixing time $t_{\mathrm{mix}}^\sharp(\varepsilon) = \inf \{t \in \mathbb{N} :
\beta(t) \le \varepsilon\}$. -/
noncomputable def averageMixingTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | betaMixingCoeff P π t ≤ ε}

lemma averageMixingTime_def (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    averageMixingTime P π ε = sInf {t : ℕ | betaMixingCoeff P π t ≤ ε} := by
  rw [averageMixingTime]

lemma averageMixingTime_le_of_le {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} {t : ℕ}
    (ht : betaMixingCoeff P π t ≤ ε) : averageMixingTime P π ε ≤ t := by
  rw [averageMixingTime_def]
  exact Nat.sInf_le ht

/-- Guarded attainment for `averageMixingTime`. -/
theorem betaMixingCoeff_averageMixingTime_le {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (h : ∃ t : ℕ, betaMixingCoeff P π t ≤ ε) :
    betaMixingCoeff P π (averageMixingTime P π ε) ≤ ε := by
  rw [averageMixingTime_def]
  exact Nat.sInf_mem (show {t : ℕ | betaMixingCoeff P π t ≤ ε}.Nonempty from h)

/-- The average mixing time never exceeds the worst-case mixing time. -/
theorem averageMixingTime_le_mixingTime (P : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π)
    {ε : ℝ} (h : ∃ t : ℕ, P.maxTvDist π t ≤ ε) :
    averageMixingTime P π ε ≤ P.mixingTime π ε :=
  averageMixingTime_le_of_le
    ((betaMixingCoeff_le_maxTvDist P hπ _).trans (Matrix.maxTvDist_mixingTime_le h))

/-- Monotonicity of `averageMixingTime` in the threshold $\varepsilon$. -/
theorem averageMixingTime_antitone_eps {P : Matrix S S ℝ} {π : S → ℝ} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (h : ∃ t : ℕ, betaMixingCoeff P π t ≤ ε₁) :
    averageMixingTime P π ε₂ ≤ averageMixingTime P π ε₁ :=
  averageMixingTime_le_of_le ((betaMixingCoeff_averageMixingTime_le h).trans hε)

/-- A finite-state matrix $P$ is uniformly ergodic if it is row-stochastic and has Dobrushin
contraction coefficient `pairwiseMixingDist P t < 1` at some positive lag $t > 0$. -/
def isUniformlyErgodicMatrix (P : Matrix S S ℝ) : Prop :=
  IsStochasticMatrix P ∧ ∃ t : ℕ, 0 < t ∧ pairwiseMixingDist P t < 1

lemma isUniformlyErgodicMatrix_def (P : Matrix S S ℝ) :
    isUniformlyErgodicMatrix P =
      (IsStochasticMatrix P ∧ ∃ t : ℕ, 0 < t ∧ pairwiseMixingDist P t < 1) := by
  rw [isUniformlyErgodicMatrix]

@[simp, grind =]
lemma isUniformlyErgodicMatrix_iff (P : Matrix S S ℝ) :
    isUniformlyErgodicMatrix P ↔
      IsStochasticMatrix P ∧ ∃ t : ℕ, 0 < t ∧ pairwiseMixingDist P t < 1 := by
  rw [isUniformlyErgodicMatrix_def]

/-- Every primitive stochastic matrix on a nonempty finite state space is uniformly ergodic. -/
theorem isUniformlyErgodicMatrix_of_isPrimitive [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) : isUniformlyErgodicMatrix P := by
  rw [isUniformlyErgodicMatrix_iff]
  refine ⟨hP, ?_⟩
  obtain ⟨t, ht, hpos⟩ := hPrim.exists_pos_pow
  refine ⟨t, ht, ?_⟩
  have hPt := hP.pow t
  have hpair_lt (x y : S) : tvDistVec ((P ^ t) x) ((P ^ t) y) < 1 := by
    rw [tvDistVec_eq_one_sub_sum_min (hPt.row_sum x) (hPt.row_sum y)]
    have hz₀ : 0 < min ((P ^ t) x (Classical.arbitrary S)) ((P ^ t) y (Classical.arbitrary S)) :=
      lt_min (hpos x _) (hpos y _)
    have hsum_pos : 0 < ∑ z : S, min ((P ^ t) x z) ((P ^ t) y z) :=
      lt_of_lt_of_le hz₀ (single_le_sum
        (fun z _ ↦ le_min (hPt.nonneg x z) (hPt.nonneg y z)) (mem_univ _))
    linarith
  set M := univ.sup' univ_nonempty
    (fun p : S × S ↦ tvDistVec ((P ^ t) p.1) ((P ^ t) p.2))
  have hM0 : 0 ≤ M := (tvDistVec_nonneg _ _).trans
    (le_sup' (f := fun p : S × S ↦ tvDistVec ((P ^ t) p.1) ((P ^ t) p.2))
      (mem_univ (Classical.arbitrary S, Classical.arbitrary S)))
  have hM1 : M < 1 := (sup'_lt_iff univ_nonempty).mpr fun p _ ↦ hpair_lt p.1 p.2
  exact ((pairwiseMixingDist_le_iff hM0).mpr fun x y ↦
    le_sup' (f := fun p : S × S ↦ tvDistVec ((P ^ t) p.1) ((P ^ t) p.2))
      (mem_univ (x, y))).trans_lt hM1

/-- Uniformly ergodic chains converge in worst-case total variation distance. -/
theorem isUniformlyErgodicMatrix.exists_maxTvDist_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hUE : isUniformlyErgodicMatrix P) (hπ : IsStationaryMeasure P π)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, P.maxTvDist π t ≤ ε := by
  obtain ⟨hP, t₀, _, hd⟩ := (isUniformlyErgodicMatrix_iff P).mp hUE
  set d := pairwiseMixingDist P t₀
  have hd0 : 0 ≤ d := pairwiseMixingDist_nonneg P t₀
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd)) ε hε
  refine ⟨k * t₀, ?_⟩
  have hdk : d ^ k ≤ ε := by
    have h := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hd0 k)] at h
    exact h.le
  calc P.maxTvDist π (k * t₀)
      ≤ mixingDist P π (k * t₀) := by
        have : Nonempty S := hπ_prob.nonempty
        rw [Matrix.maxTvDist_eq_sup']
        exact sup'_le _ _ fun x _ ↦ tvDistVec_pow_le_mixingDist P π (k * t₀) x
    _ ≤ pairwiseMixingDist P (k * t₀) :=
        mixingDist_le_pairwiseMixingDist hπ_prob.nonneg hπ_prob.sum_eq_one
          (fun v ↦ congr_fun ((isStationaryMeasure_iff P π).mp hπ) v) (k * t₀)
    _ ≤ d ^ k := pairwiseMixingDist_mul_le_pow hP.nonneg hP.row_sum k t₀
    _ ≤ ε := hdk

/-- Uniformly ergodic chains have well-defined finite average mixing times
for every $\varepsilon > 0$. -/
theorem isUniformlyErgodicMatrix.exists_betaMixingCoeff_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hUE : isUniformlyErgodicMatrix P) (hπ : IsStationaryMeasure P π)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, betaMixingCoeff P π t ≤ ε := by
  obtain ⟨t, ht⟩ := hUE.exists_maxTvDist_le hπ hπ_prob hε
  exact ⟨t, (betaMixingCoeff_le_maxTvDist P hπ_prob t).trans ht⟩

/-- Multiplicative tolerance band $I_P(\xi, \varepsilon) =
[t_{\mathrm{mix}}^\sharp(\xi(1 + \varepsilon)), t_{\mathrm{mix}}^\sharp(\xi(1 - \varepsilon))]$. -/
noncomputable def toleranceBand (P : Matrix S S ℝ) (π : S → ℝ) (ξ ε : ℝ) : Set ℕ :=
  Set.Icc (averageMixingTime P π (ξ * (1 + ε))) (averageMixingTime P π (ξ * (1 - ε)))

lemma toleranceBand_def (P : Matrix S S ℝ) (π : S → ℝ) (ξ ε : ℝ) :
    toleranceBand P π ξ ε =
      Set.Icc (averageMixingTime P π (ξ * (1 + ε))) (averageMixingTime P π (ξ * (1 - ε))) := by
  rw [toleranceBand]

@[simp, grind =]
lemma mem_toleranceBand_iff {P : Matrix S S ℝ} {π : S → ℝ} {ξ ε : ℝ} {t : ℕ} :
    t ∈ toleranceBand P π ξ ε ↔
      averageMixingTime P π (ξ * (1 + ε)) ≤ t ∧ t ≤ averageMixingTime P π (ξ * (1 - ε)) := by
  rw [toleranceBand_def, Set.mem_Icc]

end AverageMixing

/-! ### 2. Stationary $s$-step pair law and effective-support functional -/

section EffectiveSupport

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Stationary $s$-step joint pair law $Q_P^{(s)}(x, y) = \pi(x) P^s(x, y)$. -/
def stationaryPairLaw (P : Matrix S S ℝ) (π : S → ℝ) (s : ℕ) (x y : S) : ℝ :=
  π x * (P ^ s) x y

lemma stationaryPairLaw_def (P : Matrix S S ℝ) (π : S → ℝ) (s : ℕ) (x y : S) :
    stationaryPairLaw P π s x y = π x * (P ^ s) x y := by
  rw [stationaryPairLaw]

@[simp, grind =]
lemma stationaryPairLaw_apply (P : Matrix S S ℝ) (π : S → ℝ) (s : ℕ) (x y : S) :
    stationaryPairLaw P π s x y = π x * (P ^ s) x y := by
  rw [stationaryPairLaw_def]

lemma stationaryPairLaw_nonneg {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hπ : ∀ x, 0 ≤ π x) (s : ℕ) (x y : S) : 0 ≤ stationaryPairLaw P π s x y := by
  rw [stationaryPairLaw_apply]
  exact mul_nonneg (hπ x) ((hP.pow s).nonneg x y)

/-- Lag-$s$ effective support $\mathcal{J}_\infty^{(s)}(P) =
\left(\sum_{x, y} \sqrt{Q_P^{(s)}(x, y)}\right)^2$. -/
noncomputable def lagEffectiveSupport (P : Matrix S S ℝ) (π : S → ℝ) (s : ℕ) : ℝ :=
  (∑ p : S × S, Real.sqrt (stationaryPairLaw P π s p.1 p.2)) ^ 2

lemma lagEffectiveSupport_def (P : Matrix S S ℝ) (π : S → ℝ) (s : ℕ) :
    lagEffectiveSupport P π s = (∑ p : S × S, Real.sqrt (stationaryPairLaw P π s p.1 p.2)) ^ 2 := by
  rw [lagEffectiveSupport]

lemma lagEffectiveSupport_nonneg (P : Matrix S S ℝ) (π : S → ℝ) (s : ℕ) :
    0 ≤ lagEffectiveSupport P π s := by
  rw [lagEffectiveSupport_def]
  exact sq_nonneg _

/-- Effective-support envelope $\mathcal{J}_{\infty, \mathrm{env}}(P) =
\sup_{1 \le s \le t_{\mathrm{mix}}^\sharp(\xi(1-\varepsilon))} \mathcal{J}_\infty^{(s)}(P)$. -/
noncomputable def effectiveSupportEnvelope (P : Matrix S S ℝ) (π : S → ℝ) (ξ ε : ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ s : ℕ, 1 ≤ s ∧
    s ≤ averageMixingTime P π (ξ * (1 - ε)) ∧ r = lagEffectiveSupport P π s})

lemma effectiveSupportEnvelope_def (P : Matrix S S ℝ) (π : S → ℝ) (ξ ε : ℝ) :
    effectiveSupportEnvelope P π ξ ε = sSup (insert (0 : ℝ) {r : ℝ | ∃ s : ℕ, 1 ≤ s ∧
      s ≤ averageMixingTime P π (ξ * (1 - ε)) ∧ r = lagEffectiveSupport P π s}) := by
  rw [effectiveSupportEnvelope]

private lemma effectiveSupportEnvelope_bddAbove (P : Matrix S S ℝ) (π : S → ℝ) (ξ ε : ℝ) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ s : ℕ, 1 ≤ s ∧
      s ≤ averageMixingTime P π (ξ * (1 - ε)) ∧ r = lagEffectiveSupport P π s}) := by
  refine BddAbove.insert 0 ?_
  have hfin : (Set.Icc 1 (averageMixingTime P π (ξ * (1 - ε)))).Finite := Set.finite_Icc _ _
  refine (hfin.image (lagEffectiveSupport P π)).bddAbove.mono ?_
  rintro r ⟨s, hs1, hs2, rfl⟩
  exact ⟨s, ⟨hs1, hs2⟩, rfl⟩

lemma effectiveSupportEnvelope_nonneg (P : Matrix S S ℝ) (π : S → ℝ) (ξ ε : ℝ) :
    0 ≤ effectiveSupportEnvelope P π ξ ε := by
  rw [effectiveSupportEnvelope_def]
  exact le_csSup (effectiveSupportEnvelope_bddAbove P π ξ ε) (Set.mem_insert 0 _)

/-- Every lag $s \in [1, t_{\mathrm{mix}}^\sharp(\xi(1-\varepsilon))]$ has effective support bounded
by `effectiveSupportEnvelope`. -/
theorem lagEffectiveSupport_le_effectiveSupportEnvelope (P : Matrix S S ℝ) (π : S → ℝ)
    (ξ ε : ℝ) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ averageMixingTime P π (ξ * (1 - ε))) :
    lagEffectiveSupport P π s ≤ effectiveSupportEnvelope P π ξ ε := by
  rw [effectiveSupportEnvelope_def]
  exact le_csSup (effectiveSupportEnvelope_bddAbove P π ξ ε)
    (Set.mem_insert_of_mem _ ⟨s, hs1, hs2, rfl⟩)

end EffectiveSupport

/-! ### 3. Trajectory law $\mathbb{P}_P^{(m)}$ and estimator failure probability -/

section TrajectoryLaw

variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

private noncomputable def toRowStochasticNNReal (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) : Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun x y ↦ Real.toNNReal (P x y),
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun x ↦ by
      simp only [Matrix.of_apply]
      rw [← Real.toNNReal_sum_of_nonneg (fun y _ ↦ hP.nonneg x y), hP.row_sum x,
        Real.toNNReal_one]⟩⟩

private noncomputable def toMarkovKernel (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) : Kernel S S :=
  Matrix.rowStochastic.toKernel (toRowStochasticNNReal P hP)

private instance (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) :
    IsMarkovKernel (toMarkovKernel P hP) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

private lemma toMarkovKernel_apply_singleton (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) (x y : S) :
    toMarkovKernel P hP x {y} = ENNReal.ofReal (P x y) := by
  simp only [toMarkovKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    toRowStochasticNNReal, Matrix.of_apply]
  rfl

/-- The $m$-step trajectory law $\mathbb{P}_P^{(m)}$ on `Fin m → S` started from $\pi$. -/
noncomputable def trajectoryLaw (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (π : S → ℝ) (hπ : IsProbDist π) (m : ℕ) : Measure (Fin m → S) :=
  TauCeti.Probability.prefixLaw
    (TauCeti.Probability.markovChainLaw hπ.toPMF.toMeasure (toMarkovKernel P hP))
    (fun i x ↦ x i) m

instance instIsProbabilityMeasureTrajectoryLaw (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (π : S → ℝ) (hπ : IsProbDist π) (m : ℕ) :
    IsProbabilityMeasure (trajectoryLaw P hP π hπ m) := by
  refine ⟨?_⟩
  rw [trajectoryLaw, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

/-- Explicit singleton cylinder mass formula for $\mathbb{P}_P^{(m)}$ when $m \ge 1$. -/
theorem trajectoryLaw_singleton (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (π : S → ℝ) (hπ : IsProbDist π) {m : ℕ} (hm : 1 ≤ m) (w : Fin m → S) :
    trajectoryLaw P hP π hπ m {w} =
      ENNReal.ofReal (π (w ⟨0, hm⟩) *
        ∏ i : Fin (m - 1), P (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [trajectoryLaw, Measure.markovChainLaw_prefixLaw_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hπ.toPMF_apply]
  simp only [toMarkovKernel_apply_singleton]
  rw [ENNReal.ofReal_mul (hπ.nonneg _), ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hP.nonneg _ _)]
  rfl

/-- Real-valued singleton mass formula for $\mathbb{P}_P^{(m)}$ when $m \ge 1$. -/
theorem trajectoryLaw_real_singleton (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (π : S → ℝ) (hπ : IsProbDist π) {m : ℕ} (hm : 1 ≤ m) (w : Fin m → S) :
    (trajectoryLaw P hP π hπ m).real {w} =
      π (w ⟨0, hm⟩) *
        ∏ i : Fin (m - 1), P (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) := by
  rw [Measure.real, trajectoryLaw_singleton P hP π hπ hm w,
    ENNReal.toReal_ofReal (mul_nonneg (hπ.nonneg _) (prod_nonneg fun _ _ ↦ hP.nonneg _ _))]

/-- Failure probability $\mathbb{P}_P^{(m)}(\widehat{t}_m^\sharp \notin I_P(\xi, \varepsilon))$
of a randomized $\mathbb{N}$-valued estimator kernel `est` on `Fin m → S`. -/
noncomputable def estimatorFailureProb (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (π : S → ℝ) (hπ : IsProbDist π) (m : ℕ) (ξ ε : ℝ)
    (est : Kernel (Fin m → S) ℕ) : ℝ :=
  ((est ∘ₘ trajectoryLaw P hP π hπ m) (toleranceBand P π ξ ε)ᶜ).toReal

lemma estimatorFailureProb_def (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (π : S → ℝ) (hπ : IsProbDist π) (m : ℕ) (ξ ε : ℝ)
    (est : Kernel (Fin m → S) ℕ) :
    estimatorFailureProb P hP π hπ m ξ ε est =
      ((est ∘ₘ trajectoryLaw P hP π hπ m) (toleranceBand P π ξ ε)ᶜ).toReal := by
  rw [estimatorFailureProb]

lemma estimatorFailureProb_nonneg (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (π : S → ℝ) (hπ : IsProbDist π) (m : ℕ) (ξ ε : ℝ)
    (est : Kernel (Fin m → S) ℕ) :
    0 ≤ estimatorFailureProb P hP π hπ m ξ ε est := by
  rw [estimatorFailureProb_def]
  exact ENNReal.toReal_nonneg

private lemma measureReal_le_one_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  have h1 : (μ s).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ s))
  simp only [measure_univ, ENNReal.toReal_one] at h1
  exact h1

private lemma measureReal_compl_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  have hsum : μ.real s + μ.real sᶜ = 1 := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ),
      measure_add_measure_compl hs, measure_univ, ENNReal.toReal_one]
  linarith

lemma estimatorFailureProb_le_one (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (π : S → ℝ) (hπ : IsProbDist π) (m : ℕ) (ξ ε : ℝ)
    (est : Kernel (Fin m → S) ℕ) [IsMarkovKernel est] :
    estimatorFailureProb P hP π hπ m ξ ε est ≤ 1 := by
  rw [estimatorFailureProb_def]
  exact measureReal_le_one_of_isProbabilityMeasure _ _

/-- Complement identity relating acceptance probability and failure probability. -/
theorem one_sub_measureReal_toleranceBand_eq (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (π : S → ℝ) (hπ : IsProbDist π) (m : ℕ) (ξ ε : ℝ)
    (est : Kernel (Fin m → S) ℕ) [IsMarkovKernel est] :
    1 - (est ∘ₘ trajectoryLaw P hP π hπ m).real (toleranceBand P π ξ ε) =
      estimatorFailureProb P hP π hπ m ξ ε est := by
  rw [estimatorFailureProb_def]
  have h := measureReal_compl_of_isProbabilityMeasure
    (est ∘ₘ trajectoryLaw P hP π hπ m) (MeasurableSet.of_discrete (s := toleranceBand P π ξ ε))
  rw [Measure.real] at h
  linarith

end TrajectoryLaw

/-! ### 4. Bernoulli KL divergence, Rademacher KL bound, and log refinement -/

section BernoulliKL

/-- Scalar Bernoulli Kullback–Leibler divergence $d_{\mathrm{KL}}(p \| q) =
p \log(p/q) + (1-p)\log((1-p)/(1-q))$ with the standard $0 \log 0 = 0$ convention. -/
noncomputable def bernoulliKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

lemma bernoulliKL_def (p q : ℝ) :
    bernoulliKL p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  rw [bernoulliKL]

@[simp, grind =]
lemma bernoulliKL_apply (p q : ℝ) :
    bernoulliKL p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  rw [bernoulliKL_def]

lemma bernoulliKL_self (p : ℝ) : bernoulliKL p p = 0 := by
  simp [bernoulliKL_apply]

/-- Upper bound on the Kullback–Leibler divergence between Rademacher($u$) and Rademacher($v$)
laws: $d_{\mathrm{KL}}(\frac{1+u}{2} \| \frac{1+v}{2}) \le \frac{(u-v)^2}{1-v^2}$ for
$u \in [-1, 1]$ and $v \in (-1, 1)$. -/
theorem bernoulliKL_rademacher_le {u v : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1)
    (hv0 : -1 < v) (hv1 : v < 1) :
    bernoulliKL ((1 + u) / 2) ((1 + v) / 2) ≤ (u - v) ^ 2 / (1 - v ^ 2) := by
  rw [bernoulliKL_apply]
  have h1v_pos : 0 < 1 + v := by linarith
  have h1mv_pos : 0 < 1 - v := by linarith
  have hq_pos : 0 < (1 + v) / 2 := by linarith
  have h1mq_eq : 1 - (1 + v) / 2 = (1 - v) / 2 := by ring
  have h1mp_eq : 1 - (1 + u) / 2 = (1 - u) / 2 := by ring
  rw [h1mp_eq, h1mq_eq]
  have hterm1 : (1 + u) / 2 * Real.log (((1 + u) / 2) / ((1 + v) / 2)) ≤
      (1 + u) / 2 * (((1 + u) / 2) / ((1 + v) / 2) - 1) := by
    rcases eq_or_lt_of_le hu0 with rfl | hu0'
    · simp
    · have hp_pos : 0 < (1 + u) / 2 := by linarith
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)) hp_pos.le
  have hterm2 : (1 - u) / 2 * Real.log (((1 - u) / 2) / ((1 - v) / 2)) ≤
      (1 - u) / 2 * (((1 - u) / 2) / ((1 - v) / 2) - 1) := by
    rcases eq_or_lt_of_le hu1 with rfl | hu1'
    · simp
    · have h1mp_pos : 0 < (1 - u) / 2 := by linarith
      have h1mq_pos : 0 < (1 - v) / 2 := by linarith
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos h1mp_pos h1mq_pos)) h1mp_pos.le
  have hid : (1 + u) / 2 * (((1 + u) / 2) / ((1 + v) / 2) - 1) +
      (1 - u) / 2 * (((1 - u) / 2) / ((1 - v) / 2) - 1) = (u - v) ^ 2 / (1 - v ^ 2) := by
    have hv1' : 1 + v ≠ 0 := h1v_pos.ne'
    have hv2' : 1 - v ≠ 0 := h1mv_pos.ne'
    have hv3' : 1 - v ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  linarith

/-- Confidence log refinement: for $0 < \delta \le 1/16$,
$\frac{1}{3} \log(4/\delta) \le \log(1/(4\delta))$. -/
theorem lem_confidence_log_refinement {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) :
    (1 / 3 : ℝ) * Real.log (4 / δ) ≤ Real.log (1 / (4 * δ)) := by
  have hpos1 : 0 < 4 / δ := div_pos (by norm_num) hδ0
  have hpos2 : 0 < 1 / (4 * δ) := div_pos (by norm_num) (mul_pos (by norm_num) hδ0)
  have hle : 4 / δ ≤ (1 / (4 * δ)) ^ 3 := by
    rw [div_pow, one_pow, div_le_div_iff₀ hδ0 (pow_pos (mul_pos (by norm_num) hδ0) 3)]
    nlinarith [sq_nonneg δ]
  have hlog := Real.log_le_log hpos1 hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

end BernoulliKL

/-! ### 5. Markov trajectory KL chain rule -/

section TrajectoryKL

section PathWeights

private def snocFunEquiv (S : Type*) (n : ℕ) : (Fin (n + 1) → S) × S ≃ (Fin (n + 2) → S) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last (n + 1)))
  left_inv p := by
    ext <;> simp
  right_inv w := Fin.snoc_init_self w

private def chainPathWeight {S : Type*} (P : Matrix S S ℝ) (π : S → ℝ) :
    ∀ {n : ℕ}, (Fin (n + 1) → S) → ℝ
  | 0, w => π (w 0)
  | n + 1, w => chainPathWeight P π (Fin.init w) *
      P (w (Fin.last n).castSucc) (w (Fin.last n).succ)

private lemma chainPathWeight_eq_prod {S : Type*} (P : Matrix S S ℝ) (π : S → ℝ) :
    ∀ (n : ℕ) (w : Fin (n + 1) → S),
      chainPathWeight P π w = π (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ)
  | 0, w => by simp [chainPathWeight]
  | n + 1, w => by
    rw [chainPathWeight, chainPathWeight_eq_prod P π n (Fin.init w), Fin.prod_univ_castSucc,
      ← mul_assoc]
    rfl

private lemma chainPathWeight_snoc {S : Type*} (P : Matrix S S ℝ) (π : S → ℝ) (n : ℕ)
    (u : Fin (n + 1) → S) (z : S) :
    chainPathWeight P π (Fin.snoc u z) = chainPathWeight P π u * P (u (Fin.last n)) z := by
  rw [chainPathWeight, Fin.init_snoc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

private lemma chainPathWeight_sum_last {S : Type*} [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : IsStationaryMeasure P π) :
    ∀ (n : ℕ) (f : S → ℝ),
      ∑ w : Fin (n + 1) → S, chainPathWeight P π w * f (w (Fin.last n)) =
        ∑ x : S, π x * f x
  | 0, f => by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun w ↦ ?_
    simp [chainPathWeight]
  | n + 1, f => by
    rw [← Equiv.sum_comp (snocFunEquiv S n), Fintype.sum_prod_type]
    have hstep (p : (Fin (n + 1) → S) × S) :
        chainPathWeight P π (snocFunEquiv S n p) * f (snocFunEquiv S n p (Fin.last (n + 1))) =
          chainPathWeight P π p.1 * (P (p.1 (Fin.last n)) p.2 * f p.2) := by
      simp only [snocFunEquiv, Equiv.coe_fn_mk, chainPathWeight_snoc, Fin.snoc_last, mul_assoc]
    simp_rw [hstep]
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [chainPathWeight_sum_last hπ n (fun x ↦ P x z * f z)]
    have hstat_z : ∑ x : S, π x * P x z = π z := by
      simpa [Matrix.vecMul, dotProduct] using congr_fun ((isStationaryMeasure_iff P π).mp hπ) z
    calc ∑ x : S, π x * (P x z * f z)
        = (∑ x : S, π x * P x z) * f z := by
            rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = π z * f z := by rw [hstat_z]

private lemma chainPathWeight_sum_edge {S : Type*} [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryMeasure P π) :
    ∀ (n : ℕ) (i : Fin n) (g : S × S → ℝ),
      ∑ w : Fin (n + 1) → S, chainPathWeight P π w * g (w i.castSucc, w i.succ) =
        ∑ x : S, ∑ y : S, π x * P x y * g (x, y)
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, g => by
    rw [← Equiv.sum_comp (snocFunEquiv S n), Fintype.sum_prod_type]
    refine Fin.lastCases ?_ ?_ i
    · have hstep (p : (Fin (n + 1) → S) × S) :
          chainPathWeight P π (snocFunEquiv S n p) *
              g (snocFunEquiv S n p (Fin.last n).castSucc,
                snocFunEquiv S n p (Fin.last n).succ) =
            chainPathWeight P π p.1 * (P (p.1 (Fin.last n)) p.2 * g (p.1 (Fin.last n), p.2)) := by
        simp only [snocFunEquiv, Equiv.coe_fn_mk, chainPathWeight_snoc, Fin.snoc_castSucc,
          Fin.succ_last, Fin.snoc_last, mul_assoc]
      simp_rw [hstep, ← mul_sum]
      rw [chainPathWeight_sum_last hπ n (fun x ↦ ∑ y : S, P x y * g (x, y))]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ by ring
    · intro j
      have hstep (p : (Fin (n + 1) → S) × S) :
          chainPathWeight P π (snocFunEquiv S n p) *
              g (snocFunEquiv S n p j.castSucc.castSucc, snocFunEquiv S n p j.castSucc.succ) =
            (chainPathWeight P π p.1 * g (p.1 j.castSucc, p.1 j.succ)) *
              P (p.1 (Fin.last n)) p.2 := by
        simp only [snocFunEquiv, Equiv.coe_fn_mk, chainPathWeight_snoc, Fin.snoc_castSucc,
          ← Fin.castSucc_succ]
        ring
      simp_rw [hstep, ← mul_sum, hP.row_sum, mul_one]
      exact chainPathWeight_sum_edge hP hπ n j g

end PathWeights

section MeasureKL

variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma trajectoryLaw_ac_of_zeros {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    {π : S → ℝ} (hπ : IsProbDist π)
    (hPQ : ∀ x y : S, Q x y = 0 → P x y = 0) {m : ℕ} (hm : 1 ≤ m) :
    trajectoryLaw P hP π hπ m ≪ trajectoryLaw Q hQ π hπ m := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
  refine sum_eq_zero fun w hw ↦ ?_
  have hQw : trajectoryLaw Q hQ π hπ m {w} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hw)) hs
  rw [trajectoryLaw_singleton Q hQ π hπ hm w, ENNReal.ofReal_eq_zero] at hQw
  rw [trajectoryLaw_singleton P hP π hπ hm w, ENNReal.ofReal_eq_zero]
  have hQeq0 : π (w ⟨0, hm⟩) *
      ∏ i : Fin (m - 1), Q (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) = 0 :=
    le_antisymm hQw (mul_nonneg (hπ.nonneg _) (prod_nonneg fun _ _ ↦ hQ.nonneg _ _))
  rcases mul_eq_zero.mp hQeq0 with hπ0 | hprod0
  · simp [hπ0]
  · obtain ⟨i, _, hi0⟩ := prod_eq_zero_iff.mp hprod0
    have hPi0 : P (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) = 0 := hPQ _ _ hi0
    have hPprod0 : ∏ j : Fin (m - 1), P (w ⟨j.1, by omega⟩) (w ⟨j.1 + 1, by omega⟩) = 0 :=
      prod_eq_zero (mem_univ i) hPi0
    simp [hPprod0]

/-- Finiteness of trajectory KL divergence when `Q x y = 0 → P x y = 0` and $m \ge 1$. -/
theorem klDiv_trajectoryLaw_ne_top {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    {π : S → ℝ} (hπ : IsProbDist π)
    (hPQ : ∀ x y : S, Q x y = 0 → P x y = 0) {m : ℕ} (hm : 1 ≤ m) :
    InformationTheory.klDiv (trajectoryLaw P hP π hπ m) (trajectoryLaw Q hQ π hπ m) ≠ ⊤ :=
  InformationTheory.klDiv_ne_top (trajectoryLaw_ac_of_zeros hP hQ hπ hPQ hm) Integrable.of_finite

/-- Exact Markov trajectory KL chain rule under shared stationarity:
$D_{\mathrm{KL}}(\mathbb{P}_P^{(m)} \| \mathbb{P}_Q^{(m)}) =
(m - 1) \sum_{x, y \in S} \pi(x) P(x, y) \log \frac{P(x, y)}{Q(x, y)}$. -/
theorem toReal_klDiv_trajectoryLaw_eq {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    {π : S → ℝ} (hπ : IsProbDist π) (hπP : IsStationaryMeasure P π)
    (hPQ : ∀ x y : S, Q x y = 0 → P x y = 0) {m : ℕ} (hm : 1 ≤ m) :
    (InformationTheory.klDiv (trajectoryLaw P hP π hπ m)
      (trajectoryLaw Q hQ π hπ m)).toReal =
      ((m - 1 : ℕ) : ℝ) * ∑ x : S, π x * ∑ y : S, P x y * Real.log (P x y / Q x y) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  set μ := trajectoryLaw P hP π hπ (n + 1)
  set ν := trajectoryLaw Q hQ π hπ (n + 1)
  have hac : μ ≪ ν := trajectoryLaw_ac_of_zeros hP hQ hπ hPQ (by omega)
  have heq_univ : μ Set.univ = ν Set.univ := by simp
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac heq_univ,
    integral_fintype (f := MeasureTheory.llr μ ν) (μ := μ) Integrable.of_finite]
  have hterm (w : Fin (n + 1) → S) :
      μ.real {w} • MeasureTheory.llr μ ν w =
        ∑ i : Fin n, chainPathWeight P π w *
          Real.log (P (w i.castSucc) (w i.succ) / Q (w i.castSucc) (w i.succ)) := by
    simp only [smul_eq_mul]
    have hμw : μ.real {w} = chainPathWeight P π w := by
      rw [trajectoryLaw_real_singleton P hP π hπ (by omega) w, chainPathWeight_eq_prod]
      rfl
    have hνw : ν.real {w} = chainPathWeight Q π w := by
      rw [trajectoryLaw_real_singleton Q hQ π hπ (by omega) w, chainPathWeight_eq_prod]
      rfl
    by_cases hPw : chainPathWeight P π w = 0
    · simp [hμw, hPw]
    · have hνne : ν {w} ≠ 0 := by
        intro h0
        have h1 : μ {w} = 0 := hac h0
        have h2 : μ.real {w} = 0 := by simp [Measure.real, h1]
        exact hPw (hμw ▸ h2)
      rw [Measure.llr_eq_log_real_div_real_singleton μ ν w hνne (measure_ne_top ν _),
        hμw, hνw, chainPathWeight_eq_prod P π n w, chainPathWeight_eq_prod Q π n w]
      have hPw_nonneg : 0 ≤ chainPathWeight P π w := by
        rw [chainPathWeight_eq_prod]
        exact mul_nonneg (hπ.nonneg _) (prod_nonneg fun _ _ ↦ hP.nonneg _ _)
      have hPw_pos : 0 < π (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
        rw [← chainPathWeight_eq_prod]
        exact lt_of_le_of_ne hPw_nonneg (Ne.symm hPw)
      have hπ0_pos : 0 < π (w 0) :=
        pos_of_mul_pos_left hPw_pos (prod_nonneg fun _ _ ↦ hP.nonneg _ _)
      have hPprod_pos : 0 < ∏ i : Fin n, P (w i.castSucc) (w i.succ) :=
        pos_of_mul_pos_right hPw_pos hπ0_pos.le
      have hPi_pos (i : Fin n) : 0 < P (w i.castSucc) (w i.succ) := by
        by_contra! hle
        have h0 : P (w i.castSucc) (w i.succ) = 0 := le_antisymm hle (hP.nonneg _ _)
        have : ∏ j : Fin n, P (w j.castSucc) (w j.succ) = 0 := prod_eq_zero (mem_univ i) h0
        linarith
      have hQi_pos (i : Fin n) : 0 < Q (w i.castSucc) (w i.succ) := by
        by_contra! hle
        have h0 : Q (w i.castSucc) (w i.succ) = 0 := le_antisymm hle (hQ.nonneg _ _)
        exact (hPi_pos i).ne' (hPQ _ _ h0)
      have hprod_div :
          (∏ i : Fin n, P (w i.castSucc) (w i.succ)) /
            (∏ i : Fin n, Q (w i.castSucc) (w i.succ)) =
          ∏ i : Fin n, (P (w i.castSucc) (w i.succ) / Q (w i.castSucc) (w i.succ)) :=
        Eq.symm (Finset.prod_div_distrib (fun i : Fin n ↦ P (w i.castSucc) (w i.succ))
          (fun i : Fin n ↦ Q (w i.castSucc) (w i.succ)))
      have hdiv_eq :
          (π (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ)) /
            (π (w 0) * ∏ i : Fin n, Q (w i.castSucc) (w i.succ)) =
          ∏ i : Fin n, (P (w i.castSucc) (w i.succ) / Q (w i.castSucc) (w i.succ)) := by
        rw [mul_div_mul_left _ _ hπ0_pos.ne', hprod_div]
      rw [hdiv_eq, Real.log_prod fun i _ ↦ (div_pos (hPi_pos i) (hQi_pos i)).ne', mul_sum]
  simp_rw [hterm]
  rw [sum_comm]
  have hedge (i : Fin n) :
      ∑ w : Fin (n + 1) → S, chainPathWeight P π w *
        Real.log (P (w i.castSucc) (w i.succ) / Q (w i.castSucc) (w i.succ)) =
      ∑ x : S, π x * ∑ y : S, P x y * Real.log (P x y / Q x y) := by
    rw [chainPathWeight_sum_edge hP hπP n i (fun p : S × S ↦ Real.log (P p.1 p.2 / Q p.1 p.2))]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ by ring
  simp_rw [hedge, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.succ_sub_one]

/-- Inequality form of the Markov trajectory KL chain rule under shared stationarity. -/
theorem toReal_klDiv_trajectoryLaw_le {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    {π : S → ℝ} (hπ : IsProbDist π) (hπP : IsStationaryMeasure P π)
    (hPQ : ∀ x y : S, Q x y = 0 → P x y = 0) {m : ℕ} (hm : 1 ≤ m) :
    (InformationTheory.klDiv (trajectoryLaw P hP π hπ m)
      (trajectoryLaw Q hQ π hπ m)).toReal ≤
      ((m - 1 : ℕ) : ℝ) * ∑ x : S, π x * ∑ y : S, P x y * Real.log (P x y / Q x y) :=
  (toReal_klDiv_trajectoryLaw_eq hP hQ hπ hπP hPQ hm).le

end MeasureKL

end TrajectoryKL

/-! ### 6. Two-point Bretagnolle–Huber and Le Cam estimator lower bounds -/

section EstimatorLowerBounds

/-- Two-point Bretagnolle–Huber estimator lower bound (`ℝ≥0∞` form, unconditional on finiteness):
if $I_{P_0}(\xi, \varepsilon)$ and $I_{P_1}(\xi, \varepsilon)$ are disjoint and an estimator
achieves failure probability $\le \delta$ ($0 < \delta \le 1/4$) under both chains, then
$\log(1/(4\delta)) \le D_{\mathrm{KL}}(\mathbb{P}_{P_0}^{(m)} \| \mathbb{P}_{P_1}^{(m)})$. -/
theorem ofReal_log_le_klDiv_trajectoryLaw
    {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P₀ P₁ : Matrix S S ℝ} (hP₀ : IsStochasticMatrix P₀) (hP₁ : IsStochasticMatrix P₁)
    {π₀ π₁ : S → ℝ} (hπ₀ : IsProbDist π₀) (hπ₁ : IsProbDist π₁)
    {m : ℕ} {ξ ε δ : ℝ}
    (hdisj : Disjoint (toleranceBand P₀ π₀ ξ ε) (toleranceBand P₁ π₁ ξ ε))
    (est : Kernel (Fin m → S) ℕ) [IsMarkovKernel est]
    (herr₀ : estimatorFailureProb P₀ hP₀ π₀ hπ₀ m ξ ε est ≤ δ)
    (herr₁ : estimatorFailureProb P₁ hP₁ π₁ hπ₁ m ξ ε est ≤ δ) :
    ENNReal.ofReal (Real.log (1 / (4 * δ))) ≤
      InformationTheory.klDiv (trajectoryLaw P₀ hP₀ π₀ hπ₀ m)
        (trajectoryLaw P₁ hP₁ π₁ hπ₁ m) := by
  set μ₀ := trajectoryLaw P₀ hP₀ π₀ hπ₀ m
  set μ₁ := trajectoryLaw P₁ hP₁ π₁ hπ₁ m
  by_cases hfin : InformationTheory.klDiv μ₀ μ₁ = ⊤
  · simp [hfin]
  · set ν₀ := est ∘ₘ μ₀
    set ν₁ := est ∘ₘ μ₁
    have hdpi : InformationTheory.klDiv ν₀ ν₁ ≤ InformationTheory.klDiv μ₀ μ₁ :=
      InformationTheory.klDiv_comp_right_le (μ := μ₀) (ν := μ₁) (κ := est)
    have hfin_ν : InformationTheory.klDiv ν₀ ν₁ ≠ ⊤ := ne_top_of_le_ne_top hfin hdpi
    have hbh := InformationTheory.half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
      hfin_ν (MeasurableSet.of_discrete (s := toleranceBand P₀ π₀ ξ ε))
    have hν₁_le : ν₁.real (toleranceBand P₀ π₀ ξ ε) ≤
        ν₁.real (toleranceBand P₁ π₁ ξ ε)ᶜ :=
      measureReal_mono hdisj.subset_compl_right
    have hsum_le : ν₀.real (toleranceBand P₀ π₀ ξ ε)ᶜ + ν₁.real (toleranceBand P₀ π₀ ξ ε) ≤
        2 * δ := by
      have h0 : ν₀.real (toleranceBand P₀ π₀ ξ ε)ᶜ ≤ δ := herr₀
      have h1 : ν₁.real (toleranceBand P₁ π₁ ξ ε)ᶜ ≤ δ := herr₁
      linarith
    have hexp : Real.exp (-(InformationTheory.klDiv ν₀ ν₁).toReal) ≤ 4 * δ := by linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    have hlog_inv : Real.log (1 / (4 * δ)) ≤ (InformationTheory.klDiv ν₀ ν₁).toReal := by
      rw [one_div, Real.log_inv]
      linarith
    have htoReal_le : (InformationTheory.klDiv ν₀ ν₁).toReal ≤
        (InformationTheory.klDiv μ₀ μ₁).toReal := ENNReal.toReal_mono hfin hdpi
    calc ENNReal.ofReal (Real.log (1 / (4 * δ)))
        ≤ ENNReal.ofReal (InformationTheory.klDiv μ₀ μ₁).toReal :=
          ENNReal.ofReal_le_ofReal (hlog_inv.trans htoReal_le)
      _ = InformationTheory.klDiv μ₀ μ₁ := ENNReal.ofReal_toReal hfin

/-- Two-point Bretagnolle–Huber estimator lower bound (real-valued form). -/
theorem twoPoint_bretagnolleHuber_estimator_bound
    {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P₀ P₁ : Matrix S S ℝ} (hP₀ : IsStochasticMatrix P₀) (hP₁ : IsStochasticMatrix P₁)
    {π₀ π₁ : S → ℝ} (hπ₀ : IsProbDist π₀) (hπ₁ : IsProbDist π₁)
    {m : ℕ} {ξ ε δ : ℝ}
    (hfin : InformationTheory.klDiv (trajectoryLaw P₀ hP₀ π₀ hπ₀ m)
      (trajectoryLaw P₁ hP₁ π₁ hπ₁ m) ≠ ⊤)
    (hdisj : Disjoint (toleranceBand P₀ π₀ ξ ε) (toleranceBand P₁ π₁ ξ ε))
    (est : Kernel (Fin m → S) ℕ) [IsMarkovKernel est]
    (herr₀ : estimatorFailureProb P₀ hP₀ π₀ hπ₀ m ξ ε est ≤ δ)
    (herr₁ : estimatorFailureProb P₁ hP₁ π₁ hπ₁ m ξ ε est ≤ δ) :
    Real.log (1 / (4 * δ)) ≤
      (InformationTheory.klDiv (trajectoryLaw P₀ hP₀ π₀ hπ₀ m)
        (trajectoryLaw P₁ hP₁ π₁ hπ₁ m)).toReal := by
  have h := ofReal_log_le_klDiv_trajectoryLaw hP₀ hP₁ hπ₀ hπ₁ hdisj est herr₀ herr₁
  have h' := ENNReal.toReal_mono hfin h
  by_cases hlog : 0 ≤ Real.log (1 / (4 * δ))
  · rwa [ENNReal.toReal_ofReal hlog] at h'
  · push Not at hlog
    exact hlog.le.trans ENNReal.toReal_nonneg

/-- General two-point Le Cam total-variation lower bound: for probability measures $\mu_0, \mu_1$,
disjoint measurable acceptance sets $I_0, I_1$, and any Markov kernel estimator `est`,
if both failure probabilities are at most $\delta$, then
$2 - 4\delta \le \mathrm{tvDist}(\mu_0, \mu_1)$
(i.e. $1 - 2\delta \le \frac{1}{2}\mathrm{tvDist}(\mu_0, \mu_1)$). -/
theorem leCam_tv_estimator_bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₀ μ₁ : Measure α) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (est : Kernel α β) [IsMarkovKernel est]
    {I₀ I₁ : Set β} (hI₀ : MeasurableSet I₀) (hdisj : Disjoint I₀ I₁)
    {δ : ℝ} (herr₀ : (est ∘ₘ μ₀).real I₀ᶜ ≤ δ) (herr₁ : (est ∘ₘ μ₁).real I₁ᶜ ≤ δ) :
    2 - 4 * δ ≤ MeasureTheory.tvDist μ₀ μ₁ := by
  set ν₀ := est ∘ₘ μ₀
  set ν₁ := est ∘ₘ μ₁
  have h1 : ν₀.real I₀ - ν₁.real I₀ ≤ MeasureTheory.tvDist (ν₀.restrict I₀) (ν₁.restrict I₀) := by
    have htri := MeasureTheory.tvDist_triangle (ν₀.restrict I₀) (ν₁.restrict I₀) 0
    simp only [MeasureTheory.tvDist_zero_right, Measure.real, Measure.restrict_apply_univ] at htri
    simp only [Measure.real]
    linarith
  have h2 : ν₁.real I₀ᶜ - ν₀.real I₀ᶜ ≤
      MeasureTheory.tvDist (ν₀.restrict I₀ᶜ) (ν₁.restrict I₀ᶜ) := by
    have htri := MeasureTheory.tvDist_triangle (ν₁.restrict I₀ᶜ) (ν₀.restrict I₀ᶜ) 0
    simp only [MeasureTheory.tvDist_zero_right, Measure.real, Measure.restrict_apply_univ] at htri
    rw [MeasureTheory.tvDist_comm] at htri
    simp only [Measure.real]
    linarith
  have htv_add : MeasureTheory.tvDist (ν₀.restrict I₀) (ν₁.restrict I₀) +
      MeasureTheory.tvDist (ν₀.restrict I₀ᶜ) (ν₁.restrict I₀ᶜ) =
      MeasureTheory.tvDist ν₀ ν₁ :=
    MeasureTheory.tvDist_restrict_add_compl hI₀
  have hdpi : MeasureTheory.tvDist ν₀ ν₁ ≤ MeasureTheory.tvDist μ₀ μ₁ :=
    tvDist_comp_le est (by simp)
  have hν₀_acc : 1 - δ ≤ ν₀.real I₀ := by
    have hcompl := measureReal_compl_of_isProbabilityMeasure ν₀ hI₀
    linarith
  have hν₁_rej : 1 - δ ≤ ν₁.real I₀ᶜ := by
    have hle : ν₁.real I₀ ≤ ν₁.real I₁ᶜ := measureReal_mono hdisj.subset_compl_right
    have hcompl := measureReal_compl_of_isProbabilityMeasure ν₁ hI₀
    linarith
  have hν₁_acc : ν₁.real I₀ ≤ δ :=
    (measureReal_mono hdisj.subset_compl_right).trans herr₁
  linarith

/-- Contrapositive form of `leCam_tv_estimator_bound`: if
$\frac{1}{2}\mathrm{tvDist}(\mu_0, \mu_1) < 1 - 2\delta$, no Markov kernel estimator can
simultaneously have failure probability $\le \delta$ on both $\mu_0$ and $\mu_1$. -/
theorem not_estimator_of_tvDist_lt
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₀ μ₁ : Measure α) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (est : Kernel α β) [IsMarkovKernel est]
    {I₀ I₁ : Set β} (hI₀ : MeasurableSet I₀) (hdisj : Disjoint I₀ I₁)
    {δ : ℝ} (htv : (1 / 2 : ℝ) * MeasureTheory.tvDist μ₀ μ₁ < 1 - 2 * δ) :
    ¬ ((est ∘ₘ μ₀).real I₀ᶜ ≤ δ ∧ (est ∘ₘ μ₁).real I₁ᶜ ≤ δ) := by
  rintro ⟨herr₀, herr₁⟩
  linarith [leCam_tv_estimator_bound μ₀ μ₁ est hI₀ hdisj herr₀ herr₁]

/-- Specialized Le Cam total-variation lower bound for trajectory laws and tolerance bands. -/
theorem twoPoint_leCam_estimator_bound
    {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P₀ P₁ : Matrix S S ℝ} (hP₀ : IsStochasticMatrix P₀) (hP₁ : IsStochasticMatrix P₁)
    {π₀ π₁ : S → ℝ} (hπ₀ : IsProbDist π₀) (hπ₁ : IsProbDist π₁)
    {m : ℕ} {ξ ε δ : ℝ}
    (hdisj : Disjoint (toleranceBand P₀ π₀ ξ ε) (toleranceBand P₁ π₁ ξ ε))
    (est : Kernel (Fin m → S) ℕ) [IsMarkovKernel est]
    (herr₀ : estimatorFailureProb P₀ hP₀ π₀ hπ₀ m ξ ε est ≤ δ)
    (herr₁ : estimatorFailureProb P₁ hP₁ π₁ hπ₁ m ξ ε est ≤ δ) :
    2 - 4 * δ ≤
      MeasureTheory.tvDist (trajectoryLaw P₀ hP₀ π₀ hπ₀ m)
        (trajectoryLaw P₁ hP₁ π₁ hπ₁ m) :=
  leCam_tv_estimator_bound (trajectoryLaw P₀ hP₀ π₀ hπ₀ m) (trajectoryLaw P₁ hP₁ π₁ hπ₁ m)
    est MeasurableSet.of_discrete hdisj herr₀ herr₁

end EstimatorLowerBounds

end Papers.arxiv_2610_10860
