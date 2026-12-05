module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Louis Sharrock, David T.
   Frazier, Jeremias Knoblauch, "Markov chain Monte Carlo for predictively oriented posteriors",
   arXiv:2610.01818 (v1), https://arxiv.org/abs/2610.01818v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01818.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Existence, Uniqueness, Implicit Gibbs Characterization, and Gaussian Scale Counterexample

Existence, uniqueness, coercive-potential normalizability, and implicit Gibbs self-consistency of
the ideal predictively oriented (PrO) posterior, together with the Gaussian scale
counterexample in which the ideal log-score PrO objective is unbounded below while every
finite-particle partition function is positive and finite.

## Main declarations

* `exists_proMinimizer`, `exists_proMinimizer_of_polish`, `unique_proMinimizer`,
  `proMinimizer_eq_gibbsPosterior`, `existsUnique_proMinimizer`: direct-method existence via
  tightness and KL lower semicontinuity, strict-convexity uniqueness, and implicit Gibbs
  characterization $Q_n = \mathrm{gibbsPosterior}\,\pi_0\,(\lambda_n g_n)$.
* `isProbabilityMeasure_gibbsPosterior_volume_of_coercive`,
  `existsUnique_proMinimizer_gibbsPrior_of_coercive`: normalizability of coercive Lebesgue Gibbs
  priors $\mathrm{d}\Pi(\theta) \propto \exp(-U(\theta))\,\mathrm{d}\theta$ and existence/uniqueness
  of the ideal PrO posterior on $\mathbb{R}^d$, dropping the Lipschitz-gradient assumption
  `ass:prior-lipz`.
* `gaussianScale_priorPredictive_at_zero`, `gaussianScale_proObjective_unboundedBelow`,
  `gaussianScale_particlePartition_pos_lt_top`: Gaussian scale family counterexample showing
  unboundedness from below of the ideal log-score objective alongside positivity and finiteness of
  every $m$-particle partition function (`m ≥ 1`, `λ > 0`).

## Source correspondence

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`): Appendix C.1 and Appendix C.2.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_01818

section ExistenceAndUniqueness

private lemma lowerSemicontinuous_ofReal_mul_sub {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : LowerSemicontinuous f) {c m : ℝ} (hc : 0 < c) :
    LowerSemicontinuous (fun a ↦ ENNReal.ofReal (c * (f a - m))) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  rcases eq_or_ne y ∞ with rfl | hy
  · simp
  · convert hf.isOpen_preimage (y.toReal / c + m) using 1; ext a
    simp only [mem_preimage, mem_Ioi, ENNReal.lt_ofReal_iff_toReal_lt hy]
    have hdiv : y.toReal / c < f a - m ↔ y.toReal < (f a - m) * c := div_lt_iff₀ hc
    exact ⟨fun h ↦ by linarith [hdiv.mpr (by linarith)],
      fun h ↦ by linarith [hdiv.mp (by linarith)]⟩

private lemma empiricalScore_smul_add_smul_le {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] (P : Kernel Θ 𝓧) [IsMarkovKernel P] {S : Measure 𝓧 → 𝓧 → ℝ}
    (hconv : IsConvexScoringRule S) {n : ℕ} (x : Fin n → 𝓧) (Q₁ Q₂ : Measure Θ)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    empiricalScore S x (inducedPredictive P (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂)) ≤
      a * empiricalScore S x (inducedPredictive P Q₁) +
        b * empiricalScore S x (inducedPredictive P Q₂) := by
  have hlin : inducedPredictive P (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) =
      ENNReal.ofReal a • inducedPredictive P Q₁ + ENNReal.ofReal b • inducedPredictive P Q₂ := by
    simpa [Finset.sum_pair Bool.false_ne_true] using
      inducedPredictive_finset_sum P ({false, true} : Finset Bool)
        (fun i ↦ cond i (ENNReal.ofReal b) (ENNReal.ofReal a)) (fun i ↦ cond i Q₂ Q₁)
  rw [hlin, empiricalScore_def, empiricalScore_def, empiricalScore_def]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    hconv.score_convex (x i) (inducedPredictive P Q₁) (inducedPredictive P Q₂) ha hb hab
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

private lemma empiricalScore_bddBelow_of_score_bddBelow {𝓧 : Type*} [MeasurableSpace 𝓧]
    {S : Measure 𝓧 → 𝓧 → ℝ} {M_S : ℝ} (hM : ∀ P' y, M_S ≤ S P' y)
    {n : ℕ} (x : Fin n → 𝓧) (P' : Measure 𝓧) : min M_S 0 ≤ empiricalScore S x P' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalScore_def]
  · rw [empiricalScore_def]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : (n : ℝ) * M_S ≤ ∑ i : Fin n, S P' (x i) :=
      (by simp [Finset.sum_const, nsmul_eq_mul] : (n : ℝ) * M_S = ∑ _i : Fin n, M_S).trans_le
        (Finset.sum_le_sum fun i _ ↦ hM P' (x i))
    exact (min_le_left M_S 0).trans ((by field_simp [hn_pos.ne'] : M_S =
      (n : ℝ)⁻¹ * ((n : ℝ) * M_S)).trans_le (mul_le_mul_of_nonneg_left hsum (by positivity)))

private lemma convex_comb_isProb_and_klDiv_le {Θ : Type*} [MeasurableSpace Θ]
    (π₀ Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure π₀] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q₂] (hkl₁ : klDiv Q₁ π₀ ≠ ∞) (hkl₂ : klDiv Q₂ π₀ ≠ ∞)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let Qt := ENNReal.ofReal (1 - t) • Q₁ + ENNReal.ofReal t • Q₂
    IsProbabilityMeasure Qt ∧ klDiv Qt π₀ ≠ ∞ ∧
      (klDiv Qt π₀).toReal ≤ (1 - t) * (klDiv Q₁ π₀).toReal + t * (klDiv Q₂ π₀).toReal := by
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1⟩; let b : ℝ≥0 := ⟨t, ht0⟩
  have hab : a + b = 1 := Subtype.ext (by change (1 - t) + t = 1; ring)
  let Qt := ENNReal.ofReal (1 - t) • Q₁ + ENNReal.ofReal t • Q₂
  have hQt : (a : ℝ≥0∞) • Q₁ + (b : ℝ≥0∞) • Q₂ = Qt := by
    rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b)]; rfl
  have hprob : IsProbabilityMeasure Qt := hQt ▸ ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
  have hkl_le : klDiv Qt π₀ ≤ (a : ℝ≥0∞) * klDiv Q₁ π₀ + (b : ℝ≥0∞) * klDiv Q₂ π₀ :=
    hQt ▸ TauCeti.klDiv_smul_add_smul_le (μ := Q₁) (ν := Q₂) (ρ := π₀) hab
  have hrhs : (a : ℝ≥0∞) * klDiv Q₁ π₀ + (b : ℝ≥0∞) * klDiv Q₂ π₀ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₁,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₂⟩
  refine ⟨hprob, ne_top_of_le_ne_top hrhs hkl_le, ?_⟩
  have h := ENNReal.toReal_mono hrhs hkl_le
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₁)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₂), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal] at h

/-- Existence of a minimizer of the ideal PrO variational objective over probability measures
with finite relative entropy against a tight prior $\pi_0$. -/
theorem exists_proMinimizer {Θ 𝓧 : Type*} [TopologicalSpace Θ]
    [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace 𝓧] (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (hπ_tight : IsTightMeasureSet {π₀})
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (x : Fin n → 𝓧) (hbdd : ∃ M_S : ℝ, ∀ P' y, M_S ≤ S P' y)
    (hlsc : LowerSemicontinuous fun Q : ProbabilityMeasure Θ ↦
      empiricalScore S x (inducedPredictive P (Q : Measure Θ))) :
    ∃ Qₙ : ProbabilityMeasure Θ, klDiv (Qₙ : Measure Θ) π₀ ≠ ∞ ∧
      ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ →
        proObjective P S π₀ lam x (Qₙ : Measure Θ) ≤ proObjective P S π₀ lam x Q := by
  obtain ⟨M_S, hM_S⟩ := hbdd; let M₀ : ℝ := min M_S 0
  have hM₀ := empiricalScore_bddBelow_of_score_bddBelow hM_S x
  let π_pm : ProbabilityMeasure Θ := ⟨π₀, inferInstance⟩
  let Φ : ProbabilityMeasure Θ → ℝ≥0∞ := fun Q ↦
    ENNReal.ofReal (lam * (empiricalScore S x (inducedPredictive P (Q : Measure Θ)) - M₀)) +
      klDiv (Q : Measure Θ) π₀
  have hΦ_lsc : LowerSemicontinuous Φ := (lowerSemicontinuous_ofReal_mul_sub hlsc hlam).add
    (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp (Continuous.prodMk_left π_pm))
  let B₀ : ℝ≥0∞ := Φ π_pm; have hB₀_ne_top : B₀ ≠ ∞ := by simp [B₀, Φ, π_pm]
  let S₀ : Set (ProbabilityMeasure Θ) := {Q | Φ Q ≤ B₀}
  have hS₀_closed : IsClosed S₀ := hΦ_lsc.isClosed_preimage B₀
  have htight_sub : IsTightMeasureSet {((Q : ProbabilityMeasure Θ) : Measure Θ) | Q ∈ S₀} := by
    refine (TauCeti.isTightMeasureSet_setOf_klDiv_le hπ_tight hB₀_ne_top).subset ?_
    rintro _ ⟨Q, hQ, rfl⟩; exact ⟨inferInstance, le_add_self.trans hQ⟩
  obtain ⟨Qₙ, hQₙ_mem, hQₙ_min⟩ := (hΦ_lsc.lowerSemicontinuousOn S₀).exists_isMinOn
    ⟨π_pm, le_refl B₀⟩ (hS₀_closed.closure_eq ▸ isCompact_closure_of_isTightMeasureSet htight_sub)
  have hQₙ_kl : klDiv (Qₙ : Measure Θ) π₀ ≠ ∞ :=
    ((le_add_self.trans hQₙ_mem).trans_lt hB₀_ne_top.lt_top).ne
  refine ⟨Qₙ, hQₙ_kl, fun Q hQ_prob hQ_kl ↦ ?_⟩
  let Q_pm : ProbabilityMeasure Θ := ⟨Q, hQ_prob⟩
  have hΦ_le : Φ Qₙ ≤ Φ Q_pm :=
    if hmem : Q_pm ∈ S₀ then hQₙ_min hmem else hQₙ_mem.trans (le_of_not_ge hmem)
  have htoReal : (Φ Qₙ).toReal ≤ (Φ Q_pm).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hQ_kl⟩) hΦ_le
  have h_eq : ∀ R : ProbabilityMeasure Θ, klDiv (R : Measure Θ) π₀ ≠ ∞ →
      (Φ R).toReal = lam * (proObjective P S π₀ lam x (R : Measure Θ) - M₀) := fun R hR ↦ by
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hR,
      ENNReal.toReal_ofReal (mul_nonneg hlam.le (sub_nonneg.mpr (hM₀ _))), proObjective_def]
    field_simp [hlam.ne']; ring
  rw [h_eq Qₙ hQₙ_kl, h_eq Q_pm hQ_kl] at htoReal
  change lam * (proObjective P S π₀ lam x Qₙ - M₀) ≤
    lam * (proObjective P S π₀ lam x Q - M₀) at htoReal
  linarith [le_of_mul_le_mul_left htoReal hlam]

/-- Polish-space specialization of `exists_proMinimizer` with automatic tightness of $\pi_0$. -/
theorem exists_proMinimizer_of_polish {Θ 𝓧 : Type*} [TopologicalSpace Θ] [PolishSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace 𝓧] (P : Kernel Θ 𝓧)
    (S : Measure 𝓧 → 𝓧 → ℝ) (π₀ : Measure Θ) [IsProbabilityMeasure π₀] {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (x : Fin n → 𝓧) (hbdd : ∃ M_S : ℝ, ∀ P' y, M_S ≤ S P' y)
    (hlsc : LowerSemicontinuous fun Q : ProbabilityMeasure Θ ↦
      empiricalScore S x (inducedPredictive P (Q : Measure Θ))) :
    ∃ Qₙ : ProbabilityMeasure Θ, klDiv (Qₙ : Measure Θ) π₀ ≠ ∞ ∧
      ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ →
        proObjective P S π₀ lam x (Qₙ : Measure Θ) ≤ proObjective P S π₀ lam x Q := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Θ
  exact exists_proMinimizer P S π₀ isTightMeasureSet_singleton hlam x hbdd hlsc

/-- Uniqueness of the ideal PrO minimizer from score convexity and strict KL convexity. -/
theorem unique_proMinimizer {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (P : Kernel Θ 𝓧) [IsMarkovKernel P] {S : Measure 𝓧 → 𝓧 → ℝ}
    (hconv : IsConvexScoringRule S) (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (x : Fin n → 𝓧) {Q₁ Q₂ : Measure Θ}
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (hkl₁ : klDiv Q₁ π₀ ≠ ∞)
    (hkl₂ : klDiv Q₂ π₀ ≠ ∞)
    (hmin₁ : ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ →
      proObjective P S π₀ lam x Q₁ ≤ proObjective P S π₀ lam x Q)
    (hmin₂ : ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ →
      proObjective P S π₀ lam x Q₂ ≤ proObjective P S π₀ lam x Q) : Q₁ = Q₂ := by
  by_contra hne
  let w : ℝ≥0 := 2⁻¹; have hw_sum : w + w = 1 := by ext; simp [w]; norm_num
  let M : Measure Θ := (w : ℝ≥0∞) • Q₁ + (w : ℝ≥0∞) • Q₂
  have hM_eq : M = ENNReal.ofReal (1 / 2 : ℝ) • Q₁ + ENNReal.ofReal (1 / 2 : ℝ) • Q₂ := by
    have hw_of : (w : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
    simp [M, hw_of]
  have hM_prob : IsProbabilityMeasure M := ⟨by
    simp only [M, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.coe_add, hw_sum, ENNReal.coe_one]⟩
  have hkl_lt : klDiv M π₀ < (w : ℝ≥0∞) * klDiv Q₁ π₀ + (w : ℝ≥0∞) * klDiv Q₂ π₀ :=
    TauCeti.klDiv_smul_add_smul_lt (by positivity) (by positivity) hw_sum hkl₁ hkl₂ hne
  have hrhs : (w : ℝ≥0∞) * klDiv Q₁ π₀ + (w : ℝ≥0∞) * klDiv Q₂ π₀ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₁,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₂⟩
  have hM_kl : klDiv M π₀ ≠ ∞ := ne_top_of_le_ne_top hrhs hkl_lt.le
  have hkl_tr : (klDiv M π₀).toReal <
      (1 / 2 : ℝ) * (klDiv Q₁ π₀).toReal + (1 / 2 : ℝ) * (klDiv Q₂ π₀).toReal := by
    have hlt := (ENNReal.toReal_lt_toReal hM_kl hrhs).mpr hkl_lt
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₂), ENNReal.toReal_mul, ENNReal.toReal_mul] at hlt
    simpa [w] using hlt
  have hscore := hM_eq ▸ empiricalScore_smul_add_smul_le P hconv x Q₁ Q₂ (1 / 2) (1 / 2)
    (by positivity) (by positivity) (by norm_num)
  have hdiv : (klDiv M π₀).toReal / lam <
      (1 / 2 : ℝ) * ((klDiv Q₁ π₀).toReal / lam) + (1 / 2 : ℝ) * ((klDiv Q₂ π₀).toReal / lam) :=
    (div_lt_div_of_pos_right hkl_tr hlam).trans_eq (by ring)
  have hle₁ := hmin₁ M hM_prob hM_kl; have hle₂ := hmin₂ M hM_prob hM_kl
  rw [proObjective_def, proObjective_def] at hle₁ hle₂; linarith

/-- Implicit self-consistent Gibbs characterization
$Q_n = \mathrm{gibbsPosterior}\,\pi_0\,(\lambda_n g_n)$. -/
theorem proMinimizer_eq_gibbsPosterior {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ) (π₀ Qₙ : Measure Θ)
    [IsProbabilityMeasure π₀] [IsProbabilityMeasure Qₙ] (hkl_Qn : klDiv Qₙ π₀ ≠ ∞)
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (x : Fin n → 𝓧)
    (hmin : ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ →
      proObjective P S π₀ lam x Qₙ ≤ proObjective P S π₀ lam x Q)
    {gₙ : Θ → ℝ} (hg_meas : AEMeasurable gₙ π₀) (hbdd_g : ∃ M_g : ℝ, ∀ᵐ θ ∂π₀, M_g ≤ gₙ θ)
    (hg_int_Qn : Integrable gₙ Qₙ)
    (hderiv : ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ → Integrable gₙ Q →
      Tendsto (fun t : ℝ ↦ t⁻¹ * (empiricalScore S x
        (inducedPredictive P (ENNReal.ofReal (1 - t) • Qₙ + ENNReal.ofReal t • Q)) -
        empiricalScore S x (inducedPredictive P Qₙ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((∫ θ, gₙ θ ∂Q) - ∫ θ, gₙ θ ∂Qₙ))) :
    Qₙ = gibbsPosterior π₀ (fun θ ↦ lam * gₙ θ) := by
  let c : Θ → ℝ := fun θ ↦ lam * gₙ θ
  have hc_meas : AEMeasurable c π₀ := hg_meas.const_mul lam
  have hc_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ c θ :=
    let ⟨M_g, hM_g⟩ := hbdd_g
    ⟨lam * M_g, hM_g.mono fun _ hθ ↦ mul_le_mul_of_nonneg_left hθ hlam.le⟩
  let G : Measure Θ := gibbsPosterior π₀ c
  have hG_prob : IsProbabilityMeasure G :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc_meas hc_bdd
  have hG_kl : klDiv G π₀ ≠ ∞ := klDiv_gibbsPosterior_self_ne_top hc_meas hc_bdd
  have hg_int_G : Integrable gₙ G :=
    ((integrable_self_gibbsPosterior_of_bddBelow hc_meas hc_bdd).const_mul lam⁻¹).congr
      (ae_of_all _ fun θ ↦ by dsimp [c]; field_simp [hlam.ne'])
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * (empiricalScore S x
      (inducedPredictive P (ENNReal.ofReal (1 - t) • Qₙ + ENNReal.ofReal t • G)) -
      empiricalScore S x (inducedPredictive P Qₙ)) +
      ((klDiv G π₀).toReal - (klDiv Qₙ π₀).toReal) / lam := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨ht0, ht1⟩
    obtain ⟨hQt_prob, hQt_kl, hkl_tr⟩ :=
      convex_comb_isProb_and_klDiv_le π₀ Qₙ G hkl_Qn hG_kl ht0.le ht1.le
    let Qt := ENNReal.ofReal (1 - t) • Qₙ + ENNReal.ofReal t • G
    have hopt := hmin Qt hQt_prob hQt_kl; rw [proObjective_def, proObjective_def] at hopt
    have hdiv : (klDiv Qt π₀).toReal / lam - (klDiv Qₙ π₀).toReal / lam ≤
        t * (((klDiv G π₀).toReal - (klDiv Qₙ π₀).toReal) / lam) :=
      (sub_le_sub_right (div_le_div_of_nonneg_right hkl_tr hlam.le) _).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 0 ≤
      (empiricalScore S x (inducedPredictive P Qt) - empiricalScore S x (inducedPredictive P Qₙ)) +
      t * (((klDiv G π₀).toReal - (klDiv Qₙ π₀).toReal) / lam)) (inv_nonneg.mpr ht0.le)
    rwa [mul_zero, mul_add, inv_mul_cancel_left₀ ht0.ne'] at hmul
  have hlim := ge_of_tendsto ((hderiv G hG_prob hG_kl hg_int_G).add tendsto_const_nhds) hev
  have hc_int_Qn : Integrable c Qₙ := hg_int_Qn.const_mul lam
  have hvar_le : (klDiv Qₙ π₀).toReal + ∫ θ, c θ ∂Qₙ ≤ (klDiv G π₀).toReal + ∫ θ, c θ ∂G := by
    have h1 := mul_le_mul_of_nonneg_left hlim hlam.le
    rw [mul_zero, mul_add, mul_div_cancel₀ _ hlam.ne'] at h1
    linarith [integral_const_mul lam gₙ (μ := G), integral_const_mul lam gₙ (μ := Qₙ)]
  exact (toReal_klDiv_add_integral_eq_neg_log_gibbsPartition_iff hc_meas hc_bdd hc_int_Qn
    hkl_Qn).mp (le_antisymm (hvar_le.trans_eq
      (toReal_klDiv_gibbsPosterior_add_integral hc_meas hc_bdd))
      (neg_log_gibbsPartition_le_toReal_klDiv_add_integral hc_meas hc_bdd hc_int_Qn hkl_Qn))

/-- Combined existence and uniqueness of the ideal PrO posterior $Q_n$ (Appendix C.1). -/
theorem existsUnique_proMinimizer {Θ 𝓧 : Type*} [TopologicalSpace Θ]
    [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MeasurableSpace 𝓧] (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hconv : IsConvexScoringRule S)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (hπ_tight : IsTightMeasureSet {π₀})
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (x : Fin n → 𝓧) (hbdd : ∃ M_S : ℝ, ∀ P' y, M_S ≤ S P' y)
    (hlsc : LowerSemicontinuous fun Q : ProbabilityMeasure Θ ↦
      empiricalScore S x (inducedPredictive P (Q : Measure Θ))) :
    ∃! Qₙ : Measure Θ, IsProbabilityMeasure Qₙ ∧ klDiv Qₙ π₀ ≠ ∞ ∧
      ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ →
        proObjective P S π₀ lam x Qₙ ≤ proObjective P S π₀ lam x Q := by
  obtain ⟨Qₙ, hkl, hmin⟩ := exists_proMinimizer P S π₀ hπ_tight hlam x hbdd hlsc
  exact ⟨(Qₙ : Measure Θ), ⟨inferInstance, hkl, hmin⟩, fun Q' ⟨_, hQ'_kl, hQ'_min⟩ ↦
    unique_proMinimizer P hconv π₀ hlam x hQ'_kl hkl hQ'_min hmin⟩

/-- Coercive smooth potential normalizability (`\label{lemma:existence-uniqueness-full-pro}`,
Appendix C.1): if $U : \mathbb{R}^d \to \mathbb{R}$ is
differentiable and satisfies $\langle \nabla U(\theta), \theta\rangle \ge c\lVert\theta\rVert^2 +
c'$ with $c > 0$, then $U$ admits a global quadratic lower bound, $\exp(-U)$ is Lebesgue-integrable
with `0 < gibbsPartition volume U`, and `gibbsPosterior volume U` is a probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior_volume_of_coercive {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU_diff : Differentiable ℝ U)
    {c c' : ℝ} (hc : 0 < c)
    (hcoercive : ∀ θ : EuclideanSpace ℝ (Fin d),
      c * ‖θ‖ ^ 2 + c' ≤ inner ℝ (gradient U θ) θ) :
    (∃ M₀ : ℝ, ∀ θ : EuclideanSpace ℝ (Fin d), M₀ + (c / 4) * ‖θ‖ ^ 2 ≤ U θ) ∧
      0 < gibbsPartition volume U ∧
      Integrable (fun θ ↦ Real.exp (-U θ)) volume ∧
      IsProbabilityMeasure (gibbsPosterior volume U) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨x_min, -, hx_min⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hU_diff.continuous.continuousOn
  let M_ball : ℝ := U x_min
  let M₀ : ℝ := M_ball - c - c' ^ 2 / c
  have hquad : ∀ θ : E, M₀ + (c / 4) * ‖θ‖ ^ 2 ≤ U θ := fun θ ↦ by
    by_cases hθ1 : ‖θ‖ ≤ 1
    · have hU_ge : M_ball ≤ U θ := hx_min (by simpa [dist_zero_right] using hθ1)
      have hsq_le : ‖θ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg θ]
      have hc2_nn : 0 ≤ c' ^ 2 / c := div_nonneg (sq_nonneg c') hc.le
      dsimp [M₀]; linarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ c / 4)]
    · have hθ_gt : 1 < ‖θ‖ := lt_of_not_ge hθ1
      have hθ_pos : 0 < ‖θ‖ := zero_lt_one.trans hθ_gt
      let t₀ : ℝ := ‖θ‖⁻¹
      have ht₀_pos : 0 < t₀ := inv_pos.mpr hθ_pos
      have ht₀_le : t₀ ≤ 1 := inv_le_one_of_one_le₀ hθ_gt.le
      have ht₀_ball : t₀ • θ ∈ Metric.closedBall (0 : E) 1 := by
        simp [dist_zero_right, norm_smul, t₀, inv_mul_cancel₀ hθ_pos.ne']
      have hU_t₀ : M_ball ≤ U (t₀ • θ) := hx_min ht₀_ball
      let g : ℝ → ℝ := fun t ↦ U (t • θ) - (c / 2) * ‖θ‖ ^ 2 * t ^ 2 + |c'| * ‖θ‖ * t
      have hg_deriv : ∀ t : ℝ,
          HasDerivAt g ((fderiv ℝ U (t • θ)) θ - c * ‖θ‖ ^ 2 * t + |c'| * ‖θ‖) t := fun t ↦ by
        have hsmul : HasDerivAt (fun s : ℝ ↦ s • θ) θ t := by
          simpa using (hasDerivAt_id t).smul_const θ
        have h1 : HasDerivAt (fun s : ℝ ↦ U (s • θ)) ((fderiv ℝ U (t • θ)) θ) t :=
          (hU_diff (t • θ)).hasFDerivAt.comp_hasDerivAt t hsmul
        have h2 : HasDerivAt (fun s : ℝ ↦ (c / 2) * ‖θ‖ ^ 2 * s ^ 2) (c * ‖θ‖ ^ 2 * t) t := by
          convert (hasDerivAt_pow 2 t).const_mul ((c / 2) * ‖θ‖ ^ 2) using 1; ring
        have h3 : HasDerivAt (fun s : ℝ ↦ |c'| * ‖θ‖ * s) (|c'| * ‖θ‖) t := by
          simpa using (hasDerivAt_id t).const_mul (|c'| * ‖θ‖)
        exact (h1.sub h2).add h3
      have hg_mono : MonotoneOn g (Icc t₀ 1) := monotoneOn_of_deriv_nonneg (convex_Icc t₀ 1)
        (fun t _ ↦ (hg_deriv t).differentiableAt.continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
          have ht_mem : t ∈ Icc t₀ 1 := interior_subset ht
          have ht_pos : 0 < t := ht₀_pos.trans_le ht_mem.1
          have h1_le : 1 ≤ t * ‖θ‖ := (inv_mul_cancel₀ hθ_pos.ne').symm.trans_le
            (mul_le_mul_of_nonneg_right ht_mem.1 hθ_pos.le)
          rw [(hg_deriv t).deriv]
          have hprod : 0 ≤ t * ((fderiv ℝ U (t • θ)) θ - c * ‖θ‖ ^ 2 * t + |c'| * ‖θ‖) := by
            have hlin : t * ((fderiv ℝ U (t • θ)) θ) = inner ℝ (gradient U (t • θ)) (t • θ) := by
              rw [inner_gradient_left, (fderiv ℝ U (t • θ)).map_smul, smul_eq_mul]
            have hco := hcoercive (t • θ)
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hco
            have habs : |c'| ≤ |c'| * (t * ‖θ‖) := le_mul_of_one_le_right (abs_nonneg c') h1_le
            nlinarith [neg_abs_le c']
          exact nonneg_of_mul_nonneg_right hprod ht_pos
      have hg_le : g t₀ ≤ g 1 := hg_mono ⟨le_rfl, ht₀_le⟩ ⟨ht₀_le, le_rfl⟩ ht₀_le
      have ht₀_sq : ‖θ‖ ^ 2 * t₀ ^ 2 = 1 := by dsimp [t₀]; field_simp [hθ_pos.ne']
      have ht₀_one : ‖θ‖ * t₀ = 1 := mul_inv_cancel₀ hθ_pos.ne'
      have hyoung : |c'| * ‖θ‖ ≤ (c / 4) * ‖θ‖ ^ 2 + c' ^ 2 / c := by
        have hsq : 0 ≤ (c / 2 * ‖θ‖ - |c'|) ^ 2 := sq_nonneg _
        have hdiv : 0 ≤ (c / 2 * ‖θ‖ - |c'|) ^ 2 / c := div_nonneg hsq hc.le
        have h_abs : |c'| ^ 2 = c' ^ 2 := sq_abs c'
        have hexp : (c / 2 * ‖θ‖ - |c'|) ^ 2 / c =
            (c / 4) * ‖θ‖ ^ 2 - |c'| * ‖θ‖ + c' ^ 2 / c := by
          have h1 : (c / 2 * ‖θ‖ - |c'|) ^ 2 =
              (c ^ 2 / 4) * ‖θ‖ ^ 2 - c * (|c'| * ‖θ‖) + c' ^ 2 := by
            rw [← h_abs]; ring
          rw [h1]
          field_simp [hc.ne']
        linarith
      dsimp [g, M₀] at hg_le ⊢
      rw [one_smul, one_pow, mul_one, mul_one, mul_assoc (c / 2), ht₀_sq, mul_one,
        mul_assoc |c'|, ht₀_one, mul_one] at hg_le
      linarith [abs_nonneg c']
  have hU_int : Integrable (fun θ : E ↦ Real.exp (-U θ)) volume := by
    have hmaj := (TauCeti.integrable_exp_neg_mul_norm (E := E) volume
      (by positivity : 0 < c / 4)).const_mul (Real.exp (-(M₀ - c / 4)))
    refine hmaj.mono' (Real.continuous_exp.comp hU_diff.continuous.neg).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hnorm_le : ‖θ‖ - 1 ≤ ‖θ‖ ^ 2 := by nlinarith [sq_nonneg (‖θ‖ - 1)]
    linarith [hquad θ, mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ c / 4)]
  exact ⟨⟨M₀, hquad⟩, gibbsPartition_pos hU_int, hU_int, isProbabilityMeasure_gibbsPosterior hU_int⟩

/-- Existence and uniqueness of the ideal PrO posterior on $\mathbb{R}^d$ under a coercive smooth
Lebesgue Gibbs prior $\mathrm{d}\Pi(\theta) \propto \exp(-U(\theta))\,\mathrm{d}\theta$
(`\label{lemma:existence-uniqueness-full-pro}`, Appendix C.1). -/
theorem existsUnique_proMinimizer_gibbsPrior_of_coercive {d : ℕ} {𝓧 : Type*} [MeasurableSpace 𝓧]
    (P : Kernel (EuclideanSpace ℝ (Fin d)) 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hconv : IsConvexScoringRule S)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU_diff : Differentiable ℝ U)
    {c c' : ℝ} (hc : 0 < c)
    (hcoercive : ∀ θ : EuclideanSpace ℝ (Fin d),
      c * ‖θ‖ ^ 2 + c' ≤ inner ℝ (gradient U θ) θ)
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (x : Fin n → 𝓧)
    (hbdd : ∃ M_S : ℝ, ∀ P' y, M_S ≤ S P' y)
    (hlsc : LowerSemicontinuous fun Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦
      empiricalScore S x (inducedPredictive P (Q : Measure (EuclideanSpace ℝ (Fin d))))) :
    ∃! Qₙ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure Qₙ ∧ klDiv Qₙ (gibbsPosterior volume U) ≠ ∞ ∧
        ∀ Q : Measure (EuclideanSpace ℝ (Fin d)),
          IsProbabilityMeasure Q → klDiv Q (gibbsPosterior volume U) ≠ ∞ →
            proObjective P S (gibbsPosterior volume U) lam x Qₙ ≤
              proObjective P S (gibbsPosterior volume U) lam x Q := by
  let _ : IsProbabilityMeasure (gibbsPosterior volume U) :=
    (isProbabilityMeasure_gibbsPosterior_volume_of_coercive hU_diff hc hcoercive).2.2.2
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (EuclideanSpace ℝ (Fin d))
  exact existsUnique_proMinimizer P hconv (gibbsPosterior volume U) isTightMeasureSet_singleton
    hlam x hbdd hlsc

end ExistenceAndUniqueness

section GaussianScaleCounterexample

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      (∫ a, (∑ i ∈ s, f i a) ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hfi := hf i (Finset.mem_insert_self i t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]; exact ⟨hfi.add ht_int, by rw [integral_add hfi ht_int, ht_eq]⟩

/-- Prior predictive density at $0$ for $P_\theta = \mathcal{N}(0, e^{-2\theta})$ under
$\Pi = \mathcal{N}(0, 1)$ (Appendix C.2). -/
theorem gaussianScale_priorPredictive_at_zero :
    (∫ θ : ℝ, Real.exp θ / Real.sqrt (2 * Real.pi) ∂gaussianReal 0 1) =
      Real.exp (1 / 2) / Real.sqrt (2 * Real.pi) := by
  simp_rw [div_eq_mul_inv]; rw [integral_mul_const]; congr 1
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 1

private lemma gaussianReal_std_measureReal_Icc_ge {R : ℝ} (hR : 0 ≤ R) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(R + 1) ^ 2 / 2) ≤
      (gaussianReal 0 1).real (Icc R (R + 1)) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(R + 1) ^ 2 / 2)
  have hpt : ∀ θ ∈ Icc R (R + 1), c ≤ gaussianPDFReal 0 1 θ := fun θ ⟨hlo, hhi⟩ ↦ by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [sq_le_sq' (by linarith) hhi])) (by positivity)
  have hset : c ≤ ∫ θ in Icc R (R + 1), gaussianPDFReal 0 1 θ := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := by simp))
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpt
    have hvol : volume.real (Icc R (R + 1)) = 1 := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    simpa [hvol] using h1
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Icc R (R + 1)),
    ENNReal.toReal_ofReal ((by positivity : 0 ≤ c).trans hset)]; exact hset

/-- Unboundedness from below of the ideal log-score PrO objective for the Gaussian scale family
at $x_1 = 0$ under $\Pi = \mathcal{N}(0, 1)$ and $\lambda > 0$ (Appendix C.2). -/
theorem gaussianScale_proObjective_unboundedBelow {lam : ℝ} (hlam : 0 < lam) (B : ℝ) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ klDiv Q (gaussianReal 0 1) ≠ ∞ ∧
      Integrable (fun θ : ℝ ↦ Real.exp θ / Real.sqrt (2 * Real.pi)) Q ∧
      -Real.log (∫ θ : ℝ, Real.exp θ / Real.sqrt (2 * Real.pi) ∂Q) +
        (klDiv Q (gaussianReal 0 1)).toReal / lam < B := by
  let π₀ : Measure ℝ := gaussianReal 0 1
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hlog_sqrt_le : Real.log (Real.sqrt (2 * Real.pi)) ≤ 2 := by
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hpi_le : 2 * Real.pi ≤ Real.exp 2 ^ 2 := by nlinarith [Real.pi_lt_four]
    exact (Real.log_le_log hsqrt_pos (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos 2).le, hpi_le⟩)).trans_eq
      (Real.log_exp 2)
  let R : ℝ := max 48 (2 * (|B| + 2 + 1 / lam + 1))
  have hR48 : 48 ≤ R := le_max_left _ _; have hR_pos : 0 < R := by linarith
  let A : Set ℝ := Icc R (R + 1)
  have hπA_lb := gaussianReal_std_measureReal_Icc_ge hR_pos.le
  have hπA_pos : 0 < π₀.real A := lt_of_lt_of_le (by positivity) hπA_lb
  have hπA_ne_zero : π₀ A ≠ 0 := fun h0 ↦ by simp [π₀, A, Measure.real, h0] at hπA_pos
  let π_cond : Measure ℝ := π₀[|A]
  have hcond_prob : IsProbabilityMeasure π_cond := cond_isProbabilityMeasure hπA_ne_zero
  have hcond_kl_ne_top : klDiv π_cond π₀ ≠ ∞ :=
    klDiv_cond_ne_top measurableSet_Icc hπA_ne_zero (by simp)
  have hcond_kl_le : (klDiv π_cond π₀).toReal ≤
      (R + 1) ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) := by
    have hle := toReal_klDiv_cond_le (ν := π₀) (μ := π₀) measurableSet_Icc hπA_ne_zero (by simp)
    rw [klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero, div_self hπA_pos.ne',
      add_sub_cancel_right] at hle
    have hlog := Real.log_le_log (by positivity) hπA_lb
    rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp] at hlog; linarith
  let ε : ℝ := Real.exp (-R / 2); have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt_one : ε < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨hQ_prob, hQ_kl_ne_top, hQ_kl_tr⟩ :=
    convex_comb_isProb_and_klDiv_le π₀ π₀ π_cond (by simp) hcond_kl_ne_top hε_pos.le hε_lt_one.le
  let Q : Measure ℝ := ENNReal.ofReal (1 - ε) • π₀ + ENNReal.ofReal ε • π_cond
  have hQ_kl_toReal : (klDiv Q π₀).toReal ≤ 1 := by
    rw [klDiv_self, ENNReal.toReal_zero, mul_zero, zero_add] at hQ_kl_tr
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ R / 2) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum; norm_num at hsum
    have hR3 : 48 * R ^ 2 ≤ R ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hR48 (sq_nonneg R), show R * R ^ 2 = R ^ 3 by ring]
    have hpoly : (R + 1) ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) ≤ Real.exp (R / 2) := by
      nlinarith [show 0 ≤ 1 + R / 2 + (R / 2) ^ 2 / 2 by positivity]
    refine (hQ_kl_tr.trans (mul_le_mul_of_nonneg_left (hcond_kl_le.trans hpoly) hε_pos.le)).trans_eq
      ?_
    dsimp [ε]; rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  let f : ℝ → ℝ := fun θ ↦ Real.exp θ / Real.sqrt (2 * Real.pi)
  have hf_int_π : Integrable f π₀ := by
    simpa only [one_mul] using
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1).div_const (Real.sqrt (2 * Real.pi))
  have hae_cond : ∀ᵐ θ ∂π_cond, θ ∈ A := ae_cond_mem measurableSet_Icc
  have hf_int_cond : Integrable f π_cond :=
    Integrable.of_bound (by fun_prop) (Real.exp (R + 1) / Real.sqrt (2 * Real.pi))
      (hae_cond.mono fun θ hθ ↦ (Real.norm_of_nonneg (by positivity)).trans_le
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hθ.2) hsqrt_pos.le))
  have hf_int_Q : Integrable f Q :=
    (hf_int_π.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hf_int_cond.smul_measure ENNReal.ofReal_ne_top)
  have hf_cond_lb : Real.exp R / Real.sqrt (2 * Real.pi) ≤ ∫ θ, f θ ∂π_cond := by
    simpa [probReal_univ] using integral_mono_ae (integrable_const _) hf_int_cond
      (hae_cond.mono fun θ hθ ↦ div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hθ.1) hsqrt_pos.le)
  have hf_Q_lb : Real.exp (R / 2) / Real.sqrt (2 * Real.pi) ≤ ∫ θ, f θ ∂Q := by
    have hsplit : ∫ θ, f θ ∂Q = (1 - ε) * ∫ θ, f θ ∂π₀ + ε * ∫ θ, f θ ∂π_cond := by
      rw [integral_add_measure (hf_int_π.smul_measure ENNReal.ofReal_ne_top)
        (hf_int_cond.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal hε_pos.le]; rfl
    have hπ_nn : 0 ≤ (1 - ε) * ∫ θ, f θ ∂π₀ :=
      mul_nonneg (by linarith) (integral_nonneg fun _ ↦ by positivity)
    have hmul : Real.exp (R / 2) / Real.sqrt (2 * Real.pi) ≤ ε * ∫ θ, f θ ∂π_cond := by
      have hexp : Real.exp (R / 2) / Real.sqrt (2 * Real.pi) =
          ε * (Real.exp R / Real.sqrt (2 * Real.pi)) := by
        dsimp [ε]; rw [mul_div_assoc', ← Real.exp_add, show -R / 2 + R = R / 2 by ring]
      exact hexp ▸ mul_le_mul_of_nonneg_left hf_cond_lb hε_pos.le
    linarith
  have hlog := Real.log_le_log (by positivity) hf_Q_lb
  rw [Real.log_div (Real.exp_pos _).ne' hsqrt_pos.ne', Real.log_exp] at hlog
  refine ⟨Q, hQ_prob, hQ_kl_ne_top, hf_int_Q, ?_⟩
  linarith [div_le_div_of_nonneg_right hQ_kl_toReal hlam.le,
    le_max_right 48 (2 * (|B| + 2 + 1 / lam + 1)), neg_abs_le B]

/-- For every $m \ge 1$ and $\lambda > 0$, the finite-particle normalizing integrand for the
Gaussian scale family is integrable, strictly positive in integral, and bounded above by
$(2\pi)^{-m\lambda/2} m e^{(m\lambda)^2/2}$. -/
theorem gaussianScale_particlePartition_pos_lt_top {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun θ : Fin m → ℝ ↦ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
      ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (θ j))) ^ ((m : ℝ) * lam))
      (productPrior m (gaussianReal 0 1)) ∧
    0 < ∫ θ : Fin m → ℝ, ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
      ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (θ j))) ^ ((m : ℝ) * lam)
      ∂productPrior m (gaussianReal 0 1) ∧
    (∫ θ : Fin m → ℝ, ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
      ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (θ j))) ^ ((m : ℝ) * lam)
      ∂productPrior m (gaussianReal 0 1)) ≤
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ^ ((m : ℝ) * lam) *
        (m : ℝ) * Real.exp (((m : ℝ) * lam) ^ 2 / 2) := by
  let p : ℝ := (m : ℝ) * lam; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p := mul_pos hm_pos hlam
  let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  let Φ : (Fin m → ℝ) → ℝ := fun θ ↦ (c₀ * ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (θ j))) ^ p
  have hΦ_pos : ∀ θ : Fin m → ℝ, 0 < Φ θ := fun θ ↦
    have : 0 < ∑ j : Fin m, Real.exp (θ j) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos (θ j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    Real.rpow_pos_of_pos (by positivity) p
  have hΦ_le : ∀ θ : Fin m → ℝ, Φ θ ≤ c₀ ^ p * ∑ j : Fin m, Real.exp (p * θ j) := fun θ ↦ by
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ θ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have havg_le : (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (θ j) ≤ Real.exp (θ j₀) :=
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j hj ↦
        Real.exp_le_exp.mpr (hj₀ j hj)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
        (inv_nonneg.mpr hm_pos.le)).trans_eq (inv_mul_cancel_left₀ hm_pos.ne' _)
    have havg_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (θ j) :=
      mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    calc Φ θ = c₀ ^ p * ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (θ j)) ^ p :=
          Real.mul_rpow hc₀_pos.le havg_nn
      _ ≤ c₀ ^ p * Real.exp (p * θ j₀) := by
          rw [mul_comm p (θ j₀), Real.exp_mul]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow havg_nn havg_le hp_pos.le)
            (by positivity)
      _ ≤ c₀ ^ p * ∑ j : Fin m, Real.exp (p * θ j) := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j : Fin m ↦ Real.exp (p * θ j))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)) (by positivity)
  let πm : Measure (Fin m → ℝ) := productPrior m (gaussianReal 0 1)
  have hint_coord : ∀ j : Fin m, Integrable (fun θ : Fin m → ℝ ↦ Real.exp (p * θ j)) πm :=
    fun j ↦ by
      rw [show πm = Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1) from productPrior_def _ _]
      exact integrable_comp_eval (μ := fun _ : Fin m ↦ gaussianReal 0 1) (i := j)
        (f := fun z : ℝ ↦ Real.exp (p * z)) (integrable_exp_mul_gaussianReal p)
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum Finset.univ
    (f := fun (j : Fin m) (θ : Fin m → ℝ) ↦ Real.exp (p * θ j)) (fun j _ ↦ hint_coord j)
  have hint_maj := hsum_int.const_mul (c₀ ^ p)
  have hΦ_cont : Continuous Φ := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp_pos.le
  have hΦ_int : Integrable Φ πm := hint_maj.mono' hΦ_cont.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ (Real.norm_of_nonneg (hΦ_pos θ).le).trans_le (hΦ_le θ))
  have hZ_pos : 0 < ∫ θ, Φ θ ∂πm := by
    rw [integral_pos_iff_support_of_nonneg (fun θ ↦ (hΦ_pos θ).le) hΦ_int,
      eq_univ_of_forall fun θ ↦ Function.mem_support.mpr (hΦ_pos θ).ne', measure_univ]
    exact zero_lt_one
  refine ⟨hΦ_int, hZ_pos, (integral_mono hΦ_int hint_maj hΦ_le).trans_eq ?_⟩
  rw [integral_const_mul, hsum_eq]
  have hcoord_eq : ∀ j : Fin m, ∫ θ : Fin m → ℝ, Real.exp (p * θ j) ∂πm =
      Real.exp (p ^ 2 / 2) := fun j ↦ by
    have hmap : πm.map (fun θ : Fin m → ℝ ↦ θ j) = gaussianReal 0 1 := by
      rw [show πm = Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1) from productPrior_def _ _]
      exact (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j).map_eq
    have hcomp : ∫ z : ℝ, Real.exp (p * z) ∂(πm.map fun θ ↦ θ j) =
        ∫ θ : Fin m → ℝ, Real.exp (p * θ j) ∂πm :=
      integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)
    rw [← hcomp, hmap]
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) p
  simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [c₀, p]; ring

end GaussianScaleCounterexample

end Papers.arxiv_2610_01818
