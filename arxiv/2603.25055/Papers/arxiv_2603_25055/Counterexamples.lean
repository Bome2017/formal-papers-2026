module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Stepanov, "Kendall Correlation
   Coefficient for non-Identically Distributed Variables", arXiv:2603.25055,
   https://arxiv.org/abs/2603.25055v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2603_25055.BivariateNormalExample
public import Papers.arxiv_2603_25055.BivariateParetoExample
public import Papers.arxiv_2603_25055.Consistency
public import Papers.arxiv_2603_25055.FGMExample

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Data.Nat.Log
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Full-Space Counterexamples, Refutations, and Section 3 Weak Consistency

This module provides infinite-product probability-space realizations satisfying **all** Section 1
standing hypotheses of Alexei Stepanov, *"Kendall Correlation Coefficient for non-Identically
Distributed Variables"* (`arXiv:2603.25055v1`, lines 133–145): mutually independent sequences
`(X_i, Y_i)` (`i ∈ ℕ`) with bivariate Lebesgue densities `f_i`, absolutely continuous joint laws,
atom-free marginal distributions, and pairwise distinct laws (`P_i ≠ P_j` for `i ≠ j`).

## Main declarations

* `Papers.arxiv_2603_25055.standingHypotheses_nonempty`: joint non-vacuity witness for all
  Section 1 standing hypotheses with pairwise distinct FGM laws.
* `Papers.arxiv_2603_25055.disprove_theorem2_2_range`: full standing-hypothesis refutation of
  the claimed range `τ_n, τ ∈ [0, 1]` (Theorem 2.2, lines 141 & 225–227), achieving
  `τ_n ≤ -1/5` for all `n ≥ 2` and `τ_n → -2/9 ∉ [0, 1]`.
* `Papers.arxiv_2603_25055.disprove_theorem2_2_convergence`: full standing-hypothesis refutation
  of unconditional full-sequence convergence in Theorem 2.2 (lines 225–241), exhibiting a pairwise
  distinct FGM sequence with `τ_{4^{2m+1}} ≥ 1/12` and `τ_{4^{2m+2}} ≤ -1/12`.
* `Papers.arxiv_2603_25055.disprove_theorem2_3_unconditional`: refutation of unconditioned
  full-sequence convergence in probability in Theorem 2.3 (lines 244–248) on the same sequence.
* `Papers.arxiv_2603_25055.tendstoInMeasure_fgm_inv`,
  `Papers.arxiv_2603_25055.tendstoInMeasure_fgm_three_fifths_sub_inv`,
  `Papers.arxiv_2603_25055.tendstoInMeasure_bivariatePareto_nat`,
  `Papers.arxiv_2603_25055.tendstoInMeasure_bivariateStdNormal_sin`: concrete infinite-product
  weak consistency `\tilde{τ}_n →^p τ` for Section 3 Examples 2.1, 2.2, 3, and 1.1.
* `Papers.arxiv_2603_25055.erratum_bivariateNormalDensity_missing_factor`: erratum counterexample
  for the missing `(1 - t_i^2)` factor in the exponent of the bivariate normal integrand on
  line 318 (`∫ = 4/3 ≠ 1` at `t = 1/2`).

## Source correspondence

* Section 1 (`Kendall_non-Identically_Distributed.tex`, lines 133–145):
  `standingHypotheses_nonempty`.
* Section 2, Theorems 2.2 & 2.3 (`Kendall_non-Identically_Distributed.tex`, lines 225–248):
  `disprove_theorem2_2_range`, `disprove_theorem2_2_convergence`,
  `disprove_theorem2_3_unconditional`.
* Section 3, Examples 1.1, 2.1, 2.2, 3 (`Kendall_non-Identically_Distributed.tex`, lines 318,
  380, 398, 400, 420): `tendstoInMeasure_bivariateStdNormal_sin`, `tendstoInMeasure_fgm_inv`,
  `tendstoInMeasure_fgm_three_fifths_sub_inv`, `tendstoInMeasure_bivariatePareto_nat`,
  `erratum_bivariateNormalDensity_missing_factor`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_25055

private def coordX (i : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω i).1

private def coordY (i : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω i).2

private lemma measurable_coordX (i : ℕ) : Measurable (coordX i) :=
  measurable_fst.comp (measurable_pi_apply i)

private lemma measurable_coordY (i : ℕ) : Measurable (coordY i) :=
  measurable_snd.comp (measurable_pi_apply i)

private lemma iIndepFun_coord (P : ℕ → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (P i)] :
    iIndepFun (fun i ω ↦ (coordX i ω, coordY i ω)) (Measure.infinitePi P) :=
  ProbabilityTheory.iIndepFun_infinitePi (P := P) (X := fun _ ↦ (id : ℝ × ℝ → ℝ × ℝ))
    fun _ ↦ measurable_id

private lemma map_coord_eq (P : ℕ → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (P i)] (i : ℕ) :
    (Measure.infinitePi P).map (fun ω ↦ (coordX i ω, coordY i ω)) = P i :=
  Measure.infinitePi_map_eval P i

private lemma nullSingletonClass_fst_of_withDensity (f : ℝ × ℝ → ℝ) :
    NullSingletonClass (volume.withDensity (fun p ↦ ENNReal.ofReal (f p))).fst :=
  ⟨fun x ↦ by
    have hpre : (Prod.fst ⁻¹' ({x} : Set ℝ)) = ({x} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [Measure.fst_apply (measurableSet_singleton x), hpre,
      withDensity_apply _ ((measurableSet_singleton x).prod MeasurableSet.univ)]
    have hnull : volume (({x} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact setLIntegral_measure_zero _ _ hnull⟩

private lemma nullSingletonClass_snd_of_withDensity (f : ℝ × ℝ → ℝ) :
    NullSingletonClass (volume.withDensity (fun p ↦ ENNReal.ofReal (f p))).snd :=
  ⟨fun y ↦ by
    have hpre : (Prod.snd ⁻¹' ({y} : Set ℝ)) = (univ : Set ℝ) ×ˢ ({y} : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [Measure.snd_apply (measurableSet_singleton y), hpre,
      withDensity_apply _ (MeasurableSet.univ.prod (measurableSet_singleton y))]
    have hnull : volume ((univ : Set ℝ) ×ˢ ({y} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact setLIntegral_measure_zero _ _ hnull⟩

private lemma nullSingletonClass_map_coordX (P : ℕ → Measure (ℝ × ℝ))
    [∀ i, IsProbabilityMeasure (P i)] {f : ℕ → ℝ × ℝ → ℝ}
    (hP : ∀ i, P i = volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) (i : ℕ) :
    NullSingletonClass ((Measure.infinitePi P).map (coordX i)) := by
  have hfst : (Measure.infinitePi P).map (coordX i) = (P i).fst := by
    rw [Measure.fst, ← map_coord_eq P i,
      Measure.map_map measurable_fst ((measurable_coordX i).prodMk (measurable_coordY i))]
    rfl
  rw [hfst, hP i]
  exact nullSingletonClass_fst_of_withDensity (f i)

private lemma nullSingletonClass_map_coordY (P : ℕ → Measure (ℝ × ℝ))
    [∀ i, IsProbabilityMeasure (P i)] {f : ℕ → ℝ × ℝ → ℝ}
    (hP : ∀ i, P i = volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) (i : ℕ) :
    NullSingletonClass ((Measure.infinitePi P).map (coordY i)) := by
  have hsnd : (Measure.infinitePi P).map (coordY i) = (P i).snd := by
    rw [Measure.snd, ← map_coord_eq P i,
      Measure.map_map measurable_snd ((measurable_coordX i).prodMk (measurable_coordY i))]
    rfl
  rw [hsnd, hP i]
  exact nullSingletonClass_snd_of_withDensity (f i)

private lemma ac_map_coord (P : ℕ → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (P i)]
    {f : ℕ → ℝ × ℝ → ℝ}
    (hP : ∀ i, P i = volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) (i : ℕ) :
    ((Measure.infinitePi P).map (fun ω ↦ (coordX i ω, coordY i ω))) ≪ volume := by
  rw [map_coord_eq P i, hP i]
  exact withDensity_absolutelyContinuous _ _

private lemma nonIdenticalKendallTau_coord_eq (P : ℕ → Measure (ℝ × ℝ))
    [∀ i, IsProbabilityMeasure (P i)] (n : ℕ) :
    nonIdenticalKendallTau (Measure.infinitePi P)
        (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i) =
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ P i) := by
  rw [nonIdenticalKendallTau_eq_nonIdenticalKendallTauOfLaws (Measure.infinitePi P)
    (fun i : Fin n ↦ measurable_coordX i) (fun i : Fin n ↦ measurable_coordY i)
    (fun i j hij ↦ ((iIndepFun_coord P).precomp Fin.val_injective).indepFun hij)]
  congr 1
  funext i
  exact map_coord_eq P i.val

private lemma fgmLaw_pairwise_ne {t : ℕ → ℝ} (ht_bd : ∀ i, |t i| ≤ 1)
    (ht_inj : Function.Injective t) :
    Pairwise fun i j ↦ fgmLaw (t i) ≠ fgmLaw (t j) := by
  intro i j hij hlaw
  have htau : ProbabilityTheory.kendallTau (fgmLaw (t i)) =
      ProbabilityTheory.kendallTau (fgmLaw (t j)) :=
    congrArg ProbabilityTheory.kendallTau hlaw
  rw [kendallTau_fgmLaw (ht_bd i), kendallTau_fgmLaw (ht_bd j)] at htau
  exact hij (ht_inj (by linarith))

private lemma tendsto_of_tendstoInMeasure_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {a : ℕ → ℝ} {τ : ℝ}
    (hZ : TendstoInMeasure μ Z atTop (fun _ ↦ τ))
    (hsub : TendstoInMeasure μ (fun n ω ↦ Z n ω - a n) atTop 0) :
    Tendsto a atTop (𝓝 τ) := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm] at hZ hsub
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have ht1 := hZ δ hδ
  have ht2 := hsub δ hδ
  have hsum : Tendsto
      (fun n ↦ μ {ω | δ ≤ ‖Z n ω - τ‖} + μ {ω | δ ≤ ‖Z n ω - a n - 0‖}) atTop (𝓝 (0 + 0)) :=
    ht1.add ht2
  rw [add_zero] at hsum
  have hev : ∀ᶠ n in atTop,
      μ {ω | δ ≤ ‖Z n ω - τ‖} + μ {ω | δ ≤ ‖Z n ω - a n - 0‖} < 1 :=
    (tendsto_nhds.mp hsum) (Set.Iio (1 : ℝ≥0∞)) (isOpen_Iio) (by simp)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hge
  rw [not_lt, Real.dist_eq] at hge
  have huniv_sub : (Set.univ : Set Ω) ⊆
      {ω | δ ≤ ‖Z n ω - τ‖} ∪ {ω | δ ≤ ‖Z n ω - a n - 0‖} := by
    intro ω _
    have htri : ‖a n - τ‖ ≤ ‖Z n ω - a n‖ + ‖Z n ω - τ‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub (a n) (Z n ω) τ
      rw [norm_sub_rev (a n) (Z n ω)] at h
      exact h
    by_cases h1 : δ ≤ ‖Z n ω - τ‖
    · exact Or.inl h1
    · refine Or.inr ?_
      rw [not_le] at h1
      simp only [Set.mem_ofPred_eq, sub_zero]
      rw [Real.norm_eq_abs] at htri
      have h2δ : 2 * δ < ε := by dsimp [δ]; linarith
      linarith
  have h1_le : (1 : ℝ≥0∞) ≤
      μ {ω | δ ≤ ‖Z n ω - τ‖} + μ {ω | δ ≤ ‖Z n ω - a n - 0‖} := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ ({ω | δ ≤ ‖Z n ω - τ‖} ∪ {ω | δ ≤ ‖Z n ω - a n - 0‖}) := measure_mono huniv_sub
      _ ≤ μ {ω | δ ≤ ‖Z n ω - τ‖} + μ {ω | δ ≤ ‖Z n ω - a n - 0‖} := measure_union_le _ _
  exact absurd (h1_le.trans_lt (hN n hn)) (lt_irrefl 1)

private lemma affine_inv_shift_injective (a b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) :
    Function.Injective (fun i : ℕ ↦ a + b / ((i : ℝ) + c)) := by
  intro i j hij
  have hdiv : b / ((i : ℝ) + c) = b / ((j : ℝ) + c) := by linarith
  have hi : (i : ℝ) + c ≠ 0 := by positivity
  have hj : (j : ℝ) + c ≠ 0 := by positivity
  field_simp [hb, hi, hj] at hdiv
  exact_mod_cast (by linarith : (i : ℝ) = (j : ℝ))

private lemma fgm_standingHypotheses_exists {t : ℕ → ℝ} (ht_bd : ∀ i, |t i| ≤ 1)
    (ht_inj : Function.Injective t) :
    ∃ (μ : Measure (ℕ → ℝ × ℝ)) (_ : IsProbabilityMeasure μ),
      (∀ i, Measurable (coordX i)) ∧ (∀ i, Measurable (coordY i)) ∧
      iIndepFun (fun i ω ↦ (coordX i ω, coordY i ω)) μ ∧
      (∀ i, Measurable (fgmDensity (t i))) ∧ (∀ i p, 0 ≤ fgmDensity (t i) p) ∧
      (∀ i, ∫ p : ℝ × ℝ, fgmDensity (t i) p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (coordX i ω, coordY i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (fgmDensity (t i) p))) ∧
      (∀ i, (μ.map (fun ω ↦ (coordX i ω, coordY i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (coordX i))) ∧
      (∀ i, NullSingletonClass (μ.map (coordY i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (coordX i ω, coordY i ω)) ≠
        μ.map (fun ω ↦ (coordX j ω, coordY j ω))) ∧
      (∀ n : ℕ, nonIdenticalKendallTau μ
          (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i) =
        nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (t i))) := by
  let P : ℕ → Measure (ℝ × ℝ) := fun i ↦ fgmLaw (t i)
  have hP_prob : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ isProbabilityMeasure_fgmLaw (ht_bd i)
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi P
  have hP_dens : ∀ i, P i = volume.withDensity (fun p ↦ ENNReal.ofReal (fgmDensity (t i) p)) :=
    fun i ↦ fgmLaw_def (t i)
  have hpair : Pairwise fun i j ↦
      μ.map (fun ω ↦ (coordX i ω, coordY i ω)) ≠ μ.map (fun ω ↦ (coordX j ω, coordY j ω)) := by
    intro i j hij
    rw [map_coord_eq P i, map_coord_eq P j]
    exact fgmLaw_pairwise_ne ht_bd ht_inj hij
  exact ⟨μ, inferInstance, measurable_coordX, measurable_coordY, iIndepFun_coord P,
    fun i ↦ measurable_fgmDensity (t i), fun i p ↦ fgmDensity_nonneg (ht_bd i) p,
    fun i ↦ integral_fgmDensity_eq_one (t i),
    fun i ↦ (map_coord_eq P i).trans (hP_dens i), ac_map_coord P hP_dens,
    nullSingletonClass_map_coordX P hP_dens, nullSingletonClass_map_coordY P hP_dens, hpair,
    fun n ↦ nonIdenticalKendallTau_coord_eq P n⟩

private lemma fgm_weakConsistency_of_tendsto {t : ℕ → ℝ} {τ : ℝ}
    (ht_bd : ∀ i, |t i| ≤ 1) (ht_inj : Function.Injective t)
    (htau_laws : Tendsto (fun n ↦ nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (t i)))
      atTop (𝓝 τ)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ) (f : ℕ → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (X i ω, Y i ω)) ≠ μ.map (fun ω ↦ (X j ω, Y j ω))) ∧
      Tendsto (fun n ↦ nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (𝓝 τ) ∧
      TendstoInMeasure μ
        (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (fun _ ↦ τ) := by
  rcases fgm_standingHypotheses_exists ht_bd ht_inj with
    ⟨μ, _, hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair, htau_eq⟩
  have htau : Tendsto (fun n ↦ nonIdenticalKendallTau μ
      (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i)) atTop (𝓝 τ) := by
    rw [funext htau_eq]
    exact htau_laws
  have hp : TendstoInMeasure μ
      (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i))
      atTop (fun _ ↦ τ) :=
    tendstoInMeasure_rankKendallTauRV_of_tendsto μ hX hY hindep hatomX htau
  exact ⟨ℕ → ℝ × ℝ, inferInstance, μ, inferInstance, coordX, coordY, fun i ↦ fgmDensity (t i),
    hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair, htau, hp⟩

/-! ### 1. Joint Non-Vacuity of Section 1 Standing Hypotheses -/

/-- **Non-vacuity of Section 1 standing hypotheses** (`Kendall_non-Identically_Distributed.tex`,
lines 133–139): there exist a probability space `(Ω, μ)`, a sequence of mutually independent
bivariate random vectors `(X_i, Y_i)`, nonnegative measurable bivariate densities `f_i` integrating
to `1`, with `jointLaw` equal to `volume.withDensity (ofReal ∘ f_i)`, absolute continuity
`≪ volume`, atom-free marginals, and pairwise distinct joint laws. -/
theorem standingHypotheses_nonempty :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ) (f : ℕ → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (X i ω, Y i ω)) ≠ μ.map (fun ω ↦ (X j ω, Y j ω))) := by
  let t : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 2)
  have ht_bd : ∀ i, |t i| ≤ 1 := fun i ↦ by
    dsimp [t]
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
  have ht_inj : Function.Injective t := by
    simpa [t] using affine_inv_shift_injective 0 1 2 one_ne_zero (by norm_num)
  rcases fgm_standingHypotheses_exists ht_bd ht_inj with
    ⟨μ, _, hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair, _⟩
  exact ⟨ℕ → ℝ × ℝ, inferInstance, μ, inferInstance, coordX, coordY, fun i ↦ fgmDensity (t i),
    hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair⟩

/-! ### 2. Full Standing-Hypothesis Disproofs of Theorems 2.2 and 2.3 -/

/-- **Refutation of Theorem 2.2 range `[0, 1]`** (`Kendall_non-Identically_Distributed.tex`,
lines 141 & 225–227): under all Section 1 standing hypotheses (including mutual independence,
bivariate Lebesgue densities `f_i`, atom-free marginals, and pairwise distinct laws), choosing
negative FGM parameters `t_i = -(1 - 1/(i + 10))` yields `τ_n ≤ -1/5 ∉ [0, 1]` for all `n ≥ 2`
and `τ_n → -2/9 ∉ [0, 1]`. -/
theorem disprove_theorem2_2_range :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ) (f : ℕ → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (X i ω, Y i ω)) ≠ μ.map (fun ω ↦ (X j ω, Y j ω))) ∧
      (∀ n : ℕ, 2 ≤ n →
        nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i) ≤ -(1 / 5)) ∧
      (∀ n : ℕ, 2 ≤ n →
        nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i) ∉
          Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun n ↦ nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (𝓝 (-(2 / 9))) ∧
      (-(2 / 9 : ℝ)) ∉ Set.Icc (0 : ℝ) 1 := by
  let t : ℕ → ℝ := fun i ↦ -(1 - 1 / ((i : ℝ) + 10))
  have ht_le : ∀ i : ℕ, t i ≤ -(9 / 10) := fun i ↦ by
    dsimp [t]
    have hle : 1 / ((i : ℝ) + 10) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    linarith
  have ht_ge : ∀ i : ℕ, -1 ≤ t i := fun i ↦ by
    dsimp [t]
    have hpos : 0 < 1 / ((i : ℝ) + 10) := by positivity
    linarith
  have ht_bd : ∀ i, |t i| ≤ 1 := fun i ↦ abs_le.mpr ⟨ht_ge i, (ht_le i).trans (by norm_num)⟩
  have ht_inj : Function.Injective t := by
    have hinj := affine_inv_shift_injective (-1) 1 10 one_ne_zero (by norm_num)
    rwa [show (fun i : ℕ ↦ -1 + 1 / ((i : ℝ) + 10)) = t by funext i; dsimp [t]; ring] at hinj
  rcases fgm_standingHypotheses_exists ht_bd ht_inj with
    ⟨μ, _, hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair, htau_eq⟩
  have htau_le : ∀ n : ℕ, 2 ≤ n →
      nonIdenticalKendallTau μ (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i) ≤
        -(1 / 5) := by
    intro n hn
    rw [htau_eq n, nonIdenticalKendallTauOfLaws_fgmLaw hn (fun i ↦ ht_bd i.val)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum : (∑ i : Fin n, t i.val) ≤ (n : ℝ) * (-(9 / 10)) := by
      calc (∑ i : Fin n, t i.val) ≤ ∑ _i : Fin n, (-(9 / 10) : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ ht_le i.val
        _ = (n : ℝ) * (-(9 / 10)) := by simp
    calc 2 * (∑ i : Fin n, t i.val) / (9 * (n : ℝ))
        ≤ 2 * ((n : ℝ) * (-(9 / 10))) / (9 * (n : ℝ)) := by gcongr
      _ = -(1 / 5) := by field_simp [hn_pos.ne']; ring
  have hnot_mem : ∀ n : ℕ, 2 ≤ n →
      nonIdenticalKendallTau μ (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i) ∉
        Set.Icc (0 : ℝ) 1 := fun n hn hmem ↦ by
    linarith [htau_le n hn, hmem.1]
  have hinv_tendsto :
      Tendsto (fun n : ℕ ↦ (∑ i : Fin n, 1 / ((i : ℝ) + 10)) / (n : ℝ)) atTop (𝓝 0) := by
    have hfgm_inv := tendsto_nonIdenticalKendallTauOfLaws_fgmLaw_inv
    have heq_inv : ∀ᶠ n : ℕ in atTop,
        (9 / 2 : ℝ) *
          nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (1 / ((i : ℝ) + 1))) =
        (∑ i : Fin n, 1 / ((i : ℝ) + 1)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [nonIdenticalKendallTauOfLaws_fgmLaw hn (fun i ↦ by
        rw [abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity))]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hces : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, 1 / ((i : ℝ) + 1)) / (n : ℝ))
        atTop (𝓝 0) := by
      rw [← tendsto_congr' heq_inv]
      simpa using hfgm_inv.const_mul (9 / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hces ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have htend :
      Tendsto (fun n ↦ nonIdenticalKendallTau μ (fun i : Fin n ↦ coordX i)
          (fun i : Fin n ↦ coordY i)) atTop (𝓝 (-(2 / 9))) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        nonIdenticalKendallTau μ (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i) =
          -(2 / 9) + (2 / 9) * ((∑ i : Fin n, 1 / ((i : ℝ) + 10)) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [htau_eq n, nonIdenticalKendallTauOfLaws_fgmLaw hn (fun i ↦ ht_bd i.val)]
      have hsplit : (∑ i : Fin n, t i.val) =
          -(n : ℝ) + ∑ i : Fin n, 1 / ((i : ℝ) + 10) := by
        have hrew : ∀ i : Fin n, t i.val = -1 + 1 / ((i : ℝ) + 10) := fun i ↦ by
          dsimp [t]; ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsplit]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    rw [tendsto_congr' heq]
    simpa using (tendsto_const_nhds (x := -(2 / 9 : ℝ))).add (hinv_tendsto.const_mul (2 / 9))
  exact ⟨ℕ → ℝ × ℝ, inferInstance, μ, inferInstance, coordX, coordY, fun i ↦ fgmDensity (t i),
    hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair,
    htau_le, hnot_mem, htend, by rw [Set.mem_Icc]; norm_num⟩

private def fgmBlockSign (i : ℕ) : ℝ :=
  if Even (Nat.log 4 i) then 1 else -1

private def fgmOscParam (i : ℕ) : ℝ :=
  fgmBlockSign i * (1 - 1 / ((i : ℝ) + 10))

private lemma abs_fgmBlockSign (i : ℕ) : |fgmBlockSign i| = 1 := by
  unfold fgmBlockSign
  split_ifs <;> norm_num

private lemma abs_fgmOscParam (i : ℕ) : |fgmOscParam i| = 1 - 1 / ((i : ℝ) + 10) := by
  have hpos : 0 ≤ 1 - 1 / ((i : ℝ) + 10) := by
    have hle : 1 / ((i : ℝ) + 10) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
    linarith
  rw [fgmOscParam, abs_mul, abs_fgmBlockSign, one_mul, abs_of_nonneg hpos]

private lemma abs_fgmOscParam_le_one (i : ℕ) : |fgmOscParam i| ≤ 1 := by
  rw [abs_fgmOscParam]
  have hpos : 0 ≤ 1 / ((i : ℝ) + 10) := by positivity
  linarith

private lemma fgmOscParam_injective : Function.Injective fgmOscParam := by
  intro i j hij
  have habs := congrArg abs hij
  rw [abs_fgmOscParam, abs_fgmOscParam] at habs
  have hinv : 1 / ((i : ℝ) + 10) = 1 / ((j : ℝ) + 10) := by linarith
  have hi : (i : ℝ) + 10 ≠ 0 := by positivity
  have hj : (j : ℝ) + 10 ≠ 0 := by positivity
  field_simp [hi, hj] at hinv
  exact_mod_cast (by linarith : (i : ℝ) = (j : ℝ))

private lemma sum_fgmOscParam_odd_pow (m : ℕ) :
    (17 / 40 : ℝ) * ((4 ^ (2 * m + 1) : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range (4 ^ (2 * m + 1)), fgmOscParam i := by
  have hle_pow : 4 ^ (2 * m) ≤ 4 ^ (2 * m + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.sum_range_add_sum_Ico _ hle_pow]
  have hfirst :
      -((4 ^ (2 * m) : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (4 ^ (2 * m)), fgmOscParam i := by
    calc -((4 ^ (2 * m) : ℕ) : ℝ)
        = ∑ _i ∈ Finset.range (4 ^ (2 * m)), (-1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range (4 ^ (2 * m)), fgmOscParam i :=
          Finset.sum_le_sum fun i _ ↦ (abs_le.mp (abs_fgmOscParam_le_one i)).1
  have hsecond :
      (9 / 10 : ℝ) * ((4 ^ (2 * m + 1) - 4 ^ (2 * m) : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.Ico (4 ^ (2 * m)) (4 ^ (2 * m + 1)), fgmOscParam i := by
    calc (9 / 10 : ℝ) * ((4 ^ (2 * m + 1) - 4 ^ (2 * m) : ℕ) : ℝ)
        = ∑ _i ∈ Finset.Ico (4 ^ (2 * m)) (4 ^ (2 * m + 1)), (9 / 10 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Finset.Ico (4 ^ (2 * m)) (4 ^ (2 * m + 1)), fgmOscParam i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
          have hge : 2 * m ≤ Nat.log 4 i := Nat.le_log_of_pow_le (by omega) hlo
          have hpos : 0 < 4 ^ (2 * m) := by positivity
          have hne : i ≠ 0 := by omega
          have hlt : Nat.log 4 i < 2 * m + 1 := Nat.log_lt_of_lt_pow hne hhi
          have hlog : Nat.log 4 i = 2 * m := by omega
          have hsign : fgmBlockSign i = 1 := by simp [fgmBlockSign, hlog]
          have hle : 1 / ((i : ℝ) + 10) ≤ 1 / 10 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
          rw [fgmOscParam, hsign, one_mul]
          linarith
  have hcast_sub :
      ((4 ^ (2 * m + 1) - 4 ^ (2 * m) : ℕ) : ℝ) =
      ((4 ^ (2 * m + 1) : ℕ) : ℝ) - ((4 ^ (2 * m) : ℕ) : ℝ) :=
    Nat.cast_sub hle_pow
  have hpow_succ : ((4 ^ (2 * m + 1) : ℕ) : ℝ) = 4 * ((4 ^ (2 * m) : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  linarith

private lemma sum_fgmOscParam_even_pow (m : ℕ) :
    (∑ i ∈ Finset.range (4 ^ (2 * m + 2)), fgmOscParam i) ≤
      -(17 / 40 : ℝ) * ((4 ^ (2 * m + 2) : ℕ) : ℝ) := by
  have hle_pow : 4 ^ (2 * m + 1) ≤ 4 ^ (2 * m + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.sum_range_add_sum_Ico _ hle_pow]
  have hfirst :
      (∑ i ∈ Finset.range (4 ^ (2 * m + 1)), fgmOscParam i) ≤
        ((4 ^ (2 * m + 1) : ℕ) : ℝ) := by
    calc (∑ i ∈ Finset.range (4 ^ (2 * m + 1)), fgmOscParam i)
        ≤ ∑ _i ∈ Finset.range (4 ^ (2 * m + 1)), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (abs_le.mp (abs_fgmOscParam_le_one i)).2
      _ = ((4 ^ (2 * m + 1) : ℕ) : ℝ) := by simp
  have hsecond :
      (∑ i ∈ Finset.Ico (4 ^ (2 * m + 1)) (4 ^ (2 * m + 2)), fgmOscParam i) ≤
        -(9 / 10 : ℝ) * ((4 ^ (2 * m + 2) - 4 ^ (2 * m + 1) : ℕ) : ℝ) := by
    calc (∑ i ∈ Finset.Ico (4 ^ (2 * m + 1)) (4 ^ (2 * m + 2)), fgmOscParam i)
        ≤ ∑ _i ∈ Finset.Ico (4 ^ (2 * m + 1)) (4 ^ (2 * m + 2)), (-(9 / 10) : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
          have hge : 2 * m + 1 ≤ Nat.log 4 i := Nat.le_log_of_pow_le (by omega) hlo
          have hpos : 0 < 4 ^ (2 * m + 1) := by positivity
          have hne : i ≠ 0 := by omega
          have hlt : Nat.log 4 i < 2 * m + 2 := Nat.log_lt_of_lt_pow hne hhi
          have hlog : Nat.log 4 i = 2 * m + 1 := by omega
          have hnot_even : ¬ Even (2 * m + 1) := by simp
          have hsign : fgmBlockSign i = -1 := by simp [fgmBlockSign, hlog, hnot_even]
          have hle : 1 / ((i : ℝ) + 10) ≤ 1 / 10 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
          rw [fgmOscParam, hsign, neg_one_mul]
          linarith
      _ = -(9 / 10 : ℝ) * ((4 ^ (2 * m + 2) - 4 ^ (2 * m + 1) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  have hcast_sub :
      ((4 ^ (2 * m + 2) - 4 ^ (2 * m + 1) : ℕ) : ℝ) =
      ((4 ^ (2 * m + 2) : ℕ) : ℝ) - ((4 ^ (2 * m + 1) : ℕ) : ℝ) :=
    Nat.cast_sub hle_pow
  have hpow_succ : ((4 ^ (2 * m + 2) : ℕ) : ℝ) = 4 * ((4 ^ (2 * m + 1) : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  linarith

private lemma oscFGM_odd_ge (m : ℕ) :
    1 / 12 ≤ nonIdenticalKendallTauOfLaws
      (fun i : Fin (4 ^ (2 * m + 1)) ↦ fgmLaw (fgmOscParam i)) := by
  have hn : 2 ≤ 4 ^ (2 * m + 1) := by
    calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [nonIdenticalKendallTauOfLaws_fgmLaw hn (fun i ↦ abs_fgmOscParam_le_one i.val),
    Fin.sum_univ_eq_sum_range]
  have hpos : (0 : ℝ) < ((4 ^ (2 * m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hsum := sum_fgmOscParam_odd_pow m
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma oscFGM_even_le (m : ℕ) :
    nonIdenticalKendallTauOfLaws
      (fun i : Fin (4 ^ (2 * m + 2)) ↦ fgmLaw (fgmOscParam i)) ≤ -(1 / 12) := by
  have hn : 2 ≤ 4 ^ (2 * m + 2) := by
    calc 2 ≤ 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [nonIdenticalKendallTauOfLaws_fgmLaw hn (fun i ↦ abs_fgmOscParam_le_one i.val),
    Fin.sum_univ_eq_sum_range]
  have hpos : (0 : ℝ) < ((4 ^ (2 * m + 2) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hsum := sum_fgmOscParam_even_pow m
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma oscFGM_not_tendsto {μ : Measure (ℕ → ℝ × ℝ)}
    (htau_eq : ∀ n : ℕ, nonIdenticalKendallTau μ
        (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i) =
      nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ fgmLaw (fgmOscParam i))) :
    ¬ ∃ τ : ℝ, Tendsto (fun n : ℕ ↦
      nonIdenticalKendallTau μ (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i))
      atTop (𝓝 τ) := by
  rintro ⟨τ, hlim⟩
  have hge : ∀ m : ℕ, 1 / 12 ≤ nonIdenticalKendallTau μ
      (fun i : Fin (4 ^ (2 * m + 1)) ↦ coordX i)
      (fun i : Fin (4 ^ (2 * m + 1)) ↦ coordY i) := fun m ↦ by
    rw [htau_eq _]; exact oscFGM_odd_ge m
  have hle : ∀ m : ℕ, nonIdenticalKendallTau μ
      (fun i : Fin (4 ^ (2 * m + 2)) ↦ coordX i)
      (fun i : Fin (4 ^ (2 * m + 2)) ↦ coordY i) ≤ -(1 / 12) := fun m ↦ by
    rw [htau_eq _]; exact oscFGM_even_le m
  have hmono1 : StrictMono (fun m : ℕ ↦ 4 ^ (2 * m + 1)) := fun _ _ hab ↦
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hmono2 : StrictMono (fun m : ℕ ↦ 4 ^ (2 * m + 2)) := fun _ _ hab ↦
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hτ_ge : 1 / 12 ≤ τ :=
    ge_of_tendsto (hlim.comp hmono1.tendsto_atTop) (Eventually.of_forall hge)
  have hτ_le : τ ≤ -(1 / 12) :=
    le_of_tendsto (hlim.comp hmono2.tendsto_atTop) (Eventually.of_forall hle)
  linarith

/-- **Refutation of Theorem 2.2 full-sequence convergence**
(`Kendall_non-Identically_Distributed.tex`, lines 225–241): under all Section 1 standing
hypotheses (mutually independent sequence with bivariate Lebesgue densities `f_i`, atom-free
marginals, and pairwise distinct laws), `τ_n` takes values `≥ 1/12` along `4^(2m+1)` and `≤ -1/12`
along `4^(2m+2)`, so `τ_n` has no limit as `n → ∞`. -/
theorem disprove_theorem2_2_convergence :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ) (f : ℕ → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (X i ω, Y i ω)) ≠ μ.map (fun ω ↦ (X j ω, Y j ω))) ∧
      (∀ m : ℕ, 1 / 12 ≤ nonIdenticalKendallTau μ
        (fun i : Fin (4 ^ (2 * m + 1)) ↦ X i) (fun i : Fin (4 ^ (2 * m + 1)) ↦ Y i)) ∧
      (∀ m : ℕ, nonIdenticalKendallTau μ
        (fun i : Fin (4 ^ (2 * m + 2)) ↦ X i) (fun i : Fin (4 ^ (2 * m + 2)) ↦ Y i) ≤
          -(1 / 12)) ∧
      ¬ ∃ τ : ℝ, Tendsto (fun n ↦ nonIdenticalKendallTau μ
        (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i)) atTop (𝓝 τ) := by
  rcases fgm_standingHypotheses_exists abs_fgmOscParam_le_one fgmOscParam_injective with
    ⟨μ, _, hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair, htau_eq⟩
  exact ⟨ℕ → ℝ × ℝ, inferInstance, μ, inferInstance, coordX, coordY,
    fun i ↦ fgmDensity (fgmOscParam i),
    hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair,
    fun m ↦ by rw [htau_eq _]; exact oscFGM_odd_ge m,
    fun m ↦ by rw [htau_eq _]; exact oscFGM_even_le m,
    oscFGM_not_tendsto htau_eq⟩

/-- **Refutation of unconditioned Theorem 2.3** (`Kendall_non-Identically_Distributed.tex`,
lines 244–248 and Abstract/Section 1, lines 76 & 143): on the same bivariate-density sequence as
`disprove_theorem2_2_convergence`, the rank Kendall correlation coefficient `\tilde{τ}_n` has no
limit in probability as `n → ∞`. -/
theorem disprove_theorem2_3_unconditional :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ) (f : ℕ → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (X i ω, Y i ω)) ≠ μ.map (fun ω ↦ (X j ω, Y j ω))) ∧
      ¬ ∃ τ : ℝ, TendstoInMeasure μ
        (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (fun _ ↦ τ) := by
  rcases fgm_standingHypotheses_exists abs_fgmOscParam_le_one fgmOscParam_injective with
    ⟨μ, _, hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair, htau_eq⟩
  have hnot_p : ¬ ∃ τ : ℝ, TendstoInMeasure μ
      (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i))
      atTop (fun _ ↦ τ) := by
    rintro ⟨τ, hτ⟩
    have hsub := tendstoInMeasure_rankKendallTauRV_sub μ hX hY hindep hatomX
    exact oscFGM_not_tendsto htau_eq ⟨τ, tendsto_of_tendstoInMeasure_sub μ hτ hsub⟩
  exact ⟨ℕ → ℝ × ℝ, inferInstance, μ, inferInstance, coordX, coordY,
    fun i ↦ fgmDensity (fgmOscParam i),
    hX, hY, hindep, hf_m, hf_nn, hf_one, hlaw, hac, hatomX, hatomY, hpair, hnot_p⟩

/-! ### 3. Weak Consistency for Convergent Section 3 Examples -/

/-- **Weak consistency for Section 3, Example 2.1** (`t_i = 1 / i`, `i ≥ 1`):
realizes an independent sequence of FGM observations with `\tau_n → 0` and
`\tilde{τ}_n →^p 0`. -/
theorem tendstoInMeasure_fgm_inv :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ) (f : ℕ → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (X i ω, Y i ω)) ≠ μ.map (fun ω ↦ (X j ω, Y j ω))) ∧
      Tendsto (fun n ↦ nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (𝓝 0) ∧
      TendstoInMeasure μ
        (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (fun _ ↦ (0 : ℝ)) := by
  let t : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  have ht_bd : ∀ i, |t i| ≤ 1 := fun i ↦ by
    dsimp [t]; rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
  have ht_inj : Function.Injective t := by
    simpa [t] using affine_inv_shift_injective 0 1 1 one_ne_zero one_pos
  exact fgm_weakConsistency_of_tendsto ht_bd ht_inj
    tendsto_nonIdenticalKendallTauOfLaws_fgmLaw_inv

/-- **Weak consistency for Section 3, Example 2.2** (`t_i = 3 / 5 - 1 / i`, `i ≥ 1`):
realizes an independent sequence of FGM observations with `\tau_n → 2 / 15` and
`\tilde{τ}_n →^p 2 / 15`. -/
theorem tendstoInMeasure_fgm_three_fifths_sub_inv :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ) (f : ℕ → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (X i ω, Y i ω)) ≠ μ.map (fun ω ↦ (X j ω, Y j ω))) ∧
      Tendsto (fun n ↦ nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (𝓝 (2 / 15)) ∧
      TendstoInMeasure μ
        (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (fun _ ↦ (2 / 15 : ℝ)) := by
  let t : ℕ → ℝ := fun i ↦ 3 / 5 - 1 / ((i : ℝ) + 1)
  have ht_bd : ∀ i, |t i| ≤ 1 := fun i ↦ by
    dsimp [t]; rw [abs_le]
    have hpos : 0 < 1 / ((i : ℝ) + 1) := by positivity
    have hle : 1 / ((i : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
    constructor <;> linarith
  have ht_inj : Function.Injective t := by
    have hinj := affine_inv_shift_injective (3 / 5) (-1) 1 (by norm_num) one_pos
    rwa [show (fun i : ℕ ↦ 3 / 5 + -1 / ((i : ℝ) + 1)) = t by funext i; dsimp [t]; ring] at hinj
  exact fgm_weakConsistency_of_tendsto ht_bd ht_inj
    tendsto_nonIdenticalKendallTauOfLaws_fgmLaw_three_fifths_sub_inv

/-- **Weak consistency for Section 3, Example 3** (`t_i = i`, `i ≥ 1`):
realizes an independent sequence of bivariate Pareto observations with `\tau_n → 3 - 4 log 2`
and `\tilde{τ}_n →^p 3 - 4 log 2`. -/
theorem tendstoInMeasure_bivariatePareto_nat :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ) (f : ℕ → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (X i ω, Y i ω)) ≠ μ.map (fun ω ↦ (X j ω, Y j ω))) ∧
      Tendsto (fun n ↦ nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (𝓝 (3 - 4 * Real.log 2)) ∧
      TendstoInMeasure μ
        (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (fun _ ↦ (3 - 4 * Real.log 2 : ℝ)) := by
  let t : ℕ → ℝ := fun i ↦ (i : ℝ) + 1
  have ht_pos : ∀ i, 0 < t i := fun i ↦ by dsimp [t]; positivity
  let P : ℕ → Measure (ℝ × ℝ) := fun i ↦ bivariateParetoLaw (t i)
  let f : ℕ → ℝ × ℝ → ℝ := fun i ↦ bivariateParetoDensity (t i)
  have hP_prob : ∀ i, IsProbabilityMeasure (P i) := fun i ↦
    isProbabilityMeasure_bivariateParetoLaw (ht_pos i)
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi P
  have hP_dens : ∀ i, P i = volume.withDensity (fun p ↦ ENNReal.ofReal (f i p)) := fun i ↦
    bivariateParetoLaw_def (t i)
  have hpair : Pairwise fun i j ↦
      μ.map (fun ω ↦ (coordX i ω, coordY i ω)) ≠ μ.map (fun ω ↦ (coordX j ω, coordY j ω)) := by
    intro i j hij hlaw
    rw [map_coord_eq P i, map_coord_eq P j] at hlaw
    have hlc1 := lawCrossConcordance_bivariateParetoLaw (ht_pos i) one_pos
    have hlc2 := lawCrossConcordance_bivariateParetoLaw (ht_pos j) one_pos
    have hcongr :
        lawCrossConcordance (fun k : Fin 2 ↦ if k = 0 then bivariateParetoLaw 1 else P i) 0 1 =
        lawCrossConcordance (fun k : Fin 2 ↦ if k = 0 then bivariateParetoLaw 1 else P j) 0 1 := by
      simp only [lawCrossConcordance_def]
      rw [hlaw]
    rw [hlc1, hlc2] at hcongr
    have h1i : t i + 1 ≠ 0 := by linarith [ht_pos i]
    have h1j : t j + 1 ≠ 0 := by linarith [ht_pos j]
    have h2i : t i + 1 + 1 ≠ 0 := by linarith [ht_pos i]
    have h2j : t j + 1 + 1 ≠ 0 := by linarith [ht_pos j]
    have hfrac : t i / (t i + 1 + 1) = t j / (t j + 1 + 1) := by
      calc t i / (t i + 1 + 1)
          = (t i ^ 2 + t i) / ((t i + 1) * (t i + 1 + 1)) := by field_simp [h1i, h2i]
        _ = (t j ^ 2 + t j) / ((t j + 1) * (t j + 1 + 1)) := hcongr
        _ = t j / (t j + 1 + 1) := by field_simp [h1j, h2j]
    field_simp [h2i, h2j] at hfrac
    have hteq : t i = t j := by linarith
    exact hij (by exact_mod_cast (by linarith : (i : ℝ) = (j : ℝ)))
  have htau : Tendsto (fun n ↦ nonIdenticalKendallTau μ
      (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i))
      atTop (𝓝 (3 - 4 * Real.log 2)) := by
    have hrew : (fun n ↦ nonIdenticalKendallTau μ
        (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i)) =
        fun n ↦ nonIdenticalKendallTauOfLaws
          (fun i : Fin n ↦ bivariateParetoLaw ((i : ℝ) + 1)) :=
      funext fun n ↦ nonIdenticalKendallTau_coord_eq P n
    rw [hrew]
    exact tendsto_nonIdenticalKendallTauOfLaws_bivariateParetoLaw_nat
  have hp : TendstoInMeasure μ
      (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i))
      atTop (fun _ ↦ (3 - 4 * Real.log 2 : ℝ)) :=
    tendstoInMeasure_rankKendallTauRV_of_tendsto μ measurable_coordX measurable_coordY
      (iIndepFun_coord P) (nullSingletonClass_map_coordX P hP_dens) htau
  exact ⟨ℕ → ℝ × ℝ, inferInstance, μ, inferInstance, coordX, coordY, f,
    measurable_coordX, measurable_coordY, iIndepFun_coord P,
    fun i ↦ measurable_bivariateParetoDensity (t i),
    fun i p ↦ bivariateParetoDensity_nonneg (ht_pos i) p,
    fun i ↦ integral_bivariateParetoDensity_eq_one (ht_pos i),
    fun i ↦ (map_coord_eq P i).trans (hP_dens i), ac_map_coord P hP_dens,
    nullSingletonClass_map_coordX P hP_dens, nullSingletonClass_map_coordY P hP_dens, hpair,
    htau, hp⟩

private lemma abs_sin_nat_add_one_lt_one (i : ℕ) : |Real.sin ((i : ℝ) + 1)| < 1 := by
  refine lt_of_le_of_ne (Real.abs_sin_le_one _) fun heq ↦ ?_
  have hsq : Real.cos ((i : ℝ) + 1) ^ 2 = 0 := by
    have hsc := Real.sin_sq_add_cos_sq ((i : ℝ) + 1)
    have hs1 : Real.sin ((i : ℝ) + 1) ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    linarith
  have hcos : Real.cos ((i : ℝ) + 1) = 0 := sq_eq_zero_iff.mp hsq
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  have hne : 2 * (k : ℝ) + 1 ≠ 0 := by
    exact_mod_cast (by omega : (2 : ℤ) * k + 1 ≠ 0)
  have hpi_rat : (π : ℝ) = 2 * ((i : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
    field_simp [hne]; linarith
  exact irrational_pi ⟨2 * ((i : ℚ) + 1) / (2 * (k : ℚ) + 1), by push_cast; exact hpi_rat.symm⟩

private lemma sin_nat_add_one_injective :
    Function.Injective (fun i : ℕ ↦ Real.sin ((i : ℝ) + 1)) := by
  intro i j hij
  have hsub : Real.sin ((i : ℝ) + 1) - Real.sin ((j : ℝ) + 1) = 0 := sub_eq_zero.mpr hij
  rw [Real.sin_sub_sin] at hsub
  rcases mul_eq_zero.mp hsub with h1 | h2
  · have hsin0 : Real.sin ((((i : ℝ) + 1) - ((j : ℝ) + 1)) / 2) = 0 := by linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero, zero_mul] at hk
      exact_mod_cast (by linarith : (i : ℝ) = (j : ℝ))
    · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
      have hpi_rat : (π : ℝ) = ((i : ℝ) - (j : ℝ)) / (2 * (k : ℝ)) := by
        field_simp [hk']; linarith
      exact False.elim (irrational_pi ⟨((i : ℚ) - (j : ℚ)) / (2 * (k : ℚ)),
        by push_cast; exact hpi_rat.symm⟩)
  · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h2
    have hne : 2 * (k : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : (2 : ℤ) * k + 1 ≠ 0)
    have hpi_rat : (π : ℝ) = ((i : ℝ) + (j : ℝ) + 2) / (2 * (k : ℝ) + 1) := by
      field_simp [hne]; linarith
    exact False.elim (irrational_pi ⟨((i : ℚ) + (j : ℚ) + 2) / (2 * (k : ℚ) + 1),
      by push_cast; exact hpi_rat.symm⟩)

/-- **Weak consistency for Section 3, Example 1.1** (`t_i = sin(i)`, `i ≥ 1`):
realizes an independent sequence of standard bivariate normal observations with `\tau_n → 0`
and `\tilde{τ}_n →^p 0`. -/
theorem tendstoInMeasure_bivariateStdNormal_sin :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : ℕ → Ω → ℝ) (f : ℕ → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (Pairwise fun i j ↦
        μ.map (fun ω ↦ (X i ω, Y i ω)) ≠ μ.map (fun ω ↦ (X j ω, Y j ω))) ∧
      Tendsto (fun n ↦ nonIdenticalKendallTau μ (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (𝓝 0) ∧
      TendstoInMeasure μ
        (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ X i) (fun i : Fin n ↦ Y i))
        atTop (fun _ ↦ (0 : ℝ)) := by
  let t : ℕ → ℝ := fun i ↦ Real.sin ((i : ℝ) + 1)
  have ht_lt : ∀ i, |t i| < 1 := abs_sin_nat_add_one_lt_one
  let P : ℕ → Measure (ℝ × ℝ) := fun i ↦ ProbabilityTheory.bivariateStdNormal (t i)
  let f : ℕ → ℝ × ℝ → ℝ := fun i p ↦ ProbabilityTheory.bivariateStdGaussianPDF p.1 p.2 (t i)
  have hP_prob : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ inferInstance
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi P
  have hP_dens : ∀ i, P i = volume.withDensity (fun p ↦ ENNReal.ofReal (f i p)) := fun i ↦
    bivariateStdGaussian_eq_withDensity (ht_lt i)
  have hpair : Pairwise fun i j ↦
      μ.map (fun ω ↦ (coordX i ω, coordY i ω)) ≠ μ.map (fun ω ↦ (coordX j ω, coordY j ω)) := by
    intro i j hij hlaw
    rw [map_coord_eq P i, map_coord_eq P j] at hlaw
    have htau := congrArg ProbabilityTheory.kendallTau hlaw
    rw [kendallTau_bivariateStdNormal (ht_lt i), kendallTau_bivariateStdNormal (ht_lt j)] at htau
    have harc : Real.arcsin (t i) = Real.arcsin (t j) :=
      mul_left_cancel₀ (by positivity : (2 / π : ℝ) ≠ 0) htau
    have hsin := congrArg Real.sin harc
    have hti : Real.sin (Real.arcsin (t i)) = t i :=
      Real.sin_arcsin (abs_le.mp (ht_lt i).le).1 (abs_le.mp (ht_lt i).le).2
    have htj : Real.sin (Real.arcsin (t j)) = t j :=
      Real.sin_arcsin (abs_le.mp (ht_lt j).le).1 (abs_le.mp (ht_lt j).le).2
    rw [hti, htj] at hsin
    exact hij (sin_nat_add_one_injective hsin)
  have htau : Tendsto (fun n ↦ nonIdenticalKendallTau μ
      (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i)) atTop (𝓝 0) := by
    have hrew : (fun n ↦ nonIdenticalKendallTau μ
        (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i)) =
        fun n ↦ nonIdenticalKendallTauOfLaws
          (fun i : Fin n ↦ ProbabilityTheory.bivariateStdNormal (Real.sin ((i : ℝ) + 1))) :=
      funext fun n ↦ nonIdenticalKendallTau_coord_eq P n
    rw [hrew]
    exact tendsto_nonIdenticalKendallTauOfLaws_bivariateStdNormal_sin
  have hp : TendstoInMeasure μ
      (fun n ↦ rankKendallTauRV (fun i : Fin n ↦ coordX i) (fun i : Fin n ↦ coordY i))
      atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_rankKendallTauRV_of_tendsto μ measurable_coordX measurable_coordY
      (iIndepFun_coord P) (nullSingletonClass_map_coordX P hP_dens) htau
  exact ⟨ℕ → ℝ × ℝ, inferInstance, μ, inferInstance, coordX, coordY, f,
    measurable_coordX, measurable_coordY, iIndepFun_coord P,
    fun i ↦ measurable_bivariateStdGaussianPDF (t i),
    fun i p ↦ bivariateStdGaussianPDF_nonneg p.1 p.2 (t i),
    fun i ↦ integral_bivariateStdGaussianPDF_eq_one (ht_lt i),
    fun i ↦ (map_coord_eq P i).trans (hP_dens i), ac_map_coord P hP_dens,
    nullSingletonClass_map_coordX P hP_dens, nullSingletonClass_map_coordY P hP_dens, hpair,
    htau, hp⟩

/-- **Erratum counterexample (Section 3, Example 1, line 318)**:
the printed bivariate normal integrand `(2π √(1 - t^2))⁻¹ exp(-(x^2 - 2 t x y + y^2) / 2)`
omits the `(1 - t^2)` factor in the exponent denominator; at `t = 1 / 2`, its planar integral
equals `4 / 3 ≠ 1`, so it is not a probability density. -/
theorem erratum_bivariateNormalDensity_missing_factor :
    let g : ℝ × ℝ → ℝ := fun p ↦
      (2 * π * √(1 - (1 / 2 : ℝ) ^ 2))⁻¹ *
        Real.exp (-(p.1 ^ 2 - 2 * (1 / 2) * p.1 * p.2 + p.2 ^ 2) / 2)
    (∫ p : ℝ × ℝ, g p) = 4 / 3 ∧ (∫ p : ℝ × ℝ, g p) ≠ 1 := by
  intro g
  let v₀ : ℝ≥0 := ⟨4 / 3, by norm_num⟩
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have hval : (4 / 3 : ℝ) = 0 := congrArg Subtype.val h
    norm_num at hval
  let H : ℝ × ℝ → ℝ :=
    fun p ↦ gaussianPDFReal 0 1 (p.1 - p.2 / 2) * gaussianPDFReal 0 v₀ p.2
  have hpt : ∀ p : ℝ × ℝ, g p = (4 / 3 : ℝ) * H p := by
    intro p
    dsimp [g, H]
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    have hv_coe : (v₀ : ℝ) = 4 / 3 := rfl
    simp only [hv_coe, NNReal.coe_one, sub_zero]
    have hcoef : (2 * π * √(1 - (1 / 2 : ℝ) ^ 2))⁻¹ =
        (4 / 3 : ℝ) * ((√(2 * π * 1))⁻¹ * (√(2 * π * (4 / 3 : ℝ)))⁻¹) := by
      have h1 : 1 - (1 / 2 : ℝ) ^ 2 = (√3 / 2) ^ 2 := by
        conv_rhs => rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h2 : 2 * π * (4 / 3 : ℝ) = (2 * √(2 * π) / √3) ^ 2 := by
        conv_rhs =>
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
        ring
      rw [h1, Real.sqrt_sq (by positivity), mul_one, h2, Real.sqrt_sq (by positivity)]
      have hpi : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hpi, h3, Real.pi_ne_zero]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      ring
    have hexp :
        Real.exp (-(p.1 ^ 2 - 2 * (1 / 2) * p.1 * p.2 + p.2 ^ 2) / 2) =
        Real.exp (-(p.1 - p.2 / 2) ^ 2 / (2 * 1)) *
          Real.exp (-p.2 ^ 2 / (2 * (4 / 3 : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hcoef, hexp]
    ring
  have hH_meas : Measurable H :=
    ((measurable_gaussianPDFReal 0 1).comp
      (measurable_fst.sub (measurable_snd.div_const 2))).mul
      ((measurable_gaussianPDFReal 0 v₀).comp measurable_snd)
  let H_swap : ℝ × ℝ → ℝ := fun p ↦ H (p.2, p.1)
  have hH_swap_meas : Measurable H_swap := hH_meas.comp measurable_swap
  have hH_swap_int : Integrable H_swap := by
    rw [Measure.volume_eq_prod, integrable_prod_iff hH_swap_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · dsimp only [H_swap, H]
      exact ((integrable_gaussianPDFReal 0 1).comp_sub_right (y / 2)).mul_const _
    · have hnorm : (fun y : ℝ ↦ ∫ x : ℝ, ‖H_swap (y, x)‖) = fun y ↦ gaussianPDFReal 0 v₀ y := by
        ext y
        have hnn : ∀ x : ℝ,
            ‖H_swap (y, x)‖ = gaussianPDFReal 0 1 (x - y / 2) * gaussianPDFReal 0 v₀ y :=
          fun x ↦ Real.norm_of_nonneg
            (mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_nonneg 0 v₀ _))
        simp_rw [hnn]
        rw [integral_mul_const, integral_sub_right_eq_self (gaussianPDFReal 0 1) (y / 2),
          integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
      rw [hnorm]
      exact integrable_gaussianPDFReal 0 v₀
  have hH_eq_one : (∫ p : ℝ × ℝ, H p) = 1 := by
    have hswap_int : (∫ p : ℝ × ℝ, H p) = ∫ p : ℝ × ℝ, H_swap p := by
      have hvol : (volume : Measure (ℝ × ℝ)).map Prod.swap = volume := by
        rw [Measure.volume_eq_prod, Measure.prod_swap]
      conv_rhs =>
        rw [← hvol, integral_map measurable_swap.aemeasurable hH_swap_meas.aestronglyMeasurable]
      rfl
    rw [hswap_int, Measure.volume_eq_prod,
      integral_prod H_swap (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ y : ℝ, (∫ x : ℝ, H_swap (y, x)) = gaussianPDFReal 0 v₀ y := fun y ↦ by
      change (∫ x : ℝ, gaussianPDFReal 0 1 (x - y / 2) * gaussianPDFReal 0 v₀ y) = _
      rw [integral_mul_const, integral_sub_right_eq_self (gaussianPDFReal 0 1) (y / 2),
        integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
    simp_rw [hinner]
    exact integral_gaussianPDFReal_eq_one 0 hv₀
  have hg_eq : (∫ p : ℝ × ℝ, g p) = 4 / 3 := by
    calc (∫ p : ℝ × ℝ, g p)
        = ∫ p : ℝ × ℝ, (4 / 3 : ℝ) * H p := integral_congr_ae (ae_of_all _ hpt)
      _ = (4 / 3 : ℝ) * ∫ p : ℝ × ℝ, H p := integral_const_mul (4 / 3) H
      _ = 4 / 3 := by rw [hH_eq_one, mul_one]
  exact ⟨hg_eq, by rw [hg_eq]; norm_num⟩

/-- **Erratum counterexample (Section 1, Equation `(1.2)`, line 137)**:
for independent bivariate Pareto random vectors `(X₀, Y₀) ~ bivariateParetoLaw 1` and
`(X₁, Y₁) ~ bivariateParetoLaw 2` (satisfying all Section 1 standing hypotheses),
`E[F₀(X₁, Y₁)] = 1 / 6` equals `P(X₀ ≤ X₁, Y₀ ≤ Y₁)` (`crossConcordanceProb μ X Y 0 1`),
not `P(X₁ ≤ X₀, Y₁ ≤ Y₀)` (`crossConcordanceProb μ X Y 1 0 = 1 / 2`). -/
theorem erratum_crossConcordanceProb_index_orientation :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : Fin 2 → Ω → ℝ) (f : Fin 2 → ℝ × ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i p, 0 ≤ f i p) ∧
      (∀ i, ∫ p : ℝ × ℝ, f i p = 1) ∧
      (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (f i p))) ∧
      (∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume) ∧
      (∀ i, NullSingletonClass (μ.map (X i))) ∧
      (∀ i, NullSingletonClass (μ.map (Y i))) ∧
      (μ.map (fun ω ↦ (X 0 ω, Y 0 ω)) ≠ μ.map (fun ω ↦ (X 1 ω, Y 1 ω))) ∧
      (∫ ω, ProbabilityTheory.jointCdf (jointLaw μ X Y 0) (X 1 ω) (Y 1 ω) ∂μ = 1 / 6) ∧
      crossConcordanceProb μ X Y 0 1 = 1 / 6 ∧
      crossConcordanceProb μ X Y 1 0 = 1 / 2 ∧
      crossConcordanceProb μ X Y 1 0 ≠
        ∫ ω, ProbabilityTheory.jointCdf (jointLaw μ X Y 0) (X 1 ω) (Y 1 ω) ∂μ := by
  let P : ℕ → Measure (ℝ × ℝ) := fun k ↦
    if k = 0 then bivariateParetoLaw 1 else bivariateParetoLaw 2
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ by
    by_cases hk : k = 0
    · simp only [P, hk, ↓reduceIte]; exact isProbabilityMeasure_bivariateParetoLaw one_pos
    · simp only [P, hk, ↓reduceIte]; exact isProbabilityMeasure_bivariateParetoLaw two_pos
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi P
  let X : Fin 2 → (ℕ → ℝ × ℝ) → ℝ := fun i ↦ coordX i.val
  let Y : Fin 2 → (ℕ → ℝ × ℝ) → ℝ := fun i ↦ coordY i.val
  let f : Fin 2 → ℝ × ℝ → ℝ := fun i ↦ bivariateParetoDensity ((i : ℝ) + 1)
  have hf_dens : ∀ k : ℕ, P k = volume.withDensity
      (fun p ↦ ENNReal.ofReal (bivariateParetoDensity (if k = 0 then 1 else 2) p)) := fun k ↦ by
    by_cases hk : k = 0 <;> simp [P, hk, bivariateParetoLaw_def]
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_coordX i.val
  have hY : ∀ i, Measurable (Y i) := fun i ↦ measurable_coordY i.val
  have hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ :=
    (iIndepFun_coord P).precomp Fin.val_injective
  have hf_m : ∀ i, Measurable (f i) := fun i ↦ measurable_bivariateParetoDensity ((i : ℝ) + 1)
  have hf_nn : ∀ i p, 0 ≤ f i p := fun i p ↦
    bivariateParetoDensity_nonneg (by positivity) p
  have hf_one : ∀ i, ∫ p : ℝ × ℝ, f i p = 1 := fun i ↦
    integral_bivariateParetoDensity_eq_one (by positivity)
  have hlaw : ∀ i : Fin 2, μ.map (fun ω ↦ (X i ω, Y i ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f i p)) := fun i ↦ by
    have hmap : μ.map (fun ω ↦ (X i ω, Y i ω)) = P i.val := map_coord_eq P i.val
    rw [hmap]
    fin_cases i
    · simpa [f, P] using bivariateParetoLaw_def 1
    · simpa [f, P, show (1 : ℝ) + 1 = 2 by norm_num] using bivariateParetoLaw_def 2
  have hac : ∀ i, (μ.map (fun ω ↦ (X i ω, Y i ω))) ≪ volume := fun i ↦
    ac_map_coord P hf_dens i.val
  have hatomX : ∀ i, NullSingletonClass (μ.map (X i)) := fun i ↦
    nullSingletonClass_map_coordX P hf_dens i.val
  have hatomY : ∀ i, NullSingletonClass (μ.map (Y i)) := fun i ↦
    nullSingletonClass_map_coordY P hf_dens i.val
  have hlaw0 : jointLaw μ X Y 0 = bivariateParetoLaw 1 := by
    rw [jointLaw_def, hlaw 0, bivariateParetoLaw_def]; simp [f]
  have hlaw1 : jointLaw μ X Y 1 = bivariateParetoLaw 2 := by
    rw [jointLaw_def, hlaw 1, bivariateParetoLaw_def]; norm_num [f]
  have hp01 : crossConcordanceProb μ X Y 0 1 = 1 / 6 := by
    rw [crossConcordanceProb_eq_lawCrossConcordance μ (hX 0) (hY 0) (hX 1) (hY 1)
      (hindep.indepFun (by decide)),
      lawCrossConcordance_eq_integral_density (jointLaw μ X Y) 1 0
        (measurable_bivariateParetoDensity 2) (bivariateParetoDensity_nonneg two_pos)
        (by rw [hlaw1, bivariateParetoLaw_def]),
      hlaw0, integral_jointCdf_mul_bivariateParetoDensity one_pos two_pos]
    norm_num
  have hp10 : crossConcordanceProb μ X Y 1 0 = 1 / 2 := by
    rw [crossConcordanceProb_eq_lawCrossConcordance μ (hX 1) (hY 1) (hX 0) (hY 0)
      (hindep.indepFun (by decide)),
      lawCrossConcordance_eq_integral_density (jointLaw μ X Y) 0 1
        (measurable_bivariateParetoDensity 1) (bivariateParetoDensity_nonneg one_pos)
        (by rw [hlaw0, bivariateParetoLaw_def]),
      hlaw1, integral_jointCdf_mul_bivariateParetoDensity two_pos one_pos]
    norm_num
  have hint01 : (∫ ω, ProbabilityTheory.jointCdf (jointLaw μ X Y 0) (X 1 ω) (Y 1 ω) ∂μ) =
      1 / 6 := by
    rw [← crossConcordanceProb_eq_integral_jointCdf μ (hX 0) (hY 0) (hX 1) (hY 1)
      (hindep.indepFun (by decide)), hp01]
  have hne_law : μ.map (fun ω ↦ (X 0 ω, Y 0 ω)) ≠ μ.map (fun ω ↦ (X 1 ω, Y 1 ω)) := by
    intro h
    have h01_eq : jointLaw μ X Y 0 = jointLaw μ X Y 1 := by simpa [jointLaw_def] using h
    have hcdf := congrArg (fun ν ↦ ProbabilityTheory.jointCdf ν 1 1) h01_eq
    rw [hlaw0, hlaw1, jointCdf_bivariateParetoLaw one_pos zero_le_one zero_le_one,
      jointCdf_bivariateParetoLaw two_pos zero_le_one zero_le_one] at hcdf
    norm_num at hcdf
  refine ⟨ℕ → ℝ × ℝ, inferInstance, μ, inferInstance, X, Y, f, hX, hY, hindep, hf_m, hf_nn,
    hf_one, hlaw, hac, hatomX, hatomY, hne_law, hint01, hp01, hp10, ?_⟩
  rw [hp10, hint01]
  norm_num

end Papers.arxiv_2603_25055

end
