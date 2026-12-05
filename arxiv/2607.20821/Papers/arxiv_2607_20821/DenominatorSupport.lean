module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20821.InverseStability
public import Papers.arxiv_2607_20821.VFunctionalDerivative

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Support

/-!
# Finite-Support Denominator Characterization and Non-Polynomiality of Ball-Codifference

Lean 4 formalization (under standard Lean axioms) of the structural characterization of uniform
local-ball probability lower bounds and the rational-pole disproof of exact finite-order bounded
$V$-functional representations of $\mathrm{BCodif}_s^2$ for Mohsen Rezapour and Vahed Maroufy,
*Ball-Codifference Screening for Heavy-Tailed Predictors* (`arXiv:2607.20821v1`), inside
`namespace Papers.arxiv_2607_20821`.

## Main declarations

* `Papers.arxiv_2607_20821.closedMetricBall_self`,
  `Papers.arxiv_2607_20821.prodMetricBall_self`,
  `Papers.arxiv_2607_20821.piBall_self`,
  `Papers.arxiv_2607_20821.measureReal_singleton_ge_of_ae_piBall_ge`,
  `Papers.arxiv_2607_20821.finite_support_of_ae_piBall_ge`,
  `Papers.arxiv_2607_20821.isGlivenkoCantelli_of_ae_piBall_ge`,
  `Papers.arxiv_2607_20821.not_ae_piBall_ge_of_noAtoms`: uniform almost-sure lower bounds
  $\pi_0 \le \pi_F(w_1, w_2)$ (`0 < π₀`) on separable Borel metric spaces force $F(\{w\}) \ge \pi_0$
  across $\mathrm{supp}(F)$, hence finite support, automatic Glivenko-Cantelli regularity, and
  incompatibility with atomless laws.
* `Papers.arxiv_2607_20821.not_exists_bounded_vFunctional_eq_ballCodiffSq`: rational-pole
  family proving that $\mathrm{BCodif}_s^2$ is not an exact finite-order bounded $V$-functional
  over probability measures on $\mathbb{R} \times \mathbb{R}$.

## Source correspondence

* `ball_codifference.tex`: Section `\label{sec:asymptotic}`, Appendix `\label{app:proof_clt}`
  (`\eqref{eq:Phi_functional}`), and Appendix `\label{app:local}` (`\eqref{eq:pi_ij}`).

## Formalization Notes

1. In `\label{ass:main}`(iii), requiring $\pi_0 \le \pi_F(w_1, w_2)$ for $F \otimes F$-almost
   every pair on separable metric spaces forces $F(\{w\}) \ge \pi_0$ on $\mathrm{supp}(F)$,
   hence finite support and no atomless distributions (`finite_support_of_ae_piBall_ge`,
   `not_ae_piBall_ge_of_noAtoms`).
2. Whereas prose in `\label{sec:asymptotic}` and `\label{app:proof_clt}` describes
   $\widehat{\mathrm{BCodif}}_s^2$ as a finite-order bounded $V$-statistic, $\mathrm{BCodif}_s^2$
   admits no exact finite-order bounded $V$-functional representation across probability measures
   on $\mathbb{R} \times \mathbb{R}$ (`not_exists_bounded_vFunctional_eq_ballCodiffSq`); instead,
   asymptotic normality holds via smooth linearization around `popBallVec F` in
   `Papers/arxiv_2607_20821/AsymptoticNormality.lean`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_20821

/-! ### 1. Finite-Support Consequence of Uniform Local-Ball Lower Bounds -/

section FiniteSupportDenominator

/-- Every closed metric ball with coinciding center and boundary point reduces to a singleton. -/
@[simp]
theorem closedMetricBall_self {𝓧 : Type*} [MetricSpace 𝓧] (x : 𝓧) :
    closedMetricBall x x = {x} := by
  rw [closedMetricBall_def, dist_self, Metric.closedBall_zero]

/-- Every product metric ball with coinciding center and boundary point reduces to a singleton. -/
@[simp]
theorem prodMetricBall_self {𝓧 𝓨 : Type*} [MetricSpace 𝓧] [MetricSpace 𝓨] (w : 𝓧 × 𝓨) :
    prodMetricBall w w = {w} := by
  rw [prodMetricBall_def, closedMetricBall_self, closedMetricBall_self,
    Set.singleton_prod_singleton]

/-- On a product of metric spaces, the diagonal local ball probability equals `F.real {w}`. -/
@[simp]
theorem piBall_self {𝓧 𝓨 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧]
    [MetricSpace 𝓨] [MeasurableSpace 𝓨] (F : Measure (𝓧 × 𝓨)) (w : 𝓧 × 𝓨) :
    piBall F w w = F.real {w} := by
  rw [piBall_def, prodMetricBall_self]

/-- On separable Borel metric spaces, `π₀ ≤ piBall F p.1 p.2` a.s. forces `π₀ ≤ F.real {w}` on
`F.support`. -/
theorem measureReal_singleton_ge_of_ae_piBall_ge
    {𝓧 𝓨 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [MetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    ∀ w ∈ F.support, π₀ ≤ F.real {w} := fun w hw ↦ by
  simpa only [piBall_self] using support_piBall_ge_of_ae_prod F hae w hw w hw

/-- On separable Borel metric spaces, `0 < π₀` and `π₀ ≤ piBall F` a.s. force `F.support.Finite`. -/
theorem finite_support_of_ae_piBall_ge
    {𝓧 𝓨 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [MetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    F.support.Finite := by
  by_contra hinf
  let N : ℕ := Nat.floor (1 / π₀) + 1
  obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hsum_eq : ∑ w ∈ S, F.real {w} = F.real (S : Set (𝓧 × 𝓨)) := by
    rw [← show (⋃ w ∈ S, ({w} : Set (𝓧 × 𝓨))) = S by ext x; simp, measureReal_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ measurableSet_singleton x)]
  have hsum_ge : (N : ℝ) * π₀ ≤ ∑ w ∈ S, F.real {w} :=
    (by rw [Finset.sum_const, hS_card, nsmul_eq_mul] : (N : ℝ) * π₀ = ∑ _w ∈ S, π₀).trans_le
      (Finset.sum_le_sum fun w hw ↦ measureReal_singleton_ge_of_ae_piBall_ge F hae w (hS_sub hw))
  have hN_gt : 1 / π₀ < (N : ℝ) := by dsimp [N]; exact_mod_cast Nat.lt_floor_add_one (1 / π₀)
  linarith [hsum_eq.trans_le (measureReal_le_one (μ := F)),
    (one_div_mul_cancel hπ₀.ne').symm.trans_lt (mul_lt_mul_of_pos_right hN_gt hπ₀)]

/-- On separable Borel metric spaces, `0 < π₀` and `π₀ ≤ piBall F` a.s. automatically imply the
Glivenko-Cantelli property for `productBallIndicatorClass 𝓧 𝓨`. -/
theorem isGlivenkoCantelli_of_ae_piBall_ge
    {𝓧 𝓨 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [MetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨) := by
  have hfin := finite_support_of_ae_piBall_ge F hπ₀ hae
  refine isGlivenkoCantelli_productBallIndicatorClass_of_finite_support F (S := hfin.toFinset) ?_
  rw [Set.Finite.coe_toFinset]; exact Measure.measure_compl_support

/-- No atomless probability measure on a product of separable Borel metric spaces can satisfy an
almost-everywhere strictly positive lower bound `π₀ ≤ piBall F` (`0 < π₀`). -/
theorem not_ae_piBall_ge_of_noAtoms
    {𝓧 𝓨 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [MetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    [NullSingletonClass F] {π₀ : ℝ} (hπ₀ : 0 < π₀) :
    ¬ (∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) := by
  intro hae
  have hsupp_ne : F.support.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact zero_ne_one ((by simpa [hemp] using Measure.measure_compl_support (μ := F) :
      F Set.univ = 0).symm.trans (IsProbabilityMeasure.measure_univ (μ := F)))
  obtain ⟨w, hw⟩ := hsupp_ne
  linarith [measureReal_singleton_ge_of_ae_piBall_ge F hae w hw,
    (by simp [measureReal_def, measure_singleton w] : F.real {w} = 0)]

end FiniteSupportDenominator

/-! ### 2. Non-Polynomiality of `ballCodiffSq` — Disproof of Finite-Order V-Representation -/

section NonPolynomialBallCodiff

private def gridVal : Fin 3 → ℤ | 0 => 0 | 1 => 1 | 2 => 4
private noncomputable def gridCoord (i : Fin 3) : ℝ := (gridVal i : ℝ) * (Real.pi / 2)
private def atomX : Fin 5 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2
private def atomY : Fin 5 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 2
private noncomputable def poleAtom (a : Fin 5) : ℝ × ℝ := (gridCoord (atomX a), gridCoord (atomY a))

private noncomputable def poleWeightPoly : Fin 5 → Polynomial ℝ
  | 0 => Polynomial.C (1 / 8)
  | 1 => Polynomial.X
  | 2 => Polynomial.C (1 / 4)
  | 3 => Polynomial.C (1 / 4)
  | 4 => Polynomial.C (3 / 8) - Polynomial.X

private noncomputable def poleMeasure (t : ℝ) : Measure (ℝ × ℝ) :=
  ∑ a : Fin 5, ENNReal.ofReal ((poleWeightPoly a).eval t) • Measure.dirac (poleAtom a)

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_and_integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha_int.add_measure hs_int,
      (integral_add_measure ha_int hs_int).trans (congrArg (∫ x, f x ∂μ a + ·) hs_eq)⟩

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, p i).eval t = ∑ i ∈ s, (p i).eval t := map_sum (Polynomial.evalRingHom t) p s

private lemma poleWeight_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 8)) (a : Fin 5) :
    0 < (poleWeightPoly a).eval t := by
  fin_cases a <;>
    simp only [poleWeightPoly, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub] <;>
    linarith [ht.1, ht.2]

private lemma isProbabilityMeasure_poleMeasure {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    IsProbabilityMeasure (poleMeasure t) := by
  refine ⟨?_⟩
  rw [poleMeasure, measure_finset_sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (poleWeight_pos ht a).le,
    show ∑ a : Fin 5, (poleWeightPoly a).eval t = 1 by
      simp [Fin.sum_univ_five, poleWeightPoly]; ring,
    ENNReal.ofReal_one]

private lemma vFunctional_poleMeasure_eq_eval (m : ℕ) (h : (Fin m → ℝ × ℝ) → ℝ) :
    ∃ P : Polynomial ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 8),
      vFunctional m h (poleMeasure t) = P.eval t := by
  refine ⟨∑ ι : Fin m → Fin 5,
    Polynomial.C (h (fun r ↦ poleAtom (ι r))) * ∏ r : Fin m, poleWeightPoly (ι r), fun t ht ↦ ?_⟩
  have hprob : IsProbabilityMeasure (poleMeasure t) := isProbabilityMeasure_poleMeasure ht
  have hpi : Measure.pi (fun _ : Fin m ↦ poleMeasure t) =
      ∑ ι : Fin m → Fin 5, ENNReal.ofReal (∏ r : Fin m, (poleWeightPoly (ι r)).eval t) •
        Measure.dirac (fun r ↦ poleAtom (ι r)) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [measure_finset_sum_apply]; simp only [smul_apply, smul_eq_mul]
    have hdirac (ι : Fin m → Fin 5) :
        (Measure.dirac (fun r ↦ poleAtom (ι r))) (Set.pi Set.univ s) =
          ∏ r : Fin m, (s r).indicator (1 : ℝ × ℝ → ℝ≥0∞) (poleAtom (ι r)) := by
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      classical
      by_cases hmem : (fun r ↦ poleAtom (ι r)) ∈ Set.pi Set.univ s
      · rw [Set.indicator_of_mem hmem, Pi.one_apply, Finset.prod_eq_one]
        exact fun r _ ↦ by rw [Set.indicator_of_mem (hmem r (Set.mem_univ r)), Pi.one_apply]
      · rw [Set.indicator_of_notMem hmem]
        obtain ⟨r, hr⟩ : ∃ r : Fin m, poleAtom (ι r) ∉ s r := by
          by_contra! hall; exact hmem fun r _ ↦ hall r
        exact (Finset.prod_eq_zero (Finset.mem_univ r) (Set.indicator_of_notMem hr _)).symm
    have hofR (ι : Fin m → Fin 5) :
        ENNReal.ofReal (∏ r : Fin m, (poleWeightPoly (ι r)).eval t) =
          ∏ r : Fin m, ENNReal.ofReal ((poleWeightPoly (ι r)).eval t) :=
      ENNReal.ofReal_prod_of_nonneg fun r _ ↦ (poleWeight_pos ht (ι r)).le
    simp_rw [hdirac, hofR, ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum fun (r : Fin m) (a : Fin 5) ↦
      ENNReal.ofReal ((poleWeightPoly a).eval t) *
        (s r).indicator (1 : ℝ × ℝ → ℝ≥0∞) (poleAtom a)).symm]
    exact Finset.prod_congr rfl fun r _ ↦ by
      rw [poleMeasure, measure_finset_sum_apply]
      simp only [smul_apply, Measure.dirac_apply' _ (hs r), smul_eq_mul]
  rw [vFunctional_def, hpi, (integrable_and_integral_finset_sum_measure Finset.univ _ h fun ι _ ↦
      (integrable_dirac (a := fun r ↦ poleAtom (ι r)) (by simp)).smul_measure
        ENNReal.ofReal_ne_top).2, poly_eval_sum]
  exact Finset.sum_congr rfl fun ι _ ↦ by
    have hpeval : (∏ r : Fin m, poleWeightPoly (ι r)).eval t =
        ∏ r : Fin m, (poleWeightPoly (ι r)).eval t := map_prod (Polynomial.evalRingHom t) _ _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hpeval, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ ↦ (poleWeight_pos ht (ι r)).le),
      smul_eq_mul, mul_comm]

private def gridMem (i j k : Fin 3) : Bool :=
  decide (|gridVal k - gridVal i| ≤ |gridVal j - gridVal i|)
private def ballPredX (i j a : Fin 5) : Bool := gridMem (atomX i) (atomX j) (atomX a)
private def ballPredY (i j a : Fin 5) : Bool := gridMem (atomY i) (atomY j) (atomY a)
private def ballPredXY (i j a : Fin 5) : Bool := ballPredX i j a && ballPredY i j a

private lemma gridCoord_mem_closedMetricBall (i j k : Fin 3) :
    gridCoord k ∈ closedMetricBall (gridCoord i) (gridCoord j) ↔ gridMem i j k = true := by
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hdist (a b : Fin 3) :
      dist (gridCoord a) (gridCoord b) = (|(gridVal a - gridVal b : ℤ)| : ℝ) * (Real.pi / 2) := by
    rw [Real.dist_eq, gridCoord, gridCoord, ← sub_mul, abs_mul, abs_of_pos hpi]; push_cast; rfl
  rw [mem_closedMetricBall, hdist, hdist, mul_le_mul_iff_left₀ hpi, gridMem, decide_eq_true_eq]
  exact_mod_cast Iff.rfl

private lemma poleAtom_mem_prodMetricBall (i j a : Fin 5) :
    poleAtom a ∈ prodMetricBall (poleAtom i) (poleAtom j) ↔ ballPredXY i j a = true := by
  rw [mem_prodMetricBall, poleAtom, poleAtom, poleAtom, gridCoord_mem_closedMetricBall,
    gridCoord_mem_closedMetricBall, ballPredXY, ballPredX, ballPredY, Bool.and_eq_true]

private noncomputable def pPoly (i j : Fin 5) : Polynomial ℝ :=
  ∑ a : Fin 5, if ballPredXY i j a then poleWeightPoly a else 0
private noncomputable def pxPoly (i j : Fin 5) : Polynomial ℝ :=
  ∑ a : Fin 5, if ballPredX i j a then poleWeightPoly a else 0
private noncomputable def pyPoly (i j : Fin 5) : Polynomial ℝ :=
  ∑ a : Fin 5, if ballPredY i j a then poleWeightPoly a else 0
private noncomputable def discPoly (i j : Fin 5) : Polynomial ℝ :=
  pPoly i j - pxPoly i j * pyPoly i j

private lemma poleMeasure_real_apply {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 8))
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (poleMeasure t).real s =
      ∑ a : Fin 5, s.indicator (fun _ ↦ (poleWeightPoly a).eval t) (poleAtom a) := by
  rw [measureReal_def, poleMeasure, measure_finset_sum_apply, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ ↦ by
      rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (poleWeight_pos ht a).le]
      classical
      by_cases h : poleAtom a ∈ s <;> simp [h]
  · intro a _
    rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    classical
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : poleAtom a ∈ s <;> simp [h])

private lemma poleMeasure_prodMetricBall {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 8)) (i j : Fin 5) :
    (poleMeasure t).real (prodMetricBall (poleAtom i) (poleAtom j)) = (pPoly i j).eval t := by
  rw [poleMeasure_real_apply ht (measurableSet_prodMetricBall _ _), pPoly, poly_eval_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    by_cases h : ballPredXY i j a = true
    · simp [h, (poleAtom_mem_prodMetricBall i j a).mpr h]
    · simp [h, show poleAtom a ∉ prodMetricBall (poleAtom i) (poleAtom j) by
        rwa [poleAtom_mem_prodMetricBall i j a]]

private lemma ballDiscrepancy_poleMeasure {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 8)) (i j : Fin 5) :
    ballDiscrepancy (poleMeasure t) (poleAtom i) (poleAtom j) = (discPoly i j).eval t := by
  have hproj (proj : ℝ × ℝ → ℝ) (hpm : Measurable proj) (pred : Fin 5 → Bool)
      (hiff : ∀ a, proj (poleAtom a) ∈ closedMetricBall (proj (poleAtom i)) (proj (poleAtom j)) ↔
        pred a = true) :
      ((poleMeasure t).map proj).real (closedMetricBall (proj (poleAtom i)) (proj (poleAtom j))) =
        (∑ a : Fin 5, if pred a then poleWeightPoly a else 0).eval t := by
    rw [measureReal_def, Measure.map_apply hpm (measurableSet_closedMetricBall _ _),
      ← measureReal_def, poleMeasure_real_apply ht (hpm (measurableSet_closedMetricBall _ _)),
      poly_eval_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases h : pred a = true
      · simp [Set.mem_preimage, h, (hiff a).mpr h]
      · simp [Set.mem_preimage, h,
          show proj (poleAtom a) ∉ closedMetricBall (proj (poleAtom i)) (proj (poleAtom j)) by
            rwa [hiff a]]
  rw [ballDiscrepancy_def, poleMeasure_prodMetricBall ht i j, discPoly, Polynomial.eval_sub,
    Polynomial.eval_mul, Measure.fst, Measure.snd,
    hproj Prod.fst measurable_fst (ballPredX i j) (fun _ ↦ gridCoord_mem_closedMetricBall _ _ _),
    hproj Prod.snd measurable_snd (ballPredY i j) (fun _ ↦ gridCoord_mem_closedMetricBall _ _ _),
    pxPoly, pyPoly]

private lemma setIntegral_poleMeasure {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 8))
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (f : ℝ × ℝ → ℝ) :
    ∫ w in s, f w ∂(poleMeasure t) =
      ∑ a : Fin 5, (poleWeightPoly a).eval t * s.indicator f (poleAtom a) := by
  rw [← integral_indicator hs, poleMeasure,
    (integrable_and_integral_finset_sum_measure Finset.univ _ _ fun a _ ↦
      (integrable_dirac (a := poleAtom a) (by simp)).smul_measure ENNReal.ofReal_ne_top).2]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (poleWeight_pos ht a).le,
      smul_eq_mul]

private lemma pPoly_eval_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 8)) (i j : Fin 5) :
    0 < (pPoly i j).eval t := by
  rw [← poleMeasure_prodMetricBall ht i j,
    poleMeasure_real_apply ht (measurableSet_prodMetricBall _ _)]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun a _ ↦ Set.indicator_nonneg (fun _ _ ↦ (poleWeight_pos ht a).le) _) (Finset.mem_univ i))
  simpa [fst_mem_prodMetricBall] using poleWeight_pos ht i

private lemma localCodiffWeight_poleMeasure {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (i j : Fin 5) :
    localCodiffWeight (poleMeasure t) (poleAtom i) (poleAtom j) =
      if ballPredXY i j 1 then
        (2 * (pPoly i j).eval t * t - t ^ 2) / ((pPoly i j).eval t) ^ 2
      else 0 := by
  have h2pi : (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi := by ring
  have hcos_sub (a : Fin 5) : Real.cos ((poleAtom a).1 - (poleAtom a).2) = 1 := by
    fin_cases a <;> simp [poleAtom, gridCoord, gridVal, atomX, atomY, h2pi, Real.cos_two_pi]
  have hcos_1 (a : Fin 5) : Real.cos (poleAtom a).1 = if a = 1 then 0 else 1 := by
    fin_cases a <;>
      simp [poleAtom, gridCoord, gridVal, atomX, h2pi, Real.cos_pi_div_two, Real.cos_two_pi]
  have hcos_2 (a : Fin 5) : Real.cos (poleAtom a).2 = if a = 1 then 0 else 1 := by
    fin_cases a <;>
      simp [poleAtom, gridCoord, gridVal, atomY, h2pi, Real.cos_pi_div_two, Real.cos_two_pi]
  let A := prodMetricBall (poleAtom i) (poleAtom j)
  have hA : MeasurableSet A := measurableSet_prodMetricBall _ _
  have hp_eq : (poleMeasure t).real A = (pPoly i j).eval t := poleMeasure_prodMetricBall ht i j
  have hp_pos : 0 < (pPoly i j).eval t := pPoly_eval_pos ht i j
  have hc1 : ∫ w in A, Real.cos (w.1 - w.2) ∂(poleMeasure t) = (pPoly i j).eval t := by
    rw [setIntegral_poleMeasure ht hA, ← hp_eq, poleMeasure_real_apply ht hA]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    classical
    by_cases hm : poleAtom a ∈ A <;> simp [hm, hcos_sub]
  have hc_coord (f : ℝ × ℝ → ℝ) (hf : ∀ a : Fin 5, f (poleAtom a) = if a = 1 then 0 else 1) :
      ∫ w in A, f w ∂(poleMeasure t) = (pPoly i j).eval t - if ballPredXY i j 1 then t else 0 := by
    rw [setIntegral_poleMeasure ht hA, ← hp_eq, poleMeasure_real_apply ht hA]
    have hsplit (a : Fin 5) : (poleWeightPoly a).eval t * A.indicator f (poleAtom a) =
        A.indicator (fun _ ↦ (poleWeightPoly a).eval t) (poleAtom a) -
          if a = 1 then (if ballPredXY i j 1 then t else 0) else 0 := by
      by_cases ha1 : a = 1
      · subst ha1; by_cases hb : ballPredXY i j 1 = true
        · have hm : poleAtom 1 ∈ A := (poleAtom_mem_prodMetricBall i j 1).mpr hb
          simp [hb, hm, hf 1, poleWeightPoly]
        · have hm : poleAtom 1 ∉ A := by rwa [poleAtom_mem_prodMetricBall i j 1]
          simp [hb, hm]
      · classical
        by_cases hm : poleAtom a ∈ A <;> simp [ha1, hm, hf]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [localCodiffWeight_def, ite_eq_right (hp_eq ▸ hp_pos.ne'), hc1,
    hc_coord (fun w ↦ Real.cos w.1) hcos_1, hc_coord (fun w ↦ Real.cos w.2) hcos_2, hp_eq]
  by_cases hb : ballPredXY i j 1 = true
  · rw [ite_eq_left hb, ite_eq_left hb]; field_simp [hp_pos.ne']; ring
  · rw [ite_eq_right hb, ite_eq_right hb, sub_zero]; field_simp [hp_pos.ne']; ring

private noncomputable def auxDenomPoly : Polynomial ℝ :=
  Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (1 / 4)) ^ 2 *
    (Polynomial.X + Polynomial.C (3 / 8)) ^ 2
private noncomputable def clearPoly : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C (1 / 8)) ^ 2 * auxDenomPoly

private noncomputable def quotPoly (i j : Fin 5) : Polynomial ℝ :=
  if ballPredXY i j 4 then
    let c : ℝ := (if ballPredXY i j 0 then 1 / 8 else 0) +
      (if ballPredXY i j 2 then 1 / 4 else 0) + (if ballPredXY i j 3 then 1 / 4 else 0) + 3 / 8
    Polynomial.C (c⁻¹ ^ 2) * clearPoly
  else if ballPredXY i j 0 then
    if ballPredXY i j 2 || ballPredXY i j 3 then
      (Polynomial.X + Polynomial.C (1 / 8)) ^ 2 * Polynomial.X ^ 2 *
        (Polynomial.X + Polynomial.C (1 / 4)) ^ 2
    else auxDenomPoly
  else if ballPredXY i j 2 || ballPredXY i j 3 then
    (Polynomial.X + Polynomial.C (1 / 8)) ^ 2 * Polynomial.X ^ 2 *
      (Polynomial.X + Polynomial.C (3 / 8)) ^ 2
  else
    (Polynomial.X + Polynomial.C (1 / 8)) ^ 2 * (Polynomial.X + Polynomial.C (1 / 4)) ^ 2 *
      (Polynomial.X + Polynomial.C (3 / 8)) ^ 2

private lemma quotPoly_mul_pPoly_sq (i j : Fin 5) (h1 : ballPredXY i j 1 = true) :
    quotPoly i j * (pPoly i j) ^ 2 = clearPoly := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun x _ ↦ ?_)
  revert h1; fin_cases i <;> fin_cases j <;> intro h1 <;> dsimp only at h1 ⊢
  all_goals
    first
    | exact False.elim (Bool.false_ne_true (Eq.trans (by decide : false = _) h1))
    | (norm_num [quotPoly, clearPoly, auxDenomPoly, pPoly, poleWeightPoly, ballPredXY,
         ballPredX, ballPredY, gridMem, gridVal, atomX, atomY, Fin.sum_univ_five]; ring)

private lemma quotPoly_eval_neg_eighth (i j : Fin 5) (h1 : ballPredXY i j 1 = true)
    (h01 : ¬ (i = 0 ∧ j = 1)) (h10 : ¬ (i = 1 ∧ j = 0)) : (quotPoly i j).eval (-1 / 8) = 0 := by
  revert h1 h01 h10; fin_cases i <;> fin_cases j <;> intro h1 h01 h10 <;> dsimp only at h1 h01 h10 ⊢
  all_goals
    first
    | exact False.elim (h01 ⟨rfl, rfl⟩)
    | exact False.elim (h10 ⟨rfl, rfl⟩)
    | exact False.elim (Bool.false_ne_true (Eq.trans (by decide : false = _) h1))
    | norm_num [quotPoly, clearPoly, auxDenomPoly, ballPredXY, ballPredX, ballPredY,
        gridMem, gridVal, atomX, atomY]

private noncomputable def numerTermPoly (i j : Fin 5) : Polynomial ℝ :=
  if ballPredXY i j 1 then
    poleWeightPoly i * poleWeightPoly j * (discPoly i j) ^ 2 *
      (2 * pPoly i j * Polynomial.X - Polynomial.X ^ 2) * quotPoly i j
  else 0

private lemma clearPoly_mul_ballCodiffSq_poleMeasure {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    clearPoly.eval t * ballCodiffSq (poleMeasure t) =
      (∑ i : Fin 5, ∑ j : Fin 5, numerTermPoly i j).eval t := by
  have hprob : IsProbabilityMeasure (poleMeasure t) := isProbabilityMeasure_poleMeasure ht
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    (ballDiscrepancy (poleMeasure t) p.1 p.2) ^ 2 * localCodiffWeight (poleMeasure t) p.1 p.2
  have hint : Integrable f ((poleMeasure t).prod (poleMeasure t)) :=
    Integrable.of_bound ((((measurable_ballDiscrepancy _).pow_const 2).mul
      (measurable_localCodiffWeight _)).aestronglyMeasurable) 2 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hd : |ballDiscrepancy (poleMeasure t) p.1 p.2| ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_ballDiscrepancy_le_one _ p.1 p.2) 2
        nlinarith [sq_nonneg |ballDiscrepancy (poleMeasure t) p.1 p.2|,
          abs_nonneg (localCodiffWeight (poleMeasure t) p.1 p.2),
          abs_localCodiffWeight_le_two (poleMeasure t) p.1 p.2])
  have hprod : ∫ p, f p ∂((poleMeasure t).prod (poleMeasure t)) =
      ∑ i : Fin 5, ∑ j : Fin 5,
        (poleWeightPoly i).eval t * (poleWeightPoly j).eval t * f (poleAtom i, poleAtom j) := by
    rw [integral_prod _ hint]
    have hinner (w₁ : ℝ × ℝ) : ∫ w₂, f (w₁, w₂) ∂(poleMeasure t) =
        ∑ j : Fin 5, (poleWeightPoly j).eval t * f (w₁, poleAtom j) := by
      simpa [Set.indicator_univ] using
        setIntegral_poleMeasure ht MeasurableSet.univ (fun w₂ ↦ f (w₁, w₂))
    simp_rw [hinner]
    have houter := setIntegral_poleMeasure ht MeasurableSet.univ
      (fun w₁ ↦ ∑ j : Fin 5, (poleWeightPoly j).eval t * f (w₁, poleAtom j))
    simp only [Measure.restrict_univ, Set.indicator_univ] at houter; rw [houter]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [ballCodiffSq_def, hprod, Finset.mul_sum, poly_eval_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, poly_eval_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f]
  rw [ballDiscrepancy_poleMeasure ht i j, localCodiffWeight_poleMeasure ht i j, numerTermPoly]
  by_cases hb : ballPredXY i j 1 = true
  · rw [ite_eq_left hb, ite_eq_left hb]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    have hq_eq : (quotPoly i j).eval t * ((pPoly i j).eval t) ^ 2 = clearPoly.eval t := by
      simpa only [Polynomial.eval_mul, Polynomial.eval_pow] using
        congrArg (Polynomial.eval t) (quotPoly_mul_pPoly_sq i j hb)
    rw [← hq_eq]; field_simp [(pPoly_eval_pos ht i j).ne']
  · rw [ite_eq_right hb, ite_eq_right hb, mul_zero, mul_zero, mul_zero, Polynomial.eval_zero]

/-- **Non-polynomiality of `ballCodiffSq`**: there is no natural number `m` and bounded measurable
kernel `h : (Fin m → ℝ × ℝ) → ℝ` such that `ballCodiffSq G = vFunctional m h G` holds for all
probability measures `G` on `ℝ × ℝ`. -/
theorem not_exists_bounded_vFunctional_eq_ballCodiffSq :
    ¬ ∃ (m : ℕ) (M : ℝ) (h : (Fin m → ℝ × ℝ) → ℝ),
      Measurable h ∧ (∀ w, |h w| ≤ M) ∧
        ∀ G : Measure (ℝ × ℝ), IsProbabilityMeasure G →
          ballCodiffSq G = vFunctional m h G := by
  rintro ⟨m, M, h, _, _, hrep⟩
  obtain ⟨P, hP⟩ := vFunctional_poleMeasure_eq_eval m h
  let Q : Polynomial ℝ := ∑ i : Fin 5, ∑ j : Fin 5, numerTermPoly i j
  have hPQ : clearPoly * P = Q :=
    Polynomial.eq_of_infinite_eval_eq (clearPoly * P) Q
      ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 8)).mono fun t ht ↦ by
        change (clearPoly * P).eval t = Q.eval t
        rw [Polynomial.eval_mul, ← hP t ht,
          ← hrep (poleMeasure t) (isProbabilityMeasure_poleMeasure ht),
          clearPoly_mul_ballCodiffSq_poleMeasure ht])
  have hQ0 : Q.eval (-1 / 8) = 0 := by
    rw [← hPQ]; simp only [clearPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]; ring
  have hterm_zero (i j : Fin 5) (h01 : ¬ (i = 0 ∧ j = 1)) (h10 : ¬ (i = 1 ∧ j = 0)) :
      (numerTermPoly i j).eval (-1 / 8) = 0 := by
    rw [numerTermPoly]; by_cases hb : ballPredXY i j 1 = true
    · rw [ite_eq_left hb, Polynomial.eval_mul, quotPoly_eval_neg_eighth i j hb h01 h10, mul_zero]
    · rw [ite_eq_right hb, Polynomial.eval_zero]
  have hQ_eq : Q.eval (-1 / 8) =
      (numerTermPoly 0 1).eval (-1 / 8) + (numerTermPoly 1 0).eval (-1 / 8) := by
    dsimp only [Q]; rw [poly_eval_sum]; simp_rw [poly_eval_sum]
    have hinner (i : Fin 5) : ∑ j : Fin 5, (numerTermPoly i j).eval (-1 / 8) =
        (if i = 0 then (numerTermPoly 0 1).eval (-1 / 8) else 0) +
          (if i = 1 then (numerTermPoly 1 0).eval (-1 / 8) else 0) := by
      fin_cases i <;> simp [Fin.sum_univ_five, hterm_zero]
    simp_rw [hinner]; simp [Fin.sum_univ_five]
  have hval (i j : Fin 5) (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) :
      0 < (numerTermPoly i j).eval (-1 / 8) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [numerTermPoly, quotPoly, auxDenomPoly, discPoly, pPoly, pxPoly, pyPoly,
        poleWeightPoly, ballPredXY, ballPredX, ballPredY, gridMem, gridVal, atomX, atomY,
        Fin.sum_univ_five]
  linarith [hval 0 1 (Or.inl ⟨rfl, rfl⟩), hval 1 0 (Or.inr ⟨rfl, rfl⟩)]

end NonPolynomialBallCodiff

end Papers.arxiv_2607_20821
