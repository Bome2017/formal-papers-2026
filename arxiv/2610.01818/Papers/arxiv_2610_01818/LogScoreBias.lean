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
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Logarithmic-Score Finite-Particle Bias Bounds

Exact $O(1/m)$ finite-particle bias bounds for the logarithmic scoring rule under fourth-moment
weight regularity, together with
metric-ball and countable-domain instantiations and a continuous-domain non-vacuity witness on
$\Theta = \mathbb{R}$, $\mathcal{X} = \mathbb{R}$.

## Main declarations

* `integral_centered_avg_sq_eq`, `integral_centered_avg_pow_four_le`, `abs_log_sub_sub_one_le`,
  `abs_sub_one_le_add_one_mul_abs_log`, `l2_sq_log_avg_le`: i.i.d. second and fourth central
  moment bounds on `productPrior`, pointwise log-ratio inequalities, and the $O(1/m)$ second moment
  bound on $\log U_m$.
* `single_logScoreBias_density_le`, `expected_logScoreBias_density_le`,
  `expected_finiteParticleBias_logScore_of_eval_le`: pointwise and sample-averaged $(18 C_{\log})/m$
  logarithmic-score finite-particle bias bounds.
* `continuousLogScoringRule`, `continuousLogScoringRule_withDensity_eq`,
  `continuousLogScoringRule_inducedPredictive_empiricalMeasure`,
  `continuousLogScoringRule_inducedPredictive_eq`,
  `expected_finiteParticleBias_continuousLogScoringRule_le`: canonical metric-ball logarithmic
  scoring rule, exact density evaluation under continuity, and $O(1/m)$ bias bound on
  `finiteParticleBias`.
* `logScoringRule_withDensity_eq_of_singleton_ne_zero`,
  `expected_finiteParticleBias_logScoringRule_of_countable_le`: countable-domain evaluation of
  `logScoringRule` and $O(1/m)$ bias bound.
* `exists_logScoreMomentCondition_witness`: continuous-domain witness for
  `HasLogScoreMomentCondition` on $\Theta = \mathbb{R}$, $\mathcal{X} = \mathbb{R}$ with
  $\nu = \mathrm{volume}$, $\Pi = Q^\star = \mathcal{N}(0, 1)$, and $C_{\log} = 20$.

## Source correspondence

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`):
  Appendix B.2.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_01818

section PrivateSumAndProductHelpers

private lemma sq_sum_fin_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have h2 : ∑ i ∈ s, (2 * f a * f i) ≤ ∑ i ∈ s, (f a ^ 2 + f i ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (f a - f i)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    have hsq : (f a + ∑ i ∈ s, f i) ^ 2 = f a ^ 2 + (∑ i ∈ s, f i) ^ 2 + 2 * f a * ∑ i ∈ s, f i :=
      by ring
    nlinarith

private lemma inv_mul_sum_sq_le {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    ((m : ℝ)⁻¹ * ∑ j : Fin m, f j) ^ 2 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, f j ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcs := sq_sum_fin_le (Finset.univ : Finset (Fin m)) f
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq
    (by rw [sq, mul_assoc, inv_mul_cancel_left₀ hm_pos.ne'])

private lemma integrable_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma mp_integrable_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν : Measure α} {proj : Ω → α} (hmp : MeasurePreserving proj μ ν)
    {f : α → ℝ} (hf : Integrable f ν) : Integrable (fun ω ↦ f (proj ω)) μ := by
  rw [← hmp.map_eq] at hf
  refine ⟨(hf.aemeasurable.comp_aemeasurable hmp.aemeasurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, (lintegral_map' hf.aemeasurable.eNorm hmp.aemeasurable).symm]
  exact hf.2

private lemma mp_integral_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν : Measure α} {proj : Ω → α} (hmp : MeasurePreserving proj μ ν)
    {f : α → ℝ} (hf : Integrable f ν) : (∫ ω, f (proj ω) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hmp.map_eq] at hf ⊢
  exact (integral_map hmp.aemeasurable hf.aemeasurable.aestronglyMeasurable).symm

private lemma integrable_centered_avg_sq {Θ : Type*} [MeasurableSpace Θ]
    {Q : Measure Θ} [IsProbabilityMeasure Q] {Z : Θ → ℝ} {m : ℕ} (hm : 0 < m)
    (hZ_meas : Measurable Z) (hZ2_int : Integrable (fun θ ↦ Z θ ^ 2) Q) :
    Integrable (fun θ : Fin m → Θ ↦ ((m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j)) ^ 2)
      (productPrior m Q) := by
  have hmp : ∀ j : Fin m, MeasurePreserving (Function.eval j) (productPrior m Q) Q := fun j ↦ by
    rw [productPrior_def]; exact measurePreserving_eval (fun _ : Fin m ↦ Q) j
  refine ((integrable_finset_sum_fn Finset.univ fun j _ ↦
    mp_integrable_comp (hmp j) hZ2_int).const_mul (m : ℝ)⁻¹).mono'
    (((Finset.measurable_sum Finset.univ fun j _ ↦
      hZ_meas.comp (measurable_pi_apply j)).const_mul _).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact inv_mul_sum_sq_le hm (fun j ↦ Z (θ j))

private lemma weight_moments_of_mean_one {Θ : Type*} [MeasurableSpace Θ]
    {Q : Measure Θ} [IsProbabilityMeasure Q] {W : Θ → ℝ}
    (hW_meas : Measurable W) (hW_mean : (∫ θ, W θ ∂Q) = 1)
    (hW4_int : Integrable (fun θ ↦ W θ ^ 4) Q) :
    Integrable (fun θ ↦ W θ ^ 2) Q ∧ Integrable W Q ∧ 1 ≤ (∫ θ, W θ ^ 4 ∂Q) ∧
      (∫ θ, (W θ - 1) ^ 2 ∂Q) ≤ (∫ θ, W θ ^ 4 ∂Q) ^ ((1 : ℝ) / 2) ∧
      Integrable (fun θ ↦ (W θ - 1) ^ 2) Q := by
  have hW2_mem2 : MemLp (fun θ ↦ W θ ^ 2) 2 Q :=
    (memLp_two_iff_integrable_sq (hW_meas.pow_const 2).aestronglyMeasurable).mpr
      (by simpa [← pow_mul] using hW4_int)
  have hW2_int : Integrable (fun θ ↦ W θ ^ 2) Q := hW2_mem2.integrable one_le_two
  have hW_mem2 : MemLp W 2 Q :=
    (memLp_two_iff_integrable_sq hW_meas.aestronglyMeasurable).mpr hW2_int
  have hW_int : Integrable W Q := hW_mem2.integrable one_le_two
  have c1 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hW_mem2 (memLp_const (1 : ℝ))
  have c2 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hW2_mem2 (memLp_const (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul, one_pow] at c1 c2
  rw [hW_mean] at c1
  have hW2_nn : 0 ≤ ∫ θ, W θ ^ 2 ∂Q := integral_nonneg (μ := Q) fun θ ↦ sq_nonneg (W θ)
  have h1_le_sq : (1 : ℝ) ≤ (∫ θ, W θ ^ 2 ∂Q) ^ 2 := by nlinarith
  have hsq_le : (∫ θ, W θ ^ 2 ∂Q) ^ 2 ≤ ∫ θ, W θ ^ 4 ∂Q := by simpa [← pow_mul] using c2
  have hrpow : (∫ θ, W θ ^ 2 ∂Q) ≤ (∫ θ, W θ ^ 4 ∂Q) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq' (Real.sqrt_sq hW2_nn)
  have hZ2_int : Integrable (fun θ ↦ (W θ - 1) ^ 2) Q :=
    ((hW2_int.sub (hW_int.const_mul 2)).add (integrable_const 1)).congr
      (Filter.Eventually.of_forall fun θ ↦ by dsimp; ring)
  have hZ2_eq : (∫ θ, (W θ - 1) ^ 2 ∂Q) = (∫ θ, W θ ^ 2 ∂Q) - 1 := by
    have hadd := integral_add (hW2_int.sub (hW_int.const_mul 2)) (integrable_const 1)
    have hsub := integral_sub hW2_int (hW_int.const_mul 2)
    simp only [Pi.sub_apply, integral_const_mul, hW_mean, integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hadd hsub
    rw [show (fun θ ↦ (W θ - 1) ^ 2) = fun θ ↦ W θ ^ 2 - 2 * W θ + 1 from funext fun _ ↦ by ring,
      hadd, hsub]; ring
  exact ⟨hW2_int, hW_int, h1_le_sq.trans hsq_le, by linarith, hZ2_int⟩

end PrivateSumAndProductHelpers

section LogScoreBias

/-- Second moment of an i.i.d. centered sample average on `productPrior m Q`: when
$\int Z\,\mathrm{d}Q = 0$ and $Z^2 \in L^1(Q)$,
$\int (m^{-1}\sum_{j=1}^m Z(\theta_j))^2\,\mathrm{d}Q^{\otimes m} = m^{-1}\int Z^2\,\mathrm{d}Q$. -/
theorem integral_centered_avg_sq_eq {Θ : Type*} [MeasurableSpace Θ]
    {Q : Measure Θ} [IsProbabilityMeasure Q] {Z : Θ → ℝ} {m : ℕ} (hm : 0 < m)
    (hZ_meas : Measurable Z) (hZ_mean : (∫ θ, Z θ ∂Q) = 0)
    (hZ2_int : Integrable (fun θ ↦ Z θ ^ 2) Q) :
    (∫ θ : Fin m → Θ, ((m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j)) ^ 2 ∂productPrior m Q) =
      (m : ℝ)⁻¹ * ∫ θ, Z θ ^ 2 ∂Q := by
  let Qm := productPrior m Q
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmp : ∀ j : Fin m, MeasurePreserving (Function.eval j) Qm Q := fun j ↦ by
    dsimp [Qm]; rw [productPrior_def]; exact measurePreserving_eval (fun _ : Fin m ↦ Q) j
  have hpair_int : ∀ j l : Fin m, Integrable (fun θ : Fin m → Θ ↦ Z (θ j) * Z (θ l)) Qm :=
    fun j l ↦ by
      have hmem (a : Fin m) : MemLp (fun θ : Fin m → Θ ↦ Z (θ a)) 2 Qm :=
        (memLp_two_iff_integrable_sq
          (hZ_meas.comp (measurable_pi_apply a)).aestronglyMeasurable).mpr
          (mp_integrable_comp (hmp a) hZ2_int)
      exact (hmem j).integrable_mul (hmem l)
  have hpair_eval : ∀ j l : Fin m,
      (∫ θ : Fin m → Θ, Z (θ j) * Z (θ l) ∂Qm) = if j = l then ∫ θ, Z θ ^ 2 ∂Q else 0 := by
    intro j l; by_cases hjl : j = l
    · subst hjl
      rw [ite_eq_left rfl, show (fun θ : Fin m → Θ ↦ Z (θ j) * Z (θ j)) =
        fun θ ↦ Z (θ j) ^ 2 from funext fun _ ↦ by ring]
      exact mp_integral_comp (hmp j) hZ2_int
    · rw [ite_eq_right hjl]
      let g : Fin m → Θ → ℝ := fun k x ↦ if k = j then Z x else if k = l then Z x else 1
      have hprod_eq : ∀ θ : Fin m → Θ, Z (θ j) * Z (θ l) = ∏ k : Fin m, g k (θ k) := fun θ ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) _
            (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ l⟩)]
        have hrest : ∏ k ∈ (Finset.univ.erase j).erase l, g k (θ k) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
        rw [hrest, mul_one]; simp [g, Ne.symm hjl]
      simp_rw [hprod_eq]; dsimp [Qm]; rw [productPrior_def, integral_fintype_prod_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [g] using hZ_mean)
  have hexp : ∀ θ : Fin m → Θ, ((m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j)) ^ 2 =
      ((m : ℝ)⁻¹ ^ 2) * ∑ j : Fin m, ∑ l : Fin m, Z (θ j) * Z (θ l) := fun θ ↦ by
    rw [mul_pow, sq (∑ j, Z (θ j)), Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [integral_const_mul,
    integral_finset_sum_fn _ fun j _ ↦ integrable_finset_sum_fn _ fun l _ ↦ hpair_int j l]
  simp_rw [integral_finset_sum_fn _ fun l _ ↦ hpair_int _ l, hpair_eval]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]

/-- Fourth central moment bound for an i.i.d. centered sample average on `productPrior m Q`: when
$\int Z\,\mathrm{d}Q = 0$ and $Z^4 \in L^1(Q)$,
$\int (m^{-1}\sum_{j=1}^m Z(\theta_j))^4\,\mathrm{d}Q^{\otimes m} \le
(3 / m^2)\int Z^4\,\mathrm{d}Q$. -/
theorem integral_centered_avg_pow_four_le {Θ : Type*} [MeasurableSpace Θ]
    {Q : Measure Θ} [IsProbabilityMeasure Q] {Z : Θ → ℝ} {m : ℕ} (hm : 0 < m)
    (hZ_meas : Measurable Z) (hZ_mean : (∫ θ, Z θ ∂Q) = 0)
    (hZ4_int : Integrable (fun θ ↦ Z θ ^ 4) Q) :
    (∫ θ : Fin m → Θ, ((m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j)) ^ 4 ∂productPrior m Q) ≤
      (3 / (m : ℝ) ^ 2) * ∫ θ, Z θ ^ 4 ∂Q := by
  classical
  let Qm := productPrior m Q
  let T := Fin m × Fin m × Fin m × Fin m
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hmp : ∀ j : Fin m, MeasurePreserving (Function.eval j) Qm Q := fun j ↦ by
    dsimp [Qm]; rw [productPrior_def]; exact measurePreserving_eval (fun _ : Fin m ↦ Q) j
  have hmem2 : ∀ a : Fin m, MemLp (fun θ : Fin m → Θ ↦ Z (θ a) ^ 2) 2 Qm := fun a ↦
    (memLp_two_iff_integrable_sq
      ((hZ_meas.comp (measurable_pi_apply a)).pow_const 2).aestronglyMeasurable).mpr
      (by simpa [← pow_mul] using mp_integrable_comp (hmp a) hZ4_int)
  let term : T → (Fin m → Θ) → ℝ := fun t θ ↦
    Z (θ t.1) * Z (θ t.2.1) * Z (θ t.2.2.1) * Z (θ t.2.2.2)
  have hterm_int : ∀ t : T, Integrable (term t) Qm := fun t ↦ by
    have h2 : ∀ a b : Fin m, MemLp (fun θ : Fin m → Θ ↦ Z (θ a) * Z (θ b)) 2 Qm := fun a b ↦
      (memLp_two_iff_integrable_sq ((hZ_meas.comp (measurable_pi_apply a)).mul
        (hZ_meas.comp (measurable_pi_apply b))).aestronglyMeasurable).mpr
        (((hmem2 a).integrable_mul (hmem2 b)).congr
          (Filter.Eventually.of_forall fun θ ↦ by dsimp; ring))
    exact ((h2 t.1 t.2.1).integrable_mul (h2 t.2.2.1 t.2.2.2)).congr
      (Filter.Eventually.of_forall fun θ ↦ by dsimp [term]; ring)
  have hexp4 : ∀ θ : Fin m → Θ, (∑ j : Fin m, Z (θ j)) ^ 4 = ∑ t : T, term t θ := fun θ ↦ by
    have h2 : (∑ j : Fin m, Z (θ j)) ^ 2 = ∑ p : Fin m × Fin m, Z (θ p.1) * Z (θ p.2) := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact (Fintype.sum_prod_type fun p : Fin m × Fin m ↦ Z (θ p.1) * Z (θ p.2)).symm
    have h4 : (∑ p : Fin m × Fin m, Z (θ p.1) * Z (θ p.2)) ^ 2 =
        ∑ q : (Fin m × Fin m) × (Fin m × Fin m),
          (Z (θ q.1.1) * Z (θ q.1.2)) * (Z (θ q.2.1) * Z (θ q.2.2)) := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact (Fintype.sum_prod_type fun q : (Fin m × Fin m) × (Fin m × Fin m) ↦
        (Z (θ q.1.1) * Z (θ q.1.2)) * (Z (θ q.2.1) * Z (θ q.2.2))).symm
    rw [show (∑ j : Fin m, Z (θ j)) ^ 4 = ((∑ j : Fin m, Z (θ j)) ^ 2) ^ 2 by ring, h2, h4]
    let e : (Fin m × Fin m) × (Fin m × Fin m) ≃ T :=
      ⟨fun x ↦ (x.1.1, x.1.2, x.2.1, x.2.2), fun y ↦ ((y.1, y.2.1), (y.2.2.1, y.2.2.2)),
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Fintype.sum_equiv e _ _ fun x ↦ by dsimp [e, term]; ring
  let S₁ : Finset T := Finset.univ.filter fun t : T ↦ t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2
  let S₂ : Finset T := Finset.univ.filter fun t : T ↦ t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2
  let S₃ : Finset T := Finset.univ.filter fun t : T ↦ t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1
  let S : Finset T := S₁ ∪ S₂ ∪ S₃
  have hzero_outside : ∀ t : T, t ∉ S → (∫ θ, term t θ ∂Qm) = 0 := by
    intro t ht
    simp only [S, S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_and] at ht
    obtain ⟨⟨ht12, ht13⟩, ht14⟩ := ht
    let c : Fin m → ℕ := fun k ↦
      (if k = t.1 then 1 else 0) + (if k = t.2.1 then 1 else 0) +
        (if k = t.2.2.1 then 1 else 0) + (if k = t.2.2.2 then 1 else 0)
    have hexists_one : ∃ k : Fin m, c k = 1 := by
      by_cases h12 : t.1 = t.2.1
      · have h34 : t.2.2.1 ≠ t.2.2.2 := ht12 h12
        by_cases h31 : t.2.2.1 = t.1
        · exact ⟨t.2.2.2, by
            dsimp [c]; simp [Ne.symm (h31 ▸ h34), h12 ▸ Ne.symm (h31 ▸ h34), Ne.symm h34]⟩
        · exact ⟨t.2.2.1, by dsimp [c]; simp [h31, h12 ▸ h31, h34]⟩
      · by_cases h13 : t.1 = t.2.2.1
        · have h24 : t.2.1 ≠ t.2.2.2 := ht13 h13
          by_cases h41 : t.2.2.2 = t.1
          · exact ⟨t.2.1, by dsimp [c]; simp [Ne.symm h12, h13 ▸ Ne.symm h12, h24]⟩
          · exact ⟨t.2.2.2, by dsimp [c]; simp [h41, Ne.symm h24, h13 ▸ h41]⟩
        · by_cases h14 : t.1 = t.2.2.2
          · exact ⟨t.2.1, by dsimp [c]; simp [Ne.symm h12, ht14 h14, h14 ▸ Ne.symm h12]⟩
          · exact ⟨t.1, by dsimp [c]; simp [h12, h13, h14]⟩
    obtain ⟨k₀, hk₀⟩ := hexists_one
    have hprod_term : ∀ θ : Fin m → Θ, term t θ = ∏ k : Fin m, Z (θ k) ^ c k := fun θ ↦ by
      have hsingle : ∀ j : Fin m, Z (θ j) = ∏ k : Fin m, Z (θ k) ^ (if k = j then 1 else 0) :=
        fun j ↦ by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hr : ∏ k ∈ Finset.univ.erase j, Z (θ k) ^ (if k = j then 1 else 0) = 1 :=
            Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
          rw [hr, mul_one, ite_eq_left rfl, pow_one]
      dsimp [term, c]
      conv_lhs =>
        rw [hsingle t.1, hsingle t.2.1, hsingle t.2.2.1, hsingle t.2.2.2,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by simp only [← pow_add]
    simp_rw [hprod_term]; dsimp [Qm]
    rw [productPrior_def, integral_fintype_prod_eq_prod (f := fun k x ↦ Z x ^ c k)]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simpa [hk₀] using hZ_mean)
  have hZ4_nn : 0 ≤ ∫ x, Z x ^ 4 ∂Q := integral_nonneg fun _ ↦ by positivity
  have hsq_pair_bound : ∀ a b : Fin m,
      (∫ θ, Z (θ a) ^ 2 * Z (θ b) ^ 2 ∂Qm) ≤ ∫ x, Z x ^ 4 ∂Q := fun a b ↦ by
    have hnn : 0 ≤ ∫ θ, Z (θ a) ^ 2 * Z (θ b) ^ 2 ∂Qm :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hmem2 a) (hmem2 b)
    have h4 (k : Fin m) : (∫ θ, (Z (θ k) ^ 2) ^ 2 ∂Qm) = ∫ x, Z x ^ 4 ∂Q := by
      simpa [← pow_mul] using mp_integral_comp (hmp k) hZ4_int
    rw [h4 a, h4 b, ← sq] at hcs
    exact (Real.sqrt_le_sqrt hcs).trans_eq (Real.sqrt_sq hZ4_nn) |>.trans_eq' (Real.sqrt_sq hnn)
  have hS_bound : ∀ t ∈ S, (∫ θ, term t θ ∂Qm) ≤ ∫ x, Z x ^ 4 ∂Q := fun t ht ↦ by
    simp only [S, S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at ht
    rcases ht with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · rw [show term t = fun θ ↦ Z (θ t.1) ^ 2 * Z (θ t.2.2.1) ^ 2 from
        funext fun θ ↦ by dsimp [term]; rw [← h1, ← h2]; ring]
      exact hsq_pair_bound t.1 t.2.2.1
    · rw [show term t = fun θ ↦ Z (θ t.1) ^ 2 * Z (θ t.2.1) ^ 2 from
        funext fun θ ↦ by dsimp [term]; rw [← h1, ← h2]; ring]
      exact hsq_pair_bound t.1 t.2.1
    · rw [show term t = fun θ ↦ Z (θ t.1) ^ 2 * Z (θ t.2.1) ^ 2 from
        funext fun θ ↦ by dsimp [term]; rw [← h1, ← h2]; ring]
      exact hsq_pair_bound t.1 t.2.1
  have hcard1 : S₁.card = m ^ 2 := by
    simpa [sq] using (Fintype.card_congr (⟨fun p : Fin m × Fin m ↦ ⟨(p.1, p.1, p.2, p.2), by
      simp [S₁]⟩, fun t ↦ (t.1.1, t.1.2.2.1), fun _ ↦ rfl, fun ⟨_, ht⟩ ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht; ext <;> simp [ht]⟩ :
      Fin m × Fin m ≃ {t : T // t ∈ S₁})).symm
  have hcard2 : S₂.card = m ^ 2 := by
    simpa [sq] using (Fintype.card_congr (⟨fun p : Fin m × Fin m ↦ ⟨(p.1, p.2, p.1, p.2), by
      simp [S₂]⟩, fun t ↦ (t.1.1, t.1.2.1), fun _ ↦ rfl, fun ⟨_, ht⟩ ↦ by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ht; ext <;> simp [ht]⟩ :
      Fin m × Fin m ≃ {t : T // t ∈ S₂})).symm
  have hcard3 : S₃.card = m ^ 2 := by
    simpa [sq] using (Fintype.card_congr (⟨fun p : Fin m × Fin m ↦ ⟨(p.1, p.2, p.2, p.1), by
      simp [S₃]⟩, fun t ↦ (t.1.1, t.1.2.1), fun _ ↦ rfl, fun ⟨_, ht⟩ ↦ by
        simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and] at ht; ext <;> simp [ht]⟩ :
      Fin m × Fin m ≃ {t : T // t ∈ S₃})).symm
  have hcardS : (S.card : ℝ) ≤ 3 * (m : ℝ) ^ 2 := by
    have h12 := (Finset.card_union_le S₁ S₂).trans_eq (by rw [hcard1, hcard2])
    have hle : S.card ≤ m ^ 2 + m ^ 2 + m ^ 2 :=
      (Finset.card_union_le (S₁ ∪ S₂) S₃).trans (by rw [hcard3]; exact Nat.add_le_add_right h12 _)
    have hcast : (S.card : ℝ) ≤ ((m ^ 2 + m ^ 2 + m ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    push_cast at hcast; linarith
  have hsum_le : (∫ θ : Fin m → Θ, (∑ j : Fin m, Z (θ j)) ^ 4 ∂Qm) ≤
      3 * (m : ℝ) ^ 2 * ∫ x, Z x ^ 4 ∂Q := by
    simp_rw [hexp4]; rw [integral_finset_sum_fn _ fun t _ ↦ hterm_int t,
      ← Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ hzero_outside t ht]
    calc ∑ t ∈ S, ∫ θ, term t θ ∂Qm ≤ ∑ _t ∈ S, ∫ x, Z x ^ 4 ∂Q := Finset.sum_le_sum hS_bound
      _ = (S.card : ℝ) * ∫ x, Z x ^ 4 ∂Q := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (m : ℝ) ^ 2 * ∫ x, Z x ^ 4 ∂Q := mul_le_mul_of_nonneg_right hcardS hZ4_nn
  rw [show (fun θ : Fin m → Θ ↦ ((m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j)) ^ 4) =
      fun θ ↦ ((m : ℝ)⁻¹ ^ 4) * (∑ j : Fin m, Z (θ j)) ^ 4 from funext fun _ ↦ by ring,
    integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hm_ne])

/-- Pointwise elementary inequality (`\citet[Lemma 5]{cherief-abdellatif_asymptotics_2025}`):
for every $u > 0$, $|\log u - (u - 1)| \le |(u - 1) \log u|$. -/
theorem abs_log_sub_sub_one_le {u : ℝ} (hu : 0 < u) :
    |Real.log u - (u - 1)| ≤ |(u - 1) * Real.log u| := by
  have hlog_le := Real.log_le_sub_one_of_pos hu
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu); rw [Real.log_inv] at hinv
  have hmul_u := mul_le_mul_of_nonneg_left (show 1 - u⁻¹ ≤ Real.log u by linarith) hu.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hu.ne'] at hmul_u
  have hmul_nn : 0 ≤ (u - 1) * Real.log u := by
    rcases le_total 1 u with hu1 | hu1
    · exact mul_nonneg (by linarith) (Real.log_nonneg hu1)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hu.le hu1)
  rw [abs_of_nonpos (by linarith), abs_of_nonneg hmul_nn]; linarith

/-- Pointwise elementary inequality bounding $|w - 1|$ by $(w + 1)|\log w|$ for all $w > 0$. -/
theorem abs_sub_one_le_add_one_mul_abs_log {w : ℝ} (hw : 0 < w) :
    |w - 1| ≤ (w + 1) * |Real.log w| := by
  rcases le_total 1 w with hw1 | hw1
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg hw1)]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hw); rw [Real.log_inv] at hinv
    have hmulw := mul_le_mul_of_nonneg_left (show 1 - w⁻¹ ≤ Real.log w by linarith) hw.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hw.ne'] at hmulw
    nlinarith [Real.log_nonneg hw1]
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (Real.log_nonpos hw.le hw1)]
    nlinarith [Real.log_le_sub_one_of_pos hw]

private lemma abs_log_le_two_mul_abs_sub_one {u : ℝ} (hu : (1 / 2 : ℝ) ≤ u) :
    |Real.log u| ≤ 2 * |u - 1| := by
  have hu_pos : 0 < u := by linarith
  rcases le_total 1 u with hu1 | hu1
  · rw [abs_of_nonneg (Real.log_nonneg hu1), abs_of_nonneg (by linarith)]
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  · rw [abs_of_nonpos (Real.log_nonpos hu_pos.le hu1), abs_of_nonpos (by linarith)]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos); rw [Real.log_inv] at hinv
    have h1 : u⁻¹ - 1 ≤ 2 * (1 - u) := by
      rw [inv_eq_one_div, div_sub_one hu_pos.ne', div_le_iff₀ hu_pos]; nlinarith
    linarith

private lemma pow_four_add_one_le (w : ℝ) : (w + 1) ^ 4 ≤ 8 * (w ^ 4 + 1) := by
  have h1 : (w + 1) ^ 2 ≤ 2 * (w ^ 2 + 1) := by nlinarith [sq_nonneg (w - 1)]
  have h2 : (w ^ 2 + 1) ^ 2 ≤ 2 * (w ^ 4 + 1) := by nlinarith [sq_nonneg (w ^ 2 - 1)]
  exact (show (w + 1) ^ 4 = ((w + 1) ^ 2) ^ 2 by ring) ▸
    (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans (by linarith)

private lemma pow_four_sub_one_le (w : ℝ) : (w - 1) ^ 4 ≤ 8 * (w ^ 4 + 1) := by
  have h1 := pow_four_add_one_le (-w)
  have hsq : (-w) ^ 4 = w ^ 4 := by ring
  have hsub : (-w + 1) ^ 4 = (w - 1) ^ 4 := by ring
  linarith

/-- Exact $O(1/m)$ fourth-moment bound for $\mathbb{E}_{Q^{\otimes m}}[(\log U_m)^2]$ under i.i.d.
positive unit-mean weights $W > 0$ with $\mathbb{E}_Q[W] = 1$
(`\citet[Lemma 6(ii)]{cherief-abdellatif_asymptotics_2025}`), proved unconditionally from
`integral_centered_avg_sq_eq` and `integral_centered_avg_pow_four_le`. -/
theorem l2_sq_log_avg_le {Θ : Type*} [MeasurableSpace Θ]
    {Q : Measure Θ} [IsProbabilityMeasure Q] {W : Θ → ℝ} {m : ℕ} (hm : 0 < m)
    (hW_meas : Measurable W) (hW_pos : ∀ θ, 0 < W θ)
    (hW_mean : (∫ θ, W θ ∂Q) = 1)
    (hW4_int : Integrable (fun θ ↦ W θ ^ 4) Q)
    (hlogW4_int : Integrable (fun θ ↦ (Real.log (W θ)) ^ 4) Q) :
    Integrable (fun θ : Fin m → Θ ↦
      (Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, W (θ j))) ^ 2) (productPrior m Q) ∧
    (∫ θ : Fin m → Θ,
      (Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, W (θ j))) ^ 2 ∂productPrior m Q) ≤
      (36 / (m : ℝ)) * (∫ θ, W θ ^ 4 ∂Q) ^ ((1 : ℝ) / 2) *
        (1 + (∫ θ, (Real.log (W θ)) ^ 4 ∂Q) ^ ((1 : ℝ) / 4)) ^ 2 := by
  let Qm := productPrior m Q
  let U : (Fin m → Θ) → ℝ := fun θ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, W (θ j)
  let E : Set (Fin m → Θ) := {θ | (1 / 2 : ℝ) ≤ U θ}
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hU_meas : Measurable U :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ hW_meas.comp (measurable_pi_apply j)).const_mul _
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hU_meas
  have hU_pos : ∀ θ, 0 < U θ := fun θ ↦
    mul_pos (inv_pos.mpr hm_pos)
      (Finset.sum_pos (fun j _ ↦ hW_pos (θ j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
  obtain ⟨hW2_int, hW_int, hA_ge_one, hZ2_le, hZ2_int⟩ :=
    weight_moments_of_mean_one hW_meas hW_mean hW4_int
  let Z : Θ → ℝ := fun θ ↦ W θ - 1
  have hZ_meas : Measurable Z := hW_meas.sub measurable_const
  have hZ_mean : (∫ θ, Z θ ∂Q) = 0 := by
    simp [Z, integral_sub hW_int (integrable_const 1), hW_mean]
  have hZ4_int : Integrable (fun θ ↦ Z θ ^ 4) Q := by
    refine ((hW4_int.add (integrable_const 1)).const_mul 8).mono'
      (hZ_meas.pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_four_sub_one_le (W θ)
  have hU_sub_eq : ∀ θ : Fin m → Θ, U θ - 1 = (m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j) := fun θ ↦ by
    dsimp [U, Z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, mul_sub, inv_mul_cancel₀ hm_pos.ne']
  have hvar_U : (∫ θ, (U θ - 1) ^ 2 ∂Qm) = (m : ℝ)⁻¹ * ∫ θ, Z θ ^ 2 ∂Q := by
    simp_rw [hU_sub_eq]; exact integral_centered_avg_sq_eq hm hZ_meas hZ_mean hZ2_int
  have hpow4_U : (∫ θ, (U θ - 1) ^ 4 ∂Qm) ≤ (3 / (m : ℝ) ^ 2) * ∫ θ, Z θ ^ 4 ∂Q := by
    simp_rw [hU_sub_eq]; exact integral_centered_avg_pow_four_le hm hZ_meas hZ_mean hZ4_int
  have hmp_j : ∀ j : Fin m, MeasurePreserving (Function.eval j) Qm Q := fun j ↦ by
    dsimp [Qm]; rw [productPrior_def]; exact measurePreserving_eval (fun _ : Fin m ↦ Q) j
  have hU_sub2_int : Integrable (fun θ ↦ (U θ - 1) ^ 2) Qm :=
    (integrable_centered_avg_sq hm hZ_meas hZ2_int).congr
      (Filter.Eventually.of_forall fun θ ↦ by dsimp; rw [hU_sub_eq])
  have hU_sub4_int : Integrable (fun θ ↦ (U θ - 1) ^ 4) Qm := by
    have hsum4 : ∀ θ : Fin m → Θ, (U θ - 1) ^ 4 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j) ^ 4 := fun θ ↦ by
      have h1 : (U θ - 1) ^ 2 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j) ^ 2 :=
        (hU_sub_eq θ).symm ▸ inv_mul_sum_sq_le hm (fun j ↦ Z (θ j))
      have h2 := inv_mul_sum_sq_le hm (fun j ↦ Z (θ j) ^ 2)
      simp only [← pow_mul] at h2
      exact (show (U θ - 1) ^ 4 = ((U θ - 1) ^ 2) ^ 2 by ring) ▸
        (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans h2
    refine ((integrable_finset_sum_fn Finset.univ fun j _ ↦
      mp_integrable_comp (hmp_j j) hZ4_int).const_mul (m : ℝ)⁻¹).mono'
      ((hU_meas.sub measurable_const).pow_const 4).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hrhs_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j) ^ 4 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (U θ - 1) ^ 4), Function.eval,
      Real.norm_of_nonneg hrhs_nn] using hsum4 θ
  have hlogW2_int : Integrable (fun θ ↦ (Real.log (W θ)) ^ 2) Q :=
    ((memLp_two_iff_integrable_sq (hW_meas.log.pow_const 2).aestronglyMeasurable).mpr
      (by simpa [← pow_mul] using hlogW4_int)).integrable one_le_two
  have hpt_E : ∀ θ ∈ E, (Real.log (U θ)) ^ 2 ≤ 4 * (U θ - 1) ^ 2 := fun θ hθ ↦ by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_two_mul_abs_sub_one hθ) 2
    rw [sq_abs, mul_pow, sq_abs] at h2; linarith
  have hpt_Ec : ∀ θ ∈ Eᶜ, (Real.log (U θ)) ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ j : Fin m, (Real.log (W (θ j))) ^ 2 := fun θ hθ ↦ by
    simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hθ
    have hjen := ConvexOn.map_sum_le strictConcaveOn_log_Ioi.concaveOn.neg
      (t := Finset.univ) (w := fun _ : Fin m ↦ (m : ℝ)⁻¹) (p := fun j ↦ W (θ j))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne'])
      (fun j _ ↦ hW_pos (θ j))
    have havg_eq : (∑ j : Fin m, (m : ℝ)⁻¹ * W (θ j)) = U θ := by simp [U, Finset.mul_sum]
    simp only [smul_eq_mul, Pi.neg_apply] at hjen
    rw [havg_eq, ← Finset.mul_sum, Finset.sum_neg_distrib] at hjen
    have hlogU_nonpos : Real.log (U θ) ≤ 0 := Real.log_nonpos (hU_pos θ).le (by linarith)
    have hsq1 : (Real.log (U θ)) ^ 2 ≤ ((m : ℝ)⁻¹ * ∑ j : Fin m, Real.log (W (θ j))) ^ 2 := by
      have hneg_le : -Real.log (U θ) ≤ -((m : ℝ)⁻¹ * ∑ j : Fin m, Real.log (W (θ j))) := by linarith
      simpa [neg_sq] using pow_le_pow_left₀ (by linarith : 0 ≤ -Real.log (U θ)) hneg_le 2
    exact hsq1.trans (inv_mul_sum_sq_le hm (fun j : Fin m ↦ Real.log (W (θ j))))
  have hsum_logW2_int : Integrable (fun θ : Fin m → Θ ↦
      (m : ℝ)⁻¹ * ∑ j : Fin m, (Real.log (W (θ j))) ^ 2) Qm :=
    (integrable_finset_sum_fn _ fun j _ ↦ mp_integrable_comp (hmp_j j) hlogW2_int).const_mul _
  have hlogU2_int : Integrable (fun θ : Fin m → Θ ↦ (Real.log (U θ)) ^ 2) Qm := by
    refine ((hU_sub2_int.const_mul 4).add hsum_logW2_int).mono'
      (hU_meas.log.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    by_cases hθ : θ ∈ E
    · exact (hpt_E θ hθ).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    · exact (hpt_Ec θ hθ).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨hlogU2_int, ?_⟩
  let A : ℝ := ∫ θ, W θ ^ 4 ∂Q
  let B : ℝ := ∫ θ, (Real.log (W θ)) ^ 4 ∂Q
  have hA_nonneg : 0 ≤ A := integral_nonneg fun _ ↦ pow_nonneg (hW_pos _).le 4
  have hB_nonneg : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hZ4_le : (∫ θ, Z θ ^ 4 ∂Q) ≤ 16 * A := by
    have hmono := integral_mono hZ4_int ((hW4_int.add (integrable_const 1)).const_mul 8)
      fun θ ↦ pow_four_sub_one_le (W θ)
    simp only [Pi.add_apply, integral_const_mul, integral_add hW4_int (integrable_const 1),
      integral_const, probReal_univ, smul_eq_mul, mul_one] at hmono
    dsimp [A] at hA_ge_one ⊢; linarith
  have hpart1 : (∫ θ in E, (Real.log (U θ)) ^ 2 ∂Qm) ≤ (4 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) :=
    calc (∫ θ in E, (Real.log (U θ)) ^ 2 ∂Qm)
        ≤ ∫ θ in E, 4 * (U θ - 1) ^ 2 ∂Qm :=
          setIntegral_mono_on hlogU2_int.integrableOn (hU_sub2_int.const_mul 4).integrableOn
            hE_meas hpt_E
      _ ≤ ∫ θ, 4 * (U θ - 1) ^ 2 ∂Qm := setIntegral_le_integral (hU_sub2_int.const_mul 4)
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ = (4 / (m : ℝ)) * ∫ θ, Z θ ^ 2 ∂Q := by rw [integral_const_mul, hvar_U]; ring
      _ ≤ (4 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hZ2_le (by positivity)
  have hpart2 : (∫ θ in Eᶜ, (Real.log (U θ)) ^ 2 ∂Qm) ≤
      (32 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) := by
    have hstep1 : (∫ θ in Eᶜ, (Real.log (U θ)) ^ 2 ∂Qm) ≤
        (m : ℝ)⁻¹ * ∑ j : Fin m, ∫ θ in Eᶜ, (Real.log (W (θ j))) ^ 2 ∂Qm := by
      have h0 := setIntegral_mono_on hlogU2_int.integrableOn hsum_logW2_int.integrableOn
        hE_meas.compl hpt_Ec
      rw [integral_const_mul, integral_finset_sum_fn _ fun j _ ↦
        (mp_integrable_comp (hmp_j j) hlogW2_int).integrableOn] at h0
      exact h0
    have hterm : ∀ j : Fin m, (∫ θ in Eᶜ, (Real.log (W (θ j))) ^ 2 ∂Qm) ≤
        B ^ ((1 : ℝ) / 2) * (Qm.real Eᶜ) ^ ((1 : ℝ) / 2) := fun j ↦ by
      have hmem_f : MemLp (fun θ : Fin m → Θ ↦ (Real.log (W (θ j))) ^ 2) 2 Qm :=
        (memLp_two_iff_integrable_sq
          (((hW_meas.comp (measurable_pi_apply j)).log.pow_const 2).aestronglyMeasurable)).mpr
          (by simpa [← pow_mul] using mp_integrable_comp (hmp_j j) hlogW4_int)
      have hind_sq : (fun θ : Fin m → Θ ↦ (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) θ) ^ 2) =
          Eᶜ.indicator (fun _ ↦ (1 : ℝ)) := by ext θ; by_cases hθ : θ ∈ Eᶜ <;> simp [hθ]
      have hmem_ind : MemLp (Eᶜ.indicator (fun _ : Fin m → Θ ↦ (1 : ℝ))) 2 Qm := by
        rw [memLp_two_iff_integrable_sq
          (measurable_const.indicator hE_meas.compl).aestronglyMeasurable, hind_sq]
        exact (integrable_const (1 : ℝ)).indicator hE_meas.compl
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_f hmem_ind
      have h_eq_ind : (∫ θ, (Real.log (W (θ j))) ^ 2 * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) θ ∂Qm) =
          ∫ θ in Eᶜ, (Real.log (W (θ j))) ^ 2 ∂Qm := by
        rw [← integral_indicator hE_meas.compl]; congr 1; ext θ; by_cases hθ : θ ∈ Eᶜ <;> simp [hθ]
      have h_ind_int : (∫ θ, (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) θ) ^ 2 ∂Qm) = Qm.real Eᶜ := by
        rw [hind_sq, integral_indicator hE_meas.compl]; simp [Measure.real]
      have h4_eq : (∫ θ, ((Real.log (W (θ j))) ^ 2) ^ 2 ∂Qm) = B := by
        simpa [B, ← pow_mul] using mp_integral_comp (hmp_j j) hlogW4_int
      rw [h_eq_ind, h_ind_int, h4_eq] at hcs
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hB_nonneg]
      exact (Real.sqrt_le_sqrt hcs).trans_eq'
        (Real.sqrt_sq (setIntegral_nonneg hE_meas.compl fun _ _ ↦ sq_nonneg _))
    have hmarkov4 : Qm.real Eᶜ ≤ ((32 / (m : ℝ)) * A ^ ((1 : ℝ) / 2)) ^ 2 := by
      have hsub : Eᶜ ⊆ {θ | (1 / 16 : ℝ) ≤ (U θ - 1) ^ 4} := fun θ hθ ↦ by
        simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hθ
        have hsq : (1 / 4 : ℝ) ≤ (U θ - 1) ^ 2 := by nlinarith
        exact (by norm_num : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2) ▸
          (pow_le_pow_left₀ (by norm_num) hsq 2).trans_eq (by ring)
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ by positivity) hU_sub4_int (1 / 16 : ℝ)
      have h16 : Qm.real Eᶜ ≤ 16 * ∫ θ, (U θ - 1) ^ 4 ∂Qm := by
        linarith [measureReal_mono (μ := Qm) hsub]
      have h768 : Qm.real Eᶜ ≤ (768 / (m : ℝ) ^ 2) * A := by
        have hstep : 16 * ((3 / (m : ℝ) ^ 2) * ∫ θ, Z θ ^ 4 ∂Q) ≤
            16 * ((3 / (m : ℝ) ^ 2) * (16 * A)) := by gcongr
        exact (h16.trans (mul_le_mul_of_nonneg_left hpow4_U (by norm_num))).trans
          (hstep.trans_eq (by ring))
      have hA_sq : (A ^ ((1 : ℝ) / 2)) ^ 2 = A := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nonneg]; norm_num
      rw [mul_pow, hA_sq, show (32 / (m : ℝ)) ^ 2 * A = (1024 / (m : ℝ) ^ 2) * A by ring]
      exact h768.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) hA_nonneg)
    have hsqrt_mk : (Qm.real Eᶜ) ^ ((1 : ℝ) / 2) ≤ (32 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hmarkov4).trans_eq (Real.sqrt_sq (by positivity))
    calc (∫ θ in Eᶜ, (Real.log (U θ)) ^ 2 ∂Qm)
        ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, B ^ ((1 : ℝ) / 2) * (Qm.real Eᶜ) ^ ((1 : ℝ) / 2) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j)
            (by positivity))
      _ = B ^ ((1 : ℝ) / 2) * (Qm.real Eᶜ) ^ ((1 : ℝ) / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne']
      _ ≤ B ^ ((1 : ℝ) / 2) * ((32 / (m : ℝ)) * A ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_mk (Real.rpow_nonneg hB_nonneg _)
      _ = (32 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) := by ring
  have hsplit : (∫ θ, (Real.log (U θ)) ^ 2 ∂Qm) =
      (∫ θ in E, (Real.log (U θ)) ^ 2 ∂Qm) + (∫ θ in Eᶜ, (Real.log (U θ)) ^ 2 ∂Qm) :=
    (integral_add_compl hE_meas hlogU2_int).symm
  have hB_sq : (B ^ ((1 : ℝ) / 4)) ^ 2 = B ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nonneg]; norm_num
  have hB4_nn : 0 ≤ B ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hB_nonneg _
  have hA_half_nn : 0 ≤ A ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hA_nonneg _
  have hquad : (4 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) +
      (32 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) ≤
      (36 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) * (1 + B ^ ((1 : ℝ) / 4)) ^ 2 := by
    have h1 : 4 + 32 * B ^ ((1 : ℝ) / 2) ≤ 36 * (1 + B ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [← hB_sq]; nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (m : ℝ)⁻¹ * A ^ ((1 : ℝ) / 2) by positivity)
    linarith [show (4 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) +
        (32 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) =
        (m : ℝ)⁻¹ * A ^ ((1 : ℝ) / 2) * (4 + 32 * B ^ ((1 : ℝ) / 2)) from by ring,
      show (m : ℝ)⁻¹ * A ^ ((1 : ℝ) / 2) * (36 * (1 + B ^ ((1 : ℝ) / 4)) ^ 2) =
        (36 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) * (1 + B ^ ((1 : ℝ) / 4)) ^ 2 from by ring]
  exact (hsplit ▸ add_le_add hpart1 hpart2).trans hquad

/-- Pointwise single-observation $O(1/m)$ logarithmic-score bias bound under
`HasLogScoreMomentCondition` with zero auxiliary binders. -/
theorem single_logScoreBias_density_le
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {C_log : ℝ} {m : ℕ} (hm : 0 < m)
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log) (y : 𝓧) :
    0 < ∫ θ', p θ' y ∂Q_star ∧
    Integrable (fun θ : Fin m → Θ ↦
      -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) +
        Real.log (∫ θ', p θ' y ∂Q_star)) (productPrior m Q_star) ∧
    0 ≤ (∫ θ : Fin m → Θ,
      (-Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) +
        Real.log (∫ θ', p θ' y ∂Q_star)) ∂productPrior m Q_star) ∧
    (∫ θ : Fin m → Θ,
      (-Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) +
        Real.log (∫ θ', p θ' y ∂Q_star)) ∂productPrior m Q_star) ≤
      (18 / (m : ℝ)) *
        ((∫ θ, (p θ y / ∫ θ', p θ' y ∂Q_star) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 2) *
          (∫ θ, (Real.log (p θ y / ∫ θ', p θ' y ∂Q_star)) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 4) + 1) := by
  let _ : IsProbabilityMeasure Q_star := hcond.isProb
  let Qm : Measure (Fin m → Θ) := productPrior m Q_star
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnorm_pos : 0 < ∫ θ', p θ' y ∂Q_star := by
    refine lt_of_le_of_ne (integral_nonneg fun θ ↦ (hcond.p_pos θ y).le) fun h0 ↦ ?_
    obtain ⟨θ₀, hθ₀⟩ := ((integral_eq_zero_iff_of_nonneg (fun θ ↦ (hcond.p_pos θ y).le)
      (hcond.p_int_star y)).mp h0.symm).exists
    exact (hcond.p_pos θ₀ y).ne' hθ₀
  let W : Θ → ℝ := fun θ ↦ p θ y / ∫ θ', p θ' y ∂Q_star
  let U : (Fin m → Θ) → ℝ := fun θ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, W (θ j)
  have hp_y_meas : Measurable (fun θ ↦ p θ y) :=
    hcond.p_meas.comp (measurable_id.prodMk measurable_const)
  have hW_meas : Measurable W := hp_y_meas.div_const _
  have hW_pos : ∀ θ, 0 < W θ := fun θ ↦ div_pos (hcond.p_pos θ y) hnorm_pos
  have hW_mean : (∫ θ, W θ ∂Q_star) = 1 := by simp [W, integral_div, div_self hnorm_pos.ne']
  have hU_meas : Measurable U :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ hW_meas.comp (measurable_pi_apply j)).const_mul _
  have hU_pos : ∀ θ, 0 < U θ := fun θ ↦
    mul_pos (inv_pos.mpr hm_pos)
      (Finset.sum_pos (fun j _ ↦ hW_pos (θ j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
  have hrew_log : ∀ θ : Fin m → Θ,
      -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) + Real.log (∫ θ', p θ' y ∂Q_star) =
        -Real.log (U θ) := fun θ ↦ by
    have hsum_pos : 0 < (m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y := mul_pos (inv_pos.mpr hm_pos)
      (Finset.sum_pos (fun j _ ↦ hcond.p_pos (θ j) y) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
    have hU_eq : U θ = ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) / ∫ θ', p θ' y ∂Q_star := by
      dsimp [U, W]; rw [← Finset.sum_div, mul_div_assoc]
    rw [hU_eq, Real.log_div hsum_pos.ne' hnorm_pos.ne']; ring
  obtain ⟨hlogU2_int, hlogU2_le⟩ :=
    l2_sq_log_avg_le hm hW_meas hW_pos hW_mean (hcond.w4_integrable y) (hcond.log_w4_integrable y)
  have hmem_logU : MemLp (fun θ ↦ Real.log (U θ)) 2 Qm :=
    (memLp_two_iff_integrable_sq hU_meas.log.aestronglyMeasurable).mpr hlogU2_int
  have hlogU_int : Integrable (fun θ ↦ Real.log (U θ)) Qm := hmem_logU.integrable one_le_two
  have hint_lhs : Integrable (fun θ : Fin m → Θ ↦
      -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) +
        Real.log (∫ θ', p θ' y ∂Q_star)) Qm :=
    hlogU_int.neg.congr (Filter.Eventually.of_forall fun θ ↦ (hrew_log θ).symm)
  have hmp_j : ∀ j : Fin m, MeasurePreserving (Function.eval j) Qm Q_star := fun j ↦ by
    dsimp [Qm]; rw [productPrior_def]; exact measurePreserving_eval (fun _ : Fin m ↦ Q_star) j
  obtain ⟨_, hW_int, _, hZ2_le, hZ2_int⟩ :=
    weight_moments_of_mean_one hW_meas hW_mean (hcond.w4_integrable y)
  have hU_int : Integrable U Qm :=
    (integrable_finset_sum_fn _ fun j _ ↦ mp_integrable_comp (hmp_j j) hW_int).const_mul _
  have hU_mean : (∫ θ, U θ ∂Qm) = 1 := by
    dsimp [U]
    rw [integral_const_mul, integral_finset_sum_fn _ fun j _ ↦ mp_integrable_comp (hmp_j j) hW_int]
    have h1 : ∀ j : Fin m, (∫ θ : Fin m → Θ, W (θ j) ∂Qm) = 1 := fun j ↦
      (mp_integral_comp (hmp_j j) hW_int).trans hW_mean
    simp [h1, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hm_pos.ne']
  have hbias_eq : (∫ θ : Fin m → Θ,
      (-Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) +
        Real.log (∫ θ', p θ' y ∂Q_star)) ∂Qm) =
      ∫ θ, (U θ - 1 - Real.log (U θ)) ∂Qm := by
    simp_rw [hrew_log]
    have hsub := integral_sub (hU_int.sub (integrable_const 1)) hlogU_int
    have hsub1 := integral_sub hU_int (integrable_const 1)
    simp only [Pi.sub_apply] at hsub hsub1
    rw [hsub, hsub1, hU_mean, integral_const, integral_neg]; simp
  have hnn_bias : 0 ≤ ∫ θ, (U θ - 1 - Real.log (U θ)) ∂Qm :=
    integral_nonneg (μ := Qm) fun θ ↦ by dsimp; linarith [Real.log_le_sub_one_of_pos (hU_pos θ)]
  let Z : Θ → ℝ := fun θ ↦ W θ - 1
  have hZ_meas : Measurable Z := hW_meas.sub measurable_const
  have hZ_mean : (∫ θ, Z θ ∂Q_star) = 0 := by
    simp [Z, integral_sub hW_int (integrable_const 1), hW_mean]
  have hU_sub_eq : ∀ θ : Fin m → Θ, U θ - 1 = (m : ℝ)⁻¹ * ∑ j : Fin m, Z (θ j) := fun θ ↦ by
    dsimp [U, Z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, mul_sub, inv_mul_cancel₀ hm_pos.ne']
  have hvar_U : (∫ θ, (U θ - 1) ^ 2 ∂Qm) = (m : ℝ)⁻¹ * ∫ θ, Z θ ^ 2 ∂Q_star := by
    simp_rw [hU_sub_eq]; exact integral_centered_avg_sq_eq hm hZ_meas hZ_mean hZ2_int
  have hmem_U : MemLp (fun θ ↦ U θ - 1) 2 Qm :=
    (memLp_two_iff_integrable_sq (hU_meas.sub measurable_const).aestronglyMeasurable).mpr
      ((integrable_centered_avg_sq hm hZ_meas hZ2_int).congr
        (Filter.Eventually.of_forall fun θ ↦ by dsimp; rw [hU_sub_eq]))
  have hcs_abs : (∫ θ, |(U θ - 1) * Real.log (U θ)| ∂Qm) ≤
      (∫ θ, (U θ - 1) ^ 2 ∂Qm) ^ ((1 : ℝ) / 2) *
        (∫ θ, (Real.log (U θ)) ^ 2 ∂Qm) ^ ((1 : ℝ) / 2) := by
    have hsq1_nn : 0 ≤ ∫ θ, (U θ - 1) ^ 2 ∂Qm := integral_nonneg fun _ ↦ sq_nonneg _
    have habs_nn : 0 ≤ ∫ θ, |(U θ - 1) * Real.log (U θ)| ∂Qm := integral_nonneg fun _ ↦ abs_nonneg _
    have hsq_bound : (∫ θ, |(U θ - 1) * Real.log (U θ)| ∂Qm) ^ 2 ≤
        (∫ θ, (U θ - 1) ^ 2 ∂Qm) * (∫ θ, (Real.log (U θ)) ^ 2 ∂Qm) := by
      have h_eq_abs : (fun θ ↦ |(U θ - 1) * Real.log (U θ)|) =
          fun θ ↦ |U θ - 1| * |Real.log (U θ)| := funext fun _ ↦ abs_mul _ _
      simpa [h_eq_abs, Real.norm_eq_abs, sq_abs] using
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_U.norm hmem_logU.norm
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hsq1_nn]
    exact (Real.sqrt_le_sqrt hsq_bound).trans_eq' (Real.sqrt_sq habs_nn)
  have hpt_le : (∫ θ, (U θ - 1 - Real.log (U θ)) ∂Qm) ≤
      ∫ θ, |(U θ - 1) * Real.log (U θ)| ∂Qm :=
    integral_mono ((hU_int.sub (integrable_const 1)).sub hlogU_int)
      (hmem_U.integrable_mul hmem_logU).norm fun θ ↦
      (show U θ - 1 - Real.log (U θ) ≤ |Real.log (U θ) - (U θ - 1)| by
        rw [← neg_sub]; exact neg_le_abs _).trans (abs_log_sub_sub_one_le (hU_pos θ))
  let A : ℝ := ∫ θ, W θ ^ 4 ∂Q_star
  let B : ℝ := ∫ θ, (Real.log (W θ)) ^ 4 ∂Q_star
  let V : ℝ := ∫ θ, Z θ ^ 2 ∂Q_star
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ pow_nonneg (hW_pos _).le 4
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hV_sqrt_le1 : V ^ ((1 : ℝ) / 2) ≤ A ^ ((1 : ℝ) / 4) :=
    (Real.rpow_le_rpow hV_nn hZ2_le (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hA_nn]; norm_num)
  have hV_sqrt_le2 : V ^ ((1 : ℝ) / 2) ≤ 2 * A ^ ((1 : ℝ) / 4) * B ^ ((1 : ℝ) / 4) := by
    have hWp1_meas : Measurable (fun θ ↦ W θ + 1) := hW_meas.add_const 1
    have hWp1_4_int : Integrable (fun θ ↦ (W θ + 1) ^ 4) Q_star := by
      refine (((hcond.w4_integrable y).add (integrable_const 1)).const_mul 8).mono'
        (hWp1_meas.pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]; exact pow_four_add_one_le (W θ)
    have hmem_Wp1 : MemLp (fun θ ↦ (W θ + 1) ^ 2) 2 Q_star :=
      (memLp_two_iff_integrable_sq (hWp1_meas.pow_const 2).aestronglyMeasurable).mpr
        (by simpa [← pow_mul] using hWp1_4_int)
    have hmem_logW2 : MemLp (fun θ ↦ (Real.log (W θ)) ^ 2) 2 Q_star :=
      (memLp_two_iff_integrable_sq (hW_meas.log.pow_const 2).aestronglyMeasurable).mpr
        (by simpa [← pow_mul] using hcond.log_w4_integrable y)
    have hV_le_prod : V ≤ ∫ θ, (W θ + 1) ^ 2 * (Real.log (W θ)) ^ 2 ∂Q_star :=
      integral_mono hZ2_int (hmem_Wp1.integrable_mul hmem_logW2) fun θ ↦ by
        simpa [Z, sq_abs, mul_pow] using
          pow_le_pow_left₀ (abs_nonneg _) (abs_sub_one_le_add_one_mul_abs_log (hW_pos θ)) 2
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_Wp1 hmem_logW2
    have hWp1_le : (∫ θ, ((W θ + 1) ^ 2) ^ 2 ∂Q_star) ≤ 16 * A := by
      have hmono := integral_mono hWp1_4_int
        (((hcond.w4_integrable y).add (integrable_const 1)).const_mul 8)
        fun θ ↦ pow_four_add_one_le (W θ)
      simp only [Pi.add_apply, integral_const_mul,
        integral_add (hcond.w4_integrable y) (integrable_const 1), integral_const,
        probReal_univ, smul_eq_mul, mul_one] at hmono
      rw [show (∫ θ, ((W θ + 1) ^ 2) ^ 2 ∂Q_star) = ∫ θ, (W θ + 1) ^ 4 ∂Q_star by
        congr 1; ext θ; ring]
      have hA1 : 1 ≤ A := by
        simpa [A] using (weight_moments_of_mean_one hW_meas hW_mean (hcond.w4_integrable y)).2.2.1
      dsimp [A] at hA1 ⊢; linarith
    rw [show (∫ θ, ((Real.log (W θ)) ^ 2) ^ 2 ∂Q_star) = B by dsimp [B]; congr 1; ext θ; ring]
      at hcs
    have hV_sq : V ^ 2 ≤ 16 * A * B := (pow_le_pow_left₀ hV_nn hV_le_prod 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right hWp1_le hB_nn))
    have hV_le_4 : V ≤ (2 * A ^ ((1 : ℝ) / 4) * B ^ ((1 : ℝ) / 4)) ^ 2 := by
      have h4 (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
      have hrhs4 : ((2 * A ^ ((1 : ℝ) / 4) * B ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 = 16 * A * B := by
        calc ((2 * A ^ ((1 : ℝ) / 4) * B ^ ((1 : ℝ) / 4)) ^ 2) ^ 2
            = 16 * (A ^ ((1 : ℝ) / 4)) ^ 4 * (B ^ ((1 : ℝ) / 4)) ^ 4 := by ring
          _ = 16 * A * B := by rw [h4 A hA_nn, h4 B hB_nn]
      rw [← hrhs4] at hV_sq
      exact (Real.sqrt_le_sqrt hV_sq).trans_eq (Real.sqrt_sq (sq_nonneg _)) |>.trans_eq'
        (Real.sqrt_sq hV_nn)
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hV_le_4).trans_eq (Real.sqrt_sq (by positivity))
  have hlogU_sqrt : (∫ θ, (Real.log (U θ)) ^ 2 ∂Qm) ^ ((1 : ℝ) / 2) ≤
      (6 / Real.sqrt (m : ℝ)) * A ^ ((1 : ℝ) / 4) * (1 + B ^ ((1 : ℝ) / 4)) := by
    have hA4_sq : (A ^ ((1 : ℝ) / 4)) ^ 2 = A ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn]; norm_num
    have hrhs_sq : ((6 / Real.sqrt (m : ℝ)) * A ^ ((1 : ℝ) / 4) * (1 + B ^ ((1 : ℝ) / 4))) ^ 2 =
        (36 / (m : ℝ)) * A ^ ((1 : ℝ) / 2) * (1 + B ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hm_pos.le, hA4_sq]; ring
    rw [← Real.sqrt_eq_rpow]; rw [← hrhs_sq] at hlogU2_le
    exact (Real.sqrt_le_sqrt hlogU2_le).trans_eq (Real.sqrt_sq (by positivity))
  have hU_sqrt : (∫ θ, (U θ - 1) ^ 2 ∂Qm) ^ ((1 : ℝ) / 2) =
      V ^ ((1 : ℝ) / 2) / Real.sqrt (m : ℝ) := by
    rw [hvar_U, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
      Real.sqrt_inv, inv_mul_eq_div]
  have hA4_mul : A ^ ((1 : ℝ) / 4) * A ^ ((1 : ℝ) / 4) = A ^ ((1 : ℝ) / 2) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hA_nn]; norm_num
  have hA4_nn : 0 ≤ A ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hA_nn _
  have hB4_nn : 0 ≤ B ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hB_nn _
  have hcomb_V : V ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4) * (1 + B ^ ((1 : ℝ) / 4)) ≤
      3 * (A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 4)) := by
    have ht1 : V ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4) ≤ 2 * A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 4) :=
      (mul_le_mul_of_nonneg_right hV_sqrt_le2 hA4_nn).trans_eq
        (by rw [mul_assoc (2 * A ^ ((1 : ℝ) / 4)), mul_comm (B ^ ((1 : ℝ) / 4)), ← mul_assoc,
          mul_assoc 2, hA4_mul])
    have ht2 : V ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4) * B ^ ((1 : ℝ) / 4) ≤
        A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 4) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV_sqrt_le1 hA4_nn) hB4_nn).trans_eq
        (by rw [hA4_mul])
    linarith
  have hprod1 : (∫ θ, (U θ - 1) ^ 2 ∂Qm) ^ ((1 : ℝ) / 2) *
      (∫ θ, (Real.log (U θ)) ^ 2 ∂Qm) ^ ((1 : ℝ) / 2) ≤
      (V ^ ((1 : ℝ) / 2) / Real.sqrt (m : ℝ)) *
        ((6 / Real.sqrt (m : ℝ)) * A ^ ((1 : ℝ) / 4) * (1 + B ^ ((1 : ℝ) / 4))) :=
    (hU_sqrt ▸ mul_le_mul_of_nonneg_left hlogU_sqrt
      (Real.rpow_nonneg (integral_nonneg (μ := Qm) fun _ ↦ sq_nonneg _) _))
  have hs : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have hprod2 : (V ^ ((1 : ℝ) / 2) / Real.sqrt (m : ℝ)) *
      ((6 / Real.sqrt (m : ℝ)) * A ^ ((1 : ℝ) / 4) * (1 + B ^ ((1 : ℝ) / 4))) ≤
      (18 / (m : ℝ)) * (A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 4)) := by
    calc _ = (6 / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))) *
            (V ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4) * (1 + B ^ ((1 : ℝ) / 4))) := by ring
      _ = (6 / (m : ℝ)) * (V ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4) * (1 + B ^ ((1 : ℝ) / 4))) := by
          rw [hs]
      _ ≤ (6 / (m : ℝ)) * (3 * (A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 4))) := by gcongr
      _ = _ := by ring
  have hfinal := ((hpt_le.trans hcs_abs).trans (hprod1.trans hprod2)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
  exact ⟨hnorm_pos, hint_lhs, hbias_eq ▸ hnn_bias, hbias_eq ▸ hfinal⟩

/-- Density representation of `inducedPredictive (densityKernel ν p) (empiricalMeasure θ)` for
$m \ge 1$. -/
theorem inducedPredictive_densityKernel_empiricalMeasure
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (ν : Measure 𝓧) [SFinite ν] {p : Θ → 𝓧 → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nn : ∀ θ y, 0 ≤ p θ y)
    {m : ℕ} (hm : 0 < m) (θ : Fin m → Θ) :
    inducedPredictive (densityKernel ν p) (empiricalMeasure θ) =
      ν.withDensity (fun y ↦ ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y)) := by
  let _ : IsProbabilityMeasure (empiricalMeasure θ) := isProbabilityMeasure_empiricalMeasure hm θ
  rw [inducedPredictive_densityKernel ν hp_meas (empiricalMeasure θ)]
  congr 1; ext y
  have hy_meas : Measurable (fun θ' : Θ ↦ ENNReal.ofReal (p θ' y)) :=
    ENNReal.measurable_ofReal.comp (hp_meas.comp (measurable_id.prodMk measurable_const))
  rw [empiricalMeasure_def, lintegral_smul_measure, lintegral_finset_sum_measure, smul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp_nn (θ j) y)]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ lintegral_dirac' (θ j) hy_meas

/-- Density representation of `inducedPredictive (densityKernel ν p) Q` via the Bochner integral
$\int p_\theta(y)\,\mathrm{d}Q(\theta)$ when $p_\theta(y) \ge 0$ is $Q$-integrable for every $y$. -/
theorem inducedPredictive_densityKernel_eq_withDensity_integral
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (ν : Measure 𝓧) [SFinite ν] {p : Θ → 𝓧 → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (Q : Measure Θ) [SFinite Q] (hp_int : ∀ y, Integrable (fun θ ↦ p θ y) Q) :
    inducedPredictive (densityKernel ν p) Q =
      ν.withDensity (fun y ↦ ENNReal.ofReal (∫ θ, p θ y ∂Q)) := by
  rw [inducedPredictive_densityKernel ν hp_meas Q]
  congr 1; ext y
  exact (ofReal_integral_eq_lintegral_ofReal (hp_int y)
    (Filter.Eventually.of_forall fun θ ↦ hp_nn θ y)).symm

/-- **Lemma B.1** (`\label{lemma:log-score-beta}`, density form): under
`HasLogScoreMomentCondition`, the expected sample-averaged logarithmic-score finite-particle bias
at $Q^\star$ is integrable and bounded by $(18 C_{\log}) / m$. -/
theorem expected_logScoreBias_density_le
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {C_log : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log) :
    Integrable (fun x : Fin n → 𝓧 ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ θ : Fin m → Θ,
        (-Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i)) +
          Real.log (∫ θ', p θ' (x i) ∂Q_star)) ∂productPrior m Q_star)
      (Measure.pi fun _ : Fin n ↦ ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) ∧
    (∫ x : Fin n → 𝓧,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ θ : Fin m → Θ,
        (-Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i)) +
          Real.log (∫ θ', p θ' (x i) ∂Q_star)) ∂productPrior m Q_star)
      ∂(Measure.pi fun _ : Fin n ↦ ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))) ≤
      (18 * C_log) / (m : ℝ) := by
  let _ : IsProbabilityMeasure Q_star := hcond.isProb
  let P₀ : Measure 𝓧 := ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
  have hP₀_prob : IsProbabilityMeasure P₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hcond.p₀_int_one.1
        (Filter.Eventually.of_forall hcond.p₀_nonneg),
      hcond.p₀_int_one.2, ENNReal.ofReal_one]⟩
  let Pn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ P₀
  let b : 𝓧 → ℝ := fun y ↦ ∫ θ : Fin m → Θ,
    (-Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) +
      Real.log (∫ θ', p θ' y ∂Q_star)) ∂productPrior m Q_star
  let M_fn : 𝓧 → ℝ := fun y ↦
    (∫ θ, (p θ y / ∫ θ', p θ' y ∂Q_star) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 2) *
      (∫ θ, (Real.log (p θ y / ∫ θ', p θ' y ∂Q_star)) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 4) + 1
  have hp_star_meas : StronglyMeasurable (fun y : 𝓧 ↦ ∫ θ', p θ' y ∂Q_star) :=
    hcond.p_meas.stronglyMeasurable.integral_prod_left
  have hb_meas : StronglyMeasurable b := by
    refine StronglyMeasurable.integral_prod_left ?_
    have hsum_m : Measurable (fun z : (Fin m → Θ) × 𝓧 ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, p (z.1 j) z.2) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        hcond.p_meas.comp ((measurable_pi_apply j).comp measurable_fst |>.prodMk
          measurable_snd)).const_mul _
    exact (hsum_m.log.neg.stronglyMeasurable).add
      ((Real.measurable_log.comp hp_star_meas.measurable).comp measurable_snd).stronglyMeasurable
  have hb_int : Integrable b P₀ := by
    refine (hcond.moment_integrable.const_mul (18 / (m : ℝ))).mono' hb_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    obtain ⟨_, _, hnn, hle⟩ := single_logScoreBias_density_le hm hcond y
    rw [Real.norm_of_nonneg hnn]; exact hle
  have hb_le : (∫ y, b y ∂P₀) ≤ (18 * C_log) / (m : ℝ) := by
    have h1 := integral_mono hb_int (hcond.moment_integrable.const_mul _)
      fun y ↦ (single_logScoreBias_density_le hm hcond y).2.2.2
    rw [integral_const_mul] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hcond.moment_bdd (by positivity))).trans_eq (by ring)
  have hmp : ∀ i : Fin n, MeasurePreserving (Function.eval i) Pn P₀ :=
    fun i ↦ measurePreserving_eval (fun _ : Fin n ↦ P₀) i
  have hbi_int : ∀ i : Fin n, Integrable (fun x : Fin n → 𝓧 ↦ b (x i)) Pn :=
    fun i ↦ mp_integrable_comp (hmp i) hb_int
  refine ⟨(integrable_finset_sum_fn Finset.univ fun i _ ↦ hbi_int i).const_mul _, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [integral_const_mul, integral_finset_sum_fn Finset.univ fun i _ ↦ hbi_int i]
  have hbi_eq : ∀ i : Fin n, (∫ x : Fin n → 𝓧, b (x i) ∂Pn) = ∫ y, b y ∂P₀ :=
    fun i ↦ mp_integral_comp (hmp i) hb_int
  simp only [hbi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn_pos.ne']
  exact hb_le

/-- **Lemma B.1** (`\label{lemma:log-score-beta}`, `finiteParticleBias` bridge): for any scoring
rule $S$ that evaluates to $-\log(m^{-1}\sum_{j=1}^m p_{\theta_j}(y))$ on empirical mixtures and
$-\log(\int p_\theta(y)\,\mathrm{d}Q^\star(\theta))$ at $Q^\star$, `finiteParticleBias` is
$P_0^{\otimes n}$-integrable with expectation at most $(18 C_{\log}) / m$. -/
theorem expected_finiteParticleBias_logScore_of_eval_le
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧} [SigmaFinite ν]
    {π₀ Q_star : Measure Θ} {S : Measure 𝓧 → 𝓧 → ℝ} {C_log : ℝ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log)
    (hS_emp : ∀ (θ : Fin m → Θ) (y : 𝓧),
      S (inducedPredictive (densityKernel ν p) (empiricalMeasure θ)) y =
        -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y))
    (hS_star : ∀ y : 𝓧,
      S (inducedPredictive (densityKernel ν p) Q_star) y = -Real.log (∫ θ', p θ' y ∂Q_star)) :
    Integrable (fun x : Fin n → 𝓧 ↦
      finiteParticleBias (densityKernel ν p) S m x Q_star)
      (Measure.pi fun _ : Fin n ↦ ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) ∧
    (∫ x : Fin n → 𝓧,
      finiteParticleBias (densityKernel ν p) S m x Q_star
      ∂(Measure.pi fun _ : Fin n ↦ ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))) ≤
      (18 * C_log) / (m : ℝ) := by
  let _ : IsProbabilityMeasure Q_star := hcond.isProb
  have hrew : ∀ x : Fin n → 𝓧, finiteParticleBias (densityKernel ν p) S m x Q_star =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ θ : Fin m → Θ,
        (-Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i)) +
          Real.log (∫ θ', p θ' (x i) ∂Q_star)) ∂productPrior m Q_star := fun x ↦ by
    rw [finiteParticleBias_def]
    simp_rw [finiteParticleLoss_def, empiricalScore_def, hS_emp, hS_star]
    have hi_int : ∀ i : Fin n, Integrable (fun θ : Fin m → Θ ↦
        -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i))) (productPrior m Q_star) := fun i ↦
      ((single_logScoreBias_density_le hm hcond (x i)).2.1.sub
        (integrable_const (Real.log (∫ θ', p θ' (x i) ∂Q_star)))).congr
        (Filter.Eventually.of_forall fun θ ↦ by dsimp; ring)
    rw [integral_const_mul, integral_finset_sum_fn Finset.univ fun i _ ↦ hi_int i, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd := integral_add (hi_int i) (integrable_const (Real.log (∫ θ', p θ' (x i) ∂Q_star)))
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd; linarith
  obtain ⟨hint, hle⟩ := expected_logScoreBias_density_le hn hm hcond
  exact ⟨hint.congr (Filter.Eventually.of_forall fun x ↦ (hrew x).symm),
    by simpa only [hrew] using hle⟩

end LogScoreBias

section MetricAndCountableLogScore

/-- Metric-ball logarithmic scoring rule
$S_{\log}^{\mathrm{cont}}(\nu, P', y) = -\log \liminf_{k \to \infty}
(P'(B(y, (k+1)^{-1})) / \nu(B(y, (k+1)^{-1})))$, which recovers $-\log f(y)$ pointwise (with zero
Radon–Nikodym null-set ambiguity) whenever $P' = \nu.\mathrm{withDensity}(f)$ for a continuous
nonnegative density $f$. -/
noncomputable def continuousLogScoringRule {𝓧 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧]
    (ν P' : Measure 𝓧) (y : 𝓧) : ℝ :=
  -Real.log (Filter.liminf (fun k : ℕ ↦
    (P' (Metric.ball y ((k : ℝ) + 1)⁻¹) / ν (Metric.ball y ((k : ℝ) + 1)⁻¹)).toReal) atTop)

/-- Unfolding definition of `continuousLogScoringRule`. -/
theorem continuousLogScoringRule_def {𝓧 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧]
    (ν P' : Measure 𝓧) (y : 𝓧) :
    continuousLogScoringRule ν P' y =
      -Real.log (Filter.liminf (fun k : ℕ ↦
        (P' (Metric.ball y ((k : ℝ) + 1)⁻¹) / ν (Metric.ball y ((k : ℝ) + 1)⁻¹)).toReal)
        atTop) := by unfold continuousLogScoringRule; rfl

/-- On any metric space equipped with an open-positive locally finite Borel-compatible reference
measure $\nu$, `continuousLogScoringRule ν` evaluates $\nu.\mathrm{withDensity}(f)$ at $y$ to
$-\log f(y)$ for every continuous nonnegative density $f$. -/
theorem continuousLogScoringRule_withDensity_eq {𝓧 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧]
    [OpensMeasurableSpace 𝓧] (ν : Measure 𝓧) [Measure.IsOpenPosMeasure ν]
    [IsLocallyFiniteMeasure ν] {f : 𝓧 → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (y : 𝓧) :
    continuousLogScoringRule ν (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) y =
      -Real.log (f y) := by
  let P' : Measure 𝓧 := ν.withDensity fun x ↦ ENNReal.ofReal (f x)
  let u : ℕ → ℝ := fun k ↦
    (P' (Metric.ball y ((k : ℝ) + 1)⁻¹) / ν (Metric.ball y ((k : ℝ) + 1)⁻¹)).toReal
  suffices hlim : Tendsto u atTop (𝓝 (f y)) by rw [continuousLogScoringRule_def, hlim.liminf_eq]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨s₀, hys₀, _, hs₀_fin⟩ := ν.exists_isOpen_measure_lt_top y
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp ‹_› y hys₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hr₀_pos hδ_pos)
  refine ⟨N, fun k hk ↦ ?_⟩
  let r : ℝ := ((k : ℝ) + 1)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  have hr_lt_η : r < min r₀ δ := by
    have hle : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    exact (one_div _).symm.trans_le (one_div_le_one_div_of_le (by positivity) hle) |>.trans_lt hN
  let B : Set 𝓧 := Metric.ball y r
  have hB_pos : 0 < ν B := Metric.measure_ball_pos ν y hr_pos
  have hB_lt_top : ν B < ∞ :=
    (measure_mono ((Metric.ball_subset_ball (hr_lt_η.le.trans (min_le_left _ _))).trans
      hr₀_sub)).trans_lt hs₀_fin
  have hpt : ∀ x ∈ B, |f x - f y| < ε / 2 := fun x hx ↦ by
    simpa [Real.dist_eq] using
      hδ ((Metric.mem_ball.mp hx).trans (hr_lt_η.trans_le (min_le_right _ _)))
  have hP'_B : P' B = ∫⁻ x in B, ENNReal.ofReal (f x) ∂ν :=
    withDensity_apply _ Metric.isOpen_ball.measurableSet
  have hlow_e : ENNReal.ofReal (f y - ε / 2) * ν B ≤ P' B := by
    rw [hP'_B, ← setLIntegral_const]
    exact setLIntegral_mono (ENNReal.measurable_ofReal.comp hf_cont.measurable) fun x hx ↦
      ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp (hpt x hx)).1])
  have hupp_e : P' B ≤ ENNReal.ofReal (f y + ε / 2) * ν B := by
    rw [hP'_B, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx ↦
      ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp (hpt x hx)).2])
  have hdiv_upp : P' B / ν B ≤ ENNReal.ofReal (f y + ε / 2) :=
    (ENNReal.div_le_iff_le_mul (Or.inl hB_pos.ne') (Or.inl hB_lt_top.ne)).mpr hupp_e
  have hdiv_fin : P' B / ν B ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiv_upp
  have htoReal_upp : u k ≤ f y + ε / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv_upp
    rwa [ENNReal.toReal_ofReal (by linarith [hf_nn y])] at h1
  have htoReal_low : f y - ε / 2 ≤ u k := by
    rcases le_or_gt 0 (f y - ε / 2) with hnn | hneg
    · have h1 := ENNReal.toReal_mono hdiv_fin
        ((ENNReal.le_div_iff_mul_le (Or.inl hB_pos.ne') (Or.inl hB_lt_top.ne)).mpr hlow_e)
      rwa [ENNReal.toReal_ofReal hnn] at h1
    · exact hneg.le.trans ENNReal.toReal_nonneg
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Evaluation of `continuousLogScoringRule ν` on an $m$-particle empirical mixture of continuous
model densities. -/
theorem continuousLogScoringRule_inducedPredictive_empiricalMeasure
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MetricSpace 𝓧] [MeasurableSpace 𝓧]
    [OpensMeasurableSpace 𝓧] (ν : Measure 𝓧) [SigmaFinite ν] [Measure.IsOpenPosMeasure ν]
    [IsLocallyFiniteMeasure ν] {p : Θ → 𝓧 → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_cont : ∀ θ, Continuous (p θ)) (hp_nn : ∀ θ y, 0 ≤ p θ y)
    {m : ℕ} (hm : 0 < m) (θ : Fin m → Θ) (y : 𝓧) :
    continuousLogScoringRule ν (inducedPredictive (densityKernel ν p) (empiricalMeasure θ)) y =
      -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) y) := by
  rw [inducedPredictive_densityKernel_empiricalMeasure ν hp_meas hp_nn hm θ]
  exact continuousLogScoringRule_withDensity_eq ν (by fun_prop)
    (fun z ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hp_nn (θ j) z)) y

/-- Evaluation of `continuousLogScoringRule ν` on `inducedPredictive (densityKernel ν p) Q` when
the marginal density $y \mapsto \int p_\theta(y)\,\mathrm{d}Q(\theta)$ is continuous. -/
theorem continuousLogScoringRule_inducedPredictive_eq
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MetricSpace 𝓧] [MeasurableSpace 𝓧]
    [OpensMeasurableSpace 𝓧] (ν : Measure 𝓧) [SigmaFinite ν] [Measure.IsOpenPosMeasure ν]
    [IsLocallyFiniteMeasure ν] {p : Θ → 𝓧 → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_nn : ∀ θ y, 0 ≤ p θ y) (Q : Measure Θ) [SFinite Q]
    (hp_int : ∀ y, Integrable (fun θ ↦ p θ y) Q)
    (hpQ_cont : Continuous (fun y ↦ ∫ θ, p θ y ∂Q)) (y : 𝓧) :
    continuousLogScoringRule ν (inducedPredictive (densityKernel ν p) Q) y =
      -Real.log (∫ θ, p θ y ∂Q) := by
  rw [inducedPredictive_densityKernel_eq_withDensity_integral ν hp_meas hp_nn Q hp_int]
  exact continuousLogScoringRule_withDensity_eq ν hpQ_cont
    (fun z ↦ integral_nonneg fun θ ↦ hp_nn θ z) y

/-- **Lemma B.1** (`\label{lemma:log-score-beta}`, metric Borel specialization): exact
$(18 C_{\log}) / m$ bound for `finiteParticleBias (densityKernel ν p) (continuousLogScoringRule ν)`.
-/
theorem expected_finiteParticleBias_continuousLogScoringRule_le
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MetricSpace 𝓧] [MeasurableSpace 𝓧]
    [OpensMeasurableSpace 𝓧] {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧}
    [SigmaFinite ν] [Measure.IsOpenPosMeasure ν] [IsLocallyFiniteMeasure ν]
    {π₀ Q_star : Measure Θ} {C_log : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log)
    (hp_cont : ∀ θ, Continuous (p θ))
    (hp_star_cont : Continuous (fun y ↦ ∫ θ', p θ' y ∂Q_star)) :
    Integrable (fun x : Fin n → 𝓧 ↦
      finiteParticleBias (densityKernel ν p) (continuousLogScoringRule ν) m x Q_star)
      (Measure.pi fun _ : Fin n ↦ ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) ∧
    (∫ x : Fin n → 𝓧,
      finiteParticleBias (densityKernel ν p) (continuousLogScoringRule ν) m x Q_star
      ∂(Measure.pi fun _ : Fin n ↦ ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))) ≤
      (18 * C_log) / (m : ℝ) := by
  let _ : IsProbabilityMeasure Q_star := hcond.isProb
  exact expected_finiteParticleBias_logScore_of_eval_le hn hm hcond
    (fun θ y ↦ continuousLogScoringRule_inducedPredictive_empiricalMeasure ν hcond.p_meas hp_cont
      (fun θ' z ↦ (hcond.p_pos θ' z).le) hm θ y)
    (fun y ↦ continuousLogScoringRule_inducedPredictive_eq ν hcond.p_meas
      (fun θ' z ↦ (hcond.p_pos θ' z).le) Q_star hcond.p_int_star hp_star_cont y)

/-- At any atom $y$ with $0 < \nu\{y\} < \infty$, `logScoringRule ν` (`Defs.lean`) evaluates
$\nu.\mathrm{withDensity}(f)$ exactly to $-\log f(y)$. -/
theorem logScoringRule_withDensity_eq_of_singleton_ne_zero
    {𝓧 : Type*} [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    (ν : Measure 𝓧) [SigmaFinite ν] {f : 𝓧 → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    {y : 𝓧} (hy₀ : ν {y} ≠ 0) :
    logScoringRule ν (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) y = -Real.log (f y) := by
  have hy_top : ν {y} ≠ ∞ := (measure_singleton_lt_top (μ := ν) (a := y)).ne
  let P' : Measure 𝓧 := ν.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hP'_y : P' {y} = ENNReal.ofReal (f y) * ν {y} := by
    rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
  rw [logScoringRule_def, Measure.rnDeriv_eq_measure_singleton_div hy₀ hy_top, hP'_y,
    ENNReal.mul_div_cancel_right hy₀ hy_top, ENNReal.toReal_ofReal (hf_nn y)]

/-- **Lemma B.1** (`\label{lemma:log-score-beta}`, countable-domain specialization): exact
$(18 C_{\log}) / m$ bound for `finiteParticleBias (densityKernel ν p) (logScoringRule ν)` on any
countable measurable space with positive $\sigma$-finite reference weights. -/
theorem expected_finiteParticleBias_logScoringRule_of_countable_le
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧] [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] {p : Θ → 𝓧 → ℝ} {p₀ : 𝓧 → ℝ} {ν : Measure 𝓧}
    [SigmaFinite ν] {π₀ Q_star : Measure Θ} {C_log : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcond : HasLogScoreMomentCondition p p₀ ν π₀ Q_star C_log)
    (hν_pos : ∀ y : 𝓧, ν {y} ≠ 0) :
    Integrable (fun x : Fin n → 𝓧 ↦
      finiteParticleBias (densityKernel ν p) (logScoringRule ν) m x Q_star)
      (Measure.pi fun _ : Fin n ↦ ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) ∧
    (∫ x : Fin n → 𝓧,
      finiteParticleBias (densityKernel ν p) (logScoringRule ν) m x Q_star
      ∂(Measure.pi fun _ : Fin n ↦ ν.withDensity fun y ↦ ENNReal.ofReal (p₀ y))) ≤
      (18 * C_log) / (m : ℝ) := by
  let _ : IsProbabilityMeasure Q_star := hcond.isProb
  refine expected_finiteParticleBias_logScore_of_eval_le hn hm hcond (fun θ y ↦ ?_) (fun y ↦ ?_)
  · rw [inducedPredictive_densityKernel_empiricalMeasure ν hcond.p_meas
      (fun θ' z ↦ (hcond.p_pos θ' z).le) hm θ]
    exact logScoringRule_withDensity_eq_of_singleton_ne_zero ν
      (fun z ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ (hcond.p_pos (θ j) z).le))
      (hν_pos y)
  · rw [inducedPredictive_densityKernel_eq_withDensity_integral ν hcond.p_meas
      (fun θ' z ↦ (hcond.p_pos θ' z).le) Q_star hcond.p_int_star]
    exact logScoringRule_withDensity_eq_of_singleton_ne_zero ν
      (fun z ↦ integral_nonneg fun θ' ↦ (hcond.p_pos θ' z).le) (hν_pos y)

end MetricAndCountableLogScore

section ContinuousDomainWitness

/-- Non-vacuous continuous-domain witness for `HasLogScoreMomentCondition` on
$\Theta = \mathbb{R}$, $\mathcal{X} = \mathbb{R}$ with Lebesgue reference measure
$\nu = \mathrm{volume}$, Gaussian prior and optimal predictive mixing measure
$\Pi = Q^\star = \mathcal{N}(0, 1)$, and non-constant positive smooth model family
$p_\theta(y) = (1 + \frac{1}{2}\sin\theta\sin y)\phi(y)$. -/
theorem exists_logScoreMomentCondition_witness :
    ∃ (p : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (π₀ Q_star : Measure ℝ),
      IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure Q_star ∧
      (∀ θ, Continuous (p θ)) ∧ Continuous (fun y ↦ ∫ θ', p θ' y ∂Q_star) ∧
      p 0 (Real.pi / 2) ≠ p (Real.pi / 2) (Real.pi / 2) ∧
      HasLogScoreMomentCondition p p₀ (volume : Measure ℝ) π₀ Q_star 20 := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  let p : ℝ → ℝ → ℝ := fun θ y ↦ (1 + (1 / 2 : ℝ) * Real.sin θ * Real.sin y) * φ y
  let G : Measure ℝ := gaussianReal 0 1
  have h1_ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hφ_pos : ∀ y, 0 < φ y := fun y ↦ gaussianPDFReal_pos 0 1 y h1_ne
  have hφ_int : Integrable φ volume := integrable_gaussianPDFReal 0 1
  have hφ_one : ∫ y, φ y ∂volume = 1 := integral_gaussianPDFReal_eq_one 0 h1_ne
  have hsin_φ_int : Integrable (fun y ↦ Real.sin y * φ y) volume :=
    hφ_int.mono'
      ((Real.continuous_sin.measurable.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hφ_pos y)]
        exact mul_le_of_le_one_left (hφ_pos y).le (Real.abs_sin_le_one y))
  have hsin_φ_zero : (∫ y, Real.sin y * φ y ∂volume) = 0 := by
    have hneg := integral_neg_eq_self (fun y ↦ Real.sin y * φ y) (volume : Measure ℝ)
    have hodd : (fun y ↦ Real.sin (-y) * φ (-y)) = fun y ↦ -(Real.sin y * φ y) := by
      ext y; simp [φ, gaussianPDFReal_def, Real.sin_neg]
    rw [hodd, integral_neg] at hneg; linarith
  have hsin_G_int : Integrable Real.sin G :=
    (integrable_const (1 : ℝ)).mono' Real.continuous_sin.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one θ)
  have hsin_G_zero : (∫ θ, Real.sin θ ∂G) = 0 := by
    rw [integral_gaussianReal_eq_integral_smul h1_ne]
    simpa [φ, smul_eq_mul, mul_comm] using hsin_φ_zero
  have hsin_prod_le : ∀ a b : ℝ, |Real.sin a * Real.sin b| ≤ 1 := fun a b ↦ by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one a) (abs_nonneg _)).trans
      (by simpa using Real.abs_sin_le_one b)
  have hp_pos : ∀ θ y, 0 < p θ y := fun θ y ↦
    mul_pos (by linarith [(abs_le.mp (hsin_prod_le θ y)).1]) (hφ_pos y)
  have hp_int_one : ∀ θ, Integrable (p θ) volume ∧ ∫ y, p θ y ∂volume = 1 := fun θ ↦ by
    rw [show p θ = fun y ↦ φ y + ((1 / 2 : ℝ) * Real.sin θ) * (Real.sin y * φ y) from
      funext fun y ↦ by dsimp [p]; ring]
    refine ⟨hφ_int.add (hsin_φ_int.const_mul _), ?_⟩
    rw [integral_add hφ_int (hsin_φ_int.const_mul _), integral_const_mul, hφ_one, hsin_φ_zero]; ring
  have hp_int_star : ∀ y, Integrable (fun θ ↦ p θ y) G := fun y ↦ by
    rw [show (fun θ ↦ p θ y) = fun θ ↦ φ y + ((1 / 2 : ℝ) * Real.sin y * φ y) * Real.sin θ from
      funext fun θ ↦ by dsimp [p]; ring]
    exact (integrable_const _).add (hsin_G_int.const_mul _)
  have hp_star_eq : ∀ y, (∫ θ', p θ' y ∂G) = φ y := fun y ↦ by
    rw [show (fun θ ↦ p θ y) = fun θ ↦ φ y + ((1 / 2 : ℝ) * Real.sin y * φ y) * Real.sin θ from
      funext fun θ ↦ by dsimp [p]; ring,
      integral_add (integrable_const _) (hsin_G_int.const_mul _), integral_const,
      integral_const_mul, hsin_G_zero]
    simp
  have hp_meas : Measurable (Function.uncurry p) := by
    rw [show Function.uncurry p = fun z : ℝ × ℝ ↦
      (1 + (1 / 2 : ℝ) * Real.sin z.1 * Real.sin z.2) * gaussianPDFReal 0 1 z.2 from rfl]
    fun_prop
  have hp_cont : ∀ θ, Continuous (p θ) := fun θ ↦ by
    dsimp [p, φ]; rw [gaussianPDFReal_def]; fun_prop
  have hp_star_cont : Continuous (fun y ↦ ∫ θ', p θ' y ∂G) := by
    simp_rw [hp_star_eq]; dsimp [φ]; rw [gaussianPDFReal_def]; fun_prop
  have hp_ne : p 0 (Real.pi / 2) ≠ p (Real.pi / 2) (Real.pi / 2) := by
    dsimp [p]; rw [Real.sin_zero, Real.sin_pi_div_two]
    have hφpos := hφ_pos (Real.pi / 2); intro h; linarith
  have hW_eq : ∀ θ y, p θ y / (∫ θ', p θ' y ∂G) = 1 + (1 / 2 : ℝ) * Real.sin θ * Real.sin y :=
    fun θ y ↦ by rw [hp_star_eq y]; exact mul_div_cancel_right₀ _ (hφ_pos y).ne'
  have hW_bounds : ∀ θ y, (1 / 2 : ℝ) ≤ p θ y / (∫ θ', p θ' y ∂G) ∧
      p θ y / (∫ θ', p θ' y ∂G) ≤ (3 / 2 : ℝ) := fun θ y ↦ by
    rw [hW_eq]; exact ⟨by linarith [(abs_le.mp (hsin_prod_le θ y)).1],
      by linarith [(abs_le.mp (hsin_prod_le θ y)).2]⟩
  have hW4_le : ∀ θ y, (p θ y / ∫ θ', p θ' y ∂G) ^ 4 ≤ (81 / 16 : ℝ) := fun θ y ↦
    (pow_le_pow_left₀ (by linarith [(hW_bounds θ y).1]) (hW_bounds θ y).2 4).trans_eq (by norm_num)
  have hlogW4_le : ∀ θ y, (Real.log (p θ y / ∫ θ', p θ' y ∂G)) ^ 4 ≤ 1 := fun θ y ↦ by
    have hb := hW_bounds θ y
    have habs : |Real.log (p θ y / ∫ θ', p θ' y ∂G)| ≤ 1 :=
      (abs_log_le_two_mul_abs_sub_one hb.1).trans (by
        have hsub : |p θ y / ∫ θ', p θ' y ∂G - 1| ≤ (1 / 2 : ℝ) :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        linarith)
    have h4 : (Real.log (p θ y / ∫ θ', p θ' y ∂G)) ^ 4 =
        |Real.log (p θ y / ∫ θ', p θ' y ∂G)| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    exact h4 ▸ (pow_le_pow_left₀ (abs_nonneg _) habs 4).trans_eq (one_pow 4)
  have hw4_int : ∀ y, Integrable (fun θ ↦ (p θ y / ∫ θ', p θ' y ∂G) ^ 4) G := fun y ↦ by
    have hm : Measurable (fun θ ↦ (p θ y / ∫ θ', p θ' y ∂G) ^ 4) := by simp_rw [hW_eq]; fun_prop
    exact (integrable_const (81 / 16 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hW4_le θ y)
  have hlogw4_int : ∀ y, Integrable (fun θ ↦ (Real.log (p θ y / ∫ θ', p θ' y ∂G)) ^ 4) G :=
    fun y ↦ by
      have hm : Measurable (fun θ ↦ (Real.log (p θ y / ∫ θ', p θ' y ∂G)) ^ 4) := by
        simp_rw [hW_eq]; fun_prop
      exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hlogW4_le θ y)
  have hP0_eq_G : (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) = G := by
    dsimp [G, φ]; rw [gaussianReal_of_var_ne_zero 0 h1_ne, gaussianPDF_def]
  have hpred_G : inducedPredictive (densityKernel volume p) G = G := by
    rw [inducedPredictive_densityKernel_eq_withDensity_integral volume hp_meas
      (fun θ y ↦ (hp_pos θ y).le) G hp_int_star]
    simp_rw [hp_star_eq]; exact hP0_eq_G
  let M_fn : ℝ → ℝ := fun x ↦
    (∫ θ, (p θ x / ∫ θ', p θ' x ∂G) ^ 4 ∂G) ^ ((1 : ℝ) / 2) *
      (∫ θ, (Real.log (p θ x / ∫ θ', p θ' x ∂G)) ^ 4 ∂G) ^ ((1 : ℝ) / 4) + 1
  have hM_meas : StronglyMeasurable M_fn := by
    have hm1 : StronglyMeasurable (fun x : ℝ ↦ ∫ θ, (p θ x / ∫ θ', p θ' x ∂G) ^ 4 ∂G) :=
      StronglyMeasurable.integral_prod_left (by
        rw [show Function.uncurry (fun θ x ↦ (p θ x / ∫ θ', p θ' x ∂G) ^ 4) =
          fun z : ℝ × ℝ ↦ (1 + (1 / 2 : ℝ) * Real.sin z.1 * Real.sin z.2) ^ 4 from
          funext fun ⟨_, _⟩ ↦ by simp [hW_eq]]; fun_prop)
    have hm2 : StronglyMeasurable
        (fun x : ℝ ↦ ∫ θ, (Real.log (p θ x / ∫ θ', p θ' x ∂G)) ^ 4 ∂G) :=
      StronglyMeasurable.integral_prod_left (by
        rw [show Function.uncurry (fun θ x ↦ (Real.log (p θ x / ∫ θ', p θ' x ∂G)) ^ 4) =
          fun z : ℝ × ℝ ↦ (Real.log (1 + (1 / 2 : ℝ) * Real.sin z.1 * Real.sin z.2)) ^ 4 from
          funext fun ⟨_, _⟩ ↦ by simp [hW_eq]]; fun_prop)
    exact ((hm1.measurable.pow_const ((1 : ℝ) / 2)).mul
      (hm2.measurable.pow_const ((1 : ℝ) / 4))).add_const 1 |>.stronglyMeasurable
  have hM_le : ∀ x : ℝ, 0 ≤ M_fn x ∧ M_fn x ≤ 20 := fun x ↦ by
    have hA_nn : 0 ≤ ∫ θ, (p θ x / ∫ θ', p θ' x ∂G) ^ 4 ∂G := integral_nonneg fun _ ↦ by positivity
    have hB_nn : 0 ≤ ∫ θ, (Real.log (p θ x / ∫ θ', p θ' x ∂G)) ^ 4 ∂G :=
      integral_nonneg fun _ ↦ by positivity
    have hA_le : (∫ θ, (p θ x / ∫ θ', p θ' x ∂G) ^ 4 ∂G) ≤ 9 := by
      have h1 := integral_mono (hw4_int x) (integrable_const (81 / 16 : ℝ)) (fun θ ↦ hW4_le θ x)
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1; linarith
    have hB_le : (∫ θ, (Real.log (p θ x / ∫ θ', p θ' x ∂G)) ^ 4 ∂G) ≤ 1 := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono (hlogw4_int x) (integrable_const (1 : ℝ)) (fun θ ↦ hlogW4_le θ x)
    have hA_rpow : (∫ θ, (p θ x / ∫ θ', p θ' x ∂G) ^ 4 ∂G) ^ ((1 : ℝ) / 2) ≤ 3 :=
      (Real.rpow_le_rpow hA_nn hA_le (by norm_num)).trans_eq
        (by rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hB_rpow : (∫ θ, (Real.log (p θ x / ∫ θ', p θ' x ∂G)) ^ 4 ∂G) ^ ((1 : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one hB_nn hB_le (by norm_num)
    refine ⟨add_nonneg (by positivity) zero_le_one, ?_⟩
    dsimp [M_fn]; linarith [mul_le_mul hA_rpow hB_rpow (by positivity) (by norm_num)]
  have hM_int : Integrable M_fn (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) := by
    rw [hP0_eq_G]
    exact (integrable_const (20 : ℝ)).mono' hM_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hM_le x).1]; exact (hM_le x).2)
  have hM_bdd : (∫ x, M_fn x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (φ x))) ≤ 20 := by
    have hM_int_G : Integrable M_fn G := by rwa [← hP0_eq_G]
    rw [hP0_eq_G]; simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono hM_int_G (integrable_const (20 : ℝ)) fun x ↦ (hM_le x).2
  exact ⟨p, φ, G, G, inferInstance, inferInstance, hp_cont, hp_star_cont, hp_ne,
    ⟨inferInstance, hp_pos, hp_int_one, gaussianPDFReal_nonneg 0 1, ⟨hφ_int, hφ_one⟩, hp_meas,
      measurable_gaussianPDFReal 0 1,
      fun Q _ ↦ by rw [hP0_eq_G, hpred_G, klDiv_self]; exact bot_le,
      by simp, hp_int_star, hw4_int, hlogw4_int, hM_int, hM_bdd⟩⟩

end ContinuousDomainWitness

end Papers.arxiv_2610_01818
