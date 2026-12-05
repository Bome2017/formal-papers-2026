module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Liu, "Fundamental questions on
   robustness and accuracy for classical and quantum learning algorithms", arXiv:2602.15079
   (v1), https://arxiv.org/abs/2602.15079. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_15079.Definitions
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Basic

/-!
# Deterministic Classical Accuracy-Robustness Trade-Off Examples

Complete formalization under standard Lean axioms of the deterministic classical accuracy-versus-
robustness trade-off constructions in `arXiv:2602.15079v1` (`main.tex` Section 3.1.1, lines
389--409, and Appendix C, lines 1132--1175).

## Source correspondence

1. **Trade-off predicate and sign rule** (`main.tex` L389--398): `HasAccuracyRobustnessTradeoff`,
   `signLabel`, `signReal`, `gaussianReal_real_singleton_zero`, `ae_signLabel_neg_gaussianReal`.
2. **Classical coordinate vs averaged-Gaussian model** (`main.tex` Example 1, L392--401,
   L1133--1157): `classicalAvgScore`, `classicalFirstScore`, `negTailPert`,
   `gaussianReal_real_Ioi_zero`, `hasLaw_avg_pi_gaussianReal`, `classicalGaussianMeasure`,
   `classicalGaussian_accuracy_first`, `classicalGaussian_pcRobustness_first`,
   `classicalGaussian_ciRobustAccuracy_first`, `classicalGaussian_accuracy_avg`,
   `classicalGaussian_pcRobustness_avg`, `classicalGaussian_ciRobustAccuracy_avg`,
   `classicalGaussian_hasAccuracyRobustnessTradeoff`, `exists_dim_classicalGaussian_tradeoff`,
   `counterexample_example1_literal_erf`.
3. **Feature-swap trade-off theorem** (`main.tex` Example 2, L403--409, L1158--1175):
   `cleanSwapState`, `pertSwapState`, `featureSwapMeasure`, `featureCondProb`,
   `featureSwap_accuracy_invariant`, `featureSwap_ciRobustAccuracy_invariant`,
   `featureSwap_accuracy_joint`, `featureSwap_ciRobustAccuracy_joint`,
   `featureSwap_algebraic_tradeoff`, `featureSwap_tradeoff_of_gt`,
   `featureSwap_tradeoff_of_injective`, `featureSwap_tradeoff_of_bool`,
   `counterexample_example2_without_condProb`.

## Formalization Notes

1. **Trade-off direction typo (`main.tex` L390)**: L390 writes $A_1 < A_2$ simultaneously with
   $\tilde{A}_1 < \tilde{A}_2$, whereas L400, L409, L422, L434, L1157, L1175, and L1212--1216 all
   define the trade-off as $A_1 < A_2$ paired with $\tilde{A}_2 < \tilde{A}_1$.
2. **Gaussian tail `Erf` formula (`main.tex` L1154, L1177)**: L1145 defines $A_1$ as the
   positive-half mass of $\mathcal{N}(\eta, 1/d)$, which equals
   $(1 + \mathrm{erf}(\eta \sqrt{d} / \sqrt{2}))/2$; the literal $1 - \mathrm{Erf}(\eta \sqrt{d})$
   is $< 1/2$ at $\eta = d = 1$ and tends to $0$ (`counterexample_example1_literal_erf`).
3. **Conditional-probability invariance across class-conditional $x_1$ laws (`main.tex` Example 2,
   L403--409, L1161--1164)**: Appendix C treats $p_{++}, p_{-+}, p_{+-}, p_{--}$ as shared
   conditional probabilities given $g(x_1) = \pm 1$; if the conditional law of $x_1$ given
   $g(x_1)$ differs between $c = +1$ and $c = -1$, $f(x_1, y)$ can read $c$ directly from $x_1$
   and achieve $A_1 = \tilde{A}_1 = 1 > p > 1/2$ (`counterexample_example2_without_condProb`;
   automatic when $g$ is injective as in $X_1 = \mathrm{Bool}$,
   `featureSwap_tradeoff_of_injective`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2602_15079

/-! ### 1. Trade-Off Predicate and Binary Sign Classifier -/

section TradeoffAndSign

variable {Ω C : Type*} [MeasurableSpace Ω]

/-- Accuracy-versus-robustness trade-off between `(h₁, h₁Pert)` and `(h₂, h₂Pert)` on `P`:
$A_1 < A_2$ and $\tilde{A}_2 < \tilde{A}_1$. -/
def HasAccuracyRobustnessTradeoff (P : Measure Ω) (h₁ h₁Pert h₂ h₂Pert c : Ω → C) : Prop :=
  accuracy P h₁ c < accuracy P h₂ c ∧ ciRobustAccuracy P h₂Pert c < ciRobustAccuracy P h₁Pert c

@[simp, grind =]
lemma hasAccuracyRobustnessTradeoff_iff {P : Measure Ω} {h₁ h₁Pert h₂ h₂Pert c : Ω → C} :
    HasAccuracyRobustnessTradeoff P h₁ h₁Pert h₂ h₂Pert c ↔
      accuracy P h₁ c < accuracy P h₂ c ∧
        ciRobustAccuracy P h₂Pert c < ciRobustAccuracy P h₁Pert c := by rfl

/-- Binary sign decision mapping positive real scores to `true` and nonpositive to `false`. -/
noncomputable def signLabel (u : ℝ) : Bool := decide (0 < u)

lemma signLabel_def (u : ℝ) : signLabel u = decide (0 < u) := by rfl
@[simp, grind =] lemma signLabel_eq_true_iff {u : ℝ} : signLabel u = true ↔ 0 < u :=
  decide_eq_true_iff
@[simp, grind =] lemma signLabel_eq_false_iff {u : ℝ} : signLabel u = false ↔ u ≤ 0 := by
  simp [signLabel_def]

lemma measurable_signLabel : Measurable signLabel := by
  classical
  intro s _
  have hpre : signLabel ⁻¹' s = (if true ∈ s then Set.Ioi (0 : ℝ) else ∅) ∪
      (if false ∈ s then Set.Iic (0 : ℝ) else ∅) := by
    ext u; rcases h : signLabel u with _ | _
    · have hu := signLabel_eq_false_iff.mp h
      by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
        simp [Set.mem_preimage, h, hu, not_lt.mpr hu, hf, ht]
    · have hu := signLabel_eq_true_iff.mp h
      by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
        simp [Set.mem_preimage, h, hu, not_le.mpr hu, hf, ht]
  rw [hpre]
  exact MeasurableSet.union (by split_ifs <;> simp [measurableSet_Ioi])
    (by split_ifs <;> simp [measurableSet_Iic])

/-- Real $\pm 1$ encoding of a binary `Bool` class (`true ↦ 1`, `false ↦ -1`). -/
def signReal (b : Bool) : ℝ := if b then 1 else -1

lemma signReal_def (b : Bool) : signReal b = if b then 1 else -1 := by rfl
@[simp, grind =] lemma signReal_true : signReal true = 1 := by rfl
@[simp, grind =] lemma signReal_false : signReal false = -1 := by rfl
@[simp] lemma signLabel_signReal (b : Bool) : signLabel (signReal b) = b := by
  cases b <;> simp [signLabel_def, signReal_def]
@[simp] lemma signReal_not (b : Bool) : signReal (!b) = -signReal b := by
  cases b <;> simp [signReal_def]

lemma signLabel_neg_of_ne_zero {u : ℝ} (hu : u ≠ 0) : signLabel (-u) = !signLabel u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · simp [signLabel_def, neg_pos.mpr hlt, not_lt.mpr hlt.le]
  · exact absurd rfl hu
  · simp [signLabel_def, hgt, not_lt.mpr (by linarith : -u ≤ 0)]

/-- Every nondegenerate real Gaussian measure assigns zero mass to `{0}`. -/
theorem gaussianReal_real_singleton_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).real ({0} : Set ℝ) = 0 := by
  have _ := nullSingletonClass_gaussianReal (μ := μ) hv; simp [measureReal_def]

/-- Almost everywhere under a nondegenerate Gaussian law, negating the score flips `signLabel`. -/
theorem ae_signLabel_neg_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ u ∂gaussianReal μ v, signLabel (-u) = !signLabel u := by
  have _ := nullSingletonClass_gaussianReal (μ := μ) hv
  rw [ae_iff]; refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton (0 : ℝ))
  by_contra hne; exact hu (signLabel_neg_of_ne_zero hne)

end TradeoffAndSign

/-! ### 2. Classical Coordinate vs Averaged-Gaussian Trade-Off -/

section ClassicalGaussianExample

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → Measure α) (t : Set α) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Empirical average score $H_1(x) = \frac{1}{d} \sum_{i=1}^d x_{i+1}$ over the $d$ tail
entries. -/
noncomputable def classicalAvgScore (d : ℕ) (x : ℝ × (Fin d → ℝ)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, x.2 i
@[simp, grind =] lemma classicalAvgScore_apply (d : ℕ) (x : ℝ × (Fin d → ℝ)) :
    classicalAvgScore d x = (d : ℝ)⁻¹ * ∑ i : Fin d, x.2 i := by rfl

/-- First-coordinate score $H_2(x) = x_1$. -/
def classicalFirstScore {d : ℕ} (x : ℝ × (Fin d → ℝ)) : ℝ := x.1
@[simp, grind =] lemma classicalFirstScore_apply {d : ℕ} (x : ℝ × (Fin d → ℝ)) :
    classicalFirstScore x = x.1 := by rfl

/-- Sign-flipping perturbation $(x_1, x_{\mathrm{tail}}) \mapsto (x_1, -x_{\mathrm{tail}})$. -/
def negTailPert {d : ℕ} (x : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) := (x.1, -x.2)
@[simp, grind =] lemma negTailPert_apply {d : ℕ} (x : ℝ × (Fin d → ℝ)) :
    negTailPert x = (x.1, -x.2) := by rfl

lemma classicalFirstScore_negTailPert {d : ℕ} (x : ℝ × (Fin d → ℝ)) :
    classicalFirstScore (negTailPert x) = classicalFirstScore x := by rfl
lemma classicalAvgScore_negTailPert (d : ℕ) (x : ℝ × (Fin d → ℝ)) :
    classicalAvgScore d (negTailPert x) = -classicalAvgScore d x := by
  simp [classicalAvgScore_apply, negTailPert_apply, Finset.sum_neg_distrib]

private lemma gaussianPDFReal_half_eq (t : ℝ) :
    gaussianPDFReal 0 (1 / 2 : ℝ≥0) t = (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) := by
  rw [gaussianPDFReal_def]; push_cast
  rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]; congr 2; ring

private lemma gaussianReal_half_real_Iio_nonneg {z : ℝ} (hz : 0 ≤ z) :
    (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Iio z) = (1 + TauCeti.Real.erf z) / 2 := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have _ := nullSingletonClass_gaussianReal (μ := 0) hv
  have hpos_zero : (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Ioi 0) = 1 / 2 := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv (Set.Ioi 0)]
    have hint : ∫ t in Set.Ioi (0 : ℝ), gaussianPDFReal 0 (1 / 2 : ℝ≥0) t = 1 / 2 := by
      simp_rw [gaussianPDFReal_half_eq, integral_const_mul]
      have hg := integral_gaussian_Ioi 1; simp only [neg_one_mul, div_one] at hg
      rw [hg]; field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    rw [hint, ENNReal.toReal_ofReal (by positivity)]
  have hneg_zero : (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Iio 0) = 1 / 2 := by
    have hmap := gaussianReal_map_neg (μ := 0) (v := (1 / 2 : ℝ≥0)); simp only [neg_zero] at hmap
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext x; simp
    have hm : gaussianReal 0 (1 / 2 : ℝ≥0) (Set.Iio 0) =
        gaussianReal 0 (1 / 2 : ℝ≥0) (Set.Ioi 0) := by
      rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi, hmap]
    simp only [measureReal_def, hm]; exact hpos_zero
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ico 0 z) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₂.1 hx₁
  rw [(Set.Iio_union_Ico_eq_Iio hz).symm, measureReal_union hdisj measurableSet_Ico, hneg_zero]
  have hIco : (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Ico 0 z) = TauCeti.Real.erf z / 2 := by
    rw [measureReal_def, Ico_ae_eq_Ioc.measure_eq,
      gaussianReal_apply_eq_integral 0 hv (Set.Ioc 0 z),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ ↦
        gaussianPDFReal_nonneg _ _ t)]
    simp_rw [gaussianPDFReal_half_eq, integral_const_mul]
    rw [← intervalIntegral.integral_of_le hz, TauCeti.Real.erf_def]; ring
  rw [hIco]; ring

private lemma gaussianReal_half_real_Iio (z : ℝ) :
    (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Iio z) = (1 + TauCeti.Real.erf z) / 2 := by
  rcases le_or_gt 0 z with hz | hz
  · exact gaussianReal_half_real_Iio_nonneg hz
  · have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
    have _ := nullSingletonClass_gaussianReal (μ := 0) hv
    have hsum : (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Iio z) +
        (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Ici z) = 1 := by
      rw [← Set.compl_Iio, measureReal_add_measureReal_compl measurableSet_Iio,
        measureReal_def, measure_univ, ENNReal.toReal_one]
    have hIci : (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Ici z) =
        (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Iio (-z)) := by
      have hmap := gaussianReal_map_neg (μ := 0) (v := (1 / 2 : ℝ≥0)); simp only [neg_zero] at hmap
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (-z) = Set.Ioi z := by ext x; simp
      have h2 : gaussianReal 0 (1 / 2 : ℝ≥0) (Set.Ioi z) =
          gaussianReal 0 (1 / 2 : ℝ≥0) (Set.Iio (-z)) := by
        rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Iio, hmap]
      simp only [measureReal_def, Ioi_ae_eq_Ici.symm.measure_eq, h2]
    have hneg : (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Iio (-z)) =
        (1 - TauCeti.Real.erf z) / 2 := by
      rw [gaussianReal_half_real_Iio_nonneg (neg_nonneg.mpr hz.le), TauCeti.Real.erf_neg]; ring
    linarith

/-- Positive-half tail formula $\mathcal{N}(\mu, v)((0, \infty)) =
\frac{1}{2}(1 + \mathrm{erf}(\mu / \sqrt{2v}))$ for nondegenerate real Gaussians. -/
theorem gaussianReal_real_Ioi_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).real (Set.Ioi 0) =
      (1 + TauCeti.Real.erf (μ / Real.sqrt (2 * (v : ℝ)))) / 2 := by
  set s : ℝ := Real.sqrt (2 * (v : ℝ))
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hmap : ((gaussianReal μ v).map (fun x ↦ (μ - x) / s)) = gaussianReal 0 (1 / 2 : ℝ≥0) := by
    have h1 : ((gaussianReal μ v).map (fun x ↦ (μ - x) / s)) =
        ((gaussianReal μ v).map (μ - ·)).map (· / s) :=
      (Measure.map_map (f := fun x ↦ μ - x) (g := fun y ↦ y / s) (by fun_prop) (by fun_prop)).symm
    rw [h1, gaussianReal_map_const_sub, sub_self, gaussianReal_map_div_const, zero_div]
    congr 1; ext; push_cast; rw [Real.sq_sqrt (by positivity)]; field_simp [hv_pos.ne']
  have hpre : (fun x : ℝ ↦ (μ - x) / s) ⁻¹' Set.Iio (μ / s) = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, div_lt_div_iff_of_pos_right hs_pos]
    constructor <;> intro h <;> linarith
  have hm : gaussianReal μ v (Set.Ioi 0) = gaussianReal 0 (1 / 2 : ℝ≥0) (Set.Iio (μ / s)) := by
    rw [← hpre, ← Measure.map_apply (by fun_prop) measurableSet_Iio, hmap]
  rw [← gaussianReal_half_real_Iio (μ / s), measureReal_def, measureReal_def, hm]

private lemma hasLaw_finsetSum_pi_gaussianReal {d : ℕ} (μ : ℝ) (v : ℝ≥0) (s : Finset (Fin d)) :
    HasLaw (fun y : Fin d → ℝ ↦ ∑ i ∈ s, y i)
      (gaussianReal ((s.card : ℝ) * μ) ((s.card : ℝ≥0) * v))
      (Measure.pi fun _ : Fin d ↦ gaussianReal μ v) := by
  classical
  set P := Measure.pi fun _ : Fin d ↦ gaussianReal μ v
  have hIndep : iIndepFun (fun (i : Fin d) (y : Fin d → ℝ) ↦ y i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, CharP.cast_eq_zero, zero_mul,
      gaussianReal_zero_var]
    exact ⟨aemeasurable_const, Measure.map_const P (0 : ℝ) ▸ by simp⟩
  | @insert a s ha ih =>
    have hX : HasLaw (fun y : Fin d → ℝ ↦ y a) (gaussianReal μ v) P :=
      ⟨(measurable_pi_apply a).aemeasurable,
        (measurePreserving_eval (μ := fun _ ↦ gaussianReal μ v) a).map_eq⟩
    have hXY : IndepFun (fun y : Fin d → ℝ ↦ y a) (fun y : Fin d → ℝ ↦ ∑ i ∈ s, y i) P := by
      convert (hIndep.indepFun_finsetSum_of_notMem (fun i ↦ measurable_pi_apply i) ha).symm using 1
      ext y; simp
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hXY hX ih
    have hfun : (fun y : Fin d → ℝ ↦ ∑ i ∈ insert a s, y i) =
        ((fun y : Fin d → ℝ ↦ y a) + (fun y : Fin d → ℝ ↦ ∑ i ∈ s, y i)) := by
      ext y; simp [Finset.sum_insert ha]
    refine ⟨by fun_prop, ?_⟩
    rw [hfun, hmap, Finset.card_insert_of_notMem ha]; congr 1 <;> push_cast <;> ring

/-- Empirical average of $d \ge 1$ i.i.d. $\mathcal{N}(\mu, 1)$ coordinates has law
$\mathcal{N}(\mu, 1/d)$. -/
theorem hasLaw_avg_pi_gaussianReal {d : ℕ} (hd : 1 ≤ d) (μ : ℝ) :
    HasLaw (fun y : Fin d → ℝ ↦ (d : ℝ)⁻¹ * ∑ i : Fin d, y i)
      (gaussianReal μ ((d : ℝ≥0)⁻¹)) (Measure.pi fun _ : Fin d ↦ gaussianReal μ 1) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := hasLaw_finsetSum_pi_gaussianReal (d := d) μ 1 Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hsum
  convert gaussianReal_const_mul hsum (d : ℝ)⁻¹ using 2
  · field_simp [hd_ne]
  · ext; push_cast; field_simp [hd_ne]

/-- Joint distribution on `Bool × (ℝ × (Fin d → ℝ))` for binary label `c`, first feature
$x_1 \in \{\pm 1\}$ matching `c` with probability `p`, and $d$ i.i.d. $\mathcal{N}(\pm \eta, 1)$
tail coordinates. -/
noncomputable def classicalGaussianMeasure (d : ℕ) (p η : ℝ) :
    Measure (Bool × (ℝ × (Fin d → ℝ))) :=
  ∑ bm : Bool × Bool, ENNReal.ofReal ((1 / 2) * (if bm.2 == bm.1 then p else 1 - p)) •
    (Measure.pi fun _ : Fin d ↦ gaussianReal (signReal bm.1 * η) 1).map
      (fun y ↦ (bm.1, (signReal bm.2, y)))

lemma classicalGaussianMeasure_def (d : ℕ) (p η : ℝ) :
    classicalGaussianMeasure d p η =
      ∑ bm : Bool × Bool, ENNReal.ofReal ((1 / 2) * (if bm.2 == bm.1 then p else 1 - p)) •
        (Measure.pi fun _ : Fin d ↦ gaussianReal (signReal bm.1 * η) 1).map
          (fun y ↦ (bm.1, (signReal bm.2, y))) := by rfl

private lemma classicalGaussianMeasure_real_apply {d : ℕ} {p η : ℝ} (hp : p ∈ Set.Icc 0 1)
    {s : Set (Bool × (ℝ × (Fin d → ℝ)))} (hs : MeasurableSet s) :
    (classicalGaussianMeasure d p η).real s =
      ∑ bm : Bool × Bool, ((1 / 2) * (if bm.2 == bm.1 then p else 1 - p)) *
        (Measure.pi fun _ : Fin d ↦ gaussianReal (signReal bm.1 * η) 1).real
          {y | (bm.1, (signReal bm.2, y)) ∈ s} := by
  have hw (bm : Bool × Bool) : 0 ≤ (1 / 2) * (if bm.2 == bm.1 then p else 1 - p) := by
    have h1 : 0 ≤ if bm.2 == bm.1 then p else 1 - p := by split_ifs <;> linarith [hp.1, hp.2]
    positivity
  have hfin (bm : Bool × Bool) : (ENNReal.ofReal ((1 / 2) * (if bm.2 == bm.1 then p else 1 - p)) •
      (Measure.pi fun _ : Fin d ↦ gaussianReal (signReal bm.1 * η) 1).map
        (fun y ↦ (bm.1, (signReal bm.2, y)))) s ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [measureReal_def, classicalGaussianMeasure_def, finset_sum_measure_apply,
    ENNReal.toReal_sum fun bm _ ↦ hfin bm]
  refine Finset.sum_congr rfl fun bm _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw bm), ← measureReal_def]; rfl

/-- Whenever $p \in [0, 1]$, `classicalGaussianMeasure d p η` is a probability measure. -/
lemma isProbabilityMeasure_classicalGaussianMeasure (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (η : ℝ) : IsProbabilityMeasure (classicalGaussianMeasure d p η) := by
  have hw (bm : Bool × Bool) : 0 ≤ (1 / 2) * (if bm.2 == bm.1 then p else 1 - p) := by
    have h1 : 0 ≤ if bm.2 == bm.1 then p else 1 - p := by split_ifs <;> linarith [hp.1, hp.2]
    positivity
  refine ⟨?_⟩; rw [classicalGaussianMeasure_def, finset_sum_measure_apply]
  have hterm (bm : Bool × Bool) :
      (ENNReal.ofReal ((1 / 2) * (if bm.2 == bm.1 then p else 1 - p)) •
        (Measure.pi fun _ : Fin d ↦ gaussianReal (signReal bm.1 * η) 1).map
          (fun y ↦ (bm.1, (signReal bm.2, y)))) Set.univ =
        ENNReal.ofReal ((1 / 2) * (if bm.2 == bm.1 then p else 1 - p)) := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]; rw [← ENNReal.ofReal_sum_of_nonneg fun bm _ ↦ hw bm]
  rw [show (∑ bm : Bool × Bool, (1 / 2) * (if bm.2 == bm.1 then p else 1 - p)) = 1 by
    simp [Fintype.sum_prod_type]; ring, ENNReal.ofReal_one]

/-- Clean accuracy of $h_2(x) = \mathrm{sign}(x_1)$ equals $p$. -/
theorem classicalGaussian_accuracy_first (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (η : ℝ) :
    accuracy (classicalGaussianMeasure d p η)
      (fun ω ↦ signLabel (classicalFirstScore ω.2)) Prod.fst = p := by
  have hs : MeasurableSet
      {ω : Bool × (ℝ × (Fin d → ℝ)) | signLabel (classicalFirstScore ω.2) = ω.1} :=
    measurableSet_eq_fun (measurable_signLabel.comp (measurable_fst.comp measurable_snd))
      measurable_fst
  rw [accuracy_def, classicalGaussianMeasure_real_apply hp hs]
  simp only [classicalFirstScore_apply, Set.mem_ofPred_eq, signLabel_signReal,
    Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
    Set.ofPred_true, Set.ofPred_false, measureReal_def, measure_univ, measure_empty,
    ENNReal.toReal_one, ENNReal.toReal_zero, Bool.false_beq, Bool.true_beq, Bool.not_true,
    Bool.not_false, ↓reduceIte]; ring

/-- Prediction-change robustness $A^*_2$ of $h_2$ under `negTailPert` equals $1$. -/
theorem classicalGaussian_pcRobustness_first (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (η : ℝ) :
    pcRobustness (classicalGaussianMeasure d p η)
      (fun ω ↦ signLabel (classicalFirstScore (negTailPert ω.2)))
      (fun ω ↦ signLabel (classicalFirstScore ω.2)) = 1 := by
  have _ := isProbabilityMeasure_classicalGaussianMeasure d hp η
  rw [pcRobustness_def]; simp [measureReal_def]

/-- Corrupted-instance robustness accuracy $\tilde{A}_2$ of $h_2$ under `negTailPert` equals $p$. -/
theorem classicalGaussian_ciRobustAccuracy_first (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (η : ℝ) :
    ciRobustAccuracy (classicalGaussianMeasure d p η)
      (fun ω ↦ signLabel (classicalFirstScore (negTailPert ω.2))) Prod.fst = p := by
  simp only [ciRobustAccuracy_def, classicalFirstScore_negTailPert, ← accuracy_def]
  exact classicalGaussian_accuracy_first d hp η

private lemma pi_gaussianReal_avg_preimage {d : ℕ} (hd : 1 ≤ d) (μ : ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal μ 1).real
      ((fun y : Fin d → ℝ ↦ (d : ℝ)⁻¹ * ∑ i : Fin d, y i) ⁻¹' B) =
      (gaussianReal μ ((d : ℝ≥0)⁻¹)).real B := by
  rw [measureReal_def, ← Measure.map_apply (by fun_prop) hB,
    (hasLaw_avg_pi_gaussianReal hd μ).map_eq, ← measureReal_def]

private lemma gaussianReal_inv_dim_Ioi {d : ℕ} (hd : 1 ≤ d) (μ : ℝ) :
    (gaussianReal μ ((d : ℝ≥0)⁻¹)).real (Set.Ioi 0) =
      (1 + TauCeti.Real.erf (μ * Real.sqrt d / Real.sqrt 2)) / 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_nn : (d : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [gaussianReal_real_Ioi_zero μ hd_nn]; congr 3
  have hsqrt : Real.sqrt (2 * (((d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = Real.sqrt 2 / Real.sqrt d := by
    push_cast; rw [← div_eq_mul_inv, Real.sqrt_div (by positivity)]
  rw [hsqrt, div_div_eq_mul_div]

private lemma gaussianReal_inv_dim_Iic {d : ℕ} (hd : 1 ≤ d) (μ : ℝ) :
    (gaussianReal μ ((d : ℝ≥0)⁻¹)).real (Set.Iic 0) =
      (1 + TauCeti.Real.erf (-μ * Real.sqrt d / Real.sqrt 2)) / 2 := by
  have hd_nn : (d : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have _ := nullSingletonClass_gaussianReal (μ := μ) hd_nn
  have hpre : (fun u : ℝ ↦ -u) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext u; simp
  have hsymm : gaussianReal μ ((d : ℝ≥0)⁻¹) (Set.Iic 0) =
      gaussianReal (-μ) ((d : ℝ≥0)⁻¹) (Set.Ioi 0) := by
    rw [Iio_ae_eq_Iic.symm.measure_eq, ← hpre,
      ← Measure.map_apply measurable_neg measurableSet_Ioi, gaussianReal_map_neg]
  rw [measureReal_def, hsymm, ← measureReal_def, gaussianReal_inv_dim_Ioi hd (-μ)]

/-- Clean accuracy $A_1 = \frac{1}{2}(1 + \mathrm{erf}(\eta \sqrt{d} / \sqrt{2}))$ of $h_1$. -/
theorem classicalGaussian_accuracy_avg {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (η : ℝ) : accuracy (classicalGaussianMeasure d p η)
      (fun ω ↦ signLabel (classicalAvgScore d ω.2)) Prod.fst =
      (1 + TauCeti.Real.erf (η * Real.sqrt d / Real.sqrt 2)) / 2 := by
  have hs : MeasurableSet
      {ω : Bool × (ℝ × (Fin d → ℝ)) | signLabel (classicalAvgScore d ω.2) = ω.1} := by
    refine measurableSet_eq_fun (measurable_signLabel.comp ?_) measurable_fst
    unfold classicalAvgScore; fun_prop
  have hpos : (Measure.pi fun _ : Fin d ↦ gaussianReal η 1).real
      {y | 0 < (d : ℝ)⁻¹ * ∑ i, y i} =
      (1 + TauCeti.Real.erf (η * Real.sqrt d / Real.sqrt 2)) / 2 := by
    rw [show {y : Fin d → ℝ | 0 < (d : ℝ)⁻¹ * ∑ i, y i} =
        (fun y : Fin d → ℝ ↦ (d : ℝ)⁻¹ * ∑ i, y i) ⁻¹' Set.Ioi 0 from rfl,
      pi_gaussianReal_avg_preimage hd η measurableSet_Ioi, gaussianReal_inv_dim_Ioi hd η]
  have hneg : (Measure.pi fun _ : Fin d ↦ gaussianReal (-η) 1).real
      {y | (d : ℝ)⁻¹ * ∑ i, y i ≤ 0} =
      (1 + TauCeti.Real.erf (η * Real.sqrt d / Real.sqrt 2)) / 2 := by
    rw [show {y : Fin d → ℝ | (d : ℝ)⁻¹ * ∑ i, y i ≤ 0} =
        (fun y : Fin d → ℝ ↦ (d : ℝ)⁻¹ * ∑ i, y i) ⁻¹' Set.Iic 0 from rfl,
      pi_gaussianReal_avg_preimage hd (-η) measurableSet_Iic,
      gaussianReal_inv_dim_Iic hd (-η), neg_neg]
  rw [accuracy_def, classicalGaussianMeasure_real_apply hp hs]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, signReal_true, signReal_false, one_mul,
    neg_one_mul, Set.mem_ofPred_eq, classicalAvgScore_apply, signLabel_eq_true_iff,
    signLabel_eq_false_iff, hpos, hneg, Bool.false_beq, Bool.true_beq, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]; ring

private lemma classicalGaussianMeasure_avg_eq_zero {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (η : ℝ) :
    (classicalGaussianMeasure d p η).real {ω | classicalAvgScore d ω.2 = 0} = 0 := by
  have hd_nn : (d : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hz (μ : ℝ) : (Measure.pi fun _ : Fin d ↦ gaussianReal μ 1).real
      {y : Fin d → ℝ | (d : ℝ)⁻¹ * ∑ i : Fin d, y i = 0} = 0 := by
    rw [show {y : Fin d → ℝ | (d : ℝ)⁻¹ * ∑ i : Fin d, y i = 0} =
        (fun y : Fin d → ℝ ↦ (d : ℝ)⁻¹ * ∑ i : Fin d, y i) ⁻¹' {0} from rfl,
      pi_gaussianReal_avg_preimage hd μ (measurableSet_singleton 0),
      gaussianReal_real_singleton_zero μ hd_nn]
  have hs : MeasurableSet {ω : Bool × (ℝ × (Fin d → ℝ)) | classicalAvgScore d ω.2 = 0} := by
    refine measurableSet_eq_fun ?_ measurable_const; unfold classicalAvgScore; fun_prop
  rw [classicalGaussianMeasure_real_apply hp hs]
  simp only [Set.mem_ofPred_eq, classicalAvgScore_apply, hz, mul_zero, Finset.sum_const_zero]

/-- Prediction-change robustness $A^*_1$ of $h_1$ under `negTailPert` equals $0$. -/
theorem classicalGaussian_pcRobustness_avg {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (η : ℝ) : pcRobustness (classicalGaussianMeasure d p η)
      (fun ω ↦ signLabel (classicalAvgScore d (negTailPert ω.2)))
      (fun ω ↦ signLabel (classicalAvgScore d ω.2)) = 0 := by
  have hset : {ω : Bool × (ℝ × (Fin d → ℝ)) |
      signLabel (classicalAvgScore d (negTailPert ω.2)) = signLabel (classicalAvgScore d ω.2)} =
      {ω | classicalAvgScore d ω.2 = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, classicalAvgScore_negTailPert]
    refine ⟨fun heq ↦ ?_, fun h0 ↦ by rw [h0, neg_zero]⟩
    by_contra hne; have hflip := signLabel_neg_of_ne_zero hne
    rw [heq] at hflip; cases signLabel (classicalAvgScore d ω.2) <;> simp at hflip
  rw [pcRobustness_def, hset, classicalGaussianMeasure_avg_eq_zero hd hp η]

/-- Corrupted-instance robustness accuracy $\tilde{A}_1 = 1 - A_1$ of $h_1$ under `negTailPert`. -/
theorem classicalGaussian_ciRobustAccuracy_avg {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (η : ℝ) :
    ciRobustAccuracy (classicalGaussianMeasure d p η)
      (fun ω ↦ signLabel (classicalAvgScore d (negTailPert ω.2))) Prod.fst =
      1 - accuracy (classicalGaussianMeasure d p η)
        (fun ω ↦ signLabel (classicalAvgScore d ω.2)) Prod.fst := by
  have _ := isProbabilityMeasure_classicalGaussianMeasure d hp η
  have h0r := classicalGaussianMeasure_avg_eq_zero hd hp η
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0r
  have h0 : classicalGaussianMeasure d p η {ω | classicalAvgScore d ω.2 = 0} = 0 :=
    h0r.resolve_right (measure_ne_top _ _)
  have hA : MeasurableSet {ω : Bool × (ℝ × (Fin d → ℝ)) |
      signLabel (classicalAvgScore d ω.2) = ω.1} := by
    refine measurableSet_eq_fun (measurable_signLabel.comp ?_) measurable_fst
    unfold classicalAvgScore; fun_prop
  have hae : ({ω : Bool × (ℝ × (Fin d → ℝ)) |
      signLabel (classicalAvgScore d (negTailPert ω.2)) = ω.1} : Set _) =ᵐ[
      classicalGaussianMeasure d p η]
      {ω | signLabel (classicalAvgScore d ω.2) = ω.1}ᶜ := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0
    change classicalAvgScore d ω.2 = 0; by_contra hne
    have hflip := signLabel_neg_of_ne_zero hne
    have hiff : (signLabel (classicalAvgScore d (negTailPert ω.2)) = ω.1) ↔
        ¬ signLabel (classicalAvgScore d ω.2) = ω.1 := by
      rw [classicalAvgScore_negTailPert, hflip]
      cases signLabel (classicalAvgScore d ω.2) <;> cases ω.1 <;> simp
    exact hω hiff
  have hsum := measureReal_add_measureReal_compl (μ := classicalGaussianMeasure d p η) hA
  have huniv : (classicalGaussianMeasure d p η).real Set.univ = 1 := by simp [measureReal_def]
  rw [huniv] at hsum
  have hcongr : (classicalGaussianMeasure d p η).real
      {ω | signLabel (classicalAvgScore d (negTailPert ω.2)) = ω.1} =
      (classicalGaussianMeasure d p η).real
        {ω | signLabel (classicalAvgScore d ω.2) = ω.1}ᶜ := by
    rw [measureReal_def, measureReal_def, measure_congr hae]
  rw [ciRobustAccuracy_def, accuracy_def, hcongr]; linarith

/-- Whenever $p \in (1/2, 1)$ and $p < \frac{1}{2}(1 + \mathrm{erf}(\eta \sqrt{d} / \sqrt{2}))$,
$h_1$ achieves $A_1 > A_2 = p$ and $\tilde{A}_1 = 1 - A_1 < p = \tilde{A}_2$. -/
theorem classicalGaussian_hasAccuracyRobustnessTradeoff {d : ℕ} (hd : 1 ≤ d) {p η : ℝ}
    (hp : p ∈ Set.Ioo (1 / 2) 1)
    (herf : p < (1 + TauCeti.Real.erf (η * Real.sqrt d / Real.sqrt 2)) / 2) :
    HasAccuracyRobustnessTradeoff (classicalGaussianMeasure d p η)
      (fun ω ↦ signLabel (classicalFirstScore ω.2))
      (fun ω ↦ signLabel (classicalFirstScore (negTailPert ω.2)))
      (fun ω ↦ signLabel (classicalAvgScore d ω.2))
      (fun ω ↦ signLabel (classicalAvgScore d (negTailPert ω.2))) Prod.fst := by
  have hpIcc : p ∈ Set.Icc 0 1 := ⟨by linarith [hp.1], le_of_lt hp.2⟩
  rw [hasAccuracyRobustnessTradeoff_iff, classicalGaussian_accuracy_first d hpIcc η,
    classicalGaussian_accuracy_avg hd hpIcc η, classicalGaussian_ciRobustAccuracy_first d hpIcc η,
    classicalGaussian_ciRobustAccuracy_avg hd hpIcc η, classicalGaussian_accuracy_avg hd hpIcc η]
  exact ⟨herf, by linarith [hp.1]⟩

/-- For every $\eta > 0$ and $p \in (1/2, 1)$, there exists $d_0 \ge 1$ above which the
averaged-Gaussian model exhibits a strict accuracy-robustness trade-off. -/
theorem exists_dim_classicalGaussian_tradeoff {p η : ℝ} (hp : p ∈ Set.Ioo (1 / 2) 1) (hη : 0 < η) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      p < (1 + TauCeti.Real.erf (η * Real.sqrt d / Real.sqrt 2)) / 2 ∧
      HasAccuracyRobustnessTradeoff (classicalGaussianMeasure d p η)
        (fun ω ↦ signLabel (classicalFirstScore ω.2))
        (fun ω ↦ signLabel (classicalFirstScore (negTailPert ω.2)))
        (fun ω ↦ signLabel (classicalAvgScore d ω.2))
        (fun ω ↦ signLabel (classicalAvgScore d (negTailPert ω.2))) Prod.fst := by
  have hsqrt0 : Tendsto (fun d : ℕ ↦ (η / Real.sqrt 2) * Real.sqrt d) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hη (Real.sqrt_pos.mpr (by norm_num)))
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsqrt : Tendsto (fun d : ℕ ↦ η * Real.sqrt d / Real.sqrt 2) atTop atTop :=
    hsqrt0.congr fun d ↦ by ring
  have hlim : Tendsto (fun d : ℕ ↦ (1 + TauCeti.Real.erf (η * Real.sqrt d / Real.sqrt 2)) / 2)
      atTop (𝓝 1) := by
    have hadd :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (TauCeti.Real.tendsto_erf_atTop.comp hsqrt)).div_const 2
    norm_num at hadd; exact hadd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).1 p hp.2)
  refine ⟨max 1 N, le_max_left 1 N, fun d hd ↦ ⟨hN d ((le_max_right 1 N).trans hd),
    classicalGaussian_hasAccuracyRobustnessTradeoff ((le_max_left 1 N).trans hd) hp
      (hN d ((le_max_right 1 N).trans hd))⟩⟩

/-- Disproof of the literal `1 - erf(η √d)` expression: at $\eta = 1, d = 1, p = 3/4 > 1/2$,
$1 - \mathrm{erf}(\eta \sqrt{d}) < 1/2 < p$, and $1 - \mathrm{erf}(\eta \sqrt{d}) \to 0$ as
$d \to \infty$ for every $\eta > 0$. -/
theorem counterexample_example1_literal_erf :
    (1 - TauCeti.Real.erf ((1 : ℝ) * Real.sqrt (1 : ℕ)) < 1 / 2 ∧
      1 - TauCeti.Real.erf ((1 : ℝ) * Real.sqrt (1 : ℕ)) < (3 / 4 : ℝ)) ∧
      ∀ η : ℝ, 0 < η →
        Tendsto (fun d : ℕ ↦ 1 - TauCeti.Real.erf (η * Real.sqrt d)) atTop (𝓝 0) := by
  have herf1 : 1 / 2 < TauCeti.Real.erf 1 := by
    rw [TauCeti.Real.erf_def]
    have hint : (2 / 3 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
      have hpoly : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) = 2 / 3 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) 0 1),
          intervalIntegral.integral_const, integral_pow]; norm_num
      rw [← hpoly]
      exact intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        fun t _ ↦ by linarith [Real.add_one_le_exp (-t ^ 2)]
    have hsqrt_lt : Real.sqrt Real.pi < 2 := by
      calc Real.sqrt Real.pi < Real.sqrt (2 ^ 2) :=
            Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hcoef := (one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)).mpr hsqrt_lt
    linarith [show (2 / 3 : ℝ) < 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) by
      nlinarith]
  refine ⟨by simp only [Nat.cast_one, Real.sqrt_one, mul_one]; exact ⟨by linarith, by linarith⟩,
    fun η hη ↦ ?_⟩
  have harg : Tendsto (fun d : ℕ ↦ η * Real.sqrt d) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hη (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (TauCeti.Real.tendsto_erf_atTop.comp harg)

end ClassicalGaussianExample

/-! ### 3. General Feature-Swap Trade-Off Theorem -/

section FeatureSwapExample

/-- Clean feature map selecting `(x₁, y₊)` when `c = true` and `(x₁, y₋)` when `c = false`. -/
def cleanSwapState {X₁ X₂ : Type*} (ω : Bool × X₁ × X₂ × X₂) : X₁ × X₂ :=
  (ω.2.1, if ω.1 then ω.2.2.1 else ω.2.2.2)

@[simp, grind =] lemma cleanSwapState_apply {X₁ X₂ : Type*} (ω : Bool × X₁ × X₂ × X₂) :
    cleanSwapState ω = (ω.2.1, if ω.1 then ω.2.2.1 else ω.2.2.2) := by rfl

/-- Distribution-swapped feature map keeping $x_1$ invariant and swapping $D_+ \leftrightarrow D_-$.
-/
def pertSwapState {X₁ X₂ : Type*} (ω : Bool × X₁ × X₂ × X₂) : X₁ × X₂ :=
  (ω.2.1, if ω.1 then ω.2.2.2 else ω.2.2.1)

@[simp, grind =] lemma pertSwapState_apply {X₁ X₂ : Type*} (ω : Bool × X₁ × X₂ × X₂) :
    pertSwapState ω = (ω.2.1, if ω.1 then ω.2.2.2 else ω.2.2.1) := by rfl

lemma pertSwapState_fst {X₁ X₂ : Type*} (ω : Bool × X₁ × X₂ × X₂) :
    (pertSwapState ω).1 = (cleanSwapState ω).1 := by rfl

/-- Algebraic core of the feature-swap trade-off: for $p > 1/2$ and
$p_{++}, p_{-+}, p_{+-}, p_{--} \in [0, 1]$, strictly beating $p$ on clean accuracy forces
robustness accuracy strictly below $p$. -/
theorem featureSwap_algebraic_tradeoff {p p_pp p_mp p_pm p_mm : ℝ} (hp : 1 / 2 < p)
    (hpp : p_pp ∈ Set.Icc 0 1) (hmp : p_mp ∈ Set.Icc 0 1)
    (hpm : p_pm ∈ Set.Icc 0 1) (hmm : p_mm ∈ Set.Icc 0 1)
    (hA : p < 1 - (1 / 2) * p * (1 - p_pp + p_mm) - (1 / 2) * (1 - p) * (1 - p_mp + p_pm)) :
    (1 / 2) * (1 - p) * (1 - p_pp + p_mm) + (1 / 2) * p * (1 - p_mp + p_pm) < p := by
  set a := 1 - p_pp + p_mm; set b := 1 - p_mp + p_pm
  have ha : 0 ≤ a := by linarith [hpp.2, hmm.1]
  have hb : 0 ≤ 1 - (1 / 2) * b := by linarith [hmp.1, hpm.2]
  have h1 : (1 / 2) * p * a < (1 - p) * (1 - (1 / 2) * b) := by linarith
  have hpa : 0 ≤ (1 / 2) * p * a := by nlinarith
  have hb_pos : 0 < 1 - (1 / 2) * b := by
    rcases eq_or_lt_of_le hb with hb0 | hblt
    · exfalso; rw [← hb0, mul_zero] at h1; linarith
    · exact hblt
  have h2 := mul_lt_mul_of_pos_right (by linarith : 1 - p < p) hb_pos
  have h3 : (1 / 2) * (1 - p) * a ≤ (1 / 2) * p * a := by nlinarith
  linarith

section MeasurableFeatureSwap

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- Coupled probability measure on `Bool × X₁ × X₂ × X₂` with uniform binary label,
class-conditional first-coordinate laws `μ₁Pos`/`μ₁Neg`, and independent tail pair `DPos ×ˢ DNeg`.
-/
noncomputable def featureSwapMeasure (μ₁Pos μ₁Neg : Measure X₁) (DPos DNeg : Measure X₂) :
    Measure (Bool × X₁ × X₂ × X₂) :=
  ENNReal.ofReal (1 / 2) • ((Measure.dirac true).prod (μ₁Pos.prod (DPos.prod DNeg))) +
    ENNReal.ofReal (1 / 2) • ((Measure.dirac false).prod (μ₁Neg.prod (DPos.prod DNeg)))

lemma featureSwapMeasure_def (μ₁Pos μ₁Neg : Measure X₁) (DPos DNeg : Measure X₂) :
    featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg =
      ENNReal.ofReal (1 / 2) • ((Measure.dirac true).prod (μ₁Pos.prod (DPos.prod DNeg))) +
        ENNReal.ofReal (1 / 2) •
          ((Measure.dirac false).prod (μ₁Neg.prod (DPos.prod DNeg))) := by rfl

private lemma measurable_cleanSwapState : Measurable (cleanSwapState (X₁ := X₁) (X₂ := X₂)) :=
  (measurable_fst.comp measurable_snd).prodMk
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))

private lemma measurable_pertSwapState : Measurable (pertSwapState (X₁ := X₁) (X₂ := X₂)) :=
  (measurable_fst.comp measurable_snd).prodMk
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))

private lemma bool_compl_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {h : α → Bool} (hh : Measurable h) :
    μ.real {a | h a = false} = 1 - μ.real {a | h a = true} := by
  have hT : MeasurableSet {a | h a = true} := measurableSet_eq_fun hh measurable_const
  have hcompl : {a | h a = false} = {a | h a = true}ᶜ := by ext a; cases h a <;> simp
  have hsum : μ.real {a | h a = true} + μ.real {a | h a = true}ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hT, measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [hcompl]; linarith

private lemma prod_const_fiber_real (μ₁ : Measure X₁) (D : Measure X₂)
    [IsProbabilityMeasure D] {A : Set X₁} (hA : MeasurableSet A)
    {f : X₁ × X₂ → Bool} (hf : Measurable f) (bf : Bool) {q : ℝ}
    (hq : ∀ x₁ ∈ A, D.real {y | f (x₁, y) = bf} = q) :
    (μ₁.prod D).real {p : X₁ × X₂ | p.1 ∈ A ∧ f p = bf} = μ₁.real A * q := by
  have hS : MeasurableSet {p : X₁ × X₂ | p.1 ∈ A ∧ f p = bf} :=
    (hA.preimage measurable_fst).inter (measurableSet_eq_fun hf measurable_const)
  by_cases hne : A.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hq0 : 0 ≤ q := hq x₀ hx₀ ▸ measureReal_nonneg
    rw [measureReal_def, Measure.prod_apply hS]
    have hfn : (fun x₁ ↦ D (Prod.mk x₁ ⁻¹' {p : X₁ × X₂ | p.1 ∈ A ∧ f p = bf})) =
        A.indicator (fun _ ↦ ENNReal.ofReal q) := by
      ext x₁; by_cases hx : x₁ ∈ A
      · have hsl : Prod.mk x₁ ⁻¹' {p : X₁ × X₂ | p.1 ∈ A ∧ f p = bf} = {y | f (x₁, y) = bf} := by
          ext y; simp [hx]
        have hd : D {y | f (x₁, y) = bf} = ENNReal.ofReal q := by
          rw [← hq x₁ hx, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top D _)]
        simp [hx, hsl, hd]
      · simp [hx, show Prod.mk x₁ ⁻¹' {p : X₁ × X₂ | p.1 ∈ A ∧ f p = bf} = ∅ by ext y; simp [hx]]
    rw [hfn, lintegral_indicator_const hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0,
      mul_comm, ← measureReal_def]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; simp [measureReal_def]

private lemma prod_split_bool_real (μ₁ : Measure X₁) (D : Measure X₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure D]
    {f : X₁ × X₂ → Bool} (hf : Measurable f) {g : X₁ → Bool} (hg : Measurable g)
    (bf : Bool) {qT qF : ℝ}
    (hT : ∀ x₁, g x₁ = true → D.real {y | f (x₁, y) = bf} = qT)
    (hF : ∀ x₁, g x₁ = false → D.real {y | f (x₁, y) = bf} = qF) :
    (μ₁.prod D).real {p : X₁ × X₂ | f p = bf} =
      μ₁.real {x₁ | g x₁ = true} * qT + μ₁.real {x₁ | g x₁ = false} * qF := by
  have hAT : MeasurableSet {x₁ | g x₁ = true} := measurableSet_eq_fun hg measurable_const
  have hAF : MeasurableSet {x₁ | g x₁ = false} := measurableSet_eq_fun hg measurable_const
  have hR : MeasurableSet {p : X₁ × X₂ | f p = bf} := measurableSet_eq_fun hf measurable_const
  have hunion : {p : X₁ × X₂ | f p = bf} = {p : X₁ × X₂ | p.1 ∈ {x₁ | g x₁ = true} ∧ f p = bf} ∪
      {p : X₁ × X₂ | p.1 ∈ {x₁ | g x₁ = false} ∧ f p = bf} := by
    ext p; cases hg_p : g p.1 <;> simp [hg_p]
  have hdisj : Disjoint {p : X₁ × X₂ | p.1 ∈ {x₁ | g x₁ = true} ∧ f p = bf}
      {p : X₁ × X₂ | p.1 ∈ {x₁ | g x₁ = false} ∧ f p = bf} :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
      have h1 : g p.1 = true := hp1.1; have h2 : g p.1 = false := hp2.1; rw [h1] at h2; cases h2
  rw [hunion, measureReal_union hdisj ((hAF.preimage measurable_fst).inter hR),
    prod_const_fiber_real μ₁ D hAT hf bf hT, prod_const_fiber_real μ₁ D hAF hf bf hF]

private lemma prod_prod_fst_real (μ₁ : Measure X₁) (D₁ D₂ : Measure X₂)
    [IsProbabilityMeasure D₁] [IsProbabilityMeasure D₂]
    {f : X₁ × X₂ → Bool} (hf : Measurable f) (bf : Bool) :
    (μ₁.prod (D₁.prod D₂)).real {z : X₁ × (X₂ × X₂) | f (z.1, z.2.1) = bf} =
      (μ₁.prod D₁).real {q : X₁ × X₂ | f q = bf} := by
  have hR : MeasurableSet {q : X₁ × X₂ | f q = bf} := measurableSet_eq_fun hf measurable_const
  have hS : MeasurableSet {z : X₁ × (X₂ × X₂) | f (z.1, z.2.1) = bf} :=
    hR.preimage (f := fun z : X₁ × (X₂ × X₂) ↦ (z.1, z.2.1))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [measureReal_def, measureReal_def, Measure.prod_apply hS, Measure.prod_apply hR]
  congr 1; refine lintegral_congr fun x₁ ↦ ?_
  rw [show Prod.mk x₁ ⁻¹' {z : X₁ × (X₂ × X₂) | f (z.1, z.2.1) = bf} =
    (Prod.mk x₁ ⁻¹' {q : X₁ × X₂ | f q = bf}) ×ˢ Set.univ by ext ⟨_, _⟩; simp,
    Measure.prod_prod, measure_univ, mul_one]

private lemma prod_prod_snd_real (μ₁ : Measure X₁) (D₁ D₂ : Measure X₂)
    [IsProbabilityMeasure D₁] [IsProbabilityMeasure D₂]
    {f : X₁ × X₂ → Bool} (hf : Measurable f) (bf : Bool) :
    (μ₁.prod (D₁.prod D₂)).real {z : X₁ × (X₂ × X₂) | f (z.1, z.2.2) = bf} =
      (μ₁.prod D₂).real {q : X₁ × X₂ | f q = bf} := by
  have hR : MeasurableSet {q : X₁ × X₂ | f q = bf} := measurableSet_eq_fun hf measurable_const
  have hS : MeasurableSet {z : X₁ × (X₂ × X₂) | f (z.1, z.2.2) = bf} :=
    hR.preimage (f := fun z : X₁ × (X₂ × X₂) ↦ (z.1, z.2.2))
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rw [measureReal_def, measureReal_def, Measure.prod_apply hS, Measure.prod_apply hR]
  congr 1; refine lintegral_congr fun x₁ ↦ ?_
  rw [show Prod.mk x₁ ⁻¹' {z : X₁ × (X₂ × X₂) | f (z.1, z.2.2) = bf} =
    Set.univ ×ˢ (Prod.mk x₁ ⁻¹' {q : X₁ × X₂ | f q = bf}) by ext ⟨_, _⟩; simp,
    Measure.prod_prod, measure_univ, one_mul]

/-- Conditional acceptance probability
$P_{(x_1, y) \sim \mu_1 \otimes D}(f(x_1, y) = \mathrm{true} \mid g(x_1) = b)$ of a joint
classifier $f$ given baseline prediction $g(x_1) = b$. -/
noncomputable def featureCondProb (μ₁ : Measure X₁) (D : Measure X₂)
    (f : X₁ × X₂ → Bool) (g : X₁ → Bool) (b : Bool) : ℝ :=
  (μ₁.prod D).real {z : X₁ × X₂ | g z.1 = b ∧ f z = true} / μ₁.real {x₁ | g x₁ = b}

lemma featureCondProb_def (μ₁ : Measure X₁) (D : Measure X₂)
    (f : X₁ × X₂ → Bool) (g : X₁ → Bool) (b : Bool) :
    featureCondProb μ₁ D f g b =
      (μ₁.prod D).real {z : X₁ × X₂ | g z.1 = b ∧ f z = true} / μ₁.real {x₁ | g x₁ = b} := by rfl

lemma featureCondProb_mem_Icc (μ₁ : Measure X₁) (D : Measure X₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure D]
    (f : X₁ × X₂ → Bool) (g : X₁ → Bool) (b : Bool) :
    featureCondProb μ₁ D f g b ∈ Set.Icc 0 1 := by
  rw [featureCondProb_def]
  refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
  by_cases h0 : μ₁.real {x₁ | g x₁ = b} = 0
  · rw [h0, div_zero]; exact zero_le_one
  · have hpos : 0 < μ₁.real {x₁ | g x₁ = b} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hle : (μ₁.prod D).real {z : X₁ × X₂ | g z.1 = b ∧ f z = true} ≤
        μ₁.real {x₁ | g x₁ = b} := by
      calc (μ₁.prod D).real {z : X₁ × X₂ | g z.1 = b ∧ f z = true}
          ≤ (μ₁.prod D).real ({x₁ | g x₁ = b} ×ˢ Set.univ) :=
            measureReal_mono (fun z hz ↦ ⟨hz.1, trivial⟩) (measure_ne_top _ _)
        _ = μ₁.real {x₁ | g x₁ = b} := by
            rw [measureReal_prod_prod, measureReal_def (μ := D), measure_univ,
              ENNReal.toReal_one, mul_one]
    exact (div_le_one hpos).mpr hle

private lemma prod_split_condProb_true (μ₁ : Measure X₁) (D : Measure X₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure D]
    {f : X₁ × X₂ → Bool} (hf : Measurable f) {g : X₁ → Bool} (hg : Measurable g) :
    (μ₁.prod D).real {z : X₁ × X₂ | f z = true} =
      μ₁.real {x₁ | g x₁ = true} * featureCondProb μ₁ D f g true +
        μ₁.real {x₁ | g x₁ = false} * featureCondProb μ₁ D f g false := by
  have hbranch (b : Bool) : (μ₁.prod D).real {z : X₁ × X₂ | g z.1 = b ∧ f z = true} =
      μ₁.real {x₁ | g x₁ = b} * featureCondProb μ₁ D f g b := by
    rw [featureCondProb_def]
    by_cases h0 : μ₁.real {x₁ | g x₁ = b} = 0
    · have hle : (μ₁.prod D).real {z : X₁ × X₂ | g z.1 = b ∧ f z = true} ≤ 0 := by
        calc (μ₁.prod D).real {z : X₁ × X₂ | g z.1 = b ∧ f z = true}
            ≤ (μ₁.prod D).real ({x₁ | g x₁ = b} ×ˢ Set.univ) :=
              measureReal_mono (fun z hz ↦ ⟨hz.1, trivial⟩) (measure_ne_top _ _)
          _ = 0 := by rw [measureReal_prod_prod, h0, zero_mul]
      rw [h0, zero_mul, le_antisymm hle measureReal_nonneg]
    · exact (mul_div_cancel₀ _ h0).symm
  have hAT : MeasurableSet {x₁ | g x₁ = true} := measurableSet_eq_fun hg measurable_const
  have hAF : MeasurableSet {x₁ | g x₁ = false} := measurableSet_eq_fun hg measurable_const
  have hR : MeasurableSet {z : X₁ × X₂ | f z = true} := measurableSet_eq_fun hf measurable_const
  have hunion : {z : X₁ × X₂ | f z = true} =
      {z : X₁ × X₂ | g z.1 = true ∧ f z = true} ∪ {z : X₁ × X₂ | g z.1 = false ∧ f z = true} := by
    ext z; cases hg_z : g z.1 <;> simp [hg_z]
  have hdisj : Disjoint {z : X₁ × X₂ | g z.1 = true ∧ f z = true}
      {z : X₁ × X₂ | g z.1 = false ∧ f z = true} :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      have ht : g z.1 = true := h1.1; have hf' : g z.1 = false := h2.1; rw [ht] at hf'; cases hf'
  rw [hunion, measureReal_union hdisj ((hAF.preimage measurable_fst).inter hR),
    hbranch true, hbranch false]

private lemma prod_split_condProb_false (μ₁ : Measure X₁) (D : Measure X₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure D]
    {f : X₁ × X₂ → Bool} (hf : Measurable f) {g : X₁ → Bool} (hg : Measurable g) :
    (μ₁.prod D).real {z : X₁ × X₂ | f z = false} =
      μ₁.real {x₁ | g x₁ = true} * (1 - featureCondProb μ₁ D f g true) +
        μ₁.real {x₁ | g x₁ = false} * (1 - featureCondProb μ₁ D f g false) := by
  rw [bool_compl_real (μ₁.prod D) hf, prod_split_condProb_true μ₁ D hf hg,
    bool_compl_real μ₁ hg]
  ring

/-- When $g : X_1 \to \mathrm{Bool}$ is injective and $p \in (0, 1)$, conditional acceptance
probabilities given $g(x_1) = b$ agree across $\mu_{1,+}$ and $\mu_{1,-}$ for any $D$. -/
theorem featureCondProb_eq_of_injective (μ₁Pos μ₁Neg : Measure X₁) (D : Measure X₂)
    [IsProbabilityMeasure μ₁Pos] [IsProbabilityMeasure μ₁Neg] [IsProbabilityMeasure D]
    {f : X₁ × X₂ → Bool} (hf : Measurable f) {g : X₁ → Bool} (hg : Measurable g)
    (hinj : Function.Injective g) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hpPos : μ₁Pos.real {x₁ | g x₁ = true} = p) (hpNeg : μ₁Neg.real {x₁ | g x₁ = false} = p)
    (b : Bool) :
    featureCondProb μ₁Pos D f g b = featureCondProb μ₁Neg D f g b := by
  have hpos₁ : 0 < μ₁Pos.real {x₁ | g x₁ = b} := by
    cases b
    · rw [bool_compl_real μ₁Pos hg, hpPos]; linarith [hp.2]
    · rw [hpPos]; exact hp.1
  have hpos₂ : 0 < μ₁Neg.real {x₁ | g x₁ = b} := by
    cases b
    · rw [hpNeg]; exact hp.1
    · linarith [bool_compl_real μ₁Neg hg, hpNeg, hp.2]
  have hne : ∃ x₀, g x₀ = b := by
    by_contra hempty; push Not at hempty
    have hs : {x₁ | g x₁ = b} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x₁ hx ↦ absurd hx (hempty x₁)
    rw [hs, measureReal_def, measure_empty, ENNReal.toReal_zero] at hpos₁; linarith
  obtain ⟨x₀, hx₀⟩ := hne
  have hA : MeasurableSet {x₁ | g x₁ = b} := measurableSet_eq_fun hg measurable_const
  have hq : ∀ x₁ ∈ {x₁ | g x₁ = b}, D.real {y | f (x₁, y) = true} =
      D.real {y | f (x₀, y) = true} := fun x₁ hx₁ ↦ by rw [hinj (hx₁.trans hx₀.symm)]
  have heval (μ₁ : Measure X₁) [IsProbabilityMeasure μ₁] (hpos : 0 < μ₁.real {x₁ | g x₁ = b}) :
      featureCondProb μ₁ D f g b = D.real {y | f (x₀, y) = true} := by
    rw [featureCondProb_def,
      show {z : X₁ × X₂ | g z.1 = b ∧ f z = true} =
        {z : X₁ × X₂ | z.1 ∈ {x₁ | g x₁ = b} ∧ f z = true} from rfl,
      prod_const_fiber_real μ₁ D hA hf true hq, mul_div_cancel_left₀ _ hpos.ne']
  rw [heval μ₁Pos hpos₁, heval μ₁Neg hpos₂]

section
variable (μ₁Pos μ₁Neg : Measure X₁) (DPos DNeg : Measure X₂)
  [IsProbabilityMeasure μ₁Pos] [IsProbabilityMeasure μ₁Neg]
  [IsProbabilityMeasure DPos] [IsProbabilityMeasure DNeg]

lemma isProbabilityMeasure_featureSwapMeasure :
    IsProbabilityMeasure (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg) := by
  refine ⟨?_⟩; rw [featureSwapMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma featureSwapMeasure_real_apply {S : Set (Bool × X₁ × X₂ × X₂)}
    (hS : MeasurableSet S) :
    (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg).real S =
      (1 / 2) * (μ₁Pos.prod (DPos.prod DNeg)).real {z | (true, z) ∈ S} +
        (1 / 2) * (μ₁Neg.prod (DPos.prod DNeg)).real {z | (false, z) ∈ S} := by
  have hnt (b : Bool) (M : Measure (X₁ × (X₂ × X₂))) [IsProbabilityMeasure M] :
      (ENNReal.ofReal (1 / 2) • ((Measure.dirac b).prod M)) S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ S)
  rw [measureReal_def, featureSwapMeasure_def, add_apply, ENNReal.toReal_add (hnt true _)
    (hnt false _)]
  have hbranch (b : Bool) (M : Measure (X₁ × (X₂ × X₂))) [IsProbabilityMeasure M] :
      ((ENNReal.ofReal (1 / 2) • ((Measure.dirac b).prod M)) S).toReal =
        (1 / 2) * M.real {z | (b, z) ∈ S} := by
    rw [smul_apply, smul_eq_mul, Measure.prod_apply hS, lintegral_dirac,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← measureReal_def]; rfl
  rw [hbranch true, hbranch false]

/-- Clean accuracy $A_2 = p$ for any first-coordinate classifier $g : X_1 \to \mathrm{Bool}$. -/
theorem featureSwap_accuracy_invariant {g : X₁ → Bool} (hg : Measurable g) {p : ℝ}
    (hpPos : μ₁Pos.real {x₁ | g x₁ = true} = p) (hpNeg : μ₁Neg.real {x₁ | g x₁ = false} = p) :
    accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ g (cleanSwapState ω).1) Prod.fst = p := by
  have hS : MeasurableSet {ω : Bool × X₁ × X₂ × X₂ | g (cleanSwapState ω).1 = ω.1} :=
    measurableSet_eq_fun (hg.comp (measurable_fst.comp measurable_cleanSwapState)) measurable_fst
  rw [accuracy_def, featureSwapMeasure_real_apply μ₁Pos μ₁Neg DPos DNeg hS]
  change (1 / 2) * (μ₁Pos.prod (DPos.prod DNeg)).real {z | g z.1 = true} +
      (1 / 2) * (μ₁Neg.prod (DPos.prod DNeg)).real {z | g z.1 = false} = p
  rw [show {z : X₁ × (X₂ × X₂) | g z.1 = true} = {x₁ | g x₁ = true} ×ˢ Set.univ by ext ⟨_, _⟩; simp,
    show {z : X₁ × (X₂ × X₂) | g z.1 = false} = {x₁ | g x₁ = false} ×ˢ Set.univ by ext ⟨_, _⟩; simp,
    measureReal_prod_prod, measureReal_prod_prod, measureReal_def (μ := DPos.prod DNeg),
    measure_univ, ENNReal.toReal_one, mul_one, mul_one, hpPos, hpNeg]
  ring

/-- Corrupted-instance robustness accuracy $\tilde{A}_2 = p$ for any first-coordinate classifier
under $D_+ \leftrightarrow D_-$ tail swap. -/
theorem featureSwap_ciRobustAccuracy_invariant {g : X₁ → Bool} (hg : Measurable g) {p : ℝ}
    (hpPos : μ₁Pos.real {x₁ | g x₁ = true} = p) (hpNeg : μ₁Neg.real {x₁ | g x₁ = false} = p) :
    ciRobustAccuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ g (pertSwapState ω).1) Prod.fst = p := by
  simp only [ciRobustAccuracy_def, pertSwapState_fst, ← accuracy_def]
  exact featureSwap_accuracy_invariant μ₁Pos μ₁Neg DPos DNeg hg hpPos hpNeg

/-- Exact clean accuracy $A_1 = 1 - \frac{1}{2} p a - \frac{1}{2}(1 - p) b$ for a joint
classifier $f : X_1 \times X_2 \to \mathrm{Bool}$ in terms of conditional probabilities
`featureCondProb` when $D_-$ conditional acceptance probabilities given $g(x_1)$ agree across
$\mu_{1,+}$ and $\mu_{1,-}$. -/
theorem featureSwap_accuracy_joint {f : X₁ × X₂ → Bool} (hf : Measurable f)
    {g : X₁ → Bool} (hg : Measurable g) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hpPos : μ₁Pos.real {x₁ | g x₁ = true} = p) (hpNeg : μ₁Neg.real {x₁ | g x₁ = false} = p)
    (hcondNeg : ∀ b, featureCondProb μ₁Pos DNeg f g b = featureCondProb μ₁Neg DNeg f g b) :
    let p_pp := featureCondProb μ₁Pos DPos f g true
    let p_mp := featureCondProb μ₁Pos DPos f g false
    let p_pm := featureCondProb μ₁Pos DNeg f g true
    let p_mm := featureCondProb μ₁Pos DNeg f g false
    accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ f (cleanSwapState ω)) Prod.fst =
      1 - (1 / 2) * p * (1 - p_pp + p_mm) - (1 / 2) * (1 - p) * (1 - p_mp + p_pm) := by
  have _ := hp
  dsimp only
  have hS : MeasurableSet {ω : Bool × X₁ × X₂ × X₂ | f (cleanSwapState ω) = ω.1} :=
    measurableSet_eq_fun (hf.comp measurable_cleanSwapState) measurable_fst
  rw [accuracy_def, featureSwapMeasure_real_apply μ₁Pos μ₁Neg DPos DNeg hS]
  change (1 / 2) * (μ₁Pos.prod (DPos.prod DNeg)).real {z | f (z.1, z.2.1) = true} +
      (1 / 2) * (μ₁Neg.prod (DPos.prod DNeg)).real {z | f (z.1, z.2.2) = false} = _
  rw [prod_prod_fst_real μ₁Pos DPos DNeg hf true, prod_prod_snd_real μ₁Neg DPos DNeg hf false,
    prod_split_condProb_true μ₁Pos DPos hf hg, prod_split_condProb_false μ₁Neg DNeg hf hg,
    ← hcondNeg true, ← hcondNeg false,
    show μ₁Pos.real {x₁ | g x₁ = false} = 1 - p by rw [bool_compl_real μ₁Pos hg, hpPos],
    show μ₁Neg.real {x₁ | g x₁ = true} = 1 - p by linarith [bool_compl_real μ₁Neg hg],
    hpPos, hpNeg]
  ring

/-- Exact corrupted-instance robustness accuracy
$\tilde{A}_1 = \frac{1}{2}(1 - p) a + \frac{1}{2} p b$ under $D_+ \leftrightarrow D_-$ swap when
$D_+$ conditional acceptance probabilities given $g(x_1)$ agree across $\mu_{1,+}$ and $\mu_{1,-}$.
-/
theorem featureSwap_ciRobustAccuracy_joint {f : X₁ × X₂ → Bool} (hf : Measurable f)
    {g : X₁ → Bool} (hg : Measurable g) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hpPos : μ₁Pos.real {x₁ | g x₁ = true} = p) (hpNeg : μ₁Neg.real {x₁ | g x₁ = false} = p)
    (hcondPos : ∀ b, featureCondProb μ₁Pos DPos f g b = featureCondProb μ₁Neg DPos f g b) :
    let p_pp := featureCondProb μ₁Pos DPos f g true
    let p_mp := featureCondProb μ₁Pos DPos f g false
    let p_pm := featureCondProb μ₁Pos DNeg f g true
    let p_mm := featureCondProb μ₁Pos DNeg f g false
    ciRobustAccuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ f (pertSwapState ω)) Prod.fst =
      (1 / 2) * (1 - p) * (1 - p_pp + p_mm) + (1 / 2) * p * (1 - p_mp + p_pm) := by
  have _ := hp
  dsimp only
  have hS : MeasurableSet {ω : Bool × X₁ × X₂ × X₂ | f (pertSwapState ω) = ω.1} :=
    measurableSet_eq_fun (hf.comp measurable_pertSwapState) measurable_fst
  rw [ciRobustAccuracy_def, featureSwapMeasure_real_apply μ₁Pos μ₁Neg DPos DNeg hS]
  change (1 / 2) * (μ₁Pos.prod (DPos.prod DNeg)).real {z | f (z.1, z.2.2) = true} +
      (1 / 2) * (μ₁Neg.prod (DPos.prod DNeg)).real {z | f (z.1, z.2.1) = false} = _
  rw [prod_prod_snd_real μ₁Pos DPos DNeg hf true, prod_prod_fst_real μ₁Neg DPos DNeg hf false,
    prod_split_condProb_true μ₁Pos DNeg hf hg, prod_split_condProb_false μ₁Neg DPos hf hg,
    ← hcondPos true, ← hcondPos false,
    show μ₁Pos.real {x₁ | g x₁ = false} = 1 - p by rw [bool_compl_real μ₁Pos hg, hpPos],
    show μ₁Neg.real {x₁ | g x₁ = true} = 1 - p by linarith [bool_compl_real μ₁Neg hg],
    hpPos, hpNeg]
  ring

/-- Universal feature-swap trade-off: whenever $p > 1/2$, conditional acceptance probabilities
given $g(x_1)$ agree across $\mu_{1,+}$ and $\mu_{1,-}$, and $A_1 > A_2 = p$, necessarily
$\tilde{A}_1 < \tilde{A}_2 = p$. -/
theorem featureSwap_tradeoff_of_gt {f : X₁ × X₂ → Bool} (hf : Measurable f)
    {g : X₁ → Bool} (hg : Measurable g) {p : ℝ} (hp : 1 / 2 < p)
    (hpPos : μ₁Pos.real {x₁ | g x₁ = true} = p) (hpNeg : μ₁Neg.real {x₁ | g x₁ = false} = p)
    (hcondPos : ∀ b, featureCondProb μ₁Pos DPos f g b = featureCondProb μ₁Neg DPos f g b)
    (hcondNeg : ∀ b, featureCondProb μ₁Pos DNeg f g b = featureCondProb μ₁Neg DNeg f g b)
    (hgt : accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ g (cleanSwapState ω).1) Prod.fst <
      accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ f (cleanSwapState ω)) Prod.fst) :
    HasAccuracyRobustnessTradeoff (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ g (cleanSwapState ω).1) (fun ω ↦ g (pertSwapState ω).1)
      (fun ω ↦ f (cleanSwapState ω)) (fun ω ↦ f (pertSwapState ω)) Prod.fst := by
  have _ := isProbabilityMeasure_featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg
  have hA1_le : accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ f (cleanSwapState ω)) Prod.fst ≤ 1 := (accuracy_mem_Icc _ _ _).2
  have hA2_eq := featureSwap_accuracy_invariant μ₁Pos μ₁Neg DPos DNeg hg hpPos hpNeg
  have hpIoo : p ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  refine ⟨hgt, ?_⟩
  rw [featureSwap_ciRobustAccuracy_joint μ₁Pos μ₁Neg DPos DNeg hf hg hpIoo hpPos hpNeg hcondPos,
    featureSwap_ciRobustAccuracy_invariant μ₁Pos μ₁Neg DPos DNeg hg hpPos hpNeg]
  rw [hA2_eq,
    featureSwap_accuracy_joint μ₁Pos μ₁Neg DPos DNeg hf hg hpIoo hpPos hpNeg hcondNeg] at hgt
  exact featureSwap_algebraic_tradeoff hp
    (featureCondProb_mem_Icc μ₁Pos DPos f g true)
    (featureCondProb_mem_Icc μ₁Pos DPos f g false)
    (featureCondProb_mem_Icc μ₁Pos DNeg f g true)
    (featureCondProb_mem_Icc μ₁Pos DNeg f g false) hgt

/-- Specialization of `featureSwap_tradeoff_of_gt` when $g : X_1 \to \mathrm{Bool}$ is injective:
conditional-probability agreement holds automatically without extra binders. -/
theorem featureSwap_tradeoff_of_injective {f : X₁ × X₂ → Bool} (hf : Measurable f)
    {g : X₁ → Bool} (hg : Measurable g) (hinj : Function.Injective g) {p : ℝ} (hp : 1 / 2 < p)
    (hpPos : μ₁Pos.real {x₁ | g x₁ = true} = p) (hpNeg : μ₁Neg.real {x₁ | g x₁ = false} = p)
    (hgt : accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ g (cleanSwapState ω).1) Prod.fst <
      accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ f (cleanSwapState ω)) Prod.fst) :
    HasAccuracyRobustnessTradeoff (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ g (cleanSwapState ω).1) (fun ω ↦ g (pertSwapState ω).1)
      (fun ω ↦ f (cleanSwapState ω)) (fun ω ↦ f (pertSwapState ω)) Prod.fst := by
  have _ := isProbabilityMeasure_featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg
  have hA1_le : accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ f (cleanSwapState ω)) Prod.fst ≤ 1 := (accuracy_mem_Icc _ _ _).2
  have hA2_eq := featureSwap_accuracy_invariant μ₁Pos μ₁Neg DPos DNeg hg hpPos hpNeg
  have hpIoo : p ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  exact featureSwap_tradeoff_of_gt μ₁Pos μ₁Neg DPos DNeg hf hg hp hpPos hpNeg
    (featureCondProb_eq_of_injective μ₁Pos μ₁Neg DPos hf hg hinj hpIoo hpPos hpNeg)
    (featureCondProb_eq_of_injective μ₁Pos μ₁Neg DNeg hf hg hinj hpIoo hpPos hpNeg) hgt

end

/-- Binder-free binary-first-feature specialization ($X_1 = \mathrm{Bool}$, $g = \mathrm{id}$):
whenever $p > 1/2$ and $A_1 > A_2 = p$, necessarily $\tilde{A}_1 < \tilde{A}_2 = p$. -/
theorem featureSwap_tradeoff_of_bool (μ₁Pos μ₁Neg : Measure Bool) (DPos DNeg : Measure X₂)
    [IsProbabilityMeasure μ₁Pos] [IsProbabilityMeasure μ₁Neg]
    [IsProbabilityMeasure DPos] [IsProbabilityMeasure DNeg]
    {f : Bool × X₂ → Bool} (hf : Measurable f) {p : ℝ} (hp : 1 / 2 < p)
    (hpPos : μ₁Pos.real {x₁ | x₁ = true} = p) (hpNeg : μ₁Neg.real {x₁ | x₁ = false} = p)
    (hgt : accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ (cleanSwapState ω).1) Prod.fst <
      accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ f (cleanSwapState ω)) Prod.fst) :
    HasAccuracyRobustnessTradeoff (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ (cleanSwapState ω).1) (fun ω ↦ (pertSwapState ω).1)
      (fun ω ↦ f (cleanSwapState ω)) (fun ω ↦ f (pertSwapState ω)) Prod.fst :=
  featureSwap_tradeoff_of_injective μ₁Pos μ₁Neg DPos DNeg hf measurable_id Function.injective_id
    hp hpPos hpNeg hgt

/-- Counterexample showing necessity of conditional-probability agreement across $\mu_{1,+}$ and
$\mu_{1,-}$ in Example 2: on `X₁ = Fin 4`, `X₂ = Unit`, $p = 3 / 4 > 1 / 2$, when $\mu_{1,+}$ and
$\mu_{1,-}$ have disjoint supports within $\{g = \mathrm{true}\}$ and $\{g = \mathrm{false}\}$,
$f(x_1, y)$ reads the class from $x_1$ and achieves $A_1 = \tilde{A}_1 = 1 > 3 / 4 = A_2 =
\tilde{A}_2$. -/
theorem counterexample_example2_without_condProb :
    ∃ (μ₁Pos μ₁Neg : Measure (Fin 4)) (DPos DNeg : Measure Unit)
      (_ : IsProbabilityMeasure μ₁Pos) (_ : IsProbabilityMeasure μ₁Neg)
      (_ : IsProbabilityMeasure DPos) (_ : IsProbabilityMeasure DNeg)
      (f : Fin 4 × Unit → Bool) (g : Fin 4 → Bool),
      Measurable f ∧ Measurable g ∧
      μ₁Pos.real {x₁ | g x₁ = true} = 3 / 4 ∧
      μ₁Neg.real {x₁ | g x₁ = false} = 3 / 4 ∧
      accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ g (cleanSwapState ω).1) Prod.fst = 3 / 4 ∧
      accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ f (cleanSwapState ω)) Prod.fst = 1 ∧
      ciRobustAccuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ f (pertSwapState ω)) Prod.fst = 1 ∧
      ¬ HasAccuracyRobustnessTradeoff (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ g (cleanSwapState ω).1) (fun ω ↦ g (pertSwapState ω).1)
        (fun ω ↦ f (cleanSwapState ω)) (fun ω ↦ f (pertSwapState ω)) Prod.fst := by
  let μ₁Pos : Measure (Fin 4) :=
    ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 2
  let μ₁Neg : Measure (Fin 4) :=
    ENNReal.ofReal (1 / 4) • Measure.dirac 1 + ENNReal.ofReal (3 / 4) • Measure.dirac 3
  have : IsProbabilityMeasure μ₁Pos := ⟨by
    simp only [μ₁Pos, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have : IsProbabilityMeasure μ₁Neg := ⟨by
    simp only [μ₁Neg, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let D : Measure Unit := Measure.dirac ()
  let g : Fin 4 → Bool := ![true, true, false, false]
  let f : Fin 4 × Unit → Bool := fun z ↦ decide (z.1 = 0 ∨ z.1 = 2)
  have hreal_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (M₁ M₂ : Measure (Fin 4)) [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
      (s : Set (Fin 4)) :
      (ENNReal.ofReal a • M₁ + ENNReal.ofReal b • M₂).real s = a * M₁.real s + b * M₂.real s := by
    rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb, ← measureReal_def, ← measureReal_def]
  have hdirac_real (k : Fin 4) (s : Set (Fin 4)) [DecidablePred (· ∈ s)] :
      (Measure.dirac k).real s = if k ∈ s then 1 else 0 := by
    rw [measureReal_def, Measure.dirac_apply' k .of_discrete]
    by_cases hk : k ∈ s <;> simp [hk]
  have hpPos : μ₁Pos.real {x₁ | g x₁ = true} = 3 / 4 := by
    dsimp only [μ₁Pos]
    rw [hreal_sum _ _ (by norm_num) (by norm_num), hdirac_real, hdirac_real]
    simp [g]
  have hpNeg : μ₁Neg.real {x₁ | g x₁ = false} = 3 / 4 := by
    dsimp only [μ₁Neg]
    rw [hreal_sum _ _ (by norm_num) (by norm_num), hdirac_real, hdirac_real]
    simp [g]
  have hfPos : (μ₁Pos.prod D).real {z : Fin 4 × Unit | f z = true} = 1 := by
    have heq : {z : Fin 4 × Unit | f z = true} = ({0, 2} : Set (Fin 4)) ×ˢ Set.univ := by
      ext ⟨i, ⟨⟩⟩; fin_cases i <;> simp [f]
    rw [heq, measureReal_prod_prod, measureReal_def (μ := D), measure_univ, ENNReal.toReal_one,
      mul_one]
    dsimp only [μ₁Pos]
    rw [hreal_sum _ _ (by norm_num) (by norm_num), hdirac_real, hdirac_real]
    simp; norm_num
  have hfNeg : (μ₁Neg.prod D).real {z : Fin 4 × Unit | f z = false} = 1 := by
    have heq : {z : Fin 4 × Unit | f z = false} = ({1, 3} : Set (Fin 4)) ×ˢ Set.univ := by
      ext ⟨i, ⟨⟩⟩; fin_cases i <;> simp [f]
    rw [heq, measureReal_prod_prod, measureReal_def (μ := D), measure_univ, ENNReal.toReal_one,
      mul_one]
    dsimp only [μ₁Neg]
    rw [hreal_sum _ _ (by norm_num) (by norm_num), hdirac_real, hdirac_real]
    simp; norm_num
  have hA2 := featureSwap_accuracy_invariant μ₁Pos μ₁Neg D D .of_discrete hpPos hpNeg
  have hR2 := featureSwap_ciRobustAccuracy_invariant μ₁Pos μ₁Neg D D .of_discrete hpPos hpNeg
  have hS1 : MeasurableSet {ω : Bool × Fin 4 × Unit × Unit | f (cleanSwapState ω) = ω.1} :=
    measurableSet_eq_fun ((Measurable.of_discrete (f := f)).comp measurable_cleanSwapState)
      measurable_fst
  have hS2 : MeasurableSet {ω : Bool × Fin 4 × Unit × Unit | f (pertSwapState ω) = ω.1} :=
    measurableSet_eq_fun ((Measurable.of_discrete (f := f)).comp measurable_pertSwapState)
      measurable_fst
  have hA1 : accuracy (featureSwapMeasure μ₁Pos μ₁Neg D D)
      (fun ω ↦ f (cleanSwapState ω)) Prod.fst = 1 := by
    rw [accuracy_def, featureSwapMeasure_real_apply μ₁Pos μ₁Neg D D hS1]
    change (1 / 2) * (μ₁Pos.prod (D.prod D)).real {z | f (z.1, z.2.1) = true} +
        (1 / 2) * (μ₁Neg.prod (D.prod D)).real {z | f (z.1, z.2.2) = false} = 1
    rw [prod_prod_fst_real μ₁Pos D D .of_discrete true,
      prod_prod_snd_real μ₁Neg D D .of_discrete false, hfPos, hfNeg]; norm_num
  have hR1 : ciRobustAccuracy (featureSwapMeasure μ₁Pos μ₁Neg D D)
      (fun ω ↦ f (pertSwapState ω)) Prod.fst = 1 := by
    rw [ciRobustAccuracy_def, featureSwapMeasure_real_apply μ₁Pos μ₁Neg D D hS2]
    change (1 / 2) * (μ₁Pos.prod (D.prod D)).real {z | f (z.1, z.2.2) = true} +
        (1 / 2) * (μ₁Neg.prod (D.prod D)).real {z | f (z.1, z.2.1) = false} = 1
    rw [prod_prod_snd_real μ₁Pos D D .of_discrete true,
      prod_prod_fst_real μ₁Neg D D .of_discrete false, hfPos, hfNeg]; norm_num
  refine ⟨μ₁Pos, μ₁Neg, D, D, inferInstance, inferInstance, inferInstance, inferInstance,
    f, g, .of_discrete, .of_discrete, hpPos, hpNeg, hA2, hA1, hR1, ?_⟩
  rw [hasAccuracyRobustnessTradeoff_iff, hR1, hR2]
  intro h; linarith [h.2]

end MeasurableFeatureSwap

end FeatureSwapExample

end Papers.arxiv_2602_15079
