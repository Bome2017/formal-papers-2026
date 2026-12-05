module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Bell, Timothy Johnston, Antoine
   Luciano, Christian P Robert, "Bayesian Adversarial Privacy", arXiv:2603.04199 (v2),
   https://arxiv.org/abs/2603.04199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04199.GaussianAdvancedCases
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Bayesian Adversarial Privacy: Multiple Eves, Max-Adversary MC, and Posterior/Synthetic Equivalence

Formalizes three components of the Gaussian benchmark in `arXiv:2603.04199v2` under standard
Lean axioms:

1. **Section S8 (Case 7: Multiple Eves)** (`supp_body.tex:957-1028`,
`sections/gaussian_example_v5.tex:24, 111, 245`):
   `gaussEveMultiLoss`, `gaussMultiEveCellProb`, `gaussMultiEveMinProb`,
   `gaussMultiEveOptAction`, `gaussMultiEveBayesRule`, `gaussMultiEve_isArgminEstimator`,
   `gaussMultiEve_eveBayesRiskReal_eq_integral`, `gaussMultiEve_eveBayesRiskReal_bounds`,
   `gaussFull_eveMultiBayesRiskReal`, nested-event degeneracy for $c_2 \le c_1$, strict positivity
   for $n \ge 2$ and $c_1 < c_2$, and mean/deviation residual-integral cell formulas for general,
   Gaussian, null, noisy-mean, and one-bit (truncated-normal) releases.
2. **Section S5 (Case 4: Monte Carlo $D$-Estimator)** (`supp_body.tex:626-647`):
   `gaussNoisyMean_eveMaxBayesRiskReal_eq_cdf_integral`, `gaussNoisyMeanMaxMcProb`, and
   `gaussMcNoisyMeanMaxRisk` with $[0, 1]$ and $[0, 1/2]$ bounds.
3. **Posterior Sample and Synthetic Data Equivalence** (Section 5,
   `sections/gaussian_example_v5.tex:90`):
   `gaussPostSampleKernel`, `gaussPostSampleNoise`, `gaussSyntheticKernel`, `gaussSyntheticNoise`,
   mutual Blackwell equivalence with `gaussNoisyMeanKernel`, and exact equality of Bob's, Eve's
   (mean, max, multiple-Eve), and Alice's Bayes risks.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Function TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Matrix

namespace Papers.arxiv_2603_04199

/-! ### Internal Helpers -/

section PrivateHelpers

private lemma nnreal_mk_ne_zero {v : ℝ} (hv : 0 < v) : NNReal.mk v hv.le ≠ 0 :=
  fun h ↦ hv.ne' (congrArg NNReal.toReal h)
private lemma measurable_finMax_lp {n : ℕ} (hn : 0 < n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) := by
  have h : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ s.sup' hs x.ofLp) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
    | cons i t hi ht ih =>
      rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (Finset.cons i t hi).sup' _ x.ofLp) =
        fun x ↦ max (x i) (t.sup' ht x.ofLp) from funext fun x ↦ Finset.sup'_cons ..]
      exact (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i).max ih
  exact h Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
private lemma finMax_le_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x ≤ c ↔ ∀ i : Fin n, x i ≤ c :=
  ⟨fun h i ↦ (Finset.le_sup' x (Finset.mem_univ i)).trans h,
   fun h ↦ Finset.sup'_le _ _ fun _ _ ↦ h _⟩
private lemma sampleMean_le_finMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    sampleMean x ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  rw [sampleMean_apply, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  calc ∑ i : Fin n, x i
      ≤ ∑ _i : Fin n, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x :=
        Finset.sum_le_sum fun i _ ↦ Finset.le_sup' x (Finset.mem_univ i)
    _ = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x * (n : ℝ) := by simp [mul_comm]
private lemma finMax_add_const {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) (u : ℝ) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ r i + u) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r + u :=
  le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ add_le_add (Finset.le_sup' r (Finset.mem_univ i)) le_rfl)
    (by rw [← le_sub_iff_add_le]; exact Finset.sup'_le _ _ fun i _ ↦
      le_sub_iff_add_le.mpr (Finset.le_sup' (fun j ↦ r j + u) (Finset.mem_univ i)))
private lemma sampleMean_add_const {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) (u : ℝ) :
    sampleMean (fun i ↦ r i + u) = sampleMean r + u := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [sampleMean_apply, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; field_simp [hn_ne]
private lemma toReal_lintegral_prob_eq_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ a, f a ≤ 1) :
    (∫⁻ a, f a ∂μ).toReal = ∫ a, (f a).toReal ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    hf.ennreal_toReal.aestronglyMeasurable]
  exact congrArg ENNReal.toReal <| lintegral_congr fun a ↦
    (ENNReal.ofReal_toReal ((h1 a).trans_lt ENNReal.one_lt_top).ne).symm
private lemma measureReal_Ioc_eq_cdf_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) : μ.real (Set.Ioc a b) = cdf μ b - cdf μ a := by
  rw [cdf_eq_real, cdf_eq_real]
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1
  have hadd : μ.real (Set.Iic b) = μ.real (Set.Iic a) + μ.real (Set.Ioc a b) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hab, measureReal_union hdisj measurableSet_Ioc]
  linarith
private lemma measureReal_Ioi_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    μ.real (Set.Ioi a) = 1 - cdf μ a := by
  rw [cdf_eq_real, show Set.Ioi a = (Set.Iic a)ᶜ by ext x; simp,
    probReal_compl_eq_one_sub measurableSet_Iic]
private lemma ae_sampleMean_eq_zero_gaussResidualLaw {n : ℕ} (hn : 0 < n) :
    ∀ᵐ r ∂(gaussResidualLaw n), sampleMean r.ofLp = 0 := by
  rw [ae_iff]
  have h0 : ((gaussResidualLaw n).map (fun r : EuclideanSpace ℝ (Fin n) ↦ sampleMean r.ofLp))
      ({(0 : ℝ)}ᶜ) = 0 := by
    rw [gaussResidualLaw_map_sampleMean hn,
      Measure.dirac_apply' _ (measurableSet_singleton 0).compl]; simp
  rwa [Measure.map_apply (measurable_sampleMean_euclidean n)
    (measurableSet_singleton 0).compl] at h0
private lemma nullRelease_comp_prob {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : nullRelease X ∘ₘ μ = Measure.dirac () := by
  ext s hs; simp [nullRelease_def]
private lemma nullRelease_dataPosterior {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (p : Kernel Θ X) [IsMarkovKernel p]
    (π : Measure Θ) [IsProbabilityMeasure π] : dataPosterior p (nullRelease X) π () = p ∘ₘ π := by
  have hcomp : nullRelease X ∘ₘ p ∘ₘ π = Measure.dirac () := nullRelease_comp_prob (p ∘ₘ π)
  have hcp : (nullRelease X ∘ₘ p ∘ₘ π) ⊗ₘ Kernel.const Unit (p ∘ₘ π) =
      ((p ∘ₘ π) ⊗ₘ nullRelease X).map Prod.swap := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
      Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs, hcomp]
    simp only [Kernel.const_apply, nullRelease_apply, lintegral_const,
      Measure.restrict_apply_univ, Measure.dirac_apply' () hs, mul_comm]
  have hae : ∀ᵐ u ∂(Measure.dirac ()),
      Kernel.const Unit (p ∘ₘ π) u = ((nullRelease X)†(p ∘ₘ π)) u :=
    hcomp ▸ ae_eq_posterior_of_compProd_eq hcp
  rw [ae_dirac_iff (by simp)] at hae; rw [dataPosterior_apply]; exact hae.symm
private lemma posterior_ae_eq_of_kernel_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α] (μ : Measure α) [IsFiniteMeasure μ]
    {κ₁ κ₂ : Kernel α β} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (hκ : κ₁ = κ₂)
    {f : β → Measure α} (h : ∀ᵐ b ∂(κ₁ ∘ₘ μ), (κ₁†μ) b = f b) :
    ∀ᵐ b ∂(κ₂ ∘ₘ μ), (κ₂†μ) b = f b := hκ ▸ h
private lemma bind_gaussianReal_affine (m₁ : ℝ) (v₁ : ℝ≥0) (c b : ℝ) (v₂ : ℝ≥0) :
    (gaussianReal m₁ v₁).bind (fun θ ↦ gaussianReal (c + b * θ) v₂) =
      gaussianReal (c + b * m₁) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₁ + v₂) := by
  have hconv : ((gaussianReal m₁ v₁).map (fun θ ↦ c + b * θ)) ∗ gaussianReal 0 v₂ =
      gaussianReal (c + b * m₁) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₁ + v₂) := by
    rw [gaussianReal_map_const_add_const_mul, gaussianReal_conv_gaussianReal, add_zero]
  rw [← hconv]; ext s hs
  have hmeas_g : Measurable (fun θ : ℝ ↦ gaussianReal (c + b * θ) v₂) :=
    measurable_gaussianReal.comp
      ((by fun_prop : Measurable fun θ : ℝ ↦ c + b * θ).prodMk measurable_const)
  rw [Measure.bind_apply hs hmeas_g.aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (hs.preimage measurable_add),
    lintegral_map (measurable_measure_prodMk_left (hs.preimage measurable_add)) (by fun_prop)]
  refine lintegral_congr fun θ ↦ ?_
  rw [show gaussianReal (c + b * θ) v₂ = (gaussianReal 0 v₂).map (fun x ↦ c + b * θ + x) by
    rw [gaussianReal_map_const_add, zero_add], Measure.map_apply (measurable_const_add _) hs]; rfl
private lemma integral_bool_eq_add (ν : Measure Bool) [IsFiniteMeasure ν] (f : Bool → ℝ) :
    ∫ j : Bool, f j ∂ν = ν.real {false} * f false + ν.real {true} * f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, add_comm]; simp [smul_eq_mul]
private lemma isBlackwellEquivalent_risks_eq {Θ X H₁ H₂ D_B D_E : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H₁] [MeasurableSpace H₂]
    [MeasurableSpace D_B] [MeasurableSpace D_E] (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) {q₁ : Kernel X H₁} {q₂ : Kernel X H₂} (hEq : IsBlackwellEquivalent q₁ q₂)
    (π : Measure Θ) (lam : ℝ) :
    bobBayesRiskReal L_B p q₁ π = bobBayesRiskReal L_B p q₂ π ∧
    eveBayesRiskReal L_E p q₁ π = eveBayesRiskReal L_E p q₂ π ∧
    aliceBayesRiskReal L_B L_E p q₁ lam π = aliceBayesRiskReal L_B L_E p q₂ lam π := by
  have hcomp : IsBlackwellEquivalent (q₁ ∘ₖ p) (q₂ ∘ₖ p) := by
    rw [isBlackwellEquivalent_iff] at hEq ⊢
    obtain ⟨M₁, hM₁, hq₂⟩ := isBlackwellSufficient_iff.mp hEq.1
    obtain ⟨M₂, hM₂, hq₁⟩ := isBlackwellSufficient_iff.mp hEq.2
    exact ⟨isBlackwellSufficient_iff.mpr ⟨M₁, hM₁, by rw [hq₂, Kernel.comp_assoc]⟩,
      isBlackwellSufficient_iff.mpr ⟨M₂, hM₂, by rw [hq₁, Kernel.comp_assoc]⟩⟩
  have hB : bobBayesRiskReal L_B p q₁ π = bobBayesRiskReal L_B p q₂ π := by
    rw [bobBayesRiskReal_def, bobBayesRiskReal_def, hcomp.bayesRisk_eq]
  have hE : eveBayesRiskReal L_E p q₁ π = eveBayesRiskReal L_E p q₂ π := by
    rw [eveBayesRiskReal_def, eveBayesRiskReal_def, hEq.bayesRisk_eq]
  exact ⟨hB, hE, by rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, hB, hE]⟩

end PrivateHelpers

/-! ### Part 1: Section S8 (Case 7) — Multiple Eves (`supp_body.tex:957-1028`) -/

section Case7MultipleEves

/-- Multiple-Eve minimum loss combining the mean adversary ($T_1 = \mathbf{1}\{\bar X > c_1\}$)
and the maximum adversary ($T_2 = \mathbf{1}\{\max_i X_i > c_2\}$) (`supp_body.tex:962`):
$L_E(x, (d_1, d_2)) = \min(L_E^{\mathrm{mean}}(x, d_1), L_E^{\max}(x, d_2))$. -/
def gaussEveMultiLoss {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (d : Bool × Bool) : ℝ :=
  min (gaussEveMeanLoss c₁ x d.1) (gaussEveMaxLoss hn c₂ x d.2)
lemma gaussEveMultiLoss_def {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) :
    gaussEveMultiLoss hn c₁ c₂ =
      fun x d ↦ min (gaussEveMeanLoss c₁ x d.1) (gaussEveMaxLoss hn c₂ x d.2) := by rfl
@[simp] lemma gaussEveMultiLoss_apply {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : Bool × Bool) :
    gaussEveMultiLoss hn c₁ c₂ x d =
      min (gaussEveMeanLoss c₁ x d.1) (gaussEveMaxLoss hn c₂ x d.2) := by rfl
lemma gaussEveMultiLoss_nonneg {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : Bool × Bool) : 0 ≤ gaussEveMultiLoss hn c₁ c₂ x d := by
  rw [gaussEveMultiLoss_apply, gaussEveMeanLoss_def, gaussEveMaxLoss_def]
  exact le_min (binaryZeroOneLoss_nonneg _ _) (binaryZeroOneLoss_nonneg _ _)
lemma gaussEveMultiLoss_le_one {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : Bool × Bool) : gaussEveMultiLoss hn c₁ c₂ x d ≤ 1 := by
  rw [gaussEveMultiLoss_apply, gaussEveMeanLoss_def]
  exact (min_le_left _ _).trans (binaryZeroOneLoss_le_one _ _)
lemma measurable_gaussEveMultiLoss {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) :
    Measurable (uncurry (gaussEveMultiLoss hn c₁ c₂)) :=
  ((measurable_gaussEveMeanLoss (n := n) c₁).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).min
    ((measurable_gaussEveMaxLoss hn c₂).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
private lemma gaussEveMultiLoss_eq_indicator {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : Bool × Bool) :
    gaussEveMultiLoss hn c₁ c₂ x d =
      {y : EuclideanSpace ℝ (Fin n) |
        decide (c₁ < sampleMean y.ofLp) = !d.1 ∧
        decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ y.ofLp) = !d.2}.indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  rw [gaussEveMultiLoss_apply, gaussEveMeanLoss_def, gaussEveMaxLoss_def,
    binaryZeroOneLoss_def, binaryZeroOneLoss_def]
  rcases d with ⟨d₁, d₂⟩
  cases h1 : decide (c₁ < sampleMean x.ofLp) <;>
    cases h2 : decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) <;>
    cases d₁ <;> cases d₂ <;>
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, h1, h2,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      false_and, ite_true, ite_false, min_self, min_eq_left zero_le_one, min_eq_right zero_le_one]
private lemma measurableSet_multiEveCell {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) (t : Bool × Bool) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
      decide (c₁ < sampleMean x.ofLp) = t.1 ∧
      decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) = t.2} :=
  ((measurable_decide_lt (measurable_sampleMean_euclidean n) c₁)
      (measurableSet_singleton t.1)).inter
    ((measurable_decide_lt (measurable_finMax_lp hn) c₂) (measurableSet_singleton t.2))

/-- Joint-cell probability $P_{t_1 t_2}(\nu) = \nu(T_1 = t_1, T_2 = t_2)$
(`supp_body.tex:968`). -/
def gaussMultiEveCellProb {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (t : Bool × Bool) : ℝ :=
  ν.real {x | decide (c₁ < sampleMean x.ofLp) = t.1 ∧
    decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) = t.2}
lemma gaussMultiEveCellProb_def {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) :
    gaussMultiEveCellProb hn c₁ c₂ = fun ν t ↦
      ν.real {x | decide (c₁ < sampleMean x.ofLp) = t.1 ∧
        decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) = t.2} := by rfl
@[simp] lemma gaussMultiEveCellProb_apply {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (t : Bool × Bool) :
    gaussMultiEveCellProb hn c₁ c₂ ν t =
      ν.real {x | decide (c₁ < sampleMean x.ofLp) = t.1 ∧
        decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) = t.2} := by rfl
lemma gaussMultiEveCellProb_nonneg {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (t : Bool × Bool) :
    0 ≤ gaussMultiEveCellProb hn c₁ c₂ ν t := by
  rw [gaussMultiEveCellProb_apply]; exact measureReal_nonneg

/-- The four joint-cell probabilities sum to $1$ for any probability measure $\nu$. -/
theorem sum_gaussMultiEveCellProb {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν] :
    ∑ t : Bool × Bool, gaussMultiEveCellProb hn c₁ c₂ ν t = 1 := by
  let T : EuclideanSpace ℝ (Fin n) → Bool × Bool := fun x ↦
    (decide (c₁ < sampleMean x.ofLp),
     decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp))
  have hT : Measurable T :=
    (measurable_decide_lt (measurable_sampleMean_euclidean n) c₁).prodMk
      (measurable_decide_lt (measurable_finMax_lp hn) c₂)
  have hcell : ∀ t : Bool × Bool, gaussMultiEveCellProb hn c₁ c₂ ν t = (ν.map T).real {t} :=
    fun t ↦ by
      rw [gaussMultiEveCellProb_apply, map_measureReal_apply hT (measurableSet_singleton t)]
      congr 1; ext x; simp [T, Prod.ext_iff]
  simp_rw [hcell]
  rw [← measureReal_biUnion_finset (s := Finset.univ)
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun b _ ↦ measurableSet_singleton b),
    show (⋃ b ∈ (Finset.univ : Finset (Bool × Bool)), ({b} : Set (Bool × Bool))) = Set.univ by
      ext t; simp,
    map_measureReal_apply hT MeasurableSet.univ, Set.preimage_univ, probReal_univ]

/-- Smallest of the four joint-cell probabilities:
$\min_{t_1, t_2 \in \{0, 1\}} P_{t_1 t_2}(\nu)$ (`supp_body.tex:966`). -/
def gaussMultiEveMinProb {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  min (min (gaussMultiEveCellProb hn c₁ c₂ ν (false, false))
        (gaussMultiEveCellProb hn c₁ c₂ ν (false, true)))
    (min (gaussMultiEveCellProb hn c₁ c₂ ν (true, false))
      (gaussMultiEveCellProb hn c₁ c₂ ν (true, true)))
lemma gaussMultiEveMinProb_def {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    gaussMultiEveMinProb hn c₁ c₂ ν =
      min (min (gaussMultiEveCellProb hn c₁ c₂ ν (false, false))
            (gaussMultiEveCellProb hn c₁ c₂ ν (false, true)))
        (min (gaussMultiEveCellProb hn c₁ c₂ ν (true, false))
          (gaussMultiEveCellProb hn c₁ c₂ ν (true, true))) := by rfl
lemma gaussMultiEveMinProb_le {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (t : Bool × Bool) :
    gaussMultiEveMinProb hn c₁ c₂ ν ≤ gaussMultiEveCellProb hn c₁ c₂ ν t := by
  rw [gaussMultiEveMinProb_def]
  rcases t with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
lemma gaussMultiEveMinProb_nonneg {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : 0 ≤ gaussMultiEveMinProb hn c₁ c₂ ν := by
  rw [gaussMultiEveMinProb_def]
  exact le_min
    (le_min (gaussMultiEveCellProb_nonneg hn c₁ c₂ ν _) (gaussMultiEveCellProb_nonneg hn c₁ c₂ ν _))
    (le_min (gaussMultiEveCellProb_nonneg hn c₁ c₂ ν _) (gaussMultiEveCellProb_nonneg hn c₁ c₂ ν _))
lemma gaussMultiEveMinProb_le_quarter {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν] :
    gaussMultiEveMinProb hn c₁ c₂ ν ≤ 1 / 4 := by
  have hsum := sum_gaussMultiEveCellProb hn c₁ c₂ ν
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hsum
  linarith [gaussMultiEveMinProb_le hn c₁ c₂ ν (false, false),
    gaussMultiEveMinProb_le hn c₁ c₂ ν (false, true),
    gaussMultiEveMinProb_le hn c₁ c₂ ν (true, false),
    gaussMultiEveMinProb_le hn c₁ c₂ ν (true, true)]

/-- Explicit Bayes-optimal multiple-Eve action choosing $(!t_1, !t_2)$ where $(t_1, t_2)$
minimizes the joint-cell probability `gaussMultiEveCellProb` (`supp_body.tex:962`). -/
def gaussMultiEveOptAction {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : Bool × Bool :=
  let p00 := gaussMultiEveCellProb hn c₁ c₂ ν (false, false)
  let p01 := gaussMultiEveCellProb hn c₁ c₂ ν (false, true)
  let p10 := gaussMultiEveCellProb hn c₁ c₂ ν (true, false)
  let p11 := gaussMultiEveCellProb hn c₁ c₂ ν (true, true)
  if min p00 p01 ≤ min p10 p11 then
    if p00 ≤ p01 then (true, true) else (true, false)
  else if p10 ≤ p11 then (false, true) else (false, false)
lemma gaussMultiEveCellProb_compl_optAction {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    gaussMultiEveCellProb hn c₁ c₂ ν
        (!(gaussMultiEveOptAction hn c₁ c₂ ν).1, !(gaussMultiEveOptAction hn c₁ c₂ ν).2) =
      gaussMultiEveMinProb hn c₁ c₂ ν := by
  dsimp only [gaussMultiEveOptAction]; rw [gaussMultiEveMinProb_def]
  split_ifs with h1 h2 h3
  · rw [min_eq_left h1, min_eq_left h2]; rfl
  · rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)]; rfl
  · rw [min_eq_right (le_of_not_ge h1), min_eq_left h3]; rfl
  · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h3)]; rfl

/-- Posterior Bayes-optimal decision rule for the multiple-Eve adversary. -/
def gaussMultiEveBayesRule {H : Type*} [MeasurableSpace H] {n : ℕ} (hn : 0 < n)
    (σ₀ c₁ c₂ : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] (η : H) :
    Bool × Bool :=
  gaussMultiEveOptAction hn c₁ c₂ (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η)
lemma measurable_gaussMultiEveBayesRule {H : Type*} [MeasurableSpace H] {n : ℕ} (hn : 0 < n)
    (σ₀ c₁ c₂ : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    Measurable (gaussMultiEveBayesRule hn σ₀ c₁ c₂ q) := by
  have hcell : ∀ t : Bool × Bool, Measurable (fun η : H ↦
      gaussMultiEveCellProb hn c₁ c₂
        (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η) t) := fun t ↦
    (Kernel.measurable_coe (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀))
      (measurableSet_multiEveCell hn c₁ c₂ t)).ennreal_toReal
  have hm00 := hcell (false, false); have hm01 := hcell (false, true)
  have hm10 := hcell (true, false); have hm11 := hcell (true, true)
  unfold gaussMultiEveBayesRule gaussMultiEveOptAction
  exact Measurable.ite (measurableSet_le (hm00.min hm01) (hm10.min hm11))
    (Measurable.ite (measurableSet_le hm00 hm01) measurable_const measurable_const)
    (Measurable.ite (measurableSet_le hm10 hm11) measurable_const measurable_const)
private lemma integral_gaussEveMultiLoss {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (d : Bool × Bool) :
    ∫ x, gaussEveMultiLoss hn c₁ c₂ x d ∂ν = gaussMultiEveCellProb hn c₁ c₂ ν (!d.1, !d.2) := by
  simp_rw [gaussEveMultiLoss_eq_indicator hn c₁ c₂]
  rw [integral_indicator_one (measurableSet_multiEveCell hn c₁ c₂ (!d.1, !d.2)),
    gaussMultiEveCellProb_apply]

private lemma lintegral_ofReal_gaussEveMultiLoss {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] (d : Bool × Bool) :
    ∫⁻ x, ENNReal.ofReal (gaussEveMultiLoss hn c₁ c₂ x d) ∂ν =
      ENNReal.ofReal (gaussMultiEveCellProb hn c₁ c₂ ν (!d.1, !d.2)) := by
  rw [← integral_gaussEveMultiLoss hn c₁ c₂ ν d]
  exact (ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ gaussEveMultiLoss hn c₁ c₂ x d)
    (Integrable.of_bound ((measurable_gaussEveMultiLoss hn c₁ c₂).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (gaussEveMultiLoss_nonneg hn c₁ c₂ x d)]
        exact gaussEveMultiLoss_le_one hn c₁ c₂ x d))
    (ae_of_all _ fun x ↦ gaussEveMultiLoss_nonneg hn c₁ c₂ x d)).symm

/-- Posterior risk of action $d = (d_1, d_2)$ under the multiple-Eve loss equals the probability
of the complementary joint cell $(!d_1, !d_2)$ (`supp_body.tex:962`). -/
theorem gaussMultiEve_evePostRisk {H : Type*} [MeasurableSpace H] {n : ℕ} (hn : 0 < n)
    (σ₀ c₁ c₂ : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q]
    (η : H) (d : Bool × Bool) :
    evePostRisk (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) q (gaussPrior σ₀) η d =
      gaussMultiEveCellProb hn c₁ c₂
        (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η) (!d.1, !d.2) := by
  rw [evePostRisk_def]; exact integral_gaussEveMultiLoss hn c₁ c₂ _ d

/-- `gaussMultiEveBayesRule` is Bayes-optimal (`IsArgminEstimator`) for the multiple-Eve loss
(`supp_body.tex:962-970`). -/
theorem gaussMultiEve_isArgminEstimator {H : Type*} [MeasurableSpace H] {n : ℕ} (hn : 0 < n)
    (σ₀ c₁ c₂ : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (gaussEveMultiLoss hn c₁ c₂ x d))
      q (gaussDataKernel n ∘ₘ gaussPrior σ₀) (gaussMultiEveBayesRule hn σ₀ c₁ c₂ q) where
  measurable := measurable_gaussMultiEveBayesRule hn σ₀ c₁ c₂ q
  property := ae_of_all _ fun η ↦ by
    refine le_antisymm (le_iInf fun d ↦ ?_) (iInf_le _ _)
    rw [lintegral_ofReal_gaussEveMultiLoss, lintegral_ofReal_gaussEveMultiLoss,
      ← dataPosterior_apply, gaussMultiEveBayesRule, gaussMultiEveCellProb_compl_optAction]
    exact ENNReal.ofReal_le_ofReal (gaussMultiEveMinProb_le hn c₁ c₂ _ (!d.1, !d.2))

/-- Exact integrated multiple-Eve privacy risk (`\eqref{eq:supp-neither}`, `supp_body.tex:963-970`):
$R_E(\pi, q) = \mathbb{E}_\eta[\min_{t_1, t_2 \in \{0, 1\}} P_{t_1 t_2}(\eta)]$. -/
theorem gaussMultiEve_eveBayesRiskReal_eq_integral {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) (σ₀ c₁ c₂ : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) q (gaussPrior σ₀) =
      ∫ η, gaussMultiEveMinProb hn c₁ c₂
          (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η)
        ∂(q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀) := by
  have harg := gaussMultiEve_isArgminEstimator hn σ₀ c₁ c₂ q
  have hL := measurable_gaussEveMultiLoss hn c₁ c₂
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × H ↦
      gaussEveMultiLoss hn c₁ c₂ z.1 (gaussMultiEveBayesRule hn σ₀ c₁ c₂ q z.2))
      ((gaussDataKernel n ∘ₘ gaussPrior σ₀) ⊗ₘ q) :=
    Integrable.of_bound
      (hL.comp (measurable_fst.prodMk (harg.measurable.comp measurable_snd))).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (gaussEveMultiLoss_nonneg hn c₁ c₂ _ _)]
        exact gaussEveMultiLoss_le_one hn c₁ c₂ _ _)
  rw [eveBayesRiskReal_def, ← harg.isBayesEstimator hL.ennreal_ofReal,
    ← eveIntegratedRisk_eq_toReal_avgRisk _ (gaussDataKernel n) q (gaussPrior σ₀)
      harg.measurable hL (gaussEveMultiLoss_nonneg hn c₁ c₂) (gaussEveMultiLoss_le_one hn c₁ c₂),
    eveIntegratedRisk_eq_postRisk _ (gaussDataKernel n) q (gaussPrior σ₀) _ hint]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_); dsimp only
  rw [gaussMultiEve_evePostRisk, gaussMultiEveBayesRule, gaussMultiEveCellProb_compl_optAction]

/-- Universal bounds $0 \le R_E(\pi, q) \le 1/4$ for the multiple-Eve criterion under any Markov
mechanism $q$. -/
theorem gaussMultiEve_eveBayesRiskReal_bounds {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) (σ₀ c₁ c₂ : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    0 ≤ eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) q (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) q (gaussPrior σ₀) ≤
      1 / 4 := by
  rw [gaussMultiEve_eveBayesRiskReal_eq_integral]
  set μ := q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀
  have hcell_m : ∀ t : Bool × Bool, Measurable (fun η : H ↦ gaussMultiEveCellProb hn c₁ c₂
      (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η) t) := fun t ↦
    (Kernel.measurable_coe (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀))
      (measurableSet_multiEveCell hn c₁ c₂ t)).ennreal_toReal
  have hm : Measurable (fun η : H ↦ gaussMultiEveMinProb hn c₁ c₂
      (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η)) :=
    ((hcell_m (false, false)).min (hcell_m (false, true))).min
      ((hcell_m (true, false)).min (hcell_m (true, true)))
  have hint : Integrable (fun η : H ↦ gaussMultiEveMinProb hn c₁ c₂
      (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable (1 / 4) (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (gaussMultiEveMinProb_nonneg hn c₁ c₂ _)]
      exact gaussMultiEveMinProb_le_quarter hn c₁ c₂ _)
  refine ⟨integral_nonneg fun _ ↦ gaussMultiEveMinProb_nonneg hn c₁ c₂ _, ?_⟩
  calc ∫ η, gaussMultiEveMinProb hn c₁ c₂ (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η)
          ∂μ ≤ ∫ _η, (1 / 4 : ℝ) ∂μ :=
        integral_mono hint (integrable_const _) fun _ ↦ gaussMultiEveMinProb_le_quarter hn c₁ c₂ _
    _ = 1 / 4 := by simp

/-- Section S8 (Case 7, full release, `supp_body.tex:1003`): $R_E(\pi, q^{\mathrm{full}}) = 0$. -/
theorem gaussFull_eveMultiBayesRiskReal {n : ℕ} (hn : 0 < n) (σ₀ c₁ c₂ : ℝ) :
    eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) = 0 := by
  have hfull_m : fullRelease (EuclideanSpace ℝ (Fin n)) ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀ =
      gaussDataKernel n ∘ₘ gaussPrior σ₀ := by ext s hs; simp [fullRelease_def]
  rw [gaussMultiEve_eveBayesRiskReal_eq_integral, hfull_m]
  have hpost : ∀ᵐ x ∂(gaussDataKernel n ∘ₘ gaussPrior σ₀),
      dataPosterior (gaussDataKernel n) (fullRelease (EuclideanSpace ℝ (Fin n)))
        (gaussPrior σ₀) x = Measure.dirac x := by
    have hid : (Kernel.id : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) ∘ₘ
        (gaussDataKernel n ∘ₘ gaussPrior σ₀) = gaussDataKernel n ∘ₘ gaussPrior σ₀ := by
      ext s hs; simp
    have h := posterior_ae_eq_of_kernel_eq (gaussDataKernel n ∘ₘ gaussPrior σ₀)
      (fullRelease_def (EuclideanSpace ℝ (Fin n))).symm (f := fun x ↦ Measure.dirac x) (by
        rw [hid]; filter_upwards [posterior_id (gaussDataKernel n ∘ₘ gaussPrior σ₀)] with x hx
        rw [hx, Kernel.id_apply])
    rw [hfull_m] at h; simpa only [dataPosterior_apply] using h
  have hae : ∀ᵐ x ∂(gaussDataKernel n ∘ₘ gaussPrior σ₀),
      gaussMultiEveMinProb hn c₁ c₂ (dataPosterior (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) x) = 0 := by
    filter_upwards [hpost] with x hx
    rw [hx]; apply le_antisymm _ (gaussMultiEveMinProb_nonneg hn c₁ c₂ _)
    let t0 : Bool × Bool := (!(decide (c₁ < sampleMean x.ofLp)),
      !(decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp)))
    calc gaussMultiEveMinProb hn c₁ c₂ (Measure.dirac x)
        ≤ gaussMultiEveCellProb hn c₁ c₂ (Measure.dirac x) t0 :=
          gaussMultiEveMinProb_le hn c₁ c₂ _ t0
      _ = 0 := by
          rw [gaussMultiEveCellProb_apply, measureReal_def,
            Measure.dirac_apply' x (measurableSet_multiEveCell hn c₁ c₂ t0)]
          have hnot : x ∉ {y : EuclideanSpace ℝ (Fin n) |
              decide (c₁ < sampleMean y.ofLp) = t0.1 ∧
              decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ y.ofLp) = t0.2} :=
            fun hmem ↦ by have h1 := hmem.1; simp only [t0, Bool.eq_not_self] at h1
          rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  rw [integral_congr_ae hae, integral_zero]

/-- Nested-event degeneracy (`supp_body.tex:975`): whenever $c_2 \le c_1$, since
$\bar x \le \max_i x_i$, the cell $(1, 0) = \{\bar x > c_1, \max_i x_i \le c_2\}$ is empty, so
$P_{10}(\nu) = 0$ for every measure $\nu$. -/
theorem gaussMultiEveCellProb_true_false_eq_zero_of_le {n : ℕ} (hn : 0 < n)
    {c₁ c₂ : ℝ} (hc : c₂ ≤ c₁) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    gaussMultiEveCellProb hn c₁ c₂ ν (true, false) = 0 := by
  rw [gaussMultiEveCellProb_apply]
  have hempty : {x : EuclideanSpace ℝ (Fin n) |
      decide (c₁ < sampleMean x.ofLp) = true ∧
      decide (c₂ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) = false} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
      Set.mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun h1 ↦ lt_of_le_of_lt hc (lt_of_lt_of_le h1 (sampleMean_le_finMax hn x.ofLp))
  rw [hempty, measureReal_empty]

/-- Nested-event degeneracy (`supp_body.tex:975`): for every $n > 0$, every Markov mechanism $q$,
and every $c_2 \le c_1$, Eve's straddle play $(0, 1)$ incurs zero risk and $R_E(\pi, q) = 0$. -/
theorem gaussMultiEve_eveBayesRiskReal_eq_zero_of_le {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) (σ₀ : ℝ) {c₁ c₂ : ℝ} (hc : c₂ ≤ c₁)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) q (gaussPrior σ₀) = 0 := by
  rw [gaussMultiEve_eveBayesRiskReal_eq_integral]
  have hzero : ∀ η : H, gaussMultiEveMinProb hn c₁ c₂
      (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η) = 0 := fun _ ↦
    le_antisymm ((gaussMultiEveMinProb_le hn c₁ c₂ _ (true, false)).trans_eq
      (gaussMultiEveCellProb_true_false_eq_zero_of_le hn hc _))
      (gaussMultiEveMinProb_nonneg hn c₁ c₂ _)
  simp_rw [hzero, integral_zero]

/-- Under nested thresholds $c_2 \le c_1$, the constant straddle rule $(\delta_1, \delta_2)=(0, 1)$
is Bayes-optimal (`IsArgminEstimator`) for every Markov mechanism $q$ (`supp_body.tex:975`). -/
theorem gaussMultiEve_isArgminEstimator_straddle_of_le {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) (σ₀ : ℝ) {c₁ c₂ : ℝ} (hc : c₂ ≤ c₁)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (gaussEveMultiLoss hn c₁ c₂ x d))
      q (gaussDataKernel n ∘ₘ gaussPrior σ₀) (fun _ : H ↦ (false, true)) where
  measurable := measurable_const
  property := ae_of_all _ fun η ↦ by
    have h0 : ∫⁻ x, ENNReal.ofReal (gaussEveMultiLoss hn c₁ c₂ x (false, true))
        ∂((q†(gaussDataKernel n ∘ₘ gaussPrior σ₀)) η) = 0 := by
      rw [lintegral_ofReal_gaussEveMultiLoss, show (!false, !true) = (true, false) from rfl,
        gaussMultiEveCellProb_true_false_eq_zero_of_le hn hc _, ENNReal.ofReal_zero]
    rw [h0]; exact le_antisymm bot_le (iInf_le_of_le (false, true) h0.le)

/-- Semi-analytic mean/deviation residual integral for cell $t \in \{0, 1\}^2$ given a CDF
$G : \mathbb{R} \to \mathbb{R}$ for $\bar X \mid \eta$ (`supp_body.tex:983-988`). -/
def gaussMultiEveCellIntegral {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) (G : ℝ → ℝ) (t : Bool × Bool) :
    ℝ :=
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun r ↦
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp
  match t with
  | (false, false) => ∫ r, G (min c₁ (c₂ - D r)) ∂(gaussResidualLaw n)
  | (true, true) => ∫ r, (1 - G (max c₁ (c₂ - D r))) ∂(gaussResidualLaw n)
  | (true, false) =>
      ∫ r, (if c₁ < c₂ - D r then G (max c₁ (c₂ - D r)) - G (min c₁ (c₂ - D r)) else 0)
        ∂(gaussResidualLaw n)
  | (false, true) =>
      ∫ r, (if c₂ - D r ≤ c₁ then G (max c₁ (c₂ - D r)) - G (min c₁ (c₂ - D r)) else 0)
        ∂(gaussResidualLaw n)

@[simp] lemma gaussMultiEveCellIntegral_false_false {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) (G : ℝ → ℝ) :
    gaussMultiEveCellIntegral hn c₁ c₂ G (false, false) =
      ∫ r, G (min c₁ (c₂ - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp))
        ∂(gaussResidualLaw n) := by rfl

@[simp] lemma gaussMultiEveCellIntegral_true_true {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) (G : ℝ → ℝ) :
    gaussMultiEveCellIntegral hn c₁ c₂ G (true, true) =
      ∫ r, (1 - G (max c₁ (c₂ - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp)))
        ∂(gaussResidualLaw n) := by rfl

@[simp] lemma gaussMultiEveCellIntegral_true_false {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) (G : ℝ → ℝ) :
    gaussMultiEveCellIntegral hn c₁ c₂ G (true, false) =
      ∫ r, (if c₁ < c₂ - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp then
        G (max c₁ (c₂ - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp)) -
        G (min c₁ (c₂ - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp)) else 0)
        ∂(gaussResidualLaw n) := by rfl

@[simp] lemma gaussMultiEveCellIntegral_false_true {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ) (G : ℝ → ℝ) :
    gaussMultiEveCellIntegral hn c₁ c₂ G (false, true) =
      ∫ r, (if c₂ - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ c₁ then
        G (max c₁ (c₂ - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp)) -
        G (min c₁ (c₂ - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp)) else 0)
        ∂(gaussResidualLaw n) := by rfl

/-- General mean/deviation decomposition of the four joint-cell probabilities
(`supp_body.tex:979-993`): for any probability measure $\mu_{\bar X}$ on $\mathbb{R}$, when
$X \stackrel{d}{=} R + U \mathbf{1}_n$ with independent $R \sim \mathrm{gaussResidualLaw}\ n$ and
$U \sim \mu_{\bar X}$, every joint cell equals `gaussMultiEveCellIntegral` with
$G = \mathrm{cdf}\,\mu_{\bar X}$. -/
theorem gaussMultiEveCellProb_residualAdd {n : ℕ} (hn : 0 < n) (c₁ c₂ : ℝ)
    (μBar : Measure ℝ) [IsProbabilityMeasure μBar] (t : Bool × Bool) :
    gaussMultiEveCellProb hn c₁ c₂
        (((gaussResidualLaw n).prod μBar).map
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2)) t =
      gaussMultiEveCellIntegral hn c₁ c₂ (cdf μBar) t := by
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun r ↦
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp
  let g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2
  have hg : Measurable g := by fun_prop
  have hcell_int : gaussMultiEveCellProb hn c₁ c₂ (((gaussResidualLaw n).prod μBar).map g) t =
      ∫ r, μBar.real {u : ℝ | decide (c₁ < u) = t.1 ∧ decide (c₂ - D r < u) = t.2}
        ∂(gaussResidualLaw n) := by
    have hC := measurableSet_multiEveCell hn c₁ c₂ t
    rw [gaussMultiEveCellProb_apply, map_measureReal_apply hg hC, measureReal_def,
      Measure.prod_apply (hC.preimage hg),
      toReal_lintegral_prob_eq_integral _ (measurable_measure_prodMk_left (hC.preimage hg))
        (fun _ ↦ prob_le_one)]
    refine integral_congr_ae ?_
    filter_upwards [ae_sampleMean_eq_zero_gaussResidualLaw hn] with r hr
    rw [← measureReal_def]; congr 1; ext u
    have hmean : sampleMean (g (r, u)).ofLp = u := by
      change sampleMean (fun i ↦ r.ofLp i + u) = u
      rw [sampleMean_add_const hn r.ofLp u, hr, zero_add]
    have hmax : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (g (r, u)).ofLp = D r + u :=
      finMax_add_const hn r.ofLp u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmean, hmax, sub_lt_iff_lt_add']
  rw [hcell_int]
  rcases t with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂
  · rw [gaussMultiEveCellIntegral_false_false]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_); dsimp only
    rw [show {u : ℝ | decide (c₁ < u) = false ∧ decide (c₂ - D r < u) = false} =
        Set.Iic (min c₁ (c₂ - D r)) by ext u; simp [le_min_iff], cdf_eq_real]
  · rw [gaussMultiEveCellIntegral_false_true]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_); dsimp only
    rw [show {u : ℝ | decide (c₁ < u) = false ∧ decide (c₂ - D r < u) = true} =
        Set.Ioc (c₂ - D r) c₁ by ext u; simp [Set.Ioc, and_comm]]
    split_ifs with hle
    · rw [max_eq_left hle, min_eq_right hle, measureReal_Ioc_eq_cdf_sub μBar hle]
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hle), measureReal_empty]
  · rw [gaussMultiEveCellIntegral_true_false]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_); dsimp only
    rw [show {u : ℝ | decide (c₁ < u) = true ∧ decide (c₂ - D r < u) = false} =
        Set.Ioc c₁ (c₂ - D r) by ext u; simp [Set.Ioc]]
    split_ifs with hlt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le, measureReal_Ioc_eq_cdf_sub μBar hlt.le]
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_gt hlt), measureReal_empty]
  · rw [gaussMultiEveCellIntegral_true_true]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_); dsimp only
    rw [show {u : ℝ | decide (c₁ < u) = true ∧ decide (c₂ - D r < u) = true} =
        Set.Ioi (max c₁ (c₂ - D r)) by ext u; simp [max_lt_iff], measureReal_Ioi_eq_one_sub_cdf]

/-- Gaussian mean/deviation joint-cell formulas (`supp_body.tex:980-988`):
for $\bar X \sim \mathcal{N}(u, v)$ ($v > 0$) independent of $R \sim \mathrm{gaussResidualLaw}\ n$,
writing $G(t) = \Phi((t - u) / \sqrt{v})$, the four joint cells satisfy the exact semi-analytic
integrals. -/
theorem gaussMultiEveCellProb_residualAdd_gaussianReal {n : ℕ} (hn : 0 < n) (c₁ c₂ u : ℝ)
    {v : ℝ} (hv : 0 < v) :
    let ν := ((gaussResidualLaw n).prod (gaussianReal u (NNReal.mk v hv.le))).map
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2)
    let D : EuclideanSpace ℝ (Fin n) → ℝ := fun r ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp
    let G : ℝ → ℝ := fun t ↦ cdf (gaussianReal 0 1) ((t - u) / √v)
    gaussMultiEveCellProb hn c₁ c₂ ν (false, false) =
      ∫ r, G (min c₁ (c₂ - D r)) ∂(gaussResidualLaw n) ∧
    gaussMultiEveCellProb hn c₁ c₂ ν (true, true) =
      ∫ r, (1 - G (max c₁ (c₂ - D r))) ∂(gaussResidualLaw n) ∧
    gaussMultiEveCellProb hn c₁ c₂ ν (true, false) =
      ∫ r, (if c₁ < c₂ - D r then
        G (max c₁ (c₂ - D r)) - G (min c₁ (c₂ - D r)) else 0) ∂(gaussResidualLaw n) ∧
    gaussMultiEveCellProb hn c₁ c₂ ν (false, true) =
      ∫ r, (if c₂ - D r ≤ c₁ then
        G (max c₁ (c₂ - D r)) - G (min c₁ (c₂ - D r)) else 0) ∂(gaussResidualLaw n) := by
  intro ν D G
  have hcdf : ∀ x : ℝ, cdf (gaussianReal u (NNReal.mk v hv.le)) x = G x := fun x ↦ by
    rw [cdf_gaussianReal_eq_cdf_zero_one u (nnreal_mk_ne_zero hv)]; rfl
  have hcell : ∀ t : Bool × Bool, gaussMultiEveCellProb hn c₁ c₂ ν t =
      gaussMultiEveCellIntegral hn c₁ c₂ G t := fun t ↦ by
    have h := gaussMultiEveCellProb_residualAdd hn c₁ c₂ (gaussianReal u (NNReal.mk v hv.le)) t
    simpa only [show (cdf (gaussianReal u (NNReal.mk v hv.le)) : ℝ → ℝ) = G from funext hcdf]
      using h
  exact ⟨hcell (false, false), hcell (true, true), hcell (true, false), hcell (false, true)⟩

/-- Prior-predictive mean/residual decomposition: under `gaussDataKernel n ∘ₘ gaussPrior σ₀`,
$X \stackrel{d}{=} R + \bar X \mathbf{1}_n$ with independent $R \sim \mathrm{gaussResidualLaw}\ n$
and $\bar X \sim \mathcal{N}(0, v_{\bar X})$. -/
theorem gaussDataKernel_comp_prior_eq_residualAdd {n : ℕ} (hn : 0 < n) (σ₀ : ℝ) :
    gaussDataKernel n ∘ₘ gaussPrior σ₀ =
      ((gaussResidualLaw n).prod
          (gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀)
            (gaussMeanPredVar_pos hn σ₀).le))).map
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2) := by
  set μ := gaussDataKernel n ∘ₘ gaussPrior σ₀
  let f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (centerVec x.ofLp)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ sampleMean x.ofLp
  have hf₁ : Measurable f₁ := by
    rw [show f₁ = fun x ↦ x - WithLp.toLp 2 (fun _ : Fin n ↦ sampleMean x.ofLp) by
      funext x; ext i; rfl]
    have := measurable_sampleMean_euclidean n; fun_prop
  have hf₂ : Measurable f₂ := measurable_sampleMean_euclidean n
  have hlaw_f₁ : μ.map f₁ = gaussResidualLaw n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    set C : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (n : ℝ)) • J
    set S : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + σ₀ ^ 2 • J
    have hJ_psd : J.PosSemidef := by
      let r : Matrix Unit (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
      rw [show J = rᵀ * (1 : Matrix Unit Unit ℝ) * rᵀᴴ by ext i j; simp [J, r, Matrix.mul_apply]]
      exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same rᵀ
    have hS_psd : S.PosSemidef := Matrix.PosSemidef.one.add (hJ_psd.smul (sq_nonneg σ₀))
    have hJJ : J * J = (n : ℝ) • J := by ext i j; simp [J, Matrix.mul_apply]
    have hCJ : C * J = 0 := by
      rw [show C = 1 - (1 / (n : ℝ)) • J from rfl, sub_mul, Matrix.one_mul, Matrix.smul_mul, hJJ,
        smul_smul, one_div_mul_cancel hn_pos.ne', one_smul, sub_self]
    have hCT : Cᵀ = C := by ext i j; simp [C, J, Matrix.one_apply, eq_comm]
    have hCSCT : C * S * Cᵀ = C := by
      rw [hCT, show S = 1 + σ₀ ^ 2 • J from rfl, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
        hCJ, smul_zero, add_zero, show C * C = C * (1 - (1 / (n : ℝ)) • J) from rfl, mul_sub,
        Matrix.mul_one, Matrix.mul_smul, hCJ, smul_zero, sub_zero]
    have hf₁_lin : f₁ = fun x ↦ C.toEuclideanLin x + 0 := by
      funext x; ext i
      simp [f₁, centerVec_apply, sampleMean_apply, C, J, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, ← Finset.mul_sum]; ring
    rw [show μ = multivariateGaussian 0 S from gaussDataKernel_comp_prior n σ₀, hf₁_lin,
      map_affine_multivariateGaussian 0 hS_psd C 0, map_zero, add_zero, hCSCT, gaussResidualLaw_def]
  set ν := (gaussPrior σ₀ ⊗ₘ gaussDataKernel n) ⊗ₘ (gaussNoisyMeanKernel n 0).prodMkLeft ℝ
  have hproj : ν.map (Prod.snd ∘ Prod.fst) = μ := by
    rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, Measure.fst_compProd,
      ← Measure.snd, Measure.snd_compProd]
  have hind : IndepFun f₁ f₂ μ := by
    have h0 : IndepFun (f₁ ∘ Prod.snd ∘ Prod.fst) (f₂ ∘ Prod.snd ∘ Prod.fst) ν :=
      (indepFun_gaussResidual_theta_mean_noisyMean hn σ₀ 0).comp measurable_id
        (show Measurable fun t : ℝ × ℝ × ℝ ↦ t.2.1 by fun_prop)
    rw [indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable]
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (hf₁.comp (measurable_snd.comp measurable_fst)).aemeasurable
      (hf₂.comp (measurable_snd.comp measurable_fst)).aemeasurable] at h0
    rw [← hproj, Measure.map_map (hf₁.prodMk hf₂) (measurable_snd.comp measurable_fst),
      Measure.map_map hf₁ (measurable_snd.comp measurable_fst),
      Measure.map_map hf₂ (measurable_snd.comp measurable_fst)]
    exact h0
  have hprod : μ.map (fun x ↦ (f₁ x, f₂ x)) =
      (gaussResidualLaw n).prod
        (gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀) (gaussMeanPredVar_pos hn σ₀).le)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable).mp hind,
      hlaw_f₁, gaussDataKernel_comp_prior_map_sampleMean hn σ₀]
  rw [← hprod, Measure.map_map (by fun_prop) (hf₁.prodMk hf₂)]
  symm; convert Measure.map_id; funext x; ext i; simp [f₁, f₂, centerVec_apply]

/-- Section S8 (Case 7, null release, `supp_body.tex:989`): exact semi-analytic joint-cell
probabilities under $q^\dagger$ with $u = 0$ and $v = v_{\bar X}$. -/
theorem gaussMultiEve_null_cells {n : ℕ} (hn : 0 < n) (σ₀ c₁ c₂ : ℝ) (t : Bool × Bool) :
    gaussMultiEveCellProb hn c₁ c₂
        (dataPosterior (gaussDataKernel n) (nullRelease (EuclideanSpace ℝ (Fin n)))
          (gaussPrior σ₀) ()) t =
      gaussMultiEveCellIntegral hn c₁ c₂
        (fun x ↦ cdf (gaussianReal 0 1) (x / √(gaussMeanPredVar n σ₀))) t := by
  have hv := gaussMeanPredVar_pos hn σ₀
  rw [nullRelease_dataPosterior (gaussDataKernel n) (gaussPrior σ₀),
    gaussDataKernel_comp_prior_eq_residualAdd hn σ₀, gaussMultiEveCellProb_residualAdd]
  have hcdf : (cdf (gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀) hv.le)) : ℝ → ℝ) =
      fun x ↦ cdf (gaussianReal 0 1) (x / √(gaussMeanPredVar n σ₀)) := funext fun x ↦ by
    rw [cdf_gaussianReal_eq_cdf_zero_one 0 (nnreal_mk_ne_zero hv)]; simp
  rw [hcdf]

/-- Section S8 (Case 7, null release): integrated multiple-Eve privacy risk equals the minimum
of the four prior-predictive joint-cell probabilities. -/
theorem gaussNull_eveMultiBayesRiskReal {n : ℕ} (hn : 0 < n) (σ₀ c₁ c₂ : ℝ) :
    eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) =
      gaussMultiEveMinProb hn c₁ c₂ (gaussDataKernel n ∘ₘ gaussPrior σ₀) := by
  rw [gaussMultiEve_eveBayesRiskReal_eq_integral, nullRelease_comp_prob, integral_dirac,
    nullRelease_dataPosterior]

/-- Section S8 (Case 7, noisy mean release, `supp_body.tex:980-990`): a.e. in $\eta$, all four
posterior joint-cell probabilities under $q_\sigma^{\mathrm{mean}}$ ($\sigma > 0$) satisfy the exact
Gaussian residual-integral formula with $u = \tilde a \eta$ and $v = v_{\bar X}(1 - \tilde a)$. -/
theorem gaussMultiEve_noisyMean_cells {n : ℕ} (hn : 0 < n) (σ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (c₁ c₂ : ℝ) :
    let vX := gaussMeanPredVar n σ₀
    let a := vX / (vX + σ ^ 2)
    let vCond := vX * (1 - a)
    ∀ᵐ η ∂(gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀), ∀ t : Bool × Bool,
      gaussMultiEveCellProb hn c₁ c₂
          (dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η) t =
        gaussMultiEveCellIntegral hn c₁ c₂
          (fun x ↦ cdf (gaussianReal 0 1) ((x - a * η) / √vCond)) t := by
  intro vX a vCond
  have hvX : 0 < vX := gaussMeanPredVar_pos hn σ₀
  have hvCond : 0 < vCond := by
    have h1 : 1 - a = σ ^ 2 / (vX + σ ^ 2) := by
      have hden : 0 < vX + σ ^ 2 := by positivity
      dsimp only [a]; field_simp [hden.ne']; ring
    rw [show vCond = vX * (σ ^ 2 / (vX + σ ^ 2)) by rw [← h1]]; positivity
  filter_upwards [gaussNoisyMean_dataPosterior hn σ₀ σ] with η hη t
  rw [hη, gaussMultiEveCellProb_residualAdd]
  have hcdf : (cdf (gaussianReal (a * η) (NNReal.mk vCond hvCond.le)) : ℝ → ℝ) =
      fun x ↦ cdf (gaussianReal 0 1) ((x - a * η) / √vCond) := funext fun x ↦ by
    rw [cdf_gaussianReal_eq_cdf_zero_one (a * η) (nnreal_mk_ne_zero hvCond)]; rfl
  simpa only [vX, a, vCond] using congrArg (gaussMultiEveCellIntegral hn c₁ c₂ · t) hcdf

private lemma gaussOneBit_dataPosterior_eq_cond_residualAdd {n : ℕ} (hn : 0 < n)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (j : Bool) {S : Set ℝ} (hS : MeasurableSet S)
    (hSj : ∀ u : ℝ, decide (gaussOneBitThreshold n σ₀ c_B τ < u) = j ↔ u ∈ S) :
    dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) j =
      ((gaussResidualLaw n).prod ((gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀)
          (gaussMeanPredVar_pos hn σ₀).le))[|S])).map
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2) := by
  set μX := gaussDataKernel n ∘ₘ gaussPrior σ₀
  set q := gaussOneBitKernel n σ₀ c_B τ
  set t := gaussOneBitThreshold n σ₀ c_B τ
  set μBar := gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀) (gaussMeanPredVar_pos hn σ₀).le)
  let g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2
  have hg : Measurable g := by fun_prop
  have hq : q = Kernel.deterministic
      (fun x : EuclideanSpace ℝ (Fin n) ↦ decide (t < sampleMean x.ofLp))
      (measurable_decide_lt (measurable_sampleMean_euclidean n) t) :=
    gaussOneBitKernel_eq_threshold hn hσ₀ c_B hτ
  have hfun : ∀ x : EuclideanSpace ℝ (Fin n),
      q x {j} = ((fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' S).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) x := fun x ↦ by
    rw [hq, Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton j)]
    by_cases h : sampleMean x.ofLp ∈ S
    · have hmem : x ∈ (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' S := h
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ((hSj (sampleMean x.ofLp)).mpr h)]
      rfl
    · have hmem : x ∉ (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' S := h
      have hne : decide (t < sampleMean x.ofLp) ∉ ({j} : Set Bool) :=
        fun heq ↦ h ((hSj _).mp (Set.mem_singleton_iff.mp heq))
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hne]
  have hmarg_eq : (q ∘ₘ μX) {j} = μBar S := by
    rw [Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _)]
    simp_rw [hfun]
    rw [lintegral_indicator_one ((measurable_sampleMean_euclidean n) hS),
      ← Measure.map_apply (measurable_sampleMean_euclidean n) hS,
      gaussDataKernel_comp_prior_map_sampleMean hn σ₀]
  have hmarg_pos : 0 < (q ∘ₘ μX).real {j} :=
    (gaussOneBit_marginal_real_mem_Ioo hn hσ₀ c_B hτ j).1
  have hS_ne0 : μBar S ≠ 0 := by
    rw [← hmarg_eq]; intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hmarg_pos; exact lt_irrefl 0 hmarg_pos
  have hS_ne_top : μBar S ≠ ⊤ := measure_ne_top _ _
  ext A hA
  have hswap := congrFun
    (congrArg DFunLike.coe (compProd_posterior_eq_map_swap (μ := μX) (κ := q))) ({j} ×ˢ A)
  rw [Measure.compProd_apply_prod (measurableSet_singleton j) hA,
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    Measure.map_apply measurable_swap ((measurableSet_singleton j).prod hA),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hA (measurableSet_singleton j)] at hswap
  simp_rw [hfun] at hswap
  rw [lintegral_indicator_one ((measurable_sampleMean_euclidean n) hS),
    Measure.restrict_apply ((measurable_sampleMean_euclidean n) hS), Set.inter_comm,
    hmarg_eq] at hswap
  have hres : μX (A ∩ (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' S) =
      ((gaussResidualLaw n).prod (μBar.restrict S)) (g ⁻¹' A) := by
    rw [show μX = ((gaussResidualLaw n).prod μBar).map g from
        gaussDataKernel_comp_prior_eq_residualAdd hn σ₀,
      Measure.map_apply hg (hA.inter ((measurable_sampleMean_euclidean n) hS)),
      Measure.prod_apply ((hA.inter ((measurable_sampleMean_euclidean n) hS)).preimage hg),
      Measure.prod_apply (hA.preimage hg)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_sampleMean_eq_zero_gaussResidualLaw hn] with r hr
    rw [Measure.restrict_apply' hS]; congr 1; ext u
    have hmean : sampleMean (g (r, u)).ofLp = u := by
      change sampleMean (fun i ↦ r.ofLp i + u) = u
      rw [sampleMean_add_const hn r.ofLp u, hr, zero_add]
    simp only [Set.mem_preimage, Set.mem_inter_iff, hmean]
  rw [hres, ← dataPosterior_apply] at hswap
  rw [Measure.map_apply hg hA, ProbabilityTheory.cond, Measure.prod_smul_right,
    smul_apply, smul_eq_mul, ← hswap, ← mul_assoc, ENNReal.inv_mul_cancel hS_ne0 hS_ne_top,
    one_mul]

/-- Truncated-normal residual-add characterization of the one-bit posterior at $\eta = 0$
(`supp_body.tex:990`). -/
theorem gaussOneBit_dataPosterior_false {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) false =
      ((gaussResidualLaw n).prod ((gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀)
          (gaussMeanPredVar_pos hn σ₀).le))[|Set.Iic (gaussOneBitThreshold n σ₀ c_B τ)])).map
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2) :=
  gaussOneBit_dataPosterior_eq_cond_residualAdd hn hσ₀ c_B hτ false measurableSet_Iic fun _ ↦ by
    simp

/-- Truncated-normal residual-add characterization of the one-bit posterior at $\eta = 1$
(`supp_body.tex:990`). -/
theorem gaussOneBit_dataPosterior_true {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) true =
      ((gaussResidualLaw n).prod ((gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀)
          (gaussMeanPredVar_pos hn σ₀).le))[|Set.Ioi (gaussOneBitThreshold n σ₀ c_B τ)])).map
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2) :=
  gaussOneBit_dataPosterior_eq_cond_residualAdd hn hσ₀ c_B hτ true measurableSet_Ioi fun _ ↦ by
    simp

/-- Section S8 (Case 7, one-bit release, $\eta = 0$, `supp_body.tex:990`): exact truncated-normal
residual integrals for all four posterior joint cells given $\eta = 0$. -/
theorem gaussMultiEve_oneBit_cells_false {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c₁ c₂ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (t : Bool × Bool) :
    let th := gaussOneBitThreshold n σ₀ c_B τ
    let s := √(gaussMeanPredVar n σ₀)
    gaussMultiEveCellProb hn c₁ c₂
        (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ)
          (gaussPrior σ₀) false) t =
      gaussMultiEveCellIntegral hn c₁ c₂
        (fun x ↦ cdf (gaussianReal 0 1) (min x th / s) / cdf (gaussianReal 0 1) (th / s)) t := by
  intro th s
  set μBar := gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀) (gaussMeanPredVar_pos hn σ₀).le)
  have hv_ne := nnreal_mk_ne_zero (gaussMeanPredVar_pos hn σ₀)
  have hpos : 0 < μBar.real (Set.Iic th) := by
    rw [← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne]
    exact cdf_gaussianReal_pos 0 one_ne_zero _
  have : IsProbabilityMeasure (μBar[|Set.Iic th]) :=
    cond_isProbabilityMeasure fun h0 ↦ by simp [measureReal_def, h0] at hpos
  have hcdf : (cdf (μBar[|Set.Iic th]) : ℝ → ℝ) =
      fun x ↦ cdf (gaussianReal 0 1) (min x th / s) / cdf (gaussianReal 0 1) (th / s) :=
    funext fun x ↦ by
      rw [cdf_eq_real, measureReal_def, cond_apply measurableSet_Iic, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.Iic_inter_Iic, min_comm,
        inv_mul_eq_div, ← cdf_eq_real, ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne,
        cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne]; simp [s]
  rw [gaussOneBit_dataPosterior_false hn hσ₀ c_B hτ, gaussMultiEveCellProb_residualAdd, hcdf]

/-- Section S8 (Case 7, one-bit release, $\eta = 1$, `supp_body.tex:990`): exact truncated-normal
residual integrals for all four posterior joint cells given $\eta = 1$. -/
theorem gaussMultiEve_oneBit_cells_true {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c₁ c₂ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (t : Bool × Bool) :
    let th := gaussOneBitThreshold n σ₀ c_B τ
    let s := √(gaussMeanPredVar n σ₀)
    gaussMultiEveCellProb hn c₁ c₂
        (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ)
          (gaussPrior σ₀) true) t =
      gaussMultiEveCellIntegral hn c₁ c₂
        (fun x ↦ max 0 (cdf (gaussianReal 0 1) (x / s) - cdf (gaussianReal 0 1) (th / s)) /
          cdf (gaussianReal 0 1) (-th / s)) t := by
  intro th s
  set μBar := gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀) (gaussMeanPredVar_pos hn σ₀).le)
  have hv_ne := nnreal_mk_ne_zero (gaussMeanPredVar_pos hn σ₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (gaussMeanPredVar_pos hn σ₀)
  have hden_eq : μBar.real (Set.Ioi th) = cdf (gaussianReal 0 1) (-th / s) := by
    rw [measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne]; simp [s]
  have hpos : 0 < μBar.real (Set.Ioi th) := by
    rw [hden_eq]; exact cdf_gaussianReal_pos 0 one_ne_zero _
  have : IsProbabilityMeasure (μBar[|Set.Ioi th]) :=
    cond_isProbabilityMeasure fun h0 ↦ by simp [measureReal_def, h0] at hpos
  have hcdf : (cdf (μBar[|Set.Ioi th]) : ℝ → ℝ) =
      fun x ↦ max 0 (cdf (gaussianReal 0 1) (x / s) - cdf (gaussianReal 0 1) (th / s)) /
        cdf (gaussianReal 0 1) (-th / s) := funext fun x ↦ by
    rw [cdf_eq_real, measureReal_def, cond_apply measurableSet_Ioi, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div, hden_eq,
      show Set.Ioi th ∩ Set.Iic x = Set.Ioc th x from rfl]
    congr 1
    rcases le_or_gt th x with hle | hlt
    · rw [measureReal_Ioc_eq_cdf_sub μBar hle,
        cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne, cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne]
      simp only [sub_zero, NNReal.coe_mk]
      exact (max_eq_right (sub_nonneg.mpr <| (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (div_le_div_of_nonneg_right hle hs_pos.le))).symm
    · rw [Set.Ioc_eq_empty_of_le hlt.le, measureReal_empty]
      exact (max_eq_left (sub_nonpos.mpr <| (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (div_le_div_of_nonneg_right hlt.le hs_pos.le))).symm
  rw [gaussOneBit_dataPosterior_true hn hσ₀ c_B hτ, gaussMultiEveCellProb_residualAdd, hcdf]

/-- Section S8 (Case 7, one-bit release): two-term discrete risk decomposition for the multiple-Eve
criterion (`supp_body.tex:963-970, 990`). -/
theorem gaussOneBit_eveMultiBayesRiskReal_decomp {n : ℕ} (hn : 0 < n) (σ₀ c_B c₁ c₂ τ : ℝ) :
    eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} *
        gaussMultiEveMinProb hn c₁ c₂ (dataPosterior (gaussDataKernel n)
          (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) false) +
      (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} *
        gaussMultiEveMinProb hn c₁ c₂ (dataPosterior (gaussDataKernel n)
          (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) true) := by
  rw [gaussMultiEve_eveBayesRiskReal_eq_integral, integral_bool_eq_add]

private lemma gaussDataKernel_box_pos {n : ℕ} (θ : ℝ) {l u : Fin n → ℝ}
    (hlu : ∀ i : Fin n, l i < u i) :
    0 < (gaussDataKernel n θ) ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        Set.univ.pi (fun i : Fin n ↦ Set.Ioo (l i) (u i))) := by
  have hbox_m : MeasurableSet (Set.univ.pi fun i : Fin n ↦ Set.Ioo (l i) (u i)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have him_eq : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        Set.univ.pi (fun i : Fin n ↦ Set.Ioo (l i) (u i)) =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        Set.univ.pi (fun i : Fin n ↦ Set.Ioo (l i) (u i)) := by
    ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
  have hreal : 0 < (gaussDataKernel n θ).real ((WithLp.toLp 2 : (Fin n → ℝ) →
        EuclideanSpace ℝ (Fin n)) '' Set.univ.pi (fun i : Fin n ↦ Set.Ioo (l i) (u i))) := by
    rw [him_eq, gaussDataKernel_eq_map_pi,
      map_measureReal_apply (by fun_prop) (hbox_m.preimage (by fun_prop)),
      show (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
          (WithLp.ofLp ⁻¹' Set.univ.pi (fun i : Fin n ↦ Set.Ioo (l i) (u i))) =
          Set.univ.pi (fun i : Fin n ↦ Set.Ioo (l i) (u i)) by ext y; rfl,
      measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    rw [← measureReal_def, measureReal_gaussianReal_eq_cdf_zero_one θ one_ne_zero (hlu i).le
      Set.Subset.rfl Set.Ioo_subset_Icc_self]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one]
    exact sub_pos.mpr (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith [hlu i]))
  exact pos_iff_ne_zero.mpr fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal; exact lt_irrefl 0 hreal

/-- Non-degeneracy of all four joint cells (`supp_body.tex:975`): for $n \ge 2$ and $c_1 < c_2$,
every cell $P_{t_1 t_2}$ under the prior-predictive data law `gaussDataKernel n ∘ₘ gaussPrior σ₀`
is strictly positive. -/
theorem gaussDataKernel_comp_prior_multiEveCellProb_pos {n : ℕ} (hn : 2 ≤ n) (σ₀ : ℝ)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) (t : Bool × Bool) :
    0 < gaussMultiEveCellProb (by omega) c₁ c₂ (gaussDataKernel n ∘ₘ gaussPrior σ₀) t := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hcell_m := measurableSet_multiEveCell hn0 c₁ c₂ t
  set C := {x : EuclideanSpace ℝ (Fin n) |
    decide (c₁ < sampleMean x.ofLp) = t.1 ∧
    decide (c₂ < Finset.univ.sup' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ x.ofLp) = t.2}
  suffices hbox : ∃ l u : Fin n → ℝ, (∀ i, l i < u i) ∧
      ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        Set.univ.pi (fun i : Fin n ↦ Set.Ioo (l i) (u i))) ⊆ C by
    obtain ⟨l, u, hlu, hsub⟩ := hbox
    have hpt : ∀ θ : ℝ, 0 < gaussDataKernel n θ C := fun θ ↦
      (gaussDataKernel_box_pos θ hlu).trans_le (measure_mono hsub)
    have hpos_enn : 0 < (gaussDataKernel n ∘ₘ gaussPrior σ₀) C := by
      rw [Measure.bind_apply hcell_m (Kernel.aemeasurable _),
        lintegral_pos_iff_support (Kernel.measurable_coe _ hcell_m)]
      have hsupp : Function.support (fun θ ↦ gaussDataKernel n θ C) = Set.univ := by
        ext θ; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hpt θ).ne'
      rw [hsupp, measure_univ]; exact one_pos
    rw [gaussMultiEveCellProb_apply, measureReal_def]
    exact ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top _ _)
  rcases t with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂
  · refine ⟨fun _ ↦ c₁ - 2, fun _ ↦ c₁ - 1, fun _ ↦ by linarith, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hmean : sampleMean y ≤ c₁ := by
      rw [sampleMean_apply, Fintype.card_fin, div_le_iff₀ hn_pos]
      calc ∑ i : Fin n, y i ≤ ∑ _i : Fin n, (c₁ - 1) :=
            Finset.sum_le_sum fun i _ ↦ (hy i (Set.mem_univ i)).2.le
        _ = (n : ℝ) * (c₁ - 1) := by simp; ring
        _ ≤ c₁ * (n : ℝ) := by nlinarith
    have hmax : Finset.univ.sup' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ y ≤ c₂ :=
      (finMax_le_iff hn0 y c₂).mpr fun i ↦ by linarith [(hy i (Set.mem_univ i)).2]
    simp only [Set.mem_ofPred_eq, C, decide_eq_false_iff_not, not_lt]; exact ⟨hmean, hmax⟩
  · set a : ℝ := ((n : ℝ) * c₁ - (c₂ + 2)) / ((n : ℝ) - 1)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    let i0 : Fin n := ⟨0, hn0⟩
    refine ⟨fun i ↦ if i = i0 then c₂ + 1 else a - 1,
      fun i ↦ if i = i0 then c₂ + 2 else a,
      fun i ↦ by dsimp only; split_ifs <;> linarith, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : c₂ + 1 < y i0 ∧ y i0 < c₂ + 2 := by simpa using hy i0 (Set.mem_univ i0)
    have hyne : ∀ i : Fin n, i ≠ i0 → y i < a := fun i hi ↦ by
      simpa [hi] using (hy i (Set.mem_univ i)).2
    have hmax : c₂ < Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ y :=
      lt_of_lt_of_le (by linarith [hy0.1]) (Finset.le_sup' y (Finset.mem_univ i0))
    have hsum_le : ∑ i : Fin n, y i ≤ (c₂ + 2) + ((n : ℝ) - 1) * a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have herase : ∑ i ∈ Finset.univ.erase i0, y i ≤ ((n : ℝ) - 1) * a := by
        calc ∑ i ∈ Finset.univ.erase i0, y i
            ≤ ∑ _i ∈ Finset.univ.erase i0, a :=
              Finset.sum_le_sum fun i hi ↦ (hyne i (Finset.ne_of_mem_erase hi)).le
          _ = ((Finset.univ.erase i0).card : ℝ) * a := by simp
          _ = ((n : ℝ) - 1) * a := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
                Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith [hy0.2, herase]
    have hmean : sampleMean y ≤ c₁ := by
      rw [sampleMean_apply, Fintype.card_fin, div_le_iff₀ hn_pos]
      linarith [hsum_le, mul_div_cancel₀ ((n : ℝ) * c₁ - (c₂ + 2)) hn1_pos.ne']
    simp only [Set.mem_ofPred_eq, C, decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
    exact ⟨hmean, hmax⟩
  · refine ⟨fun _ ↦ c₁, fun _ ↦ c₂, fun _ ↦ hc, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hmean : c₁ < sampleMean y := by
      rw [sampleMean_apply, Fintype.card_fin, lt_div_iff₀ hn_pos]
      calc c₁ * (n : ℝ) = ∑ _i : Fin n, c₁ := by simp [mul_comm]
        _ < ∑ i : Fin n, y i :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ fun i _ ↦
            (hy i (Set.mem_univ i)).1
    have hmax : Finset.univ.sup' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ y ≤ c₂ :=
      (finMax_le_iff hn0 y c₂).mpr fun i ↦ (hy i (Set.mem_univ i)).2.le
    simp only [Set.mem_ofPred_eq, C, decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
    exact ⟨hmean, hmax⟩
  · refine ⟨fun _ ↦ c₂ + 1, fun _ ↦ c₂ + 2, fun _ ↦ by linarith, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hmean : c₁ < sampleMean y := by
      rw [sampleMean_apply, Fintype.card_fin, lt_div_iff₀ hn_pos]
      calc c₁ * (n : ℝ) ≤ (c₂ + 1) * (n : ℝ) := by nlinarith
        _ = ∑ _i : Fin n, (c₂ + 1) := by simp; ring
        _ < ∑ i : Fin n, y i :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ fun i _ ↦
            (hy i (Set.mem_univ i)).1
    have hmax : c₂ < Finset.univ.sup' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ y :=
      lt_of_lt_of_le (by linarith [(hy ⟨0, hn0⟩ (Set.mem_univ _)).1])
        (Finset.le_sup' y (Finset.mem_univ ⟨0, hn0⟩))
    simp only [Set.mem_ofPred_eq, C, decide_eq_true_eq]; exact ⟨hmean, hmax⟩

/-- Strict positivity of the null-release multiple-Eve privacy risk (`supp_body.tex:975`):
for $n \ge 2$ and $c_1 < c_2$, $0 < R_E(\pi, q^\dagger)$. -/
theorem gaussNull_eveMultiBayesRiskReal_pos {n : ℕ} (hn : 2 ≤ n) (σ₀ : ℝ)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) :
    0 < eveBayesRiskReal (gaussEveMultiLoss (by omega) c₁ c₂) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  rw [gaussNull_eveMultiBayesRiskReal (by omega) σ₀ c₁ c₂, gaussMultiEveMinProb_def]
  exact lt_min
    (lt_min (gaussDataKernel_comp_prior_multiEveCellProb_pos hn σ₀ hc (false, false))
      (gaussDataKernel_comp_prior_multiEveCellProb_pos hn σ₀ hc (false, true)))
    (lt_min (gaussDataKernel_comp_prior_multiEveCellProb_pos hn σ₀ hc (true, false))
      (gaussDataKernel_comp_prior_multiEveCellProb_pos hn σ₀ hc (true, true)))

end Case7MultipleEves

/-! ### Part 2: Section S5 (Case 4) — Monte Carlo $D$-Estimator (`supp_body.tex:626-647`) -/

section Case4MonteCarloDEstimator

/-- Exact CDF-integral form of Eve's maximum-adversary Bayes risk under noisy mean release
(`supp_body.tex:626-643`), expressing
$p_E(\eta) = 1 - \mathbb{E}_D[\Phi((c_E - D - \tilde a \eta) / \sqrt{v_{\bar X}(1 - \tilde a)})]$
for $\sigma > 0$. -/
theorem gaussNoisyMean_eveMaxBayesRiskReal_eq_cdf_integral {n : ℕ} (hn : 0 < n)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {σ : ℝ} (hσ : 0 < σ) (c_E : ℝ) :
    let vX := gaussMeanPredVar n σ₀
    let a := vX / (vX + σ ^ 2)
    let vCond := vX * (1 - a)
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) =
      ∫ η, binaryBayesRiskFun
        (1 - ∫ r, cdf (gaussianReal 0 1)
            ((c_E - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp - a * η) / √vCond)
          ∂(gaussResidualLaw n))
        ∂(gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ)
          (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le))) := by
  intro vX a vCond
  have hvX : 0 < vX := gaussMeanPredVar_pos hn σ₀
  have hvCond : 0 < vCond := by
    have h1 : 1 - a = σ ^ 2 / (vX + σ ^ 2) := by
      have hden : 0 < vX + σ ^ 2 := by positivity
      dsimp only [a]; field_simp [hden.ne']; ring
    rw [show vCond = vX * (σ ^ 2 / (vX + σ ^ 2)) by rw [← h1]]; positivity
  have hv_ne := nnreal_mk_ne_zero hvCond
  rw [gaussEveMaxBayesRiskReal_eq_integral]
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E}
  have hA : MeasurableSet A := measurableSet_le (measurable_finMax_lp hn) measurable_const
  let g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2
  have hg : Measurable g := by fun_prop
  have hae : ∀ᵐ η ∂(gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      binaryBayesRiskFun
        ((dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η).real
          {x | c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp}) =
      binaryBayesRiskFun
        (1 - ∫ r, cdf (gaussianReal 0 1)
            ((c_E - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp - a * η) / √vCond)
          ∂(gaussResidualLaw n)) := by
    filter_upwards [gaussNoisyMean_dataPosterior hn σ₀ σ] with η hη
    congr 1
    rw [show {x : EuclideanSpace ℝ (Fin n) |
        c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp} = Aᶜ by ext x; simp [A],
      probReal_compl_eq_one_sub hA, hη, map_measureReal_apply hg hA, measureReal_def,
      Measure.prod_apply (hA.preimage hg),
      toReal_lintegral_prob_eq_integral _ (measurable_measure_prodMk_left (hA.preimage hg))
        (fun _ ↦ prob_le_one)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun r ↦ ?_); dsimp only
    rw [← measureReal_def,
      show (fun u : ℝ ↦ (r, u)) ⁻¹' (g ⁻¹' A) =
          Set.Iic (c_E - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp) by
        ext u; simp only [Set.mem_preimage, Set.mem_Iic, A, g, Set.mem_ofPred_eq]
        change Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ r.ofLp i + u) ≤ c_E ↔ _
        rw [finMax_add_const hn r.ofLp u, add_comm, le_sub_iff_add_le],
      ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one (a * η) hv_ne]
    simp [vCond, a, vX]
  rw [integral_congr_ae hae, gaussNoisyMeanKernel_comp_prior hn hσ₀ σ]

/-- Monte Carlo $D$-sample estimator of Eve's maximum-adversary posterior probability $p_E(\eta)$
under noisy mean release (`supp_body.tex:631-647`):
$\widehat p_E(\eta) = 1 - \frac{1}{M} \sum_{m=1}^M
\Phi((c_E - D^{(m)} - \tilde a \eta) / \sqrt{v_{\bar X}(1 - \tilde a)})$. -/
def gaussNoisyMeanMaxMcProb {M : ℕ} (n : ℕ) (σ₀ σ c_E : ℝ)
    (DSample : Fin M → ℝ) (η : ℝ) : ℝ :=
  1 - (∑ m : Fin M, cdf (gaussianReal 0 1)
    ((c_E - DSample m - (gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)) * η) /
      √(gaussMeanPredVar n σ₀ *
        (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2))))) / (M : ℝ)

lemma gaussNoisyMeanMaxMcProb_def {M : ℕ} (n : ℕ) (σ₀ σ c_E : ℝ)
    (DSample : Fin M → ℝ) (η : ℝ) :
    gaussNoisyMeanMaxMcProb n σ₀ σ c_E DSample η =
      1 - (∑ m : Fin M, cdf (gaussianReal 0 1)
        ((c_E - DSample m - (gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)) * η) /
          √(gaussMeanPredVar n σ₀ *
            (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2))))) / (M : ℝ) := by rfl

theorem gaussNoisyMeanMaxMcProb_bounds {M : ℕ} (hM : 0 < M) (n : ℕ) (σ₀ σ c_E : ℝ)
    (DSample : Fin M → ℝ) (η : ℝ) :
    0 ≤ gaussNoisyMeanMaxMcProb n σ₀ σ c_E DSample η ∧
    gaussNoisyMeanMaxMcProb n σ₀ σ c_E DSample η ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [gaussNoisyMeanMaxMcProb_def]
  set f : Fin M → ℝ := fun m ↦ cdf (gaussianReal 0 1)
    ((c_E - DSample m - (gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)) * η) /
      √(gaussMeanPredVar n σ₀ * (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2))))
  have h0 : 0 ≤ (∑ m : Fin M, f m) / (M : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ cdf_nonneg _ _) hM_pos.le
  have h1 : (∑ m : Fin M, f m) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]
    calc ∑ m : Fin M, f m ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ cdf_le_one _ _
      _ = (M : ℝ) := by simp
  exact ⟨by linarith, by linarith⟩

/-- Empirical Monte Carlo risk estimator for Eve's maximum adversary under noisy mean release,
averaging $r(\widehat p_E(\eta^{(k)}))$ over $\eta^{(1)}, \dots, \eta^{(K)}$
(`supp_body.tex:637-647`). -/
def gaussMcNoisyMeanMaxRisk {M K : ℕ} (n : ℕ) (σ₀ σ c_E : ℝ)
    (DSample : Fin M → ℝ) (ηSample : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K,
    binaryBayesRiskFun (gaussNoisyMeanMaxMcProb n σ₀ σ c_E DSample (ηSample k))) / (K : ℝ)

lemma gaussMcNoisyMeanMaxRisk_def {M K : ℕ} (n : ℕ) (σ₀ σ c_E : ℝ)
    (DSample : Fin M → ℝ) (ηSample : Fin K → ℝ) :
    gaussMcNoisyMeanMaxRisk n σ₀ σ c_E DSample ηSample =
      (∑ k : Fin K,
        binaryBayesRiskFun (gaussNoisyMeanMaxMcProb n σ₀ σ c_E DSample (ηSample k))) /
        (K : ℝ) := by rfl

theorem gaussMcNoisyMeanMaxRisk_bounds {M K : ℕ} (hM : 0 < M) (hK : 0 < K) (n : ℕ)
    (σ₀ σ c_E : ℝ) (DSample : Fin M → ℝ) (ηSample : Fin K → ℝ) :
    0 ≤ gaussMcNoisyMeanMaxRisk n σ₀ σ c_E DSample ηSample ∧
    gaussMcNoisyMeanMaxRisk n σ₀ σ c_E DSample ηSample ≤ 1 / 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [gaussMcNoisyMeanMaxRisk_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ ↦ by
      have hb := gaussNoisyMeanMaxMcProb_bounds hM n σ₀ σ c_E DSample (ηSample k)
      exact binaryBayesRiskFun_nonneg hb.1 hb.2) hK_pos.le, ?_⟩
  rw [div_le_iff₀ hK_pos]
  calc ∑ k : Fin K,
        binaryBayesRiskFun (gaussNoisyMeanMaxMcProb n σ₀ σ c_E DSample (ηSample k))
      ≤ ∑ _k : Fin K, (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ ↦ binaryBayesRiskFun_le_half _
    _ = 1 / 2 * (K : ℝ) := by simp [mul_comm]

end Case4MonteCarloDEstimator

/-! ### Part 3: Posterior Sample & Synthetic Data Equivalence
(Section 5, `sections/gaussian_example_v5.tex:90`) -/

section PosteriorAndSyntheticEquivalence

private lemma isBlackwellEquivalent_scaledGaussian_noisyMean {n : ℕ}
    (q : Kernel (EuclideanSpace ℝ (Fin n)) ℝ) {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hq : ∀ x, q x = gaussianReal (c * sampleMean x.ofLp) (NNReal.mk v hv.le)) :
    IsBlackwellEquivalent q (gaussNoisyMeanKernel n (√v / c)) := by
  have hfwd : gaussNoisyMeanKernel n (√v / c) =
      Kernel.deterministic (fun y : ℝ ↦ c⁻¹ * y) (by fun_prop) ∘ₖ q := by
    ext x s hs
    rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ (by fun_prop),
      gaussNoisyMeanKernel_apply, hq x, gaussianReal_map_const_mul]
    congr 1; congr 1
    · field_simp [hc.ne']
    · apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk, NNReal.coe_mk, div_pow, Real.sq_sqrt hv.le]
      field_simp [hc.ne']
  have hbwd : q = Kernel.deterministic (fun η : ℝ ↦ c * η) (by fun_prop) ∘ₖ
      gaussNoisyMeanKernel n (√v / c) := by
    ext x s hs
    rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ (by fun_prop),
      gaussNoisyMeanKernel_apply, hq x, gaussianReal_map_const_mul]
    congr 2; apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk, NNReal.coe_mk, div_pow, Real.sq_sqrt hv.le]
    field_simp [hc.ne']
  exact isBlackwellEquivalent_iff.mpr
    ⟨isBlackwellSufficient_iff.mpr
        ⟨Kernel.deterministic (fun y : ℝ ↦ c⁻¹ * y) (by fun_prop), inferInstance, hfwd⟩,
     isBlackwellSufficient_iff.mpr
        ⟨Kernel.deterministic (fun η : ℝ ↦ c * η) (by fun_prop), inferInstance, hbwd⟩⟩

/-- Posterior-parameter release kernel drawing a single posterior sample
$\theta^* \sim \pi(\mathrm{d}\theta \mid x) = \mathcal{N}(m_X(\bar x), v_X)$
(`sections/gaussian_example_v5.tex:90`). -/
def gaussPostSampleKernel (n : ℕ) (σ₀ : ℝ) : Kernel (EuclideanSpace ℝ (Fin n)) ℝ :=
  Kernel.mk (fun x ↦ gaussianReal (gaussPostMeanFull n σ₀ (sampleMean x.ofLp))
      (gaussPostVarFull n σ₀).toNNReal) <|
    measurable_gaussianReal.comp ((by
      simp only [gaussPostMeanFull_def]
      exact measurable_const.mul (measurable_sampleMean_euclidean n) :
        Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
          gaussPostMeanFull n σ₀ (sampleMean x.ofLp)).prodMk measurable_const)
lemma gaussPostSampleKernel_def (n : ℕ) (σ₀ : ℝ) :
    (gaussPostSampleKernel n σ₀ : EuclideanSpace ℝ (Fin n) → Measure ℝ) =
      fun x ↦ gaussianReal (gaussPostMeanFull n σ₀ (sampleMean x.ofLp))
        (gaussPostVarFull n σ₀).toNNReal := by rfl
@[simp] lemma gaussPostSampleKernel_apply (n : ℕ) (σ₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussPostSampleKernel n σ₀ x = gaussianReal (gaussPostMeanFull n σ₀ (sampleMean x.ofLp))
      (gaussPostVarFull n σ₀).toNNReal := by rfl
instance instIsMarkovKernelGaussPostSampleKernel (n : ℕ) (σ₀ : ℝ) :
    IsMarkovKernel (gaussPostSampleKernel n σ₀) :=
  ⟨fun _ ↦ by rw [gaussPostSampleKernel_apply]; infer_instance⟩

/-- `gaussPostSampleKernel n σ₀` coincides a.e. with the exact Bayesian parameter posterior
$\pi(\mathrm{d}\theta \mid x)$. -/
theorem gaussPostSampleKernel_ae_eq_posterior {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∀ᵐ x ∂(gaussDataKernel n ∘ₘ gaussPrior σ₀),
      gaussPostSampleKernel n σ₀ x = ((gaussDataKernel n)†(gaussPrior σ₀)) x := by
  filter_upwards [gaussDataKernel_posterior hn hσ₀] with x hx
  rw [hx, gaussPostSampleKernel_apply]; congr 1
  exact NNReal.coe_injective (by simp [Real.coe_toNNReal _ (gaussPostVarFull_pos hn hσ₀).le])

/-- Equivalent noisy-mean standard deviation for releasing one posterior sample:
$\sigma_{\mathrm{post}} = \sqrt{v_X} / (n v_X)$. -/
def gaussPostSampleNoise (n : ℕ) (σ₀ : ℝ) : ℝ :=
  √(gaussPostVarFull n σ₀) / ((n : ℝ) * gaussPostVarFull n σ₀)
lemma gaussPostSampleNoise_def (n : ℕ) (σ₀ : ℝ) :
    gaussPostSampleNoise n σ₀ = √(gaussPostVarFull n σ₀) / ((n : ℝ) * gaussPostVarFull n σ₀) := by
  rfl
lemma gaussPostSampleNoise_pos {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    0 < gaussPostSampleNoise n σ₀ := by
  have hv := gaussPostVarFull_pos hn hσ₀; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [gaussPostSampleNoise_def]; positivity

/-- Mutual Blackwell equivalence (`sections/gaussian_example_v5.tex:90`): releasing one posterior
sample $\theta^* \sim \pi(\mathrm{d}\theta \mid x)$ is Blackwell-equivalent to the noisy mean
release $q_{\sigma_{\mathrm{post}}}^{\mathrm{mean}}$. -/
theorem isBlackwellEquivalent_gaussPostSample_noisyMean {n : ℕ} (hn : 0 < n)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    IsBlackwellEquivalent (gaussPostSampleKernel n σ₀)
      (gaussNoisyMeanKernel n (gaussPostSampleNoise n σ₀)) := by
  have hv := gaussPostVarFull_pos hn hσ₀
  have hc : 0 < (n : ℝ) * gaussPostVarFull n σ₀ := mul_pos (Nat.cast_pos.mpr hn) hv
  rw [gaussPostSampleNoise_def]
  exact isBlackwellEquivalent_scaledGaussian_noisyMean (gaussPostSampleKernel n σ₀) hc hv fun x ↦ by
    rw [gaussPostSampleKernel_apply, gaussPostMeanFull_def]
    congr 1; · ring
    · exact NNReal.coe_injective (by simp [Real.coe_toNNReal _ hv.le])

/-- Exact Bayes-risk equivalence between `gaussPostSampleKernel n σ₀` and
`gaussNoisyMeanKernel n (gaussPostSampleNoise n σ₀)` for Bob, Eve (mean, maximum, and
multiple-Eve), and Alice (`sections/gaussian_example_v5.tex:90`). -/
theorem gaussPostSample_risks_eq_noisyMean {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E c₁ c₂ lam : ℝ) :
    let qPost := gaussPostSampleKernel n σ₀
    let qMean := gaussNoisyMeanKernel n (gaussPostSampleNoise n σ₀)
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n) qPost (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n) qMean (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n) qPost (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n) qMean (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n) qPost (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n) qMean (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) qPost (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) qMean (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n) qPost lam
        (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n) qMean lam
        (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n) qPost lam
        (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n) qMean lam
        (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) qPost
        lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) qMean
        lam (gaussPrior σ₀) := by
  have hEq := isBlackwellEquivalent_gaussPostSample_noisyMean hn hσ₀
  have h1 := isBlackwellEquivalent_risks_eq (gaussBobLoss c_B) (gaussEveMeanLoss c_E)
    (gaussDataKernel n) hEq (gaussPrior σ₀) lam
  have h2 := isBlackwellEquivalent_risks_eq (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E)
    (gaussDataKernel n) hEq (gaussPrior σ₀) lam
  have h3 := isBlackwellEquivalent_risks_eq (gaussBobLoss c_B) (gaussEveMultiLoss hn c₁ c₂)
    (gaussDataKernel n) hEq (gaussPrior σ₀) lam
  exact ⟨h1.1, h1.2.1, h2.2.1, h3.2.1, h1.2.2, h2.2.2, h3.2.2⟩

/-- Synthetic-dataset release kernel drawing $\theta_{\mathrm{rep}} \sim \pi(\mathrm{d}\theta \mid
x)$ followed by $X_{\mathrm{rep}} \sim p(\mathrm{d}x \mid \theta_{\mathrm{rep}})$
(`sections/gaussian_example_v5.tex:90`). -/
def gaussSyntheticKernel (n : ℕ) (σ₀ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  gaussDataKernel n ∘ₖ gaussPostSampleKernel n σ₀
lemma gaussSyntheticKernel_def (n : ℕ) (σ₀ : ℝ) :
    gaussSyntheticKernel n σ₀ = gaussDataKernel n ∘ₖ gaussPostSampleKernel n σ₀ := by rfl
instance instIsMarkovKernelGaussSyntheticKernel (n : ℕ) (σ₀ : ℝ) :
    IsMarkovKernel (gaussSyntheticKernel n σ₀) := by rw [gaussSyntheticKernel_def]; infer_instance

/-- Equivalent noisy-mean standard deviation for releasing one synthetic dataset from the
posterior predictive distribution: $\sigma_{\mathrm{syn}} = \sqrt{v_X + 1 / n} / (n v_X)$. -/
def gaussSyntheticNoise (n : ℕ) (σ₀ : ℝ) : ℝ :=
  √(gaussPostVarFull n σ₀ + 1 / (n : ℝ)) / ((n : ℝ) * gaussPostVarFull n σ₀)
lemma gaussSyntheticNoise_def (n : ℕ) (σ₀ : ℝ) :
    gaussSyntheticNoise n σ₀ =
      √(gaussPostVarFull n σ₀ + 1 / (n : ℝ)) / ((n : ℝ) * gaussPostVarFull n σ₀) := by rfl
lemma gaussSyntheticNoise_pos {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    0 < gaussSyntheticNoise n σ₀ := by
  have hv := gaussPostVarFull_pos hn hσ₀; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [gaussSyntheticNoise_def]; positivity

private lemma kernel_map_comp_left {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (κ₁ : Kernel β γ) (κ₂ : Kernel α β)
    {f : γ → δ} (hf : Measurable f) : (κ₁ ∘ₖ κ₂).map f = (κ₁.map f) ∘ₖ κ₂ := by
  ext a s hs
  rw [Kernel.map_apply' _ hf _ hs, Kernel.comp_apply' _ _ _ (hf hs), Kernel.comp_apply' _ _ _ hs]
  exact lintegral_congr fun b ↦ (Kernel.map_apply' _ hf _ hs).symm

/-- Pushforward of the synthetic-dataset release kernel by the sample mean $\bar X_{\mathrm{rep}}$:
$\bar X_{\mathrm{rep}} \mid x \sim \mathcal{N}(n v_X \bar x,\; v_X + 1 / n)$. -/
theorem gaussSyntheticKernel_map_sampleMean {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((gaussSyntheticKernel n σ₀).map (fun y : EuclideanSpace ℝ (Fin n) ↦ sampleMean y.ofLp)) x =
      gaussianReal (gaussPostMeanFull n σ₀ (sampleMean x.ofLp))
        (NNReal.mk (gaussPostVarFull n σ₀ + 1 / (n : ℝ))
          (add_nonneg (gaussPostVarFull_pos hn hσ₀).le (by positivity))) := by
  have hv := gaussPostVarFull_pos hn hσ₀
  rw [gaussSyntheticKernel_def, kernel_map_comp_left _ _ (measurable_sampleMean_euclidean n),
    Kernel.comp_apply, gaussPostSampleKernel_apply]
  have hmap_data : (gaussDataKernel n).map (fun y : EuclideanSpace ℝ (Fin n) ↦ sampleMean y.ofLp) =
      gaussShiftKernel (NNReal.mk (1 / (n : ℝ)) (by positivity)) := by
    ext θ s hs
    rw [Kernel.map_apply _ (measurable_sampleMean_euclidean n), gaussDataKernel_map_sampleMean hn,
      gaussShiftKernel_apply]
  rw [hmap_data, gaussShiftKernel_def]
  have hbind := bind_gaussianReal_affine (gaussPostMeanFull n σ₀ (sampleMean x.ofLp))
    (gaussPostVarFull n σ₀).toNNReal 0 1 (NNReal.mk (1 / (n : ℝ)) (by positivity))
  simp only [zero_add, one_mul, one_pow] at hbind
  rw [hbind]; congr 1; exact NNReal.coe_injective (by simp [Real.coe_toNNReal _ hv.le])

/-- Mutual Blackwell equivalence (`sections/gaussian_example_v5.tex:90`): releasing one synthetic
dataset $X_{\mathrm{rep}}$ from the posterior predictive distribution is Blackwell-equivalent to
the noisy mean release $q_{\sigma_{\mathrm{syn}}}^{\mathrm{mean}}$, via sufficiency of the sample
mean for `gaussDataKernel n`. -/
theorem isBlackwellEquivalent_gaussSynthetic_noisyMean {n : ℕ} (hn : 0 < n)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    IsBlackwellEquivalent (gaussSyntheticKernel n σ₀)
      (gaussNoisyMeanKernel n (gaussSyntheticNoise n σ₀)) := by
  have hmean_m := measurable_sampleMean_euclidean n
  set qMap := (gaussSyntheticKernel n σ₀).map (fun y : EuclideanSpace ℝ (Fin n) ↦ sampleMean y.ofLp)
  have hEq1 : IsBlackwellEquivalent (gaussSyntheticKernel n σ₀) qMap := by
    rw [isBlackwellEquivalent_map_iff _ hmean_m]
    obtain ⟨M, hM, hdata⟩ := isBlackwellSufficient_iff.mp <|
      (isBlackwellSufficient_map_iff_isSufficientStatistic (gaussDataKernel n) hmean_m).mpr
        (isSufficientStatistic_sampleMean_gaussDataKernel hn)
    refine isBlackwellSufficient_iff.mpr ⟨M, hM, ?_⟩
    rw [gaussSyntheticKernel_def, kernel_map_comp_left _ _ hmean_m, ← Kernel.comp_assoc, ← hdata]
  have hv := gaussPostVarFull_pos hn hσ₀
  have hvsyn : 0 < gaussPostVarFull n σ₀ + 1 / (n : ℝ) := by positivity
  have hc : 0 < (n : ℝ) * gaussPostVarFull n σ₀ := mul_pos (Nat.cast_pos.mpr hn) hv
  have hEq2 : IsBlackwellEquivalent qMap (gaussNoisyMeanKernel n (gaussSyntheticNoise n σ₀)) := by
    rw [gaussSyntheticNoise_def]
    exact isBlackwellEquivalent_scaledGaussian_noisyMean qMap hc hvsyn fun x ↦ by
      rw [gaussSyntheticKernel_map_sampleMean hn hσ₀, gaussPostMeanFull_def]; congr 1; ring
  exact hEq1.trans hEq2

/-- Exact Bayes-risk equivalence between `gaussSyntheticKernel n σ₀` and
`gaussNoisyMeanKernel n (gaussSyntheticNoise n σ₀)` for Bob, Eve (mean, maximum, and
multiple-Eve), and Alice (`sections/gaussian_example_v5.tex:90`). -/
theorem gaussSynthetic_risks_eq_noisyMean {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E c₁ c₂ lam : ℝ) :
    let qSyn := gaussSyntheticKernel n σ₀
    let qMean := gaussNoisyMeanKernel n (gaussSyntheticNoise n σ₀)
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n) qSyn (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n) qMean (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n) qSyn (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n) qMean (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n) qSyn (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n) qMean (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) qSyn (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) qMean (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n) qSyn lam
        (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n) qMean lam
        (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n) qSyn lam
        (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n) qMean lam
        (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) qSyn lam
        (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMultiLoss hn c₁ c₂) (gaussDataKernel n) qMean
        lam (gaussPrior σ₀) := by
  have hEq := isBlackwellEquivalent_gaussSynthetic_noisyMean hn hσ₀
  have h1 := isBlackwellEquivalent_risks_eq (gaussBobLoss c_B) (gaussEveMeanLoss c_E)
    (gaussDataKernel n) hEq (gaussPrior σ₀) lam
  have h2 := isBlackwellEquivalent_risks_eq (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E)
    (gaussDataKernel n) hEq (gaussPrior σ₀) lam
  have h3 := isBlackwellEquivalent_risks_eq (gaussBobLoss c_B) (gaussEveMultiLoss hn c₁ c₂)
    (gaussDataKernel n) hEq (gaussPrior σ₀) lam
  exact ⟨h1.1, h1.2.1, h2.2.1, h3.2.1, h1.2.2, h2.2.2, h3.2.2⟩

end PosteriorAndSyntheticEquivalence

end Papers.arxiv_2603_04199
