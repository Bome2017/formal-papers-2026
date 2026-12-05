module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import Papers.arxiv_2605_29845.GraphConsensus
public import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dynamic Stochastic Quantizer Moments and Strong Connectivity (Remark 1)

Formalizes the scalar, vector, network-layer, and conditional expectation moment identities and
variance bounds for the dynamic stochastic quantizer (Section 2.3), together with the proof that
strong connectivity of the communication weight graphs implies Assumption 4 and strict positivity
of the normalized left Perron eigenvector (Remark 1) for `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isProbabilityMeasure_quantizerMeasure`, `integrable_quantizerMeasure`,
  `integral_quantizerMeasure`, `integral_quantizerMeasure_id`,
  `integral_quantizerMeasure_sub_sq`, `integral_quantizerMeasure_sub_sq_le`,
  `ae_abs_sub_le_quantizerMeasure`: scalar dynamic stochastic quantizer laws and moments.
- `isProbabilityMeasure_quantizerVecMeasure`, `isProbabilityMeasure_quantizerLayerMeasure`,
  `integral_quantizerVecMeasure_coord`, `integral_quantizerVecMeasure_norm_sub_sq_le`,
  `integral_quantizerLayerProd_theta_sub_dot`, `integral_quantizerLayerProd_psi_sub_dot`,
  `integral_quantizerLayerProd_theta_weighted_sq_le`,
  `integral_quantizerLayerProd_psi_weighted_sq_le`: product-measure vector and layer moments.
- `condExp_quantizer_theta_inner_eq_zero`, `condExp_quantizer_psi_inner_eq_zero`,
  `condExp_quantizer_theta_weighted_sq_le`, `condExp_quantizer_psi_weighted_sq_le`: conditional
  expectation zero-mean and variance bounds for `IsAlgoStochasticProcess`.
- `IsStronglyConnectedWeights`, `remark1_stronglyConnected_implies_assumption4_and_posEigenvector`:
  strong connectivity implication (Remark 1).

## Source correspondence

- `...tex`: Section 2.3 (`quantizer`), Section 3 (`assumption 4`,
  Remark 1).
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal

noncomputable section

section Helpers

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma ae_prod_mem_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {S₁ : Set α} {S₂ : Set β}
    (h₁ : ∀ᵐ a ∂μ, a ∈ S₁) (h₂ : ∀ᵐ b ∂ν, b ∈ S₂) :
    ∀ᵐ p ∂(μ.prod ν), p ∈ S₁ ×ˢ S₂ := by
  rw [ae_iff]
  have hsub : {p : α × β | p ∉ S₁ ×ˢ S₂} ⊆ S₁ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ S₂ᶜ := by
    rintro ⟨a, b⟩ hab
    simp only [Set.mem_ofPred_eq, Set.mem_prod, not_and_or] at hab
    rcases hab with ha | hb
    · exact Or.inl ⟨ha, trivial⟩
    · exact Or.inr ⟨trivial, hb⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod]
    have hμ0 : μ S₁ᶜ = 0 := ae_iff.mp h₁
    rw [hμ0, zero_mul]
  · rw [Measure.prod_prod]
    have hν0 : ν S₂ᶜ = 0 := ae_iff.mp h₂
    rw [hν0, mul_zero]

private def clampR (B x : ℝ) : ℝ := max (-B) (min B x)

private lemma clampR_abs_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clampR B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {B x : ℝ} (hx : |x| ≤ B) : clampR B x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  dsimp [clampR]; rw [min_eq_right h2, max_eq_right h1]

private lemma continuous_clampR (B : ℝ) : Continuous (clampR B) := by
  change Continuous fun x ↦ max (-B) (min B x); fun_prop

private def clampVec {d : ℕ} (B : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun ℓ ↦ clampR B (v.ofLp ℓ)

private lemma clampVec_norm_le {d : ℕ} {B : ℝ} (hB : 0 ≤ B) (v : EuclideanSpace ℝ (Fin d)) :
    ‖clampVec B v‖ ≤ Real.sqrt (d : ℝ) * B := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ ℓ : Fin d, ‖(clampVec B v).ofLp ℓ‖ ^ 2 ≤ (d : ℝ) * B ^ 2 := by
    calc ∑ ℓ : Fin d, ‖(clampVec B v).ofLp ℓ‖ ^ 2
        = ∑ ℓ : Fin d, |clampR B (v.ofLp ℓ)| ^ 2 :=
            Finset.sum_congr rfl fun ℓ _ ↦ by simp [clampVec, Real.norm_eq_abs]
      _ ≤ ∑ _ℓ : Fin d, B ^ 2 :=
            Finset.sum_le_sum fun ℓ _ ↦ sq_le_sq.mpr
              (by rw [abs_of_nonneg hB, abs_abs]; exact clampR_abs_le hB (v.ofLp ℓ))
      _ = (d : ℝ) * B ^ 2 := by simp
  calc Real.sqrt (∑ ℓ : Fin d, ‖(clampVec B v).ofLp ℓ‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * B := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hB]

private lemma clampVec_eq_self {d : ℕ} {B : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ ℓ : Fin d, |v.ofLp ℓ| ≤ B) : clampVec B v = v := by
  ext ℓ; exact clampR_eq_self (hv ℓ)

private lemma measurable_clampVec {d : ℕ} (B : ℝ) : Measurable (clampVec (d := d) B) := by
  change Measurable fun v : EuclideanSpace ℝ (Fin d) ↦
    WithLp.toLp 2 fun ℓ ↦ clampR B (v.ofLp ℓ)
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval fun ℓ ↦
    (continuous_clampR B).measurable.comp
      ((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))))

end Helpers

section ScalarQuantizerMoments

/-- The scalar dynamic stochastic quantizer law `quantizerMeasure d_t y` is a probability measure
whenever `0 < d_t`. -/
lemma isProbabilityMeasure_quantizerMeasure {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    IsProbabilityMeasure (quantizerMeasure d_t y) :=
  ⟨by
    rw [quantizerMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (quantizerLowerProb_nonneg hd y) (quantizerUpperProb_pos hd y).le,
      quantizerLowerProb_apply, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- Every real-valued function is integrable with respect to the two-point scalar quantizer
measure `quantizerMeasure d_t y`. -/
lemma integrable_quantizerMeasure {d_t : ℝ} (_hd : 0 < d_t) (y : ℝ) {f : ℝ → ℝ} :
    Integrable f (quantizerMeasure d_t y) := by
  rw [quantizerMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Explicit two-point expectation formula for `quantizerMeasure d_t y`. -/
lemma integral_quantizerMeasure {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) (f : ℝ → ℝ) :
    ∫ q, f q ∂quantizerMeasure d_t y =
      quantizerLowerProb d_t y * f ((quantizerFloorIdx d_t y : ℝ) * d_t) +
        quantizerUpperProb d_t y * f (((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t) := by
  have h1 : Integrable f
      (ENNReal.ofReal (quantizerLowerProb d_t y) •
        Measure.dirac ((quantizerFloorIdx d_t y : ℝ) * d_t)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f
      (ENNReal.ofReal (quantizerUpperProb d_t y) •
        Measure.dirac (((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [quantizerMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (quantizerLowerProb_nonneg hd y),
    ENNReal.toReal_ofReal (quantizerUpperProb_pos hd y).le]
  rfl

/-- **Unbiasedness**: the dynamic stochastic quantizer satisfies $\mathbb{E}[Q(y) \mid y] = y$. -/
theorem integral_quantizerMeasure_id {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    ∫ q, q ∂quantizerMeasure d_t y = y := by
  rw [integral_quantizerMeasure hd y (fun q ↦ q), quantizerLowerProb_apply,
    quantizerUpperProb_apply, quantizerResidual_apply]
  push_cast
  field_simp [hd.ne']
  ring

/-- Exact second-moment identity $\mathbb{E}[(Q(y) - y)^2 \mid y] = z(d_t - z)$ where
$z = y - n d_t$. -/
lemma integral_quantizerMeasure_sub_sq {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    ∫ q, (q - y) ^ 2 ∂quantizerMeasure d_t y =
      quantizerResidual d_t y * (d_t - quantizerResidual d_t y) := by
  rw [integral_quantizerMeasure hd y (fun q ↦ (q - y) ^ 2), quantizerLowerProb_apply,
    quantizerUpperProb_apply, quantizerResidual_apply]
  push_cast
  field_simp [hd.ne']
  ring

/-- **Variance bound**: the dynamic stochastic quantizer satisfies
$\mathbb{E}[(Q(y) - y)^2 \mid y] \le d_t^2 / 4$. -/
theorem integral_quantizerMeasure_sub_sq_le {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    ∫ q, (q - y) ^ 2 ∂quantizerMeasure d_t y ≤ d_t ^ 2 / 4 := by
  rw [integral_quantizerMeasure_sub_sq hd y]
  nlinarith [sq_nonneg (quantizerResidual d_t y - d_t / 2)]

/-- Almost everywhere under `quantizerMeasure d_t y`, the quantization error satisfies
$|q - y| \le d_t$. -/
lemma ae_abs_sub_le_quantizerMeasure {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    ∀ᵐ q ∂quantizerMeasure d_t y, |q - y| ≤ d_t := by
  have hz_pos := quantizerResidual_pos hd y
  have hz_le := quantizerResidual_le hd y
  rw [quantizerMeasure_def, ae_add_measure_iff]
  have hmeas_compl : MeasurableSet ({q : ℝ | |q - y| ≤ d_t}ᶜ) :=
    (isClosed_le (by fun_prop : Continuous fun q : ℝ ↦ |q - y|)
      continuous_const).measurableSet.compl
  refine ⟨?_, ?_⟩
  · refine Measure.AbsolutelyContinuous.ae_le
      (Measure.smul_absolutelyContinuous (c := _) (μ := _)) ?_
    change (Measure.dirac ((quantizerFloorIdx d_t y : ℝ) * d_t)) {q | |q - y| ≤ d_t}ᶜ = 0
    rw [Measure.dirac_apply' _ hmeas_compl]
    have hdiff : (quantizerFloorIdx d_t y : ℝ) * d_t - y = -quantizerResidual d_t y := by
      rw [quantizerResidual_apply]; ring
    have hmem : (quantizerFloorIdx d_t y : ℝ) * d_t ∈ {q | |q - y| ≤ d_t} := by
      simp only [Set.mem_ofPred_eq, hdiff, abs_neg, abs_of_pos hz_pos]
      exact hz_le
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
  · refine Measure.AbsolutelyContinuous.ae_le
      (Measure.smul_absolutelyContinuous (c := _) (μ := _)) ?_
    change (Measure.dirac (((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t)) {q | |q - y| ≤ d_t}ᶜ = 0
    rw [Measure.dirac_apply' _ hmeas_compl]
    have hdiff : ((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t - y =
        d_t - quantizerResidual d_t y := by
      rw [quantizerResidual_apply]; push_cast; ring
    have hmem : ((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t ∈ {q | |q - y| ≤ d_t} := by
      simp only [Set.mem_ofPred_eq, hdiff, abs_of_nonneg (sub_nonneg.mpr hz_le)]
      linarith
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]

end ScalarQuantizerMoments

section VectorAndLayerQuantizerMoments

/-- The coordinatewise independent product law `quantizerVecMeasure d_t y` on $\mathbb{R}^d$ is a
probability measure whenever `0 < d_t`. -/
lemma isProbabilityMeasure_quantizerVecMeasure {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (quantizerVecMeasure d_t y) := by
  have : ∀ ℓ : Fin d, IsProbabilityMeasure (quantizerMeasure d_t (y.ofLp ℓ)) :=
    fun ℓ ↦ isProbabilityMeasure_quantizerMeasure hd (y.ofLp ℓ)
  rw [quantizerVecMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable).mpr inferInstance

/-- The network-wide independent product law `quantizerLayerMeasure d_t y` across $m$ agents is a
probability measure whenever `0 < d_t i` for all $i$. -/
lemma isProbabilityMeasure_quantizerLayerMeasure {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (quantizerLayerMeasure d_t y) := by
  have : ∀ i : Fin m, IsProbabilityMeasure (quantizerVecMeasure (d_t i) (y i)) :=
    fun i ↦ isProbabilityMeasure_quantizerVecMeasure (hd i) (y i)
  rw [quantizerLayerMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

private lemma quantizerVecMeasure_map_coord {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    (quantizerVecMeasure d_t y).map (fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ) =
      quantizerMeasure d_t (y.ofLp ℓ) := by
  have : ∀ k : Fin d, IsProbabilityMeasure (quantizerMeasure d_t (y.ofLp k)) :=
    fun k ↦ isProbabilityMeasure_quantizerMeasure hd (y.ofLp k)
  have hcoord : Measurable (fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ) :=
    (measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  rw [quantizerVecMeasure_def]
  have heq : (⇑(WithLp.equiv 2 (Fin d → ℝ)).symm) = WithLp.toLp 2 := rfl
  rw [heq, Measure.map_map hcoord (WithLp.measurable_toLp 2 (Fin d → ℝ))]
  have hcomp : ((fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ) ∘ WithLp.toLp 2) =
      Function.eval ℓ := by
    ext x; rfl
  rw [hcomp, Measure.pi_map_eval]
  simp [measure_univ]

private lemma quantizerLayerMeasure_map_eval {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (quantizerLayerMeasure d_t y).map (Function.eval i) =
      quantizerVecMeasure (d_t i) (y i) := by
  have : ∀ j : Fin m, IsProbabilityMeasure (quantizerVecMeasure (d_t j) (y j)) :=
    fun j ↦ isProbabilityMeasure_quantizerVecMeasure (hd j) (y j)
  rw [quantizerLayerMeasure_def, Measure.pi_map_eval]
  simp [measure_univ]

/-- Coordinatewise almost-sure error bound $|q_\ell - y_\ell| \le d_t$ under
`quantizerVecMeasure d_t y`. -/
lemma ae_coord_abs_sub_le_quantizerVecMeasure {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    ∀ᵐ q ∂quantizerVecMeasure d_t y, |q.ofLp ℓ - y.ofLp ℓ| ≤ d_t := by
  have hcoord : Measurable (fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ) :=
    (measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  exact (ae_map_iff (f := fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ)
    (p := fun t : ℝ ↦ |t - y.ofLp ℓ| ≤ d_t) hcoord.aemeasurable
    (measurableSet_le (measurable_id.sub measurable_const).norm measurable_const)).mp
    (by
      rw [quantizerVecMeasure_map_coord hd y ℓ]
      exact ae_abs_sub_le_quantizerMeasure hd (y.ofLp ℓ))

/-- Euclidean norm almost-sure error bound $\|q - y\|_2 \le \sqrt{d}\, d_t$ under
`quantizerVecMeasure d_t y`. -/
lemma ae_norm_sub_le_quantizerVecMeasure {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ q ∂quantizerVecMeasure d_t y, ‖q - y‖ ≤ Real.sqrt (d : ℝ) * d_t := by
  filter_upwards [ae_all_iff.mpr (ae_coord_abs_sub_le_quantizerVecMeasure hd y)] with q hq
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ ℓ : Fin d, ‖(q - y).ofLp ℓ‖ ^ 2 ≤ (d : ℝ) * d_t ^ 2 := by
    calc ∑ ℓ : Fin d, ‖(q - y).ofLp ℓ‖ ^ 2
        = ∑ ℓ : Fin d, |q.ofLp ℓ - y.ofLp ℓ| ^ 2 := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            simp [Real.norm_eq_abs]
      _ ≤ ∑ _ℓ : Fin d, d_t ^ 2 :=
            Finset.sum_le_sum fun ℓ _ ↦ sq_le_sq.mpr (by
              rw [abs_of_pos hd, abs_abs]
              exact hq ℓ)
      _ = (d : ℝ) * d_t ^ 2 := by simp
  calc Real.sqrt (∑ ℓ : Fin d, ‖(q - y).ofLp ℓ‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * d_t ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * d_t := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hd.le]

/-- Every continuous real-valued function on $\mathbb{R}^d$ is integrable under
`quantizerVecMeasure d_t y`. -/
lemma integrable_quantizerVecMeasure_of_continuous {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f (quantizerVecMeasure d_t y) := by
  have := isProbabilityMeasure_quantizerVecMeasure hd y
  have hcomp : IsCompact (Metric.closedBall y (Real.sqrt (d : ℝ) * d_t)) :=
    isCompact_closedBall y (Real.sqrt (d : ℝ) * d_t)
  have hne : (Metric.closedBall y (Real.sqrt (d : ℝ) * d_t)).Nonempty :=
    Metric.nonempty_closedBall.mpr (mul_nonneg (Real.sqrt_nonneg _) hd.le)
  obtain ⟨x₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hf.norm.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable ‖f x₀‖ ?_
  filter_upwards [ae_norm_sub_le_quantizerVecMeasure hd y] with q hq
  exact hmax (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))

/-- Coordinatewise unbiasedness $\mathbb{E}[Q(y)_\ell \mid y] = y_\ell$ on $\mathbb{R}^d$. -/
theorem integral_quantizerVecMeasure_coord {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    ∫ q, q.ofLp ℓ ∂quantizerVecMeasure d_t y = y.ofLp ℓ := by
  have hcoord : Measurable (fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ) :=
    (measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  exact (integral_map (φ := fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ) (f := id)
    hcoord.aemeasurable measurable_id.aestronglyMeasurable).symm.trans
    (by
      rw [quantizerVecMeasure_map_coord hd y ℓ]
      exact integral_quantizerMeasure_id hd (y.ofLp ℓ))

/-- Vector inner-product unbiasedness $\mathbb{E}[\langle a, Q(y) - y \rangle \mid y] = 0$. -/
theorem integral_quantizerVecMeasure_inner_sub {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y a : EuclideanSpace ℝ (Fin d)) :
    ∫ q, ⟪a, q - y⟫_ℝ ∂quantizerVecMeasure d_t y = 0 := by
  have := isProbabilityMeasure_quantizerVecMeasure hd y
  have hcont_coord : ∀ ℓ : Fin d, Continuous (fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ) :=
    fun ℓ ↦ (continuous_apply ℓ).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hint_coord : ∀ ℓ : Fin d, Integrable (fun q ↦ q.ofLp ℓ) (quantizerVecMeasure d_t y) :=
    fun ℓ ↦ integrable_quantizerVecMeasure_of_continuous hd y (hcont_coord ℓ)
  have hexpand : ∀ q : EuclideanSpace ℝ (Fin d),
      ⟪a, q - y⟫_ℝ = ∑ ℓ : Fin d, a.ofLp ℓ * (q.ofLp ℓ - y.ofLp ℓ) := by
    intro q
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [mul_comm]
  simp_rw [hexpand]
  have hint_term : ∀ ℓ ∈ Finset.univ,
      Integrable (fun q : EuclideanSpace ℝ (Fin d) ↦ a.ofLp ℓ * (q.ofLp ℓ - y.ofLp ℓ))
        (quantizerVecMeasure d_t y) := fun ℓ _ ↦ by
    simpa [Pi.sub_apply] using
      ((hint_coord ℓ).sub (integrable_const (y.ofLp ℓ))).const_mul (a.ofLp ℓ)
  rw [integral_finset_sum_fun Finset.univ hint_term]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  rw [integral_const_mul, integral_sub (hint_coord ℓ) (integrable_const (y.ofLp ℓ)),
    integral_quantizerVecMeasure_coord hd y ℓ, integral_const]
  simp [Measure.real]

/-- Coordinatewise second-moment bound $\mathbb{E}[(Q(y)_\ell - y_\ell)^2 \mid y] \le d_t^2 / 4$. -/
lemma integral_quantizerVecMeasure_coord_sub_sq {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    ∫ q, (q.ofLp ℓ - y.ofLp ℓ) ^ 2 ∂quantizerVecMeasure d_t y ≤ d_t ^ 2 / 4 := by
  have hcoord : Measurable (fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ) :=
    (measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  have hsq_cont : Continuous (fun t : ℝ ↦ (t - y.ofLp ℓ) ^ 2) := by fun_prop
  rw [← integral_map (φ := fun q : EuclideanSpace ℝ (Fin d) ↦ q.ofLp ℓ)
    (f := fun t : ℝ ↦ (t - y.ofLp ℓ) ^ 2) hcoord.aemeasurable
    hsq_cont.aestronglyMeasurable, quantizerVecMeasure_map_coord hd y ℓ]
  exact integral_quantizerMeasure_sub_sq_le hd (y.ofLp ℓ)

/-- Vector squared-error bound $\mathbb{E}[\|Q(y) - y\|_2^2 \mid y] \le d\, d_t^2 / 4$. -/
theorem integral_quantizerVecMeasure_norm_sub_sq_le {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ q, ‖q - y‖ ^ 2 ∂quantizerVecMeasure d_t y ≤ (d : ℝ) * (d_t ^ 2 / 4) := by
  have hcont_term : ∀ ℓ : Fin d,
      Continuous (fun q : EuclideanSpace ℝ (Fin d) ↦ (q.ofLp ℓ - y.ofLp ℓ) ^ 2) :=
    fun ℓ ↦ (((continuous_apply ℓ).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).sub
      continuous_const).pow 2
  have hnorm_sq : ∀ q : EuclideanSpace ℝ (Fin d),
      ‖q - y‖ ^ 2 = ∑ ℓ : Fin d, (q.ofLp ℓ - y.ofLp ℓ) ^ 2 := by
    intro q
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [Real.norm_eq_abs]
  simp_rw [hnorm_sq]
  rw [integral_finset_sum_fun Finset.univ (fun ℓ _ ↦
    integrable_quantizerVecMeasure_of_continuous hd y (hcont_term ℓ))]
  calc ∑ ℓ : Fin d, ∫ q, (q.ofLp ℓ - y.ofLp ℓ) ^ 2 ∂quantizerVecMeasure d_t y
      ≤ ∑ _ℓ : Fin d, (d_t ^ 2 / 4) :=
        Finset.sum_le_sum fun ℓ _ ↦ integral_quantizerVecMeasure_coord_sub_sq hd y ℓ
    _ = (d : ℝ) * (d_t ^ 2 / 4) := by simp

/-- Agent-wise almost-sure error bound $|(q_i)_\ell - (y_i)_\ell| \le d_{t,i}$ under
`quantizerLayerMeasure d_t y`. -/
lemma ae_coord_abs_sub_le_quantizerLayerMeasure {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) (ℓ : Fin d) :
    ∀ᵐ q ∂quantizerLayerMeasure d_t y, |(q i).ofLp ℓ - (y i).ofLp ℓ| ≤ d_t i := by
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ |v.ofLp ℓ - (y i).ofLp ℓ|) :=
    (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).sub
      measurable_const).norm
  exact (ae_map_iff (f := Function.eval i)
    (p := fun v : EuclideanSpace ℝ (Fin d) ↦ |v.ofLp ℓ - (y i).ofLp ℓ| ≤ d_t i)
    (measurable_pi_apply i).aemeasurable (measurableSet_le hmeas measurable_const)).mp
    (by
      rw [quantizerLayerMeasure_map_eval hd y i]
      exact ae_coord_abs_sub_le_quantizerVecMeasure (hd i) (y i) ℓ)

/-- Agent-wise almost-sure norm bound $\|q_i - y_i\|_2 \le \sqrt{d}\, d_{t,i}$ under
`quantizerLayerMeasure d_t y`. -/
lemma ae_norm_sub_le_quantizerLayerMeasure {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ q ∂quantizerLayerMeasure d_t y, ∀ i : Fin m, ‖q i - y i‖ ≤ Real.sqrt (d : ℝ) * d_t i := by
  rw [ae_all_iff]
  intro i
  exact (ae_map_iff (f := Function.eval i)
    (p := fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - y i‖ ≤ Real.sqrt (d : ℝ) * d_t i)
    (measurable_pi_apply i).aemeasurable
    (measurableSet_le (measurable_id.sub measurable_const).norm measurable_const)).mp
    (by
      rw [quantizerLayerMeasure_map_eval hd y i]
      exact ae_norm_sub_le_quantizerVecMeasure (hd i) (y i))

/-- Every continuous real-valued function on `Fin m → EuclideanSpace ℝ (Fin d)` is integrable
under `quantizerLayerMeasure d_t y`. -/
lemma integrable_quantizerLayerMeasure_of_continuous {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y : Fin m → EuclideanSpace ℝ (Fin d))
    {f : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} (hf : Continuous f) :
    Integrable f (quantizerLayerMeasure d_t y) := by
  have := isProbabilityMeasure_quantizerLayerMeasure hd y
  let R : ℝ := ∑ i : Fin m, Real.sqrt (d : ℝ) * d_t i
  have hR_nn : 0 ≤ R :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd i).le
  have hcomp : IsCompact (Metric.closedBall y R) := isCompact_closedBall y R
  have hne : (Metric.closedBall y R).Nonempty := Metric.nonempty_closedBall.mpr hR_nn
  obtain ⟨q₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hf.norm.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable ‖f q₀‖ ?_
  filter_upwards [ae_norm_sub_le_quantizerLayerMeasure hd y] with q hq
  refine hmax (Metric.mem_closedBall.mpr ?_)
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hR_nn]
  intro i
  exact (hq i).trans (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd j).le) (Finset.mem_univ i))

/-- Marginal evaluation expectation on `quantizerLayerMeasure d_t y`. -/
lemma integral_quantizerLayerMeasure_eval {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    ∫ q, g (q i) ∂quantizerLayerMeasure d_t y =
      ∫ v, g v ∂quantizerVecMeasure (d_t i) (y i) :=
  (integral_map (φ := Function.eval i) (f := g)
    (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm.trans
    (by rw [quantizerLayerMeasure_map_eval hd y i])

/-- Network-wide inner-product unbiasedness under `quantizerLayerMeasure d_t y`. -/
theorem integral_quantizerLayerMeasure_inner_sub {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y a : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∫ q, ∑ i : Fin m, ⟪a i, q i - y i⟫_ℝ ∂quantizerLayerMeasure d_t y = 0 := by
  have hcont : ∀ i : Fin m, Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, v - y i⟫_ℝ) :=
    fun i ↦ continuous_const.inner (continuous_id.sub continuous_const)
  have hint_i : ∀ i ∈ Finset.univ,
      Integrable (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦ ⟪a i, q i - y i⟫_ℝ)
        (quantizerLayerMeasure d_t y) := fun i _ ↦
    integrable_quantizerLayerMeasure_of_continuous hd y ((hcont i).comp (continuous_apply i))
  rw [integral_finset_sum_fun Finset.univ hint_i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_quantizerLayerMeasure_eval hd y i (hcont i),
    integral_quantizerVecMeasure_inner_sub (hd i) (y i) (a i)]

/-- Weighted squared-error bound across agents under `quantizerLayerMeasure d_t y`. -/
theorem integral_quantizerLayerMeasure_weighted_sq_le {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y : Fin m → EuclideanSpace ℝ (Fin d))
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∫ q, ∑ i : Fin m, w i * ‖q i - y i‖ ^ 2 ∂quantizerLayerMeasure d_t y ≤
      ∑ i : Fin m, w i * ((d : ℝ) * (d_t i ^ 2 / 4)) := by
  have hcont : ∀ i : Fin m, Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - y i‖ ^ 2) :=
    fun i ↦ (continuous_id.sub continuous_const).norm.pow 2
  have hint_i : ∀ i ∈ Finset.univ,
      Integrable (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦ w i * ‖q i - y i‖ ^ 2)
        (quantizerLayerMeasure d_t y) := fun i _ ↦
    (integrable_quantizerLayerMeasure_of_continuous hd y
      ((hcont i).comp (continuous_apply i))).const_mul (w i)
  rw [integral_finset_sum_fun Finset.univ hint_i]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_const_mul, integral_quantizerLayerMeasure_eval hd y i (hcont i)]
  exact mul_le_mul_of_nonneg_left (integral_quantizerVecMeasure_norm_sub_sq_le (hd i) (y i)) (hw i)

/-- Cross-agent zero covariance $\mathbb{E}[\langle Q(y)_i - y_i, Q(y)_j - y_j \rangle] = 0$
for distinct agents $i \ne j$ under `quantizerLayerMeasure d_t y`. -/
lemma integral_quantizerLayerMeasure_cross_inner {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y : Fin m → EuclideanSpace ℝ (Fin d)) {i j : Fin m} (hij : i ≠ j) :
    ∫ q, ⟪q i - y i, q j - y j⟫_ℝ ∂quantizerLayerMeasure d_t y = 0 := by
  have : ∀ k : Fin m, IsProbabilityMeasure (quantizerVecMeasure (d_t k) (y k)) :=
    fun k ↦ isProbabilityMeasure_quantizerVecMeasure (hd k) (y k)
  have hind : IndepFun (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦ q i)
      (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦ q j) (quantizerLayerMeasure d_t y) := by
    rw [quantizerLayerMeasure_def]
    exact (ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).indepFun hij
  have hexpand : ∀ q : Fin m → EuclideanSpace ℝ (Fin d),
      ⟪q i - y i, q j - y j⟫_ℝ =
        ∑ ℓ : Fin d, ((q i).ofLp ℓ - (y i).ofLp ℓ) * ((q j).ofLp ℓ - (y j).ofLp ℓ) := by
    intro q
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [mul_comm]
  simp_rw [hexpand]
  have hcont_term : ∀ ℓ : Fin d, Continuous (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ((q i).ofLp ℓ - (y i).ofLp ℓ) * ((q j).ofLp ℓ - (y j).ofLp ℓ)) := by
    intro ℓ
    have hc : ∀ k : Fin m, Continuous (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
        (q k).ofLp ℓ - (y k).ofLp ℓ) :=
      fun k ↦ ((continuous_apply ℓ).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_apply k))).sub
        continuous_const
    exact (hc i).mul (hc j)
  rw [integral_finset_sum_fun Finset.univ (fun ℓ _ ↦
    integrable_quantizerLayerMeasure_of_continuous hd y (hcont_term ℓ))]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have hmeas_coord : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ℓ) :=
    (measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  have hind_ℓ : IndepFun (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦ (q i).ofLp ℓ - (y i).ofLp ℓ)
      (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦ (q j).ofLp ℓ - (y j).ofLp ℓ)
      (quantizerLayerMeasure d_t y) :=
    hind.comp (hmeas_coord.sub measurable_const) (hmeas_coord.sub measurable_const)
  have hmul : (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ((q i).ofLp ℓ - (y i).ofLp ℓ) * ((q j).ofLp ℓ - (y j).ofLp ℓ)) =
      (fun q ↦ (q i).ofLp ℓ - (y i).ofLp ℓ) * (fun q ↦ (q j).ofLp ℓ - (y j).ofLp ℓ) := rfl
  have hm₁ : AEStronglyMeasurable
      (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦ (q i).ofLp ℓ - (y i).ofLp ℓ)
      (quantizerLayerMeasure d_t y) :=
    ((hmeas_coord.sub measurable_const).comp (measurable_pi_apply i)).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable
      (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦ (q j).ofLp ℓ - (y j).ofLp ℓ)
      (quantizerLayerMeasure d_t y) :=
    ((hmeas_coord.sub measurable_const).comp (measurable_pi_apply j)).aestronglyMeasurable
  rw [hmul, hind_ℓ.integral_mul_eq_mul_integral hm₁ hm₂]
  have hzero : ∀ k : Fin m,
      ∫ q, ((q k).ofLp ℓ - (y k).ofLp ℓ) ∂quantizerLayerMeasure d_t y = 0 := by
    intro k
    have := isProbabilityMeasure_quantizerVecMeasure (hd k) (y k)
    have hcont_k : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ℓ - (y k).ofLp ℓ) :=
      ((continuous_apply ℓ).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).sub continuous_const
    have hint_k : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ℓ)
        (quantizerVecMeasure (d_t k) (y k)) :=
      integrable_quantizerVecMeasure_of_continuous (hd k) (y k)
        ((continuous_apply ℓ).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))
    rw [integral_quantizerLayerMeasure_eval hd y k hcont_k,
      integral_sub hint_k (integrable_const ((y k).ofLp ℓ)),
      integral_quantizerVecMeasure_coord (hd k) (y k) ℓ, integral_const]
    simp [Measure.real]
  rw [hzero i, zero_mul]

/-- Second-moment bound for any linear combination $\sum_i c_i (Q(y)_i - y_i)$ under
`quantizerLayerMeasure d_t y`, exploiting cross-agent independence. -/
theorem integral_quantizerLayerMeasure_sum_smul_norm_sq_le {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (y : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin m → ℝ) :
    ∫ q, ‖∑ i : Fin m, c i • (q i - y i)‖ ^ 2 ∂quantizerLayerMeasure d_t y ≤
      ∑ i : Fin m, c i ^ 2 * ((d : ℝ) * (d_t i ^ 2 / 4)) := by
  have hcont_pair : ∀ i j : Fin m,
      Continuous (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
        c i * c j * ⟪q i - y i, q j - y j⟫_ℝ) := fun i j ↦
    continuous_const.mul
      (((continuous_apply i).sub continuous_const).inner
        ((continuous_apply j).sub continuous_const))
  have hexpand : ∀ q : Fin m → EuclideanSpace ℝ (Fin d),
      ‖∑ i : Fin m, c i • (q i - y i)‖ ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, c i * c j * ⟪q i - y i, q j - y j⟫_ℝ := by
    intro q
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hexpand]
  rw [integral_finset_sum_fun Finset.univ (fun i _ ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦
      integrable_quantizerLayerMeasure_of_continuous hd y (hcont_pair i j))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_finset_sum_fun Finset.univ (fun j _ ↦
    integrable_quantizerLayerMeasure_of_continuous hd y (hcont_pair i j)),
    Finset.sum_eq_single i]
  · simp_rw [integral_const_mul, real_inner_self_eq_norm_sq]
    have hcont_i : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - y i‖ ^ 2) :=
      (continuous_id.sub continuous_const).norm.pow 2
    rw [integral_quantizerLayerMeasure_eval hd y i hcont_i, ← sq]
    exact mul_le_mul_of_nonneg_left
      (integral_quantizerVecMeasure_norm_sub_sq_le (hd i) (y i)) (sq_nonneg (c i))
  · intro j _ hji
    rw [integral_const_mul, integral_quantizerLayerMeasure_cross_inner hd y hji.symm, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every continuous real-valued function on pairs of agent layers is integrable under the
product quantizer measure. -/
lemma integrable_quantizerLayerProd_of_continuous {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (θ ψ : Fin m → EuclideanSpace ℝ (Fin d))
    {f : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : Continuous f) :
    Integrable f ((quantizerLayerMeasure d_t θ).prod (quantizerLayerMeasure d_t ψ)) := by
  have := isProbabilityMeasure_quantizerLayerMeasure hd θ
  have := isProbabilityMeasure_quantizerLayerMeasure hd ψ
  let R : ℝ := ∑ i : Fin m, Real.sqrt (d : ℝ) * d_t i
  have hR_nn : 0 ≤ R :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd i).le
  have hK : IsCompact (Metric.closedBall θ R ×ˢ Metric.closedBall ψ R) :=
    (isCompact_closedBall θ R).prod (isCompact_closedBall ψ R)
  have hKne : (Metric.closedBall θ R ×ˢ Metric.closedBall ψ R).Nonempty :=
    ⟨(θ, ψ), ⟨Metric.mem_closedBall.mpr (by rw [dist_self]; exact hR_nn),
      Metric.mem_closedBall.mpr (by rw [dist_self]; exact hR_nn)⟩⟩
  obtain ⟨p₀, _, hmax⟩ := hK.exists_isMaxOn hKne hf.norm.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable ‖f p₀‖ ?_
  have hae_ball : ∀ (y : Fin m → EuclideanSpace ℝ (Fin d)),
      ∀ᵐ q ∂quantizerLayerMeasure d_t y, q ∈ Metric.closedBall y R := by
    intro y
    filter_upwards [ae_norm_sub_le_quantizerLayerMeasure hd y] with q hq
    refine Metric.mem_closedBall.mpr ?_
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hR_nn]
    intro i
    exact (hq i).trans (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd j).le) (Finset.mem_univ i))
  filter_upwards [ae_prod_mem_prod (hae_ball θ) (hae_ball ψ)] with p hp
  exact hmax hp

/-- First-marginal integral formula on `(quantizerLayerMeasure d_t θ).prod
(quantizerLayerMeasure d_t ψ)`. -/
lemma integral_quantizerLayerProd_fst {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (θ ψ : Fin m → EuclideanSpace ℝ (Fin d))
    {g : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} (hg : Continuous g) :
    ∫ p, g p.1 ∂((quantizerLayerMeasure d_t θ).prod (quantizerLayerMeasure d_t ψ)) =
      ∫ q₁, g q₁ ∂quantizerLayerMeasure d_t θ := by
  have := isProbabilityMeasure_quantizerLayerMeasure hd θ
  have := isProbabilityMeasure_quantizerLayerMeasure hd ψ
  rw [integral_prod (f := fun p ↦ g p.1)
    (integrable_quantizerLayerProd_of_continuous hd θ ψ (hg.comp continuous_fst))]
  simp [integral_const]

/-- Second-marginal integral formula on `(quantizerLayerMeasure d_t θ).prod
(quantizerLayerMeasure d_t ψ)`. -/
lemma integral_quantizerLayerProd_snd {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (θ ψ : Fin m → EuclideanSpace ℝ (Fin d))
    {g : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} (hg : Continuous g) :
    ∫ p, g p.2 ∂((quantizerLayerMeasure d_t θ).prod (quantizerLayerMeasure d_t ψ)) =
      ∫ q₂, g q₂ ∂quantizerLayerMeasure d_t ψ := by
  have := isProbabilityMeasure_quantizerLayerMeasure hd θ
  have := isProbabilityMeasure_quantizerLayerMeasure hd ψ
  rw [integral_prod (f := fun p ↦ g p.2)
    (integrable_quantizerLayerProd_of_continuous hd θ ψ (hg.comp continuous_snd))]
  dsimp only
  rw [integral_const]
  simp

/-- Unbiasedness of `Q(θ)` against fixed weights `a` under the joint layer quantizer measure. -/
theorem integral_quantizerLayerProd_theta_sub_dot {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (θ ψ a : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∫ p, ∑ i : Fin m, ⟪a i, p.1 i - θ i⟫_ℝ ∂
      ((quantizerLayerMeasure d_t θ).prod (quantizerLayerMeasure d_t ψ)) = 0 := by
  have hcont : Continuous (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin m, ⟪a i, q i - θ i⟫_ℝ) := by fun_prop
  rw [integral_quantizerLayerProd_fst hd θ ψ hcont]
  exact integral_quantizerLayerMeasure_inner_sub hd θ a

/-- Unbiasedness of `Q(ψ)` against fixed weights `a` under the joint layer quantizer measure. -/
theorem integral_quantizerLayerProd_psi_sub_dot {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (θ ψ a : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∫ p, ∑ i : Fin m, ⟪a i, p.2 i - ψ i⟫_ℝ ∂
      ((quantizerLayerMeasure d_t θ).prod (quantizerLayerMeasure d_t ψ)) = 0 := by
  have hcont : Continuous (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin m, ⟪a i, q i - ψ i⟫_ℝ) := by fun_prop
  rw [integral_quantizerLayerProd_snd hd θ ψ hcont]
  exact integral_quantizerLayerMeasure_inner_sub hd ψ a

/-- Weighted squared-error bound for `Q(θ)` under the joint layer quantizer measure. -/
theorem integral_quantizerLayerProd_theta_weighted_sq_le {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (θ ψ : Fin m → EuclideanSpace ℝ (Fin d))
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∫ p, ∑ i : Fin m, w i * ‖p.1 i - θ i‖ ^ 2 ∂
      ((quantizerLayerMeasure d_t θ).prod (quantizerLayerMeasure d_t ψ)) ≤
      ∑ i : Fin m, w i * ((d : ℝ) * (d_t i ^ 2 / 4)) := by
  have hcont : Continuous (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin m, w i * ‖q i - θ i‖ ^ 2) := by fun_prop
  rw [integral_quantizerLayerProd_fst hd θ ψ hcont]
  exact integral_quantizerLayerMeasure_weighted_sq_le hd θ hw

/-- Weighted squared-error bound for `Q(ψ)` under the joint layer quantizer measure. -/
theorem integral_quantizerLayerProd_psi_weighted_sq_le {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (θ ψ : Fin m → EuclideanSpace ℝ (Fin d))
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∫ p, ∑ i : Fin m, w i * ‖p.2 i - ψ i‖ ^ 2 ∂
      ((quantizerLayerMeasure d_t θ).prod (quantizerLayerMeasure d_t ψ)) ≤
      ∑ i : Fin m, w i * ((d : ℝ) * (d_t i ^ 2 / 4)) := by
  have hcont : Continuous (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin m, w i * ‖q i - ψ i‖ ^ 2) := by fun_prop
  rw [integral_quantizerLayerProd_snd hd θ ψ hcont]
  exact integral_quantizerLayerMeasure_weighted_sq_le hd ψ hw

/-- Second-moment bound for linear combinations of `Q(θ) - θ` under the joint layer quantizer
measure. -/
theorem integral_quantizerLayerProd_theta_sum_smul_norm_sq_le {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (θ ψ : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin m → ℝ) :
    ∫ p, ‖∑ i : Fin m, c i • (p.1 i - θ i)‖ ^ 2 ∂
      ((quantizerLayerMeasure d_t θ).prod (quantizerLayerMeasure d_t ψ)) ≤
      ∑ i : Fin m, c i ^ 2 * ((d : ℝ) * (d_t i ^ 2 / 4)) := by
  have hcont : Continuous (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ‖∑ i : Fin m, c i • (q i - θ i)‖ ^ 2) := by fun_prop
  rw [integral_quantizerLayerProd_fst hd θ ψ hcont]
  exact integral_quantizerLayerMeasure_sum_smul_norm_sq_le hd θ c

/-- Second-moment bound for linear combinations of `Q(ψ) - ψ` under the joint layer quantizer
measure. -/
theorem integral_quantizerLayerProd_psi_sum_smul_norm_sq_le {m d : ℕ} {d_t : Fin m → ℝ}
    (hd : ∀ i, 0 < d_t i) (θ ψ : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin m → ℝ) :
    ∫ p, ‖∑ i : Fin m, c i • (p.2 i - ψ i)‖ ^ 2 ∂
      ((quantizerLayerMeasure d_t θ).prod (quantizerLayerMeasure d_t ψ)) ≤
      ∑ i : Fin m, c i ^ 2 * ((d : ℝ) * (d_t i ^ 2 / 4)) := by
  have hcont : Continuous (fun q : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ‖∑ i : Fin m, c i • (q i - ψ i)‖ ^ 2) := by fun_prop
  rw [integral_quantizerLayerProd_snd hd θ ψ hcont]
  exact integral_quantizerLayerMeasure_sum_smul_norm_sq_le hd ψ c

end VectorAndLayerQuantizerMoments

section AlgoProcessConditionalMoments

private lemma quantStepsize_pos_of_valid {m : ℕ} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ) (i : Fin m) :
    0 < quantStepsize (d0 i) (sigma i) t := by
  rw [isValidAlgoParams_iff] at hParams
  rw [quantStepsize_apply]
  exact div_pos (hParams.2.2.2.1 i) (Real.rpow_pos_of_pos (by positivity) _)

private def HasQuantizerCondLaw {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (d0 sigma : Fin m → ℝ)
    (θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t i, StronglyMeasurable[ℱ t] (θ t i)) ∧
    (∀ t i, StronglyMeasurable[ℱ t] (ψ t i)) ∧
    (∀ t i, Measurable (qθ t i)) ∧
    (∀ t i, Measurable (qψ t i)) ∧
    (∀ (t : ℕ)
      (φ : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
        (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ),
      Measurable (fun x :
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
          φ x.1 x.2.1 x.2.2.1 x.2.2.2) →
      (∃ M : ℝ, ∀ a b c e, |φ a b c e| ≤ M) →
      μ[(fun ω ↦ φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω)
          (fun i ↦ qθ t i ω) (fun i ↦ qψ t i ω)) | ℱ t] =ᵐ[μ]
        fun ω ↦ ∫ p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
            (Fin m → EuclideanSpace ℝ (Fin d)),
          φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω) p.1 p.2 ∂
            ((quantizerLayerMeasure (fun i ↦ quantStepsize (d0 i) (sigma i) t)
                (fun i ↦ θ t i ω)).prod
              (quantizerLayerMeasure (fun i ↦ quantStepsize (d0 i) (sigma i) t)
                (fun i ↦ ψ t i ω))))

private lemma hasQuantizerCondLaw_of_process {m d : ℕ} {Data Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ) :
    HasQuantizerCondLaw μ ℱ d0 sigma θ ψ qθ qψ := by
  rw [isAlgoStochasticProcess_def] at hProc
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := hProc
  exact ⟨h1, h2, h3, h4, h6⟩

private lemma hasQuantizerCondLaw_swap {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : HasQuantizerCondLaw μ ℱ d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) :
    HasQuantizerCondLaw μ ℱ d0 sigma ψ θ qψ qθ := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := hLaw
  refine ⟨h2, h1, h4, h3, fun t φ hφ_meas hφ_bdd ↦ ?_⟩
  let φ' : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun a b c e ↦ φ b a e c
  have hφ'_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      φ' x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    refine hφ_meas.comp (Measurable.prodMk (measurable_fst.comp measurable_snd)
      (Measurable.prodMk measurable_fst (Measurable.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
  obtain ⟨M, hM⟩ := hφ_bdd
  filter_upwards [h6 t φ' hφ'_meas ⟨M, fun a b c e ↦ hM b a e c⟩] with ω hω
  rw [hω]
  let d_t : Fin m → ℝ := fun i ↦ quantStepsize (d0 i) (sigma i) t
  have hd : ∀ i, 0 < d_t i := quantStepsize_pos_of_valid hParams t
  have := isProbabilityMeasure_quantizerLayerMeasure hd (fun i ↦ θ t i ω)
  have := isProbabilityMeasure_quantizerLayerMeasure hd (fun i ↦ ψ t i ω)
  exact integral_prod_swap
    (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      φ (fun i ↦ ψ t i ω) (fun i ↦ θ t i ω) p.1 p.2)

private lemma ae_quantizer_fst_coord_sub_le {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : HasQuantizerCondLaw μ ℱ d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin m) (ℓ : Fin d),
      |(qθ t i ω - θ t i ω).ofLp ℓ| ≤ quantStepsize (d0 i) (sigma i) t := by
  classical
  obtain ⟨hθ_adp, hψ_adp, hqθ_meas, hqψ_meas, hlaw⟩ := hLaw
  let d_t : Fin m → ℝ := fun i ↦ quantStepsize (d0 i) (sigma i) t
  have hd : ∀ i, 0 < d_t i := quantStepsize_pos_of_valid hParams t
  let S : Set ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) :=
    ⋂ (i : Fin m) (ℓ : Fin d), {x | |((x.2.2.1 i - x.1 i).ofLp ℓ)| ≤ d_t i}
  have hS : MeasurableSet S := by
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun ℓ ↦ ?_
    have hcoord : Measurable (fun x :
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
        (x.2.2.1 i - x.1 i).ofLp ℓ) :=
      ((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
        (((measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).sub
          ((measurable_pi_apply i).comp measurable_fst))
    exact measurableSet_le hcoord.norm measurable_const
  let φ : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun a b c e ↦ if (a, b, c, e) ∈ S then 1 else 0
  have hφ_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      φ x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    Measurable.ite hS measurable_const measurable_const
  have hce := hlaw t φ hφ_meas ⟨1, fun a b c e ↦ by dsimp [φ]; split_ifs <;> norm_num⟩
  let Z : Ω → ℝ := fun ω ↦
    φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω) (fun i ↦ qθ t i ω) (fun i ↦ qψ t i ω)
  have hZ_meas : Measurable Z :=
    hφ_meas.comp ((Measurable.of_eval fun i ↦ (hθ_adp t i).measurable.mono (ℱ.le t) le_rfl).prodMk
      ((Measurable.of_eval fun i ↦ (hψ_adp t i).measurable.mono (ℱ.le t) le_rfl).prodMk
        ((Measurable.of_eval fun i ↦ hqθ_meas t i).prodMk
          (Measurable.of_eval fun i ↦ hqψ_meas t i))))
  have hZ_int : Integrable Z μ :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp [Z, φ]; split_ifs <;> norm_num)
  have hrhs_one : ∀ ω : Ω,
      (∫ p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)),
        φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω) p.1 p.2 ∂
          ((quantizerLayerMeasure d_t (fun i ↦ θ t i ω)).prod
            (quantizerLayerMeasure d_t (fun i ↦ ψ t i ω)))) = 1 := by
    intro ω
    have := isProbabilityMeasure_quantizerLayerMeasure hd (fun i ↦ θ t i ω)
    have := isProbabilityMeasure_quantizerLayerMeasure hd (fun i ↦ ψ t i ω)
    have hae₁ : ∀ᵐ q₁ ∂quantizerLayerMeasure d_t (fun i ↦ θ t i ω),
        q₁ ∈ {q₁ | ∀ (i : Fin m) (ℓ : Fin d), |(q₁ i - θ t i ω).ofLp ℓ| ≤ d_t i} := by
      simp only [Set.mem_ofPred_eq]
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro ℓ
      simpa [WithLp.ofLp_sub] using
        ae_coord_abs_sub_le_quantizerLayerMeasure hd (fun j ↦ θ t j ω) i ℓ
    have heq_one : ∀ᵐ p ∂((quantizerLayerMeasure d_t (fun i ↦ θ t i ω)).prod
        (quantizerLayerMeasure d_t (fun i ↦ ψ t i ω))),
        φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω) p.1 p.2 = 1 := by
      filter_upwards [ae_prod_mem_prod hae₁ (ae_of_all _ fun _ ↦ Set.mem_univ _)] with p ⟨hp₁, _⟩
      have hpS : ((fun i ↦ θ t i ω), (fun i ↦ ψ t i ω), p.1, p.2) ∈ S := by
        simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]; exact hp₁
      exact ite_eq_left_iff.mpr fun h ↦ absurd hpS h
    have hprob_prod : IsProbabilityMeasure
        ((quantizerLayerMeasure d_t (fun i ↦ θ t i ω)).prod
          (quantizerLayerMeasure d_t (fun i ↦ ψ t i ω))) := inferInstance
    rw [integral_congr_ae heq_one, integral_const, smul_eq_mul, mul_one,
      Measure.real, measure_univ, ENNReal.toReal_one]
  have hint_Z : ∫ ω, Z ω ∂μ = 1 := by
    dsimp only [d_t] at hrhs_one
    rw [← integral_condExp (ℱ.le t), integral_congr_ae hce]
    simp_rw [hrhs_one]
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one]
  have h1Z_nonneg : ∀ ω : Ω, 0 ≤ 1 - Z ω := fun ω ↦ by
    dsimp [Z, φ]; split_ifs <;> norm_num
  have h1Z_int : Integrable (fun ω : Ω ↦ 1 - Z ω) μ :=
    (integrable_const 1).sub hZ_int
  have hint_1Z : ∫ ω, (1 - Z ω) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hZ_int, integral_const, smul_eq_mul, mul_one,
      Measure.real, measure_univ, ENNReal.toReal_one, hint_Z, sub_self]
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ h1Z_nonneg) h1Z_int).mp hint_1Z
  filter_upwards [hae_zero] with ω hω
  have hZ1 : Z ω = 1 := (sub_eq_zero.mp hω).symm
  have hmem :
      ((fun i ↦ θ t i ω), (fun i ↦ ψ t i ω), (fun i ↦ qθ t i ω), (fun i ↦ qψ t i ω)) ∈ S := by
    by_contra hnot
    have hZ0 : Z ω = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    linarith
  simp only [S, Set.mem_iInter, Set.mem_ofPred_eq] at hmem
  exact hmem

/-- Almost surely under `IsAlgoStochasticProcess`, every coordinate of `qθ t i - θ t i` is bounded
in absolute value by `quantStepsize (d0 i) (sigma i) t`. -/
lemma ae_quantizer_theta_coord_sub_le {m d : ℕ} {Data Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin m) (ℓ : Fin d),
      |(qθ t i ω - θ t i ω).ofLp ℓ| ≤ quantStepsize (d0 i) (sigma i) t :=
  ae_quantizer_fst_coord_sub_le (hasQuantizerCondLaw_of_process hProc) hParams t

/-- Almost surely under `IsAlgoStochasticProcess`, every coordinate of `qψ t i - ψ t i` is bounded
in absolute value by `quantStepsize (d0 i) (sigma i) t`. -/
lemma ae_quantizer_psi_coord_sub_le {m d : ℕ} {Data Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin m) (ℓ : Fin d),
      |(qψ t i ω - ψ t i ω).ofLp ℓ| ≤ quantStepsize (d0 i) (sigma i) t :=
  ae_quantizer_fst_coord_sub_le
    (hasQuantizerCondLaw_swap (hasQuantizerCondLaw_of_process hProc) hParams) hParams t

private lemma condExp_quantizer_fst_layerFun {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : HasQuantizerCondLaw μ ℱ d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    {h : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} (hh : Continuous h) :
    μ[fun ω ↦ h (fun i ↦ qθ t i ω - θ t i ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ ∫ p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)),
        h (fun i ↦ p.1 i - θ t i ω) ∂
          ((quantizerLayerMeasure (fun i ↦ quantStepsize (d0 i) (sigma i) t)
              (fun i ↦ θ t i ω)).prod
            (quantizerLayerMeasure (fun i ↦ quantStepsize (d0 i) (sigma i) t)
              (fun i ↦ ψ t i ω))) := by
  let d_t : Fin m → ℝ := fun i ↦ quantStepsize (d0 i) (sigma i) t
  have hd : ∀ i, 0 < d_t i := quantStepsize_pos_of_valid hParams t
  let clampLayer : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun Δ i ↦ clampVec (d_t i) (Δ i)
  have hclamp_meas : Measurable clampLayer :=
    Measurable.of_eval fun i ↦ (measurable_clampVec (d_t i)).comp (measurable_pi_apply i)
  let R_box : ℝ := ∑ i : Fin m, Real.sqrt (d : ℝ) * d_t i
  have hR_nn : 0 ≤ R_box :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd i).le
  obtain ⟨Δ₀, _, hmax⟩ :=
    (isCompact_closedBall (0 : Fin m → EuclideanSpace ℝ (Fin d)) R_box).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr hR_nn) hh.norm.continuousOn
  let φ : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun a _ c _ ↦ h (clampLayer (fun i ↦ c i - a i))
  have hφ_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      φ x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    refine hh.measurable.comp (hclamp_meas.comp (Measurable.of_eval fun i ↦ ?_))
    exact ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).sub
      ((measurable_pi_apply i).comp measurable_fst)
  have hφ_bdd : ∃ M : ℝ, ∀ a b c e, |φ a b c e| ≤ M := by
    refine ⟨‖h Δ₀‖, fun a b c e ↦ hmax (Metric.mem_closedBall.mpr ?_)⟩
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hR_nn]
    intro i
    exact (clampVec_norm_le (hd i).le _).trans (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd j).le) (Finset.mem_univ i))
  have hce := hLaw.2.2.2.2 t φ hφ_meas hφ_bdd
  have hlhs_ae : (fun ω ↦ φ (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω)
      (fun i ↦ qθ t i ω) (fun i ↦ qψ t i ω)) =ᵐ[μ]
      fun ω ↦ h (fun i ↦ qθ t i ω - θ t i ω) := by
    filter_upwards [ae_quantizer_fst_coord_sub_le hLaw hParams t] with ω hω
    exact congrArg h (funext fun i ↦ clampVec_eq_self (hω i))
  refine (condExp_congr_ae hlhs_ae).symm.trans (hce.trans (ae_of_all _ fun ω ↦ ?_))
  have := isProbabilityMeasure_quantizerLayerMeasure hd (fun i ↦ θ t i ω)
  have := isProbabilityMeasure_quantizerLayerMeasure hd (fun i ↦ ψ t i ω)
  have hae₁ : ∀ᵐ q₁ ∂quantizerLayerMeasure
      (fun i ↦ quantStepsize (d0 i) (sigma i) t) (fun i ↦ θ t i ω),
      q₁ ∈ {q₁ | ∀ (i : Fin m) (ℓ : Fin d), |(q₁ i - θ t i ω).ofLp ℓ| ≤ d_t i} := by
    simp only [Set.mem_ofPred_eq]
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro ℓ
    simpa [d_t, WithLp.ofLp_sub] using
      ae_coord_abs_sub_le_quantizerLayerMeasure hd (fun j ↦ θ t j ω) i ℓ
  refine integral_congr_ae ?_
  filter_upwards [ae_prod_mem_prod hae₁ (ae_of_all _ fun _ ↦ Set.mem_univ _)] with p ⟨hp₁, _⟩
  exact congrArg h (funext fun i ↦ clampVec_eq_self (hp₁ i))

/-- **Conditional variance bound for `qθ`**: weighted quantization variance given `ℱ t` is bounded
almost surely by $\sum_i w_i d (d_{t,i}^2 / 4)$. -/
theorem condExp_quantizer_theta_weighted_sq_le {m d : ℕ} {Data Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    μ[fun ω ↦ ∑ i : Fin m, w i * ‖qθ t i ω - θ t i ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun _ ↦ ∑ i : Fin m, w i * ((d : ℝ) * (quantStepsize (d0 i) (sigma i) t ^ 2 / 4)) := by
  have hh : Continuous (fun Δ : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin m, w i * ‖Δ i‖ ^ 2) :=
    by fun_prop
  filter_upwards [condExp_quantizer_fst_layerFun (hasQuantizerCondLaw_of_process hProc)
    hParams t hh] with ω hω
  rw [hω]
  exact integral_quantizerLayerProd_theta_weighted_sq_le
    (quantStepsize_pos_of_valid hParams t) (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω) hw

/-- **Conditional variance bound for `qψ`**: weighted quantization variance given `ℱ t` is bounded
almost surely by $\sum_i w_i d (d_{t,i}^2 / 4)$. -/
theorem condExp_quantizer_psi_weighted_sq_le {m d : ℕ} {Data Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    μ[fun ω ↦ ∑ i : Fin m, w i * ‖qψ t i ω - ψ t i ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun _ ↦ ∑ i : Fin m, w i * ((d : ℝ) * (quantStepsize (d0 i) (sigma i) t ^ 2 / 4)) := by
  have hh : Continuous (fun Δ : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin m, w i * ‖Δ i‖ ^ 2) :=
    by fun_prop
  filter_upwards [condExp_quantizer_fst_layerFun
    (hasQuantizerCondLaw_swap (hasQuantizerCondLaw_of_process hProc) hParams)
    hParams t hh] with ω hω
  rw [hω]
  exact integral_quantizerLayerProd_theta_weighted_sq_le
    (quantStepsize_pos_of_valid hParams t) (fun i ↦ ψ t i ω) (fun i ↦ θ t i ω) hw

/-- Conditional second-moment bound for linear combinations of `qθ t - θ t` given `ℱ t`. -/
theorem condExp_quantizer_theta_sum_smul_norm_sq_le {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ) (c : Fin m → ℝ) :
    μ[fun ω ↦ ‖∑ i : Fin m, c i • (qθ t i ω - θ t i ω)‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun _ ↦ ∑ i : Fin m, c i ^ 2 * ((d : ℝ) * (quantStepsize (d0 i) (sigma i) t ^ 2 / 4)) := by
  have hh : Continuous (fun Δ : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ‖∑ i : Fin m, c i • Δ i‖ ^ 2) := by fun_prop
  filter_upwards [condExp_quantizer_fst_layerFun (hasQuantizerCondLaw_of_process hProc)
    hParams t hh] with ω hω
  rw [hω]
  exact integral_quantizerLayerProd_theta_sum_smul_norm_sq_le
    (quantStepsize_pos_of_valid hParams t) (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω) c

/-- Conditional second-moment bound for linear combinations of `qψ t - ψ t` given `ℱ t`. -/
theorem condExp_quantizer_psi_sum_smul_norm_sq_le {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ) (c : Fin m → ℝ) :
    μ[fun ω ↦ ‖∑ i : Fin m, c i • (qψ t i ω - ψ t i ω)‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun _ ↦ ∑ i : Fin m, c i ^ 2 * ((d : ℝ) * (quantStepsize (d0 i) (sigma i) t ^ 2 / 4)) := by
  have hh : Continuous (fun Δ : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ‖∑ i : Fin m, c i • Δ i‖ ^ 2) := by fun_prop
  filter_upwards [condExp_quantizer_fst_layerFun
    (hasQuantizerCondLaw_swap (hasQuantizerCondLaw_of_process hProc) hParams)
    hParams t hh] with ω hω
  rw [hω]
  exact integral_quantizerLayerProd_theta_sum_smul_norm_sq_le
    (quantStepsize_pos_of_valid hParams t) (fun i ↦ ψ t i ω) (fun i ↦ θ t i ω) c

private lemma condExp_quantizer_fst_inner_eq_zero {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hLaw : HasQuantizerCondLaw μ ℱ d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    (g : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d))
    (hg_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ g x.1 x.2))
    (hg_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i‖) μ) :
    μ[fun ω ↦ ∑ i : Fin m,
        ⟪g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i, qθ t i ω - θ t i ω⟫_ℝ | ℱ t] =ᵐ[μ] 0 := by
  obtain ⟨hθ_adp, hψ_adp, hqθ_meas, hqψ_meas, hlaw⟩ := hLaw
  let d_t : Fin m → ℝ := fun i ↦ quantStepsize (d0 i) (sigma i) t
  have hd : ∀ i, 0 < d_t i := quantStepsize_pos_of_valid hParams t
  let B : ℝ := ∑ i : Fin m, Real.sqrt (d : ℝ) * d_t i
  have hθ_meas : Measurable (fun ω ↦ fun j ↦ θ t j ω) :=
    Measurable.of_eval fun j ↦ (hθ_adp t j).measurable.mono (ℱ.le t) le_rfl
  have hψ_meas : Measurable (fun ω ↦ fun j ↦ ψ t j ω) :=
    Measurable.of_eval fun j ↦ (hψ_adp t j).measurable.mono (ℱ.le t) le_rfl
  have hqθ_layer : Measurable (fun ω ↦ fun j ↦ qθ t j ω) :=
    Measurable.of_eval fun j ↦ hqθ_meas t j
  have hae_norm : ∀ᵐ ω ∂μ, ∀ i : Fin m, ‖qθ t i ω - θ t i ω‖ ≤ Real.sqrt (d : ℝ) * d_t i := by
    filter_upwards
      [ae_quantizer_fst_coord_sub_le ⟨hθ_adp, hψ_adp, hqθ_meas, hqψ_meas, hlaw⟩ hParams t]
      with ω hω i
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ ℓ : Fin d, ‖(qθ t i ω - θ t i ω).ofLp ℓ‖ ^ 2 ≤ (d : ℝ) * d_t i ^ 2 := by
      calc ∑ ℓ : Fin d, ‖(qθ t i ω - θ t i ω).ofLp ℓ‖ ^ 2
          = ∑ ℓ : Fin d, |(qθ t i ω - θ t i ω).ofLp ℓ| ^ 2 := by
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; simp [Real.norm_eq_abs]
        _ ≤ ∑ _ℓ : Fin d, d_t i ^ 2 := Finset.sum_le_sum fun ℓ _ ↦ sq_le_sq.mpr
              (by rw [abs_of_pos (hd i), abs_abs]; exact hω i ℓ)
        _ = (d : ℝ) * d_t i ^ 2 := by simp
    calc Real.sqrt (∑ ℓ : Fin d, ‖(qθ t i ω - θ t i ω).ofLp ℓ‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * d_t i ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (d : ℝ) * d_t i := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (hd i).le]
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin m,
    ⟪g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i, qθ t i ω - θ t i ω⟫_ℝ
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_fst.inner continuous_snd).measurable.comp
        (((measurable_pi_apply i).comp (hg_meas.comp (hθ_meas.prodMk hψ_meas))).prodMk
          (((measurable_pi_apply i).comp hqθ_layer).sub ((measurable_pi_apply i).comp hθ_meas)))
  have hZ_dom : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ ∑ i : Fin m,
      ‖g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i‖ * (Real.sqrt (d : ℝ) * d_t i) := by
    filter_upwards [hae_norm] with ω hω
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hω i) (norm_nonneg _)))
  have hdom_int : Integrable (fun ω ↦ ∑ i : Fin m,
      ‖g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i‖ * (Real.sqrt (d : ℝ) * d_t i)) μ :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦ (hg_int i).mul_const _
  have hZ_int : Integrable Z μ := hdom_int.mono' hZ_meas.aestronglyMeasurable hZ_dom
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hZ_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    aestronglyMeasurable_const).symm
  simp only [integral_zero]
  let ZK : ℕ → Ω → ℝ := fun K ω ↦ ∑ i : Fin m,
    ⟪clampVec (K : ℝ) (g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i), qθ t i ω - θ t i ω⟫_ℝ
  have hZK_ce : ∀ K : ℕ, μ[ZK K | ℱ t] =ᵐ[μ] 0 := by
    intro K
    let φK : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
        (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun a b c _ ↦ ∑ i : Fin m, ⟪clampVec (K : ℝ) (g a b i), clampVec (d_t i) (c i - a i)⟫_ℝ
    have hφK_meas : Measurable (fun x :
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
        φK x.1 x.2.1 x.2.2.1 x.2.2.2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (continuous_fst.inner continuous_snd).measurable.comp
          (((measurable_clampVec (K : ℝ)).comp ((measurable_pi_apply i).comp
            (hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))).prodMk
            ((measurable_clampVec (d_t i)).comp (((measurable_pi_apply i).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd))).sub
              ((measurable_pi_apply i).comp measurable_fst))))
    have hφK_bdd : ∃ M : ℝ, ∀ a b c e, |φK a b c e| ≤ M := by
      refine ⟨(m : ℝ) * (Real.sqrt (d : ℝ) * (K : ℝ)) * B, fun a b c e ↦ ?_⟩
      calc |φK a b c e|
          ≤ ∑ i : Fin m, ‖⟪clampVec (K : ℝ) (g a b i), clampVec (d_t i) (c i - a i)⟫_ℝ‖ := by
              simpa [Real.norm_eq_abs] using norm_sum_le Finset.univ fun i ↦
                ⟪clampVec (K : ℝ) (g a b i), clampVec (d_t i) (c i - a i)⟫_ℝ
        _ ≤ ∑ i : Fin m, (Real.sqrt (d : ℝ) * (K : ℝ)) * B :=
              Finset.sum_le_sum fun i _ ↦ (norm_inner_le_norm _ _).trans (mul_le_mul
                (clampVec_norm_le (Nat.cast_nonneg K) _)
                ((clampVec_norm_le (hd i).le _).trans (Finset.single_le_sum
                  (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd j).le) (Finset.mem_univ i)))
                (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg K)))
        _ = (m : ℝ) * (Real.sqrt (d : ℝ) * (K : ℝ)) * B := by simp [mul_assoc]
    have hceK := hlaw t φK hφK_meas hφK_bdd
    have hlhsK : (fun ω ↦ φK (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω)
        (fun j ↦ qθ t j ω) (fun j ↦ qψ t j ω)) =ᵐ[μ] ZK K := by
      filter_upwards [ae_quantizer_fst_coord_sub_le
          ⟨hθ_adp, hψ_adp, hqθ_meas, hqψ_meas, hlaw⟩ hParams t]
        with ω hω
      dsimp [φK, ZK]; exact Finset.sum_congr rfl fun i _ ↦ by rw [clampVec_eq_self (hω i)]
    refine (condExp_congr_ae hlhsK).symm.trans (hceK.trans (ae_of_all _ fun ω ↦ ?_))
    dsimp only
    have := isProbabilityMeasure_quantizerLayerMeasure hd (fun j ↦ θ t j ω)
    have := isProbabilityMeasure_quantizerLayerMeasure hd (fun j ↦ ψ t j ω)
    have hae₁ : ∀ᵐ q₁ ∂quantizerLayerMeasure
        (fun i ↦ quantStepsize (d0 i) (sigma i) t) (fun i ↦ θ t i ω),
        q₁ ∈ {q₁ | ∀ (i : Fin m) (ℓ : Fin d), |(q₁ i - θ t i ω).ofLp ℓ| ≤ d_t i} := by
      simp only [Set.mem_ofPred_eq]
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro ℓ
      simpa [d_t, WithLp.ofLp_sub] using
        ae_coord_abs_sub_le_quantizerLayerMeasure hd (fun j ↦ θ t j ω) i ℓ
    have heq_inner : ∀ᵐ p ∂((quantizerLayerMeasure
        (fun i ↦ quantStepsize (d0 i) (sigma i) t) (fun i ↦ θ t i ω)).prod
        (quantizerLayerMeasure
          (fun i ↦ quantStepsize (d0 i) (sigma i) t) (fun i ↦ ψ t i ω))),
        φK (fun i ↦ θ t i ω) (fun i ↦ ψ t i ω) p.1 p.2 =
          ∑ i : Fin m, ⟪clampVec (K : ℝ) (g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i),
            p.1 i - θ t i ω⟫_ℝ := by
      filter_upwards [ae_prod_mem_prod hae₁ (ae_of_all _ fun _ ↦ Set.mem_univ _)] with p ⟨hp₁, _⟩
      dsimp [φK]; exact Finset.sum_congr rfl fun i _ ↦ by rw [clampVec_eq_self (hp₁ i)]
    refine (integral_congr_ae heq_inner).trans ?_
    exact integral_quantizerLayerProd_theta_sub_dot hd (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω)
      (fun i ↦ clampVec (K : ℝ) (g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i))
  have hZK_meas : ∀ K : ℕ, Measurable (ZK K) := fun K ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_fst.inner continuous_snd).measurable.comp
        (((measurable_clampVec (K : ℝ)).comp ((measurable_pi_apply i).comp
          (hg_meas.comp (hθ_meas.prodMk hψ_meas)))).prodMk
          (((measurable_pi_apply i).comp hqθ_layer).sub ((measurable_pi_apply i).comp hθ_meas)))
  have hZK_dom : ∀ K : ℕ, ∀ᵐ ω ∂μ, ‖ZK K ω‖ ≤ ∑ i : Fin m,
      ‖g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i‖ * (Real.sqrt (d : ℝ) * d_t i) := by
    intro K
    filter_upwards [hae_norm] with ω hω
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (hω i) (norm_nonneg _) (norm_nonneg _)))
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    simp only [clampVec, Real.norm_eq_abs, sq_le_sq, abs_abs]
    let v := g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i
    by_cases hle : |v.ofLp ℓ| ≤ (K : ℝ)
    · rw [clampR_eq_self hle]
    · push Not at hle
      exact (clampR_abs_le (Nat.cast_nonneg K) (v.ofLp ℓ)).trans hle.le
  have hZK_int : ∀ K : ℕ, Integrable (ZK K) μ :=
    fun K ↦ hdom_int.mono' (hZK_meas K).aestronglyMeasurable (hZK_dom K)
  have hZK_lim : ∀ ω : Ω, Tendsto (fun K : ℕ ↦ ZK K ω) atTop (𝓝 (Z ω)) := by
    intro ω
    have hev : ∀ᶠ K : ℕ in atTop, ZK K ω = Z ω := by
      let Mω : ℝ := ∑ i : Fin m, ∑ ℓ : Fin d, |(g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i).ofLp ℓ|
      obtain ⟨N, hN⟩ := exists_nat_ge Mω
      refine Filter.eventually_atTop.mpr ⟨N, fun K hK ↦ ?_⟩
      dsimp [ZK, Z]
      refine Finset.sum_congr rfl fun i _ ↦
        congrArg (fun v ↦ ⟪v, qθ t i ω - θ t i ω⟫_ℝ) (clampVec_eq_self fun ℓ ↦ ?_)
      have h1 : |(g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i).ofLp ℓ| ≤
          ∑ ℓ' : Fin d, |(g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i).ofLp ℓ'| :=
        Finset.single_le_sum
          (f := fun ℓ' : Fin d ↦ |(g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i).ofLp ℓ'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ℓ)
      have h2 : (∑ ℓ' : Fin d, |(g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i).ofLp ℓ'|) ≤ Mω :=
        Finset.single_le_sum
          (f := fun j : Fin m ↦
            ∑ ℓ' : Fin d, |(g (fun j' ↦ θ t j' ω) (fun j' ↦ ψ t j' ω) j).ofLp ℓ'|)
          (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact (h1.trans h2).trans (hN.trans (Nat.cast_le.mpr hK))
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := μ.restrict s) (fun ω ↦ ∑ i : Fin m,
      ‖g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i‖ * (Real.sqrt (d : ℝ) * d_t i))
    (fun K ↦ (hZK_meas K).aestronglyMeasurable) hdom_int.integrableOn
    (fun K ↦ ae_restrict_of_ae (hZK_dom K)) (ae_of_all _ hZK_lim)
  have hset_zero : ∀ K : ℕ, ∫ ω in s, ZK K ω ∂μ = 0 := fun K ↦ by
    rw [← setIntegral_condExp (ℱ.le t) (hZK_int K) hs]
    refine (setIntegral_congr_ae (ℱ.le t s hs) ?_).trans
      (integral_zero (μ := μ.restrict s) (G := ℝ))
    filter_upwards [hZK_ce K] with ω hω _; rw [hω]; rfl
  simp_rw [hset_zero] at htend
  exact (tendsto_nhds_unique htend tendsto_const_nhds).symm

/-- **Conditional zero-mean inner product for `qθ`**: for any measurable functional
`g (θ t) (ψ t)` whose norm is integrable, the conditional expectation of
$\sum_i \langle g_i(\theta_t, \psi_t), Q(\theta_t^i) - \theta_t^i \rangle$ given `ℱ t` vanishes
almost surely. -/
theorem condExp_quantizer_theta_inner_eq_zero {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    (g : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d))
    (hg_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ g x.1 x.2))
    (hg_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i‖) μ) :
    μ[fun ω ↦ ∑ i : Fin m,
        ⟪g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i, qθ t i ω - θ t i ω⟫_ℝ | ℱ t] =ᵐ[μ] 0 :=
  condExp_quantizer_fst_inner_eq_zero (hasQuantizerCondLaw_of_process hProc)
    hParams t g hg_meas hg_int

/-- **Conditional zero-mean inner product for `qψ`**: for any measurable functional
`g (θ t) (ψ t)` whose norm is integrable, the conditional expectation of
$\sum_i \langle g_i(\theta_t, \psi_t), Q(\psi_t^i) - \psi_t^i \rangle$ given `ℱ t` vanishes
almost surely. -/
theorem condExp_quantizer_psi_inner_eq_zero {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    (g : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d))
    (hg_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ g x.1 x.2))
    (hg_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i‖) μ) :
    μ[fun ω ↦ ∑ i : Fin m,
        ⟪g (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) i, qψ t i ω - ψ t i ω⟫_ℝ | ℱ t] =ᵐ[μ] 0 := by
  let g' : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d) := fun b a ↦ g a b
  have hg'_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ g' x.1 x.2) :=
    hg_meas.comp (measurable_snd.prodMk measurable_fst)
  exact condExp_quantizer_fst_inner_eq_zero
    (hasQuantizerCondLaw_swap (hasQuantizerCondLaw_of_process hProc) hParams)
    hParams t g' hg'_meas hg_int

end AlgoProcessConditionalMoments

section Remark1StrongConnectivity

/-- Strong connectivity of the directed communication graph $\mathcal{G}_A$ induced by weight
matrix $A \in \mathbb{R}^{m \times m}$ (where directed edge $u \to v$ exists iff $A_{v,u} > 0$). -/
def IsStronglyConnectedWeights {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ r i : Fin m, ∃ (k : ℕ) (γ : Fin (k + 1) → Fin m),
    γ 0 = r ∧ γ ⟨k, Nat.lt_succ_self k⟩ = i ∧
      ∀ s : Fin k, 0 < A (γ s.succ) (γ s.castSucc)

lemma isStronglyConnectedWeights_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    IsStronglyConnectedWeights A =
      (∀ r i : Fin m, ∃ (k : ℕ) (γ : Fin (k + 1) → Fin m),
        γ 0 = r ∧ γ ⟨k, Nat.lt_succ_self k⟩ = i ∧
          ∀ s : Fin k, 0 < A (γ s.succ) (γ s.castSucc)) := by rfl

@[simp]
lemma isStronglyConnectedWeights_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} :
    IsStronglyConnectedWeights A ↔
      ∀ r i : Fin m, ∃ (k : ℕ) (γ : Fin (k + 1) → Fin m),
        γ 0 = r ∧ γ ⟨k, Nat.lt_succ_self k⟩ = i ∧
          ∀ s : Fin k, 0 < A (γ s.succ) (γ s.castSucc) := Iff.rfl

/-- Reversing walks shows that $\mathcal{G}_{A^T}$ is strongly connected whenever $\mathcal{G}_A$
is strongly connected. -/
lemma IsStronglyConnectedWeights.transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsStronglyConnectedWeights A) :
    IsStronglyConnectedWeights A.transpose := by
  rw [isStronglyConnectedWeights_iff] at hA ⊢
  intro r i
  obtain ⟨k, γ, hγ0, hγk, hstep⟩ := hA i r
  refine ⟨k, fun t ↦ γ ⟨k - t.1, by omega⟩, by simpa using hγk, by simpa using hγ0, fun s ↦ ?_⟩
  dsimp only [Matrix.transpose_apply]
  let s' : Fin k := ⟨k - (s.1 + 1), by omega⟩
  have h1 : (⟨k - s.castSucc.1, by omega⟩ : Fin (k + 1)) = s'.succ := by ext; simp [s']; omega
  have h2 : (⟨k - s.succ.1, by omega⟩ : Fin (k + 1)) = s'.castSucc := by ext; simp [s']
  rw [h1, h2]; exact hstep s'

/-- Every strongly connected weight graph admits a directed spanning tree rooted at every
vertex $r \in \mathrm{Fin}\, m$. -/
lemma IsStronglyConnectedWeights.hasDirectedSpanningTree {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsStronglyConnectedWeights A) (r : Fin m) :
    HasDirectedSpanningTree A r := by
  rw [isStronglyConnectedWeights_iff] at hA; rw [hasDirectedSpanningTree_iff]
  intro i
  obtain ⟨k₀, γ₀, hγ₀0, hγ₀k, hstep₀⟩ := hA r i
  induction k₀ using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkm : k < m
    · exact ⟨k, γ₀, hkm, hγ₀0, hγ₀k, hstep₀⟩
    · have hcard : Fintype.card (Fin m) < Fintype.card (Fin (k + 1)) := by simp; omega
      obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt γ₀ hcard
      suffices hcut : ∀ (u v : Fin (k + 1)), u < v → γ₀ u = γ₀ v →
          ∃ (k' : ℕ) (γ' : Fin (k' + 1) → Fin m),
            k' < m ∧ γ' 0 = r ∧ γ' ⟨k', Nat.lt_succ_self k'⟩ = i ∧
              ∀ s : Fin k', 0 < A (γ' s.succ) (γ' s.castSucc) by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact hcut a b hlt heq
        · exact hcut b a hgt heq.symm
      intro u v huv huv_eq
      have huv_nat : u.1 < v.1 := huv
      have hv_lt : v.1 < k + 1 := v.2
      let d_len : ℕ := v.1 - u.1
      have hd_pos : 0 < d_len := Nat.sub_pos_of_lt huv_nat
      have hd_le : d_len ≤ k := by dsimp [d_len]; omega
      let k' : ℕ := k - d_len
      let γ' : Fin (k' + 1) → Fin m := fun t ↦
        if t.1 ≤ u.1 then γ₀ ⟨t.1, by omega⟩ else γ₀ ⟨t.1 + d_len, by omega⟩
      have hγ'0 : γ' 0 = r := by dsimp [γ']; simp [hγ₀0]
      have hγ'k : γ' ⟨k', Nat.lt_succ_self k'⟩ = i := by
        dsimp [γ']; split_ifs with hle
        · have hu_eq : (⟨k', by dsimp [k', d_len] at hle ⊢; omega⟩ : Fin (k + 1)) = u := by
            ext; dsimp [k', d_len] at hle ⊢; omega
          have hv_eq : v = ⟨k, Nat.lt_succ_self k⟩ := by
            ext; dsimp [k', d_len] at hle ⊢; omega
          rw [hu_eq, huv_eq, hv_eq, hγ₀k]
        · have hv_eq : (⟨k' + d_len, by dsimp [k', d_len]; omega⟩ : Fin (k + 1)) =
              ⟨k, Nat.lt_succ_self k⟩ := by ext; dsimp [k', d_len]; omega
          rw [hv_eq, hγ₀k]
      have hstep' : ∀ s : Fin k', 0 < A (γ' s.succ) (γ' s.castSucc) := by
        intro s; dsimp [γ']
        by_cases hs1 : s.1 + 1 ≤ u.1
        · have hs0 : s.1 ≤ u.1 := Nat.le_of_succ_le hs1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hs0 h)]
          exact hstep₀ ⟨s.1, by omega⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
          by_cases hs0 : s.1 ≤ u.1
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs0 h)]
            have hsu : γ₀ ⟨s.1, by omega⟩ = γ₀ u := congrArg γ₀ (Fin.ext (by dsimp; omega))
            have hsv : γ₀ ⟨s.1 + 1 + d_len, by omega⟩ = γ₀ (⟨v.1, by omega⟩ : Fin k).succ :=
              congrArg γ₀ (Fin.ext (by dsimp [d_len]; omega))
            rw [hsu, huv_eq, hsv]; exact hstep₀ ⟨v.1, by omega⟩
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs0)]
            have hsv1 : γ₀ ⟨s.1 + 1 + d_len, by omega⟩ =
                γ₀ (⟨s.1 + d_len, by omega⟩ : Fin k).succ :=
              congrArg γ₀ (Fin.ext (by dsimp [d_len]; omega))
            rw [hsv1]; exact hstep₀ ⟨s.1 + d_len, by omega⟩
      exact ih k' (by dsimp [k']; omega) γ' hγ'0 hγ'k hstep'

/-- **Remark 1**: Strong connectivity of the induced communication graphs $\mathcal{G}_R$ and
$\mathcal{G}_C$ (together with standard Laplacian sign and row/column-sum conditions) implies both
Assumption 4 (`HasSpanningTreeWeights R C`) and strict positivity of the normalized left Perron
eigenvector (`HasPositiveLeftEigenvector R`). -/
theorem remark1_stronglyConnected_implies_assumption4_and_posEigenvector {m : ℕ}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hm : 0 < m)
    (hR_off : ∀ i j, i ≠ j → 0 ≤ R i j) (hC_off : ∀ i j, i ≠ j → 0 ≤ C i j)
    (hR_diag : ∀ i, R i i < 0 ∧ 0 < 1 + R i i) (hC_diag : ∀ i, C i i < 0 ∧ 0 < 1 + C i i)
    (hR_row : ∀ i, ∑ j : Fin m, R i j = 0) (hC_col : ∀ i, ∑ j : Fin m, C j i = 0)
    (hR_sc : IsStronglyConnectedWeights R) (hC_sc : IsStronglyConnectedWeights C) :
    HasSpanningTreeWeights R C ∧ HasPositiveLeftEigenvector R := by
  let r₀ : Fin m := ⟨0, hm⟩
  have hRC : HasSpanningTreeWeights R C :=
    hasSpanningTreeWeights_iff.mpr ⟨hR_off, hC_off, hR_diag, hC_diag, hR_row, hC_col,
      ⟨r₀, hR_sc.hasDirectedSpanningTree r₀, hC_sc.transpose.hasDirectedSpanningTree r₀⟩⟩
  refine ⟨hRC, hasPositiveLeftEigenvector_iff.mpr ?_⟩
  let u := leftPerronVec R C hRC
  refine ⟨u, fun i ↦ ?_, sum_leftPerronVec hRC, fun j ↦ congrFun (leftPerronVec_vecMul hRC) j⟩
  obtain ⟨r, _, _, hur, _⟩ := exists_commonRoot_pos_perronVec hRC
  obtain ⟨k, γ, _, hγ0, hγk, hstep⟩ :=
    (hasDirectedSpanningTree_iff.mp (hR_sc.hasDirectedSpanningTree i)) r
  have hnn : ∀ x y, 0 ≤ (1 + R) x y := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simpa using (hR_diag x).2.le
    · simpa [Matrix.one_apply, hxy] using hR_off x y hxy
  have hpow_nn : ∀ t : ℕ, ∀ x y, 0 ≤ ((1 + R) ^ t) x y := fun t ↦ by
    induction t with
    | zero => intro x y; by_cases hxy : x = y <;> simp [hxy]
    | succ t ih =>
      intro x y; rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hnn x z) (ih z y)
  have hwalk : ∀ t : ℕ, (ht : t ≤ k) →
      0 < ((1 + R) ^ t) (γ ⟨t, Nat.lt_succ_of_le ht⟩) i := fun t ↦ by
    induction t with
    | zero => intro _; simp [hγ0]
    | succ t ih =>
      intro ht
      let s : Fin k := ⟨t, ht⟩
      have hne : γ s.succ ≠ γ s.castSucc := fun heq ↦ by
        have hpos := hstep s; rw [heq] at hpos; exact lt_asymm hpos (hR_diag _).1
      have hP_pos : 0 < (1 + R) (γ s.succ) (γ s.castSucc) := by
        simpa [Matrix.one_apply, hne] using hstep s
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (hnn _ z) (hpow_nn t z i))
        ⟨γ s.castSucc, Finset.mem_univ _, mul_pos hP_pos (ih (Nat.le_of_lt ht))⟩
  have hk_pos : 0 < ((1 + R) ^ k) r i := by simpa [hγk] using hwalk k le_rfl
  have hu_pow : ∀ t : ℕ, u ᵥ* ((1 + R) ^ t) = u := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, leftPerronVec_vecMul hRC]
  rw [← congrFun (hu_pow k) i]
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (leftPerronVec_nonneg hRC x) (hpow_nn k x i))
    ⟨r, Finset.mem_univ r, mul_pos hur hk_pos⟩

end Remark1StrongConnectivity

end

end Papers.arxiv_2605_29845
