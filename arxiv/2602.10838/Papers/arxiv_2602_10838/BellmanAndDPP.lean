module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, David Šiška, Lukasz Szpruch,
   "Mirror descent actor-critic methods for entropy regularised MDPs in general spaces:
   stability and convergence", arXiv:2602.10838, https://arxiv.org/abs/2602.10838. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10838.Defs
public import Papers.arxiv_2602_10838.OccupancyAndKL
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Bellman Operators, Dynamic Programming, and Performance Difference (`arXiv:2602.10838`)

Fixed-point theory for the on-policy and optimal entropy-regularised Bellman operators, the
Dynamic Programming Principle (`thm:dynamics_programming`), `Q^π_τ`-realisability
(`as:linearmdp`), KL-sensitivity bounds for `Q^π_τ`, and the Performance Difference Lemma
(`lem:performance_diff`) under standard Lean axioms.

## Main declarations

* `policyBellmanQOp`, `policyQValueBB`, `norm_policyQValueBB_le_of_kl_bound`,
  `norm_policyQValueBB_sub_le`: contractive on-policy `Q`-Bellman operator, fixed point `Q^π_τ`,
  KL-bounded norm bound (`lemma:everyhing_bdd_if_KL_bdd`), and two-policy `Q`-difference bound.
* `policyBellmanVOp`, `policyVValueBB`, `policyQValueBB_eq_qFromVFun`,
  `policyVValueBB_eq_integral_q_add_kl`, `softAdvantage_integral_eq_zero`,
  `policyValueEReal_eq_policyVValueBB`, `expectedPolicyValueEReal_eq_policyVValueBB`:
  contractive on-policy `V`-Bellman operator and identification with `policyValueEReal`.
* `optSoftBellmanVOp`, `optValueBB`, `optQValueBB`, `optPolicy`,
  `policyValueEReal_ge_optValueBB`, `expectedPolicyValueEReal_ge_optValueBB`,
  `policyVValueBB_optPolicy_le`, `integral_policyVValueBB_optPolicy_le`:
  Dynamic Programming Principle (`thm:dynamics_programming`) over all Markov policies.
* `IsQRealizable`: linear `Q^π_τ`-realisability (`as:linearmdp`).
* `performance_difference_eq`, `performance_difference_advantage_eq`,
  `performance_difference_pointwise_eq`, `performance_difference_advantage_pointwise_eq`:
  Performance Difference Lemma (`lem:performance_diff`).

## Source correspondence

* `arxiv_11_02-3.tex`: Sections 1.3 and 2, Appendix B
  (`Eq. (3)`, `Eq. (8)`, `Eq. (10)`, lines
  `L957-994`).

## Formalization Notes

None in this module (`norm_policyQValueBB_sub_le` retains `‖pi.normalizedLogDensityBB‖` and
`‖policyQValueBB ... pi‖` explicitly without assuming an unproved uniform `KL ≤ R ⇒ |l_n| ≤ B`
bound).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_10838

section IntegralHelpers

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private theorem abs_add3_le (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  (abs_add_le (x + y) z).trans (add_le_add (abs_add_le x y) le_rfl)

private theorem abs_integral_le_of_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν) {M : ℝ}
    (hM : ∀ x : α, |f x| ≤ M) : |∫ x : α, f x ∂ν| ≤ M :=
  abs_integral_le_integral_abs.trans ((integral_mono hf.abs (integrable_const M) hM).trans_eq <|
    by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])

private theorem integrable_slice (f : BoundedBorelMap (S × A) ℝ) (s : S)
    (ν : Measure A) [IsFiniteMeasure ν] : Integrable (fun a : A ↦ f (s, a)) ν :=
  ((f.compL (fun a : A ↦ (s, a)) measurable_prodMk_left).integrable ν).congr
    (ae_of_all _ fun a ↦ BoundedBorelMap.compL_apply _ _ _ a)

private theorem integrable_logDensity_slice {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) (ν : Measure A) [IsFiniteMeasure ν] :
    Integrable (fun a : A ↦ pi.logDensity s a) ν :=
  (integrable_slice pi.logDensityBB s ν).congr
    (ae_of_all _ fun a ↦ AdmissiblePolicy.logDensityBB_apply pi (s, a))

private theorem integrable_toReal_klDiv_slice {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (ν : Measure S) [IsFiniteMeasure ν] :
    Integrable (fun s : S ↦ (klDiv (pi.toKernel s) μ).toReal) ν :=
  Integrable.of_bound pi.measurable_toReal_klDiv_toKernel.aestronglyMeasurable
    (2 * ‖pi.potential‖) (ae_of_all _ fun s ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact pi.toReal_klDiv_toKernel_le_two_mul_norm s)

private theorem integral_bb_le_norm {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (f : BoundedBorelMap α ℝ) :
    |∫ x : α, f x ∂ν| ≤ ‖f‖ :=
  abs_integral_le_of_le ν (f.integrable ν) f.norm_coe_le_norm

private theorem abs_expectedCost_le (c : BoundedBorelMap (S × A) ℝ) (pi : Kernel S A)
    [IsMarkovKernel pi] (s : S) : |expectedCost c pi s| ≤ ‖c‖ :=
  (expectedCost_def c pi s).symm ▸ abs_integral_le_of_le (pi s) (integrable_slice c s _)
    fun a ↦ c.norm_coe_le_norm (s, a)

private theorem integrable_expectedCost (c : BoundedBorelMap (S × A) ℝ) (pi : Kernel S A)
    [IsMarkovKernel pi] (ν : Measure S) [IsFiniteMeasure ν] : Integrable (expectedCost c pi) ν :=
  Integrable.of_bound (measurable_expectedCost c pi).aestronglyMeasurable ‖c‖
    (ae_of_all _ fun s ↦ abs_expectedCost_le c pi s)

private theorem integrable_integral_bb_kernel {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (κ : Kernel α β) [IsMarkovKernel κ] (v : BoundedBorelMap β ℝ)
    (ν : Measure α) [IsFiniteMeasure ν] : Integrable (fun x : α ↦ ∫ y : β, v y ∂(κ x)) ν :=
  Integrable.of_bound v.measurable.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    ‖v‖ (ae_of_all _ fun x ↦ integral_bb_le_norm (κ x) v)

private theorem integrable_integral_slice_kernel (κ : Kernel S A) [IsMarkovKernel κ]
    (f : BoundedBorelMap (S × A) ℝ) (ν : Measure S) [IsFiniteMeasure ν] :
    Integrable (fun s : S ↦ ∫ a : A, f (s, a) ∂(κ s)) ν :=
  Integrable.of_bound
    (f.measurable.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun s ↦ abs_integral_le_of_le (κ s) (integrable_slice f s _)
      fun a ↦ f.norm_coe_le_norm (s, a))

private theorem integrable_slice_mul_integral_P (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (v : BoundedBorelMap S ℝ) (s : S) (ν : Measure A) [IsFiniteMeasure ν] :
    Integrable (fun a : A ↦ γ * ∫ s' : S, v s' ∂(P (s, a))) ν :=
  Integrable.of_bound (measurable_const.mul
    (v.measurable.stronglyMeasurable.integral_kernel.measurable.comp
      measurable_prodMk_left)).aestronglyMeasurable (|γ| * ‖v‖) (ae_of_all _ fun a ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (integral_bb_le_norm (P (s, a)) v) (abs_nonneg γ))

private theorem integrable_exp_neg_div (μ : Measure A) [IsProbabilityMeasure μ]
    (q : BoundedBorelMap (S × A) ℝ) {τ : ℝ} (hτ : 0 < τ) (s : S) :
    Integrable (fun a : A ↦ Real.exp (-q (s, a) / τ)) μ :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp
    ((q.measurable.comp measurable_prodMk_left).neg.div_const τ)).aestronglyMeasurable
    (Real.exp (‖q‖ / τ)) (ae_of_all _ fun a ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by linarith [(abs_le.mp (q.norm_coe_le_norm (s, a))).1]) hτ.le))

private theorem lintegral_klDiv_toKernel_eq {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (ν : Measure S) [IsFiniteMeasure ν] :
    ∫⁻ s' : S, klDiv (pi.toKernel s') μ ∂ν =
      ENNReal.ofReal (∫ s' : S, (klDiv (pi.toKernel s') μ).toReal ∂ν) := by
  rw [lintegral_congr_ae (ae_of_all _ fun s' ↦ (ENNReal.ofReal_toReal
      (pi.klDiv_toKernel_ne_top s')).symm), ← ofReal_integral_eq_lintegral_ofReal
    (integrable_toReal_klDiv_slice pi ν) (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]

private theorem integral_comp_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] (ν : Measure α) [IsFiniteMeasure ν]
    (f : BoundedBorelMap β ℝ) :
    ∫ y : β, f y ∂(κ ∘ₘ ν) = ∫ x : α, ∫ y : β, f y ∂(κ x) ∂ν := by
  have hint := f.integrable (κ ∘ₘ ν)
  rw [Measure.comp_eq_comp_const_apply] at hint ⊢; rw [Kernel.integral_comp hint]
  simp [Kernel.const_apply]

private theorem integral_stateActionKernel (pi : Kernel S A) [IsMarkovKernel pi]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) :
    ∫ p : S × A, f p ∂(stateActionKernel pi s) = ∫ a : A, f (s, a) ∂(pi s) := by
  rw [stateActionKernel_apply, MeasureTheory.integral_prod _ (f.integrable _)]
  exact integral_dirac' _ s
    (f.measurable.stronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.const S (pi s)))

private theorem integral_jointStepKernel (P : Kernel (S × A) S) [IsMarkovKernel P]
    (pi : Kernel S A) [IsMarkovKernel pi] (f : BoundedBorelMap (S × A) ℝ) (sa : S × A) :
    ∫ p : S × A, f p ∂(jointStepKernel P pi sa) =
      ∫ s' : S, ∫ a' : A, f (s', a') ∂(pi s') ∂(P sa) := by
  have hint : Integrable f (jointStepKernel P pi sa) := f.integrable _
  rw [jointStepKernel_def] at hint ⊢; rw [Kernel.integral_comp hint]
  exact integral_congr_ae (ae_of_all _ fun s' ↦ integral_stateActionKernel pi f s')

private theorem integral_stateStepKernel (P : Kernel (S × A) S) [IsMarkovKernel P]
    (pi : Kernel S A) [IsMarkovKernel pi] (v : BoundedBorelMap S ℝ) (s : S) :
    ∫ s' : S, v s' ∂(stateStepKernel P pi s) =
      ∫ a : A, ∫ s' : S, v s' ∂(P (s, a)) ∂(pi s) := by
  have hint : Integrable v (stateStepKernel P pi s) := v.integrable _
  rw [stateStepKernel_def] at hint ⊢; rw [Kernel.integral_comp hint]
  let g := BoundedBorelMap.ofFunction (fun sa : S × A ↦ ∫ s' : S, v s' ∂(P sa))
    v.measurable.stronglyMeasurable.integral_kernel.measurable
    ⟨‖v‖, norm_nonneg v, fun sa ↦ integral_bb_le_norm (P sa) v⟩
  simpa [g] using integral_stateActionKernel pi g s

private theorem integral_qFromVFun (P : Kernel (S × A) S) [IsMarkovKernel P]
    (pi : Kernel S A) [IsMarkovKernel pi] (c : BoundedBorelMap (S × A) ℝ) (γ : ℝ)
    (v : BoundedBorelMap S ℝ) (s : S) :
    ∫ a : A, qFromVFun P c γ v (s, a) ∂(pi s) =
      expectedCost c pi s + γ * ∫ s' : S, v s' ∂(stateStepKernel P pi s) := by
  rw [show (fun a : A ↦ qFromVFun P c γ v (s, a)) = fun a : A ↦
      c (s, a) + γ * ∫ s' : S, v s' ∂(P (s, a)) from funext fun a ↦ qFromVFun_def P c γ v (s, a),
    integral_add (integrable_slice c s _) (integrable_slice_mul_integral_P P γ v s _),
    integral_const_mul, expectedCost_def, integral_stateStepKernel P pi v s]

private theorem qFromVFun_sub (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ : ℝ) (v w : BoundedBorelMap S ℝ) (sa : S × A) :
    qFromVFun P c γ v sa - qFromVFun P c γ w sa = γ * ∫ s' : S, (v - w) s' ∂(P sa) := by
  rw [qFromVFun_def, qFromVFun_def, add_sub_add_left_eq_sub, ← mul_sub,
    ← integral_sub (v.integrable _) (w.integrable _)]
  simp only [BoundedBorelMap.sub_apply]

private theorem abs_pow_integral_le (κ : Kernel S S) [IsMarkovKernel κ]
    {g : S → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_le : ∀ s' : S, |g s'| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (n : ℕ) (s : S) :
    |γ ^ n * ∫ s' : S, g s' ∂((κ ^ n) s)| ≤ M * γ ^ n := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ n), mul_comm M]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_le ((κ ^ n) s)
    (Integrable.of_bound hg_meas.aestronglyMeasurable M (ae_of_all _ hg_le)) hg_le)
    (pow_nonneg hγ₀ n)

private theorem summable_pow_integral (κ : Kernel S S) [IsMarkovKernel κ]
    {g : S → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_le : ∀ s' : S, |g s'| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    Summable fun n : ℕ ↦ γ ^ n * ∫ s' : S, g s' ∂((κ ^ n) s) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left M) fun n ↦ by
    simpa [Real.norm_eq_abs] using abs_pow_integral_le κ hg_meas hg_le hγ₀ n s

private theorem measurable_tsum_pow_integral (κ : Kernel S S) [IsMarkovKernel κ]
    {g : S → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_le : ∀ s' : S, |g s'| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Measurable fun s : S ↦ ∑' n : ℕ, γ ^ n * ∫ s' : S, g s' ∂((κ ^ n) s) :=
  measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦
    measurable_const.mul (hg_meas.stronglyMeasurable.integral_kernel (κ := κ ^ n)).measurable)
    (tendsto_pi_nhds.mpr fun s ↦
      (summable_pow_integral κ hg_meas hg_le hγ₀ hγ₁ s).hasSum.tendsto_sum_nat)

private theorem abs_tsum_pow_integral_le (κ : Kernel S S) [IsMarkovKernel κ]
    {g : S → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_le : ∀ s' : S, |g s'| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    |∑' n : ℕ, γ ^ n * ∫ s' : S, g s' ∂((κ ^ n) s)| ≤ M / (1 - γ) := by
  have hs := summable_pow_integral κ hg_meas hg_le hγ₀ hγ₁ s
  simp_rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum
    (fun n ↦ by rw [Real.norm_eq_abs]; exact abs_pow_integral_le κ hg_meas hg_le hγ₀ n s)
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left M)).trans_eq <| by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_mul_inv])

private theorem integrable_tsum_pow_integral (κ : Kernel S S) [IsMarkovKernel κ]
    {g : S → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_le : ∀ s' : S, |g s'| ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : Measure S) [IsFiniteMeasure ρ] :
    Integrable (fun s : S ↦ ∑' n : ℕ, γ ^ n * ∫ s' : S, g s' ∂((κ ^ n) s)) ρ :=
  Integrable.of_bound
    (measurable_tsum_pow_integral κ hg_meas hg_le hγ₀ hγ₁).aestronglyMeasurable (M / (1 - γ))
    (ae_of_all _ fun s ↦ abs_tsum_pow_integral_le κ hg_meas hg_le hγ₀ hγ₁ s)

private theorem summable_kl_series (P : Kernel (S × A) S) [IsMarkovKernel P]
    {μ : Measure A} [IsProbabilityMeasure μ] {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 ≤ τ) (pi : AdmissiblePolicy S A μ) (s : S) :
    Summable fun n : ℕ ↦ τ * γ ^ n *
      ∫ s' : S, (klDiv (pi.toKernel s') μ).toReal ∂(((stateStepKernel P pi.toKernel) ^ n) s) := by
  have hle (s' : S) : |τ * (klDiv (pi.toKernel s') μ).toReal| ≤ τ * (2 * ‖pi.potential‖) := by
    rw [abs_mul, abs_of_nonneg hτ, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (pi.toReal_klDiv_toKernel_le_two_mul_norm s') hτ
  exact (summable_pow_integral (stateStepKernel P pi.toKernel)
    (pi.measurable_toReal_klDiv_toKernel.const_mul τ) hle hγ₀ hγ₁ s).congr
      fun n ↦ by rw [integral_const_mul]; ring

private theorem klSeries_eq_ofReal (P : Kernel (S × A) S) [IsMarkovKernel P]
    {μ : Measure A} [IsProbabilityMeasure μ] {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 ≤ τ) (pi : AdmissiblePolicy S A μ) (s : S) :
    (∑' n : ℕ, ENNReal.ofReal (τ * γ ^ n) *
        ∫⁻ s' : S, klDiv (pi.toKernel s') μ ∂(((stateStepKernel P pi.toKernel) ^ n) s)) =
      ENNReal.ofReal (∑' n : ℕ, τ * γ ^ n * ∫ s' : S,
        (klDiv (pi.toKernel s') μ).toReal ∂(((stateStepKernel P pi.toKernel) ^ n) s)) := by
  simp_rw [lintegral_klDiv_toKernel_eq pi _,
    ← ENNReal.ofReal_mul (mul_nonneg hτ (pow_nonneg hγ₀ _))]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (mul_nonneg hτ (pow_nonneg hγ₀ n))
    (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg))
    (summable_kl_series P hγ₀ hγ₁ hτ pi s)).symm

private theorem tendsto_pow_integral_zero (κ : Kernel S S) [IsMarkovKernel κ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v : BoundedBorelMap S ℝ) (s : S) :
    Filter.Tendsto (fun N : ℕ ↦ γ ^ N * ∫ s' : S, v s' ∂((κ ^ N) s)) Filter.atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun N : ℕ ↦ ‖v‖ * γ ^ N)
    (fun _ ↦ norm_nonneg _) (fun N ↦ by
      rw [Real.norm_eq_abs]; exact abs_pow_integral_le κ v.measurable v.norm_coe_le_norm hγ₀ N s)
    (by simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul ‖v‖))

private theorem tsum_sub_shift {u : ℕ → ℝ} {C r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hu : ∀ n : ℕ, |u n| ≤ C * r ^ n) : ∑' n : ℕ, (u n - u (n + 1)) = u 0 := by
  have hsumm : Summable u := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_left C)
    fun n ↦ (Real.norm_eq_abs (u n)).symm ▸ hu n
  rw [hsumm.tsum_sub ((summable_nat_add_iff 1).mpr hsumm), hsumm.tsum_eq_zero_add]; ring

private theorem measurable_qFromVFun (P : Kernel (S × A) S) (c : BoundedBorelMap (S × A) ℝ)
    (γ : ℝ) (v : BoundedBorelMap S ℝ) : Measurable (qFromVFun P c γ v) := by
  rw [show qFromVFun P c γ v = fun sa : S × A ↦ c sa + γ * ∫ s' : S, v s' ∂(P sa) from
    funext (qFromVFun_def P c γ v)]
  exact c.measurable.add
    (measurable_const.mul v.measurable.stronglyMeasurable.integral_kernel.measurable)

private noncomputable def qFromVFunBB (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ : ℝ) (v : BoundedBorelMap S ℝ) :
    BoundedBorelMap (S × A) ℝ :=
  BoundedBorelMap.ofFunction (qFromVFun P c γ v) (measurable_qFromVFun P c γ v)
    ⟨‖c‖ + |γ| * ‖v‖, by positivity, fun sa ↦ by
      rw [qFromVFun_def]; refine (abs_add_le _ _).trans ?_; rw [abs_mul]; gcongr
      exacts [c.norm_coe_le_norm sa, integral_bb_le_norm (P sa) v]⟩

@[simp]
private theorem qFromVFunBB_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ : ℝ) (v : BoundedBorelMap S ℝ) (sa : S × A) :
    qFromVFunBB P c γ v sa = qFromVFun P c γ v sa :=
  BoundedBorelMap.ofFunction_apply _ _ _ sa

end IntegralHelpers

section PolicyQBellman

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Joint measurability of `(s, a) ↦ policyBellmanQFun P c μ γ τ pi.toKernel f (s, a)`. -/
@[fun_prop]
theorem measurable_policyBellmanQFun (P : Kernel (S × A) S) (c : BoundedBorelMap (S × A) ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] (γ τ : ℝ) (pi : AdmissiblePolicy S A μ)
    (f : BoundedBorelMap (S × A) ℝ) :
    Measurable (policyBellmanQFun P c μ γ τ pi.toKernel f) := by
  rw [show policyBellmanQFun P c μ γ τ pi.toKernel f = fun sa : S × A ↦
      c sa + γ * ∫ p : S × A, f p ∂(jointStepKernel P pi.toKernel sa) +
        τ * γ * ∫ s' : S, (klDiv (pi.toKernel s') μ).toReal ∂(P sa) from
    funext (policyBellmanQFun_def P c μ γ τ pi.toKernel f)]
  exact (c.measurable.add
    (measurable_const.mul f.measurable.stronglyMeasurable.integral_kernel.measurable)).add
    (measurable_const.mul
      pi.measurable_toReal_klDiv_toKernel.stronglyMeasurable.integral_kernel.measurable)

/-- Uniform bound on `policyBellmanQFun P c μ γ τ pi.toKernel f`. -/
theorem bounded_policyBellmanQFun (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (pi : AdmissiblePolicy S A μ) (f : BoundedBorelMap (S × A) ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ sa : S × A, |policyBellmanQFun P c μ γ τ pi.toKernel f sa| ≤ M := by
  refine ⟨‖c‖ + |γ| * ‖f‖ + |τ * γ| * (2 * ‖pi.potential‖), by positivity, fun sa ↦ ?_⟩
  rw [policyBellmanQFun_def]
  have hf_int := integral_bb_le_norm (jointStepKernel P pi.toKernel sa) f
  have hkl_int := abs_integral_le_of_le (P sa) (integrable_toReal_klDiv_slice pi (P sa))
    fun s' ↦ (abs_of_nonneg ENNReal.toReal_nonneg).trans_le
      (pi.toReal_klDiv_toKernel_le_two_mul_norm s')
  refine (abs_add3_le _ _ _).trans ?_; rw [abs_mul, abs_mul]; gcongr
  exact c.norm_coe_le_norm sa

/-- On-policy Bellman operator `T^π_τ : B_b(S × A) → B_b(S × A)` for an admissible policy `pi`. -/
noncomputable def policyBellmanQOp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (pi : AdmissiblePolicy S A μ) (f : BoundedBorelMap (S × A) ℝ) :
    BoundedBorelMap (S × A) ℝ :=
  BoundedBorelMap.ofFunction (policyBellmanQFun P c μ γ τ pi.toKernel f)
    (measurable_policyBellmanQFun P c μ γ τ pi f)
    (bounded_policyBellmanQFun P c μ γ τ pi f)

@[simp]
theorem policyBellmanQOp_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (pi : AdmissiblePolicy S A μ) (f : BoundedBorelMap (S × A) ℝ) (sa : S × A) :
    policyBellmanQOp P c μ γ τ pi f sa = policyBellmanQFun P c μ γ τ pi.toKernel f sa :=
  BoundedBorelMap.ofFunction_apply _ _ _ sa

/-- `policyBellmanQOp` is `γ`-Lipschitz on `BoundedBorelMap (S × A) ℝ` for `0 ≤ γ`. -/
theorem norm_policyBellmanQOp_sub_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (τ : ℝ) (pi : AdmissiblePolicy S A μ)
    (f g : BoundedBorelMap (S × A) ℝ) :
    ‖policyBellmanQOp P c μ γ τ pi f - policyBellmanQOp P c μ γ τ pi g‖ ≤ γ * ‖f - g‖ := by
  refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun sa ↦ ?_
  rw [BoundedBorelMap.sub_apply, policyBellmanQOp_apply, policyBellmanQOp_apply,
    policyBellmanQFun_def, policyBellmanQFun_def, Real.norm_eq_abs, add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub (f.integrable _) (g.integrable _),
    abs_mul, abs_of_nonneg hγ₀]
  exact mul_le_mul_of_nonneg_left (by
    simpa [BoundedBorelMap.sub_apply] using
      integral_bb_le_norm (jointStepKernel P pi.toKernel sa) (f - g)) hγ₀

/-- On-policy Bellman `Q`-operator `policyBellmanQOp` is contracting with factor `⟨γ, hγ₀⟩`. -/
theorem contractingWith_policyBellmanQOp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) (pi : AdmissiblePolicy S A μ) :
    ContractingWith ⟨γ, hγ₀⟩ (policyBellmanQOp P c μ γ τ pi) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; exact norm_policyBellmanQOp_sub_le P c μ hγ₀ τ pi f g

/-- Unique on-policy entropy-regularised state-action value function `Q^π_τ ∈ B_b(S × A)`. -/
noncomputable def policyQValueBB (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ) :
    BoundedBorelMap (S × A) ℝ :=
  (contractingWith_policyBellmanQOp P c μ hγ₀ hγ₁ τ pi).fixedPoint _

theorem policyQValueBB_fixedPt (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ) :
    policyBellmanQOp P c μ γ τ pi (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi) =
      policyQValueBB P c μ γ τ hγ₀ hγ₁ pi :=
  (contractingWith_policyBellmanQOp P c μ hγ₀ hγ₁ τ pi).fixedPoint_isFixedPt

theorem policyQValueBB_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ) (sa : S × A) :
    policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa =
      policyBellmanQFun P c μ γ τ pi.toKernel (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi) sa := by
  simpa [policyBellmanQOp_apply] using
    (DFunLike.congr_fun (policyQValueBB_fixedPt P c μ γ τ hγ₀ hγ₁ pi) sa).symm

theorem policyQValueBB_unique (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ)
    {f : BoundedBorelMap (S × A) ℝ} (hf : policyBellmanQOp P c μ γ τ pi f = f) :
    f = policyQValueBB P c μ γ τ hγ₀ hγ₁ pi :=
  (contractingWith_policyBellmanQOp P c μ hγ₀ hγ₁ τ pi).fixedPoint_unique hf

/-- Norm bound on `Q^π_τ` from a uniform KL bound (`lemma:everyhing_bdd_if_KL_bdd`). -/
theorem norm_policyQValueBB_le_of_kl_bound (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) {R : ℝ} (hR : 0 ≤ R)
    (pi : AdmissiblePolicy S A μ) (hkl : ∀ s : S, (klDiv (pi.toKernel s) μ).toReal ≤ R) :
    ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ pi‖ ≤ (‖c‖ + τ * γ * R) / (1 - γ) := by
  set Q := policyQValueBB P c μ γ τ hγ₀ hγ₁ pi
  have hle : ‖Q‖ ≤ ‖c‖ + γ * ‖Q‖ + τ * γ * R := by
    refine (BoundedBorelMap.norm_le (by positivity)).mpr fun sa ↦ ?_
    rw [Real.norm_eq_abs, policyQValueBB_apply, policyBellmanQFun_def]
    have hQ_int := integral_bb_le_norm (jointStepKernel P pi.toKernel sa) Q
    have hkl_le := abs_integral_le_of_le (P sa) (integrable_toReal_klDiv_slice pi (P sa))
      fun s' ↦ by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hkl s'
    refine (abs_add3_le _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hγ₀, abs_of_nonneg (mul_nonneg hτ hγ₀)]
    gcongr; exact c.norm_coe_le_norm sa
  exact (le_div_iff₀ (sub_pos.mpr hγ₁)).mpr (by linarith)

/-- Two-policy `Q`-value stability estimate (retaining `‖pi.normalizedLogDensityBB‖` and
`‖policyQValueBB ... pi‖` explicitly). -/
theorem norm_policyQValueBB_sub_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) {D : ℝ} (hD : 0 ≤ D)
    (pi' pi : AdmissiblePolicy S A μ)
    (hkl : ∀ s : S, (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal ≤ D) :
    ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ pi' - policyQValueBB P c μ γ τ hγ₀ hγ₁ pi‖ ≤
      (γ / (1 - γ)) * ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ pi‖ * Real.sqrt (2 * D) +
        (τ * γ / (1 - γ)) * (D + ‖pi.normalizedLogDensityBB‖ * Real.sqrt (2 * D)) := by
  set Q' := policyQValueBB P c μ γ τ hγ₀ hγ₁ pi'
  set Q := policyQValueBB P c μ γ τ hγ₀ hγ₁ pi
  let I₁ (s' : S) := ∫ a' : A, Q' (s', a') ∂(pi'.toKernel s')
  let I₂ (s' : S) := ∫ a' : A, Q (s', a') ∂(pi'.toKernel s')
  let I₃ (s' : S) := ∫ a' : A, Q (s', a') ∂(pi.toKernel s')
  have hbound : ‖Q' - Q‖ ≤ γ * ‖Q' - Q‖ + γ * ‖Q‖ * Real.sqrt (2 * D) +
      τ * γ * (D + ‖pi.normalizedLogDensityBB‖ * Real.sqrt (2 * D)) := by
    refine (BoundedBorelMap.norm_le (by positivity)).mpr fun sa ↦ ?_
    rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]
    have hi1 := integrable_integral_slice_kernel pi'.toKernel Q' (P sa)
    have hi2 := integrable_integral_slice_kernel pi'.toKernel Q (P sa)
    have hi3 := integrable_integral_slice_kernel pi.toKernel Q (P sa)
    have h1 : |∫ s' : S, (I₁ s' - I₂ s') ∂(P sa)| ≤ ‖Q' - Q‖ := by
      refine abs_integral_le_of_le (P sa) (hi1.sub hi2) fun s' ↦ ?_
      dsimp only [Pi.sub_apply]
      rw [← integral_sub (integrable_slice Q' s' _) (integrable_slice Q s' _)]
      exact abs_integral_le_of_le (pi'.toKernel s')
        ((integrable_slice Q' s' _).sub (integrable_slice Q s' _)) fun a' ↦ by
          simpa [BoundedBorelMap.sub_apply] using (Q' - Q).norm_coe_le_norm (s', a')
    have h2 : |∫ s' : S, (I₂ s' - I₃ s') ∂(P sa)| ≤ ‖Q‖ * Real.sqrt (2 * D) :=
      abs_integral_le_of_le (P sa) (hi2.sub hi3) fun s' ↦
        (abs_integral_sub_integral_le_sqrt_two_mul_klDiv
          (Q.measurable.comp measurable_prodMk_left) (fun a' ↦ Q.norm_coe_le_norm (s', a'))
          (pi'.klDiv_toKernel_toKernel_ne_top pi s')).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hkl s') (by norm_num)))
            (norm_nonneg Q))
    have h3 : |∫ s' : S, ((klDiv (pi'.toKernel s') μ).toReal -
          (klDiv (pi.toKernel s') μ).toReal) ∂(P sa)| ≤
          D + ‖pi.normalizedLogDensityBB‖ * Real.sqrt (2 * D) :=
      abs_integral_le_of_le (P sa) ((integrable_toReal_klDiv_slice pi' (P sa)).sub
        (integrable_toReal_klDiv_slice pi (P sa))) fun s' ↦
          (pi'.toReal_klDiv_toKernel_sub_toReal_klDiv_toKernel_le pi s').trans <|
            add_le_add (hkl s') (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hkl s') (by norm_num)))
              (norm_nonneg _))
    have hdecomp : Q' sa - Q sa =
        γ * ∫ s' : S, (I₁ s' - I₂ s') ∂(P sa) + γ * ∫ s' : S, (I₂ s' - I₃ s') ∂(P sa) +
          τ * γ * ∫ s' : S, ((klDiv (pi'.toKernel s') μ).toReal -
            (klDiv (pi.toKernel s') μ).toReal) ∂(P sa) := by
      rw [policyQValueBB_apply P c μ γ τ hγ₀ hγ₁ pi' sa,
        policyQValueBB_apply P c μ γ τ hγ₀ hγ₁ pi sa, policyBellmanQFun_def,
        policyBellmanQFun_def, integral_jointStepKernel P pi'.toKernel Q' sa,
        integral_jointStepKernel P pi.toKernel Q sa, integral_sub hi1 hi2, integral_sub hi2 hi3,
        integral_sub (integrable_toReal_klDiv_slice pi' (P sa))
          (integrable_toReal_klDiv_slice pi (P sa))]
      ring
    rw [hdecomp]; refine (abs_add3_le _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hγ₀, abs_of_nonneg (mul_nonneg hτ hγ₀)]
    have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hγ₀)
      (mul_le_mul_of_nonneg_left h2 hγ₀)) (mul_le_mul_of_nonneg_left h3 (mul_nonneg hτ hγ₀))
    linarith
  rw [show (γ / (1 - γ)) * ‖Q‖ * Real.sqrt (2 * D) +
        (τ * γ / (1 - γ)) * (D + ‖pi.normalizedLogDensityBB‖ * Real.sqrt (2 * D)) =
      (γ * ‖Q‖ * Real.sqrt (2 * D) +
        τ * γ * (D + ‖pi.normalizedLogDensityBB‖ * Real.sqrt (2 * D))) / (1 - γ) by ring]
  exact (le_div_iff₀ (sub_pos.mpr hγ₁)).mpr (by linarith)

end PolicyQBellman

section PolicyVBellman

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Measurability of `s ↦ policyBellmanVFun P c μ γ τ pi.toKernel v s`. -/
@[fun_prop]
theorem measurable_policyBellmanVFun (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (pi : AdmissiblePolicy S A μ) (v : BoundedBorelMap S ℝ) :
    Measurable (policyBellmanVFun P c μ γ τ pi.toKernel v) := by
  rw [show policyBellmanVFun P c μ γ τ pi.toKernel v =
      fun s : S ↦ (∫ a : A, qFromVFunBB P c γ v (s, a) ∂(pi.toKernel s)) +
        τ * (klDiv (pi.toKernel s) μ).toReal from funext fun s ↦ by
      rw [policyBellmanVFun_def]; congr 1
      exact integral_congr_ae (ae_of_all _ fun a ↦ by simp [qFromVFun_def])]
  exact ((qFromVFunBB P c γ v).measurable.stronglyMeasurable.integral_kernel_prod_right'
    (κ := pi.toKernel)).measurable.add (measurable_const.mul pi.measurable_toReal_klDiv_toKernel)

/-- Uniform bound on `policyBellmanVFun P c μ γ τ pi.toKernel v`. -/
theorem bounded_policyBellmanVFun (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (pi : AdmissiblePolicy S A μ) (v : BoundedBorelMap S ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : S, |policyBellmanVFun P c μ γ τ pi.toKernel v s| ≤ M := by
  let q := qFromVFunBB P c γ v
  refine ⟨‖q‖ + |τ| * (2 * ‖pi.potential‖), by positivity, fun s ↦ ?_⟩
  rw [policyBellmanVFun_def, show (fun a : A ↦ c (s, a) + γ * ∫ s' : S, v s' ∂(P (s, a))) =
    fun a : A ↦ q (s, a) from funext fun a ↦ by simp [q, qFromVFun_def]]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul]; gcongr
  · exact abs_integral_le_of_le (pi.toKernel s) (integrable_slice q s _)
      fun a ↦ q.norm_coe_le_norm (s, a)
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact pi.toReal_klDiv_toKernel_le_two_mul_norm s

/-- On-policy state-value Bellman operator `B^π_τ : B_b(S) → B_b(S)`. -/
noncomputable def policyBellmanVOp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (pi : AdmissiblePolicy S A μ) (v : BoundedBorelMap S ℝ) :
    BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction (policyBellmanVFun P c μ γ τ pi.toKernel v)
    (measurable_policyBellmanVFun P c μ γ τ pi v)
    (bounded_policyBellmanVFun P c μ γ τ pi v)

@[simp]
theorem policyBellmanVOp_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (pi : AdmissiblePolicy S A μ) (v : BoundedBorelMap S ℝ) (s : S) :
    policyBellmanVOp P c μ γ τ pi v s = policyBellmanVFun P c μ γ τ pi.toKernel v s :=
  BoundedBorelMap.ofFunction_apply _ _ _ s

/-- `policyBellmanVOp` is `γ`-Lipschitz on `BoundedBorelMap S ℝ` for `0 ≤ γ`. -/
theorem norm_policyBellmanVOp_sub_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (τ : ℝ) (pi : AdmissiblePolicy S A μ)
    (v w : BoundedBorelMap S ℝ) :
    ‖policyBellmanVOp P c μ γ τ pi v - policyBellmanVOp P c μ γ τ pi w‖ ≤ γ * ‖v - w‖ := by
  refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun s ↦ ?_
  rw [BoundedBorelMap.sub_apply, policyBellmanVOp_apply, policyBellmanVOp_apply,
    policyBellmanVFun_def, policyBellmanVFun_def, Real.norm_eq_abs, add_sub_add_right_eq_sub]
  have hv_int := integrable_slice (qFromVFunBB P c γ v) s (pi.toKernel s)
  have hw_int := integrable_slice (qFromVFunBB P c γ w) s (pi.toKernel s)
  simp only [qFromVFunBB_apply, qFromVFun_def] at hv_int hw_int
  rw [← integral_sub hv_int hw_int, show (fun a : A ↦
        (c (s, a) + γ * ∫ s' : S, v s' ∂(P (s, a))) -
          (c (s, a) + γ * ∫ s' : S, w s' ∂(P (s, a)))) =
      fun a : A ↦ γ * ∫ s' : S, (v - w) s' ∂(P (s, a)) from funext fun a ↦ by
        simpa [qFromVFun_def] using qFromVFun_sub P c γ v w (s, a),
    integral_const_mul, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_of_le (pi.toKernel s) ?_ fun a ↦
    integral_bb_le_norm (P (s, a)) (v - w)) hγ₀
  exact Integrable.of_bound
    (((v - w).measurable.stronglyMeasurable.integral_kernel.comp_measurable
      measurable_prodMk_left).aestronglyMeasurable)
    ‖v - w‖ (ae_of_all _ fun a ↦ integral_bb_le_norm (P (s, a)) (v - w))

/-- On-policy Bellman `V`-operator `policyBellmanVOp` is contracting with factor `⟨γ, hγ₀⟩`. -/
theorem contractingWith_policyBellmanVOp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ) (pi : AdmissiblePolicy S A μ) :
    ContractingWith ⟨γ, hγ₀⟩ (policyBellmanVOp P c μ γ τ pi) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, lipschitzWith_iff_dist_le_mul.mpr fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; exact norm_policyBellmanVOp_sub_le P c μ hγ₀ τ pi v w

/-- Unique on-policy entropy-regularised state value function `V^π_τ ∈ B_b(S)`. -/
noncomputable def policyVValueBB (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ) :
    BoundedBorelMap S ℝ :=
  (contractingWith_policyBellmanVOp P c μ hγ₀ hγ₁ τ pi).fixedPoint _

theorem policyVValueBB_fixedPt (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ) :
    policyBellmanVOp P c μ γ τ pi (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi) =
      policyVValueBB P c μ γ τ hγ₀ hγ₁ pi :=
  (contractingWith_policyBellmanVOp P c μ hγ₀ hγ₁ τ pi).fixedPoint_isFixedPt

theorem policyVValueBB_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ) (s : S) :
    policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s =
      policyBellmanVFun P c μ γ τ pi.toKernel (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi) s := by
  simpa [policyBellmanVOp_apply] using
    (DFunLike.congr_fun (policyVValueBB_fixedPt P c μ γ τ hγ₀ hγ₁ pi) s).symm

theorem policyVValueBB_unique (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ)
    {v : BoundedBorelMap S ℝ} (hv : policyBellmanVOp P c μ γ τ pi v = v) :
    v = policyVValueBB P c μ γ τ hγ₀ hγ₁ pi :=
  (contractingWith_policyBellmanVOp P c μ hγ₀ hγ₁ τ pi).fixedPoint_unique hv

/-- Relation `Q^π_τ(s, a) = c(s, a) + γ ∫ V^π_τ(s') P(ds'|s, a)` (`Eq. (8)`). -/
theorem policyQValueBB_eq_qFromVFun (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ) (sa : S × A) :
    policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa =
      qFromVFun P c γ (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi) sa := by
  set v := policyVValueBB P c μ γ τ hγ₀ hγ₁ pi
  set q := qFromVFunBB P c γ v
  have hfix : policyBellmanQOp P c μ γ τ pi q = q := by
    ext sa'
    rw [policyBellmanQOp_apply, policyBellmanQFun_def,
      integral_jointStepKernel P pi.toKernel q sa', qFromVFunBB_apply, qFromVFun_def]
    have hs : ∫ s' : S, (∫ a' : A, q (s', a') ∂(pi.toKernel s') +
        τ * (klDiv (pi.toKernel s') μ).toReal) ∂(P sa') = ∫ s' : S, v s' ∂(P sa') :=
      integral_congr_ae (ae_of_all _ fun s' ↦ by
        have hv_eq := policyVValueBB_apply P c μ γ τ hγ₀ hγ₁ pi s'
        rw [policyBellmanVFun_def] at hv_eq; simpa [q, qFromVFun_def] using hv_eq.symm)
    rw [← hs, integral_add (integrable_integral_slice_kernel pi.toKernel q (P sa'))
      ((integrable_toReal_klDiv_slice pi (P sa')).const_mul τ), integral_const_mul]; ring
  simpa [q] using (DFunLike.congr_fun (policyQValueBB_unique P c μ γ τ hγ₀ hγ₁ pi hfix) sa).symm

/-- On-policy Bellman identity
`V^π_τ(s) = ∫_A (Q^π_τ(s, a) + τ log(dπ/dμ)(s, a)) π(da|s)`. -/
theorem policyVValueBB_eq_integral_q_add_kl (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ) (s : S) :
    policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s =
      ∫ a : A, (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi (s, a) + τ * pi.logDensity s a)
        ∂(pi.toKernel s) := by
  have hQ_int := integrable_slice (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi) s (pi.toKernel s)
  have hl_int := integrable_logDensity_slice pi s (pi.toKernel s)
  rw [integral_add hQ_int (hl_int.const_mul τ), integral_const_mul,
    ← pi.toReal_klDiv_toKernel_eq s, policyVValueBB_apply, policyBellmanVFun_def]
  congr 1
  exact integral_congr_ae
    (ae_of_all _ fun a ↦ by dsimp only; rw [policyQValueBB_eq_qFromVFun, qFromVFun_def])

/-- Exact soft advantage has zero mean under `pi.toKernel s`. -/
theorem softAdvantage_integral_eq_zero (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy S A μ) (s : S) :
    ∫ a : A, softAdvantage (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi)
        (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi) τ pi (s, a) ∂(pi.toKernel s) = 0 := by
  have hsum_int : Integrable (fun a : A ↦ policyQValueBB P c μ γ τ hγ₀ hγ₁ pi (s, a) +
      τ * pi.logDensity s a) (pi.toKernel s) :=
    ((integrable_slice _ s _).add ((integrable_logDensity_slice pi s _).const_mul τ)).congr
      (ae_of_all _ fun _ ↦ rfl)
  simp_rw [softAdvantage_def]
  rw [integral_sub hsum_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← policyVValueBB_eq_integral_q_add_kl, sub_self]

/-- Identification of `policyValueEReal` with `policyVValueBB` for admissible policies. -/
theorem policyValueEReal_eq_policyVValueBB (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (pi : AdmissiblePolicy S A μ) (s : S) :
    policyValueEReal P c μ γ τ pi.toKernel s =
      (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s : EReal) := by
  let κ := stateStepKernel P pi.toKernel
  let rBB : BoundedBorelMap S ℝ := BoundedBorelMap.ofFunction
    (fun s' ↦ expectedCost c pi.toKernel s' + τ * (klDiv (pi.toKernel s') μ).toReal)
    ((measurable_expectedCost c pi.toKernel).add
      (pi.measurable_toReal_klDiv_toKernel.const_mul τ))
    ⟨‖c‖ + τ * (2 * ‖pi.potential‖), by positivity, fun s' ↦ (abs_add_le _ _).trans <|
      add_le_add (abs_expectedCost_le c pi.toKernel s') <| by
        rw [abs_mul, abs_of_nonneg hτ, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (pi.toReal_klDiv_toKernel_le_two_mul_norm s') hτ⟩
  let term (n : ℕ) (s' : S) := γ ^ n * ∫ s'' : S, rBB s'' ∂((κ ^ n) s')
  have hterm_sum (s' : S) :=
    summable_pow_integral κ rBB.measurable rBB.norm_coe_le_norm hγ₀ hγ₁ s'
  let vSeriesBB : BoundedBorelMap S ℝ := BoundedBorelMap.ofFunction
    (fun s' ↦ ∑' n : ℕ, term n s')
    (measurable_tsum_pow_integral κ rBB.measurable rBB.norm_coe_le_norm hγ₀ hγ₁)
    ⟨‖rBB‖ / (1 - γ), div_nonneg (norm_nonneg rBB) (sub_pos.mpr hγ₁).le,
      abs_tsum_pow_integral_le κ rBB.measurable rBB.norm_coe_le_norm hγ₀ hγ₁⟩
  have hv_fix : policyBellmanVOp P c μ γ τ pi vSeriesBB = vSeriesBB := by
    ext s'; rw [policyBellmanVOp_apply, policyBellmanVFun_def]
    have hint_n (n : ℕ) : Integrable (term n) (κ s') := Integrable.of_bound
      (measurable_const.mul rBB.measurable.stronglyMeasurable.integral_kernel.measurable
        ).aestronglyMeasurable
      (‖rBB‖ * γ ^ n) (ae_of_all _ fun s'' ↦
        abs_pow_integral_le κ rBB.measurable rBB.norm_coe_le_norm hγ₀ n s'')
    have hnorm_sum : Summable fun n : ℕ ↦ ∫ s'' : S, ‖term n s''‖ ∂(κ s') :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ le_of_abs_le (abs_integral_le_of_le (κ s') (hint_n n).norm fun s'' ↦ by
          dsimp only [term]; rw [Real.norm_eq_abs, abs_abs]
          exact abs_pow_integral_le κ rBB.measurable rBB.norm_coe_le_norm hγ₀ n s''))
        ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left ‖rBB‖)
    have htsum_swap :
        ∫ s'' : S, vSeriesBB s'' ∂(κ s') = ∑' n : ℕ, ∫ s'' : S, term n s'' ∂(κ s') := by
      simpa [vSeriesBB, BoundedBorelMap.ofFunction_apply] using
        (integral_tsum_of_summable_integral_norm hint_n hnorm_sum).symm
    have hshift (n : ℕ) : γ * ∫ s'' : S, term n s'' ∂(κ s') = term (n + 1) s' := by
      have hcomp : ∫ s'' : S, (∫ u : S, rBB u ∂((κ ^ n) s'')) ∂(κ s') =
          ∫ u : S, rBB u ∂((κ ^ (n + 1)) s') := by
        rw [show κ ^ (n + 1) = (κ ^ n) ∘ₖ κ by rw [Kernel.pow_add, pow_one],
          Kernel.integral_comp (rBB.integrable _)]
      dsimp [term]; rw [integral_const_mul, ← mul_assoc, ← pow_succ', hcomp]
    have hzero : expectedCost c pi.toKernel s' + τ * (klDiv (pi.toKernel s') μ).toReal =
        term 0 s' := by
      dsimp only [term, rBB]
      rw [pow_zero, one_mul, pow_zero, Kernel.one_def, Kernel.id_apply,
        integral_dirac' _ s' rBB.measurable.stronglyMeasurable, BoundedBorelMap.ofFunction_apply]
    rw [integral_add (integrable_slice c s' _)
        (integrable_slice_mul_integral_P P γ vSeriesBB s' _), integral_const_mul,
      ← expectedCost_def, ← integral_stateStepKernel P pi.toKernel vSeriesBB s', htsum_swap,
      ← tsum_mul_left, tsum_congr hshift, BoundedBorelMap.ofFunction_apply, add_right_comm, hzero]
    exact ((hterm_sum s').tsum_eq_zero_add).symm
  have hv_eq := policyVValueBB_unique P c μ γ τ hγ₀ hγ₁ pi hv_fix
  have hcost_sum := summable_pow_integral κ (measurable_expectedCost c pi.toKernel)
    (abs_expectedCost_le c pi.toKernel) hγ₀ hγ₁ s
  have hreal_eq : (∑' n : ℕ, γ ^ n * ∫ s' : S, expectedCost c pi.toKernel s' ∂((κ ^ n) s)) +
        (∑' n : ℕ, τ * γ ^ n * ∫ s' : S, (klDiv (pi.toKernel s') μ).toReal ∂((κ ^ n) s)) =
      policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s := by
    rw [← hv_eq, BoundedBorelMap.ofFunction_apply,
      ← hcost_sum.tsum_add (summable_kl_series P hγ₀ hγ₁ hτ pi s)]
    refine tsum_congr fun n ↦ ?_
    have hadd : ∫ s' : S, rBB s' ∂((κ ^ n) s) =
        (∫ s' : S, expectedCost c pi.toKernel s' ∂((κ ^ n) s)) +
          τ * ∫ s' : S, (klDiv (pi.toKernel s') μ).toReal ∂((κ ^ n) s) := by
      simp_rw [rBB, BoundedBorelMap.ofFunction_apply]
      rw [integral_add (integrable_expectedCost c pi.toKernel _)
        ((integrable_toReal_klDiv_slice pi _).const_mul τ), integral_const_mul]
    dsimp only [term]; rw [hadd]; ring
  have hkl_nn : 0 ≤ ∑' n : ℕ, τ * γ ^ n *
      ∫ s' : S, (klDiv (pi.toKernel s') μ).toReal ∂((κ ^ n) s) := tsum_nonneg fun n ↦
    mul_nonneg (mul_nonneg hτ (pow_nonneg hγ₀ n)) (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  rw [policyValueEReal_def]
  change ((∑' n : ℕ, γ ^ n * ∫ s' : S, expectedCost c pi.toKernel s' ∂((κ ^ n) s) : ℝ) : EReal) +
      ((∑' n : ℕ, ENNReal.ofReal (τ * γ ^ n) *
        ∫⁻ s' : S, klDiv (pi.toKernel s') μ ∂((κ ^ n) s) : ℝ≥0∞) : EReal) = _
  rw [klSeries_eq_ofReal P hγ₀ hγ₁ hτ pi s, EReal.coe_ennreal_ofReal, max_eq_left hkl_nn,
    ← EReal.coe_add, hreal_eq]

/-- Identification of `expectedPolicyValueEReal` with `∫ policyVValueBB ∂ρ`. -/
theorem expectedPolicyValueEReal_eq_policyVValueBB (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (pi : AdmissiblePolicy S A μ) (ρ : Measure S) [IsFiniteMeasure ρ] :
    expectedPolicyValueEReal P c μ γ τ pi.toKernel ρ =
      ((∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s ∂ρ : ℝ) : EReal) := by
  let κ := stateStepKernel P pi.toKernel
  let fCost (s : S) := ∑' n : ℕ, γ ^ n * ∫ s' : S, expectedCost c pi.toKernel s' ∂((κ ^ n) s)
  let fKL (s : S) := ∑' n : ℕ,
    τ * γ ^ n * ∫ s' : S, (klDiv (pi.toKernel s') μ).toReal ∂((κ ^ n) s)
  have hfCost_int : Integrable fCost ρ := integrable_tsum_pow_integral κ
    (measurable_expectedCost c pi.toKernel) (abs_expectedCost_le c pi.toKernel) hγ₀ hγ₁ ρ
  have hfKL_int : Integrable fKL ρ := (integrable_tsum_pow_integral κ
    (pi.measurable_toReal_klDiv_toKernel.const_mul τ) (fun s' ↦ by
      rw [abs_mul, abs_of_nonneg hτ, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (pi.toReal_klDiv_toKernel_le_two_mul_norm s') hτ)
    hγ₀ hγ₁ ρ).congr (ae_of_all _ fun _ ↦ tsum_congr fun _ ↦ by rw [integral_const_mul]; ring)
  have hfKL_nn (s : S) : 0 ≤ fKL s := tsum_nonneg fun n ↦
    mul_nonneg (mul_nonneg hτ (pow_nonneg hγ₀ n)) (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  have hsum_pt (s : S) : fCost s + fKL s = policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s := by
    have heq := policyValueEReal_eq_policyVValueBB P c μ γ τ hγ₀ hγ₁ hτ pi s
    rw [policyValueEReal_def] at heq
    change (fCost s : EReal) + ((∑' n : ℕ, ENNReal.ofReal (τ * γ ^ n) *
        ∫⁻ s' : S, klDiv (pi.toKernel s') μ ∂((κ ^ n) s) : ℝ≥0∞) : EReal) = _ at heq
    rwa [klSeries_eq_ofReal P hγ₀ hγ₁ hτ pi s, EReal.coe_ennreal_ofReal,
      max_eq_left (hfKL_nn s), ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
  rw [expectedPolicyValueEReal_def]
  change ((∫ s : S, fCost s ∂ρ : ℝ) : EReal) + ((∫⁻ s : S, ∑' n : ℕ, ENNReal.ofReal (τ * γ ^ n) *
      ∫⁻ s' : S, klDiv (pi.toKernel s') μ ∂((κ ^ n) s) ∂ρ : ℝ≥0∞) : EReal) = _
  dsimp only [κ]; simp_rw [klSeries_eq_ofReal P hγ₀ hγ₁ hτ pi]
  rw [← ofReal_integral_eq_lintegral_ofReal hfKL_int (ae_of_all _ hfKL_nn),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hfKL_nn), ← EReal.coe_add,
    ← integral_add hfCost_int hfKL_int]
  exact congrArg (fun x : ℝ ↦ (x : EReal)) (integral_congr_ae (ae_of_all _ hsum_pt))

end PolicyVBellman

section OptimalBellmanDPP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Measurability of `s ↦ optSoftBellmanVFun P c μ γ τ v s`. -/
@[fun_prop]
theorem measurable_optSoftBellmanVFun (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (v : BoundedBorelMap S ℝ) :
    Measurable (optSoftBellmanVFun P c μ γ τ v) := by
  have hexp : StronglyMeasurable fun p : S × A ↦ Real.exp (-qFromVFun P c γ v p / τ) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_qFromVFun P c γ v).neg.div_const τ)).stronglyMeasurable
  rw [show optSoftBellmanVFun P c μ γ τ v = fun s : S ↦
      -τ * Real.log (∫ a : A, Real.exp (-qFromVFun P c γ v (s, a) / τ) ∂μ) from
    funext fun s ↦ by rw [optSoftBellmanVFun_def]; simp only [qFromVFun_def]]
  exact measurable_const.mul
    ((hexp.integral_kernel_prod_right' (κ := Kernel.const S μ)).measurable.log)

/-- Uniform bound on `optSoftBellmanVFun P c μ γ τ v` for `0 < τ`. -/
theorem bounded_optSoftBellmanVFun (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (v : BoundedBorelMap S ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : S, |optSoftBellmanVFun P c μ γ τ v s| ≤ M := by
  let q := qFromVFunBB P c γ v
  refine ⟨‖q‖, norm_nonneg q, fun s ↦ ?_⟩
  have hexp_int := integrable_exp_neg_div μ q hτ s
  have hlow : Real.exp (-(‖q‖ / τ)) ≤ ∫ a : A, Real.exp (-q (s, a) / τ) ∂μ :=
    (by simp : Real.exp (-(‖q‖ / τ)) = ∫ _ : A, Real.exp (-(‖q‖ / τ)) ∂μ).trans_le <|
      integral_mono (integrable_const _) hexp_int fun a ↦ Real.exp_le_exp.mpr <| by
        rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right (abs_le.mp (q.norm_coe_le_norm (s, a))).2
          hτ.le)
  have hupp : ∫ a : A, Real.exp (-q (s, a) / τ) ∂μ ≤ Real.exp (‖q‖ / τ) :=
    (integral_mono hexp_int (integrable_const _) fun a ↦ Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le.mp (abs_le.mp (q.norm_coe_le_norm (s, a))).1)
        hτ.le)).trans_eq (by simp)
  have hlog_abs : |Real.log (∫ a : A, Real.exp (-q (s, a) / τ) ∂μ)| ≤ ‖q‖ / τ :=
    abs_le.mpr ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlow,
      by simpa [Real.log_exp] using Real.log_le_log (integral_exp_pos hexp_int) hupp⟩
  rw [optSoftBellmanVFun_def,
    show ∫ a : A, Real.exp (-(c (s, a) + γ * ∫ s' : S, v s' ∂(P (s, a))) / τ) ∂μ =
      ∫ a : A, Real.exp (-q (s, a) / τ) ∂μ from
        integral_congr_ae (ae_of_all _ fun a ↦ by simp [q, qFromVFun_def]),
    abs_mul, abs_neg, abs_of_pos hτ]
  exact (mul_le_mul_of_nonneg_left hlog_abs hτ.le).trans_eq (mul_div_cancel₀ _ hτ.ne')

/-- Optimal soft Bellman operator `B^*_τ : B_b(S) → B_b(S)`. -/
noncomputable def optSoftBellmanVOp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (v : BoundedBorelMap S ℝ) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction (optSoftBellmanVFun P c μ γ τ v)
    (measurable_optSoftBellmanVFun P c μ γ τ v)
    (bounded_optSoftBellmanVFun P c μ γ hτ v)

@[simp]
theorem optSoftBellmanVOp_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (v : BoundedBorelMap S ℝ) (s : S) :
    optSoftBellmanVOp P c μ γ hτ v s = optSoftBellmanVFun P c μ γ τ v s :=
  BoundedBorelMap.ofFunction_apply _ _ _ s

/-- `optSoftBellmanVOp` is `γ`-Lipschitz on `BoundedBorelMap S ℝ` for `0 ≤ γ` and `0 < τ`. -/
theorem norm_optSoftBellmanVOp_sub_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hτ : 0 < τ) (v w : BoundedBorelMap S ℝ) :
    ‖optSoftBellmanVOp P c μ γ hτ v - optSoftBellmanVOp P c μ γ hτ w‖ ≤ γ * ‖v - w‖ := by
  refine (BoundedBorelMap.norm_le (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun s ↦ ?_
  rw [BoundedBorelMap.sub_apply, optSoftBellmanVOp_apply, optSoftBellmanVOp_apply,
    optSoftBellmanVFun_def, optSoftBellmanVFun_def, Real.norm_eq_abs]
  set qv := qFromVFunBB P c γ v; set qw := qFromVFunBB P c γ w
  set Zv : ℝ := ∫ a : A, Real.exp (-qv (s, a) / τ) ∂μ
  set Zw : ℝ := ∫ a : A, Real.exp (-qw (s, a) / τ) ∂μ
  have hqv_int := integrable_exp_neg_div μ qv hτ s
  have hqw_int := integrable_exp_neg_div μ qw hτ s
  have hZv_pos : 0 < Zv := integral_exp_pos hqv_int
  have hZw_pos : 0 < Zw := integral_exp_pos hqw_int
  set δ : ℝ := γ * ‖v - w‖
  have hq_diff (a : A) : |qv (s, a) - qw (s, a)| ≤ δ := by
    rw [show qv (s, a) - qw (s, a) = γ * ∫ s' : S, (v - w) s' ∂(P (s, a)) by
        simp only [qv, qw, qFromVFunBB_apply]; exact qFromVFun_sub P c γ v w (s, a),
      abs_mul, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (integral_bb_le_norm (P (s, a)) (v - w)) hγ₀
  have hZ_upp : Zv ≤ Real.exp (δ / τ) * Zw :=
    (integral_mono hqv_int (hqw_int.const_mul _) fun a ↦ by
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by linarith [(abs_le.mp (hq_diff a)).1]) hτ.le)).trans_eq (integral_const_mul _ _)
  have hZ_low : Real.exp (-(δ / τ)) * Zw ≤ Zv :=
    (integral_const_mul _ _).symm.trans_le <|
      integral_mono (hqw_int.const_mul _) hqv_int fun a ↦ by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        rw [show -(δ / τ) + -qw (s, a) / τ = (-δ - qw (s, a)) / τ by ring]
        exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hq_diff a)).2]) hτ.le
  have hlog_abs : |Real.log Zv - Real.log Zw| ≤ δ / τ := abs_le.mpr
    ⟨by have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hZw_pos) hZ_low
        rw [Real.log_mul (Real.exp_pos _).ne' hZw_pos.ne', Real.log_exp] at h1; linarith,
     by have h2 := Real.log_le_log hZv_pos hZ_upp
        rw [Real.log_mul (Real.exp_pos _).ne' hZw_pos.ne', Real.log_exp] at h2; linarith⟩
  rw [show ∫ a : A, Real.exp (-(c (s, a) + γ * ∫ s' : S, v s' ∂(P (s, a))) / τ) ∂μ = Zv from
      integral_congr_ae (ae_of_all _ fun a ↦ by simp [qv, qFromVFun_def]),
    show ∫ a : A, Real.exp (-(c (s, a) + γ * ∫ s' : S, w s' ∂(P (s, a))) / τ) ∂μ = Zw from
      integral_congr_ae (ae_of_all _ fun a ↦ by simp [qw, qFromVFun_def]),
    show -τ * Real.log Zv - -τ * Real.log Zw = -τ * (Real.log Zv - Real.log Zw) by ring,
    abs_mul, abs_neg, abs_of_pos hτ]
  exact (mul_le_mul_of_nonneg_left hlog_abs hτ.le).trans_eq (mul_div_cancel₀ _ hτ.ne')

/-- Optimal soft Bellman operator `optSoftBellmanVOp` is contracting with factor `⟨γ, hγ₀⟩`. -/
theorem contractingWith_optSoftBellmanVOp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) :
    ContractingWith ⟨γ, hγ₀⟩ (optSoftBellmanVOp P c μ γ hτ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, lipschitzWith_iff_dist_le_mul.mpr fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; exact norm_optSoftBellmanVOp_sub_le P c μ hγ₀ hτ v w

/-- Unique optimal entropy-regularised state value function `V^*_τ ∈ B_b(S)`. -/
noncomputable def optValueBB (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) : BoundedBorelMap S ℝ :=
  (contractingWith_optSoftBellmanVOp P c μ hγ₀ hγ₁ hτ).fixedPoint _

theorem optValueBB_fixedPt (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) :
    optSoftBellmanVOp P c μ γ hτ (optValueBB P c μ γ τ hγ₀ hγ₁ hτ) =
      optValueBB P c μ γ τ hγ₀ hγ₁ hτ :=
  (contractingWith_optSoftBellmanVOp P c μ hγ₀ hγ₁ hτ).fixedPoint_isFixedPt

theorem optValueBB_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (s : S) :
    optValueBB P c μ γ τ hγ₀ hγ₁ hτ s =
      optSoftBellmanVFun P c μ γ τ (optValueBB P c μ γ τ hγ₀ hγ₁ hτ) s := by
  simpa [optSoftBellmanVOp_apply] using
    (DFunLike.congr_fun (optValueBB_fixedPt P c μ γ τ hγ₀ hγ₁ hτ) s).symm

theorem optValueBB_unique (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) {v : BoundedBorelMap S ℝ}
    (hv : optSoftBellmanVOp P c μ γ hτ v = v) :
    v = optValueBB P c μ γ τ hγ₀ hγ₁ hτ :=
  (contractingWith_optSoftBellmanVOp P c μ hγ₀ hγ₁ hτ).fixedPoint_unique hv

/-- Optimal entropy-regularised state-action value function `Q^*_τ ∈ B_b(S × A)`. -/
noncomputable def optQValueBB (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) : BoundedBorelMap (S × A) ℝ :=
  qFromVFunBB P c γ (optValueBB P c μ γ τ hγ₀ hγ₁ hτ)

@[simp]
theorem optQValueBB_apply (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (sa : S × A) :
    optQValueBB P c μ γ τ hγ₀ hγ₁ hτ sa =
      qFromVFun P c γ (optValueBB P c μ γ τ hγ₀ hγ₁ hτ) sa :=
  qFromVFunBB_apply P c γ (optValueBB P c μ γ τ hγ₀ hγ₁ hτ) sa

/-- Optimal Gibbs policy `π^* ∈ Π_μ` induced by `-(1 / τ) Q^*_τ`. -/
noncomputable def optPolicy (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) : AdmissiblePolicy S A μ :=
  ⟨(-1 / τ) • optQValueBB P c μ γ τ hγ₀ hγ₁ hτ⟩

theorem optPolicy_potential (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) :
    (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).potential =
      (-1 / τ) • optQValueBB P c μ γ τ hγ₀ hγ₁ hτ := by rfl

/-- Log-density of the optimal Gibbs policy (Theorem B.1, `L568-571`):
`log (dπ^*/dμ)(s, a) = -(Q^*_τ(s, a) - V^*_τ(s)) / τ`. -/
theorem optPolicy_logDensity (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (s : S) (a : A) :
    (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).logDensity s a =
      -(optQValueBB P c μ γ τ hγ₀ hγ₁ hτ (s, a) - optValueBB P c μ γ τ hγ₀ hγ₁ hτ s) / τ := by
  have hpart : policyPartition μ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).potential s =
      ∫ a' : A, Real.exp (-(c (s, a') +
        γ * ∫ s' : S, optValueBB P c μ γ τ hγ₀ hγ₁ hτ s' ∂(P (s, a'))) / τ) ∂μ := by
    rw [policyPartition_def]
    refine integral_congr_ae (ae_of_all _ fun a' ↦ ?_); dsimp only
    rw [optPolicy_potential, BoundedBorelMap.smul_apply, smul_eq_mul,
      optQValueBB_apply, qFromVFun_def]; congr 1; ring
  have hv := optValueBB_apply P c μ γ τ hγ₀ hγ₁ hτ s
  rw [optSoftBellmanVFun_def, ← hpart] at hv
  have hlog : Real.log (policyPartition μ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).potential s) =
      -(optValueBB P c μ γ τ hγ₀ hγ₁ hτ s) / τ := by field_simp [hτ.ne']; linarith
  rw [AdmissiblePolicy.logDensity_def, hlog, optPolicy_potential,
    BoundedBorelMap.smul_apply, smul_eq_mul]
  field_simp [hτ.ne']; ring

/-- Value function of `optPolicy` equals `optValueBB` (`V^{π^*}_τ = V^*_τ`). -/
theorem policyVValueBB_optPolicy_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) :
    policyVValueBB P c μ γ τ hγ₀ hγ₁ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) =
      optValueBB P c μ γ τ hγ₀ hγ₁ hτ := by
  set piStar := optPolicy P c μ γ τ hγ₀ hγ₁ hτ
  set VStar := optValueBB P c μ γ τ hγ₀ hγ₁ hτ
  set QStar := optQValueBB P c μ γ τ hγ₀ hγ₁ hτ
  have hfix : policyBellmanVOp P c μ γ τ piStar VStar = VStar := by
    ext s
    rw [policyBellmanVOp_apply, policyBellmanVFun_def, piStar.toReal_klDiv_toKernel_eq s,
      ← integral_const_mul τ, show (fun a : A ↦ c (s, a) + γ * ∫ s' : S, VStar s' ∂(P (s, a))) =
        fun a : A ↦ QStar (s, a) from funext fun a ↦ by simp [QStar, VStar, qFromVFun_def],
      ← integral_add (integrable_slice QStar s _)
        ((integrable_logDensity_slice piStar s _).const_mul τ),
      show (fun a : A ↦ QStar (s, a) + τ * piStar.logDensity s a) = fun _ : A ↦ VStar s from
        funext fun a ↦ by rw [optPolicy_logDensity]; field_simp [hτ.ne']; ring,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact (policyVValueBB_unique P c μ γ τ hγ₀ hγ₁ piStar hfix).symm

/-- State-action value function of `optPolicy` equals `optQValueBB` (`Q^{π^*}_τ = Q^*_τ`). -/
theorem policyQValueBB_optPolicy_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) :
    policyQValueBB P c μ γ τ hγ₀ hγ₁ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) =
      optQValueBB P c μ γ τ hγ₀ hγ₁ hτ := by
  ext sa; rw [policyQValueBB_eq_qFromVFun, policyVValueBB_optPolicy_eq, optQValueBB_apply]

private theorem optValueBB_le_partial_series (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (pi : Kernel S A) [IsMarkovKernel pi] (s : S)
    (hK : (∑' n : ℕ, ENNReal.ofReal (τ * γ ^ n) *
      ∫⁻ s' : S, klDiv (pi s') μ ∂(((stateStepKernel P pi) ^ n) s)) ≠ ⊤) (N : ℕ) :
    optValueBB P c μ γ τ hγ₀ hγ₁ hτ s ≤
      ∑ n ∈ Finset.range N, γ ^ n *
          ∫ s' : S, expectedCost c pi s' ∂(((stateStepKernel P pi) ^ n) s) +
        γ ^ N * ∫ s' : S, optValueBB P c μ γ τ hγ₀ hγ₁ hτ s'
          ∂(((stateStepKernel P pi) ^ N) s) +
        (∑' n : ℕ, ENNReal.ofReal (τ * γ ^ n) *
          ∫⁻ s' : S, klDiv (pi s') μ ∂(((stateStepKernel P pi) ^ n) s)).toReal := by
  set VStar := optValueBB P c μ γ τ hγ₀ hγ₁ hτ
  set QStar := optQValueBB P c μ γ τ hγ₀ hγ₁ hτ
  set κ := stateStepKernel P pi
  let c₀ : ℝ := ‖QStar‖; let M : ℝ := -c₀ / τ
  have hQ_low (s' : S) (a : A) : M ≤ QStar (s', a) / τ :=
    div_le_div_of_nonneg_right (abs_le.mp (QStar.norm_coe_le_norm (s', a))).1 hτ.le
  have hQ_meas (s' : S) : AEMeasurable (fun a : A ↦ QStar (s', a) / τ) μ :=
    ((QStar.measurable.comp measurable_prodMk_left).div_const τ).aemeasurable
  have hτ_mul (x : ℝ) : τ * (x / τ - M) = x + c₀ := by dsimp [M]; field_simp [hτ.ne']; ring
  have hV_div (s' : S) :
      VStar s' / τ = -Real.log (gibbsPartition μ (fun a : A ↦ QStar (s', a) / τ)) := by
    have hv := optValueBB_apply P c μ γ τ hγ₀ hγ₁ hτ s'
    have hpart : gibbsPartition μ (fun a : A ↦ QStar (s', a) / τ) =
        ∫ a : A, Real.exp (-(c (s', a) + γ * ∫ s'' : S, VStar s'' ∂(P (s', a))) / τ) ∂μ := by
      rw [gibbsPartition_eq_integral]
      exact integral_congr_ae (ae_of_all _ fun a ↦ by
        simp only [QStar, VStar, optQValueBB_apply, qFromVFun_def]; congr 1; ring)
    rw [optSoftBellmanVFun_def, ← hpart] at hv; field_simp [hτ.ne']; linarith
  have hV_add_nn (s' : S) : 0 ≤ VStar s' + c₀ := by
    have hlog := Real.log_le_log
      (gibbsPartition_pos_of_bddBelow (hQ_meas s') ⟨M, ae_of_all _ (hQ_low s')⟩)
      (gibbsPartition_le_exp_neg_of_bddBelow (γ := μ) (c := fun a : A ↦ QStar (s', a) / τ)
        (M := M) (ae_of_all _ (hQ_low s')))
    rw [Real.log_exp] at hlog; rw [← hτ_mul (VStar s')]
    exact mul_nonneg hτ.le (by rw [hV_div s']; linarith)
  have hQ_add_nn (s' : S) (a : A) : 0 ≤ QStar (s', a) + c₀ :=
    by linarith [(abs_le.mp (QStar.norm_coe_le_norm (s', a))).1]
  have hint_Q_add (s' : S) : ∫ a : A, (QStar (s', a) + c₀) ∂(pi s') =
      expectedCost c pi s' + γ * ∫ s'' : S, VStar s'' ∂(κ s') + c₀ := by
    rw [integral_add (integrable_slice QStar s' (pi s')) (integrable_const c₀), integral_const,
      probReal_univ, smul_eq_mul, one_mul, show (fun a : A ↦ QStar (s', a)) =
        fun a : A ↦ qFromVFun P c γ VStar (s', a) from funext fun a ↦
          optQValueBB_apply P c μ γ τ hγ₀ hγ₁ hτ (s', a), integral_qFromVFun P pi c γ VStar s']
  have hstep_pt (s' : S) : ENNReal.ofReal (VStar s' + c₀) ≤
      ENNReal.ofReal (expectedCost c pi s' + γ * ∫ s'' : S, VStar s'' ∂(κ s') + c₀) +
        ENNReal.ofReal τ * klDiv (pi s') μ := by
    have hgibbs := ofReal_sub_log_gibbsPartition_le_lintegral_add_klDiv (μ := pi s')
      (hQ_meas s') (ae_of_all _ (hQ_low s'))
    rw [show -M - Real.log (gibbsPartition μ fun a : A ↦ QStar (s', a) / τ) = VStar s' / τ - M
      by rw [sub_eq_add_neg, ← hV_div s']; ring] at hgibbs
    have hmul := mul_le_mul_of_nonneg_left hgibbs (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ)
    rw [mul_add, ← ENNReal.ofReal_mul hτ.le, ← lintegral_const_mul' (ENNReal.ofReal τ) _
      ENNReal.ofReal_ne_top, hτ_mul (VStar s')] at hmul
    have hQ_int : Integrable (fun a : A ↦ QStar (s', a) + c₀) (pi s') :=
      (integrable_slice QStar s' _).add (integrable_const c₀)
    have hrhs_int :
        (∫⁻ a : A, ENNReal.ofReal τ * ENNReal.ofReal (QStar (s', a) / τ - M) ∂(pi s')) =
          ENNReal.ofReal (expectedCost c pi s' + γ * ∫ s'' : S, VStar s'' ∂(κ s') + c₀) := by
      rw [show (fun a : A ↦ ENNReal.ofReal τ * ENNReal.ofReal (QStar (s', a) / τ - M)) =
          fun a : A ↦ ENNReal.ofReal (QStar (s', a) + c₀) from funext fun a ↦ by
            rw [← ENNReal.ofReal_mul hτ.le, hτ_mul],
        ← ofReal_integral_eq_lintegral_ofReal hQ_int (ae_of_all _ (hQ_add_nn s')), hint_Q_add s']
    rwa [hrhs_int] at hmul
  let a (n : ℕ) := ∫ s' : S, VStar s' ∂((κ ^ n) s)
  let b (n : ℕ) := ∫ s' : S, expectedCost c pi s' ∂((κ ^ n) s)
  let k (n : ℕ) := ∫⁻ s' : S, klDiv (pi s') μ ∂((κ ^ n) s)
  let K : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (τ * γ ^ n) * k n
  have hstep_real (n : ℕ) (hkn : k n ≠ ⊤) : a n ≤ b n + γ * a (n + 1) + τ * (k n).toReal := by
    have hrhs_nn (s' : S) : 0 ≤ expectedCost c pi s' + γ * ∫ s'' : S, VStar s'' ∂(κ s') + c₀ :=
      by rw [← hint_Q_add s']; exact integral_nonneg_of_ae (ae_of_all _ (hQ_add_nn s'))
    have hV_int : Integrable (fun s' : S ↦ VStar s' + c₀) ((κ ^ n) s) :=
      (VStar.integrable _).add (integrable_const c₀)
    have h1_int : Integrable (fun s' : S ↦
        expectedCost c pi s' + γ * ∫ s'' : S, VStar s'' ∂(κ s')) ((κ ^ n) s) :=
      (integrable_expectedCost c pi _).add ((integrable_integral_bb_kernel κ VStar _).const_mul γ)
    have hrhs_int : Integrable (fun s' : S ↦
        expectedCost c pi s' + γ * ∫ s'' : S, VStar s'' ∂(κ s') + c₀) ((κ ^ n) s) :=
      h1_int.add (integrable_const c₀)
    have hrhs_meas : Measurable (fun s' : S ↦
        ENNReal.ofReal (expectedCost c pi s' + γ * ∫ s'' : S, VStar s'' ∂(κ s') + c₀)) :=
      (((measurable_expectedCost c pi).add
        (measurable_const.mul VStar.measurable.stronglyMeasurable.integral_kernel.measurable)).add
        measurable_const).ennreal_ofReal
    have hlint := lintegral_mono (μ := (κ ^ n) s) hstep_pt
    rw [← ofReal_integral_eq_lintegral_ofReal hV_int (ae_of_all _ hV_add_nn),
      lintegral_add_left hrhs_meas, ← ofReal_integral_eq_lintegral_ofReal hrhs_int
        (ae_of_all _ hrhs_nn), lintegral_const_mul' (ENNReal.ofReal τ) _ ENNReal.ofReal_ne_top]
      at hlint
    change _ ≤ _ + ENNReal.ofReal τ * k n at hlint
    rw [← ENNReal.ofReal_toReal hkn, ← ENNReal.ofReal_mul hτ.le,
      ← ENNReal.ofReal_add (integral_nonneg hrhs_nn) (mul_nonneg hτ.le ENNReal.toReal_nonneg),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg hrhs_nn)
        (mul_nonneg hτ.le ENNReal.toReal_nonneg))] at hlint
    have hcomp : ∫ s' : S, ∫ s'' : S, VStar s'' ∂(κ s') ∂((κ ^ n) s) = a (n + 1) := by
      dsimp [a]
      rw [show κ ^ (n + 1) = κ ∘ₖ (κ ^ n) by rw [Nat.add_comm n 1, Kernel.pow_add, pow_one],
        Kernel.integral_comp (VStar.integrable _)]
    rw [integral_add (VStar.integrable _) (integrable_const c₀),
      integral_add h1_int (integrable_const c₀), integral_add (integrable_expectedCost c pi _)
        ((integrable_integral_bb_kernel κ VStar _).const_mul γ),
      integral_const_mul, hcomp, integral_const, probReal_univ, smul_eq_mul, one_mul] at hlint
    dsimp [a, b] at *; linarith
  have ha0 : a 0 = VStar s := by
    dsimp [a]; rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      integral_dirac' _ s VStar.measurable.stronglyMeasurable]
  have hk_ne {n : ℕ} (hgn : γ ^ n ≠ 0) : k n ≠ ⊤ := fun h ↦ hK (top_unique <| by
    have hpos : 0 < τ * γ ^ n := mul_pos hτ (lt_of_le_of_ne (pow_nonneg hγ₀ n) (Ne.symm hgn))
    simpa [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] using
      le_tsum (fun m : ℕ ↦ ENNReal.ofReal (τ * γ ^ m) * k m) n)
  let cTerm (n : ℕ) : ℝ := if γ ^ n = 0 then 0 else τ * γ ^ n * (k n).toReal
  have htele (M : ℕ) : a 0 ≤ ∑ n ∈ Finset.range M, γ ^ n * b n + γ ^ M * a M +
      ∑ n ∈ Finset.range M, cTerm n := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      by_cases hgn : γ ^ M = 0
      · dsimp only [cTerm] at ih ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hgn h, pow_succ, hgn, zero_mul]
        rw [hgn] at ih; simpa only [zero_mul, add_zero] using ih
      · have hm := mul_le_mul_of_nonneg_left (hstep_real M (hk_ne hgn)) (pow_nonneg hγ₀ M)
        dsimp only [cTerm]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgn, pow_succ]; linarith
  have hkl_sum : ∑ n ∈ Finset.range N, cTerm n ≤ K.toReal := by
    have hc_nn (n : ℕ) : 0 ≤ cTerm n := by
      dsimp only [cTerm]; split_ifs
      exacts [le_rfl, mul_nonneg (mul_nonneg hτ.le (pow_nonneg hγ₀ n)) ENNReal.toReal_nonneg]
    have hle : ENNReal.ofReal (∑ n ∈ Finset.range N, cTerm n) ≤ K := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hc_nn n]
      refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_le_tsum (Finset.range N))
      dsimp only [cTerm]; split_ifs with hgn
      · simp
      · rw [ENNReal.ofReal_mul (mul_nonneg hτ.le (pow_nonneg hγ₀ n)),
          ENNReal.ofReal_toReal (hk_ne hgn)]
    simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hc_nn n)] using
      ENNReal.toReal_mono hK hle
  rw [← ha0]; linarith [htele N]

/-- Dynamic Programming Principle (pointwise):
for every Markov policy `pi : Kernel S A`, `V^*_τ(s) ≤ V^π_τ(s)`. -/
theorem policyValueEReal_ge_optValueBB (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (pi : Kernel S A) [IsMarkovKernel pi] (s : S) :
    (optValueBB P c μ γ τ hγ₀ hγ₁ hτ s : EReal) ≤ policyValueEReal P c μ γ τ pi s := by
  set VStar := optValueBB P c μ γ τ hγ₀ hγ₁ hτ
  set κ := stateStepKernel P pi
  set K : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (τ * γ ^ n) * ∫⁻ s' : S, klDiv (pi s') μ ∂((κ ^ n) s)
  rw [policyValueEReal_def]; change (VStar s : EReal) ≤ _ + (K : EReal)
  by_cases htop : K = ⊤
  · rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have htend := ((summable_pow_integral κ (measurable_expectedCost c pi)
      (abs_expectedCost_le c pi) hγ₀ hγ₁ s).hasSum.tendsto_sum_nat.add
      (tendsto_pow_integral_zero κ hγ₀ hγ₁ VStar s)).add (tendsto_const_nhds (x := K.toReal))
    rw [← EReal.coe_ennreal_toReal htop]; norm_cast
    exact ge_of_tendsto (by simpa only [add_zero] using htend)
      (Filter.Eventually.of_forall (optValueBB_le_partial_series P c μ hγ₀ hγ₁ hτ pi s htop))

/-- Dynamic Programming Principle (integrated over `ρ`):
for every Markov policy `pi : Kernel S A`, `∫ V^*_τ dρ ≤ V^π_τ(ρ)`. -/
theorem expectedPolicyValueEReal_ge_optValueBB (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (pi : Kernel S A) [IsMarkovKernel pi] (ρ : Measure S) [IsFiniteMeasure ρ] :
    ((∫ s : S, optValueBB P c μ γ τ hγ₀ hγ₁ hτ s ∂ρ : ℝ) : EReal) ≤
      expectedPolicyValueEReal P c μ γ τ pi ρ := by
  set VStar := optValueBB P c μ γ τ hγ₀ hγ₁ hτ
  set κ := stateStepKernel P pi
  let gCost (s : S) := ∑' n : ℕ, γ ^ n * ∫ s' : S, expectedCost c pi s' ∂((κ ^ n) s)
  let gPart (N : ℕ) (s : S) :=
    ∑ n ∈ Finset.range N, γ ^ n * ∫ s' : S, expectedCost c pi s' ∂((κ ^ n) s) +
      γ ^ N * ∫ s' : S, VStar s' ∂((κ ^ N) s)
  let kSeries (s : S) :=
    ∑' n : ℕ, ENNReal.ofReal (τ * γ ^ n) * ∫⁻ s' : S, klDiv (pi s') μ ∂((κ ^ n) s)
  rw [expectedPolicyValueEReal_def]
  change _ ≤ ((∫ s : S, gCost s ∂ρ : ℝ) : EReal) + ((∫⁻ s : S, kSeries s ∂ρ : ℝ≥0∞) : EReal)
  by_cases htop : ∫⁻ s : S, kSeries s ∂ρ = ⊤
  · rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · let M₀ : ℝ := ‖c‖ / (1 - γ) + ‖VStar‖
    have hgPart_meas (N : ℕ) : Measurable (gPart N) :=
      (Finset.measurable_sum (Finset.range N) fun n _ ↦ measurable_const.mul
        ((measurable_expectedCost c pi).stronglyMeasurable.integral_kernel
          (κ := κ ^ n)).measurable).add (measurable_const.mul
        (VStar.measurable.stronglyMeasurable.integral_kernel (κ := κ ^ N)).measurable)
    have hgPart_le (N : ℕ) (s : S) : |gPart N s| ≤ M₀ := (abs_add_le _ _).trans <| add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun n _ ↦ abs_pow_integral_le κ (measurable_expectedCost c pi)
          (abs_expectedCost_le c pi) hγ₀ n s).trans <| by
            rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hγ₀ hγ₁, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hγ₀ hγ₁).sum_le_tsum
              (Finset.range N) fun n _ ↦ pow_nonneg hγ₀ n) (norm_nonneg c)))
      ((abs_pow_integral_le κ VStar.measurable VStar.norm_coe_le_norm hγ₀ N s).trans
        ((mul_le_mul_of_nonneg_left (pow_le_one₀ hγ₀ hγ₁.le) (norm_nonneg VStar)).trans_eq
          (mul_one _)))
    have hV_nn (s : S) : 0 ≤ VStar s + M₀ := by
      linarith [(abs_le.mp (VStar.norm_coe_le_norm s)).1,
        div_nonneg (norm_nonneg c) (sub_pos.mpr hγ₁).le]
    have hg_nn (N : ℕ) (s : S) : 0 ≤ gPart N s + M₀ := by linarith [(abs_le.mp (hgPart_le N s)).1]
    have hpt_enn (N : ℕ) (s : S) :
        ENNReal.ofReal (VStar s + M₀) ≤ ENNReal.ofReal (gPart N s + M₀) + kSeries s := by
      by_cases hk : kSeries s = ⊤
      · rw [hk, add_top]; exact le_top
      · have hp := optValueBB_le_partial_series P c μ hγ₀ hγ₁ hτ pi s hk N
        rw [← ENNReal.ofReal_toReal hk, ← ENNReal.ofReal_add (hg_nn N s) ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by dsimp [gPart]; linarith)
    have hint_part (N : ℕ) :
        ∫ s : S, VStar s ∂ρ ≤ ∫ s : S, gPart N s ∂ρ + (∫⁻ s : S, kSeries s ∂ρ).toReal := by
      have hgPart_int : Integrable (gPart N) ρ :=
        Integrable.of_bound (hgPart_meas N).aestronglyMeasurable M₀ (ae_of_all _ (hgPart_le N))
      have hV_add_int : Integrable (fun s : S ↦ VStar s + M₀) ρ :=
        (VStar.integrable ρ).add (integrable_const M₀)
      have hg_add_int : Integrable (fun s : S ↦ gPart N s + M₀) ρ :=
        hgPart_int.add (integrable_const M₀)
      have hmono := lintegral_mono (μ := ρ) (hpt_enn N)
      rw [← ofReal_integral_eq_lintegral_ofReal hV_add_int (ae_of_all _ hV_nn),
        lintegral_add_left ((hgPart_meas N).add_const M₀).ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hg_add_int (ae_of_all _ (hg_nn N)),
        ← ENNReal.ofReal_toReal htop,
        ← ENNReal.ofReal_add (integral_nonneg (hg_nn N)) ENNReal.toReal_nonneg,
        ENNReal.ofReal_le_ofReal_iff
          (add_nonneg (integral_nonneg (hg_nn N)) ENNReal.toReal_nonneg),
        integral_add (VStar.integrable ρ) (integrable_const M₀),
        integral_add hgPart_int (integrable_const M₀)] at hmono
      linarith
    have hdom := tendsto_integral_of_dominated_convergence (μ := ρ) (fun _ ↦ M₀)
      (fun N ↦ (hgPart_meas N).aestronglyMeasurable) (integrable_const M₀)
      (fun N ↦ ae_of_all _ (hgPart_le N)) (ae_of_all _ fun s ↦ by
        simpa only [gPart, gCost, add_zero] using
          ((summable_pow_integral κ (measurable_expectedCost c pi)
            (abs_expectedCost_le c pi) hγ₀ hγ₁ s).hasSum.tendsto_sum_nat).add
            (tendsto_pow_integral_zero κ hγ₀ hγ₁ VStar s))
    rw [← EReal.coe_ennreal_toReal htop]; norm_cast
    exact ge_of_tendsto (hdom.add tendsto_const_nhds) (Filter.Eventually.of_forall hint_part)

/-- Optimality of `optPolicy` among all admissible policies (pointwise). -/
theorem policyVValueBB_optPolicy_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (pi : AdmissiblePolicy S A μ) (s : S) :
    policyVValueBB P c μ γ τ hγ₀ hγ₁ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ≤
      policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s := by
  rw [policyVValueBB_optPolicy_eq, ← EReal.coe_le_coe_iff,
    ← policyValueEReal_eq_policyVValueBB P c μ γ τ hγ₀ hγ₁ hτ.le pi s]
  exact policyValueEReal_ge_optValueBB P c μ γ τ hγ₀ hγ₁ hτ pi.toKernel s

/-- Optimality of `optPolicy` among all admissible policies (integrated against `ρ`). -/
theorem integral_policyVValueBB_optPolicy_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (pi : AdmissiblePolicy S A μ) (ρ : Measure S) [IsFiniteMeasure ρ] :
    ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ ≤
      ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s ∂ρ :=
  integral_mono ((policyVValueBB _ _ _ _ _ _ _ _).integrable ρ)
    ((policyVValueBB _ _ _ _ _ _ _ _).integrable ρ)
    (policyVValueBB_optPolicy_le P c μ γ τ hγ₀ hγ₁ hτ pi)

end OptimalBellmanDPP

section QRealizability

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- `Q^π_τ`-realisability under linear function approximation. -/
def IsQRealizable {N : ℕ} (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (φ : S × A → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ pi : AdmissiblePolicy S A μ, ∃ θ : EuclideanSpace ℝ (Fin N),
    ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θ sa

theorem isQRealizable_iff {N : ℕ} (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (φ : S × A → EuclideanSpace ℝ (Fin N)) :
    IsQRealizable P c μ γ τ hγ₀ hγ₁ φ ↔ ∀ pi : AdmissiblePolicy S A μ,
      ∃ θ : EuclideanSpace ℝ (Fin N),
        ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θ sa := by
  rfl

end QRealizability

section PerformanceDifference

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Performance Difference Lemma, integrated form against `ρ`. -/
theorem performance_difference_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : Measure S) [IsFiniteMeasure ρ] (pi pi' : AdmissiblePolicy S A μ) :
    ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s ∂ρ -
        ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ pi' s ∂ρ =
      (1 / (1 - γ)) * ∫ s : S,
        (∫ a : A, (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi' (s, a) + τ * pi'.logDensity s a)
            ∂(pi.toKernel s) -
          ∫ a : A, (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi' (s, a) + τ * pi'.logDensity s a)
            ∂(pi'.toKernel s) +
          τ * (klDiv (pi.toKernel s) (pi'.toKernel s)).toReal)
        ∂(stateOccupancyMeasure P pi.toKernel γ ρ) := by
  set V := policyVValueBB P c μ γ τ hγ₀ hγ₁ pi
  set V' := policyVValueBB P c μ γ τ hγ₀ hγ₁ pi'
  set Q' := policyQValueBB P c μ γ τ hγ₀ hγ₁ pi'
  set κ := stateStepKernel P pi.toKernel
  set ΔV : BoundedBorelMap S ℝ := V - V'
  let ΔBB : BoundedBorelMap S ℝ := BoundedBorelMap.ofFunction
    (fun s ↦ ΔV s - γ * ∫ s' : S, ΔV s' ∂(κ s))
    (ΔV.measurable.sub
      (measurable_const.mul ΔV.measurable.stronglyMeasurable.integral_kernel.measurable))
    ⟨‖ΔV‖ + γ * ‖ΔV‖, by positivity, fun s ↦ (abs_sub _ _).trans <| by
      rw [abs_mul, abs_of_nonneg hγ₀]
      exact add_le_add (ΔV.norm_coe_le_norm s)
        (mul_le_mul_of_nonneg_left (integral_bb_le_norm (κ s) ΔV) hγ₀)⟩
  have hpt (s : S) :
      (∫ a : A, (Q' (s, a) + τ * pi'.logDensity s a) ∂(pi.toKernel s) -
          ∫ a : A, (Q' (s, a) + τ * pi'.logDensity s a) ∂(pi'.toKernel s) +
          τ * (klDiv (pi.toKernel s) (pi'.toKernel s)).toReal) = ΔBB s := by
    have hQ'_int := integrable_slice Q' s (pi.toKernel s)
    have hl_int := integrable_logDensity_slice pi s (pi.toKernel s)
    have hl'_int := integrable_logDensity_slice pi' s (pi.toKernel s)
    have h1 := (policyVValueBB_eq_integral_q_add_kl P c μ γ τ hγ₀ hγ₁ pi' s).symm
    have h2 : ∫ a : A, (Q' (s, a) + τ * pi'.logDensity s a) ∂(pi.toKernel s) +
          τ * (klDiv (pi.toKernel s) (pi'.toKernel s)).toReal =
          ∫ a : A, (Q' (s, a) + τ * pi.logDensity s a) ∂(pi.toKernel s) := by
      have hl : Integrable (fun a ↦ Q' (s, a) + τ * pi'.logDensity s a) (pi.toKernel s) :=
        hQ'_int.add (hl'_int.const_mul τ)
      have hr : Integrable (fun a ↦ τ * (pi.logDensity s a - pi'.logDensity s a))
          (pi.toKernel s) := (hl_int.sub hl'_int).const_mul τ
      rw [pi.toReal_klDiv_toKernel_toKernel_eq pi' s, ← integral_const_mul τ,
        ← integral_add hl hr]
      exact integral_congr_ae (ae_of_all _ fun a ↦ by ring)
    have h3 : ∫ a : A, (Q' (s, a) + τ * pi.logDensity s a) ∂(pi.toKernel s) =
        expectedCost c pi.toKernel s + γ * ∫ s' : S, V' s' ∂(κ s) +
          τ * (klDiv (pi.toKernel s) μ).toReal := by
      rw [integral_add hQ'_int (hl_int.const_mul τ),
        show (fun a : A ↦ Q' (s, a)) = fun a : A ↦ qFromVFun P c γ V' (s, a) from
          funext fun a ↦ policyQValueBB_eq_qFromVFun P c μ γ τ hγ₀ hγ₁ pi' (s, a),
        integral_qFromVFun P pi.toKernel c γ V' s, integral_const_mul,
        ← pi.toReal_klDiv_toKernel_eq s]
    have h4 := policyVValueBB_apply P c μ γ τ hγ₀ hγ₁ pi s
    rw [policyBellmanVFun_def, show (fun a : A ↦ c (s, a) + γ * ∫ s' : S, V s' ∂(P (s, a))) =
        fun a : A ↦ qFromVFun P c γ V (s, a) from funext fun a ↦ (qFromVFun_def P c γ V _).symm,
      integral_qFromVFun P pi.toKernel c γ V s] at h4
    have h5 : ∫ s' : S, ΔV s' ∂(κ s) = ∫ s' : S, V s' ∂(κ s) - ∫ s' : S, V' s' ∂(κ s) := by
      rw [← integral_sub (V.integrable _) (V'.integrable _)]; rfl
    rw [BoundedBorelMap.ofFunction_apply, BoundedBorelMap.sub_apply, h5]
    linarith [h1, h2, h3, h4]
  let u (n : ℕ) := γ ^ n * ∫ s : S, ΔV s ∂((κ ^ n : Kernel S S) ∘ₘ ρ)
  have hu_step (n : ℕ) :
      γ ^ n * ∫ s : S, ΔBB s ∂((κ ^ n : Kernel S S) ∘ₘ ρ) = u n - u (n + 1) := by
    have hcomp : ∫ s : S, ∫ s' : S, ΔV s' ∂(κ s) ∂((κ ^ n : Kernel S S) ∘ₘ ρ) =
        ∫ s' : S, ΔV s' ∂((κ ^ (n + 1) : Kernel S S) ∘ₘ ρ) := by
      rw [← integral_comp_measure κ ((κ ^ n : Kernel S S) ∘ₘ ρ) ΔV, Measure.comp_assoc,
        show κ ∘ₖ (κ ^ n) = κ ^ (n + 1) by rw [Nat.add_comm n 1, Kernel.pow_add, pow_one]]
    rw [show (fun s : S ↦ ΔBB s) = fun s : S ↦ ΔV s - γ * ∫ s' : S, ΔV s' ∂(κ s) from
        funext fun s ↦ BoundedBorelMap.ofFunction_apply _ _ _ s,
      integral_sub (ΔV.integrable _) ((integrable_integral_bb_kernel κ ΔV _).const_mul γ),
      integral_const_mul, hcomp]
    dsimp [u]; rw [pow_succ]; ring
  have hu_bdd (n : ℕ) : |u n| ≤ (‖ΔV‖ * ρ.real Set.univ) * γ ^ n := by
    dsimp [u]; rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ n), mul_comm _ (γ ^ n)]
    refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs.trans
      (integral_mono (ΔV.integrable ((κ ^ n : Kernel S S) ∘ₘ ρ)).abs (integrable_const ‖ΔV‖)
        ΔV.norm_coe_le_norm)).trans_eq ?_) (pow_nonneg hγ₀ n)
    rw [integral_const, smul_eq_mul, mul_comm]; simp [Measure.real]
  have hu_zero : u 0 = ∫ s : S, V s ∂ρ - ∫ s : S, V' s ∂ρ := by
    dsimp [u]; rw [pow_zero, one_mul, pow_zero, Kernel.one_def, Measure.id_comp,
      ← integral_sub (V.integrable ρ) (V'.integrable ρ)]; rfl
  rw [integral_congr_ae (ae_of_all _ hpt)]
  change _ = (1 / (1 - γ)) * ∫ s : S, ΔBB s ∂(stateOccupancyMeasure P pi.toKernel γ ρ)
  rw [integral_stateOccupancyMeasure_bb P pi.toKernel hγ₀ hγ₁ ρ ΔBB, ← mul_assoc,
    one_div_mul_cancel (sub_pos.mpr hγ₁).ne', one_mul, tsum_congr hu_step,
    tsum_sub_shift hγ₀ hγ₁ hu_bdd, hu_zero]

/-- Performance Difference Lemma written in terms of the exact
soft advantage `softAdvantage`. -/
theorem performance_difference_advantage_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : Measure S) [IsFiniteMeasure ρ] (pi pi' : AdmissiblePolicy S A μ) :
    ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s ∂ρ -
        ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ pi' s ∂ρ =
      (1 / (1 - γ)) * ∫ s : S,
        (∫ a : A, softAdvantage (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi')
            (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi') τ pi' (s, a) ∂(pi.toKernel s) +
          τ * (klDiv (pi.toKernel s) (pi'.toKernel s)).toReal)
        ∂(stateOccupancyMeasure P pi.toKernel γ ρ) := by
  rw [performance_difference_eq P c μ γ τ hγ₀ hγ₁ ρ pi pi']
  refine congrArg (fun x : ℝ ↦ (1 / (1 - γ)) * x) (integral_congr_ae (ae_of_all _ fun s ↦ ?_))
  have hsum_int : Integrable (fun a : A ↦ policyQValueBB P c μ γ τ hγ₀ hγ₁ pi' (s, a) +
      τ * pi'.logDensity s a) (pi.toKernel s) :=
    (integrable_slice _ s _).add ((integrable_logDensity_slice pi' s _).const_mul τ)
  simp_rw [softAdvantage_def]
  rw [integral_sub hsum_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← policyVValueBB_eq_integral_q_add_kl P c μ γ τ hγ₀ hγ₁ pi' s]

/-- Pointwise Performance Difference Lemma at initial state `s`.
-/
theorem performance_difference_pointwise_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi pi' : AdmissiblePolicy S A μ) (s : S) :
    policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s - policyVValueBB P c μ γ τ hγ₀ hγ₁ pi' s =
      (1 / (1 - γ)) * ∫ s' : S,
        (∫ a : A, (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi' (s', a) + τ * pi'.logDensity s' a)
            ∂(pi.toKernel s') -
          ∫ a : A, (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi' (s', a) + τ * pi'.logDensity s' a)
            ∂(pi'.toKernel s') +
          τ * (klDiv (pi.toKernel s') (pi'.toKernel s')).toReal)
        ∂(stateOccupancyMeasure P pi.toKernel γ (Measure.dirac s)) := by
  have h := performance_difference_eq P c μ γ τ hγ₀ hγ₁ (Measure.dirac s) pi pi'
  rwa [integral_dirac' _ s (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi).measurable.stronglyMeasurable,
    integral_dirac' _ s (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi').measurable.stronglyMeasurable] at h

/-- Pointwise Performance Difference Lemma via `softAdvantage`. -/
theorem performance_difference_advantage_pointwise_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi pi' : AdmissiblePolicy S A μ) (s : S) :
    policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s - policyVValueBB P c μ γ τ hγ₀ hγ₁ pi' s =
      (1 / (1 - γ)) * ∫ s' : S,
        (∫ a : A, softAdvantage (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi')
            (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi') τ pi' (s', a) ∂(pi.toKernel s') +
          τ * (klDiv (pi.toKernel s') (pi'.toKernel s')).toReal)
        ∂(stateOccupancyMeasure P pi.toKernel γ (Measure.dirac s)) := by
  have h := performance_difference_advantage_eq P c μ γ τ hγ₀ hγ₁ (Measure.dirac s) pi pi'
  rwa [integral_dirac' _ s (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi).measurable.stronglyMeasurable,
    integral_dirac' _ s (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi').measurable.stronglyMeasurable] at h

end PerformanceDifference

attribute [nolint defsWithUnderscore]
  policyBellmanQOp policyQValueBB policyBellmanVOp policyVValueBB
  optSoftBellmanVOp optValueBB optQValueBB optPolicy IsQRealizable

end Papers.arxiv_2602_10838
