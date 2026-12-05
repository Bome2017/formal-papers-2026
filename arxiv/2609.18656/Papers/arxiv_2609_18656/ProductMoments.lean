module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Zechao Li, Lijun Zhang,
"Revisiting Distributed Sign-Based Variance Reduction", arXiv:2609.18656 (v1),
https://arxiv.org/abs/2609.18656v1. Original paper copyright (c) 2026 Wei Jiang, Zechao Li, Lijun
Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2609_18656/README.md.
-/

public import Papers.arxiv_2609_18656.Setup
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Shared Product-Space Moment, Orthogonality, and Variance-Reduction Tracking Lemmas

Product-space Fubini/orthogonality, $L^2$-measurability, smoothness integrability, stochastic
initialization variance, worker increment tracking, downlink compression, finite-sum
paired-difference tracking, and average tracking telescoping lemmas from Assumptions 1–3 of
*Revisiting Distributed Sign-Based Variance Reduction* (Jiang, Li, Zhang, `arXiv:2609.18656v1`),
using only standard Lean axioms.

## Main declarations

* `integral_comp_measurePreserving`, `memLp_signVec_comp`, `nontrivial_euclideanSpace_fin`:
  shared `MeasurePreserving` change-of-variables expectation, $L^2(\mu)$ boundedness of
  `signVec` composition, and `[NeZero d]` nontriviality of `EuclideanSpace ℝ (Fin d)`.
* `memLp_grad_of_hasLipschitzGrad`, `integrable_of_hasLipschitzGrad`, `integrable_l1Norm_of_memLp`,
  `integral_norm_le_sqrt_integral_norm_sq`, `avg_sqrt_le_sqrt_avg`: $L^2$/integrability under
  $L$-smoothness and continuous/discrete Cauchy–Schwarz bounds.
* `integral_pi_avg_norm_sq_eq`, `integral_prod_add_centered_norm_sq`: product-space orthogonality
  and independent-sum variance identities.
* `initTracker`, `initMeasure`, `memLp_initTracker`, `integral_initError_norm_sq_le`:
  stochastic initialization variance $E_1 \le c H^2 / B_0$.
* `workerIncrement`, `workerIncrement_second_moment_le`, `stepMeasure`,
  `memLp_prod_stochastic_tracker_step`, `integral_prod_stochastic_tracking_step_le`:
  worker increment second moment (Eq. (18)) and one-step stochastic
  tracking recursion (Eqs. (B.1)–(B.6)).
* `memLp_prod_downlink_step`, `integral_prod_downlink_movement_le`,
  `integral_prod_downlink_descent_le`: unbiased downlink compression moments and one-step descent
  (Eqs. (20)–(21) `\label{eq:l2-downlink}`–`\label{eq:l2-moments}`, Eqs. (B.17)–(B.22)).
* `fsPairDiff`, `fsStepMeasure`, `memLp_prod_fs_tracker_step`, `integral_prod_fs_tracking_step_le`:
  finite-sum paired component-difference tracking step (Eq. (32) `\label{eq:fs-recursion}`,
  Lemma C.1 `\label{lemma:fs-tracking}`, Eq. (C.3) `\label{eq:fs-local-error}`, Eqs. (C.4)–(C.6)).
* `avg_tracking_error_le_of_recursion`: average tracking telescoping lemma (Eq. (B.8)).

## Source correspondence

* `appendix_general.tex`: Appendix B.1 initialization variance,
  worker increment tracking (Eq. (18) `\label{eq:update-moment}`, Eqs. (B.1)–(B.6)
  `\label{eq:tracking-movement}`), downlink descent (Eqs. (20)–(21)
  `\label{eq:l2-downlink}`–`\label{eq:l2-moments}`, Eqs. (B.17)–(B.22)), and average tracking
  recursion (Eq. (B.8)).
* `finite_sum_proofs.tex`: finite-sum paired-difference tracking
  (Eq. (32) `\label{eq:fs-recursion}`, Lemma C.1 `\label{lemma:fs-tracking}`, Eq. (C.3)
  `\label{eq:fs-local-error}`, Eqs. (C.4)–(C.6)).

## Formalization notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_18656

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal ProbabilityTheory RealInnerProductSpace

/-! ### Private Auxiliary Lemmas -/
private lemma int_sq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
private lemma int_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
private lemma int_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω - g ω) μ := hf.sub hg
private lemma int_cmul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (c : ℝ)
    (hf : Integrable f μ) : Integrable (fun ω ↦ c * f ω) μ := hf.const_mul c
private lemma integrable_inner_two {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure Ω} {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

private lemma integral_prod_compressor_norm_sq_le {Ω₀ Ψ : Type*} {d : ℕ}
    [MeasurableSpace Ω₀] [MeasurableSpace Ψ] {P₀ : Measure Ω₀} {ν : Measure Ψ}
    [SFinite P₀] [IsProbabilityMeasure ν]
    {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {u : Ω₀ → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 P₀) :
    ∫ p : Ω₀ × Ψ, ‖Q p.2 (u p.1)‖ ^ 2 ∂(P₀.prod ν) ≤ (1 + ω) * ∫ ω₀, ‖u ω₀‖ ^ 2 ∂P₀ := by
  have hint := int_sq (hQ.memLp_prod_comp hQ_meas hu)
  rw [integral_prod _ hint, ← integral_const_mul]
  exact integral_mono hint.integral_prod_left (int_cmul _ (int_sq hu))
    fun ω₀ ↦ hQ.integral_norm_sq_le (u ω₀)

private lemma memLp_prod_oracle_eval {n d : ℕ} {Ω₀ Ξ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ξ] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    (P : StochasticOracleProblem n d Ξ) (j : Fin n)
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun q : Ω₀ × Ξ ↦ P.g j (x q.1) q.2) 2 (P₀.prod (P.μ j)) := by
  have : IsProbabilityMeasure (P.μ j) := P.prob j
  have hae : AEStronglyMeasurable (fun q : Ω₀ × Ξ ↦ P.g j (x q.1) q.2) (P₀.prod (P.μ j)) :=
    ⟨fun q ↦ P.g j (hx.aestronglyMeasurable.mk x q.1) q.2, (P.measurable_g j).comp_measurable
      ((hx.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_fst).prodMk
        measurable_snd),
      by filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
          hx.aestronglyMeasurable.ae_eq_mk] with q hq; simp only [hq]⟩
  have hsq : AEStronglyMeasurable (fun q : Ω₀ × Ξ ↦ ‖P.g j (x q.1) q.2‖ ^ 2) (P₀.prod (P.μ j)) :=
    hae.norm.pow 2
  refine (memLp_two_iff_integrable_sq_norm hae).mpr ((integrable_prod_iff hsq).mpr
    ⟨ae_of_all _ fun ω₀ ↦ int_sq (P.memLp_g j (x ω₀)),
      (integrable_const (P.H ^ 2)).mono' hsq.norm.integral_prod_right' (ae_of_all _ fun ω₀ ↦ by
        simp_rw [Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact P.second_moment j (x ω₀))⟩)

private lemma memLp_prod_pi_compressed_avg {n d : ℕ} {Ω₀ α Ψ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace α] [MeasurableSpace Ψ]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {μ : Fin n → Measure α}
    [∀ j, IsProbabilityMeasure (μ j)] {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {W : Fin n → Ω₀ × α → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ j : Fin n, MemLp (W j) 2 (P₀.prod (μ j))) :
    MemLp (fun p : Ω₀ × (Fin n → α × Ψ) ↦
      (n : ℝ)⁻¹ • ∑ j : Fin n, Q (p.2 j).2 (W j (p.1, (p.2 j).1)))
      2 (P₀.prod (Measure.pi fun j : Fin n ↦ (μ j).prod ν)) :=
  (memLp_finsetSum Finset.univ fun j _ ↦
    ((hQ.memLp_prod_comp hQ_meas (hW j)).comp_measurePreserving
      (measurePreserving_prodAssoc P₀ (μ j) ν).symm).comp_measurePreserving
        ((MeasurePreserving.id P₀).prod
          (measurePreserving_eval (fun k : Fin n ↦ (μ k).prod ν) j))).const_smul (n : ℝ)⁻¹

/-! ### Shared Measure-Theoretic and Euclidean Space Helpers -/

/-- Change-of-variables expectation along a `MeasurePreserving` map. -/
theorem integral_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {g : Ω₁ → Ω₂}
    (hmp : MeasurePreserving g μ₁ μ₂) {f : Ω₂ → ℝ} (hf : AEStronglyMeasurable f μ₂) :
    ∫ x, f (g x) ∂μ₁ = ∫ y, f y ∂μ₂ := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)]

/-- Composition with `signVec` preserves $L^2(\mu)$ membership on any finite measure space. -/
theorem memLp_signVec_comp {Ω : Type*} {d : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : MemLp z 2 μ) :
    MemLp (fun a ↦ signVec (z a)) 2 μ :=
  MemLp.of_bound
    (measurable_signVec.comp_aemeasurable hz.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (Real.sqrt (d : ℝ)) (Filter.Eventually.of_forall fun a ↦ (norm_signVec (z a)).le)

/-- For `d ≠ 0`, `EuclideanSpace ℝ (Fin d)` is nontrivial. -/
theorem nontrivial_euclideanSpace_fin {d : ℕ} [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦
      v ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) h
    simp at h0⟩⟩

/-! ### Smoothness Integrability and $L^2$/Cauchy–Schwarz Helpers -/
section SmoothnessAndCS
variable {Ω : Type*} {d : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
/-- If `f` has `L`-Lipschitz gradient `gradF` and `x ∈ L²(μ)`, then `gradF ∘ x ∈ L²(μ)`. -/
theorem memLp_grad_of_hasLipschitzGrad [IsFiniteMeasure μ] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 μ) : MemLp (fun ω ↦ gradF (x ω)) 2 μ := by
  have hdom : MemLp (fun ω ↦ ‖gradF 0‖ + L * ‖x ω‖) 2 μ :=
    (memLp_const ‖gradF 0‖).add (hx.norm.const_mul L)
  refine hdom.mono' ((LipschitzWith.of_dist_le_mul (K := (⟨L, hsmooth.nonneg⟩ : NNReal)) fun u v ↦
      by rw [dist_eq_norm, dist_eq_norm]; exact hsmooth.lipschitz u v).continuous
      |>.comp_aestronglyMeasurable hx.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
    linarith [show ‖gradF (x ω) - gradF 0‖ ≤ L * ‖x ω‖ by simpa using hsmooth.lipschitz (x ω) 0,
      show ‖gradF (x ω)‖ ≤ ‖gradF (x ω) - gradF 0‖ + ‖gradF 0‖ by
        simpa using norm_le_norm_sub_add (gradF (x ω)) (gradF 0)])
/-- If `f` has `L`-Lipschitz gradient `gradF` and `x ∈ L²(μ)`, then `f ∘ x` is integrable. -/
theorem integrable_of_hasLipschitzGrad [IsFiniteMeasure μ] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 μ) : Integrable (fun ω ↦ f (x ω)) μ := by
  refine (int_add (int_add (integrable_const |f 0|)
      (int_cmul ‖gradF 0‖ (hx.integrable one_le_two).norm))
      (int_cmul (L / 2) (int_sq hx))).mono'
    ((continuous_iff_continuousAt.mpr fun u ↦ (hsmooth.hasFDerivAt u).continuousAt)
      |>.comp_aestronglyMeasurable hx.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
    have habs : |f (x ω) - f 0 - ⟪gradF 0, x ω⟫| ≤ L / 2 * ‖x ω‖ ^ 2 := by
      simpa using hsmooth.abs_sub_sub_inner_le 0 (x ω)
    have hcs := abs_real_inner_le_norm (gradF 0) (x ω); rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp habs).1, (abs_le.mp hcs).1, neg_abs_le (f 0)],
      by linarith [(abs_le.mp habs).2, (abs_le.mp hcs).2, le_abs_self (f 0)]⟩)
/-- If `g ∈ L²(μ)` on a finite measure space, then `ω ↦ ‖g ω‖₁` is integrable under `μ`. -/
theorem integrable_l1Norm_of_memLp [IsFiniteMeasure μ] {g : Ω → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 μ) : Integrable (fun ω ↦ Convex.lpNorm 1 (g ω)) μ :=
  (int_cmul (Real.sqrt (d : ℝ)) (hg.integrable one_le_two).norm).mono'
    (continuous_lpNorm_one.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Convex.lpNorm_nonneg 1 (g ω))]
      exact lpNorm_one_le_sqrt_mul_norm (g ω))
/-- On a probability space, $\mathbb{E}\|e\|_2 \le \sqrt{\mathbb{E}\|e\|_2^2}$ for $e \in L^2$. -/
theorem integral_norm_le_sqrt_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [IsProbabilityMeasure μ] {e : Ω → E} (he : MemLp e 2 μ) :
    ∫ ω, ‖e ω‖ ∂μ ≤ Real.sqrt (∫ ω, ‖e ω‖ ^ 2 ∂μ) := by
  set m : ℝ := ∫ ω, ‖e ω‖ ∂μ
  have hnorm : Integrable (fun ω ↦ ‖e ω‖) μ := (he.integrable one_le_two).norm
  have hval : ∫ ω, (‖e ω‖ - m) ^ 2 ∂μ = (∫ ω, ‖e ω‖ ^ 2 ∂μ) - m ^ 2 := by
    rw [show (fun ω ↦ (‖e ω‖ - m) ^ 2) = fun ω ↦ (‖e ω‖ ^ 2 - (2 * m) * ‖e ω‖) + m ^ 2 from
      funext fun _ ↦ by ring,
      integral_add (int_sub (int_sq he) (int_cmul _ hnorm)) (integrable_const _),
      integral_sub (int_sq he) (int_cmul _ hnorm), integral_const_mul, integral_const,
      probReal_univ, one_smul]; dsimp [m]; ring
  exact Real.le_sqrt_of_sq_le (by linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (‖e ω‖ - m)])
/-- Discrete Cauchy–Schwarz/Jensen inequality for square roots. -/
theorem avg_sqrt_le_sqrt_avg {K : ℕ} (hK : 1 ≤ K) {a : ℕ → ℝ} (ha : ∀ t < K, 0 ≤ a t) :
    (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, Real.sqrt (a t) ≤
      Real.sqrt ((K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, a t) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  set m : ℝ := (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, Real.sqrt (a t)
  have hval : (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, (Real.sqrt (a t) - m) ^ 2 =
      (K : ℝ)⁻¹ * (∑ t ∈ Finset.range K, a t) - m ^ 2 := by
    rw [Finset.sum_congr rfl fun t ht ↦ show (Real.sqrt (a t) - m) ^ 2 =
          a t - 2 * m * Real.sqrt (a t) + m ^ 2 by
        nlinarith [Real.sq_sqrt (ha t (Finset.mem_range.mp ht))],
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul,
      ← mul_inv_cancel_left₀ hKpos.ne' (∑ t ∈ Finset.range K, Real.sqrt (a t))]
    dsimp [m]; field_simp [hKpos.ne']; ring
  exact Real.le_sqrt_of_sq_le (by linarith [mul_nonneg (inv_nonneg.2 hKpos.le) (Finset.sum_nonneg
    fun t (_ : t ∈ Finset.range K) ↦ sq_nonneg (Real.sqrt (a t) - m))])
end SmoothnessAndCS

/-! ### Product-Space Orthogonality and Independent-Sum Variance -/
/-- Variance identity for the average of independent centered $L^2$ vectors on `Measure.pi μ`. -/
theorem integral_pi_avg_norm_sq_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : (i : ι) → Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {d : ℕ} {X : (i : ι) → α i → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, MemLp (X i) 2 (μ i)) (hzero : ∀ i, ∫ a, X i a ∂(μ i) = 0) :
    ∫ ω, ‖((Fintype.card ι : ℕ) : ℝ)⁻¹ • ∑ i : ι, X i (ω i)‖ ^ 2 ∂(Measure.pi μ) =
      (((Fintype.card ι : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∫ a, ‖X i a‖ ^ 2 ∂(μ i) := by
  classical
  let P : Measure (∀ i, α i) := Measure.pi μ
  have hint : ∀ i j : ι, Integrable (fun ω : ∀ k, α k ↦ ⟪X i (ω i), X j (ω j)⟫) P := fun i j ↦
    integrable_inner_two ((hX i).comp_measurePreserving (measurePreserving_eval μ i))
      ((hX j).comp_measurePreserving (measurePreserving_eval μ j))
  have hmean : ∀ i : ι, ∫ ω : ∀ k, α k, X i (ω i) ∂P = 0 := fun i ↦
    (integral_comp_eval (X := α) (f := X i) (hX i).aestronglyMeasurable).trans (hzero i)
  have hcross : ∀ {i j : ι}, i ≠ j → ∫ ω : ∀ k, α k, ⟪X i (ω i), X j (ω j)⟫ ∂P = 0 := fun hij ↦ by
    have heval : ∀ k : ι, Integrable (X k) (P.map (Function.eval k)) := fun k ↦ by
      rw [(measurePreserving_eval μ k).map_eq]; exact (hX k).integrable one_le_two
    have hbilin := ((ProbabilityTheory.iIndepFun_pi (μ := μ) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).indepFun hij).integral_bilin_comp_comp
      (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
      (heval _) (heval _) (innerSL ℝ)
    simp only [innerSL_apply_apply ℝ, id_eq] at hbilin; rw [hbilin, hmean, hmean, inner_zero_left]
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← real_inner_self_eq_norm_sq,
    sum_inner, inner_sum]
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j,
    Finset.sum_eq_single i (fun j _ hji ↦ hcross hji.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp_rw [real_inner_self_eq_norm_sq]
  exact integral_comp_eval (X := α) (f := fun a ↦ ‖X i a‖ ^ 2)
    ((hX i).aestronglyMeasurable.norm.pow 2)
/-- Product-space orthogonality:
$\mathbb{E}\|u + \delta\|_2^2 = \mathbb{E}\|u\|_2^2 + \mathbb{E}\|\delta\|_2^2$. -/
theorem integral_prod_add_centered_norm_sq {Ω₀ Ω₁ : Type*} {d : ℕ}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω₀} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {u : Ω₀ → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 P₀)
    {δ : Ω₀ × Ω₁ → EuclideanSpace ℝ (Fin d)} (hδ : MemLp δ 2 (P₀.prod P₁))
    (hmean : ∀ ω₀, ∫ ω₁, δ (ω₀, ω₁) ∂P₁ = 0) :
    ∫ p, ‖u p.1 + δ p‖ ^ 2 ∂(P₀.prod P₁) =
      ∫ ω₀, ‖u ω₀‖ ^ 2 ∂P₀ + ∫ p, ‖δ p‖ ^ 2 ∂(P₀.prod P₁) := by
  have hu_sq : Integrable (fun p : Ω₀ × Ω₁ ↦ ‖u p.1‖ ^ 2) (P₀.prod P₁) := int_sq (hu.comp_fst P₁)
  have hinner := integrable_inner_two (hu.comp_fst P₁) hδ
  have hcross : ∫ p : Ω₀ × Ω₁, ⟪u p.1, δ p⟫ ∂(P₀.prod P₁) = 0 := by
    rw [integral_prod _ hinner]; refine integral_eq_zero_of_ae ?_
    filter_upwards [(hδ.integrable one_le_two).prod_right_ae] with ω₀ hω₀
    simpa [hmean ω₀] using (innerSL ℝ (u ω₀)).integral_comp_comm hω₀
  rw [show (fun p : Ω₀ × Ω₁ ↦ ‖u p.1 + δ p‖ ^ 2) =
      fun p ↦ (‖u p.1‖ ^ 2 + 2 * ⟪u p.1, δ p⟫) + ‖δ p‖ ^ 2 from
      funext fun p ↦ norm_add_sq_real (u p.1) (δ p),
    integral_add (int_add hu_sq (int_cmul 2 hinner)) (int_sq hδ),
    integral_add hu_sq (int_cmul 2 hinner), integral_const_mul, hcross, mul_zero, add_zero,
    integral_prod _ hu_sq]; simp_rw [integral_const, probReal_univ, one_smul]

private lemma integral_pi_compressed_centered_le {ι α Ψ : Type*} [Fintype ι] {d : ℕ} [NeZero d]
    [MeasurableSpace α] [MeasurableSpace Ψ] {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω C : ℝ}
    (hcard : (0 : ℝ) < (Fintype.card ι : ℝ)) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {W : ι → α → EuclideanSpace ℝ (Fin d)} {m : ι → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i, MemLp (W i) 2 (μ i)) (hm : ∀ i, ∫ a, W i a ∂(μ i) = m i)
    (hC : ∀ i, ∫ a, ‖W i a‖ ^ 2 ∂(μ i) ≤ C) :
    ∫ s : ι → α × Ψ,
        ‖((Fintype.card ι : ℕ) : ℝ)⁻¹ • ∑ i : ι, (Q (s i).2 (W i (s i).1) - m i)‖ ^ 2
        ∂(Measure.pi fun i : ι ↦ (μ i).prod ν) ≤ ((1 + ω) / (Fintype.card ι : ℝ)) * C := by
  let X (i : ι) (q : α × Ψ) := Q q.2 (W i q.1) - m i
  have hQ_mean : ∀ i, ∫ q : α × Ψ, Q q.2 (W i q.1) ∂((μ i).prod ν) = m i := fun i ↦
    (hQ.integral_prod_comp_eq hQ_meas (hW i)).trans (hm i)
  change ∫ s, ‖((Fintype.card ι : ℕ) : ℝ)⁻¹ • ∑ i : ι, X i (s i)‖ ^ 2
    ∂(Measure.pi fun i : ι ↦ (μ i).prod ν) ≤ _
  rw [integral_pi_avg_norm_sq_eq (X := X)
    (fun i ↦ (hQ.memLp_prod_comp hQ_meas (hW i)).sub (memLp_const _)) fun i ↦ by
    rw [integral_sub ((hQ.memLp_prod_comp hQ_meas (hW i)).integrable one_le_two)
      (integrable_const _), hQ_mean i, integral_const, probReal_univ, one_smul, sub_self]]
  have hi_le : ∀ i, ∫ q, ‖X i q‖ ^ 2 ∂((μ i).prod ν) ≤ (1 + ω) * C := fun i ↦
    (show ∫ q, ‖X i q‖ ^ 2 ∂((μ i).prod ν) ≤ ∫ q, ‖Q q.2 (W i q.1)‖ ^ 2 ∂((μ i).prod ν) by
      linarith [integral_norm_sq_eq_add_norm_sq (hQ.memLp_prod_comp hQ_meas (hW i)) (hQ_mean i),
        sq_nonneg ‖m i‖]).trans ((integral_prod_compressor_norm_sq_le hQ hQ_meas (hW i)).trans
      (mul_le_mul_of_nonneg_left (hC i) (by linarith [hQ.nonneg])))
  have hsum : (∑ i : ι, ∫ q, ‖X i q‖ ^ 2 ∂((μ i).prod ν)) ≤
      (Fintype.card ι : ℝ) * ((1 + ω) * C) := (Finset.sum_le_sum fun i _ ↦ hi_le i).trans (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (sq_nonneg _))).trans_eq
    (by field_simp [hcard.ne'])

private lemma integral_prod_pi_compressed_centered_le {n d : ℕ} [NeZero n] [NeZero d]
    {Ω₀ α Ψ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α] [MeasurableSpace Ψ]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {μ : Fin n → Measure α}
    [∀ j, IsProbabilityMeasure (μ j)] {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {u : Ω₀ → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 P₀)
    {W : Fin n → Ω₀ × α → EuclideanSpace ℝ (Fin d)} {m : Fin n → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ j, MemLp (W j) 2 (P₀.prod (μ j))) (hW_pt : ∀ j ω₀, MemLp (fun a ↦ W j (ω₀, a)) 2 (μ j))
    (hm_mem : MemLp (fun ω₀ ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, m j ω₀) 2 P₀)
    (hm_eq : ∀ j ω₀, ∫ a, W j (ω₀, a) ∂(μ j) = m j ω₀)
    {B : Ω₀ → ℝ} (hB_int : Integrable B P₀) (hB_le : ∀ j ω₀, ∫ a, ‖W j (ω₀, a)‖ ^ 2 ∂(μ j) ≤ B ω₀) :
    ∫ p : Ω₀ × (Fin n → α × Ψ),
        ‖u p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n, (Q (p.2 j).2 (W j (p.1, (p.2 j).1)) - m j p.1)‖ ^ 2
        ∂(P₀.prod (Measure.pi fun j : Fin n ↦ (μ j).prod ν)) ≤
      ∫ ω₀, ‖u ω₀‖ ^ 2 ∂P₀ + ((1 + ω) / (n : ℝ)) * ∫ ω₀, B ω₀ ∂P₀ := by
  let Pstep := Measure.pi fun j : Fin n ↦ (μ j).prod ν
  let δ (p : Ω₀ × (Fin n → α × Ψ)) :=
    (n : ℝ)⁻¹ • ∑ j : Fin n, (Q (p.2 j).2 (W j (p.1, (p.2 j).1)) - m j p.1)
  have hδ_mem : MemLp δ 2 (P₀.prod Pstep) := by
    rw [show δ = fun p ↦ ((n : ℝ)⁻¹ • ∑ j : Fin n, Q (p.2 j).2 (W j (p.1, (p.2 j).1))) -
        ((n : ℝ)⁻¹ • ∑ j : Fin n, m j p.1) from
      funext fun p ↦ by dsimp only [δ]; rw [Finset.sum_sub_distrib, smul_sub]]
    exact (memLp_prod_pi_compressed_avg hQ hQ_meas hW).sub (hm_mem.comp_fst Pstep)
  have hδ_mean : ∀ ω₀ : Ω₀, ∫ s, δ (ω₀, s) ∂Pstep = 0 := fun ω₀ ↦ by
    dsimp only [δ]; rw [integral_smul, integral_finsetSum Finset.univ]
    · simp_rw [show ∀ j : Fin n, ∫ s, (Q (s j).2 (W j (ω₀, (s j).1)) - m j ω₀) ∂Pstep = 0 from
        fun j ↦ by
          rw [integral_comp_eval (μ := fun k : Fin n ↦ (μ k).prod ν) (i := j)
            (f := fun q : α × Ψ ↦ Q q.2 (W j (ω₀, q.1)) - m j ω₀)
            ((hQ.memLp_prod_comp hQ_meas (hW_pt j ω₀)).sub (memLp_const _)).aestronglyMeasurable,
            integral_sub ((hQ.memLp_prod_comp hQ_meas (hW_pt j ω₀)).integrable one_le_two)
              (integrable_const _),
            (hQ.integral_prod_comp_eq hQ_meas (hW_pt j ω₀)).trans (hm_eq j ω₀),
            integral_const, probReal_univ, one_smul, sub_self]]; simp
    · exact fun j _ ↦ (((hQ.memLp_prod_comp hQ_meas (hW_pt j ω₀)).sub (memLp_const _))
        |>.comp_measurePreserving (measurePreserving_eval (fun k : Fin n ↦ (μ k).prod ν) j))
        |>.integrable one_le_two
  change ∫ p, ‖u p.1 + δ p‖ ^ 2 ∂(P₀.prod Pstep) ≤ _
  rw [integral_prod_add_centered_norm_sq hu hδ_mem hδ_mean]; refine add_le_add_right ?_ _
  rw [integral_prod _ (int_sq hδ_mem), ← integral_const_mul]
  exact integral_mono (int_sq hδ_mem).integral_prod_left (int_cmul _ hB_int) fun ω₀ ↦ by
    simpa [δ, Pstep, Fintype.card_fin] using integral_pi_compressed_centered_le (μ := μ)
      (by rw [Fintype.card_fin]; exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n)))
      hQ hQ_meas (fun j ↦ hW_pt j ω₀) (fun j ↦ hm_eq j ω₀) (fun j ↦ hB_le j ω₀)

/-! ### Stochastic Initialization Variance -/
section InitVariance
variable {n B₀ d : ℕ} {Ξ Ψ : Type*} [MeasurableSpace Ξ]
/-- Joint sample space for initial mini-batch stochastic gradients and compressor seeds. -/
abbrev InitSample (n B₀ : ℕ) (Ξ Ψ : Type*) := Fin n × Fin B₀ → Ξ × Ψ
section InitDefs
variable (P : StochasticOracleProblem n d Ξ)
  (Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x₁ : EuclideanSpace ℝ (Fin d))
/-- Initial compressed mini-batch gradient tracker $z_1$ averaged over `n` workers and `B₀`. -/
def initTracker (ω₀ : InitSample n B₀ Ξ Ψ) : EuclideanSpace ℝ (Fin d) :=
  ((n * B₀ : ℕ) : ℝ)⁻¹ • ∑ p : Fin n × Fin B₀, Q (ω₀ p).2 (P.g p.1 x₁ (ω₀ p).1)
/-- Defining formula for `initTracker`. -/
theorem initTracker_def : initTracker P Q x₁ = fun ω₀ : InitSample n B₀ Ξ Ψ ↦
    ((n * B₀ : ℕ) : ℝ)⁻¹ • ∑ p : Fin n × Fin B₀, Q (ω₀ p).2 (P.g p.1 x₁ (ω₀ p).1) := by rfl
/-- Pointwise evaluation of `initTracker`. -/
@[simp, grind =]
theorem initTracker_apply (ω₀ : InitSample n B₀ Ξ Ψ) : initTracker P Q x₁ ω₀ =
    ((n * B₀ : ℕ) : ℝ)⁻¹ • ∑ p : Fin n × Fin B₀, Q (ω₀ p).2 (P.g p.1 x₁ (ω₀ p).1) := by rfl
end InitDefs

variable [MeasurableSpace Ψ]
/-- Product probability measure assigning `(P.μ j).prod ν` independently to each `(j, b)`. -/
def initMeasure (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) (B₀ : ℕ) :
    Measure (InitSample n B₀ Ξ Ψ) := Measure.pi fun p : Fin n × Fin B₀ ↦ (P.μ p.1).prod ν
/-- Defining formula for `initMeasure`. -/
theorem initMeasure_def (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) (B₀ : ℕ) :
    initMeasure P ν B₀ = Measure.pi fun p : Fin n × Fin B₀ ↦ (P.μ p.1).prod ν := by rfl
/-- `initMeasure P ν B₀` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureInitMeasure (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ)
    [IsProbabilityMeasure ν] (B₀ : ℕ) : IsProbabilityMeasure (initMeasure P ν B₀) := by
  have : ∀ p : Fin n × Fin B₀, IsProbabilityMeasure ((P.μ p.1).prod ν) := fun p ↦ by
    have := P.prob p.1; infer_instance
  rw [initMeasure_def]; exact Measure.pi.instIsProbabilityMeasure _

variable {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
/-- The initial compressed mini-batch tracker `initTracker P Q x₁` lies in $L^2$. -/
theorem memLp_initTracker (P : StochasticOracleProblem n d Ξ)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d)) :
    MemLp (initTracker P Q x₁) 2 (initMeasure P ν B₀) := by
  have : ∀ p : Fin n × Fin B₀, IsProbabilityMeasure ((P.μ p.1).prod ν) := fun p ↦ by
    have := P.prob p.1; infer_instance
  rw [initTracker_def, initMeasure_def]
  exact (memLp_finsetSum Finset.univ fun p _ ↦
    (hQ.memLp_prod_comp hQ_meas (P.memLp_g p.1 x₁)).comp_measurePreserving
      (measurePreserving_eval (fun r : Fin n × Fin B₀ ↦ (P.μ r.1).prod ν) p)).const_smul
    ((n * B₀ : ℕ) : ℝ)⁻¹
/-- Initial tracking-error variance bound for the compressed mini-batch tracker. -/
theorem integral_initError_norm_sq_le [NeZero n] [NeZero B₀] [NeZero d]
    (P : StochasticOracleProblem n d Ξ) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω₀, ‖initTracker P Q x₁ ω₀ - distGrad P.gradF x₁‖ ^ 2 ∂(initMeasure P ν B₀) ≤
      ((1 + ω) / (n : ℝ)) * P.H ^ 2 / (B₀ : ℝ) := by
  have : ∀ p : Fin n × Fin B₀, IsProbabilityMeasure (P.μ p.1) := fun p ↦ P.prob p.1
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hB : (0 : ℝ) < (B₀ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne B₀))
  simp_rw [show ∀ ω₀ : InitSample n B₀ Ξ Ψ, initTracker P Q x₁ ω₀ - distGrad P.gradF x₁ =
      ((Fintype.card (Fin n × Fin B₀) : ℕ) : ℝ)⁻¹ •
        ∑ p : Fin n × Fin B₀, (Q (ω₀ p).2 (P.g p.1 x₁ (ω₀ p).1) - P.gradF p.1 x₁) from
    fun ω₀ ↦ by
      rw [initTracker_apply, distGrad_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Finset.sum_sub_distrib, smul_sub]; congr 1; rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [← Finset.smul_sum, smul_smul]; congr 1; rw [Nat.cast_mul]; field_simp [hn.ne', hB.ne']]
  rw [initMeasure_def]
  refine (integral_pi_compressed_centered_le (μ := fun p : Fin n × Fin B₀ ↦ P.μ p.1)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]; positivity)
    hQ hQ_meas (fun p ↦ P.memLp_g p.1 x₁) (fun p ↦ P.unbiased p.1 x₁)
    (fun p ↦ P.second_moment p.1 x₁)).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  field_simp [hn.ne', hB.ne']
end InitVariance

/-! ### Stochastic One-Step Worker Increment Tracking -/
section StochasticTracking
variable {n d : ℕ} {Ω₀ Ξ Ψ : Type*} [MeasurableSpace Ξ]
/-- Joint one-step sample space for `n` workers' oracle samples and uplink compressor seeds. -/
abbrev StepSample (n : ℕ) (Ξ Ψ : Type*) := Fin n → Ξ × Ψ
section IncDefs
variable (P : StochasticOracleProblem n d Ξ) (β : ℝ) (j : Fin n)
  (xCurr xPrev : EuclideanSpace ℝ (Fin d)) (ξ : Ξ)
/-- Worker increment $v_{t+1}^{(j)}(\xi) = g_j(x_{t+1}; \xi) - (1 - \beta) g_j(x_t; \xi)$. -/
def workerIncrement : EuclideanSpace ℝ (Fin d) := P.g j xCurr ξ - (1 - β) • P.g j xPrev ξ
/-- Defining formula for `workerIncrement`. -/
theorem workerIncrement_def :
    workerIncrement P β j xCurr xPrev ξ = P.g j xCurr ξ - (1 - β) • P.g j xPrev ξ := by rfl
/-- Algebraic decomposition of the worker increment into signal and difference terms. -/
theorem workerIncrement_eq_decomp : workerIncrement P β j xCurr xPrev ξ =
    β • P.g j xCurr ξ + (1 - β) • (P.g j xCurr ξ - P.g j xPrev ξ) := by
  simp only [workerIncrement_def, smul_sub, sub_smul, one_smul]; abel
end IncDefs

/-- Second-moment bound for `workerIncrement` under bounded second moment and smoothness
(Eq. (18)). -/
theorem workerIncrement_second_moment_le (P : StochasticOracleProblem n d Ξ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (j : Fin n) (xCurr xPrev : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, ‖workerIncrement P β j xCurr xPrev ξ‖ ^ 2 ∂(P.μ j) ≤
      2 * β ^ 2 * P.H ^ 2 + 2 * P.L ^ 2 * ‖xCurr - xPrev‖ ^ 2 := by
  have : IsProbabilityMeasure (P.μ j) := P.prob j
  have hinc : MemLp (workerIncrement P β j xCurr xPrev) 2 (P.μ j) :=
    (P.memLp_g j xCurr).sub ((P.memLp_g j xPrev).const_smul (1 - β))
  have hc : Integrable (fun ξ ↦ ‖P.g j xCurr ξ‖ ^ 2) (P.μ j) := int_sq (P.memLp_g j xCurr)
  have hd : Integrable (fun ξ ↦ ‖P.g j xCurr ξ - P.g j xPrev ξ‖ ^ 2) (P.μ j) :=
    int_sq ((P.memLp_g j xCurr).sub (P.memLp_g j xPrev))
  have hmono := (integral_mono (int_sq hinc)
    (int_add (int_cmul (2 * β ^ 2) hc) (int_cmul 2 hd)) fun ξ ↦ by
      rw [workerIncrement_eq_decomp]
      have h2 : ‖β • P.g j xCurr ξ + (1 - β) • (P.g j xCurr ξ - P.g j xPrev ξ)‖ ^ 2 ≤
          2 * ‖β • P.g j xCurr ξ‖ ^ 2 + 2 * ‖(1 - β) • (P.g j xCurr ξ - P.g j xPrev ξ)‖ ^ 2 := by
        linarith [norm_add_sq_real (β • P.g j xCurr ξ) ((1 - β) • (P.g j xCurr ξ - P.g j xPrev ξ)),
          norm_sub_sq_real (β • P.g j xCurr ξ) ((1 - β) • (P.g j xCurr ξ - P.g j xPrev ξ)),
          sq_nonneg ‖β • P.g j xCurr ξ - (1 - β) • (P.g j xCurr ξ - P.g j xPrev ξ)‖]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs] at h2
      nlinarith [show (1 - β) ^ 2 ≤ 1 by nlinarith, sq_nonneg ‖P.g j xCurr ξ - P.g j xPrev ξ‖])
    |>.trans_eq (by rw [integral_add (int_cmul _ hc) (int_cmul 2 hd),
      integral_const_mul, integral_const_mul])
  linarith [mul_le_mul_of_nonneg_left (P.second_moment j xCurr) (by positivity : 0 ≤ 2 * β ^ 2),
    mul_le_mul_of_nonneg_left (P.ms_smooth j xCurr xPrev) (by norm_num : (0 : ℝ) ≤ 2)]

variable [MeasurableSpace Ψ]
/-- Product probability measure assigning `(P.μ j).prod ν` independently to each worker `j`. -/
def stepMeasure (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) :
    Measure (StepSample n Ξ Ψ) := Measure.pi fun j : Fin n ↦ (P.μ j).prod ν
/-- Defining formula for `stepMeasure`. -/
theorem stepMeasure_def (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) :
    stepMeasure P ν = Measure.pi fun j : Fin n ↦ (P.μ j).prod ν := by rfl
/-- `stepMeasure P ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureStepMeasure (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (stepMeasure P ν) := by
  have : ∀ j : Fin n, IsProbabilityMeasure ((P.μ j).prod ν) := fun j ↦ by
    have := P.prob j; infer_instance
  rw [stepMeasure_def]; exact Measure.pi.instIsProbabilityMeasure _

variable [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω β : ℝ}
/-- Product-space $L^2$-membership for the one-step stochastic tracker update. -/
theorem memLp_prod_stochastic_tracker_step (P : StochasticOracleProblem n d Ξ)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {xPrev xCurr zPrev : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hxPrev : MemLp xPrev 2 P₀) (hxCurr : MemLp xCurr 2 P₀) (hzPrev : MemLp zPrev 2 P₀) :
    MemLp (fun p : Ω₀ × StepSample n Ξ Ψ ↦ (1 - β) • zPrev p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n,
        Q (p.2 j).2 (workerIncrement P β j (xCurr p.1) (xPrev p.1) (p.2 j).1))
      2 (P₀.prod (stepMeasure P ν)) := by
  have : ∀ j : Fin n, IsProbabilityMeasure (P.μ j) := P.prob; rw [stepMeasure_def]
  exact ((hzPrev.comp_fst _).const_smul (1 - β)).add (memLp_prod_pi_compressed_avg hQ hQ_meas
    (W := fun j q ↦ workerIncrement P β j (xCurr q.1) (xPrev q.1) q.2) fun j ↦
      (memLp_prod_oracle_eval P j hxCurr).sub
        ((memLp_prod_oracle_eval P j hxPrev).const_smul (1 - β)))
/-- One-step stochastic tracking-error recursion on the product space (Eqs. (B.1)–(B.6)). -/
theorem integral_prod_stochastic_tracking_step_le [NeZero n] [NeZero d]
    (P : StochasticOracleProblem n d Ξ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {xPrev xCurr zPrev : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hxPrev : MemLp xPrev 2 P₀) (hxCurr : MemLp xCurr 2 P₀) (hzPrev : MemLp zPrev 2 P₀) :
    ∫ p : Ω₀ × StepSample n Ξ Ψ,
        ‖((1 - β) • zPrev p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n,
            Q (p.2 j).2 (workerIncrement P β j (xCurr p.1) (xPrev p.1) (p.2 j).1)) -
          distGrad P.gradF (xCurr p.1)‖ ^ 2 ∂(P₀.prod (stepMeasure P ν)) ≤
      (1 - β) * (∫ ω₀, ‖zPrev ω₀ - distGrad P.gradF (xPrev ω₀)‖ ^ 2 ∂P₀) +
        2 * ((1 + ω) / (n : ℝ)) *
          (β ^ 2 * P.H ^ 2 + P.L ^ 2 * ∫ ω₀, ‖xCurr ω₀ - xPrev ω₀‖ ^ 2 ∂P₀) := by
  have : ∀ j : Fin n, IsProbabilityMeasure (P.μ j) := P.prob
  let u ω₀ := (1 - β) • (zPrev ω₀ - distGrad P.gradF (xPrev ω₀))
  let W j (q : Ω₀ × Ξ) := workerIncrement P β j (xCurr q.1) (xPrev q.1) q.2
  let m j ω₀ := P.gradF j (xCurr ω₀) - (1 - β) • P.gradF j (xPrev ω₀)
  let B ω₀ := 2 * β ^ 2 * P.H ^ 2 + 2 * P.L ^ 2 * ‖xCurr ω₀ - xPrev ω₀‖ ^ 2
  have hgradPrev := memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_distObj hxPrev
  have hm_avg : ∀ ω₀, (n : ℝ)⁻¹ • ∑ j : Fin n, m j ω₀ =
      distGrad P.gradF (xCurr ω₀) - (1 - β) • distGrad P.gradF (xPrev ω₀) := fun ω₀ ↦ by
    simp only [m, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, distGrad_apply,
      smul_comm (n : ℝ)⁻¹ (1 - β)]
  have hdiff_sq : Integrable (fun ω₀ ↦ ‖xCurr ω₀ - xPrev ω₀‖ ^ 2) P₀ := int_sq (hxCurr.sub hxPrev)
  have hcore := integral_prod_pi_compressed_centered_le (μ := P.μ) (u := u) (W := W) (m := m)
    (B := B) hQ hQ_meas ((hzPrev.sub hgradPrev).const_smul (1 - β))
    (fun j ↦ (memLp_prod_oracle_eval P j hxCurr).sub
      ((memLp_prod_oracle_eval P j hxPrev).const_smul (1 - β)))
    (fun j ω₀ ↦ (P.memLp_g j (xCurr ω₀)).sub ((P.memLp_g j (xPrev ω₀)).const_smul (1 - β)))
    (by simp_rw [hm_avg]; exact (memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_distObj hxCurr)
      |>.sub (hgradPrev.const_smul (1 - β)))
    (fun j ω₀ ↦ by
      simp_rw [W, workerIncrement_def]
      have hp : Integrable (fun a ↦ (1 - β) • P.g j (xPrev ω₀) a) (P.μ j) :=
        ((P.memLp_g j (xPrev ω₀)).integrable one_le_two).smul (1 - β)
      rw [integral_sub ((P.memLp_g j (xCurr ω₀)).integrable one_le_two) hp,
        integral_smul, P.unbiased j (xCurr ω₀), P.unbiased j (xPrev ω₀)])
    (int_add (integrable_const _) (int_cmul _ hdiff_sq))
    (fun j ω₀ ↦ workerIncrement_second_moment_le P hβ0 hβ1 j (xCurr ω₀) (xPrev ω₀))
  have hfirst : ∫ ω₀, ‖u ω₀‖ ^ 2 ∂P₀ ≤
      (1 - β) * ∫ ω₀, ‖zPrev ω₀ - distGrad P.gradF (xPrev ω₀)‖ ^ 2 ∂P₀ := by
    rw [show (fun ω₀ ↦ ‖u ω₀‖ ^ 2) =
        fun ω₀ ↦ (1 - β) ^ 2 * ‖zPrev ω₀ - distGrad P.gradF (xPrev ω₀)‖ ^ 2 from
      funext fun ω₀ ↦ by dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs],
      integral_const_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [stepMeasure_def]
  simp_rw [show ∀ p : Ω₀ × StepSample n Ξ Ψ,
    ((1 - β) • zPrev p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n,
        Q (p.2 j).2 (workerIncrement P β j (xCurr p.1) (xPrev p.1) (p.2 j).1)) -
      distGrad P.gradF (xCurr p.1) =
    u p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n, (Q (p.2 j).2 (W j (p.1, (p.2 j).1)) - m j p.1) from
    fun p ↦ by dsimp only [u, W]; rw [Finset.sum_sub_distrib, smul_sub (n : ℝ)⁻¹, hm_avg p.1,
      smul_sub]; abel]
  rw [show ∫ ω₀, B ω₀ ∂P₀ =
      2 * (β ^ 2 * P.H ^ 2 + P.L ^ 2 * ∫ ω₀, ‖xCurr ω₀ - xPrev ω₀‖ ^ 2 ∂P₀) from by
    dsimp only [B]; rw [integral_add (integrable_const _) (int_cmul _ hdiff_sq),
      integral_const, probReal_univ, one_smul, integral_const_mul]; ring] at hcore
  linarith
end StochasticTracking

/-! ### One-Step Downlink Compressed Update -/
section DownlinkUpdate
variable {Ω₀ Ψ : Type*} {d : ℕ} [MeasurableSpace Ω₀] [MeasurableSpace Ψ]
  {P₀ : Measure Ω₀} {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
/-- Product-space $L^2$-membership for a one-step downlink compressed update. -/
theorem memLp_prod_downlink_step (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {xCurr zCurr : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hxCurr : MemLp xCurr 2 P₀) (hzCurr : MemLp zCurr 2 P₀) (η : ℝ) :
    MemLp (fun p : Ω₀ × Ψ ↦ xCurr p.1 - η • Q p.2 (zCurr p.1)) 2 (P₀.prod ν) :=
  (hxCurr.comp_fst ν).sub ((hQ.memLp_prod_comp hQ_meas hzCurr).const_smul η)

variable [IsProbabilityMeasure P₀]
/-- Expected squared iterate movement for one downlink compressed update. -/
theorem integral_prod_downlink_movement_le (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {xCurr zCurr : Ω₀ → EuclideanSpace ℝ (Fin d)} (hzCurr : MemLp zCurr 2 P₀) (η : ℝ) :
    ∫ p : Ω₀ × Ψ, ‖(xCurr p.1 - η • Q p.2 (zCurr p.1)) - xCurr p.1‖ ^ 2 ∂(P₀.prod ν) ≤
      (1 + ω) * η ^ 2 * ∫ ω₀, ‖zCurr ω₀‖ ^ 2 ∂P₀ := by
  rw [show (fun p : Ω₀ × Ψ ↦ ‖(xCurr p.1 - η • Q p.2 (zCurr p.1)) - xCurr p.1‖ ^ 2) =
      fun p ↦ η ^ 2 * ‖Q p.2 (zCurr p.1)‖ ^ 2 from funext fun p ↦ by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs],
    integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left (integral_prod_compressor_norm_sq_le hQ hQ_meas hzCurr)
    (sq_nonneg η)]
/-- One-step expected descent inequality for a downlink compressed update under smoothness
(Eqs. (20)–(21) `\label{eq:l2-downlink}`–`\label{eq:l2-moments}`, Eqs. (B.17)–(B.22)). -/
theorem integral_prod_downlink_descent_le {L η : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {xCurr zCurr : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hxCurr : MemLp xCurr 2 P₀) (hzCurr : MemLp zCurr 2 P₀) :
    ∫ p : Ω₀ × Ψ, f (xCurr p.1 - η • Q p.2 (zCurr p.1)) ∂(P₀.prod ν) ≤
      ∫ ω₀, f (xCurr ω₀) ∂P₀ - (η / 2) * ∫ ω₀, ‖gradF (xCurr ω₀)‖ ^ 2 ∂P₀ -
        (η / 2) * (1 - L * (1 + ω) * η) * ∫ ω₀, ‖zCurr ω₀‖ ^ 2 ∂P₀ +
        (η / 2) * ∫ ω₀, ‖zCurr ω₀ - gradF (xCurr ω₀)‖ ^ 2 ∂P₀ := by
  have hgrad := memLp_grad_of_hasLipschitzGrad hsmooth hxCurr
  have hf_prod : Integrable (fun p : Ω₀ × Ψ ↦ f (xCurr p.1)) (P₀.prod ν) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr (integrable_of_hasLipschitzGrad hsmooth hxCurr)).comp_fst ν)
  have hQ_lp := hQ.memLp_prod_comp hQ_meas hzCurr
  have hin := integrable_inner_two (hgrad.comp_fst ν) hQ_lp
  have hQ_sq : Integrable (fun p : Ω₀ × Ψ ↦ ‖Q p.2 (zCurr p.1)‖ ^ 2) (P₀.prod ν) := int_sq hQ_lp
  have hstep1 : ∫ p : Ω₀ × Ψ, f (xCurr p.1 - η • Q p.2 (zCurr p.1)) ∂(P₀.prod ν) ≤
      (∫ p : Ω₀ × Ψ, f (xCurr p.1) ∂(P₀.prod ν)) -
        η * (∫ p : Ω₀ × Ψ, ⟪gradF (xCurr p.1), Q p.2 (zCurr p.1)⟫ ∂(P₀.prod ν)) +
        (L / 2 * η ^ 2) * (∫ p : Ω₀ × Ψ, ‖Q p.2 (zCurr p.1)‖ ^ 2 ∂(P₀.prod ν)) := by
    refine (integral_mono
      (integrable_of_hasLipschitzGrad hsmooth (memLp_prod_downlink_step hQ hQ_meas hxCurr hzCurr η))
      (int_add (int_sub hf_prod (int_cmul η hin)) (int_cmul (L / 2 * η ^ 2) hQ_sq)) fun p ↦ by
        have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (xCurr p.1)
          (xCurr p.1 - η • Q p.2 (zCurr p.1))
        rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs] at hdesc; linarith).trans_eq (by
      rw [integral_add (int_sub hf_prod (int_cmul η hin)) (int_cmul _ hQ_sq),
        integral_sub hf_prod (int_cmul η hin), integral_const_mul, integral_const_mul])
  have hin_id : -(η * ∫ ω₀, ⟪gradF (xCurr ω₀), zCurr ω₀⟫ ∂P₀) =
      -(η / 2) * ∫ ω₀, ‖gradF (xCurr ω₀)‖ ^ 2 ∂P₀ - (η / 2) * ∫ ω₀, ‖zCurr ω₀‖ ^ 2 ∂P₀ +
        (η / 2) * ∫ ω₀, ‖zCurr ω₀ - gradF (xCurr ω₀)‖ ^ 2 ∂P₀ := by
    have hzg : Integrable (fun ω₀ ↦ ‖zCurr ω₀ - gradF (xCurr ω₀)‖ ^ 2) P₀ :=
      int_sq (hzCurr.sub hgrad)
    rw [show (fun ω₀ ↦ ⟪gradF (xCurr ω₀), zCurr ω₀⟫) = fun ω₀ ↦ (1 / 2 : ℝ) *
        ((‖gradF (xCurr ω₀)‖ ^ 2 + ‖zCurr ω₀‖ ^ 2) - ‖zCurr ω₀ - gradF (xCurr ω₀)‖ ^ 2) from
      funext fun ω₀ ↦ by linarith [two_mul_inner_eq (gradF (xCurr ω₀)) (zCurr ω₀)],
      integral_const_mul, integral_sub (int_add (int_sq hgrad) (int_sq hzCurr)) hzg,
      integral_add (int_sq hgrad) (int_sq hzCurr)]; ring
  rw [show ∫ p : Ω₀ × Ψ, f (xCurr p.1) ∂(P₀.prod ν) = ∫ ω₀, f (xCurr ω₀) ∂P₀ from by
      rw [integral_prod _ hf_prod]; simp_rw [integral_const, probReal_univ, one_smul],
    show ∫ p : Ω₀ × Ψ, ⟪gradF (xCurr p.1), Q p.2 (zCurr p.1)⟫ ∂(P₀.prod ν) =
        ∫ ω₀, ⟪gradF (xCurr ω₀), zCurr ω₀⟫ ∂P₀ from by
      rw [integral_prod _ hin]; exact integral_congr_ae (ae_of_all _ fun ω₀ ↦ by
        simpa [hQ.integral_eq] using
          (innerSL ℝ (gradF (xCurr ω₀))).integral_comp_comm (hQ.integrable (zCurr ω₀)))] at hstep1
  linarith [mul_le_mul_of_nonneg_left (integral_prod_compressor_norm_sq_le hQ hQ_meas hzCurr)
    (mul_nonneg (div_nonneg hsmooth.nonneg (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg η))]
end DownlinkUpdate

/-! ### Finite-Sum One-Step Paired Component-Difference Tracking -/
section FiniteSumTracking
variable {n m d : ℕ} {Ω₀ Ψ : Type*}
/-- Joint one-step finite-sum sample space for `n` workers' component indices and seeds. -/
abbrev FsStepSample (n m : ℕ) (Ψ : Type*) := Fin n → Fin m × Ψ
section FsDefs
variable (P : FiniteSumProblem n m d) (j : Fin n) (i : Fin m)
  (xCurr xPrev : EuclideanSpace ℝ (Fin d))
/-- Paired component gradient difference $\nabla f_{j, i}(x) - \nabla f_{j, i}(y)$. -/
def fsPairDiff : EuclideanSpace ℝ (Fin d) := P.gradComp j i xCurr - P.gradComp j i xPrev
/-- Defining formula for `fsPairDiff`. -/
theorem fsPairDiff_def :
    fsPairDiff P j i xCurr xPrev = P.gradComp j i xCurr - P.gradComp j i xPrev := by rfl
end FsDefs
variable [MeasurableSpace Ψ]
/-- Product probability measure assigning `(uniformFinMeasure m).prod ν` per worker `j`. -/
def fsStepMeasure (n m : ℕ) (ν : Measure Ψ) : Measure (FsStepSample n m Ψ) :=
  Measure.pi fun _ : Fin n ↦ (uniformFinMeasure m).prod ν
/-- Defining formula for `fsStepMeasure`. -/
theorem fsStepMeasure_def (n m : ℕ) (ν : Measure Ψ) :
    fsStepMeasure n m ν = Measure.pi fun _ : Fin n ↦ (uniformFinMeasure m).prod ν := by rfl
/-- `fsStepMeasure n m ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureFsStepMeasure (n m : ℕ) [NeZero m] (ν : Measure Ψ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (fsStepMeasure n m ν) := by
  rw [fsStepMeasure_def]; exact Measure.pi.instIsProbabilityMeasure _
variable [MeasurableSpace Ω₀]
private lemma memLp_prod_fsPairDiff [NeZero m] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    (P : FiniteSumProblem n m d) (j : Fin n) {xPrev xCurr : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hxPrev : MemLp xPrev 2 P₀) (hxCurr : MemLp xCurr 2 P₀) :
    MemLp (fun q : Ω₀ × Fin m ↦ fsPairDiff P j q.2 (xCurr q.1) (xPrev q.1))
      2 (P₀.prod (uniformFinMeasure m)) := by
  rw [show (fun q : Ω₀ × Fin m ↦ fsPairDiff P j q.2 (xCurr q.1) (xPrev q.1)) =
      fun q ↦ ∑ i : Fin m, (Set.univ ×ˢ ({i} : Set (Fin m))).indicator
        (fun r : Ω₀ × Fin m ↦ fsPairDiff P j i (xCurr r.1) (xPrev r.1)) q from
    funext fun ⟨_, k⟩ ↦ by
      rw [Finset.sum_eq_single k (fun i _ hik ↦ Set.indicator_of_notMem (by simp [hik.symm]) _)
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (((memLp_grad_of_hasLipschitzGrad (P.smooth_comp j i) hxCurr).sub
      (memLp_grad_of_hasLipschitzGrad (P.smooth_comp j i) hxPrev)).comp_fst
      (uniformFinMeasure m)).indicator
      (MeasurableSet.univ.prod (measurableSet_singleton i)).nullMeasurableSet

variable {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
/-- Product-space $L^2$-membership for the one-step finite-sum tracker update. -/
theorem memLp_prod_fs_tracker_step [NeZero m] (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {xPrev xCurr zPrev : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hxPrev : MemLp xPrev 2 P₀) (hxCurr : MemLp xCurr 2 P₀) (hzPrev : MemLp zPrev 2 P₀) :
    MemLp (fun p : Ω₀ × FsStepSample n m Ψ ↦ zPrev p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n,
        Q (p.2 j).2 (fsPairDiff P j (p.2 j).1 (xCurr p.1) (xPrev p.1)))
      2 (P₀.prod (fsStepMeasure n m ν)) := by
  rw [fsStepMeasure_def]
  exact (hzPrev.comp_fst _).add (memLp_prod_pi_compressed_avg hQ hQ_meas
    (W := fun j q ↦ fsPairDiff P j q.2 (xCurr q.1) (xPrev q.1))
    fun j ↦ memLp_prod_fsPairDiff P j hxPrev hxCurr)
/-- One-step finite-sum tracking-error recursion on the product space (Eq. (32)
`\label{eq:fs-recursion}`, Lemma C.1 `\label{lemma:fs-tracking}`, Eq. (C.3)
`\label{eq:fs-local-error}`, Eqs. (C.4)–(C.6)). -/
theorem integral_prod_fs_tracking_step_le [NeZero n] [NeZero m] [NeZero d]
    (P : FiniteSumProblem n m d) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    {xPrev xCurr zPrev : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hxPrev : MemLp xPrev 2 P₀) (hxCurr : MemLp xCurr 2 P₀) (hzPrev : MemLp zPrev 2 P₀) :
    ∫ p : Ω₀ × FsStepSample n m Ψ,
        ‖(zPrev p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n,
            Q (p.2 j).2 (fsPairDiff P j (p.2 j).1 (xCurr p.1) (xPrev p.1))) -
          fsGlobalGrad P.gradComp (xCurr p.1)‖ ^ 2 ∂(P₀.prod (fsStepMeasure n m ν)) ≤
      ∫ ω₀, ‖zPrev ω₀ - fsGlobalGrad P.gradComp (xPrev ω₀)‖ ^ 2 ∂P₀ +
        ((1 + ω) * P.L ^ 2 / (n : ℝ)) * ∫ ω₀, ‖xCurr ω₀ - xPrev ω₀‖ ^ 2 ∂P₀ := by
  let u ω₀ := zPrev ω₀ - fsGlobalGrad P.gradComp (xPrev ω₀)
  let W j (q : Ω₀ × Fin m) := fsPairDiff P j q.2 (xCurr q.1) (xPrev q.1)
  let mDiff j ω₀ := fsWorkerGrad P.gradComp j (xCurr ω₀) - fsWorkerGrad P.gradComp j (xPrev ω₀)
  let B ω₀ := P.L ^ 2 * ‖xCurr ω₀ - xPrev ω₀‖ ^ 2
  have hgradPrev := memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_global hxPrev
  have hm_avg : ∀ ω₀, (n : ℝ)⁻¹ • ∑ j : Fin n, mDiff j ω₀ =
      fsGlobalGrad P.gradComp (xCurr ω₀) - fsGlobalGrad P.gradComp (xPrev ω₀) := fun ω₀ ↦ by
    simp only [mDiff, Finset.sum_sub_distrib, smul_sub, fsGlobalGrad_apply]
  have hcore := integral_prod_pi_compressed_centered_le (μ := fun _ : Fin n ↦ uniformFinMeasure m)
    (u := u) (W := W) (m := mDiff) (B := B) hQ hQ_meas (hzPrev.sub hgradPrev)
    (fun j ↦ memLp_prod_fsPairDiff P j hxPrev hxCurr) (fun _ _ ↦ MemLp.of_discrete)
    (by simp_rw [hm_avg]; exact (memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_global hxCurr)
      |>.sub hgradPrev)
    (fun j ω₀ ↦ by
      rw [integral_uniformFinMeasure]
      simp only [W, mDiff, fsPairDiff_def, fsWorkerGrad_apply, Finset.sum_sub_distrib, smul_sub])
    (int_cmul (P.L ^ 2) (int_sq (hxCurr.sub hxPrev)))
    (fun j ω₀ ↦ (integral_mono Integrable.of_finite (integrable_const _) fun i ↦ by
      simpa [W, B, fsPairDiff_def, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        ((P.smooth_comp j i).lipschitz (xCurr ω₀) (xPrev ω₀)) 2).trans
      (by rw [integral_const, probReal_univ, one_smul]))
  rw [fsStepMeasure_def]
  simp_rw [show ∀ p : Ω₀ × FsStepSample n m Ψ,
    (zPrev p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n,
        Q (p.2 j).2 (fsPairDiff P j (p.2 j).1 (xCurr p.1) (xPrev p.1))) -
      fsGlobalGrad P.gradComp (xCurr p.1) =
    u p.1 + (n : ℝ)⁻¹ • ∑ j : Fin n, (Q (p.2 j).2 (W j (p.1, (p.2 j).1)) - mDiff j p.1) from
    fun p ↦ by dsimp only [u, W]; rw [Finset.sum_sub_distrib, smul_sub, hm_avg p.1]; abel]
  rw [show ∫ ω₀, B ω₀ ∂P₀ = P.L ^ 2 * ∫ ω₀, ‖xCurr ω₀ - xPrev ω₀‖ ^ 2 ∂P₀ from
    by dsimp only [B]; rw [integral_const_mul]] at hcore
  linarith [show ((1 + ω) / (n : ℝ)) * (P.L ^ 2 * ∫ ω₀, ‖xCurr ω₀ - xPrev ω₀‖ ^ 2 ∂P₀) =
    ((1 + ω) * P.L ^ 2 / (n : ℝ)) * ∫ ω₀, ‖xCurr ω₀ - xPrev ω₀‖ ^ 2 ∂P₀ by ring]
end FiniteSumTracking

/-! ### Average Tracking Telescoping Algebraic Lemma -/
/-- Average tracking-error telescoping inequality from a contractive linear recursion (Eq.
(B.8)). -/
theorem avg_tracking_error_le_of_recursion {K : ℕ} (hK : 1 ≤ K) {β C₀ C₁ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hC₀ : 0 ≤ C₀) {E M : ℕ → ℝ} (hEK : 0 ≤ E (K - 1))
    (hrec : ∀ t < K - 1, E (t + 1) ≤ (1 - β) * E t + C₀ + C₁ * M t) :
    (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, E t ≤
      E 0 / (β * (K : ℝ)) + C₀ / β +
        (C₁ / (β * (K : ℝ))) * ∑ t ∈ Finset.range (K - 1), M t := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hsum_prev : β * ∑ t ∈ Finset.range (K - 1), E t ≤
      (E 0 - E (K - 1)) + ((K - 1 : ℕ) : ℝ) * C₀ + C₁ * ∑ t ∈ Finset.range (K - 1), M t := by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum (g := fun t ↦ (E t - E (t + 1)) + C₀ + C₁ * M t)
      fun t ht ↦ by linarith [hrec t (Finset.mem_range.mp ht)]).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, show ∑ t ∈ Finset.range (K - 1),
        (E t - E (t + 1)) = E 0 - E (K - 1) by linarith [Finset.sum_range_sub' E (K - 1)],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_all : β * ∑ t ∈ Finset.range K, E t ≤
      E 0 + (K : ℝ) * C₀ + C₁ * ∑ t ∈ Finset.range (K - 1), M t := by
    rw [show ∑ t ∈ Finset.range K, E t = (∑ t ∈ Finset.range (K - 1), E t) + E (K - 1) by
      conv_lhs => rw [(Nat.sub_add_cancel hK).symm, Finset.sum_range_succ], mul_add]
    linarith [mul_nonneg (sub_nonneg.2 hβ1) hEK,
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le K 1)) hC₀]
  have hdiv := div_le_div_of_nonneg_right hsum_all (mul_pos hβ0 hKpos).le
  have hne : β ≠ 0 := hβ0.ne'; have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  rw [show (β * ∑ t ∈ Finset.range K, E t) / (β * (K : ℝ)) =
        (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, E t by field_simp,
      show (E 0 + (K : ℝ) * C₀ + C₁ * ∑ t ∈ Finset.range (K - 1), M t) / (β * (K : ℝ)) =
        E 0 / (β * (K : ℝ)) + C₀ / β +
          (C₁ / (β * (K : ℝ))) * ∑ t ∈ Finset.range (K - 1), M t by field_simp] at hdiv
  exact hdiv

end Papers.arxiv_2609_18656

end
