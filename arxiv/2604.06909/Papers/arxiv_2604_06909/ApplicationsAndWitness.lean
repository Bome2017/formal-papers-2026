module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point
Problems", arXiv:2604.06909 (v1), https://arxiv.org/abs/2604.06909. Original paper copyright (c)
2026 Hideaki Iiduka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2604_06909.ConvergenceAndRates

/-!
# Section 3.3 Applications to Example 2.1 and Non-Vacuity Witness

Formalizes Section 3.3 (lines 949–997) of Hideaki Iiduka, *Mini-Batch Stochastic
Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point Problems* (`arXiv:2604.06909v1`),
applying `Theorem 3.1`, `Theorem 3.2`, and Eq. (27) to:

1. **Example 2.1(i) — Convex feasibility problem** (lines 952–965), localized to the invariant
   closed ball `Metric.closedBall xStar r` (no global bounded-variance assumption needed),
2. **Example 2.1(ii) — Zero point problem** (lines 967–980), localized to the invariant closed
   ball `Metric.closedBall xStar r` (including the repaired `β^2` denominator factor and comparison
   with line 979),
3. **Example 2.1(iii) — Convex minimization problem** (lines 982–996), including the repaired `η^2`
   denominator factor and comparison with line 994,

together with a concrete infinite-product probability space instantiation verifying joint
non-vacuity of `IsMiniBatchKMFiltration`, `SatisfiesAssumption1`, and almost-sure convergence
(`Theorem 3.1`) on a non-degenerate stochastic projection system.

## Main declarations

- **Section 3.3, Example 2.1(i) (convex feasibility)**:
  `Papers.arxiv_2604_06909.miniBatchKMProcess_projFamily_succ`,
  `Papers.arxiv_2604_06909.hasBoundedVariance_projFamily_of_subset_closedBall`,
  `Papers.arxiv_2604_06909.ae_tendsto_convexFeasibility_miniBatchKM`,
  `Papers.arxiv_2604_06909.inf_integral_norm_convexFeasibility_residual_le`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_convexFeasibility_residual`.
- **Section 3.3, Example 2.1(ii) (zero point problem)**:
  `Papers.arxiv_2604_06909.miniBatchKMProcess_cocoerciveStepFamily_succ`,
  `Papers.arxiv_2604_06909.ae_tendsto_zeroPoint_miniBatchKM`,
  `Papers.arxiv_2604_06909.inf_integral_norm_zeroPoint_residual_le`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_zeroPoint_residual`,
  `Papers.arxiv_2604_06909.zeroPoint_paper_rhs_lt_repaired_rhs`.
- **Section 3.3, Example 2.1(iii) (convex minimization)**:
  `Papers.arxiv_2604_06909.miniBatchKMProcess_gradStepFamily_succ`,
  `Papers.arxiv_2604_06909.ae_tendsto_convexMinimization_miniBatchKM`,
  `Papers.arxiv_2604_06909.inf_integral_norm_convexMinimization_residual_le`,
  `Papers.arxiv_2604_06909.isBigO_inf_integral_norm_convexMinimization_residual`,
  `Papers.arxiv_2604_06909.convexMinimization_paper_rhs_lt_repaired_rhs`.
- **Concrete infinite-product non-vacuity witness**:
  `Papers.arxiv_2604_06909.witness_satisfiesAssumption1`,
  `Papers.arxiv_2604_06909.witness_isMiniBatchKMFiltration`,
  `Papers.arxiv_2604_06909.witness_ae_tendsto_fixedPoint`.

## Formalization Notes

See `README.md#formalization-notes` for the missing `β` and `η` factors in the square-root
denominators at lines 979 and 994 of `arXiv:2604.06909v1` (`α (1 - α) β^2 K` vs `α (1 - α) β K`
and `α (1 - α) η^2 K` vs `α (1 - α) η K`), the line-210 variance factor `β` vs `β^{-1}`, and the
invariant-ball (`Metric.closedBall xStar r`) localization for Example 2.1(i)–(ii).
-/

public section

namespace Papers.arxiv_2604_06909

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped BigOperators InnerProductSpace ENNReal Topology

private lemma exists_closedBall_of_finite_range {Ω H : Type*} [NormedAddCommGroup H]
    (x₀ : Ω → H) (hfin : (Set.range x₀).Finite) (xStar : H) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ ω, x₀ ω ∈ Metric.closedBall xStar r := by
  obtain ⟨R, hR⟩ := (hfin.image (fun y ↦ ‖y - xStar‖)).bddAbove
  refine ⟨max 0 R, le_max_left _ _, fun ω ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (hR ⟨x₀ ω, ⟨ω, rfl⟩, rfl⟩).trans (le_max_right _ _)

private lemma hasBoundedVarianceOn_closedBall_of_nonexpansive
    {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {xStar : H} (hxStar : ∀ i, T i xStar = xStar) {r : ℝ} (hr : 0 ≤ r) :
    HasBoundedVarianceOn (Metric.closedBall xStar r) p T (2 * r) := by
  refine ⟨by positivity, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hT_lip := lipschitzWith_one_expectedMap hp hT
  have hexp_fix : expectedMap p T xStar = xStar := by
    simp only [expectedMap_apply, hxStar, ← Finset.sum_smul, hp.2, one_smul]
  have hexp_le : ‖expectedMap p T x - xStar‖ ≤ r := by
    have hlip := (lipschitzWith_iff_dist_le_mul.mp hT_lip) x xStar
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hexp_fix] at hlip
    exact hlip.trans hx
  calc
    varianceMap p T x
        = ∑ i, p i * ‖T i x - expectedMap p T x‖ ^ 2 := rfl
    _ ≤ ∑ i, p i * (2 * r) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hti : ‖T i x - xStar‖ ≤ r := by
          have hlip := (lipschitzWith_iff_dist_le_mul.mp (hT i)) x xStar
          simp only [NNReal.coe_one, one_mul, dist_eq_norm, hxStar i] at hlip
          exact hlip.trans hx
        have hdiff : ‖T i x - expectedMap p T x‖ ≤ 2 * r := by
          have htri := norm_sub_le_norm_sub_add_norm_sub (T i x) xStar (expectedMap p T x)
          rw [norm_sub_rev xStar (expectedMap p T x)] at htri
          linarith
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (hp.1 i)
    _ = (∑ i, p i) * (2 * r) ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = (2 * r) ^ 2 := by rw [hp.2, one_mul]

private lemma ae_tendsto_set_of_fixedPoints_eq
    {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {T : Fin n → H → H} {σ : ℝ}
    (hT : SatisfiesAssumption1 (uniformProbWeights n) T σ)
    {S : Set H} (hfix : Function.fixedPoints (expectedMap (uniformProbWeights n) T) = S)
    (hneS : S.Nonempty)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ x₀) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ S,
      Tendsto (fun k ↦ miniBatchKMProcess T (constStepSize α) b ξ x₀ k ω) atTop (𝓝 xStar) := by
  have hne_fix :
      (Function.fixedPoints (expectedMap (uniformProbWeights n) T)).Nonempty := by
    rwa [hfix]
  have hconv_ae := ae_tendsto_fixedPoints_miniBatchKMProcess
    (isProbWeights_uniformProbWeights hn) hT hne_fix
    (fun _ ↦ Set.Ioo_subset_Ioc_self hα) hb hfilt
    (not_summable_constStepSize_mul_one_sub hα) hsum
  filter_upwards [hconv_ae] with ω ⟨xStar, hxStar, hlim⟩
  exact ⟨xStar, hfix ▸ hxStar, hlim⟩

private lemma ae_tendsto_set_of_commonFixedPoints_closedBall
    {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {T : Fin n → H → H} (hT : IsNonexpansiveFamily T)
    {S : Set H} (hfix : Function.fixedPoints (expectedMap (uniformProbWeights n) T) = S)
    {xStar₀ : H} (hxStar₀ : xStar₀ ∈ S) (hcommon : ∀ i, T i xStar₀ = xStar₀)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ x₀) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ S,
      Tendsto (fun k ↦ miniBatchKMProcess T (constStepSize α) b ξ x₀ k ω) atTop (𝓝 xStar) := by
  obtain ⟨r, hr0, hx₀⟩ := exists_closedBall_of_finite_range x₀ hfilt.2.1 xStar₀
  have hp := isProbWeights_uniformProbWeights hn
  have hS := hasBoundedVarianceOn_closedBall_of_nonexpansive hp hT hcommon hr0
  have hinv : ∀ k ω, miniBatchKMProcess T (constStepSize α) b ξ x₀ k ω ∈
      Metric.closedBall xStar₀ r := fun k ω ↦
    miniBatchKMProcess_mem_closedBall hT hcommon
      (fun _ ↦ Set.Ioo_subset_Icc_self hα) hb ξ hx₀ k ω
  have hne_fix :
      (Function.fixedPoints (expectedMap (uniformProbWeights n) T)).Nonempty :=
    ⟨xStar₀, hfix ▸ hxStar₀⟩
  have hconv_ae := ae_tendsto_fixedPoints_miniBatchKMProcess_on
    hp hT hS hne_fix (fun _ ↦ Set.Ioo_subset_Ioc_self hα) hb hfilt hinv
    (not_summable_constStepSize_mul_one_sub hα) hsum
  filter_upwards [hconv_ae] with ω ⟨xStar, hxStar, hlim⟩
  exact ⟨xStar, hfix ▸ hxStar, hlim⟩

/-! ### 1. Section 3.3, Example 2.1(i): Convex Feasibility Problem -/

section ConvexFeasibilityApplications

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma sub_expectedMap_projFamily_eq {n : ℕ} (hn : 0 < n) (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) (x : H) :
    (1 / (n : ℝ)) • ∑ i : Fin n, (x - projFamily C hne hcomp hconv i x) =
      x - expectedMap (uniformProbWeights n) (projFamily C hne hcomp hconv) x := by
  have hu : ∀ i, uniformProbWeights n i = 1 / (n : ℝ) := fun _ ↦ rfl
  simp only [expectedMap_apply, hu, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h1 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hn_ne]
  rw [h1, one_smul]

omit [CompleteSpace H] in
/-- Exact mini-batch projection update rule for Example 2.1(i) (Section 3.3, line 954):
`x_{k+1} = (1 - α) • x_k + (α / b_k) • ∑_{j=1}^{b_k} P_{ξ_{k,j}}(x_k)`. -/
theorem miniBatchKMProcess_projFamily_succ {n : ℕ} (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) (α : ℝ) (b : ℕ → ℕ)
    (ξ : (k : ℕ) → Fin (b k) → Ω → Fin n) (x₀ : Ω → H) (k : ℕ) (ω : Ω) :
    miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ x₀ (k + 1) ω =
      (1 - α) • miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ x₀ k ω +
        (α / (b k : ℝ)) • ∑ j : Fin (b k),
          projFamily C hne hcomp hconv (ξ k j ω)
            (miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ x₀ k ω) := by
  rw [miniBatchKMProcess_succ, krasnoselskiiAvg_apply, constStepSize_apply, miniBatchMap_apply,
    smul_smul]
  ring_nf

omit [CompleteSpace H] in
/-- Global bounded-variance certificate for Example 2.1(i) when every constraint set `C_i` lies in
`Metric.closedBall 0 R` (`0 ≤ R`). -/
theorem hasBoundedVariance_projFamily_of_subset_closedBall {n : ℕ} (hn : 0 < n) (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) {R : ℝ} (hR : 0 ≤ R)
    (hsub : ∀ i, C i ⊆ Metric.closedBall (0 : H) R) :
    SatisfiesAssumption1 (uniformProbWeights n) (projFamily C hne hcomp hconv) R := by
  refine ⟨isNonexpansiveFamily_projFamily C hne hcomp hconv, hR, fun x ↦ ?_⟩
  have hp := isProbWeights_uniformProbWeights hn
  have hnorm : ∀ i, ‖projFamily C hne hcomp hconv i x‖ ≤ R := fun i ↦ by
    have hmem : projFamily C hne hcomp hconv i x ∈ Metric.closedBall (0 : H) R :=
      hsub i (GameTheory.hilbertProjection_mem (C i) (hne i) (hcomp i) (hconv i) x)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  calc
    varianceMap (uniformProbWeights n) (projFamily C hne hcomp hconv) x
        ≤ ∑ i, uniformProbWeights n i * ‖projFamily C hne hcomp hconv i x‖ ^ 2 :=
      varianceMap_le_sum_norm_sq hp _ x
    _ ≤ ∑ i, uniformProbWeights n i * R ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2) (hp.1 i)
    _ = (∑ i, uniformProbWeights n i) * R ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = R ^ 2 := by rw [hp.2, one_mul]

omit [CompleteSpace H] in
/-- **Section 3.3, Example 2.1(i) (almost-sure convergence, lines 952–956)**: for constant step
size `α ∈ (0, 1)` and increasing batch size `b` with `∑ 1 / √b_k < ∞`, `(x_k)` converges almost
surely to a point in `C = ⋂_{i=1}^n C_i` without any global bounded-variance assumption. -/
theorem ae_tendsto_convexFeasibility_miniBatchKM
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) (hinter : (⋂ i, C i).Nonempty)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ x₀) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ ⋂ i, C i,
      Tendsto
        (fun k ↦ miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ x₀ k ω)
        atTop (𝓝 xStar) := by
  obtain ⟨xStar₀, hxStar₀⟩ := hinter
  have hcommon : ∀ i, projFamily C hne hcomp hconv i xStar₀ = xStar₀ := fun i ↦
    GameTheory.hilbertProjection_eq_self (hne i) (hcomp i) (hconv i) (Set.mem_iInter.mp hxStar₀ i)
  exact ae_tendsto_set_of_commonFixedPoints_closedBall hn
    (isNonexpansiveFamily_projFamily C hne hcomp hconv)
    (fixedPoints_expectedMap_projFamily hn C hne hcomp hconv ⟨xStar₀, hxStar₀⟩)
    hxStar₀ hcommon hα hb hsum hfilt

/-- **Section 3.3, Example 2.1(i) (explicit `O(1 / √K)` rate, lines 958–965)**:
for `x₀ ∈ Metric.closedBall xStar r`,
`min_{k < K} 𝔼[‖(1 / n) ∑_{i=1}^n (x_k - P_i(x_k))‖] ≤`
`√((‖x_0 - x⋆‖^2 + (r + ‖x⋆‖)^2 α B) / (α (1 - α) K))`. -/
theorem inf_integral_norm_convexFeasibility_residual_le
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) {xStar : H} (hxStar : xStar ∈ ⋂ i, C i)
    {r B : ℝ}
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hB : ∀ m, ∑ k ∈ Finset.range m, 1 / Real.sqrt (b k : ℝ) ≤ B)
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : H}
    (hx₀ : x₀ ∈ Metric.closedBall xStar r)
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ (fun _ ↦ x₀))
    {K : ℕ} (hK : 0 < K) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
          (miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ
            (fun _ ↦ x₀) k ω -
            projFamily C hne hcomp hconv i
              (miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ
                (fun _ ↦ x₀) k ω))‖ ∂P) ≤
      Real.sqrt ((‖x₀ - xStar‖ ^ 2 + (r + ‖xStar‖) ^ 2 * α * B) /
        (α * (1 - α) * (K : ℝ))) := by
  have hp := isProbWeights_uniformProbWeights hn
  have hT := isNonexpansiveFamily_projFamily C hne hcomp hconv
  have hr0 : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp hx₀)
  have hcommon : ∀ i, projFamily C hne hcomp hconv i xStar = xStar := fun i ↦
    GameTheory.hilbertProjection_eq_self (hne i) (hcomp i) (hconv i) (Set.mem_iInter.mp hxStar i)
  have hinv : ∀ k ω, miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ
      (fun _ ↦ x₀) k ω ∈ Metric.closedBall xStar r := fun k ω ↦
    miniBatchKMProcess_mem_closedBall hT hcommon
      (fun _ ↦ Set.Ioo_subset_Icc_self hα) hb ξ (fun _ ↦ hx₀) k ω
  have hS : HasBoundedVarianceOn (Metric.closedBall xStar r) (uniformProbWeights n)
      (projFamily C hne hcomp hconv) (r + ‖xStar‖) :=
    ⟨add_nonneg hr0 (norm_nonneg _), fun x hx ↦
      varianceMap_projFamily_le hn C hne hcomp hconv hxStar hx⟩
  have hfix := fixedPoints_expectedMap_projFamily hn C hne hcomp hconv ⟨xStar, hxStar⟩
  have hxStar_fix : xStar ∈ Function.fixedPoints
      (expectedMap (uniformProbWeights n) (projFamily C hne hcomp hconv)) := hfix ▸ hxStar
  have hrate := inf_integral_norm_sub_expectedMap_constStepSize_le_on
    hp hT hS hα hb hB hfilt hinv hxStar_fix hK
  simpa only [sub_expectedMap_projFamily_eq hn C hne hcomp hconv] using hrate

/-- Asymptotic `O(1 / √K)` rate for Example 2.1(i) (Section 3.3, line 959). -/
theorem isBigO_inf_integral_norm_convexFeasibility_residual
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) (C : Fin n → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) {xStar : H} (hxStar : xStar ∈ ⋂ i, C i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ (fun _ ↦ x₀)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
            (miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ
              (fun _ ↦ x₀) k ω -
              projFamily C hne hcomp hconv i
                (miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ
                  (fun _ ↦ x₀) k ω))‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt (K : ℝ)) := by
  have hp := isProbWeights_uniformProbWeights hn
  have hT := isNonexpansiveFamily_projFamily C hne hcomp hconv
  set r : ℝ := ‖x₀ - xStar‖
  have hx₀ : x₀ ∈ Metric.closedBall xStar r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hcommon : ∀ i, projFamily C hne hcomp hconv i xStar = xStar := fun i ↦
    GameTheory.hilbertProjection_eq_self (hne i) (hcomp i) (hconv i) (Set.mem_iInter.mp hxStar i)
  have hinv : ∀ k ω, miniBatchKMProcess (projFamily C hne hcomp hconv) (constStepSize α) b ξ
      (fun _ ↦ x₀) k ω ∈ Metric.closedBall xStar r := fun k ω ↦
    miniBatchKMProcess_mem_closedBall hT hcommon
      (fun _ ↦ Set.Ioo_subset_Icc_self hα) hb ξ (fun _ ↦ hx₀) k ω
  have hS : HasBoundedVarianceOn (Metric.closedBall xStar r) (uniformProbWeights n)
      (projFamily C hne hcomp hconv) (r + ‖xStar‖) :=
    ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), fun x hx ↦
      varianceMap_projFamily_le hn C hne hcomp hconv hxStar hx⟩
  have hfix := fixedPoints_expectedMap_projFamily hn C hne hcomp hconv ⟨xStar, hxStar⟩
  have hxStar_fix : xStar ∈ Function.fixedPoints
      (expectedMap (uniformProbWeights n) (projFamily C hne hcomp hconv)) := hfix ▸ hxStar
  simpa only [sub_expectedMap_projFamily_eq hn C hne hcomp hconv] using
    isBigO_inf_integral_norm_sub_expectedMap_constStepSize_on
      hp hT hS hα hb hfilt hinv hsum hxStar_fix

end ConvexFeasibilityApplications

/-! ### 2. Section 3.3, Example 2.1(ii): Zero Point Problem -/

section ZeroPointApplications

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_sub_expectedMap_cocoerciveStepFamily {n : ℕ} (hn : 0 < n)
    {β : ℝ} (hβ0 : 0 ≤ β) (A : Fin n → H → H) (x : H) :
    ‖x - expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A) x‖ =
      β * ‖(1 / (n : ℝ)) • ∑ i : Fin n, A i x‖ := by
  have hu : ∀ i, uniformProbWeights n i = 1 / (n : ℝ) := fun _ ↦ rfl
  have hc : ∀ i y, cocoerciveStepFamily β A i y = y - β • A i y := fun _ _ ↦ rfl
  have hvec : x - expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A) x =
      β • ((1 / (n : ℝ)) • ∑ i : Fin n, A i x) := by
    simp only [expectedMap_apply, hu, hc, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, smul_sub, smul_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_ne]
    rw [h1, one_smul, mul_comm (1 / (n : ℝ)) β]
    abel
  rw [hvec, norm_smul, Real.norm_of_nonneg hβ0]

omit [CompleteSpace H] in
/-- Exact mini-batch forward-step update rule for Example 2.1(ii) (Section 3.3, line 969):
`x_{k+1} = x_k - ((α * β) / b_k) • ∑_{j=1}^{b_k} A_{ξ_{k,j}}(x_k)`. -/
theorem miniBatchKMProcess_cocoerciveStepFamily_succ {n : ℕ} (β : ℝ) (A : Fin n → H → H)
    (α : ℝ) (b : ℕ → ℕ) (hb : ∀ k, 0 < b k)
    (ξ : (k : ℕ) → Fin (b k) → Ω → Fin n) (x₀ : Ω → H) (k : ℕ) (ω : Ω) :
    miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ x₀ (k + 1) ω =
      miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ x₀ k ω -
        ((α * β) / (b k : ℝ)) • ∑ j : Fin (b k),
          A (ξ k j ω)
            (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ x₀ k ω) := by
  have hc : ∀ i y, cocoerciveStepFamily β A i y = y - β • A i y := fun _ _ ↦ rfl
  rw [miniBatchKMProcess_succ, krasnoselskiiAvg_apply, constStepSize_apply, miniBatchMap_apply]
  simp only [hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.smul_sum, smul_sub, smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hbk_ne : (b k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hb k)).ne'
  have h1 : α * (1 / (b k : ℝ)) * (b k : ℝ) = α := by field_simp [hbk_ne]
  have h2 : α * ((1 / (b k : ℝ)) * β) = (α * β) / (b k : ℝ) := by ring
  rw [h1, h2, sub_smul, one_smul]
  abel

omit [CompleteSpace H] in
/-- **Section 3.3, Example 2.1(ii) (almost-sure convergence, lines 967–971)**: for
`β ∈ (0, 2γ_min]`, constant step size `α ∈ (0, 1)`, and increasing batch size `b` with
`∑ 1 / √b_k < ∞`, `(x_k)` converges almost surely to a common zero in `⋂_{i=1}^n A_i^{-1}(0)`
without any global bounded-variance assumption. -/
theorem ae_tendsto_zeroPoint_miniBatchKM
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {γ : Fin n → ℝ} {γ_min β : ℝ} {A : Fin n → H → H}
    (hγ_min : ∀ i, γ_min ≤ γ i) (hA : ∀ i, IsCocoercive (γ i) (A i))
    (hβ0 : 0 < β) (hβ2 : β ≤ 2 * γ_min) (hinter : (⋂ i, {x : H | A i x = 0}).Nonempty)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ x₀) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ ⋂ i, {x : H | A i x = 0},
      Tendsto
        (fun k ↦ miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ x₀ k ω)
        atTop (𝓝 xStar) := by
  obtain ⟨xStar₀, hxStar₀⟩ := hinter
  have hcommon : ∀ i, cocoerciveStepFamily β A i xStar₀ = xStar₀ := fun i ↦ by
    have hzi : A i xStar₀ = 0 := Set.mem_iInter.mp hxStar₀ i
    change xStar₀ - β • A i xStar₀ = xStar₀
    rw [hzi, smul_zero, sub_zero]
  exact ae_tendsto_set_of_commonFixedPoints_closedBall hn
    (isNonexpansiveFamily_cocoerciveStepFamily hγ_min hA hβ0.le hβ2)
    (fixedPoints_expectedMap_cocoerciveStepFamily hn hγ_min hA hβ0 hβ2 ⟨xStar₀, hxStar₀⟩)
    hxStar₀ hcommon hα hb hsum hfilt

/-- **Section 3.3, Example 2.1(ii) (repaired explicit `O(1 / √K)` rate, lines 973–980)**:
for `β ∈ (0, 2γ_min)` and `x₀ ∈ Metric.closedBall xStar r`,
`min_{k < K} 𝔼[‖(1 / n) ∑_{i=1}^n A_i(x_k)‖] ≤`
`√((‖x_0 - x⋆‖^2 + β r^2 (2γ_min - β)^{-1} α B) / (α (1 - α) β^2 K))`.
Note the repaired `β` factor in the numerator (from line 210) and `β^2` factor in the denominator
(from dividing `‖x_k - T(x_k)‖ = β ‖(1 / n) ∑ A_i(x_k)‖` by `β`). -/
theorem inf_integral_norm_zeroPoint_residual_le
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {γ : Fin n → ℝ} {γ_min β : ℝ} {A : Fin n → H → H}
    (hγ_min : ∀ i, γ_min ≤ γ i) (hA : ∀ i, IsCocoercive (γ i) (A i))
    (hβ0 : 0 < β) (hβ2 : β < 2 * γ_min)
    {xStar : H} (hxStar : xStar ∈ ⋂ i, {x : H | A i x = 0})
    {r B : ℝ}
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hB : ∀ m, ∑ k ∈ Finset.range m, 1 / Real.sqrt (b k : ℝ) ≤ B)
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : H}
    (hx₀ : x₀ ∈ Metric.closedBall xStar r)
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ (fun _ ↦ x₀))
    {K : ℕ} (hK : 0 < K) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
          A i (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
            (fun _ ↦ x₀) k ω)‖ ∂P) ≤
      Real.sqrt ((‖x₀ - xStar‖ ^ 2 + β * r ^ 2 * (2 * γ_min - β)⁻¹ * α * B) /
        (α * (1 - α) * β ^ 2 * (K : ℝ))) := by
  have hp := isProbWeights_uniformProbWeights hn
  have hT := isNonexpansiveFamily_cocoerciveStepFamily hγ_min hA hβ0.le hβ2.le
  have hcommon : ∀ i, cocoerciveStepFamily β A i xStar = xStar := fun i ↦ by
    have hzi : A i xStar = 0 := Set.mem_iInter.mp hxStar i
    change xStar - β • A i xStar = xStar
    rw [hzi, smul_zero, sub_zero]
  have hinv : ∀ k ω, miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
      (fun _ ↦ x₀) k ω ∈ Metric.closedBall xStar r := fun k ω ↦
    miniBatchKMProcess_mem_closedBall hT hcommon
      (fun _ ↦ Set.Ioo_subset_Icc_self hα) hb ξ (fun _ ↦ hx₀) k ω
  have hsq_pos : 0 ≤ β * r ^ 2 / (2 * γ_min - β) := by
    have : 0 < 2 * γ_min - β := sub_pos.mpr hβ2
    positivity
  have hS : HasBoundedVarianceOn (Metric.closedBall xStar r) (uniformProbWeights n)
      (cocoerciveStepFamily β A) (Real.sqrt (β * r ^ 2 / (2 * γ_min - β))) :=
    ⟨Real.sqrt_nonneg _, fun x hx ↦
      (varianceMap_cocoerciveStepFamily_le hn hγ_min hA hβ0 hβ2 hxStar hx).trans
        (le_of_eq (Real.sq_sqrt hsq_pos).symm)⟩
  have hfix := fixedPoints_expectedMap_cocoerciveStepFamily hn hγ_min hA hβ0 hβ2.le ⟨xStar, hxStar⟩
  have hxStar_fix : xStar ∈ Function.fixedPoints
      (expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)) := hfix ▸ hxStar
  have hrate := inf_integral_norm_sub_expectedMap_constStepSize_le_on
    hp hT hS hα hb hB hfilt hinv hxStar_fix hK
  have hres_eq := norm_sub_expectedMap_cocoerciveStepFamily hn hβ0.le A
  have hKne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK.ne'
  set mA := (Finset.range K).inf' hKne fun k ↦
    ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
      A i (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
        (fun _ ↦ x₀) k ω)‖ ∂P
  have hinf_eq : ((Finset.range K).inf' hKne fun k ↦
      ∫ ω, ‖miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
          (fun _ ↦ x₀) k ω -
        expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)
          (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
            (fun _ ↦ x₀) k ω)‖ ∂P) = β * mA := by
    apply le_antisymm
    · obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hKne (fun k ↦
        ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
          A i (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
            (fun _ ↦ x₀) k ω)‖ ∂P)
      calc
        ((Finset.range K).inf' hKne fun k ↦
            ∫ ω, ‖miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
                (fun _ ↦ x₀) k ω -
              expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)
                (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
                  (fun _ ↦ x₀) k ω)‖ ∂P)
          ≤ ∫ ω, ‖miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
              (fun _ ↦ x₀) k₀ ω -
            expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)
              (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
                (fun _ ↦ x₀) k₀ ω)‖ ∂P := Finset.inf'_le _ hk₀
        _ = β * mA := by simp only [hres_eq, integral_const_mul, ← hk₀_eq, mA]
    · obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_inf' hKne (fun k ↦
        ∫ ω, ‖miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
            (fun _ ↦ x₀) k ω -
          expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)
            (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
              (fun _ ↦ x₀) k ω)‖ ∂P)
      rw [← le_div_iff₀' hβ0]
      refine (Finset.inf'_le _ hk₁).trans ?_
      rw [le_div_iff₀' hβ0]
      simp only [← hres_eq, ← integral_const_mul, ← hk₁_eq, le_rfl]
  rw [hinf_eq] at hrate
  rw [Real.sq_sqrt hsq_pos] at hrate
  have hnum_eq : ‖x₀ - xStar‖ ^ 2 + β * r ^ 2 / (2 * γ_min - β) * α * B =
      ‖x₀ - xStar‖ ^ 2 + β * r ^ 2 * (2 * γ_min - β)⁻¹ * α * B := by
    rw [div_eq_mul_inv]
  rw [hnum_eq] at hrate
  rw [← le_div_iff₀' hβ0] at hrate
  have hnum_nonneg : 0 ≤ ‖x₀ - xStar‖ ^ 2 + β * r ^ 2 * (2 * γ_min - β)⁻¹ * α * B := by
    have hα0 : 0 < α := hα.1
    have hr0 : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp hx₀)
    have h1 : 0 < 2 * γ_min - β := sub_pos.mpr hβ2
    have h2 : 0 ≤ ∑ k ∈ Finset.range 1, 1 / Real.sqrt (b k : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hB0 : 0 ≤ B := h2.trans (hB 1)
    positivity
  have hden1_pos : 0 < α * (1 - α) * (K : ℝ) := by
    have h1 : 0 < α := hα.1
    have h2 : 0 < 1 - α := sub_pos.mpr hα.2
    have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    positivity
  calc
    mA ≤ Real.sqrt ((‖x₀ - xStar‖ ^ 2 + β * r ^ 2 * (2 * γ_min - β)⁻¹ * α * B) /
          (α * (1 - α) * (K : ℝ))) / β := hrate
    _ = Real.sqrt (((‖x₀ - xStar‖ ^ 2 + β * r ^ 2 * (2 * γ_min - β)⁻¹ * α * B) /
          (α * (1 - α) * (K : ℝ))) / (β ^ 2)) := by
        rw [Real.sqrt_div (div_nonneg hnum_nonneg hden1_pos.le), Real.sqrt_sq hβ0.le]
    _ = Real.sqrt ((‖x₀ - xStar‖ ^ 2 + β * r ^ 2 * (2 * γ_min - β)⁻¹ * α * B) /
          (α * (1 - α) * β ^ 2 * (K : ℝ))) := by
        congr 1
        have hβ_ne : β ≠ 0 := hβ0.ne'
        have hd_ne : α * (1 - α) * (K : ℝ) ≠ 0 := hden1_pos.ne'
        field_simp [hβ_ne, hd_ne]

/-- Asymptotic `O(1 / √K)` rate for Example 2.1(ii) (Section 3.3, line 974). -/
theorem isBigO_inf_integral_norm_zeroPoint_residual
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {γ : Fin n → ℝ} {γ_min β : ℝ} {A : Fin n → H → H}
    (hγ_min : ∀ i, γ_min ≤ γ i) (hA : ∀ i, IsCocoercive (γ i) (A i))
    (hβ0 : 0 < β) (hβ2 : β ≤ 2 * γ_min)
    {xStar : H} (hxStar : xStar ∈ ⋂ i, {x : H | A i x = 0})
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ (fun _ ↦ x₀)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
            A i (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
              (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt (K : ℝ)) := by
  have hp := isProbWeights_uniformProbWeights hn
  have hT := isNonexpansiveFamily_cocoerciveStepFamily hγ_min hA hβ0.le hβ2
  set r : ℝ := ‖x₀ - xStar‖
  have hx₀ : x₀ ∈ Metric.closedBall xStar r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hcommon : ∀ i, cocoerciveStepFamily β A i xStar = xStar := fun i ↦ by
    have hzi : A i xStar = 0 := Set.mem_iInter.mp hxStar i
    change xStar - β • A i xStar = xStar
    rw [hzi, smul_zero, sub_zero]
  have hinv : ∀ k ω, miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
      (fun _ ↦ x₀) k ω ∈ Metric.closedBall xStar r := fun k ω ↦
    miniBatchKMProcess_mem_closedBall hT hcommon
      (fun _ ↦ Set.Ioo_subset_Icc_self hα) hb ξ (fun _ ↦ hx₀) k ω
  have hS := hasBoundedVarianceOn_closedBall_of_nonexpansive
    hp hT hcommon (norm_nonneg (x₀ - xStar))
  have hfix := fixedPoints_expectedMap_cocoerciveStepFamily hn hγ_min hA hβ0 hβ2 ⟨xStar, hxStar⟩
  have hxStar_fix : xStar ∈ Function.fixedPoints
      (expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)) := hfix ▸ hxStar
  have hbase := isBigO_inf_integral_norm_sub_expectedMap_constStepSize_on
    hp hT hS hα hb hfilt hinv hsum hxStar_fix
  have hres_eq := norm_sub_expectedMap_cocoerciveStepFamily hn hβ0.le A
  have hk_eq : ∀ k, (∫ ω, ‖miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
        (fun _ ↦ x₀) k ω -
      expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)
        (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
          (fun _ ↦ x₀) k ω)‖ ∂P) =
      β * ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
        A i (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
          (fun _ ↦ x₀) k ω)‖ ∂P := fun k ↦ by
    simp only [hres_eq, integral_const_mul]
  have hscale : (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
            A i (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
              (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =
      fun K : ℕ ↦ β⁻¹ * (if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
              (fun _ ↦ x₀) k ω -
            expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)
              (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
                (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) := by
    ext K
    split_ifs with hK
    · have hKne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK.ne'
      rw [inv_mul_eq_div, eq_div_iff hβ0.ne', mul_comm]
      apply le_antisymm
      · rw [Finset.le_inf'_iff]
        intro k hk
        rw [hk_eq k]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hk) hβ0.le
      · rw [← div_le_iff₀' hβ0, Finset.le_inf'_iff]
        intro k hk
        rw [div_le_iff₀' hβ0, ← hk_eq k]
        exact Finset.inf'_le (f := fun j ↦
          ∫ ω, ‖miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
              (fun _ ↦ x₀) j ω -
            expectedMap (uniformProbWeights n) (cocoerciveStepFamily β A)
              (miniBatchKMProcess (cocoerciveStepFamily β A) (constStepSize α) b ξ
                (fun _ ↦ x₀) j ω)‖ ∂P) hk
    · simp
  rw [hscale]
  exact hbase.const_mul_left β⁻¹

/-- **Counterexample to the displayed Example 2.1(ii) rate formula in Section 3.3**
(`arXiv:2604.06909v1`, line 979): for `β = 3 ∈ (0, 2γ)` (`γ = 2`), `x_0 = x⋆ = 0`, `r = 2`,
`α = 1 / 2`, `B = 2`, and `K = 1`, the paper's displayed RHS
`√((‖x_0 - x⋆‖^2 + r^2 β^{-1} (2γ - β)^{-1} α B) / (α (1 - α) β K))` equals `4 / 3`, which is
strictly smaller than the repaired upper bound `4 / √3`
(`√((0 + β r^2 (2γ - β)^{-1} α B) / (α (1 - α) β^2 K))`)
because line 979 omitted a factor of `β^2` in the numerator and a factor of `β` in the
denominator. -/
theorem zeroPoint_paper_rhs_lt_repaired_rhs :
    Real.sqrt (((0 : ℝ) ^ 2 + 2 ^ 2 * (3 : ℝ)⁻¹ * ((2 : ℝ) * 2 - 3)⁻¹ * (1 / 2) * 2) /
        ((1 / 2) * (1 - 1 / 2) * 3 * 1)) <
      Real.sqrt (((0 : ℝ) ^ 2 + 3 * 2 ^ 2 * ((2 : ℝ) * 2 - 3)⁻¹ * (1 / 2) * 2) /
        ((1 / 2) * (1 - 1 / 2) * (3 : ℝ) ^ 2 * 1)) := by
  have h1 : ((0 : ℝ) ^ 2 + 2 ^ 2 * (3 : ℝ)⁻¹ * ((2 : ℝ) * 2 - 3)⁻¹ * (1 / 2) * 2) /
      ((1 / 2) * (1 - 1 / 2) * 3 * 1) = 16 / 9 := by
    simp only [inv_eq_one_div]
    norm_num
  have h2 : ((0 : ℝ) ^ 2 + 3 * 2 ^ 2 * ((2 : ℝ) * 2 - 3)⁻¹ * (1 / 2) * 2) /
      ((1 / 2) * (1 - 1 / 2) * (3 : ℝ) ^ 2 * 1) = 16 / 3 := by
    simp only [inv_eq_one_div]
    norm_num
  rw [h1, h2]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end ZeroPointApplications

/-! ### 3. Section 3.3, Example 2.1(iii): Convex Minimization Problem -/

section ConvexMinimizationApplications

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Exact mini-batch SGD update rule for Example 2.1(iii) (Section 3.3, line 984):
`x_{k+1} = x_k - ((α * η) / b_k) • ∑_{j=1}^{b_k} ∇f_{ξ_{k,j}}(x_k)`. -/
theorem miniBatchKMProcess_gradStepFamily_succ {n : ℕ} (η : ℝ) (grad : Fin n → H → H)
    (α : ℝ) (b : ℕ → ℕ) (hb : ∀ k, 0 < b k)
    (ξ : (k : ℕ) → Fin (b k) → Ω → Fin n) (x₀ : Ω → H) (k : ℕ) (ω : Ω) :
    miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ x₀ (k + 1) ω =
      miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ x₀ k ω -
        ((α * η) / (b k : ℝ)) • ∑ j : Fin (b k),
          grad (ξ k j ω)
            (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ x₀ k ω) :=
  miniBatchKMProcess_cocoerciveStepFamily_succ η grad α b hb ξ x₀ k ω

/-- **Section 3.3, Example 2.1(iii) (almost-sure convergence, lines 982–986)**: for convex smooth
objectives `f_i` (`L_min ≤ L_i`), `η ∈ (0, 2 L_min]`, constant step size `α ∈ (0, 1)`, and
increasing batch size `b` with `∑ 1 / √b_k < ∞`, `(x_k)` converges almost surely to a global
minimizer of `f(x) = (1 / n) ∑_{i=1}^n f_i(x)`. -/
theorem ae_tendsto_convexMinimization_miniBatchKM
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} {L_min η : ℝ}
    {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hL_pos : ∀ i, 0 < L i) (hL_min : ∀ i, L_min ≤ L i)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hgrad : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (1 / L i)) (grad i))
    (hη0 : 0 < η) (hη2 : η ≤ 2 * L_min)
    (hmin_ne : {x : H | IsMinOn (fun y ↦ (1 / (n : ℝ)) * ∑ i, f i y) Set.univ x}.Nonempty)
    {σ : ℝ} (hvar : HasBoundedVariance (uniformProbWeights n) (gradStepFamily η grad) σ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : Ω → H}
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ x₀) :
    ∀ᵐ ω ∂P, ∃ xStar ∈ {x : H | IsMinOn (fun y ↦ (1 / (n : ℝ)) * ∑ i, f i y) Set.univ x},
      Tendsto
        (fun k ↦ miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ x₀ k ω)
        atTop (𝓝 xStar) :=
  ae_tendsto_set_of_fixedPoints_eq hn
    ⟨isNonexpansiveFamily_gradStepFamily hL_pos hL_min hconv hgrad hlip hη0.le hη2, hvar⟩
    (fixedPoints_expectedMap_gradStepFamily hn hη0 hconv hgrad)
    hmin_ne hα hb hsum hfilt

/-- **Section 3.3, Example 2.1(iii) (repaired explicit `O(1 / √K)` rate, lines 988–995)**:
under the gradient variance bound `(C2)` (`σ = η σ_g`),
`min_{k < K} 𝔼[‖∇f(x_k)‖] ≤ √((‖x_0 - x⋆‖^2 + η^2 σ_g^2 α B) / (α (1 - α) η^2 K))`.
Note the repaired `η^2` factor in the denominator (line 994 wrote `α (1 - α) η K`). -/
theorem inf_integral_norm_convexMinimization_residual_le
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} {L_min η σ_g B : ℝ}
    {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hL_pos : ∀ i, 0 < L i) (hL_min : ∀ i, L_min ≤ L i)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hgrad : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (1 / L i)) (grad i))
    (hη0 : 0 < η) (hη2 : η ≤ 2 * L_min) (hσ_g : 0 ≤ σ_g)
    (hC2 : ∀ x, ∑ i, uniformProbWeights n i *
      ‖grad i x - expectedMap (uniformProbWeights n) grad x‖ ^ 2 ≤ σ_g ^ 2)
    {xStar : H}
    (hxStar : xStar ∈ {x : H | IsMinOn (fun y ↦ (1 / (n : ℝ)) * ∑ i, f i y) Set.univ x})
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hB : ∀ m, ∑ k ∈ Finset.range m, 1 / Real.sqrt (b k : ℝ) ≤ B)
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ (fun _ ↦ x₀))
    {K : ℕ} (hK : 0 < K) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
        ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
          grad i (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
            (fun _ ↦ x₀) k ω)‖ ∂P) ≤
      Real.sqrt ((‖x₀ - xStar‖ ^ 2 + η ^ 2 * σ_g ^ 2 * α * B) /
        (α * (1 - α) * η ^ 2 * (K : ℝ))) := by
  have hp := isProbWeights_uniformProbWeights hn
  have hvar : HasBoundedVariance (uniformProbWeights n) (gradStepFamily η grad) (η * σ_g) :=
    ⟨mul_nonneg hη0.le hσ_g, fun x ↦ varianceMap_gradStepFamily_le hn (fun _ ↦ rfl) hC2 x⟩
  have hT : SatisfiesAssumption1 (uniformProbWeights n) (gradStepFamily η grad) (η * σ_g) :=
    ⟨isNonexpansiveFamily_gradStepFamily hL_pos hL_min hconv hgrad hlip hη0.le hη2, hvar⟩
  have hfix := fixedPoints_expectedMap_gradStepFamily hn hη0 hconv hgrad
  have hxStar_fix : xStar ∈ Function.fixedPoints
      (expectedMap (uniformProbWeights n) (gradStepFamily η grad)) := hfix ▸ hxStar
  have hrate := inf_integral_norm_sub_expectedMap_constStepSize_le
    hp hT hα hb hB hfilt hxStar_fix hK
  have hres_eq : ∀ x : H,
      ‖x - expectedMap (uniformProbWeights n) (gradStepFamily η grad) x‖ =
        η * ‖(1 / (n : ℝ)) • ∑ i : Fin n, grad i x‖ :=
    norm_sub_expectedMap_cocoerciveStepFamily hn hη0.le grad
  have hKne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK.ne'
  set mG := (Finset.range K).inf' hKne fun k ↦
    ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
      grad i (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
        (fun _ ↦ x₀) k ω)‖ ∂P
  have hk_eq : ∀ k, (∫ ω, ‖miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
        (fun _ ↦ x₀) k ω -
      expectedMap (uniformProbWeights n) (gradStepFamily η grad)
        (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
          (fun _ ↦ x₀) k ω)‖ ∂P) =
      η * ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
        grad i (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
          (fun _ ↦ x₀) k ω)‖ ∂P := fun k ↦ by
    simp only [hres_eq, integral_const_mul]
  have hinf_eq : ((Finset.range K).inf' hKne fun k ↦
      ∫ ω, ‖miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
          (fun _ ↦ x₀) k ω -
        expectedMap (uniformProbWeights n) (gradStepFamily η grad)
          (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
            (fun _ ↦ x₀) k ω)‖ ∂P) = η * mG := by
    apply le_antisymm
    · obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hKne (fun k ↦
        ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
          grad i (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
            (fun _ ↦ x₀) k ω)‖ ∂P)
      calc
        ((Finset.range K).inf' hKne fun k ↦
            ∫ ω, ‖miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
                (fun _ ↦ x₀) k ω -
              expectedMap (uniformProbWeights n) (gradStepFamily η grad)
                (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
                  (fun _ ↦ x₀) k ω)‖ ∂P)
          ≤ ∫ ω, ‖miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
              (fun _ ↦ x₀) k₀ ω -
            expectedMap (uniformProbWeights n) (gradStepFamily η grad)
              (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
                (fun _ ↦ x₀) k₀ ω)‖ ∂P := Finset.inf'_le _ hk₀
        _ = η * mG := by rw [hk_eq k₀, ← hk₀_eq]
    · obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_inf' hKne (fun k ↦
        ∫ ω, ‖miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
            (fun _ ↦ x₀) k ω -
          expectedMap (uniformProbWeights n) (gradStepFamily η grad)
            (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
              (fun _ ↦ x₀) k ω)‖ ∂P)
      rw [← le_div_iff₀' hη0]
      refine (Finset.inf'_le _ hk₁).trans ?_
      rw [le_div_iff₀' hη0, ← hk_eq k₁, ← hk₁_eq]
  rw [hinf_eq, ← le_div_iff₀' hη0] at hrate
  have hnum_eq : ‖x₀ - xStar‖ ^ 2 + (η * σ_g) ^ 2 * α * B =
      ‖x₀ - xStar‖ ^ 2 + η ^ 2 * σ_g ^ 2 * α * B := by ring
  rw [hnum_eq] at hrate
  have hnum_nonneg : 0 ≤ ‖x₀ - xStar‖ ^ 2 + η ^ 2 * σ_g ^ 2 * α * B := by
    have hα0 : 0 < α := hα.1
    have h2 : 0 ≤ ∑ k ∈ Finset.range 1, 1 / Real.sqrt (b k : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hB0 : 0 ≤ B := h2.trans (hB 1)
    have hσ2 : 0 ≤ σ_g ^ 2 := sq_nonneg σ_g
    positivity
  have hden1_pos : 0 < α * (1 - α) * (K : ℝ) := by
    have h1 : 0 < α := hα.1
    have h2 : 0 < 1 - α := sub_pos.mpr hα.2
    have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    positivity
  calc
    mG ≤ Real.sqrt ((‖x₀ - xStar‖ ^ 2 + η ^ 2 * σ_g ^ 2 * α * B) /
          (α * (1 - α) * (K : ℝ))) / η := hrate
    _ = Real.sqrt (((‖x₀ - xStar‖ ^ 2 + η ^ 2 * σ_g ^ 2 * α * B) /
          (α * (1 - α) * (K : ℝ))) / (η ^ 2)) := by
        rw [Real.sqrt_div (div_nonneg hnum_nonneg hden1_pos.le), Real.sqrt_sq hη0.le]
    _ = Real.sqrt ((‖x₀ - xStar‖ ^ 2 + η ^ 2 * σ_g ^ 2 * α * B) /
          (α * (1 - α) * η ^ 2 * (K : ℝ))) := by
        congr 1
        have hη_ne : η ≠ 0 := hη0.ne'
        have hd_ne : α * (1 - α) * (K : ℝ) ≠ 0 := hden1_pos.ne'
        field_simp [hη_ne, hd_ne]

/-- Asymptotic `O(1 / √K)` rate for Example 2.1(iii) (Section 3.3, line 989). -/
theorem isBigO_inf_integral_norm_convexMinimization_residual
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ} {L_min η : ℝ}
    {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hL_pos : ∀ i, 0 < L i) (hL_min : ∀ i, L_min ≤ L i)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hgrad : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (1 / L i)) (grad i))
    (hη0 : 0 < η) (hη2 : η ≤ 2 * L_min)
    {xStar : H}
    (hxStar : xStar ∈ {x : H | IsMinOn (fun y ↦ (1 / (n : ℝ)) * ∑ i, f i y) Set.univ x})
    {σ : ℝ} (hvar : HasBoundedVariance (uniformProbWeights n) (gradStepFamily η grad) σ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℕ → ℕ} (hb : ∀ k, 0 < b k)
    (hsum : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)))
    {ξ : (k : ℕ) → Fin (b k) → Ω → Fin n} {x₀ : H}
    (hfilt : IsMiniBatchKMFiltration P ℱ (uniformProbWeights n) b ξ (fun _ ↦ x₀)) :
    (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
            grad i (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
              (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =O[atTop]
      (fun K : ℕ ↦ 1 / Real.sqrt (K : ℝ)) := by
  have hp := isProbWeights_uniformProbWeights hn
  have hT : SatisfiesAssumption1 (uniformProbWeights n) (gradStepFamily η grad) σ :=
    ⟨isNonexpansiveFamily_gradStepFamily hL_pos hL_min hconv hgrad hlip hη0.le hη2, hvar⟩
  have hfix := fixedPoints_expectedMap_gradStepFamily hn hη0 hconv hgrad
  have hxStar_fix : xStar ∈ Function.fixedPoints
      (expectedMap (uniformProbWeights n) (gradStepFamily η grad)) := hfix ▸ hxStar
  have hbase :=
    isBigO_inf_integral_norm_sub_expectedMap_constStepSize hp hT hα hb hfilt hsum hxStar_fix
  have hres_eq : ∀ x : H,
      ‖x - expectedMap (uniformProbWeights n) (gradStepFamily η grad) x‖ =
        η * ‖(1 / (n : ℝ)) • ∑ i : Fin n, grad i x‖ :=
    norm_sub_expectedMap_cocoerciveStepFamily hn hη0.le grad
  have hk_eq : ∀ k, (∫ ω, ‖miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
        (fun _ ↦ x₀) k ω -
      expectedMap (uniformProbWeights n) (gradStepFamily η grad)
        (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
          (fun _ ↦ x₀) k ω)‖ ∂P) =
      η * ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
        grad i (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
          (fun _ ↦ x₀) k ω)‖ ∂P := fun k ↦ by
    simp only [hres_eq, integral_const_mul]
  have hscale : (fun K : ℕ ↦ if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖(1 / (n : ℝ)) • ∑ i : Fin n,
            grad i (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
              (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) =
      fun K : ℕ ↦ η⁻¹ * (if hK : 0 < K then
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') fun k ↦
          ∫ ω, ‖miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
              (fun _ ↦ x₀) k ω -
            expectedMap (uniformProbWeights n) (gradStepFamily η grad)
              (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
                (fun _ ↦ x₀) k ω)‖ ∂P
      else 0) := by
    ext K
    split_ifs with hK
    · have hKne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK.ne'
      rw [inv_mul_eq_div, eq_div_iff hη0.ne', mul_comm]
      apply le_antisymm
      · rw [Finset.le_inf'_iff]
        intro k hk
        rw [hk_eq k]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hk) hη0.le
      · rw [← div_le_iff₀' hη0, Finset.le_inf'_iff]
        intro k hk
        rw [div_le_iff₀' hη0, ← hk_eq k]
        exact Finset.inf'_le (f := fun j ↦
          ∫ ω, ‖miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
              (fun _ ↦ x₀) j ω -
            expectedMap (uniformProbWeights n) (gradStepFamily η grad)
              (miniBatchKMProcess (gradStepFamily η grad) (constStepSize α) b ξ
                (fun _ ↦ x₀) j ω)‖ ∂P) hk
    · simp
  rw [hscale]
  exact hbase.const_mul_left η⁻¹

/-- **Discrepancy in the displayed Example 2.1(iii) rate formula in Section 3.3**
(`arXiv:2604.06909v1`, line 994): for any `η ∈ (0, 1)`, the paper's displayed RHS
`√((‖x_0 - x⋆‖^2 + η^2 σ_g^2 α B) / (α (1 - α) η K))` is strictly smaller than the repaired upper
bound `√((‖x_0 - x⋆‖^2 + η^2 σ_g^2 α B) / (α (1 - α) η^2 K))` obtained by dividing Eq. (27)
by `η`, because line 994 wrote `η` instead of `η^2` in the denominator. -/
theorem convexMinimization_paper_rhs_lt_repaired_rhs
    {D η σ_g α B : ℝ} {K : ℕ} (hD : 0 < D) (hη0 : 0 < η) (hη1 : η < 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hB : 0 ≤ B) (hK : 0 < K) :
    Real.sqrt ((D + η ^ 2 * σ_g ^ 2 * α * B) / (α * (1 - α) * η * (K : ℝ))) <
      Real.sqrt ((D + η ^ 2 * σ_g ^ 2 * α * B) / (α * (1 - α) * η ^ 2 * (K : ℝ))) := by
  have hnum : 0 < D + η ^ 2 * σ_g ^ 2 * α * B := by
    have h1 : 0 < α := hα.1
    positivity
  have hden_rep : 0 < α * (1 - α) * η ^ 2 * (K : ℝ) := by
    have h1 : 0 < α := hα.1
    have h2 : 0 < 1 - α := sub_pos.mpr hα.2
    have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    positivity
  have hden_lt : α * (1 - α) * η ^ 2 * (K : ℝ) < α * (1 - α) * η * (K : ℝ) := by
    have h1 : 0 < α := hα.1
    have h2 : 0 < 1 - α := sub_pos.mpr hα.2
    have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hηsq : η ^ 2 < η := by nlinarith
    nlinarith [mul_pos (mul_pos h1 h2) hK']
  have hden_paper : 0 < α * (1 - α) * η * (K : ℝ) := hden_rep.trans hden_lt
  exact Real.sqrt_lt_sqrt (div_nonneg hnum.le hden_paper.le)
    (div_lt_div_of_pos_left hnum hden_rep hden_lt)

end ConvexMinimizationApplications

/-! ### 4. Concrete Infinite-Product Probability-Space Non-Vacuity Witness -/

section NonVacuityWitness

/-- Two distinct closed convex intervals `C_0 = [-1, 0]` and `C_1 = [0, 1]` on `ℝ`. -/
def witnessSets : Fin 2 → Set ℝ :=
  ![Set.Icc (-1 : ℝ) 0, Set.Icc (0 : ℝ) 1]

lemma witnessSets_nonempty (i : Fin 2) : (witnessSets i).Nonempty := by
  fin_cases i
  · exact ⟨0, by simp [witnessSets]⟩
  · exact ⟨0, by simp [witnessSets]⟩

lemma witnessSets_isComplete (i : Fin 2) : IsComplete (witnessSets i) := by
  fin_cases i
  · exact isCompact_Icc.isComplete
  · exact isCompact_Icc.isComplete

lemma witnessSets_convex (i : Fin 2) : Convex ℝ (witnessSets i) := by
  fin_cases i
  · exact convex_Icc (-1 : ℝ) 0
  · exact convex_Icc (0 : ℝ) 1

lemma witnessSets_iInter : (⋂ i, witnessSets i) = ({0} : Set ℝ) := by
  ext x
  simp only [Set.mem_iInter, Fin.forall_fin_two, witnessSets, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · intro ⟨h0, h1⟩; linarith
  · intro hx; subst hx; constructor <;> constructor <;> norm_num

/-- Non-degenerate two-operator projection family onto `[-1, 0]` and `[0, 1]`. -/
noncomputable def witnessProjFamily : Fin 2 → ℝ → ℝ :=
  projFamily witnessSets witnessSets_nonempty witnessSets_isComplete witnessSets_convex

/-- Jointly verifies `SatisfiesAssumption1` with `σ = 1` and strictly positive variance (`1 / 4`)
at `x = 1` for `witnessProjFamily`. -/
theorem witness_satisfiesAssumption1 :
    SatisfiesAssumption1 (uniformProbWeights 2) witnessProjFamily 1 ∧
      varianceMap (uniformProbWeights 2) witnessProjFamily 1 = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · refine hasBoundedVariance_projFamily_of_subset_closedBall (by norm_num)
      witnessSets witnessSets_nonempty witnessSets_isComplete witnessSets_convex zero_le_one ?_
    intro i x hx
    fin_cases i
    · simp only [witnessSets] at hx
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      exact ⟨hx.1, by linarith [hx.2]⟩
    · simp only [witnessSets] at hx
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], hx.2⟩
  · have hp0 : witnessProjFamily 0 1 = 0 := by
      have hmem0 : (0 : ℝ) ∈ witnessSets 0 := by simp [witnessSets]
      have horth : ∀ y ∈ witnessSets 0, ⟪(1 : ℝ) - 0, y - 0⟫_ℝ ≤ 0 := by
        intro y hy
        simp only [witnessSets] at hy
        simp only [sub_zero, RCLike.inner_apply, conj_trivial, mul_one]
        exact hy.2
      exact ((GameTheory.eq_hilbertProjection_iff
        (witnessSets_nonempty 0) (witnessSets_isComplete 0) (witnessSets_convex 0)).mpr
        ⟨hmem0, horth⟩).symm
    have hp1 : witnessProjFamily 1 1 = 1 :=
      GameTheory.hilbertProjection_eq_self
        (witnessSets_nonempty 1) (witnessSets_isComplete 1) (witnessSets_convex 1)
        (by simp [witnessSets])
    have hu : ∀ i, uniformProbWeights 2 i = 1 / (2 : ℝ) := fun _ ↦ rfl
    simp only [varianceMap_apply, expectedMap_apply, hu, Fin.sum_univ_two,
      hp0, hp1, smul_eq_mul, Real.norm_eq_abs]
    norm_num

/-- Polynomial batch schedule `b_k = (k + 1)^3` for the non-vacuity witness. -/
def witnessBatch : ℕ → ℕ := polyBatchNat 1 1 3

/-- Fair coin probability measure on `Fin 2`. -/
noncomputable def witnessCoinMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure witnessCoinMeasure where
  measure_univ := by
    simp only [witnessCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Canonical sample space `Ω = Π_{k : ℕ} (Fin b_k → Fin 2)` of independent mini-batch draws. -/
abbrev WitnessSampleSpace : Type := (k : ℕ) → Fin (witnessBatch k) → Fin 2

/-- Product probability measure on `WitnessSampleSpace`. -/
noncomputable def witnessProbMeasure : Measure WitnessSampleSpace :=
  Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : Fin (witnessBatch k) ↦ witnessCoinMeasure

instance : IsProbabilityMeasure witnessProbMeasure := by
  dsimp [witnessProbMeasure]
  infer_instance

/-- Coordinate mini-batch random variables `ξ_{k, j}(ω) = ω k j`. -/
def witnessXi (k : ℕ) (j : Fin (witnessBatch k)) (ω : WitnessSampleSpace) : Fin 2 :=
  ω k j

/-- Natural filtration `ℱ_k = σ(ξ_0, ..., ξ_{k-1})` on `WitnessSampleSpace`. -/
def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace WitnessSampleSpace) where
  seq k := ⨆ (m : ℕ) (_ : m < k),
    MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ ω m) inferInstance
  mono' i j hij := iSup₂_mono' fun m hm ↦ ⟨m, lt_of_lt_of_le hm hij, le_rfl⟩
  le' k := by
    refine iSup₂_le fun m _ ↦ ?_
    exact (measurable_pi_apply m).comap_le

/-- Jointly verifies `IsMiniBatchKMFiltration` for `witnessProbMeasure`, `witnessFiltration`,
`uniformProbWeights 2`, `witnessBatch`, `witnessXi`, and deterministic initial point `x_0 = 1`. -/
theorem witness_isMiniBatchKMFiltration :
    IsMiniBatchKMFiltration witnessProbMeasure witnessFiltration
      (uniformProbWeights 2) witnessBatch witnessXi (fun _ ↦ (1 : ℝ)) := by
  have hm_xi : ∀ k j, Measurable (witnessXi k j) := fun k j ↦
    (measurable_pi_apply j).comp (measurable_pi_apply k)
  have h_outer : iIndepFun (fun (m : ℕ) (ω : WitnessSampleSpace) ↦ ω m) witnessProbMeasure :=
    iIndepFun_infinitePi
      (P := fun k ↦ Measure.infinitePi fun _ : Fin (witnessBatch k) ↦ witnessCoinMeasure)
      (X := fun _ u ↦ u) (fun _ ↦ measurable_id)
  refine ⟨stronglyMeasurable_const,
    (Set.finite_singleton (1 : ℝ)).subset Set.range_const_subset, ?_, ?_, ?_⟩
  · intro k j
    have hle : MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ ω k) inferInstance ≤
        witnessFiltration (k + 1) :=
      le_iSup₂ (f := fun (m : ℕ) (_ : m < k + 1) ↦
        MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ ω m) inferInstance)
        k (Nat.lt_succ_self k)
    exact ((measurable_pi_apply j).comp (measurable_iff_comap_le.mpr le_rfl)).mono hle le_rfl
  · intro k
    have hmap_k : witnessProbMeasure.map (fun ω : WitnessSampleSpace ↦ ω k) =
        Measure.infinitePi fun _ : Fin (witnessBatch k) ↦ witnessCoinMeasure :=
      Measure.infinitePi_map_eval
        (μ := fun m ↦ Measure.infinitePi fun _ : Fin (witnessBatch m) ↦ witnessCoinMeasure) k
    have h_inner :
        iIndepFun (fun (j : Fin (witnessBatch k)) (u : Fin (witnessBatch k) → Fin 2) ↦ u j)
          (Measure.infinitePi fun _ : Fin (witnessBatch k) ↦ witnessCoinMeasure) :=
      iIndepFun_infinitePi (P := fun _ : Fin (witnessBatch k) ↦ witnessCoinMeasure)
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hmap_kj : ∀ j, witnessProbMeasure.map (witnessXi k j) = witnessCoinMeasure := by
      intro j
      have hcomp : witnessXi k j = (fun u : Fin (witnessBatch k) → Fin 2 ↦ u j) ∘
          (fun ω : WitnessSampleSpace ↦ ω k) := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply k), hmap_k]
      exact Measure.infinitePi_map_eval
        (μ := fun _ : Fin (witnessBatch k) ↦ witnessCoinMeasure) j
    refine ⟨?_, hm_xi k, ?_⟩
    · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (hm_xi k)]
      have h1 : (fun ω (j : Fin (witnessBatch k)) ↦ witnessXi k j ω) =
          fun ω ↦ ω k := rfl
      rw [h1, hmap_k]
      simp only [hmap_kj]
    · intro j i
      change (witnessProbMeasure (witnessXi k j ⁻¹' {i})).toReal = 1 / (2 : ℝ)
      rw [← Measure.map_apply (hm_xi k j) (measurableSet_singleton i), hmap_kj j]
      fin_cases i <;> simp [witnessCoinMeasure]
  · intro k
    have h_comap_eq :
        MeasurableSpace.comap (fun ω (j : Fin (witnessBatch k)) ↦ witnessXi k j ω) inferInstance =
          ⨆ m ∈ ({k} : Set ℕ),
            MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ ω m) inferInstance := by
      rw [iSup_singleton]
      rfl
    have h_filt_eq : witnessFiltration k =
        ⨆ m ∈ Set.Iio k,
          MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ ω m) inferInstance := rfl
    rw [h_comap_eq, h_filt_eq]
    exact indep_iSup_of_disjoint
      (fun m ↦ (measurable_pi_apply m).comap_le) h_outer
      (Set.disjoint_singleton_left.mpr (lt_irrefl k))

/-- **End-to-end non-vacuity witness for `Theorem 3.1`**: on `WitnessSampleSpace` with
`witnessProbMeasure`, constant step size `α = 1 / 2`, and polynomial batch size `b_k = (k + 1)^3`,
`Algorithm 1` applied to `witnessProjFamily` starting at `x_0 = 1` converges almost surely to the
unique common fixed point `0 ∈ [-1, 0] ∩ [0, 1]`. -/
theorem witness_ae_tendsto_fixedPoint :
    ∀ᵐ ω ∂witnessProbMeasure, ∃ xStar ∈ ({0} : Set ℝ),
      Tendsto
        (fun k ↦ miniBatchKMProcess witnessProjFamily (constStepSize (1 / 2))
          witnessBatch witnessXi (fun _ ↦ (1 : ℝ)) k ω)
        atTop (𝓝 xStar) := by
  have hinter : (⋂ i, witnessSets i).Nonempty := by
    rw [witnessSets_iInter]
    exact ⟨0, rfl⟩
  have hconv := ae_tendsto_convexFeasibility_miniBatchKM (by norm_num)
    witnessSets witnessSets_nonempty witnessSets_isComplete witnessSets_convex hinter
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (fun k ↦ polyBatchNat_pos 1 (by norm_num) 3 k)
    (summable_inv_sqrt_polyBatchNat (by norm_num) (by norm_num) (by norm_num))
    witness_isMiniBatchKMFiltration
  rwa [witnessSets_iInter] at hconv

end NonVacuityWitness

end Papers.arxiv_2604_06909
