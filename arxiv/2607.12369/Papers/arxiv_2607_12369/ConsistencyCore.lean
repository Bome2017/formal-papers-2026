module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12369.RiskMasterBounds
import Papers.arxiv_2607_12369.HalfIntervalVC
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Logarithmic Deviation Scales, Subblock Union Bounds, and Consistency Transfer

Establishes the logarithmic within-segment deviation rate `segmentRateScale`, subblock-to-maximum
union bounds, within-segment refinement order-in-probability bounds, uniform empirical-to-population
CDF convergence in probability, and the deterministic-to-probabilistic consistency transfer theorems
(localization, minimal recovery, over-segmentation exclusion, and exact recovery) for Banerjee, Lei,
and Mehrotra, *"Nonparametric Multi Change Point Detection for Markov Chains via Adaptive
Clustering"* (`arXiv:2607.12369v1`), under standard Lean axioms.

## Main declarations

- `segmentRateScale`, `segmentRateScale_def`, `segmentRateScale_pos`, `segmentRateScale_nonneg`,
  `segmentRateScale_div_log`: repaired logarithmic deviation rate scale
  `8 * log((K_n + 1) * n^2) * log(n)`.
- `maxSegmentDeviation_tail_of_subblockTail`, `eventually_mul_prob_maxSegmentDeviation_gt_le`,
  `isOrderInProb_maxSegmentDeviation_of_subblockTail`,
  `tendsto_mul_prob_maxSegmentDeviation_gt_of_subblockTail`,
  `tendsto_prob_maxSegmentDeviation_gt_of_subblockTail`: union bound over at most `n^2` ordered
  within-segment subblocks and scaled order-in-probability tail bounds for `maxSegmentDeviation`.
- `betweenClusterVar_extendSegmentEndpoints_sub_nonpos`,
  `betweenClusterVar_extendSegmentEndpoints_sub_ge_neg_mul_maxSegmentDeviation`,
  `clusterVarRisk_insertSegmentPoints_sub_nonpos`,
  `clusterVarRisk_insertSegmentPoints_sub_ge_neg_mul_maxSegmentDeviation`,
  `isOrderInProb_betweenClusterVar_sub_of_subblockTail`,
  `isOrderInProb_insertSegmentPoints_sub_of_subblockTail`: deterministic and probabilistic
  within-segment refinement risk bounds.
- `tendsto_prob_iSup_abs_segmentEmpiricalCdf_sub_cdf`,
  `tendsto_prob_iSup_Icc_abs_segmentEmpiricalCdf_sub_cdf`: uniform convergence in probability of the
  full-sample empirical distribution function to `cdf F`.
- `tendsto_prob_localization_of_subblockTail`, `tendsto_prob_minimalRecovery_of_subblockTail`,
  `tendsto_prob_overRecovery_of_subblockTail`, `tendsto_prob_exactRecovery_of_subblockTail`:
  main consistency transfer theorems from subblock exponential tail bounds to change-point
  localization and BIC model-selection consistency.

## Source correspondence

- `preprint.tex` (`arXiv:2607.12369v1`):
  - Appendix A.1 (`\label{sec:prf_KLDbd}`, `\eqref{eq:KLD-boundsmall}`, `lines 1206–1245`):
    `segmentRateScale`, `maxSegmentDeviation_tail_of_subblockTail`,
    `isOrderInProb_maxSegmentDeviation_of_subblockTail`.
  - Appendix A.1 (`\label{sec:prf-monotne}`, `\eqref{eq:newmonotone-eq1}`, `lines 1246–1273`):
    `isOrderInProb_betweenClusterVar_sub_of_subblockTail`,
    `isOrderInProb_insertSegmentPoints_sub_of_subblockTail`.
  - Section 4.2 & Appendix A.1 (`\label{thm:consistency}`,
    `\eqref{eq:estimation_ball}`, `\eqref{eq:loss-gain}`, `lines 433–470, 920–1205`):
    `tendsto_prob_localization_of_subblockTail`, `tendsto_prob_minimalRecovery_of_subblockTail`,
    `tendsto_prob_exactRecovery_of_subblockTail`.

## Formalization notes

- Logarithmic deviation rate (`preprint.tex:1239–1244`): a union bound over at most `n^2` ordered
  within-segment subblocks `[k, l)` yields a factor `n^2` (and `(K_n + 1) * n^2` when bounding
  `(K_n + 1) * P(...)`), so `segmentRateScale` uses `8 * log((K_n + 1) * n^2) * log(n)` rather
  than `8 * log(n)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Logarithmic Deviation Rate Scale -/

section SegmentRateScale

/-- Logarithmic empirical-deviation rate scale `8 * log((K_n + 1) * n^2) * log(n)`. -/
def segmentRateScale (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  8 * Real.log (((K n : ℝ) + 1) * (n : ℝ) ^ 2) * Real.log (n : ℝ)

lemma segmentRateScale_def (K : ℕ → ℕ) (n : ℕ) :
    segmentRateScale K n = 8 * Real.log (((K n : ℝ) + 1) * (n : ℝ) ^ 2) * Real.log (n : ℝ) :=
  rfl

private lemma one_lt_base_of_two_le (K : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    1 < ((K n : ℝ) + 1) * (n : ℝ) ^ 2 := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hK_nn : (0 : ℝ) ≤ (K n : ℝ) := Nat.cast_nonneg (K n)
  nlinarith

/-- For `2 ≤ n`, `segmentRateScale K n` is strictly positive. -/
theorem segmentRateScale_pos (K : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    0 < segmentRateScale K n := by
  rw [segmentRateScale_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact mul_pos (mul_pos (by norm_num) (Real.log_pos (one_lt_base_of_two_le K hn)))
    (Real.log_pos hn1)

/-- For `2 ≤ n`, `segmentRateScale K n` is nonnegative. -/
theorem segmentRateScale_nonneg (K : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ segmentRateScale K n :=
  (segmentRateScale_pos K hn).le

/-- Dividing `segmentRateScale K n` by `Real.log n` for `2 ≤ n` yields
`8 * Real.log (((K n : ℝ) + 1) * (n : ℝ) ^ 2)`. -/
theorem segmentRateScale_div_log (K : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    segmentRateScale K n / Real.log (n : ℝ) = 8 * Real.log (((K n : ℝ) + 1) * (n : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  rw [segmentRateScale_def, mul_div_cancel_right₀ _ hlog_ne]

end SegmentRateScale

/-! ### 2. Union Bound and Order-in-Probability for `maxSegmentDeviation` -/

section MaxSegmentDeviationUnionBound

private def subblockTripleFinset (n K : ℕ) (τ : Fin K → ℕ) : Finset (Fin (K + 1) × ℕ × ℕ) :=
  (Finset.univ ×ˢ (Finset.range n ×ˢ Finset.Icc 1 n)).filter fun p ↦
    extendEndpoints n τ p.1.castSucc ≤ p.2.1 ∧
      p.2.1 < p.2.2 ∧
      p.2.2 ≤ extendEndpoints n τ p.1.succ

private lemma card_subblockTripleFinset_le {n K : ℕ} {τ : Fin K → ℕ}
    (hτ : τ ∈ strictChangePointFinset n K) :
    (subblockTripleFinset n K τ).card ≤ n ^ 2 := by
  have hτ_strict := (mem_strictChangePointFinset_iff.mp hτ).1
  have hτ_bnd : ∀ i, τ i ≤ n := fun i ↦ ((mem_strictChangePointFinset_iff.mp hτ).2 i).2.le
  have hE_mono : Monotone (extendEndpoints n τ) :=
    monotone_extendEndpoints_of_monotone hτ_strict.monotone hτ_bnd
  let φ : subblockTripleFinset n K τ → Fin n × Fin n := fun p ↦
    have hp : p.1.2.1 < n ∧ 1 ≤ p.1.2.2 ∧ p.1.2.2 ≤ n := by
      have h := p.2
      simp only [subblockTripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_range, Finset.mem_Icc] at h
      exact h.1
    (⟨p.1.2.1, hp.1⟩, ⟨p.1.2.2 - 1, by omega⟩)
  have hinj : Function.Injective φ := by
    rintro ⟨⟨m₁, k₁, l₁⟩, hp₁⟩ ⟨⟨m₂, k₂, l₂⟩, hp₂⟩ heq
    have h₁ := hp₁
    have h₂ := hp₂
    simp only [subblockTripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
    simp only [φ, Prod.mk.injEq, Fin.mk.injEq] at heq
    have hk_eq : k₁ = k₂ := heq.1
    have hl_eq : l₁ = l₂ := by omega
    have hm_eq : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | heqm | hgt
      · have hle_ep : extendEndpoints n τ m₁.succ ≤ extendEndpoints n τ m₂.castSucc :=
          hE_mono (Fin.le_def.mpr (by dsimp; exact hlt))
        omega
      · exact heqm
      · have hle_ep : extendEndpoints n τ m₂.succ ≤ extendEndpoints n τ m₁.castSucc :=
          hE_mono (Fin.le_def.mpr (by dsimp; exact hgt))
        omega
    exact Subtype.ext (Prod.ext hm_eq (Prod.ext hk_eq hl_eq))
  simpa [sq] using Fintype.card_le_of_injective φ hinj

private lemma subblockTripleFinset_nonempty {n K : ℕ} (hn : 2 ≤ n) {τ : Fin K → ℕ}
    (hτ : τ ∈ strictChangePointFinset n K) :
    (subblockTripleFinset n K τ).Nonempty := by
  refine ⟨(0, 0, 1), ?_⟩
  simp only [subblockTripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and, Finset.mem_range, Finset.mem_Icc]
  have h1_le : 1 ≤ extendEndpoints n τ (0 : Fin (K + 1)).succ := by
    cases K with
    | zero =>
      have hl : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [hl, extendEndpoints_last]
      omega
    | succ K' =>
      have h0 : (0 : Fin (K' + 2)).succ = (0 : Fin (K' + 1)).castSucc.succ := rfl
      rw [h0, extendEndpoints_castSucc_succ]
      exact ((mem_strictChangePointFinset_iff.mp hτ).2 0).1
  exact ⟨⟨by omega, le_rfl, by omega⟩, le_rfl, zero_lt_one, h1_le⟩

/-- Union bound for `maxSegmentDeviation` from a uniform subblock exponential tail bound: because
the ordered subblocks `[k, l)` inside `[τ_m, τ_{m+1})` inject into `Fin n × Fin n`, at most `n^2`
pairs contribute to the maximum. -/
theorem maxSegmentDeviation_tail_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n K : ℕ} (hn : 2 ≤ n)
    {τ : Fin K → ℕ} (hτ : τ ∈ strictChangePointFinset n K)
    (X : Fin n → Ω → ℝ) (F_seg : Fin (K + 1) → ℝ → ℝ)
    {C₁ C₂ t : ℝ} (ht : 0 < t)
    (htail : ∀ (m : Fin (K + 1)) (k l : ℕ),
      extendEndpoints n τ m.castSucc ≤ k → k < l → l ≤ extendEndpoints n τ m.succ →
        P.real {ω | t < segmentCdfDeviation (fun i ↦ X i ω) (F_seg m) k l} ≤
          C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ))) :
    P.real {ω | t < maxSegmentDeviation (fun i ↦ X i ω) τ F_seg} ≤
      (n : ℝ) ^ 2 * C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)) := by
  let I := subblockTripleFinset n K τ
  have hset : {ω | t < maxSegmentDeviation (fun i ↦ X i ω) τ F_seg} =
      ⋃ p ∈ I, {ω | t < segmentCdfDeviation (fun i ↦ X i ω) (F_seg p.1) p.2.1 p.2.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lt_maxSegmentDeviation_iff _ _ _ ht.le, I,
      subblockTripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, k, l, hk, hkl, hl, hdev⟩
      have hl_le_n : l ≤ n := hl.trans (extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ)
      exact ⟨(m, k, l), ⟨⟨by dsimp; omega, ⟨by dsimp; omega, hl_le_n⟩⟩, hk, hkl, hl⟩, hdev⟩
    · rintro ⟨⟨m, k, l⟩, ⟨_, hk, hkl, hl⟩, hdev⟩
      exact ⟨m, k, l, hk, hkl, hl, hdev⟩
  obtain ⟨p₀, hp₀⟩ := subblockTripleFinset_nonempty hn hτ
  have hp₀_mem := hp₀
  dsimp only [I, subblockTripleFinset] at hp₀_mem
  rw [Finset.mem_filter] at hp₀_mem
  have hconst_nn : 0 ≤ C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)) :=
    measureReal_nonneg.trans (htail p₀.1 p₀.2.1 p₀.2.2 hp₀_mem.2.1 hp₀_mem.2.2.1 hp₀_mem.2.2.2)
  have hcard : (I.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast card_subblockTripleFinset_le hτ
  calc P.real {ω | t < maxSegmentDeviation (fun i ↦ X i ω) τ F_seg}
      = P.real (⋃ p ∈ I,
          {ω | t < segmentCdfDeviation (fun i ↦ X i ω) (F_seg p.1) p.2.1 p.2.2}) := by
        rw [hset]
    _ ≤ ∑ p ∈ I,
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X i ω) (F_seg p.1) p.2.1 p.2.2} :=
        measureReal_biUnion_finset_le I _
    _ ≤ ∑ _p ∈ I, (C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ))) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        dsimp only [I, subblockTripleFinset] at hp
        rw [Finset.mem_filter] at hp
        exact htail p.1 p.2.1 p.2.2 hp.2.1 hp.2.2.1 hp.2.2.2
    _ = (I.card : ℝ) * (C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ))) := by simp
    _ ≤ (n : ℝ) ^ 2 * (C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard hconst_nn
    _ = (n : ℝ) ^ 2 * C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)) := by ring

/-- Scaled union-bound tail control for `maxSegmentDeviation` at multiples of `segmentRateScale`:
for every `ε > 0`, there exists `κd > 0` such that eventually
`((K n : ℝ) + 1) * P.real {ω | κd * segmentRateScale K n < maxSegmentDeviation ...} ≤ ε`. -/
theorem eventually_mul_prob_maxSegmentDeviation_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κd : ℝ, 0 < κd ∧ ∀ᶠ n in atTop,
      ((K n : ℝ) + 1) *
        P.real {ω | κd * segmentRateScale K n <
          maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))} ≤ ε := by
  let M : ℕ := max 1 (⌈C₁ / ε⌉₊ + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_gt : C₁ / ε < (M : ℝ) := by
    have hceil : C₁ / ε ≤ (⌈C₁ / ε⌉₊ : ℝ) := Nat.le_ceil (C₁ / ε)
    have hcast : ((⌈C₁ / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
    push_cast at hcast
    linarith
  let κd : ℝ := (1 + (M : ℝ)) / (8 * C₂)
  have hκd_pos : 0 < κd := by positivity
  refine ⟨κd, hκd_pos, ?_⟩
  filter_upwards [hgap.eventually (Filter.eventually_ge_atTop 2)] with n hgap_n
  have hgap1 : 1 ≤ minSegmentGap n (τ n) := by omega
  obtain ⟨_, _, hτ_mem⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap hgap1
  have hn2 : 2 ≤ n := by
    have hle := minSegmentGap_le_sub n (τ n) 0
    have hl := extendEndpoints_le_of_mem_strictChangePointFinset hτ_mem (0 : Fin (K n + 1)).succ
    omega
  have ht_pos : 0 < κd * segmentRateScale K n := mul_pos hκd_pos (segmentRateScale_pos K hn2)
  have hub := maxSegmentDeviation_tail_of_subblockTail hn2 hτ_mem (fun i ↦ X n i)
    (fun m ↦ cdf (π n m)) ht_pos
    (fun m k l hk hkl hl ↦ htail n hn2 hτ_mem m k l hk hkl hl ht_pos)
  set B : ℝ := ((K n : ℝ) + 1) * (n : ℝ) ^ 2
  have hB2 : (2 : ℝ) ≤ B := by
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hK_nn : (0 : ℝ) ≤ (K n : ℝ) := Nat.cast_nonneg (K n)
    dsimp only [B]
    nlinarith
  have hB_pos : 0 < B := by linarith
  have hexp_eq : Real.exp (-C₂ * (κd * segmentRateScale K n) / Real.log (n : ℝ)) =
      B ^ (-(1 + (M : ℝ))) := by
    have hdiv : -C₂ * (κd * segmentRateScale K n) / Real.log (n : ℝ) =
        -(C₂ * κd) * (segmentRateScale K n / Real.log (n : ℝ)) := by ring
    rw [hdiv, segmentRateScale_div_log K hn2, Real.rpow_def_of_pos hB_pos]
    congr 1
    dsimp only [κd, B]
    have hC2_ne : C₂ ≠ 0 := hC₂.ne'
    field_simp
  have hrpow_combine : B * B ^ (-(1 + (M : ℝ))) = B ^ (-(M : ℝ)) := by
    calc B * B ^ (-(1 + (M : ℝ)))
        = B ^ (1 : ℝ) * B ^ (-(1 + (M : ℝ))) := by rw [Real.rpow_one]
      _ = B ^ ((1 : ℝ) + -(1 + (M : ℝ))) := (Real.rpow_add hB_pos _ _).symm
      _ = B ^ (-(M : ℝ)) := by ring_nf
  have hrpow_le : B ^ (-(M : ℝ)) ≤ (M : ℝ)⁻¹ := by
    have h1 : B ^ (-(M : ℝ)) ≤ (2 : ℝ) ^ (-(M : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two hB2 (by linarith)
    have h2 : (2 : ℝ) ^ (-(M : ℝ)) = ((2 : ℝ) ^ M)⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have h3 : ((2 : ℝ) ^ M)⁻¹ ≤ (M : ℝ)⁻¹ := by
      have hpow : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      exact inv_anti₀ hM_pos hpow
    exact h1.trans (h2 ▸ h3)
  calc ((K n : ℝ) + 1) *
        P.real {ω | κd * segmentRateScale K n <
          maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))}
      ≤ ((K n : ℝ) + 1) *
          ((n : ℝ) ^ 2 * C₁ * Real.exp (-C₂ * (κd * segmentRateScale K n) / Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hub (by positivity)
    _ = C₁ * (B * B ^ (-(1 + (M : ℝ)))) := by rw [hexp_eq]; dsimp only [B]; ring
    _ = C₁ * B ^ (-(M : ℝ)) := by rw [hrpow_combine]
    _ ≤ C₁ * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hrpow_le hC₁.le
    _ ≤ ε := by
        have hmul : C₁ < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
        rw [mul_inv_le_iff₀ hM_pos]
        linarith

/-- `maxSegmentDeviation` is `𝒪_p(segmentRateScale K, K + 1)` under a uniform subblock exponential
tail bound and diverging minimum segment gap. -/
theorem isOrderInProb_maxSegmentDeviation_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop) :
    IsOrderInProb (fun _ ↦ P)
      (fun n ω ↦ maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m)))
      (segmentRateScale K) (fun n ↦ (K n : ℝ) + 1) := by
  intro ε hε
  obtain ⟨κd, hκd_pos, hev⟩ :=
    eventually_mul_prob_maxSegmentDeviation_gt_le hC₁ hC₂ htail hgap hε
  refine ⟨κd, hκd_pos, ?_⟩
  filter_upwards [hev] with n hn
  have hset : {ω | κd * segmentRateScale K n <
      |maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))|} =
      {ω | κd * segmentRateScale K n <
        maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))} := by
    ext ω
    simp [abs_of_nonneg (maxSegmentDeviation_nonneg _ _ _)]
  rwa [hset]

/-- For any positive threshold sequence `T n` dominating `segmentRateScale K n`,
`((K n : ℝ) + 1) * P.real {ω | T n < maxSegmentDeviation ...} → 0`. -/
theorem tendsto_mul_prob_maxSegmentDeviation_gt_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop)
    {T : ℕ → ℝ} (hT_pos : ∀ᶠ n in atTop, 0 < T n)
    (hT_rate : Tendsto (fun n ↦ segmentRateScale K n / T n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((K n : ℝ) + 1) *
      P.real {ω | T n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨κd, hκd_pos, hev_prob⟩ :=
    eventually_mul_prob_maxSegmentDeviation_gt_le hC₁ hC₂ htail hgap (half_pos hε)
  have hev_ratio : ∀ᶠ n in atTop, segmentRateScale K n / T n < κd⁻¹ :=
    hT_rate.eventually (gt_mem_nhds (inv_pos.mpr hκd_pos))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_prob.and (hT_pos.and hev_ratio))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hp_le, hTn_pos, hrat_lt⟩ := hN n hn
  have hsub : {ω | T n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))} ⊆
      {ω | κd * segmentRateScale K n <
        maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : segmentRateScale K n < κd⁻¹ * T n := (div_lt_iff₀ hTn_pos).mp hrat_lt
    have hlt : κd * segmentRateScale K n < T n := by
      calc κd * segmentRateScale K n
          < κd * (κd⁻¹ * T n) := mul_lt_mul_of_pos_left h1 hκd_pos
        _ = T n := mul_inv_cancel_left₀ hκd_pos.ne' (T n)
    exact hlt.trans hω
  have hK_nn : 0 ≤ (K n : ℝ) + 1 := by positivity
  have hterm_nn : 0 ≤ ((K n : ℝ) + 1) *
      P.real {ω | T n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))} :=
    mul_nonneg hK_nn measureReal_nonneg
  have hterm_le : ((K n : ℝ) + 1) *
      P.real {ω | T n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))} ≤
      ε / 2 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hK_nn).trans hp_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hterm_nn]
  linarith

/-- For any positive threshold sequence `T n` dominating `segmentRateScale K n`,
`P.real {ω | T n < maxSegmentDeviation ...} → 0`. -/
theorem tendsto_prob_maxSegmentDeviation_gt_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop)
    {T : ℕ → ℝ} (hT_pos : ∀ᶠ n in atTop, 0 < T n)
    (hT_rate : Tendsto (fun n ↦ segmentRateScale K n / T n) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      P.real {ω | T n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))})
      atTop (𝓝 0) := by
  have hmul := tendsto_mul_prob_maxSegmentDeviation_gt_of_subblockTail hC₁ hC₂ htail hgap hT_pos
    hT_rate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  have h1_le : (1 : ℝ) ≤ (K n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (K n)]
  nlinarith [measureReal_nonneg (μ := P)
    (s := {ω | T n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))})]

end MaxSegmentDeviationUnionBound

/-! ### 3. Within-Segment Refinement Bridge -/

section WithinSegmentRefinementBridge

/-- Subdividing a true segment `[extendEndpoints n τ s.castSucc, extendEndpoints n τ s.succ)` by
any monotone interior tuple `τ' : Fin L → ℕ` never increases the clustering variance. -/
theorem betweenClusterVar_extendSegmentEndpoints_sub_nonpos {n K L : ℕ} (x : Fin n → ℝ)
    (τ : Fin K → ℕ) (s : Fin (K + 1)) {τ' : Fin L → ℕ}
    (hab : extendEndpoints n τ s.castSucc ≤ extendEndpoints n τ s.succ)
    (hmono' : Monotone τ')
    (hmem' : ∀ j, extendEndpoints n τ s.castSucc ≤ τ' j ∧ τ' j ≤ extendEndpoints n τ s.succ) :
    betweenClusterVar x
        (extendSegmentEndpoints (extendEndpoints n τ s.castSucc)
          (extendEndpoints n τ s.succ) τ') -
      singleSegmentVar x (extendEndpoints n τ s.castSucc) (extendEndpoints n τ s.succ) ≤ 0 := by
  have hle := betweenClusterVar_le_singleSegmentVar x
    (monotone_extendSegmentEndpoints hab hmono' hmem')
    (extendSegmentEndpoints_zero _ _ τ') (extendSegmentEndpoints_last _ _ τ')
  linarith

/-- Lower bound `-((L + 1 : ℕ) : ℝ) * maxSegmentDeviation x τ F_seg` on the within-segment
subdivision variance difference. -/
theorem betweenClusterVar_extendSegmentEndpoints_sub_ge_neg_mul_maxSegmentDeviation
    {n K L : ℕ} (x : Fin n → ℝ) (τ : Fin K → ℕ) (F_seg : Fin (K + 1) → ℝ → ℝ)
    (s : Fin (K + 1)) {τ' : Fin L → ℕ}
    (hab : extendEndpoints n τ s.castSucc ≤ extendEndpoints n τ s.succ)
    (hmono' : Monotone τ')
    (hmem' : ∀ j, extendEndpoints n τ s.castSucc ≤ τ' j ∧ τ' j ≤ extendEndpoints n τ s.succ) :
    -((L + 1 : ℕ) : ℝ) * maxSegmentDeviation x τ F_seg ≤
      betweenClusterVar x
          (extendSegmentEndpoints (extendEndpoints n τ s.castSucc)
            (extendEndpoints n τ s.succ) τ') -
        singleSegmentVar x (extendEndpoints n τ s.castSucc) (extendEndpoints n τ s.succ) := by
  let a := extendEndpoints n τ s.castSucc
  let b := extendEndpoints n τ s.succ
  let t := extendSegmentEndpoints a b τ'
  have ht_mono : Monotone t := monotone_extendSegmentEndpoints hab hmono' hmem'
  have hdrop := singleSegmentVar_sub_betweenClusterVar_le_sum_deviation x (F_seg s) ht_mono
    (extendSegmentEndpoints_zero a b τ') (extendSegmentEndpoints_last a b τ')
  have hsum_le : ∑ j : Fin (L + 1), segmentCdfDeviation x (F_seg s) (t j.castSucc) (t j.succ) ≤
      ((L + 1 : ℕ) : ℝ) * maxSegmentDeviation x τ F_seg := by
    calc ∑ j : Fin (L + 1), segmentCdfDeviation x (F_seg s) (t j.castSucc) (t j.succ)
        ≤ ∑ _j : Fin (L + 1), maxSegmentDeviation x τ F_seg :=
          Finset.sum_le_sum fun j _ ↦
            segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg s
              (by simpa [t, a] using ht_mono (Fin.zero_le j.castSucc))
              (ht_mono j.castSucc_le_succ)
              (by simpa [t, b] using ht_mono (Fin.le_last j.succ))
      _ = ((L + 1 : ℕ) : ℝ) * maxSegmentDeviation x τ F_seg := by simp
  linarith

/-- Inserting `L` monotone points `τ'` inside segment `s` of `τ` never increases
`clusterVarRisk x`. -/
theorem clusterVarRisk_insertSegmentPoints_sub_nonpos {n K L : ℕ} (x : Fin n → ℝ)
    (τ : Fin K → ℕ) (s : Fin (K + 1)) {τ' : Fin L → ℕ}
    (hab : extendEndpoints n τ s.castSucc ≤ extendEndpoints n τ s.succ)
    (hmono' : Monotone τ')
    (hmem' : ∀ j, extendEndpoints n τ s.castSucc ≤ τ' j ∧ τ' j ≤ extendEndpoints n τ s.succ) :
    clusterVarRisk x (insertSegmentPoints τ s τ') - clusterVarRisk x τ ≤ 0 := by
  rw [clusterVarRisk_insertSegmentPoints_sub]
  exact betweenClusterVar_extendSegmentEndpoints_sub_nonpos x τ s hab hmono' hmem'

/-- Lower bound `-((L + 1 : ℕ) : ℝ) * maxSegmentDeviation x τ F_seg` on the risk change when
inserting `L` monotone points `τ'` inside segment `s` of `τ`. -/
theorem clusterVarRisk_insertSegmentPoints_sub_ge_neg_mul_maxSegmentDeviation
    {n K L : ℕ} (x : Fin n → ℝ) (τ : Fin K → ℕ) (F_seg : Fin (K + 1) → ℝ → ℝ)
    (s : Fin (K + 1)) {τ' : Fin L → ℕ}
    (hab : extendEndpoints n τ s.castSucc ≤ extendEndpoints n τ s.succ)
    (hmono' : Monotone τ')
    (hmem' : ∀ j, extendEndpoints n τ s.castSucc ≤ τ' j ∧ τ' j ≤ extendEndpoints n τ s.succ) :
    -((L + 1 : ℕ) : ℝ) * maxSegmentDeviation x τ F_seg ≤
      clusterVarRisk x (insertSegmentPoints τ s τ') - clusterVarRisk x τ := by
  rw [clusterVarRisk_insertSegmentPoints_sub]
  exact betweenClusterVar_extendSegmentEndpoints_sub_ge_neg_mul_maxSegmentDeviation
    x τ F_seg s hab hmono' hmem'

/-- Within-segment subdivision variance difference is
`𝒪_p((L + 1) * segmentRateScale K, K + 1)`. -/
theorem isOrderInProb_betweenClusterVar_sub_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop)
    {L : ℕ} (s : ∀ n, Fin (K n + 1)) (τ' : ℕ → Fin L → ℕ)
    (hmono' : ∀ n, Monotone (τ' n))
    (hmem' : ∀ n j,
      extendEndpoints n (τ n) (s n).castSucc ≤ τ' n j ∧
        τ' n j ≤ extendEndpoints n (τ n) (s n).succ) :
    IsOrderInProb (fun _ ↦ P)
      (fun n ω ↦
        betweenClusterVar (fun i ↦ X n i ω)
            (extendSegmentEndpoints (extendEndpoints n (τ n) (s n).castSucc)
              (extendEndpoints n (τ n) (s n).succ) (τ' n)) -
          singleSegmentVar (fun i ↦ X n i ω)
            (extendEndpoints n (τ n) (s n).castSucc) (extendEndpoints n (τ n) (s n).succ))
      (fun n ↦ ((L + 1 : ℕ) : ℝ) * segmentRateScale K n) (fun n ↦ (K n : ℝ) + 1) := by
  intro ε hε
  obtain ⟨κd, hκd_pos, hev⟩ :=
    eventually_mul_prob_maxSegmentDeviation_gt_le hC₁ hC₂ htail hgap hε
  refine ⟨κd, hκd_pos, ?_⟩
  have hL_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  filter_upwards [hev, hgap.eventually (Filter.eventually_ge_atTop 1)] with n hn hgap1
  have hab : extendEndpoints n (τ n) (s n).castSucc ≤ extendEndpoints n (τ n) (s n).succ := by
    have h := hgap1.trans (minSegmentGap_le_sub n (τ n) (s n))
    omega
  have hsub : {ω | κd * (((L + 1 : ℕ) : ℝ) * segmentRateScale K n) <
      |betweenClusterVar (fun i ↦ X n i ω)
          (extendSegmentEndpoints (extendEndpoints n (τ n) (s n).castSucc)
            (extendEndpoints n (τ n) (s n).succ) (τ' n)) -
        singleSegmentVar (fun i ↦ X n i ω)
          (extendEndpoints n (τ n) (s n).castSucc) (extendEndpoints n (τ n) (s n).succ)|} ⊆
      {ω | κd * segmentRateScale K n <
        maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hup := betweenClusterVar_extendSegmentEndpoints_sub_nonpos (fun i ↦ X n i ω)
      (τ n) (s n) hab (hmono' n) (hmem' n)
    have hlo := betweenClusterVar_extendSegmentEndpoints_sub_ge_neg_mul_maxSegmentDeviation
      (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m)) (s n) hab (hmono' n) (hmem' n)
    have habs_le : |betweenClusterVar (fun i ↦ X n i ω)
          (extendSegmentEndpoints (extendEndpoints n (τ n) (s n).castSucc)
            (extendEndpoints n (τ n) (s n).succ) (τ' n)) -
        singleSegmentVar (fun i ↦ X n i ω)
          (extendEndpoints n (τ n) (s n).castSucc) (extendEndpoints n (τ n) (s n).succ)| ≤
        ((L + 1 : ℕ) : ℝ) *
          maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m)) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul_lt : ((L + 1 : ℕ) : ℝ) * (κd * segmentRateScale K n) <
        ((L + 1 : ℕ) : ℝ) *
          maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m)) := by
      linarith [show κd * (((L + 1 : ℕ) : ℝ) * segmentRateScale K n) =
        ((L + 1 : ℕ) : ℝ) * (κd * segmentRateScale K n) by ring]
    exact lt_of_mul_lt_mul_left hmul_lt hL_pos.le
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans hn

/-- Inserting `L` monotone points `τ' n` inside segment `s n` of `τ n` produces a risk change that
is `𝒪_p((L + 1) * segmentRateScale K, K + 1)`. -/
theorem isOrderInProb_insertSegmentPoints_sub_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop)
    {L : ℕ} (s : ∀ n, Fin (K n + 1)) (τ' : ℕ → Fin L → ℕ)
    (hmono' : ∀ n, Monotone (τ' n))
    (hmem' : ∀ n j,
      extendEndpoints n (τ n) (s n).castSucc ≤ τ' n j ∧
        τ' n j ≤ extendEndpoints n (τ n) (s n).succ) :
    IsOrderInProb (fun _ ↦ P)
      (fun n ω ↦
        clusterVarRisk (fun i ↦ X n i ω) (insertSegmentPoints (τ n) (s n) (τ' n)) -
          clusterVarRisk (fun i ↦ X n i ω) (τ n))
      (fun n ↦ ((L + 1 : ℕ) : ℝ) * segmentRateScale K n) (fun n ↦ (K n : ℝ) + 1) := by
  have h := isOrderInProb_betweenClusterVar_sub_of_subblockTail hC₁ hC₂ htail hgap s τ' hmono' hmem'
  intro ε hε
  obtain ⟨κd, hκd_pos, hev⟩ := h ε hε
  refine ⟨κd, hκd_pos, ?_⟩
  filter_upwards [hev] with _ hn
  simpa [clusterVarRisk_insertSegmentPoints_sub] using hn

end WithinSegmentRefinementBridge

/-! ### 4. Uniform Empirical-to-Population CDF Convergence in Probability -/

section UniformEmpiricalCdfConvergence

private lemma measurable_iSup_abs_segmentEmpiricalCdf_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (Xn : Fin n → Ω → ℝ) (hXn : ∀ i : Fin n, Measurable (Xn i))
    (F : Measure ℝ) :
    Measurable (fun ω : Ω ↦
      ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ Xn i ω) 0 n u - cdf F u|) := by
  let Y : Ω → ℕ → ℝ := fun ω k ↦ if hk : k < n then Xn ⟨k, hk⟩ ω else 0
  have hY_meas : Measurable Y := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    dsimp only [Y]
    split_ifs with hk
    · exact hXn ⟨k, hk⟩
    · exact measurable_const
  have hfn_eq : (fun ω : Ω ↦ ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ Xn i ω) 0 n u - cdf F u|) =
      fun ω ↦ (n : ℝ)⁻¹ * ratCdfSumDiscrepancy n (Y ω) F := by
    ext ω
    have hsub_eq : (fun i : Fin n ↦ Y ω i.1) = (fun i : Fin n ↦ Xn i ω) := by
      ext i
      dsimp only [Y]
      rw [dite_eq_left i.2]
    have hks : (⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ Xn i ω) 0 n u - cdf F u|) =
        kolmogorovSmirnovDist
          (empiricalMeasureOfFintype (fun i : Fin n ↦ Y ω i.1) : Measure ℝ) F := by
      rw [hsub_eq]
      simp_rw [segmentEmpiricalCdf_zero_full, empiricalCdfOfFintype_def]
      rfl
    have hnne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos n)).ne'
    rw [hks, ← mul_kolmogorovSmirnovDist_eq_ratCdfSumDiscrepancy n (Y ω) F,
      inv_mul_cancel_left₀ hnne]
  rw [hfn_eq]
  exact measurable_const.mul ((measurable_ratCdfSumDiscrepancy n F).comp hY_meas)

private lemma bddAbove_abs_segmentEmpiricalCdf_sub_cdf {n : ℕ} (x : Fin n → ℝ) (F : Measure ℝ) :
    BddAbove (Set.range fun u : ℝ ↦ |segmentEmpiricalCdf x 0 n u - cdf F u|) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 := segmentEmpiricalCdf_nonneg x 0 n u
  have h2 := segmentEmpiricalCdf_le_one x (k := 0) (le_rfl : n ≤ n) u
  have h3 := cdf_nonneg F u
  have h4 := cdf_le_one F u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Under `IsConsistentChangeGrid`, the full-sample uniform Kolmogorov–Smirnov discrepancy
`⨆ u : ℝ, |F̂_n(u) - cdf F u|` converges to `0` in `P`-probability. -/
theorem tendsto_prob_iSup_abs_segmentEmpiricalCdf_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    (hcons : IsConsistentChangeGrid P K τ X π F)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε <
        ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n u - cdf F u|})
      atTop (𝓝 0) := by
  let D : ℕ → Ω → ℝ := fun n ω ↦
    ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n u - cdf F u|
  have hD_meas (m : ℕ) : Measurable (D (m + 1)) :=
    measurable_iSup_abs_segmentEmpiricalCdf_sub_cdf (X (m + 1)) (hX_meas (m + 1)) F
  let A : ℕ → Set Ω := fun N ↦ ⋃ k : ℕ, {ω | ε < D (N + k + 1) ω}
  have hA_meas (N : ℕ) : MeasurableSet (A N) :=
    MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const (hD_meas (N + k))
  have hA_anti : Antitone A := by
    intro N₁ N₂ hN ω hω
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨k, hk⟩ := hω
    exact ⟨(N₂ - N₁) + k, by rwa [show N₁ + ((N₂ - N₁) + k) + 1 = N₂ + k + 1 by omega]⟩
  have hfinite : P (A 0) ≠ ⊤ := measure_ne_top P _
  have hinter_null : P (⋂ N : ℕ, A N) = 0 := by
    have hsub : (⋂ N : ℕ, A N) ⊆
        {ω | ¬ TendstoUniformly
          (fun n u ↦ segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n u) (cdf F) atTop} := by
      intro ω hω hunif
      rw [Metric.tendstoUniformly_iff] at hunif
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
      have hmem : ω ∈ A N := Set.mem_iInter.mp hω N
      simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
      obtain ⟨k, hk⟩ := hmem
      have hsup_le : D (N + k + 1) ω ≤ ε / 2 := by
        dsimp only [D]
        refine ciSup_le fun u ↦ ?_
        have hdist := hN (N + k + 1) (by omega) u
        rw [Real.dist_eq, abs_sub_comm] at hdist
        exact hdist.le
      linarith
    exact measure_mono_null hsub (ae_iff.mp hcons.2.2.1)
  have htend_A : Tendsto (fun N ↦ P.real (A N)) atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun N ↦ (hA_meas N).nullMeasurableSet) hA_anti ⟨0, hfinite⟩
    rw [hinter_null] at ht
    have hcomp : Tendsto (fun N ↦ (P (A N)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal (by simp)).comp ht
    simpa [Measure.real] using hcomp
  have htend_shift : Tendsto (fun n : ℕ ↦ P.real (A (n - 1))) atTop (𝓝 0) :=
    htend_A.comp (tendsto_sub_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_shift
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hsub : {ω | ε < D n ω} ⊆ A (n - 1) := by
    intro ω hω
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    exact ⟨0, by rwa [show n - 1 + 0 + 1 = n by omega]⟩
  exact measureReal_mono hsub

/-- Under `IsConsistentChangeGrid`, the `[0, 1]`-restricted Kolmogorov–Smirnov discrepancy
`⨆ v : Set.Icc (0 : ℝ) 1, |F̂_n(v) - cdf F v|` converges to `0` in `P`-probability. -/
theorem tendsto_prob_iSup_Icc_abs_segmentEmpiricalCdf_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    (hcons : IsConsistentChangeGrid P K τ X π F)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε <
        ⨆ v : Set.Icc (0 : ℝ) 1, |segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n (v : ℝ) -
          cdf F (v : ℝ)|})
      atTop (𝓝 0) := by
  have hfull := tendsto_prob_iSup_abs_segmentEmpiricalCdf_sub_cdf hX_meas hcons hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfull
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
  have hle : (⨆ v : Set.Icc (0 : ℝ) 1,
        |segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n (v : ℝ) - cdf F (v : ℝ)|) ≤
      ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n u - cdf F u| := by
    have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
    exact ciSup_le fun v ↦
      le_ciSup (f := fun u : ℝ ↦ |segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n u - cdf F u|)
        (bddAbove_abs_segmentEmpiricalCdf_sub_cdf (fun i ↦ X n i ω) F) (v : ℝ)
  exact lt_of_lt_of_le hω hle

end UniformEmpiricalCdfConvergence

/-! ### 5. Main Change-Point Localization and Recovery Consistency Theorems -/

section ConsistencyTransfer

private def HasSubblockTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℕ → ℕ) (τ : ∀ n, Fin (K n) → ℕ) (X : ∀ n, Fin n → Ω → ℝ)
    (π : ∀ n, Fin (K n + 1) → Measure ℝ) (C₁ C₂ : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
    ∀ (m : Fin (K n + 1)) (k l : ℕ),
      extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
      ∀ {t : ℝ}, 0 < t →
        P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
          C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ))

private lemma measurable_segmentCdfDeviation {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Xn : Fin n → Ω → ℝ) (hXn : ∀ i : Fin n, Measurable (Xn i)) (Fm : ℝ → ℝ)
    (hFm : Measurable Fm) (k l : ℕ) :
    Measurable (fun ω : Ω ↦ segmentCdfDeviation (fun i ↦ Xn i ω) Fm k l) := by
  simp_rw [segmentCdfDeviation_def]
  refine measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
  refine (Measurable.sub ?_ (hFm.comp (hXn j))).pow_const 2
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  have hset : MeasurableSet {ω : Ω | Xn i ω ≤ Xn j ω} := measurableSet_le (hXn i) (hXn j)
  have hfn : (fun ω : Ω ↦ if Xn i ω ≤ Xn j ω then (1 : ℝ) else 0) =
      {ω : Ω | Xn i ω ≤ Xn j ω}.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h : Xn i ω ≤ Xn j ω <;> simp [h]
  rw [hfn]
  exact measurable_const.indicator hset

private lemma measurableSet_lt_maxSegmentDeviation {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (Xn : Fin n → Ω → ℝ) (hXn : ∀ i : Fin n, Measurable (Xn i)) {τ : Fin K → ℕ}
    (hτ : τ ∈ strictChangePointFinset n K) (π : Fin (K + 1) → Measure ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    MeasurableSet {ω : Ω | B < maxSegmentDeviation (fun i ↦ Xn i ω) τ (fun m ↦ cdf (π m))} := by
  have hset : {ω : Ω | B < maxSegmentDeviation (fun i ↦ Xn i ω) τ (fun m ↦ cdf (π m))} =
      ⋃ p ∈ subblockTripleFinset n K τ,
        {ω : Ω | B < segmentCdfDeviation (fun i ↦ Xn i ω) (cdf (π p.1)) p.2.1 p.2.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lt_maxSegmentDeviation_iff _ _ _ hB,
      subblockTripleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, k, l, hk, hkl, hl, hdev⟩
      have hl_le : l ≤ n := hl.trans (extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ)
      exact ⟨(m, k, l), ⟨⟨by dsimp; omega, ⟨by dsimp; omega, hl_le⟩⟩, hk, hkl, hl⟩, hdev⟩
    · rintro ⟨⟨m, k, l⟩, ⟨_, hk, hkl, hl⟩, hdev⟩
      exact ⟨m, k, l, hk, hkl, hl, hdev⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun p _ ↦ measurableSet_lt measurable_const
    (measurable_segmentCdfDeviation Xn hXn (cdf (π p.1)) (cdf (π p.1)).mono.measurable p.2.1 p.2.2)

private lemma tendsto_probReal_of_compl_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B G : ℕ → Set Ω}
    (hB_meas : ∀ᶠ n in atTop, MeasurableSet (B n))
    (hB_tendsto : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, (B n)ᶜ ⊆ G n) :
    Tendsto (fun n ↦ P.real (G n)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n ↦ 1 - P.real (B n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hB_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hB_meas, hsub] with n hBm hsubn
  rw [← probReal_compl_eq_one_sub hBm]
  exact measureReal_mono hsubn

private lemma emp_sq_cdf_ge_half_etaMin {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {μ₁ μ₂ F : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure F] {ηMin : ℝ} (hη : 0 < ηMin)
    (hcont₁ : Continuous (cdf μ₁)) (hcont₂ : Continuous (cdf μ₂))
    (hμ₁ : μ₁ (Set.Icc (0 : ℝ) 1) = 1) (hμ₂ : μ₂ (Set.Icc (0 : ℝ) 1) = 1)
    (hF : F (Set.Icc (0 : ℝ) 1) = 1)
    (hjump : ηMin ≤ adjacentCdfSqDist μ₁ μ₂ F)
    (hks : (⨆ u : ℝ, |segmentEmpiricalCdf x 0 n u - cdf F u|) ≤ ηMin / 16) :
    ηMin / 2 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, (cdf μ₁ (x j) - cdf μ₂ (x j)) ^ 2 := by
  have hks_Icc : (⨆ v : Set.Icc (0 : ℝ) 1,
      |segmentEmpiricalCdf x 0 n (v : ℝ) - cdf F (v : ℝ)|) ≤ ηMin / 16 := by
    have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
    refine (ciSup_le fun v ↦ ?_).trans hks
    exact le_ciSup (f := fun u : ℝ ↦ |segmentEmpiricalCdf x 0 n u - cdf F u|)
      (bddAbove_abs_segmentEmpiricalCdf_sub_cdf x F) (v : ℝ)
  have hhelly := abs_empirical_sq_cdf_sub_adjacentCdfSqDist_le x hcont₁ hcont₂ hμ₁ hμ₂ hF
  have habs := (abs_sub_le_iff.mp hhelly).2
  have h4 : 4 * (⨆ v : Set.Icc (0 : ℝ) 1,
      |segmentEmpiricalCdf x 0 n (v : ℝ) - cdf F (v : ℝ)|) ≤ 4 * (ηMin / 16) :=
    mul_le_mul_of_nonneg_left hks_Icc (by norm_num)
  have hsub_le : adjacentCdfSqDist μ₁ μ₂ F -
      (n : ℝ)⁻¹ * ∑ j : Fin n, (cdf μ₁ (x j) - cdf μ₂ (x j)) ^ 2 ≤ ηMin / 4 := by
    linarith [habs, h4]
  have h_emp_ge : adjacentCdfSqDist μ₁ μ₂ F - ηMin / 4 ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, (cdf μ₁ (x j) - cdf μ₂ (x j)) ^ 2 :=
    sub_le_comm.mp hsub_le
  exact (by linarith [hη, hjump] : ηMin / 2 ≤ adjacentCdfSqDist μ₁ μ₂ F - ηMin / 4).trans h_emp_ge

/-- Change-point localization consistency: if `δ n` grows faster than
`((K n + 1) * segmentRateScale K n)` and slower than `minSegmentGap n (τ n)`, then
`P.real {ω | optimalChangePoints (fun i ↦ X n i ω) (K n) ∈ changePointBall n (τ n) (δ n)} → 1`. -/
theorem tendsto_prob_localization_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ} {ηMin : ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    (hπ_prob : ∀ n (m : Fin (K n + 1)), IsProbabilityMeasure (π n m))
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ n in atTop, 0 < δ n)
    (hδ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n / δ n) atTop (𝓝 0))
    (hδ_upper : Tendsto (fun n ↦ δ n / (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | optimalChangePoints (fun i ↦ X n i ω) (K n) ∈
        changePointBall n (τ n) (δ n)})
      atTop (𝓝 1) := by
  have hF_prob : IsProbabilityMeasure F := hcons.1
  have hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop := hcons.2.1
  have hη_pos : 0 < ηMin := hident.1
  let B : ℕ → ℝ := fun n ↦ (ηMin / 32) * δ n / ((2 * K n + 7 : ℕ) : ℝ)
  have hB_pos : ∀ᶠ n in atTop, 0 < B n := by
    filter_upwards [hδ_pos] with n hδn; dsimp only [B]; positivity
  have hB_rate : Tendsto (fun n ↦ segmentRateScale K n / B n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hδ_lower.const_mul (224 / ηMin)) ?_ ?_
    · filter_upwards [hB_pos, Filter.eventually_ge_atTop 2] with n hBn hn2
      exact div_nonneg (segmentRateScale_nonneg K hn2) hBn.le
    · filter_upwards [hδ_pos, Filter.eventually_ge_atTop 2] with n hδn hn2
      have hscale_nn := segmentRateScale_nonneg K hn2
      have hcoef_le : ((2 * K n + 7 : ℕ) : ℝ) ≤ 7 * ((K n : ℝ) + 1) := by push_cast; linarith
      have hdiv_eq : segmentRateScale K n / B n =
          (32 / ηMin) * (((2 * K n + 7 : ℕ) : ℝ) * segmentRateScale K n / δ n) := by
        dsimp only [B]
        have hη_ne : ηMin ≠ 0 := hη_pos.ne'
        have hδ_ne : δ n ≠ 0 := hδn.ne'
        have hk_ne : ((2 * K n + 7 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hdiv_eq]
      have hmul_le : ((2 * K n + 7 : ℕ) : ℝ) * segmentRateScale K n / δ n ≤
          7 * (((K n : ℝ) + 1) * segmentRateScale K n / δ n) := by
        calc ((2 * K n + 7 : ℕ) : ℝ) * segmentRateScale K n / δ n
            ≤ (7 * ((K n : ℝ) + 1)) * segmentRateScale K n / δ n :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hscale_nn) hδn.le
          _ = 7 * (((K n : ℝ) + 1) * segmentRateScale K n / δ n) := by ring
      have h32 : 0 ≤ (32 / ηMin : ℝ) := by positivity
      calc (32 / ηMin) * (((2 * K n + 7 : ℕ) : ℝ) * segmentRateScale K n / δ n)
          ≤ (32 / ηMin) * (7 * (((K n : ℝ) + 1) * segmentRateScale K n / δ n)) :=
            mul_le_mul_of_nonneg_left hmul_le h32
        _ = (224 / ηMin) * (((K n : ℝ) + 1) * segmentRateScale K n / δ n) := by ring
  let BadDev : ℕ → Set Ω := fun n ↦
    {ω | B n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))}
  let BadKS : ℕ → Set Ω := fun n ↦
    {ω | ηMin / 16 < ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n u - cdf F u|}
  let Bad : ℕ → Set Ω := fun n ↦ BadDev n ∪ BadKS n
  have hBad_tendsto : Tendsto (fun n ↦ P.real (Bad n)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ P.real (BadDev n) + P.real (BadKS n)) atTop (𝓝 0) := by
      simpa using (tendsto_prob_maxSegmentDeviation_gt_of_subblockTail hC₁ hC₂ htail hgap hB_pos
        hB_rate).add (tendsto_prob_iSup_abs_segmentEmpiricalCdf_sub_cdf hX_meas hcons
          (by positivity : 0 < ηMin / 16))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_union_le _ _)
  have hBad_meas : ∀ᶠ n in atTop, MeasurableSet (Bad n) := by
    filter_upwards [hB_pos, hgap.eventually (Filter.eventually_ge_atTop 1),
      Filter.eventually_ge_atTop 1] with n hBn hgap1 hn1
    have : NeZero n := ⟨by omega⟩
    obtain ⟨_, _, hτ_mem⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap hgap1
    exact (measurableSet_lt_maxSegmentDeviation (X n) (hX_meas n) hτ_mem (π n) hBn.le).union
      (measurableSet_lt measurable_const
        (measurable_iSup_abs_segmentEmpiricalCdf_sub_cdf (X n) (hX_meas n) F))
  have hev_δ2 : ∀ᶠ n in atTop, 2 ≤ δ n := by
    let c : ℝ := 4 * Real.log 4 * Real.log 2
    have hc : 0 < c := mul_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
      (Real.log_pos (by norm_num))
    filter_upwards [hδ_pos, Filter.eventually_ge_atTop 2,
      hδ_lower.eventually (gt_mem_nhds hc)] with n hδn hn2 hrat
    have hbase4 : (4 : ℝ) ≤ ((K n : ℝ) + 1) * (n : ℝ) ^ 2 := by
      have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hK_nn : (0 : ℝ) ≤ (K n : ℝ) := Nat.cast_nonneg (K n)
      nlinarith
    have hlog_base : Real.log 4 ≤ Real.log (((K n : ℝ) + 1) * (n : ℝ) ^ 2) :=
      Real.log_le_log (by norm_num) hbase4
    have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have h1_le : (1 : ℝ) ≤ (K n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (K n)]
    have hrate_ge : 8 * Real.log 4 * Real.log 2 ≤ segmentRateScale K n := by
      rw [segmentRateScale_def]
      have h4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    have hlt_mul : ((K n : ℝ) + 1) * segmentRateScale K n < c * δ n :=
      (div_lt_iff₀ hδn).mp hrat
    dsimp only [c] at hlt_mul
    nlinarith
  have hsub : ∀ᶠ n in atTop, (Bad n)ᶜ ⊆
      {ω | optimalChangePoints (fun i ↦ X n i ω) (K n) ∈ changePointBall n (τ n) (δ n)} := by
    filter_upwards [hδ_pos, hev_δ2, hgap.eventually (Filter.eventually_ge_atTop 1),
      Filter.eventually_ge_atTop 1,
      hδ_upper.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with
      n hδn hδ2 hgap1 hn1 hup
    have : NeZero n := ⟨by omega⟩
    obtain ⟨hKn, _, hτ_mem⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap hgap1
    have hgap_pos : (0 : ℝ) < (minSegmentGap n (τ n) : ℝ) := by
      exact_mod_cast (by omega : 0 < minSegmentGap n (τ n))
    let d : ℕ := ⌊δ n⌋₊
    have hd_le_δ : (d : ℝ) ≤ δ n := Nat.floor_le hδn.le
    have hd_ge_half : δ n / 2 ≤ (d : ℝ) := by linarith [Nat.lt_floor_add_one (δ n)]
    have hd1 : 1 ≤ d := by have h2 : (2 : ℕ) ≤ d := Nat.le_floor hδ2; omega
    have h2d_lt_gap : 2 * (d : ℝ) < (minSegmentGap n (τ n) : ℝ) := by
      have h1 : δ n < (1 / 3 : ℝ) * (minSegmentGap n (τ n) : ℝ) := (div_lt_iff₀ hgap_pos).mp hup
      linarith
    have hd_gap : d ≤ minSegmentGap n (τ n) := by
      have hnat : 2 * d < minSegmentGap n (τ n) := by exact_mod_cast h2d_lt_gap
      omega
    intro ω hω
    rw [Set.mem_compl_iff] at hω
    simp only [Bad, BadDev, BadKS, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω
    obtain ⟨hdev_le, hks_le⟩ := hω
    let x : Fin n → ℝ := fun i ↦ X n i ω
    let τ' : Fin (K n) → ℕ := optimalChangePoints x (K n)
    have hτ'_spec := optimalChangePoints_spec x hKn
    by_contra hnot_ball
    simp only [Set.mem_ofPred_eq, mem_changePointBall_iff] at hnot_ball
    have hnot_ball_d : τ' ∉ changePointBall n (τ n) (d : ℝ) := by
      intro hmem_d
      rw [mem_changePointBall_iff] at hmem_d
      exact hnot_ball ⟨hmem_d.1, fun s ↦ (hmem_d.2 s).trans hd_le_δ⟩
    obtain ⟨r, hr_miss⟩ := mem_iUnion_missedChangePointSet_of_notMem_changePointBall
      hτ'_spec.1 hnot_ball_d hgap1 h2d_lt_gap
    have : IsProbabilityMeasure (π n r.castSucc) := hπ_prob n r.castSucc
    have : IsProbabilityMeasure (π n r.succ) := hπ_prob n r.succ
    have hsig := clusterVarRisk_sub_ge_signal_of_mem_missedChangePointSet x
      (fun m ↦ cdf (π n m)) hd1 hd_gap r hr_miss
    change _ ≤ clusterVarRisk x τ' - clusterVarRisk x (τ n) at hsig
    have hjmp := emp_sq_cdf_ge_half_etaMin x hη_pos (hident.2.2.1 n r.castSucc).1
      (hident.2.2.1 n r.succ).1 (hident.2.2.1 n r.castSucc).2 (hident.2.2.1 n r.succ).2
      hident.2.1 (hident.2.2.2.2 n r) hks_le
    have hsig_term : (ηMin / 16) * δ n ≤
        ((d : ℝ) / 4) * ((n : ℝ)⁻¹ * ∑ j : Fin n,
          (cdf (π n r.castSucc) (x j) - cdf (π n r.succ) (x j)) ^ 2) := by
      have hd4_ge : δ n / 8 ≤ (d : ℝ) / 4 := by linarith
      nlinarith
    have hdev_term : ((K n + K n + 7 : ℕ) : ℝ) *
        maxSegmentDeviation x (τ n) (fun m ↦ cdf (π n m)) ≤ (ηMin / 32) * δ n := by
      have hcoef_eq : ((K n + K n + 7 : ℕ) : ℝ) = ((2 * K n + 7 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K n + K n + 7 = 2 * K n + 7)
      have hk_pos : (0 : ℝ) < ((2 * K n + 7 : ℕ) : ℝ) := by positivity
      rw [hcoef_eq]
      calc ((2 * K n + 7 : ℕ) : ℝ) * maxSegmentDeviation x (τ n) (fun m ↦ cdf (π n m))
          ≤ ((2 * K n + 7 : ℕ) : ℝ) * B n := mul_le_mul_of_nonneg_left hdev_le hk_pos.le
        _ = (ηMin / 32) * δ n := by dsimp only [B]; exact mul_div_cancel₀ _ hk_pos.ne'
    have hrisk_le : clusterVarRisk x τ' ≤ clusterVarRisk x (τ n) := hτ'_spec.2 (τ n) hτ_mem
    nlinarith
  exact tendsto_probReal_of_compl_subset hBad_meas hBad_tendsto hsub

private lemma eventually_minimalRecovery_badSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ} {ηMin : ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    (hπ_prob : ∀ n (m : Fin (K n + 1)), IsProbabilityMeasure (π n m))
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (htail : HasSubblockTail P K τ X π C₁ C₂)
    {Kbar : ℕ} (hK_le : ∀ᶠ n in atTop, K n ≤ Kbar)
    {ζ : ℕ → ℝ}
    (hζ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    (hζ_upper : Tendsto (fun n ↦ (K n : ℝ) * max (ζ n) 0 /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0)) :
    ∃ B : ℕ → Set Ω,
      (∀ᶠ n in atTop, MeasurableSet (B n)) ∧
      Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ ω, ω ∉ B n →
        K n ≤ optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar := by
  have hF_prob : IsProbabilityMeasure F := hcons.1
  have hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop := hcons.2.1
  have hη_pos : 0 < ηMin := hident.1
  let B₁ : ℕ → ℝ := fun n ↦
    (ηMin / 80) * (minSegmentGap n (τ n) : ℝ) / ((2 * K n + 7 : ℕ) : ℝ)
  have hB₁_pos : ∀ᶠ n in atTop, 0 < B₁ n := by
    filter_upwards [hgap.eventually (Filter.eventually_ge_atTop 1)] with n hgap1
    have hgp : (0 : ℝ) < (minSegmentGap n (τ n) : ℝ) := by
      exact_mod_cast (by omega : 0 < minSegmentGap n (τ n))
    dsimp only [B₁]; positivity
  have hB₁_rate : Tendsto (fun n ↦ segmentRateScale K n / B₁ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hζ_lower.const_mul (560 / ηMin)) ?_ ?_
    · filter_upwards [hB₁_pos, Filter.eventually_ge_atTop 2] with n hBn hn2
      exact div_nonneg (segmentRateScale_nonneg K hn2) hBn.le
    · filter_upwards [hgap.eventually (Filter.eventually_ge_atTop 1),
        Filter.eventually_ge_atTop 2] with n hgap1 hn2
      have hgp : (0 : ℝ) < (minSegmentGap n (τ n) : ℝ) := by
        exact_mod_cast (by omega : 0 < minSegmentGap n (τ n))
      have hscale_nn := segmentRateScale_nonneg K hn2
      have hcoef_le : ((2 * K n + 7 : ℕ) : ℝ) ≤ 7 * ((K n : ℝ) + 1) := by push_cast; linarith
      have hdiv_eq : segmentRateScale K n / B₁ n =
          (80 / ηMin) * (((2 * K n + 7 : ℕ) : ℝ) * segmentRateScale K n /
            (minSegmentGap n (τ n) : ℝ)) := by
        dsimp only [B₁]
        have hη_ne : ηMin ≠ 0 := hη_pos.ne'
        have hg_ne : (minSegmentGap n (τ n) : ℝ) ≠ 0 := hgp.ne'
        have hk_ne : ((2 * K n + 7 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hdiv_eq]
      have hmul_le : ((2 * K n + 7 : ℕ) : ℝ) * segmentRateScale K n / (minSegmentGap n (τ n) : ℝ) ≤
          7 * (((K n : ℝ) + 1) * segmentRateScale K n / (minSegmentGap n (τ n) : ℝ)) := by
        calc ((2 * K n + 7 : ℕ) : ℝ) * segmentRateScale K n / (minSegmentGap n (τ n) : ℝ)
            ≤ (7 * ((K n : ℝ) + 1)) * segmentRateScale K n / (minSegmentGap n (τ n) : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hscale_nn) hgp.le
          _ = 7 * (((K n : ℝ) + 1) * segmentRateScale K n / (minSegmentGap n (τ n) : ℝ)) := by ring
      have h80 : 0 ≤ (80 / ηMin : ℝ) := by positivity
      calc (80 / ηMin) * (((2 * K n + 7 : ℕ) : ℝ) * segmentRateScale K n /
              (minSegmentGap n (τ n) : ℝ))
          ≤ (80 / ηMin) * (7 * (((K n : ℝ) + 1) * segmentRateScale K n /
              (minSegmentGap n (τ n) : ℝ))) := mul_le_mul_of_nonneg_left hmul_le h80
        _ = (560 / ηMin) * (((K n : ℝ) + 1) * segmentRateScale K n /
              (minSegmentGap n (τ n) : ℝ)) := by ring
  let Bad : ℕ → Set Ω := fun n ↦
    {ω | B₁ n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))} ∪
      {ω | ηMin / 16 < ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n u - cdf F u|}
  refine ⟨Bad, ?_, ?_, ?_⟩
  · filter_upwards [hB₁_pos, hgap.eventually (Filter.eventually_ge_atTop 1),
      Filter.eventually_ge_atTop 1] with n hBn hgap1 hn1
    have : NeZero n := ⟨by omega⟩
    obtain ⟨_, _, hτ_mem⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap hgap1
    exact (measurableSet_lt_maxSegmentDeviation (X n) (hX_meas n) hτ_mem (π n) hBn.le).union
      (measurableSet_lt measurable_const
        (measurable_iSup_abs_segmentEmpiricalCdf_sub_cdf (X n) (hX_meas n) F))
  · have hsum : Tendsto (fun n ↦
        P.real {ω | B₁ n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))} +
          P.real {ω | ηMin / 16 < ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n u - cdf F u|})
        atTop (𝓝 0) := by
      simpa using (tendsto_prob_maxSegmentDeviation_gt_of_subblockTail hC₁ hC₂ htail hgap hB₁_pos
        hB₁_rate).add (tendsto_prob_iSup_abs_segmentEmpiricalCdf_sub_cdf hX_meas hcons
          (by positivity : 0 < ηMin / 16))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_union_le _ _)
  · filter_upwards [hK_le, hgap.eventually (Filter.eventually_ge_atTop 7),
      Filter.eventually_ge_atTop 1,
      hζ_upper.eventually (gt_mem_nhds (by positivity : 0 < ηMin / 80))] with
      n hKnKbar hgap7 hn1 hζ_lt
    have : NeZero n := ⟨by omega⟩
    have hgap1 : 1 ≤ minSegmentGap n (τ n) := by omega
    obtain ⟨hKn_lt_n, _, hτ_mem⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap hgap1
    have hgp : (0 : ℝ) < (minSegmentGap n (τ n) : ℝ) := by
      exact_mod_cast (by omega : 0 < minSegmentGap n (τ n))
    have hpen_lt : (K n : ℝ) * max (ζ n) 0 < (ηMin / 80) * (minSegmentGap n (τ n) : ℝ) :=
      (div_lt_iff₀ hgp).mp hζ_lt
    let d : ℕ := (minSegmentGap n (τ n) - 1) / 3
    have hd_eq : d = (minSegmentGap n (τ n) - 1) / 3 := rfl
    have hd1 : 1 ≤ d := by omega
    have h2d_lt_gap : 2 * (d : ℝ) < (minSegmentGap n (τ n) : ℝ) := by
      have hnat : 2 * d < minSegmentGap n (τ n) := by omega
      exact_mod_cast hnat
    have hd_gap : d ≤ minSegmentGap n (τ n) := by omega
    have hd5_ge : (minSegmentGap n (τ n) : ℝ) / 5 ≤ (d : ℝ) := by
      have hnat : minSegmentGap n (τ n) ≤ 5 * d := by omega
      have hcast : (minSegmentGap n (τ n) : ℝ) ≤ 5 * (d : ℝ) := by exact_mod_cast hnat
      linarith
    intro ω hω
    simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω
    obtain ⟨hdev_le, hks_le⟩ := hω
    let x : Fin n → ℝ := fun i ↦ X n i ω
    let Lhat : ℕ := optimalChangeCount x (ζ n) Kbar
    by_contra hnot_ge
    have hLK : Lhat < K n := Nat.lt_of_not_ge hnot_ge
    have hLn : Lhat < n := lt_trans hLK hKn_lt_n
    let τ' : Fin Lhat → ℕ := optimalChangePoints x Lhat
    have hτ'_spec := optimalChangePoints_spec x hLn
    obtain ⟨r, hr_miss⟩ := mem_iUnion_missedChangePointSet_of_lt hLK hτ'_spec.1 hgap1 h2d_lt_gap
    have : IsProbabilityMeasure (π n r.castSucc) := hπ_prob n r.castSucc
    have : IsProbabilityMeasure (π n r.succ) := hπ_prob n r.succ
    have hsig := clusterVarRisk_sub_ge_signal_of_mem_missedChangePointSet x
      (fun m ↦ cdf (π n m)) hd1 hd_gap r hr_miss
    change _ ≤ clusterVarRisk x τ' - clusterVarRisk x (τ n) at hsig
    have hjmp := emp_sq_cdf_ge_half_etaMin x hη_pos (hident.2.2.1 n r.castSucc).1
      (hident.2.2.1 n r.succ).1 (hident.2.2.1 n r.castSucc).2 (hident.2.2.1 n r.succ).2
      hident.2.1 (hident.2.2.2.2 n r) hks_le
    have hsig_term : (ηMin / 40) * (minSegmentGap n (τ n) : ℝ) ≤
        ((d : ℝ) / 4) * ((n : ℝ)⁻¹ * ∑ j : Fin n,
          (cdf (π n r.castSucc) (x j) - cdf (π n r.succ) (x j)) ^ 2) := by
      have hd20 : (minSegmentGap n (τ n) : ℝ) / 20 ≤ (d : ℝ) / 4 := by linarith
      nlinarith
    have hdev_term : ((K n + Lhat + 7 : ℕ) : ℝ) *
        maxSegmentDeviation x (τ n) (fun m ↦ cdf (π n m)) ≤
        (ηMin / 80) * (minSegmentGap n (τ n) : ℝ) := by
      have hcoef_le : ((K n + Lhat + 7 : ℕ) : ℝ) ≤ ((2 * K n + 7 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K n + Lhat + 7 ≤ 2 * K n + 7)
      have hk_pos : (0 : ℝ) < ((2 * K n + 7 : ℕ) : ℝ) := by positivity
      calc ((K n + Lhat + 7 : ℕ) : ℝ) * maxSegmentDeviation x (τ n) (fun m ↦ cdf (π n m))
          ≤ ((2 * K n + 7 : ℕ) : ℝ) * maxSegmentDeviation x (τ n) (fun m ↦ cdf (π n m)) :=
            mul_le_mul_of_nonneg_right hcoef_le (maxSegmentDeviation_nonneg _ _ _)
        _ ≤ ((2 * K n + 7 : ℕ) : ℝ) * B₁ n := mul_le_mul_of_nonneg_left hdev_le hk_pos.le
        _ = (ηMin / 80) * (minSegmentGap n (τ n) : ℝ) := by
          dsimp only [B₁]; exact mul_div_cancel₀ _ hk_pos.ne'
    have hcount_spec := optimalChangeCount_spec x (ζ n) Kbar
    have hbic_le : bicObjective x (ζ n) Lhat ≤ bicObjective x (ζ n) (K n) :=
      hcount_spec.2 (K n) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hKnKbar⟩)
    rw [bicObjective_def, bicObjective_def, ← clusterVarRisk_optimalChangePoints x hLn] at hbic_le
    change clusterVarRisk x τ' + (Lhat : ℝ) * ζ n ≤ minClusterVarRisk x (K n) + (K n : ℝ) * ζ n
      at hbic_le
    have hmin_K : minClusterVarRisk x (K n) ≤ clusterVarRisk x (τ n) :=
      minClusterVarRisk_le x hτ_mem
    have hdiff_K_L : 0 ≤ (K n : ℝ) - (Lhat : ℝ) := by
      have hcast : (Lhat : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hLK.le
      linarith
    have hdiff_le_K : (K n : ℝ) - (Lhat : ℝ) ≤ (K n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) Lhat]
    have hpen_bound : ((K n : ℝ) - (Lhat : ℝ)) * ζ n ≤ (K n : ℝ) * max (ζ n) 0 := by
      calc ((K n : ℝ) - (Lhat : ℝ)) * ζ n
          ≤ ((K n : ℝ) - (Lhat : ℝ)) * max (ζ n) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hdiff_K_L
        _ ≤ (K n : ℝ) * max (ζ n) 0 :=
            mul_le_mul_of_nonneg_right hdiff_le_K (le_max_right _ _)
    linarith

/-- Minimal change-point count recovery (`P.real {ω | K n ≤ optimalChangeCount ...} → 1`). -/
theorem tendsto_prob_minimalRecovery_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ} {ηMin : ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    (hπ_prob : ∀ n (m : Fin (K n + 1)), IsProbabilityMeasure (π n m))
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    {Kbar : ℕ} (hK_le : ∀ᶠ n in atTop, K n ≤ Kbar)
    {ζ : ℕ → ℝ}
    (hζ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    (hζ_upper : Tendsto (fun n ↦ (K n : ℝ) * max (ζ n) 0 /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | K n ≤ optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar})
      atTop (𝓝 1) := by
  obtain ⟨B, hB_meas, hB_tendsto, hsub⟩ :=
    eventually_minimalRecovery_badSet hX_meas hπ_prob hcons hident hC₁ hC₂ htail hK_le
      hζ_lower hζ_upper
  exact tendsto_probReal_of_compl_subset hB_meas hB_tendsto hsub

private lemma eventually_overRecovery_badSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (htail : HasSubblockTail P K τ X π C₁ C₂)
    (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop)
    {Kbar : ℕ} (hK_le : ∀ᶠ n in atTop, K n ≤ Kbar)
    {ζ : ℕ → ℝ} (hζ_pos : ∀ᶠ n in atTop, 0 < ζ n)
    (hζ_over : Tendsto (fun n ↦ ((K n : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale K n / ζ n)
      atTop (𝓝 0)) :
    ∃ B : ℕ → Set Ω,
      (∀ᶠ n in atTop, MeasurableSet (B n)) ∧
      Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ ω, ω ∉ B n →
        optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar ≤ K n := by
  let B₂ : ℕ → ℝ := fun n ↦ ζ n / (((K n + Kbar + 1 : ℕ) : ℝ) + 1)
  have hB₂_pos : ∀ᶠ n in atTop, 0 < B₂ n := by
    filter_upwards [hζ_pos] with n hζn; dsimp only [B₂]; positivity
  have hB₂_rate : Tendsto (fun n ↦ segmentRateScale K n / B₂ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hζ_over.const_mul 2) ?_ ?_
    · filter_upwards [hB₂_pos, Filter.eventually_ge_atTop 2] with n hBn hn2
      exact div_nonneg (segmentRateScale_nonneg K hn2) hBn.le
    · filter_upwards [hζ_pos, Filter.eventually_ge_atTop 2] with n hζn hn2
      have hscale_nn := segmentRateScale_nonneg K hn2
      have hcoef_le : (((K n + Kbar + 1 : ℕ) : ℝ) + 1) ≤
          2 * ((K n : ℝ) + (Kbar : ℝ) + 1) := by push_cast; linarith
      have hdiv_eq : segmentRateScale K n / B₂ n =
          (((K n + Kbar + 1 : ℕ) : ℝ) + 1) * segmentRateScale K n / ζ n := by
        dsimp only [B₂]
        have hζ_ne : ζ n ≠ 0 := hζn.ne'
        have hk_ne : (((K n + Kbar + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [hdiv_eq]
      calc (((K n + Kbar + 1 : ℕ) : ℝ) + 1) * segmentRateScale K n / ζ n
          ≤ (2 * ((K n : ℝ) + (Kbar : ℝ) + 1)) * segmentRateScale K n / ζ n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hscale_nn) hζn.le
        _ = 2 * (((K n : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale K n / ζ n) := by ring
  let Bad : ℕ → Set Ω := fun n ↦
    {ω | B₂ n < maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m))}
  refine ⟨Bad, ?_, ?_, ?_⟩
  · filter_upwards [hB₂_pos, hgap.eventually (Filter.eventually_ge_atTop 1)] with n hBn hgap1
    obtain ⟨_, _, hτ_mem⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap hgap1
    exact measurableSet_lt_maxSegmentDeviation (X n) (hX_meas n) hτ_mem (π n) hBn.le
  · exact tendsto_prob_maxSegmentDeviation_gt_of_subblockTail hC₁ hC₂ htail hgap hB₂_pos hB₂_rate
  · filter_upwards [hK_le, hζ_pos, hB₂_pos,
      hgap.eventually (Filter.eventually_ge_atTop (Kbar + 1))] with
      n hKnKbar hζn hB₂n hgap_big
    have hgap1 : 1 ≤ minSegmentGap n (τ n) := by omega
    obtain ⟨_, _, hτ_mem⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap hgap1
    have hKbar_lt_n : Kbar < n := by
      have hle := minSegmentGap_le_sub n (τ n) 0
      have hl := extendEndpoints_le_of_mem_strictChangePointFinset hτ_mem (0 : Fin (K n + 1)).succ
      omega
    have hτ_strict := (mem_strictChangePointFinset_iff.mp hτ_mem).1
    have hτ_bnd : ∀ i, τ n i ≤ n := fun i ↦ ((mem_strictChangePointFinset_iff.mp hτ_mem).2 i).2.le
    intro ω hω
    simp only [Bad, Set.mem_ofPred_eq, not_lt] at hω
    let x : Fin n → ℝ := fun i ↦ X n i ω
    let Lhat : ℕ := optimalChangeCount x (ζ n) Kbar
    by_contra hnot_le
    have hKL : K n < Lhat := Nat.lt_of_not_ge hnot_le
    have hcount_spec := optimalChangeCount_spec x (ζ n) Kbar
    have hL_le_Kbar : Lhat ≤ Kbar := (Finset.mem_Icc.mp hcount_spec.1).2
    have hLn : Lhat < n := lt_of_le_of_lt hL_le_Kbar hKbar_lt_n
    let τ' : Fin Lhat → ℕ := optimalChangePoints x Lhat
    have hτ'_spec := optimalChangePoints_spec x hLn
    have hτ'_mono : Monotone τ' := (mem_strictChangePointFinset_iff.mp hτ'_spec.1).1.monotone
    have hτ'_bnd : ∀ j, τ' j ≤ n :=
      fun j ↦ ((mem_strictChangePointFinset_iff.mp hτ'_spec.1).2 j).2.le
    have hlb := clusterVarRisk_sub_ge_neg_mul_maxSegmentDeviation x (fun m ↦ cdf (π n m))
      hτ_strict.monotone hτ_bnd hτ'_mono hτ'_bnd
    change _ ≤ clusterVarRisk x τ' - clusterVarRisk x (τ n) at hlb
    have hdev_lt : ((K n + Lhat + 1 : ℕ) : ℝ) *
        maxSegmentDeviation x (τ n) (fun m ↦ cdf (π n m)) < ζ n := by
      have hcoef_lt : ((K n + Lhat + 1 : ℕ) : ℝ) < (((K n + Kbar + 1 : ℕ) : ℝ) + 1) := by
        have hcast : ((K n + Lhat + 1 : ℕ) : ℝ) ≤ ((K n + Kbar + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : K n + Lhat + 1 ≤ K n + Kbar + 1)
        linarith
      have hcoef_pos : (0 : ℝ) < (((K n + Kbar + 1 : ℕ) : ℝ) + 1) := by positivity
      calc ((K n + Lhat + 1 : ℕ) : ℝ) * maxSegmentDeviation x (τ n) (fun m ↦ cdf (π n m))
          ≤ ((K n + Lhat + 1 : ℕ) : ℝ) * B₂ n :=
            mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)
        _ < (((K n + Kbar + 1 : ℕ) : ℝ) + 1) * B₂ n :=
            mul_lt_mul_of_pos_right hcoef_lt hB₂n
        _ = ζ n := by dsimp only [B₂]; exact mul_div_cancel₀ _ hcoef_pos.ne'
    have hbic_le : bicObjective x (ζ n) Lhat ≤ bicObjective x (ζ n) (K n) :=
      hcount_spec.2 (K n) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hKnKbar⟩)
    rw [bicObjective_def, bicObjective_def, ← clusterVarRisk_optimalChangePoints x hLn] at hbic_le
    change clusterVarRisk x τ' + (Lhat : ℝ) * ζ n ≤ minClusterVarRisk x (K n) + (K n : ℝ) * ζ n
      at hbic_le
    have hmin_K : minClusterVarRisk x (K n) ≤ clusterVarRisk x (τ n) :=
      minClusterVarRisk_le x hτ_mem
    have hstep_ge : (1 : ℝ) ≤ (Lhat : ℝ) - (K n : ℝ) := by
      have hcast : ((K n + 1 : ℕ) : ℝ) ≤ (Lhat : ℝ) := by
        exact_mod_cast (by omega : K n + 1 ≤ Lhat)
      push_cast at hcast
      linarith
    have hpen_ge : ζ n ≤ ((Lhat : ℝ) - (K n : ℝ)) * ζ n := by nlinarith
    linarith

/-- Over-segmentation exclusion (`P.real {ω | optimalChangeCount ... ≤ K n} → 1`). -/
theorem tendsto_prob_overRecovery_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop)
    {Kbar : ℕ} (hK_le : ∀ᶠ n in atTop, K n ≤ Kbar)
    {ζ : ℕ → ℝ} (hζ_pos : ∀ᶠ n in atTop, 0 < ζ n)
    (hζ_over : Tendsto (fun n ↦ ((K n : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale K n / ζ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar ≤ K n})
      atTop (𝓝 1) := by
  obtain ⟨B, hB_meas, hB_tendsto, hsub⟩ :=
    eventually_overRecovery_badSet hX_meas hC₁ hC₂ htail hgap hK_le hζ_pos hζ_over
  exact tendsto_probReal_of_compl_subset hB_meas hB_tendsto hsub

/-- Exact change-point count recovery (`P.real {ω | optimalChangeCount ... = K n} → 1`). -/
theorem tendsto_prob_exactRecovery_of_subblockTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {X : ∀ n, Fin n → Ω → ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ} {ηMin : ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    (hπ_prob : ∀ n (m : Fin (K n + 1)), IsProbabilityMeasure (π n m))
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)))
    {Kbar : ℕ} (hK_le : ∀ᶠ n in atTop, K n ≤ Kbar)
    {ζ : ℕ → ℝ} (hζ_pos : ∀ᶠ n in atTop, 0 < ζ n)
    (hζ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    (hζ_upper : Tendsto (fun n ↦ (K n : ℝ) * max (ζ n) 0 /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    (hζ_over : Tendsto (fun n ↦ ((K n : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale K n / ζ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar = K n})
      atTop (𝓝 1) := by
  obtain ⟨B_min, hBm_meas, hBm_tendsto, hsub_min⟩ :=
    eventually_minimalRecovery_badSet hX_meas hπ_prob hcons hident hC₁ hC₂ htail hK_le
      hζ_lower hζ_upper
  obtain ⟨B_over, hBo_meas, hBo_tendsto, hsub_over⟩ :=
    eventually_overRecovery_badSet hX_meas hC₁ hC₂ htail hcons.2.1 hK_le hζ_pos hζ_over
  let B_all : ℕ → Set Ω := fun n ↦ B_min n ∪ B_over n
  have hBall_meas : ∀ᶠ n in atTop, MeasurableSet (B_all n) := by
    filter_upwards [hBm_meas, hBo_meas] with n hm ho
    exact hm.union ho
  have hBall_tendsto : Tendsto (fun n ↦ P.real (B_all n)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ P.real (B_min n) + P.real (B_over n)) atTop (𝓝 0) := by
      simpa using hBm_tendsto.add hBo_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_union_le _ _)
  have hsub_all : ∀ᶠ n in atTop, (B_all n)ᶜ ⊆
      {ω | optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar = K n} := by
    filter_upwards [hsub_min, hsub_over] with n hmin hover ω hω
    simp only [B_all, Set.mem_compl_iff, Set.mem_union, not_or] at hω
    exact le_antisymm (hover ω hω.2) (hmin ω hω.1)
  exact tendsto_probReal_of_compl_subset hBall_meas hBall_tendsto hsub_all

end ConsistencyTransfer

end Papers.arxiv_2607_12369
