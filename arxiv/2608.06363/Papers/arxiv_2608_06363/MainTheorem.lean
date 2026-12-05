module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Engelund Mathiasen, Jian Qian,
   Nikita Zhivotovskiy, "An Optimal Agnostic PAC Algorithm", arXiv:2608.06363 (v1),
   https://arxiv.org/abs/2608.06363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06363.ReverseMartingale
public import Papers.arxiv_2608_06363.ForwardMartingale
public import Papers.arxiv_2608_06363.ThresholdValidation

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Optimal Agnostic PAC Learning via Suffix Averaging and Threshold Validation (`arXiv:2608.06363v1`)

Formalization of the randomized suffix-averaging risk bound (`\Cref{thm:suffix-averaging}`,
`\eqref{eq:suffix-averaging-bound}`), the Fubini threshold-integration identity
$\inf_{h \in \mathcal{T}_{\widehat p}} L(h) \le L(\widehat p)$, the deterministic agnostic PAC
learner `pacLearner`, and the optimal agnostic PAC risk bounds (`\Cref{thm:pac}`,
`\eqref{eq:pac-main}`, and the abstract corollary) from Sections 1 and 3.2–3.3 of
*An Optimal Agnostic PAC Algorithm* (`arXiv:2608.06363v1`).

## Main declarations

- `Papers.arxiv_2608_06363.measureReal_scoreRisk_suffixAvgPred_fixed_le`,
  `Papers.arxiv_2608_06363.measureReal_scoreRisk_suffixAvgPred_le`: high-probability excess
  risk bound for the randomized suffix-averaged predictor `suffixAvgPred`
  (`\Cref{thm:suffix-averaging}`).
- `Papers.arxiv_2608_06363.half_intervalIntegral_binaryRisk_threshRule_eq_scoreRisk`,
  `Papers.arxiv_2608_06363.sInf_binaryRisk_thresholdClass_le_scoreRisk`: Fubini
  threshold-averaging identity showing $\inf_{h \in \mathcal{T}_p} L(h) \le L(p)$.
- `Papers.arxiv_2608_06363.pacLearner`,
  `Papers.arxiv_2608_06363.measurable_uncurry_pacLearner`,
  `Papers.arxiv_2608_06363.pac_optimal_risk_bound`,
  `Papers.arxiv_2608_06363.pac_optimal_risk_bound_abstract`,
  `Papers.arxiv_2608_06363.pac_optimal_risk_bound_attained`,
  `Papers.arxiv_2608_06363.pac_optimal_risk_bound_countable`: deterministic optimal agnostic PAC
  learner and high-probability risk bounds (`\Cref{thm:pac}`).
- `Papers.arxiv_2608_06363.exists_nontrivial_pac_witness`: concrete non-vacuity witness on `Bool`.

## Source correspondence

Corresponds to Abstract (lines 80–100), Theorem 1 (`\Cref{thm:pac}`, `\eqref{eq:pac-main}`, lines
185–198), Theorem 3.3 (`\Cref{thm:suffix-averaging}`, `\eqref{eq:suffix-averaging-bound}`, lines
774–822), and the proof of Theorem 1 (lines 1243–1338) of `main.tex`
(`arXiv:2608.06363v1`).

## Formalization Notes

None.
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_06363

public section

/-! ### 1. Suffix-Averaging Randomized Risk Bound (`\Cref{thm:suffix-averaging}`) -/

section SuffixAveragingTheorem

private def adjoinLastSample {𝒳 Ω : Type*} {k : ℕ}
    (S : Fin (2 * k - 1) → Ω → 𝒳 × ℤˣ) :
    Fin (2 * k) → Ω × (𝒳 × ℤˣ) → 𝒳 × ℤˣ :=
  fun i p ↦ if hi : i.1 < 2 * k - 1 then S ⟨i.1, hi⟩ p.1 else p.2

private lemma measurable_adjoinLastSample {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {k : ℕ} {S : Fin (2 * k - 1) → Ω → 𝒳 × ℤˣ}
    (hS_meas : ∀ i, Measurable (S i)) (i : Fin (2 * k)) :
    Measurable (adjoinLastSample S i) := by
  by_cases hi : i.1 < 2 * k - 1
  · have heq : adjoinLastSample S i = fun p ↦ S ⟨i.1, hi⟩ p.1 := by
      funext p; simp [adjoinLastSample, hi]
    rw [heq]
    exact (hS_meas ⟨i.1, hi⟩).comp measurable_fst
  · have heq : adjoinLastSample S i = fun p ↦ p.2 := by
      funext p; simp [adjoinLastSample, hi]
    rw [heq]
    exact measurable_snd

private lemma map_adjoinLastSample {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure (𝒳 × ℤˣ)} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {S : Fin (2 * k - 1) → Ω → 𝒳 × ℤˣ}
    (hS_meas : ∀ i, Measurable (S i)) (hS_law : ∀ i, μ.map (S i) = P) (i : Fin (2 * k)) :
    (μ.prod P).map (adjoinLastSample S i) = P := by
  by_cases hi : i.1 < 2 * k - 1
  · have heq : adjoinLastSample S i = S ⟨i.1, hi⟩ ∘ Prod.fst := by
      funext p; simp [adjoinLastSample, hi]
    rw [heq, ← Measure.map_map (hS_meas ⟨i.1, hi⟩) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact hS_law ⟨i.1, hi⟩
  · have heq : adjoinLastSample S i = Prod.snd := by
      funext p; simp [adjoinLastSample, hi]
    rw [heq, Measure.map_snd_prod, measure_univ, one_smul]

private lemma iIndepFun_adjoinLastSample {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure (𝒳 × ℤˣ)} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) {S : Fin (2 * k - 1) → Ω → 𝒳 × ℤˣ}
    (hS_indep : iIndepFun S μ) :
    iIndepFun (adjoinLastSample S) (μ.prod P) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  let castInit : Fin (2 * k - 1) → Fin (2 * k) := fun j ↦ ⟨j.1, by omega⟩
  have hcast_inj : Function.Injective castInit := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; exact this)
  let lastIdx : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  have hlast_ne : ∀ j : Fin (2 * k - 1), castInit j ≠ lastIdx := fun j h ↦ by
    have := congrArg Fin.val h; dsimp [castInit, lastIdx] at this; omega
  let T₀ : Finset (Fin (2 * k - 1)) := Finset.univ.filter fun j ↦ castInit j ∈ T
  let A : Set Ω := ⋂ j ∈ T₀, S j ⁻¹' sets (castInit j)
  let B : Set (𝒳 × ℤˣ) := if lastIdx ∈ T then sets lastIdx else Set.univ
  have hinter_eq : (⋂ i ∈ T, adjoinLastSample S i ⁻¹' sets i) = A ×ˢ B := by
    ext ⟨ω, z⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A, B, T₀, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hj' := h (castInit j) hj
        have hlt : (castInit j).1 < 2 * k - 1 := j.isLt
        have hEq : adjoinLastSample S (castInit j) (ω, z) = S j ω := by
          simp [adjoinLastSample, hlt, castInit]
        rwa [← hEq]
      · split_ifs with hl
        · have hl' := h lastIdx hl
          have hlt : ¬ lastIdx.1 < 2 * k - 1 := by dsimp [lastIdx]; omega
          simpa [adjoinLastSample, hlt] using hl'
        · trivial
    · rintro ⟨hA, hB⟩ i hi
      by_cases hlt : i.1 < 2 * k - 1
      · have hi_eq : castInit ⟨i.1, hlt⟩ = i := Fin.ext rfl
        have hmem := hA ⟨i.1, hlt⟩ (hi_eq.symm ▸ hi)
        rw [hi_eq] at hmem
        have hEq : adjoinLastSample S i (ω, z) = S ⟨i.1, hlt⟩ ω := by
          simp [adjoinLastSample, hlt]
        rwa [hEq]
      · have hi_eq : i = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
        subst hi_eq
        simp only [hi, ↓reduceIte] at hB
        simpa [adjoinLastSample, hlt] using hB
  have hinit_meas : ∀ j : Fin (2 * k - 1),
      (μ.prod P) (adjoinLastSample S (castInit j) ⁻¹' sets (castInit j)) =
        μ (S j ⁻¹' sets (castInit j)) := fun j ↦ by
    have hpre : adjoinLastSample S (castInit j) ⁻¹' sets (castInit j) =
        (S j ⁻¹' sets (castInit j)) ×ˢ Set.univ := by
      ext ⟨ω, z⟩; have hlt : (castInit j).1 < 2 * k - 1 := j.isLt
      simp [adjoinLastSample, hlt, castInit]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hS_prod : μ A = ∏ j ∈ T₀, μ (S j ⁻¹' sets (castInit j)) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hS_indep) T₀
      (fun j hj ↦ hsets _ (Finset.mem_filter.mp hj).2)
  rw [hinter_eq, Measure.prod_prod, hS_prod]
  simp_rw [← hinit_meas]
  by_cases hl : lastIdx ∈ T
  · have hT_eq : T = insert lastIdx (T₀.image castInit) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_image, T₀, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hi
        by_cases hlt : i.1 < 2 * k - 1
        · exact Or.inr ⟨⟨i.1, hlt⟩, by simpa using hi, Fin.ext rfl⟩
        · exact Or.inl (Fin.ext (by dsimp [lastIdx]; omega))
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact hl
        · exact hj
    have hnot_mem : lastIdx ∉ T₀.image castInit := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j _ h; exact hlast_ne j h
    have hlast_meas : (μ.prod P) (adjoinLastSample S lastIdx ⁻¹' sets lastIdx) =
        P (sets lastIdx) := by
      have hpre : adjoinLastSample S lastIdx ⁻¹' sets lastIdx =
          Set.univ ×ˢ sets lastIdx := by
        ext ⟨ω, z⟩; have hlt : ¬ lastIdx.1 < 2 * k - 1 := by dsimp [lastIdx]; omega
        simp [adjoinLastSample, hlt]
      rw [hpre, Measure.prod_prod, measure_univ, one_mul]
    rw [hT_eq, Finset.prod_insert hnot_mem, Finset.prod_image (fun a _ b _ h ↦ hcast_inj h),
      mul_comm]
    simp [B, hl, hlast_meas]
  · have hT_eq : T = T₀.image castInit := by
      ext i; simp only [Finset.mem_image, T₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        by_cases hlt : i.1 < 2 * k - 1
        · exact ⟨⟨i.1, hlt⟩, by simpa using hi, Fin.ext rfl⟩
        · exfalso; exact hl ((Fin.ext (by dsimp [lastIdx]; omega) : i = lastIdx) ▸ hi)
      · rintro ⟨j, hj, rfl⟩; exact hj
    rw [hT_eq, Finset.prod_image (fun a _ b _ h ↦ hcast_inj h)]
    simp [B, hl]

private lemma samplePrefix2k_adjoinLastSample {𝒳 Ω : Type*} {k : ℕ}
    (S : Fin (2 * k - 1) → Ω → 𝒳 × ℤˣ) (r : Fin k) (p : Ω × (𝒳 × ℤˣ)) :
    samplePrefix2k r (fun i ↦ adjoinLastSample S i p) =
      suffixPrefix r (fun i ↦ S i p.1) := by
  funext j
  have hj : (prefixIdx2k r j).1 < 2 * k - 1 := by
    have := r.isLt; have := j.isLt; rw [val_prefixIdx2k]; omega
  rw [samplePrefix2k_apply, suffixPrefix_apply]
  have h1 : adjoinLastSample S (prefixIdx2k r j) p = S ⟨(prefixIdx2k r j).1, hj⟩ p.1 := by
    simp only [adjoinLastSample, hj, ↓reduceDIte]
  have hfin : (⟨(prefixIdx2k r j).1, hj⟩ : Fin (2 * k - 1)) = suffixPrefixIdx r j := by
    ext; rw [val_prefixIdx2k, suffixPrefixIdx_def]
  rw [h1, hfin]

/-- **Suffix-averaging risk bound at a fixed hypothesis** (`\Cref{thm:suffix-averaging}`,
`\eqref{eq:suffix-averaging-bound}`): for `1 ≤ d`, `1 ≤ k`, `h ∈ ℋ`, `2 * k - 1` i.i.d.
observations, and `0 < δ < 1`, with probability at least `1 - δ`,
$L(\widehat p) \le L(h) + 17000\bigl(\sqrt{L(h)(d + \log(3/\delta))/k} +
(d + \log(3/\delta))/k\bigr)$. -/
theorem measureReal_scoreRisk_suffixAvgPred_fixed_le
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (hvc : HasBinaryVCDimLe ℋ d)
    {k : ℕ} (hk : 1 ≤ k) {h : 𝒳 → ℤˣ} (hh_mem : h ∈ ℋ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin (2 * k - 1) → Ω → 𝒳 × ℤˣ) (hS_meas : ∀ i, Measurable (S i))
    (hS_indep : iIndepFun S μ) (hS_law : ∀ i, μ.map (S i) = P)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω |
      scoreRisk P (suffixAvgPred d ℋ k (fun i ↦ S i ω)) ≤
        binaryRisk P h + 17000 * (√(binaryRisk P h * ((d : ℝ) + Real.log (3 / δ)) / k) +
          ((d : ℝ) + Real.log (3 / δ)) / k)} := by
  let Z := adjoinLastSample S
  have hZ_meas : ∀ i, Measurable (Z i) := measurable_adjoinLastSample hS_meas
  have hZ_indep : iIndepFun Z (μ.prod P) := iIndepFun_adjoinLastSample hk hS_indep
  have hZ_law : ∀ i, (μ.prod P).map (Z i) = P := map_adjoinLastSample hS_meas hS_law
  have hδ3_pos : 0 < δ / 3 := by linarith
  have hδ3_le : δ / 3 ≤ 1 / 3 := by linarith
  have h1div : 1 / (δ / 3) = 3 / δ := by field_simp
  have hrev := measureReal_max_sum_seqExcessLoss_le P hd hℋ hℋ_meas htr hvc hk hh_mem
    (μ.prod P) Z hZ_meas hZ_indep hZ_law hδ3_pos hδ3_le
  have hfwd := measureReal_sum_scoreRisk_sub_le P d hℋ_meas htr hk (hℋ_meas h hh_mem)
    (μ.prod P) Z hZ_meas hZ_indep hZ_law hδ3_pos hδ3_le
  rw [h1div] at hrev hfwd
  let L : ℝ := binaryRisk P h
  let b : ℝ := Real.log (3 / δ)
  let B : ℝ := (d : ℝ) + b
  let E₁ : Set (Ω × (𝒳 × ℤˣ)) := {p |
    (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i p) h) 0 ≤
      8200 * (√(L * B / k) + B / k)}
  let E₂ : Set (Ω × (𝒳 × ℤˣ)) := {p |
    (k : ℝ)⁻¹ * ∑ r : Fin k,
      (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i p))) - L) ≤
      2 * (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i p) h) 0 +
        5 * √(L * b / k) + 10 * b / k}
  let E₀ : Set Ω := {ω |
    scoreRisk P (suffixAvgPred d ℋ k (fun i ↦ S i ω)) ≤
      L + 17000 * (√(L * B / k) + B / k)}
  have hE₀_meas : MeasurableSet E₀ := by
    have hm : Measurable (fun ω ↦ scoreRisk P (suffixAvgPred d ℋ k (fun i ↦ S i ω))) :=
      (measurable_scoreRisk_comp P (suffixAvgPred d ℋ k)
        (measurable_uncurry_suffixAvgPred d hℋ_meas htr k)).comp (measurable_pi_iff.mpr hS_meas)
    exact measurableSet_le hm measurable_const
  have hsub : E₁ ∩ E₂ ⊆ E₀ ×ˢ Set.univ := by
    rintro ⟨ω, z⟩ ⟨h1, h2⟩
    simp only [Set.mem_prod, Set.mem_univ, and_true, E₀, Set.mem_ofPred_eq]
    simp only [E₁, E₂, Set.mem_ofPred_eq] at h1 h2
    have hdiff : scoreRisk P (suffixAvgPred d ℋ k (fun i ↦ S i ω)) - L =
        (k : ℝ)⁻¹ * ∑ r : Fin k,
          (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i (ω, z)))) - L) := by
      rw [scoreRisk_suffixAvgPred_sub P d hℋ_meas htr hk (fun i ↦ S i ω) h]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [samplePrefix2k_adjoinLastSample S r (ω, z)]
    have hb_le : b ≤ B := by
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      dsimp only [B]; linarith
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hL_nn : 0 ≤ L := binaryRisk_nonneg P h
    have hsqrt_le : √(L * b / k) ≤ √(L * B / k) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le hL_nn) hk_nn)
    have hdiv_le : b / k ≤ B / k := div_le_div_of_nonneg_right hb_le hk_nn
    have hsqrt_nn : 0 ≤ √(L * B / k) := Real.sqrt_nonneg _
    have hBdiv_nn : 0 ≤ B / k := div_nonneg (by
      have hb_nn : 0 ≤ b := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
      dsimp only [B]; linarith) hk_nn
    let m : ℝ := (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i (ω, z)) h) 0
    have h2' : scoreRisk P (suffixAvgPred d ℋ k (fun i ↦ S i ω)) - L ≤
        2 * m + 5 * √(L * b / k) + 10 * (b / k) := by
      rw [hdiff]
      calc (k : ℝ)⁻¹ * ∑ r : Fin k,
            (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i (ω, z)))) - L)
          ≤ 2 * (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i (ω, z)) h) 0 +
              5 * √(L * b / k) + 10 * b / k := h2
        _ = 2 * m + 5 * √(L * b / k) + 10 * (b / k) := by dsimp [m]; ring
    have h1' : m ≤ 8200 * (√(L * B / k) + B / k) := h1
    linarith
  have hE₁_meas : MeasurableSet E₁ := by
    have hm : Measurable (fun p : Ω × (𝒳 × ℤˣ) ↦
        (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i p) h) 0) :=
      measurable_const.mul ((Finset.measurable_sum Finset.univ fun r _ ↦
        (measurable_seqExcessLoss d hℋ_meas htr r (hℋ_meas h hh_mem)).comp
          (measurable_pi_iff.mpr hZ_meas)).max measurable_const)
    exact measurableSet_le hm measurable_const
  have hE₂_meas : MeasurableSet E₂ := by
    have hm_lhs : Measurable (fun p : Ω × (𝒳 × ℤˣ) ↦
        (k : ℝ)⁻¹ * ∑ r : Fin k,
          (scoreRisk P (symmLooScore d ℋ (samplePrefix2k r (fun i ↦ Z i p))) - L)) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ by
        have hq : Measurable (fun w : Fin (2 * k) → 𝒳 × ℤˣ ↦
            scoreRisk P (symmLooScore d ℋ (samplePrefix2k r w))) := by
          have h1 : Measurable (Function.uncurry
              (fun w : Fin (2 * k) → 𝒳 × ℤˣ ↦ symmLooScore d ℋ (samplePrefix2k r w))) := by
            have heq : Function.uncurry
                (fun w : Fin (2 * k) → 𝒳 × ℤˣ ↦ symmLooScore d ℋ (samplePrefix2k r w)) =
                Function.uncurry (symmLooScore d ℋ (t := k + r.1)) ∘
                  fun p : (Fin (2 * k) → 𝒳 × ℤˣ) × 𝒳 ↦ (samplePrefix2k r p.1, p.2) := by
              ext ⟨w, x⟩; rfl
            rw [heq]
            have hfst : Measurable (fun p : (Fin (2 * k) → 𝒳 × ℤˣ) × 𝒳 ↦
                samplePrefix2k r p.1) := by
              rw [measurable_pi_iff]
              intro j
              have hj : (fun p : (Fin (2 * k) → 𝒳 × ℤˣ) × 𝒳 ↦ samplePrefix2k r p.1 j) =
                  (fun w : Fin (2 * k) → 𝒳 × ℤˣ ↦ w (prefixIdx2k r j)) ∘ Prod.fst := by
                funext p; exact samplePrefix2k_apply r p.1 j
              rw [hj]
              exact (measurable_pi_apply (prefixIdx2k r j)).comp measurable_fst
            exact (measurable_uncurry_symmLooScore d hℋ_meas htr (k + r.1)).comp
              (hfst.prodMk measurable_snd)
          exact measurable_scoreRisk_comp P _ h1
        exact (hq.comp (measurable_pi_iff.mpr hZ_meas)).sub measurable_const)
    have hmax_meas : Measurable (fun p : Ω × (𝒳 × ℤˣ) ↦
        max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i p) h) 0) :=
      (Finset.measurable_sum Finset.univ fun r _ ↦
        (measurable_seqExcessLoss d hℋ_meas htr r (hℋ_meas h hh_mem)).comp
          (measurable_pi_iff.mpr hZ_meas)).max measurable_const
    have hm_rhs : Measurable (fun p : Ω × (𝒳 × ℤˣ) ↦
        2 * (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i p) h) 0 +
          5 * √(L * b / k) + 10 * b / k) :=
      ((measurable_const.mul hmax_meas).add measurable_const).add measurable_const
    exact measurableSet_le hm_lhs hm_rhs
  have hc₁ : (μ.prod P).real E₁ᶜ ≤ 2 * (δ / 3) := by
    have hadd := (measureReal_add_measureReal_compl (μ := μ.prod P) hE₁_meas).trans probReal_univ
    change 1 - 2 * (δ / 3) ≤ (μ.prod P).real E₁ at hrev
    linarith
  have hc₂ : (μ.prod P).real E₂ᶜ ≤ δ / 3 := by
    have hadd := (measureReal_add_measureReal_compl (μ := μ.prod P) hE₂_meas).trans probReal_univ
    change 1 - δ / 3 ≤ (μ.prod P).real E₂ at hfwd
    linarith
  have hcompl_eq : (E₁ ∩ E₂)ᶜ = E₁ᶜ ∪ E₂ᶜ := Set.compl_inter E₁ E₂
  have hc_inter : (μ.prod P).real (E₁ ∩ E₂)ᶜ ≤ δ := by
    rw [hcompl_eq]
    exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
  have h_inter_ge : 1 - δ ≤ (μ.prod P).real (E₁ ∩ E₂) := by
    have hadd := (measureReal_add_measureReal_compl (μ := μ.prod P)
      (hE₁_meas.inter hE₂_meas)).trans probReal_univ
    linarith
  have hprod_eq : (μ.prod P).real (E₀ ×ˢ Set.univ) = μ.real E₀ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  exact h_inter_ge.trans ((measureReal_mono hsub).trans_eq hprod_eq)

/-- **Suffix-averaging optimal risk bound** (`\Cref{thm:suffix-averaging}`,
`\eqref{eq:suffix-averaging-bound}`): for `1 ≤ d`, `1 ≤ k`, `2 * k - 1` i.i.d. observations, and
`0 < δ < 1`, with probability at least `1 - δ`,
$L(\widehat p) \le L^* + 17000\bigl(\sqrt{L^*(d + \log(3/\delta))/k} +
(d + \log(3/\delta))/k\bigr)$, where $L^* = \inf_{h \in \mathcal{H}} L(h)$. -/
theorem measureReal_scoreRisk_suffixAvgPred_le
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (hvc : HasBinaryVCDimLe ℋ d)
    {k : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin (2 * k - 1) → Ω → 𝒳 × ℤˣ) (hS_meas : ∀ i, Measurable (S i))
    (hS_indep : iIndepFun S μ) (hS_law : ∀ i, μ.map (S i) = P)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω |
      scoreRisk P (suffixAvgPred d ℋ k (fun i ↦ S i ω)) ≤
        optBinaryRisk P ℋ + 17000 * (√(optBinaryRisk P ℋ * ((d : ℝ) + Real.log (3 / δ)) / k) +
          ((d : ℝ) + Real.log (3 / δ)) / k)} := by
  classical
  let LStar : ℝ := optBinaryRisk P ℋ
  by_cases hatt : ∃ hStar ∈ ℋ, binaryRisk P hStar = LStar
  · obtain ⟨hStar, hhStar_mem, hhStar_eq⟩ := hatt
    have hfixed := measureReal_scoreRisk_suffixAvgPred_fixed_le P hd hℋ hℋ_meas htr hvc hk
      hhStar_mem μ S hS_meas hS_indep hS_law δ hδ0 hδ1
    rwa [hhStar_eq] at hfixed
  · push Not at hatt
    have hne : (binaryRisk P '' ℋ).Nonempty := hℋ.image _
    have hbdd : BddBelow (binaryRisk P '' ℋ) :=
      ⟨0, by rintro _ ⟨g, _, rfl⟩; exact binaryRisk_nonneg P g⟩
    have hle_inf : ∀ h ∈ ℋ, LStar ≤ binaryRisk P h := fun h hh ↦ optBinaryRisk_le P hh
    have hlt_inf : ∀ h ∈ ℋ, LStar < binaryRisk P h := fun h hh ↦
      lt_of_le_of_ne (hle_inf h hh) (hatt h hh).symm
    have hex0 : ∃ h ∈ ℋ, binaryRisk P h < LStar + (1 : ℝ) := by
      have hlt' : sInf (binaryRisk P '' ℋ) < LStar + (1 : ℝ) := by
        rw [← optBinaryRisk_def]; exact lt_add_of_pos_right LStar zero_lt_one
      obtain ⟨_, ⟨h, hh, hy_eq⟩, hy⟩ := exists_lt_of_csInf_lt hne hlt'
      subst hy_eq; exact ⟨h, hh, hy⟩
    have hex_step : ∀ (r : ℝ), LStar < r → ∀ m : ℕ,
        ∃ h ∈ ℋ, binaryRisk P h < min r (LStar + (1 : ℝ) / ((m : ℝ) + 2)) := by
      intro r hr m
      have hlt_min : sInf (binaryRisk P '' ℋ) < min r (LStar + (1 : ℝ) / ((m : ℝ) + 2)) := by
        rw [← optBinaryRisk_def]
        exact lt_min hr (lt_add_of_pos_right LStar (by positivity))
      obtain ⟨_, ⟨h, hh, hy_eq⟩, hy⟩ := exists_lt_of_csInf_lt hne hlt_min
      subst hy_eq; exact ⟨h, hh, hy⟩
    let hSeq : ℕ → {h : 𝒳 → ℤˣ // h ∈ ℋ} := Nat.rec
      ⟨Classical.choose hex0, (Classical.choose_spec hex0).1⟩ (fun m prev ↦
        ⟨Classical.choose (hex_step (binaryRisk P prev.1) (hlt_inf prev.1 prev.2) m),
          (Classical.choose_spec (hex_step (binaryRisk P prev.1) (hlt_inf prev.1 prev.2) m)).1⟩)
    have hSeq_anti : ∀ m : ℕ, binaryRisk P (hSeq (m + 1)).1 ≤ binaryRisk P (hSeq m).1 := fun m ↦
      ((Classical.choose_spec
        (hex_step (binaryRisk P (hSeq m).1) (hlt_inf _ (hSeq m).2) m)).2.trans_le
        (min_le_left _ _)).le
    have hSeq_ub : ∀ m : ℕ, binaryRisk P (hSeq m).1 ≤ LStar + (1 : ℝ) / ((m : ℝ) + 1) :=
      fun m ↦ by
        cases m with
        | zero =>
          have h0 : binaryRisk P (hSeq 0).1 < LStar + (1 : ℝ) := (Classical.choose_spec hex0).2
          simpa using h0.le
        | succ m =>
          have h1 := ((Classical.choose_spec
            (hex_step (binaryRisk P (hSeq m).1) (hlt_inf _ (hSeq m).2) m)).2.trans_le
            (min_le_right _ _)).le
          change binaryRisk P (hSeq (m + 1)).1 ≤ LStar + (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)
          convert h1 using 2; push_cast; ring
    have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hSeq_tendsto : Tendsto (fun m : ℕ ↦ binaryRisk P (hSeq m).1) atTop (nhds LStar) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := LStar)).add hdiv)
        (fun m ↦ hle_inf _ (hSeq m).2) hSeq_ub
    let B : ℝ := (d : ℝ) + Real.log (3 / δ)
    let bound : ℝ → ℝ := fun r ↦ r + 17000 * (√(r * B / k) + B / k)
    have hB_nn : 0 ≤ B := by
      have hb_nn : 0 ≤ Real.log (3 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      dsimp only [B]; linarith
    have hbound_mono : Monotone bound := fun r₁ r₂ hr ↦ by
      have hsqrt_mono : √(r₁ * B / k) ≤ √(r₂ * B / k) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr hB_nn) (Nat.cast_nonneg k))
      dsimp only [bound]; linarith
    have hbound_cont : Continuous bound := continuous_id.add (continuous_const.mul
      (((continuous_id.mul continuous_const).div_const _).sqrt.add continuous_const))
    let f : Ω → ℝ := fun ω ↦ scoreRisk P (suffixAvgPred d ℋ k (fun i ↦ S i ω))
    have hf_meas : Measurable f :=
      (measurable_scoreRisk_comp P (suffixAvgPred d ℋ k)
        (measurable_uncurry_suffixAvgPred d hℋ_meas htr k)).comp (measurable_pi_iff.mpr hS_meas)
    let E : ℕ → Set Ω := fun m ↦ {ω | f ω ≤ bound (binaryRisk P (hSeq m).1)}
    have hE_inter : (⋂ m : ℕ, E m) = {ω | f ω ≤ bound LStar} := by
      ext ω; simp only [Set.mem_iInter, E, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ge_of_tendsto (hbound_cont.continuousAt.tendsto.comp hSeq_tendsto)
        (Eventually.of_forall h), fun h m ↦ h.trans (hbound_mono (hle_inf _ (hSeq m).2))⟩
    have hμ_tendsto :
        Tendsto (fun m : ℕ ↦ μ.real (E m)) atTop (nhds (μ.real (⋂ m : ℕ, E m))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iInter_atTop (fun m ↦ (measurableSet_le hf_meas
          measurable_const).nullMeasurableSet)
          (antitone_nat_of_succ_le fun m ω hω ↦ hω.trans (hbound_mono (hSeq_anti m)))
          ⟨0, measure_ne_top μ _⟩)
    rw [hE_inter] at hμ_tendsto
    exact ge_of_tendsto hμ_tendsto (Eventually.of_forall fun m ↦
      measureReal_scoreRisk_suffixAvgPred_fixed_le P hd hℋ hℋ_meas htr hvc hk (hSeq m).2
        μ S hS_meas hS_indep hS_law δ hδ0 hδ1)

end SuffixAveragingTheorem

/-! ### 2. Fubini Threshold-Integration Identity (`\inf_{h \in \mathcal{T}_p} L(h) \le L(p)`) -/

section ThresholdFubini

private lemma intervalIntegral_threshRule_ne_eq_abs {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (y : ℤˣ) :
    ∫ u in (-1 : ℝ)..1, (if (if u ≤ a then (1 : ℤˣ) else -1) ≠ y then (1 : ℝ) else 0) =
      |a - ((y : ℤ) : ℝ)| := by
  have hmeas_int : ∀ u : ℝ,
      Measurable (fun u : ℝ ↦ if (if u ≤ a then (1 : ℤˣ) else -1) ≠ y then (1 : ℝ) else 0) :=
    fun _ ↦ by
      have hset : MeasurableSet {u : ℝ | (if u ≤ a then (1 : ℤˣ) else -1) = 1} := by
        have heq : {u : ℝ | (if u ≤ a then (1 : ℤˣ) else -1) = 1} = {u : ℝ | u ≤ a} := by
          ext u; by_cases h : u ≤ a <;> simp [h]
        rw [heq]; exact measurableSet_le measurable_id measurable_const
      exact Measurable.ite (measurableSet_units_int_ne
        ((measurable_units_int_iff _).mpr hset) measurable_const)
        measurable_const measurable_const
  have hint_left : IntervalIntegrable
      (fun u : ℝ ↦ if (if u ≤ a then (1 : ℤˣ) else -1) ≠ y then (1 : ℝ) else 0) volume (-1) a :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' (hmeas_int 0).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by dsimp; split_ifs <;> norm_num)
  have hint_right : IntervalIntegrable
      (fun u : ℝ ↦ if (if u ≤ a then (1 : ℤˣ) else -1) ≠ y then (1 : ℝ) else 0) volume a 1 :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' (hmeas_int 0).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by dsimp; split_ifs <;> norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  rcases Int.units_eq_one_or y with rfl | rfl
  · have hl : ∫ u in (-1 : ℝ)..a,
        (if (if u ≤ a then (1 : ℤˣ) else -1) ≠ 1 then (1 : ℝ) else 0) = 0 := by
      have hcongr : ∫ u in (-1 : ℝ)..a,
          (if (if u ≤ a then (1 : ℤˣ) else -1) ≠ 1 then (1 : ℝ) else 0) =
          ∫ _u in (-1 : ℝ)..a, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le ha.1] at hu
        simp [hu.2]
      rw [hcongr, intervalIntegral.integral_zero]
    have hr : ∫ u in a..1,
        (if (if u ≤ a then (1 : ℤˣ) else -1) ≠ 1 then (1 : ℝ) else 0) = 1 - a := by
      have hcongr : ∫ u in a..1,
          (if (if u ≤ a then (1 : ℤˣ) else -1) ≠ 1 then (1 : ℝ) else 0) =
          ∫ _u in a..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
        rw [Set.uIoc_of_le ha.2] at hu
        have hnot : ¬ u ≤ a := not_le.mpr hu.1
        simp [hnot]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [hl, hr, zero_add]
    simp only [Units.val_one, Int.cast_one]
    rw [abs_of_nonpos (by linarith [ha.2]), neg_sub]
  · have hl : ∫ u in (-1 : ℝ)..a,
        (if (if u ≤ a then (1 : ℤˣ) else -1) ≠ -1 then (1 : ℝ) else 0) = a - (-1) := by
      have hcongr : ∫ u in (-1 : ℝ)..a,
          (if (if u ≤ a then (1 : ℤˣ) else -1) ≠ -1 then (1 : ℝ) else 0) =
          ∫ _u in (-1 : ℝ)..a, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le ha.1] at hu
        simp [hu.2]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hr : ∫ u in a..1,
        (if (if u ≤ a then (1 : ℤˣ) else -1) ≠ -1 then (1 : ℝ) else 0) = 0 := by
      have hcongr : ∫ u in a..1,
          (if (if u ≤ a then (1 : ℤˣ) else -1) ≠ -1 then (1 : ℝ) else 0) =
          ∫ _u in a..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
        rw [Set.uIoc_of_le ha.2] at hu
        have hnot : ¬ u ≤ a := not_le.mpr hu.1
        simp [hnot]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hl, hr, add_zero]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
    rw [abs_of_nonneg (by linarith [ha.1])]

private lemma integrable_uncurry_threshRule_ne {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] {p : 𝒳 → ℝ} (hp_meas : Measurable p) :
    Integrable (Function.uncurry fun (u : ℝ) (z : 𝒳 × ℤˣ) ↦
      if threshRule p u z.1 ≠ z.2 then (1 : ℝ) else 0)
      ((volume.restrict (Set.uIoc (-1 : ℝ) 1)).prod P) := by
  have h1 : MeasurableSet {uz : ℝ × (𝒳 × ℤˣ) | threshRule p uz.1 uz.2.1 = 1} := by
    have heq : {uz : ℝ × (𝒳 × ℤˣ) | threshRule p uz.1 uz.2.1 = 1} =
        {uz : ℝ × (𝒳 × ℤˣ) | uz.1 ≤ p uz.2.1} := by
      ext uz; by_cases h : uz.1 ≤ p uz.2.1 <;> simp [threshRule_apply, h]
    rw [heq]
    exact measurableSet_le measurable_fst (hp_meas.comp (measurable_fst.comp measurable_snd))
  have hmeas : Measurable (Function.uncurry fun (u : ℝ) (z : 𝒳 × ℤˣ) ↦
      if threshRule p u z.1 ≠ z.2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_units_int_ne ((measurable_units_int_iff _).mpr h1)
      (measurable_snd.comp measurable_snd)) measurable_const measurable_const
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun uz ↦ by
    rw [Real.norm_eq_abs]; dsimp [Function.uncurry]; split_ifs <;> norm_num)

/-- **Fubini threshold-integration identity**: for any measurable $p : \mathcal{X} \to [-1, 1]$,
$\frac{1}{2} \int_{-1}^1 L(x \mapsto 2\,\mathbf{1}\{p(x) \ge u\} - 1)\,du = L(p)$. -/
theorem half_intervalIntegral_binaryRisk_threshRule_eq_scoreRisk
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {p : 𝒳 → ℝ} (hp_meas : Measurable p) (hp_range : ∀ x, p x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, binaryRisk P (threshRule p u) = scoreRisk P p := by
  have h_eq : (fun u : ℝ ↦ binaryRisk P (threshRule p u)) =
      fun u : ℝ ↦ ∫ z : 𝒳 × ℤˣ, (if threshRule p u z.1 ≠ z.2 then (1 : ℝ) else 0) ∂P :=
    funext fun u ↦ binaryRisk_eq_integral P (measurable_threshRule hp_meas u)
  rw [h_eq, intervalIntegral_integral_swap (integrable_uncurry_threshRule_ne P hp_meas),
    scoreRisk_def]
  congr 1
  refine integral_congr_ae (ae_of_all P fun z ↦ ?_)
  simp_rw [threshRule_apply]
  exact intervalIntegral_threshRule_ne_eq_abs (hp_range z.1) z.2

/-- **Threshold class infimum bound**: for any measurable $p : \mathcal{X} \to [-1, 1]$,
$\inf_{h \in \mathcal{T}_p} L(h) \le L(p)$. -/
theorem sInf_binaryRisk_thresholdClass_le_scoreRisk
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {p : 𝒳 → ℝ} (hp_meas : Measurable p) (hp_range : ∀ x, p x ∈ Set.Icc (-1 : ℝ) 1) :
    sInf (binaryRisk P '' thresholdClass p) ≤ scoreRisk P p := by
  let m : ℝ := sInf (binaryRisk P '' thresholdClass p)
  have hbdd : BddBelow (binaryRisk P '' thresholdClass p) :=
    ⟨0, by rintro _ ⟨g, _, rfl⟩; exact binaryRisk_nonneg P g⟩
  have hm_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1, m ≤ binaryRisk P (threshRule p u) := fun u hu ↦
    csInf_le hbdd ⟨threshRule p u, threshRule_mem_thresholdClass p hu, rfl⟩
  have hint_prod := integrable_uncurry_threshRule_ne P hp_meas
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ binaryRisk P (threshRule p u)) volume (-1) 1 := by
    have h_eq : (fun u : ℝ ↦ binaryRisk P (threshRule p u)) =
        fun u : ℝ ↦ ∫ z : 𝒳 × ℤˣ, (if threshRule p u z.1 ≠ z.2 then (1 : ℝ) else 0) ∂P :=
      funext fun u ↦ binaryRisk_eq_integral P (measurable_threshRule hp_meas u)
    rw [h_eq]
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr ?_
    have hint_left : Integrable (fun u : ℝ ↦ ∫ z : 𝒳 × ℤˣ,
        (if threshRule p u z.1 ≠ z.2 then (1 : ℝ) else 0) ∂P)
        (volume.restrict (Set.uIoc (-1 : ℝ) 1)) := by
      simpa [Function.uncurry] using hint_prod.integral_prod_left
    rwa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hint_left
  have hmono : ∫ _u in (-1 : ℝ)..1, m ≤ ∫ u in (-1 : ℝ)..1, binaryRisk P (threshRule p u) :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint_u hm_le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hhalf := half_intervalIntegral_binaryRisk_threshRule_eq_scoreRisk P hp_meas hp_range
  change m ≤ scoreRisk P p
  linarith

end ThresholdFubini

/-! ### 3. Deterministic PAC Learner and Optimal Agnostic Risk Bounds (`\Cref{thm:pac}`) -/

section OptimalPACLearner

/-- **Deterministic optimal agnostic PAC learner** (`\Cref{thm:pac}`): for $n \ge 6$ with
$k = \lfloor n / 3 \rfloor$, splits the sample into a training block of size $2k - 1$ to form the
suffix-averaged predictor `suffixAvgPred d ℋ k` and an independent validation block of size $k$ to
select a threshold classifier via `valThresholdERM`; for $n < 6$, returns `constNegRule`. -/
def pacLearner {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {n : ℕ}
    (S : Fin n → 𝒳 × ℤˣ) : 𝒳 → ℤˣ :=
  if hn : 6 ≤ n then
    let k := n / 3
    let S_tr : Fin (2 * k - 1) → 𝒳 × ℤˣ := fun i ↦ S ⟨i.1, by omega⟩
    let S_val : Fin k → 𝒳 × ℤˣ := fun j ↦ S ⟨2 * k + j.1, by omega⟩
    valThresholdERM (suffixAvgPred d ℋ k S_tr) S_val
  else
    constNegRule

private abbrev depValCand {𝒳 α : Type*} (q : α → 𝒳 → ℝ) {k : ℕ}
    (a : α) (S : Fin k → 𝒳 × ℤˣ) : Option (Fin k) → 𝒳 → ℤˣ :=
  Option.rec constNegRule (fun j ↦ threshRule (q a) (q a (S j).1))

private abbrev depBestValCand {𝒳 α : Type*} (q : α → 𝒳 → ℝ) {k : ℕ}
    (a : α) (S : Fin k → 𝒳 × ℤˣ) : ℕ → Option (Fin k) :=
  Nat.rec (motive := fun _ ↦ Option (Fin k)) none fun m prev ↦
    if h : m < k then
      if empErrCount S (depValCand q a S (some ⟨m, h⟩)) < empErrCount S (depValCand q a S prev)
      then some ⟨m, h⟩ else prev
    else prev

private lemma measurable_depEmpErrCount {𝒳 α : Type*} [MeasurableSpace 𝒳] [MeasurableSpace α]
    {q : α → 𝒳 → ℝ} (hq : Measurable (Function.uncurry q)) {k : ℕ} (c : Option (Fin k)) :
    Measurable (fun p : α × (Fin k → 𝒳 × ℤˣ) ↦ empErrCount p.2 (depValCand q p.1 p.2 c)) := by
  have hterm : ∀ i : Fin k, Measurable (fun p : α × (Fin k → 𝒳 × ℤˣ) ↦
      if depValCand q p.1 p.2 c (p.2 i).1 ≠ (p.2 i).2 then (1 : ℕ) else 0) := fun i ↦ by
    have h1 : Measurable (fun p : α × (Fin k → 𝒳 × ℤˣ) ↦
        depValCand q p.1 p.2 c (p.2 i).1) := by
      rw [measurable_units_int_iff]
      cases c with
      | none => simp [depValCand]
      | some j =>
        have hxj : Measurable (fun p : α × (Fin k → 𝒳 × ℤˣ) ↦
            q p.1 (p.2 j).1) :=
          hq.comp (measurable_fst.prodMk
            (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))
        have hxi : Measurable (fun p : α × (Fin k → 𝒳 × ℤˣ) ↦
            q p.1 (p.2 i).1) :=
          hq.comp (measurable_fst.prodMk
            (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
        convert measurableSet_le hxj hxi using 1
        ext p; by_cases h : q p.1 (p.2 j).1 ≤ q p.1 (p.2 i).1 <;> simp [depValCand, h]
    exact Measurable.ite (measurableSet_units_int_ne h1
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))
      measurable_const measurable_const
  convert Finset.measurable_sum Finset.univ fun i _ ↦ hterm i using 1
  ext p; simp [empErrCount_def, Finset.card_filter]

private lemma measurableSet_depBestValCand_eq {𝒳 α : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace α] {q : α → 𝒳 → ℝ} (hq : Measurable (Function.uncurry q)) {k : ℕ}
    (m : ℕ) (c : Option (Fin k)) :
    MeasurableSet {p : α × (Fin k → 𝒳 × ℤˣ) | depBestValCand q p.1 p.2 m = c} := by
  induction m generalizing c with
  | zero => by_cases h : (none : Option (Fin k)) = c <;> simp [depBestValCand, h]
  | @succ m ih =>
    let prev : α × (Fin k → 𝒳 × ℤˣ) → Option (Fin k) := fun p ↦ depBestValCand q p.1 p.2 m
    change MeasurableSet {p : α × (Fin k → 𝒳 × ℤˣ) | (if h : m < k then
      if empErrCount p.2 (depValCand q p.1 p.2 (some ⟨m, h⟩)) <
        empErrCount p.2 (depValCand q p.1 p.2 (prev p))
      then some ⟨m, h⟩ else prev p else prev p) = c}
    split_ifs with hm
    · let cand : Option (Fin k) := some ⟨m, hm⟩
      have hprev_err : Measurable (fun p : α × (Fin k → 𝒳 × ℤˣ) ↦
          empErrCount p.2 (depValCand q p.1 p.2 (prev p))) := by
        have heq : (fun p : α × (Fin k → 𝒳 × ℤˣ) ↦
            empErrCount p.2 (depValCand q p.1 p.2 (prev p))) = fun p ↦
            ∑ d : Option (Fin k),
              if prev p = d then empErrCount p.2 (depValCand q p.1 p.2 d) else 0 := by
          ext p; rw [Finset.sum_eq_single (prev p)]
          · simp
          · intro d _ hd; simp [Ne.symm hd]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun d _ ↦
          Measurable.ite (ih d) (measurable_depEmpErrCount hq d) measurable_const
      let A : Set (α × (Fin k → 𝒳 × ℤˣ)) := {p |
        empErrCount p.2 (depValCand q p.1 p.2 cand) <
          empErrCount p.2 (depValCand q p.1 p.2 (prev p))}
      have hA : MeasurableSet A :=
        measurableSet_lt (measurable_depEmpErrCount hq cand) hprev_err
      have hset : {p : α × (Fin k → 𝒳 × ℤˣ) | (if p ∈ A then cand else prev p) = c} =
          (A ∩ {p | cand = c}) ∪ (Aᶜ ∩ {p | prev p = c}) := by
        ext p; by_cases hp : p ∈ A <;> simp [hp]
      change MeasurableSet {p : α × (Fin k → 𝒳 × ℤˣ) | (if p ∈ A then cand else prev p) = c}
      rw [hset]
      exact (hA.inter (by by_cases h : cand = c <;> simp [h])).union (hA.compl.inter (ih c))
    · exact ih c

private lemma measurable_depValThresholdERM {𝒳 α : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace α] {q : α → 𝒳 → ℝ} (hq : Measurable (Function.uncurry q)) (k : ℕ) :
    Measurable (fun px : (α × (Fin k → 𝒳 × ℤˣ)) × 𝒳 ↦
      valThresholdERM (q px.1.1) px.1.2 px.2) := by
  rw [measurable_units_int_iff]
  have hset : {px : (α × (Fin k → 𝒳 × ℤˣ)) × 𝒳 |
      valThresholdERM (q px.1.1) px.1.2 px.2 = 1} = ⋃ j : Fin k,
        ({p : α × (Fin k → 𝒳 × ℤˣ) | depBestValCand q p.1 p.2 k = some j} ×ˢ Set.univ) ∩
        {px : (α × (Fin k → 𝒳 × ℤˣ)) × 𝒳 | q px.1.1 (px.1.2 j).1 ≤ q px.1.1 px.2} := by
    ext ⟨⟨a, S⟩, x⟩
    have hval_eq : valThresholdERM (q a) S x = depValCand q a S (depBestValCand q a S k) x := by
      rw [valThresholdERM_def]
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_ofPred_eq, hval_eq]
    rcases hc : depBestValCand q a S k with _ | j₀
    · simp [depValCand]
    · exact ⟨fun h1 ↦ ⟨j₀, rfl, by by_contra hnle; simp [depValCand, hnle] at h1⟩,
        fun ⟨j, hj, hle⟩ ↦ by obtain rfl : j₀ = j := Option.some.inj hj; simp [depValCand, hle]⟩
  rw [hset]
  refine MeasurableSet.iUnion fun j ↦
    (MeasurableSet.prod (measurableSet_depBestValCand_eq hq k (some j))
      MeasurableSet.univ).inter ?_
  exact measurableSet_le
    (hq.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))))
    (hq.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- Joint measurability of `(S, x) ↦ pacLearner d ℋ S x` when `ℋ` consists of measurable
classifiers and has countable trace. -/
theorem measurable_uncurry_pacLearner {𝒳 : Type*} [MeasurableSpace 𝒳] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (n : ℕ) :
    Measurable (Function.uncurry (pacLearner d ℋ (n := n))) := by
  by_cases hn : 6 ≤ n
  · let k := n / 3
    let projTr : (Fin n → 𝒳 × ℤˣ) → (Fin (2 * k - 1) → 𝒳 × ℤˣ) :=
      fun S i ↦ S ⟨i.1, by omega⟩
    let projVal : (Fin n → 𝒳 × ℤˣ) → (Fin k → 𝒳 × ℤˣ) :=
      fun S j ↦ S ⟨2 * k + j.1, by omega⟩
    have hprojTr : Measurable projTr :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin n)
    have hprojVal : Measurable projVal :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨2 * k + j.1, by omega⟩ : Fin n)
    have heq : Function.uncurry (pacLearner d ℋ (n := n)) =
        fun px : (Fin n → 𝒳 × ℤˣ) × 𝒳 ↦
          valThresholdERM (suffixAvgPred d ℋ k (projTr px.1)) (projVal px.1) px.2 := by
      ext ⟨S, x⟩; simp [pacLearner, hn, k, projTr, projVal]
    rw [heq]
    exact (measurable_depValThresholdERM
      (measurable_uncurry_suffixAvgPred d hℋ_meas htr k) k).comp
      ((hprojTr.comp measurable_fst).prodMk (hprojVal.comp measurable_fst) |>.prodMk
        measurable_snd)
  · have heq : Function.uncurry (pacLearner d ℋ (n := n)) = fun _ ↦ (-1 : ℤˣ) := by
      ext ⟨S, x⟩; simp [pacLearner, hn]
    rw [heq]
    exact measurable_const

private lemma log_fortyEight_lt_four : Real.log 48 < 4 := by
  have h48 : (48 : ℝ) = 3 * 2 ^ 4 := by norm_num
  rw [h48, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith [Real.log_three_lt_d9, Real.log_two_lt_d9]

private lemma pac_split_rate_algebra {k n : ℕ} (hk : 1 ≤ k) (hn6 : 6 ≤ n) (hk_eq : k = n / 3)
    {L b B L_p L_hat : ℝ} (hL_nn : 0 ≤ L) (hb_nn : 0 ≤ b) (hb_le : b ≤ B)
    (hLp : L_p ≤ L + 17000 * (√(L * B / k) + B / k))
    (hLhat : L_hat ≤ L_p + 223000 * (√(L_p * b / k) + b / k)) :
    L_hat ≤ L + 2e8 * (√(L * B / n) + B / n) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hB_nn : 0 ≤ B := hb_nn.trans hb_le
  let A : ℝ := √(L * B / k) + B / k
  have hA_nn : 0 ≤ A := add_nonneg (Real.sqrt_nonneg _) (div_nonneg hB_nn hk_pos.le)
  have hb_k_le : b / k ≤ A := (div_le_div_of_nonneg_right hb_le hk_pos.le).trans
    (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hsqrt_Lb_le : √(L * b / k) ≤ A :=
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb_le hL_nn) hk_pos.le)).trans
      (le_add_of_nonneg_right (div_nonneg hB_nn hk_pos.le))
  have hsqrt_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → √(x + y) ≤ √x + √y := fun x y hx hy ↦ by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
    refine Real.sqrt_le_sqrt ?_; rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  have hsqrt_Lp : √(L_p * b / k) ≤ 132 * A := by
    have hmul_le : L_p * b / k ≤ L * b / k + 17000 * A * (b / k) := by
      have h1 : (L + 17000 * A) * b / k = L * b / k + 17000 * A * (b / k) := by ring
      calc L_p * b / k ≤ (L + 17000 * A) * b / k :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLp hb_nn) hk_pos.le
        _ = L * b / k + 17000 * A * (b / k) := h1
    have h17000 : √(17000 * A * (b / k)) ≤ 131 * A := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 131 * A)]
      refine Real.sqrt_le_sqrt ?_
      have hAb : A * (b / k) ≤ A ^ 2 := by nlinarith
      nlinarith [sq_nonneg A]
    calc √(L_p * b / k) ≤ √(L * b / k + 17000 * A * (b / k)) := Real.sqrt_le_sqrt hmul_le
      _ ≤ √(L * b / k) + √(17000 * A * (b / k)) :=
          hsqrt_add _ _ (by positivity) (by positivity)
      _ ≤ A + 131 * A := by linarith
      _ = 132 * A := by ring
  have hn_le_6k : (n : ℝ) ≤ 6 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 6 * k)
  have hA_le_n : A ≤ 6 * (√(L * B / n) + B / n) := by
    have h1 : B / k ≤ 6 * (B / n) := by
      rw [div_le_iff₀ hk_pos]
      have hmul : 6 * (B / n) * k = (6 * k / n) * B := by ring
      rw [hmul]
      exact le_mul_of_one_le_left hB_nn ((one_le_div hn_pos).mpr hn_le_6k)
    have h2 : √(L * B / k) ≤ 6 * √(L * B / n) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * √(L * B / n))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ hk_pos]
      have hmul : 6 ^ 2 * (L * B / n) * k = (36 * k / n) * (L * B) := by ring
      rw [hmul]
      exact le_mul_of_one_le_left (mul_nonneg hL_nn hB_nn)
        ((one_le_div hn_pos).mpr (by linarith [hn_le_6k]))
    dsimp only [A]; linarith
  have hconst : (17000 + 223000 * 133) * (6 : ℝ) ≤ 2e8 := by norm_num
  have hR_nn : 0 ≤ √(L * B / n) + B / n :=
    add_nonneg (Real.sqrt_nonneg _) (div_nonneg hB_nn hn_pos.le)
  calc L_hat ≤ L_p + 223000 * (132 * A + A) := by linarith
    _ ≤ L + (17000 + 223000 * 133) * A := by linarith
    _ ≤ L + (17000 + 223000 * 133) * (6 * (√(L * B / n) + B / n)) := by nlinarith
    _ ≤ L + 2e8 * (√(L * B / n) + B / n) := by nlinarith

/-- **Optimal agnostic PAC risk bound** (`\Cref{thm:pac}`, `\eqref{eq:pac-main}`): for every
measurable binary hypothesis class $\mathcal{H}$ with countable trace and VC dimension at most
$d \ge 1$, every distribution $P$, every sample size $n \ge 1$, and every $0 < \delta < 1$, the
deterministic learner `pacLearner d ℋ` achieves, with probability at least $1 - \delta$,
$$L(\widehat h) \le L^* + 2\cdot 10^8 \left(\sqrt{\frac{L^*(d + \log(48/\delta))}{n}} +
\frac{d + \log(48/\delta)}{n}\right).$$ -/
theorem pac_optimal_risk_bound
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (hvc : HasBinaryVCDimLe ℋ d)
    {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin n → Ω → 𝒳 × ℤˣ) (hS_meas : ∀ i, Measurable (S i))
    (hS_indep : iIndepFun S μ) (hS_law : ∀ i, μ.map (S i) = P)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω |
      binaryRisk P (pacLearner d ℋ (fun i ↦ S i ω)) ≤
        optBinaryRisk P ℋ + 2e8 * (√(optBinaryRisk P ℋ * ((d : ℝ) + Real.log (48 / δ)) / n) +
          ((d : ℝ) + Real.log (48 / δ)) / n)} := by
  by_cases hn6 : 6 ≤ n
  · let k := n / 3
    have hk : 1 ≤ k := by omega
    let ν_tr : Measure (Fin (2 * k - 1) → 𝒳 × ℤˣ) := Measure.pi fun _ ↦ P
    let ν_val : Measure (Fin k → 𝒳 × ℤˣ) := Measure.pi fun _ ↦ P
    let LStar : ℝ := optBinaryRisk P ℋ
    let b₄₈ : ℝ := Real.log (48 / δ)
    let B : ℝ := (d : ℝ) + b₄₈
    let E_tr : Set (Fin (2 * k - 1) → 𝒳 × ℤˣ) := {s_tr |
      scoreRisk P (suffixAvgPred d ℋ k s_tr) ≤
        LStar + 17000 * (√(LStar * B / k) + B / k)}
    let E_joint : Set ((Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ)) := {p |
      binaryRisk P (valThresholdERM (suffixAvgPred d ℋ k p.1) p.2) ≤
        scoreRisk P (suffixAvgPred d ℋ k p.1) +
          223000 * (√(scoreRisk P (suffixAvgPred d ℋ k p.1) * b₄₈ / k) + b₄₈ / k)}
    let E_goal : Set ((Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ)) := {p |
      binaryRisk P (valThresholdERM (suffixAvgPred d ℋ k p.1) p.2) ≤
        LStar + 2e8 * (√(LStar * B / n) + B / n)}
    have htr_bound : 1 - δ / 16 ≤ ν_tr.real E_tr := by
      have h := measureReal_scoreRisk_suffixAvgPred_le P hd hℋ hℋ_meas htr hvc hk
        ν_tr (fun i s_tr ↦ s_tr i) (fun i ↦ measurable_pi_apply i)
        (iIndepFun_pi fun _ ↦ aemeasurable_id)
        (fun i ↦ (measurePreserving_eval (fun _ : Fin (2 * k - 1) ↦ P) i).map_eq)
        (δ / 16) (by linarith) (by linarith)
      have hdiv : 3 / (δ / 16) = 48 / δ := by ring
      rwa [hdiv] at h
    have hval_slice : ∀ s_tr : Fin (2 * k - 1) → 𝒳 × ℤˣ,
        1 - δ / 4 ≤ ν_val.real {s_val | (s_tr, s_val) ∈ E_joint} := fun s_tr ↦ by
      let p := suffixAvgPred d ℋ k s_tr
      have hp_meas : Measurable p :=
        (measurable_uncurry_suffixAvgPred d hℋ_meas htr k).comp
          (measurable_const.prodMk measurable_id)
      have hp_range : ∀ x, p x ∈ Set.Icc (-1 : ℝ) 1 := suffixAvgPred_mem_Icc d ℋ hk s_tr
      have hval := measureReal_binaryRisk_valThresholdERM_le P p hp_meas hp_range hk
        ν_val (fun j s_val ↦ s_val j) (fun j ↦ measurable_pi_apply j)
        (iIndepFun_pi fun _ ↦ aemeasurable_id)
        (fun j ↦ (measurePreserving_eval (fun _ : Fin k ↦ P) j).map_eq)
        (δ / 4) (by linarith) (by linarith)
      have hdiv : 12 / (δ / 4) = 48 / δ := by ring
      rw [hdiv] at hval
      have hinf_le : sInf (binaryRisk P '' thresholdClass p) ≤ scoreRisk P p :=
        sInf_binaryRisk_thresholdClass_le_scoreRisk P hp_meas hp_range
      have hb_nn : 0 ≤ b₄₈ := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
      refine hval.trans (measureReal_mono fun s_val hs_val ↦ ?_)
      simp only [E_joint, Set.mem_ofPred_eq] at hs_val ⊢
      have hsqrt_le : √(sInf (binaryRisk P '' thresholdClass p) * b₄₈ / k) ≤
          √(scoreRisk P p * b₄₈ / k) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hinf_le hb_nn) (Nat.cast_nonneg k))
      dsimp only [p] at hinf_le hsqrt_le
      linarith
    have hE_tr_meas : MeasurableSet E_tr := by
      have hm : Measurable (fun s_tr ↦ scoreRisk P (suffixAvgPred d ℋ k s_tr)) :=
        measurable_scoreRisk_comp P (suffixAvgPred d ℋ k)
          (measurable_uncurry_suffixAvgPred d hℋ_meas htr k)
      exact measurableSet_le hm measurable_const
    have hE_joint_meas : MeasurableSet E_joint := by
      have hval_uncurry : Measurable (Function.uncurry
          (fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ) ↦
            valThresholdERM (suffixAvgPred d ℋ k p.1) p.2)) :=
        measurable_depValThresholdERM (measurable_uncurry_suffixAvgPred d hℋ_meas htr k) k
      have hm_lhs : Measurable (fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ) ↦
          binaryRisk P (valThresholdERM (suffixAvgPred d ℋ k p.1) p.2)) := by
        rw [show (fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ) ↦
            binaryRisk P (valThresholdERM (suffixAvgPred d ℋ k p.1) p.2)) = fun p ↦
            ∫ z : 𝒳 × ℤˣ, (if valThresholdERM (suffixAvgPred d ℋ k p.1) p.2 z.1 ≠ z.2
              then (1 : ℝ) else 0) ∂P from funext fun p ↦
          binaryRisk_eq_integral P (hval_uncurry.comp (measurable_const.prodMk measurable_id))]
        exact (Measurable.ite (measurableSet_units_int_ne
          (hval_uncurry.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
          (measurable_snd.comp measurable_snd)) measurable_const
          measurable_const).stronglyMeasurable.integral_prod_right'.measurable
      have hm_score : Measurable (fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ) ↦
          scoreRisk P (suffixAvgPred d ℋ k p.1)) :=
        (measurable_scoreRisk_comp P (suffixAvgPred d ℋ k)
          (measurable_uncurry_suffixAvgPred d hℋ_meas htr k)).comp measurable_fst
      have hm_rhs : Measurable (fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ) ↦
          scoreRisk P (suffixAvgPred d ℋ k p.1) +
            223000 * (√(scoreRisk P (suffixAvgPred d ℋ k p.1) * b₄₈ / k) + b₄₈ / k)) :=
        hm_score.add (measurable_const.mul
          (((hm_score.mul measurable_const).div_const _).sqrt.add measurable_const))
      exact measurableSet_le hm_lhs hm_rhs
    have hE_goal_meas : MeasurableSet E_goal := by
      have hval_uncurry : Measurable (Function.uncurry
          (fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ) ↦
            valThresholdERM (suffixAvgPred d ℋ k p.1) p.2)) :=
        measurable_depValThresholdERM (measurable_uncurry_suffixAvgPred d hℋ_meas htr k) k
      have hm_lhs : Measurable (fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ) ↦
          binaryRisk P (valThresholdERM (suffixAvgPred d ℋ k p.1) p.2)) := by
        rw [show (fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ) ↦
            binaryRisk P (valThresholdERM (suffixAvgPred d ℋ k p.1) p.2)) = fun p ↦
            ∫ z : 𝒳 × ℤˣ, (if valThresholdERM (suffixAvgPred d ℋ k p.1) p.2 z.1 ≠ z.2
              then (1 : ℝ) else 0) ∂P from funext fun p ↦
          binaryRisk_eq_integral P (hval_uncurry.comp (measurable_const.prodMk measurable_id))]
        exact (Measurable.ite (measurableSet_units_int_ne
          (hval_uncurry.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
          (measurable_snd.comp measurable_snd)) measurable_const
          measurable_const).stronglyMeasurable.integral_prod_right'.measurable
      exact measurableSet_le hm_lhs measurable_const
    have hjoint_ge : 1 - 5 * δ / 16 ≤ (ν_tr.prod ν_val).real E_joint := by
      have hprod_ge : ENNReal.ofReal (1 - δ / 4) * ν_tr E_tr ≤ (ν_tr.prod ν_val) E_joint := by
        rw [Measure.prod_apply hE_joint_meas]
        calc ENNReal.ofReal (1 - δ / 4) * ν_tr E_tr
            = ∫⁻ _s_tr in E_tr, ENNReal.ofReal (1 - δ / 4) ∂ν_tr :=
              (setLIntegral_const E_tr _).symm
          _ ≤ ∫⁻ s_tr in E_tr, ν_val {s_val | (s_tr, s_val) ∈ E_joint} ∂ν_tr :=
              setLIntegral_mono' hE_tr_meas fun s_tr _ ↦ by
                have h := ENNReal.ofReal_le_ofReal (hval_slice s_tr)
                rwa [ofReal_measureReal] at h
          _ ≤ ∫⁻ s_tr, ν_val {s_val | (s_tr, s_val) ∈ E_joint} ∂ν_tr :=
              setLIntegral_le_lintegral E_tr _
      have hreal_ge : (1 - δ / 4) * ν_tr.real E_tr ≤ (ν_tr.prod ν_val).real E_joint := by
        have hto := ENNReal.toReal_mono (measure_ne_top (ν_tr.prod ν_val) _) hprod_ge
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hto
      have hmul : (1 - δ / 4) * (1 - δ / 16) ≤ (1 - δ / 4) * ν_tr.real E_tr :=
        mul_le_mul_of_nonneg_left htr_bound (by linarith)
      have hquad : 1 - 5 * δ / 16 ≤ (1 - δ / 4) * (1 - δ / 16) := by nlinarith
      linarith
    have hsub_goal : (E_tr ×ˢ Set.univ) ∩ E_joint ⊆ E_goal := by
      rintro ⟨s_tr, s_val⟩ ⟨htr_mem, hjoint_mem⟩
      simp only [Set.mem_prod, Set.mem_univ, and_true, E_tr, Set.mem_ofPred_eq] at htr_mem
      simp only [E_joint, Set.mem_ofPred_eq] at hjoint_mem
      simp only [E_goal, Set.mem_ofPred_eq]
      have hb_nn : 0 ≤ b₄₈ := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
      have hb_le : b₄₈ ≤ B := by
        have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        dsimp only [B]; linarith
      exact pac_split_rate_algebra hk hn6 rfl (optBinaryRisk_nonneg P ℋ) hb_nn hb_le
        htr_mem hjoint_mem
    have htr_prod_ge : 1 - δ / 16 ≤ (ν_tr.prod ν_val).real (E_tr ×ˢ Set.univ) := by
      rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
      exact htr_bound
    have hinter_ge : 1 - δ ≤ (ν_tr.prod ν_val).real ((E_tr ×ˢ Set.univ) ∩ E_joint) := by
      have hcompl_eq : ((E_tr ×ˢ Set.univ) ∩ E_joint)ᶜ = (E_tr ×ˢ Set.univ)ᶜ ∪ E_jointᶜ :=
        Set.compl_inter _ _
      have hc₁ : (ν_tr.prod ν_val).real (E_tr ×ˢ Set.univ)ᶜ ≤ δ / 16 := by
        have hadd := (measureReal_add_measureReal_compl (μ := ν_tr.prod ν_val)
          (hE_tr_meas.prod MeasurableSet.univ)).trans probReal_univ
        linarith
      have hc₂ : (ν_tr.prod ν_val).real E_jointᶜ ≤ 5 * δ / 16 := by
        have hadd := (measureReal_add_measureReal_compl (μ := ν_tr.prod ν_val)
          hE_joint_meas).trans probReal_univ
        linarith
      have hc_inter : (ν_tr.prod ν_val).real ((E_tr ×ˢ Set.univ) ∩ E_joint)ᶜ ≤ 3 * δ / 8 := by
        rw [hcompl_eq]
        exact (measureReal_union_le _ _).trans (by linarith)
      have hadd := (measureReal_add_measureReal_compl (μ := ν_tr.prod ν_val)
        ((hE_tr_meas.prod MeasurableSet.univ).inter hE_joint_meas)).trans probReal_univ
      linarith
    have hgoal_prod : 1 - δ ≤ (ν_tr.prod ν_val).real E_goal :=
      hinter_ge.trans (measureReal_mono hsub_goal)
    let Φ₁ : Ω → (Fin (2 * k - 1) → 𝒳 × ℤˣ) := fun ω i ↦ S ⟨i.1, by omega⟩ ω
    let Φ₂ : Ω → (Fin k → 𝒳 × ℤˣ) := fun ω j ↦ S ⟨2 * k + j.1, by omega⟩ ω
    let Φ : Ω → (Fin (2 * k - 1) → 𝒳 × ℤˣ) × (Fin k → 𝒳 × ℤˣ) := fun ω ↦ (Φ₁ ω, Φ₂ ω)
    have hΦ₁_meas : Measurable Φ₁ :=
      measurable_pi_iff.mpr fun i ↦ hS_meas ⟨i.1, by omega⟩
    have hΦ₂_meas : Measurable Φ₂ :=
      measurable_pi_iff.mpr fun j ↦ hS_meas ⟨2 * k + j.1, by omega⟩
    have hΦ₁_map : μ.map Φ₁ = ν_tr := by
      let idx1 : Fin (2 * k - 1) → Fin n := fun i ↦ ⟨i.1, by omega⟩
      have hidx1_inj : Function.Injective idx1 := fun a b h ↦
        Fin.ext (by have := congrArg Fin.val h; exact this)
      have hind1 : iIndepFun (fun i : Fin (2 * k - 1) ↦ S (idx1 i)) μ :=
        hS_indep.precomp hidx1_inj
      simpa [Φ₁, ν_tr, hS_law, idx1] using
        (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin (2 * k - 1) ↦
          (hS_meas (idx1 i)).aemeasurable)).mp hind1
    have hΦ₂_map : μ.map Φ₂ = ν_val := by
      let idx2 : Fin k → Fin n := fun j ↦ ⟨2 * k + j.1, by omega⟩
      have hidx2_inj : Function.Injective idx2 := fun a b h ↦ by
        have hv : (idx2 a).1 = (idx2 b).1 := congrArg Fin.val h
        dsimp [idx2] at hv; exact Fin.ext (by omega)
      have hind2 : iIndepFun (fun j : Fin k ↦ S (idx2 j)) μ :=
        hS_indep.precomp hidx2_inj
      simpa [Φ₂, ν_val, hS_law, idx2] using
        (iIndepFun_iff_map_fun_eq_pi_map (fun j : Fin k ↦
          (hS_meas (idx2 j)).aemeasurable)).mp hind2
    let idxSum : Fin (2 * k - 1) ⊕ Fin k → Fin n :=
      Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨2 * k + j.1, by omega⟩)
    have hidx_inj : Function.Injective idxSum := by
      intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl i' =>
          have := congrArg Fin.val h; dsimp [idxSum] at this; exact congrArg Sum.inl (Fin.ext this)
        | inr j' =>
          have := congrArg Fin.val h; dsimp [idxSum] at this; omega
      | inr j =>
        cases b with
        | inl i' =>
          have := congrArg Fin.val h; dsimp [idxSum] at this; omega
        | inr j' =>
          have := congrArg Fin.val h; dsimp [idxSum] at this
          exact congrArg Sum.inr (Fin.ext (by omega))
    have hind_blocks : IndepFun Φ₁ Φ₂ μ := by
      have hsum_ind : iIndepFun (fun x ↦ S (idxSum x)) μ := hS_indep.precomp hidx_inj
      have hsum_eq : Sum.elim (fun (i : Fin (2 * k - 1)) ↦ S ⟨i.1, by omega⟩)
          (fun (j : Fin k) ↦ S ⟨2 * k + j.1, by omega⟩) = fun x ↦ S (idxSum x) := by
        funext x; cases x <;> rfl
      rw [← hsum_eq] at hsum_ind
      exact hsum_ind.indepFun_fun_sumElim
        (fun (i : Fin (2 * k - 1)) ↦ hS_meas ⟨i.1, by omega⟩)
        (fun (j : Fin k) ↦ hS_meas ⟨2 * k + j.1, by omega⟩)
    have hΦ_map : μ.map Φ = ν_tr.prod ν_val := by
      have hp := (indepFun_iff_map_prod_eq_prod_map_map
        hΦ₁_meas.aemeasurable hΦ₂_meas.aemeasurable).mp hind_blocks
      rwa [hΦ₁_map, hΦ₂_map] at hp
    have hpre_eq : Φ ⁻¹' E_goal = {ω |
        binaryRisk P (pacLearner d ℋ (fun i ↦ S i ω)) ≤
          LStar + 2e8 * (√(LStar * B / n) + B / n)} := by
      ext ω; simp only [Set.mem_preimage, E_goal, Set.mem_ofPred_eq, Φ, Φ₁, Φ₂, pacLearner,
        hn6, ↓reduceDIte, k]
    rw [← hpre_eq, measureReal_def]
    rw [← Measure.map_apply (hΦ₁_meas.prodMk hΦ₂_meas) hE_goal_meas, hΦ_map, ← measureReal_def]
    exact hgoal_prod
  · have huniv : {ω |
        binaryRisk P (pacLearner d ℋ (fun i ↦ S i ω)) ≤
          optBinaryRisk P ℋ + 2e8 * (√(optBinaryRisk P ℋ * ((d : ℝ) + Real.log (48 / δ)) / n) +
            ((d : ℝ) + Real.log (48 / δ)) / n)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, pacLearner, hn6, ↓reduceDIte]
      have hrisk_le : binaryRisk P constNegRule ≤ 1 := binaryRisk_le_one P constNegRule
      have hopt_nn : 0 ≤ optBinaryRisk P ℋ := optBinaryRisk_nonneg P ℋ
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hn5 : (n : ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_nn : 0 ≤ Real.log (48 / δ) :=
        Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
      have hdiv_ge : (1 / 5 : ℝ) ≤ ((d : ℝ) + Real.log (48 / δ)) / n := by
        rw [div_le_div_iff₀ (by norm_num) hn_pos]; nlinarith
      have hsqrt_nn : 0 ≤ √(optBinaryRisk P ℋ * ((d : ℝ) + Real.log (48 / δ)) / n) :=
        Real.sqrt_nonneg _
      linarith
    rw [huniv, probReal_univ]; linarith

/-- **Abstract corollary of `pac_optimal_risk_bound`** (`\Cref{thm:pac}`, Abstract): for
$0 < \delta \le 1/2$, with probability at least $1 - \delta$,
$$L(\widehat h) \le L^* + 7\cdot 10^8 \left(\sqrt{\frac{L^*(d + \log(1/\delta))}{n}} +
\frac{d + \log(1/\delta)}{n}\right).$$ -/
theorem pac_optimal_risk_bound_abstract
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (hvc : HasBinaryVCDimLe ℋ d)
    {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin n → Ω → 𝒳 × ℤˣ) (hS_meas : ∀ i, Measurable (S i))
    (hS_indep : iIndepFun S μ) (hS_law : ∀ i, μ.map (S i) = P)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤ μ.real {ω |
      binaryRisk P (pacLearner d ℋ (fun i ↦ S i ω)) ≤
        optBinaryRisk P ℋ + 7e8 * (√(optBinaryRisk P ℋ * ((d : ℝ) + Real.log (1 / δ)) / n) +
          ((d : ℝ) + Real.log (1 / δ)) / n)} := by
  have hmain := pac_optimal_risk_bound P hd hℋ hℋ_meas htr hvc hn μ S hS_meas hS_indep hS_law
    δ hδ0 (by linarith)
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hlog_split : Real.log (48 / δ) = Real.log 48 + Real.log (1 / δ) := by
    rw [show (48 : ℝ) / δ = 48 * (1 / δ) by ring]
    exact Real.log_mul (by norm_num) (one_div_pos.mpr hδ0).ne'
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog1_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hB_le : (d : ℝ) + Real.log (48 / δ) ≤ (7 / 2 : ℝ) * ((d : ℝ) + Real.log (1 / δ)) := by
    rw [hlog_split]
    have hlog48 := log_fortyEight_lt_four
    have hlog2 : (0.69 : ℝ) < Real.log (1 / δ) := by
      have h1 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h1]
    nlinarith
  have hL_nn : 0 ≤ optBinaryRisk P ℋ := optBinaryRisk_nonneg P ℋ
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdiv_le : ((d : ℝ) + Real.log (48 / δ)) / n ≤
      (7 / 2 : ℝ) * (((d : ℝ) + Real.log (1 / δ)) / n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hB_le hn_nn
  have hsqrt_le : √(optBinaryRisk P ℋ * ((d : ℝ) + Real.log (48 / δ)) / n) ≤
      (7 / 2 : ℝ) * √(optBinaryRisk P ℋ * ((d : ℝ) + Real.log (1 / δ)) / n) := by
    rw [← Real.sqrt_sq (by positivity :
      (0 : ℝ) ≤ (7 / 2 : ℝ) * √(optBinaryRisk P ℋ * ((d : ℝ) + Real.log (1 / δ)) / n))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn_nn
    have hpow_le : (7 / 2 : ℝ) * ((d : ℝ) + Real.log (1 / δ)) ≤
        (7 / 2 : ℝ) ^ 2 * ((d : ℝ) + Real.log (1 / δ)) := by
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) + Real.log (1 / δ) by linarith]
    calc optBinaryRisk P ℋ * ((d : ℝ) + Real.log (48 / δ))
        ≤ optBinaryRisk P ℋ * ((7 / 2 : ℝ) * ((d : ℝ) + Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_left hB_le hL_nn
      _ ≤ optBinaryRisk P ℋ * ((7 / 2 : ℝ) ^ 2 * ((d : ℝ) + Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_left hpow_le hL_nn
      _ = (7 / 2 : ℝ) ^ 2 * (optBinaryRisk P ℋ * ((d : ℝ) + Real.log (1 / δ))) := by ring
  linarith

/-- Attained-minimizer corollary of `pac_optimal_risk_bound`: when some $h^* \in \mathcal{H}$
attains the infimum population binary risk over $\mathcal{H}$, `optBinaryRisk P ℋ` simplifies to
`binaryRisk P hStar`. -/
theorem pac_optimal_risk_bound_attained
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (hvc : HasBinaryVCDimLe ℋ d)
    {hStar : 𝒳 → ℤˣ} (hhStar : hStar ∈ ℋ) (hmin : ∀ h ∈ ℋ, binaryRisk P hStar ≤ binaryRisk P h)
    {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin n → Ω → 𝒳 × ℤˣ) (hS_meas : ∀ i, Measurable (S i))
    (hS_indep : iIndepFun S μ) (hS_law : ∀ i, μ.map (S i) = P)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω |
      binaryRisk P (pacLearner d ℋ (fun i ↦ S i ω)) ≤
        binaryRisk P hStar + 2e8 * (√(binaryRisk P hStar * ((d : ℝ) + Real.log (48 / δ)) / n) +
          ((d : ℝ) + Real.log (48 / δ)) / n)} := by
  have hopt_eq : optBinaryRisk P ℋ = binaryRisk P hStar := le_antisymm
    (optBinaryRisk_le P hhStar)
    (by
      rw [optBinaryRisk_def]
      exact le_csInf (hℋ.image _) (by rintro _ ⟨h, hh, rfl⟩; exact hmin h hh))
  have hmain := pac_optimal_risk_bound P hd hℋ hℋ_meas htr hvc hn μ S hS_meas hS_indep hS_law
    δ hδ0 hδ1
  rwa [hopt_eq] at hmain

/-- Countable-class corollary of `pac_optimal_risk_bound`: when `[Countable ℋ]`, countable trace
holds automatically via `HasCountableTrace.of_countable`. -/
theorem pac_optimal_risk_bound_countable
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty) [Countable ℋ]
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (hvc : HasBinaryVCDimLe ℋ d)
    {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin n → Ω → 𝒳 × ℤˣ) (hS_meas : ∀ i, Measurable (S i))
    (hS_indep : iIndepFun S μ) (hS_law : ∀ i, μ.map (S i) = P)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω |
      binaryRisk P (pacLearner d ℋ (fun i ↦ S i ω)) ≤
        optBinaryRisk P ℋ + 2e8 * (√(optBinaryRisk P ℋ * ((d : ℝ) + Real.log (48 / δ)) / n) +
          ((d : ℝ) + Real.log (48 / δ)) / n)} :=
  pac_optimal_risk_bound P hd hℋ hℋ_meas
    (HasCountableTrace.of_countable (Set.countable_coe_iff.mp ‹Countable ℋ›))
    hvc hn μ S hS_meas hS_indep hS_law δ hδ0 hδ1

end OptimalPACLearner

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on `𝒳 := Bool`, `ℋ := {fun x ↦ if x then 1 else -1, fun _ ↦ -1}`,
`d = 1`, `n = 6`, `δ = 1 / 2`, and the uniform distribution `P` on `Bool × ℤˣ` concentrated on
`{(true, 1), (false, -1)}`, verifying that all hypotheses of `pac_optimal_risk_bound` and
`pac_optimal_risk_bound_abstract` hold jointly with `optBinaryRisk P ℋ = 0`. -/
theorem exists_nontrivial_pac_witness :
    ∃ (P : Measure (Bool × ℤˣ)) (_ : IsProbabilityMeasure P)
      (ℋ : Set (Bool → ℤˣ)) (Ω : Type) (_ : MeasurableSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (S : Fin 6 → Ω → Bool × ℤˣ),
      ℋ.Nonempty ∧
      (∀ h ∈ ℋ, Measurable h) ∧
      HasCountableTrace ℋ ∧
      HasBinaryVCDimLe ℋ 1 ∧
      (∀ i, Measurable (S i)) ∧
      iIndepFun S μ ∧
      (∀ i, μ.map (S i) = P) ∧
      optBinaryRisk P ℋ = 0 ∧
      (1 / 2 : ℝ) ≤ μ.real {ω |
        binaryRisk P (pacLearner 1 ℋ (fun i ↦ S i ω)) ≤
          optBinaryRisk P ℋ + 2e8 * (√(optBinaryRisk P ℋ * (1 + Real.log 96) / 6) +
            (1 + Real.log 96) / 6)} ∧
      (1 / 2 : ℝ) ≤ μ.real {ω |
        binaryRisk P (pacLearner 1 ℋ (fun i ↦ S i ω)) ≤
          optBinaryRisk P ℋ + 7e8 * (√(optBinaryRisk P ℋ * (1 + Real.log 2) / 6) +
            (1 + Real.log 2) / 6)} := by
  let P : Measure (Bool × ℤˣ) :=
    (1 / 2 : ENNReal) • Measure.dirac (true, (1 : ℤˣ)) +
      (1 / 2 : ENNReal) • Measure.dirac (false, (-1 : ℤˣ))
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let h₁ : Bool → ℤˣ := fun x ↦ if x then 1 else -1
  let h₀ : Bool → ℤˣ := fun _ ↦ -1
  let ℋ : Set (Bool → ℤˣ) := {h₁, h₀}
  have hℋ_ne : ℋ.Nonempty := ⟨h₁, by simp [ℋ]⟩
  have hℋ_meas : ∀ h ∈ ℋ, Measurable h := fun _ _ ↦ Measurable.of_discrete
  have htr : HasCountableTrace ℋ := HasCountableTrace.of_countable (Set.toFinite ℋ).countable
  have hvc : HasBinaryVCDimLe ℋ 1 := by
    rw [hasBinaryVCDimLe_iff]
    intro T hT
    have hT_univ : T = Finset.univ := Finset.eq_univ_of_card T (by simp [hT])
    refine ⟨fun x ↦ if x.1 then -1 else 1, fun h hh ↦ ?_⟩
    simp only [ℋ, Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    rcases hh with rfl | rfl
    · refine ⟨⟨true, by simp [hT_univ]⟩, ?_⟩
      simp [h₁]
    · refine ⟨⟨false, by simp [hT_univ]⟩, ?_⟩
      simp [h₀]
  have hopt_zero : optBinaryRisk P ℋ = 0 := by
    refine le_antisymm ?_ (optBinaryRisk_nonneg P ℋ)
    refine (optBinaryRisk_le P (show h₁ ∈ ℋ by simp [ℋ])).trans_eq ?_
    rw [binaryRisk_def, measureReal_def]
    have hP_zero : P {z : Bool × ℤˣ | h₁ z.1 ≠ z.2} = 0 := by
      have hm : MeasurableSet {z : Bool × ℤˣ | h₁ z.1 ≠ z.2} :=
        measurableSet_units_int_ne
          ((measurable_units_int_iff (fun z : Bool × ℤˣ ↦ h₁ z.1)).mpr
            (by
              have heq : {z : Bool × ℤˣ | h₁ z.1 = 1} = {true} ×ˢ Set.univ := by
                ext ⟨b, y⟩; cases b <;> simp [h₁]
              rw [heq]
              exact (MeasurableSet.singleton true).prod MeasurableSet.univ))
          measurable_snd
      simp [P, hm, h₁]
    simp [hP_zero]
  let Ω := Fin 6 → Bool × ℤˣ
  let μ : Measure Ω := Measure.pi fun _ : Fin 6 ↦ P
  let S : Fin 6 → Ω → Bool × ℤˣ := fun i ω ↦ ω i
  have hS_meas : ∀ i, Measurable (S i) := fun i ↦ measurable_pi_apply i
  have hS_indep : iIndepFun S μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hS_law : ∀ i, μ.map (S i) = P := fun i ↦
    (measurePreserving_eval (fun _ : Fin 6 ↦ P) i).map_eq
  have hmain := pac_optimal_risk_bound P le_rfl hℋ_ne hℋ_meas htr hvc (by omega : 1 ≤ 6)
    μ S hS_meas hS_indep hS_law (1 / 2) (by norm_num) (by norm_num)
  have habs := pac_optimal_risk_bound_abstract P le_rfl hℋ_ne hℋ_meas htr hvc (by omega : 1 ≤ 6)
    μ S hS_meas hS_indep hS_law (1 / 2) (by norm_num) (by norm_num)
  have hdiv48 : (48 : ℝ) / (1 / 2) = 96 := by norm_num
  have hdiv1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  rw [hdiv48] at hmain
  rw [hdiv1] at habs
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hmain habs
  have h2e8 : (200000000 : ℝ) = 2e8 := by norm_num
  have h7e8 : (700000000 : ℝ) = 7e8 := by norm_num
  refine ⟨P, hP_prob, ℋ, Ω, inferInstance, μ, inferInstance, S,
    hℋ_ne, hℋ_meas, htr, hvc, hS_meas, hS_indep, hS_law, hopt_zero, ?_, ?_⟩
  · simpa only [h2e8] using hmain
  · simpa only [h7e8] using habs

end NonVacuityWitness

end

end Papers.arxiv_2608_06363
