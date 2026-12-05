module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zechun Hu, Ting Ma, Renming Song, Li Wang,
   "The range of once-reinforced random walk on the half-line", arXiv:2602.10721v2,
   https://arxiv.org/abs/2602.10721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10721.GenFunAsymptotics
public import Papers.arxiv_2602_10721.ORRW
public import Papers.arxiv_2602_10721.Tauberian
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.HittingTime

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Generating Function Identity and Asymptotic Moments of the ORRW Range

This module formalizes Lemma 2.4 (the factorial-moment generating function identity
`(2.17)`), Proposition 2.5 (the near-`1` asymptotic behavior of $H_\ell(s)$), Theorem 1.1
(the moment asymptotics of the running maximum / range process $R_n$), and Remark 1.3 (the
$c = 1$ reflected simple symmetric random walk special cases) for the once-reinforced random walk
on the half-line.

## Main declarations

* `Papers.arxiv_2602_10721.IsORRW.integral_risingProd_runningMax_eq_sum`,
  `Papers.arxiv_2602_10721.IsORRW.hFun_eq_hSeriesRHS`: Lemma 2.4 (`(2.17)`), expressing
  `H_ℓ(s) = ∑' n, s^(n+1) 𝔼[R_{n+1} ⋯ (R_{n+1} + ℓ)]` in terms of `hSeriesRHS c ℓ s`.
* `Papers.arxiv_2602_10721.IsORRW.isEquivalent_hFun`: Proposition 2.5, showing
  `H_ℓ(s) ~[𝓝[<] 1] K_ℓ / (1 - s)^((ℓ + 3)/2)`.
* `Papers.arxiv_2602_10721.IsORRW.tendsto_moment_div_sqrt_pow`,
  `Papers.arxiv_2602_10721.IsORRW.isEquivalent_moment_runningMax`,
  `Papers.arxiv_2602_10721.IsORRW.isEquivalent_moment_rangeSet_card`,
  `Papers.arxiv_2602_10721.IsORRW.isEquivalent_first_moment_runningMax`,
  `Papers.arxiv_2602_10721.IsORRW.isEquivalent_second_moment_runningMax`: Theorem 1.1 for any
  `IsORRW c P ℱ X` with `c > 0`, giving the asymptotics of `𝔼[(R_n / √n)^ℓ]` and
  `𝔼[(|ℛ_n| / √n)^ℓ]` (with special cases `ℓ = 1, 2`).
* `Papers.arxiv_2602_10721.IsORRW.isEquivalent_first_moment_c_one`,
  `Papers.arxiv_2602_10721.IsORRW.isEquivalent_second_moment_c_one`: Remark 1.3 for `c = 1`,
  evaluating the limits to `√(π / 2)` and `2G` (Catalan's constant).

## Source correspondence

Corresponds to `Hu-Ma-Song-Wang-3-6-1.tex` (`arXiv:2602.10721v2`):
* Lemma 2.4 (`\label{lem-3.4}`, `\eqref{3.15-a}`): `IsORRW.hFun_eq_hSeriesRHS`.
* Proposition 2.5 (`\label{pro-3.5}`, `\eqref{3.15}`): `IsORRW.isEquivalent_hFun`.
* Theorem 1.1 (`\label{thm-1.1}`): `IsORRW.isEquivalent_moment_runningMax`,
  `IsORRW.tendsto_moment_div_sqrt_pow`, `IsORRW.isEquivalent_moment_rangeSet_card`,
  `IsORRW.isEquivalent_first_moment_runningMax`, `IsORRW.isEquivalent_second_moment_runningMax`.
* Remark 1.3 (`\label{rem-1.2}`): `IsORRW.isEquivalent_first_moment_c_one`,
  `IsORRW.isEquivalent_second_moment_c_one`.

Note: In Section 3 (`(3.5)`, source label `\eqref{4.10}`), the proof of Proposition 2.5 states
`1 + o(t)` rather than `1 + o(1)`; `isEquivalent_hFun` establishes the `1 + o(1)` asymptotic
required by Proposition 2.5, and `Papers/arxiv-2602.10721/Errata.lean` disproves the `o(t)`
remainder rate at `c = 1, ℓ = 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_2602_10721

/-! ### 1. Lemma 3.4: Factorial-moment generating function identity -/

section Lemma34

/-- Factorial-moment generating function
`H_ℓ(s) = ∑' n : ℕ, s ^ (n + 1) * ∫ ω, (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ) ∂P`
(matching `∑_{n=1}^∞ s^n 𝔼[R_n (R_n + 1) ⋯ (R_n + ℓ)]` in `\eqref{3.15-a}`). -/
noncomputable def hFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℕ) (ℓ : ℕ)
    (s : ℝ) : ℝ :=
  ∑' n : ℕ, s ^ (n + 1) * ∫ ω, (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ) ∂P

/-- Definitional unfolding of `hFun`. -/
theorem hFun_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℕ) (ℓ : ℕ)
    (s : ℝ) :
    hFun P X ℓ s =
      ∑' n : ℕ, s ^ (n + 1) * ∫ ω, (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ) ∂P := by
  rfl

private lemma IsORRW.runningMax_le_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (n : ℕ) :
    ∀ᵐ ω ∂P, runningMax X n ω ≤ n :=
  hX.ae_runningMax_le n

private lemma IsORRW.integrable_risingProd_runningMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (n ℓ : ℕ) :
    Integrable (fun ω ↦ (risingProd (runningMax X n ω) ℓ : ℝ)) P := by
  have hRm : Measurable (runningMax X n) :=
    ((adapted_runningMax ((isORRW_def c P ℱ X).mp hX).1 n).mono (ℱ.le n) le_rfl)
  have hmeas : Measurable (fun ω ↦ (risingProd (runningMax X n ω) ℓ : ℝ)) :=
    (measurable_of_countable (fun k ↦ (risingProd k ℓ : ℝ))).comp hRm
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  refine .of_bounded (C := (risingProd n ℓ : ℝ)) ?_
  filter_upwards [hX.runningMax_le_ae n] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast risingProd_mono hω ℓ

private lemma IsORRW.integrable_pow_runningMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (n ℓ : ℕ) :
    Integrable (fun ω ↦ (runningMax X n ω : ℝ) ^ ℓ) P := by
  have hRm : Measurable (runningMax X n) :=
    ((adapted_runningMax ((isORRW_def c P ℱ X).mp hX).1 n).mono (ℱ.le n) le_rfl)
  have hmeas : Measurable (fun ω ↦ (runningMax X n ω : ℝ) ^ ℓ) :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ) ^ ℓ)).comp hRm
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  refine .of_bounded (C := (n : ℝ) ^ ℓ) ?_
  filter_upwards [hX.runningMax_le_ae n] with ω hω
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) ℓ)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hω) ℓ

private lemma IsORRW.ae_rangeHitTime_le_succ_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) :
    ∀ᵐ ω ∂P, ∀ k n : ℕ, rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ) ↔
      k ≤ runningMax X (n + 1) ω :=
  ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦
    hX.rangeHitTime_le_iff_le_runningMax_ae k (n + 1)

/-- Telescoping expectation identity:
`𝔼[risingProd (R_{n+1}) (ℓ + 1)] = (ℓ + 1) ∑_{k=1}^{n+1} risingProd k ℓ * ℙ(S_k ≤ n + 1)`. -/
theorem IsORRW.integral_risingProd_runningMax_eq_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (n ℓ : ℕ) :
    ∫ ω, (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ) ∂P =
      ((ℓ + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 (n + 1),
        (risingProd k ℓ : ℝ) * P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} := by
  have hI_int : ∀ k ∈ Finset.Icc 1 (n + 1),
      Integrable ({ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
        (fun _ ↦ ((ℓ + 1 : ℕ) * risingProd k ℓ : ℝ))) P := fun k _ ↦ by
    have hm : MeasurableSet {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} :=
      ℱ.le (n + 1) _ ((isStoppingTime_rangeHitTime ((isORRW_def c P ℱ X).mp hX).1
        k).measurableSet_le (n + 1))
    exact (integrable_const _).indicator hm
  have hsum_eq : (fun ω ↦ (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.Icc 1 (n + 1),
        {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
          (fun _ ↦ ((ℓ + 1 : ℕ) * risingProd k ℓ : ℝ)) ω := by
    filter_upwards [hX.runningMax_le_ae (n + 1), hX.ae_rangeHitTime_le_succ_iff] with ω hR hiff
    rw [← sum_Icc_risingProd (runningMax X (n + 1) ω) ℓ, Nat.cast_sum]
    have heq_ind : ∑ k ∈ Finset.Icc 1 (n + 1),
          {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
            (fun _ ↦ ((ℓ + 1 : ℕ) * risingProd k ℓ : ℝ)) ω =
        ∑ k ∈ Finset.Icc 1 (n + 1),
          if k ∈ Finset.Icc 1 (runningMax X (n + 1) ω) then
            ((ℓ + 1 : ℕ) * risingProd k ℓ : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      by_cases hle : k ≤ runningMax X (n + 1) ω
      · have hmem : k ∈ Finset.Icc 1 (runningMax X (n + 1) ω) := Finset.mem_Icc.mpr ⟨hk1, hle⟩
        rw [ite_eq_left hmem, Set.indicator_of_mem ((hiff k n).mpr hle)]
      · have hnmem : k ∉ Finset.Icc 1 (runningMax X (n + 1) ω) := fun h ↦
          hle (Finset.mem_Icc.mp h).2
        rw [ite_eq_right hnmem, Set.indicator_of_notMem (fun h ↦ hle ((hiff k n).mp h))]
    rw [heq_ind, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ ↦ ?_
    · ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · push_cast; rfl
  rw [integral_congr_ae hsum_eq, integral_finsetSum _ hI_int]
  have hr : ∀ k ∈ Finset.Icc 1 (n + 1),
      ∫ ω, {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
        (fun _ ↦ ((ℓ + 1 : ℕ) * risingProd k ℓ : ℝ)) ω ∂P =
      ((ℓ + 1 : ℕ) : ℝ) * ((risingProd k ℓ : ℝ) *
        P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}) := fun k _ ↦ by
    have hm : MeasurableSet {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} :=
      ℱ.le (n + 1) _ ((isStoppingTime_rangeHitTime ((isORRW_def c P ℱ X).mp hX).1
        k).measurableSet_le (n + 1))
    rw [integral_indicator_const _ hm, smul_eq_mul]
    push_cast; ring
  rw [Finset.sum_congr rfl hr, ← Finset.mul_sum]

private lemma IsORRW.rangeHitTime_le_succ_eq_zero_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) {k n : ℕ} (hk : n + 1 < k) :
    P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} = 0 := by
  have hnull : ∀ᵐ ω ∂P, ¬(rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)) := by
    filter_upwards [hX.runningMax_le_ae (n + 1),
      hX.rangeHitTime_le_iff_le_runningMax_ae k (n + 1)] with ω hR hiff hle
    exact absurd (hiff.mp hle) (by omega)
  have hmeas_zero : P {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} = 0 :=
    measure_mono_null (fun _ h ↦ not_not.mpr h) (ae_iff.mp hnull)
  rw [measureReal_def, hmeas_zero, ENNReal.toReal_zero]

private lemma IsORRW.measurable_rangeHitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (k : ℕ) :
    Measurable (rangeHitTime X k) := by
  have hst := isStoppingTime_rangeHitTime ((isORRW_def c P ℱ X).mp hX).1 k
  refine measurable_to_countable' fun a ↦ ?_
  cases a with
  | top =>
    have heq : rangeHitTime X k ⁻¹' {⊤} =
        (⋃ n : ℕ, {ω | rangeHitTime X k ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      cases h : rangeHitTime X k ω with
      | top => simp
      | coe m => simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]; exact ⟨m, le_rfl⟩
    rw [heq]
    exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hst.measurableSet_le n)).compl
  | coe t =>
    have heq : rangeHitTime X k ⁻¹' {((t : ℕ) : WithTop ℕ)} =
        {ω | rangeHitTime X k ω ≤ (t : WithTop ℕ)} \
          ⋃ j ∈ Finset.range t, {ω | rangeHitTime X k ω ≤ (j : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_iUnion,
        Finset.mem_range, exists_prop, not_exists, not_and, Set.mem_ofPred_eq]
      cases h : rangeHitTime X k ω with
      | top => simp
      | coe m =>
        change (m : WithTop ℕ) = (t : WithTop ℕ) ↔
          (m : WithTop ℕ) ≤ (t : WithTop ℕ) ∧ ∀ j < t, ¬(m : WithTop ℕ) ≤ (j : WithTop ℕ)
        rw [Nat.cast_inj]; simp_rw [Nat.cast_le]
        constructor
        · rintro rfl; exact ⟨le_rfl, fun j hj ↦ Nat.not_le_of_gt hj⟩
        · rintro ⟨hmt, hnot⟩; by_contra hne; exact hnot m (Nat.lt_of_le_of_ne hmt hne) le_rfl
    change MeasurableSet (rangeHitTime X k ⁻¹' {((t : ℕ) : WithTop ℕ)})
    rw [heq]
    refine (ℱ.le t _ (hst.measurableSet_le t)).diff
      (MeasurableSet.biUnion (Finset.countable_toSet (Finset.range t)) fun j _ ↦ ?_)
    exact ℱ.le j _ (hst.measurableSet_le j)

private lemma tsum_pow_mul_prob_rangeHitTime_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {k : ℕ} (hk : 1 ≤ k)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∑' n : ℕ, s ^ (n + 1) * P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} =
      (1 / (1 - s)) * (s * ∏ i ∈ Finset.Ico 1 k, GFun c (i : ℝ) s) := by
  have hS_meas := hX.measurable_rangeHitTime k
  have hS_pos : ∀ᵐ ω ∂P, (1 : WithTop ℕ) ≤ rangeHitTime X k ω := by
    filter_upwards [((isORRW_def c P ℱ X).mp hX).2.1] with ω h0
    cases h : rangeHitTime X k ω with
    | top => exact le_top
    | coe a =>
      have h0_ne : a ≠ 0 := by
        intro ha0
        have hm := hittingAfter_mem_set_of_ne_top (u := runningMax X) (s := {k}) (n := 0) (ω := ω)
          (by rw [← rangeHitTime_def, h]; exact WithTop.coe_ne_top)
        have huntop : (hittingAfter (runningMax X) {k} 0 ω).untopA = 0 := by
          rw [← rangeHitTime_def, h, ha0]; rfl
        rw [huntop, Set.mem_singleton_iff, runningMax_zero, h0] at hm
        omega
      change ((1 : ℕ) : WithTop ℕ) ≤ ((a : ℕ) : WithTop ℕ)
      exact Nat.cast_le.mpr (Nat.pos_of_ne_zero h0_ne)
  have hterm : ∀ n : ℕ,
      s ^ (n + 1) * P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} =
        ∫ ω, {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
          (fun _ ↦ s ^ (n + 1)) ω ∂P := fun n ↦ by
    have hm : MeasurableSet {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} :=
      hS_meas measurableSet_Iic
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  have hsum_fn : ∀ᵐ ω ∂P,
      ∑' n : ℕ, {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
        (fun _ ↦ s ^ (n + 1)) ω = (1 / (1 - s)) * hitTimePow s (rangeHitTime X k ω) := by
    filter_upwards [hS_pos, hX.rangeHitTime_ne_top_ae hc k] with ω h1 hne
    cases h : rangeHitTime X k ω with
    | top => exact absurd h hne
    | coe m =>
      have hm1 : 1 ≤ m := by
        have h' : ((1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) := by
          change ((1 : ℕ) : WithTop ℕ) ≤ rangeHitTime X k ω at h1
          rwa [h] at h1
        exact Nat.cast_le.mp h'
      have hpart : (fun n : ℕ ↦ {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
          (fun _ ↦ s ^ (n + 1)) ω) = fun n : ℕ ↦
          if m - 1 ≤ n then s ^ (n + 1) else 0 := by
        ext n
        by_cases hn : m - 1 ≤ n
        · rw [ite_eq_left hn, Set.indicator_of_mem]
          rw [Set.mem_ofPred_eq, h]
          exact Nat.cast_le.mpr (by omega)
        · rw [ite_eq_right hn, Set.indicator_of_notMem]
          rw [Set.mem_ofPred_eq, h]
          intro hle
          exact hn (by have := Nat.cast_le.mp hle; omega)
      rw [hpart]
      have hsumm : Summable fun n : ℕ ↦ if m - 1 ≤ n then s ^ (n + 1) else 0 :=
        Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by
            by_cases hn : m - 1 ≤ n
            · rw [ite_eq_left hn]
            · rw [ite_eq_right hn]; exact pow_nonneg hs0.le _)
          ((summable_geometric_of_lt_one hs0.le hs1).mul_left s |>.congr fun n ↦ by rw [pow_succ'])
      rw [← hsumm.sum_add_tsum_nat_add (m - 1)]
      have h0 : ∑ i ∈ Finset.range (m - 1), (if m - 1 ≤ i then s ^ (i + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [ite_eq_right (Nat.not_le_of_gt (Finset.mem_range.mp hi))]
      have htail : (fun j : ℕ ↦ if m - 1 ≤ j + (m - 1) then s ^ (j + (m - 1) + 1) else 0) =
          fun j ↦ s ^ m * s ^ j := by
        ext j
        rw [ite_eq_left (Nat.le_add_left (m - 1) j),
          show j + (m - 1) + 1 = m + j by omega, pow_add]
      rw [h0, zero_add, htail, tsum_mul_left, tsum_geometric_of_lt_one hs0.le hs1]
      change _ = (1 / (1 - s)) * hitTimePow s ((m : ℕ) : WithTop ℕ)
      rw [hitTimePow_coe]; ring
  have hint_fn : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω ↦ {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
        (fun _ ↦ s ^ (n + 1)) ω) P := fun n ↦
    (stronglyMeasurable_const.indicator (hS_meas measurableSet_Iic)).aestronglyMeasurable
  have hsum_norm : ∑' n : ℕ, ∫⁻ ω, ‖{ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
      (fun _ ↦ s ^ (n + 1)) ω‖ₑ ∂P ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ ω, ‖{ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
        (fun _ ↦ s ^ (n + 1)) ω‖ₑ ∂P ≤ ENNReal.ofReal (s ^ (n + 1)) := fun n ↦ by
      calc ∫⁻ ω, ‖{ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
              (fun _ ↦ s ^ (n + 1)) ω‖ₑ ∂P
          ≤ ∫⁻ _, ENNReal.ofReal (s ^ (n + 1)) ∂P := lintegral_mono fun ω ↦ by
            by_cases hw : rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)
            · have hw' : ω ∈ {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} := hw
              rw [Set.indicator_of_mem hw', Real.eNorm_of_nonneg (pow_nonneg hs0.le _)]
            · have hw' : ω ∉ {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} := hw
              rw [Set.indicator_of_notMem hw', eNorm_zero]; exact bot_le
        _ = ENNReal.ofReal (s ^ (n + 1)) := by simp
    refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
    have hsumm_s : Summable fun n : ℕ ↦ s ^ (n + 1) := by
      simpa only [pow_succ'] using (summable_geometric_of_lt_one hs0.le hs1).mul_left s
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hs0.le _) hsumm_s]
    exact ENNReal.ofReal_lt_top
  calc ∑' n : ℕ, s ^ (n + 1) * P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}
      = ∑' n : ℕ, ∫ ω, {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
          (fun _ ↦ s ^ (n + 1)) ω ∂P := tsum_congr hterm
    _ = ∫ ω, ∑' n : ℕ, {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}.indicator
          (fun _ ↦ s ^ (n + 1)) ω ∂P := (integral_tsum hint_fn hsum_norm).symm
    _ = ∫ ω, (1 / (1 - s)) * hitTimePow s (rangeHitTime X k ω) ∂P := integral_congr_ae hsum_fn
    _ = (1 / (1 - s)) * ∫ ω, hitTimePow s (rangeHitTime X k ω) ∂P := integral_const_mul _ _
    _ = (1 / (1 - s)) * (s * ∏ i ∈ Finset.Ico 1 k, GFun c (i : ℝ) s) := by
        rw [hX.rangeHitTime_pgf hc hk hs0 hs1]

/-- **Lemma 3.4 (`\eqref{3.15-a}`)**: for `0 < c`, `ℓ : ℕ`, and `0 < s < 1`,
`H_ℓ(s) = ((ℓ + 1) / (1 - s)) ∑_{k=1}^∞ k ⋯ (k + ℓ - 1) s ∏_{i=1}^{k-1} G_i(s)`. -/
theorem IsORRW.hFun_eq_hSeriesRHS {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) (ℓ : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    hFun P X ℓ s = hSeriesRHS c ℓ s := by
  let a : ℕ → ℕ → ℝ := fun n k ↦
    if 1 ≤ k ∧ k ≤ n + 1 then
      s ^ (n + 1) * ((risingProd k ℓ : ℝ) *
        P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)})
    else 0
  have ha_nonneg : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry a p := fun ⟨n, k⟩ ↦ by
    dsimp only [Function.uncurry, a]; split_ifs <;> positivity
  have ha_summ_k : ∀ k : ℕ, Summable fun n : ℕ ↦ a n k := fun k ↦ by
    by_cases hk : 1 ≤ k
    · refine Summable.of_nonneg_of_le (fun n ↦ ha_nonneg (n, k)) (fun n ↦ ?_)
        (show Summable fun n : ℕ ↦ ((risingProd k ℓ : ℝ)) * s ^ (n + 1) from
          ((summable_geometric_of_lt_one hs0.le hs1).mul_left s).congr
            (fun n ↦ by rw [pow_succ']) |>.mul_left _)
      dsimp only [a]; split_ifs
      · have hle1 : P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} ≤ 1 :=
          measureReal_le_one
        calc s ^ (n + 1) * ((risingProd k ℓ : ℝ) *
              P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)})
            ≤ s ^ (n + 1) * ((risingProd k ℓ : ℝ) * 1) := by gcongr
          _ = (risingProd k ℓ : ℝ) * s ^ (n + 1) := by ring
      · positivity
    · convert summable_zero with n
      dsimp only [a]; rw [ite_eq_right (fun h ↦ hk h.1)]
  have ha_sum_k : ∀ k : ℕ,
      ∑' n : ℕ, a n k =
        if 1 ≤ k then
          (risingProd k ℓ : ℝ) * ((1 / (1 - s)) * (s * ∏ i ∈ Finset.Ico 1 k, GFun c (i : ℝ) s))
        else 0 := fun k ↦ by
    by_cases hk : 1 ≤ k
    · rw [ite_eq_left hk]
      have hcongr : (fun n : ℕ ↦ a n k) = fun n ↦
          (risingProd k ℓ : ℝ) *
            (s ^ (n + 1) * P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}) := by
        ext n; dsimp only [a]
        by_cases hkn : k ≤ n + 1
        · rw [ite_eq_left ⟨hk, hkn⟩]; ring
        · rw [ite_eq_right (fun h ↦ hkn h.2),
            hX.rangeHitTime_le_succ_eq_zero_of_lt (Nat.lt_of_not_le hkn), mul_zero, mul_zero]
      rw [hcongr, tsum_mul_left, tsum_pow_mul_prob_rangeHitTime_le hc hX hk hs0 hs1]
    · rw [ite_eq_right hk]
      have hzero : ∀ n : ℕ, a n k = 0 := fun n ↦ by
        dsimp only [a]; rw [ite_eq_right (fun h ↦ hk h.1)]
      simp only [hzero, tsum_zero]
  have hsumm_rhs_k : Summable fun k : ℕ ↦ ∑' n : ℕ, a n k := by
    have h1 : (fun k : ℕ ↦ ∑' n : ℕ, a n k) = fun k ↦
        if k = 0 then 0 else
          (1 / (1 - s)) * ((risingProd k ℓ : ℝ) *
            (s * ∏ i ∈ Finset.Ico 1 k, GFun c (i : ℝ) s)) := by
      ext k; rw [ha_sum_k k]
      rcases k with _ | m
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, show 1 ≤ m + 1 by omega]; ring
    rw [h1, ← summable_nat_add_iff 1]
    simpa only [Nat.succ_ne_zero, ↓reduceIte] using
      (summable_hSeriesRHS hc.le ℓ hs0 hs1).mul_left (1 / (1 - s))
  have ha_swap_summ : Summable (Function.uncurry fun k n ↦ a n k) := by
    rw [summable_prod_of_nonneg fun ⟨k, n⟩ ↦ ha_nonneg (n, k)]
    exact ⟨fun k ↦ ha_summ_k k, hsumm_rhs_k⟩
  have ha_summ : Summable (Function.uncurry a) := by
    have hfn : Function.uncurry a =
        (Function.uncurry fun k n ↦ a n k) ∘ ⇑(Equiv.prodComm ℕ ℕ) := by
      ext ⟨n, k⟩; rfl
    rw [hfn]
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mpr ha_swap_summ
  have hswap : ∑' n : ℕ, ∑' k : ℕ, a n k = ∑' k : ℕ, ∑' n : ℕ, a n k := by
    have ha_n : ∀ n, Summable (fun k ↦ a n k) := fun n ↦
      summable_of_ne_finset_zero (s := Finset.Icc 1 (n + 1)) fun k hk ↦ by
        dsimp only [a]; rw [ite_eq_right (Finset.mem_Icc.not.mp hk)]
    change ∑' n : ℕ, ∑' k : ℕ, Function.uncurry a (n, k) =
      ∑' k : ℕ, ∑' n : ℕ, (Function.uncurry fun k' n' ↦ a n' k') (k, n)
    rw [← ha_summ.tsum_prod' ha_n, ← ha_swap_summ.tsum_prod' ha_summ_k]
    have hfn : Function.uncurry a =
        (Function.uncurry fun k n ↦ a n k) ∘ ⇑(Equiv.prodComm ℕ ℕ) := by
      ext ⟨n, k⟩; rfl
    rw [hfn]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq (Function.uncurry fun k n ↦ a n k)
  have hlhs_eq : ∑' n : ℕ, ∑' k : ℕ, a n k = (1 / ((ℓ + 1 : ℕ) : ℝ)) * hFun P X ℓ s := by
    rw [hFun_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hfin : (∑' k : ℕ, a n k) = ∑ k ∈ Finset.Icc 1 (n + 1), a n k := by
      refine tsum_eq_sum fun k hk ↦ ?_
      dsimp only [a]; rw [ite_eq_right (Finset.mem_Icc.not.mp hk)]
    rw [hfin, hX.integral_risingProd_runningMax_eq_sum n ℓ]
    have hsum_eq : ∑ k ∈ Finset.Icc 1 (n + 1), a n k =
        s ^ (n + 1) * ∑ k ∈ Finset.Icc 1 (n + 1),
          (risingProd k ℓ : ℝ) * P.real {ω | rangeHitTime X k ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [a]; rw [ite_eq_left (Finset.mem_Icc.mp hk)]
    rw [hsum_eq]
    have hne : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hrhs_eq : ∑' k : ℕ, ∑' n : ℕ, a n k =
      (1 / ((ℓ + 1 : ℕ) : ℝ)) * hSeriesRHS c ℓ s := by
    have h0 : ∑' n : ℕ, a n 0 = 0 := by rw [ha_sum_k 0]; simp
    rw [← hsumm_rhs_k.sum_add_tsum_nat_add 1, Finset.sum_range_one, h0, zero_add, hSeriesRHS_def]
    have hcongr : (fun k : ℕ ↦ ∑' n : ℕ, a n (k + 1)) = fun k ↦
        (1 / ((ℓ + 1 : ℕ) : ℝ)) * (((ℓ + 1 : ℝ) / (1 - s)) *
          ((risingProd (k + 1) ℓ : ℝ) * (s * ∏ i ∈ Finset.Ico 1 (k + 1), GFun c (i : ℝ) s))) := by
      ext k; rw [ha_sum_k (k + 1), ite_eq_left (by omega : 1 ≤ k + 1)]
      have hne : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
      push_cast; field_simp [hne, h1s]
    rw [hcongr, tsum_mul_left, tsum_mul_left]
  have hne : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul : (1 / ((ℓ + 1 : ℕ) : ℝ)) * hFun P X ℓ s =
      (1 / ((ℓ + 1 : ℕ) : ℝ)) * hSeriesRHS c ℓ s := by
    rw [← hlhs_eq, ← hrhs_eq]; exact hswap
  exact mul_left_cancel₀ (one_div_ne_zero hne) hmul

private lemma IsORRW.summable_hFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (ℓ : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦
      x ^ (n + 1) * ∫ ω, (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ) ∂P := by
  have hpoly : Summable fun n : ℕ ↦ ((n + 1 : ℝ) + (ℓ : ℝ) + 1) ^ (ℓ + 1) * |x| ^ (n + 1) := by
    have hpow : ∀ j : ℕ, Summable fun n : ℕ ↦ (n : ℝ) ^ j * |x| ^ (n + 1) := fun j ↦ by
      have hnorm : ‖|x|‖ < 1 := by simpa only [Real.norm_eq_abs, abs_abs] using hx
      have h := (summable_pow_mul_geometric_of_norm_lt_one j hnorm).mul_right |x|
      refine h.congr fun n ↦ ?_; rw [pow_succ]; ring
    have hbin : ∀ n : ℕ, ((n + 1 : ℝ) + (ℓ : ℝ) + 1) ^ (ℓ + 1) =
        ∑ j ∈ Finset.range (ℓ + 2),
          (((ℓ + 1).choose j : ℝ) * ((ℓ : ℝ) + 2) ^ (ℓ + 1 - j)) * (n : ℝ) ^ j := fun n ↦ by
      rw [show (n + 1 : ℝ) + (ℓ : ℝ) + 1 = (n : ℝ) + ((ℓ : ℝ) + 2) by ring, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hcomb : Summable fun n : ℕ ↦ ∑ j ∈ Finset.range (ℓ + 2),
        (((ℓ + 1).choose j : ℝ) * ((ℓ : ℝ) + 2) ^ (ℓ + 1 - j)) * ((n : ℝ) ^ j * |x| ^ (n + 1)) :=
      summable_sum fun j _ ↦ (hpow j).mul_left _
    refine hcomb.congr fun n ↦ ?_
    rw [hbin n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  refine hpoly.of_norm_bounded fun n ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, abs_pow]
  have hint_nn : 0 ≤ ∫ ω, (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ) ∂P :=
    integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hint_le : ∫ ω, (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ) ∂P ≤
      (risingProd (n + 1) (ℓ + 1) : ℝ) := by
    have hmono : (fun ω ↦ (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ)) ≤ᵐ[P]
        fun _ ↦ (risingProd (n + 1) (ℓ + 1) : ℝ) := by
      filter_upwards [hX.runningMax_le_ae (n + 1)] with ω hR
      exact_mod_cast risingProd_mono hR (ℓ + 1)
    have hle := integral_mono_ae (hX.integrable_risingProd_runningMax (n + 1) (ℓ + 1))
      (integrable_const _) hmono
    simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul] using hle
  have hrp_le : (risingProd (n + 1) (ℓ + 1) : ℝ) ≤ ((n + 1 : ℝ) + (ℓ : ℝ) + 1) ^ (ℓ + 1) := by
    rw [risingProd_def, Nat.cast_prod]
    calc ∏ j ∈ Finset.range (ℓ + 1), ((n + 1 + j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range (ℓ + 1), ((n + 1 : ℝ) + (ℓ : ℝ) + 1) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j hj ↦ ?_)
          push_cast
          linarith [show (j : ℝ) ≤ (ℓ : ℝ) by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
      _ = ((n + 1 : ℝ) + (ℓ : ℝ) + 1) ^ (ℓ + 1) := by simp
  rw [Real.norm_of_nonneg hint_nn]
  have hle_mul :=
    mul_le_mul_of_nonneg_left (hint_le.trans hrp_le) (pow_nonneg (abs_nonneg x) (n + 1))
  calc |x| ^ (n + 1) * ∫ ω, (risingProd (runningMax X (n + 1) ω) (ℓ + 1) : ℝ) ∂P
      ≤ |x| ^ (n + 1) * ((n + 1 : ℝ) + (ℓ : ℝ) + 1) ^ (ℓ + 1) := hle_mul
    _ = ((n + 1 : ℝ) + (ℓ : ℝ) + 1) ^ (ℓ + 1) * |x| ^ (n + 1) := by ring

/-- **Proposition 3.5**: for `0 < c` and `ℓ : ℕ`,
`H_ℓ(s) ~[𝓝[<] 1] KConst c ℓ / (1 - s)^((ℓ + 3) / 2)`. -/
theorem IsORRW.isEquivalent_hFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) (ℓ : ℕ) :
    (fun s : ℝ ↦ hFun P X ℓ s) ~[𝓝[<] 1]
      (fun s : ℝ ↦ KConst c ℓ / (1 - s) ^ (((ℓ : ℝ) + 3) / 2)) := by
  refine (isEquivalent_hSeriesRHS hc ℓ).congr_left ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
  exact (hX.hFun_eq_hSeriesRHS hc ℓ hs0 hs1).symm

end Lemma34

/-! ### 2. Theorem 1.1 and Remark 1.2: Moment asymptotics of the ORRW range -/

section Theorem11

private lemma risingProd_diff_bound (r ℓ : ℕ) :
    (r : ℝ) ^ (ℓ + 1) ≤ (risingProd r (ℓ + 1) : ℝ) ∧
      (risingProd r (ℓ + 1) : ℝ) - (r : ℝ) ^ (ℓ + 1) ≤
        ((ℓ + 1) ^ (ℓ + 1) : ℝ) * ((r : ℝ) ^ ℓ + 1) := by
  have hlow : (r : ℝ) ^ (ℓ + 1) ≤ (risingProd r (ℓ + 1) : ℝ) := by
    rw [risingProd_def, Nat.cast_prod]
    calc (r : ℝ) ^ (ℓ + 1)
        = ∏ _j ∈ Finset.range (ℓ + 1), (r : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.range (ℓ + 1), ((r + j : ℕ) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun j _ ↦ ?_)
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  refine ⟨hlow, ?_⟩
  rcases r with _ | r
  · have hrp : risingProd 0 (ℓ + 1) = 0 := by
      rw [risingProd_def, Finset.prod_range_succ']; simp
    rw [hrp, Nat.cast_zero, zero_pow (Nat.succ_ne_zero ℓ), sub_zero]
    positivity
  · set m : ℝ := ((r + 1 : ℕ) : ℝ)
    have hm1 : 1 ≤ m := by dsimp only [m]; push_cast; linarith
    have hprod_le : (risingProd (r + 1) (ℓ + 1) : ℝ) ≤ (m + (ℓ : ℝ)) ^ (ℓ + 1) := by
      rw [risingProd_def, Nat.cast_prod]
      calc ∏ j ∈ Finset.range (ℓ + 1), ((r + 1 + j : ℕ) : ℝ)
          ≤ ∏ _j ∈ Finset.range (ℓ + 1), (m + (ℓ : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j hj ↦ ?_)
            dsimp only [m]; push_cast
            linarith [show (j : ℝ) ≤ (ℓ : ℝ) by
              exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
        _ = (m + (ℓ : ℝ)) ^ (ℓ + 1) := by simp
    have hbin : (m + (ℓ : ℝ)) ^ (ℓ + 1) - m ^ (ℓ + 1) =
        ∑ j ∈ Finset.range (ℓ + 1), ((ℓ + 1).choose j : ℝ) * (ℓ : ℝ) ^ (ℓ + 1 - j) * m ^ j := by
      rw [add_pow, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hsum_le : ∑ j ∈ Finset.range (ℓ + 1),
          ((ℓ + 1).choose j : ℝ) * (ℓ : ℝ) ^ (ℓ + 1 - j) * m ^ j ≤
        ((ℓ + 1) ^ (ℓ + 1) : ℝ) * (m ^ ℓ + 1) := by
      calc ∑ j ∈ Finset.range (ℓ + 1), ((ℓ + 1).choose j : ℝ) * (ℓ : ℝ) ^ (ℓ + 1 - j) * m ^ j
          ≤ ∑ j ∈ Finset.range (ℓ + 1),
              ((ℓ + 1).choose j : ℝ) * (ℓ : ℝ) ^ (ℓ + 1 - j) * m ^ ℓ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjle : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hj_pow : m ^ j ≤ m ^ ℓ := pow_le_pow_right₀ hm1 hjle
            exact mul_le_mul_of_nonneg_left hj_pow (by positivity)
        _ = (∑ j ∈ Finset.range (ℓ + 1),
              ((ℓ + 1).choose j : ℝ) * (ℓ : ℝ) ^ (ℓ + 1 - j)) * m ^ ℓ := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ j ∈ Finset.range (ℓ + 2),
              ((ℓ + 1).choose j : ℝ) * (ℓ : ℝ) ^ (ℓ + 1 - j)) * m ^ ℓ := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _)) ?_
            intro j _ _; positivity
        _ = ((1 + (ℓ : ℝ)) ^ (ℓ + 1)) * m ^ ℓ := by
            congr 1
            rw [add_pow]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        _ ≤ ((ℓ + 1) ^ (ℓ + 1) : ℝ) * (m ^ ℓ + 1) := by
            rw [show (1 : ℝ) + (ℓ : ℝ) = ((ℓ + 1 : ℕ) : ℝ) by push_cast; ring]
            have hpow_nn : (0 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) ^ (ℓ + 1) := by positivity
            have hm_le : m ^ ℓ ≤ m ^ ℓ + 1 := by linarith
            exact_mod_cast mul_le_mul_of_nonneg_left hm_le hpow_nn
    linarith

private lemma isEquivalent_moment_runningMax_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) (ℓ : ℕ) :
    (fun n : ℕ ↦ ∫ ω, (runningMax X n ω : ℝ) ^ (ℓ + 1) ∂P) ~[atTop]
      (fun n : ℕ ↦
        (JConst c (ℓ + 1) / ((2 : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2))) *
          (n : ℝ) ^ (((ℓ : ℝ) + 1) / 2)) := by
  let a : ℕ → ℝ := fun n ↦ ∫ ω, (risingProd (runningMax X n ω) (ℓ + 1) : ℝ) ∂P
  have ha0 : ∀ n, 1 ≤ n → 0 ≤ a n := fun n _ ↦ integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hmono : ∀ m n, 1 ≤ m → m ≤ n → a m ≤ a n := fun m n _ hmn ↦ by
    refine integral_mono (hX.integrable_risingProd_runningMax m (ℓ + 1))
      (hX.integrable_risingProd_runningMax n (ℓ + 1)) fun ω ↦ ?_
    exact_mod_cast risingProd_mono (runningMax_mono X ω hmn) (ℓ + 1)
  have hsum : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1)) := fun x hx ↦ by
    simpa only [mul_comm (a _)] using hX.summable_hFun ℓ hx
  have heq_series : (fun x : ℝ ↦ ∑' n : ℕ, a (n + 1) * x ^ (n + 1)) ~[𝓝[<] 1]
      (fun x ↦ KConst c ℓ / (1 - x) ^ (((ℓ : ℝ) + 3) / 2)) := by
    refine (hX.isEquivalent_hFun hc ℓ).congr_left (Eventually.of_forall fun x ↦ ?_)
    change hFun P X ℓ x = ∑' n : ℕ, a (n + 1) * x ^ (n + 1)
    rw [hFun_def]
    refine tsum_congr fun n ↦ ?_; rw [mul_comm]
  have hα : 1 < (((ℓ : ℝ) + 3) / 2) := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have htaub := tauberian_hardyLittlewood_monotone hα (KConst_pos hc ℓ).le ha0 hmono hsum heq_series
  have hcoeff : KConst c ℓ * (((ℓ : ℝ) + 3) / 2) / Real.Gamma ((((ℓ : ℝ) + 3) / 2) + 1) =
      JConst c (ℓ + 1) / ((2 : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2)) := by
    rw [show (((ℓ : ℝ) + 3) / 2) + 1 = ((ℓ : ℝ) + 5) / 2 by ring]
    exact KConst_mul_gamma_ratio ℓ
  have hexp : (((ℓ : ℝ) + 3) / 2) - 1 = ((ℓ : ℝ) + 1) / 2 := by ring
  rw [hcoeff, hexp] at htaub
  have hC_pos : 0 < JConst c (ℓ + 1) /
      ((2 : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2)) :=
    div_pos (JConst_pos hc (Nat.succ_pos ℓ))
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (by positivity)))
  let L : ℕ → ℝ := fun n ↦ ∫ ω, (runningMax X n ω : ℝ) ^ (ℓ + 1) ∂P
  have hL_le : ∀ n : ℕ, L n ≤ a n := fun n ↦
    integral_mono (hX.integrable_pow_runningMax n (ℓ + 1))
      (hX.integrable_risingProd_runningMax n (ℓ + 1)) fun ω ↦
        (risingProd_diff_bound (runningMax X n ω) ℓ).1
  have ha_sub_L : ∀ n : ℕ, a n - L n ≤
      ((ℓ + 1) ^ (ℓ + 1) : ℝ) * (∫ ω, (runningMax X n ω : ℝ) ^ ℓ ∂P + 1) := fun n ↦ by
    dsimp only [a, L]
    rw [← integral_sub (hX.integrable_risingProd_runningMax n (ℓ + 1))
      (hX.integrable_pow_runningMax n (ℓ + 1))]
    have hbd : ∀ ω, (risingProd (runningMax X n ω) (ℓ + 1) : ℝ) - (runningMax X n ω : ℝ) ^ (ℓ + 1) ≤
        ((ℓ + 1) ^ (ℓ + 1) : ℝ) * ((runningMax X n ω : ℝ) ^ ℓ + 1) := fun ω ↦
      (risingProd_diff_bound (runningMax X n ω) ℓ).2
    have hle := integral_mono ((hX.integrable_risingProd_runningMax n (ℓ + 1)).sub
        (hX.integrable_pow_runningMax n (ℓ + 1)))
      (((hX.integrable_pow_runningMax n ℓ).add (integrable_const 1)).const_mul _) hbd
    have hpi1 : (∫ x : Ω, ((fun ω ↦ (risingProd (runningMax X n ω) (ℓ + 1) : ℝ)) -
          fun ω ↦ (runningMax X n ω : ℝ) ^ (ℓ + 1)) x ∂P) =
        ∫ ω, ((risingProd (runningMax X n ω) (ℓ + 1) : ℝ) -
          (runningMax X n ω : ℝ) ^ (ℓ + 1)) ∂P := rfl
    have hpi2 : (∫ a : Ω, ((ℓ + 1 : ℝ) ^ (ℓ + 1)) *
          ((runningMax X n a : ℝ) ^ ℓ + 1) ∂P) =
        ((ℓ + 1 : ℝ) ^ (ℓ + 1)) * ((∫ ω, (runningMax X n ω : ℝ) ^ ℓ ∂P) + 1) := by
      rw [integral_const_mul, integral_add (hX.integrable_pow_runningMax n ℓ) (integrable_const 1),
        integral_const, smul_eq_mul, probReal_univ, one_mul]
    exact (hle.trans_eq hpi2)
  have hL_lower_bd : ∀ M : ℝ, 1 ≤ M → ∀ n : ℕ,
      ∫ ω, (runningMax X n ω : ℝ) ^ ℓ ∂P ≤ L n / M + M ^ ℓ := fun M hM n ↦ by
    have hpt : ∀ ω, (runningMax X n ω : ℝ) ^ ℓ ≤
        (runningMax X n ω : ℝ) ^ (ℓ + 1) / M + M ^ ℓ := fun ω ↦ by
      by_cases hr : (runningMax X n ω : ℝ) ≤ M
      · have h1 : (runningMax X n ω : ℝ) ^ ℓ ≤ M ^ ℓ :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hr ℓ
        have h2 : 0 ≤ (runningMax X n ω : ℝ) ^ (ℓ + 1) / M := by positivity
        linarith
      · have hgt : M < (runningMax X n ω : ℝ) := lt_of_not_ge hr
        have hmul : (runningMax X n ω : ℝ) ^ ℓ ≤ (runningMax X n ω : ℝ) ^ (ℓ + 1) / M := by
          rw [le_div_iff₀ (by linarith), pow_succ]
          exact mul_le_mul_of_nonneg_left hgt.le (pow_nonneg (Nat.cast_nonneg _) ℓ)
        linarith [pow_nonneg (by linarith : 0 ≤ M) ℓ]
    have hle := integral_mono (hX.integrable_pow_runningMax n ℓ)
      (((hX.integrable_pow_runningMax n (ℓ + 1)).div_const M).add (integrable_const _)) hpt
    have hrw : (∫ x : Ω, ((runningMax X n x : ℝ) ^ (ℓ + 1) / M + M ^ ℓ) ∂P) = L n / M + M ^ ℓ := by
      rw [integral_add ((hX.integrable_pow_runningMax n (ℓ + 1)).div_const M) (integrable_const _),
        integral_div, integral_const, smul_eq_mul, probReal_univ, one_mul]
    exact hle.trans_eq hrw
  set C := JConst c (ℓ + 1) / ((2 : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * Real.Gamma (((ℓ : ℝ) + 1) / 2))
  let F : ℕ → ℝ := fun n ↦ C * (n : ℝ) ^ (((ℓ : ℝ) + 1) / 2)
  have hF_pos : ∀ᶠ n : ℕ in atTop, 0 < F n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_pos hC_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have ha_tend : Tendsto (fun n ↦ a n / F n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (hF_pos.mono fun _ hn ↦ hn.ne')).mp htaub
  have hdiff_tend : Tendsto (fun n ↦ (a n - L n) / F n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := max 1 (4 * (((ℓ + 1) ^ (ℓ + 1) : ℝ)) / ε)
    have hM1 : 1 ≤ M := le_max_left 1 _
    have hMpos : 0 < M := by linarith
    have hMε : (((ℓ + 1) ^ (ℓ + 1) : ℝ)) / M ≤ ε / 4 := by
      have hM_ge : 4 * (((ℓ + 1) ^ (ℓ + 1) : ℝ)) / ε ≤ M := le_max_right _ _
      rw [div_le_iff₀ hMpos]
      have h1 : (((ℓ + 1) ^ (ℓ + 1) : ℝ)) ≤ (ε / 4) * (4 * (((ℓ + 1) ^ (ℓ + 1) : ℝ)) / ε) := by
        field_simp [hε.ne']; ring_nf; rfl
      exact h1.trans (mul_le_mul_of_nonneg_left hM_ge (by linarith))
    have ha_bd : ∀ᶠ n : ℕ in atTop, a n ≤ 2 * F n := by
      have hlt : ∀ᶠ n : ℕ in atTop, a n / F n < 2 :=
        (ha_tend.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
      filter_upwards [hlt, hF_pos] with n hn hFn
      exact (div_lt_iff₀ hFn).mp hn |>.le
    have hconst_bd : ∀ᶠ n : ℕ in atTop,
        (((ℓ + 1) ^ (ℓ + 1) : ℝ)) * (M ^ ℓ + 1) / F n < ε / 2 := by
      have hF_top : Tendsto F atTop atTop :=
        Tendsto.const_mul_atTop hC_pos
          ((tendsto_rpow_atTop (by positivity : 0 < (((ℓ : ℝ) + 1) / 2))).comp
            tendsto_natCast_atTop_atTop)
      have hdiv_zero : Tendsto (fun n ↦ (((ℓ + 1) ^ (ℓ + 1) : ℝ)) * (M ^ ℓ + 1) / F n)
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hF_top
      exact hdiv_zero.eventually (Iio_mem_nhds (by linarith))
    have hstep_bd : ∀ᶠ n : ℕ in atTop,
        |((a n - L n) / F n) - 0| < ε := by
      filter_upwards [ha_bd, hconst_bd, hF_pos] with n hna hnc hFn
      have ha_sub_nn : 0 ≤ a n - L n := sub_nonneg.mpr (hL_le n)
      have hdiv_nn : 0 ≤ (a n - L n) / F n := div_nonneg ha_sub_nn hFn.le
      rw [sub_zero, abs_of_nonneg hdiv_nn]
      have h1 : a n - L n ≤ (((ℓ + 1) ^ (ℓ + 1) : ℝ)) * (a n / M + M ^ ℓ + 1) := by
        have h2 := ha_sub_L n
        have h3 := hL_lower_bd M hM1 n
        have h4 : L n / M ≤ a n / M := div_le_div_of_nonneg_right (hL_le n) hMpos.le
        have h5 : ∫ ω, (runningMax X n ω : ℝ) ^ ℓ ∂P + 1 ≤ a n / M + M ^ ℓ + 1 := by linarith
        exact h2.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
      have h2 : (a n - L n) / F n ≤
          2 * ((((ℓ + 1) ^ (ℓ + 1) : ℝ)) / M) +
            (((ℓ + 1) ^ (ℓ + 1) : ℝ)) * (M ^ ℓ + 1) / F n := by
        calc (a n - L n) / F n
            ≤ (((ℓ + 1) ^ (ℓ + 1) : ℝ)) * (a n / M + M ^ ℓ + 1) / F n :=
              div_le_div_of_nonneg_right h1 hFn.le
          _ = (((ℓ + 1) ^ (ℓ + 1) : ℝ)) / M * (a n / F n) +
              (((ℓ + 1) ^ (ℓ + 1) : ℝ)) * (M ^ ℓ + 1) / F n := by ring
          _ ≤ (((ℓ + 1) ^ (ℓ + 1) : ℝ)) / M * 2 +
              (((ℓ + 1) ^ (ℓ + 1) : ℝ)) * (M ^ ℓ + 1) / F n := by
              gcongr
              exact (div_le_iff₀ hFn).mpr (by linarith)
          _ = 2 * ((((ℓ + 1) ^ (ℓ + 1) : ℝ)) / M) +
              (((ℓ + 1) ^ (ℓ + 1) : ℝ)) * (M ^ ℓ + 1) / F n := by ring
      have h3 : 2 * ((((ℓ + 1) ^ (ℓ + 1) : ℝ)) / M) ≤ ε / 2 := by linarith
      exact h2.trans_lt (by linarith [h3, hnc])
    obtain ⟨N, hN⟩ := eventually_atTop.mp hstep_bd
    exact ⟨N, fun n hn ↦ hN n hn⟩
  have hL_tend : Tendsto (fun n ↦ L n / F n) atTop (𝓝 1) := by
    have hfun : (fun n ↦ L n / F n) = fun n ↦ a n / F n - (a n - L n) / F n := by
      ext n; ring
    rw [hfun]
    simpa only [sub_zero] using ha_tend.sub hdiff_tend
  exact (Asymptotics.isEquivalent_iff_tendsto_one (hF_pos.mono fun _ hn ↦ hn.ne')).mpr hL_tend

/-- **Theorem 1.1 (`\label{thm-1.1}`)**: for `0 < c` and `ℓ ≥ 1`,
`𝔼[(R_n / √n)^ℓ] → J_ℓ(c) / (2^((ℓ - 2) / 2) Γ(ℓ / 2))` as `n → ∞`. -/
theorem IsORRW.tendsto_moment_div_sqrt_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((runningMax X n ω : ℝ) / Real.sqrt n) ^ ℓ ∂P)
      atTop (𝓝 (JConst c ℓ / ((2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * Real.Gamma ((ℓ : ℝ) / 2)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hℓ)
  have heq := isEquivalent_moment_runningMax_succ hc hX m
  have hF_pos : ∀ᶠ n : ℕ in atTop,
      (JConst c (m + 1) /
        ((2 : ℝ) ^ (((m : ℝ) - 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2))) *
        (n : ℝ) ^ (((m : ℝ) + 1) / 2) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hC_pos : 0 < JConst c (m + 1) /
        ((2 : ℝ) ^ (((m : ℝ) - 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2)) :=
      div_pos (JConst_pos hc (Nat.succ_pos m))
        (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (by positivity)))
    exact (mul_pos hC_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)).ne'
  have htend := (Asymptotics.isEquivalent_iff_tendsto_one hF_pos).mp heq
  set C := JConst c (m + 1) /
    ((2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 2) / 2) * Real.Gamma (((m + 1 : ℕ) : ℝ) / 2))
  have hC_eq : JConst c (m + 1) /
      ((2 : ℝ) ^ (((m : ℝ) - 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2)) = C := by
    dsimp only [C]; push_cast; ring_nf
  have htend_mul : Tendsto (fun n : ℕ ↦
      (∫ ω, (runningMax X n ω : ℝ) ^ (m + 1) ∂P) / ((n : ℝ) ^ (((m : ℝ) + 1) / 2)))
      atTop (𝓝 C) := by
    have hfn : ∀ᶠ n : ℕ in atTop,
        (∫ ω, (runningMax X n ω : ℝ) ^ (m + 1) ∂P) / ((n : ℝ) ^ (((m : ℝ) + 1) / 2)) =
          C * ((∫ ω, (runningMax X n ω : ℝ) ^ (m + 1) ∂P) /
            ((JConst c (m + 1) /
              ((2 : ℝ) ^ (((m : ℝ) - 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2))) *
              (n : ℝ) ^ (((m : ℝ) + 1) / 2))) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [hC_eq]
      have hC0 : C ≠ 0 := by
        dsimp only [C]
        exact (div_pos (JConst_pos hc (Nat.succ_pos m))
          (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
            (Real.Gamma_pos_of_pos (by positivity)))).ne'
      field_simp [hC0]
    simpa only [mul_one] using (htend.const_mul C).congr' (hfn.mono fun _ h ↦ h.symm)
  refine htend_mul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hpow : (Real.sqrt (n : ℝ)) ^ (m + 1) = (n : ℝ) ^ (((m : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    push_cast; ring_nf
  have hfn_eq : (fun ω ↦ ((runningMax X n ω : ℝ) / Real.sqrt n) ^ (m + 1)) =
      fun ω ↦ (runningMax X n ω : ℝ) ^ (m + 1) / (Real.sqrt n) ^ (m + 1) := by
    ext ω; rw [div_pow]
  rw [hfn_eq, integral_div, hpow]

/-- **Theorem 1.1 (`\label{thm-1.1}`, equivalence form)**: for `0 < c` and `ℓ ≥ 1`,
`𝔼[(R_n / √n)^ℓ] ~[atTop] J_ℓ(c) / (2^((ℓ - 2) / 2) Γ(ℓ / 2))`. -/
theorem IsORRW.isEquivalent_moment_runningMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ ∫ ω, ((runningMax X n ω : ℝ) / Real.sqrt n) ^ ℓ ∂P) ~[atTop]
      (fun _ : ℕ ↦ JConst c ℓ / ((2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * Real.Gamma ((ℓ : ℝ) / 2))) := by
  have hC_pos : 0 < JConst c ℓ / ((2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * Real.Gamma ((ℓ : ℝ) / 2)) :=
    div_pos (JConst_pos hc hℓ) (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.Gamma_pos_of_pos (by positivity)))
  exact (Asymptotics.isEquivalent_const_iff_tendsto hC_pos.ne').mpr
    (hX.tendsto_moment_div_sqrt_pow hc hℓ)

private lemma IsORRW.integrable_rangeSet_card_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) (n ℓ : ℕ) :
    Integrable (fun ω ↦ (((rangeSet X n ω).card : ℝ) ^ ℓ)) P := by
  have hadapt := ((isORRW_def c P ℱ X).mp hX).1
  have hcard_ae : ∀ᵐ ω ∂P, (rangeSet X n ω).card = runningMax X n ω + 1 := by
    filter_upwards [((isORRW_def c P ℱ X).mp hX).2.1,
      ae_all_iff.mpr hX.ae_step] with ω h0 hstep
    exact rangeSet_card X h0 fun m _ ↦ hstep m
  have hmeas_add : Measurable (fun ω ↦ ((runningMax X n ω + 1 : ℕ) : ℝ) ^ ℓ) :=
    (measurable_of_countable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ ℓ)).comp
      ((adapted_runningMax hadapt n).mono (ℱ.le n) le_rfl)
  have hbound : ∀ᵐ ω ∂P, ‖((rangeSet X n ω).card : ℝ) ^ ℓ‖ ≤ ((n + 1 : ℕ) : ℝ) ^ ℓ := by
    filter_upwards [hcard_ae, hX.runningMax_le_ae n] with ω hcard hR
    rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), hcard]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_succ hR) ℓ
  refine ⟨?_, .of_bounded (C := ((n + 1 : ℕ) : ℝ) ^ ℓ) hbound⟩
  refine AEStronglyMeasurable.congr hmeas_add.aestronglyMeasurable ?_
  filter_upwards [hcard_ae] with ω hcard
  rw [hcard]

/-- **Theorem 1.1 for the visited range cardinality `|ℛ_n| = R_n + 1`**:
for `0 < c` and `ℓ ≥ 1`,
`𝔼[(|ℛ_n| / √n)^ℓ] → J_ℓ(c) / (2^((ℓ - 2) / 2) Γ(ℓ / 2))` as `n → ∞`. -/
theorem IsORRW.tendsto_moment_rangeSet_card_div_sqrt_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (((rangeSet X n ω).card : ℝ) / Real.sqrt n) ^ ℓ ∂P)
      atTop (𝓝 (JConst c ℓ / ((2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * Real.Gamma ((ℓ : ℝ) / 2)))) := by
  have hmain := hX.tendsto_moment_div_sqrt_pow hc hℓ
  have hcard_ae : ∀ n : ℕ, ∀ᵐ ω ∂P, (rangeSet X n ω).card = runningMax X n ω + 1 := fun n ↦ by
    filter_upwards [((isORRW_def c P ℱ X).mp hX).2.1,
      ae_all_iff.mpr hX.ae_step] with ω h0 hstep
    exact rangeSet_card X h0 fun m _ ↦ hstep m
  have hint_card_eq : ∀ n : ℕ,
      ∫ ω, (((rangeSet X n ω).card : ℝ) / Real.sqrt n) ^ ℓ ∂P =
        ∫ ω, ((runningMax X n ω + 1 : ℝ) / Real.sqrt n) ^ ℓ ∂P := fun n ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hcard_ae n] with ω hcard
    rw [hcard, Nat.cast_add, Nat.cast_one]
  have hdiff_tend : Tendsto (fun n : ℕ ↦
      ∫ ω, ((runningMax X n ω + 1 : ℝ) / Real.sqrt n) ^ ℓ ∂P -
        ∫ ω, ((runningMax X n ω : ℝ) / Real.sqrt n) ^ ℓ ∂P) atTop (𝓝 0) := by
    have hbin : ∀ n : ℕ,
        ∫ ω, ((runningMax X n ω + 1 : ℝ) / Real.sqrt n) ^ ℓ ∂P -
          ∫ ω, ((runningMax X n ω : ℝ) / Real.sqrt n) ^ ℓ ∂P =
          ∑ j ∈ Finset.range ℓ, (ℓ.choose j : ℝ) / (Real.sqrt n) ^ (ℓ - j) *
            ∫ ω, ((runningMax X n ω : ℝ) / Real.sqrt n) ^ j ∂P := fun n ↦ by
      have hint1 : Integrable (fun ω ↦ ((runningMax X n ω + 1 : ℝ) / Real.sqrt n) ^ ℓ) P := by
        simp_rw [div_pow]
        have h1 : Integrable (fun ω ↦ ((runningMax X n ω + 1 : ℕ) : ℝ) ^ ℓ) P :=
          (hX.integrable_rangeSet_card_pow n ℓ).congr
            (by filter_upwards [hcard_ae n] with ω hcard; simp [hcard])
        have h2 : (fun ω ↦ (runningMax X n ω + 1 : ℝ) ^ ℓ / (Real.sqrt n) ^ ℓ) =
            fun ω ↦ ((runningMax X n ω + 1 : ℕ) : ℝ) ^ ℓ / (Real.sqrt n) ^ ℓ := by
          ext ω; push_cast; rfl
        rw [h2]
        exact h1.div_const _
      have hint2 : Integrable (fun ω ↦ ((runningMax X n ω : ℝ) / Real.sqrt n) ^ ℓ) P := by
        simp_rw [div_pow]
        exact (hX.integrable_pow_runningMax n ℓ).div_const _
      rw [← integral_sub hint1 hint2]
      have hfn_sub : (fun ω ↦ ((runningMax X n ω + 1 : ℝ) / Real.sqrt n) ^ ℓ -
            ((runningMax X n ω : ℝ) / Real.sqrt n) ^ ℓ) =
          fun ω ↦ ∑ j ∈ Finset.range ℓ, (ℓ.choose j : ℝ) / (Real.sqrt n) ^ (ℓ - j) *
            ((runningMax X n ω : ℝ) / Real.sqrt n) ^ j := by
        ext ω
        rw [add_div, add_pow, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
          add_sub_cancel_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_pow, div_pow]
        ring
      rw [hfn_sub, integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul]
      · intro j _
        simp_rw [div_pow]
        exact ((hX.integrable_pow_runningMax n j).div_const _).const_mul _
    simp_rw [hbin]
    have hterm_tend : ∀ j ∈ Finset.range ℓ,
        Tendsto (fun n : ℕ ↦ (ℓ.choose j : ℝ) / (Real.sqrt n) ^ (ℓ - j) *
          ∫ ω, ((runningMax X n ω : ℝ) / Real.sqrt n) ^ j ∂P) atTop (𝓝 0) := fun j hj ↦ by
      have hjlt : j < ℓ := Finset.mem_range.mp hj
      have hdiv_tend : Tendsto (fun n : ℕ ↦ (ℓ.choose j : ℝ) / (Real.sqrt n) ^ (ℓ - j))
          atTop (𝓝 0) := by
        have hpow_top : Tendsto (fun n : ℕ ↦ (Real.sqrt n) ^ (ℓ - j)) atTop atTop :=
          (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hjlt)).comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        exact tendsto_const_nhds.div_atTop hpow_top
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [pow_zero, integral_const, smul_eq_mul, probReal_univ, mul_one]
        simpa only [mul_one] using hdiv_tend
      · have hmom := hX.tendsto_moment_div_sqrt_pow hc hjpos
        simpa only [zero_mul] using hdiv_tend.mul hmom
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range ℓ) hterm_tend
  have hsum_tend := hdiff_tend.add hmain
  simp only [zero_add, sub_add_cancel] at hsum_tend
  exact hsum_tend.congr fun n ↦ (hint_card_eq n).symm

/-- **Theorem 1.1 (`\label{thm-1.1}`) for the visited range cardinality `|ℛ_n|`**:
`𝔼[(|ℛ_n| / √n)^ℓ] ~[atTop] J_ℓ(c) / (2^((ℓ - 2) / 2) Γ(ℓ / 2))`. -/
theorem IsORRW.isEquivalent_moment_rangeSet_card {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ ∫ ω, (((rangeSet X n ω).card : ℝ) / Real.sqrt n) ^ ℓ ∂P) ~[atTop]
      (fun _ : ℕ ↦ JConst c ℓ / ((2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * Real.Gamma ((ℓ : ℝ) / 2))) := by
  have hC_pos : 0 < JConst c ℓ / ((2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * Real.Gamma ((ℓ : ℝ) / 2)) :=
    div_pos (JConst_pos hc hℓ) (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.Gamma_pos_of_pos (by positivity)))
  exact (Asymptotics.isEquivalent_const_iff_tendsto hC_pos.ne').mpr
    (hX.tendsto_moment_rangeSet_card_div_sqrt_pow hc hℓ)

/-- **Theorem 1.1 (`\label{thm-1.1}`, first moment)**: for `0 < c`,
`𝔼[R_n / √n] ~[atTop] √(2 / π) J_1(c)`. -/
theorem IsORRW.isEquivalent_first_moment_runningMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) :
    (fun n : ℕ ↦ ∫ ω, (runningMax X n ω : ℝ) / Real.sqrt n ∂P) ~[atTop]
      (fun _ : ℕ ↦ Real.sqrt (2 / Real.pi) * JConst c 1) := by
  have h1 := hX.isEquivalent_moment_runningMax hc (le_refl 1)
  simp only [pow_one, Nat.cast_one] at h1
  have hcoeff : JConst c 1 / ((2 : ℝ) ^ (((1 : ℝ) - 2) / 2) * Real.Gamma ((1 : ℝ) / 2)) =
      Real.sqrt (2 / Real.pi) * JConst c 1 := by
    rw [div_eq_mul_inv, ← one_div, inv_two_rpow_gamma_one, mul_comm]
  rwa [hcoeff] at h1

/-- **Theorem 1.1 (`\label{thm-1.1}`, second moment)**: for `0 < c`,
`𝔼[R_n² / n] ~[atTop] J_2(c)`. -/
theorem IsORRW.isEquivalent_second_moment_runningMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) :
    (fun n : ℕ ↦ ∫ ω, (runningMax X n ω : ℝ) ^ 2 / n ∂P) ~[atTop]
      (fun _ : ℕ ↦ JConst c 2) := by
  have h2 := hX.isEquivalent_moment_runningMax hc (by omega : 1 ≤ 2)
  have hcoeff : JConst c 2 / ((2 : ℝ) ^ (((2 : ℝ) - 2) / 2) * Real.Gamma ((2 : ℝ) / 2)) =
      JConst c 2 := by
    rw [div_eq_mul_inv, ← one_div, inv_two_rpow_gamma_two, mul_one]
  simp only [Nat.cast_ofNat] at h2
  rw [hcoeff] at h2
  refine h2.congr_left ?_
  filter_upwards with n
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  change ((runningMax X n ω : ℝ) / Real.sqrt n) ^ 2 = (runningMax X n ω : ℝ) ^ 2 / n
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Remark 1.2 (`\label{rem-1.2}`, first moment for `c = 1`)**:
for a reflected simple symmetric random walk on `ℕ` (`c = 1`),
`𝔼[R_n / √n] ~[atTop] √(π / 2)`. -/
theorem IsORRW.isEquivalent_first_moment_c_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    (hX : IsORRW 1 P ℱ X) :
    (fun n : ℕ ↦ ∫ ω, (runningMax X n ω : ℝ) / Real.sqrt n ∂P) ~[atTop]
      (fun _ : ℕ ↦ Real.sqrt (Real.pi / 2)) := by
  have h1 := hX.isEquivalent_first_moment_runningMax zero_lt_one
  have hval : Real.sqrt (2 / Real.pi) * JConst 1 1 = Real.sqrt (Real.pi / 2) := by
    rw [JConst_one_one, Real.sqrt_div zero_le_two]
    have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rw [Real.sqrt_div Real.pi_pos.le]
    field_simp [hsq.ne', h2pos.ne']
    rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt zero_le_two]
    ring
  rwa [hval] at h1

/-- **Remark 1.2 (`\label{rem-1.2}`, second moment for `c = 1`)**:
for a reflected simple symmetric random walk on `ℕ` (`c = 1`),
`𝔼[R_n² / n] ~[atTop] 2G` where `G = ∑' n, (-1)^n / (2n + 1)^2` is Catalan's constant. -/
theorem IsORRW.isEquivalent_second_moment_c_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    (hX : IsORRW 1 P ℱ X) :
    (fun n : ℕ ↦ ∫ ω, (runningMax X n ω : ℝ) ^ 2 / n ∂P) ~[atTop]
      (fun _ : ℕ ↦ 2 * catalanConstant) := by
  have h2 := hX.isEquivalent_second_moment_runningMax zero_lt_one
  rwa [JConst_one_two] at h2

end Theorem11

end Papers.arxiv_2602_10721
