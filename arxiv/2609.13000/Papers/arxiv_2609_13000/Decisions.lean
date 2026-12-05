module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ye Liang, "Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided Discrete
Monitoring Systems", arXiv:2609.13000v1, https://arxiv.org/abs/2609.13000v1.
Original paper copyright (c) 2026 Ye Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_13000.Calibration
public import Papers.arxiv_2609_13000.ParitySkeleton

/-!
# Operational Survival Envelopes, Renewal Intervention Optimization, and Joint Witness

This module formalizes the probabilistic PMF, hazard, and product-form survival bridges of `T_k`
(Section 2.2 `cor:main` (i) and Section 3.2), Proposition `prop:geo` on the geometric
persistence-probability envelope and its relative tightness (Section 4.1), the renewal-cycle
derivation of the long-run intervention cost rate `eq:cost`, Proposition `prop:repl` on
single-crossing quasi-convexity and hazard-crossing optimality, Algorithm `alg:replacement` on
finite-horizon grid optimization (Section 4.2), and concrete non-degenerate intended-domain
witnesses (symmetric `p = 1 / 2, k = 4` and biased `p = 3 / 5` for both even `k = 4` and odd
`k = 5`, explicitly discharging `hne` in `isMinOn_parityInterventionCost_sInf_hazard_crossing`).

## Main declarations

* **Section 3.2 PMF, conditional hazard, product reconstruction, and strict positivity**:
  - `discretePmf_paritySurv_eq_measureReal`, `discreteHazard_paritySurv_succ_eq_cond_real`,
    `prod_one_sub_discreteHazard_paritySurv`, `paritySurv_pos`.
* **Section 4.1 — Geometric persistence-probability envelope (`prop:geo`)**:
  - `paritySurv_le_mul_survRatio_pow`, `paritySurv_le_mul_survRatio_pow_of_lt`,
    `paritySurv_le_mul_survRatio_pow_sub`, `paritySurv_geom_envelope_rel_tightness`.
* **Section 4.2 — Renewal-cycle derivation (`eq:cost`), `prop:repl`, and `alg:replacement`**:
  - `renewalCycleLength`, `toReal_lintegral_renewalCycleLength`, `renewalCycleCost`,
    `integral_renewalCycleCost`, `parityInterventionCost`, `parityInterventionCost_eq_cycle_ratio`.
  - `parityInterventionCost_succ_le_iff`, `parityInterventionCost_lt_succ_iff`,
    `parityInterventionCost_le_succ_of_le_succ`, `parityInterventionCost_monotoneOn_of_le_succ`,
    `parityInterventionCost_quasiconvex`, `isMinOn_parityInterventionCost_of_first_crossing`,
    `exists_min_parityInterventionCost_of_exists_le_succ`,
    `isMinOn_parityInterventionCost_sInf_hazard_crossing`,
    `tendsto_parityInterventionCost_atTop`,
    `reactiveCostRate_le_parityInterventionCost_of_forall_succ_le`.
  - `optimalHorizonAge`, `optimalHorizonAge_mem_Icc`,
    `isMinOn_parityInterventionCost_Icc_optimalHorizonAge`,
    `isMinOn_parityInterventionCost_optimalHorizonAge_of_le_succ`.
* **Intended-domain joint witnesses (`p = 1 / 2` and biased `p = 3 / 5`)**:
  - `symmetricHalfProb`, `paritySurv_symmetric_four_values`,
    `parityInterventionCost_symmetric_four_witness`.
  - `biasedThreeFifthsProb`, `paritySurv_biased_four_values`,
    `parityInterventionCost_biased_four_sInf_witness`, `paritySurv_biased_five_values`,
    `parityInterventionCost_biased_five_sInf_witness`.

## Source correspondence

`arxiv.tex` (`arXiv:2609.13000`):
* Section 2.2 & Section 3.2 (lines 382 & 535–552): `discretePmf_paritySurv_eq_measureReal`,
  `discreteHazard_paritySurv_succ_eq_cond_real`, `prod_one_sub_discreteHazard_paritySurv`,
  `paritySurv_pos`.
* Section 4.1 (`\label{sec:geo}`, lines 635–672, `\label{prop:geo}`):
  `paritySurv_le_mul_survRatio_pow`, `paritySurv_le_mul_survRatio_pow_of_lt`,
  `paritySurv_le_mul_survRatio_pow_sub`, `paritySurv_geom_envelope_rel_tightness`.
* Section 4.2 (`\label{sec:repl}`, lines 673–786, `\label{eq:cost}`, `\label{prop:repl}`,
  `\label{alg:replacement}`): `renewalCycleLength`, `toReal_lintegral_renewalCycleLength`,
  `renewalCycleCost`, `integral_renewalCycleCost`, `parityInterventionCost`,
  `parityInterventionCost_eq_cycle_ratio`, `parityInterventionCost_succ_le_iff`,
  `parityInterventionCost_lt_succ_iff`, `parityInterventionCost_le_succ_of_le_succ`,
  `parityInterventionCost_monotoneOn_of_le_succ`, `parityInterventionCost_quasiconvex`,
  `isMinOn_parityInterventionCost_of_first_crossing`,
  `exists_min_parityInterventionCost_of_exists_le_succ`,
  `isMinOn_parityInterventionCost_sInf_hazard_crossing`,
  `tendsto_parityInterventionCost_atTop`,
  `reactiveCostRate_le_parityInterventionCost_of_forall_succ_le`,
  `optimalHorizonAge`, `optimalHorizonAge_mem_Icc`,
  `isMinOn_parityInterventionCost_Icc_optimalHorizonAge`,
  `isMinOn_parityInterventionCost_optimalHorizonAge_of_le_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13000

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Section 3.2 PMF, conditional hazard, product form, and strict positivity -/

section SurvivalHazardBridges

/-- **Exact PMF identity (`arxiv.tex`, Section 3.2, line 540)**: for `k ≥ 1` and `n : ℕ`,
`discretePmf (paritySurv p k) n = ℙ₀(T_k = n)`. -/
theorem discretePmf_paritySurv_eq_measureReal (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    discretePmf (paritySurv p k) n =
      (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
        {ω | parityCorrectedTime k ω = (n : WithTop ℕ)} := by
  let P := markovChainLaw (Measure.dirac 0) (integerWalk p)
  cases n with
  | zero =>
    rw [discretePmf_zero, Nat.cast_zero]
    have hzero : P {ω | parityCorrectedTime k ω = 0} = 0 := by
      rw [← measure_empty (μ := P)]
      refine measure_congr ?_
      filter_upwards [ae_one_le_parityCorrectedTime p hk] with ω h1
      simp only [Set.mem_empty_iff_false]
      exact ⟨fun h0 ↦ absurd (h0 ▸ h1) (by decide), False.elim⟩
    change 0 = P.real {ω | parityCorrectedTime k ω = 0}
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  | succ m =>
    rw [discretePmf_succ, paritySurv_def, paritySurv_def]
    let Aeq : Set (ℕ → ℤ) := {ω | parityCorrectedTime k ω = ((m + 1 : ℕ) : WithTop ℕ)}
    let Agt : Set (ℕ → ℤ) := {ω | ((m + 1 : ℕ) : WithTop ℕ) < parityCorrectedTime k ω}
    have hunion : {ω : ℕ → ℤ | (m : WithTop ℕ) < parityCorrectedTime k ω} = Aeq ∪ Agt := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Aeq, Agt]
      induction parityCorrectedTime k ω using WithTop.recTopCoe with
      | top => simp
      | coe t =>
        rw [ENat.some_eq_natCast]
        simp only [Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_inj]
        omega
    have hdisj : Disjoint Aeq Agt :=
      Set.disjoint_left.mpr fun ω (h1 : parityCorrectedTime k ω = _)
        (h2 : _ < parityCorrectedTime k ω) ↦ lt_irrefl _ (h1 ▸ h2)
    have hmeas : MeasurableSet Agt :=
      (measurableSet_Ioi : MeasurableSet (Set.Ioi ((m + 1 : ℕ) : WithTop ℕ))).preimage
        (measurable_parityCorrectedTime k)
    change P.real {ω | (m : WithTop ℕ) < parityCorrectedTime k ω} - P.real Agt = P.real Aeq
    rw [hunion, measureReal_union hdisj hmeas, add_sub_cancel_right]

/-- **Exact conditional-hazard identity (`arxiv.tex`, Section 3.2, line 543)**: for `k ≥ 1` and
`n : ℕ`, `discreteHazard (paritySurv p k) (n + 1) = ℙ₀(T_k = n + 1) / ℙ₀(T_k ≥ n + 1)`. -/
theorem discreteHazard_paritySurv_succ_eq_cond_real (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    discreteHazard (paritySurv p k) (n + 1) =
      (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
          {ω | parityCorrectedTime k ω = ((n + 1 : ℕ) : WithTop ℕ)} /
        (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
          {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ parityCorrectedTime k ω} := by
  have hge_eq : {ω : ℕ → ℤ | ((n + 1 : ℕ) : WithTop ℕ) ≤ parityCorrectedTime k ω} =
      {ω : ℕ → ℤ | (n : WithTop ℕ) < parityCorrectedTime k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    induction parityCorrectedTime k ω using WithTop.recTopCoe with
    | top => simp
    | coe t =>
      rw [ENat.some_eq_natCast]
      simp only [Nat.cast_withTop, WithTop.coe_le_coe, WithTop.coe_lt_coe]
      omega
  rw [hge_eq, ← paritySurv_def, ← discretePmf_paritySurv_eq_measureReal p hk (n + 1),
    discretePmf_succ, discreteHazard_succ]

/-- **Corollary `cor:main` (i) — Unconditional hazard product formula**: for all `p : unitInterval`,
`k ≥ 1`, and `n : ℕ`, `∏ j ∈ Finset.range n, (1 - discreteHazard (paritySurv p k) (j + 1)) =
paritySurv p k n`. -/
theorem prod_one_sub_discreteHazard_paritySurv (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 - discreteHazard (paritySurv p k) (j + 1)) = paritySurv p k n := by
  induction n with
  | zero => simp [paritySurv_zero p hk]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    rcases (paritySurv_nonneg p k m).eq_or_lt with hm0 | hm_pos
    · have hm1 : paritySurv p k (m + 1) = 0 :=
        le_antisymm ((paritySurv_antitone p k (Nat.le_succ m)).trans hm0.symm.le)
          (paritySurv_nonneg p k (m + 1))
      rw [← hm0, hm1, zero_mul]
    · rw [← discreteSurvRatio_eq_one_sub_hazard hm_pos, discreteSurvRatio_def,
        mul_div_cancel₀ _ hm_pos.ne']

private lemma pow_diag_le_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hnn : ∀ i j, 0 ≤ Q i j) (i : ι) :
    ∀ n : ℕ, (Q i i) ^ n ≤ (Q ^ n) i i
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    have hpow_nn : ∀ u v, 0 ≤ (Q ^ n) u v := fun u v ↦ by
      induction n generalizing u v with
      | zero =>
        rw [pow_zero]
        by_cases huv : u = v
        · subst huv; simp
        · rw [Matrix.one_apply_ne huv]
      | succ m ihm =>
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ihm u w) (hnn w v)
    calc (Q i i) ^ n * Q i i
        ≤ (Q ^ n) i i * Q i i :=
          mul_le_mul_of_nonneg_right (pow_diag_le_pow_apply hnn i n) (hnn i i)
      _ ≤ ∑ w : ι, (Q ^ n) i w * Q w i :=
          Finset.single_le_sum (fun w _ ↦ mul_nonneg (hpow_nn i w) (hnn w i)) (Finset.mem_univ i)

/-- **Strict positivity of `paritySurv p k n`** in the non-degenerate regime `2 ≤ k` and
`0 < p < 1` (`arxiv.tex`, Remark `k = 1`, line 328). -/
theorem paritySurv_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {k : ℕ}
    (hk : 2 ≤ k) (n : ℕ) : 0 < paritySurv p k n := by
  have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hk_eq : k = 2 * r := by omega
    subst hk_eq
    have hr_pos : 0 < r := by omega
    rw [paritySurv_even_eq_pow_mulVec_one p hr_pos n]
    simp only [Matrix.mulVec, dotProduct, mul_one]
    have hnn := (isRowSubstochastic_evenSkeletonSubmatrix p r).nonneg
    have hpow_nn := ((isRowSubstochastic_evenSkeletonSubmatrix p r).pow n).nonneg
    have h00 : 0 < evenSkeletonSubmatrix p r ⟨0, hr_pos⟩ ⟨0, hr_pos⟩ := by
      simp only [evenSkeletonSubmatrix_apply, ↓reduceIte]; positivity
    exact (pow_pos h00 n).trans_le ((pow_diag_le_pow_apply hnn ⟨0, hr_pos⟩ n).trans
      (Finset.single_le_sum (fun j _ ↦ hpow_nn ⟨0, hr_pos⟩ j)
        (Finset.mem_univ (⟨0, hr_pos⟩ : Fin r))))
  · subst hr
    have hr_pos : 0 < r := by omega
    cases n with
    | zero =>
      rw [paritySurv_zero p (by omega)]
      exact zero_lt_one
    | succ m =>
      rw [paritySurv_odd_succ_eq_pow_mulVec_one p hr_pos m]
      simp only [Matrix.mulVec, dotProduct, mul_one]
      have hnn := (isRowSubstochastic_oddSkeletonSubmatrix p r).nonneg
      have hpow_nn := ((isRowSubstochastic_oddSkeletonSubmatrix p r).pow m).nonneg
      have h00 : 0 < oddSkeletonSubmatrix p r ⟨0, hr_pos⟩ ⟨0, hr_pos⟩ := by
        simp only [oddSkeletonSubmatrix_apply, ↓reduceIte]; positivity
      exact (pow_pos h00 m).trans_le ((pow_diag_le_pow_apply hnn ⟨0, hr_pos⟩ m).trans
        (Finset.single_le_sum (fun j _ ↦ hpow_nn ⟨0, hr_pos⟩ j)
          (Finset.mem_univ (⟨0, hr_pos⟩ : Fin r))))

end SurvivalHazardBridges

/-! ### 2. Geometric persistence-probability envelope (`prop:geo`, Section 4.1) -/

section GeometricEnvelope

/-- **Proposition `prop:geo` (unconditional weak-anchor form)**: for every `p : unitInterval`,
`k ≥ 1`, and `n₀ ≤ H`,
`paritySurv p k H ≤ paritySurv p k n₀ * discreteSurvRatio (paritySurv p k) n₀ ^ (H - n₀)`. -/
theorem paritySurv_le_mul_survRatio_pow (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {n₀ H : ℕ}
    (hle : n₀ ≤ H) :
    paritySurv p k H ≤
      paritySurv p k n₀ * discreteSurvRatio (paritySurv p k) n₀ ^ (H - n₀) := by
  rcases (paritySurv_nonneg p k n₀).eq_or_lt with h0 | hpos
  · have hH0 : paritySurv p k H = 0 :=
      le_antisymm ((paritySurv_antitone p k hle).trans h0.symm.le) (paritySurv_nonneg p k H)
    rw [hH0, ← h0, zero_mul]
  · exact le_mul_discreteSurvRatio_pow_of_isDiscreteIFR (isDiscreteIFR_paritySurv p hk)
      (paritySurv_nonneg p k) hle hpos

/-- **Proposition `prop:geo` (`n₀ < H` statement)**: for any anchor `n₀ < H` and `k ≥ 1`,
`ℙ₀(T_k > H) ≤ paritySurv p k n₀ * discreteSurvRatio (paritySurv p k) n₀ ^ (H - n₀)`. -/
theorem paritySurv_le_mul_survRatio_pow_of_lt (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {n₀ H : ℕ}
    (hlt : n₀ < H) :
    paritySurv p k H ≤
      paritySurv p k n₀ * discreteSurvRatio (paritySurv p k) n₀ ^ (H - n₀) :=
  paritySurv_le_mul_survRatio_pow p hk hlt.le

/-- **Adaptive local persistence envelope (`prop:geo` proof, line 656)**: for `ℓ ≤ H` and `k ≥ 1`,
`paritySurv p k H ≤ paritySurv p k (H - ℓ) * discreteSurvRatio (paritySurv p k) (H - ℓ) ^ ℓ`. -/
theorem paritySurv_le_mul_survRatio_pow_sub (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {ℓ H : ℕ}
    (hℓ : ℓ ≤ H) :
    paritySurv p k H ≤
      paritySurv p k (H - ℓ) * discreteSurvRatio (paritySurv p k) (H - ℓ) ^ ℓ := by
  have h := paritySurv_le_mul_survRatio_pow p hk (Nat.sub_le H ℓ)
  rwa [Nat.sub_sub_self hℓ] at h

/-- **Relative tightness of the geometric persistence envelope (`prop:geo` proof, line 660)**:
when `ℓ ≤ H` and `0 < paritySurv p k H`, the ratio of the geometric upper bound to
`paritySurv p k H` equals `∏ j ∈ Ico (H - ℓ) H, (r_k(H - ℓ) / r_k(j))` and is at least `1`. -/
theorem paritySurv_geom_envelope_rel_tightness (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {ℓ H : ℕ}
    (hℓ : ℓ ≤ H) (hpos : 0 < paritySurv p k H) :
    paritySurv p k (H - ℓ) * discreteSurvRatio (paritySurv p k) (H - ℓ) ^ ℓ /
        paritySurv p k H =
      ∏ j ∈ Finset.Ico (H - ℓ) H,
        (discreteSurvRatio (paritySurv p k) (H - ℓ) / discreteSurvRatio (paritySurv p k) j) ∧
    1 ≤ paritySurv p k (H - ℓ) * discreteSurvRatio (paritySurv p k) (H - ℓ) ^ ℓ /
      paritySurv p k H :=
  geom_envelope_rel_tightness (isDiscreteIFR_paritySurv p hk) (paritySurv_antitone p k) hℓ hpos

end GeometricEnvelope

/-! ### 3. Renewal-cycle derivation (`eq:cost`), `prop:repl`, and `alg:replacement` -/

section PreventiveIntervention

/-- Renewal-cycle duration $C_\tau = \min(T_k, \tau)$ under preventive intervention at age $\tau$
(`arxiv.tex`, Section 4.2, line 682). -/
noncomputable def renewalCycleLength (k τ : ℕ) (ω : ℕ → ℤ) : WithTop ℕ :=
  min (parityCorrectedTime k ω) (τ : WithTop ℕ)

theorem renewalCycleLength_def (k τ : ℕ) (ω : ℕ → ℤ) :
    renewalCycleLength k τ ω = min (parityCorrectedTime k ω) (τ : WithTop ℕ) := rfl

@[fun_prop]
theorem measurable_renewalCycleLength (k τ : ℕ) : Measurable (renewalCycleLength k τ) := by
  change Measurable ((fun x : WithTop ℕ ↦ min x (τ : WithTop ℕ)) ∘ parityCorrectedTime k)
  exact (measurable_of_countable _).comp (measurable_parityCorrectedTime k)

/-- **Expected renewal-cycle length (`arxiv.tex`, lines 684–690)**:
`𝔼₀[min(T_k, τ)] = ∑_{n=0}^{τ-1} \bar{F}_k(n) = discreteTruncMean (paritySurv p k) τ`. -/
theorem toReal_lintegral_renewalCycleLength (p : unitInterval) (k τ : ℕ) :
    (∫⁻ ω, ENat.toENNReal (renewalCycleLength k τ ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal =
      discreteTruncMean (paritySurv p k) τ := by
  let P := markovChainLaw (Measure.dirac 0) (integerWalk p)
  rw [lintegral_toENNReal_eq_tsum_measure_gt P (measurable_renewalCycleLength k τ)]
  have hgt : ∀ n : ℕ, P {ω | (n : WithTop ℕ) < renewalCycleLength k τ ω} =
      if n < τ then P {ω | (n : WithTop ℕ) < parityCorrectedTime k ω} else 0 := fun n ↦ by
    by_cases hn : n < τ
    · rw [ite_eq_left hn]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, renewalCycleLength_def, lt_min_iff,
        Nat.cast_withTop, WithTop.coe_lt_coe, hn, and_true]
    · rw [ite_eq_right hn]
      have hemp : {ω : ℕ → ℤ | (n : WithTop ℕ) < renewalCycleLength k τ ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, renewalCycleLength_def,
          lt_min_iff, not_and]
        intro _ hlt
        exact hn (WithTop.coe_lt_coe.mp hlt)
      simp [hemp]
  simp_rw [hgt]
  have htsum :
      (∑' n : ℕ, if n < τ then P {ω | (n : WithTop ℕ) < parityCorrectedTime k ω} else 0) =
        ∑ n ∈ Finset.range τ,
          (if n < τ then P {ω | (n : WithTop ℕ) < parityCorrectedTime k ω} else 0) :=
    tsum_eq_sum fun n hn ↦ ite_eq_right (mt Finset.mem_range.mpr hn)
  rw [htsum]
  have hfin : ∀ n ∈ Finset.range τ,
      (if n < τ then P {ω | (n : WithTop ℕ) < parityCorrectedTime k ω} else 0) ≠ ⊤ :=
    fun n _ ↦ by split_ifs <;> simp [measure_ne_top]
  rw [ENNReal.toReal_sum hfin, discreteTruncMean_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [ite_eq_left (Finset.mem_range.mp hn), ← measureReal_def, ← paritySurv_def]

/-- Single-cycle intervention cost (`cP` if `T_k > τ`, else acute care cost `cF`) under the
end-of-period telemetry convention (`arxiv.tex`, lines 692–711). -/
noncomputable def renewalCycleCost (k : ℕ) (cP cF : ℝ) (τ : ℕ) (ω : ℕ → ℤ) : ℝ :=
  Set.indicator {w | (τ : WithTop ℕ) < parityCorrectedTime k w} (fun _ ↦ cP) ω +
    Set.indicator {w | parityCorrectedTime k w ≤ (τ : WithTop ℕ)} (fun _ ↦ cF) ω

theorem renewalCycleCost_def (k : ℕ) (cP cF : ℝ) (τ : ℕ) (ω : ℕ → ℤ) :
    renewalCycleCost k cP cF τ ω =
      Set.indicator {w | (τ : WithTop ℕ) < parityCorrectedTime k w} (fun _ ↦ cP) ω +
        Set.indicator {w | parityCorrectedTime k w ≤ (τ : WithTop ℕ)} (fun _ ↦ cF) ω := rfl

/-- **Expected cost per renewal cycle (`arxiv.tex`, lines 693–700)**:
`𝔼₀[renewalCycleCost] = cP * \bar{F}_k(τ) + cF * (1 - \bar{F}_k(τ))`. -/
theorem integral_renewalCycleCost (p : unitInterval) (k : ℕ) (cP cF : ℝ) (τ : ℕ) :
    ∫ ω, renewalCycleCost k cP cF τ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p) =
      ageReplacementCostNum (paritySurv p k) cP cF τ := by
  let P := markovChainLaw (Measure.dirac 0) (integerWalk p)
  have hmeas_gt : MeasurableSet {w : ℕ → ℤ | (τ : WithTop ℕ) < parityCorrectedTime k w} :=
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (τ : WithTop ℕ))).preimage
      (measurable_parityCorrectedTime k)
  have hcompl : {w : ℕ → ℤ | parityCorrectedTime k w ≤ (τ : WithTop ℕ)} =
      {w : ℕ → ℤ | (τ : WithTop ℕ) < parityCorrectedTime k w}ᶜ := by ext w; simp [not_lt]
  have hint1 : Integrable
      (Set.indicator {w : ℕ → ℤ | (τ : WithTop ℕ) < parityCorrectedTime k w} (fun _ ↦ cP)) P :=
    (integrable_const cP).indicator hmeas_gt
  have hint2 : Integrable
      (Set.indicator {w : ℕ → ℤ | parityCorrectedTime k w ≤ (τ : WithTop ℕ)} (fun _ ↦ cF)) P :=
    (integrable_const cF).indicator (hcompl ▸ hmeas_gt.compl)
  rw [funext (renewalCycleCost_def k cP cF τ), integral_add hint1 hint2,
    integral_indicator_const _ hmeas_gt, hcompl, integral_indicator_const _ hmeas_gt.compl,
    probReal_compl_eq_one_sub hmeas_gt, smul_eq_mul, smul_eq_mul, mul_comm _ cP, mul_comm _ cF,
    ageReplacementCostNum_def, paritySurv_def]

/-- Long-run preventive intervention renewal cost rate $J(\tau)$ (`eq:cost`) for the
parity-corrected lifetime `paritySurv p k`. -/
noncomputable def parityInterventionCost (p : unitInterval) (k : ℕ) (cP cF : ℝ) (τ : ℕ) : ℝ :=
  ageReplacementCost (paritySurv p k) cP cF τ

theorem parityInterventionCost_def (p : unitInterval) (k : ℕ) (cP cF : ℝ) (τ : ℕ) :
    parityInterventionCost p k cP cF τ = ageReplacementCost (paritySurv p k) cP cF τ := rfl

/-- **Renewal-reward derivation of `eq:cost` (`arxiv.tex`, lines 681–708)**:
`J(τ) = 𝔼₀[renewalCycleCost] / 𝔼₀[min(T_k, τ)]`. -/
theorem parityInterventionCost_eq_cycle_ratio (p : unitInterval) (k : ℕ) (cP cF : ℝ) (τ : ℕ) :
    parityInterventionCost p k cP cF τ =
      (∫ ω, renewalCycleCost k cP cF τ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p)) /
        (∫⁻ ω, ENat.toENNReal (renewalCycleLength k τ ω)
          ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal := by
  rw [integral_renewalCycleCost, toReal_lintegral_renewalCycleLength, parityInterventionCost_def,
    ageReplacementCost_def]

/-- **One-step decrease condition (`prop:repl` proof, line 758)**: for `k ≥ 1`, `1 ≤ τ`,
`0 < paritySurv p k τ`, and `cP < cF`,
`J(τ + 1) ≤ J(τ) ↔ h_k(τ + 1) ≤ J(τ) / (cF - cP)`. -/
theorem parityInterventionCost_succ_le_iff (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {cP cF : ℝ}
    {τ : ℕ} (hτ : 1 ≤ τ) (hS : 0 < paritySurv p k τ) (hC : cP < cF) :
    parityInterventionCost p k cP cF (τ + 1) ≤ parityInterventionCost p k cP cF τ ↔
      discreteHazard (paritySurv p k) (τ + 1) ≤
        parityInterventionCost p k cP cF τ / (cF - cP) := by
  have hS0 : 0 < paritySurv p k 0 := by rw [paritySurv_zero p hk]; exact zero_lt_one
  exact ageReplacementCost_succ_le_iff
    (discreteTruncMean_pos (paritySurv_nonneg p k) hS0 hτ) hS hC

/-- **One-step strict increase condition (`prop:repl` proof, line 767)**: for `k ≥ 1`, `1 ≤ τ`,
`0 < paritySurv p k τ`, and `cP < cF`,
`J(τ) < J(τ + 1) ↔ J(τ) / (cF - cP) < h_k(τ + 1)`. -/
theorem parityInterventionCost_lt_succ_iff (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {cP cF : ℝ}
    {τ : ℕ} (hτ : 1 ≤ τ) (hS : 0 < paritySurv p k τ) (hC : cP < cF) :
    parityInterventionCost p k cP cF τ < parityInterventionCost p k cP cF (τ + 1) ↔
      parityInterventionCost p k cP cF τ / (cF - cP) <
        discreteHazard (paritySurv p k) (τ + 1) := by
  have hS0 : 0 < paritySurv p k 0 := by rw [paritySurv_zero p hk]; exact zero_lt_one
  exact ageReplacementCost_lt_succ_iff
    (discreteTruncMean_pos (paritySurv_nonneg p k) hS0 hτ) hS hC

/-- **Single-crossing propagation (`prop:repl`)**: once `J(τ) ≤ J(τ + 1)` at `τ ≥ 1`,
`J(τ + 1) ≤ J(τ + 2)`. -/
theorem parityInterventionCost_le_succ_of_le_succ (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    {cP cF : ℝ} (hC : cP < cF) {τ : ℕ} (hτ : 1 ≤ τ)
    (hstep : parityInterventionCost p k cP cF τ ≤ parityInterventionCost p k cP cF (τ + 1)) :
    parityInterventionCost p k cP cF (τ + 1) ≤ parityInterventionCost p k cP cF (τ + 2) := by
  have hS0 : 0 < paritySurv p k 0 := by rw [paritySurv_zero p hk]; exact zero_lt_one
  exact ageReplacementCost_le_succ_of_le_succ (isDiscreteIFR_paritySurv p hk)
    (paritySurv_antitone p k) (paritySurv_nonneg p k) hS0 hC hτ hstep

/-- **Post-crossing monotonicity (`prop:repl`)**: if `J(τ₀) ≤ J(τ₀ + 1)` at `τ₀ ≥ 1`, then
`parityInterventionCost p k cP cF` is monotone nondecreasing on `Set.Ici τ₀`. -/
theorem parityInterventionCost_monotoneOn_of_le_succ (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    {cP cF : ℝ} (hC : cP < cF) {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀)
    (hstep : parityInterventionCost p k cP cF τ₀ ≤ parityInterventionCost p k cP cF (τ₀ + 1)) :
    MonotoneOn (parityInterventionCost p k cP cF) (Set.Ici τ₀) := by
  have hS0 : 0 < paritySurv p k 0 := by rw [paritySurv_zero p hk]; exact zero_lt_one
  exact ageReplacementCost_monotoneOn_of_le_succ (isDiscreteIFR_paritySurv p hk)
    (paritySurv_antitone p k) (paritySurv_nonneg p k) hS0 hC hτ₀ hstep

/-- **Proposition `prop:repl` — Discrete quasi-convexity of `parityInterventionCost`**:
for `k ≥ 1`, `cP < cF`, and `1 ≤ τ₁ ≤ τ₂ ≤ τ₃`,
`J(τ₂) ≤ max (J(τ₁)) (J(τ₃))`. -/
theorem parityInterventionCost_quasiconvex (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {cP cF : ℝ}
    (hC : cP < cF) {τ₁ τ₂ τ₃ : ℕ} (h1 : 1 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h23 : τ₂ ≤ τ₃) :
    parityInterventionCost p k cP cF τ₂ ≤
      max (parityInterventionCost p k cP cF τ₁) (parityInterventionCost p k cP cF τ₃) := by
  have hS0 : 0 < paritySurv p k 0 := by rw [paritySurv_zero p hk]; exact zero_lt_one
  exact ageReplacementCost_quasiconvex (isDiscreteIFR_paritySurv p hk)
    (paritySurv_antitone p k) (paritySurv_nonneg p k) hS0 hC h1 h12 h23

/-- **First-crossing global optimality (`prop:repl`)**: if `1 ≤ τStar` satisfies
`J(τStar) ≤ J(τStar + 1)` and `J(τ + 1) ≤ J(τ)` for all `1 ≤ τ < τStar`, then `τStar` globally
minimizes `parityInterventionCost p k cP cF` over all `τ ≥ 1`. -/
theorem isMinOn_parityInterventionCost_of_first_crossing (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    {cP cF : ℝ} (hC : cP < cF) {τStar : ℕ} (hτStar : 1 ≤ τStar)
    (hcross : parityInterventionCost p k cP cF τStar ≤
      parityInterventionCost p k cP cF (τStar + 1))
    (hbefore : ∀ τ, 1 ≤ τ → τ < τStar →
      parityInterventionCost p k cP cF (τ + 1) ≤ parityInterventionCost p k cP cF τ) :
    ∀ τ, 1 ≤ τ → parityInterventionCost p k cP cF τStar ≤ parityInterventionCost p k cP cF τ := by
  have hS0 : 0 < paritySurv p k 0 := by rw [paritySurv_zero p hk]; exact zero_lt_one
  exact isMinOn_ageReplacementCost_of_first_crossing (isDiscreteIFR_paritySurv p hk)
    (paritySurv_antitone p k) (paritySurv_nonneg p k) hS0 hC hτStar hcross hbefore

/-- **Existence of global minimizer (`prop:repl`)** whenever at least one non-decreasing step
occurs on `{τ | 1 ≤ τ}`. -/
theorem exists_min_parityInterventionCost_of_exists_le_succ (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    {cP cF : ℝ} (hC : cP < cF)
    (hex : ∃ τ : ℕ, 1 ≤ τ ∧
      parityInterventionCost p k cP cF τ ≤ parityInterventionCost p k cP cF (τ + 1)) :
    ∃ τStar : ℕ, 1 ≤ τStar ∧
      ∀ τ, 1 ≤ τ →
        parityInterventionCost p k cP cF τStar ≤ parityInterventionCost p k cP cF τ := by
  have hS0 : 0 < paritySurv p k 0 := by rw [paritySurv_zero p hk]; exact zero_lt_one
  exact exists_min_ageReplacementCost_of_exists_le_succ (isDiscreteIFR_paritySurv p hk)
    (paritySurv_antitone p k) (paritySurv_nonneg p k) hS0 hC hex

/-- **Hazard-crossing infimum characterization (`prop:repl` proof, lines 763–769)**:
in the non-degenerate regime `2 ≤ k`, `0 < p < 1`, and `cP < cF`, whenever the strict crossing set
`S_cross = {τ | 1 ≤ τ ∧ J(τ) / (cF - cP) < h_k(τ + 1)}` is nonempty,
`τ* = sInf S_cross` satisfies `1 ≤ τ*` and globally minimizes `J(τ)` over all `τ ≥ 1`. -/
theorem isMinOn_parityInterventionCost_sInf_hazard_crossing {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {k : ℕ} (hk : 2 ≤ k) {cP cF : ℝ} (hC : cP < cF)
    (hne : ({τ : ℕ | 1 ≤ τ ∧
      parityInterventionCost p k cP cF τ / (cF - cP) <
        discreteHazard (paritySurv p k) (τ + 1)}).Nonempty) :
    let S := {τ : ℕ | 1 ≤ τ ∧
      parityInterventionCost p k cP cF τ / (cF - cP) <
        discreteHazard (paritySurv p k) (τ + 1)}
    1 ≤ sInf S ∧
      ∀ τ, 1 ≤ τ →
        parityInterventionCost p k cP cF (sInf S) ≤ parityInterventionCost p k cP cF τ := by
  dsimp only
  set S : Set ℕ := {τ : ℕ | 1 ≤ τ ∧
    parityInterventionCost p k cP cF τ / (cF - cP) <
      discreteHazard (paritySurv p k) (τ + 1)}
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hk1 : 1 ≤ k := by omega
  refine ⟨hmem.1, isMinOn_parityInterventionCost_of_first_crossing p hk1 hC hmem.1 ?_ ?_⟩
  · exact ((parityInterventionCost_lt_succ_iff p hk1 hmem.1
      (paritySurv_pos hp0 hp1 hk (sInf S)) hC).mpr hmem.2).le
  · intro τ hτ hlt
    have hnot : τ ∉ S := Nat.notMem_of_lt_sInf hlt
    have hle : discreteHazard (paritySurv p k) (τ + 1) ≤
        parityInterventionCost p k cP cF τ / (cF - cP) :=
      not_lt.mp fun hgt ↦ hnot ⟨hτ, hgt⟩
    exact (parityInterventionCost_succ_le_iff p hk1 hτ (paritySurv_pos hp0 hp1 hk τ) hC).mpr hle

/-- **Asymptotic reactive-care limit (`prop:repl`, line 714)**: as `τ → ∞`,
`parityInterventionCost p k cP cF τ` converges to `reactiveCostRate (paritySurv p k) cF =
cF / 𝔼₀[T_k]`. -/
theorem tendsto_parityInterventionCost_atTop (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    (cP cF : ℝ) :
    Tendsto (parityInterventionCost p k cP cF) atTop
      (𝓝 (reactiveCostRate (paritySurv p k) cF)) := by
  have hS0 : 0 < paritySurv p k 0 := by rw [paritySurv_zero p hk]; exact zero_lt_one
  exact tendsto_ageReplacementCost_reactive cP cF (summable_paritySurv p hk)
    (paritySurv_nonneg p k) hS0

/-- **Reactive-care optimality when no crossing occurs (`prop:repl` / Table 2 `†` regime)**:
if `J(τ + 1) ≤ J(τ)` for every `τ ≥ 1`, then `reactiveCostRate (paritySurv p k) cF ≤ J(τ)` for all
`τ ≥ 1`. -/
theorem reactiveCostRate_le_parityInterventionCost_of_forall_succ_le (p : unitInterval) {k : ℕ}
    (hk : 1 ≤ k) {cP cF : ℝ}
    (hdec : ∀ τ, 1 ≤ τ →
      parityInterventionCost p k cP cF (τ + 1) ≤ parityInterventionCost p k cP cF τ) :
    ∀ τ, 1 ≤ τ →
      reactiveCostRate (paritySurv p k) cF ≤ parityInterventionCost p k cP cF τ := by
  have hS0 : 0 < paritySurv p k 0 := by rw [paritySurv_zero p hk]; exact zero_lt_one
  exact reactive_limit_le_ageReplacementCost_of_antitone (summable_paritySurv p hk)
    (paritySurv_nonneg p k) hS0 hdec

/-- **Algorithm `alg:replacement` finite-horizon optimizer**: returns an integer age in
`[1, τMax]` minimizing `parityInterventionCost p k cP cF` over `{1, …, τMax}` when `1 ≤ τMax`
(and `0` if `τMax = 0`). -/
noncomputable def optimalHorizonAge (p : unitInterval) (k : ℕ) (cP cF : ℝ) (τMax : ℕ) : ℕ :=
  if h : (Finset.Icc 1 τMax).Nonempty then
    Classical.choose
      (Finset.exists_min_image (Finset.Icc 1 τMax) (parityInterventionCost p k cP cF) h)
  else 0

/-- For `1 ≤ τMax`, `optimalHorizonAge` lies in `[1, τMax]`. -/
theorem optimalHorizonAge_mem_Icc (p : unitInterval) (k : ℕ) (cP cF : ℝ) {τMax : ℕ}
    (hτMax : 1 ≤ τMax) :
    optimalHorizonAge p k cP cF τMax ∈ Set.Icc 1 τMax := by
  have hne : (Finset.Icc 1 τMax).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hτMax⟩⟩
  rw [optimalHorizonAge, dite_eq_left hne]
  exact Finset.mem_Icc.mp
    (Classical.choose_spec
      (Finset.exists_min_image (Finset.Icc 1 τMax) (parityInterventionCost p k cP cF) hne)).1

/-- **Algorithm `alg:replacement` finite-horizon optimality**: `optimalHorizonAge` minimizes
`parityInterventionCost p k cP cF` over all `τ ∈ [1, τMax]`. -/
theorem isMinOn_parityInterventionCost_Icc_optimalHorizonAge (p : unitInterval) (k : ℕ)
    (cP cF : ℝ) {τMax : ℕ} (hτMax : 1 ≤ τMax) :
    ∀ τ ∈ Set.Icc 1 τMax,
      parityInterventionCost p k cP cF (optimalHorizonAge p k cP cF τMax) ≤
        parityInterventionCost p k cP cF τ := by
  have hne : (Finset.Icc 1 τMax).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hτMax⟩⟩
  intro τ hτ
  rw [optimalHorizonAge, dite_eq_left hne]
  exact (Classical.choose_spec
    (Finset.exists_min_image (Finset.Icc 1 τMax) (parityInterventionCost p k cP cF) hne)).2
    τ (Finset.mem_Icc.mpr hτ)

/-- **Algorithm `alg:replacement` global optimality certificate**: if `k ≥ 1`, `cP < cF`,
`1 ≤ τMax`, and `J(τMax) ≤ J(τMax + 1)` (the hazard has crossed by `τMax`), then
`optimalHorizonAge p k cP cF τMax` globally minimizes `J(τ)` over **all** `τ ≥ 1`. -/
theorem isMinOn_parityInterventionCost_optimalHorizonAge_of_le_succ (p : unitInterval) {k : ℕ}
    (hk : 1 ≤ k) {cP cF : ℝ} (hC : cP < cF) {τMax : ℕ} (hτMax : 1 ≤ τMax)
    (hcross : parityInterventionCost p k cP cF τMax ≤
      parityInterventionCost p k cP cF (τMax + 1)) :
    ∀ τ, 1 ≤ τ →
      parityInterventionCost p k cP cF (optimalHorizonAge p k cP cF τMax) ≤
        parityInterventionCost p k cP cF τ := by
  have hfin := isMinOn_parityInterventionCost_Icc_optimalHorizonAge p k cP cF hτMax
  have hmono := parityInterventionCost_monotoneOn_of_le_succ p hk hC hτMax hcross
  intro τ hτ
  rcases le_or_gt τ τMax with hle | hgt
  · exact hfin τ ⟨hτ, hle⟩
  · exact (hfin τMax ⟨hτMax, le_rfl⟩).trans (hmono Set.self_mem_Ici hgt.le hgt.le)

end PreventiveIntervention

/-! ### 4. Non-degenerate intended-domain witnesses (`p = 1 / 2` and biased `p = 3 / 5`) -/

section IntendedDomainWitness

/-- Symmetric upward-step probability `p = 1 / 2` in `unitInterval`. -/
noncomputable def symmetricHalfProb : unitInterval := ⟨1 / 2, by norm_num⟩

@[simp]
theorem coe_symmetricHalfProb : ((symmetricHalfProb : unitInterval) : ℝ) = 1 / 2 := rfl

/-- Exact parity-skeleton survival values at `k = 4, p = 1 / 2`:
`paritySurv (1 / 2) 4 0 = 1`, `paritySurv (1 / 2) 4 1 = 1`, and
`paritySurv (1 / 2) 4 2 = 7 / 8`. -/
theorem paritySurv_symmetric_four_values :
    paritySurv symmetricHalfProb 4 0 = 1 ∧
      paritySurv symmetricHalfProb 4 1 = 1 ∧
      paritySurv symmetricHalfProb 4 2 = 7 / 8 := by
  have h0 : paritySurv symmetricHalfProb 4 0 = 1 := paritySurv_zero symmetricHalfProb (by omega)
  have hev : ∀ n, paritySurv symmetricHalfProb 4 n =
      (((evenSkeletonSubmatrix symmetricHalfProb 2) ^ n) *ᵥ (fun _ ↦ 1)) ⟨0, by omega⟩ :=
    paritySurv_even_eq_pow_mulVec_one symmetricHalfProb (r := 2) (by omega)
  have hQ00 : evenSkeletonSubmatrix symmetricHalfProb 2 0 0 = 1 / 2 := by
    simp [evenSkeletonSubmatrix_apply]; norm_num
  have hQ01 : evenSkeletonSubmatrix symmetricHalfProb 2 0 1 = 1 / 2 := by
    simp [evenSkeletonSubmatrix_apply, evenWeight_def]; norm_num
  have hQ10 : evenSkeletonSubmatrix symmetricHalfProb 2 1 0 = 1 / 4 := by
    simp [evenSkeletonSubmatrix_apply, evenWeight_def]; norm_num
  have hQ11 : evenSkeletonSubmatrix symmetricHalfProb 2 1 1 = 1 / 2 := by
    simp [evenSkeletonSubmatrix_apply]; norm_num
  have h1 : paritySurv symmetricHalfProb 4 1 = 1 := by
    rw [hev 1, pow_one]
    simp only [Matrix.mulVec, dotProduct, mul_one, Fin.sum_univ_two]
    change evenSkeletonSubmatrix symmetricHalfProb 2 0 0 +
      evenSkeletonSubmatrix symmetricHalfProb 2 0 1 = 1
    linarith
  have h2 : paritySurv symmetricHalfProb 4 2 = 7 / 8 := by
    rw [hev 2, sq]
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.mul_apply, Fin.sum_univ_two]
    change (evenSkeletonSubmatrix symmetricHalfProb 2 0 0 *
          evenSkeletonSubmatrix symmetricHalfProb 2 0 0 +
        evenSkeletonSubmatrix symmetricHalfProb 2 0 1 *
          evenSkeletonSubmatrix symmetricHalfProb 2 1 0) +
      (evenSkeletonSubmatrix symmetricHalfProb 2 0 0 *
          evenSkeletonSubmatrix symmetricHalfProb 2 0 1 +
        evenSkeletonSubmatrix symmetricHalfProb 2 0 1 *
          evenSkeletonSubmatrix symmetricHalfProb 2 1 1) = 7 / 8
    rw [hQ00, hQ01, hQ10, hQ11]; norm_num
  exact ⟨h0, h1, h2⟩

/-- **Joint intended-domain main-theorem witness (`k = 4, p = 1 / 2, cP = 1, cF = 10`)**:
simultaneously instantiates non-degenerate strict likelihood-ratio ordering, Kijima uniform
monotonicity, discrete IFR & NBU, strict single-crossing at `τ* = 1` (`J(1) = 1 < 17 / 16 = J(2)`),
and global optimality of `τ* = 1` over all integer intervention ages `τ ≥ 1`. -/
theorem parityInterventionCost_symmetric_four_witness :
    IsDiscreteIFR (paritySurv symmetricHalfProb 4) ∧
      IsDiscreteNBU (paritySurv symmetricHalfProb 4) ∧
      (evenSkeletonMatrix symmetricHalfProb 2).IsUniformlyMonotone ∧
      parityInterventionCost symmetricHalfProb 4 1 10 1 = 1 ∧
      parityInterventionCost symmetricHalfProb 4 1 10 2 = 17 / 16 ∧
      (∀ τ, 1 ≤ τ →
        parityInterventionCost symmetricHalfProb 4 1 10 1 ≤
          parityInterventionCost symmetricHalfProb 4 1 10 τ) := by
  obtain ⟨hS0, hS1, hS2⟩ := paritySurv_symmetric_four_values
  have hJ1 : parityInterventionCost symmetricHalfProb 4 1 10 1 = 1 := by
    rw [parityInterventionCost_def, ageReplacementCost_def, ageReplacementCostNum_def,
      discreteTruncMean_def, Finset.sum_range_one, hS0, hS1]
    norm_num
  have hJ2 : parityInterventionCost symmetricHalfProb 4 1 10 2 = 17 / 16 := by
    rw [parityInterventionCost_def, ageReplacementCost_def, ageReplacementCostNum_def,
      discreteTruncMean_def, Finset.sum_range_succ, Finset.sum_range_one, hS0, hS1, hS2]
    norm_num
  refine ⟨isDiscreteIFR_paritySurv symmetricHalfProb (by omega),
    isDiscreteNBU_paritySurv symmetricHalfProb (by omega),
    evenSkeletonMatrix_isUniformlyMonotone symmetricHalfProb 2, hJ1, hJ2, ?_⟩
  exact isMinOn_parityInterventionCost_of_first_crossing symmetricHalfProb (by omega)
    (by norm_num) le_rfl (by linarith) fun _ h1 hlt ↦ absurd hlt (not_lt_of_ge h1)

/-- Biased upward-step probability `p = 3 / 5` in `unitInterval`. -/
noncomputable def biasedThreeFifthsProb : unitInterval := ⟨3 / 5, by norm_num⟩

@[simp]
theorem coe_biasedThreeFifthsProb : ((biasedThreeFifthsProb : unitInterval) : ℝ) = 3 / 5 := rfl

/-- Exact parity-skeleton survival values in the biased even regime `p = 3 / 5, k = 4`:
`paritySurv (3 / 5) 4 0 = 1`, `paritySurv (3 / 5) 4 1 = 1`, and
`paritySurv (3 / 5) 4 2 = 528 / 625`. -/
theorem paritySurv_biased_four_values :
    paritySurv biasedThreeFifthsProb 4 0 = 1 ∧
      paritySurv biasedThreeFifthsProb 4 1 = 1 ∧
      paritySurv biasedThreeFifthsProb 4 2 = 528 / 625 := by
  have h0 : paritySurv biasedThreeFifthsProb 4 0 = 1 :=
    paritySurv_zero biasedThreeFifthsProb (by omega)
  have hev : ∀ n, paritySurv biasedThreeFifthsProb 4 n =
      (((evenSkeletonSubmatrix biasedThreeFifthsProb 2) ^ n) *ᵥ (fun _ ↦ 1)) ⟨0, by omega⟩ :=
    paritySurv_even_eq_pow_mulVec_one biasedThreeFifthsProb (r := 2) (by omega)
  have hQ00 : evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 = 12 / 25 := by
    simp [evenSkeletonSubmatrix_apply]; norm_num
  have hQ01 : evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 = 13 / 25 := by
    simp [evenSkeletonSubmatrix_apply, evenWeight_def]; norm_num
  have hQ10 : evenSkeletonSubmatrix biasedThreeFifthsProb 2 1 0 = 72 / 325 := by
    simp [evenSkeletonSubmatrix_apply, evenWeight_def]; norm_num
  have hQ11 : evenSkeletonSubmatrix biasedThreeFifthsProb 2 1 1 = 12 / 25 := by
    simp [evenSkeletonSubmatrix_apply]; norm_num
  have h1 : paritySurv biasedThreeFifthsProb 4 1 = 1 := by
    rw [hev 1, pow_one]
    simp only [Matrix.mulVec, dotProduct, mul_one, Fin.sum_univ_two]
    change evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 +
      evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 = 1
    linarith
  have h2 : paritySurv biasedThreeFifthsProb 4 2 = 528 / 625 := by
    rw [hev 2, sq]
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.mul_apply, Fin.sum_univ_two]
    change (evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 *
          evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 +
        evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 *
          evenSkeletonSubmatrix biasedThreeFifthsProb 2 1 0) +
      (evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 *
          evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 +
        evenSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 *
          evenSkeletonSubmatrix biasedThreeFifthsProb 2 1 1) = 528 / 625
    rw [hQ00, hQ01, hQ10, hQ11]; norm_num
  exact ⟨h0, h1, h2⟩

/-- Biased even (`p = 3 / 5, k = 4, cP = 1, cF = 20`) joint intended-domain witness explicitly
discharging the nonemptiness hypothesis `hne` of
`isMinOn_parityInterventionCost_sInf_hazard_crossing`, proving order-`2` total nonnegativity and
Kijima uniform monotonicity of `evenSkeletonMatrix (3 / 5) 2`, `sInf S_cross = 1`, and global
optimality of `sInf S_cross` over all `τ ≥ 1`. -/
theorem parityInterventionCost_biased_four_sInf_witness :
    let S_cross := {τ : ℕ | 1 ≤ τ ∧
      parityInterventionCost biasedThreeFifthsProb 4 1 20 τ / (20 - 1) <
        discreteHazard (paritySurv biasedThreeFifthsProb 4) (τ + 1)}
    (evenSkeletonMatrix biasedThreeFifthsProb 2).IsTotallyNonnegOfOrder 2 ∧
      (evenSkeletonMatrix biasedThreeFifthsProb 2).IsUniformlyMonotone ∧
      S_cross.Nonempty ∧
      sInf S_cross = 1 ∧
      (∀ τ, 1 ≤ τ →
        parityInterventionCost biasedThreeFifthsProb 4 1 20 (sInf S_cross) ≤
          parityInterventionCost biasedThreeFifthsProb 4 1 20 τ) := by
  dsimp only
  set S_cross : Set ℕ := {τ : ℕ | 1 ≤ τ ∧
    parityInterventionCost biasedThreeFifthsProb 4 1 20 τ / (20 - 1) <
      discreteHazard (paritySurv biasedThreeFifthsProb 4) (τ + 1)}
  obtain ⟨hS0, hS1, hS2⟩ := paritySurv_biased_four_values
  have hJ1 : parityInterventionCost biasedThreeFifthsProb 4 1 20 1 = 1 := by
    rw [parityInterventionCost_def, ageReplacementCost_def, ageReplacementCostNum_def,
      discreteTruncMean_def, Finset.sum_range_one, hS0, hS1]
    norm_num
  have hh2 : discreteHazard (paritySurv biasedThreeFifthsProb 4) 2 = 97 / 625 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, discreteHazard_succ, hS1, hS2]
    norm_num
  have h1_mem : 1 ∈ S_cross := ⟨le_rfl, by rw [hJ1, hh2]; norm_num⟩
  have hne : S_cross.Nonempty := ⟨1, h1_mem⟩
  have hmin := isMinOn_parityInterventionCost_sInf_hazard_crossing (p := biasedThreeFifthsProb)
    (by norm_num) (by norm_num) (k := 4) (by omega) (cP := 1) (cF := 20) (by norm_num) hne
  have hsInf : sInf S_cross = 1 := le_antisymm (Nat.sInf_le h1_mem) hmin.1
  exact ⟨evenSkeletonMatrix_isTotallyNonnegOfOrder_two biasedThreeFifthsProb 2,
    evenSkeletonMatrix_isUniformlyMonotone biasedThreeFifthsProb 2, hne, hsInf, hmin.2⟩

/-- Exact parity-skeleton survival values in the biased odd regime `p = 3 / 5, k = 5`:
`paritySurv (3 / 5) 5 0 = 1`, `paritySurv (3 / 5) 5 1 = 1`, `paritySurv (3 / 5) 5 2 = 1`, and
`paritySurv (3 / 5) 5 3 = 114 / 125`. -/
theorem paritySurv_biased_five_values :
    paritySurv biasedThreeFifthsProb 5 0 = 1 ∧
      paritySurv biasedThreeFifthsProb 5 1 = 1 ∧
      paritySurv biasedThreeFifthsProb 5 2 = 1 ∧
      paritySurv biasedThreeFifthsProb 5 3 = 114 / 125 := by
  have h0 : paritySurv biasedThreeFifthsProb 5 0 = 1 :=
    paritySurv_zero biasedThreeFifthsProb (by omega)
  have hodd : ∀ m, paritySurv biasedThreeFifthsProb 5 (m + 1) =
      (((oddSkeletonSubmatrix biasedThreeFifthsProb 2) ^ m) *ᵥ (fun _ ↦ 1)) ⟨0, by omega⟩ :=
    paritySurv_odd_succ_eq_pow_mulVec_one biasedThreeFifthsProb (r := 2) (by omega)
  have hQ00 : oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 = 18 / 25 := by
    simp [oddSkeletonSubmatrix_apply]; norm_num
  have hQ01 : oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 = 7 / 25 := by
    simp [oddSkeletonSubmatrix_apply, oddWeight_def]; norm_num
  have hQ10 : oddSkeletonSubmatrix biasedThreeFifthsProb 2 1 0 = 36 / 175 := by
    simp [oddSkeletonSubmatrix_apply, oddWeight_def]; norm_num
  have hQ11 : oddSkeletonSubmatrix biasedThreeFifthsProb 2 1 1 = 12 / 25 := by
    simp [oddSkeletonSubmatrix_apply]; norm_num
  have h1 : paritySurv biasedThreeFifthsProb 5 1 = 1 := by
    rw [hodd 0, pow_zero, Matrix.one_mulVec]
  have h2 : paritySurv biasedThreeFifthsProb 5 2 = 1 := by
    rw [hodd 1, pow_one]
    simp only [Matrix.mulVec, dotProduct, mul_one, Fin.sum_univ_two]
    change oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 +
      oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 = 1
    linarith
  have h3 : paritySurv biasedThreeFifthsProb 5 3 = 114 / 125 := by
    rw [hodd 2, sq]
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.mul_apply, Fin.sum_univ_two]
    change (oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 *
          oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 +
        oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 *
          oddSkeletonSubmatrix biasedThreeFifthsProb 2 1 0) +
      (oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 0 *
          oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 +
        oddSkeletonSubmatrix biasedThreeFifthsProb 2 0 1 *
          oddSkeletonSubmatrix biasedThreeFifthsProb 2 1 1) = 114 / 125
    rw [hQ00, hQ01, hQ10, hQ11]; norm_num
  exact ⟨h0, h1, h2, h3⟩

/-- Biased odd (`p = 3 / 5, k = 5, cP = 1, cF = 30`) joint intended-domain witness exercising the
odd parity skeleton (`r = 2`, boundary `3 p (1 - p)` self-loop, strict interior cost decrease
`J(1) = 1 > 1 / 2 = J(2)` before crossing at `τ* = 2`), explicitly discharging `hne` in
`isMinOn_parityInterventionCost_sInf_hazard_crossing`, proving `sInf S_cross = 2`, and concluding
global optimality of `sInf S_cross` over all `τ ≥ 1`. -/
theorem parityInterventionCost_biased_five_sInf_witness :
    let S_cross := {τ : ℕ | 1 ≤ τ ∧
      parityInterventionCost biasedThreeFifthsProb 5 1 30 τ / (30 - 1) <
        discreteHazard (paritySurv biasedThreeFifthsProb 5) (τ + 1)}
    (oddSkeletonMatrix biasedThreeFifthsProb 2).IsTotallyNonnegOfOrder 2 ∧
      (oddSkeletonMatrix biasedThreeFifthsProb 2).IsUniformlyMonotone ∧
      IsDiscreteIFR (paritySurv biasedThreeFifthsProb 5) ∧
      IsDiscreteNBU (paritySurv biasedThreeFifthsProb 5) ∧
      parityInterventionCost biasedThreeFifthsProb 5 1 30 1 = 1 ∧
      parityInterventionCost biasedThreeFifthsProb 5 1 30 2 = 1 / 2 ∧
      S_cross.Nonempty ∧
      sInf S_cross = 2 ∧
      (∀ τ, 1 ≤ τ →
        parityInterventionCost biasedThreeFifthsProb 5 1 30 (sInf S_cross) ≤
          parityInterventionCost biasedThreeFifthsProb 5 1 30 τ) := by
  dsimp only
  set S_cross : Set ℕ := {τ : ℕ | 1 ≤ τ ∧
    parityInterventionCost biasedThreeFifthsProb 5 1 30 τ / (30 - 1) <
      discreteHazard (paritySurv biasedThreeFifthsProb 5) (τ + 1)}
  obtain ⟨hS0, hS1, hS2, hS3⟩ := paritySurv_biased_five_values
  have hJ1 : parityInterventionCost biasedThreeFifthsProb 5 1 30 1 = 1 := by
    rw [parityInterventionCost_def, ageReplacementCost_def, ageReplacementCostNum_def,
      discreteTruncMean_def, Finset.sum_range_one, hS0, hS1]
    norm_num
  have hJ2 : parityInterventionCost biasedThreeFifthsProb 5 1 30 2 = 1 / 2 := by
    rw [parityInterventionCost_def, ageReplacementCost_def, ageReplacementCostNum_def,
      discreteTruncMean_def, Finset.sum_range_succ, Finset.sum_range_one, hS0, hS1, hS2]
    norm_num
  have hh2 : discreteHazard (paritySurv biasedThreeFifthsProb 5) 2 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, discreteHazard_succ, hS1, hS2]
    norm_num
  have hh3 : discreteHazard (paritySurv biasedThreeFifthsProb 5) 3 = 11 / 125 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, discreteHazard_succ, hS2, hS3]
    norm_num
  have h1_not_mem : 1 ∉ S_cross := fun ⟨_, hlt⟩ ↦ by rw [hJ1, hh2] at hlt; norm_num at hlt
  have h2_mem : 2 ∈ S_cross := ⟨by omega, by rw [hJ2, hh3]; norm_num⟩
  have hne : S_cross.Nonempty := ⟨2, h2_mem⟩
  have hmin := isMinOn_parityInterventionCost_sInf_hazard_crossing (p := biasedThreeFifthsProb)
    (by norm_num) (by norm_num) (k := 5) (by omega) (cP := 1) (cF := 30) (by norm_num) hne
  have hsInf_mem : sInf S_cross ∈ S_cross := Nat.sInf_mem hne
  have hsInf_ne_one : sInf S_cross ≠ 1 := fun heq ↦ h1_not_mem (heq ▸ hsInf_mem)
  have hsInf_le : sInf S_cross ≤ 2 := Nat.sInf_le h2_mem
  have hsInf_ge : 1 ≤ sInf S_cross := hmin.1
  have hsInf : sInf S_cross = 2 := by omega
  exact ⟨oddSkeletonMatrix_isTotallyNonnegOfOrder_two biasedThreeFifthsProb 2,
    oddSkeletonMatrix_isUniformlyMonotone biasedThreeFifthsProb 2,
    isDiscreteIFR_paritySurv biasedThreeFifthsProb (by omega),
    isDiscreteNBU_paritySurv biasedThreeFifthsProb (by omega),
    hJ1, hJ2, hne, hsInf, hmin.2⟩

end IntendedDomainWitness

end Papers.arxiv_2609_13000
