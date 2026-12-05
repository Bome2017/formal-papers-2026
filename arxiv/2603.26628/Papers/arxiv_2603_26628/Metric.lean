module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael Gidlund, "USAM: A Unified Safety-Age
   metric for Timeliness in Heterogeneous IoT Systems", arXiv:2603.26628 (v1),
   https://arxiv.org/abs/2603.26628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26628.Readiness

/-!
# Unified Safety–Age Metric (USAM) Normalization, Monotonicity, and Projections

Formalizes Section III of `arXiv:2603.26628v1`:

1. **Freshness component bounds and greatest-lower-bound characterization**: $[0, 1]$-bounds,
   positivity, target monotonicity, AoS antitonicity, and universal characterization of
   `monitoringFreshness` as the greatest lower bound in $(-\infty, 1]$ of per-class freshness
   factors across any monitoring set $\mathcal{K}_M \subseteq \mathcal{K}$ (including
   $\mathcal{K}_M = \emptyset$).
2. **Reliability and deterministic safety components**: $[0, 1]$-bounds and strict positivity of
   `spdp` and `reliabilityComp` on probability spaces, and positivity, $\le 1$ normalization, and
   duty-cycle monotonicity of `safetyComp` for $\mathrm{SFRT}^* > 0$.
3. **USAM aggregation guarantees and classical projections**: $[0, 1]$-normalization, strict
   positivity, componentwise and duty-cycle monotonicity, and reductions onto freshness-only
   ($w_2 = w_3 = 0$), stochastic freshness–reliability ($w_3 = 0$), reliability–safety ($w_1 = 0$),
   and absent-monitoring ($\mathcal{K}_M = \emptyset$) timeliness formulations.

## Main declarations

- `Papers.arxiv_2603_26628.freshnessFactor_nonneg`,
  `Papers.arxiv_2603_26628.freshnessFactor_le_one`,
  `Papers.arxiv_2603_26628.freshnessFactor_pos`,
  `Papers.arxiv_2603_26628.le_monitoringFreshness_iff`.
- `Papers.arxiv_2603_26628.spdp_nonneg`,
  `Papers.arxiv_2603_26628.spdp_le_one`,
  `Papers.arxiv_2603_26628.reliabilityComp_nonneg`,
  `Papers.arxiv_2603_26628.reliabilityComp_le_one`,
  `Papers.arxiv_2603_26628.safetyComp_pos`,
  `Papers.arxiv_2603_26628.safetyComp_le_one`,
  `Papers.arxiv_2603_26628.safetyComp_mono_dutyCycle`.
- `Papers.arxiv_2603_26628.usam_nonneg`,
  `Papers.arxiv_2603_26628.usam_le_one`,
  `Papers.arxiv_2603_26628.usam_mono`,
  `Papers.arxiv_2603_26628.systemUsam_nonneg`,
  `Papers.arxiv_2603_26628.systemUsam_le_one`,
  `Papers.arxiv_2603_26628.systemUsam_mono_dutyCycle`,
  `Papers.arxiv_2603_26628.systemUsam_eq_freshness_pow`,
  `Papers.arxiv_2603_26628.systemUsam_eq_freshness_reliability`,
  `Papers.arxiv_2603_26628.systemUsam_eq_reliability_safety`,
  `Papers.arxiv_2603_26628.usam_monitoringFreshness_empty`.

## Source correspondence

- Section III (Unified Safety--Age Metric) of `arXiv:2603.26628v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2603_26628

/-! ### 1. Normalized Freshness Factor and Monitoring-Set Infimum -/

section Freshness

/-- `freshnessFactor Δtar aos` is nonnegative whenever `0 ≤ Δtar` and `0 < aos`. -/
theorem freshnessFactor_nonneg {Δtar aos : ℝ} (hΔ : 0 ≤ Δtar) (haos : 0 < aos) :
    0 ≤ freshnessFactor Δtar aos := by
  rw [freshnessFactor_def]
  exact le_min zero_le_one (div_nonneg hΔ haos.le)

/-- `freshnessFactor Δtar aos` is bounded above by `1`. -/
theorem freshnessFactor_le_one (Δtar aos : ℝ) :
    freshnessFactor Δtar aos ≤ 1 := by
  rw [freshnessFactor_def]
  exact min_le_left 1 _

/-- `freshnessFactor Δtar aos` is strictly positive whenever `0 < Δtar` and `0 < aos`. -/
theorem freshnessFactor_pos {Δtar aos : ℝ} (hΔ : 0 < Δtar) (haos : 0 < aos) :
    0 < freshnessFactor Δtar aos := by
  rw [freshnessFactor_def]
  exact lt_min zero_lt_one (div_pos hΔ haos)

/-- `freshnessFactor` is monotone in $\Delta_{\mathrm{tar}}$ when `0 < aos`. -/
theorem freshnessFactor_mono_target {aos Δ₁ Δ₂ : ℝ} (haos : 0 < aos) (hΔ : Δ₁ ≤ Δ₂) :
    freshnessFactor Δ₁ aos ≤ freshnessFactor Δ₂ aos := by
  rw [freshnessFactor_def, freshnessFactor_def]
  exact min_le_min_left 1 (div_le_div_of_nonneg_right hΔ haos.le)

/-- `freshnessFactor` is antitone in $\mathbb{E}[\mathrm{AoS}]$ when `0 ≤ Δtar` and
`0 < aos₁`. -/
theorem freshnessFactor_anti_aos {Δtar aos₁ aos₂ : ℝ} (hΔ : 0 ≤ Δtar) (haos₁ : 0 < aos₁)
    (hle : aos₁ ≤ aos₂) :
    freshnessFactor Δtar aos₂ ≤ freshnessFactor Δtar aos₁ := by
  rw [freshnessFactor_def, freshnessFactor_def]
  exact min_le_min_left 1 (div_le_div_of_nonneg_left hΔ haos₁ hle)

/-- Greatest-lower-bound characterization of `monitoringFreshness` across any (possibly empty)
subset $\mathcal{K}_M \subseteq \mathcal{K}$: when `0 ≤ Δtar` and every $k \in \mathcal{K}_M$ has
`0 < aosClass k`, `c ≤ monitoringFreshness Km Δtar aosClass` holds iff `c ≤ 1` and
`c ≤ freshnessFactor Δtar (aosClass k)` for all $k \in \mathcal{K}_M$. -/
theorem le_monitoringFreshness_iff {ι : Type*} (Km : Finset ι) {Δtar : ℝ} (hΔ : 0 ≤ Δtar)
    {aosClass : ι → ℝ} (haos : ∀ k ∈ Km, 0 < aosClass k) (c : ℝ) :
    c ≤ monitoringFreshness Km Δtar aosClass ↔
      c ≤ 1 ∧ ∀ k ∈ Km, c ≤ freshnessFactor Δtar (aosClass k) := by
  by_cases hKm : Km.Nonempty
  · rw [monitoringFreshness_of_nonempty hKm]
    constructor
    · intro hc
      refine ⟨hc.trans (freshnessFactor_le_one _ _), fun k hk ↦ hc.trans ?_⟩
      exact freshnessFactor_anti_aos hΔ (haos k hk) (Finset.le_sup' aosClass hk)
    · rintro ⟨_, hk⟩
      obtain ⟨k₀, hk₀, heq⟩ := Finset.exists_mem_eq_sup' hKm aosClass
      rw [heq]
      exact hk k₀ hk₀
  · have hempty : Km = ∅ := Finset.not_nonempty_iff_eq_empty.mp hKm
    subst hempty
    simp

end Freshness

/-! ### 2. Safe Packet Delivery Probability, Reliability, and Deterministic Safety -/

section ReliabilityAndSafety

/-- `spdp` is nonnegative on any probability space when `0 ≤ Γ`. -/
theorem spdp_nonneg {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {T : Ω → ℝ} {D Γ : ℝ} (hΓ : 0 ≤ Γ) :
    0 ≤ spdp ℙ T D Γ := by
  rw [spdp_def]
  exact mul_nonneg (sub_nonneg.mpr measureReal_le_one) hΓ

/-- `spdp` is bounded above by $\Gamma$ when `0 ≤ Γ`. -/
theorem spdp_le_gamma {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {T : Ω → ℝ} {D Γ : ℝ} (hΓ : 0 ≤ Γ) :
    spdp ℙ T D Γ ≤ Γ := by
  rw [spdp_def]
  exact mul_le_of_le_one_left hΓ (sub_le_self 1 measureReal_nonneg)

/-- `spdp` is bounded above by `1` whenever `0 ≤ Γ ≤ 1`. -/
theorem spdp_le_one {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {T : Ω → ℝ} {D Γ : ℝ} (hΓ₀ : 0 ≤ Γ) (hΓ₁ : Γ ≤ 1) :
    spdp ℙ T D Γ ≤ 1 :=
  (spdp_le_gamma hΓ₀).trans hΓ₁

/-- `spdp` is strictly positive whenever `0 < Γ` and `ℙ {ω | D < T ω} < 1`. -/
theorem spdp_pos {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {T : Ω → ℝ} {D Γ : ℝ} (hΓ : 0 < Γ) (hp : ℙ {ω | D < T ω} < 1) :
    0 < spdp ℙ T D Γ := by
  have hp_real : ℙ.real {ω | D < T ω} < 1 := by
    simpa [Measure.real] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hp
  rw [spdp_def]
  exact mul_pos (sub_pos.mpr hp_real) hΓ

/-- `reliabilityComp` is nonnegative on any probability space when all `0 ≤ Γ k`. -/
theorem reliabilityComp_nonneg {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (T : ι → Ω → ℝ) (D : ι → ℝ) {Γ : ι → ℝ}
    (hΓ : ∀ k, 0 ≤ Γ k) :
    0 ≤ reliabilityComp ℙ T D Γ := by
  rw [reliabilityComp_def]
  exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ spdp_nonneg (hΓ k)

/-- `reliabilityComp` is bounded above by `1` when all `Γ k ∈ [0, 1]`. -/
theorem reliabilityComp_le_one {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {ℙ : Measure Ω} (T : ι → Ω → ℝ) (D : ι → ℝ) {Γ : ι → ℝ}
    (hΓ₀ : ∀ k, 0 ≤ Γ k) (hΓ₁ : ∀ k, Γ k ≤ 1) :
    reliabilityComp ℙ T D Γ ≤ 1 := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  rw [reliabilityComp_def]
  exact (Finset.inf'_le (fun k ↦ spdp ℙ (T k) (D k) (Γ k)) (Finset.mem_univ k₀)).trans
    (spdp_le_one (hΓ₀ k₀) (hΓ₁ k₀))

/-- `reliabilityComp` is strictly positive when every class has `0 < Γ k` and
`ℙ {ω | D k < T k ω} < 1`. -/
theorem reliabilityComp_pos {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {ℙ : Measure Ω} (T : ι → Ω → ℝ) (D : ι → ℝ) {Γ : ι → ℝ}
    (hΓ : ∀ k, 0 < Γ k) (hp : ∀ k, ℙ {ω | D k < T k ω} < 1) :
    0 < reliabilityComp ℙ T D Γ := by
  rw [reliabilityComp_def]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ spdp_pos (hΓ k) (hp k)

/-- `safetyComp` is strictly positive. -/
theorem safetyComp_pos {ι : Type*} [Fintype ι] [Nonempty ι] (Vmax δ : ℝ) (prio : ι → ℕ)
    (C : ι → ℝ) (sfrtStar : ℝ) :
    0 < safetyComp Vmax δ prio C sfrtStar := by
  rw [safetyComp_def]
  exact Real.exp_pos _

/-- `safetyComp` is bounded above by `1` whenever $V_{\max} \ge 0$, $\delta \le 1$, all
$C_k \ge 0$, and $\mathrm{SFRT}^* > 0$. -/
theorem safetyComp_le_one {ι : Type*} [Fintype ι] [Nonempty ι] {Vmax δ : ℝ} (hV : 0 ≤ Vmax)
    (hδ : δ ≤ 1) (prio : ι → ℕ) {C : ι → ℝ} (hC : ∀ k, 0 ≤ C k) {sfrtStar : ℝ}
    (hS : 0 < sfrtStar) :
    safetyComp Vmax δ prio C sfrtStar ≤ 1 := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  rw [safetyComp_def, Real.exp_le_one_iff]
  have hB : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (wcrtBound Vmax δ prio C) :=
    (wcrtBound_nonneg hV hδ prio hC k₀).trans
      (Finset.le_sup' (wcrtBound Vmax δ prio C) (Finset.mem_univ k₀))
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) hS.le

/-- `safetyComp` is monotone in the receiver duty cycle $\delta$ whenever $V_{\max} \ge 0$ and
$\mathrm{SFRT}^* > 0$. -/
theorem safetyComp_mono_dutyCycle {ι : Type*} [Fintype ι] [Nonempty ι] {Vmax : ℝ}
    (hV : 0 ≤ Vmax) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (prio : ι → ℕ) (C : ι → ℝ) {sfrtStar : ℝ}
    (hS : 0 < sfrtStar) :
    safetyComp Vmax δ₁ prio C sfrtStar ≤ safetyComp Vmax δ₂ prio C sfrtStar := by
  rw [safetyComp_def, safetyComp_def, Real.exp_le_exp]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (wcrtBound Vmax δ₂ prio C) ≤
      Finset.univ.sup' Finset.univ_nonempty (wcrtBound Vmax δ₁ prio C) := by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    exact (wcrtBound_anti_dutyCycle hV hδ prio C k).trans
      (Finset.le_sup' (wcrtBound Vmax δ₁ prio C) (Finset.mem_univ k))
  exact div_le_div_of_nonneg_right (neg_le_neg hsup) hS.le

end ReliabilityAndSafety

/-! ### 3. USAM Aggregation Properties and Classical Metric Projections -/

section UsamProperties

/-- Nonnegativity of `usam` for nonnegative components and weights. -/
theorem usam_nonneg {F R S w₁ w₂ w₃ : ℝ} (hF : 0 ≤ F) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    0 ≤ usam F R S w₁ w₂ w₃ := by
  rw [usam_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hF w₁) (Real.rpow_nonneg hR w₂))
    (Real.rpow_nonneg hS w₃)

/-- Upper bound `usam ≤ 1` when each component lies in `[0, 1]` and weights are nonnegative. -/
theorem usam_le_one {F R S w₁ w₂ w₃ : ℝ} (hF₀ : 0 ≤ F) (hF₁ : F ≤ 1) (hR₀ : 0 ≤ R)
    (hR₁ : R ≤ 1) (hS₀ : 0 ≤ S) (hS₁ : S ≤ 1) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) :
    usam F R S w₁ w₂ w₃ ≤ 1 := by
  rw [usam_def]
  have h1 : F ^ w₁ ≤ 1 := Real.rpow_le_one hF₀ hF₁ hw₁
  have h2 : R ^ w₂ ≤ 1 := Real.rpow_le_one hR₀ hR₁ hw₂
  have h3 : S ^ w₃ ≤ 1 := Real.rpow_le_one hS₀ hS₁ hw₃
  have h12 : F ^ w₁ * R ^ w₂ ≤ 1 := by
    calc F ^ w₁ * R ^ w₂ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg hR₀ w₂) zero_le_one
      _ = 1 := one_mul 1
  calc F ^ w₁ * R ^ w₂ * S ^ w₃ ≤ 1 * 1 :=
        mul_le_mul h12 h3 (Real.rpow_nonneg hS₀ w₃) zero_le_one
    _ = 1 := one_mul 1

/-- Strict positivity of `usam` when all three components are strictly positive. -/
theorem usam_pos {F R S : ℝ} (hF : 0 < F) (hR : 0 < R) (hS : 0 < S) (w₁ w₂ w₃ : ℝ) :
    0 < usam F R S w₁ w₂ w₃ := by
  rw [usam_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hF w₁) (Real.rpow_pos_of_pos hR w₂))
    (Real.rpow_pos_of_pos hS w₃)

/-- Componentwise monotonicity of `usam` on $[0, \infty)^3$ for $w_1, w_2, w_3 \ge 0$. -/
theorem usam_mono {F₁ F₂ R₁ R₂ S₁ S₂ w₁ w₂ w₃ : ℝ} (hF₀ : 0 ≤ F₁) (hF : F₁ ≤ F₂)
    (hR₀ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hS₀ : 0 ≤ S₁) (hS : S₁ ≤ S₂)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) :
    usam F₁ R₁ S₁ w₁ w₂ w₃ ≤ usam F₂ R₂ S₂ w₁ w₂ w₃ := by
  rw [usam_def, usam_def]
  have hp1 : F₁ ^ w₁ ≤ F₂ ^ w₁ := Real.rpow_le_rpow hF₀ hF hw₁
  have hp2 : R₁ ^ w₂ ≤ R₂ ^ w₂ := Real.rpow_le_rpow hR₀ hR hw₂
  have hp3 : S₁ ^ w₃ ≤ S₂ ^ w₃ := Real.rpow_le_rpow hS₀ hS hw₃
  have hp12 : F₁ ^ w₁ * R₁ ^ w₂ ≤ F₂ ^ w₁ * R₂ ^ w₂ :=
    mul_le_mul hp1 hp2 (Real.rpow_nonneg hR₀ w₂) (Real.rpow_nonneg (hF₀.trans hF) w₁)
  exact mul_le_mul hp12 hp3 (Real.rpow_nonneg hS₀ w₃)
    (mul_nonneg (Real.rpow_nonneg (hF₀.trans hF) w₁) (Real.rpow_nonneg (hR₀.trans hR) w₂))

/-- Nonnegativity of `systemUsam`: $0 \le \Psi(\rho)$ when `0 ≤ Δtar`, `0 < aos`, and `0 ≤ Γ k`. -/
theorem systemUsam_nonneg {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {Δtar aos : ℝ} (hΔ : 0 ≤ Δtar) (haos : 0 < aos) {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (T : ι → Ω → ℝ) (D : ι → ℝ) {Γ : ι → ℝ} (hΓ : ∀ k, 0 ≤ Γ k) (Vmax δ : ℝ)
    (prio : ι → ℕ) (C : ι → ℝ) (sfrtStar w₁ w₂ w₃ : ℝ) :
    0 ≤ systemUsam Δtar aos ℙ T D Γ Vmax δ prio C sfrtStar w₁ w₂ w₃ := by
  rw [systemUsam_def]
  exact usam_nonneg (freshnessFactor_nonneg hΔ haos) (reliabilityComp_nonneg T D hΓ)
    (safetyComp_pos Vmax δ prio C sfrtStar).le

/-- Normalized upper bound `systemUsam ≤ 1`: $\Psi(\rho) \le 1$. -/
theorem systemUsam_le_one {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {Δtar aos : ℝ} (hΔ : 0 ≤ Δtar) (haos : 0 < aos) {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (T : ι → Ω → ℝ) (D : ι → ℝ) {Γ : ι → ℝ} (hΓ₀ : ∀ k, 0 ≤ Γ k) (hΓ₁ : ∀ k, Γ k ≤ 1)
    {Vmax δ : ℝ} (hV : 0 ≤ Vmax) (hδ : δ ≤ 1) (prio : ι → ℕ) {C : ι → ℝ}
    (hC : ∀ k, 0 ≤ C k) {sfrtStar w₁ w₂ w₃ : ℝ} (hS : 0 < sfrtStar) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) :
    systemUsam Δtar aos ℙ T D Γ Vmax δ prio C sfrtStar w₁ w₂ w₃ ≤ 1 := by
  rw [systemUsam_def]
  exact usam_le_one (freshnessFactor_nonneg hΔ haos) (freshnessFactor_le_one Δtar aos)
    (reliabilityComp_nonneg T D hΓ₀) (reliabilityComp_le_one T D hΓ₀ hΓ₁)
    (safetyComp_pos Vmax δ prio C sfrtStar).le (safetyComp_le_one hV hδ prio hC hS)
    hw₁ hw₂ hw₃

/-- Holding freshness and deadline reliability fixed, `systemUsam` is monotone nondecreasing in
the receiver duty cycle $\delta$ whenever $V_{\max} \ge 0$, $\mathrm{SFRT}^* > 0$, and
$w_1, w_2, w_3 \ge 0$. -/
theorem systemUsam_mono_dutyCycle {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {Δtar aos : ℝ} (hΔ : 0 ≤ Δtar) (haos : 0 < aos) {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (T : ι → Ω → ℝ) (D : ι → ℝ) {Γ : ι → ℝ} (hΓ : ∀ k, 0 ≤ Γ k) {Vmax δ₁ δ₂ : ℝ}
    (hV : 0 ≤ Vmax) (hδ : δ₁ ≤ δ₂) (prio : ι → ℕ) (C : ι → ℝ) {sfrtStar w₁ w₂ w₃ : ℝ}
    (hS : 0 < sfrtStar) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) :
    systemUsam Δtar aos ℙ T D Γ Vmax δ₁ prio C sfrtStar w₁ w₂ w₃ ≤
      systemUsam Δtar aos ℙ T D Γ Vmax δ₂ prio C sfrtStar w₁ w₂ w₃ := by
  rw [systemUsam_def, systemUsam_def]
  exact usam_mono (freshnessFactor_nonneg hΔ haos) le_rfl
    (reliabilityComp_nonneg T D hΓ) le_rfl
    (safetyComp_pos Vmax δ₁ prio C sfrtStar).le
    (safetyComp_mono_dutyCycle hV hδ prio C hS) hw₁ hw₂ hw₃

/-- Freshness-only projection: when $w_2 = w_3 = 0$, USAM reduces to $F(\rho)^{w_1}$. -/
theorem systemUsam_eq_freshness_pow {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (Δtar aos : ℝ) (ℙ : Measure Ω) (T : ι → Ω → ℝ) (D Γ : ι → ℝ) (Vmax δ : ℝ)
    (prio : ι → ℕ) (C : ι → ℝ) (sfrtStar w₁ : ℝ) :
    systemUsam Δtar aos ℙ T D Γ Vmax δ prio C sfrtStar w₁ 0 0 =
      (freshnessFactor Δtar aos) ^ w₁ := by
  simp [systemUsam_def]

/-- Stochastic-timeliness projection: when $w_3 = 0$, USAM reduces to $F(\rho)^{w_1} R(\rho)^{w_2}$,
ignoring deterministic safety timing. -/
theorem systemUsam_eq_freshness_reliability {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] (Δtar aos : ℝ) (ℙ : Measure Ω) (T : ι → Ω → ℝ) (D Γ : ι → ℝ)
    (Vmax δ : ℝ) (prio : ι → ℕ) (C : ι → ℝ) (sfrtStar w₁ w₂ : ℝ) :
    systemUsam Δtar aos ℙ T D Γ Vmax δ prio C sfrtStar w₁ w₂ 0 =
      (freshnessFactor Δtar aos) ^ w₁ * (reliabilityComp ℙ T D Γ) ^ w₂ := by
  simp [systemUsam_def]

/-- Reliability–safety weight projection: when $w_1 = 0$, USAM reduces to
$R(\rho)^{w_2} S(\rho)^{w_3}$. -/
theorem systemUsam_eq_reliability_safety {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] (Δtar aos : ℝ) (ℙ : Measure Ω) (T : ι → Ω → ℝ) (D Γ : ι → ℝ)
    (Vmax δ : ℝ) (prio : ι → ℕ) (C : ι → ℝ) (sfrtStar w₂ w₃ : ℝ) :
    systemUsam Δtar aos ℙ T D Γ Vmax δ prio C sfrtStar 0 w₂ w₃ =
      (reliabilityComp ℙ T D Γ) ^ w₂ * (safetyComp Vmax δ prio C sfrtStar) ^ w₃ := by
  simp [systemUsam_def]

/-- Absent-monitoring projection: when monitoring traffic is absent ($\mathcal{K}_M = \emptyset$),
`monitoringFreshness` equals `1` and USAM reduces to $R(\rho)^{w_2} S(\rho)^{w_3}$ for every
freshness weight $w_1 \in \mathbb{R}$. -/
theorem usam_monitoringFreshness_empty {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (Δtar : ℝ) (aosClass : ι → ℝ) (ℙ : Measure Ω) (T : ι → Ω → ℝ) (D Γ : ι → ℝ)
    (Vmax δ : ℝ) (prio : ι → ℕ) (C : ι → ℝ) (sfrtStar w₁ w₂ w₃ : ℝ) :
    usam (monitoringFreshness (∅ : Finset ι) Δtar aosClass) (reliabilityComp ℙ T D Γ)
      (safetyComp Vmax δ prio C sfrtStar) w₁ w₂ w₃ =
      (reliabilityComp ℙ T D Γ) ^ w₂ * (safetyComp Vmax δ prio C sfrtStar) ^ w₃ := by
  simp

end UsamProperties

end Papers.arxiv_2603_26628

end
