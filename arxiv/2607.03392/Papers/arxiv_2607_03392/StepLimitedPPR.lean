module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03392.DiffusionPrivacy
public import Papers.arxiv_2607_03392.PPRBounds
public import Papers.arxiv_2607_03392.PPRPrivacy

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Step-Limited PPR Properties (Theorem 3.1) and DP-DiPP Guarantees (`arXiv:2607.03392`)

Proves unconditionally under standard Lean axioms Theorem 3.1 (`thm:approximate_ppr_properties`,
`main.tex:1045-1113`) — codelength bounds and sharp fixed-`λ` repairs (Part 2), total-variation
approximation guarantees (Part 3), and the bundled headline theorem — together with the
end-to-end DP-DiPP per-pixel and RGB privacy certificates (`main.tex:1183-1188, 1235-1238`).

## Main results

- `stepLimitedPPR_expected_log_le`, `stepLimitedPPR_expected_codelength_per_x`,
  `stepLimitedPPR_expected_codelength_uniform`, `stepLimitedPPR_expected_codelength_marginal`:
  Theorem 3.1 Part 2 logarithmic index bound (`main.tex:1087`), per-`x` zeta codelength bound
  (`main.tex:1055-1056`), and the two fixed-`λ` repairs preserving Part 1 `2 α ε`-LDP.
- `stepLimitedPPR_halfTvDist_le_prob_ge`, `stepLimitedPPR_prob_ge_le`,
  `stepLimitedPPR_halfTvDist_le_div_log`, `stepLimitedPPR_halfTvDist_le_beta`: Theorem 3.1 Part 3
  total variation approximation bounds (`main.tex:1058-1063, 1092-1113`).
- `theorem_approximate_ppr_properties`: bundled Theorem 3.1 (`thm:approximate_ppr_properties`).
- `dpDiPP_pixel_step_isLocalDP`, `dpDiPP_rgb_step_isLocalDP`: end-to-end DP-DiPP privacy
  certificates (`main.tex:1183-1188, 1235-1238`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_03392

/-! ### Section 1: Step-Limited PPR Codelength Bounds & Fixed-`λ` Repairs (Theorem 3.1 Part 2) -/

/-- Almost-sure monotonicity `K_n^α ≤ K` (`main.tex:1085`). -/
theorem stepLimitedPPRIndex_le_exactPPRIndex_ae {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓜] {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 0 < n)
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    ∀ᵐ ω ∂μ, stepLimitedPPRIndex n α (P.rnDeriv Q) M E V ω ≤
      exactPPRIndex α (P.rnDeriv Q) M E V ω := by
  have hr : Measurable (P.rnDeriv Q) := Measure.measurable_rnDeriv P Q
  have hr1 : ∫⁻ m, P.rnDeriv Q m ∂Q = 1 := by
    rw [Measure.lintegral_rnDeriv hPQ, measure_univ]
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  have hmeas_good : MeasurableSet (⋃ k : ℕ, exactPPRStrictMinAt α (P.rnDeriv Q) k) :=
    MeasurableSet.iUnion (measurableSet_exactPPRStrictMinAt α hr)
  have hae_can : ∀ᵐ p ∂pprMeasure Q, p ∈ ⋃ k : ℕ, exactPPRStrictMinAt α (P.rnDeriv Q) k :=
    (ae_exists_strict_min_exactPPR Q hα hr hr1).mono fun p hp ↦ Set.mem_iUnion.mpr hp
  have hae_ω : ∀ᵐ ω ∂μ, Φ ω ∈ ⋃ k : ℕ, exactPPRStrictMinAt α (P.rnDeriv Q) k :=
    (ae_map_iff hproc.2.aemeasurable hmeas_good).mp (hproc.2.map_eq.symm ▸ hae_can)
  filter_upwards [hae_ω] with ω hω
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
  rw [stepLimitedPPRIndex_comp n α (P.rnDeriv Q) (fun j p ↦ p.1 j) (fun j p ↦ p.2.1 j)
      (fun j p ↦ p.2.2 j) Φ ω,
    exactPPRIndex_comp α (P.rnDeriv Q) (fun j p ↦ p.1 j) (fun j p ↦ p.2.1 j)
      (fun j p ↦ p.2.2 j) Φ ω]
  exact stepLimitedPPRIndex_le_exactPPRIndex_of_strict_min hn hk

/-- **Theorem 3.1 Part 2 — Logarithmic index bound** (`main.tex:1087`):
`E[log₂(K_n^α + 1)] ≤ E[log₂(K + 1)] ≤ pprLogBound α P Q`. -/
theorem stepLimitedPPR_expected_log_le {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : InformationTheory.klDiv P Q ≠ ∞) {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 0 < n)
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    let K_n := stepLimitedPPRIndex n α (P.rnDeriv Q) M E V
    Integrable (fun ω ↦ Real.logb 2 ((K_n ω : ℝ) + 1)) μ ∧
      ∫ ω, Real.logb 2 ((K_n ω : ℝ) + 1) ∂μ ≤ pprLogBound α P Q := by
  intro K_n
  obtain ⟨hPQ, _⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  obtain ⟨hint_ex, hle_ex⟩ := exactPPR_expected_log_le hkl hα hproc
  have hae_le := stepLimitedPPRIndex_le_exactPPRIndex_ae hPQ hα hn hproc
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  let K_n0 : PPRSpace 𝓜 → ℕ := stepLimitedPPRIndex n α (P.rnDeriv Q)
    (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k)
  have hKn_aem : AEMeasurable K_n μ := by
    have hK0 : Measurable K_n0 :=
      measurable_stepLimitedPPRIndex n (Measure.measurable_rnDeriv P Q)
        (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
        (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
        (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    have hcomp : K_n = K_n0 ∘ Φ := by
      funext ω
      exact stepLimitedPPRIndex_comp n α (P.rnDeriv Q)
        (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) Φ ω
    exact hcomp ▸ hK0.comp_aemeasurable hproc.2.aemeasurable
  have hlog_le : ∀ᵐ ω ∂μ,
      Real.logb 2 ((K_n ω : ℝ) + 1) ≤
        Real.logb 2 ((exactPPRIndex α (P.rnDeriv Q) M E V ω : ℝ) + 1) := by
    filter_upwards [hae_le] with ω hω
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by gcongr)
  have hlog_int : Integrable (fun ω ↦ Real.logb 2 ((K_n ω : ℝ) + 1)) μ := by
    refine Integrable.mono' hint_ex ?_ ?_
    · exact ((measurable_from_top (f := fun k : ℕ ↦ Real.logb 2 ((k : ℝ) + 1))).comp_aemeasurable
        hKn_aem).aestronglyMeasurable
    · filter_upwards [hlog_le] with ω hω
      rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two
        (by linarith [Nat.cast_nonneg (α := ℝ) (K_n ω)]))]
      exact hω
  exact ⟨hlog_int, (integral_mono_ae hlog_int hint_ex hlog_le).trans hle_ex⟩

/-- **Theorem 3.1 Part 2 — Per-input zeta codelength bound** (`main.tex:1055-1056`): for a fixed
input distribution `P` with `ℓ = pprLogBound α P Q`, encoding `K_n^α` with `zetaCode (1 + 1 / ℓ)`
gives `E[|zetaCode (1 + 1 / ℓ) K_n^α|] ≤ ℓ + log₂(ℓ + 1) + 2`. -/
theorem stepLimitedPPR_expected_codelength_per_x {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓜] {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : InformationTheory.klDiv P Q ≠ ∞) {α : ℝ} (hα : 1 < α)
    {n : ℕ} (hn : 0 < n) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    let ℓ := pprLogBound α P Q
    let K_n := stepLimitedPPRIndex n α (P.rnDeriv Q) M E V
    Integrable (fun ω ↦ ((zetaCode (1 + 1 / ℓ) (K_n ω)).length : ℝ)) μ ∧
      ∫ ω, ((zetaCode (1 + 1 / ℓ) (K_n ω)).length : ℝ) ∂μ ≤ ℓ + Real.logb 2 (ℓ + 1) + 2 := by
  intro ℓ K_n
  have : IsProbabilityMeasure μ := hproc.1
  have hℓ : 0 < ℓ := pprLogBound_pos hα P Q
  obtain ⟨hint, hle⟩ := stepLimitedPPR_expected_log_le hkl hα hn hproc
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  let K_n0 : PPRSpace 𝓜 → ℕ := stepLimitedPPRIndex n α (P.rnDeriv Q)
    (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k)
  have hKn_aem : AEMeasurable K_n μ := by
    have hK0 : Measurable K_n0 :=
      measurable_stepLimitedPPRIndex n (Measure.measurable_rnDeriv P Q)
        (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
        (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
        (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    have hcomp : K_n = K_n0 ∘ Φ := by
      funext ω
      exact stepLimitedPPRIndex_comp n α (P.rnDeriv Q)
        (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) Φ ω
    exact hcomp ▸ hK0.comp_aemeasurable hproc.2.aemeasurable
  exact expected_length_zetaCode_le hKn_aem hℓ hint hle

/-- **Sharp Repair A for Theorem 3.1 Part 2 (uniform `x`-independent zeta code)**: if
`∀ x, pprLogBound α (P x) Q ≤ L` (`0 < L`), then the SINGLE `x`-independent zeta code
`zetaCode (1 + 1 / L)` simultaneously preserves `2 α ε`-LDP (via `stepLimitedPPR_enc_isLocalDP`),
`x`-independent decoding (`zetaDecode (1 + 1 / L)`), and the uniform expected codelength bound
`E[|zetaCode (1 + 1 / L) (K_n^α(x))|] ≤ L + log₂(L + 1) + 2` for every `x : X`. -/
theorem stepLimitedPPR_expected_codelength_uniform {Ω X 𝓜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓜] {μ : Measure Ω} {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)]
    {Q : Measure 𝓜} [IsProbabilityMeasure Q] (hkl : ∀ x, InformationTheory.klDiv (P x) Q ≠ ∞)
    {α L : ℝ} (hα : 1 < α) (hL : 0 < L) (hbound : ∀ x, pprLogBound α (P x) Q ≤ L)
    {n : ℕ} (hn : 0 < n) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V)
    (x : X) :
    let K_n := stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V
    Integrable (fun ω ↦ ((zetaCode (1 + 1 / L) (K_n ω)).length : ℝ)) μ ∧
      ∫ ω, ((zetaCode (1 + 1 / L) (K_n ω)).length : ℝ) ∂μ ≤ L + Real.logb 2 (L + 1) + 2 := by
  intro K_n
  have : IsProbabilityMeasure μ := hproc.1
  obtain ⟨hint, hle⟩ := stepLimitedPPR_expected_log_le (hkl x) hα hn hproc
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  let K_n0 : PPRSpace 𝓜 → ℕ := stepLimitedPPRIndex n α ((P x).rnDeriv Q)
    (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k)
  have hKn_aem : AEMeasurable K_n μ := by
    have hK0 : Measurable K_n0 :=
      measurable_stepLimitedPPRIndex n (Measure.measurable_rnDeriv (P x) Q)
        (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
        (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
        (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    have hcomp : K_n = K_n0 ∘ Φ := by
      funext ω
      exact stepLimitedPPRIndex_comp n α ((P x).rnDeriv Q)
        (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) Φ ω
    exact hcomp ▸ hK0.comp_aemeasurable hproc.2.aemeasurable
  exact expected_length_zetaCode_le hKn_aem hL hint (hle.trans (hbound x))

/-- **Sharp Repair B for Theorem 3.1 Part 2 (marginal `x`-independent zeta code over `X ~ P_X`)**:
given an input law `P_X` with finite mean `ℓ̄ = ∫ x, pprLogBound α (P x) Q ∂P_X`, the SINGLE
`x`-independent code `zetaCode (1 + 1 / ℓ̄)` simultaneously preserves `2 α ε`-LDP, `x`-independent
decoding, and the marginal expected codelength bound
`E_X[E_{Z,V}[|zetaCode (1 + 1 / ℓ̄) (K_n^α(X))|]] ≤ ℓ̄ + log₂(ℓ̄ + 1) + 2`. -/
theorem stepLimitedPPR_expected_codelength_marginal {Ω X 𝓜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace 𝓜] {μ : Measure Ω} {P_X : Measure X}
    [IsProbabilityMeasure P_X] {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)]
    {Q : Measure 𝓜} [IsProbabilityMeasure Q] (hkl : ∀ x, InformationTheory.klDiv (P x) Q ≠ ∞)
    {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 0 < n) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ}
    (hproc : IsPPRProcess μ Q M E V)
    (hint_ℓ : Integrable (fun x ↦ pprLogBound α (P x) Q) P_X)
    (hmeas_len : AEStronglyMeasurable
      (fun x ↦ ∫ ω, ((zetaCode (1 + 1 / ∫ y, pprLogBound α (P y) Q ∂P_X)
        (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)).length : ℝ) ∂μ) P_X) :
    let ℓ_bar := ∫ x, pprLogBound α (P x) Q ∂P_X
    let s := 1 + 1 / ℓ_bar
    Integrable (fun x ↦ ∫ ω, ((zetaCode s
        (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)).length : ℝ) ∂μ) P_X ∧
      ∫ x, (∫ ω, ((zetaCode s
        (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)).length : ℝ) ∂μ) ∂P_X ≤
        ℓ_bar + Real.logb 2 (ℓ_bar + 1) + 2 := by
  intro ℓ_bar s
  have : IsProbabilityMeasure μ := hproc.1
  have hℓ_pos : 0 < ℓ_bar := by
    have hc : 0 < pprLogConst α := pprLogConst_pos hα
    have hle : pprLogConst α ≤ ℓ_bar := by
      have h1 : ∫ _ : X, pprLogConst α ∂P_X ≤ ∫ x, pprLogBound α (P x) Q ∂P_X :=
        integral_mono (integrable_const _) hint_ℓ fun x ↦ pprLogConst_le_pprLogBound α (P x) Q
      simpa only [integral_const, probReal_univ, one_smul] using h1
    linarith
  have hs : 1 < s := by
    have : 0 < 1 / ℓ_bar := div_pos one_pos hℓ_pos
    linarith
  have hZ : zetaSum s ≤ ℓ_bar + 1 := by
    have h1 := zetaSum_le hs
    have hsub : s - 1 = 1 / ℓ_bar := by simp [s]
    rw [hsub, one_div_one_div] at h1
    linarith
  have hlogZ : Real.logb 2 (zetaSum s) ≤ Real.logb 2 (ℓ_bar + 1) :=
    Real.logb_le_logb_of_le one_lt_two (zetaSum_pos hs) hZ
  have hpt (x : X) :
      ∫ ω, ((zetaCode s (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)).length : ℝ) ∂μ ≤
        s * pprLogBound α (P x) Q + (Real.logb 2 (ℓ_bar + 1) + 1) := by
    let K_n := stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V
    obtain ⟨hint_log, hle_log⟩ := stepLimitedPPR_expected_log_le (hkl x) hα hn hproc
    let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
    let K_n0 : PPRSpace 𝓜 → ℕ := stepLimitedPPRIndex n α ((P x).rnDeriv Q)
      (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k)
    have hKn_aem : AEMeasurable K_n μ := by
      have hK0 : Measurable K_n0 :=
        measurable_stepLimitedPPRIndex n (Measure.measurable_rnDeriv (P x) Q)
          (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
          (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
          (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
      have hcomp : K_n = K_n0 ∘ Φ := by
        funext ω
        exact stepLimitedPPRIndex_comp n α ((P x).rnDeriv Q)
          (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) Φ ω
      exact hcomp ▸ hK0.comp_aemeasurable hproc.2.aemeasurable
    have hrhs_int : Integrable
        (fun ω ↦ s * Real.logb 2 ((K_n ω : ℝ) + 1) + (Real.logb 2 (zetaSum s) + 1)) μ :=
      (hint_log.const_mul s).add (integrable_const _)
    have hlen_int : Integrable (fun ω ↦ ((zetaCode s (K_n ω)).length : ℝ)) μ := by
      refine Integrable.mono' hrhs_int
        ((measurable_from_top (f := fun k : ℕ ↦ ((zetaCode s k).length : ℝ))).comp_aemeasurable
          hKn_aem).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have := length_zetaCode_le hs (K_n ω)
      linarith
    calc
      ∫ ω, ((zetaCode s (K_n ω)).length : ℝ) ∂μ
        ≤ ∫ ω, (s * Real.logb 2 ((K_n ω : ℝ) + 1) + (Real.logb 2 (zetaSum s) + 1)) ∂μ :=
          integral_mono hlen_int hrhs_int fun ω ↦ by
            have := length_zetaCode_le hs (K_n ω); linarith
      _ = s * (∫ ω, Real.logb 2 ((K_n ω : ℝ) + 1) ∂μ) + (Real.logb 2 (zetaSum s) + 1) := by
          rw [integral_add (hint_log.const_mul s) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ s * pprLogBound α (P x) Q + (Real.logb 2 (ℓ_bar + 1) + 1) := by
          have hs0 : 0 ≤ s := by linarith
          nlinarith
  have hupper_int :
      Integrable (fun x ↦ s * pprLogBound α (P x) Q + (Real.logb 2 (ℓ_bar + 1) + 1)) P_X :=
    (hint_ℓ.const_mul s).add (integrable_const _)
  have hint_main : Integrable (fun x ↦ ∫ ω, ((zetaCode s
      (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)).length : ℝ) ∂μ) P_X := by
    refine Integrable.mono' hupper_int hmeas_len (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
    exact hpt x
  refine ⟨hint_main, ?_⟩
  calc
    ∫ x, (∫ ω, ((zetaCode s
        (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)).length : ℝ) ∂μ) ∂P_X
      ≤ ∫ x, (s * pprLogBound α (P x) Q + (Real.logb 2 (ℓ_bar + 1) + 1)) ∂P_X :=
        integral_mono hint_main hupper_int hpt
    _ = s * ℓ_bar + (Real.logb 2 (ℓ_bar + 1) + 1) := by
        rw [integral_add (hint_ℓ.const_mul s) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ = ℓ_bar + Real.logb 2 (ℓ_bar + 1) + 2 := by
        have hmul : s * ℓ_bar = ℓ_bar + 1 := by
          simp only [s]; field_simp [hℓ_pos.ne']
        linarith

/-! ### Section 2: Step-Limited PPR Approximation Quality (Theorem 3.1 Part 3) -/

/-- **Theorem 3.1 Part 3 (coupling step)** (`main.tex:1097-1098`): the `[0, 1]`-normalized total
variation distance between the step-limited PPR output `M_{K_n^α}` and the exact target `P` is at
most `P(K ≥ n)` (0-based `n ≤ K`, i.e., 1-based `K_1based > n`). -/
theorem stepLimitedPPR_halfTvDist_le_prob_ge {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) {α : ℝ} (hα : 1 < α) {n : ℕ} {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ}
    (hproc : IsPPRProcess μ Q M E V) :
    let K := exactPPRIndex α (P.rnDeriv Q) M E V
    let K_n := stepLimitedPPRIndex n α (P.rnDeriv Q) M E V
    halfTvDist (μ.map (fun ω ↦ M (K_n ω) ω)) P ≤ μ.real {ω | n ≤ K ω} := by
  intro K K_n
  have : IsProbabilityMeasure μ := hproc.1
  have hr : Measurable (P.rnDeriv Q) := Measure.measurable_rnDeriv P Q
  have hr1 : ∫⁻ m, P.rnDeriv Q m ∂Q = 1 := by
    rw [Measure.lintegral_rnDeriv hPQ, measure_univ]
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  let K₀ : PPRSpace 𝓜 → ℕ := exactPPRIndex α (P.rnDeriv Q)
    (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k)
  let K_n0 : PPRSpace 𝓜 → ℕ := stepLimitedPPRIndex n α (P.rnDeriv Q)
    (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k)
  let out : PPRSpace 𝓜 → 𝓜 := fun p ↦ p.1 (K₀ p)
  let out_n : PPRSpace 𝓜 → 𝓜 := fun p ↦ p.1 (K_n0 p)
  have hK₀_meas : Measurable K₀ :=
    measurable_exactPPRIndex hr
      (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hKn0_meas : Measurable K_n0 :=
    measurable_stepLimitedPPRIndex n hr
      (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hout_meas : Measurable out := by
    intro S hS
    have hpre : out ⁻¹' S = ⋃ k : ℕ, (K₀ ⁻¹' {k}) ∩ {p : PPRSpace 𝓜 | p.1 k ∈ S} := by
      ext p; simp only [out, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hK₀_meas (measurableSet_singleton k)).inter
        (((measurable_pi_apply k).comp measurable_fst) hS)
  have hout_n_meas : Measurable out_n := by
    intro S hS
    have hpre : out_n ⁻¹' S = ⋃ k : ℕ, (K_n0 ⁻¹' {k}) ∩ {p : PPRSpace 𝓜 | p.1 k ∈ S} := by
      ext p; simp only [out_n, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hKn0_meas (measurableSet_singleton k)).inter
        (((measurable_pi_apply k).comp measurable_fst) hS)
  have hKn_eq_pt (ω : Ω) : K_n ω = K_n0 (Φ ω) :=
    stepLimitedPPRIndex_comp n α (P.rnDeriv Q)
      (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) Φ ω
  have hK_eq_pt (ω : Ω) : K ω = K₀ (Φ ω) :=
    exactPPRIndex_comp α (P.rnDeriv Q)
      (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) Φ ω
  have hmap_n : μ.map (fun ω ↦ M (K_n ω) ω) = (pprMeasure Q).map out_n := by
    have hcomp : (fun ω ↦ M (K_n ω) ω) = out_n ∘ Φ := by
      funext ω
      simp only [out_n, Function.comp_apply, hKn_eq_pt ω, Φ]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hout_n_meas.aemeasurable hproc.2.aemeasurable,
      hproc.2.map_eq]
  have hmap_ex : (pprMeasure Q).map out = P :=
    exactPPR_hasLaw hPQ hα (isPPRProcess_canonical Q)
  have hprob_eq : μ.real {ω | n ≤ K ω} = (pprMeasure Q).real {p : PPRSpace 𝓜 | n ≤ K₀ p} := by
    have hS_meas : MeasurableSet {p : PPRSpace 𝓜 | n ≤ K₀ p} :=
      measurableSet_le measurable_const hK₀_meas
    have hpre_eq : {ω | n ≤ K ω} = Φ ⁻¹' {p : PPRSpace 𝓜 | n ≤ K₀ p} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hK_eq_pt ω]
    have hmk : AEMeasurable Φ μ := hproc.2.aemeasurable
    have hset_ae : Φ ⁻¹' {p : PPRSpace 𝓜 | n ≤ K₀ p} =ᵐ[μ]
        (hmk.mk Φ) ⁻¹' {p : PPRSpace 𝓜 | n ≤ K₀ p} := by
      filter_upwards [hmk.ae_eq_mk] with ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hω]
    have hmap_mk : μ.map (hmk.mk Φ) = pprMeasure Q :=
      (Measure.map_congr hmk.ae_eq_mk.symm).trans hproc.2.map_eq
    rw [hpre_eq, measureReal_def, measureReal_def, measure_congr hset_ae,
      ← Measure.map_apply hmk.measurable_mk hS_meas, hmap_mk]
  rw [hmap_n, ← hmap_ex, hprob_eq]
  let G : Set (PPRSpace 𝓜) := ⋃ k : ℕ, exactPPRStrictMinAt α (P.rnDeriv Q) k
  let E_good : Set (PPRSpace 𝓜) := {p : PPRSpace 𝓜 | K₀ p < n} ∩ G
  have hG_meas : MeasurableSet G := MeasurableSet.iUnion (measurableSet_exactPPRStrictMinAt α hr)
  have hE_meas : MeasurableSet E_good :=
    (measurableSet_lt hK₀_meas measurable_const).inter hG_meas
  have hEq : ∀ p ∈ E_good, out_n p = out p := by
    rintro p ⟨hp_lt, hpG⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hpG
    have hK0 : K₀ p = k := exactPPRIndex_eq_of_strict_min hk
    have hkn : k < n := hK0 ▸ hp_lt
    have hKn : K_n0 p = k := stepLimitedPPRIndex_eq_of_strict_min hkn (fun j _ hne ↦ hk j hne)
    simp only [out_n, out, hK0, hKn]
  have hbound := halfTvDist_map_le_of_eq_on (P := pprMeasure Q) hout_n_meas hout_meas hE_meas hEq
  refine hbound.trans_eq ?_
  have hcompl_ae : E_goodᶜ =ᵐ[pprMeasure Q] {p : PPRSpace 𝓜 | n ≤ K₀ p} := by
    filter_upwards [ae_exists_strict_min_exactPPR Q hα hr hr1] with p hp
    have hpG : p ∈ G := Set.mem_iUnion.mpr hp
    simp [E_good, hpG, not_lt]
  rw [measureReal_def, measureReal_def, measure_congr hcompl_ae]

/-- **Theorem 3.1 Part 3 (Markov tail bound)** (`main.tex:1106`): for `n > 0`, `α > 1`, and finite
KL divergence, `P(K ≥ n) ≤ pprLogBound α P Q / log₂(n + 1)`. -/
theorem stepLimitedPPR_prob_ge_le {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : InformationTheory.klDiv P Q ≠ ∞) {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 0 < n)
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    let K := exactPPRIndex α (P.rnDeriv Q) M E V
    μ.real {ω | n ≤ K ω} ≤ pprLogBound α P Q / Real.logb 2 ((n : ℝ) + 1) := by
  intro K
  have : IsProbabilityMeasure μ := hproc.1
  obtain ⟨hint, hle⟩ := exactPPR_expected_log_le hkl hα hproc
  have hlogn_pos : 0 < Real.logb 2 ((n : ℝ) + 1) :=
    Real.logb_pos one_lt_two (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith)
  rw [le_div_iff₀' hlogn_pos]
  have hsub : {ω | n ≤ K ω} ⊆ {ω | Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 ((K ω : ℝ) + 1)} :=
    fun ω hω ↦ Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by have : (n : ℝ) ≤ (K ω : ℝ) := Nat.cast_le.mpr hω; linarith)
  calc
    Real.logb 2 ((n : ℝ) + 1) * μ.real {ω | n ≤ K ω}
      ≤ Real.logb 2 ((n : ℝ) + 1) *
          μ.real {ω | Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 ((K ω : ℝ) + 1)} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) hlogn_pos.le
    _ ≤ ∫ ω, Real.logb 2 ((K ω : ℝ) + 1) ∂μ :=
        mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω ↦ Real.logb_nonneg one_lt_two
            (by linarith [Nat.cast_nonneg (α := ℝ) (K ω)]))
          hint _
    _ ≤ pprLogBound α P Q := hle

/-- **Theorem 3.1 Part 3 (TV bound in terms of `n`)** (`main.tex:1110`):
`D_TV[Q_n ‖ P] ≤ pprLogBound α P Q / log₂(n + 1)`. -/
theorem stepLimitedPPR_halfTvDist_le_div_log {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : InformationTheory.klDiv P Q ≠ ∞) {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 0 < n)
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    let K_n := stepLimitedPPRIndex n α (P.rnDeriv Q) M E V
    halfTvDist (μ.map (fun ω ↦ M (K_n ω) ω)) P ≤
      pprLogBound α P Q / Real.logb 2 ((n : ℝ) + 1) := by
  obtain ⟨hPQ, _⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  exact (stepLimitedPPR_halfTvDist_le_prob_ge hPQ hα hproc).trans
    (stepLimitedPPR_prob_ge_le hkl hα hn hproc)

/-- **Theorem 3.1 Part 3 (budget threshold `n ≥ 2^(ℓ_α / β)`)** (`main.tex:1058-1062, 1112`):
whenever `β > 0` and `n ≥ 2^(pprLogBound α P Q / β)`, `D_TV[Q_n ‖ P] ≤ β`. -/
theorem stepLimitedPPR_halfTvDist_le_beta {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : InformationTheory.klDiv P Q ≠ ∞) {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) {n : ℕ}
    (hn_budget : (2 : ℝ) ^ (pprLogBound α P Q / β) ≤ (n : ℝ))
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    let K_n := stepLimitedPPRIndex n α (P.rnDeriv Q) M E V
    halfTvDist (μ.map (fun ω ↦ M (K_n ω) ω)) P ≤ β := by
  have hℓ : 0 < pprLogBound α P Q := pprLogBound_pos hα P Q
  have hpow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (pprLogBound α P Q / β) :=
    Real.one_lt_rpow one_lt_two (div_pos hℓ hβ)
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (lt_trans zero_lt_one hpow_gt1) hn_budget
  have hn : 0 < n := Nat.cast_pos.mp hn_pos_real
  have hlog_ge : pprLogBound α P Q / β ≤ Real.logb 2 ((n : ℝ) + 1) := by
    calc
      pprLogBound α P Q / β
        = Real.logb 2 ((2 : ℝ) ^ (pprLogBound α P Q / β)) :=
          (Real.logb_rpow zero_lt_two one_lt_two.ne').symm
      _ ≤ Real.logb 2 ((n : ℝ) + 1) :=
          Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _)
            (by linarith)
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) + 1) :=
    lt_of_lt_of_le (div_pos hℓ hβ) hlog_ge
  refine (stepLimitedPPR_halfTvDist_le_div_log hkl hα hn hproc).trans ?_
  rw [div_le_iff₀ hlog_pos]
  have h1 := (div_le_iff₀ hβ).mp hlog_ge
  linarith

/-! ### Section 3: Bundled Theorem 3.1 (`thm:approximate_ppr_properties`) and End-to-End DP-DiPP -/

/-- **Theorem 3.1 (`thm:approximate_ppr_properties`, `main.tex:1045-1063`)**:
bundled statement of the privacy, codelength (logarithmic bound, per-`x` zeta code, and uniform
`x`-independent zeta code repair), and total-variation approximation guarantees for step-limited
PPR with budget `n > 0` and parameter `α > 1`. -/
theorem theorem_approximate_ppr_properties {Ω X 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)]
    {Q : Measure 𝓜} [IsProbabilityMeasure Q] {ε α : ℝ} (hldp : IsLocalDP P ε)
    (hkl : ∀ x, InformationTheory.klDiv (P x) Q ≠ ∞) (hα : 1 < α) {n : ℕ} (hn : 0 < n)
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    let K_n : X → Ω → ℕ := fun x ↦ stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V
    let ℓ : X → ℝ := fun x ↦ pprLogBound α (P x) Q
    let _ : MeasurableSpace (List Bool) := ⊤
    -- Part 1: `2 α ε`-LDP for `(K_n, Z)`, any `x`-independent encoder `code ∘ K_n`, and `M_{K_n}`
    (IsLocalDP (fun x ↦ μ.map (fun ω ↦ (K_n x ω, (fun k ↦ M k ω, fun k ↦ E k ω)))) (2 * α * ε) ∧
      (∀ code : ℕ → List Bool,
        IsLocalDP (fun x ↦ μ.map (fun ω ↦ code (K_n x ω))) (2 * α * ε)) ∧
      IsLocalDP (fun x ↦ μ.map (fun ω ↦ M (K_n x ω) ω)) (2 * α * ε)) ∧
    -- Part 2: logarithmic bound, per-`x` zeta codelength, and uniform fixed-`λ` repair
    ((∀ x, Integrable (fun ω ↦ Real.logb 2 ((K_n x ω : ℝ) + 1)) μ ∧
        ∫ ω, Real.logb 2 ((K_n x ω : ℝ) + 1) ∂μ ≤ ℓ x) ∧
      (∀ x, Integrable (fun ω ↦ ((zetaCode (1 + 1 / ℓ x) (K_n x ω)).length : ℝ)) μ ∧
        ∫ ω, ((zetaCode (1 + 1 / ℓ x) (K_n x ω)).length : ℝ) ∂μ ≤
          ℓ x + Real.logb 2 (ℓ x + 1) + 2) ∧
      (∀ L : ℝ, 0 < L → (∀ x, ℓ x ≤ L) →
        ∀ x, Integrable (fun ω ↦ ((zetaCode (1 + 1 / L) (K_n x ω)).length : ℝ)) μ ∧
          ∫ ω, ((zetaCode (1 + 1 / L) (K_n x ω)).length : ℝ) ∂μ ≤
            L + Real.logb 2 (L + 1) + 2)) ∧
    -- Part 3: total variation approximation quality
    ((∀ x, halfTvDist (μ.map (fun ω ↦ M (K_n x ω) ω)) (P x) ≤
        ℓ x / Real.logb 2 ((n : ℝ) + 1)) ∧
      (∀ x, ∀ β : ℝ, 0 < β → (2 : ℝ) ^ (ℓ x / β) ≤ (n : ℝ) →
        halfTvDist (μ.map (fun ω ↦ M (K_n x ω) ω)) (P x) ≤ β)) := by
  have hPQ : ∀ x, P x ≪ Q := fun x ↦ (InformationTheory.klDiv_ne_top_iff.mp (hkl x)).1
  have hα0 : 0 < α := by linarith
  refine ⟨⟨stepLimitedPPR_joint_isLocalDP hldp hPQ hα0 hn hproc,
      fun code ↦ stepLimitedPPR_enc_isLocalDP hldp hPQ hα0 hn hproc code,
      stepLimitedPPR_dec_isLocalDP hldp hPQ hα0 hn hproc⟩,
    ⟨fun x ↦ stepLimitedPPR_expected_log_le (hkl x) hα hn hproc,
      fun x ↦ stepLimitedPPR_expected_codelength_per_x (hkl x) hα hn hproc,
      fun L hL hbound x ↦ stepLimitedPPR_expected_codelength_uniform hkl hα hL hbound hn hproc x⟩,
    ⟨fun x ↦ stepLimitedPPR_halfTvDist_le_div_log (hkl x) hα hn hproc,
      fun x β hβ hbud ↦ stepLimitedPPR_halfTvDist_le_beta (hkl x) hα hβ hbud hproc⟩⟩

private lemma laplaceMeasure_absolutelyContinuous {b : ℝ} (hb : 0 < b) (μ₁ μ₂ : ℝ) :
    TauCeti.Probability.laplaceMeasure μ₁ b ≪ TauCeti.Probability.laplaceMeasure μ₂ b := by
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
    TauCeti.Probability.laplaceMeasure_eq_withDensity]
  refine (withDensity_absolutelyContinuous volume _).trans ?_
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  rw [withDensity_apply _ hS] at h0
  have hae : ∀ᵐ y ∂volume, y ∈ S → TauCeti.Probability.laplacePDF μ₂ b y = 0 :=
    (setLIntegral_eq_zero_iff' hS
      (TauCeti.Probability.measurable_laplacePDF μ₂ b).aemeasurable).mp h0
  have hpos : ∀ y : ℝ, TauCeti.Probability.laplacePDF μ₂ b y ≠ 0 := fun y ↦ by
    rw [TauCeti.Probability.laplacePDF_eq_ofReal]
    exact (ENNReal.ofReal_pos.mpr (TauCeti.Probability.laplacePDFReal_pos hb μ₂ y)).ne'
  have hnotin : ∀ᵐ y ∂volume, y ∉ S := hae.mono fun y hy hyS ↦ hpos y (hy hyS)
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnotin

private lemma pi_absolutelyContinuous {C : ℕ} {μ ν : Fin C → Measure ℝ}
    [∀ c, IsProbabilityMeasure (μ c)] [∀ c, IsProbabilityMeasure (ν c)]
    (h : ∀ c : Fin C, μ c ≪ ν c) :
    Measure.pi μ ≪ Measure.pi ν := by
  induction C with
  | zero =>
    have heq : Measure.pi μ = Measure.pi ν := Measure.pi_eq fun s _ ↦ by simp
    rw [heq]
  | succ k ih =>
    have htail : Measure.pi (fun c : Fin k ↦ μ (Fin.succAbove 0 c)) ≪
        Measure.pi (fun c : Fin k ↦ ν (Fin.succAbove 0 c)) :=
      ih (fun c ↦ h (Fin.succAbove 0 c))
    have hprod : (μ 0).prod (Measure.pi (fun c : Fin k ↦ μ (Fin.succAbove 0 c))) ≪
        (ν 0).prod (Measure.pi (fun c : Fin k ↦ ν (Fin.succAbove 0 c))) :=
      (h 0).prod htail
    have hmap := hprod.map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm.measurable
    have hmp_μ := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm.map_eq
    have hmp_ν := (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).symm.map_eq
    rwa [hmp_μ, hmp_ν] at hmap

/-- **End-to-end per-pixel DP-DiPP single-step privacy certificate** (Section 4.2,
`main.tex:1183-1188`): compressing the `C`-channel moment-matched Laplace denoising mechanism at
`(s, t)` with step-limited PPR (`α > 0`, `n > 0`) and any `x`-independent code against any
same-scale Laplace proposal `Q = ∏_c L(μ_p c, b)` satisfies
`2 α C √(2 (SNR(s) - SNR(t))) Δ_ch`-LDP. -/
theorem dpDiPP_pixel_step_isLocalDP {Ω X : Type*} [MeasurableSpace Ω] (C : ℕ)
    {γ_s σ_s γ_t σ_t Δ_ch α : ℝ} (hγs : 0 < γ_s) (hσs : 0 < σ_s) (hσt : 0 < σ_t)
    (hsnr : snr γ_t σ_t < snr γ_s σ_s) (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x_t μ_p : Fin C → ℝ) (pixel : X → Fin C → ℝ)
    (hΔ : ∀ c : Fin C, ∀ x x' : X, |pixel x c - pixel x' c| ≤ Δ_ch)
    {μ : Measure Ω} {M : ℕ → Ω → (Fin C → ℝ)} {E V : ℕ → Ω → ℝ}
    (code : ℕ → List Bool) :
    let b := momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t)
    let P : X → Measure (Fin C → ℝ) := fun x ↦ Measure.pi fun c : Fin C ↦
      TauCeti.Probability.laplaceMeasure (posteriorMean γ_s σ_s γ_t σ_t (x_t c) (pixel x c)) b
    let Q : Measure (Fin C → ℝ) := Measure.pi fun c : Fin C ↦
      TauCeti.Probability.laplaceMeasure (μ_p c) b
    IsPPRProcess μ Q M E V →
      let _ : MeasurableSpace (List Bool) := ⊤
      IsLocalDP
        (fun x ↦ μ.map (fun ω ↦ code (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)))
        (2 * α * ((C : ℝ) * Real.sqrt (2 * (snr γ_s σ_s - snr γ_t σ_t)) * Δ_ch)) := by
  intro b P Q hproc
  have hb : 0 < b := div_pos (posteriorStd_pos hγs hσs hσt hsnr) (Real.sqrt_pos.mpr zero_lt_two)
  have hprob_c : ∀ (x : X) (c : Fin C), IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure (posteriorMean γ_s σ_s γ_t σ_t (x_t c) (pixel x c)) b) :=
    fun x c ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb _
  have hprob_q : ∀ c : Fin C, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ_p c) b) :=
    fun c ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb _
  have hprob_Q : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
  have hprob_P : ∀ x : X, IsProbabilityMeasure (P x) :=
    fun x ↦ Measure.pi.instIsProbabilityMeasure _
  have hPQ : ∀ x : X, P x ≪ Q :=
    fun x ↦ pi_absolutelyContinuous fun c ↦ laplaceMeasure_absolutelyContinuous hb _ _
  have hldp := diffusion_pixel_laplace_isLocalDP C hγs hσs hσt hsnr x_t pixel hΔ
  exact stepLimitedPPR_enc_isLocalDP hldp hPQ hα hn hproc code

/-- **RGB (`C = 3`) DP-DiPP per-step privacy certificate** (Section 5.1, `main.tex:1235-1238`):
for a 3-channel RGB pixel, each denoising step compressed with step-limited PPR satisfies
`6 α √(2 (SNR(s) - SNR(t))) Δ_ch`-LDP. -/
theorem dpDiPP_rgb_step_isLocalDP {Ω X : Type*} [MeasurableSpace Ω]
    {γ_s σ_s γ_t σ_t Δ_ch α : ℝ} (hγs : 0 < γ_s) (hσs : 0 < σ_s) (hσt : 0 < σ_t)
    (hsnr : snr γ_t σ_t < snr γ_s σ_s) (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x_t μ_p : Fin 3 → ℝ) (pixel : X → Fin 3 → ℝ)
    (hΔ : ∀ c : Fin 3, ∀ x x' : X, |pixel x c - pixel x' c| ≤ Δ_ch)
    {μ : Measure Ω} {M : ℕ → Ω → (Fin 3 → ℝ)} {E V : ℕ → Ω → ℝ}
    (code : ℕ → List Bool) :
    let b := momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t)
    let P : X → Measure (Fin 3 → ℝ) := fun x ↦ Measure.pi fun c : Fin 3 ↦
      TauCeti.Probability.laplaceMeasure (posteriorMean γ_s σ_s γ_t σ_t (x_t c) (pixel x c)) b
    let Q : Measure (Fin 3 → ℝ) := Measure.pi fun c : Fin 3 ↦
      TauCeti.Probability.laplaceMeasure (μ_p c) b
    IsPPRProcess μ Q M E V →
      let _ : MeasurableSpace (List Bool) := ⊤
      IsLocalDP
        (fun x ↦ μ.map (fun ω ↦ code (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)))
        (6 * α * Real.sqrt (2 * (snr γ_s σ_s - snr γ_t σ_t)) * Δ_ch) := by
  intro b P Q hproc
  have h := dpDiPP_pixel_step_isLocalDP 3 hγs hσs hσt hsnr hα hn x_t μ_p pixel hΔ code hproc
  simpa only [Nat.cast_ofNat, rgb_ppr_step_privacy_eq] using h

end Papers.arxiv_2607_03392
