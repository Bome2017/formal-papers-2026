module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.BridgeTheorem
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Cdf

/-!
# Sharp Two-Sided Kolmogorov Bound and Irreducibility Counterexample

This module formalizes §§1.3 and 4.4 of `arXiv:2609.16566` under standard Lean axioms, publicly
re-exporting `BridgeTheorem`:
1. **Discrete-lattice and Laplace-transform lower bounds**: proves
   `p * q / (4 * (1 - p)) ≤ d_K(W, Exp(1))` from integrality of `T ≥ 1` and
   `|α| / 8 - c₂ * p ≤ d_K(W, Exp(1))` from Theorem 4.4 at `θ = 1`.
2. **Sharp two-sided Kolmogorov bound (`Theorem 1.4` / `Theorem 4.15`)**: combines the Bridge
   Theorem with both lower bounds to establish
   `c_A * (p + |α|) ≤ d_K(T / E[T], Exp(1)) ≤ C_A * (p + |α|)` for `p + |α| ≤ δ_A`.
3. **Irreducibility counterexample (`Proposition 4.16`)**: constructs the explicit family
   `counterexBaseLaw ε` at `q = 1 / 2` satisfying `|α_ε| / p_ε → 0` as `ε → 0⁺` while
   `d_K(W_ε, Exp(1)) = Θ(p_ε)`.

## Main declarations

* `Papers.arxiv_2609_16566.div_le_kolmogorovSmirnovDist_normalizedCompletionLaw`,
  `abs_integral_exp_neg_normalizedCompletionLaw_sub_le_kolmogorovSmirnovDist`,
  `exists_laplace_kolmogorovSmirnovDist_lower_bound` — discrete and Laplace lower bounds.
* `Papers.arxiv_2609_16566.exists_two_sided_kolmogorovSmirnovDist_normalizedCompletionLaw`,
  `exists_two_sided_kolmogorovSmirnovDist_catastropheDecomp` — Theorem 1.4 / Theorem 4.15.
* `Papers.arxiv_2609_16566.counterexBaseLaw`,
  `memorylessCompletionLaw_counterexBaseLaw_real_singleton_one`,
  `tendsto_abs_memAlpha_div_memSuccessProb_counterexBaseLaw_zero`,
  `exists_two_sided_kolmogorovSmirnovDist_counterexBaseLaw` — Proposition 4.16.

## Source correspondence

* `arXiv:2609.16566`, §1.3 Theorem 1.4, §4.4 Theorem 4.15 and Proposition 4.16.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Theorem 1.4 / Theorem 4.15: Sharp Two-Sided Kolmogorov Bound -/

/-- Discrete lattice lower bound `p * q / (4 * (1 - p)) ≤ d_K(W, Exp(1))` when
`p * q / (2 * (1 - p)) ≤ 1`. -/
theorem div_le_kolmogorovSmirnovDist_normalizedCompletionLaw
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hx_le : memSuccessProb π q * q / (2 * (1 - memSuccessProb π q)) ≤ 1) :
    memSuccessProb π q * q / (4 * (1 - memSuccessProb π q)) ≤
      kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) := by
  let _ : IsProbabilityMeasure (memorylessCompletionLaw π q) :=
    isProbabilityMeasure_memorylessCompletionLaw hπ0 hq
  have hp := memSuccessProb_mem_Ioo hπ0 hq
  have hp_pos : 0 < memSuccessProb π q := hp.1
  have hp_ne : memSuccessProb π q ≠ 0 := hp_pos.ne'
  have hp1_pos : 0 < 1 - memSuccessProb π q := sub_pos.mpr hp.2
  have hp1_ne : 1 - memSuccessProb π q ≠ 0 := hp1_pos.ne'
  have hq_pos : 0 < q := hq.1
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hμ_pos : 0 < memMean π q := memMean_pos hπ0 hq
  set x := memSuccessProb π q * q / (2 * (1 - memSuccessProb π q))
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_lt_inv : x < 1 / memMean π q := by
    have hinv : 1 / memMean π q = 2 * x := by dsimp [x]; rw [memMean_apply]; field_simp
    linarith
  have hcdf_W : cdf (normalizedCompletionLaw π q) x = 0 := by
    rw [normalizedCompletionLaw_apply,
      Measure.cdf_map (memorylessCompletionLaw π q) (fun n : ℕ ↦ (n : ℝ) / memMean π q)
        .of_discrete x]
    have hsub : ((fun n : ℕ ↦ (n : ℝ) / memMean π q) ⁻¹' Set.Iic x) ⊆ {0} := fun n hn ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Set.mem_singleton 0
      · exfalso
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have hge : 1 / memMean π q ≤ (n : ℝ) / memMean π q :=
          div_le_div_of_nonneg_right hn1 hμ_pos.le
        have hle : (n : ℝ) / memMean π q ≤ x := hn
        linarith
    have hnull : memorylessCompletionLaw π q
        ((fun n : ℕ ↦ (n : ℝ) / memMean π q) ⁻¹' Set.Iic x) = 0 :=
      measure_mono_null hsub (memorylessCompletionLaw_singleton_zero hπ0 hq)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hcdf_E : x / 2 ≤ cdf (expMeasure 1) x := by
    rw [cdf_expMeasure_eq one_pos x, ite_eq_left hx_pos.le, one_mul]
    have hexp := (exp_neg_sub_linear_bounds hx_pos.le).2
    have hsq : x ^ 2 ≤ x := by rw [sq]; exact mul_le_of_le_one_right hx_pos.le hx_le
    linarith
  have hks := abs_cdf_sub_le_kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) x
  rw [hcdf_W, zero_sub, abs_neg, abs_of_nonneg (cdf_nonneg _ _)] at hks
  have hx2 : memSuccessProb π q * q / (4 * (1 - memSuccessProb π q)) = x / 2 := by
    dsimp [x]; field_simp; ring
  linarith

/-- Laplace–Kolmogorov lower bound `|E[e^{-θ W}] - 1 / (1 + θ)| ≤ d_K(W, Exp(1))` for `θ > 0`. -/
theorem abs_integral_exp_neg_normalizedCompletionLaw_sub_le_kolmogorovSmirnovDist
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : 0 < θ) :
    |(∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw π q)) - 1 / (1 + θ)| ≤
      kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) := by
  let _ : IsProbabilityMeasure (normalizedCompletionLaw π q) :=
    isProbabilityMeasure_normalizedCompletionLaw hπ0 hq
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hks := ProbabilityTheory.abs_integral_exp_neg_sub_le_kolmogorovSmirnovDist
    (P := normalizedCompletionLaw π q) (P' := expMeasure 1) (W := id) (Z := id)
    measurable_id.aemeasurable measurable_id.aemeasurable
    (ae_nonneg_normalizedCompletionLaw hπ0 hq)
    ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le) hθ
  have hexp1 := integral_exp_neg_mul_expMeasure (r := 1) (θ := θ) one_pos (by linarith)
  simpa only [Measure.map_id, id_eq, hexp1] using hks

/-- Quantitative Laplace lower bound `|α| / 8 - c₂ * p ≤ d_K(W, Exp(1))` at `θ = 1`. -/
theorem exists_laplace_kolmogorovSmirnovDist_lower_bound {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₁ > 0, ∃ c₂ > 0, ∀ (π : Measure ℕ) [IsProbabilityMeasure π],
      π {0} = 0 → memSuccessProb π q + |memAlpha π q| ≤ δ₁ →
      |memAlpha π q| / 8 - c₂ * memSuccessProb π q ≤
        kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) := by
  obtain ⟨p₀, hp₀, ε₀, hε₀, C₁, hC₁, C₂, hC₂, hexp⟩ :=
    exists_laplace_expansion_normalizedCompletionLaw hq
  let δ₁ := min (min p₀ (1 / 2)) (min (ε₀ / 2) (1 / C₁))
  have hδ₁ : 0 < δ₁ := lt_min (lt_min hp₀ (by norm_num)) (lt_min (by positivity) (by positivity))
  refine ⟨δ₁, hδ₁, C₂ / 2, by positivity, fun π _ hπ0 hsum_le ↦ ?_⟩
  have hp_mem := memSuccessProb_mem_Ioo hπ0 hq
  have hp_pos : 0 < memSuccessProb π q := hp_mem.1
  have hα_nn : 0 ≤ |memAlpha π q| := abs_nonneg _
  have hp_le_δ : memSuccessProb π q ≤ δ₁ := by linarith
  have hα_le_δ : |memAlpha π q| ≤ δ₁ := by linarith
  have hp_le_p0 : memSuccessProb π q ≤ p₀ :=
    hp_le_δ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hp_half : memSuccessProb π q ≤ 1 / 2 :=
    hp_le_δ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hp_le_ε : memSuccessProb π q ≤ ε₀ / 2 :=
    hp_le_δ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_le_C1 : |memAlpha π q| ≤ 1 / C₁ :=
    hα_le_δ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp1_pos : 0 < 1 - memSuccessProb π q := by linarith [hp_mem.2]
  have hε_cond : (1 : ℝ) * memSuccessProb π q * q / (1 - memSuccessProb π q) ≤ ε₀ := by
    rw [div_le_iff₀ hp1_pos]
    have h1 : (1 : ℝ) * memSuccessProb π q * q ≤ memSuccessProb π q := by
      nlinarith [hq.2, hp_pos]
    have h2 : memSuccessProb π q ≤ ε₀ * (1 / 2) := by linarith
    have h3 : ε₀ * (1 / 2) ≤ ε₀ * (1 - memSuccessProb π q) :=
      mul_le_mul_of_nonneg_left (by linarith) hε₀.le
    linarith
  have hlap := hexp π hπ0 hp_le_p0 1 one_pos hε_cond
  have hks := abs_integral_exp_neg_normalizedCompletionLaw_sub_le_kolmogorovSmirnovDist
    hπ0 hq (θ := 1) one_pos
  set L := ∫ x, Real.exp (-(1 : ℝ) * x) ∂(normalizedCompletionLaw π q)
  have hlap' : |L - 1 / 2 - memAlpha π q / 4| ≤
      (C₁ / 8) * |memAlpha π q| ^ 2 + (C₂ / 2) * memSuccessProb π q := by
    convert hlap using 2 <;> ring
  have hks' : |L - 1 / 2| ≤ kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) := by
    convert hks using 2; norm_num
  have htri : |memAlpha π q| / 4 ≤ |L - 1 / 2| + |L - 1 / 2 - memAlpha π q / 4| := by
    have hid : memAlpha π q / 4 = (L - 1 / 2) - (L - 1 / 2 - memAlpha π q / 4) := by ring
    have h1 := abs_sub (L - 1 / 2) (L - 1 / 2 - memAlpha π q / 4)
    rw [← hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    exact h1
  have hsq_term : (C₁ / 8) * |memAlpha π q| ^ 2 ≤ |memAlpha π q| / 8 := by
    have hC1_mul : C₁ * |memAlpha π q| ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hα_le_C1 hC₁.le
      rwa [mul_one_div_cancel hC₁.ne'] at h
    calc
      (C₁ / 8) * |memAlpha π q| ^ 2 = ((C₁ * |memAlpha π q|) * |memAlpha π q|) / 8 := by ring
      _ ≤ (1 * |memAlpha π q|) / 8 := by gcongr
      _ = |memAlpha π q| / 8 := by ring
  linarith

/-- **Theorem 1.4 / Theorem 4.15 (Sharp Two-Sided Kolmogorov Bound)**. For every `q ∈ (0, 1)`,
there exist positive
constants `c_A, C_A, δ_A` depending only on `q` such that for every positive-integer probability law
`π` (`π {0} = 0`) satisfying `memSuccessProb π q + |memAlpha π q| ≤ δ_A`,
`c_A * (p + |α|) ≤ kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) ≤
  C_A * (p + |α|)`. -/
theorem exists_two_sided_kolmogorovSmirnovDist_normalizedCompletionLaw
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c_A > 0, ∃ C_A > 0, ∃ δ_A > 0,
      ∀ (π : Measure ℕ) [IsProbabilityMeasure π],
        π {0} = 0 → memSuccessProb π q + |memAlpha π q| ≤ δ_A →
        c_A * (memSuccessProb π q + |memAlpha π q|) ≤
          kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) ∧
        kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1) ≤
          C_A * (memSuccessProb π q + |memAlpha π q|) := by
  have hq_pos : 0 < q := hq.1
  obtain ⟨δ₁, hδ₁, c₂, hc₂, hlap_lb⟩ := exists_laplace_kolmogorovSmirnovDist_lower_bound hq
  have hM2_pos : 0 < failedMomentBound q 2 := failedMomentBound_pos hq (by norm_num)
  let K := 16 * c₂
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let c_A := min (q / (4 * (1 + K))) (K / (16 * (1 + K)))
  let C_A := failedMomentBound q 2 + 4
  let δ_A := min δ₁ (1 / 2)
  refine ⟨c_A, lt_min (by positivity) (by positivity), C_A, by dsimp [C_A]; positivity,
    δ_A, lt_min hδ₁ (by norm_num), ?_⟩
  intro π _ hπ0 hsum_le
  set p := memSuccessProb π q
  set α := memAlpha π q
  set dK := kolmogorovSmirnovDist (normalizedCompletionLaw π q) (expMeasure 1)
  have hp_mem := memSuccessProb_mem_Ioo hπ0 hq
  have hp_pos : 0 < p := hp_mem.1
  have hα_nn : 0 ≤ |α| := abs_nonneg α
  have hp_half : p ≤ 1 / 2 := (by linarith : p ≤ δ_A).trans (min_le_right _ _)
  have hp1_pos : 0 < 1 - p := by linarith
  refine ⟨?_, ?_⟩
  · have hx_le : p * q / (2 * (1 - p)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hq.2, hp_half]
    have hdisc_raw := div_le_kolmogorovSmirnovDist_normalizedCompletionLaw hπ0 hq hx_le
    have hdisc : q * p / 4 ≤ dK := by
      have hle : q * p / 4 ≤ p * q / (4 * (1 - p)) := by
        rw [le_div_iff₀ (by positivity)]
        calc
          (q * p / 4) * (4 * (1 - p)) = (p * q) * (1 - p) := by ring
          _ ≤ (p * q) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = p * q := mul_one _
      exact hle.trans hdisc_raw
    have hlap := hlap_lb π hπ0 (hsum_le.trans (min_le_left _ _))
    by_cases hcase : |α| ≤ K * p
    · have hcA_le : c_A ≤ q / (4 * (1 + K)) := min_le_left _ _
      have hsum_p : p + |α| ≤ (1 + K) * p := by linarith
      calc
        c_A * (p + |α|) ≤ (q / (4 * (1 + K))) * ((1 + K) * p) :=
              mul_le_mul hcA_le hsum_p (by positivity) (by positivity)
        _ = q * p / 4 := by
              have h1K : 1 + K ≠ 0 := by positivity
              field_simp
        _ ≤ dK := hdisc
    · have hcase' : K * p < |α| := lt_of_not_ge hcase
      have hcA_le : c_A ≤ K / (16 * (1 + K)) := min_le_right _ _
      have hc2_p : c₂ * p ≤ |α| / 16 := by dsimp [K] at hcase'; linarith
      have hdK_α : |α| / 16 ≤ dK := by linarith
      have hp_α : K * (p + |α|) ≤ (1 + K) * |α| := by linarith
      rw [← le_div_iff₀' hK_pos] at hp_α
      calc
        c_A * (p + |α|) ≤ (K / (16 * (1 + K))) * ((1 + K) * |α| / K) :=
              mul_le_mul hcA_le hp_α (by positivity) (by positivity)
        _ = |α| / 16 := by
              have hK_ne : K ≠ 0 := hK_pos.ne'
              have h1K_ne : 1 + K ≠ 0 := by positivity
              field_simp
        _ ≤ dK := hdK_α
  · have hbridge := kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedMomentBound
      hπ0 hq hp_half
    have hbμ_eq := succAttemptMean_div_memMean hπ0 hq
    have hbμ_le : (∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw π q)) / memMean π q ≤ 2 * p + |α| := by
      rw [hbμ_eq]
      have hneg : -α ≤ |α| := neg_le_abs α
      have hfrac : (1 - q) * p / (1 - p) ≤ 2 * p := by
        rw [div_le_iff₀ hp1_pos]
        nlinarith [hq_pos, hp_pos, hp_half]
      linarith
    have hupper : dK ≤ (failedMomentBound q 2 + 4) * p + 2 * |α| := by linarith
    have hCA : (failedMomentBound q 2 + 4) * p + 2 * |α| ≤ C_A * (p + |α|) := by
      dsimp [C_A]
      nlinarith [hM2_pos, hα_nn]
    exact hupper.trans hCA

/-- Random-variable formulation of Theorem 1.4 / Theorem 4.15 under
`IsMemorylessCatastropheDecomp`. -/
theorem exists_two_sided_kolmogorovSmirnovDist_catastropheDecomp
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c_A > 0, ∃ C_A > 0, ∃ δ_A > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (T₀ : Ω → ℕ) (N : Ω → ℕ) (A : ℕ → Ω → ℕ) (B T : Ω → ℕ),
        IsMemorylessCatastropheDecomp P T₀ q N A B T →
        memSuccessProb (P.map T₀) q + |memAlpha (P.map T₀) q| ≤ δ_A →
        c_A * (memSuccessProb (P.map T₀) q + |memAlpha (P.map T₀) q|) ≤
          kolmogorovSmirnovDist (P.map (fun ω ↦ (T ω : ℝ) / memMean (P.map T₀) q))
            (expMeasure 1) ∧
        kolmogorovSmirnovDist (P.map (fun ω ↦ (T ω : ℝ) / memMean (P.map T₀) q))
            (expMeasure 1) ≤
          C_A * (memSuccessProb (P.map T₀) q + |memAlpha (P.map T₀) q|) := by
  obtain ⟨c_A, hc_A, C_A, hC_A, δ_A, hδ_A, htwo⟩ :=
    exists_two_sided_kolmogorovSmirnovDist_normalizedCompletionLaw hq
  refine ⟨c_A, hc_A, C_A, hC_A, δ_A, hδ_A, ?_⟩
  intro Ω _ P _ T₀ N A B T h hsum_le
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  rw [h.hasLaw_normalizedCompletionTime.map_eq]
  exact htwo (P.map T₀) h.decomp.base_zero hsum_le

/-! ### Proposition 4.16: Irreducibility Counterexample (`p` Cannot Be Dropped) -/

/-- Explicit two-point counterexample base law
`ε • dirac 1 + (1 - ε) • dirac ⌈3 * log_2(1 / ε)⌉` (`Proposition 4.16`).
-/
def counterexBaseLaw (ε : ℝ) : Measure ℕ :=
  ENNReal.ofReal ε • Measure.dirac 1 +
    ENNReal.ofReal (1 - ε) • Measure.dirac (Nat.ceil (3 * Real.logb 2 (1 / ε)))

/-- Unapplied defining equation for `counterexBaseLaw`. -/
theorem counterexBaseLaw_def :
    counterexBaseLaw = fun ε : ℝ ↦
      ENNReal.ofReal ε • Measure.dirac 1 +
        ENNReal.ofReal (1 - ε) • Measure.dirac (Nat.ceil (3 * Real.logb 2 (1 / ε))) := by
  rfl

@[simp]
theorem counterexBaseLaw_apply (ε : ℝ) :
    counterexBaseLaw ε =
      ENNReal.ofReal ε • Measure.dirac 1 +
        ENNReal.ofReal (1 - ε) • Measure.dirac (Nat.ceil (3 * Real.logb 2 (1 / ε))) := by
  rfl

private lemma four_le_ceil_three_logb_inv {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    4 ≤ Nat.ceil (3 * Real.logb 2 (1 / ε)) := by
  have h2_lt : (2 : ℝ) < 1 / ε := (lt_div_iff₀ hε.1).mpr (by linarith [hε.2])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_gt : 1 < Real.logb 2 (1 / ε) := by
    rw [Real.logb, one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) h2_lt
  have h3_lt : (3 : ℝ) < (Nat.ceil (3 * Real.logb 2 (1 / ε)) : ℝ) :=
    (by linarith : (3 : ℝ) < 3 * Real.logb 2 (1 / ε)).trans_le (Nat.le_ceil _)
  have h3_nat : 3 < Nat.ceil (3 * Real.logb 2 (1 / ε)) := by exact_mod_cast h3_lt
  omega

/-- `counterexBaseLaw ε` is a probability measure on `ℕ` for `ε ∈ (0, 1 / 2)`. -/
theorem isProbabilityMeasure_counterexBaseLaw {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsProbabilityMeasure (counterexBaseLaw ε) := by
  refine ⟨?_⟩
  rw [counterexBaseLaw_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  have h1 : 0 ≤ 1 - ε := by linarith [hε.2]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hε.1.le h1, add_sub_cancel, ENNReal.ofReal_one]

/-- `counterexBaseLaw ε` assigns zero mass to `0` for `ε ∈ (0, 1 / 2)`. -/
theorem counterexBaseLaw_singleton_zero {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    counterexBaseLaw ε {0} = 0 := by
  have h0M : Nat.ceil (3 * Real.logb 2 (1 / ε)) ∉ ({0} : Set ℕ) := by
    simp only [Set.mem_singleton_iff]
    have := four_le_ceil_three_logb_inv hε; omega
  rw [counterexBaseLaw_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Set.indicator_of_notMem (by simp : (1 : ℕ) ∉ ({0} : Set ℕ)),
    Set.indicator_of_notMem h0M]
  simp

/-- Exact probability `P(T = 1) = (1 - q) * π.real {1}` for any admissible `(π, q)`. -/
theorem memorylessCompletionLaw_real_singleton_one {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (memorylessCompletionLaw π q).real {1} = (1 - q) * π.real {1} := by
  let P := catastropheDecompMeasure π q
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure (succAttemptLaw π q) := isProbabilityMeasure_succAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_catastropheDecompMeasure hπ0 hq
  have hcan := isMemorylessDecompForLaw_canonical hπ0 hq
  have hp_mem := memSuccessProb_mem_Ioo hπ0 hq
  let p_ui : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one (memSuccessProb π q)
  have hp_coe : (p_ui : ℝ) = memSuccessProb π q := by
    dsimp [p_ui]; rw [Set.coe_projIcc, min_eq_right hp_mem.2.le, max_eq_right hp_mem.1.le]
  have hp_ne_ui : p_ui ≠ 0 := fun h0 ↦ hp_mem.1.ne' (by rw [← hp_coe, h0]; rfl)
  let E : Set CatastropheDecompSpace := ({0} : Set ℕ) ×ˢ (Set.univ ×ˢ ({1} : Set ℕ))
  have hsub1 : E ⊆ decompCompletionTime ⁻¹' {1} := by
    rintro ⟨n, a, b⟩ ⟨hn, _, hb⟩
    simp only [Set.mem_singleton_iff] at hn hb
    simp [decompCompletionTime_apply, hn, hb]
  have hdiff_null : P ((decompCompletionTime ⁻¹' {1}) \ E) = 0 := by
    have hcov : ((decompCompletionTime ⁻¹' {1}) \ E) ⊆
        ((fun ω : CatastropheDecompSpace ↦ ω.2.1 0) ⁻¹' {0}) ∪
          ((fun ω : CatastropheDecompSpace ↦ ω.2.2) ⁻¹' {0}) := by
      rintro ⟨n, a, b⟩ ⟨hT, hnotE⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decompCompletionTime_apply] at hT
      rcases eq_or_ne n 0 with rfl | hn0
      · exfalso; apply hnotE
        simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hT
        exact ⟨rfl, trivial, hT⟩
      · have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (Nat.pos_of_ne_zero hn0)
        have ha0_le : a 0 ≤ ∑ i ∈ Finset.range n, a i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem
        simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff]
        omega
    refine measure_mono_null hcov (measure_union_null ?_ ?_)
    · dsimp only [P]
      rw [← Measure.map_apply (f := fun ω : CatastropheDecompSpace ↦ ω.2.1 0)
        ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
        (measurableSet_singleton 0), (hcan.hasLaw_failed 0).map_eq, failedAttemptLaw_singleton_zero]
    · dsimp only [P]
      rw [← Measure.map_apply (f := fun ω : CatastropheDecompSpace ↦ ω.2.2)
        (measurable_snd.comp measurable_snd) (measurableSet_singleton 0),
        hcan.hasLaw_succ.map_eq, succAttemptLaw_singleton_zero]
  have hP_eq : P (decompCompletionTime ⁻¹' {1}) = P E := by
    have hu : decompCompletionTime ⁻¹' {1} = E ∪ ((decompCompletionTime ⁻¹' {1}) \ E) :=
      (Set.union_sdiff_cancel hsub1).symm
    refine le_antisymm ?_ (measure_mono hsub1)
    calc
      P (decompCompletionTime ⁻¹' {1})
          = P (E ∪ ((decompCompletionTime ⁻¹' {1}) \ E)) := by rw [← hu]
      _ ≤ P E + P ((decompCompletionTime ⁻¹' {1}) \ E) := measure_union_le _ _
      _ = P E := by rw [hdiff_null, add_zero]
  have hPE : P E = ENNReal.ofReal ((1 - q) * π.real {1}) := by
    dsimp [P, E]
    rw [congrFun₂ catastropheDecompMeasure_def π q, Measure.prod_prod, Measure.prod_prod,
      measure_univ, one_mul, geometricMeasure_singleton hp_ne_ui 0, pow_zero, one_mul, hp_coe,
      succAttemptLaw_singleton hπ0 q 1, pow_one,
      ← ENNReal.ofReal_mul (memSuccessProb_pos hπ0 hq).le]
    congr 1
    have hp_ne : memSuccessProb π q ≠ 0 := hp_mem.1.ne'
    field_simp
  rw [measureReal_def, congrFun₂ memorylessCompletionLaw_def π q,
    Measure.map_apply measurable_decompCompletionTime (measurableSet_singleton 1), hP_eq, hPE,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hq.2.le) measureReal_nonneg)]

/-- Explicit Claim 2 evaluation `P(T_ε = 1) = ε / 2` for `counterexBaseLaw ε` at `q = 1 / 2`
(`Proposition 4.16`). -/
theorem memorylessCompletionLaw_counterexBaseLaw_real_singleton_one
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (memorylessCompletionLaw (counterexBaseLaw ε) (1 / 2)).real {1} = ε / 2 := by
  let _ : IsProbabilityMeasure (counterexBaseLaw ε) := isProbabilityMeasure_counterexBaseLaw hε
  rw [memorylessCompletionLaw_real_singleton_one (counterexBaseLaw_singleton_zero hε)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]
  have h1M : Nat.ceil (3 * Real.logb 2 (1 / ε)) ∉ ({1} : Set ℕ) := by
    simp only [Set.mem_singleton_iff]
    have := four_le_ceil_three_logb_inv hε; omega
  have h1 : (counterexBaseLaw ε).real {1} = ε := by
    rw [measureReal_def, counterexBaseLaw_apply, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 1),
      Measure.dirac_apply' _ (measurableSet_singleton 1),
      Set.indicator_of_mem (Set.mem_singleton 1), Set.indicator_of_notMem h1M]
    simp [ENNReal.toReal_ofReal hε.1.le]
  rw [h1]; ring

private lemma counterexBaseLaw_p_and_alpha_bounds {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ε / 2 ≤ memSuccessProb (counterexBaseLaw ε) (1 / 2) ∧
      memSuccessProb (counterexBaseLaw ε) (1 / 2) ≤ ε / 2 + ε ^ 3 ∧
      |memAlpha (counterexBaseLaw ε) (1 / 2)| ≤
        (3 / Real.log 2) * ε ^ 2 := by
  let _ : IsProbabilityMeasure (counterexBaseLaw ε) := isProbabilityMeasure_counterexBaseLaw hε
  have hε_pos : 0 < ε := hε.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hπ0 := counterexBaseLaw_singleton_zero hε
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  set M := Nat.ceil (3 * Real.logb 2 (1 / ε))
  have hM4 : 4 ≤ M := four_le_ceil_three_logb_inv hε
  have hpow_le : (1 / 2 : ℝ) ^ M ≤ ε ^ 3 := by
    have h2_rpow : (1 / ε) ^ 3 ≤ (2 : ℝ) ^ M := by
      have hrpow_eq : (1 / ε) ^ 3 = (2 : ℝ) ^ (3 * Real.logb 2 (1 / ε)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) (div_pos one_pos hε_pos)]
        exact (Real.rpow_natCast (1 / ε) 3).symm
      rw [hrpow_eq, ← Real.rpow_natCast (2 : ℝ) M]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    have hinv := inv_anti₀ (pow_pos (div_pos one_pos hε_pos) 3) h2_rpow
    simpa [inv_pow, one_div] using hinv
  have hint_eval : ∀ f : ℕ → ℝ, Integrable f (counterexBaseLaw ε) →
      ∫ n, f n ∂(counterexBaseLaw ε) = ε * f 1 + (1 - ε) * f M := fun f hf ↦ by
    rw [counterexBaseLaw_apply] at hf ⊢
    have hf1 : Integrable f (ENNReal.ofReal ε • Measure.dirac 1) := hf.left_of_add_measure
    have hf2 : Integrable f (ENNReal.ofReal (1 - ε) • Measure.dirac M) := hf.right_of_add_measure
    rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hε_pos.le, ENNReal.toReal_ofReal (by linarith [hε.2]),
      smul_eq_mul, smul_eq_mul]
  have hp_eq : memSuccessProb (counterexBaseLaw ε) (1 / 2) =
      ε / 2 + (1 - ε) * (1 / 2 : ℝ) ^ M := by
    have hint : Integrable (fun n : ℕ ↦ (1 - (1 / 2 : ℝ)) ^ n) (counterexBaseLaw ε) :=
      integrable_pow_of_abs_le_one aemeasurable_id (by norm_num)
    rw [memSuccessProb_apply, pgf_def]
    dsimp only [id_eq]
    rw [hint_eval _ hint]
    ring
  have hjet_eq : (1 / 2 : ℝ) * memJet (counterexBaseLaw ε) (1 / 2) 1 =
      ε / 2 + (1 - ε) * (M : ℝ) * (1 / 2 : ℝ) ^ M := by
    have hjet := pow_mul_memJet_eq_integral (counterexBaseLaw ε) hq 1
    simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_one, Nat.descFactorial_one] at hjet
    have hint : Integrable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) (counterexBaseLaw ε) := by
      refine (integrable_const (1 : ℝ)).mono'
        (measurable_from_top.mul (measurable_const.pow measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (by positivity))]
      have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
      calc
        (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right hn_lt (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    rw [hjet, hint_eval _ hint]
    ring
  have hp_lb : ε / 2 ≤ memSuccessProb (counterexBaseLaw ε) (1 / 2) := by
    rw [hp_eq]
    have : 0 ≤ (1 - ε) * (1 / 2 : ℝ) ^ M := mul_nonneg (by linarith [hε.2]) (by positivity)
    linarith
  have hp_ub : memSuccessProb (counterexBaseLaw ε) (1 / 2) ≤ ε / 2 + ε ^ 3 := by
    rw [hp_eq]
    have : (1 - ε) * (1 / 2 : ℝ) ^ M ≤ 1 * ε ^ 3 :=
      mul_le_mul (by linarith [hε_pos]) hpow_le (by positivity) zero_le_one
    linarith
  refine ⟨hp_lb, hp_ub, ?_⟩
  have hp_le_half : memSuccessProb (counterexBaseLaw ε) (1 / 2) ≤ 1 / 2 :=
    (memSuccessProb_le_one_sub hπ0 hq).trans_eq (by norm_num)
  have hp1_pos : 0 < 1 - memSuccessProb (counterexBaseLaw ε) (1 / 2) := by linarith
  have hM_sub_le : (M : ℝ) - 1 ≤ (3 / Real.log 2) * (1 / ε) := by
    have h1_le : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith [hε.2])
    have hceil_lt : (M : ℝ) < 3 * Real.logb 2 (1 / ε) + 1 :=
      Nat.ceil_lt_add_one
        (mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg h1_le) hlog2_pos.le))
    have hlog_le : Real.log (1 / ε) ≤ 1 / ε := by
      linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hε_pos)]
    have hlogb_le : 3 * Real.logb 2 (1 / ε) ≤ (3 / Real.log 2) * (1 / ε) := by
      rw [Real.logb, mul_div_assoc', div_mul_eq_mul_div, mul_comm (3 : ℝ), ← mul_div_assoc]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog_le (by norm_num))
        hlog2_pos.le).trans_eq (by ring)
    linarith
  have hM_sub_nn : 0 ≤ (M : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
    linarith
  have hdiff : memSuccessProb (counterexBaseLaw ε) (1 / 2) -
      (1 / 2 : ℝ) * memJet (counterexBaseLaw ε) (1 / 2) 1 =
      -(1 - ε) * ((M : ℝ) - 1) * (1 / 2 : ℝ) ^ M := by
    rw [hp_eq, hjet_eq]; ring
  rw [memAlpha_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hdiff, abs_div,
    abs_of_pos hp1_pos]
  have habs_num : |(1 / 2 : ℝ) * (-(1 - ε) * ((M : ℝ) - 1) * (1 / 2 : ℝ) ^ M)| ≤
      (1 / 2 : ℝ) * (((3 / Real.log 2) * (1 / ε)) * ε ^ 3) := by
    rw [show (1 / 2 : ℝ) * (-(1 - ε) * ((M : ℝ) - 1) * (1 / 2 : ℝ) ^ M) =
        -((1 / 2 : ℝ) * (1 - ε) * (((M : ℝ) - 1) * (1 / 2 : ℝ) ^ M)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hε.2]))
        (mul_nonneg hM_sub_nn (by positivity)))]
    have h1 : (1 / 2 : ℝ) * (1 - ε) ≤ 1 / 2 := by linarith [hε_pos]
    have h2 : ((M : ℝ) - 1) * (1 / 2 : ℝ) ^ M ≤ ((3 / Real.log 2) * (1 / ε)) * ε ^ 3 :=
      mul_le_mul hM_sub_le hpow_le (by positivity) (by positivity)
    exact mul_le_mul h1 h2 (mul_nonneg hM_sub_nn (by positivity)) (by norm_num)
  rw [div_le_iff₀ hp1_pos]
  have h1p_half : (1 / 2 : ℝ) ≤ 1 - memSuccessProb (counterexBaseLaw ε) (1 / 2) := by
    linarith [hp_le_half]
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  calc
    |(1 / 2 : ℝ) * (-(1 - ε) * ((M : ℝ) - 1) * (1 / 2 : ℝ) ^ M)|
        ≤ (1 / 2 : ℝ) * (((3 / Real.log 2) * (1 / ε)) * ε ^ 3) := habs_num
    _ = ((3 / Real.log 2) * ε ^ 2) * (1 / 2 : ℝ) := by field_simp
    _ ≤ ((3 / Real.log 2) * ε ^ 2) * (1 - memSuccessProb (counterexBaseLaw ε) (1 / 2)) :=
          mul_le_mul_of_nonneg_left h1p_half (by positivity)

/-- `memSuccessProb (counterexBaseLaw ε) (1 / 2) → 0` as `ε → 0⁺` (`Proposition 4.16`). -/
theorem tendsto_memSuccessProb_counterexBaseLaw_zero :
    Tendsto (fun ε ↦ memSuccessProb (counterexBaseLaw ε) (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hub : Tendsto (fun ε : ℝ ↦ ε / 2 + ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hid.div_const 2).add (hid.pow 3)
  refine squeeze_zero' ?_ ?_ hub
  · filter_upwards [hev] with ε hε
    have hε_pos : 0 < ε := hε.1
    exact (by positivity : 0 ≤ ε / 2).trans (counterexBaseLaw_p_and_alpha_bounds hε).1
  · filter_upwards [hev] with ε hε
    exact (counterexBaseLaw_p_and_alpha_bounds hε).2.1

/-- **Proposition 4.16 Claim 1 (`|α_ε| = o(p_ε)`)**. As `ε → 0⁺`,
`|memAlpha (counterexBaseLaw ε) (1 / 2)| / memSuccessProb (counterexBaseLaw ε) (1 / 2) → 0`. -/
theorem tendsto_abs_memAlpha_div_memSuccessProb_counterexBaseLaw_zero :
    Tendsto (fun ε ↦
      |memAlpha (counterexBaseLaw ε) (1 / 2)| / memSuccessProb (counterexBaseLaw ε) (1 / 2))
      (𝓝[>] 0) (𝓝 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hub : Tendsto (fun ε : ℝ ↦ (6 / Real.log 2) * ε) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul (6 / Real.log 2)
  refine squeeze_zero' ?_ ?_ hub
  · filter_upwards [hev] with ε hε
    have hε_pos : 0 < ε := hε.1
    exact div_nonneg (abs_nonneg _)
      ((by positivity : 0 < ε / 2).trans_le (counterexBaseLaw_p_and_alpha_bounds hε).1).le
  · filter_upwards [hev] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    obtain ⟨hp_lb, _, hα_ub⟩ := counterexBaseLaw_p_and_alpha_bounds hε
    calc
      |memAlpha (counterexBaseLaw ε) (1 / 2)| / memSuccessProb (counterexBaseLaw ε) (1 / 2)
          ≤ ((3 / Real.log 2) * ε ^ 2) / (ε / 2) :=
            div_le_div₀ (by positivity) hα_ub (by positivity) hp_lb
      _ = (6 / Real.log 2) * ε := by field_simp; ring

/-- **Proposition 4.16 (Counterexample: `p` Cannot Be Dropped)**. There
exist `c₁, c₂, ε₁ > 0` such that for all `ε ∈ (0, ε₁)`, `|α_ε| / p_ε → 0` while
`c₁ * p_ε ≤ kolmogorovSmirnovDist (normalizedCompletionLaw (counterexBaseLaw ε) (1 / 2))
  (expMeasure 1) ≤ c₂ * p_ε`. -/
theorem exists_two_sided_kolmogorovSmirnovDist_counterexBaseLaw :
    Tendsto (fun ε ↦
        |memAlpha (counterexBaseLaw ε) (1 / 2)| / memSuccessProb (counterexBaseLaw ε) (1 / 2))
        (𝓝[>] 0) (𝓝 0) ∧
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₁,
        c₁ * memSuccessProb (counterexBaseLaw ε) (1 / 2) ≤
          kolmogorovSmirnovDist (normalizedCompletionLaw (counterexBaseLaw ε) (1 / 2))
            (expMeasure 1) ∧
        kolmogorovSmirnovDist (normalizedCompletionLaw (counterexBaseLaw ε) (1 / 2))
            (expMeasure 1) ≤
          c₂ * memSuccessProb (counterexBaseLaw ε) (1 / 2) := by
  refine ⟨tendsto_abs_memAlpha_div_memSuccessProb_counterexBaseLaw_zero, ?_⟩
  obtain ⟨c_A, hc_A, C_A, hC_A, δ_A, hδ_A, htwo⟩ :=
    exists_two_sided_kolmogorovSmirnovDist_normalizedCompletionLaw
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  have hp_tend := tendsto_memSuccessProb_counterexBaseLaw_zero
  have hrat_tend := tendsto_abs_memAlpha_div_memSuccessProb_counterexBaseLaw_zero
  have hev_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      memSuccessProb (counterexBaseLaw ε) (1 / 2) ≤ δ_A / 2 :=
    hp_tend.eventually (ge_mem_nhds (by positivity))
  have hev_rat : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |memAlpha (counterexBaseLaw ε) (1 / 2)| /
        memSuccessProb (counterexBaseLaw ε) (1 / 2) ≤ 1 :=
    hrat_tend.eventually (ge_mem_nhds zero_lt_one)
  have hev_half : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hev_all := hev_half.and (hev_p.and hev_rat)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_all
  obtain ⟨r, hr_pos, hr_sub⟩ := hev_all
  refine ⟨c_A, hc_A, 2 * C_A, by positivity, min r (1 / 2), lt_min hr_pos (by norm_num),
    fun ε hε ↦ ?_⟩
  have hmem : ε ∈ Metric.ball 0 r ∩ Set.Ioi 0 := by
    refine ⟨?_, hε.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact hε.2.trans_le (min_le_left _ _)
  obtain ⟨hε_half, hp_le, hrat_le⟩ := hr_sub hmem
  let _ : IsProbabilityMeasure (counterexBaseLaw ε) := isProbabilityMeasure_counterexBaseLaw hε_half
  have hπ0 := counterexBaseLaw_singleton_zero hε_half
  have hp_pos : 0 < memSuccessProb (counterexBaseLaw ε) (1 / 2) :=
    memSuccessProb_pos hπ0 (by norm_num)
  have hα_le_p : |memAlpha (counterexBaseLaw ε) (1 / 2)| ≤
      memSuccessProb (counterexBaseLaw ε) (1 / 2) :=
    (div_le_one hp_pos).mp hrat_le
  obtain ⟨hlb, hub⟩ := htwo (counterexBaseLaw ε) hπ0 (by linarith)
  refine ⟨?_, ?_⟩
  · have : c_A * memSuccessProb (counterexBaseLaw ε) (1 / 2) ≤
        c_A * (memSuccessProb (counterexBaseLaw ε) (1 / 2) +
          |memAlpha (counterexBaseLaw ε) (1 / 2)|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hc_A.le
    exact this.trans hlb
  · calc
      kolmogorovSmirnovDist (normalizedCompletionLaw (counterexBaseLaw ε) (1 / 2)) (expMeasure 1)
          ≤ C_A * (memSuccessProb (counterexBaseLaw ε) (1 / 2) +
              |memAlpha (counterexBaseLaw ε) (1 / 2)|) := hub
      _ ≤ C_A * (2 * memSuccessProb (counterexBaseLaw ε) (1 / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hC_A.le
      _ = (2 * C_A) * memSuccessProb (counterexBaseLaw ε) (1 / 2) := by ring

end Papers.arxiv_2609_16566
