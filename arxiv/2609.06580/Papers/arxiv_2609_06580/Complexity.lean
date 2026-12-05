/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cortild, Mathias Staudigl, Juan
   Peypouquet, Coralia Cartis, "Stochastic Nonconvex Bilevel Optimization: Improved Rates
   Without Rare-Visit Assumption", arXiv:2609.06580 (v1),
   https://arxiv.org/abs/2609.06580v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06580.Rates

/-!
# Oracle Complexity of SDBGD

Formalization of Corollary 3.2 for Stochastic Dynamic Barrier Gradient Descent
(SDBGD) under the horizon-dependent schedule of Corollary 3.1 (`\label{coro:rates}`, Part 1) with
`a = 1 / 4`:

1. **Stochastic oracle accounting**: total upper-level calls
   `upperOracleCalls Bf K = ∑ k < K, Bf k` and lower-level calls
   `lowerOracleCalls Bg K = ∑ k < K, Bg k` (and combined calls `totalOracleCalls`).
2. **Non-asymptotic `(ε, ε)`-stationarity and oracle bounds**: explicit threshold `K(ε) = O(ε⁻²)`
   guaranteeing `\mathbb{E}[\|d_{N_K}\|^2] ≤ ε / 2`,
   `\mathbb{E}[\|\nabla g(x_{N_K})\|^2] ≤ ε / 2`, existence of an `(ε, ε)`-stationary sample
   `IsEpsStationary f g ε ε (x_{N_K} ω)`, and upper/lower oracle counts of orders
   `O(K^2) = O(ε⁻⁴)` and `O(K^{7/2}) = O(ε⁻⁷)`.
3. **Asymptotic `IsBigO` oracle complexity**: both an explicit constructed
   schedule achieving `(ε, ε)`-stationarity at `O(ε⁻²)`, `O(ε⁻⁴)`, `O(ε⁻⁷)` as `ε → 0⁺`, and
   general scaling bounds for arbitrary proportional `a = 1/4` schedules with `K(ε) = O(ε⁻²)`.

## Main declarations

- `Papers.arxiv_2609_06580.upperOracleCalls`, `Papers.arxiv_2609_06580.lowerOracleCalls`,
  `Papers.arxiv_2609_06580.totalOracleCalls`: stochastic oracle call counters over `K`
  iterations.
- `Papers.arxiv_2609_06580.oracleComplexity_nonasymptotic`: explicit non-asymptotic iteration
  and oracle complexity for `(ε, ε)`-stationarity with `a = 1/4`.
- `Papers.arxiv_2609_06580.oracleComplexity_exists`: explicit constructed schedule for
  `\label{coro:p1}` giving expected residuals `≤ ε / 2`, existence of an `(ε, ε)`-stationary
  sample, and `O(ε⁻²)`, `O(ε⁻⁴)`, `O(ε⁻⁷)` `IsBigO` complexity as `ε → 𝓝[>] 0`.
- `Papers.arxiv_2609_06580.oracleComplexity_schedule_isBigO`: general `IsBigO` transfer from
  `K(ε) = O(ε⁻²)` to `O(ε⁻⁴)` upper-level and `O(ε⁻⁷)` lower-level oracle calls.

## Source correspondence

From `arXiv:2609.06580v1`:

- `S3_Algorithm.tex`: `\label{coro:p1}` (`oracleComplexity_nonasymptotic`,
  `oracleComplexity_exists`, `oracleComplexity_schedule_isBigO`).
- `SB_XPs.tex`: Section `Oracle Accounting` (`upperOracleCalls`, `lowerOracleCalls`,
  `totalOracleCalls`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2609_06580

/-! ### Stochastic oracle call counters -/

section OracleAccounting

/-- Total upper-level stochastic gradient evaluations over `K` iterations:
`\sum_{k=0}^{K-1} B_{f,k}`. -/
def upperOracleCalls (Bf : ℕ → ℕ) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, Bf k

/-- Definitional formula for `Papers.arxiv_2609_06580.upperOracleCalls`. -/
theorem upperOracleCalls_def (Bf : ℕ → ℕ) (K : ℕ) :
    upperOracleCalls Bf K = ∑ k ∈ Finset.range K, Bf k :=
  rfl

/-- Constant-batch simplification for `upperOracleCalls`. -/
@[simp]
theorem upperOracleCalls_const (Bfv K : ℕ) :
    upperOracleCalls (fun _ ↦ Bfv) K = K * Bfv := by
  simp [upperOracleCalls_def]

/-- Total lower-level stochastic gradient evaluations over `K` iterations:
`\sum_{k=0}^{K-1} B_{g,k}`. -/
def lowerOracleCalls (Bg : ℕ → ℕ) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, Bg k

/-- Definitional formula for `Papers.arxiv_2609_06580.lowerOracleCalls`. -/
theorem lowerOracleCalls_def (Bg : ℕ → ℕ) (K : ℕ) :
    lowerOracleCalls Bg K = ∑ k ∈ Finset.range K, Bg k :=
  rfl

/-- Constant-batch simplification for `lowerOracleCalls`. -/
@[simp]
theorem lowerOracleCalls_const (Bgv K : ℕ) :
    lowerOracleCalls (fun _ ↦ Bgv) K = K * Bgv := by
  simp [lowerOracleCalls_def]

/-- Combined upper- and lower-level stochastic oracle evaluations over `K` iterations:
`\sum_{k=0}^{K-1} (B_{f,k} + B_{g,k})`. -/
def totalOracleCalls (Bf Bg : ℕ → ℕ) (K : ℕ) : ℕ :=
  upperOracleCalls Bf K + lowerOracleCalls Bg K

/-- Definitional formula for `Papers.arxiv_2609_06580.totalOracleCalls`. -/
theorem totalOracleCalls_def (Bf Bg : ℕ → ℕ) (K : ℕ) :
    totalOracleCalls Bf Bg K = upperOracleCalls Bf K + lowerOracleCalls Bg K :=
  rfl

/-- Constant-batch simplification for `totalOracleCalls`. -/
@[simp]
theorem totalOracleCalls_const (Bfv Bgv K : ℕ) :
    totalOracleCalls (fun _ ↦ Bfv) (fun _ ↦ Bgv) K = K * (Bfv + Bgv) := by
  simp [totalOracleCalls_def, mul_add]

end OracleAccounting

/-! ### Stopping integrability and sample-wise `(ε, ε)`-stationarity -/

section StoppingStationarity

variable {H Ω Ξ Ζ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
  [MeasurableSpace Ζ]

private lemma integrable_of_fin_indexed {P : Measure Ω} {K : ℕ} {N_K : Ω → Fin K}
    (hNK : Measurable N_K) {V : ℕ → Ω → ℝ} (hV : ∀ k < K, Integrable (V k) P) :
    Integrable (fun ω ↦ V (N_K ω) ω) P := by
  have hsum : (fun ω ↦ V (N_K ω) ω) =
      fun ω ↦ ∑ k : Fin K, ({ω' | N_K ω' = k} : Set Ω).indicator (V k.1) ω := by
    ext ω
    rw [Finset.sum_eq_single (N_K ω)]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro h
      exact absurd (Finset.mem_univ (N_K ω)) h
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    (hV k.1 k.isLt).indicator (hNK (measurableSet_singleton k))

private lemma exists_le_of_integral_le {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → ℝ} (hh : Integrable h P) {c : ℝ} (hint : ∫ ω, h ω ∂P ≤ c) :
    ∃ ω : Ω, h ω ≤ c := by
  by_contra! hgt
  have hnn : 0 ≤ᵐ[P] fun ω ↦ h ω - c := Eventually.of_forall fun ω ↦ sub_nonneg.2 (hgt ω).le
  have hsupp : Function.support (fun ω ↦ h ω - c) = Set.univ := by
    ext ω
    simp [sub_ne_zero.2 (hgt ω).ne']
  have hpos : 0 < ∫ ω, (h ω - c) ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hh.sub (integrable_const c)), hsupp]
    simp
  have heq : ∫ ω, (h ω - c) ∂P = ∫ ω, h ω ∂P - c := by
    rw [integral_sub hh (integrable_const c), integral_const, probReal_univ, one_smul]
  linarith

private lemma exists_isEpsStationary_of_integrals_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ}
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    {η β ρ : ℕ → ℝ} (hβ : ∀ k, 0 < β k) (hρ : ∀ k, 0 < ρ k)
    {Bf Bg : ℕ → ℕ} {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H) {K : ℕ} {N_K : Ω → Fin K}
    (hNK : Measurable N_K) {ε : ℝ}
    (hdir_int : ∫ ω, ‖sdbgdAnalysisDir f g β ρ
        (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) (N_K ω) ω‖ ^ 2 ∂P ≤ ε / 2)
    (hgrad_int : ∫ ω, ‖∇ g (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀ (N_K ω) ω)‖ ^ 2 ∂P ≤
        ε / 2) :
    ∃ ω : Ω, IsEpsStationary f g ε ε
      (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀ (N_K ω) ω) := by
  let x := sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀
  have hx_sm : ∀ k, StronglyMeasurable[sdbgdFiltration ξ ζ hξ_meas hζ_meas k] (x k) := fun k ↦
    stronglyMeasurable_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
      (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have hx_L2 : ∀ k, MemLp (x k) 2 P := fun k ↦
    memLp_sdbgdIterates (η := η) hsmooth hf_meas hg_meas
      (fun j ↦ (hβ j).le) hρ hξ_meas hζ_meas hξ_law hζ_law hindep x₀ k
  have h1 : Integrable (fun ω ↦ ‖sdbgdAnalysisDir f g β ρ x (N_K ω) ω‖ ^ 2) P :=
    integrable_of_fin_indexed hNK (V := fun k ω ↦ ‖sdbgdAnalysisDir f g β ρ x k ω‖ ^ 2)
      fun k _ ↦ by
        have hd := (stronglyMeasurable_and_memLp_sdbgdAnalysisDir hsmooth (fun j ↦ (hβ j).le) hρ
          hξ_meas hζ_meas k (hx_sm k) (hx_L2 k)).2
        exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd
  have h2 : Integrable (fun ω ↦ ‖∇ g (x (N_K ω) ω)‖ ^ 2) P :=
    integrable_of_fin_indexed hNK (V := fun k ω ↦ ‖∇ g (x k ω)‖ ^ 2) fun k _ ↦ by
      have hsm : StronglyMeasurable (fun ω ↦ ∇ g (x k ω)) :=
        hsmooth.hasLipschitzGrad_g.continuous_grad.comp_stronglyMeasurable
          ((hx_sm k).mono ((sdbgdFiltration ξ ζ hξ_meas hζ_meas).le k))
      have hbd : MemLp (fun ω ↦ ‖∇ g 0‖ + Lg * ‖x k ω‖) 2 P :=
        (memLp_const ‖∇ g 0‖).add ((hx_L2 k).norm.const_mul Lg)
      have hgg_L2 : MemLp (fun ω ↦ ∇ g (x k ω)) 2 P :=
        hbd.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          have hlip := hsmooth.hasLipschitzGrad_g.lipschitz (x k ω) 0
          rw [sub_zero] at hlip
          linarith [norm_le_insert' (∇ g (x k ω)) (∇ g 0)])
      exact (memLp_two_iff_integrable_sq_norm hgg_L2.aestronglyMeasurable).1 hgg_L2
  have hsum_int :
      ∫ ω, (‖sdbgdAnalysisDir f g β ρ x (N_K ω) ω‖ ^ 2 + ‖∇ g (x (N_K ω) ω)‖ ^ 2) ∂P ≤ ε := by
    rw [integral_add h1 h2]
    linarith
  obtain ⟨ω, hω⟩ := exists_le_of_integral_le (h1.add h2) hsum_int
  have hn1 : 0 ≤ ‖sdbgdAnalysisDir f g β ρ x (N_K ω) ω‖ ^ 2 := sq_nonneg _
  have hn2 : 0 ≤ ‖∇ g (x (N_K ω) ω)‖ ^ 2 := sq_nonneg _
  have hω' : ‖sdbgdAnalysisDir f g β ρ x (N_K ω) ω‖ ^ 2 + ‖∇ g (x (N_K ω) ω)‖ ^ 2 ≤ ε := hω
  refine ⟨ω, sdbgdAnalysisMultiplier f g β ρ x (N_K ω) ω,
    sdbgdMultiplier_nonneg _ (hρ (N_K ω)).le _ _, ?_, ?_⟩
  · simpa only [sdbgdAnalysisDir_def, sdbgdDir_def, sdbgdAnalysisMultiplier_def] using
      show ‖sdbgdAnalysisDir f g β ρ x (N_K ω) ω‖ ^ 2 ≤ ε by linarith
  · change ‖∇ g (x (N_K ω) ω)‖ ^ 2 ≤ ε
    linarith

end StoppingStationarity

/-! ### Corollary 3.2: Oracle Complexity -/

section OracleComplexity

variable {H Ω Ξ Ζ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
  [MeasurableSpace Ζ]

private lemma rpow_neg_quarter_le_of_pow4_le {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {K : ℕ}
    (hK : 1 ≤ K) (hle : (c / C) ^ 4 ≤ K) :
    c * (K : ℝ) ^ (-1 / 4 : ℝ) ≤ C := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hdiv_pos : 0 < c / C := div_pos hc hC
  have h_pow : (c / C) ≤ (K : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hid : ((c / C) ^ 4) ^ (1 / 4 : ℝ) = c / C := by
      rw [← Real.rpow_natCast (c / C) 4, ← Real.rpow_mul hdiv_pos.le]
      norm_num
    simpa only [hid] using h4
  have hinv : (K : ℝ) ^ (-1 / 4 : ℝ) = ((K : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hK_pos.le]; congr 1; norm_num
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hK_pos _)]
  exact (div_le_iff₀ hC).1 h_pow |>.trans_eq (mul_comm _ _)

private lemma rpow_neg_half_le_of_sq_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) {K : ℕ}
    (hK : 1 ≤ K) (hle : (M / ε) ^ 2 ≤ K) :
    M * (K : ℝ) ^ (-1 / 2 : ℝ) ≤ ε := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hsqrt : M / ε ≤ (K : ℝ) ^ (1 / 2 : ℝ) := by
    have h2 := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hid : ((M / ε) ^ 2) ^ (1 / 2 : ℝ) = M / ε := by
      rw [← Real.rpow_natCast (M / ε) 2, ← Real.rpow_mul (div_nonneg hM hε.le)]
      norm_num
    simpa only [hid] using h2
  have hinv : (K : ℝ) ^ (-1 / 2 : ℝ) = ((K : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hK_pos.le]; congr 1; norm_num
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hK_pos _)]
  exact (div_le_iff₀ hε).1 hsqrt |>.trans_eq (mul_comm _ _)

/-- **Oracle Complexity (Non-Asymptotic Explicit Form):**
under the horizon-dependent schedule with `a = 1 / 4`, there exist explicit constants `Kmin ≥ 1`
and `C_K ≥ 0` (independent of `ε`, `Ω`, `P`, `ξ`, `ζ`, `N_K`) such that for every `ε > 0` and
every horizon `K ≥ max Kmin (C_K ε⁻²)`:

1. the constant schedule with `η = cη K^{-1/4}`, `β = cβ η^{-3} K^{-1}`, `ρ = cρ η^{-2} K^{-2}`,
   `B_f = ⌈cBf η^4 K^2⌉`, `B_g = ⌈cBg η^6 K^4⌉` satisfies all Part 1 bounds,
2. `𝔼[‖d_{N_K}‖^2] ≤ ε / 2` and `𝔼[‖∇ g(x_{N_K})‖^2] ≤ ε / 2`,
3. there exists a sample `ω` at which `x_{N_K}(ω)` is `(ε, ε)`-stationary, and
4. the upper- and lower-level oracle calls satisfy `K * B_f ≤ cBf cη^4 K^2 + K` and
   `K * B_g ≤ cBg cη^6 K^{7/2} + K`. -/
theorem oracleComplexity_nonasymptotic
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (x₀ : H) {cη cβ cρ cBf cBg : ℝ}
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg) :
    ∃ (Kmin : ℕ) (C_K : ℝ), 1 ≤ Kmin ∧ 0 ≤ C_K ∧
      ∀ (ε : ℝ), 0 < ε → ∀ (K : ℕ), Kmin ≤ K → C_K * ε ^ (-2 : ℝ) ≤ K →
        let ηv : ℝ := cη * (K : ℝ) ^ (-1 / 4 : ℝ)
        let βv : ℝ := cβ * ηv ^ (-3 : ℝ) * (K : ℝ) ^ (-1 : ℝ)
        let ρv : ℝ := cρ * ηv ^ (-2 : ℝ) * (K : ℝ) ^ (-2 : ℝ)
        let Bfv : ℕ := Nat.ceil (cBf * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ))
        let Bgv : ℕ := Nat.ceil (cBg * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ))
        (ηv ≤ 1 / (2 * (Lf + 2 * Lg)) ∧ βv ≤ 1 ∧ 1 ≤ Bfv ∧ 1 ≤ Bgv ∧
          cBf * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ) ≤ Bfv ∧
          cBg * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ) ≤ Bgv ∧
          (upperOracleCalls (fun _ ↦ Bfv) K : ℝ) ≤ cBf * cη ^ 4 * (K : ℝ) ^ 2 + K ∧
          (lowerOracleCalls (fun _ ↦ Bgv) K : ℝ) ≤
            cBg * cη ^ 6 * (K : ℝ) ^ (7 / 2 : ℝ) + K) ∧
        ∀ (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : ℕ → Fin Bfv → Ω → Ξ) (ζ : ℕ → Fin Bgv → Ω → Ζ)
          (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j)),
          (∀ k i, P.map (ξ k i) = μξ) → (∀ k j, P.map (ζ k j) = μζ) →
          iIndepFun (sdbgdSample ξ ζ) P →
          ∀ (N_K : Ω → Fin K), Measurable N_K →
          (∀ k : Fin K, P {ω | N_K ω = k} =
            ENNReal.ofReal ((ηv * βv) / ∑ _ ∈ Finset.range K, ηv * βv)) →
          Indep (MeasurableSpace.comap N_K inferInstance)
            (sdbgdFiltration ξ ζ hξ_meas hζ_meas K) P →
          let x := sdbgdIterates fStoc gStoc (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
            (fun _ ↦ Bfv) (fun _ ↦ Bgv) ξ ζ x₀
          (∫ ω, ‖sdbgdAnalysisDir f g (fun _ ↦ βv) (fun _ ↦ ρv) x (N_K ω) ω‖ ^ 2 ∂P ≤
              ε / 2) ∧
          (∫ ω, ‖∇ g (x (N_K ω) ω)‖ ^ 2 ∂P ≤ ε / 2) ∧
          (∃ ω : Ω, IsEpsStationary f g ε ε (x (N_K ω) ω)) := by
  have hLf := hsmooth.lf_pos
  have hLg := hsmooth.lg_pos
  obtain ⟨Cd, Cg, hCd_nn, hCg_nn, hrates⟩ := horizonDependent_rates (Ω := Ω) hprob hsmooth
    hf_meas hg_meas x₀ (a := 1 / 4) (by norm_num) (by norm_num)
    hcη hcβ hcρ hcBf hcBg
  let Kmin : ℕ := max 1 (max (Nat.ceil ((2 * (Lf + 2 * Lg) * cη) ^ 4))
    (Nat.ceil ((cβ / cη ^ 3) ^ 4)))
  let M : ℝ := 2 * max Cd Cg
  let C_K : ℝ := M ^ 2
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨Kmin, C_K, le_max_left _ _, by positivity, fun ε hε K hKmin hKε ↦ ?_⟩
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hKmin
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hL_pos : 0 < 1 / (2 * (Lf + 2 * Lg)) := by positivity
  have hK_eta : (cη / (1 / (2 * (Lf + 2 * Lg)))) ^ 4 ≤ K := by
    have heq : cη / (1 / (2 * (Lf + 2 * Lg))) = 2 * (Lf + 2 * Lg) * cη := by field_simp
    rw [heq]
    exact (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hKmin))
  have hK_beta : ((cβ / cη ^ 3) / 1) ^ 4 ≤ K := by
    rw [div_one]
    exact (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hKmin))
  let ηv : ℝ := cη * (K : ℝ) ^ (-1 / 4 : ℝ)
  let βv : ℝ := cβ * ηv ^ (-3 : ℝ) * (K : ℝ) ^ (-1 : ℝ)
  let ρv : ℝ := cρ * ηv ^ (-2 : ℝ) * (K : ℝ) ^ (-2 : ℝ)
  let Bfv : ℕ := Nat.ceil (cBf * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ))
  let Bgv : ℕ := Nat.ceil (cBg * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ))
  have hη_le : ηv ≤ 1 / (2 * (Lf + 2 * Lg)) :=
    rpow_neg_quarter_le_of_pow4_le hcη hL_pos hK1 hK_eta
  have hids := power_param_identities (a := 1 / 4) (cBf := cBf) (cBg := cBg) hcη hK_pos
    (show ηv = cη * (K : ℝ) ^ (-(1 / 4 : ℝ)) by
      dsimp only [ηv]; congr 2; norm_num)
    (rfl : βv = cβ * ηv ^ (-3 : ℝ) * (K : ℝ) ^ (-1 : ℝ))
    (rfl : ρv = cρ * ηv ^ (-2 : ℝ) * (K : ℝ) ^ (-2 : ℝ))
  have hβ_simp : βv = (cβ / cη ^ 3) * (K : ℝ) ^ (-1 / 4 : ℝ) := by
    convert hids.1 using 2; norm_num
  have hβ_le : βv ≤ 1 := by
    rw [hβ_simp]
    exact rpow_neg_quarter_le_of_pow4_le (by positivity) zero_lt_one hK1 hK_beta
  have hBf_id : cBf * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ) = cBf * cη ^ 4 * (K : ℝ) := by
    have h := hids.2.2.1
    rw [show (2 - 4 * (1 / 4 : ℝ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hBg_id : cBg * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ) =
      cBg * cη ^ 6 * (K : ℝ) ^ (5 / 2 : ℝ) := by
    have h := hids.2.2.2
    rw [show (4 - 6 * (1 / 4 : ℝ) : ℝ) = 5 / 2 by norm_num] at h
    exact h
  have hBf_pos_real : 0 < cBf * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ) := by
    rw [hBf_id]; positivity
  have hBg_pos_real : 0 < cBg * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ) := by
    rw [hBg_id]; positivity
  have hBf1 : 1 ≤ Bfv := Nat.succ_le_of_lt (Nat.ceil_pos.2 hBf_pos_real)
  have hBg1 : 1 ≤ Bgv := Nat.succ_le_of_lt (Nat.ceil_pos.2 hBg_pos_real)
  have hBf_ge : cBf * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ) ≤ Bfv := Nat.le_ceil _
  have hBg_ge : cBg * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ) ≤ Bgv := Nat.le_ceil _
  have hBf_ub : (Bfv : ℝ) ≤ cBf * cη ^ 4 * (K : ℝ) + 1 := by
    rw [← hBf_id]
    exact (Nat.ceil_lt_add_one hBf_pos_real.le).le
  have hBg_ub : (Bgv : ℝ) ≤ cBg * cη ^ 6 * (K : ℝ) ^ (5 / 2 : ℝ) + 1 := by
    rw [← hBg_id]
    exact (Nat.ceil_lt_add_one hBg_pos_real.le).le
  have hupp_calls : (upperOracleCalls (fun _ ↦ Bfv) K : ℝ) ≤ cBf * cη ^ 4 * (K : ℝ) ^ 2 + K := by
    rw [upperOracleCalls_const, Nat.cast_mul]
    have hm := mul_le_mul_of_nonneg_left hBf_ub (Nat.cast_nonneg K)
    linarith [show (K : ℝ) * (cBf * cη ^ 4 * (K : ℝ) + 1) =
      cBf * cη ^ 4 * (K : ℝ) ^ 2 + (K : ℝ) by ring]
  have hlow_calls : (lowerOracleCalls (fun _ ↦ Bgv) K : ℝ) ≤
      cBg * cη ^ 6 * (K : ℝ) ^ (7 / 2 : ℝ) + K := by
    rw [lowerOracleCalls_const, Nat.cast_mul]
    have hm := mul_le_mul_of_nonneg_left hBg_ub (Nat.cast_nonneg K)
    have hpow : (K : ℝ) * (K : ℝ) ^ (5 / 2 : ℝ) = (K : ℝ) ^ (7 / 2 : ℝ) := by
      calc
        (K : ℝ) * (K : ℝ) ^ (5 / 2 : ℝ) = (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (5 / 2 : ℝ) := by
          rw [Real.rpow_one]
        _ = (K : ℝ) ^ ((1 : ℝ) + 5 / 2) := (Real.rpow_add hK_pos _ _).symm
        _ = (K : ℝ) ^ (7 / 2 : ℝ) := by norm_num
    calc
      (K : ℝ) * (Bgv : ℝ) ≤ (K : ℝ) * (cBg * cη ^ 6 * (K : ℝ) ^ (5 / 2 : ℝ) + 1) := hm
      _ = cBg * cη ^ 6 * ((K : ℝ) * (K : ℝ) ^ (5 / 2 : ℝ)) + (K : ℝ) := by ring
      _ = cBg * cη ^ 6 * (K : ℝ) ^ (7 / 2 : ℝ) + (K : ℝ) := by rw [hpow]
  refine ⟨⟨hη_le, hβ_le, hBf1, hBg1, hBf_ge, hBg_ge, hupp_calls, hlow_calls⟩, ?_⟩
  intro P _ ξ ζ hξ_meas hζ_meas hξ_law hζ_law hindep N_K hNK hNK_law hNK_indep
  have hη_rpow : ηv = cη * (K : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [ηv]; congr 2; norm_num
  have hbd := hrates P K hK1 ηv βv ρv Bfv Bgv hη_rpow hη_le rfl hβ_le rfl hBf1 hBg1 hBf_ge
    hBg_ge ξ ζ hξ_meas hζ_meas hξ_law hζ_law hindep N_K hNK hNK_law hNK_indep
  have hK_sq : (M / ε) ^ 2 ≤ K := by
    have hinv : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε.le]; norm_cast
    rw [hinv] at hKε
    calc
      (M / ε) ^ 2 = M ^ 2 * (ε ^ 2)⁻¹ := by ring
      _ ≤ (K : ℝ) := hKε
  have hM_half : M * (K : ℝ) ^ (-1 / 2 : ℝ) ≤ ε := rpow_neg_half_le_of_sq_le hM_nn hε hK1 hK_sq
  have hCd_le : Cd * (K : ℝ) ^ (2 * (1 / 4 : ℝ) - 1) ≤ ε / 2 := by
    rw [show 2 * (1 / 4 : ℝ) - 1 = -1 / 2 by norm_num]
    have h1 : Cd ≤ M / 2 := by dsimp only [M]; linarith [le_max_left Cd Cg]
    have hmul := mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg (Nat.cast_nonneg K) (-1 / 2 : ℝ))
    linarith
  have hCg_le : Cg * (K : ℝ) ^ (-2 * (1 / 4 : ℝ)) ≤ ε / 2 := by
    rw [show -2 * (1 / 4 : ℝ) = -1 / 2 by norm_num]
    have h1 : Cg ≤ M / 2 := by dsimp only [M]; linarith [le_max_right Cd Cg]
    have hmul := mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg (Nat.cast_nonneg K) (-1 / 2 : ℝ))
    linarith
  have hdir_le : ∫ ω, ‖sdbgdAnalysisDir f g (fun _ ↦ βv) (fun _ ↦ ρv)
      (sdbgdIterates fStoc gStoc (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
        (fun _ ↦ Bfv) (fun _ ↦ Bgv) ξ ζ x₀) (N_K ω) ω‖ ^ 2 ∂P ≤ ε / 2 :=
    hbd.1.trans hCd_le
  have hgrad_le : ∫ ω, ‖∇ g (sdbgdIterates fStoc gStoc (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
      (fun _ ↦ Bfv) (fun _ ↦ Bgv) ξ ζ x₀ (N_K ω) ω)‖ ^ 2 ∂P ≤ ε / 2 :=
    hbd.2.trans hCg_le
  have hη_pos : 0 < ηv := by dsimp only [ηv]; positivity
  have hβ_pos : 0 < βv := by dsimp only [βv]; positivity
  have hρ_pos : 0 < ρv := by dsimp only [ρv]; positivity
  have hex := exists_isEpsStationary_of_integrals_le hsmooth hf_meas hg_meas
    (fun _ ↦ hβ_pos) (fun _ ↦ hρ_pos) hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hNK hdir_le hgrad_le
  exact ⟨hdir_le, hgrad_le, hex⟩

/-- **Oracle Complexity (Explicit Constructed Schedule & `IsBigO`):**
with `a = 1 / 4`, there exist explicit horizon, step-size, barrier, regularization, and
batch-size schedules `K(ε), η(ε), β(ε), ρ(ε), B_f(ε), B_g(ε)` such that:

1. for every `ε > 0`, `1 ≤ K(ε)`, the schedule satisfies the Part 1 bounds, and for any
   probability space and randomized stopping iterate `N_{K(ε)}`,
   `𝔼[‖d_{N_{K(ε)}}‖^2] ≤ ε / 2`, `𝔼[‖∇ g(x_{N_{K(ε)}})‖^2] ≤ ε / 2`,
   and there exists an `(ε, ε)`-stationary outcome `ω`;
2. `K(ε) = O(ε⁻²)`, `upperOracleCalls = O(ε⁻⁴)`, and `lowerOracleCalls = O(ε⁻⁷)` as `ε → 0⁺`. -/
theorem oracleComplexity_exists
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (x₀ : H) {cη cβ cρ cBf cBg : ℝ}
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg) :
    ∃ (K : ℝ → ℕ) (ηv βv ρv : ℝ → ℝ) (Bfv Bgv : ℝ → ℕ),
      (∀ ε : ℝ, 0 < ε →
        1 ≤ K ε ∧
        ηv ε = cη * (K ε : ℝ) ^ (-1 / 4 : ℝ) ∧
        ηv ε ≤ 1 / (2 * (Lf + 2 * Lg)) ∧
        βv ε = cβ * (ηv ε) ^ (-3 : ℝ) * (K ε : ℝ) ^ (-1 : ℝ) ∧
        βv ε ≤ 1 ∧
        ρv ε = cρ * (ηv ε) ^ (-2 : ℝ) * (K ε : ℝ) ^ (-2 : ℝ) ∧
        1 ≤ Bfv ε ∧ 1 ≤ Bgv ε ∧
        cBf * (ηv ε) ^ (4 : ℝ) * (K ε : ℝ) ^ (2 : ℝ) ≤ Bfv ε ∧
        cBg * (ηv ε) ^ (6 : ℝ) * (K ε : ℝ) ^ (4 : ℝ) ≤ Bgv ε ∧
        ∀ (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : ℕ → Fin (Bfv ε) → Ω → Ξ) (ζ : ℕ → Fin (Bgv ε) → Ω → Ζ)
          (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j)),
          (∀ k i, P.map (ξ k i) = μξ) → (∀ k j, P.map (ζ k j) = μζ) →
          iIndepFun (sdbgdSample ξ ζ) P →
          ∀ (N_K : Ω → Fin (K ε)), Measurable N_K →
          (∀ k : Fin (K ε), P {ω | N_K ω = k} =
            ENNReal.ofReal ((ηv ε * βv ε) / ∑ _ ∈ Finset.range (K ε), ηv ε * βv ε)) →
          Indep (MeasurableSpace.comap N_K inferInstance)
            (sdbgdFiltration ξ ζ hξ_meas hζ_meas (K ε)) P →
          let x := sdbgdIterates fStoc gStoc (fun _ ↦ ηv ε) (fun _ ↦ βv ε) (fun _ ↦ ρv ε)
            (fun _ ↦ Bfv ε) (fun _ ↦ Bgv ε) ξ ζ x₀
          (∫ ω, ‖sdbgdAnalysisDir f g (fun _ ↦ βv ε) (fun _ ↦ ρv ε) x (N_K ω) ω‖ ^ 2 ∂P ≤
              ε / 2) ∧
          (∫ ω, ‖∇ g (x (N_K ω) ω)‖ ^ 2 ∂P ≤ ε / 2) ∧
          (∃ ω : Ω, IsEpsStationary f g ε ε (x (N_K ω) ω))) ∧
      ((fun ε : ℝ ↦ (K ε : ℝ)) =O[𝓝[>] 0] fun ε : ℝ ↦ ε ^ (-2 : ℝ)) ∧
      ((fun ε : ℝ ↦ (upperOracleCalls (fun _ ↦ Bfv ε) (K ε) : ℝ)) =O[𝓝[>] 0]
        fun ε : ℝ ↦ ε ^ (-4 : ℝ)) ∧
      ((fun ε : ℝ ↦ (lowerOracleCalls (fun _ ↦ Bgv ε) (K ε) : ℝ)) =O[𝓝[>] 0]
        fun ε : ℝ ↦ ε ^ (-7 : ℝ)) := by
  obtain ⟨Kmin, C_K, hKmin1, hCK_nn, hnon⟩ :=
    oracleComplexity_nonasymptotic (Ω := Ω) hprob hsmooth hf_meas hg_meas
      x₀ hcη hcβ hcρ hcBf hcBg
  let K : ℝ → ℕ := fun ε ↦ max Kmin (Nat.ceil (C_K * ε ^ (-2 : ℝ)))
  let ηv : ℝ → ℝ := fun ε ↦ cη * (K ε : ℝ) ^ (-1 / 4 : ℝ)
  let βv : ℝ → ℝ := fun ε ↦ cβ * (ηv ε) ^ (-3 : ℝ) * (K ε : ℝ) ^ (-1 : ℝ)
  let ρv : ℝ → ℝ := fun ε ↦ cρ * (ηv ε) ^ (-2 : ℝ) * (K ε : ℝ) ^ (-2 : ℝ)
  let Bfv : ℝ → ℕ := fun ε ↦ Nat.ceil (cBf * (ηv ε) ^ (4 : ℝ) * (K ε : ℝ) ^ (2 : ℝ))
  let Bgv : ℝ → ℕ := fun ε ↦ Nat.ceil (cBg * (ηv ε) ^ (6 : ℝ) * (K ε : ℝ) ^ (4 : ℝ))
  refine ⟨K, ηv, βv, ρv, Bfv, Bgv, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hK_ge : Kmin ≤ K ε := le_max_left _ _
    have hK_le : C_K * ε ^ (-2 : ℝ) ≤ K ε :=
      (Nat.le_ceil (C_K * ε ^ (-2 : ℝ))).trans (Nat.cast_le.2 (le_max_right _ _))
    obtain ⟨⟨hη_le, hβ_le, hBf1, hBg1, hBf_ge, hBg_ge, _, _⟩, hprob_bd⟩ :=
      hnon ε hε (K ε) hK_ge hK_le
    exact ⟨hKmin1.trans hK_ge, rfl, hη_le, rfl, hβ_le, rfl, hBf1, hBg1, hBf_ge, hBg_ge, hprob_bd⟩
  · refine IsBigO.of_bound ((Kmin : ℝ) + C_K + 1) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε ⟨hε0, hε1⟩
    have h1_le : (1 : ℝ) ≤ ε ^ (-2 : ℝ) := by
      have hpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε0.le]; norm_cast
      rw [hpow]
      exact (one_le_inv₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    have hK_ub : (K ε : ℝ) ≤ (Kmin : ℝ) + C_K * ε ^ (-2 : ℝ) + 1 := by
      have hceil : (Nat.ceil (C_K * ε ^ (-2 : ℝ)) : ℝ) ≤ C_K * ε ^ (-2 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      dsimp only [K]
      rw [Nat.cast_max]
      exact max_le (by linarith [show 0 ≤ C_K * ε ^ (-2 : ℝ) by positivity]) (by linarith)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _)]
    nlinarith [hK_ub, h1_le, hKmin1]
  · let C_Ku : ℝ := (Kmin : ℝ) + C_K + 1
    refine IsBigO.of_bound (cBf * cη ^ 4 * C_Ku ^ 2 + C_Ku) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε ⟨hε0, hε1⟩
    have h1_le : (1 : ℝ) ≤ ε ^ (-2 : ℝ) := by
      have hpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε0.le]; norm_cast
      rw [hpow]
      exact (one_le_inv₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    have hε4_eq : ε ^ (-4 : ℝ) = (ε ^ (-2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (ε ^ (-2 : ℝ)) 2, ← Real.rpow_mul hε0.le]; norm_num
    have h_sq_le4 : ε ^ (-2 : ℝ) ≤ ε ^ (-4 : ℝ) := by
      rw [hε4_eq]; exact le_self_pow₀ h1_le (by norm_num)
    have hK_ub : (K ε : ℝ) ≤ C_Ku * ε ^ (-2 : ℝ) := by
      have hceil : (Nat.ceil (C_K * ε ^ (-2 : ℝ)) : ℝ) ≤ C_K * ε ^ (-2 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      dsimp only [K, C_Ku]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · nlinarith [show (0 : ℝ) ≤ C_K by positivity]
      · nlinarith [show (0 : ℝ) ≤ (Kmin : ℝ) by positivity]
    have hK_ge : Kmin ≤ K ε := le_max_left _ _
    have hK_le : C_K * ε ^ (-2 : ℝ) ≤ K ε :=
      (Nat.le_ceil (C_K * ε ^ (-2 : ℝ))).trans (Nat.cast_le.2 (le_max_right _ _))
    have hupp := (hnon ε hε0 (K ε) hK_ge hK_le).1.2.2.2.2.2.2.1
    have hKsq : (K ε : ℝ) ^ 2 ≤ C_Ku ^ 2 * ε ^ (-4 : ℝ) := by
      rw [hε4_eq, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hK_ub 2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _)]
    calc
      (upperOracleCalls (fun _ ↦ Bfv ε) (K ε) : ℝ)
          ≤ cBf * cη ^ 4 * (K ε : ℝ) ^ 2 + (K ε : ℝ) := hupp
      _ ≤ cBf * cη ^ 4 * (C_Ku ^ 2 * ε ^ (-4 : ℝ)) + C_Ku * ε ^ (-2 : ℝ) := by
          gcongr
      _ ≤ cBf * cη ^ 4 * (C_Ku ^ 2 * ε ^ (-4 : ℝ)) + C_Ku * ε ^ (-4 : ℝ) := by
          gcongr
      _ = (cBf * cη ^ 4 * C_Ku ^ 2 + C_Ku) * ε ^ (-4 : ℝ) := by ring
  · let C_Ku : ℝ := (Kmin : ℝ) + C_K + 1
    refine IsBigO.of_bound (cBg * cη ^ 6 * C_Ku ^ (7 / 2 : ℝ) + C_Ku) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε ⟨hε0, hε1⟩
    have h1_le : (1 : ℝ) ≤ ε ^ (-2 : ℝ) := by
      have hpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε0.le]; norm_cast
      rw [hpow]
      exact (one_le_inv₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    have hε7_eq : ε ^ (-7 : ℝ) = (ε ^ (-2 : ℝ)) ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_mul hε0.le]; norm_num
    have hK_ub : (K ε : ℝ) ≤ C_Ku * ε ^ (-2 : ℝ) := by
      have hceil : (Nat.ceil (C_K * ε ^ (-2 : ℝ)) : ℝ) ≤ C_K * ε ^ (-2 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      dsimp only [K, C_Ku]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · nlinarith [show (0 : ℝ) ≤ C_K by positivity]
      · nlinarith [show (0 : ℝ) ≤ (Kmin : ℝ) by positivity]
    have h_le7 : ε ^ (-2 : ℝ) ≤ ε ^ (-7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by norm_num)
    have hCKu_nn : 0 ≤ C_Ku := by positivity
    have hKrpow : (K ε : ℝ) ^ (7 / 2 : ℝ) ≤ C_Ku ^ (7 / 2 : ℝ) * ε ^ (-7 : ℝ) := by
      rw [hε7_eq, ← Real.mul_rpow hCKu_nn (Real.rpow_nonneg hε0.le _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hK_ub (by norm_num)
    have hK_ge : Kmin ≤ K ε := le_max_left _ _
    have hK_le : C_K * ε ^ (-2 : ℝ) ≤ K ε :=
      (Nat.le_ceil (C_K * ε ^ (-2 : ℝ))).trans (Nat.cast_le.2 (le_max_right _ _))
    have hlow := (hnon ε hε0 (K ε) hK_ge hK_le).1.2.2.2.2.2.2.2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _)]
    calc
      (lowerOracleCalls (fun _ ↦ Bgv ε) (K ε) : ℝ)
          ≤ cBg * cη ^ 6 * (K ε : ℝ) ^ (7 / 2 : ℝ) + (K ε : ℝ) := hlow
      _ ≤ cBg * cη ^ 6 * (C_Ku ^ (7 / 2 : ℝ) * ε ^ (-7 : ℝ)) + C_Ku * ε ^ (-2 : ℝ) := by
          gcongr
      _ ≤ cBg * cη ^ 6 * (C_Ku ^ (7 / 2 : ℝ) * ε ^ (-7 : ℝ)) + C_Ku * ε ^ (-7 : ℝ) := by
          gcongr
      _ = (cBg * cη ^ 6 * C_Ku ^ (7 / 2 : ℝ) + C_Ku) * ε ^ (-7 : ℝ) := by ring

/-- **Oracle Complexity (General `IsBigO` Schedule Transfer):**
for any horizon-dependent schedule `(K(ε), η(ε), B_f(ε), B_g(ε))` satisfying `K(ε) = O(ε⁻²)`,
`η(ε) = cη K(ε)^{-1/4}`, `B_f(ε) ≤ C_f η(ε)^4 K(ε)^2 + 1`, and
`B_g(ε) ≤ C_g η(ε)^6 K(ε)^4 + 1` eventually as `ε → 0⁺`, the cumulative upper- and
lower-level stochastic oracle call counts satisfy `K(ε) B_f(ε) = O(ε⁻⁴)` and
`K(ε) B_g(ε) = O(ε⁻⁷)` as `ε → 𝓝[>] 0`. -/
theorem oracleComplexity_schedule_isBigO
    {K Bfv Bgv : ℝ → ℕ} {ηv : ℝ → ℝ} {cη Cf Cg : ℝ}
    (hcη : 0 < cη) (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hK_bigO : (fun ε : ℝ ↦ (K ε : ℝ)) =O[𝓝[>] 0] fun ε : ℝ ↦ ε ^ (-2 : ℝ))
    (hsched : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 ≤ K ε ∧
      ηv ε = cη * (K ε : ℝ) ^ (-1 / 4 : ℝ) ∧
      (Bfv ε : ℝ) ≤ Cf * (ηv ε) ^ (4 : ℝ) * (K ε : ℝ) ^ (2 : ℝ) + 1 ∧
      (Bgv ε : ℝ) ≤ Cg * (ηv ε) ^ (6 : ℝ) * (K ε : ℝ) ^ (4 : ℝ) + 1) :
    ((fun ε : ℝ ↦ (upperOracleCalls (fun _ ↦ Bfv ε) (K ε) : ℝ)) =O[𝓝[>] 0]
        fun ε : ℝ ↦ ε ^ (-4 : ℝ)) ∧
      ((fun ε : ℝ ↦ (lowerOracleCalls (fun _ ↦ Bgv ε) (K ε) : ℝ)) =O[𝓝[>] 0]
        fun ε : ℝ ↦ ε ^ (-7 : ℝ)) := by
  obtain ⟨CK, hCK_pos, hCK⟩ := hK_bigO.exists_pos
  have hCK_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (K ε : ℝ) ≤ CK * ε ^ (-2 : ℝ) := by
    filter_upwards [hCK.bound, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε ⟨hε0, _⟩
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _)] at hε
  refine ⟨IsBigO.of_bound (Cf * cη ^ 4 * CK ^ 2 + CK) ?_,
    IsBigO.of_bound (Cg * cη ^ 6 * CK ^ (7 / 2 : ℝ) + CK) ?_⟩
  · filter_upwards [hsched, hCK_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with
        ε ⟨hK1, hη_eq, hBf_le, _⟩ hKub ⟨hε0, hε1⟩
    have hK_pos : (0 : ℝ) < K ε := Nat.cast_pos.2 (by omega)
    have hids := power_param_identities (a := 1 / 4) (cβ := 1) (cρ := 1)
      (cBf := Cf) (cBg := Cg) hcη hK_pos
      (show ηv ε = cη * (K ε : ℝ) ^ (-(1 / 4 : ℝ)) by rw [hη_eq]; congr 2; norm_num)
      rfl rfl
    have hBf_id : Cf * (ηv ε) ^ (4 : ℝ) * (K ε : ℝ) ^ (2 : ℝ) = Cf * cη ^ 4 * (K ε : ℝ) := by
      have h := hids.2.2.1
      rw [show (2 - 4 * (1 / 4 : ℝ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hε4_eq : ε ^ (-4 : ℝ) = (ε ^ (-2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (ε ^ (-2 : ℝ)) 2, ← Real.rpow_mul hε0.le]; norm_num
    have h1_le : (1 : ℝ) ≤ ε ^ (-2 : ℝ) := by
      have hpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε0.le]; norm_cast
      rw [hpow]
      exact (one_le_inv₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    have h_le4 : ε ^ (-2 : ℝ) ≤ ε ^ (-4 : ℝ) := by
      rw [hε4_eq]; exact le_self_pow₀ h1_le (by norm_num)
    have hKsq : (K ε : ℝ) ^ 2 ≤ CK ^ 2 * ε ^ (-4 : ℝ) := by
      rw [hε4_eq, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hKub 2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _), upperOracleCalls_const, Nat.cast_mul]
    have hm := mul_le_mul_of_nonneg_left (hBf_le.trans_eq (by rw [hBf_id])) (Nat.cast_nonneg (K ε))
    calc
      (K ε : ℝ) * (Bfv ε : ℝ)
          ≤ (K ε : ℝ) * (Cf * cη ^ 4 * (K ε : ℝ) + 1) := hm
      _ = Cf * cη ^ 4 * (K ε : ℝ) ^ 2 + (K ε : ℝ) := by ring
      _ ≤ Cf * cη ^ 4 * (CK ^ 2 * ε ^ (-4 : ℝ)) + CK * ε ^ (-2 : ℝ) := by gcongr
      _ ≤ Cf * cη ^ 4 * (CK ^ 2 * ε ^ (-4 : ℝ)) + CK * ε ^ (-4 : ℝ) := by gcongr
      _ = (Cf * cη ^ 4 * CK ^ 2 + CK) * ε ^ (-4 : ℝ) := by ring
  · filter_upwards [hsched, hCK_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with
        ε ⟨hK1, hη_eq, _, hBg_le⟩ hKub ⟨hε0, hε1⟩
    have hK_pos : (0 : ℝ) < K ε := Nat.cast_pos.2 (by omega)
    have hids := power_param_identities (a := 1 / 4) (cβ := 1) (cρ := 1)
      (cBf := Cf) (cBg := Cg) hcη hK_pos
      (show ηv ε = cη * (K ε : ℝ) ^ (-(1 / 4 : ℝ)) by rw [hη_eq]; congr 2; norm_num)
      rfl rfl
    have hBg_id : Cg * (ηv ε) ^ (6 : ℝ) * (K ε : ℝ) ^ (4 : ℝ) =
        Cg * cη ^ 6 * (K ε : ℝ) ^ (5 / 2 : ℝ) := by
      have h := hids.2.2.2
      rw [show (4 - 6 * (1 / 4 : ℝ) : ℝ) = 5 / 2 by norm_num] at h
      exact h
    have hε7_eq : ε ^ (-7 : ℝ) = (ε ^ (-2 : ℝ)) ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_mul hε0.le]; norm_num
    have h_le7 : ε ^ (-2 : ℝ) ≤ ε ^ (-7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by norm_num)
    have hKrpow : (K ε : ℝ) ^ (7 / 2 : ℝ) ≤ CK ^ (7 / 2 : ℝ) * ε ^ (-7 : ℝ) := by
      rw [hε7_eq, ← Real.mul_rpow hCK_pos.le (Real.rpow_nonneg hε0.le _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hKub (by norm_num)
    have hpowK : (K ε : ℝ) * (K ε : ℝ) ^ (5 / 2 : ℝ) = (K ε : ℝ) ^ (7 / 2 : ℝ) := by
      calc
        (K ε : ℝ) * (K ε : ℝ) ^ (5 / 2 : ℝ) = (K ε : ℝ) ^ (1 : ℝ) * (K ε : ℝ) ^ (5 / 2 : ℝ) := by
          rw [Real.rpow_one]
        _ = (K ε : ℝ) ^ ((1 : ℝ) + 5 / 2) := (Real.rpow_add hK_pos _ _).symm
        _ = (K ε : ℝ) ^ (7 / 2 : ℝ) := by norm_num
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _), lowerOracleCalls_const, Nat.cast_mul]
    have hm := mul_le_mul_of_nonneg_left (hBg_le.trans_eq (by rw [hBg_id])) (Nat.cast_nonneg (K ε))
    calc
      (K ε : ℝ) * (Bgv ε : ℝ)
          ≤ (K ε : ℝ) * (Cg * cη ^ 6 * (K ε : ℝ) ^ (5 / 2 : ℝ) + 1) := hm
      _ = Cg * cη ^ 6 * ((K ε : ℝ) * (K ε : ℝ) ^ (5 / 2 : ℝ)) + (K ε : ℝ) := by ring
      _ = Cg * cη ^ 6 * (K ε : ℝ) ^ (7 / 2 : ℝ) + (K ε : ℝ) := by rw [hpowK]
      _ ≤ Cg * cη ^ 6 * (CK ^ (7 / 2 : ℝ) * ε ^ (-7 : ℝ)) + CK * ε ^ (-2 : ℝ) := by gcongr
      _ ≤ Cg * cη ^ 6 * (CK ^ (7 / 2 : ℝ) * ε ^ (-7 : ℝ)) + CK * ε ^ (-7 : ℝ) := by gcongr
      _ = (Cg * cη ^ 6 * CK ^ (7 / 2 : ℝ) + CK) * ε ^ (-7 : ℝ) := by ring

end OracleComplexity

end Papers.arxiv_2609_06580

end
