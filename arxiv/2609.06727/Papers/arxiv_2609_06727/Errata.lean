module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06727.RiemannAsymptotics
public import Papers.arxiv_2609_06727.StochasticModel

import PaperLib.Statistics.TimeSeries.WhiteNoise
import Mathlib.Probability.Independence.Integration

/-!
# Source Statement Counterexamples and Sharp Repaired Formulations

This module formalizes counterexamples on genuine probability-space and trigonometric-symbol
carriers together with the corresponding sharp repaired statements for two source items in
`manu.tex` (`arXiv:2609.06727v1`), verified under standard Lean
axioms:

1. **Boundary variance scaled-sum display (Lemma A.3)**: Under
   Assumption 2.1 alone, an over-differenced short-range-dependent error process
   can have positive variance `ρ(0) > 0` while its spectral density vanishes at frequency zero
   (`f(0) = 0`). In that case, the finite-sample variance spectral sum at `d = 1 / 2` is strictly
   positive for every `n ≥ 2`, whereas `(f(0) / (π ν_n)) (1 + r_n)` vanishes identically, so no
   sequence `r_n → 0` satisfies the printed multiplicative `(1 + o(1))` equality. Both sharp
   repairs hold: adding `0 < f(0)` (matching Theorem 3.1) restores the multiplicative
   `(1 + o(1))` limit, while the unguarded hypotheses unconditionally yield the additive
   `o(ν_n⁻¹)` limit `(ν_n / n) ∑_j f(x_j) / (1 + ν_n √s(x_j))² → f(0) / π`.
2. **Intermediate symbol combination display in Lemma B.4**: In the
   finite-rank comparison step for `d = ℓ + β` (`ℓ ∈ ℕ`, `0 < β ≤ 1`), omitting the integer-order
   factor `s(p)^ℓ` on the first term leaves `(1 - β) s(p)^β + β s(p)^{β - 1} s(p)^{ℓ + 1}`, which
   differs from `s(p)^d` whenever `ℓ ≥ 1` and `s(p) ≠ 1` (shown at `ℓ = 1`, `β = 1 / 2`,
   `d = 3 / 2`, `p = π / 2`). Restoring the factor `s(p)^ℓ` yields the exact identity for all
   `ℓ : ℕ`, `β : ℝ`, and `p ∈ (0, π)`.

## Main declarations

- `Papers.arxiv_2609_06727.lemma_boundary_scaled_sums_unguarded_counterexample`: probability
  space and first-differenced Rademacher error process satisfying `AssumptionMain` at `d = 1 / 2`
  with `ν_n = √n → ∞`, `ν_n / n → 0`, and `f(0) = 0`, refuting the unguarded multiplicative
  variance display of Lemma A.3.
- `Papers.arxiv_2609_06727.lemma_boundary_scaled_sums_repaired_mul`: sharp multiplicative
  `(1 + o(1))` boundary variance and bias limits under `AssumptionMain` and `0 < f(0)`.
- `Papers.arxiv_2609_06727.lemma_boundary_scaled_sums_repaired_add`: unconditional additive
  `(ν_n / n)` boundary variance limit together with the multiplicative bias limit under
  `AssumptionMain` without assuming `0 < f(0)`.
- `Papers.arxiv_2609_06727.trace_approx_proof_display_counterexample`: explicit witness
  (`ℓ = 1`, `β = 1 / 2`, `d = 3 / 2`, `p = π / 2`) refuting the unmultiplied intermediate symbol
  identity in the proof of Lemma B.4.
- `Papers.arxiv_2609_06727.trace_approx_proof_display_repaired`: repaired algebraic identity
  `(1 - β) s(p)^β s(p)^ℓ + β s(p)^{β - 1} s(p)^{ℓ + 1} = s(p)^{ℓ + β}` on `(0, π)`.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`):
- Lemma A.3 (`manu.tex` L1606--1620), Assumption 2.1, and Theorem 3.1.
- Proof of Lemma B.4 (`manu.tex` L1978--1984 and L2005--2012).
- See `README.md#formalization-notes` for full mathematical context and location notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Real Topology

/-! ### 1. Boundary Scaled-Sum Counterexample and Sharp Repairs -/

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  exact hpow.congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm

private lemma tendsto_sqrt_natCast_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  conv_rhs => rw [← mul_div_mul_right (Real.sqrt (n : ℝ)) (n : ℝ) hsq_pos.ne']
  rw [Real.mul_self_sqrt hn_pos.le]
  field_simp [hn_pos.ne', hsq_pos.ne']

private lemma spectralDensity_eq_symbolS_of_first_diff_autocov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β)
    (h0 : autocovariance ε P 0 = 2) (h1 : autocovariance ε P 1 = -1)
    (h2 : ∀ h : ℤ, 2 ≤ h.natAbs → autocovariance ε P h = 0) (u : ℝ) :
    spectralDensity ε P u = symbolS u := by
  rw [spectralDensity_eq_add_two_tsum_cos hA u, h0, symbolS_def]
  have hterm : ∀ h : ℕ,
      autocovariance ε P ((h : ℤ) + 1) * Real.cos (((h : ℕ) + 1 : ℝ) * u) =
        if h = 0 then -Real.cos u else 0 := fun h ↦ by
    rcases h with _ | k
    · simp only [Nat.cast_zero, zero_add, h1, one_mul, neg_one_mul, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (Nat.succ_ne_zero k hc).elim,
        h2 (((k + 1 : ℕ) : ℤ) + 1) (by omega), zero_mul]
  simp_rw [hterm]
  rw [tsum_ite_eq]
  ring

private lemma scaled_rademacher_snd_props {n : ℕ} (hn : 2 ≤ n) :
    let μ₁ : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    let P : Measure ((ℤ → Bool) × (ℤ → Bool)) := μ₁.prod μ₁
    let γn : Fin n → (ℤ → Bool) × (ℤ → Bool) → ℝ := fun t ω ↦
      Real.sqrt (sigmaGammaSq (1 / 2) 1 n) * rademacherCoordProcess (t : ℤ) ω.2
    (∀ t : Fin n, Measurable (γn t)) ∧
      (∀ t : Fin n, MemLp (γn t) 2 P) ∧
      (∀ t : Fin n, ∫ ω, γn t ω ∂P = 0) ∧
      (∀ t : Fin n, Var[γn t; P] = sigmaGammaSq (1 / 2) 1 n) ∧
      iIndepFun γn P ∧
      (∀ s t : Fin n, Measure.map (γn s) P = Measure.map (γn t) P) := by
  intro μ₁ P γn
  let c := Real.sqrt (sigmaGammaSq (1 / 2) 1 n)
  have hc_sq : c ^ 2 = sigmaGammaSq (1 / 2) 1 n :=
    Real.sq_sqrt (sigmaGammaSq_pos (1 / 2) one_pos hn).le
  have hwn := isWhiteNoise_rademacherCoordProcess
  have hmp_snd : MeasurePreserving (Prod.snd : (ℤ → Bool) × (ℤ → Bool) → (ℤ → Bool)) P μ₁ :=
    MeasureTheory.measurePreserving_snd
  have hφ : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
  have hrad_meas : ∀ t : ℤ, Measurable (rademacherCoordProcess t) := fun t ↦ by
    rw [rademacherCoordProcess_def]; exact hφ.comp (measurable_pi_apply t)
  have hγ_m : ∀ t : Fin n, Measurable (γn t) := fun t ↦
    ((hrad_meas (t : ℤ)).comp measurable_snd).const_mul c
  have hγ_L2 : ∀ t : Fin n, MemLp (γn t) 2 P := fun t ↦
    ((hwn.memLp (t : ℤ)).comp_measurePreserving hmp_snd).const_mul c
  have hγ_mean : ∀ t : Fin n, ∫ ω, γn t ω ∂P = 0 := fun t ↦ by
    have hsnd : (∫ ω, rademacherCoordProcess (t : ℤ) ω.2 ∂P) =
        ∫ x, rademacherCoordProcess (t : ℤ) x ∂μ₁ := by
      rw [← hmp_snd.map_eq,
        integral_map measurable_snd.aemeasurable (hrad_meas (t : ℤ)).aestronglyMeasurable]
    change ∫ ω, c * rademacherCoordProcess (t : ℤ) ω.2 ∂P = 0
    rw [integral_const_mul, hsnd, hwn.integral_eq_zero (t : ℤ), mul_zero]
  have hγ_var : ∀ t : Fin n, Var[γn t; P] = sigmaGammaSq (1 / 2) 1 n := fun t ↦ by
    rw [variance_of_integral_eq_zero (hγ_L2 t).aemeasurable (hγ_mean t)]
    have hsq : ∀ ω : (ℤ → Bool) × (ℤ → Bool), (γn t ω) ^ 2 = sigmaGammaSq (1 / 2) 1 n :=
      fun ω ↦ by
        change (c * rademacherCoordProcess (t : ℤ) ω.2) ^ 2 = _
        rw [mul_pow, hc_sq, rademacherCoordProcess_apply]
        cases ω.2 (t : ℤ) <;> norm_num
    simp_rw [hsq]
    simp only [integral_const, probReal_univ, one_smul]
  let ψ : Bool → ℝ := fun b ↦ c * (if b then 1 else -1)
  have hψ : Measurable ψ := hφ.const_mul c
  have hγ_indep : iIndepFun γn P := by
    have hi_fin : iIndepFun (fun (t : Fin n) (ω₂ : ℤ → Bool) ↦ ψ (ω₂ (t : ℤ))) μ₁ :=
      (iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure)
        (X := fun _ : ℤ ↦ ψ) (fun _ ↦ hψ)).precomp
        (fun _ _ hab ↦ Fin.ext (Int.ofNat.inj hab))
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi_fin ⊢
    intro S sets hsets
    have hγ_eq : ∀ i : Fin n, γn i = (fun ω₂ : ℤ → Bool ↦ ψ (ω₂ (i : ℤ))) ∘ Prod.snd :=
      fun i ↦ by
        ext ω; dsimp only [γn, ψ, c, Function.comp_apply]; rw [rademacherCoordProcess_apply]
    have hpre : ∀ i ∈ S,
        γn i ⁻¹' sets i = Prod.snd ⁻¹' ((fun ω₂ : ℤ → Bool ↦ ψ (ω₂ (i : ℤ))) ⁻¹' sets i) :=
      fun i _ ↦ by rw [hγ_eq i, Set.preimage_comp]
    have hinter : (⋂ i ∈ S, γn i ⁻¹' sets i) =
        Prod.snd ⁻¹' (⋂ i ∈ S, (fun ω₂ : ℤ → Bool ↦ ψ (ω₂ (i : ℤ))) ⁻¹' sets i) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      exact forall₂_congr fun i _ ↦ by simp only [hγ_eq i, Function.comp_apply]
    have hm_set : ∀ i ∈ S, MeasurableSet ((fun ω₂ : ℤ → Bool ↦ ψ (ω₂ (i : ℤ))) ⁻¹' sets i) :=
      fun i hi ↦ (hψ.comp (measurable_pi_apply (i : ℤ))) (hsets i hi)
    have hm_inter : MeasurableSet (⋂ i ∈ S, (fun ω₂ : ℤ → Bool ↦ ψ (ω₂ (i : ℤ))) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet hm_set
    rw [hinter, hmp_snd.measure_preimage hm_inter.nullMeasurableSet, hi_fin S hsets]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hpre i hi, hmp_snd.measure_preimage (hm_set i hi).nullMeasurableSet]
  have hγ_id : ∀ s t : Fin n, Measure.map (γn s) P = Measure.map (γn t) P := fun s t ↦ by
    have hmap : ∀ u : Fin n, Measure.map (γn u) P = Measure.map ψ fairCoinMeasure := fun u ↦ by
      let ev : (ℤ → Bool) → Bool := Function.eval (u : ℤ)
      have hev : Measurable ev := measurable_pi_apply (u : ℤ)
      have heq : γn u = (ψ ∘ ev) ∘ Prod.snd := by
        ext ω; dsimp only [γn, ψ, ev, c, Function.comp_apply]; rw [rademacherCoordProcess_apply]
      rw [heq, ← Measure.map_map (hψ.comp hev) measurable_snd, hmp_snd.map_eq,
        ← Measure.map_map hψ hev]
      have : ∀ i : ℤ, IsProbabilityMeasure (Function.const ℤ fairCoinMeasure i) :=
        fun _ ↦ by dsimp only [Function.const_apply]; infer_instance
      have heval := Measure.infinitePi_map_eval (Function.const ℤ fairCoinMeasure) (u : ℤ)
      dsimp only [ev, μ₁]; rw [heval, Function.const_apply]
    rw [hmap s, hmap t]
  exact ⟨hγ_m, hγ_L2, hγ_mean, hγ_var, hγ_indep, hγ_id⟩

/-- Counterexample to the unguarded multiplicative variance display in
Lemma A.3: on the product fair-coin space carrying the
first-differenced Rademacher error process `ε_t = r_t - r_{t - 1}`, i.i.d. Rademacher-scaled
innovations `γ` of variance `sigmaGammaSq (1 / 2) 1 n`, `β = 0`, and `ν_n = √n`, all stated
hypotheses of Lemma A.3 hold (`AssumptionMain` at `d = 1 / 2`,
`ν_n → ∞`, and `ν_n / n → 0`), yet `f(0) = 0` while the normalized variance sum is strictly
positive for every `n ≥ 2`, refuting `(1 / n) ∑_j f(x_j) / (1 + ν_n √s(x_j))² =
(f(0) / (π ν_n)) (1 + r_n)` for every `r_n → 0`. -/
theorem lemma_boundary_scaled_sums_unguarded_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ε : ℤ → Ω → ℝ) (γ : (n : ℕ) → Fin n → Ω → ℝ)
      (β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ)
      (ν : ℕ → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      AssumptionMain P ε (1 / 2) 1 γ β ∧
      Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) Filter.atTop (nhds 0) ∧
      spectralDensity ε P 0 = 0 ∧
      (∀ n : ℕ, 2 ≤ n →
        0 < (1 / (n : ℝ)) *
          ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
            (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2) ∧
      ¬ ∃ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          (1 / (n : ℝ)) *
            ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
              (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2 =
            (spectralDensity ε P 0 / (Real.pi * ν n)) * (1 + r n) := by
  let Ω₁ := ℤ → Bool
  let μ₁ : Measure Ω₁ := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let Ω := Ω₁ × Ω₁
  let P : Measure Ω := μ₁.prod μ₁
  let X : ℤ → Ω₁ → ℝ := fun t x ↦ rademacherCoordProcess t x - rademacherCoordProcess (t - 1) x
  let ε : ℤ → Ω → ℝ := fun t ω ↦
    rademacherCoordProcess t ω.1 - rademacherCoordProcess (t - 1) ω.1
  let γ : (n : ℕ) → Fin n → Ω → ℝ := fun n t ω ↦
    Real.sqrt (sigmaGammaSq (1 / 2) 1 n) * rademacherCoordProcess (t : ℤ) ω.2
  let β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ := 0
  let ν : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ)
  have hwn := isWhiteNoise_rademacherCoordProcess
  have hX_stat : IsWeaklyStationary X μ₁ := hwn.isWeaklyStationary_sub_lag_one
  have hmp_fst : MeasurePreserving (Prod.fst : Ω → Ω₁) P μ₁ := measurePreserving_fst
  have hmp_snd : MeasurePreserving (Prod.snd : Ω → Ω₁) P μ₁ := MeasureTheory.measurePreserving_snd
  have hint_fst : ∀ {f : Ω₁ → ℝ}, Measurable f → (∫ ω, f ω.1 ∂P) = ∫ x, f x ∂μ₁ := fun hf ↦ by
    rw [← hmp_fst.map_eq, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have hrad_meas : ∀ t : ℤ, Measurable (rademacherCoordProcess t) := fun t ↦ by
    rw [rademacherCoordProcess_def]
    exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply t)
  have hX_meas : ∀ t : ℤ, Measurable (X t) := fun t ↦ (hrad_meas t).sub (hrad_meas (t - 1))
  have hε_meas : ∀ t : ℤ, Measurable (ε t) := fun t ↦ (hX_meas t).comp measurable_fst
  have hε_L2 : ∀ t : ℤ, MemLp (ε t) 2 P :=
    fun t ↦ (hX_stat.memLp t).comp_measurePreserving hmp_fst
  have hcov_fst : ∀ t s : ℤ, cov[ε t, ε s; P] = cov[X t, X s; μ₁] := fun t s ↦ by
    rw [covariance_eq_sub (hε_L2 t) (hε_L2 s),
      covariance_eq_sub (hX_stat.memLp t) (hX_stat.memLp s)]
    have hprod : (∫ ω, (ε t * ε s) ω ∂P) = ∫ x, (X t * X s) x ∂μ₁ :=
      hint_fst (f := fun x ↦ X t x * X s x) ((hX_meas t).mul (hX_meas s))
    rw [hprod, hint_fst (hX_meas t), hint_fst (hX_meas s)]
  have hauto_eq : ∀ h : ℤ, autocovariance ε P h = autocovariance X μ₁ h :=
    fun h ↦ by simp only [autocovariance_apply, hcov_fst]
  have hε_mean : ∀ t : ℤ, ∫ ω, ε t ω ∂P = 0 := fun t ↦ by
    rw [hint_fst (hX_meas t)]
    dsimp only [X]
    rw [integral_sub ((hwn.memLp t).integrable one_le_two)
      ((hwn.memLp (t - 1)).integrable one_le_two),
      hwn.integral_eq_zero t, hwn.integral_eq_zero (t - 1), sub_self]
  have hstat : IsWeaklyStationary ε P := by
    rw [isWeaklyStationary_iff]
    refine ⟨hε_L2, fun t ↦ by rw [hε_mean t, hε_mean 0], fun t s ↦ ?_⟩
    rw [hcov_fst, hcov_fst, hX_stat.cov_eq]
  have hauto0 : autocovariance ε P 0 = 2 := by
    rw [hauto_eq 0, hwn.autocovariance_sub_lag_one_zero, mul_one]
  have hauto1 : autocovariance ε P 1 = -1 := by
    rw [hauto_eq 1, hwn.autocovariance_sub_lag_one_one]
  have hauto_ge2 : ∀ h : ℤ, 2 ≤ h.natAbs → autocovariance ε P h = 0 := fun h hh ↦ by
    rw [hauto_eq h, hwn.autocovariance_sub_lag_one_of_two_le_natAbs hh]
  have hdecay : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h : ℕ, 1 ≤ h → |autocovariance ε P (h : ℤ)| ≤ C * (h : ℝ) ^ (-2 - δ) := by
    refine ⟨1, one_pos, 1, one_pos, fun h hh ↦ ?_⟩
    rcases eq_or_lt_of_le hh with rfl | hgt
    · rw [Nat.cast_one, hauto1]; norm_num
    · rw [hauto_ge2 (h : ℤ) (by omega), abs_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg h) _)
  have hfst_snd : IndepFun (Prod.fst : Ω → Ω₁) (Prod.snd : Ω → Ω₁) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hpair : (fun p : Ω ↦ (p.1, p.2)) = id := rfl
    rw [hpair, Measure.map_id, hmp_fst.map_eq, hmp_snd.map_eq]
  have hA : AssumptionMain P ε (1 / 2) 1 γ β := by
    rw [assumptionMain_iff]
    refine ⟨by norm_num, one_pos, hstat, hε_meas, hε_mean, by linarith [hauto0], hdecay, ?_, ?_⟩
    · intro n hn
      obtain ⟨hγ_m, hγ_L2, hγ_mean, hγ_var, hγ_indep, hγ_id⟩ := scaled_rademacher_snd_props hn
      let H₂ : Ω₁ → (Fin (Nat.ceil (1 / 2 : ℝ)) → ℝ) × (Fin n → ℝ) :=
        fun ω₂ ↦ (0, fun t ↦ Real.sqrt (sigmaGammaSq (1 / 2) 1 n) *
          rademacherCoordProcess (t : ℤ) ω₂)
      have hH₂ : Measurable H₂ := measurable_const.prodMk
        (measurable_pi_iff.mpr fun t ↦ (hrad_meas (t : ℤ)).const_mul _)
      exact ⟨hγ_m, hγ_L2, hγ_mean, hγ_var, hγ_indep, hγ_id,
        fun _ ↦ measurable_const, fun _ ↦ memLp_const 0,
        hfst_snd.symm.comp hH₂ (measurable_pi_iff.mpr hX_meas)⟩
    · refine ⟨0, fun n _ ↦ ?_⟩
      simp only [β, Pi.zero_apply, mu1Term_apply, zero_mul, Finset.sum_const_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, zero_div, le_refl]
  have hf_eq : ∀ u : ℝ, spectralDensity ε P u = symbolS u :=
    spectralDensity_eq_symbolS_of_first_diff_autocov hA hauto0 hauto1 hauto_ge2
  have hf0 : spectralDensity ε P 0 = 0 := by rw [hf_eq 0, symbolS_zero]
  have hsum_pos : ∀ n : ℕ, 2 ≤ n →
      0 < (1 / (n : ℝ)) *
        ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
          (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine mul_pos (one_div_pos.mpr hn_pos)
      (Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
    rw [hf_eq]
    have hs_pos : 0 < symbolS (gridPoint n j) := symbolS_pos_of_mem_Ioo (gridPoint_mem_Ioo j)
    have hden_pos : 0 < (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2 := by
      dsimp only [ν]; positivity
    exact div_pos hs_pos hden_pos
  have hnot_mul : ¬ ∃ r : ℕ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (1 / (n : ℝ)) *
          ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
            (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2 =
          (spectralDensity ε P 0 / (Real.pi * ν n)) * (1 + r n) := by
    rintro ⟨r, _, hev⟩
    obtain ⟨n, heq, hn⟩ := (hev.and (eventually_ge_atTop 2)).exists
    rw [hf0, zero_div, zero_mul] at heq
    linarith [hsum_pos n hn]
  exact ⟨Ω, inferInstance, P, ε, γ, β, ν, inferInstance, hA, tendsto_sqrt_natCast_atTop,
    tendsto_sqrt_natCast_div_atTop, hf0, hsum_pos, hnot_mul⟩

/-- Multiplicative repaired form of Lemma A.3: under `AssumptionMain`
at `d = 1 / 2` together with `0 < spectralDensity ε P 0` (matching Theorem 3.1),
`ν_n → ∞`, and `ν_n / n → 0`, both the variance sum and the bias sum satisfy the stated
`(1 + o(1))` multiplicative asymptotics. -/
theorem lemma_boundary_scaled_sums_repaired_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} {τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ} {ν : ℕ → ℝ}
    (hA : AssumptionMain P ε (1 / 2) τ γ β) (hf0 : 0 < spectralDensity ε P 0)
    (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hνn : Filter.Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦
        ((1 / (n : ℝ)) *
            ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
              (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2) /
          (spectralDensity ε P 0 / (Real.pi * ν n)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n : ℕ ↦
        (((ν n) ^ 2 / (n : ℝ)) *
            ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
              (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2) /
          (Real.log (ν n) / Real.pi))
      Filter.atTop (nhds 1) :=
  ⟨tendsto_boundary_var_sum_mul (contDiff_one_spectralDensity_of_assumptionMain hA).contDiffOn
    hf0 hν hνn, tendsto_boundary_bias_sum hν hνn⟩

/-- Additive repaired form of Lemma A.3: under `AssumptionMain` at
`d = 1 / 2`, `ν_n → ∞`, and `ν_n / n → 0` alone (without assuming `0 < spectralDensity ε P 0`),
the rescaled variance sum converges to `spectralDensity ε P 0 / π` (equivalently
`f(0) / (π ν_n) + o(ν_n⁻¹)`) and the bias sum satisfies its multiplicative `(1 + o(1))` limit. -/
theorem lemma_boundary_scaled_sums_repaired_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} {τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ} {ν : ℕ → ℝ}
    (hA : AssumptionMain P ε (1 / 2) τ γ β)
    (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hνn : Filter.Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦
        (ν n / (n : ℝ)) *
          ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
            (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2)
      Filter.atTop (nhds (spectralDensity ε P 0 / Real.pi)) ∧
    Filter.Tendsto (fun n : ℕ ↦
        (((ν n) ^ 2 / (n : ℝ)) *
            ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
              (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2) /
          (Real.log (ν n) / Real.pi))
      Filter.atTop (nhds 1) :=
  ⟨tendsto_boundary_var_sum (contDiff_one_spectralDensity_of_assumptionMain hA).contDiffOn hν hνn,
    tendsto_boundary_bias_sum hν hνn⟩

/-! ### 2. Intermediate Symbol Combination Counterexample and Repair -/

/-- Counterexample to the unmultiplied intermediate symbol identity in the proof of
Lemma B.4: for `ℓ = 1`, `β = 1 / 2`, `d = 3 / 2`, and `p = π / 2 ∈ (0, π)`,
one has `0 < β ≤ 1` and `d = ℓ + β`, yet
`(1 - β) s(p)^β + β s(p)^{β - 1} s(p)^{ℓ + 1} ≠ s(p)^d`. -/
theorem trace_approx_proof_display_counterexample :
    let ℓ : ℕ := 1
    let β : ℝ := 1 / 2
    let d : ℝ := 3 / 2
    let p : ℝ := Real.pi / 2
    0 < β ∧ β ≤ 1 ∧ p ∈ Set.Ioo 0 Real.pi ∧ d = (ℓ : ℝ) + β ∧
      (1 - β) * symbolS p ^ β + β * symbolS p ^ (β - 1) * symbolS p ^ (ℓ + 1) ≠
        symbolS p ^ d := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    by norm_num, fun heq ↦ ?_⟩
  have hs : symbolS (Real.pi / 2) = 2 := by
    rw [symbolS_def, Real.cos_pi_div_two]
    norm_num
  rw [hs] at heq
  have hmul := congrArg (fun x : ℝ ↦ x * (2 : ℝ) ^ (1 / 2 : ℝ)) heq
  have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.rpow_add two_pos]
    norm_num
  have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (2 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add two_pos]
    norm_num
  have h3 : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [← Real.rpow_add two_pos]
    norm_num
  have hlhs : ((1 - (1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) +
        (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (2 : ℝ) ^ (1 + 1)) *
      (2 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    calc ((1 - (1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) +
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (2 : ℝ) ^ (1 + 1)) *
            (2 : ℝ) ^ (1 / 2 : ℝ)
      _ = (1 - (1 / 2 : ℝ)) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) +
            (1 / 2 : ℝ) * (2 : ℝ) ^ (1 + 1) *
              ((2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (2 : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 3 := by rw [h1, h2]; norm_num
  rw [hlhs, h3] at hmul
  norm_num at hmul

/-- Repaired intermediate symbol combination identity in the proof of
Lemma B.4: restoring the integer-order factor `s(p)^ℓ` on the first term
gives `(1 - β) s(p)^β s(p)^ℓ + β s(p)^{β - 1} s(p)^{ℓ + 1} = s(p)^{ℓ + β}` for all `ℓ : ℕ`,
`β : ℝ`, and `p ∈ (0, π)`. -/
theorem trace_approx_proof_display_repaired (ℓ : ℕ) (β : ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 Real.pi) :
    (1 - β) * symbolS p ^ β * symbolS p ^ ℓ +
        β * symbolS p ^ (β - 1) * symbolS p ^ (ℓ + 1) =
      symbolS p ^ ((ℓ : ℝ) + β) := by
  have hs : 0 < symbolS p := symbolS_pos_of_mem_Ioo hp
  have h1 : symbolS p ^ β * symbolS p ^ ℓ = symbolS p ^ ((ℓ : ℝ) + β) := by
    rw [← Real.rpow_natCast (symbolS p) ℓ, ← Real.rpow_add hs, add_comm]
  have h2 : symbolS p ^ (β - 1) * symbolS p ^ (ℓ + 1) = symbolS p ^ ((ℓ : ℝ) + β) := by
    rw [← Real.rpow_natCast (symbolS p) (ℓ + 1), ← Real.rpow_add hs]
    congr 1
    push_cast
    ring
  calc (1 - β) * symbolS p ^ β * symbolS p ^ ℓ +
        β * symbolS p ^ (β - 1) * symbolS p ^ (ℓ + 1)
    _ = (1 - β) * (symbolS p ^ β * symbolS p ^ ℓ) +
          β * (symbolS p ^ (β - 1) * symbolS p ^ (ℓ + 1)) := by ring
    _ = symbolS p ^ ((ℓ : ℝ) + β) := by rw [h1, h2]; ring

end Papers.arxiv_2609_06727

end

end
