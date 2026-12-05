module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kewei Wang and Georg Stadler,
"Infinite-dimensional spherical-radial decomposition for probabilistic functions, with
application to constrained optimal control and Gaussian process regression",
arXiv:2603.19907 (v1), https://arxiv.org/abs/2603.19907.
Original paper copyright (c) 2026 Kewei Wang and Georg Stadler, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2603_19907/README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2603_19907.Basic

import Papers.arxiv_2603_19907.ChiBetaAsymptotics
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Dimension Dependency and Variance Degeneration of Finite-Dimensional SRD

This module formalizes the subspace-embedding variance analysis and $O(K^{-1/2})$ variance
degeneration rate of finite-dimensional spherical-radial decomposition (SRD) from
`arXiv:2603.19907v1` (Section 2.2 and Appendix A):

1. **Subspace embedding `subspaceEmbedMap`**: embeds a linear map
   `L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E` as `L_K = [L_r, 0]` on `EuclideanSpace ℝ (Fin K)`
   for `r ≤ K`.
2. **Beta–Chi projection mean identity (`\label{LEMMA:mean_K}`, `\eqref{Eq:mean_tau}`)**: for
   `1 ≤ r < K` and `τ_{r, K} ~ Beta(r / 2, (K - r) / 2)`,
   `𝔼[F_{χ_K}(c / √τ_{r, K})] = F_{χ_r}(c)` for all `c ≥ 0` (and its extended-radius version on
   `[0, ∞]`).
3. **Directionwise and total variance decomposition (`\eqref{Eq:var_SRD_K}`, `\eqref{Eq:var_MC}`,
   `\eqref{Eq:Wk}`, `\eqref{Eq:W_diff}`, `\eqref{Eq:V_diff}`)**: decomposes the $K$-dimensional SRD
   variance `V_K` and standard Monte Carlo variance `V_{MC}` into the $r$-dimensional SRD variance
   `V_r` plus spherical averages of the directionwise excess variances `W_K` and `W_{MC}`.
4. **Main variance degeneration theorem (`\label{thm:estimation-degeneration}`)**: proves the
   uniform $O(K^{-1/2})$ upper bounds `W_{MC}(c) - W_K(c) ≤ C / √K` and `V_{MC} - V_K ≤ C / √K`
   independent of `K > r` and `c > 0`.

## Main declarations

* `subspaceEmbedMap`, `subspaceEmbedMap_def`, `subspaceEmbedMap_apply`: zero-padded subspace
  embedding `L_K = [L_r, 0]`.
* `map_div_add_prod_chiSquaredMeasure`: Beta–Chi-squared quotient-sum product law.
* `integral_betaMeasure_extendedChiCDF_div_sqrt_eq`,
  `integral_betaMeasure_extendedChiCDF_div_sqrt_eq_extended`: Lemma 2.1 (`\label{LEMMA:mean_K}`).
* `srdDirExcessVar`, `mcDirExcessVar`, `mcDirExcessVar_sub_srdDirExcessVar_eq`: directionwise
  excess variances `W_K`, `W_{MC}` and identity `\eqref{Eq:W_diff}`.
* `srdEstimatorVar`, `mcEstimatorVar`, `uniformSphereMeasure_map_subspaceProj`,
  `srdEstimatorVar_subspaceEmbed_eq`, `mcEstimatorVar_eq`,
  `mcEstimatorVar_sub_srdEstimatorVar_eq`: total estimator variances `V_K`, `V_{MC}` and variance
  decompositions `\eqref{Eq:var_SRD_K}`, `\eqref{Eq:var_MC}`, `\eqref{Eq:V_diff}`.
* `exists_mcDirExcessVar_sub_srdDirExcessVar_le`,
  `exists_mcEstimatorVar_sub_srdEstimatorVar_le`: Theorem 2.2
  (`\label{thm:estimation-degeneration}`).

## Source correspondence

* Section 2.2 (`L_K = [L_r, 0]`): `subspaceEmbedMap`, `subspaceEmbedMap_def`,
  `subspaceEmbedMap_apply`.
* `\label{LEMMA:mean_K}`, `\eqref{Eq:mean_tau}`: `map_div_add_prod_chiSquaredMeasure`,
  `integral_betaMeasure_extendedChiCDF_div_sqrt_eq`,
  `integral_betaMeasure_extendedChiCDF_div_sqrt_eq_extended`.
* `\eqref{Eq:var_SRD_K}`, `\eqref{Eq:var_MC}`, `\eqref{Eq:Wk}`, `\eqref{Eq:W_diff}`,
  `\eqref{Eq:V_diff}`: `srdDirExcessVar`, `mcDirExcessVar`,
  `mcDirExcessVar_sub_srdDirExcessVar_eq`, `srdEstimatorVar`, `mcEstimatorVar`,
  `uniformSphereMeasure_map_subspaceProj`, `srdEstimatorVar_subspaceEmbed_eq`,
  `mcEstimatorVar_eq`, `mcEstimatorVar_sub_srdEstimatorVar_eq`.
* `\label{thm:estimation-degeneration}`, Appendix A (`\label{app:1}`):
  `exists_mcDirExcessVar_sub_srdDirExcessVar_le`,
  `exists_mcEstimatorVar_sub_srdEstimatorVar_le`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2603_19907

/-! ### 1. Subspace Embedding Map -/

section SubspaceEmbed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subspace embedding `L_K = [L_r, 0] : EuclideanSpace ℝ (Fin K) →L[ℝ] E` extending a continuous
linear map `L_r` on the first `r` coordinates by zero on the remaining `K - r` coordinates. -/
noncomputable def subspaceEmbedMap {r K : ℕ} (hrK : r ≤ K)
    (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) : EuclideanSpace ℝ (Fin K) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ L_r (WithLp.toLp 2 fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩)
      map_add' := fun x y ↦ by
        have h : (WithLp.toLp 2 fun i : Fin r ↦
            (x + y).ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) =
            (WithLp.toLp 2 fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) +
            (WithLp.toLp 2 fun i : Fin r ↦ y.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) := by
          ext i; rfl
        rw [h, map_add]
      map_smul' := fun c x ↦ by
        have h : (WithLp.toLp 2 fun i : Fin r ↦
            (c • x).ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) =
            c • (WithLp.toLp 2 fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) := by
          ext i; rfl
        rw [h, map_smul, RingHom.id_apply] }

theorem subspaceEmbedMap_def {r K : ℕ} (hrK : r ≤ K)
    (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) :
    subspaceEmbedMap hrK L_r = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦
          L_r (WithLp.toLp 2 fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩)
        map_add' := fun x y ↦ by
          have h : (WithLp.toLp 2 fun i : Fin r ↦
              (x + y).ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) =
              (WithLp.toLp 2 fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) +
              (WithLp.toLp 2 fun i : Fin r ↦ y.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) := by
            ext i; rfl
          rw [h, map_add]
        map_smul' := fun c x ↦ by
          have h : (WithLp.toLp 2 fun i : Fin r ↦
              (c • x).ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) =
              c • (WithLp.toLp 2 fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) := by
            ext i; rfl
          rw [h, map_smul, RingHom.id_apply] } := by rfl

@[simp, grind =] theorem subspaceEmbedMap_apply {r K : ℕ} (hrK : r ≤ K)
    (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (x : EuclideanSpace ℝ (Fin K)) :
    subspaceEmbedMap hrK L_r x =
      L_r (WithLp.toLp 2 fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩) := by rfl

end SubspaceEmbed

/-! ### 2. Beta–Chi Projection Mean Identity (`\label{LEMMA:mean_K}`, `\eqref{Eq:mean_tau}`) -/

section BetaChiMean

private lemma sub_div_two_pos {r K : ℕ} (hrK : r < K) : 0 < ((K - r : ℕ) : ℝ) / 2 := by
  have h : (0 : ℝ) < (K - r : ℕ) := Nat.cast_pos.mpr (by omega)
  linarith

/-- **Beta–Chi-squared quotient-sum product law.** For `1 ≤ r < K` and independent
`U ~ χ_r^2`, `V ~ χ_{K - r}^2`, the pair `(U / (U + V), U + V)` is distributed as
`Beta(r / 2, (K - r) / 2) × χ_K^2`. -/
theorem map_div_add_prod_chiSquaredMeasure {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K) :
    ((TauCeti.Probability.chiSquaredMeasure (r : ℝ)).prod
      (TauCeti.Probability.chiSquaredMeasure ((K - r : ℕ) : ℝ))).map
        (fun z : ℝ × ℝ ↦ (z.1 / (z.1 + z.2), z.1 + z.2)) =
      (betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)).prod
        (TauCeti.Probability.chiSquaredMeasure (K : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hs_pos : (0 : ℝ) < (K - r : ℕ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hsum : (r : ℝ) / 2 + ((K - r : ℕ) : ℝ) / 2 = (K : ℝ) / 2 := by
    rw [Nat.cast_sub hrK.le]; ring
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hr_pos,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hs_pos,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hK_pos, ← hsum]
  exact TauCeti.Probability.map_div_add_prod_gammaMeasure
    (half_pos hr_pos) (half_pos hs_pos) (by norm_num)

private lemma measureReal_eq_integral_indicator_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    μ.real s = ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
  simpa using (integral_indicator_const (1 : ℝ) hs).symm

/-- **Lemma 2.1 (`\label{LEMMA:mean_K}`, `\eqref{Eq:mean_tau}`) for finite thresholds.** For
`1 ≤ r < K` and `0 ≤ c`,
`𝔼_{τ ~ Beta(r / 2, (K - r) / 2)}[F_{χ_K}(c / √τ)] = F_{χ_r}(c)`. -/
theorem integral_betaMeasure_extendedChiCDF_div_sqrt_eq {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ t : ℝ, extendedChiCDF K (ENNReal.ofReal c / ENNReal.ofReal √t)
      ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)) =
      cdf (TauCeti.Probability.chiMeasure r 1) c := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hs_pos : (0 : ℝ) < (K - r : ℕ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let μ_r := TauCeti.Probability.chiSquaredMeasure (r : ℝ)
  let μ_s := TauCeti.Probability.chiSquaredMeasure ((K - r : ℕ) : ℝ)
  let μ_K := TauCeti.Probability.chiSquaredMeasure (K : ℝ)
  let β_rk := betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
  have : IsProbabilityMeasure μ_r := isProbabilityMeasure_chiSquaredMeasure hr_pos.le
  have : IsProbabilityMeasure μ_s := isProbabilityMeasure_chiSquaredMeasure hs_pos.le
  have : IsProbabilityMeasure μ_K := isProbabilityMeasure_chiSquaredMeasure hK_pos.le
  have : IsProbabilityMeasure β_rk := isProbabilityMeasureBeta (half_pos hr_pos) (half_pos hs_pos)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 / (z.1 + z.2), z.1 + z.2)
  have hΦ_meas : Measurable Φ := by fun_prop
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ c ^ 2 / p.1}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_snd (measurable_const.div measurable_fst)
  have hae_pos : ∀ᵐ z ∂(μ_r.prod μ_s), 0 < z.1 ∧ 0 < z.2 := by
    have hγ : μ_r.prod μ_s =
        (gammaMeasure ((r : ℝ) / 2) (1 / 2)).prod
          (gammaMeasure (((K - r : ℕ) : ℝ) / 2) (1 / 2)) := by
      simp only [μ_r, μ_s, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hr_pos,
        TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hs_pos]
    rw [hγ]
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
      (a := (r : ℝ) / 2) (r := 1 / 2) (b := ((K - r : ℕ) : ℝ) / 2) (s := 1 / 2)] with z hz
    exact hz
  have hae_set : {z : ℝ × ℝ | z.1 ≤ c ^ 2} =ᵐ[μ_r.prod μ_s] Φ ⁻¹' A := by
    filter_upwards [hae_pos] with z ⟨hz₁, hz₂⟩
    simp only [Set.mem_ofPred_eq, mem_preimage, A, Φ]
    have hsum_pos : 0 < z.1 + z.2 := by linarith
    have hdiv_pos : 0 < z.1 / (z.1 + z.2) := div_pos hz₁ hsum_pos
    rw [le_div_iff₀ hdiv_pos, mul_div_cancel₀ _ hsum_pos.ne']
  have hcdf_r : cdf (TauCeti.Probability.chiMeasure r 1) c = (μ_r.prod μ_s).real (Φ ⁻¹' A) := by
    rw [cdf_chiMeasure_eq hr_pos one_pos, ite_eq_right (not_lt.2 hc), div_one,
      ← cdf_chiSquaredMeasure_eq hr_pos, cdf_eq_real]
    have hfst : μ_r.real (Iic (c ^ 2)) = (μ_r.prod μ_s).real {z : ℝ × ℝ | z.1 ≤ c ^ 2} := by
      have hm : (μ_r.prod μ_s).map Prod.fst = μ_r := by simp [Measure.map_fst_prod]
      conv_lhs => rw [← hm, map_measureReal_apply measurable_fst measurableSet_Iic]
      rfl
    rw [hfst]
    exact measureReal_congr hae_set
  have hprod_eval : (μ_r.prod μ_s).real (Φ ⁻¹' A) =
      ∫ t : ℝ, cdf μ_K (c ^ 2 / t) ∂β_rk := by
    rw [← map_measureReal_apply hΦ_meas hA_meas, map_div_add_prod_chiSquaredMeasure hr hrK,
      measureReal_eq_integral_indicator_const _ hA_meas,
      integral_prod _ ((integrable_const (1 : ℝ)).indicator hA_meas)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    have ht_meas : MeasurableSet (Iic (c ^ 2 / t)) := measurableSet_Iic
    have h_ind : (fun w : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (t, w)) =
        (Iic (c ^ 2 / t)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext w; by_cases hw : w ≤ c ^ 2 / t <;> simp [A, hw]
    rw [h_ind, ← measureReal_eq_integral_indicator_const _ ht_meas, ← cdf_eq_real]
  rw [hcdf_r, hprod_eval]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)]
    with t ht
  have hsqrt_pos : 0 < √t := Real.sqrt_pos.2 ht.1
  rw [← ENNReal.ofReal_div_of_pos hsqrt_pos, extendedChiCDF_ofReal K (div_nonneg hc hsqrt_pos.le),
    cdf_chiMeasure_one_div_sqrt_eq hK_pos hc ht.1]

/-- **Lemma 2.1 (`\label{LEMMA:mean_K}`) for extended thresholds `ρ : ℝ≥0∞`.** For `1 ≤ r < K`
and every `ρ ∈ [0, ∞]`,
`𝔼_{τ ~ Beta(r / 2, (K - r) / 2)}[F_{χ_K}(ρ / √τ)] = F_{χ_r}(ρ)`. -/
theorem integral_betaMeasure_extendedChiCDF_div_sqrt_eq_extended {r K : ℕ} (hr : 1 ≤ r)
    (hrK : r < K) (ρ : ℝ≥0∞) :
    ∫ t : ℝ, extendedChiCDF K (ρ / ENNReal.ofReal √t)
      ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)) =
      extendedChiCDF r ρ := by
  let β_rk := betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
  have : IsProbabilityMeasure β_rk := isProbabilityMeasureBeta (by positivity) (sub_div_two_pos hrK)
  by_cases hρ : ρ = ⊤
  · subst hρ
    rw [extendedChiCDF_top]
    have hae : (fun t : ℝ ↦ extendedChiCDF K (⊤ / ENNReal.ofReal √t)) =ᵐ[β_rk] fun _ ↦ (1 : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure
        ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)] with t _
      rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, extendedChiCDF_top]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  · rw [← ENNReal.ofReal_toReal hρ,
      integral_betaMeasure_extendedChiCDF_div_sqrt_eq hr hrK ENNReal.toReal_nonneg,
      extendedChiCDF_ofReal r ENNReal.toReal_nonneg]

end BetaChiMean

/-! ### 3. Directionwise Excess Variances (`\eqref{Eq:Wk}`, `\eqref{Eq:W_diff}`) -/

section DirExcessVar

/-- Directionwise excess variance `W_K(ρ) = 𝔼_τ[(F_{χ_K}(ρ / √τ) - F_{χ_r}(ρ))^2]` of
`K`-dimensional SRD relative to `r`-dimensional SRD along a ray of length `ρ ∈ [0, ∞]`. -/
noncomputable def srdDirExcessVar (r K : ℕ) (ρ : ℝ≥0∞) : ℝ :=
  ∫ t : ℝ, (extendedChiCDF K (ρ / ENNReal.ofReal √t) - extendedChiCDF r ρ) ^ 2
    ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2))

theorem srdDirExcessVar_def (r K : ℕ) (ρ : ℝ≥0∞) :
    srdDirExcessVar r K ρ =
      ∫ t : ℝ, (extendedChiCDF K (ρ / ENNReal.ofReal √t) - extendedChiCDF r ρ) ^ 2
        ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)) := by rfl

@[simp, grind =] theorem srdDirExcessVar_zero {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K) :
    srdDirExcessVar r K 0 = 0 := by
  have hK : 1 ≤ K := by omega
  simp [srdDirExcessVar_def, extendedChiCDF_zero hr, extendedChiCDF_zero hK]

@[simp, grind =] theorem srdDirExcessVar_top {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K) :
    srdDirExcessVar r K ⊤ = 0 := by
  let β_rk := betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
  have : IsProbabilityMeasure β_rk := isProbabilityMeasureBeta (by positivity) (sub_div_two_pos hrK)
  rw [srdDirExcessVar_def, extendedChiCDF_top]
  have hae : (fun t : ℝ ↦ (extendedChiCDF K (⊤ / ENNReal.ofReal √t) - 1) ^ 2) =ᵐ[β_rk]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure
      ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)] with t _
    simp [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  rw [integral_congr_ae hae, integral_zero]

/-- Directionwise excess variance `W_{MC}(ρ) = F_{χ_r}(ρ) (1 - F_{χ_r}(ρ))` of standard Monte
Carlo relative to `r`-dimensional SRD along a ray of length `ρ ∈ [0, ∞]`. -/
noncomputable def mcDirExcessVar (r : ℕ) (ρ : ℝ≥0∞) : ℝ :=
  extendedChiCDF r ρ * (1 - extendedChiCDF r ρ)

theorem mcDirExcessVar_def (r : ℕ) (ρ : ℝ≥0∞) :
    mcDirExcessVar r ρ = extendedChiCDF r ρ * (1 - extendedChiCDF r ρ) := by rfl

@[simp, grind =] theorem mcDirExcessVar_zero {r : ℕ} (hr : 1 ≤ r) : mcDirExcessVar r 0 = 0 := by
  simp [mcDirExcessVar_def, extendedChiCDF_zero hr]

@[simp, grind =] theorem mcDirExcessVar_top (r : ℕ) : mcDirExcessVar r ⊤ = 0 := by
  simp [mcDirExcessVar_def]

private lemma integrable_extendedChiCDF_div_sqrt (K : ℕ) (ρ : ℝ≥0∞)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun t : ℝ ↦ extendedChiCDF K (ρ / ENNReal.ofReal √t)) μ := by
  have hm : Measurable (fun t : ℝ ↦ extendedChiCDF K (ρ / ENNReal.ofReal √t)) :=
    (measurable_extendedChiCDF K).comp
      (Measurable.div measurable_const
        (ENNReal.measurable_ofReal.comp Real.continuous_sqrt.measurable))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (extendedChiCDF_nonneg K _)]
  exact extendedChiCDF_le_one K _

private lemma integrable_extendedChiCDF_div_sqrt_sq (K : ℕ) (ρ : ℝ≥0∞)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun t : ℝ ↦ (extendedChiCDF K (ρ / ENNReal.ofReal √t)) ^ 2) μ := by
  have hm : Measurable (fun t : ℝ ↦ (extendedChiCDF K (ρ / ENNReal.ofReal √t)) ^ 2) :=
    ((measurable_extendedChiCDF K).comp (Measurable.div measurable_const
      (ENNReal.measurable_ofReal.comp Real.continuous_sqrt.measurable))).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h0 := extendedChiCDF_nonneg K (ρ / ENNReal.ofReal √t)
  have h1 := extendedChiCDF_le_one K (ρ / ENNReal.ofReal √t)
  nlinarith

/-- **Identity `\eqref{Eq:W_diff}`.** For `1 ≤ r < K` and `ρ ∈ [0, ∞]`,
`W_{MC}(ρ) - W_K(ρ) = 𝔼_{τ ~ Beta(r / 2, (K - r) / 2)}[F_{χ_K}(ρ / √τ) (1 - F_{χ_K}(ρ / √τ))]`. -/
theorem mcDirExcessVar_sub_srdDirExcessVar_eq {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K)
    (ρ : ℝ≥0∞) :
    mcDirExcessVar r ρ - srdDirExcessVar r K ρ =
      ∫ t : ℝ, extendedChiCDF K (ρ / ENNReal.ofReal √t) *
        (1 - extendedChiCDF K (ρ / ENNReal.ofReal √t))
        ∂(betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)) := by
  let β_rk := betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
  have : IsProbabilityMeasure β_rk := isProbabilityMeasureBeta (by positivity) (sub_div_two_pos hrK)
  let f : ℝ → ℝ := fun t ↦ extendedChiCDF K (ρ / ENNReal.ofReal √t)
  let m : ℝ := extendedChiCDF r ρ
  have hf_int : Integrable f β_rk := integrable_extendedChiCDF_div_sqrt K ρ β_rk
  have hf2_int : Integrable (fun t : ℝ ↦ f t ^ 2) β_rk :=
    integrable_extendedChiCDF_div_sqrt_sq K ρ β_rk
  have hmean : ∫ t : ℝ, f t ∂β_rk = m :=
    integral_betaMeasure_extendedChiCDF_div_sqrt_eq_extended hr hrK ρ
  have hlhs : mcDirExcessVar r ρ - srdDirExcessVar r K ρ =
      ∫ t : ℝ, (m * (1 - m) - (f t - m) ^ 2) ∂β_rk := by
    have hsub_int : Integrable (fun t : ℝ ↦ (f t - m) ^ 2) β_rk := by
      have heq : (fun t : ℝ ↦ (f t - m) ^ 2) = fun t ↦ f t ^ 2 - 2 * m * f t + m ^ 2 := by
        ext t; ring
      rw [heq]; exact (hf2_int.sub (hf_int.const_mul (2 * m))).add (integrable_const (m ^ 2))
    rw [mcDirExcessVar_def, srdDirExcessVar_def,
      integral_sub (integrable_const (m * (1 - m))) hsub_int, integral_const, probReal_univ,
      one_smul]
  have hrhs : ∫ t : ℝ, (m * (1 - m) - (f t - m) ^ 2) ∂β_rk =
      ∫ t : ℝ, f t * (1 - f t) ∂β_rk := by
    have h_alg : (fun t : ℝ ↦ m * (1 - m) - (f t - m) ^ 2) =
        fun t : ℝ ↦ f t * (1 - f t) + (1 - 2 * m) * (m - f t) := by
      ext t; ring
    have hf1_int : Integrable (fun t : ℝ ↦ f t * (1 - f t)) β_rk := by
      have heq : (fun t : ℝ ↦ f t * (1 - f t)) = fun t ↦ f t - f t ^ 2 := by ext t; ring
      rw [heq]; exact hf_int.sub hf2_int
    have hrem_int : Integrable (fun t : ℝ ↦ (1 - 2 * m) * (m - f t)) β_rk :=
      ((integrable_const m).sub hf_int).const_mul (1 - 2 * m)
    rw [h_alg, integral_add hf1_int hrem_int, integral_const_mul,
      integral_sub (integrable_const m) hf_int, integral_const, probReal_univ, one_smul,
      hmean, sub_self, mul_zero, add_zero]
  exact hlhs.trans hrhs

end DirExcessVar

/-! ### 4. Total Estimator Variances and Subspace Projection Decomposition -/

section EstimatorVar

/-- Population variance `V_K = Var_{v ~ U(S^{K-1})}(F_{χ_K}(ρ(u, v)))` of the finite-dimensional
SRD estimator in dimension `K`. -/
noncomputable def srdEstimatorVar (K : ℕ) {U E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U) : ℝ :=
  Var[fun v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 ↦
    extendedChiCDF K (srdRayLength g ζ_bar L_K u v);
    uniformSphereMeasure (EuclideanSpace ℝ (Fin K))]

theorem srdEstimatorVar_def (K : ℕ) {U E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U) :
    srdEstimatorVar K g ζ_bar L_K u =
      Var[fun v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 ↦
        extendedChiCDF K (srdRayLength g ζ_bar L_K u v);
        uniformSphereMeasure (EuclideanSpace ℝ (Fin K))] := by rfl

/-- Bernoulli variance `V_{MC} = φ(u) (1 - φ(u))` of the standard single-sample Monte Carlo
estimator for the Gaussian sublevel probability in dimension `r`. -/
noncomputable def mcEstimatorVar (r : ℕ) {U E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (g : U → E → ℝ) (ζ_bar : E)
    (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (u : U) : ℝ :=
  probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin r))).map (fun x ↦ ζ_bar + L_r x)) u *
    (1 - probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin r))).map (fun x ↦ ζ_bar + L_r x)) u)

theorem mcEstimatorVar_def (r : ℕ) {U E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (g : U → E → ℝ) (ζ_bar : E)
    (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (u : U) :
    mcEstimatorVar r g ζ_bar L_r u =
      probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin r))).map (fun x ↦ ζ_bar + L_r x)) u *
        (1 - probFunc g
          ((stdGaussian (EuclideanSpace ℝ (Fin r))).map (fun x ↦ ζ_bar + L_r x)) u) := by rfl

private lemma unit_single_mem_sphere {K : ℕ} (hK : 1 ≤ K) :
    EuclideanSpace.single (⟨0, hK⟩ : Fin K) (1 : ℝ) ∈ sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := by
  simp

private lemma nontrivial_euclideanSpace_of_one_le {K : ℕ} (hK : 1 ≤ K) :
    Nontrivial (EuclideanSpace ℝ (Fin K)) :=
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hK⟩ 1, unit_single_mem_sphere hK⟩
  ⟨⟨e₀.1, 0, ne_zero_of_mem_sphere one_ne_zero e₀⟩⟩

private lemma sphereDirection_smul_of_pos' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : sphere (0 : F) 1) {c : ℝ} (hc : 0 < c) (y : F) :
    sphereDirection e (c • y) = sphereDirection e y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · ext1
    rw [coe_sphereDirection_of_ne_zero e (smul_ne_zero hc.ne' hy),
      coe_sphereDirection_of_ne_zero e hy, NormedSpace.normalize_smul_of_pos hc]

private lemma stdGaussian_map_split_prod {r K : ℕ} (hrK : r ≤ K) :
    (stdGaussian (EuclideanSpace ℝ (Fin K))).map
      (fun x : EuclideanSpace ℝ (Fin K) ↦
        (WithLp.toLp 2 (fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩),
         WithLp.toLp 2 (fun j : Fin (K - r) ↦ x.ofLp ⟨r + j.1, by omega⟩))) =
      (stdGaussian (EuclideanSpace ℝ (Fin r))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (K - r)))) := by
  let γ := gaussianReal 0 1
  let P_K := Measure.pi fun _ : Fin K ↦ γ
  let P_r := Measure.pi fun _ : Fin r ↦ γ
  let P_s := Measure.pi fun _ : Fin (K - r) ↦ γ
  let Y₁ : (Fin K → ℝ) → (Fin r → ℝ) := fun ω i ↦ ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩
  let Y₂ : (Fin K → ℝ) → (Fin (K - r) → ℝ) := fun ω j ↦ ω ⟨r + j.1, by omega⟩
  have hY₁_meas : Measurable Y₁ := by fun_prop
  have hY₂_meas : Measurable Y₂ := by fun_prop
  have hmap₁ : P_K.map Y₁ = P_r := by
    refine (Measure.pi_eq (μ := fun _ : Fin r ↦ γ) fun s hs ↦ ?_).symm
    let t : Fin K → Set ℝ := fun k ↦ if hk : k.1 < r then s ⟨k.1, hk⟩ else Set.univ
    have hpre : Y₁ ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
      ext ω; simp only [mem_preimage, Set.mem_pi, Y₁, t]
      refine ⟨fun h k _ ↦ ?_, fun h i _ ↦ ?_⟩
      · by_cases hk : k.1 < r
        · simpa [hk] using h ⟨k.1, hk⟩ (mem_univ _)
        · simp [hk]
      · simpa [i.isLt] using h ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩ (mem_univ _)
    rw [Measure.map_apply hY₁_meas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    have hK_eq : r + (K - r) = K := Nat.add_sub_of_le hrK
    let e : Fin (r + (K - r)) ≃ Fin K := finCongr hK_eq
    rw [← e.prod_comp, Fin.prod_univ_add]
    have h1 : ∏ i : Fin r, γ (t (e (Fin.castAdd (K - r) i))) = ∏ i : Fin r, γ (s i) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [e, t, i.isLt]
    have h2 : ∏ j : Fin (K - r), γ (t (e (Fin.natAdd r j))) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        have hnot : ¬ r + j.1 < r := by omega
        simp [e, t, hnot]
    rw [h1, h2, mul_one]
  have hmap₂ : P_K.map Y₂ = P_s := by
    refine (Measure.pi_eq (μ := fun _ : Fin (K - r) ↦ γ) fun s hs ↦ ?_).symm
    let t : Fin K → Set ℝ := fun k ↦ if hk : r ≤ k.1 then s ⟨k.1 - r, by omega⟩ else Set.univ
    have hpre : Y₂ ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
      ext ω; simp only [mem_preimage, Set.mem_pi, Y₂, t]
      refine ⟨fun h k _ ↦ ?_, fun h j _ ↦ ?_⟩
      · by_cases hk : r ≤ k.1
        · simpa [hk] using h ⟨k.1 - r, by omega⟩ (mem_univ _)
        · simp [hk]
      · have hle : r ≤ r + j.1 := Nat.le_add_right r j.1
        simpa [hle] using h ⟨r + j.1, by omega⟩ (mem_univ _)
    rw [Measure.map_apply hY₂_meas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    have hK_eq : r + (K - r) = K := Nat.add_sub_of_le hrK
    let e : Fin (r + (K - r)) ≃ Fin K := finCongr hK_eq
    rw [← e.prod_comp, Fin.prod_univ_add]
    have h1 : ∏ i : Fin r, γ (t (e (Fin.castAdd (K - r) i))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        have hnot : ¬ r ≤ i.1 := by omega
        simp [e, t, hnot]
    have h2 : ∏ j : Fin (K - r), γ (t (e (Fin.natAdd r j))) = ∏ j : Fin (K - r), γ (s j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        have hle : r ≤ r + j.1 := Nat.le_add_right r j.1
        simp [e, t, hle]
    rw [h1, h2, one_mul]
  have hind : IndepFun Y₁ Y₂ P_K := by
    let S₁ : Finset (Fin K) :=
      Finset.univ.image fun i : Fin r ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩
    let S₂ : Finset (Fin K) :=
      Finset.univ.image fun j : Fin (K - r) ↦ ⟨r + j.1, by omega⟩
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ by
      rcases Finset.mem_image.1 hk₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hk₂ with ⟨j, _, hj⟩
      have : r + j.1 = i.1 := congrArg Fin.val hj
      omega
    have hind_blk := (iIndepFun_pi fun _ : Fin K ↦
      (aemeasurable_id : AEMeasurable id γ)).indepFun_finset
      S₁ S₂ hdisj (fun _ ↦ measurable_pi_apply _)
    let φ₁ : (S₁ → ℝ) → (Fin r → ℝ) := fun z i ↦
      z ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let φ₂ : (S₂ → ℝ) → (Fin (K - r) → ℝ) := fun z j ↦
      z ⟨⟨r + j.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    exact hind_blk.comp (by fun_prop : Measurable φ₁) (by fun_prop : Measurable φ₂)
  have hprod_pi : P_K.map (fun ω ↦ (Y₁ ω, Y₂ ω)) = P_r.prod P_s := by
    rw [hind.map_prod_eq_prod_map_map hY₁_meas.aemeasurable hY₂_meas.aemeasurable, hmap₁, hmap₂]
  let toLp_r : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r) := WithLp.toLp 2
  let toLp_s : (Fin (K - r) → ℝ) → EuclideanSpace ℝ (Fin (K - r)) := WithLp.toLp 2
  let toLp_K : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) := WithLp.toLp 2
  have htoLp_r : Measurable toLp_r := (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable
  have htoLp_s : Measurable toLp_s :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (K - r) ↦ ℝ)).measurable
  have htoLp_K : Measurable toLp_K := (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable
  let split : EuclideanSpace ℝ (Fin K) →
      EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (K - r)) :=
    fun x ↦ (WithLp.toLp 2 (fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩),
      WithLp.toLp 2 (fun j : Fin (K - r) ↦ x.ofLp ⟨r + j.1, by omega⟩))
  have hsplit_meas : Measurable split := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin K) ↦
        WithLp.toLp 2 (fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp <|
        continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ)
          ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin K) ↦
        WithLp.toLp 2 (fun j : Fin (K - r) ↦ x.ofLp ⟨r + j.1, by omega⟩)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (K - r) ↦ ℝ)).comp <|
        continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) ⟨r + j.1, by omega⟩
    exact h1.measurable.prodMk h2.measurable
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian]
  change (P_K.map toLp_K).map split = (P_r.map toLp_r).prod (P_s.map toLp_s)
  have hprod_map : (P_r.map toLp_r).prod (P_s.map toLp_s) =
      (P_r.prod P_s).map (Prod.map toLp_r toLp_s) :=
    Measure.map_prod_map P_r P_s htoLp_r htoLp_s
  rw [Measure.map_map hsplit_meas htoLp_K, hprod_map, ← hprod_pi,
    Measure.map_map (htoLp_r.prodMap htoLp_s) (hY₁_meas.prodMk hY₂_meas)]
  rfl

private lemma norm_sq_split_eq {r K : ℕ} (hrK : r ≤ K) (x : EuclideanSpace ℝ (Fin K)) :
    ‖WithLp.toLp 2 (fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩)‖ ^ 2 +
      ‖WithLp.toLp 2 (fun j : Fin (K - r) ↦ x.ofLp ⟨r + j.1, by omega⟩)‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hK_eq : r + (K - r) = K := Nat.add_sub_of_le hrK
  let e : Fin (r + (K - r)) ≃ Fin K := finCongr hK_eq
  rw [← e.sum_comp (fun k : Fin K ↦ (x.ofLp k) ^ 2), Fin.sum_univ_add]
  rfl

/-- **Subspace spherical projection law (`\eqref{Eq:var_SRD_K}`).** For `1 ≤ r < K` and a uniform
unit vector `v` on `S^{K-1}`, the squared norm `τ_{r, K} = ‖v^{(r)}‖_2^2` and the normalized
direction `v^{(r)} / ‖v^{(r)}‖_2` on `S^{r-1}` are independent with joint law
`Beta(r / 2, (K - r) / 2) × U(S^{r-1})`. -/
theorem uniformSphereMeasure_map_subspaceProj {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K)
    (e_r : sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).map
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 ↦
        (‖WithLp.toLp 2 (fun i : Fin r ↦ v.1.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK.le⟩)‖ ^ 2,
         sphereDirection e_r (WithLp.toLp 2 (fun i : Fin r ↦
           v.1.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK.le⟩)))) =
      (betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin r))) := by
  have hK : 1 ≤ K := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hs_pos : (0 : ℝ) < (K - r : ℕ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have := nontrivial_euclideanSpace_of_one_le hr
  have := nontrivial_euclideanSpace_of_one_le hK
  let E_K := EuclideanSpace ℝ (Fin K)
  let E_r := EuclideanSpace ℝ (Fin r)
  let E_s := EuclideanSpace ℝ (Fin (K - r))
  let e_K : sphere (0 : E_K) 1 :=
    ⟨EuclideanSpace.single ⟨0, hK⟩ 1, unit_single_mem_sphere hK⟩
  let proj_r : E_K → E_r := fun x ↦
    WithLp.toLp 2 fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK.le⟩
  let proj_s : E_K → E_s := fun x ↦
    WithLp.toLp 2 fun j : Fin (K - r) ↦ x.ofLp ⟨r + j.1, by omega⟩
  have hproj_r_cont : Continuous proj_r :=
    (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp <|
      continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ)
        ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK.le⟩
  have hproj_s_cont : Continuous proj_s :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (K - r) ↦ ℝ)).comp <|
      continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) ⟨r + j.1, by omega⟩
  let Ψ_sphere : sphere (0 : E_K) 1 → ℝ × sphere (0 : E_r) 1 := fun v ↦
    (‖proj_r v.1‖ ^ 2, sphereDirection e_r (proj_r v.1))
  have hΨ_sphere_meas : Measurable Ψ_sphere :=
    ((continuous_norm.pow 2).comp (hproj_r_cont.comp continuous_subtype_val)).measurable.prodMk
      ((measurable_sphereDirection e_r).comp (hproj_r_cont.comp continuous_subtype_val).measurable)
  let Φ_gauss : E_K → ℝ × sphere (0 : E_r) 1 := fun x ↦
    (‖proj_r x‖ ^ 2 / (‖proj_r x‖ ^ 2 + ‖proj_s x‖ ^ 2), sphereDirection e_r (proj_r x))
  have hΦ_gauss_meas : Measurable Φ_gauss :=
    (((continuous_norm.pow 2).comp hproj_r_cont).measurable.div
      (((continuous_norm.pow 2).comp hproj_r_cont).measurable.add
        ((continuous_norm.pow 2).comp hproj_s_cont).measurable)).prodMk
      ((measurable_sphereDirection e_r).comp hproj_r_cont.measurable)
  have hae_pos_norm : ∀ᵐ x ∂(stdGaussian E_K), 0 < ‖x‖ := by
    have hnorm : (stdGaussian E_K).map (fun x : E_K ↦ ‖x‖) =
        TauCeti.Probability.chiMeasure (K : ℝ) 1 := by
      have hfin_K : (Module.finrank ℝ E_K : ℝ) = K := by simp [E_K]
      rw [← hfin_K]
      exact TauCeti.Probability.stdGaussian_map_norm (E := E_K)
    have hae := TauCeti.Probability.ae_pos_chiMeasure (s := 1) hK_pos
    rw [← hnorm, ae_map_iff measurable_norm.aemeasurable
      (measurableSet_Ioi (a := (0 : ℝ)))] at hae
    exact hae
  have hae_eq : Ψ_sphere ∘ sphereDirection e_K =ᵐ[stdGaussian E_K] Φ_gauss := by
    filter_upwards [hae_pos_norm] with x hx
    have hx_ne : x ≠ 0 := norm_pos_iff.1 hx
    have hdir_val : (sphereDirection e_K x).1 = ‖x‖⁻¹ • x :=
      coe_sphereDirection_of_ne_zero e_K hx_ne
    have hproj_smul : proj_r (‖x‖⁻¹ • x) = ‖x‖⁻¹ • proj_r x := by ext i; rfl
    simp only [Function.comp_apply, Ψ_sphere, Φ_gauss, hdir_val, hproj_smul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
      mul_pow, inv_pow, ← div_eq_inv_mul, norm_sq_split_eq hrK.le x,
      sphereDirection_smul_of_pos' e_r (inv_pos.2 hx) (proj_r x)]
  have hstep1 : (uniformSphereMeasure E_K).map Ψ_sphere = (stdGaussian E_K).map Φ_gauss := by
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e_K,
      Measure.map_map hΨ_sphere_meas (measurable_sphereDirection e_K)]
    exact Measure.map_congr hae_eq
  let g_prod : E_r × E_s → ℝ × sphere (0 : E_r) 1 := fun p ↦
    (‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2), sphereDirection e_r p.1)
  have hg_prod_meas : Measurable g_prod := by fun_prop
  have hstep2 : (stdGaussian E_K).map Φ_gauss =
      ((stdGaussian E_r).prod (stdGaussian E_s)).map g_prod := by
    rw [← stdGaussian_map_split_prod hrK.le,
      Measure.map_map hg_prod_meas (hproj_r_cont.measurable.prodMk hproj_s_cont.measurable)]
    rfl
  let ψ₁ : E_r → sphere (0 : E_r) 1 × ℝ := fun x₁ ↦ (sphereDirection e_r x₁, ‖x₁‖ ^ 2)
  let ψ₂ : E_s → ℝ := fun x₂ ↦ ‖x₂‖ ^ 2
  have hψ₁_meas : Measurable ψ₁ := by fun_prop
  have hψ₂_meas : Measurable ψ₂ := by fun_prop
  have : IsProbabilityMeasure (chiMeasure (r : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure hr_pos.le one_pos
  have : IsProbabilityMeasure (chiSquaredMeasure (r : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure hr_pos.le
  have : IsProbabilityMeasure (chiSquaredMeasure ((K - r : ℕ) : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure hs_pos.le
  have hlaw_ψ₁ : (stdGaussian E_r).map ψ₁ =
      (uniformSphereMeasure E_r).prod (TauCeti.Probability.chiSquaredMeasure (r : ℝ)) := by
    have h1 : ψ₁ = (fun q : sphere (0 : E_r) 1 × ℝ ↦ (q.1, q.2 ^ 2)) ∘
        (fun x₁ : E_r ↦ (sphereDirection e_r x₁, ‖x₁‖)) := rfl
    have hfin_r : (Module.finrank ℝ E_r : ℝ) = r := by simp [E_r]
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e_r, hfin_r]
    have hmap_sq :
        ((uniformSphereMeasure E_r).prod (chiMeasure (r : ℝ) 1)).map
          (Prod.map (id : sphere (0 : E_r) 1 → sphere (0 : E_r) 1) (fun t : ℝ ↦ t ^ 2)) =
        ((uniformSphereMeasure E_r).map id).prod
          ((chiMeasure (r : ℝ) 1).map (fun t : ℝ ↦ t ^ 2)) :=
      (Measure.map_prod_map (uniformSphereMeasure E_r) (chiMeasure (r : ℝ) 1)
        measurable_id (measurable_id.pow_const 2)).symm
    change ((uniformSphereMeasure E_r).prod (chiMeasure (r : ℝ) 1)).map
      (Prod.map (id : sphere (0 : E_r) 1 → sphere (0 : E_r) 1) (fun t : ℝ ↦ t ^ 2)) = _
    rw [hmap_sq, Measure.map_id, TauCeti.Probability.chiMeasure_map_sq one_pos]
    simp
  have hlaw_ψ₂ : (stdGaussian E_s).map ψ₂ =
      TauCeti.Probability.chiSquaredMeasure ((K - r : ℕ) : ℝ) := by
    simp [ψ₂, E_s]
  let h_quot : (sphere (0 : E_r) 1 × ℝ) × ℝ → ℝ × sphere (0 : E_r) 1 := fun z ↦
    (z.1.2 / (z.1.2 + z.2), z.1.1)
  have hh_quot_meas : Measurable h_quot := by fun_prop
  have hstep3 : ((stdGaussian E_r).prod (stdGaussian E_s)).map g_prod =
      (((uniformSphereMeasure E_r).prod (TauCeti.Probability.chiSquaredMeasure (r : ℝ))).prod
        (TauCeti.Probability.chiSquaredMeasure ((K - r : ℕ) : ℝ))).map h_quot := by
    have hprod_map :
        ((stdGaussian E_r).map ψ₁).prod ((stdGaussian E_s).map ψ₂) =
          ((stdGaussian E_r).prod (stdGaussian E_s)).map (Prod.map ψ₁ ψ₂) :=
      Measure.map_prod_map (stdGaussian E_r) (stdGaussian E_s) hψ₁_meas hψ₂_meas
    rw [← hlaw_ψ₁, ← hlaw_ψ₂, hprod_map, Measure.map_map hh_quot_meas (hψ₁_meas.prodMap hψ₂_meas)]
    rfl
  have hstep4 :
      (((uniformSphereMeasure E_r).prod (TauCeti.Probability.chiSquaredMeasure (r : ℝ))).prod
        (TauCeti.Probability.chiSquaredMeasure ((K - r : ℕ) : ℝ))).map h_quot =
      (betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)).prod (uniformSphereMeasure E_r) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hr_pos,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hs_pos]
    let γ_r := gammaMeasure ((r : ℝ) / 2) (1 / 2)
    let γ_s := gammaMeasure (((K - r : ℕ) : ℝ) / 2) (1 / 2)
    have : IsProbabilityMeasure γ_r :=
      isProbabilityMeasure_gammaMeasure (half_pos hr_pos) (by norm_num)
    have : IsProbabilityMeasure γ_s :=
      isProbabilityMeasure_gammaMeasure (half_pos hs_pos) (by norm_num)
    let swap23 : (sphere (0 : E_r) 1 × ℝ) × ℝ → (sphere (0 : E_r) 1 × ℝ) × ℝ :=
      fun z ↦ ((z.1.1, z.2), z.1.2)
    have hswap_meas : Measurable swap23 := by fun_prop
    have hswap_law :
        (((uniformSphereMeasure E_r).prod γ_s).prod γ_r).map swap23 =
          ((uniformSphereMeasure E_r).prod γ_r).prod γ_s := by
      have h1 : (((uniformSphereMeasure E_r).prod γ_s).prod γ_r).map MeasurableEquiv.prodAssoc =
          (uniformSphereMeasure E_r).prod (γ_s.prod γ_r) :=
        Measure.prodAssoc_prod
      have h2 : (((uniformSphereMeasure E_r).prod γ_r).prod γ_s).map MeasurableEquiv.prodAssoc =
          (uniformSphereMeasure E_r).prod (γ_r.prod γ_s) :=
        Measure.prodAssoc_prod
      have h3 : (uniformSphereMeasure E_r).prod (γ_r.prod γ_s) =
          ((uniformSphereMeasure E_r).prod (γ_s.prod γ_r)).map (Prod.map id Prod.swap) := by
        rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
          Measure.prod_swap]
      have h4 : (((uniformSphereMeasure E_r).prod γ_r).prod γ_s) =
          ((uniformSphereMeasure E_r).prod (γ_r.prod γ_s)).map MeasurableEquiv.prodAssoc.symm := by
        rw [← h2, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable]
        simp
      have hcomp : swap23 =
          (MeasurableEquiv.prodAssoc.symm :
            sphere (0 : E_r) 1 × ℝ × ℝ → (sphere (0 : E_r) 1 × ℝ) × ℝ) ∘
          (Prod.map id Prod.swap) ∘
          (MeasurableEquiv.prodAssoc :
            (sphere (0 : E_r) 1 × ℝ) × ℝ → sphere (0 : E_r) 1 × ℝ × ℝ) := by
        ext z <;> rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable, h1, ← h3, ← h4]
    rw [← hswap_law, Measure.map_map hh_quot_meas hswap_meas]
    exact MeasureTheory.Measure.map_prod_prod_gammaMeasure_div_add
      (uniformSphereMeasure E_r) (half_pos hr_pos) (half_pos hs_pos) (by norm_num)
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

private lemma convex_raySublevel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (h_conv : ConvexOn ℝ univ g) (x₀ w : E) :
    Convex ℝ {r : ℝ | 0 ≤ r ∧ g (x₀ + r • w) ≤ 0} := by
  rintro r₁ ⟨hr₁, hg₁⟩ r₂ ⟨hr₂, hg₂⟩ a b ha hb hab
  refine ⟨by positivity, ?_⟩
  have hcomb : x₀ + (a • r₁ + b • r₂) • w = a • (x₀ + r₁ • w) + b • (x₀ + r₂ • w) := by
    simp only [smul_eq_mul]
    rw [add_smul, mul_smul, mul_smul, smul_add, smul_add,
      show x₀ + (a • r₁ • w + b • r₂ • w) = (a + b) • x₀ + (a • r₁ • w + b • r₂ • w) by
        rw [hab, one_smul], add_smul]
    abel
  rw [hcomb]
  have hle := h_conv.2 (mem_univ (x₀ + r₁ • w)) (mem_univ (x₀ + r₂ • w)) ha hb hab
  simp only [smul_eq_mul] at hle; nlinarith

private lemma measurable_srdRayLength {r : ℕ} {U E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (g : U → E → ℝ) (ζ_bar : E)
    (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (u : U)
    (h_meas : MeasurableSet {ξ : E | g u ξ ≤ 0}) (h_conv : ConvexOn ℝ univ (g u))
    (h_center : g u ζ_bar ≤ 0) :
    Measurable (srdRayLength g ζ_bar L_r u) := by
  refine measurable_of_Ioi fun a ↦ ?_
  by_cases ha : a = ⊤
  · subst ha
    have hemp : srdRayLength g ζ_bar L_r u ⁻¹' Ioi ⊤ = ∅ := by
      ext w; simp
    rw [hemp]; exact MeasurableSet.empty
  · have heq : srdRayLength g ζ_bar L_r u ⁻¹' Ioi a =
        ⋃ (q : ℚ) (_ : a.toReal < (q : ℝ) ∧ 0 ≤ (q : ℝ)),
          {w : sphere (0 : EuclideanSpace ℝ (Fin r)) 1 |
            ζ_bar + (q : ℝ) • L_r w.1 ∈ {ξ : E | g u ξ ≤ 0}} := by
      ext w
      simp only [mem_preimage, mem_Ioi, mem_iUnion, Set.mem_ofPred_eq, srdRayLength_def]
      constructor
      · intro hlt
        obtain ⟨r', ⟨hr'_ne, hr'_le⟩, ha_lt⟩ := lt_sSup_iff.1 hlt
        have hr_lt : a.toReal < r'.toReal := (ENNReal.toReal_lt_toReal ha hr'_ne).2 ha_lt
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hr_lt
        have hq_nn : 0 ≤ (q : ℝ) := ENNReal.toReal_nonneg.trans hq₁.le
        have hconv_w := convex_raySublevel h_conv ζ_bar (L_r w.1)
        have h0_mem : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ g u (ζ_bar + t • L_r w.1) ≤ 0} :=
          ⟨le_rfl, by simpa using h_center⟩
        have hr'_mem : r'.toReal ∈ {t : ℝ | 0 ≤ t ∧ g u (ζ_bar + t • L_r w.1) ≤ 0} :=
          ⟨ENNReal.toReal_nonneg, hr'_le⟩
        have hq_mem : (q : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ g u (ζ_bar + t • L_r w.1) ≤ 0} :=
          hconv_w.ordConnected.out h0_mem hr'_mem ⟨hq_nn, hq₂.le⟩
        exact ⟨q, ⟨hq₁, hq_nn⟩, hq_mem.2⟩
      · rintro ⟨q, ⟨hq₁, hq_nn⟩, hq_le⟩
        refine lt_sSup_iff.2 ⟨ENNReal.ofReal (q : ℝ), ⟨ENNReal.ofReal_ne_top, ?_⟩, ?_⟩
        · rwa [ENNReal.toReal_ofReal hq_nn]
        · rw [← ENNReal.ofReal_toReal ha]
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hq₁)).2 hq₁
    rw [heq]
    refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact h_meas.preimage (continuous_const.add
      (continuous_const.smul (L_r.continuous.comp continuous_subtype_val))).measurable

private lemma srdRayLength_subspaceEmbed_eq {r K : ℕ} (hrK : r ≤ K) {U E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : U → E → ℝ) (ζ_bar : E)
    (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (u : U)
    (e_r : sphere (0 : EuclideanSpace ℝ (Fin r)) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1)
    {t : ℝ} (ht_pos : 0 < t)
    (ht_eq : t = ‖WithLp.toLp 2 (fun i : Fin r ↦
      v.1.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩)‖ ^ 2) :
    srdRayLength g ζ_bar (subspaceEmbedMap hrK L_r) u v =
      srdRayLength g ζ_bar L_r u
        (sphereDirection e_r (WithLp.toLp 2 (fun i : Fin r ↦
          v.1.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩))) / ENNReal.ofReal √t := by
  let v_r : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 fun i : Fin r ↦ v.1.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK⟩
  have hsqrt_eq : √t = ‖v_r‖ := by
    rw [ht_eq, Real.sqrt_sq (norm_nonneg v_r)]
  have ha_pos : 0 < ‖v_r‖ := hsqrt_eq ▸ Real.sqrt_pos.2 ht_pos
  let α : ℝ≥0∞ := ENNReal.ofReal ‖v_r‖
  have hα_ne_zero : α ≠ 0 := (ENNReal.ofReal_pos.2 ha_pos).ne'
  have hα_ne_top : α ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hsqrt_eq, srdRayLength_def, srdRayLength_def]
  change sSup {r' : ℝ≥0∞ | r' ≠ ⊤ ∧ g u (ζ_bar + r'.toReal • subspaceEmbedMap hrK L_r v.1) ≤ 0} =
    sSup {s : ℝ≥0∞ | s ≠ ⊤ ∧ g u (ζ_bar + s.toReal • L_r (sphereDirection e_r v_r).1) ≤ 0} / α
  have hvec : ∀ r' : ℝ≥0∞,
      r'.toReal • subspaceEmbedMap hrK L_r v.1 =
        (r'.toReal * ‖v_r‖) • L_r (sphereDirection e_r v_r).1 := fun r' ↦ by
    rw [subspaceEmbedMap_apply, ← map_smul]
    change L_r (r'.toReal • v_r) = (r'.toReal * ‖v_r‖) • L_r (sphereDirection e_r v_r).1
    rw [← map_smul, mul_smul]
    congr 2
    exact (norm_smul_sphereDirection e_r v_r).symm
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro r' ⟨hr'_ne, hr'_le⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl hα_ne_zero) (Or.inl hα_ne_top)]
    refine le_sSup ⟨ENNReal.mul_ne_top hr'_ne hα_ne_top, ?_⟩
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_pos.le, ← hvec r']
    exact hr'_le
  · rw [ENNReal.div_le_iff_le_mul (Or.inl hα_ne_zero) (Or.inl hα_ne_top)]
    refine sSup_le ?_
    rintro s ⟨hs_ne, hs_le⟩
    have hdiv_ne : s / α ≠ ⊤ := ENNReal.div_ne_top hs_ne hα_ne_zero
    have hle_lhs : s / α ≤
        sSup {r' : ℝ≥0∞ | r' ≠ ⊤ ∧ g u (ζ_bar + r'.toReal • subspaceEmbedMap hrK L_r v.1) ≤ 0} := by
      refine le_sSup ⟨hdiv_ne, ?_⟩
      rw [hvec (s / α), ENNReal.toReal_div, ENNReal.toReal_ofReal ha_pos.le,
        div_mul_cancel₀ _ ha_pos.ne']
      exact hs_le
    calc s = s / α * α := (ENNReal.div_mul_cancel hα_ne_zero hα_ne_top).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hle_lhs (by positivity)

private lemma integral_sub_const_sq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {m : ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun t ↦ f t ^ 2) μ)
    (hmean : ∫ t, f t ∂μ = m) (φ : ℝ) :
    ∫ t, (f t - φ) ^ 2 ∂μ = (∫ t, (f t - m) ^ 2 ∂μ) + (m - φ) ^ 2 := by
  have h1 : Integrable (fun t ↦ (f t - m) ^ 2) μ := by
    have heq : (fun t ↦ (f t - m) ^ 2) = fun t ↦ f t ^ 2 - 2 * m * f t + m ^ 2 := by ext t; ring
    rw [heq]; exact (hf2.sub (hf.const_mul (2 * m))).add (integrable_const _)
  have h2 : Integrable (fun _ : ℝ ↦ (m - φ) ^ 2) μ := integrable_const _
  have h12 : Integrable (fun t ↦ (f t - m) ^ 2 + (m - φ) ^ 2) μ := h1.add h2
  have h3 : Integrable (fun t ↦ 2 * (m - φ) * (f t - m)) μ :=
    (hf.sub (integrable_const m)).const_mul (2 * (m - φ))
  have halg : (fun t ↦ (f t - φ) ^ 2) =
      fun t ↦ ((f t - m) ^ 2 + (m - φ) ^ 2) + 2 * (m - φ) * (f t - m) := by ext t; ring
  calc ∫ t, (f t - φ) ^ 2 ∂μ
      = ∫ t, (((f t - m) ^ 2 + (m - φ) ^ 2) + 2 * (m - φ) * (f t - m)) ∂μ := by rw [halg]
    _ = (∫ t, ((f t - m) ^ 2 + (m - φ) ^ 2) ∂μ) +
          ∫ t, 2 * (m - φ) * (f t - m) ∂μ := integral_add h12 h3
    _ = ((∫ t, (f t - m) ^ 2 ∂μ) + ∫ _ : ℝ, (m - φ) ^ 2 ∂μ) +
          2 * (m - φ) * ∫ t, (f t - m) ∂μ := by
        rw [integral_add h1 h2, integral_const_mul]
    _ = (∫ t, (f t - m) ^ 2 ∂μ) + (m - φ) ^ 2 := by
        rw [integral_const, probReal_univ, one_smul,
          integral_sub hf (integrable_const m), integral_const, probReal_univ, one_smul,
          hmean, sub_self, mul_zero, add_zero]

private lemma measurable_srdDirExcessVar_comp {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K)
    {α : Type*} [MeasurableSpace α] {ρ : α → ℝ≥0∞} (hρ : Measurable ρ) :
    Measurable (fun x : α ↦ srdDirExcessVar r K (ρ x)) := by
  let β_rk := betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
  have : IsProbabilityMeasure β_rk :=
    isProbabilityMeasureBeta (half_pos (Nat.cast_pos.2 hr)) (sub_div_two_pos hrK)
  have hmeas2 : Measurable (fun p : α × ℝ ↦
      (extendedChiCDF K (ρ p.1 / ENNReal.ofReal √p.2) - extendedChiCDF r (ρ p.1)) ^ 2) :=
    (((measurable_extendedChiCDF K).comp
      ((hρ.comp measurable_fst).div
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_sqrt.measurable.comp measurable_snd)))).sub
      ((measurable_extendedChiCDF r).comp (hρ.comp measurable_fst))).pow_const 2
  simp_rw [srdDirExcessVar_def]
  exact hmeas2.stronglyMeasurable.integral_prod_right'.measurable

private lemma integrable_srdDirExcessVar_comp {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) {ρ : α → ℝ≥0∞} (hρ : Measurable ρ)
    [IsProbabilityMeasure μ] :
    Integrable (fun x : α ↦ srdDirExcessVar r K (ρ x)) μ := by
  let β_rk := betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
  have : IsProbabilityMeasure β_rk :=
    isProbabilityMeasureBeta (half_pos (Nat.cast_pos.2 hr)) (sub_div_two_pos hrK)
  refine Integrable.of_bound (measurable_srdDirExcessVar_comp hr hrK hρ).aestronglyMeasurable 1
    (ae_of_all _ fun w ↦ ?_)
  have hnn : 0 ≤ srdDirExcessVar r K (ρ w) := integral_nonneg fun t ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hnn, srdDirExcessVar_def]
  refine (integral_mono (by
      have h1 := integrable_extendedChiCDF_div_sqrt K (ρ w) β_rk
      have h2 := integrable_extendedChiCDF_div_sqrt_sq K (ρ w) β_rk
      have heq : (fun t : ℝ ↦ (extendedChiCDF K (ρ w / ENNReal.ofReal √t) -
          extendedChiCDF r (ρ w)) ^ 2) = fun t ↦
          (extendedChiCDF K (ρ w / ENNReal.ofReal √t)) ^ 2 -
            2 * extendedChiCDF r (ρ w) * extendedChiCDF K (ρ w / ENNReal.ofReal √t) +
            (extendedChiCDF r (ρ w)) ^ 2 := by ext t; ring
      rw [heq]; exact (h2.sub (h1.const_mul _)).add (integrable_const _))
    (integrable_const 1) fun t ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have h0 := extendedChiCDF_nonneg K (ρ w / ENNReal.ofReal √t)
  have h1 := extendedChiCDF_le_one K (ρ w / ENNReal.ofReal √t)
  have hm0 := extendedChiCDF_nonneg r (ρ w)
  have hm1 := extendedChiCDF_le_one r (ρ w)
  nlinarith

private lemma integrable_mcDirExcessVar_comp {r : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {ρ : α → ℝ≥0∞} (hρ : Measurable ρ) [IsProbabilityMeasure μ] :
    Integrable (fun x : α ↦ mcDirExcessVar r (ρ x)) μ := by
  have hm : Measurable (fun x : α ↦ mcDirExcessVar r (ρ x)) := by
    have hm0 := (measurable_extendedChiCDF r).comp hρ
    exact hm0.mul (measurable_const.sub hm0)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ ?_)
  have h0 := extendedChiCDF_nonneg r (ρ w)
  have h1 := extendedChiCDF_le_one r (ρ w)
  rw [Real.norm_of_nonneg (by rw [mcDirExcessVar_def]; exact mul_nonneg h0 (sub_nonneg.2 h1)),
    mcDirExcessVar_def]
  nlinarith

/-- **Variance decomposition of `K`-dimensional SRD (`\eqref{Eq:var_SRD_K}`).** When `1 ≤ r < K`,
`g u` is convex with `g u ζ_bar ≤ 0` and measurable sublevel set `{ξ | g u ξ ≤ 0}`, the variance
`V_K` of the `K`-dimensional SRD estimator along `L_K = [L_r, 0]` decomposes as
`V_K = 𝔼_{v ~ U(S^{r-1})}[W_K(ρ_r(v))] + V_r`. -/
theorem srdEstimatorVar_subspaceEmbed_eq {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K)
    {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : U → E → ℝ) (ζ_bar : E) (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (u : U)
    (h_meas : MeasurableSet {ξ : E | g u ξ ≤ 0}) (h_conv : ConvexOn ℝ univ (g u))
    (h_center : g u ζ_bar ≤ 0) :
    srdEstimatorVar K g ζ_bar (subspaceEmbedMap hrK.le L_r) u =
      (∫ w : sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
        srdDirExcessVar r K (srdRayLength g ζ_bar L_r u w)
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin r)))) +
      srdEstimatorVar r g ζ_bar L_r u := by
  have hK : 1 ≤ K := by omega
  have := nontrivial_euclideanSpace_of_one_le hr
  have := nontrivial_euclideanSpace_of_one_le hK
  let E_K := EuclideanSpace ℝ (Fin K)
  let E_r := EuclideanSpace ℝ (Fin r)
  let μ_K := uniformSphereMeasure E_K
  let μ_r := uniformSphereMeasure E_r
  let β_rk := betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
  have : IsProbabilityMeasure β_rk := isProbabilityMeasureBeta (by positivity) (sub_div_two_pos hrK)
  let e_r : sphere (0 : E_r) 1 := ⟨EuclideanSpace.single ⟨0, hr⟩ 1, unit_single_mem_sphere hr⟩
  let ρ_K : sphere (0 : E_K) 1 → ℝ≥0∞ := srdRayLength g ζ_bar (subspaceEmbedMap hrK.le L_r) u
  let ρ_r : sphere (0 : E_r) 1 → ℝ≥0∞ := srdRayLength g ζ_bar L_r u
  have hρ_K_meas : Measurable ρ_K :=
    measurable_srdRayLength g ζ_bar (subspaceEmbedMap hrK.le L_r) u h_meas h_conv h_center
  have hρ_r_meas : Measurable ρ_r := measurable_srdRayLength g ζ_bar L_r u h_meas h_conv h_center
  let Ψ_K : sphere (0 : E_K) 1 → ℝ := fun v ↦ extendedChiCDF K (ρ_K v)
  let Ψ_r : sphere (0 : E_r) 1 → ℝ := fun w ↦ extendedChiCDF r (ρ_r w)
  have hΨ_K_meas : Measurable Ψ_K := (measurable_extendedChiCDF K).comp hρ_K_meas
  have hΨ_r_meas : Measurable Ψ_r := (measurable_extendedChiCDF r).comp hρ_r_meas
  let proj_r : E_K → E_r := fun x ↦
    WithLp.toLp 2 fun i : Fin r ↦ x.ofLp ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK.le⟩
  let piProj : sphere (0 : E_K) 1 → ℝ × sphere (0 : E_r) 1 := fun v ↦
    (‖proj_r v.1‖ ^ 2, sphereDirection e_r (proj_r v.1))
  have hproj_r_cont : Continuous proj_r :=
    (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp <|
      continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ)
        ⟨i.1, Nat.lt_of_lt_of_le i.2 hrK.le⟩
  have hpi_meas : Measurable piProj :=
    ((continuous_norm.pow 2).comp (hproj_r_cont.comp continuous_subtype_val)).measurable.prodMk
      ((measurable_sphereDirection e_r).comp (hproj_r_cont.comp continuous_subtype_val).measurable)
  have hmap_pi : μ_K.map piProj = β_rk.prod μ_r :=
    uniformSphereMeasure_map_subspaceProj hr hrK e_r
  let F_kern : ℝ × sphere (0 : E_r) 1 → ℝ := fun p ↦
    extendedChiCDF K (ρ_r p.2 / ENNReal.ofReal √p.1)
  have hF_meas : Measurable F_kern :=
    (measurable_extendedChiCDF K).comp
      ((hρ_r_meas.comp measurable_snd).div
        (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp measurable_fst)))
  have hae_pi : Ψ_K =ᵐ[μ_K] F_kern ∘ piProj := by
    have hae_β : ∀ᵐ p ∂(β_rk.prod μ_r), p.1 ∈ Ioo (0 : ℝ) 1 := by
      have h1 : ∀ᵐ t ∂β_rk, t ∈ Ioo (0 : ℝ) 1 :=
        TauCeti.Probability.ae_mem_Ioo_betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)
      have hcompl : (β_rk.prod μ_r) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : E_r) 1)))ᶜ = 0 :=
        Measure.measure_prod_compl_eq_zero (ae_iff.1 h1) (by simp)
      exact (ae_iff.2 hcompl).mono fun p hp ↦ hp.1
    rw [← hmap_pi, ae_map_iff hpi_meas.aemeasurable
      (measurableSet_Ioo.preimage measurable_fst)] at hae_β
    filter_upwards [hae_β] with v hv
    simp only [Function.comp_apply, Ψ_K, F_kern, piProj, ρ_K, ρ_r]
    rw [srdRayLength_subspaceEmbed_eq hrK.le g ζ_bar L_r u e_r v hv.1 rfl]
  let φ : ℝ := ∫ w : sphere (0 : E_r) 1, Ψ_r w ∂μ_r
  have hF_int : Integrable F_kern (β_rk.prod μ_r) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (extendedChiCDF_nonneg K _)]
      exact extendedChiCDF_le_one K _)
  have hmean_K : ∫ v : sphere (0 : E_K) 1, Ψ_K v ∂μ_K = φ := by
    rw [integral_congr_ae hae_pi]
    change ∫ v : sphere (0 : E_K) 1, F_kern (piProj v) ∂μ_K = φ
    rw [← integral_map hpi_meas.aemeasurable hF_meas.aestronglyMeasurable,
      hmap_pi, integral_prod_symm _ hF_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    exact integral_betaMeasure_extendedChiCDF_div_sqrt_eq_extended hr hrK (ρ_r w)
  let G_sq : ℝ × sphere (0 : E_r) 1 → ℝ := fun p ↦ (F_kern p - φ) ^ 2
  have hG_meas : Measurable G_sq := (hF_meas.sub measurable_const).pow_const 2
  have hG_int : Integrable G_sq (β_rk.prod μ_r) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 4 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h0 : 0 ≤ F_kern p := extendedChiCDF_nonneg K _
      have h1 : F_kern p ≤ 1 := extendedChiCDF_le_one K _
      have hφ0 : 0 ≤ φ := integral_nonneg fun w ↦ extendedChiCDF_nonneg r _
      have hφ1 : φ ≤ 1 :=
        (integral_mono (Integrable.of_bound hΨ_r_meas.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
            rw [Real.norm_of_nonneg (extendedChiCDF_nonneg r _)]
            exact extendedChiCDF_le_one r _)) (integrable_const 1)
          (fun w ↦ extendedChiCDF_le_one r _)).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      nlinarith)
  have hvar_K : srdEstimatorVar K g ζ_bar (subspaceEmbedMap hrK.le L_r) u =
      ∫ w : sphere (0 : E_r) 1, (∫ t : ℝ, (F_kern (t, w) - φ) ^ 2 ∂β_rk) ∂μ_r := by
    rw [srdEstimatorVar_def, variance_eq_integral hΨ_K_meas.aemeasurable, hmean_K]
    have hae_sq : (fun v : sphere (0 : E_K) 1 ↦ (Ψ_K v - φ) ^ 2) =ᵐ[μ_K] G_sq ∘ piProj := by
      filter_upwards [hae_pi] with v hv
      simp only [Function.comp_apply, G_sq, hv]
    rw [integral_congr_ae hae_sq]
    change ∫ v : sphere (0 : E_K) 1, G_sq (piProj v) ∂μ_K = _
    rw [← integral_map hpi_meas.aemeasurable hG_meas.aestronglyMeasurable,
      hmap_pi, integral_prod_symm _ hG_int]
  have hinner (w : sphere (0 : E_r) 1) :
      ∫ t : ℝ, (F_kern (t, w) - φ) ^ 2 ∂β_rk =
        srdDirExcessVar r K (ρ_r w) + (Ψ_r w - φ) ^ 2 := by
    have hf_int := integrable_extendedChiCDF_div_sqrt K (ρ_r w) β_rk
    have hf2_int := integrable_extendedChiCDF_div_sqrt_sq K (ρ_r w) β_rk
    have hmean_w := integral_betaMeasure_extendedChiCDF_div_sqrt_eq_extended hr hrK (ρ_r w)
    rw [srdDirExcessVar_def]
    exact integral_sub_const_sq_eq hf_int hf2_int hmean_w φ
  have hW_int : Integrable (fun w : sphere (0 : E_r) 1 ↦ srdDirExcessVar r K (ρ_r w)) μ_r :=
    integrable_srdDirExcessVar_comp hr hrK μ_r hρ_r_meas
  have hΨ_sq_int : Integrable (fun w : sphere (0 : E_r) 1 ↦ (Ψ_r w - φ) ^ 2) μ_r :=
    Integrable.of_bound ((hΨ_r_meas.sub measurable_const).pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h0 : 0 ≤ Ψ_r w := extendedChiCDF_nonneg r _
        have h1 : Ψ_r w ≤ 1 := extendedChiCDF_le_one r _
        have hφ0 : 0 ≤ φ := integral_nonneg fun w' ↦ extendedChiCDF_nonneg r _
        have hφ1 : φ ≤ 1 :=
          (integral_mono
            (Integrable.of_bound hΨ_r_meas.aestronglyMeasurable 1 (ae_of_all _ fun w' ↦ by
              rw [Real.norm_of_nonneg (extendedChiCDF_nonneg r _)]
              exact extendedChiCDF_le_one r _)) (integrable_const 1)
            (fun w' ↦ extendedChiCDF_le_one r _)).trans_eq
            (by rw [integral_const, probReal_univ, one_smul])
        nlinarith)
  rw [hvar_K]
  simp_rw [hinner]
  rw [integral_add hW_int hΨ_sq_int, srdEstimatorVar_def,
    variance_eq_integral hΨ_r_meas.aemeasurable]

/-- **Variance decomposition of standard Monte Carlo (`\eqref{Eq:var_MC}`).** When `1 ≤ r`, `g u` is
convex with `g u ζ_bar ≤ 0` and measurable sublevel set `{ξ | g u ξ ≤ 0}`, the Bernoulli variance
`V_{MC} = φ(u)(1 - φ(u))` decomposes as
`V_{MC} = 𝔼_{v ~ U(S^{r-1})}[W_{MC}(ρ_r(v))] + V_r`. -/
theorem mcEstimatorVar_eq {r : ℕ} (hr : 1 ≤ r) {U E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (g : U → E → ℝ) (ζ_bar : E)
    (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (u : U)
    (h_meas : MeasurableSet {ξ : E | g u ξ ≤ 0}) (h_conv : ConvexOn ℝ univ (g u))
    (h_center : g u ζ_bar ≤ 0) :
    mcEstimatorVar r g ζ_bar L_r u =
      (∫ w : sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
        mcDirExcessVar r (srdRayLength g ζ_bar L_r u w)
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin r)))) +
      srdEstimatorVar r g ζ_bar L_r u := by
  have := nontrivial_euclideanSpace_of_one_le hr
  let E_r := EuclideanSpace ℝ (Fin r)
  let μ_r := uniformSphereMeasure E_r
  let ρ_r : sphere (0 : E_r) 1 → ℝ≥0∞ := srdRayLength g ζ_bar L_r u
  let Ψ_r : sphere (0 : E_r) 1 → ℝ := fun w ↦ extendedChiCDF r (ρ_r w)
  have hρ_r_meas : Measurable ρ_r := measurable_srdRayLength g ζ_bar L_r u h_meas h_conv h_center
  have hΨ_r_meas : Measurable Ψ_r := (measurable_extendedChiCDF r).comp hρ_r_meas
  let φ : ℝ := probFunc g ((stdGaussian E_r).map (fun x ↦ ζ_bar + L_r x)) u
  have hφ_eq : φ = ∫ w : sphere (0 : E_r) 1, Ψ_r w ∂μ_r :=
    probFunc_gaussian_eq_integral_extendedChiCDF hr g ζ_bar L_r u h_meas h_conv h_center
  have hΨ_int : Integrable Ψ_r μ_r :=
    Integrable.of_bound hΨ_r_meas.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (extendedChiCDF_nonneg r _)]
      exact extendedChiCDF_le_one r _)
  have hΨ2_int : Integrable (fun w : sphere (0 : E_r) 1 ↦ Ψ_r w ^ 2) μ_r :=
    Integrable.of_bound (hΨ_r_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h0 := extendedChiCDF_nonneg r (ρ_r w)
      have h1 := extendedChiCDF_le_one r (ρ_r w)
      nlinarith)
  have hW_int : Integrable (fun w : sphere (0 : E_r) 1 ↦ mcDirExcessVar r (ρ_r w)) μ_r :=
    integrable_mcDirExcessVar_comp μ_r hρ_r_meas
  have hsq_int : Integrable (fun w : sphere (0 : E_r) 1 ↦ (Ψ_r w - φ) ^ 2) μ_r := by
    have heq : (fun w : sphere (0 : E_r) 1 ↦ (Ψ_r w - φ) ^ 2) =
        fun w ↦ Ψ_r w ^ 2 - 2 * φ * Ψ_r w + φ ^ 2 := by ext w; ring
    rw [heq]; exact (hΨ2_int.sub (hΨ_int.const_mul (2 * φ))).add (integrable_const (φ ^ 2))
  rw [srdEstimatorVar_def, variance_eq_integral hΨ_r_meas.aemeasurable, ← hφ_eq,
    ← integral_add hW_int hsq_int]
  have h_alg : (fun w : sphere (0 : E_r) 1 ↦ mcDirExcessVar r (ρ_r w) + (Ψ_r w - φ) ^ 2) =
      fun w ↦ (Ψ_r w - 2 * φ * Ψ_r w) + φ ^ 2 := by
    ext w; simp only [mcDirExcessVar_def, Ψ_r]; ring
  have hint1 : Integrable (fun w : sphere (0 : E_r) 1 ↦ Ψ_r w - 2 * φ * Ψ_r w) μ_r :=
    hΨ_int.sub (hΨ_int.const_mul (2 * φ))
  rw [h_alg, integral_add hint1 (integrable_const (φ ^ 2)),
    integral_sub hΨ_int (hΨ_int.const_mul (2 * φ)), integral_const_mul,
    integral_const, probReal_univ, one_smul, ← hφ_eq, mcEstimatorVar_def]
  change φ * (1 - φ) = φ - 2 * φ * φ + φ ^ 2
  ring

/-- **Estimator variance difference representation (`\eqref{Eq:V_diff}`).** For `1 ≤ r < K`,
`V_{MC} - V_K = 𝔼_{v ~ U(S^{r-1})}[W_{MC}(ρ_r(v)) - W_K(ρ_r(v))]`. -/
theorem mcEstimatorVar_sub_srdEstimatorVar_eq {r K : ℕ} (hr : 1 ≤ r) (hrK : r < K)
    {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : U → E → ℝ) (ζ_bar : E) (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (u : U)
    (h_meas : MeasurableSet {ξ : E | g u ξ ≤ 0}) (h_conv : ConvexOn ℝ univ (g u))
    (h_center : g u ζ_bar ≤ 0) :
    mcEstimatorVar r g ζ_bar L_r u -
        srdEstimatorVar K g ζ_bar (subspaceEmbedMap hrK.le L_r) u =
      ∫ w : sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
        (mcDirExcessVar r (srdRayLength g ζ_bar L_r u w) -
          srdDirExcessVar r K (srdRayLength g ζ_bar L_r u w))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin r))) := by
  have := nontrivial_euclideanSpace_of_one_le hr
  let E_r := EuclideanSpace ℝ (Fin r)
  let μ_r := uniformSphereMeasure E_r
  let ρ_r : sphere (0 : E_r) 1 → ℝ≥0∞ := srdRayLength g ζ_bar L_r u
  have hρ_r_meas : Measurable ρ_r := measurable_srdRayLength g ζ_bar L_r u h_meas h_conv h_center
  have hW_mc_int : Integrable (fun w : sphere (0 : E_r) 1 ↦ mcDirExcessVar r (ρ_r w)) μ_r :=
    integrable_mcDirExcessVar_comp μ_r hρ_r_meas
  have hW_K_int : Integrable (fun w : sphere (0 : E_r) 1 ↦ srdDirExcessVar r K (ρ_r w)) μ_r :=
    integrable_srdDirExcessVar_comp hr hrK μ_r hρ_r_meas
  rw [mcEstimatorVar_eq hr g ζ_bar L_r u h_meas h_conv h_center,
    srdEstimatorVar_subspaceEmbed_eq hr hrK g ζ_bar L_r u h_meas h_conv h_center,
    add_sub_add_right_eq_sub, ← integral_sub hW_mc_int hW_K_int]

end EstimatorVar

/-! ### 5. Main Variance Degeneration Theorem (`\label{thm:estimation-degeneration}`) -/

section MainTheorem

/-- **Theorem 2.2 (Directionwise Variance Degeneration, `\label{thm:estimation-degeneration}`).**
For every fixed subspace dimension `r ≥ 1`, there exists a uniform constant `C > 0` (independent
of `K > r` and `c > 0`) such that for all `K > r` and all `c > 0`,
`W_{MC}(c) - W_K(c) ≤ C / √K`. -/
theorem exists_mcDirExcessVar_sub_srdDirExcessVar_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (K : ℕ), r < K → ∀ (c : ℝ), 0 < c →
      mcDirExcessVar r (ENNReal.ofReal c) - srdDirExcessVar r K (ENNReal.ofReal c) ≤
        C / √(K : ℝ) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_integral_betaMeasure_cdf_chiMeasure_mul_one_sub_le hr
  refine ⟨C, hC_pos, fun K hrK c hc ↦ ?_⟩
  rw [mcDirExcessVar_sub_srdDirExcessVar_eq hr hrK (ENNReal.ofReal c)]
  have hae : (fun t : ℝ ↦ extendedChiCDF K (ENNReal.ofReal c / ENNReal.ofReal √t) *
      (1 - extendedChiCDF K (ENNReal.ofReal c / ENNReal.ofReal √t))) =ᵐ[
      betaMeasure ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)]
      fun t : ℝ ↦ cdf (TauCeti.Probability.chiMeasure K 1) (c / √t) *
        (1 - cdf (TauCeti.Probability.chiMeasure K 1) (c / √t)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure
      ((r : ℝ) / 2) (((K - r : ℕ) : ℝ) / 2)] with t ht
    have hsqrt_pos : 0 < √t := Real.sqrt_pos.2 ht.1
    rw [← ENNReal.ofReal_div_of_pos hsqrt_pos,
      extendedChiCDF_ofReal K (div_nonneg hc.le hsqrt_pos.le)]
  rw [integral_congr_ae hae]
  exact hbound K hrK c hc

/-- **Theorem 2.2 (Total Estimator Variance Degeneration, `\label{thm:estimation-degeneration}`).**
For every fixed subspace dimension `r ≥ 1`, there exists a uniform constant `C > 0` such that for
every truncation dimension `K > r`, every Banach space `E`, every convex measurable constraint
`g(u, ·)` with `g(u, ζ_bar) ≤ 0`, and every linear map `L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E`,
the variance reduction `V_{MC} - V_K` of finite-dimensional SRD with `L_K = [L_r, 0]` satisfies
`V_{MC} - V_K ≤ C / √K`. -/
theorem exists_mcEstimatorVar_sub_srdEstimatorVar_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (K : ℕ) (hrK : r < K) {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] (g : U → E → ℝ) (ζ_bar : E)
      (L_r : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (u : U),
      MeasurableSet {ξ : E | g u ξ ≤ 0} → ConvexOn ℝ univ (g u) → g u ζ_bar ≤ 0 →
      mcEstimatorVar r g ζ_bar L_r u -
          srdEstimatorVar K g ζ_bar (subspaceEmbedMap hrK.le L_r) u ≤
        C / √(K : ℝ) := by
  obtain ⟨C, hC_pos, hdir⟩ := exists_mcDirExcessVar_sub_srdDirExcessVar_le hr
  have := nontrivial_euclideanSpace_of_one_le hr
  refine ⟨C, hC_pos, fun K hrK {U E} _ _ _ _ g ζ_bar L_r u h_meas h_conv h_center ↦ ?_⟩
  let E_r := EuclideanSpace ℝ (Fin r)
  let μ_r := uniformSphereMeasure E_r
  let ρ_r : sphere (0 : E_r) 1 → ℝ≥0∞ := srdRayLength g ζ_bar L_r u
  have hρ_r_meas : Measurable ρ_r := measurable_srdRayLength g ζ_bar L_r u h_meas h_conv h_center
  rw [mcEstimatorVar_sub_srdEstimatorVar_eq hr hrK g ζ_bar L_r u h_meas h_conv h_center]
  have hint_diff : Integrable (fun w : sphere (0 : E_r) 1 ↦
      mcDirExcessVar r (ρ_r w) - srdDirExcessVar r K (ρ_r w)) μ_r :=
    (integrable_mcDirExcessVar_comp μ_r hρ_r_meas).sub
      (integrable_srdDirExcessVar_comp hr hrK μ_r hρ_r_meas)
  have hpt : ∀ w : sphere (0 : E_r) 1,
      mcDirExcessVar r (ρ_r w) - srdDirExcessVar r K (ρ_r w) ≤ C / √(K : ℝ) := fun w ↦ by
    by_cases h0 : ρ_r w = 0
    · rw [h0, mcDirExcessVar_zero hr, srdDirExcessVar_zero hr hrK, sub_self]
      positivity
    · by_cases htop : ρ_r w = ⊤
      · rw [htop, mcDirExcessVar_top r, srdDirExcessVar_top hr hrK, sub_self]
        positivity
      · have hc_pos : 0 < (ρ_r w).toReal := ENNReal.toReal_pos h0 htop
        rw [← ENNReal.ofReal_toReal htop]
        exact hdir K hrK (ρ_r w).toReal hc_pos
  calc ∫ w : sphere (0 : E_r) 1, (mcDirExcessVar r (ρ_r w) - srdDirExcessVar r K (ρ_r w)) ∂μ_r
      ≤ ∫ _ : sphere (0 : E_r) 1, (C / √(K : ℝ)) ∂μ_r :=
        integral_mono hint_diff (integrable_const _) hpt
    _ = C / √(K : ℝ) := by rw [integral_const, probReal_univ, one_smul]

end MainTheorem

end Papers.arxiv_2603_19907
