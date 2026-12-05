module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05897.UniformKNN

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nearest-Neighbor Density Estimation, Local Counts, and Two-Sample Estimators

Formalization under standard Lean axioms of the $\ell$-NN density estimator, plug-in local
neighbor counts, inclusion lemma, low-density bounds, two-sample local $(k_P, k_Q)$-NN regressor,
and joint measurability / $L^2(Q)$ integrability from Section 4.2 and Appendices A.3 and A.5 of
Petr Zamolodtchikov's preprint *A Minimax Theory of Nonparametric Regression Under Covariate Shift*
(`arXiv:2603.05897v1`):

1. **Density estimation and plug-in neighbor selection** (Appendix A.3 and A.5): `knnDensityEst`,
   `lem_density_ratio_upper`, `lem_density_ratio_lower`, `lem_density_ratio_twoSided`, `localKNbr`,
   `localKNbr_def`, `localKNbr_mem_Icc`, `lem_inclusions`, `lem_bounded_below_zeta_low_density`,
   and `knnDensityEst_le_of_low_density`.
2. **Two-sample local $k$-NN estimator and joint measurability** (Section 4.2): `twoSampleKNN`,
   `twoSampleKNN_eq_sum`, `twoSampleKNN_sub_sq_le`, joint measurability
   (`measurable_uncurry_nnOrder`, `measurable_uncurry_nnDist`, `measurable_uncurry_knnDensityEst`,
   `measurable_uncurry_localKNbr`, `measurable_uncurry_nnEstimator`,
   `measurable_uncurry_twoSampleKNN`), and sample-wise $L^2(Q)$ integrability
   (`integrable_sq_twoSampleKNN_sub`).

## Main declarations

* `Papers.«arxiv-2603.05897».knnDensityEst`, `Papers.«arxiv-2603.05897».lem_density_ratio_upper`,
  `Papers.«arxiv-2603.05897».lem_density_ratio_lower`,
  `Papers.«arxiv-2603.05897».lem_density_ratio_twoSided`, `Papers.«arxiv-2603.05897».localKNbr`,
  `Papers.«arxiv-2603.05897».localKNbr_mem_Icc`, `Papers.«arxiv-2603.05897».lem_inclusions`,
  `Papers.«arxiv-2603.05897».lem_bounded_below_zeta_low_density`,
  `Papers.«arxiv-2603.05897».knnDensityEst_le_of_low_density`
* `Papers.«arxiv-2603.05897».twoSampleKNN`, `Papers.«arxiv-2603.05897».twoSampleKNN_sub_sq_le`,
  `Papers.«arxiv-2603.05897».measurable_uncurry_twoSampleKNN`,
  `Papers.«arxiv-2603.05897».integrable_sq_twoSampleKNN_sub`

## Source correspondence

From `main.tex`:

* Section 4.2 (`\label{sec.4.2}`): `\label{eq.two.sample.local.knn}`,
  `\label{eq.density.estimator}`, `\label{eq.two.sample.risk.is.weighted.of.one.sample}`.
* Appendix A.3 and A.5: `\label{lem.density.ratio}`, `\label{lem.inclusions}`,
  `\label{lem.bounded.below.zeta.low.density}`.

## Source notes

* `\label{lem.density.ratio}` (ii): uses $\Delta_n^P(S_\tau, \ell)$ rather than $\Delta_n^P(c_2,
  \ell)$ together with a nonzero neighbor distance ($0 < R_\ell(x)$, guaranteed automatically on
  $L_n^P(\ell)$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_05897

/-! ### 1. Nearest-neighbor density estimation and plug-in neighbor selection -/

section DensityEstimator

/-- The `ℓ`-nearest-neighbor density estimator `p̂(x) = ℓ / (n * nnDist X x ℓ ^ d)`, guarded to
`0` when `n = 0` or `nnDist X x ℓ = 0`. -/
@[expose] noncomputable def knnDensityEst {d : ℕ} (n ℓ : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ℓ : ℝ) / ((n : ℝ) * (nnDist X x ℓ) ^ d)

/-- Definitional unfolding of `knnDensityEst`. -/
lemma knnDensityEst_def {d : ℕ} (n ℓ : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    knnDensityEst n ℓ X x = (ℓ : ℝ) / ((n : ℝ) * (nnDist X x ℓ) ^ d) := rfl

/-- Nonnegativity of `knnDensityEst`. -/
lemma knnDensityEst_nonneg {d : ℕ} (n ℓ : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ knnDensityEst n ℓ X x := by
  rw [knnDensityEst_def]
  exact div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (nnDist_nonneg X x ℓ) _))

/-- Upper ratio bound for `knnDensityEst`: on `lowerRadiusEvent d n ℓ P`, for
`x ∈ highDensityLevel (localDensity hP) n (constC2 θ) ℓ` (`1 ≤ ℓ ≤ n`),
`knnDensityEst n ℓ X x / localDensity hP x ≤ θ / constC1`. -/
theorem lem_density_ratio_upper {d n ℓ : ℕ} (hd : 1 ≤ d) {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hL : X ∈ lowerRadiusEvent d n ℓ P)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ highDensityLevel (localDensity hP) n (constC2 θ) ℓ) :
    knnDensityEst n ℓ X x / localDensity hP x ≤ θ / constC1 := by
  have hθ := hP.theta_pos
  have hc1 := constC1_pos_lt_one.1
  have hn1 : 1 ≤ n := hℓ1.trans hℓn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
  obtain ⟨hlow, hnn_pos⟩ := lem_lower_bound_neighbours_density hd hP hℓ1 hℓn hL hx
  have hden_pos : 0 < (n : ℝ) * localDensity hP x * (nnDist X x ℓ) ^ d := by
    have hlo_pos : 0 < (n : ℝ) * (constC1 * (ℓ : ℝ) / (θ * (n : ℝ))) := by positivity
    calc (0 : ℝ) < (n : ℝ) * (constC1 * (ℓ : ℝ) / (θ * (n : ℝ))) := hlo_pos
      _ ≤ (n : ℝ) * (localDensity hP x * (nnDist X x ℓ) ^ d) :=
          mul_le_mul_of_nonneg_left hlow hn_pos.le
      _ = (n : ℝ) * localDensity hP x * (nnDist X x ℓ) ^ d := by ring
  have hlow_n : constC1 * (ℓ : ℝ) / θ ≤ (n : ℝ) * localDensity hP x * (nnDist X x ℓ) ^ d := by
    have hmul := mul_le_mul_of_nonneg_left hlow hn_pos.le
    rw [show (n : ℝ) * (constC1 * (ℓ : ℝ) / (θ * (n : ℝ))) = constC1 * (ℓ : ℝ) / θ by
      field_simp [hn_pos.ne']] at hmul
    linarith
  rw [knnDensityEst_def, div_div, mul_comm ((n : ℝ) * (nnDist X x ℓ) ^ d),
    show localDensity hP x * ((n : ℝ) * (nnDist X x ℓ) ^ d) =
      (n : ℝ) * localDensity hP x * (nnDist X x ℓ) ^ d by ring]
  calc (ℓ : ℝ) / ((n : ℝ) * localDensity hP x * (nnDist X x ℓ) ^ d)
      ≤ (ℓ : ℝ) / (constC1 * (ℓ : ℝ) / θ) :=
        div_le_div_of_nonneg_left hℓ_pos.le (by positivity) hlow_n
    _ = θ / constC1 := by field_simp [hℓ_pos.ne', hc1.ne', hθ.ne']

/-- Lower ratio bound for `knnDensityEst`: on `upperRadiusEvent d n ℓ P τ`, for
`x ∈ highDensityLevel (localDensity hP) n (constS d θ τ) ℓ` (`1 ≤ ℓ`, `1 ≤ n`) with
`0 < nnDist X x ℓ`, `(constS d θ τ)⁻¹ ≤ knnDensityEst n ℓ X x / localDensity hP x`. -/
theorem lem_density_ratio_lower {d n ℓ : ℕ} (hd : 1 ≤ d) {D θ τ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hℓ1 : 1 ≤ ℓ) (hn1 : 1 ≤ n) (hτ : 0 < τ)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hU : X ∈ upperRadiusEvent d n ℓ P τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ highDensityLevel (localDensity hP) n (constS d θ τ) ℓ)
    (hnn_pos : 0 < nnDist X x ℓ) :
    (constS d θ τ)⁻¹ ≤ knnDensityEst n ℓ X x / localDensity hP x := by
  have hθ := hP.theta_pos
  have hS_pos : 0 < constS d θ τ := constS_pos d hθ hτ
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpx_pos : 0 < localDensity hP x := lt_of_lt_of_le (by positivity) hx
  have hup := lem_bound_neighbours_density hd hP hℓ1 hn1 hτ hU hx
  have hup_n : (n : ℝ) * localDensity hP x * (nnDist X x ℓ) ^ d ≤ constS d θ τ * (ℓ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hup hn_pos.le
    rw [show (n : ℝ) * (constS d θ τ * (ℓ : ℝ) / (n : ℝ)) = constS d θ τ * (ℓ : ℝ) by
      field_simp [hn_pos.ne']] at hmul
    linarith
  have hden_pos : 0 < (n : ℝ) * localDensity hP x * (nnDist X x ℓ) ^ d := by positivity
  rw [knnDensityEst_def, div_div, mul_comm ((n : ℝ) * (nnDist X x ℓ) ^ d),
    show localDensity hP x * ((n : ℝ) * (nnDist X x ℓ) ^ d) =
      (n : ℝ) * localDensity hP x * (nnDist X x ℓ) ^ d by ring]
  calc (constS d θ τ)⁻¹ = (ℓ : ℝ) / (constS d θ τ * (ℓ : ℝ)) := by
        field_simp [hS_pos.ne', hℓ_pos.ne']
    _ ≤ (ℓ : ℝ) / ((n : ℝ) * localDensity hP x * (nnDist X x ℓ) ^ d) :=
        div_le_div_of_nonneg_left hℓ_pos.le hden_pos hup_n

/-- Combined two-sided density-ratio bound on `lowerRadiusEvent d n ℓ P ∩`
`upperRadiusEvent d n ℓ P τ` for
`x ∈ highDensityLevel (localDensity hP) n (max (constS d θ τ) (constC2 θ)) ℓ`. -/
theorem lem_density_ratio_twoSided {d n ℓ : ℕ} (hd : 1 ≤ d) {D θ τ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (hτ : 0 < τ)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hL : X ∈ lowerRadiusEvent d n ℓ P) (hU : X ∈ upperRadiusEvent d n ℓ P τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ highDensityLevel (localDensity hP) n (max (constS d θ τ) (constC2 θ)) ℓ) :
    (constS d θ τ)⁻¹ ≤ knnDensityEst n ℓ X x / localDensity hP x ∧
      knnDensityEst n ℓ X x / localDensity hP x ≤ θ / constC1 := by
  have hxS := highDensityLevel_subset_of_le (localDensity hP) n (le_max_left _ _) ℓ hx
  have hxC := highDensityLevel_subset_of_le (localDensity hP) n (le_max_right _ _) ℓ hx
  obtain ⟨_, hnn_pos⟩ := lem_lower_bound_neighbours_density hd hP hℓ1 hℓn hL hxC
  exact ⟨lem_density_ratio_lower hd hP hℓ1 (hℓ1.trans hℓn) hτ hU hxS hnn_pos,
    lem_density_ratio_upper hd hP hℓ1 hℓn hL hxC⟩

/-- Plug-in local nearest-neighbor count
`k(x) = min n (max ⌈κ * logArg ^ (d / (2β + d)) * (n * p̂(x)) ^ (2β / (2β + d))⌉ ⌈logArg⌉)`. -/
@[expose] noncomputable def localKNbr {d : ℕ} (n : ℕ) (logArg β κ : ℝ)
    (pHat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  min n (max (Nat.ceil (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
      ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ)))))
    (Nat.ceil logArg))

/-- Definitional unfolding of `localKNbr`. -/
lemma localKNbr_def {d : ℕ} (n : ℕ) (logArg β κ : ℝ)
    (pHat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localKNbr n logArg β κ pHat x =
      min n (max (Nat.ceil (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ)))))
        (Nat.ceil logArg)) := rfl

/-- Universal range bounds `⌈logArg⌉ ≤ localKNbr ... x ≤ n` whenever `⌈logArg⌉ ≤ n`. -/
lemma localKNbr_mem_Icc {d : ℕ} {n : ℕ} (logArg β κ : ℝ)
    (pHat : EuclideanSpace ℝ (Fin d) → ℝ) (hlog_le : Nat.ceil logArg ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) :
    Nat.ceil logArg ≤ localKNbr n logArg β κ pHat x ∧ localKNbr n logArg β κ pHat x ≤ n := by
  rw [localKNbr_def]
  exact ⟨le_min hlog_le (le_max_right _ _), min_le_left _ _⟩

/-- Inclusion lemma for plug-in local neighbor counts (generalized in `logArg`): on
`lowerRadiusEvent d n ℓ P ∩ upperRadiusEvent d n ℓ P τ`, when `1 ≤ logArg`,
`constV d τ * logArg ≤ ℓ`, `ℓ ≤ n`, and
`n / logArg ≥ κ ^ ((2β + d) / d) * (θ * D / constC1) ^ (2β / d)`:
1. For all `x ∈ Δ_n^P(constThresh d θ β τ κ, ℓ)`, the unclipped formula lies in `[logArg, n]`, so
   `localKNbr` drops its `min`/`max` clips.
2. `Δ_n^P(constThresh d θ β τ κ, ℓ) ⊆ Θ_n^P(constS d θ τ, localKNbr)`. -/
theorem lem_inclusions {d n ℓ : ℕ} (hd : 1 ≤ d) {D θ β τ κ logArg : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hβ : 0 < β) (hτ : 0 < τ) (hκ : 0 < κ)
    (hlog_ge : 1 ≤ logArg) (hℓ_lo : constV d τ * logArg ≤ (ℓ : ℝ)) (hℓn : ℓ ≤ n)
    (hn_ratio : κ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
      (θ * D / constC1) ^ (2 * β / (d : ℝ)) * logArg ≤ (n : ℝ))
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hL : X ∈ lowerRadiusEvent d n ℓ P) (hU : X ∈ upperRadiusEvent d n ℓ P τ) :
    let pHat := knnDensityEst n ℓ X
    let k := localKNbr n logArg β κ pHat
    (∀ x ∈ highDensityLevel (localDensity hP) n (constThresh d θ β τ κ) ℓ,
      logArg ≤ κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ))) ∧
        κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ))) ≤ (n : ℝ) ∧
        k x = Nat.ceil (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ))))) ∧
      highDensityLevel (localDensity hP) n (constThresh d θ β τ κ) ℓ ⊆
        varHighDensitySet (localDensity hP) n (constS d θ τ) k := by
  have hθ := hP.theta_pos
  have hD := hP.D_pos
  have hc1 := constC1_pos_lt_one.1
  have hV_ge : 1 ≤ constV d τ := one_le_constV d hτ
  have hV_pos : 0 < constV d τ := constV_pos d hτ
  have hS_pos : 0 < constS d θ τ := constS_pos d hθ hτ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < logArg := lt_of_lt_of_le zero_lt_one hlog_ge
  have hℓ1 : 1 ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := (one_le_mul_of_one_le_of_one_le hV_ge hlog_ge).trans hℓ_lo
    exact_mod_cast h1
  have hn1 : 1 ≤ n := hℓ1.trans hℓn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_le_n : logArg ≤ (n : ℝ) :=
    (le_mul_of_one_le_left hlog_pos.le hV_ge).trans (hℓ_lo.trans (by exact_mod_cast hℓn))
  have hv_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hexp_sum : (d : ℝ) / (2 * β + (d : ℝ)) + 2 * β / (2 * β + (d : ℝ)) = 1 := by
    field_simp [hv_pos.ne']; ring
  obtain ⟨hcS, hcC2, hc3, hc4⟩ := constThresh_components d θ β τ κ
  intro pHat k
  have hpart1 : ∀ x ∈ highDensityLevel (localDensity hP) n (constThresh d θ β τ κ) ℓ,
      logArg ≤ κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ))) ∧
        κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ))) ≤ (n : ℝ) ∧
        k x = Nat.ceil (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ)))) := by
    intro x hx
    have hx_two := highDensityLevel_subset_of_le (localDensity hP) n (max_le hcS hcC2) ℓ hx
    obtain ⟨h_lo_ratio, h_hi_ratio⟩ :=
      lem_density_ratio_twoSided hd hP hℓ1 hℓn hτ hL hU hx_two
    have hx3 := highDensityLevel_subset_of_le (localDensity hP) n hc3 ℓ hx
    have hpx_pos : 0 < localDensity hP x :=
      lt_of_lt_of_le (div_pos (mul_pos (constThresh_pos d β κ hθ hτ) (Nat.cast_pos.mpr hℓ1))
        hn_pos) hx
    have hpHat_lo : (constS d θ τ)⁻¹ * localDensity hP x ≤ pHat x := by
      have := mul_le_mul_of_nonneg_right h_lo_ratio hpx_pos.le
      rwa [div_mul_cancel₀ _ hpx_pos.ne'] at this
    have hpHat_hi : pHat x ≤ (θ / constC1) * localDensity hP x := by
      have := mul_le_mul_of_nonneg_right h_hi_ratio hpx_pos.le
      rwa [div_mul_cancel₀ _ hpx_pos.ne'] at this
    have hpHat_nn : 0 ≤ pHat x := knnDensityEst_nonneg n ℓ X x
    let u := κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
      ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ)))
    have hnp_lo : logArg / κ ^ ((2 * β + (d : ℝ)) / (2 * β)) ≤ (n : ℝ) * pHat x := by
      have h1 : constS d θ τ / (κ ^ ((2 * β + (d : ℝ)) / (2 * β)) * constV d τ) *
          (constV d τ * logArg) ≤ constS d θ τ / (κ ^ ((2 * β + (d : ℝ)) / (2 * β)) *
            constV d τ) * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_left hℓ_lo (by positivity)
      have h2 : constS d θ τ * logArg / κ ^ ((2 * β + (d : ℝ)) / (2 * β)) ≤
          (n : ℝ) * localDensity hP x := by
        rw [mem_highDensityLevel_iff] at hx3
        have hx' := mul_le_mul_of_nonneg_left hx3 hn_pos.le
        rw [mul_div_cancel₀ _ hn_pos.ne'] at hx'
        calc constS d θ τ * logArg / κ ^ ((2 * β + (d : ℝ)) / (2 * β))
            = constS d θ τ / (κ ^ ((2 * β + (d : ℝ)) / (2 * β)) * constV d τ) *
                (constV d τ * logArg) := by field_simp [hV_pos.ne']
          _ ≤ constS d θ τ / (κ ^ ((2 * β + (d : ℝ)) / (2 * β)) * constV d τ) * (ℓ : ℝ) := h1
          _ ≤ (n : ℝ) * localDensity hP x := hx'
      calc logArg / κ ^ ((2 * β + (d : ℝ)) / (2 * β))
          = (constS d θ τ)⁻¹ * (constS d θ τ * logArg / κ ^ ((2 * β + (d : ℝ)) / (2 * β))) := by
              field_simp [hS_pos.ne']
        _ ≤ (constS d θ τ)⁻¹ * ((n : ℝ) * localDensity hP x) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (n : ℝ) * ((constS d θ τ)⁻¹ * localDensity hP x) := by ring
        _ ≤ (n : ℝ) * pHat x := mul_le_mul_of_nonneg_left hpHat_lo hn_pos.le
    have hu_lo : logArg ≤ u := by
      have hrpow := Real.rpow_le_rpow (by positivity) hnp_lo (by positivity :
        0 ≤ 2 * β / (2 * β + (d : ℝ)))
      rw [Real.div_rpow hlog_pos.le (by positivity), ← Real.rpow_mul hκ.le,
        show (2 * β + (d : ℝ)) / (2 * β) * (2 * β / (2 * β + (d : ℝ))) = 1 by
          field_simp [hβ.ne', hv_pos.ne'], Real.rpow_one] at hrpow
      have hmul : κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          (logArg ^ (2 * β / (2 * β + (d : ℝ))) / κ) ≤ u :=
        mul_le_mul_of_nonneg_left hrpow
          (mul_nonneg hκ.le (Real.rpow_nonneg hlog_pos.le ((d : ℝ) / (2 * β + (d : ℝ)))))
      have hLHS : κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          (logArg ^ (2 * β / (2 * β + (d : ℝ))) / κ) = logArg := by
        calc κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
              (logArg ^ (2 * β / (2 * β + (d : ℝ))) / κ)
            = (κ / κ) * (logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
                logArg ^ (2 * β / (2 * β + (d : ℝ)))) := by ring
          _ = 1 * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ)) + 2 * β / (2 * β + (d : ℝ))) := by
              rw [div_self hκ.ne', Real.rpow_add hlog_pos]
          _ = logArg := by rw [hexp_sum, Real.rpow_one, one_mul]
      exact hLHS.symm.trans_le hmul
    have hu_hi : u ≤ (n : ℝ) := by
      have hnp_hi : (n : ℝ) * pHat x ≤ (n : ℝ) * (θ * D / constC1) := by
        have hpxD : localDensity hP x ≤ D := localDensity_le hP x
        calc (n : ℝ) * pHat x ≤ (n : ℝ) * ((θ / constC1) * localDensity hP x) :=
              mul_le_mul_of_nonneg_left hpHat_hi hn_pos.le
          _ ≤ (n : ℝ) * ((θ / constC1) * D) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpxD (by positivity)) hn_pos.le
          _ = (n : ℝ) * (θ * D / constC1) := by ring
      have hrpow_np : ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ))) ≤
          (n : ℝ) ^ (2 * β / (2 * β + (d : ℝ))) *
            (θ * D / constC1) ^ (2 * β / (2 * β + (d : ℝ))) :=
        (Real.rpow_le_rpow (mul_nonneg hn_pos.le hpHat_nn) hnp_hi
          (by positivity : 0 ≤ 2 * β / (2 * β + (d : ℝ)))).trans_eq
          (Real.mul_rpow hn_pos.le (by positivity))
      have hbase_le : κ ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
          ((θ * D / constC1) ^ (2 * β / (d : ℝ)) * logArg) ≤ (n : ℝ) := by linarith
      have hpow_dv := Real.rpow_le_rpow (by positivity) hbase_le
        (by positivity : 0 ≤ (d : ℝ) / (2 * β + (d : ℝ)))
      have hexp1 : (2 * β + (d : ℝ)) / (d : ℝ) * ((d : ℝ) / (2 * β + (d : ℝ))) = 1 := by
        field_simp [hd_pos.ne', hv_pos.ne']
      have hexp2 : 2 * β / (d : ℝ) * ((d : ℝ) / (2 * β + (d : ℝ))) = 2 * β / (2 * β + (d : ℝ)) := by
        field_simp [hd_pos.ne', hv_pos.ne']
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hlog_pos.le,
        ← Real.rpow_mul hκ.le, ← Real.rpow_mul (by positivity), hexp1, hexp2, Real.rpow_one]
        at hpow_dv
      calc u ≤ κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
            ((n : ℝ) ^ (2 * β / (2 * β + (d : ℝ))) *
              (θ * D / constC1) ^ (2 * β / (2 * β + (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hrpow_np (mul_nonneg hκ.le (Real.rpow_nonneg hlog_pos.le _))
        _ = (κ * ((θ * D / constC1) ^ (2 * β / (2 * β + (d : ℝ))) *
              logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))))) *
              (n : ℝ) ^ (2 * β / (2 * β + (d : ℝ))) := by ring
        _ ≤ (n : ℝ) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
              (n : ℝ) ^ (2 * β / (2 * β + (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow_dv (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos, hexp_sum, Real.rpow_one]
    have hk_eq : k x = Nat.ceil u := by
      have hceil_lo : Nat.ceil logArg ≤ Nat.ceil u := Nat.ceil_mono hu_lo
      have hceil_hi : Nat.ceil u ≤ n := Nat.ceil_le.mpr hu_hi
      change min n (max (Nat.ceil u) (Nat.ceil logArg)) = Nat.ceil u
      rw [max_eq_left hceil_lo, min_eq_right hceil_hi]
    exact ⟨hu_lo, hu_hi, hk_eq⟩
  refine ⟨hpart1, fun x hx ↦ ?_⟩
  obtain ⟨hu_lo, _, hk_eq⟩ := hpart1 x hx
  have hx_two := highDensityLevel_subset_of_le (localDensity hP) n (max_le hcS hcC2) ℓ hx
  obtain ⟨_, h_hi_ratio⟩ := lem_density_ratio_twoSided hd hP hℓ1 hℓn hτ hL hU hx_two
  have hx4 := highDensityLevel_subset_of_le (localDensity hP) n hc4 ℓ hx
  have hpx_pos : 0 < localDensity hP x :=
    lt_of_lt_of_le (div_pos (mul_pos (constThresh_pos d β κ hθ hτ) (Nat.cast_pos.mpr hℓ1))
      hn_pos) hx
  have hpHat_hi : pHat x ≤ (θ / constC1) * localDensity hP x := by
    have := mul_le_mul_of_nonneg_right h_hi_ratio hpx_pos.le
    rwa [div_mul_cancel₀ _ hpx_pos.ne'] at this
  have hceil_le : (k x : ℝ) ≤ 2 * (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
      ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ)))) := by
    rw [hk_eq]
    exact nat_ceil_le_two_mul (hlog_ge.trans hu_lo)
  have hpow_np : ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ))) ≤
      ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ (2 * β / (2 * β + (d : ℝ))) :=
    Real.rpow_le_rpow (mul_nonneg hn_pos.le (knnDensityEst_nonneg n ℓ X x))
      (mul_le_mul_of_nonneg_left hpHat_hi hn_pos.le) (by positivity)
  have hLHS : constS d θ τ * (k x : ℝ) / (n : ℝ) ≤
      (2 * constS d θ τ * κ * (logArg / (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
        (θ / constC1) ^ (2 * β / (2 * β + (d : ℝ)))) *
        (localDensity hP x) ^ (2 * β / (2 * β + (d : ℝ))) := by
    have hstep1 : constS d θ τ * (k x : ℝ) / (n : ℝ) ≤
        2 * constS d θ τ * κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ (2 * β / (2 * β + (d : ℝ))) /
          (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      calc constS d θ τ * (k x : ℝ)
          ≤ constS d θ τ * (2 * (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
              ((n : ℝ) * pHat x) ^ (2 * β / (2 * β + (d : ℝ))))) :=
            mul_le_mul_of_nonneg_left hceil_le hS_pos.le
        _ ≤ constS d θ τ * (2 * (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
              ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^
                (2 * β / (2 * β + (d : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_np (mul_nonneg hκ.le
                (Real.rpow_nonneg hlog_pos.le _))) zero_le_two) hS_pos.le
        _ = 2 * constS d θ τ * κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
              ((n : ℝ) * ((θ / constC1) * localDensity hP x)) ^ (2 * β / (2 * β + (d : ℝ))) := by
            ring
    refine hstep1.trans_eq ?_
    rw [Real.mul_rpow hn_pos.le (by positivity),
      Real.mul_rpow (by positivity) hpx_pos.le,
      Real.div_rpow hlog_pos.le hn_pos.le]
    have hn_split : (n : ℝ) ^ (2 * β / (2 * β + (d : ℝ))) / (n : ℝ) =
        ((n : ℝ) ^ ((d : ℝ) / (2 * β + (d : ℝ))))⁻¹ := by
      have hmul_n : (n : ℝ) ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          (n : ℝ) ^ (2 * β / (2 * β + (d : ℝ))) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, hexp_sum, Real.rpow_one]
      have hn_rpow_ne : (n : ℝ) ^ ((d : ℝ) / (2 * β + (d : ℝ))) ≠ 0 :=
        (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hn_pos.ne', hn_rpow_ne]
      linarith
    calc 2 * constS d θ τ * κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
          ((n : ℝ) ^ (2 * β / (2 * β + (d : ℝ))) *
            ((θ / constC1) ^ (2 * β / (2 * β + (d : ℝ))) *
              (localDensity hP x) ^ (2 * β / (2 * β + (d : ℝ))))) / (n : ℝ)
        = 2 * constS d θ τ * κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
            ((n : ℝ) ^ (2 * β / (2 * β + (d : ℝ))) / (n : ℝ)) *
            (θ / constC1) ^ (2 * β / (2 * β + (d : ℝ))) *
            (localDensity hP x) ^ (2 * β / (2 * β + (d : ℝ))) := by ring
      _ = (2 * constS d θ τ * κ *
            (logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) /
              (n : ℝ) ^ ((d : ℝ) / (2 * β + (d : ℝ)))) *
            (θ / constC1) ^ (2 * β / (2 * β + (d : ℝ)))) *
            (localDensity hP x) ^ (2 * β / (2 * β + (d : ℝ))) := by
          rw [hn_split, div_eq_mul_inv]; ring
  have hpx_pow :
      ((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) / constV d τ) *
        (θ / constC1) ^ (2 * β / (d : ℝ)) * (constV d τ * logArg / (n : ℝ)) ≤
        localDensity hP x := by
    have h1 : constV d τ * logArg / (n : ℝ) ≤ (ℓ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hℓ_lo hn_pos.le
    calc ((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) / constV d τ) *
          (θ / constC1) ^ (2 * β / (d : ℝ)) * (constV d τ * logArg / (n : ℝ))
        ≤ ((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) / constV d τ) *
            (θ / constC1) ^ (2 * β / (d : ℝ)) * ((ℓ : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ localDensity hP x := by
          rw [mem_highDensityLevel_iff] at hx4
          have : ((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) / constV d τ) *
              (θ / constC1) ^ (2 * β / (d : ℝ)) * ((ℓ : ℝ) / (n : ℝ)) =
              ((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) / constV d τ) *
                (θ / constC1) ^ (2 * β / (d : ℝ)) * (ℓ : ℝ) / (n : ℝ) := by ring
          exact this ▸ hx4
  have hpx_dv :
      (2 * constS d θ τ * κ) *
        ((θ / constC1) ^ (2 * β / (2 * β + (d : ℝ))) *
          (logArg / (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ)))) ≤
        (localDensity hP x) ^ ((d : ℝ) / (2 * β + (d : ℝ))) := by
    have hcoef_eq :
        (((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) / constV d τ) *
          (θ / constC1) ^ (2 * β / (d : ℝ)) * (constV d τ * logArg / (n : ℝ))) =
          (2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) *
            ((θ / constC1) ^ (2 * β / (d : ℝ)) * (logArg / (n : ℝ))) := by
      field_simp [hV_pos.ne']
    have hpow := Real.rpow_le_rpow (by positivity) (hcoef_eq ▸ hpx_pow)
      (by positivity : 0 ≤ (d : ℝ) / (2 * β + (d : ℝ)))
    have hexp1 : (2 * β + (d : ℝ)) / (d : ℝ) * ((d : ℝ) / (2 * β + (d : ℝ))) = 1 := by
      field_simp [hd_pos.ne', hv_pos.ne']
    have hexp2 :
        2 * β / (d : ℝ) * ((d : ℝ) / (2 * β + (d : ℝ))) = 2 * β / (2 * β + (d : ℝ)) := by
      field_simp [hd_pos.ne', hv_pos.ne']
    have hleft :
        (((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ))) *
          ((θ / constC1) ^ (2 * β / (d : ℝ)) * (logArg / (n : ℝ)))) ^
          ((d : ℝ) / (2 * β + (d : ℝ))) =
        (2 * constS d θ τ * κ) *
          ((θ / constC1) ^ (2 * β / (2 * β + (d : ℝ))) *
            (logArg / (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ)))) := by
      have ha_nn : 0 ≤ (2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      have hb_nn : 0 ≤ (θ / constC1) ^ (2 * β / (d : ℝ)) * (logArg / (n : ℝ)) := by positivity
      rw [Real.mul_rpow ha_nn hb_nn,
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (div_nonneg hlog_pos.le hn_pos.le),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        hexp1, hexp2, Real.rpow_one]
    exact hleft ▸ hpow
  have hfin_le : (2 * constS d θ τ * κ *
      ((θ / constC1) ^ (2 * β / (2 * β + (d : ℝ))) *
        (logArg / (n : ℝ)) ^ ((d : ℝ) / (2 * β + (d : ℝ))))) *
      (localDensity hP x) ^ (2 * β / (2 * β + (d : ℝ))) ≤ localDensity hP x := by
    have hmul := mul_le_mul_of_nonneg_right hpx_dv
      (Real.rpow_nonneg hpx_pos.le (2 * β / (2 * β + (d : ℝ))))
    rwa [← Real.rpow_add hpx_pos, hexp_sum, Real.rpow_one] at hmul
  rw [mem_varHighDensitySet_iff]
  exact hLHS.trans (le_trans (le_of_eq (by ring)) hfin_le)

/-- Low-density quantile ball radius lower bound: if `P ∈ InLocalMassClass D θ`, `x ∈ P.support`,
`1 ≤ k ≤ n`, and `localDensity hP x ≤ α_p * k / n` (`0 < α_p`), then
`min ((constC1 / (α_p * θ)) ^ (1 / d)) 1 ≤ ζ_{c₁ k / n}^P(x)` in `ℝ≥0∞`. -/
theorem lem_bounded_below_zeta_low_density {d n k : ℕ} (hd : 1 ≤ d) {D θ αp : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hαp : 0 < αp) {x : EuclideanSpace ℝ (Fin d)}
    (hx_supp : x ∈ P.support) (hx : localDensity hP x ≤ αp * (k : ℝ) / (n : ℝ)) :
    ENNReal.ofReal (min ((constC1 / (αp * θ)) ^ (1 / (d : ℝ))) 1) ≤
      quantileBallRadius P (constC1 * (k : ℝ) / (n : ℝ)) x := by
  have _hprob := hP.isProbabilityMeasure
  have hθ := hP.theta_pos
  have hc1 := constC1_pos_lt_one.1
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let hminus : ℝ := constC1 * (k : ℝ) / (n : ℝ)
  have hhminus_pos : 0 < hminus := div_pos (mul_pos hc1 hk_pos) hn_pos
  have hhminus_lt : hminus < 1 := by
    have hkn_real : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
    dsimp [hminus]
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_right hc1.le hkn_real).trans_lt constC1_pos_lt_one.2
  have hq_lt_top : quantileBallRadius P hminus x < ⊤ :=
    quantileBallRadius_lt_top_of_lt_one P hhminus_lt x
  have hq_pos : 0 < quantileBallRadius P hminus x :=
    quantileBallRadius_pos_of_absCont hd P hP.absolutelyContinuous hhminus_pos x
  let ζ : ℝ := (quantileBallRadius P hminus x).toReal
  have hζ_pos : 0 < ζ := ENNReal.toReal_pos hq_pos.ne' hq_lt_top.ne
  have hζ_eq : ENNReal.ofReal ζ = quantileBallRadius P hminus x :=
    ENNReal.ofReal_toReal hq_lt_top.ne
  rw [← hζ_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hζ1 : 1 ≤ ζ
  · exact (min_le_right _ _).trans hζ1
  · have hζ_lt : ζ < 1 := not_le.mp hζ1
    have hballζ : P.real (Metric.closedBall x ζ) = hminus :=
      measureReal_closedBall_quantileBallRadius_eq hd P hP.absolutelyContinuous
        hhminus_pos hhminus_lt x
    have hup := hballζ ▸ localMass_upper hP hx_supp ⟨hζ_pos, hζ_lt.le⟩
    have hle_zd : constC1 / (αp * θ) ≤ ζ ^ d := by
      have h1 : constC1 * (k : ℝ) / (n : ℝ) ≤ θ * (αp * (k : ℝ) / (n : ℝ)) * ζ ^ d :=
        hup.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hθ.le)
          (pow_nonneg hζ_pos.le d))
      have hkn_pos : 0 < (k : ℝ) / (n : ℝ) := div_pos hk_pos hn_pos
      have h2 : constC1 * ((k : ℝ) / (n : ℝ)) ≤ ζ ^ d * (αp * θ) * ((k : ℝ) / (n : ℝ)) := by
        calc constC1 * ((k : ℝ) / (n : ℝ))
            = constC1 * (k : ℝ) / (n : ℝ) := by ring
          _ ≤ θ * (αp * (k : ℝ) / (n : ℝ)) * ζ ^ d := h1
          _ = ζ ^ d * (αp * θ) * ((k : ℝ) / (n : ℝ)) := by ring
      have h3 := le_of_mul_le_mul_right h2 hkn_pos
      exact (div_le_iff₀ (mul_pos hαp hθ)).mpr (by linarith)
    have hrpow := Real.rpow_le_rpow (by positivity) hle_zd (one_div_pos.mpr hd_pos).le
    rw [← Real.rpow_natCast ζ d, ← Real.rpow_mul hζ_pos.le,
      mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrpow
    exact (min_le_left _ _).trans hrpow

/-- Low-density `knnDensityEst` upper bound on `lowerRadiusEvent d n k P`: if
`P ∈ InLocalMassClass D θ`, `x ∈ P.support`, `1 ≤ k ≤ n`, `0 < α_p`, and
`localDensity hP x ≤ α_p * k / n`, then on `lowerRadiusEvent d n k P`,
`knnDensityEst n k X x ≤ max (α_p * θ / constC1) 1 * (k / n)`. -/
theorem knnDensityEst_le_of_low_density {d n k : ℕ} (hd : 1 ≤ d) {D θ αp : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hαp : 0 < αp)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hL : X ∈ lowerRadiusEvent d n k P)
    {x : EuclideanSpace ℝ (Fin d)} (hx_supp : x ∈ P.support)
    (hx : localDensity hP x ≤ αp * (k : ℝ) / (n : ℝ)) :
    knnDensityEst n k X x ≤ max (αp * θ / constC1) 1 * ((k : ℝ) / (n : ℝ)) := by
  have hθ := hP.theta_pos
  have hc1 := constC1_pos_lt_one.1
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hζ := lem_bounded_below_zeta_low_density hd hP hk1 hkn hαp hx_supp hx
  have hlt_enn := hζ.trans_lt (mem_lowerRadiusEvent_iff.mp hL x)
  have hm_lt : min ((constC1 / (αp * θ)) ^ (1 / (d : ℝ))) 1 < nnDist X x k :=
    (ENNReal.ofReal_lt_ofReal_iff'.mp hlt_enn).1
  have hm_pos : 0 < min ((constC1 / (αp * θ)) ^ (1 / (d : ℝ))) 1 :=
    lt_min (Real.rpow_pos_of_pos (div_pos hc1 (mul_pos hαp hθ)) _) zero_lt_one
  have hpow : (min ((constC1 / (αp * θ)) ^ (1 / (d : ℝ))) 1) ^ d ≤ (nnDist X x k) ^ d :=
    pow_le_pow_left₀ hm_pos.le hm_lt.le d
  have hmin_d : min (constC1 / (αp * θ)) 1 ≤ (nnDist X x k) ^ d := by
    refine le_trans ?_ hpow
    rw [← Real.rpow_natCast _ d]
    by_cases hle : (constC1 / (αp * θ)) ^ (1 / (d : ℝ)) ≤ 1
    · rw [min_eq_left hle, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      exact min_le_left _ _
    · have h1 : 1 ≤ (constC1 / (αp * θ)) ^ (1 / (d : ℝ)) := (not_le.mp hle).le
      rw [min_eq_right h1, Real.one_rpow]
      exact min_le_right _ _
  have hmin_pos : 0 < min (constC1 / (αp * θ)) 1 :=
    lt_min (div_pos hc1 (mul_pos hαp hθ)) zero_lt_one
  rw [knnDensityEst_def, show (k : ℝ) / ((n : ℝ) * (nnDist X x k) ^ d) =
    ((nnDist X x k) ^ d)⁻¹ * ((k : ℝ) / (n : ℝ)) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg k) hn_pos.le)
  calc ((nnDist X x k) ^ d)⁻¹ ≤ (min (constC1 / (αp * θ)) 1)⁻¹ := inv_anti₀ hmin_pos hmin_d
    _ = max (αp * θ / constC1) 1 := by
        rcases le_total (constC1 / (αp * θ)) 1 with h | h
        · rw [min_eq_left h, inv_div]
          have h1 : 1 ≤ αp * θ / constC1 :=
            (one_le_div hc1).mpr ((div_le_one (mul_pos hαp hθ)).mp h)
          rw [max_eq_left h1]
        · rw [min_eq_right h, inv_one]
          have h1 : αp * θ / constC1 ≤ 1 :=
            (div_le_one hc1).mpr ((one_le_div (mul_pos hαp hθ)).mp h)
          rw [max_eq_right h1]

end DensityEstimator

/-! ### 2. Two-sample local $k$-NN estimator and joint measurability -/

section TwoSampleAndMeasurability

/-- Two-sample local `(kP, kQ)`-nearest-neighbor regression estimator, guarded to `0` when
`kP x + kQ x = 0`. -/
@[expose] noncomputable def twoSampleKNN {d n m : ℕ} (kP kQ : EuclideanSpace ℝ (Fin d) → ℕ)
    (XP : Fin n → EuclideanSpace ℝ (Fin d)) (YP : Fin n → ℝ)
    (XQ : Fin m → EuclideanSpace ℝ (Fin d)) (YQ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (((kP x : ℝ) + (kQ x : ℝ))⁻¹) *
    ((kP x : ℝ) * nnEstimator kP XP YP x + (kQ x : ℝ) * nnEstimator kQ XQ YQ x)

/-- Definitional unfolding of `twoSampleKNN`. -/
lemma twoSampleKNN_def {d n m : ℕ} (kP kQ : EuclideanSpace ℝ (Fin d) → ℕ)
    (XP : Fin n → EuclideanSpace ℝ (Fin d)) (YP : Fin n → ℝ)
    (XQ : Fin m → EuclideanSpace ℝ (Fin d)) (YQ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoSampleKNN kP kQ XP YP XQ YQ x =
      (((kP x : ℝ) + (kQ x : ℝ))⁻¹) *
        ((kP x : ℝ) * nnEstimator kP XP YP x + (kQ x : ℝ) * nnEstimator kQ XQ YQ x) := rfl

/-- Explicit neighbor-sum representation of `twoSampleKNN`. -/
theorem twoSampleKNN_eq_sum {d n m : ℕ} (kP kQ : EuclideanSpace ℝ (Fin d) → ℕ)
    (XP : Fin n → EuclideanSpace ℝ (Fin d)) (YP : Fin n → ℝ)
    (XQ : Fin m → EuclideanSpace ℝ (Fin d)) (YQ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoSampleKNN kP kQ XP YP XQ YQ x =
      (((kP x : ℝ) + (kQ x : ℝ))⁻¹) *
        ((∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < kP x, YP (nnOrder XP x i)) +
          (∑ j ∈ Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < kQ x, YQ (nnOrder XQ x j))) := by
  have hmul : ∀ {n₀ : ℕ} (k : ℕ) (X : Fin n₀ → EuclideanSpace ℝ (Fin d)) (Y : Fin n₀ → ℝ),
      (k : ℝ) * nnEstimator (fun _ ↦ k) X Y x =
        ∑ i ∈ Finset.univ.filter fun i : Fin n₀ ↦ (i : ℕ) < k, Y (nnOrder X x i) := by
    intro n₀ k X Y
    by_cases hk : k = 0
    · simp [hk]
    · rw [nnEstimator_apply, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_mul]
  have hP : (kP x : ℝ) * nnEstimator kP XP YP x =
      ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < kP x, YP (nnOrder XP x i) := by
    simpa [nnEstimator_apply] using hmul (kP x) XP YP
  have hQ : (kQ x : ℝ) * nnEstimator kQ XQ YQ x =
      ∑ j ∈ Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < kQ x, YQ (nnOrder XQ x j) := by
    simpa [nnEstimator_apply] using hmul (kQ x) XQ YQ
  rw [twoSampleKNN_def, hP, hQ]

/-- Pointwise convex-combination risk inequality for `twoSampleKNN`: whenever
`1 ≤ kP x + kQ x`, `(twoSampleKNN kP kQ XP YP XQ YQ x - f_star x)^2 ≤`
`wP * (f̂_P(x) - f_star(x))^2 + wQ * (f̂_Q(x) - f_star(x))^2`. -/
theorem twoSampleKNN_sub_sq_le {d n m : ℕ} (kP kQ : EuclideanSpace ℝ (Fin d) → ℕ)
    (XP : Fin n → EuclideanSpace ℝ (Fin d)) (YP : Fin n → ℝ)
    (XQ : Fin m → EuclideanSpace ℝ (Fin d)) (YQ : Fin m → ℝ)
    (f_star : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hk : 1 ≤ kP x + kQ x) :
    let wP := (kP x : ℝ) / ((kP x : ℝ) + (kQ x : ℝ))
    let wQ := (kQ x : ℝ) / ((kP x : ℝ) + (kQ x : ℝ))
    (twoSampleKNN kP kQ XP YP XQ YQ x - f_star x) ^ 2 ≤
      wP * (nnEstimator kP XP YP x - f_star x) ^ 2 +
        wQ * (nnEstimator kQ XQ YQ x - f_star x) ^ 2 := by
  have hden : 0 < (kP x : ℝ) + (kQ x : ℝ) := by exact_mod_cast hk
  let wP : ℝ := (kP x : ℝ) / ((kP x : ℝ) + (kQ x : ℝ))
  let wQ : ℝ := (kQ x : ℝ) / ((kP x : ℝ) + (kQ x : ℝ))
  have hwP : 0 ≤ wP := div_nonneg (Nat.cast_nonneg _) hden.le
  have hwQ : 0 ≤ wQ := div_nonneg (Nat.cast_nonneg _) hden.le
  have hw_sum : wP + wQ = 1 := by dsimp [wP, wQ]; field_simp [hden.ne']
  have hdiff : twoSampleKNN kP kQ XP YP XQ YQ x - f_star x =
      wP * (nnEstimator kP XP YP x - f_star x) + wQ * (nnEstimator kQ XQ YQ x - f_star x) := by
    rw [twoSampleKNN_def]; dsimp [wP, wQ]; field_simp [hden.ne']; ring
  rw [hdiff]
  have hsq : 0 ≤ wP * wQ * ((nnEstimator kP XP YP x - f_star x) -
      (nnEstimator kQ XQ YQ x - f_star x)) ^ 2 :=
    mul_nonneg (mul_nonneg hwP hwQ) (sq_nonneg _)
  have hident :
      wP * (nnEstimator kP XP YP x - f_star x) ^ 2 + wQ * (nnEstimator kQ XQ YQ x - f_star x) ^ 2 -
        (wP * (nnEstimator kP XP YP x - f_star x) + wQ * (nnEstimator kQ XQ YQ x - f_star x)) ^ 2 =
        wP * wQ * ((nnEstimator kP XP YP x - f_star x) -
          (nnEstimator kQ XQ YQ x - f_star x)) ^ 2 := by
    calc wP * (nnEstimator kP XP YP x - f_star x) ^ 2 +
          wQ * (nnEstimator kQ XQ YQ x - f_star x) ^ 2 -
          (wP * (nnEstimator kP XP YP x - f_star x) +
            wQ * (nnEstimator kQ XQ YQ x - f_star x)) ^ 2
        = (wP + wQ) * (wP * (nnEstimator kP XP YP x - f_star x) ^ 2 +
            wQ * (nnEstimator kQ XQ YQ x - f_star x) ^ 2) -
            (wP * (nnEstimator kP XP YP x - f_star x) +
              wQ * (nnEstimator kQ XQ YQ x - f_star x)) ^ 2 := by rw [hw_sum, one_mul]
      _ = wP * wQ * ((nnEstimator kP XP YP x - f_star x) -
            (nnEstimator kQ XQ YQ x - f_star x)) ^ 2 := by ring
  linarith

/-- Uniform pointwise bound on `nnEstimator` for fixed sample `(X, Y)`. -/
lemma abs_nnEstimator_le {d n : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |nnEstimator k X Y x| ≤ ∑ i : Fin n, |Y i| := by
  rw [nnEstimator_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  by_cases hk0 : k x = 0
  · simp [hk0, Finset.sum_nonneg]
  · have hk1 : (1 : ℝ) ≤ (k x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hinv : (k x : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    have hsum_abs : |∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
          Y (nnOrder X x i)| ≤
        ∑ i : Fin n, |Y i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun i : Fin n ↦ (i : ℕ) < k x) Finset.univ)
        (fun i _ _ ↦ abs_nonneg (Y (nnOrder X x i)))
      refine hsub.trans_eq ?_
      exact Fintype.sum_equiv (nnOrder X x) _ _ fun _ ↦ rfl
    exact (mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hinv)

/-- Uniform pointwise bound on `twoSampleKNN` for fixed samples `(XP, YP, XQ, YQ)`. -/
lemma abs_twoSampleKNN_le {d n m : ℕ} (kP kQ : EuclideanSpace ℝ (Fin d) → ℕ)
    (XP : Fin n → EuclideanSpace ℝ (Fin d)) (YP : Fin n → ℝ)
    (XQ : Fin m → EuclideanSpace ℝ (Fin d)) (YQ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |twoSampleKNN kP kQ XP YP XQ YQ x| ≤ (∑ i : Fin n, |YP i|) + ∑ j : Fin m, |YQ j| := by
  have hP := abs_nnEstimator_le kP XP YP x
  have hQ := abs_nnEstimator_le kQ XQ YQ x
  by_cases h0 : kP x + kQ x = 0
  · have hP0 : kP x = 0 := by omega
    have hQ0 : kQ x = 0 := by omega
    simp only [twoSampleKNN_def, hP0, hQ0, Nat.cast_zero, add_zero, inv_zero, zero_mul, abs_zero]
    positivity
  · have hk1 : 1 ≤ kP x + kQ x := Nat.pos_of_ne_zero h0
    have hden : 0 < (kP x : ℝ) + (kQ x : ℝ) := by exact_mod_cast hk1
    let wP := (kP x : ℝ) / ((kP x : ℝ) + (kQ x : ℝ))
    let wQ := (kQ x : ℝ) / ((kP x : ℝ) + (kQ x : ℝ))
    have hwP : 0 ≤ wP := div_nonneg (Nat.cast_nonneg _) hden.le
    have hwQ : 0 ≤ wQ := div_nonneg (Nat.cast_nonneg _) hden.le
    have hw_sum : wP + wQ = 1 := by dsimp [wP, wQ]; field_simp [hden.ne']
    have hwP1 : wP ≤ 1 := by linarith
    have hwQ1 : wQ ≤ 1 := by linarith
    have heq : twoSampleKNN kP kQ XP YP XQ YQ x =
        wP * nnEstimator kP XP YP x + wQ * nnEstimator kQ XQ YQ x := by
      rw [twoSampleKNN_def]; dsimp [wP, wQ]; field_simp [hden.ne']
    rw [heq]
    calc |wP * nnEstimator kP XP YP x + wQ * nnEstimator kQ XQ YQ x|
        ≤ |wP * nnEstimator kP XP YP x| + |wQ * nnEstimator kQ XQ YQ x| := abs_add_le _ _
      _ = wP * |nnEstimator kP XP YP x| + wQ * |nnEstimator kQ XQ YQ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hwP, abs_of_nonneg hwQ]
      _ ≤ 1 * (∑ i : Fin n, |YP i|) + 1 * (∑ j : Fin m, |YQ j|) :=
          add_le_add (mul_le_mul hwP1 hP (abs_nonneg _) zero_le_one)
            (mul_le_mul hwQ1 hQ (abs_nonneg _) zero_le_one)
      _ = (∑ i : Fin n, |YP i|) + ∑ j : Fin m, |YQ j| := by ring

/-- Joint measurability of `(X, z) ↦ nnOrder X z` on `(Fin n → E) × E` for any
`MeasurableSpace (Equiv.Perm (Fin n))`. -/
theorem measurable_uncurry_nnOrder {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E] {n : ℕ}
    (_mPerm : MeasurableSpace (Equiv.Perm (Fin n))) :
    @Measurable ((Fin n → E) × E) (Equiv.Perm (Fin n)) _ _mPerm
      (fun p : (Fin n → E) × E ↦ nnOrder p.1 p.2) := by
  have hdist : ∀ i : Fin n, Measurable (fun p : (Fin n → E) × E ↦ dist p.2 (p.1 i)) := fun i ↦
    (continuous_snd.dist ((continuous_apply i).comp continuous_fst)).measurable
  have hkey : ∀ a b : Fin n, MeasurableSet {p : (Fin n → E) × E | nnKeyLt p.1 p.2 a b} :=
    fun a b ↦ by
      have hlt : MeasurableSet {p : (Fin n → E) × E | dist p.2 (p.1 a) < dist p.2 (p.1 b)} :=
        measurableSet_lt (hdist a) (hdist b)
      have heq : MeasurableSet {p : (Fin n → E) × E | dist p.2 (p.1 a) = dist p.2 (p.1 b)} :=
        measurableSet_eq_fun (hdist a) (hdist b)
      have hconst : MeasurableSet {p : (Fin n → E) × E | a < b} := by
        by_cases hab : a < b <;> simp [hab]
      simpa [nnKeyLt_def, Set.ofPred_or, Set.ofPred_and] using hlt.union (heq.inter hconst)
  have hfiber : ∀ σ : Equiv.Perm (Fin n),
      MeasurableSet {p : (Fin n → E) × E | nnOrder p.1 p.2 = σ} := fun σ ↦ by
    have hset : {p : (Fin n → E) × E | nnOrder p.1 p.2 = σ} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j,
          {p : (Fin n → E) × E | nnKeyLt p.1 p.2 (σ i) (σ j)} := by
      ext p; simp [nnOrder_eq_iff]
    rw [hset]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ hkey (σ i) (σ j)
  intro s _
  have hpre : (fun p : (Fin n → E) × E ↦ nnOrder p.1 p.2) ⁻¹' s =
      ⋃ σ ∈ s, {p : (Fin n → E) × E | nnOrder p.1 p.2 = σ} := by
    ext p; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun σ _ ↦ hfiber σ

/-- Joint measurability of `(X, z) ↦ nnDist X z k` on `(Fin n → E) × E`. -/
@[scoped fun_prop]
theorem measurable_uncurry_nnDist {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E] {n : ℕ} (k : ℕ) :
    Measurable (fun p : (Fin n → E) × E ↦ nnDist p.1 p.2 k) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    have hord : Measurable (fun p : (Fin n → E) × E ↦ nnOrder p.1 p.2) :=
      measurable_uncurry_nnOrder ⊤
    have hrepr : (fun p : (Fin n → E) × E ↦ nnDist p.1 p.2 k) =
        fun p ↦ ∑ σ : Equiv.Perm (Fin n),
          if nnOrder p.1 p.2 = σ then dist p.2 (p.1 (σ ⟨k - 1, by omega⟩)) else 0 := by
      funext p
      rw [nnDist_of_pos_le hk.1 hk.2, Finset.sum_eq_single (nnOrder p.1 p.2)]
      · simp
      · intro σ _ hne; simp [hne.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hrepr]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact hord (MeasurableSet.singleton σ)
    · exact (continuous_snd.dist
        ((continuous_apply (σ ⟨k - 1, by omega⟩)).comp continuous_fst)).measurable
  · have hzero : (fun p : (Fin n → E) × E ↦ nnDist p.1 p.2 k) = fun _ ↦ 0 := by
      funext p; rw [nnDist_def]; exact dite_eq_right hk
    rw [hzero]; exact measurable_const

/-- Joint measurability of `(X, z) ↦ knnDensityEst n ℓ X z`. -/
@[fun_prop]
theorem measurable_uncurry_knnDensityEst {d n ℓ : ℕ} :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      knnDensityEst n ℓ p.1 p.2) := by
  simp_rw [knnDensityEst_def]
  exact measurable_const.div (measurable_const.mul ((measurable_uncurry_nnDist ℓ).pow_const d))

/-- Joint measurability of `(X, z) ↦ localKNbr n logArg β κ (knnDensityEst n ℓ X) z`. -/
@[fun_prop]
theorem measurable_uncurry_localKNbr {d n ℓ : ℕ} (logArg β κ : ℝ) :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      localKNbr n logArg β κ (knnDensityEst n ℓ p.1) p.2) := by
  simp_rw [localKNbr_def]
  have hceil : Measurable (fun p :
      (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Nat.ceil (κ * logArg ^ ((d : ℝ) / (2 * β + (d : ℝ))) *
        ((n : ℝ) * knnDensityEst n ℓ p.1 p.2) ^ (2 * β / (2 * β + (d : ℝ))))) :=
    Nat.ceil_mono.measurable.comp (measurable_const.mul
      ((measurable_const.mul measurable_uncurry_knnDensityEst).pow_const _))
  exact measurable_const.min (hceil.max measurable_const)

/-- Joint measurability of `(X, Y, z) ↦ nnEstimator (k X) X Y z` whenever `k` is jointly
measurable and bounded by `n`. -/
theorem measurable_uncurry_nnEstimator {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E] {n : ℕ} (k : (Fin n → E) → E → ℕ)
    (hk_meas : Measurable (Function.uncurry k)) (hk_le : ∀ X z, k X z ≤ n) :
    Measurable (fun p : ((Fin n → E) × (Fin n → ℝ)) × E ↦
      nnEstimator (k p.1.1) p.1.1 p.1.2 p.2) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hord : Measurable (fun p : ((Fin n → E) × (Fin n → ℝ)) × E ↦ nnOrder p.1.1 p.2) :=
    (measurable_uncurry_nnOrder ⊤).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hk_comp : Measurable (fun p : ((Fin n → E) × (Fin n → ℝ)) × E ↦ k p.1.1 p.2) :=
    hk_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hrepr : (fun p : ((Fin n → E) × (Fin n → ℝ)) × E ↦
        nnEstimator (k p.1.1) p.1.1 p.1.2 p.2) =
      fun p ↦ ∑ m ∈ Finset.range (n + 1), ∑ σ : Equiv.Perm (Fin n),
        if k p.1.1 p.2 = m ∧ nnOrder p.1.1 p.2 = σ then
          (m : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m, p.1.2 (σ i)
        else 0 := by
    funext p
    have hm_mem : k p.1.1 p.2 ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le p.1.1 p.2))
    rw [Finset.sum_eq_single (k p.1.1 p.2) (fun m _ hm ↦ Finset.sum_eq_zero fun σ _ ↦ by
        simp [hm.symm]) (fun hnot ↦ (hnot hm_mem).elim)]
    rw [Finset.sum_eq_single (nnOrder p.1.1 p.2) (fun σ _ hσ ↦ by simp [hσ.symm])
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    simp [nnEstimator_apply]
  rw [hrepr]
  refine Finset.measurable_sum _ fun m _ ↦ Finset.measurable_sum Finset.univ fun σ _ ↦
    Measurable.ite ?_ ?_ measurable_const
  · exact (hk_comp (MeasurableSet.singleton m)).inter (hord (MeasurableSet.singleton σ))
  · refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact (measurable_pi_apply (σ i)).comp (measurable_snd.comp measurable_fst)

/-- Joint measurability of `twoSampleKNN` in `((XP, YP), (XQ, YQ), x)` whenever `kP` and `kQ`
are jointly measurable and bounded by `n` and `m`. -/
theorem measurable_uncurry_twoSampleKNN {d n m : ℕ}
    (kP : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ)
    (kQ : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ)
    (hkP_meas : Measurable (Function.uncurry kP)) (hkQ_meas : Measurable (Function.uncurry kQ))
    (hkP_le : ∀ XP x, kP XP x ≤ n) (hkQ_le : ∀ XQ x, kQ XQ x ≤ m) :
    Measurable (fun p :
        ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
        EuclideanSpace ℝ (Fin d) ↦
      twoSampleKNN (kP p.1.1) (kQ p.2.1.1) p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
  let kP' := fun p :
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
      ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
      EuclideanSpace ℝ (Fin d) ↦ kP p.1.1 p.2.2
  let kQ' := fun p :
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
      ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
      EuclideanSpace ℝ (Fin d) ↦ kQ p.2.1.1 p.2.2
  have hkP' : Measurable kP' :=
    hkP_meas.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hkQ' : Measurable kQ' :=
    hkQ_meas.comp
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  have hestP : Measurable (fun p :
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
      ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
      EuclideanSpace ℝ (Fin d) ↦
      nnEstimator (kP p.1.1) p.1.1 p.1.2 p.2.2) :=
    (measurable_uncurry_nnEstimator kP hkP_meas hkP_le).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hestQ : Measurable (fun p :
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
      ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) ×
      EuclideanSpace ℝ (Fin d) ↦
      nnEstimator (kQ p.2.1.1) p.2.1.1 p.2.1.2 p.2.2) :=
    (measurable_uncurry_nnEstimator kQ hkQ_meas hkQ_le).comp
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  simp_rw [twoSampleKNN_def]
  exact (((hcast.comp hkP').add (hcast.comp hkQ')).inv).mul
    (((hcast.comp hkP').mul hestP).add ((hcast.comp hkQ').mul hestQ))

/-- For fixed samples and any `f_star ∈ holderBall d L β`, `x ↦ (twoSampleKNN ... x - f_star x)^2`
is `Q`-integrable for every probability measure `Q` whenever `kP` and `kQ` are measurable in `x`
and `kP ≤ n`, `kQ ≤ m`. -/
theorem integrable_sq_twoSampleKNN_sub {d n m : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (kP : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ)
    (kQ : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ)
    (hkP_meas : Measurable (Function.uncurry kP)) (hkQ_meas : Measurable (Function.uncurry kQ))
    (hkP_le : ∀ XP x, kP XP x ≤ n) (hkQ_le : ∀ XQ x, kQ XQ x ≤ m)
    (XP : Fin n → EuclideanSpace ℝ (Fin d)) (YP : Fin n → ℝ)
    (XQ : Fin m → EuclideanSpace ℝ (Fin d)) (YQ : Fin m → ℝ)
    {L β : ℝ} (hβ : 0 < β) {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f_star ∈ holderBall d L β) :
    Integrable (fun x ↦ (twoSampleKNN (kP XP) (kQ XQ) XP YP XQ YQ x - f_star x) ^ 2) Q := by
  have hm_est : Measurable (fun x ↦ twoSampleKNN (kP XP) (kQ XQ) XP YP XQ YQ x) :=
    (measurable_uncurry_twoSampleKNN kP kQ hkP_meas hkQ_meas hkP_le hkQ_le).comp
      ((measurable_const (a := (XP, YP))).prodMk
        ((measurable_const (a := (XQ, YQ))).prodMk measurable_id))
  have hm_diff : Measurable (fun x ↦ (twoSampleKNN (kP XP) (kQ XQ) XP YP XQ YQ x - f_star x) ^ 2) :=
    ((hm_est.sub (measurable_of_mem_holderBall hβ hf)).pow_const 2)
  let M : ℝ := ((∑ i : Fin n, |YP i|) + (∑ j : Fin m, |YQ j|) + L) ^ 2
  refine (integrable_const M).mono' hm_diff.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have habs := abs_twoSampleKNN_le (kP XP) (kQ XQ) XP YP XQ YQ x
  have hfx := abs_le_of_mem_holderBall hf x
  have hdiff : |twoSampleKNN (kP XP) (kQ XQ) XP YP XQ YQ x - f_star x| ≤
      (∑ i : Fin n, |YP i|) + (∑ j : Fin m, |YQ j|) + L :=
    (abs_sub _ _).trans (add_le_add habs hfx)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2

end TwoSampleAndMeasurability

end Papers.arxiv_2603_05897
