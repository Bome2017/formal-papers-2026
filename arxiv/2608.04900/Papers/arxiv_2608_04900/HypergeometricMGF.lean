module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongchan Lee, Ilmun Kim, "A Sharper
   Hoeffding Bound for Weighted Sums of Exchangeable Random Variables", arXiv:2608.04900,
   https://arxiv.org/abs/2608.04900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import TauCeti.Probability.Distributions.Hypergeometric.Complement
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry

/-!
# Centered Hypergeometric Log-MGF and Martingale Variance Proxy Bounds

This module formalizes Hoeffding's moment-generating function bound for bounded zero-mean random
variables, the centered hypergeometric cumulant-generating function `hypergeomCenteredCGF`, its
parameter-swap (`K ↔ m`), complement (`m ↔ N - m`), and uniform fixed-size subset intersection
identities, and the sampling-without-replacement martingale log-MGF bound in terms of the harmonic
square-sum variance factor `hypergeomVarFactor`.

## Main declarations

* `Papers.arxiv_2608_04900.hoeffding_mgf_le`: Hoeffding's MGF bound
  `∫ ω, exp (θ * Z ω) ∂μ ≤ exp (θ ^ 2 * (b - a) ^ 2 / 8)` for zero-mean `Z ∈ [a, b]` a.s.
* `Papers.arxiv_2608_04900.hypergeomVarFactor`: the symmetric without-replacement variance factor
  `((N : ℝ) - min m (N - m)) ^ 2 * ∑ l ∈ Finset.Ico (N - min m (N - m)) N, ((l : ℝ) ^ 2)⁻¹`,
  with `hypergeomVarFactor_def`, `hypergeomVarFactor_sub_self`, `hypergeomVarFactor_nonneg`,
  `hypergeomVarFactor_pos`, `hypergeomVarFactor_two_one`, and `hypergeomVarFactor_four_two`.
* `Papers.arxiv_2608_04900.hypergeomCenteredCGF`: the centered hypergeometric cumulant-generating
  function `log ∫ h, exp (t * (h - K * m / N)) ∂hypergeometricMeasure N K m`, with
  `hypergeomCenteredCGF_def`, `hypergeomCenteredMGF_ge_one`, `hypergeomCenteredMGF_pos`,
  `exp_hypergeomCenteredCGF`, `hypergeomCenteredCGF_zero`, `hypergeomCenteredCGF_nonneg`,
  `hypergeomCenteredCGF_comm`, `hypergeomCenteredCGF_sub_self`,
  `sum_powersetCard_card_inter_div_choose_eq_mgf`,
  `sum_powersetCard_inter_div_eq_exp_hypergeomCenteredCGF`, and
  `log_integral_powersetCard_card_inter_eq_hypergeomCenteredCGF`.
* `Papers.arxiv_2608_04900.hypergeomCenteredCGF_le`,
  `Papers.arxiv_2608_04900.hypergeometricMeasure_mgf_le_varFactor`,
  `Papers.arxiv_2608_04900.hypergeometricMeasure_hasSubgaussianMGF_varFactor`, and
  `HasLaw.cgf_hypergeometric_centered_le`: centered hypergeometric MGF, log-MGF,
  and `HasSubgaussianMGF` bounds with variance proxy `hypergeomVarFactor N m`.

## Source correspondence

* `Revision1/Arxiv/Arxiv.tex`:
  - `\label{lem:hoeffding}` (lines 447–454): `Papers.arxiv_2608_04900.hoeffding_mgf_le`.
  - `\label{remark}` (lines 190–213) and slice/two-level hypergeometric reduction (lines 294–315,
    409–439): `Papers.arxiv_2608_04900.hypergeomCenteredCGF`,
    `Papers.arxiv_2608_04900.hypergeomCenteredMGF_pos`,
    `Papers.arxiv_2608_04900.exp_hypergeomCenteredCGF`,
    `Papers.arxiv_2608_04900.hypergeomCenteredCGF_comm`
    (via `TauCeti.Probability.hypergeometricMeasure_comm`),
    `Papers.arxiv_2608_04900.sum_powersetCard_card_inter_div_choose_eq_mgf`,
    `Papers.arxiv_2608_04900.sum_powersetCard_inter_div_eq_exp_hypergeomCenteredCGF`,
    `Papers.arxiv_2608_04900.log_integral_powersetCard_card_inter_eq_hypergeomCenteredCGF`.
  - `\label{lem:hypergeom}` (lines 525–569): `Papers.arxiv_2608_04900.hypergeomVarFactor`,
    `Papers.arxiv_2608_04900.hypergeomCenteredCGF_le`,
    `Papers.arxiv_2608_04900.hypergeometricMeasure_mgf_le_varFactor`,
    `Papers.arxiv_2608_04900.hypergeometricMeasure_hasSubgaussianMGF_varFactor`,
    `Papers.arxiv_2608_04900.HasLaw.cgf_hypergeometric_centered_le`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_04900

/-! ### 1. Hoeffding's Lemma for Zero-Mean Bounded Random Variables -/

/-- For a real random variable `Z` on a probability space with expectation zero and values almost
surely in `Set.Icc a b`, the moment-generating function at `θ` is at most
`exp (θ ^ 2 * (b - a) ^ 2 / 8)`. -/
theorem hoeffding_mgf_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {a b : ℝ} (hZ_meas : AEMeasurable Z μ)
    (hZ_mean : ∫ ω, Z ω ∂μ = 0)
    (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc a b) (θ : ℝ) :
    ∫ ω, Real.exp (θ * Z ω) ∂μ ≤ Real.exp (θ ^ 2 * (b - a) ^ 2 / 8) := by
  obtain ⟨_, hω⟩ := hZ_mem.exists
  have hab : a ≤ b := hω.1.trans hω.2
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    hZ_meas hZ_mem hZ_mean
  refine (hsg.mgf_le θ).trans_eq ?_
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
    Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  congr 1
  ring

/-! ### 2. Without-Replacement Hypergeometric Variance Factor -/

/-- The symmetric without-replacement martingale variance factor
`(N - min m (N - m)) ^ 2 * ∑ l ∈ Finset.Ico (N - min m (N - m)) N, (l ^ 2)⁻¹`
associated with population size `N` and sample size `m`. -/
def hypergeomVarFactor (N m : ℕ) : ℝ :=
  ((N : ℝ) - (min m (N - m) : ℕ)) ^ 2 *
    ∑ l ∈ Finset.Ico (N - min m (N - m)) N, ((l : ℝ) ^ 2)⁻¹

/-- Explicit formula for `hypergeomVarFactor`. -/
theorem hypergeomVarFactor_def (N m : ℕ) :
    hypergeomVarFactor N m =
      ((N : ℝ) - (min m (N - m) : ℕ)) ^ 2 *
        ∑ l ∈ Finset.Ico (N - min m (N - m)) N, ((l : ℝ) ^ 2)⁻¹ :=
  rfl

@[simp, grind =]
theorem hypergeomVarFactor_zero_right (N : ℕ) :
    hypergeomVarFactor N 0 = 0 := by
  simp [hypergeomVarFactor_def]

@[simp, grind =]
theorem hypergeomVarFactor_self (N : ℕ) :
    hypergeomVarFactor N N = 0 := by
  simp [hypergeomVarFactor_def]

/-- Complement symmetry `m ↔ N - m` of `hypergeomVarFactor` when `m ≤ N`. -/
@[simp, grind =]
theorem hypergeomVarFactor_sub_self {N m : ℕ} (hm : m ≤ N) :
    hypergeomVarFactor N (N - m) = hypergeomVarFactor N m := by
  rw [hypergeomVarFactor_def, hypergeomVarFactor_def, Nat.sub_sub_self hm, min_comm]

/-- When `m ≤ N - m`, the minimum in `hypergeomVarFactor N m` simplifies to `m`. -/
theorem hypergeomVarFactor_of_le {N m : ℕ} (hm : m ≤ N - m) :
    hypergeomVarFactor N m =
      ((N : ℝ) - (m : ℝ)) ^ 2 * ∑ l ∈ Finset.Ico (N - m) N, ((l : ℝ) ^ 2)⁻¹ := by
  rw [hypergeomVarFactor_def, min_eq_left hm]

/-- The variance factor `hypergeomVarFactor N m` is nonnegative for all `N` and `m`. -/
theorem hypergeomVarFactor_nonneg (N m : ℕ) :
    0 ≤ hypergeomVarFactor N m := by
  rw [hypergeomVarFactor_def]
  positivity

/-- For `1 ≤ m < N`, the variance factor `hypergeomVarFactor N m` is strictly positive. -/
theorem hypergeomVarFactor_pos {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    0 < hypergeomVarFactor N m := by
  rw [hypergeomVarFactor_def]
  set s : ℕ := min m (N - m)
  have hs1 : 1 ≤ s := le_min hm1 (by omega)
  have hsN : s < N := lt_of_le_of_lt (min_le_left _ _) hmN
  have hs_real : (s : ℝ) < (N : ℝ) := by exact_mod_cast hsN
  have hsq_pos : 0 < ((N : ℝ) - (s : ℝ)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs_real)
  have hsum_pos : 0 < ∑ l ∈ Finset.Ico (N - s) N, ((l : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_pos' (fun l _ ↦ by positivity) ⟨N - s, ?_, ?_⟩
    · exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    · have hNs_pos : (0 : ℝ) < ((N - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
  exact mul_pos hsq_pos hsum_pos

@[simp, grind =]
theorem hypergeomVarFactor_two_one :
    hypergeomVarFactor 2 1 = 1 := by
  norm_num [hypergeomVarFactor_def]

/-- For population size `4` and sample size `2`, `hypergeomVarFactor 4 2 = 13 / 9`, strictly
smaller than Serfling's telescoping bound `2 * (1 - 1 / 4) = 3 / 2`. -/
theorem hypergeomVarFactor_four_two :
    hypergeomVarFactor 4 2 = 13 / 9 := by
  norm_num [hypergeomVarFactor_def, Finset.sum_Ico_succ_top]

/-! ### 3. Centered Hypergeometric Log-MGF and Subset-Intersection Bridge -/

private lemma map_marked_sub_hypergeometricMeasure {N K m : ℕ} (hm : m ≤ N) :
    (TauCeti.Probability.hypergeometricMeasure N K m).map (fun h ↦ K - h) =
      TauCeti.Probability.hypergeometricMeasure N K (N - m) := by
  rw [TauCeti.Probability.hypergeometricMeasure_comm N K m,
    TauCeti.Probability.map_sub_hypergeometricMeasure hm,
    TauCeti.Probability.hypergeometricMeasure_comm N (N - m) K]

/-- The cumulant-generating function (log-MGF) of a hypergeometric random variable with parameters
`(N, K, m)` centered by its mean `K * m / N`:
`log ∫ h, exp (t * (h - K * m / N)) ∂hypergeometricMeasure N K m`. -/
def hypergeomCenteredCGF (N K m : ℕ) (t : ℝ) : ℝ :=
  Real.log (∫ h : ℕ, Real.exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))
    ∂TauCeti.Probability.hypergeometricMeasure N K m)

/-- Explicit formula for `hypergeomCenteredCGF`. -/
theorem hypergeomCenteredCGF_def (N K m : ℕ) (t : ℝ) :
    hypergeomCenteredCGF N K m t =
      Real.log (∫ h : ℕ, Real.exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))
        ∂TauCeti.Probability.hypergeometricMeasure N K m) :=
  rfl

private lemma integral_cast_hypergeometricMeasure {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    ∫ h : ℕ, (h : ℝ) ∂TauCeti.Probability.hypergeometricMeasure N K m =
      (K : ℝ) * (m : ℝ) / (N : ℝ) := by
  have hmean := TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure
    (N := N) (K := K) (n := m) hK hm
  rw [integral_map (by fun_prop) (by fun_prop)] at hmean
  simpa [mul_comm (m : ℝ) (K : ℝ)] using hmean

/-- For `K ≤ N` and `m ≤ N`, the centered hypergeometric moment-generating function is at least
`1` at every `t : ℝ`. -/
theorem hypergeomCenteredMGF_ge_one {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) (t : ℝ) :
    1 ≤ ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))
      ∂TauCeti.Probability.hypergeometricMeasure N K m := by
  let μ := TauCeti.Probability.hypergeometricMeasure N K m
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hm
  have hint_lin : Integrable (fun h : ℕ ↦ 1 + t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ))) μ :=
    TauCeti.Probability.integrable_hypergeometricMeasure _ N K m
  have hint_exp :
      Integrable (fun h : ℕ ↦ Real.exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))) μ :=
    TauCeti.Probability.integrable_hypergeometricMeasure _ N K m
  have hmono :
      ∫ h : ℕ, (1 + t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ))) ∂μ ≤
        ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ))) ∂μ :=
    integral_mono hint_lin hint_exp fun h ↦ by
      linarith [Real.add_one_le_exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))]
  have hlin_eq : ∫ h : ℕ, (1 + t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ))) ∂μ = 1 := by
    have hint_cast : Integrable (fun h : ℕ ↦ (h : ℝ)) μ :=
      TauCeti.Probability.integrable_hypergeometricMeasure _ N K m
    have hint_sub : Integrable (fun h : ℕ ↦ (h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)) μ :=
      TauCeti.Probability.integrable_hypergeometricMeasure _ N K m
    rw [integral_add (integrable_const 1) (hint_sub.const_mul t), integral_const_mul,
      integral_sub hint_cast (integrable_const _), integral_cast_hypergeometricMeasure hK hm]
    simp
  linarith

/-- For `K ≤ N` and `m ≤ N`, the centered hypergeometric moment-generating function is strictly
positive, ensuring `Real.log` in `hypergeomCenteredCGF` is always evaluated on `(0, ∞)`. -/
theorem hypergeomCenteredMGF_pos {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) (t : ℝ) :
    0 < ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))
      ∂TauCeti.Probability.hypergeometricMeasure N K m :=
  zero_lt_one.trans_le (hypergeomCenteredMGF_ge_one hK hm t)

/-- Exponentiating `hypergeomCenteredCGF N K m t` recovers the centered hypergeometric
moment-generating function whenever `K ≤ N` and `m ≤ N`. -/
@[simp, grind =]
theorem exp_hypergeomCenteredCGF {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) (t : ℝ) :
    Real.exp (hypergeomCenteredCGF N K m t) =
      ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))
        ∂TauCeti.Probability.hypergeometricMeasure N K m := by
  rw [hypergeomCenteredCGF_def, Real.exp_log (hypergeomCenteredMGF_pos hK hm t)]

/-- At `t = 0`, the centered hypergeometric cumulant-generating function vanishes whenever
`K ≤ N` and `m ≤ N`. -/
@[simp, grind =]
theorem hypergeomCenteredCGF_zero {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    hypergeomCenteredCGF N K m 0 = 0 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K m) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hm
  simp [hypergeomCenteredCGF_def]

/-- For `K ≤ N` and `m ≤ N`, the centered hypergeometric cumulant-generating function is
nonnegative for all `t : ℝ`. -/
theorem hypergeomCenteredCGF_nonneg {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) (t : ℝ) :
    0 ≤ hypergeomCenteredCGF N K m t :=
  Real.log_nonneg (hypergeomCenteredMGF_ge_one hK hm t)

/-- Marked-count and sample-size symmetry (`K ↔ m`) of `hypergeomCenteredCGF`. -/
theorem hypergeomCenteredCGF_comm (N K m : ℕ) (t : ℝ) :
    hypergeomCenteredCGF N K m t = hypergeomCenteredCGF N m K t := by
  rw [hypergeomCenteredCGF_def, hypergeomCenteredCGF_def,
    TauCeti.Probability.hypergeometricMeasure_comm N K m]
  congr 2
  ext h
  rw [mul_comm (K : ℝ) (m : ℝ)]

private lemma integral_exp_hypergeometricMeasure_sub_self
    {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) (t : ℝ) :
    ∫ j : ℕ, Real.exp (t * ((j : ℝ) - (K : ℝ) * ((N - m : ℕ) : ℝ) / (N : ℝ)))
        ∂TauCeti.Probability.hypergeometricMeasure N K (N - m) =
      ∫ h : ℕ, Real.exp ((-t) * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))
        ∂TauCeti.Probability.hypergeometricMeasure N K m := by
  rw [← map_marked_sub_hypergeometricMeasure hm,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  refine integral_congr_ae (ae_iff_of_countable.mpr fun h hh ↦ ?_)
  dsimp only
  have hhK : h ≤ K :=
    ((TauCeti.Probability.hypergeometricMeasure_singleton_ne_zero_iff hK h).mp hh).1
  rw [Nat.cast_sub hhK, Nat.cast_sub hm]
  by_cases hN0 : N = 0
  · subst hN0
    have hK0 : K = 0 := Nat.eq_zero_of_le_zero hK
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hK0 hm0
    have hh0 : h = 0 := Nat.eq_zero_of_le_zero hhK
    subst hh0
    simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    congr 1
    field_simp [hN_ne]
    ring

/-- Sample-complement symmetry of `hypergeomCenteredCGF`: replacing sample size `m` by `N - m`
negates the tilt parameter `t` when `K ≤ N` and `m ≤ N`. -/
theorem hypergeomCenteredCGF_sub_self {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) (t : ℝ) :
    hypergeomCenteredCGF N K (N - m) t = hypergeomCenteredCGF N K m (-t) := by
  rw [hypergeomCenteredCGF_def, hypergeomCenteredCGF_def,
    integral_exp_hypergeometricMeasure_sub_self hK hm t]

/-- For a subset `A ⊆ Fin N` of cardinality `m`, averaging `exp (t * (#(S ∩ A) - k * m / N))`
uniformly over all `k`-element subsets `S` of `Fin N` equals the centered moment-generating
function of `hypergeometricMeasure N k m` at `t`. -/
theorem sum_powersetCard_card_inter_div_choose_eq_mgf
    {N k m : ℕ} {A : Finset (Fin N)} (hA : #A = m) (t : ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        Real.exp (t * ((#(S ∩ A) : ℝ) - (k : ℝ) * (m : ℝ) / (N : ℝ)))) /
      (N.choose k : ℝ) =
      ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (k : ℝ) * (m : ℝ) / (N : ℝ)))
        ∂TauCeti.Probability.hypergeometricMeasure N k m := by
  let _ : MeasurableSpace (Finset (Fin N)) := ⊤
  let _ : MeasurableSingletonClass (Finset (Fin N)) := ⟨fun _ ↦ trivial⟩
  have hmap := Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin N)) A k
  simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter, hA] at hmap
  rw [TauCeti.Probability.hypergeometricMeasure_comm N k m, ← hmap,
    integral_map (Finset.aemeasurable_uniformOn_finset _ _)
      Measurable.of_discrete.aestronglyMeasurable,
    Finset.integral_uniformOn_finset]
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    inv_mul_eq_div]

/-- For `k ≤ N` and a subset `A ⊆ Fin N` of cardinality `m`, the average of
`exp (t * (#(S ∩ A) - k * m / N))` over all `k`-element subsets `S` of `Fin N` equals
`exp (hypergeomCenteredCGF N k m t)`. -/
theorem sum_powersetCard_inter_div_eq_exp_hypergeomCenteredCGF
    {N k m : ℕ} (hk : k ≤ N) {A : Finset (Fin N)} (hA : #A = m) (t : ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        Real.exp (t * ((#(S ∩ A) : ℝ) - (k : ℝ) * (m : ℝ) / (N : ℝ)))) /
      (N.choose k : ℝ) =
      Real.exp (hypergeomCenteredCGF N k m t) := by
  have hm : m ≤ N := by
    rw [← hA]
    simpa using A.card_le_univ
  rw [sum_powersetCard_card_inter_div_choose_eq_mgf hA t, exp_hypergeomCenteredCGF hk hm t]

/-- For `k ≤ N` and a subset `A ⊆ Fin N` of cardinality `m`, the logarithm of the average of
`exp (t * (#(S ∩ A) - k * m / N))` over all `k`-element subsets `S` of `Fin N` equals
`hypergeomCenteredCGF N k m t`. -/
theorem log_integral_powersetCard_card_inter_eq_hypergeomCenteredCGF
    {N k m : ℕ} (hk : k ≤ N) {A : Finset (Fin N)} (hA : #A = m) (t : ℝ) :
    Real.log
        ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            Real.exp (t * ((#(S ∩ A) : ℝ) - (k : ℝ) * (m : ℝ) / (N : ℝ)))) /
          (N.choose k : ℝ)) =
      hypergeomCenteredCGF N k m t := by
  rw [sum_powersetCard_inter_div_eq_exp_hypergeomCenteredCGF hk hA t, Real.log_exp]

/-! ### 4. Sequential Martingale MGF and Log-MGF Bounds -/

private lemma bernoulli_centered_mgf_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (θ : ℝ) :
    μ * Real.exp (θ * (1 - μ)) + (1 - μ) * Real.exp (θ * (-μ)) ≤
      Real.exp (θ ^ 2 / 8) := by
  let ν : Measure Bool :=
    ENNReal.ofReal μ • Measure.dirac true + ENNReal.ofReal (1 - μ) • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff]
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_add hμ0
      (sub_nonneg.mpr hμ1)]
    norm_num
  let Z : Bool → ℝ := fun b ↦ if b then 1 - μ else -μ
  have hint_dirac (f : Bool → ℝ) :
      ∫ b, f b ∂ν = μ * f true + (1 - μ) * f false := by
    have h1 : Integrable f (ENNReal.ofReal μ • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable f (ENNReal.ofReal (1 - μ) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hμ0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hμ1), smul_eq_mul, smul_eq_mul]
  have hZ_mean : ∫ b, Z b ∂ν = 0 := by
    rw [hint_dirac]
    dsimp [Z]
    ring
  have hZ_mem : ∀ᵐ b ∂ν, Z b ∈ Set.Icc (-μ) (1 - μ) := by
    refine Filter.Eventually.of_forall fun b ↦ ?_
    cases b <;> simp [Z]
  have hbound := hoeffding_mgf_le Measurable.of_discrete.aemeasurable hZ_mean hZ_mem θ
  rw [hint_dirac] at hbound
  refine (le_of_eq_of_le ?_ hbound).trans_eq ?_
  · dsimp [Z]
  · congr 1
    ring

private lemma integral_hypergeometricMeasure_succ_draw
    {N K s : ℕ} (hK1 : 1 ≤ K) (hKN : K < N) (hs : s + 1 ≤ N) (f : ℕ → ℝ) :
    ∫ h : ℕ, f h ∂TauCeti.Probability.hypergeometricMeasure N K (s + 1) =
      ((K : ℝ) / (N : ℝ)) *
          (∫ j : ℕ, f (j + 1) ∂TauCeti.Probability.hypergeometricMeasure (N - 1) (K - 1) s) +
        (((N - K : ℕ) : ℝ) / (N : ℝ)) *
          (∫ j : ℕ, f j ∂TauCeti.Probability.hypergeometricMeasure (N - 1) K s) := by
  have hK_le : K ≤ N := hKN.le
  have hKm1_le : K - 1 ≤ N - 1 := by omega
  have hK_le_pred : K ≤ N - 1 := by omega
  have hs_le_pred : s ≤ N - 1 := by omega
  rw [TauCeti.Probability.integral_hypergeometricMeasure f hK_le,
    TauCeti.Probability.integral_hypergeometricMeasure (fun j ↦ f (j + 1)) hKm1_le,
    TauCeti.Probability.integral_hypergeometricMeasure f hK_le_pred]
  simp only [smul_eq_mul]
  have hchooseN_succ_ne : (N.choose (s + 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hs
  have hchoose_pred_ne : ((N - 1).choose s : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hs_le_pred
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  have habsorb_N : ((s + 1 : ℕ) : ℝ) * (N.choose (s + 1) : ℝ) =
      (N : ℝ) * ((N - 1).choose s : ℝ) := by
    have hnat := Nat.descFactorial_mul_choose (m := 1) (Nat.succ_pos s) N
    simp only [Nat.descFactorial_one] at hnat
    exact_mod_cast hnat
  have hL :
      ((s + 1 : ℕ) : ℝ) * (N.choose (s + 1) : ℝ) *
        ∑ h ∈ Finset.range (s + 2),
          (TauCeti.Probability.hypergeometricWeight N K (s + 1) h).toReal * f h =
        ∑ h ∈ Finset.range (s + 2),
          ((s + 1 : ℕ) : ℝ) * (K.choose h : ℝ) * ((N - K).choose (s + 1 - h) : ℝ) * f h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hle : h ≤ s + 1 := Finset.mem_range_succ_iff.mp hh
    rw [TauCeti.Probability.hypergeometricWeight_of_le hle, ENNReal.toReal_div,
      ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]
    field_simp [hchooseN_succ_ne]
  have hsplit :
      ∑ h ∈ Finset.range (s + 2),
          ((s + 1 : ℕ) : ℝ) * (K.choose h : ℝ) * ((N - K).choose (s + 1 - h) : ℝ) * f h =
        (∑ h ∈ Finset.range (s + 2),
            (h : ℝ) * (K.choose h : ℝ) * ((N - K).choose (s + 1 - h) : ℝ) * f h) +
          ∑ h ∈ Finset.range (s + 2),
            ((s + 1 - h : ℕ) : ℝ) * (K.choose h : ℝ) *
              ((N - K).choose (s + 1 - h) : ℝ) * f h := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hle : h ≤ s + 1 := Finset.mem_range_succ_iff.mp hh
    rw [Nat.cast_sub hle]
    ring
  have hsum1 :
      ∑ h ∈ Finset.range (s + 2),
          (h : ℝ) * (K.choose h : ℝ) * ((N - K).choose (s + 1 - h) : ℝ) * f h =
        (K : ℝ) * ((N - 1).choose s : ℝ) *
          ∑ j ∈ Finset.range (s + 1),
            (TauCeti.Probability.hypergeometricWeight (N - 1) (K - 1) s j).toReal * f (j + 1) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ s := Finset.mem_range_succ_iff.mp hj
    have habs_K : ((j + 1 : ℕ) : ℝ) * (K.choose (j + 1) : ℝ) =
        (K : ℝ) * ((K - 1).choose j : ℝ) := by
      have hnat := Nat.descFactorial_mul_choose (m := 1) (Nat.succ_pos j) K
      simp only [Nat.descFactorial_one] at hnat
      exact_mod_cast hnat
    have hsub_NK : N - 1 - (K - 1) = N - K := by omega
    rw [TauCeti.Probability.hypergeometricWeight_of_le hjle, hsub_NK, ENNReal.toReal_div,
      ENNReal.toReal_mul, Nat.succ_sub_succ_eq_sub]
    simp only [ENNReal.toReal_natCast]
    calc ((j + 1 : ℕ) : ℝ) * (K.choose (j + 1) : ℝ) * ((N - K).choose (s - j) : ℝ) * f (j + 1)
        = (K : ℝ) * ((K - 1).choose j : ℝ) * ((N - K).choose (s - j) : ℝ) * f (j + 1) := by
            rw [habs_K]
      _ = (K : ℝ) * ((N - 1).choose s : ℝ) *
            (((K - 1).choose j : ℝ) * ((N - K).choose (s - j) : ℝ) /
              ((N - 1).choose s : ℝ) * f (j + 1)) := by
            field_simp [hchoose_pred_ne]
  have hsum2 :
      ∑ h ∈ Finset.range (s + 2),
          ((s + 1 - h : ℕ) : ℝ) * (K.choose h : ℝ) * ((N - K).choose (s + 1 - h) : ℝ) * f h =
        ((N - K : ℕ) : ℝ) * ((N - 1).choose s : ℝ) *
          ∑ j ∈ Finset.range (s + 1),
            (TauCeti.Probability.hypergeometricWeight (N - 1) K s j).toReal * f j := by
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul,
      add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ s := Finset.mem_range_succ_iff.mp hj
    have habs_NK : ((s + 1 - j : ℕ) : ℝ) * ((N - K).choose (s + 1 - j) : ℝ) =
        ((N - K : ℕ) : ℝ) * ((N - 1 - K).choose (s - j) : ℝ) := by
      have hnat := Nat.descFactorial_mul_choose (m := 1) (by omega : 1 ≤ s + 1 - j) (N - K)
      have h1 : s + 1 - j - 1 = s - j := by omega
      have h2 : N - K - 1 = N - 1 - K := by omega
      simp only [Nat.descFactorial_one, h1, h2] at hnat
      exact_mod_cast hnat
    rw [TauCeti.Probability.hypergeometricWeight_of_le hjle, ENNReal.toReal_div,
      ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]
    calc ((s + 1 - j : ℕ) : ℝ) * (K.choose j : ℝ) * ((N - K).choose (s + 1 - j) : ℝ) * f j
        = (K.choose j : ℝ) * (((s + 1 - j : ℕ) : ℝ) * ((N - K).choose (s + 1 - j) : ℝ)) * f j := by
            ring
      _ = (K.choose j : ℝ) * (((N - K : ℕ) : ℝ) * ((N - 1 - K).choose (s - j) : ℝ)) * f j := by
            rw [habs_NK]
      _ = ((N - K : ℕ) : ℝ) * ((N - 1).choose s : ℝ) *
            ((K.choose j : ℝ) * ((N - 1 - K).choose (s - j) : ℝ) /
              ((N - 1).choose s : ℝ) * f j) := by
            field_simp [hchoose_pred_ne]
  have hmul_eq :
      ((N : ℝ) * ((N - 1).choose s : ℝ)) *
        ∑ h ∈ Finset.range (s + 2),
          (TauCeti.Probability.hypergeometricWeight N K (s + 1) h).toReal * f h =
        ((N : ℝ) * ((N - 1).choose s : ℝ)) *
          (((K : ℝ) / (N : ℝ)) *
              (∑ j ∈ Finset.range (s + 1),
                (TauCeti.Probability.hypergeometricWeight (N - 1) (K - 1) s j).toReal * f (j + 1)) +
            (((N - K : ℕ) : ℝ) / (N : ℝ)) *
              (∑ j ∈ Finset.range (s + 1),
                (TauCeti.Probability.hypergeometricWeight (N - 1) K s j).toReal * f j)) := by
    nth_rw 1 [← habsorb_N]
    rw [hL, hsplit, hsum1, hsum2]
    field_simp [hN_ne]
  exact mul_left_cancel₀ (mul_ne_zero hN_ne hchoose_pred_ne) hmul_eq

private lemma hypergeometricMeasure_mgf_succ_step
    {N K d : ℕ} (hK : K ≤ N) (hd : d + 1 < N) (t : ℝ)
    (hprev : ∀ K' ≤ N - 1,
      ∫ j : ℕ, Real.exp (t * ((j : ℝ) - (d : ℝ) * ((K' : ℝ) / ((N - 1 : ℕ) : ℝ))))
        ∂TauCeti.Probability.hypergeometricMeasure (N - 1) K' d ≤
        Real.exp (t ^ 2 / 8 *
          ((((N - 1 : ℕ) : ℝ) - (d : ℝ)) ^ 2 *
            ∑ l ∈ Finset.Ico (N - 1 - d) (N - 1), ((l : ℝ) ^ 2)⁻¹))) :
    ∫ h : ℕ, Real.exp (t * ((h : ℝ) - ((d + 1 : ℕ) : ℝ) * ((K : ℝ) / (N : ℝ))))
        ∂TauCeti.Probability.hypergeometricMeasure N K (d + 1) ≤
      Real.exp (t ^ 2 / 8 *
        (((N : ℝ) - ((d + 1 : ℕ) : ℝ)) ^ 2 *
          ∑ l ∈ Finset.Ico (N - (d + 1)) N, ((l : ℝ) ^ 2)⁻¹)) := by
  have hnonneg_rhs :
      0 ≤ t ^ 2 / 8 *
        (((N : ℝ) - ((d + 1 : ℕ) : ℝ)) ^ 2 *
          ∑ l ∈ Finset.Ico (N - (d + 1)) N, ((l : ℝ) ^ 2)⁻¹) := by
    positivity
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · rw [TauCeti.Probability.hypergeometricMeasure_zero_marked hd.le]
    simpa using hnonneg_rhs
  · rcases eq_or_lt_of_le hK with rfl | hKN
    · have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [TauCeti.Probability.hypergeometricMeasure_full_marked hd.le, integral_dirac,
        div_self hK_ne, mul_one, sub_self, mul_zero, Real.exp_zero]
      exact Real.one_le_exp hnonneg_rhs
    · have hN2 : 2 ≤ N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      set μ : ℝ := (K : ℝ) / (N : ℝ)
      set θ : ℝ := t * (((N : ℝ) - ((d + 1 : ℕ) : ℝ)) / ((N : ℝ) - 1))
      have hμ0 : 0 ≤ μ := by positivity
      have hμ1 : μ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hKN.le) hN_pos.le
      have h1_sub_μ : ((N - K : ℕ) : ℝ) / (N : ℝ) = 1 - μ := by
        rw [Nat.cast_sub hKN.le]
        dsimp [μ]
        field_simp [hN_pos.ne']
      rw [integral_hypergeometricMeasure_succ_draw hKpos hKN hd.le, h1_sub_μ]
      have hexp_hit : ∀ j : ℕ,
          Real.exp (t * (((j + 1 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) * μ)) =
            Real.exp (θ * (1 - μ)) *
              Real.exp (t * ((j : ℝ) - (d : ℝ) * (((K - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)))) := by
        intro j
        rw [← Real.exp_add]
        congr 1
        rw [Nat.cast_sub hKpos, Nat.cast_sub (by omega : 1 ≤ N)]
        dsimp [θ, μ]
        push_cast
        field_simp [hN_pos.ne', hNm1_pos.ne']
        ring
      have hexp_miss : ∀ j : ℕ,
          Real.exp (t * ((j : ℝ) - ((d + 1 : ℕ) : ℝ) * μ)) =
            Real.exp (θ * (-μ)) *
              Real.exp (t * ((j : ℝ) - (d : ℝ) * ((K : ℝ) / ((N - 1 : ℕ) : ℝ)))) := by
        intro j
        rw [← Real.exp_add]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ N)]
        dsimp [θ, μ]
        push_cast
        field_simp [hN_pos.ne', hNm1_pos.ne']
        ring
      simp only [hexp_hit, hexp_miss, integral_const_mul]
      set B : ℝ := Real.exp (t ^ 2 / 8 *
        ((((N - 1 : ℕ) : ℝ) - (d : ℝ)) ^ 2 *
          ∑ l ∈ Finset.Ico (N - 1 - d) (N - 1), ((l : ℝ) ^ 2)⁻¹))
      have hih_hit := hprev (K - 1) (by omega)
      have hih_miss := hprev K (by omega)
      have hstep1 :
          μ * (Real.exp (θ * (1 - μ)) *
              ∫ j : ℕ, Real.exp (t * ((j : ℝ) - (d : ℝ) * (((K - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))))
                ∂TauCeti.Probability.hypergeometricMeasure (N - 1) (K - 1) d) +
            (1 - μ) * (Real.exp (θ * (-μ)) *
              ∫ j : ℕ, Real.exp (t * ((j : ℝ) - (d : ℝ) * ((K : ℝ) / ((N - 1 : ℕ) : ℝ))))
                ∂TauCeti.Probability.hypergeometricMeasure (N - 1) K d) ≤
            (μ * Real.exp (θ * (1 - μ)) + (1 - μ) * Real.exp (θ * (-μ))) * B := by
        have h1 : 0 ≤ μ * Real.exp (θ * (1 - μ)) := mul_nonneg hμ0 (Real.exp_pos _).le
        have h2 : 0 ≤ (1 - μ) * Real.exp (θ * (-μ)) :=
          mul_nonneg (sub_nonneg.mpr hμ1) (Real.exp_pos _).le
        nlinarith
      have hbern := bernoulli_centered_mgf_le hμ0 hμ1 θ
      refine hstep1.trans ((mul_le_mul_of_nonneg_right hbern (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add]
      congr 1
      have hIco_eq : Finset.Ico (N - (d + 1)) N =
          insert (N - 1) (Finset.Ico (N - 1 - d) (N - 1)) := by
        ext l
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hIco_sum : ∑ l ∈ Finset.Ico (N - (d + 1)) N, ((l : ℝ) ^ 2)⁻¹ =
          (((N - 1 : ℕ) : ℝ) ^ 2)⁻¹ + ∑ l ∈ Finset.Ico (N - 1 - d) (N - 1), ((l : ℝ) ^ 2)⁻¹ := by
        rw [hIco_eq, Finset.sum_insert (by simp)]
      rw [hIco_sum, Nat.cast_sub (by omega : 1 ≤ N)]
      dsimp [θ]
      push_cast
      field_simp [hNm1_pos.ne']
      ring

private lemma hypergeometricMeasure_mgf_le_seq
    {N K s : ℕ} (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s < N) (t : ℝ) :
    ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))))
        ∂TauCeti.Probability.hypergeometricMeasure N K s ≤
      Real.exp (t ^ 2 / 8 *
        (((N : ℝ) - (s : ℝ)) ^ 2 * ∑ l ∈ Finset.Ico (N - s) N, ((l : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs1
  rw [add_comm 1 d] at hsN ⊢
  clear hs1
  induction d generalizing N K t with
  | zero =>
    refine hypergeometricMeasure_mgf_succ_step hK hsN t fun K' hK' ↦ ?_
    rw [TauCeti.Probability.hypergeometricMeasure_zero_sample hK']
    simp
  | succ d ih =>
    exact hypergeometricMeasure_mgf_succ_step hK hsN t fun K' hK' ↦
      ih hK' t (by omega)

/-- For `K ≤ N`, `1 ≤ m < N`, and `t : ℝ`, the moment-generating function of the centered
hypergeometric count `h - m * (K / N)` under `hypergeometricMeasure N K m` is at most
`exp (t ^ 2 / 8 * hypergeomVarFactor N m)`. -/
theorem hypergeometricMeasure_mgf_le_varFactor
    {N K m : ℕ} (hK : K ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) (t : ℝ) :
    ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ))))
        ∂TauCeti.Probability.hypergeometricMeasure N K m ≤
      Real.exp (t ^ 2 / 8 * hypergeomVarFactor N m) := by
  rcases le_or_gt m (N - m) with hm_half | hm_half
  · rw [hypergeomVarFactor_of_le hm_half]
    exact hypergeometricMeasure_mgf_le_seq hK hm1 hmN t
  · have hsub_le : N - m ≤ N - (N - m) := by omega
    have hsub_ge : 1 ≤ N - m := Nat.sub_pos_of_lt hmN
    have hsub_lt : N - m < N := Nat.sub_lt (Nat.zero_lt_of_lt hmN) hm1
    have hsym := integral_exp_hypergeometricMeasure_sub_self hK hmN.le (-t)
    rw [neg_neg] at hsym
    have heq_mean :
        (∫ h : ℕ, Real.exp (t * ((h : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ))))
            ∂TauCeti.Probability.hypergeometricMeasure N K m) =
          ∫ j : ℕ, Real.exp ((-t) * ((j : ℝ) - ((N - m : ℕ) : ℝ) * ((K : ℝ) / (N : ℝ))))
            ∂TauCeti.Probability.hypergeometricMeasure N K (N - m) := by
      calc ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ))))
            ∂TauCeti.Probability.hypergeometricMeasure N K m
          = ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))
              ∂TauCeti.Probability.hypergeometricMeasure N K m := by
            congr 1; ext h; congr 2; ring
        _ = ∫ j : ℕ, Real.exp ((-t) * ((j : ℝ) - (K : ℝ) * ((N - m : ℕ) : ℝ) / (N : ℝ)))
              ∂TauCeti.Probability.hypergeometricMeasure N K (N - m) := hsym.symm
        _ = ∫ j : ℕ, Real.exp ((-t) * ((j : ℝ) - ((N - m : ℕ) : ℝ) * ((K : ℝ) / (N : ℝ))))
              ∂TauCeti.Probability.hypergeometricMeasure N K (N - m) := by
            congr 1; ext j; congr 2; ring
    rw [heq_mean, ← hypergeomVarFactor_sub_self hmN.le, hypergeomVarFactor_of_le hsub_le]
    refine (hypergeometricMeasure_mgf_le_seq hK hsub_ge hsub_lt (-t)).trans_eq ?_
    congr 1
    ring

/-- For `K ≤ N`, `1 ≤ m < N`, and `t : ℝ`, the centered hypergeometric cumulant-generating
function `hypergeomCenteredCGF N K m t` is at most `t ^ 2 / 8 * hypergeomVarFactor N m`. -/
theorem hypergeomCenteredCGF_le
    {N K m : ℕ} (hK : K ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) (t : ℝ) :
    hypergeomCenteredCGF N K m t ≤ t ^ 2 / 8 * hypergeomVarFactor N m := by
  rw [hypergeomCenteredCGF_def, Real.log_le_iff_le_exp (hypergeomCenteredMGF_pos hK hmN.le t)]
  refine (le_of_eq ?_).trans (hypergeometricMeasure_mgf_le_varFactor hK hm1 hmN t)
  congr 1
  ext h
  congr 2
  ring

/-- For `K ≤ N` and `1 ≤ m < N`, the centered count `h ↦ h - m * (K / N)` under
`hypergeometricMeasure N K m` has sub-Gaussian MGF with variance parameter
`Real.toNNReal (hypergeomVarFactor N m / 4)`. -/
theorem hypergeometricMeasure_hasSubgaussianMGF_varFactor
    {N K m : ℕ} (hK : K ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) :
    HasSubgaussianMGF
      (fun h : ℕ ↦ (h : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ)))
      (Real.toNNReal (hypergeomVarFactor N m / 4))
      (TauCeti.Probability.hypergeometricMeasure N K m) := by
  have hv : 0 ≤ hypergeomVarFactor N m / 4 :=
    div_nonneg (hypergeomVarFactor_nonneg N m) (by norm_num)
  refine ⟨fun t ↦ TauCeti.Probability.integrable_hypergeometricMeasure _ N K m, fun t ↦ ?_⟩
  rw [mgf, Real.coe_toNNReal _ hv]
  refine (hypergeometricMeasure_mgf_le_varFactor hK hm1 hmN t).trans_eq ?_
  congr 1
  ring

/-! ### 5. Random-Variable `HasLaw` Interfaces -/

namespace HasLaw

/-- If `H` has law `hypergeometricMeasure N K m` under `P` with `K ≤ N` and `m ≤ N`, then the
centered moment-generating function of `H` is strictly positive for every `t : ℝ`. -/
theorem mgf_hypergeometric_centered_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ℕ}
    {N K m : ℕ}
    (hH : HasLaw H (TauCeti.Probability.hypergeometricMeasure N K m) P)
    (hK : K ≤ N) (hm : m ≤ N) (t : ℝ) :
    0 < ∫ ω, Real.exp (t * ((H ω : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ)))) ∂P := by
  have hmap :
      ∫ ω, Real.exp (t * ((H ω : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ)))) ∂P =
        ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (K : ℝ) * (m : ℝ) / (N : ℝ)))
          ∂TauCeti.Probability.hypergeometricMeasure N K m := by
    rw [← hH.map_eq, integral_map hH.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    congr 1
    ext h
    congr 2
    ring
  rw [hmap]
  exact hypergeomCenteredMGF_pos hK hm t

/-- If `H` has law `hypergeometricMeasure N K m` under `P` with `K ≤ N` and `1 ≤ m < N`, then
the moment-generating function of `H - m * (K / N)` at `t` is bounded by
`exp (t ^ 2 / 8 * hypergeomVarFactor N m)`. -/
theorem mgf_hypergeometric_centered_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ℕ}
    {N K m : ℕ}
    (hH : HasLaw H (TauCeti.Probability.hypergeometricMeasure N K m) P)
    (hK : K ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) (t : ℝ) :
    ∫ ω, Real.exp (t * ((H ω : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ)))) ∂P ≤
      Real.exp (t ^ 2 / 8 * hypergeomVarFactor N m) := by
  have hmap :
      ∫ ω, Real.exp (t * ((H ω : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ)))) ∂P =
        ∫ h : ℕ, Real.exp (t * ((h : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ))))
          ∂TauCeti.Probability.hypergeometricMeasure N K m := by
    rw [← hH.map_eq, integral_map hH.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hmap]
  exact hypergeometricMeasure_mgf_le_varFactor hK hm1 hmN t

/-- If `H` has law `hypergeometricMeasure N K m` under `P` with `K ≤ N` and `1 ≤ m < N`, then
the cumulant-generating function of `H - m * (K / N)` at `t` is bounded by
`t ^ 2 / 8 * hypergeomVarFactor N m`. -/
theorem cgf_hypergeometric_centered_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ℕ}
    {N K m : ℕ}
    (hH : HasLaw H (TauCeti.Probability.hypergeometricMeasure N K m) P)
    (hK : K ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) (t : ℝ) :
    Real.log (∫ ω, Real.exp (t * ((H ω : ℝ) - (m : ℝ) * ((K : ℝ) / (N : ℝ)))) ∂P) ≤
      t ^ 2 / 8 * hypergeomVarFactor N m := by
  rw [Real.log_le_iff_le_exp (HasLaw.mgf_hypergeometric_centered_pos hH hK hmN.le t)]
  exact HasLaw.mgf_hypergeometric_centered_le hH hK hm1 hmN t

end HasLaw

end Papers.arxiv_2608_04900
