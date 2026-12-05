module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter T. J. Bradshaw, Marcus Gouveia, Jonte
   R. Hance, "How to unitarily map between any two pure states with a single closed-form
   exponential", arXiv:2604.16285 (v1), https://arxiv.org/abs/2604.16285. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.Exponential
public import Papers.arxiv_2604_16285.Annihilating
public import Papers.arxiv_2604_16285.Defs
public import Papers.arxiv_2604_16285.Generators
public import Papers.arxiv_2604_16285.SpectralProjectors
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Closed-Form Unitary Exponentials for `t(a; b)`

Formalizes the closed-form operator exponentials and unitarity results in Section 5 of Bradshaw,
Gouveia, and Hance (`arXiv:2604.16285v1`), in both the non-collinear regime `H(a, b) ≠ 0`
(including Rodrigues' rotation formula when `ω(a, b) = 0`) and the collinear regime
`H(a, b) = 0, t(a; b) ≠ 0`, as well as unconditional unitarity `H ≃ₗᵢ[ℂ] H` for every real
multiple of `t(a; b)` without requiring completeness of `H`, recalling the canonical
`PaperLib` theorems.

## Main results

- `Papers.«arxiv-2604.16285».exp_smul_unitaryGenerator_eq_proj`,
  `Papers.«arxiv-2604.16285».exp_smul_unitaryGenerator_closed_form`: Case i spectral and
  closed-form exponential (eq. (19)).
- `Papers.«arxiv-2604.16285».bigMetric_eq_bigInner_of_symplecticForm_eq_zero`,
  `Papers.«arxiv-2604.16285».exp_smul_unitaryGenerator_rodrigues`,
  `Papers.«arxiv-2604.16285».exp_smul_unitaryGenerator_rodrigues_bigInner`: Rodrigues' rotation
  formula when `ω(a, b) = 0` (eqs. (20)–(21)).
- `Papers.«arxiv-2604.16285».exp_edge_smul_unitaryGenerator_eq_proj`,
  `Papers.«arxiv-2604.16285».exp_edge_smul_unitaryGenerator_closed_form`: Case ii spectral and
  closed-form exponential (eq. (25)).
- `Papers.«arxiv-2604.16285».exp_smul_unitaryGenerator_mul_neg`,
  `Papers.«arxiv-2604.16285».exp_smul_unitaryGenerator_inner_preserving`,
  `Papers.«arxiv-2604.16285».expUnitaryEquiv`,
  `Papers.«arxiv-2604.16285».exp_smul_unitaryGenerator_mem_unitary`: unitarity of
  `NormedSpace.exp (s • unitaryGenerator a b)` for all `a b : H` and `s : ℝ`.

## Source correspondence

Formalizes Section 5 (`main.tex`, lines 169–207, equations (19),
(20)–(21), and (25)) without `[CompleteSpace H]` except on `unitary (H →L[ℂ] H)` membership.
-/

public section

namespace Papers.arxiv_2604_16285

open InnerProductSpace
open scoped ComplexConjugate Nat

section SpectralExponentialHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma smul_real_eq_ofReal (r : ℝ) (T : H →L[ℂ] H) :
    r • T = (r : ℂ) • T := by
  rw [← algebraMap_smul ℂ r T, Complex.coe_algebraMap]

private lemma pow_smul_of_three_proj {T P₀ P₁ P₂ : H →L[ℂ] H} {c μ₁ μ₂ : ℂ}
    (hsum : P₀ + P₁ + P₂ = ContinuousLinearMap.id ℂ H)
    (h0 : T.comp P₀ = 0) (h1 : T.comp P₁ = μ₁ • P₁) (h2 : T.comp P₂ = μ₂ • P₂) (n : ℕ) :
    (c • T) ^ n =
      (if n = 0 then P₀ else 0) + (c * μ₁) ^ n • P₁ + (c * μ₂) ^ n • P₂ := by
  induction n with
  | zero =>
    simp [pow_zero, ContinuousLinearMap.one_def, hsum]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ih]
    have h0' : (c • T).comp (if n = 0 then P₀ else 0) = 0 := by
      split_ifs <;> simp [ContinuousLinearMap.smul_comp, h0]
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, h0', h1, h2, zero_add, Nat.succ_ne_zero, ↓reduceIte,
      smul_smul]
    rw [← pow_succ, ← pow_succ]

private lemma exp_smul_of_three_proj {T P₀ P₁ P₂ : H →L[ℂ] H} (c μ₁ μ₂ : ℂ)
    (hsum : P₀ + P₁ + P₂ = ContinuousLinearMap.id ℂ H)
    (h0 : T.comp P₀ = 0) (h1 : T.comp P₁ = μ₁ • P₁) (h2 : T.comp P₂ = μ₂ • P₂) :
    NormedSpace.exp (c • T) =
      P₀ + Complex.exp (c * μ₁) • P₁ + Complex.exp (c * μ₂) • P₂ := by
  have hterm : ∀ n : ℕ,
      (n !⁻¹ : ℂ) • (c • T) ^ n =
        (if n = 0 then P₀ else 0) + ((n !⁻¹ : ℂ) * (c * μ₁) ^ n) • P₁ +
          ((n !⁻¹ : ℂ) * (c * μ₂) ^ n) • P₂ := by
    intro n
    rw [pow_smul_of_three_proj hsum h0 h1 h2 n, smul_add, smul_add, smul_smul, smul_smul]
    congr 2
    split_ifs with hn
    · subst hn
      simp
    · simp
  have hs0 : HasSum (fun n : ℕ ↦ if n = 0 then P₀ else (0 : H →L[ℂ] H)) P₀ :=
    hasSum_ite_eq 0 P₀
  have hs1 : HasSum (fun n : ℕ ↦ ((n !⁻¹ : ℂ) * (c * μ₁) ^ n) • P₁)
      (Complex.exp (c * μ₁) • P₁) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * μ₁)).smul_const P₁
  have hs2 : HasSum (fun n : ℕ ↦ ((n !⁻¹ : ℂ) * (c * μ₂) ^ n) • P₂)
      (Complex.exp (c * μ₂) • P₂) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * μ₂)).smul_const P₂
  have htot : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℂ) • (c • T) ^ n)
      (P₀ + Complex.exp (c * μ₁) • P₁ + Complex.exp (c * μ₂) • P₂) := by
    simpa only [← hterm] using (hs0.add hs1).add hs2
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact htot.tsum_eq

private lemma exp_smul_of_two_proj {T Q₀ Q₁ : H →L[ℂ] H} (c ν : ℂ)
    (hsum : Q₀ + Q₁ = ContinuousLinearMap.id ℂ H)
    (h0 : T.comp Q₀ = 0) (h1 : T.comp Q₁ = ν • Q₁) :
    NormedSpace.exp (c • T) = Q₀ + Complex.exp (c * ν) • Q₁ := by
  simpa using exp_smul_of_three_proj (P₂ := 0) c ν 0
    (by simpa using hsum) h0 h1 (by simp)

end SpectralExponentialHelpers

section CaseOneExponential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Spectral expansion of `exp ((θ / G) • t(a; b))` in Case i (`H(a, b) ≠ 0`). -/
theorem exp_smul_unitaryGenerator_eq_proj {a b : H} (hH : bigInner a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) =
      projZero a b +
        Complex.exp
          (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) -
            Complex.I * (θ : ℂ)) • projOne a b +
        Complex.exp
          (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) +
            Complex.I * (θ : ℂ)) • projTwo a b := by
  have hGpos : 0 < bigMetric a b := bigMetric_pos_of_bigInner_ne_zero hH
  have hGne : (bigMetric a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hGpos.ne'
  rw [smul_real_eq_ofReal,
    exp_smul_of_three_proj (((θ / bigMetric a b : ℝ) : ℂ)) (eigOne a b) (eigTwo a b)
      (projZero_add_projOne_add_projTwo hH) (unitaryGenerator_comp_projZero hH)
      (unitaryGenerator_comp_projOne hH) (unitaryGenerator_comp_projTwo hH)]
  have he1 : ((θ / bigMetric a b : ℝ) : ℂ) * eigOne a b =
      -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) -
        Complex.I * (θ : ℂ) := by
    rw [eigOne_def, Complex.ofReal_div]
    field_simp [hGne]
    ring
  have he2 : ((θ / bigMetric a b : ℝ) : ℂ) * eigTwo a b =
      -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) +
        Complex.I * (θ : ℂ) := by
    rw [eigTwo_def, Complex.ofReal_div]
    field_simp [hGne]
    ring
  rw [he1, he2]

/-- Closed-form exponential formula in Case i (`H(a, b) ≠ 0`), corresponding to eq. (19). -/
theorem exp_smul_unitaryGenerator_closed_form {a b : H} (hH : bigInner a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) =
      ContinuousLinearMap.id ℂ H +
        ((bigInnerSq a b : ℂ)⁻¹ *
          (2 * Complex.I * (symplecticForm a b : ℂ) +
            Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
              (bigMetric a b : ℂ))) *
              (((bigMetric a b : ℂ) + (symplecticForm a b : ℂ) ^ 2 / (bigMetric a b : ℂ)) *
                (Real.sin θ : ℂ) -
                2 * Complex.I * (symplecticForm a b : ℂ) * (Real.cos θ : ℂ)))) •
          unitaryGenerator a b +
        ((bigInnerSq a b : ℂ)⁻¹ *
          (1 - Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
              (bigMetric a b : ℂ))) *
            ((Real.cos θ : ℂ) +
              Complex.I * (symplecticForm a b : ℂ) / (bigMetric a b : ℂ) *
                (Real.sin θ : ℂ)))) •
          ((unitaryGenerator a b).comp (unitaryGenerator a b)) :=
  InnerProductSpace.exp_smul_unitaryGenerator_closed_form hH θ

/-- When `ω(a, b) = 0`, `G(a, b) = H(a, b)`. -/
theorem bigMetric_eq_bigInner_of_symplecticForm_eq_zero {a b : H}
    (hω : symplecticForm a b = 0) :
    bigMetric a b = bigInner a b := by
  rw [bigMetric_def, bigMetricSq_def, hω, zero_pow two_ne_zero, add_zero, bigInner_def]

/-- Rodrigues' rotation formula when `H(a, b) ≠ 0` and `ω(a, b) = 0` (eqs. (20)–(21)). -/
theorem exp_smul_unitaryGenerator_rodrigues {a b : H}
    (hH : bigInner a b ≠ 0) (hω : symplecticForm a b = 0) (θ : ℝ) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) =
      ContinuousLinearMap.id ℂ H +
        ((Real.sin θ / bigMetric a b : ℝ) : ℂ) • unitaryGenerator a b +
        (((1 - Real.cos θ) / bigMetric a b ^ 2 : ℝ) : ℂ) •
          ((unitaryGenerator a b).comp (unitaryGenerator a b)) :=
  InnerProductSpace.exp_smul_unitaryGenerator_rodrigues hH hω θ

/-- Rodrigues' rotation formula written directly in terms of `H(a, b)`. -/
theorem exp_smul_unitaryGenerator_rodrigues_bigInner {a b : H}
    (hH : bigInner a b ≠ 0) (hω : symplecticForm a b = 0) (θ : ℝ) :
    NormedSpace.exp ((θ / bigInner a b) • unitaryGenerator a b) =
      ContinuousLinearMap.id ℂ H +
        ((Real.sin θ / bigInner a b : ℝ) : ℂ) • unitaryGenerator a b +
        (((1 - Real.cos θ) / bigInner a b ^ 2 : ℝ) : ℂ) •
          ((unitaryGenerator a b).comp (unitaryGenerator a b)) := by
  simpa only [bigMetric_eq_bigInner_of_symplecticForm_eq_zero hω] using
    exp_smul_unitaryGenerator_rodrigues hH hω θ

end CaseOneExponential

section CaseTwoExponential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Spectral expansion of `exp ((θ / ω) • t(a; b))` in Case ii (`H(a, b) = 0, t(a; b) ≠ 0`). -/
theorem exp_edge_smul_unitaryGenerator_eq_proj {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / symplecticForm a b) • unitaryGenerator a b) =
      edgeProjZero a b + Complex.exp (-2 * Complex.I * (θ : ℂ)) • edgeProjOne a b := by
  have hω : symplecticForm a b ≠ 0 := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
  have hωc : (symplecticForm a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [smul_real_eq_ofReal,
    exp_smul_of_two_proj (((θ / symplecticForm a b : ℝ) : ℂ))
      (-2 * Complex.I * (symplecticForm a b : ℂ))
      (edgeProjZero_add_edgeProjOne hH ht) (unitaryGenerator_comp_edgeProjZero hH ht)
      (unitaryGenerator_comp_edgeProjOne hH ht)]
  have he : ((θ / symplecticForm a b : ℝ) : ℂ) * (-2 * Complex.I * (symplecticForm a b : ℂ)) =
      -2 * Complex.I * (θ : ℂ) := by
    rw [Complex.ofReal_div]
    field_simp [hωc]
  rw [he]

/-- Closed-form exponential formula in Case ii (`H(a, b) = 0, t(a; b) ≠ 0`), eq. (25). -/
theorem exp_edge_smul_unitaryGenerator_closed_form {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / symplecticForm a b) • unitaryGenerator a b) =
      ContinuousLinearMap.id ℂ H +
        (Complex.exp (-Complex.I * (θ : ℂ)) * (Real.sin θ : ℂ) /
          (symplecticForm a b : ℂ)) • unitaryGenerator a b :=
  InnerProductSpace.exp_edge_smul_unitaryGenerator_closed_form hH ht θ

end CaseTwoExponential

section Unitarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma spectral_mul_neg {P₀ P₁ P₂ : H →L[ℂ] H} {z₁ w₁ z₂ w₂ : ℂ}
    (hsum : P₀ + P₁ + P₂ = ContinuousLinearMap.id ℂ H)
    (h00 : P₀.comp P₀ = P₀) (h01 : P₀.comp P₁ = 0) (h02 : P₀.comp P₂ = 0)
    (h10 : P₁.comp P₀ = 0) (h11 : P₁.comp P₁ = P₁) (h12 : P₁.comp P₂ = 0)
    (h20 : P₂.comp P₀ = 0) (h21 : P₂.comp P₁ = 0) (h22 : P₂.comp P₂ = P₂)
    (hz1 : z₁ * w₁ = 1) (hz2 : z₂ * w₂ = 1) :
    (P₀ + z₁ • P₁ + z₂ • P₂) * (P₀ + w₁ • P₁ + w₂ • P₂) = 1 := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h00, h01, h02, h10, h11, h12,
    h20, h21, h22, smul_zero, zero_add, add_zero, smul_smul]
  rw [mul_comm w₁ z₁, mul_comm w₂ z₂, hz1, hz2, one_smul, one_smul]
  exact hsum

private lemma spectral_inner_preserving {P₀ P₁ P₂ : H →L[ℂ] H} {z₀ z₁ z₂ : ℂ}
    (hsum : P₀ + P₁ + P₂ = ContinuousLinearMap.id ℂ H)
    (h00 : P₀.comp P₀ = P₀) (h01 : P₀.comp P₁ = 0) (h02 : P₀.comp P₂ = 0)
    (h10 : P₁.comp P₀ = 0) (h11 : P₁.comp P₁ = P₁) (h12 : P₁.comp P₂ = 0)
    (h20 : P₂.comp P₀ = 0) (h21 : P₂.comp P₁ = 0) (h22 : P₂.comp P₂ = P₂)
    (hH0 : ∀ u v : H, ⟪P₀ u, v⟫_ℂ = ⟪u, P₀ v⟫_ℂ)
    (hH1 : ∀ u v : H, ⟪P₁ u, v⟫_ℂ = ⟪u, P₁ v⟫_ℂ)
    (hH2 : ∀ u v : H, ⟪P₂ u, v⟫_ℂ = ⟪u, P₂ v⟫_ℂ)
    (hz0 : starRingEnd ℂ z₀ * z₀ = 1)
    (hz1 : starRingEnd ℂ z₁ * z₁ = 1)
    (hz2 : starRingEnd ℂ z₂ * z₂ = 1)
    (x y : H) :
    ⟪(z₀ • P₀ + z₁ • P₁ + z₂ • P₂) x, (z₀ • P₀ + z₁ • P₁ + z₂ • P₂) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hflip : ∀ (P Q : H →L[ℂ] H), (∀ u v : H, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ) →
      ⟪P x, Q y⟫_ℂ = ⟪x, (P.comp Q) y⟫_ℂ := fun P Q hP ↦ by
    simpa [ContinuousLinearMap.comp_apply] using hP x (Q y)
  simp only [add_apply, smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  rw [hflip P₀ P₀ hH0, hflip P₀ P₁ hH0, hflip P₀ P₂ hH0,
    hflip P₁ P₀ hH1, hflip P₁ P₁ hH1, hflip P₁ P₂ hH1,
    hflip P₂ P₀ hH2, hflip P₂ P₁ hH2, hflip P₂ P₂ hH2]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  simp only [zero_apply, inner_zero_right, mul_zero, add_zero, zero_add]
  have h0' : z₀ * (starRingEnd ℂ z₀ * ⟪x, P₀ y⟫_ℂ) = ⟪x, P₀ y⟫_ℂ := by
    rw [← mul_assoc, mul_comm z₀ (starRingEnd ℂ z₀), hz0, one_mul]
  have h1' : z₁ * (starRingEnd ℂ z₁ * ⟪x, P₁ y⟫_ℂ) = ⟪x, P₁ y⟫_ℂ := by
    rw [← mul_assoc, mul_comm z₁ (starRingEnd ℂ z₁), hz1, one_mul]
  have h2' : z₂ * (starRingEnd ℂ z₂ * ⟪x, P₂ y⟫_ℂ) = ⟪x, P₂ y⟫_ℂ := by
    rw [← mul_assoc, mul_comm z₂ (starRingEnd ℂ z₂), hz2, one_mul]
  rw [h0', h1', h2', ← inner_add_right, ← inner_add_right, ← add_apply, ← add_apply,
    hsum, ContinuousLinearMap.id_apply]

private lemma exp_I_mul_real_conj_mul (r : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (r : ℂ))) *
      Complex.exp (Complex.I * (r : ℂ)) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  simp

/-- Inverse property `exp (s • t(a; b)) * exp ((-s) • t(a; b)) = 1` without `[CompleteSpace H]`. -/
theorem exp_smul_unitaryGenerator_mul_neg (a b : H) (s : ℝ) :
    NormedSpace.exp (s • unitaryGenerator a b) *
      NormedSpace.exp ((-s) • unitaryGenerator a b) = 1 := by
  by_cases ht : unitaryGenerator a b = 0
  · simp [ht]
  · by_cases hH : bigInner a b = 0
    · have hω : symplecticForm a b ≠ 0 := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
      let θ : ℝ := s * symplecticForm a b
      have hs : θ / symplecticForm a b = s := mul_div_cancel_right₀ s hω
      have hns : (-θ) / symplecticForm a b = -s := by rw [neg_div, hs]
      rw [show s • unitaryGenerator a b =
            (θ / symplecticForm a b) • unitaryGenerator a b by rw [hs],
        show (-s) • unitaryGenerator a b =
            ((-θ) / symplecticForm a b) • unitaryGenerator a b by rw [hns],
        exp_edge_smul_unitaryGenerator_eq_proj hH ht θ,
        exp_edge_smul_unitaryGenerator_eq_proj hH ht (-θ)]
      simpa using spectral_mul_neg (P₂ := (0 : H →L[ℂ] H)) (z₂ := (1 : ℂ)) (w₂ := (1 : ℂ))
        (by simpa using edgeProjZero_add_edgeProjOne hH ht)
        (edgeProjZero_comp_edgeProjZero hH ht) (edgeProjZero_comp_edgeProjOne hH ht) (by simp)
        (edgeProjOne_comp_edgeProjZero hH ht) (edgeProjOne_comp_edgeProjOne hH ht) (by simp)
        (by simp) (by simp) (by simp) (by rw [← Complex.exp_add]; simp) (mul_one 1)
    · have hG : bigMetric a b ≠ 0 := (bigMetric_pos_of_bigInner_ne_zero hH).ne'
      let θ : ℝ := s * bigMetric a b
      have hs : θ / bigMetric a b = s := mul_div_cancel_right₀ s hG
      have hns : (-θ) / bigMetric a b = -s := by rw [neg_div, hs]
      rw [show s • unitaryGenerator a b =
            (θ / bigMetric a b) • unitaryGenerator a b by rw [hs],
        show (-s) • unitaryGenerator a b =
            ((-θ) / bigMetric a b) • unitaryGenerator a b by rw [hns],
        exp_smul_unitaryGenerator_eq_proj hH θ, exp_smul_unitaryGenerator_eq_proj hH (-θ)]
      refine spectral_mul_neg (projZero_add_projOne_add_projTwo hH)
        (projZero_comp_projZero hH) (projZero_comp_projOne hH) (projZero_comp_projTwo hH)
        (projOne_comp_projZero hH) (projOne_comp_projOne hH) (projOne_comp_projTwo hH)
        (projTwo_comp_projZero hH) (projTwo_comp_projOne hH) (projTwo_comp_projTwo hH) ?_ ?_
      · rw [← Complex.exp_add, show -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
            (bigMetric a b : ℂ)) - Complex.I * (θ : ℂ) +
            (-(Complex.I * (symplecticForm a b : ℂ) * ((-θ : ℝ) : ℂ) / (bigMetric a b : ℂ)) -
              Complex.I * ((-θ : ℝ) : ℂ)) = 0 by push_cast; ring, Complex.exp_zero]
      · rw [← Complex.exp_add, show -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
            (bigMetric a b : ℂ)) + Complex.I * (θ : ℂ) +
            (-(Complex.I * (symplecticForm a b : ℂ) * ((-θ : ℝ) : ℂ) / (bigMetric a b : ℂ)) +
              Complex.I * ((-θ : ℝ) : ℂ)) = 0 by push_cast; ring, Complex.exp_zero]

/-- `NormedSpace.exp (s • t(a; b))` preserves inner products for all `a, b : H` and `s : ℝ`,
without requiring `[CompleteSpace H]`. -/
theorem exp_smul_unitaryGenerator_inner_preserving (a b : H) (s : ℝ) (x y : H) :
    ⟪NormedSpace.exp (s • unitaryGenerator a b) x,
      NormedSpace.exp (s • unitaryGenerator a b) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  by_cases ht : unitaryGenerator a b = 0
  · simp [ht]
  · by_cases hH : bigInner a b = 0
    · have hω : symplecticForm a b ≠ 0 := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
      let θ : ℝ := s * symplecticForm a b
      have hs : θ / symplecticForm a b = s := mul_div_cancel_right₀ s hω
      rw [← hs, exp_edge_smul_unitaryGenerator_eq_proj hH ht θ]
      have h1 : edgeProjZero a b +
          Complex.exp (-2 * Complex.I * (θ : ℂ)) • edgeProjOne a b =
          (1 : ℂ) • edgeProjZero a b +
            Complex.exp (Complex.I * ((-2 * θ : ℝ) : ℂ)) • edgeProjOne a b +
            (1 : ℂ) • (0 : H →L[ℂ] H) := by
        simp only [one_smul, smul_zero, add_zero]
        congr 2
        push_cast
        ring
      rw [h1]
      exact spectral_inner_preserving (by simpa using edgeProjZero_add_edgeProjOne hH ht)
        (edgeProjZero_comp_edgeProjZero hH ht) (edgeProjZero_comp_edgeProjOne hH ht) (by simp)
        (edgeProjOne_comp_edgeProjZero hH ht) (edgeProjOne_comp_edgeProjOne hH ht) (by simp)
        (by simp) (by simp) (by simp)
        (edgeProjZero_hermitian hH ht) (edgeProjOne_hermitian hH ht) (fun _ _ ↦ by simp)
        (by simp) (exp_I_mul_real_conj_mul (-2 * θ)) (by simp) x y
    · have hG : bigMetric a b ≠ 0 := (bigMetric_pos_of_bigInner_ne_zero hH).ne'
      let θ : ℝ := s * bigMetric a b
      have hs : θ / bigMetric a b = s := mul_div_cancel_right₀ s hG
      rw [← hs, exp_smul_unitaryGenerator_eq_proj hH θ]
      have hz1 : -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) -
          Complex.I * (θ : ℂ) =
          Complex.I * ((-(symplecticForm a b * θ / bigMetric a b + θ) : ℝ) : ℂ) := by
        push_cast; ring
      have hz2 : -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) +
          Complex.I * (θ : ℂ) =
          Complex.I * ((-(symplecticForm a b * θ / bigMetric a b) + θ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hz1, hz2, ← one_smul ℂ (projZero a b)]
      exact spectral_inner_preserving (projZero_add_projOne_add_projTwo hH)
        (projZero_comp_projZero hH) (projZero_comp_projOne hH) (projZero_comp_projTwo hH)
        (projOne_comp_projZero hH) (projOne_comp_projOne hH) (projOne_comp_projTwo hH)
        (projTwo_comp_projZero hH) (projTwo_comp_projOne hH) (projTwo_comp_projTwo hH)
        (projZero_hermitian hH) (projOne_hermitian hH) (projTwo_hermitian hH)
        (by simp) (exp_I_mul_real_conj_mul _) (exp_I_mul_real_conj_mul _) x y

/-- The unitary linear isometric equivalence `H ≃ₗᵢ[ℂ] H` induced by `exp (s • t(a; b))`,
without requiring `[CompleteSpace H]` (recalled from `InnerProductSpace.expUnitaryEquiv`). -/
noncomputable abbrev expUnitaryEquiv := @InnerProductSpace.expUnitaryEquiv

/-- Action of `expUnitaryEquiv a b s` on a vector `x`. -/
theorem expUnitaryEquiv_apply (a b : H) (s : ℝ) (x : H) :
    expUnitaryEquiv a b s x = NormedSpace.exp (s • unitaryGenerator a b) x :=
  InnerProductSpace.expUnitaryEquiv_apply a b s x

/-- Underlying continuous linear map of `expUnitaryEquiv a b s`. -/
theorem expUnitaryEquiv_toContinuousLinearMap (a b : H) (s : ℝ) :
    (expUnitaryEquiv a b s).toLinearIsometry.toContinuousLinearMap =
      NormedSpace.exp (s • unitaryGenerator a b) :=
  InnerProductSpace.expUnitaryEquiv_toContinuousLinearMap a b s

/-- On a complete complex inner product space, `NormedSpace.exp (s • t(a; b))` belongs to
`unitary (H →L[ℂ] H)`. -/
theorem exp_smul_unitaryGenerator_mem_unitary [CompleteSpace H] (a b : H) (s : ℝ) :
    NormedSpace.exp (s • unitaryGenerator a b) ∈ unitary (H →L[ℂ] H) :=
  InnerProductSpace.exp_smul_unitaryGenerator_mem_unitary a b s

end Unitarity

end Papers.arxiv_2604_16285
