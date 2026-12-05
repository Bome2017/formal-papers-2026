module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02166.Defs
public import PaperLib.Probability.Distributions.PoissonFactorialLimit
public import PaperLib.Probability.Moments.Central
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.Variance

/-!
# Uniform Integrability, Moment Bounds, and Poisson Convergence of Isolated Vertices

This module formalizes the uniform integrability condition, higher-moment decay bounds, mixture
mean bounds, and the isolated-vertex Poisson limit lemma from Section 2.2 of Bloznelis
(`arXiv:2602.02166`).

## Main declarations

* **Uniform integrability and moment bounds**: `UniformlyIntegrableXLogX`,
  `uniformlyIntegrableXLogX_def`, `uniformlyIntegrableXLogX_iff`,
  `uniformlyIntegrableXLogX_iff_mixtureMeasure`, `tendsto_secondMoment_div_n_div_log`,
  `exists_phi_bounds`, `exists_bounds_kappaVal`, `liminf_kappaVal_pos_and_limsup_lt_top`.
* **Isolated vertex count and factorial moments**: `compCountOfSize_one_eq_sum_vertDeg_zero`,
  `aemeasurable_unionGraph`, `aemeasurable_compCountOfSize_one_unionGraph`,
  `tendsto_factorialMoment_isolatedCount_div_exp`.
* **Regimes for isolated vertices**: `lemma2_tendsto_zero_of_tendsto_atTop`,
  `lemma2_tendsto_one_of_tendsto_atBot`, `lemma2_tendsto_poisson_of_tendsto`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 1 (`\ref{2025-11-24}`, `\ref{2025-12-02+2}`): `UniformlyIntegrableXLogX`,
  `liminf_kappaVal_pos_and_limsup_lt_top`.
* Section 2.2 helpers (`\ref{2025-11-20}`, `\ref{phi}`, `\ref{phi+}`):
  `tendsto_secondMoment_div_n_div_log`, `exists_phi_bounds`.
* Section 2.2 `Lemma_2` (`\ref{2025-11-20+7}`, `\ref{2025-11-20+6}`, and Poisson convergence):
  `tendsto_factorialMoment_isolatedCount_div_exp`, `lemma2_tendsto_zero_of_tendsto_atTop`,
  `lemma2_tendsto_one_of_tendsto_atBot`, `lemma2_tendsto_poisson_of_tendsto`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Uniform Integrability and Moment Bounds -/

section UniformIntegrabilityAndMoments

/-- Uniform integrability of the community-mixture sequence `X \ln(1 + X)`, expressed via uniform
boundedness and vanishing tail suprema of the average truncated expectation. -/
def UniformlyIntegrableXLogX (n m : ℕ → ℕ) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))) : Prop :=
  (∀ t : ℝ, BddAbove (Set.range fun N : ℕ ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
      ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
        Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
        (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N))) ∧
    Tendsto (fun t : ℝ ↦ ⨆ N : ℕ, (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
          Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
          (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N))
      atTop (𝓝 0)

/-- Definitional unfolding of `UniformlyIntegrableXLogX`. -/
theorem uniformlyIntegrableXLogX_def (n m : ℕ → ℕ) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))) :
    UniformlyIntegrableXLogX n m P G =
      ((∀ t : ℝ, BddAbove (Set.range fun N : ℕ ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
          ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
            (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N))) ∧
        Tendsto (fun t : ℝ ↦ ⨆ N : ℕ, (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
            ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
              Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
              (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N))
          atTop (𝓝 0)) :=
  (rfl)

private lemma truncXLogX_integrand_nonneg (x : ℕ) (t : ℝ) :
    0 ≤ ((x : ℝ) * Real.log (1 + (x : ℝ))) * (if t < (x : ℝ) then (1 : ℝ) else 0) := by
  have h1 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have h2 : 0 ≤ Real.log (1 + (x : ℝ)) := Real.log_nonneg (by linarith)
  have h3 : (0 : ℝ) ≤ if t < (x : ℝ) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg h1 h2) h3

private lemma truncXLogX_avg_nonneg (n m : ℕ → ℕ) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))) (N : ℕ) (t : ℝ) :
    0 ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
      ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
        Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
        (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ truncXLogX_integrand_nonneg _ _)

/-- Equivalence between `UniformlyIntegrableXLogX` and the uniform epsilon-tail condition on a
sequence of probability spaces. -/
theorem uniformlyIntegrableXLogX_iff {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N)) :
    UniformlyIntegrableXLogX n m P G ↔
      ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ N : ℕ,
        (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
          ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
            (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) ≤ ε := by
  let f (t : ℝ) (N : ℕ) : ℝ := (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
    ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
      Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
      (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N)
  change ((∀ t : ℝ, BddAbove (Set.range (f t))) ∧
    Tendsto (fun t : ℝ ↦ ⨆ N : ℕ, f t N) atTop (𝓝 0)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ N : ℕ, f t N ≤ ε
  constructor
  · rintro ⟨hbdd, hlim⟩ ε hε
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
    refine ⟨t₀, fun t ht N ↦ ?_⟩
    exact (le_ciSup (hbdd t) N).trans (ht₀ t ht).le
  · intro htail
    obtain ⟨t₀, ht₀⟩ := htail 1 zero_lt_one
    have hbdd (t : ℝ) : BddAbove (Set.range (f t)) := by
      let C : ℝ := max t₀ 0 * Real.log (1 + max t₀ 0) + 1
      refine ⟨C, ?_⟩
      rintro _ ⟨N, rfl⟩
      rcases le_or_gt t₀ t with hle | hlt
      · have hlog : 0 ≤ Real.log (1 + max t₀ 0) :=
          Real.log_nonneg (by linarith [le_max_right t₀ 0])
        have hmul : 0 ≤ max t₀ 0 * Real.log (1 + max t₀ 0) :=
          mul_nonneg (le_max_right t₀ 0) hlog
        exact (ht₀ t hle N).trans (by dsimp only [C]; linarith)
      · have hle_t₀ : f t N ≤ max t₀ 0 * Real.log (1 + max t₀ 0) + f t₀ N := by
          rcases Nat.eq_zero_or_pos (m N) with hm0 | hmpos
          · have hC0 : 0 ≤ max t₀ 0 * Real.log (1 + max t₀ 0) + f t₀ N :=
              add_nonneg (mul_nonneg (le_max_right t₀ 0)
                (Real.log_nonneg (by linarith [le_max_right t₀ 0])))
                (truncXLogX_avg_nonneg n m P G N t₀)
            simpa [f, hm0] using hC0
          · have hpt (i : Fin (m N)) :
                ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
                  Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                  (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) ≤
                  max t₀ 0 * Real.log (1 + max t₀ 0) +
                  ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
                    Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                    (if t₀ < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) := by
              let h1 := integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦
                ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
                  (if t < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)
              let h2 := integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦
                ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
                  (if t₀ < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)
              have hc : Integrable (fun _ : Ω N ↦ max t₀ 0 * Real.log (1 + max t₀ 0)) (P N) :=
                integrable_const _
              have hint_c : ∫ _ : Ω N, max t₀ 0 * Real.log (1 + max t₀ 0) ∂(P N) =
                  max t₀ 0 * Real.log (1 + max t₀ 0) := by
                simp
              rw [← hint_c, ← integral_add hc h2]
              refine integral_mono h1 (hc.add h2) fun ω ↦ ?_
              dsimp only
              let x : ℝ := (nonIsolatedCount (G N i ω) : ℝ)
              have hx_nn : 0 ≤ x := Nat.cast_nonneg _
              have hlog_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
              by_cases hxt₀ : t₀ < x
              · have hxt : t < x := hlt.trans hxt₀
                have hconst : 0 ≤ max t₀ 0 * Real.log (1 + max t₀ 0) :=
                  mul_nonneg (le_max_right t₀ 0)
                    (Real.log_nonneg (by linarith [le_max_right t₀ 0]))
                simp [x, hxt, hxt₀, hconst]
              · have hxle : x ≤ max t₀ 0 := (not_lt.mp hxt₀).trans (le_max_left t₀ 0)
                have hlog_le : Real.log (1 + x) ≤ Real.log (1 + max t₀ 0) :=
                  Real.log_le_log (by linarith) (by linarith)
                have hmul_le : x * Real.log (1 + x) ≤ max t₀ 0 * Real.log (1 + max t₀ 0) :=
                  mul_le_mul hxle hlog_le hlog_nn (le_max_right t₀ 0)
                have h2nonneg : 0 ≤ (x * Real.log (1 + x)) * (if t₀ < x then (1 : ℝ) else 0) :=
                  truncXLogX_integrand_nonneg _ _
                have h1le : (x * Real.log (1 + x)) * (if t < x then (1 : ℝ) else 0) ≤
                    x * Real.log (1 + x) := by
                  split_ifs
                  · exact (mul_one _).le
                  · rw [mul_zero]; exact mul_nonneg hx_nn hlog_nn
                exact h1le.trans (hmul_le.trans (le_add_of_nonneg_right h2nonneg))
            have hmposR : (0 : ℝ) < (m N : ℝ) := Nat.cast_pos.mpr hmpos
            calc f t N
                ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
                    (max t₀ 0 * Real.log (1 + max t₀ 0) +
                      ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
                        Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                        (if t₀ < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
                    (inv_nonneg.mpr hmposR.le)
              _ = max t₀ 0 * Real.log (1 + max t₀ 0) + f t₀ N := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hmposR.ne', one_mul]
        have hft₀ : f t₀ N ≤ 1 := ht₀ t₀ le_rfl N
        dsimp only [C]
        linarith
    refine ⟨hbdd, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨t₁, ht₁⟩ := htail (ε / 2) (half_pos hε)
    refine ⟨t₁, fun t ht ↦ ?_⟩
    have hsup_nonneg : 0 ≤ ⨆ N : ℕ, f t N :=
      le_ciSup_of_le (hbdd t) 0 (truncXLogX_avg_nonneg n m P G 0 t)
    have hsup_le : ⨆ N : ℕ, f t N ≤ ε / 2 := ciSup_le fun N ↦ ht₁ t ht N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    linarith

/-- Equivalence expressing `UniformlyIntegrableXLogX` in terms of integrals with respect to
`mixtureMeasure (m N) (P N)`. -/
theorem uniformlyIntegrableXLogX_iff_mixtureMeasure {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N)) :
    UniformlyIntegrableXLogX n m P G ↔
      (∀ t : ℝ, BddAbove (Set.range fun N : ℕ ↦
          ∫ p : Fin (m N) × Ω N, ((nonIsolatedCount (G N p.1 p.2) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N p.1 p.2) : ℝ))) *
            (if t < (nonIsolatedCount (G N p.1 p.2) : ℝ) then (1 : ℝ) else 0)
            ∂(mixtureMeasure (m N) (P N)))) ∧
        Tendsto (fun t : ℝ ↦ ⨆ N : ℕ,
            ∫ p : Fin (m N) × Ω N, ((nonIsolatedCount (G N p.1 p.2) : ℝ) *
              Real.log (1 + (nonIsolatedCount (G N p.1 p.2) : ℝ))) *
              (if t < (nonIsolatedCount (G N p.1 p.2) : ℝ) then (1 : ℝ) else 0)
              ∂(mixtureMeasure (m N) (P N)))
          atTop (𝓝 0) := by
  have heq (t : ℝ) (N : ℕ) :
      ∫ p : Fin (m N) × Ω N, ((nonIsolatedCount (G N p.1 p.2) : ℝ) *
        Real.log (1 + (nonIsolatedCount (G N p.1 p.2) : ℝ))) *
        (if t < (nonIsolatedCount (G N p.1 p.2) : ℝ) then (1 : ℝ) else 0)
        ∂(mixtureMeasure (m N) (P N)) =
      (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
          Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
          (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) :=
    integral_mixtureMeasure_eq_average fun i ↦ integrable_of_aemeasurable_simpleGraph (hG N i)
      fun H ↦ ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
        (if t < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)
  simp_rw [uniformlyIntegrableXLogX_def, heq]

private lemma mul_log_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
    x * Real.log (1 + y) ≤ y * Real.log (1 + x) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have ha : 0 ≤ 1 - x / y := sub_nonneg.mpr ((div_le_one hy).mpr hxy)
    have hb : 0 ≤ x / y := (div_pos hxpos hy).le
    have hab : (1 - x / y) + (x / y) = 1 := by ring
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1 : ℝ) ∈ Set.Ioi 0 by simp)
      (show 1 + y ∈ Set.Ioi 0 by simp only [Set.mem_Ioi]; linarith) ha hb hab
    have hcomb : (1 - x / y) • (1 : ℝ) + (x / y) • (1 + y) = 1 + x := by
      simp only [smul_eq_mul]; field_simp [hy.ne']; ring
    rw [hcomb, smul_eq_mul, smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
    have hdiv : (x * Real.log (1 + y)) / y ≤ Real.log (1 + x) := by
      rwa [div_mul_eq_mul_div] at hconc
    exact ((div_le_iff₀ hy).mp hdiv).trans_eq (mul_comm _ _)

private lemma sq_le_div_log_mul_xlogx {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
    x ^ 2 ≤ (y / Real.log (1 + y)) * (x * Real.log (1 + x)) := by
  have hlog_pos : 0 < Real.log (1 + y) := Real.log_pos (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog_pos]
  calc x ^ 2 * Real.log (1 + y)
      = x * (x * Real.log (1 + y)) := by ring
    _ ≤ x * (y * Real.log (1 + x)) :=
        mul_le_mul_of_nonneg_left (mul_log_one_add_le hx hy hxy) hx
    _ = y * (x * Real.log (1 + x)) := by ring

private lemma sq_le_sqrt_add_tail_xlogx {x n : ℕ} (hxn : x ≤ n) (hn : 2 ≤ n) :
    (x : ℝ) ^ 2 ≤
      (Real.sqrt n / Real.log (1 + Real.sqrt n)) *
        ((x : ℝ) * Real.log (1 + (x : ℝ))) +
      ((n : ℝ) / Real.log (1 + (n : ℝ))) *
        (((x : ℝ) * Real.log (1 + (x : ℝ))) * (if Real.sqrt n < (x : ℝ) then 1 else 0)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1_nonneg : 0 ≤ (Real.sqrt n / Real.log (1 + Real.sqrt n)) *
      ((x : ℝ) * Real.log (1 + (x : ℝ))) :=
    mul_nonneg (div_nonneg hs_pos.le (Real.log_nonneg (by linarith)))
      (mul_nonneg (Nat.cast_nonneg x)
        (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])))
  have h2_nonneg : 0 ≤ ((n : ℝ) / Real.log (1 + (n : ℝ))) *
      (((x : ℝ) * Real.log (1 + (x : ℝ))) * (if Real.sqrt n < (x : ℝ) then 1 else 0)) :=
    mul_nonneg (div_nonneg hn_pos.le (Real.log_nonneg (by linarith)))
      (truncXLogX_integrand_nonneg x _)
  rcases le_or_gt (x : ℝ) (Real.sqrt n) with hxs | hxs
  · exact (sq_le_div_log_mul_xlogx (Nat.cast_nonneg x) hs_pos hxs).trans
      (le_add_of_nonneg_right h2_nonneg)
  · have hite : (if Real.sqrt n < (x : ℝ) then (1 : ℝ) else 0) = 1 := by split_ifs <;> linarith
    rw [hite, mul_one]
    exact (sq_le_div_log_mul_xlogx (Nat.cast_nonneg x) hn_pos (by exact_mod_cast hxn)).trans
      (le_add_of_nonneg_left h1_nonneg)

private lemma tendsto_sqrt_mul_log_div_mul_log_sqrt :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n * Real.log n) / ((n : ℝ) * Real.log (1 + Real.sqrt n)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  · have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hlogs : 0 ≤ Real.log (1 + Real.sqrt n) := Real.log_nonneg (by linarith)
    positivity
  · have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs2 : (2 : ℝ) ≤ Real.sqrt n := hsqrt4 ▸ Real.sqrt_le_sqrt hnR
    have hs_pos : 0 < Real.sqrt n := by linarith
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
    have hlog_half : (1 / 2 : ℝ) * Real.log n ≤ Real.log (1 + Real.sqrt n) := by
      have hsq : Real.log (Real.sqrt n) = (1 / 2 : ℝ) * Real.log n := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith), one_div]
      rw [← hsq]
      exact Real.log_le_log hs_pos (by linarith)
    have hlogs_pos : 0 < Real.log (1 + Real.sqrt n) := by linarith
    have hmul : (n : ℝ) * ((1 / 2 : ℝ) * Real.log n) ≤ (n : ℝ) * Real.log (1 + Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hlog_half (by linarith)
    have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by linarith)).symm
    calc (Real.sqrt n * Real.log n) / ((n : ℝ) * Real.log (1 + Real.sqrt n))
        ≤ (Real.sqrt n * Real.log n) / ((n : ℝ) * ((1 / 2 : ℝ) * Real.log n)) :=
          div_le_div_of_nonneg_left (mul_nonneg hs_pos.le hlogn_pos.le) (by positivity) hmul
      _ = 2 * Real.sqrt n / (n : ℝ) := by field_simp [hn_pos.ne', hlogn_pos.ne']
      _ = 2 * Real.sqrt n / (Real.sqrt n * Real.sqrt n) := by
          congr 1
      _ = 2 / Real.sqrt n := by
          field_simp [hs_pos.ne']

/-- Under uniform integrability of `X \ln(1 + X)`, the normalized mixture second moment
`E[X_{N, i_*}^2] / (n_N / \ln n_N)` tends to `0`. -/
theorem tendsto_secondMoment_div_n_div_log {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N))
    (hn : Tendsto n atTop atTop)
    (hUI : UniformlyIntegrableXLogX n m P G) :
    Tendsto (fun N ↦ ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N)) / ((n N : ℝ) / Real.log (n N)))
      atTop (𝓝 0) := by
  let avg (t : ℝ) (N : ℕ) : ℝ := (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
    ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
      Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
      (if t < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N)
  let M : ℝ := ⨆ N : ℕ, avg 0 N
  have hM_nonneg : 0 ≤ M := le_ciSup_of_le (hUI.1 0) 0 (truncXLogX_avg_nonneg n m P G 0 0)
  have havg0 (N : ℕ) : avg 0 N ≤ M := le_ciSup (hUI.1 0) N
  let term1 (N : ℕ) : ℝ :=
    M * ((Real.sqrt (n N) * Real.log (n N)) / ((n N : ℝ) * Real.log (1 + Real.sqrt (n N))))
  let term2 (N : ℕ) : ℝ := ⨆ k : ℕ, avg (Real.sqrt (n N)) k
  have hterm1 : Tendsto term1 atTop (𝓝 0) := by
    simpa only [term1, mul_zero, Function.comp_def] using
      (tendsto_sqrt_mul_log_div_mul_log_sqrt.comp hn).const_mul M
  have hterm2 : Tendsto term2 atTop (𝓝 0) :=
    hUI.2.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have hsum_lim : Tendsto (fun N ↦ term1 N + term2 N) atTop (𝓝 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
    ((hn.eventually (eventually_ge_atTop 2)).mono fun N hN2 ↦ ?_)
  · have hn_nn : 0 ≤ (n N : ℝ) / Real.log (n N) :=
      div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    have hnum_nn : 0 ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    exact div_nonneg hnum_nn hn_nn
  · have hnR : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hN2
    have hn_pos : (0 : ℝ) < (n N : ℝ) := by linarith
    have hs_pos : 0 < Real.sqrt (n N) := Real.sqrt_pos.mpr hn_pos
    have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by linarith)
    have hlog1_pos : 0 < Real.log (1 + (n N : ℝ)) := Real.log_pos (by linarith)
    have hlogs_pos : 0 < Real.log (1 + Real.sqrt (n N)) := Real.log_pos (by linarith)
    let c₁ : ℝ := Real.sqrt (n N) / Real.log (1 + Real.sqrt (n N))
    let c₂ : ℝ := (n N : ℝ) / Real.log (1 + (n N : ℝ))
    have hpt (i : Fin (m N)) :
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N) ≤
          c₁ * ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
            (if (0 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) +
          c₂ * ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
            (if Real.sqrt (n N) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0)
            ∂(P N) := by
      let f₀ (ω : Ω N) : ℝ := ((nonIsolatedCount (G N i ω) : ℝ) *
        Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
        (if (0 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0)
      let f₁ (ω : Ω N) : ℝ := ((nonIsolatedCount (G N i ω) : ℝ) *
        Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
        (if Real.sqrt (n N) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0)
      have hf₀ : Integrable f₀ (P N) := integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦
        ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
          (if (0 : ℝ) < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)
      have hf₁ : Integrable f₁ (P N) := integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦
        ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
          (if Real.sqrt (n N) < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)
      have hsq : Integrable (fun ω ↦ (nonIsolatedCount (G N i ω) : ℝ) ^ 2) (P N) :=
        integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦ (nonIsolatedCount H : ℝ) ^ 2
      rw [← integral_const_mul c₁ f₀, ← integral_const_mul c₂ f₁,
        ← integral_add (hf₀.const_mul c₁) (hf₁.const_mul c₂)]
      refine integral_mono hsq ((hf₀.const_mul c₁).add (hf₁.const_mul c₂)) fun ω ↦ ?_
      dsimp only [f₀, f₁]
      have hx0 : ((nonIsolatedCount (G N i ω) : ℝ) *
            Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
            (if (0 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) =
          (nonIsolatedCount (G N i ω) : ℝ) * Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ)) := by
        rcases Nat.eq_zero_or_pos (nonIsolatedCount (G N i ω)) with h0 | hpos
        · simp [h0]
        · have : (0 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) := Nat.cast_pos.mpr hpos
          simp [this]
      rw [hx0]
      exact sq_le_sqrt_add_tail_xlogx
        (by simpa only [Fintype.card_fin] using nonIsolatedCount_le_card (G N i ω)) hN2
    have havg_le : (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
          ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N) ≤
        c₁ * avg 0 N + c₂ * avg (Real.sqrt (n N)) N := by
      calc (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N)
          ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
              (c₁ * ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
                Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                (if (0 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) +
              c₂ * ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
                Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                (if Real.sqrt (n N) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0)
                ∂(P N)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = c₁ * avg 0 N + c₂ * avg (Real.sqrt (n N)) N := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
            congr 1 <;> ring
    have hden_pos : 0 < (n N : ℝ) / Real.log (n N) := div_pos hn_pos hlog_pos
    have hdiv1 : c₁ * avg 0 N / ((n N : ℝ) / Real.log (n N)) ≤ term1 N := by
      have heq1 : c₁ * avg 0 N / ((n N : ℝ) / Real.log (n N)) =
          avg 0 N * ((Real.sqrt (n N) * Real.log (n N)) /
            ((n N : ℝ) * Real.log (1 + Real.sqrt (n N)))) := by
        dsimp only [c₁]; field_simp [hn_pos.ne', hlog_pos.ne', hlogs_pos.ne']
      rw [heq1]
      exact mul_le_mul_of_nonneg_right (havg0 N) (by positivity)
    have hdiv2 : c₂ * avg (Real.sqrt (n N)) N / ((n N : ℝ) / Real.log (n N)) ≤ term2 N := by
      have heq2 : c₂ * avg (Real.sqrt (n N)) N / ((n N : ℝ) / Real.log (n N)) =
          (Real.log (n N) / Real.log (1 + (n N : ℝ))) * avg (Real.sqrt (n N)) N := by
        dsimp only [c₂]; field_simp [hn_pos.ne', hlog_pos.ne', hlog1_pos.ne']
      have hlog_ratio : Real.log (n N) / Real.log (1 + (n N : ℝ)) ≤ 1 :=
        (div_le_one hlog1_pos).mpr (Real.log_le_log hn_pos (by linarith))
      rw [heq2]
      calc (Real.log (n N) / Real.log (1 + (n N : ℝ))) * avg (Real.sqrt (n N)) N
          ≤ 1 * avg (Real.sqrt (n N)) N :=
            mul_le_mul_of_nonneg_right hlog_ratio (truncXLogX_avg_nonneg n m P G N _)
        _ = avg (Real.sqrt (n N)) N := one_mul _
        _ ≤ term2 N := le_ciSup (hUI.1 (Real.sqrt (n N))) N
    calc ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
            ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N)) / ((n N : ℝ) / Real.log (n N))
        ≤ (c₁ * avg 0 N + c₂ * avg (Real.sqrt (n N)) N) / ((n N : ℝ) / Real.log (n N)) :=
          div_le_div_of_nonneg_right havg_le hden_pos.le
      _ = c₁ * avg 0 N / ((n N : ℝ) / Real.log (n N)) +
            c₂ * avg (Real.sqrt (n N)) N / ((n N : ℝ) / Real.log (n N)) := add_div _ _ _
      _ ≤ term1 N + term2 N := add_le_add hdiv1 hdiv2

/-- Higher-moment and community-level second-moment decay bounds derived from
`(m N : ℝ) = O(n N * log (n N))` and `E[X_{N, i_*}^2] = o(n_N / \ln n_N)`. -/
theorem exists_phi_bounds {n m : ℕ → ℕ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N))
    (hn : Tendsto n atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (h2 : Tendsto (fun N ↦ ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N)) / ((n N : ℝ) / Real.log (n N)))
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℝ, (∀ N, 0 < φ N) ∧ Tendsto φ atTop (𝓝 0) ∧
      ∀ᶠ N in atTop,
        (∀ b : ℕ, 1 ≤ b → (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
            ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ (b + 1) ∂(P N) ≤
          (n N : ℝ) ^ b / Real.log (n N) * φ N) ∧
        (∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ≤
          (n N : ℝ) ^ 2 * φ N) ∧
        (∀ i : Fin (m N),
          (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)) ^ 2 ≤
            ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ∧
          ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ≤ (n N : ℝ) ^ 2 * φ N) := by
  let e₂ (N : ℕ) : ℝ :=
    (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N)
  let r₁ (N : ℕ) : ℝ := |e₂ N / ((n N : ℝ) / Real.log (n N))|
  obtain ⟨C, hCpos, hCm⟩ := Asymptotics.isBigO_iff'.mp hmO
  let K : ℝ := max 1 C
  have hK_ge : 1 ≤ K := le_max_left 1 C
  have hCK : C ≤ K := le_max_right 1 C
  let φ : ℕ → ℝ := fun N ↦ K * r₁ N + ((N : ℝ) + 1)⁻¹
  have hφ_pos (N : ℕ) : 0 < φ N := by
    have h1 : 0 ≤ K * r₁ N := mul_nonneg (by linarith) (abs_nonneg _)
    have h2' : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hr₁_lim : Tendsto r₁ atTop (𝓝 0) := by
    simpa only [r₁, abs_zero] using h2.abs
  have hinv_lim : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_lim : Tendsto φ atTop (𝓝 0) := by
    simpa only [φ, mul_zero, add_zero] using (hr₁_lim.const_mul K).add hinv_lim
  refine ⟨φ, hφ_pos, hφ_lim, ?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 2), hCm] with N hN2 hCN
  have hnR : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hN2
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by linarith)
  have hm_le : (m N : ℝ) ≤ C * ((n N : ℝ) * Real.log (n N)) := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hn_pos.le hlog_pos.le)] at hCN
    exact hCN
  have he₂_nonneg : 0 ≤ e₂ N :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have he₂_le : e₂ N ≤ r₁ N * ((n N : ℝ) / Real.log (n N)) := by
    have hdiv_nonneg : 0 ≤ e₂ N / ((n N : ℝ) / Real.log (n N)) :=
      div_nonneg he₂_nonneg (div_nonneg hn_pos.le hlog_pos.le)
    rw [show r₁ N = e₂ N / ((n N : ℝ) / Real.log (n N)) from abs_of_nonneg hdiv_nonneg,
      div_mul_cancel₀ _ (div_pos hn_pos hlog_pos).ne']
  have hr₁_le_φ : r₁ N ≤ φ N := by
    have h1 : r₁ N ≤ K * r₁ N := le_mul_of_one_le_left (abs_nonneg _) hK_ge
    have h2' : 0 ≤ ((N : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by positivity)
    dsimp only [φ]; linarith
  have hCr₁_le_φ : C * r₁ N ≤ φ N := by
    have h1 : C * r₁ N ≤ K * r₁ N := mul_le_mul_of_nonneg_right hCK (abs_nonneg _)
    have h2' : 0 ≤ ((N : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by positivity)
    dsimp only [φ]; linarith
  have hb_bound : ∀ b : ℕ, 1 ≤ b → (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
      ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ (b + 1) ∂(P N) ≤
      (n N : ℝ) ^ b / Real.log (n N) * φ N := by
    intro b hb1
    have hpt_b (i : Fin (m N)) :
        ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ (b + 1) ∂(P N) ≤
          (n N : ℝ) ^ (b - 1) * ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦ (nonIsolatedCount H : ℝ) ^ (b + 1))
        ((integrable_of_aemeasurable_simpleGraph (hG N i)
          fun H ↦ (nonIsolatedCount H : ℝ) ^ 2).const_mul _)
        fun ω ↦ ?_
      have hle : (nonIsolatedCount (G N i ω) : ℝ) ≤ (n N : ℝ) := by
        exact_mod_cast (by simpa only [Fintype.card_fin] using nonIsolatedCount_le_card (G N i ω))
      have hpow_le : (nonIsolatedCount (G N i ω) : ℝ) ^ (b - 1) ≤ (n N : ℝ) ^ (b - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle (b - 1)
      calc (nonIsolatedCount (G N i ω) : ℝ) ^ (b + 1)
          = (nonIsolatedCount (G N i ω) : ℝ) ^ (b - 1) * (nonIsolatedCount (G N i ω) : ℝ) ^ 2 := by
            rw [← pow_add, show b - 1 + 2 = b + 1 by omega]
        _ ≤ (n N : ℝ) ^ (b - 1) * (nonIsolatedCount (G N i ω) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    calc (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ (b + 1) ∂(P N)
        ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
            ((n N : ℝ) ^ (b - 1) * ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt_b i)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (n N : ℝ) ^ (b - 1) * e₂ N := by rw [← Finset.mul_sum]; dsimp only [e₂]; ring
      _ ≤ (n N : ℝ) ^ (b - 1) * (r₁ N * ((n N : ℝ) / Real.log (n N))) :=
          mul_le_mul_of_nonneg_left he₂_le (pow_nonneg hn_pos.le _)
      _ = ((n N : ℝ) ^ b / Real.log (n N)) * r₁ N := by
          rw [show (n N : ℝ) ^ b = (n N : ℝ) ^ (b - 1) * (n N : ℝ) by
            rw [← pow_succ, show b - 1 + 1 = b by omega]]
          ring
      _ ≤ ((n N : ℝ) ^ b / Real.log (n N)) * φ N :=
          mul_le_mul_of_nonneg_left hr₁_le_φ (div_nonneg (pow_nonneg hn_pos.le _) hlog_pos.le)
  have hsum_sq : ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ≤
      (n N : ℝ) ^ 2 * φ N := by
    have hmul_eq : ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) =
        (m N : ℝ) * e₂ N := by
      rcases Nat.eq_zero_or_pos (m N) with hm0 | hmpos
      · simp [e₂, hm0]
      · dsimp only [e₂]; field_simp [(Nat.cast_pos.mpr hmpos).ne']
    calc ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N)
        = (m N : ℝ) * e₂ N := hmul_eq
      _ ≤ (C * ((n N : ℝ) * Real.log (n N))) * (r₁ N * ((n N : ℝ) / Real.log (n N))) :=
          mul_le_mul hm_le he₂_le he₂_nonneg
            (mul_nonneg hCpos.le (mul_nonneg hn_pos.le hlog_pos.le))
      _ = (n N : ℝ) ^ 2 * (C * r₁ N) := by
          field_simp [hlog_pos.ne']
      _ ≤ (n N : ℝ) ^ 2 * φ N := mul_le_mul_of_nonneg_left hCr₁_le_φ (sq_nonneg _)
  refine ⟨hb_bound, hsum_sq, fun i ↦ ⟨?_, ?_⟩⟩
  · have hmem : MemLp (fun ω ↦ (nonIsolatedCount (G N i ω) : ℝ)) 2 (P N) :=
      MemLp.of_bound
        ((integrable_of_aemeasurable_simpleGraph (hG N i)
          fun H ↦ (nonIsolatedCount H : ℝ)).aestronglyMeasurable)
        (n N : ℝ) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast
            (by simpa only [Fintype.card_fin] using nonIsolatedCount_le_card (G N i ω)))
    have hvar := variance_nonneg (fun ω ↦ (nonIsolatedCount (G N i ω) : ℝ)) (P N)
    rw [variance_eq_sub hmem] at hvar
    exact sub_nonneg.mp hvar
  · exact (Finset.single_le_sum (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans hsum_sq

/-- Under uniform integrability `UniformlyIntegrableXLogX` and `0 < liminf_N \alpha_N`,
`kappaVal` is eventually bounded strictly away from `0` and above by a finite constant. -/
theorem exists_bounds_kappaVal {n m : ℕ → ℕ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ N in atTop,
      c₁ ≤ kappaVal (n N) (m N) (P N) (G N) ∧ kappaVal (n N) (m N) (P N) (G N) ≤ c₂ := by
  let a : ℝ := (Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop) / 2
  have ha_pos : 0 < a := half_pos hα
  have ha_lt : a < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop := half_lt_self hα
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun N ↦ alphaVal_nonneg (n N) (m N) (P N) (G N))⟩
  have hev_α : ∀ᶠ N in atTop, a < alphaVal (n N) (m N) (P N) (G N) :=
    Filter.eventually_lt_of_lt_liminf ha_lt hbdd_ge
  let M₂ : ℝ := ⨆ N : ℕ, (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
    ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
      Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
      (if (2 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N)
  have hle_M₂ (N : ℕ) : kappaVal (n N) (m N) (P N) (G N) ≤ 2 + M₂ := by
    rw [kappaVal_def]
    rcases Nat.eq_zero_or_pos (m N) with hm0 | hmpos
    · have hM₂_nn : 0 ≤ M₂ := le_ciSup_of_le (hUI.1 2) 0 (truncXLogX_avg_nonneg n m P G 0 2)
      simp only [hm0, CharP.cast_eq_zero, inv_zero]
      linarith
    · have hpt (i : Fin (m N)) :
          ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤
            2 + ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
              Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
              (if (2 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) := by
        let h1 := integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦ (nonIsolatedCount H : ℝ)
        let h2 := integrable_of_aemeasurable_simpleGraph (hG N i) fun H ↦
          ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
            (if (2 : ℝ) < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)
        have hc : Integrable (fun _ : Ω N ↦ (2 : ℝ)) (P N) := integrable_const 2
        have hint2 : (∫ _ : Ω N, (2 : ℝ) ∂(P N)) +
              ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
                Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                (if (2 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) =
            2 + ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
              Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
              (if (2 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) := by
          simp
        rw [← hint2, ← integral_add hc h2]
        refine integral_mono h1 (hc.add h2) fun ω ↦ ?_
        dsimp only
        rcases le_or_gt (nonIsolatedCount (G N i ω)) 2 with hx2 | hx2
        · have hxR : (nonIsolatedCount (G N i ω) : ℝ) ≤ 2 := by exact_mod_cast hx2
          exact hxR.trans (le_add_of_nonneg_right (truncXLogX_integrand_nonneg _ _))
        · have hxR : (2 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) := by exact_mod_cast hx2
          have h3 : (4 : ℝ) ≤ 1 + (nonIsolatedCount (G N i ω) : ℝ) := by
            exact_mod_cast (by omega : 4 ≤ 1 + nonIsolatedCount (G N i ω))
          have hlog1 : 1 ≤ Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ)) := by
            simpa only [Real.log_exp] using
              Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith))
          have hmul : (nonIsolatedCount (G N i ω) : ℝ) ≤
              (nonIsolatedCount (G N i ω) : ℝ) *
                Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ)) :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) hlog1
          have hite : (if (2 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hxR h
          rw [hite, mul_one]
          linarith
      have hmposR : (0 : ℝ) < (m N : ℝ) := Nat.cast_pos.mpr hmpos
      calc (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)
          ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
              (2 + ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
                Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                (if (2 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
              (inv_nonneg.mpr hmposR.le)
        _ = 2 + (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
              ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) *
                Real.log (1 + (nonIsolatedCount (G N i ω) : ℝ))) *
                (if (2 : ℝ) < (nonIsolatedCount (G N i ω) : ℝ) then (1 : ℝ) else 0) ∂(P N) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hmposR.ne', one_mul]
        _ ≤ 2 + M₂ := by linarith [le_ciSup (hUI.1 2) N]
  refine ⟨2 * a, 2 + M₂, by positivity, hev_α.mono fun N hN ↦ ⟨?_, hle_M₂ N⟩⟩
  exact (by linarith : 2 * a ≤ 2 * alphaVal (n N) (m N) (P N) (G N)).trans
    (kappaVal_ge_two_mul_alphaVal (hG N))

/-- Under `UniformlyIntegrableXLogX` and `0 < liminf_N \alpha_N`, `kappaVal` has strictly positive
`liminf` and finite `limsup` in `EReal`. -/
theorem liminf_kappaVal_pos_and_limsup_lt_top {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop) :
    0 < Filter.liminf (fun N ↦ (kappaVal (n N) (m N) (P N) (G N) : EReal)) atTop ∧
      Filter.limsup (fun N ↦ (kappaVal (n N) (m N) (P N) (G N) : EReal)) atTop < ⊤ := by
  obtain ⟨c₁, c₂, hc₁, hev⟩ := exists_bounds_kappaVal hG hUI hα
  have h1 : (c₁ : EReal) ≤
      Filter.liminf (fun N ↦ (kappaVal (n N) (m N) (P N) (G N) : EReal)) atTop :=
    Filter.le_liminf_of_le (h := hev.mono fun N hN ↦ EReal.coe_le_coe_iff.mpr hN.1)
  have h2 : Filter.limsup (fun N ↦ (kappaVal (n N) (m N) (P N) (G N) : EReal)) atTop ≤
      (c₂ : EReal) :=
    Filter.limsup_le_of_le (h := hev.mono fun N hN ↦ EReal.coe_le_coe_iff.mpr hN.2)
  exact ⟨lt_of_lt_of_le (EReal.coe_pos.mpr hc₁) h1, lt_of_le_of_lt h2 (EReal.coe_lt_top c₂)⟩

end UniformIntegrabilityAndMoments

/-! ### 2. Isolated Vertex Count and Factorial Moments -/

section IsolatedFactorialMoments

/-- Deterministic identity expressing the number of isolated vertices `compCountOfSize H 1` as a
sum of vertex indicators `vertDeg H v = 0`. -/
theorem compCountOfSize_one_eq_sum_vertDeg_zero {V : Type*} [Fintype V] (H : SimpleGraph V) :
    compCountOfSize H 1 = ∑ v : V, if vertDeg H v = 0 then 1 else 0 := by
  classical
  rw [compCountOfSize_eq_sum_powersetCard]
  have hpow : (Finset.univ : Finset V).powersetCard 1 =
      Finset.univ.map ⟨fun v : V ↦ ({v} : Finset V), Finset.singleton_injective⟩ := by
    ext U
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_map,
      Finset.mem_univ, Function.Embedding.coeFn_mk, Finset.card_eq_one]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩
  rw [hpow, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hiff : IsComponentSet H ({v} : Finset V) ↔ vertDeg H v = 0 := by
    rw [isComponentSet_iff, vertDeg_eq_zero_iff]
    refine ⟨fun ⟨_, _, hclosed⟩ w hvw ↦ ?_, fun hiso ↦ ?_⟩
    · have hw : w ∈ ({v} : Finset V) := hclosed v (Finset.mem_singleton_self v) w hvw
      rw [Finset.mem_singleton] at hw
      exact H.ne_of_adj hvw hw.symm
    · refine ⟨Finset.singleton_nonempty v,
        { preconnected := fun x y ↦ ?_
          nonempty := ⟨⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v)⟩⟩ },
        fun u hu w huw ↦ ?_⟩
      · have hxy : x = y := Subtype.ext (by
          have hx := x.2; have hy := y.2
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
          rw [hx, hy])
        subst hxy; exact SimpleGraph.Reachable.refl x
      · rw [Finset.mem_singleton] at hu; subst hu
        exact (hiso w huw).elim
  simp [hiff]

/-- If each community `G i` is a.e.-measurable, then `ω ↦ unionGraph (G · ω)` is
a.e.-measurable. -/
theorem aemeasurable_unionGraph {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P) :
    AEMeasurable (fun ω ↦ unionGraph (G · ω)) P := by
  let G' : Fin m → Ω → SimpleGraph (Fin n) := fun i ↦ (hG i).mk (G i)
  have hG'_meas : Measurable (fun ω ↦ unionGraph (G' · ω)) :=
    measurable_unionGraph fun i ↦ (hG i).measurable_mk
  refine ⟨fun ω ↦ unionGraph (G' · ω), hG'_meas, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin m, G' i ω = G i ω :=
    ae_all_iff.mpr fun i ↦ (hG i).ae_eq_mk.symm
  filter_upwards [hae] with ω hω
  congr 1; funext i; exact (hω i).symm

/-- If each community `G i` is a.e.-measurable, then `ω ↦ compCountOfSize (unionGraph (G · ω)) 1`
is a.e.-measurable. -/
theorem aemeasurable_compCountOfSize_one_unionGraph {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P) :
    AEMeasurable (fun ω ↦ compCountOfSize (unionGraph (G · ω)) 1) P :=
  (measurable_of_simpleGraph (fun H : SimpleGraph (Fin n) ↦ compCountOfSize H 1)).comp_aemeasurable
    (aemeasurable_unionGraph hG)

private lemma log_one_add_ge_sub_two_sq {x : ℝ} (hx : -1 / 2 ≤ x) :
    x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
  have h1x_pos : 0 < 1 + x := by linarith
  have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr h1x_pos
  have hinv_le : (1 + x)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ h1x_pos]
    linarith
  have hlog_inv : -Real.log (1 + x) ≤ -x / (1 + x) := by
    have h := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h
    have heq : (1 + x)⁻¹ - 1 = -x / (1 + x) := by
      field_simp [h1x_pos.ne']
      ring
    linarith
  have hdiv_le : x / (1 + x) ≤ Real.log (1 + x) := by
    rw [show -x / (1 + x) = -(x / (1 + x)) by ring] at hlog_inv
    linarith
  have hsplit : x / (1 + x) = x - x ^ 2 * (1 + x)⁻¹ := by
    field_simp [h1x_pos.ne']
    ring
  have hsq_le : x ^ 2 * (1 + x)⁻¹ ≤ 2 * x ^ 2 := by
    calc x ^ 2 * (1 + x)⁻¹ ≤ x ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv_le (sq_nonneg x)
      _ = 2 * x ^ 2 := by ring
  linarith

private lemma vertDeg_unionGraph_eq_zero_iff {n m : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (v : Fin n) :
    vertDeg (unionGraph G) v = 0 ↔ ∀ i : Fin m, vertDeg (G i) v = 0 := by
  simp only [vertDeg_eq_zero_iff, unionGraph_adj, not_exists]
  exact ⟨fun h i w ↦ h w i, fun h w i ↦ h i w⟩

private lemma tendsto_descFactorial_div_pow (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial r : ℝ) / (n : ℝ) ^ r) atTop (𝓝 1) := by
  have hprod : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range r, (1 - (j : ℝ) / (n : ℝ))) atTop
      (𝓝 1) := by
    conv_rhs => rw [show (1 : ℝ) = ∏ _j ∈ Finset.range r, (1 : ℝ) by simp]
    refine tendsto_finsetProd (Finset.range r) fun j _ ↦ ?_
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (j : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range,
    show (n : ℝ) ^ r = ∏ _j ∈ Finset.range r, (n : ℝ) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [hn_pos.ne']

private lemma factorialMoment_isolatedCount_bounds_of_level {n m r : ℕ} (hr : 1 ≤ r)
    (hn2 : 2 ≤ n) (hm1 : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hIndep : iIndepFun G P)
    (hSymm : ∀ i : Fin m, ∀ σ : Equiv.Perm (Fin n),
      IdentDistrib (fun ω ↦ (G i ω).comap σ) (G i) P P)
    {φ : ℝ}
    (hφ_sum : ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P ≤ (n : ℝ) ^ 2 * φ)
    (hφ_le : ∀ i : Fin m,
      (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) ^ 2 ≤
        ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P ∧
      ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P ≤ (n : ℝ) ^ 2 * φ)
    (hsm : (r : ℝ) ^ 2 * φ ≤ (1 / 4 : ℝ) ^ 2) :
    (n.descFactorial r : ℝ) / (n : ℝ) ^ r * Real.exp (-2 * (r : ℝ) ^ 2 * φ) ≤
      ProbabilityTheory.factorialMoment
        (fun ω ↦ (compCountOfSize (unionGraph (G · ω)) 1 : ℝ)) r P /
        Real.exp ((r : ℝ) * lambdaVal n m P G 0) ∧
    ProbabilityTheory.factorialMoment
        (fun ω ↦ (compCountOfSize (unionGraph (G · ω)) 1 : ℝ)) r P /
        Real.exp ((r : ℝ) * lambdaVal n m P G 0) ≤
      (n.descFactorial r : ℝ) / (n : ℝ) ^ r * Real.exp (2 * (r.choose 2 : ℝ) * φ) := by
  classical
  have hG_meas : ∀ i, AEMeasurable (G i) P := fun i ↦ (hSymm i (Equiv.refl _)).aemeasurable_snd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let G' : Fin m → Ω → SimpleGraph (Fin n) := fun i ↦ (hG_meas i).mk (G i)
  have hG'_meas : ∀ i, Measurable (G' i) := fun i ↦ (hG_meas i).measurable_mk
  have hG'_ae : ∀ i, G' i =ᵐ[P] G i := fun i ↦ (hG_meas i).ae_eq_mk.symm
  have hG'_indep : iIndepFun G' P := hIndep.congr fun i ↦ (hG'_ae i).symm
  have hG'_symm : ∀ i (σ : Equiv.Perm (Fin n)),
      IdentDistrib (fun ω ↦ (G' i ω).comap σ) (G' i) P P :=
    fun i σ ↦ ((IdentDistrib.of_ae_eq
      ((measurable_of_simpleGraph (fun H : SimpleGraph (Fin n) ↦ H.comap σ) |>.comp
        (hG'_meas i)).aemeasurable)
      (by filter_upwards [hG'_ae i] with ω hω; simp [hω])).trans (hSymm i σ)).trans
      (hG_meas i).identDistrib_mk
  have hUG_ae : (fun ω ↦ unionGraph (G' · ω)) =ᵐ[P] (fun ω ↦ unionGraph (G · ω)) := by
    filter_upwards [ae_all_iff.mpr hG'_ae] with ω hω
    congr 1; funext i; exact hω i
  have hZ_ae : (fun ω ↦ (compCountOfSize (unionGraph (G' · ω)) 1 : ℝ)) =ᵐ[P]
      (fun ω ↦ (compCountOfSize (unionGraph (G · ω)) 1 : ℝ)) :=
    hUG_ae.mono fun ω hω ↦ by simp [hω]
  have hfac_eq : ProbabilityTheory.factorialMoment
        (fun ω ↦ (compCountOfSize (unionGraph (G · ω)) 1 : ℝ)) r P =
      ProbabilityTheory.factorialMoment
        (fun ω ↦ (compCountOfSize (unionGraph (G' · ω)) 1 : ℝ)) r P :=
    factorialMoment_congr_ae hZ_ae.symm
  have htop_meas : ∀ s : Set (SimpleGraph (Fin n)), MeasurableSet s := fun s ↦ by
    have hs : s = (fun H : SimpleGraph (Fin n) ↦ decide (H ∈ s)) ⁻¹' {true} := by
      ext H; simp
    rw [hs]
    exact (measurable_of_simpleGraph (fun H : SimpleGraph (Fin n) ↦ decide (H ∈ s)))
      (measurableSet_singleton true)
  let A : Fin n → Set Ω := fun v ↦ {ω | vertDeg (unionGraph (G' · ω)) v = 0}
  have hA_meas : ∀ v ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (A v) := fun v _ ↦
    (measurable_unionGraph hG'_meas) (htop_meas {H : SimpleGraph (Fin n) | vertDeg H v = 0})
  have hZ_sum (ω : Ω) : compCountOfSize (unionGraph (G' · ω)) 1 =
      ∑ v : Fin n, (A v).indicator (1 : Ω → ℕ) ω := by
    rw [compCountOfSize_one_eq_sum_vertDeg_zero]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : vertDeg (unionGraph (G' · ω)) v = 0 <;> simp [A, hv]
  have hfac_inj : ProbabilityTheory.factorialMoment
        (fun ω ↦ (compCountOfSize (unionGraph (G' · ω)) 1 : ℝ)) r P =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin r ↦ (Finset.univ : Finset (Fin n))).filter
          Function.Injective,
        P.real (⋂ j : Fin r, A (f j)) := by
    simpa only [hZ_sum] using
      factorialMoment_sum_indicator_eq_inj (P := P) (Finset.univ : Finset (Fin n)) hA_meas r
  let a_i : Fin m → ℝ := fun i ↦ (r : ℝ) * (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) / (n : ℝ)
  let b_i : Fin m → ℝ := fun i ↦ (r.choose 2 : ℝ) *
    (∫ ω, ((nonIsolatedCount (G i ω)).descFactorial 2 : ℝ) ∂P) / ((n : ℝ) * ((n : ℝ) - 1))
  have ha_bounds (i : Fin m) : 0 ≤ a_i i ∧ a_i i ≤ 1 / 4 := by
    have ha_nn : 0 ≤ a_i i := div_nonneg (mul_nonneg (Nat.cast_nonneg r)
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _)) hn_pos.le
    have hint_sq : (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) ^ 2 ≤ (n : ℝ) ^ 2 * φ :=
      (hφ_le i).1.trans (hφ_le i).2
    have ha_sq : (a_i i) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      calc (a_i i) ^ 2
          = (r : ℝ) ^ 2 * (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) ^ 2 / (n : ℝ) ^ 2 := by
            dsimp only [a_i]; ring
        _ ≤ (r : ℝ) ^ 2 * ((n : ℝ) ^ 2 * φ) / (n : ℝ) ^ 2 := by gcongr
        _ = (r : ℝ) ^ 2 * φ := by field_simp [hn_pos.ne']
        _ ≤ (1 / 4 : ℝ) ^ 2 := hsm
    refine ⟨ha_nn, ?_⟩
    nlinarith
  have ha_sum_sq : ∑ i : Fin m, (a_i i) ^ 2 ≤ (r : ℝ) ^ 2 * φ := by
    calc ∑ i : Fin m, (a_i i) ^ 2
        = ((r : ℝ) ^ 2 / (n : ℝ) ^ 2) *
            ∑ i : Fin m, (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [a_i]; ring
      _ ≤ ((r : ℝ) ^ 2 / (n : ℝ) ^ 2) *
            ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hφ_le i).1) (by positivity)
      _ ≤ ((r : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * φ) :=
          mul_le_mul_of_nonneg_left hφ_sum (by positivity)
      _ = (r : ℝ) ^ 2 * φ := by field_simp [hn_pos.ne']
  have ha_sum_eq : ∑ i : Fin m, a_i i = (r : ℝ) * ((m : ℝ) / (n : ℝ)) * kappaVal n m P G := by
    rw [kappaVal_def]
    calc ∑ i : Fin m, a_i i
        = ((r : ℝ) / (n : ℝ)) * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [a_i]; ring
      _ = (r : ℝ) * ((m : ℝ) / (n : ℝ)) *
            ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) := by
          field_simp [hm_pos.ne', hn_pos.ne']
  have hb_sum_le : ∑ i : Fin m, b_i i ≤ 2 * (r.choose 2 : ℝ) * φ := by
    have hdesc_le (i : Fin m) :
        ∫ ω, ((nonIsolatedCount (G i ω)).descFactorial 2 : ℝ) ∂P ≤
          ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P := by
      refine integral_mono
        (integrable_of_aemeasurable_simpleGraph (hG_meas i)
          fun H ↦ ((nonIsolatedCount H).descFactorial 2 : ℝ))
        (integrable_of_aemeasurable_simpleGraph (hG_meas i)
          fun H ↦ (nonIsolatedCount H : ℝ) ^ 2)
        fun ω ↦ ?_
      have hnat : (nonIsolatedCount (G i ω)).descFactorial 2 ≤ (nonIsolatedCount (G i ω)) ^ 2 := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one, sq]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact_mod_cast hnat
    have hden_ge : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have hnR2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    calc ∑ i : Fin m, b_i i
        = (r.choose 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) *
            ∑ i : Fin m, ∫ ω, ((nonIsolatedCount (G i ω)).descFactorial 2 : ℝ) ∂P := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [b_i]; ring
      _ ≤ (r.choose 2 : ℝ) / ((n : ℝ) ^ 2 / 2) *
            ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P := by
          refine mul_le_mul
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_ge)
            (Finset.sum_le_sum fun i _ ↦ hdesc_le i)
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
            (by positivity)
      _ ≤ (r.choose 2 : ℝ) / ((n : ℝ) ^ 2 / 2) * ((n : ℝ) ^ 2 * φ) :=
          mul_le_mul_of_nonneg_left hφ_sum (by positivity)
      _ = 2 * (r.choose 2 : ℝ) * φ := by field_simp [hn_pos.ne']
  have hP_bounds (f : Fin r → Fin n) (hf_inj : Function.Injective f) :
      ∏ i : Fin m, (1 - a_i i) ≤ P.real (⋂ j : Fin r, A (f j)) ∧
      P.real (⋂ j : Fin r, A (f j)) ≤ ∏ i : Fin m, (1 - a_i i + b_i i) := by
    have hinter_eq : (⋂ j : Fin r, A (f j)) =
        ⋂ i : Fin m, {ω | ∀ j : Fin r, vertDeg (G' i ω) (f j) = 0} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, A, vertDeg_unionGraph_eq_zero_iff]
      exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩
    have hmeas_i (i : Fin m) :
        MeasurableSet[(inferInstance : MeasurableSpace (SimpleGraph (Fin n))).comap (G' i)]
          {ω | ∀ j : Fin r, vertDeg (G' i ω) (f j) = 0} :=
      ⟨{H : SimpleGraph (Fin n) | ∀ j : Fin r, vertDeg H (f j) = 0},
        htop_meas _, rfl⟩
    have hprod_prob : P.real (⋂ j : Fin r, A (f j)) =
        ∏ i : Fin m, P.real {ω | ∀ j : Fin r, vertDeg (G' i ω) (f j) = 0} := by
      rw [hinter_eq, measureReal_def, hG'_indep.meas_iInter hmeas_i, ENNReal.toReal_prod]
      rfl
    have hterm_bounds (i : Fin m) :
        1 - a_i i ≤ P.real {ω | ∀ j : Fin r, vertDeg (G' i ω) (f j) = 0} ∧
        P.real {ω | ∀ j : Fin r, vertDeg (G' i ω) (f j) = 0} ≤ 1 - a_i i + b_i i := by
      let S : Finset (Fin n) := Finset.univ.image f
      have hS_card : S.card = r := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      let E : Fin n → Set Ω := fun v ↦ {ω | 0 < vertDeg (G' i ω) v}
      have hE_meas (v : Fin n) (_ : v ∈ S) : MeasurableSet (E v) :=
        (hG'_meas i) (htop_meas {H : SimpleGraph (Fin n) | 0 < vertDeg H v})
      have hcompl : {ω | ∀ j : Fin r, vertDeg (G' i ω) (f j) = 0} = (⋃ v ∈ S, E v)ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, E, S,
          Finset.mem_image, Finset.mem_univ, true_and, not_exists, not_and]
        refine ⟨?_, fun h j ↦ ?_⟩
        · rintro h v ⟨j, rfl⟩
          have hj := h j; omega
        · have hj := h (f j) ⟨j, rfl⟩; omega
      have hpow1 : ∑ t ∈ S.powersetCard 1, P.real (⋂ v ∈ t, E v) = a_i i := by
        have hmap : S.powersetCard 1 =
            S.map ⟨fun v ↦ ({v} : Finset (Fin n)), Finset.singleton_injective⟩ := by
          ext t; simp only [Finset.mem_powersetCard, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.card_eq_one]
          exact ⟨fun ⟨htS, v, hv⟩ ↦ ⟨v, Finset.singleton_subset_iff.mp (hv ▸ htS), hv.symm⟩,
            fun ⟨v, hvS, hv⟩ ↦ ⟨hv ▸ Finset.singleton_subset_iff.mpr hvS, v, hv.symm⟩⟩
        rw [hmap, Finset.sum_map]
        have hterm (v : Fin n) :
            P.real (⋂ u ∈ ({v} : Finset (Fin n)), E u) =
              (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) / (n : ℝ) := by
          simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left]
          rw [probReal_vertDeg_pos_eq_integral_nonIsolatedCount (by omega) (hG'_symm i) v]
          congr 1
          exact integral_congr_ae ((hG'_ae i).mono fun ω hω ↦ by simp [hω])
        simp_rw [Function.Embedding.coeFn_mk, hterm, Finset.sum_const, nsmul_eq_mul, hS_card]
        dsimp only [a_i]; ring
      have hpow2 : ∑ t ∈ S.powersetCard 2, P.real (⋂ v ∈ t, E v) = b_i i := by
        have hterm (t : Finset (Fin n)) (ht : t ∈ S.powersetCard 2) :
            P.real (⋂ v ∈ t, E v) =
              (∫ ω, ((nonIsolatedCount (G i ω)).descFactorial 2 : ℝ) ∂P) /
                ((n : ℝ) * ((n : ℝ) - 1)) := by
          have hcard2 : t.card = 2 := (Finset.mem_powersetCard.mp ht).2
          have hinter_sub : (⋂ v ∈ t, E v) = {ω | t ⊆ nonIsolatedVerts (G' i ω)} := by
            ext ω; simp [E, Finset.subset_iff]
          rw [hinter_sub, probReal_subset_nonIsolatedVerts_eq (hG'_symm i) t, hcard2]
          have hdesc2 : (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
              Nat.cast_sub (by omega), Nat.cast_one]
            ring
          rw [hdesc2]
          congr 1
          exact integral_congr_ae ((hG'_ae i).mono fun ω hω ↦ by simp [hω])
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hS_card,
          nsmul_eq_mul]
        dsimp only [b_i]; ring
      have hbonf_u := bonferroni_union_upper (P := P) S hE_meas 0
      simp only [mul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, tsub_self, pow_zero,
        one_mul, hpow1] at hbonf_u
      have hbonf_l := bonferroni_union_lower (P := P) S hE_meas 1
      rw [show (2 * 1 : ℕ) = 2 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2),
        Finset.Icc_self, Finset.sum_singleton] at hbonf_l
      simp only [tsub_self, pow_zero, one_mul, show 2 - 1 = 1 by norm_num, pow_one, neg_mul,
        hpow1, hpow2] at hbonf_l
      rw [hcompl, measureReal_compl (Finset.measurableSet_biUnion S hE_meas), probReal_univ]
      exact ⟨by linarith, by linarith⟩
    rw [hprod_prob]
    refine ⟨Finset.prod_le_prod₀ (fun i _ ↦ by linarith [(ha_bounds i).2]) fun i _ ↦
        (hterm_bounds i).1,
      Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ (hterm_bounds i).2⟩
  have hcard_inj : ((Fintype.piFinset fun _ : Fin r ↦
        (Finset.univ : Finset (Fin n))).filter Function.Injective).card =
      n.descFactorial r := by
    let e : {f : Fin r → Fin n // Function.Injective f} ≃ (Fin r ↪ Fin n) :=
      { toFun := fun f ↦ ⟨f.1, f.2⟩
        invFun := fun f ↦ ⟨f.1, f.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [show (Fintype.piFinset fun _ : Fin r ↦ (Finset.univ : Finset (Fin n))) = Finset.univ by
          ext f; simp,
      ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin]
  have hprod_lower : Real.exp (-∑ i : Fin m, a_i i - 2 * ∑ i : Fin m, (a_i i) ^ 2) ≤
      ∏ i : Fin m, (1 - a_i i) := by
    have hterm_le (i : Fin m) : Real.exp (-a_i i - 2 * (a_i i) ^ 2) ≤ 1 - a_i i := by
      have hx : -1 / 2 ≤ -a_i i := by linarith [(ha_bounds i).2]
      have h1a : 0 < 1 - a_i i := by linarith [(ha_bounds i).2]
      have hlog := log_one_add_ge_sub_two_sq hx
      rw [show 1 + -a_i i = 1 - a_i i by ring, show (-a_i i) ^ 2 = (a_i i) ^ 2 by ring] at hlog
      calc Real.exp (-a_i i - 2 * (a_i i) ^ 2)
          ≤ Real.exp (Real.log (1 - a_i i)) := Real.exp_le_exp.mpr hlog
        _ = 1 - a_i i := Real.exp_log h1a
    calc Real.exp (-∑ i : Fin m, a_i i - 2 * ∑ i : Fin m, (a_i i) ^ 2)
        = Real.exp (∑ i : Fin m, (-a_i i - 2 * (a_i i) ^ 2)) := by
          congr 1; simp [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∏ i : Fin m, Real.exp (-a_i i - 2 * (a_i i) ^ 2) := Real.exp_sum _ _
      _ ≤ ∏ i : Fin m, (1 - a_i i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ hterm_le i
  have hprod_upper : ∏ i : Fin m, (1 - a_i i + b_i i) ≤
      Real.exp (-∑ i : Fin m, a_i i + ∑ i : Fin m, b_i i) := by
    have hterm_le (i : Fin m) : 1 - a_i i + b_i i ≤ Real.exp (-a_i i + b_i i) := by
      simpa only [add_comm (-a_i i + b_i i) 1, sub_eq_add_neg, add_assoc] using
        Real.add_one_le_exp (-a_i i + b_i i)
    have hnn (i : Fin m) : 0 ≤ 1 - a_i i + b_i i := by
      have hb_nn : 0 ≤ b_i i := by
        dsimp only [b_i]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (integral_nonneg fun _ ↦ Nat.cast_nonneg _)) (mul_nonneg hn_pos.le hn1_pos.le)
      linarith [(ha_bounds i).2]
    calc ∏ i : Fin m, (1 - a_i i + b_i i)
        ≤ ∏ i : Fin m, Real.exp (-a_i i + b_i i) :=
          Finset.prod_le_prod₀ (fun i _ ↦ hnn i) fun i _ ↦ hterm_le i
      _ = Real.exp (∑ i : Fin m, (-a_i i + b_i i)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-∑ i : Fin m, a_i i + ∑ i : Fin m, b_i i) := by
          congr 1; simp [Finset.sum_add_distrib]
  have hfac_lower : (n.descFactorial r : ℝ) *
        Real.exp (-∑ i : Fin m, a_i i - 2 * ∑ i : Fin m, (a_i i) ^ 2) ≤
      ProbabilityTheory.factorialMoment
        (fun ω ↦ (compCountOfSize (unionGraph (G · ω)) 1 : ℝ)) r P := by
    rw [hfac_eq, hfac_inj]
    calc (n.descFactorial r : ℝ) *
          Real.exp (-∑ i : Fin m, a_i i - 2 * ∑ i : Fin m, (a_i i) ^ 2)
        ≤ (n.descFactorial r : ℝ) * ∏ i : Fin m, (1 - a_i i) :=
          mul_le_mul_of_nonneg_left hprod_lower (Nat.cast_nonneg _)
      _ = ∑ _f ∈ (Fintype.piFinset fun _ : Fin r ↦
            (Finset.univ : Finset (Fin n))).filter Function.Injective,
            ∏ i : Fin m, (1 - a_i i) := by
          rw [Finset.sum_const, hcard_inj, nsmul_eq_mul]
      _ ≤ ∑ f ∈ (Fintype.piFinset fun _ : Fin r ↦
            (Finset.univ : Finset (Fin n))).filter Function.Injective,
            P.real (⋂ j : Fin r, A (f j)) :=
          Finset.sum_le_sum fun f hf ↦ (hP_bounds f (Finset.mem_filter.mp hf).2).1
  have hfac_upper : ProbabilityTheory.factorialMoment
        (fun ω ↦ (compCountOfSize (unionGraph (G · ω)) 1 : ℝ)) r P ≤
      (n.descFactorial r : ℝ) *
        Real.exp (-∑ i : Fin m, a_i i + ∑ i : Fin m, b_i i) := by
    rw [hfac_eq, hfac_inj]
    calc ∑ f ∈ (Fintype.piFinset fun _ : Fin r ↦
            (Finset.univ : Finset (Fin n))).filter Function.Injective,
          P.real (⋂ j : Fin r, A (f j))
        ≤ ∑ _f ∈ (Fintype.piFinset fun _ : Fin r ↦
            (Finset.univ : Finset (Fin n))).filter Function.Injective,
            ∏ i : Fin m, (1 - a_i i + b_i i) :=
          Finset.sum_le_sum fun f hf ↦ (hP_bounds f (Finset.mem_filter.mp hf).2).2
      _ = (n.descFactorial r : ℝ) * ∏ i : Fin m, (1 - a_i i + b_i i) := by
          rw [Finset.sum_const, hcard_inj, nsmul_eq_mul]
      _ ≤ (n.descFactorial r : ℝ) *
            Real.exp (-∑ i : Fin m, a_i i + ∑ i : Fin m, b_i i) :=
          mul_le_mul_of_nonneg_left hprod_upper (Nat.cast_nonneg _)
  have hexp_lam : Real.exp ((r : ℝ) * lambdaVal n m P G 0) =
      (n : ℝ) ^ r * Real.exp (-∑ i : Fin m, a_i i) := by
    rw [lambdaVal_def, Nat.cast_zero, zero_mul, add_zero, ha_sum_eq, mul_sub, Real.exp_sub,
      Real.exp_nat_mul, Real.exp_log hn_pos, Real.exp_neg, div_eq_mul_inv]
    congr 2; ring_nf
  rw [hexp_lam]
  constructor
  · have hexp_split : Real.exp (-∑ i : Fin m, a_i i - 2 * ∑ i : Fin m, (a_i i) ^ 2) =
        Real.exp (-∑ i : Fin m, a_i i) * Real.exp (-2 * ∑ i : Fin m, (a_i i) ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add]
      congr 1; ring_nf
    have hexp_le : Real.exp (-2 * (r : ℝ) ^ 2 * φ) ≤
        Real.exp (-2 * ∑ i : Fin m, (a_i i) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith [ha_sum_sq])
    calc (n.descFactorial r : ℝ) / (n : ℝ) ^ r * Real.exp (-2 * (r : ℝ) ^ 2 * φ)
        = (n.descFactorial r : ℝ) *
            (Real.exp (-∑ i : Fin m, a_i i) * Real.exp (-2 * (r : ℝ) ^ 2 * φ)) /
            ((n : ℝ) ^ r * Real.exp (-∑ i : Fin m, a_i i)) := by
          field_simp [(pow_pos hn_pos r).ne', (Real.exp_pos _).ne']
      _ ≤ (n.descFactorial r : ℝ) *
            (Real.exp (-∑ i : Fin m, a_i i) * Real.exp (-2 * ∑ i : Fin m, (a_i i) ^ 2)) /
            ((n : ℝ) ^ r * Real.exp (-∑ i : Fin m, a_i i)) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le) (Nat.cast_nonneg _))
            (by positivity)
      _ = (n.descFactorial r : ℝ) *
            Real.exp (-∑ i : Fin m, a_i i - 2 * ∑ i : Fin m, (a_i i) ^ 2) /
            ((n : ℝ) ^ r * Real.exp (-∑ i : Fin m, a_i i)) := by
          rw [← hexp_split]
      _ ≤ ProbabilityTheory.factorialMoment
            (fun ω ↦ (compCountOfSize (unionGraph (G · ω)) 1 : ℝ)) r P /
            ((n : ℝ) ^ r * Real.exp (-∑ i : Fin m, a_i i)) :=
          div_le_div_of_nonneg_right hfac_lower (by positivity)
  · calc ProbabilityTheory.factorialMoment
            (fun ω ↦ (compCountOfSize (unionGraph (G · ω)) 1 : ℝ)) r P /
            ((n : ℝ) ^ r * Real.exp (-∑ i : Fin m, a_i i))
        ≤ (n.descFactorial r : ℝ) *
            (Real.exp (-∑ i : Fin m, a_i i) * Real.exp (∑ i : Fin m, b_i i)) /
            ((n : ℝ) ^ r * Real.exp (-∑ i : Fin m, a_i i)) := by
          rw [← Real.exp_add]
          exact div_le_div_of_nonneg_right hfac_upper (by positivity)
      _ ≤ (n.descFactorial r : ℝ) *
            (Real.exp (-∑ i : Fin m, a_i i) * Real.exp (2 * (r.choose 2 : ℝ) * φ)) /
            ((n : ℝ) ^ r * Real.exp (-∑ i : Fin m, a_i i)) := by
          gcongr
      _ = (n.descFactorial r : ℝ) / (n : ℝ) ^ r * Real.exp (2 * (r.choose 2 : ℝ) * φ) := by
          field_simp [(pow_pos hn_pos r).ne', (Real.exp_pos _).ne']

/-- Factorial moment asymptotic for the number of isolated vertices
`compCountOfSize (unionGraph (G N · ω)) 1` under `n_N, m_N → ∞`, `m_N = O(n_N \ln n_N)`,
independence across communities, vertex-exchangeability, and
`E[X_{N,i_*}^2] = o(n_N / \ln n_N)`. -/
theorem tendsto_factorialMoment_isolatedCount_div_exp {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (h2 : Tendsto (fun N ↦ ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N)) / ((n N : ℝ) / Real.log (n N)))
      atTop (𝓝 0))
    (r : ℕ) :
    Tendsto (fun N ↦
        ProbabilityTheory.factorialMoment
          (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) r (P N) /
          Real.exp ((r : ℝ) * lambdaVal (n N) (m N) (P N) (G N) 0))
      atTop (𝓝 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [factorialMoment_zero_right_prob, Nat.cast_zero, zero_mul, Real.exp_zero, div_one]
    exact tendsto_const_nhds
  have hG_meas : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  obtain ⟨φ, _, hφ_lim, hφ_ev⟩ := exists_phi_bounds hG_meas hn hmO h2
  let err₁ : ℕ → ℝ := fun N ↦ ((n N).descFactorial r : ℝ) / (n N : ℝ) ^ r *
    Real.exp (-2 * (r : ℝ) ^ 2 * φ N)
  let err₂ : ℕ → ℝ := fun N ↦ ((n N).descFactorial r : ℝ) / (n N : ℝ) ^ r *
    Real.exp (2 * (r.choose 2 : ℝ) * φ N)
  have herr₁ : Tendsto err₁ atTop (𝓝 1) := by
    have h0 : Tendsto (fun N ↦ -2 * (r : ℝ) ^ 2 * φ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using hφ_lim.const_mul (-2 * (r : ℝ) ^ 2)
    have hpow : Tendsto (fun N ↦ Real.exp (-2 * (r : ℝ) ^ 2 * φ N)) atTop (𝓝 1) := by
      simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
    simpa only [err₁, mul_one, Function.comp_def] using
      (tendsto_descFactorial_div_pow r |>.comp hn).mul hpow
  have herr₂ : Tendsto err₂ atTop (𝓝 1) := by
    have h0 : Tendsto (fun N ↦ 2 * (r.choose 2 : ℝ) * φ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using hφ_lim.const_mul (2 * (r.choose 2 : ℝ))
    have hpow : Tendsto (fun N ↦ Real.exp (2 * (r.choose 2 : ℝ) * φ N)) atTop (𝓝 1) := by
      simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
    simpa only [err₂, mul_one, Function.comp_def] using
      (tendsto_descFactorial_div_pow r |>.comp hn).mul hpow
  have hsmall : ∀ᶠ N in atTop, (r : ℝ) ^ 2 * φ N ≤ (1 / 4 : ℝ) ^ 2 := by
    have hmul : Tendsto (fun N ↦ (r : ℝ) ^ 2 * φ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using hφ_lim.const_mul ((r : ℝ) ^ 2)
    exact hmul.eventually (Iic_mem_nhds (by norm_num))
  have hev_bounds : ∀ᶠ N in atTop,
      err₁ N ≤ ProbabilityTheory.factorialMoment
          (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) r (P N) /
          Real.exp ((r : ℝ) * lambdaVal (n N) (m N) (P N) (G N) 0) ∧
        ProbabilityTheory.factorialMoment
          (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) r (P N) /
          Real.exp ((r : ℝ) * lambdaVal (n N) (m N) (P N) (G N) 0) ≤ err₂ N := by
    filter_upwards [hn.eventually (eventually_ge_atTop 2),
      hm.eventually (eventually_ge_atTop 1), hφ_ev, hsmall] with N hN2 hM1 hφ hsm
    exact factorialMoment_isolatedCount_bounds_of_level hr_pos hN2 hM1
      (hIndep N) (hSymm N) hφ.2.1 hφ.2.2 hsm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' herr₁ herr₂
    (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)

end IsolatedFactorialMoments

/-! ### 3. Three Regimes of Lemma 2 -/

section Lemma2Regimes

/-- When `\lambda_N(0) → +∞`, the union graph has an isolated vertex with high probability. -/
theorem lemma2_tendsto_zero_of_tendsto_atTop {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (h2 : Tendsto (fun N ↦ ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N)) / ((n N : ℝ) / Real.log (n N)))
      atTop (𝓝 0))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atTop) :
    Tendsto (fun N ↦ (P N).real {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0})
      atTop (𝓝 0) := by
  have hG_meas : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hr1 := tendsto_factorialMoment_isolatedCount_div_exp hn hm hmO hIndep hSymm h2 1
  have hr2 := tendsto_factorialMoment_isolatedCount_div_exp hn hm hmO hIndep hSymm h2 2
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hr1 hr2
  let μ : ℕ → ℝ := fun N ↦
    factorialMoment (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) 1 (P N)
  have hexp1 : Tendsto (fun N ↦ Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlam
  have hμ_top : Tendsto μ atTop atTop := by
    have hmul : Tendsto (fun N ↦
        (μ N / Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) *
          Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one hr1 hexp1
    exact hmul.congr fun N ↦ div_mul_cancel₀ _ (Real.exp_pos _).ne'
  let upper (N : ℕ) : ℝ :=
    (factorialMoment (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) 2 (P N) /
        Real.exp (2 * lambdaVal (n N) (m N) (P N) (G N) 0)) /
      (μ N / Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) ^ 2 +
    (μ N)⁻¹ - 1
  have hupper : Tendsto upper atTop (𝓝 0) := by
    have hsq : Tendsto (fun N ↦ (μ N / Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) ^ 2)
        atTop (𝓝 1) := by
      simpa only [one_pow] using hr1.pow 2
    have hdiv : Tendsto (fun N ↦
        (factorialMoment (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) 2 (P N) /
          Real.exp (2 * lambdaVal (n N) (m N) (P N) (G N) 0)) /
        (μ N / Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) ^ 2) atTop (𝓝 1) := by
      have hdiv' := hr2.div hsq one_ne_zero
      rw [div_one] at hdiv'
      exact hdiv'.congr fun _ ↦ rfl
    have hinv : Tendsto (fun N ↦ (μ N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hμ_top
    simpa only [upper, add_zero, sub_self] using (hdiv.add hinv).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hμ_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hμ_pos
  let Z : Ω N → ℕ := fun ω ↦ compCountOfSize (unionGraph (G N · ω)) 1
  let Zℝ : Ω N → ℝ := fun ω ↦ (Z ω : ℝ)
  have hZ_ae : AEMeasurable Z (P N) := aemeasurable_compCountOfSize_one_unionGraph (hG_meas N)
  have hZℝ_ae : AEMeasurable Zℝ (P N) := Measurable.of_discrete.comp_aemeasurable hZ_ae
  have hZ_le (ω : Ω N) : Z ω ≤ n N := by
    dsimp only [Z]
    rw [compCountOfSize_one_eq_sum_vertDeg_zero]
    calc ∑ v : Fin (n N), (if vertDeg (unionGraph (G N · ω)) v = 0 then 1 else 0)
        ≤ ∑ _v : Fin (n N), 1 := Finset.sum_le_sum fun v _ ↦ by split_ifs <;> omega
      _ = n N := by simp
  have hZ_mem : MemLp Zℝ 2 (P N) := MemLp.of_bound hZℝ_ae.aestronglyMeasurable (n N : ℝ)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hZ_le ω)
  have hset_null : NullMeasurableSet {ω | Z ω = 0} (P N) :=
    hZ_ae.nullMeasurable (measurableSet_singleton 0)
  have hμ_eq : ∫ ω, Zℝ ω ∂(P N) = μ N := by
    dsimp only [μ, Zℝ, Z]; rw [factorialMoment_one, moment_one]
  have hcheb : (μ N) ^ 2 * (P N).real {ω | Z ω = 0} ≤ variance Zℝ (P N) := by
    have hind_int : Integrable ({ω | Z ω = 0}.indicator (fun _ ↦ (μ N) ^ 2)) (P N) :=
      (integrable_const _).indicator₀ hset_null
    have hvar_int : Integrable (fun ω ↦ (Zℝ ω - (P N)[Zℝ]) ^ 2) (P N) := by
      have hsub : MemLp (fun ω ↦ Zℝ ω - (P N)[Zℝ]) 2 (P N) := hZ_mem.sub (memLp_const _)
      exact hsub.integrable_sq
    calc (μ N) ^ 2 * (P N).real {ω | Z ω = 0}
        = ∫ ω, {ω | Z ω = 0}.indicator (fun _ ↦ (μ N) ^ 2) ω ∂(P N) := by
          rw [integral_indicator₀ hset_null, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, (Zℝ ω - (P N)[Zℝ]) ^ 2 ∂(P N) :=
          integral_mono hind_int hvar_int fun ω ↦ by
            by_cases hω : Z ω = 0
            · have hZ0 : Zℝ ω = 0 := by simp [Zℝ, hω]
              rw [Set.indicator_of_mem hω, hZ0, hμ_eq, zero_sub, neg_sq]
            · rw [Set.indicator_of_notMem hω]
              exact sq_nonneg _
      _ = variance Zℝ (P N) := (variance_eq_integral hZℝ_ae).symm
  have hvar_eq : variance Zℝ (P N) = factorialMoment Zℝ 2 (P N) + μ N - (μ N) ^ 2 := by
    rw [variance_eq_factorialMoment_two_add_sub_sq hZ_mem, moment_one, hμ_eq]
  have hdiv_le : (P N).real {ω | Z ω = 0} ≤
      (factorialMoment Zℝ 2 (P N) + μ N - (μ N) ^ 2) / (μ N) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_ne_zero hμ_pos.ne')]
    nlinarith [hcheb, hvar_eq]
  have hexp_eq : Real.exp (2 * lambdaVal (n N) (m N) (P N) (G N) 0) =
      (Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) ^ 2 := by
    rw [← Real.exp_nat_mul]; simp
  have hupper_eq : upper N =
      (factorialMoment Zℝ 2 (P N) + μ N - (μ N) ^ 2) / (μ N) ^ 2 := by
    dsimp only [upper, Zℝ, Z]
    rw [hexp_eq]
    field_simp [(Real.exp_pos _).ne', hμ_pos.ne']
  simpa only [hupper_eq] using hdiv_le

/-- When `\lambda_N(0) → -∞`, the union graph has no isolated vertices with high probability. -/
theorem lemma2_tendsto_one_of_tendsto_atBot {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (h2 : Tendsto (fun N ↦ ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N)) / ((n N : ℝ) / Real.log (n N)))
      atTop (𝓝 0))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0})
      atTop (𝓝 1) := by
  have hG_meas : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hr1 := tendsto_factorialMoment_isolatedCount_div_exp hn hm hmO hIndep hSymm h2 1
  simp only [Nat.cast_one, one_mul] at hr1
  have hexp_zero : Tendsto (fun N ↦ Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlam
  have hμ_zero : Tendsto (fun N ↦
      factorialMoment (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) 1 (P N))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun N ↦
        (factorialMoment (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) 1 (P N) /
            Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) *
          Real.exp (lambdaVal (n N) (m N) (P N) (G N) 0)) atTop (𝓝 (1 * 0)) :=
      hr1.mul hexp_zero
    rw [mul_zero] at hmul
    exact hmul.congr fun N ↦ div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hge1_zero : Tendsto (fun N ↦
      (P N).real {ω | 1 ≤ compCountOfSize (unionGraph (G N · ω)) 1}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hμ_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun N ↦ ?_)
    let Z : Ω N → ℕ := fun ω ↦ compCountOfSize (unionGraph (G N · ω)) 1
    have hZ_ae : AEMeasurable Z (P N) := aemeasurable_compCountOfSize_one_unionGraph (hG_meas N)
    have hset_null : NullMeasurableSet {ω | 1 ≤ Z ω} (P N) :=
      hZ_ae.nullMeasurable measurableSet_Ici
    have hZ_int : Integrable (fun ω ↦ (Z ω : ℝ)) (P N) :=
      integrable_of_aemeasurable_simpleGraph (aemeasurable_unionGraph (hG_meas N))
        fun H ↦ (compCountOfSize H 1 : ℝ)
    calc (P N).real {ω | 1 ≤ Z ω}
        = ∫ ω, {ω | 1 ≤ Z ω}.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P N) := by
          rw [integral_indicator₀ hset_null, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ω, (Z ω : ℝ) ∂(P N) :=
          integral_mono ((integrable_const 1).indicator₀ hset_null) hZ_int fun ω ↦ by
            by_cases hω : 1 ≤ Z ω
            · rw [Set.indicator_of_mem hω]; exact_mod_cast hω
            · rw [Set.indicator_of_notMem hω]; exact Nat.cast_nonneg _
      _ = factorialMoment (fun ω ↦ (Z ω : ℝ)) 1 (P N) := by
          rw [factorialMoment_one, moment_one]
  have hcomp_eq (N : ℕ) : (P N).real {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0} =
      1 - (P N).real {ω | 1 ≤ compCountOfSize (unionGraph (G N · ω)) 1} := by
    have hZ_ae : AEMeasurable (fun ω ↦ compCountOfSize (unionGraph (G N · ω)) 1) (P N) :=
      aemeasurable_compCountOfSize_one_unionGraph (hG_meas N)
    have hnull : NullMeasurableSet {ω | 1 ≤ compCountOfSize (unionGraph (G N · ω)) 1} (P N) :=
      hZ_ae.nullMeasurable (measurableSet_Ici (a := 1))
    have hset : {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0} =
        {ω | 1 ≤ compCountOfSize (unionGraph (G N · ω)) 1}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]; omega
    rw [hset, measureReal_compl₀ hnull, probReal_univ]
  simp_rw [hcomp_eq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hge1_zero

/-- When `\lambda_N(0) → c`, the isolated vertex count converges in distribution to the Poisson
law with mean `exp c`, and the probability of zero isolated vertices converges to `exp (-exp c)`. -/
theorem lemma2_tendsto_poisson_of_tendsto {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (h2 : Tendsto (fun N ↦ ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        ∫ ω, ((nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N)) / ((n N : ℝ) / Real.log (n N)))
      atTop (𝓝 0))
    {c : ℝ} (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop (𝓝 c)) :
    TendstoInDistribution (fun N ω ↦ compCountOfSize (unionGraph (G N · ω)) 1) atTop id P
        (ProbabilityTheory.poissonMeasure (Real.toNNReal (Real.exp c))) ∧
      Tendsto (fun N ↦ (P N).real {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0})
        atTop (𝓝 (Real.exp (-Real.exp c))) := by
  have hG_meas : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  let y : ℝ≥0 := Real.toNNReal (Real.exp c)
  have hy_coe : (y : ℝ) = Real.exp c := Real.coe_toNNReal _ (Real.exp_pos c).le
  have hZ : ∀ N, AEMeasurable (fun ω ↦ compCountOfSize (unionGraph (G N · ω)) 1) (P N) :=
    fun N ↦ aemeasurable_compCountOfSize_one_unionGraph (hG_meas N)
  have hint : ∀ r : ℕ, ∀ᶠ N in atTop,
      Integrable (fun ω ↦
        (descPochhammer ℝ r).eval
          ((compCountOfSize (unionGraph (G N · ω)) 1 : ℕ) : ℝ)) (P N) := fun r ↦
    Eventually.of_forall fun N ↦
      integrable_of_aemeasurable_simpleGraph (aemeasurable_unionGraph (hG_meas N))
        fun H ↦ (descPochhammer ℝ r).eval (compCountOfSize H 1 : ℝ)
  have hfac : ∀ r : ℕ, Tendsto (fun N ↦ ProbabilityTheory.factorialMoment
        (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) r (P N))
      atTop (𝓝 ((y : ℝ) ^ r)) := fun r ↦ by
    have hratio := tendsto_factorialMoment_isolatedCount_div_exp hn hm hmO hIndep hSymm h2 r
    have hexp : Tendsto (fun N ↦ Real.exp ((r : ℝ) * lambdaVal (n N) (m N) (P N) (G N) 0))
        atTop (𝓝 (Real.exp ((r : ℝ) * c))) :=
      (Real.continuous_exp.tendsto _).comp (hlam.const_mul (r : ℝ))
    have hpow : Real.exp ((r : ℝ) * c) = (y : ℝ) ^ r := by
      rw [hy_coe, Real.exp_nat_mul]
    have hmul : Tendsto (fun N ↦
        (ProbabilityTheory.factorialMoment
          (fun ω ↦ (compCountOfSize (unionGraph (G N · ω)) 1 : ℝ)) r (P N) /
          Real.exp ((r : ℝ) * lambdaVal (n N) (m N) (P N) (G N) 0)) *
          Real.exp ((r : ℝ) * lambdaVal (n N) (m N) (P N) (G N) 0))
        atTop (𝓝 (1 * (y : ℝ) ^ r)) :=
      hratio.mul (hpow ▸ hexp)
    rw [one_mul] at hmul
    exact hmul.congr fun N ↦ div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hzero := tendsto_probReal_eq_zero_exp_of_tendsto_factorialMoment hZ hint hfac
  rw [hy_coe] at hzero
  exact ⟨tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment hZ hint hfac, hzero⟩

end Lemma2Regimes

end Papers.arxiv_2602_02166

end
