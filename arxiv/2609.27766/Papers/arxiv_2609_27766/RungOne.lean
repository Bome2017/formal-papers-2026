module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27766.MasterPrinciple

import PaperLib.Probability.LargeDeviations.SequentialDeviation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Rung 1: Cramér's Condition (One Negative Moment)

This module formalizes Section 4.1 (`sec:rung1`) and Appendix A.5 (`app:rung1`, together with
`prp:cramer-equiv` from `app:rung2`) of Patrick Forré, *Type-II Error Bounds for Test
Supermartingales from Lower-Tail Hypotheses* (`arXiv:2609.27766v1`):

1. **Cramér's condition** (`hyp:cramer`, `eq:h1`): a single conditional negative moment bound
   `E_{P₁}[E_n^{-s₀} | ℱ_n] ≤ ρ_n` `P₁`-a.s. for a fixed tilt `s₀ > 0` and predictable `ρ_n > 0`.
2. **Rung 1 chord majorant, rate function, and bounds** (`cor:rung1`, `eq:maj-rung1`,
   `eq:rate-rung1`, `eq:bound-rung1`, `eq:bound-rung1b`): nonnegativity of `κ_n = log ρ_n + s₀ c_n`
   under exact drift (`P₁[L_n | ℱ_n] = c_n`), unconditional chord majorant via conditional
   Lyapunov, linear-with-a-kink rate function `(s₀ x - K_t)_+`, optimizing tilt `s* ∈ {0, s₀}`,
   and both the deviation form and transparent product form of the type-II error bound.
3. **Drift-free rung 1** (`rem:rung1nodrift`, `eq:bound-rung1c`): drift cancellation in the
   combined aggregate and the direct `P₁`-supermartingale bound `γ̄_t(α) ≤ γ_t(α) ≤ α^{-s₀} ρ̄_t`
   requiring no drift certificate.
4. **Critical horizon and Jensen floor** (`rem:rung1-horizon`, `eq:crit`, `rem:jensenfloor`):
   homogeneous critical horizon `t₀ = s₀ ℓ / (s₀ c - κ) ≥ ℓ / c`, the per-step rate ceiling
   `log(1 / ρ_n) ≤ s₀ c_n`, and the null-measure floor `P₀⁻[E_n^{-s} | ℱ_n] ≥ 1`.
5. **Likelihood ratio and harmonic non-uniformity** (`rem:lrfree`, `rem:uniformity`): exact
   likelihood ratio satisfies `hyp:cramer` with `s₀ = 1` and `ρ = P₀(R > 0) ≤ 1`; harmonic factors
   `ρ_k = exp(-1 / (k + 1))` yield only the polynomial bound `α^{-s₀} / t`.
6. **Equivalent forms of Cramér's condition** (`prp:cramer-equiv`): equivalence of polynomial
   near-zero tails, exponential lower log-tails, and finite negative moments, with equal optimal
   exponent suprema.

## Main declarations

* `Papers.«arxiv-2609.27766».IsCramerHyp`, `Papers.«arxiv-2609.27766».rung1Kappa`,
  `Papers.«arxiv-2609.27766».rung1Kappa_nonneg_of_exact_drift`,
  `Papers.«arxiv-2609.27766».rung1Majorant`, `Papers.«arxiv-2609.27766».isMajorant_rung1`.
* `Papers.«arxiv-2609.27766».rung1Aggregate`, `Papers.«arxiv-2609.27766».rateFun_rung1`,
  `Papers.«arxiv-2609.27766».rung1_typeII_bound_nodrift`,
  `Papers.«arxiv-2609.27766».rung1_typeII_bound`,
  `Papers.«arxiv-2609.27766».rung1_typeII_bound_const`.
* `Papers.«arxiv-2609.27766».rung1CriticalHorizon`,
  `Papers.«arxiv-2609.27766».rung1CriticalHorizon_ge`,
  `Papers.«arxiv-2609.27766».condLExp_rpow_neg_ge_one_null`.
* `Papers.«arxiv-2609.27766».lintegral_rnDeriv_rpow_neg_one`,
  `Papers.«arxiv-2609.27766».isCramerHyp_iid_rnDeriv`,
  `Papers.«arxiv-2609.27766».rung1_typeII_bound_harmonic`.
* `Papers.«arxiv-2609.27766».cramer_condition_equiv`,
  `Papers.«arxiv-2609.27766».cramer_optimal_exponent_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Conditional Lyapunov inequality and null-measure Jensen floor -/

section CondLyapunov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma ennreal_rpow_theta_le_linear {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x v : ℝ≥0∞} (hv0 : 0 < v) (hv : v < ⊤) :
    x ^ θ ≤ ENNReal.ofReal θ * v ^ (θ - 1) * x + ENNReal.ofReal (1 - θ) * v ^ θ := by
  have hv_ne0 : v ≠ 0 := hv0.ne'
  have hv_ne_top : v ≠ ⊤ := hv.ne
  have h1 : v ^ (1 - θ) * x ^ θ ≤ ENNReal.ofReal (1 - θ) * v + ENNReal.ofReal θ * x :=
    ENNReal.geom_mean_le_arith_mean2_weighted_ofReal hθ0.le hθ1.le v x
  have hmul := mul_le_mul_right h1 (v ^ (θ - 1))
  have hv_pow1 : v ^ (θ - 1) * v ^ (1 - θ) = 1 := by
    rw [← ENNReal.rpow_add _ _ hv_ne0 hv_ne_top, show θ - 1 + (1 - θ) = 0 by ring,
      ENNReal.rpow_zero]
  have hv_pow2 : v ^ (θ - 1) * v = v ^ θ := by
    conv_rhs => rw [show θ = (θ - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ hv_ne0 hv_ne_top, ENNReal.rpow_one]
  calc
    x ^ θ = (v ^ (θ - 1) * v ^ (1 - θ)) * x ^ θ := by rw [hv_pow1, one_mul]
    _ = v ^ (θ - 1) * (v ^ (1 - θ) * x ^ θ) := by rw [mul_assoc]
    _ ≤ v ^ (θ - 1) * (ENNReal.ofReal (1 - θ) * v + ENNReal.ofReal θ * x) := hmul
    _ = ENNReal.ofReal θ * v ^ (θ - 1) * x + ENNReal.ofReal (1 - θ) * v ^ θ := by
          rw [mul_add]
          have ha : v ^ (θ - 1) * (ENNReal.ofReal (1 - θ) * v) =
              ENNReal.ofReal (1 - θ) * v ^ θ := by
            calc
              v ^ (θ - 1) * (ENNReal.ofReal (1 - θ) * v)
                  = ENNReal.ofReal (1 - θ) * (v ^ (θ - 1) * v) := by ring
              _ = ENNReal.ofReal (1 - θ) * v ^ θ := by rw [hv_pow2]
          have hb : v ^ (θ - 1) * (ENNReal.ofReal θ * x) =
              ENNReal.ofReal θ * v ^ (θ - 1) * x := by ring
          rw [ha, hb, add_comm]

private lemma condLExp_rpow_le_rpow_condLExp {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable[mΩ] X P)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    P⁻[fun ω ↦ X ω ^ θ | m] ≤ᵐ[P] fun ω ↦ (P⁻[X | m] ω) ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · filter_upwards with ω
    simp [ENNReal.rpow_zero, condLExp_const hm P 1]
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt
  · filter_upwards with ω
    simp
  set Y : Ω → ℝ≥0∞ := P⁻[X | m]
  have hY_m : Measurable[m] Y := measurable_condLExp m P X
  let A₀ : Set Ω := {ω | Y ω = 0}
  let A_pos : Set Ω := {ω | 0 < Y ω ∧ Y ω < ⊤}
  have hA₀_m : MeasurableSet[m] A₀ := hY_m (measurableSet_singleton 0)
  have hA_pos_m : MeasurableSet[m] A_pos :=
    (measurableSet_lt measurable_const hY_m).inter (measurableSet_lt hY_m measurable_const)
  -- On `A₀`, `X = 0` a.e., so `P⁻[X ^ θ | m] = 0` a.e.
  have hzero_ae : ∀ᵐ ω ∂P, ω ∈ A₀ → P⁻[fun ω' ↦ X ω' ^ θ | m] ω = 0 := by
    have hX0 : ∫⁻ ω in A₀, X ω ∂P = 0 := by
      rw [← setLIntegral_condLExp hm P X hA₀_m]
      refine (setLIntegral_congr_fun (hm A₀ hA₀_m) fun ω hω ↦ hω).trans ?_
      simp
    have hX_ae0 : ∀ᵐ ω ∂P.restrict A₀, X ω = 0 :=
      (lintegral_eq_zero_iff' hX.restrict).mp hX0
    have hpow_int0 : ∫⁻ ω in A₀, P⁻[fun ω' ↦ X ω' ^ θ | m] ω ∂P = 0 := by
      rw [setLIntegral_condLExp hm P _ hA₀_m]
      refine (lintegral_eq_zero_iff' (hX.pow_const θ).restrict).mpr ?_
      filter_upwards [hX_ae0] with ω hω
      simp [hω, ENNReal.zero_rpow_of_pos hθ_pos]
    have hcond_ae0 : ∀ᵐ ω ∂P.restrict A₀, P⁻[fun ω' ↦ X ω' ^ θ | m] ω = 0 :=
      (lintegral_eq_zero_iff (measurable_condLExp' m P _)).mp hpow_int0
    exact (ae_restrict_iff' (hm A₀ hA₀_m)).mp hcond_ae0
  -- On `A_pos`, apply the tangent-line Young inequality with `v = Y ω`.
  let g₁ : Ω → ℝ≥0∞ := A_pos.indicator (fun ω ↦ ENNReal.ofReal θ * Y ω ^ (θ - 1))
  let g₂ : Ω → ℝ≥0∞ := A_pos.indicator (fun ω ↦ ENNReal.ofReal (1 - θ) * Y ω ^ θ)
  have hg₁_m : Measurable[m] g₁ :=
    (measurable_const.mul (hY_m.pow_const (θ - 1))).indicator hA_pos_m
  have hg₂_m : Measurable[m] g₂ :=
    (measurable_const.mul (hY_m.pow_const θ)).indicator hA_pos_m
  have hpt : (fun ω ↦ A_pos.indicator (fun ω' ↦ X ω' ^ θ) ω) ≤ᵐ[P]
      (fun ω ↦ g₁ ω * X ω + g₂ ω) := by
    refine ae_of_all P fun ω ↦ ?_
    by_cases hω : ω ∈ A_pos
    · simp only [Set.indicator_of_mem hω, g₁, g₂]
      exact ennreal_rpow_theta_le_linear hθ_pos hθ_lt hω.1 hω.2
    · simp [hω, g₁, g₂]
  have hmono := condLExp_mono (mΩ := m) hpt
  have hind_pull : P⁻[fun ω ↦ A_pos.indicator (fun ω' ↦ X ω' ^ θ) ω | m] =ᵐ[P]
      fun ω ↦ A_pos.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * P⁻[fun ω' ↦ X ω' ^ θ | m] ω := by
    have hEq : (fun ω ↦ A_pos.indicator (fun ω' ↦ X ω' ^ θ) ω) =
        (fun ω ↦ A_pos.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) * (fun ω ↦ X ω ^ θ) := by
      ext ω; by_cases hω : ω ∈ A_pos <;> simp [hω]
    rw [hEq]
    exact TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm
      (measurable_const.indicator hA_pos_m) (hX.pow_const θ)
  have hadd : P⁻[(fun ω ↦ g₁ ω * X ω) + g₂ | m] =ᵐ[P]
      P⁻[fun ω ↦ g₁ ω * X ω | m] + P⁻[g₂ | m] :=
    condLExp_add_right (fun ω ↦ g₁ ω * X ω) (hg₂_m.mono hm le_rfl).aemeasurable
  have hpull1 : P⁻[g₁ * X | m] =ᵐ[P] g₁ * Y :=
    TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm hg₁_m hX
  have hg₂_eq : P⁻[g₂ | m] = g₂ := condLExp_eq_self hm P hg₂_m
  filter_upwards [hzero_ae, hmono, hind_pull, hadd, hpull1] with ω h0 hle hl hr1 hr2
  rcases eq_or_ne (Y ω) 0 with hY0 | hYne0
  · rw [h0 hY0]; exact zero_le (α := ℝ≥0∞)
  rcases eq_or_ne (Y ω) ⊤ with hYtop | hYneTop
  · rw [hYtop, ENNReal.top_rpow_of_pos hθ_pos]; exact le_top
  have hmem : ω ∈ A_pos := ⟨pos_iff_ne_zero.mpr hYne0, lt_top_iff_ne_top.mpr hYneTop⟩
  have hle' : P⁻[fun ω' ↦ X ω' ^ θ | m] ω ≤ g₁ ω * Y ω + g₂ ω := by
    have hl' : P⁻[fun ω' ↦ A_pos.indicator (fun ω'' ↦ X ω'' ^ θ) ω' | m] ω =
        P⁻[fun ω' ↦ X ω' ^ θ | m] ω := by
      simpa [Set.indicator_of_mem hmem] using hl
    have hr' : P⁻[fun ω' ↦ g₁ ω' * X ω' + g₂ ω' | m] ω = g₁ ω * Y ω + g₂ ω := by
      change P⁻[(fun ω' ↦ g₁ ω' * X ω') + g₂ | m] ω = g₁ ω * Y ω + g₂ ω
      rw [hr1, Pi.add_apply, hg₂_eq]
      change P⁻[g₁ * X | m] ω + g₂ ω = g₁ ω * Y ω + g₂ ω
      rw [hr2, Pi.mul_apply]
    rwa [hl', hr'] at hle
  refine hle'.trans_eq ?_
  simp only [g₁, g₂, Set.indicator_of_mem hmem]
  have hYpow : Y ω ^ (θ - 1) * Y ω = Y ω ^ θ := by
    conv_rhs => rw [show θ = (θ - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ hYne0 hYneTop, ENNReal.rpow_one]
  calc
    ENNReal.ofReal θ * Y ω ^ (θ - 1) * Y ω + ENNReal.ofReal (1 - θ) * Y ω ^ θ
        = ENNReal.ofReal θ * (Y ω ^ (θ - 1) * Y ω) + ENNReal.ofReal (1 - θ) * Y ω ^ θ := by
          rw [mul_assoc]
    _ = (ENNReal.ofReal θ + ENNReal.ofReal (1 - θ)) * Y ω ^ θ := by rw [hYpow, add_mul]
    _ = Y ω ^ θ := by
          rw [← ENNReal.ofReal_add hθ0 (sub_nonneg.mpr hθ1), add_sub_cancel,
            ENNReal.ofReal_one, one_mul]

/-- **Null-measure Jensen floor** (`rem:jensenfloor`): for any betting sequence `(E_n)` under
`P₀` (`E_{P₀}[E_n | ℱ_n] ≤ 1` `P₀`-a.s.) and any `s ≥ 0`, `E_{P₀}[E_n^{-s} | ℱ_n] ≥ 1` `P₀`-a.s.
Thus Cramér's condition with `ρ_n < 1` can never hold under the null `P₀`. -/
theorem condLExp_rpow_neg_ge_one_null {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] (hE : IsBettingSequence E ℱ P₀)
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 : Ω → ℝ≥0∞) ≤ᵐ[P₀] P₀⁻[fun ω ↦ E n ω ^ (-s) | ℱ n] := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · filter_upwards with ω
    simp [ENNReal.rpow_zero, condLExp_const (ℱ.le n) P₀ 1]
  have h1s_pos : 0 < 1 + s := by linarith
  have hθ0 : 0 ≤ s / (1 + s) := div_nonneg hs h1s_pos.le
  have hθ1 : s / (1 + s) ≤ 1 := (div_le_one h1s_pos).mpr (by linarith)
  have h1sub : 1 - s / (1 + s) = 1 / (1 + s) := by field_simp [h1s_pos.ne']; ring
  -- Pointwise tangent inequality: `1 + s ≤ x ^ (-s) + s * x`.
  have hpt : (fun _ : Ω ↦ ENNReal.ofReal (1 + s)) ≤ᵐ[P₀]
      (fun ω ↦ E n ω ^ (-s) + ENNReal.ofReal s * E n ω) := by
    refine ae_of_all P₀ fun ω ↦ ?_
    dsimp only
    by_cases h0 : E n ω = 0
    · rw [h0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs_pos), top_add]; exact le_top
    by_cases htop : E n ω = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs_pos).ne', add_top]; exact le_top
    have ham := ENNReal.geom_mean_le_arith_mean2_weighted_ofReal hθ0 hθ1 (E n ω ^ (-s)) (E n ω)
    rw [h1sub] at ham
    have hlhs : (E n ω ^ (-s)) ^ (1 / (1 + s)) * E n ω ^ (s / (1 + s)) = 1 := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ h0 htop,
        show -s * (1 / (1 + s)) + s / (1 + s) = 0 by ring, ENNReal.rpow_zero]
    rw [hlhs] at ham
    have hmul := mul_le_mul_right ham (ENNReal.ofReal (1 + s))
    rw [mul_one, mul_add] at hmul
    have hc1 : ENNReal.ofReal (1 + s) * (ENNReal.ofReal (1 / (1 + s)) * E n ω ^ (-s)) =
        E n ω ^ (-s) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul h1s_pos.le, mul_one_div_cancel h1s_pos.ne',
        ENNReal.ofReal_one, one_mul]
    have hc2 : ENNReal.ofReal (1 + s) * (ENNReal.ofReal (s / (1 + s)) * E n ω) =
        ENNReal.ofReal s * E n ω := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul h1s_pos.le, mul_div_cancel₀ s h1s_pos.ne']
    rwa [hc1, hc2] at hmul
  have hmono := condLExp_mono (mΩ := ℱ n) hpt
  have hconst : P₀⁻[fun _ : Ω ↦ ENNReal.ofReal (1 + s) | ℱ n] = fun _ ↦ ENNReal.ofReal (1 + s) :=
    condLExp_const (ℱ.le n) P₀ _
  have hadd : P₀⁻[(fun ω ↦ E n ω ^ (-s)) + (fun ω ↦ ENNReal.ofReal s * E n ω) | ℱ n] =ᵐ[P₀]
      P₀⁻[fun ω ↦ E n ω ^ (-s) | ℱ n] + P₀⁻[fun ω ↦ ENNReal.ofReal s * E n ω | ℱ n] :=
    condLExp_add_left _ ((hE.measurable n).pow_const (-s)).aemeasurable
  have hsmul : P₀⁻[fun ω ↦ ENNReal.ofReal s * E n ω | ℱ n] =ᵐ[P₀]
      fun ω ↦ ENNReal.ofReal s * P₀⁻[E n | ℱ n] ω :=
    condLExp_smul (E n) (hE.measurable n).aemeasurable (ENNReal.ofReal s)
  filter_upwards [hmono, hadd, hsmul, hE.condLExp_le_one n] with ω hle ha hsm hle1
  have h1 : ENNReal.ofReal (1 + s) ≤ P₀⁻[fun ω' ↦ E n ω' ^ (-s) | ℱ n] ω +
      ENNReal.ofReal s * P₀⁻[E n | ℱ n] ω := by
    rw [hconst] at hle
    exact hle.trans_eq (by change P₀⁻[(fun ω' ↦ E n ω' ^ (-s)) +
      (fun ω' ↦ ENNReal.ofReal s * E n ω') | ℱ n] ω = _; rw [ha, Pi.add_apply, hsm])
  have h2 : ENNReal.ofReal (1 + s) ≤ P₀⁻[fun ω' ↦ E n ω' ^ (-s) | ℱ n] ω + ENNReal.ofReal s := by
    refine h1.trans (add_le_add_right ?_ _)
    simpa [mul_one] using mul_le_mul_right hle1 (ENNReal.ofReal s)
  rw [ENNReal.ofReal_add zero_le_one hs, ENNReal.ofReal_one] at h2
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2

end CondLyapunov

/-! ### Cramér's hypothesis (`hyp:cramer`) and Rung 1 (`cor:rung1`, `rem:rung1nodrift`) -/

section Rung1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Cramér's condition — one negative moment** (`hyp:cramer`, `eq:h1`, and predictable form
in `rem:rung1nodrift`): there exist `s₀ > 0` and predictable `ρ_n > 0` such that
`E_{P₁}[E_n^{-s₀} | ℱ_n] ≤ ρ_n` `P₁`-a.s. for every `n : ℕ`. -/
def IsCramerHyp (E : ℕ → Ω → ℝ≥0∞) (s₀ : ℝ) (ρ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) : Prop :=
  0 < s₀ ∧
    (∀ n : ℕ, Measurable[ℱ n] (ρ n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 < ρ n ω) ∧
    (∀ n : ℕ, P₁⁻[fun ω ↦ E n ω ^ (-s₀) | ℱ n] ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (ρ n ω))

/-- Definitional unfolding of `IsCramerHyp`. -/
theorem isCramerHyp_def (E : ℕ → Ω → ℝ≥0∞) (s₀ : ℝ) (ρ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) :
    IsCramerHyp E s₀ ρ ℱ P₁ =
      (0 < s₀ ∧
        (∀ n : ℕ, Measurable[ℱ n] (ρ n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 < ρ n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ E n ω ^ (-s₀) | ℱ n] ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (ρ n ω))) := by
  rfl

/-- Characterization of `IsCramerHyp`. -/
@[simp]
theorem isCramerHyp_iff {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} :
    IsCramerHyp E s₀ ρ ℱ P₁ ↔
      0 < s₀ ∧
        (∀ n : ℕ, Measurable[ℱ n] (ρ n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 < ρ n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ E n ω ^ (-s₀) | ℱ n] ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (ρ n ω)) := by
  rfl

/-- Positivity of `s₀` extracted from `IsCramerHyp`. -/
theorem IsCramerHyp.s₀_pos {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} (h : IsCramerHyp E s₀ ρ ℱ P₁) : 0 < s₀ :=
  h.1

/-- Predictability of `ρ n` extracted from `IsCramerHyp`. -/
theorem IsCramerHyp.measurable_rho {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (h : IsCramerHyp E s₀ ρ ℱ P₁) (n : ℕ) :
    Measurable[ℱ n] (ρ n) :=
  h.2.1 n

/-- Strict positivity of `ρ n ω` extracted from `IsCramerHyp`. -/
theorem IsCramerHyp.rho_pos {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} (h : IsCramerHyp E s₀ ρ ℱ P₁) (n : ℕ) (ω : Ω) : 0 < ρ n ω :=
  h.2.2.1 n ω

/-- Conditional negative-moment bound extracted from `IsCramerHyp`. -/
theorem IsCramerHyp.condLExp_le {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (h : IsCramerHyp E s₀ ρ ℱ P₁) (n : ℕ) :
    P₁⁻[fun ω ↦ E n ω ^ (-s₀) | ℱ n] ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (ρ n ω) :=
  h.2.2.2 n

/-- Cramér's hypothesis forces `0 < E n` `P₁`-a.s. for every `n`. -/
theorem IsCramerHyp.ae_pos {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁] (h : IsCramerHyp E s₀ ρ ℱ P₁)
    (hEmeas : ∀ n, Measurable (E n)) (n : ℕ) :
    ∀ᵐ ω ∂P₁, 0 < E n ω := by
  have hfin : ∀ᵐ ω ∂P₁, P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω < ⊤ := by
    filter_upwards [h.condLExp_le n] with ω hω
    exact hω.trans_lt ENNReal.ofReal_lt_top
  have hnull_k : ∀ k : ℕ,
      P₁ ({ω | P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω ≤ k} ∩ {ω | E n ω = 0}) = 0 := by
    intro k
    let A : Set Ω := {ω | P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω ≤ k}
    have hA : MeasurableSet[ℱ n] A := (measurable_condLExp (ℱ n) P₁ _) measurableSet_Iic
    have hlt : ∫⁻ ω in A, E n ω ^ (-s₀) ∂P₁ < ⊤ := by
      rw [← setLIntegral_condLExp (hm := ℱ.le n) P₁ (fun ω ↦ E n ω ^ (-s₀)) hA]
      calc
        ∫⁻ ω in A, P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω ∂P₁
            ≤ ∫⁻ _ω in A, (k : ℝ≥0∞) ∂P₁ := setLIntegral_mono' (ℱ.le n A hA) fun _ hω ↦ hω
        _ = (k : ℝ≥0∞) * P₁ A := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) (measure_lt_top P₁ A)
    have hae : ∀ᵐ ω ∂P₁.restrict A, E n ω ^ (-s₀) < ⊤ :=
      ae_lt_top ((hEmeas n).pow_const (-s₀)) hlt.ne
    have h0 : P₁.restrict A {ω | E n ω = 0} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      simp only [mem_ofPred_eq, not_lt, top_le_iff]
      rw [hω, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr h.s₀_pos)]
    simpa [Measure.restrict_apply', ℱ.le n A hA, inter_comm] using h0
  have hcov : {ω | E n ω = 0} ⊆
      {ω | ¬ P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω < ⊤} ∪
        ⋃ k : ℕ, ({ω | P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω ≤ k} ∩ {ω | E n ω = 0}) := by
    intro ω hω
    by_cases hf : P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω < ⊤
    · right
      obtain ⟨k, hk⟩ := exists_nat_ge (P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω).toReal
      refine mem_iUnion.mpr ⟨k, ?_, hω⟩
      rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hk
    · exact Or.inl hf
  have hzero : P₁ {ω | E n ω = 0} = 0 :=
    measure_mono_null hcov
      (measure_union_null_iff.mpr ⟨ae_iff.mp hfin, measure_iUnion_null hnull_k⟩)
  rw [ae_iff]
  convert hzero using 2
  ext ω
  simp [pos_iff_ne_zero]

/-- Conditional Lyapunov interpolation of `IsCramerHyp`: for every `s ∈ [0, s₀]`,
`P₁⁻[E_n^{-s} | ℱ_n] ≤ ρ_n^{s / s₀}` `P₁`-a.s. -/
theorem IsCramerHyp.condLExp_rpow_neg_le {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (h : IsCramerHyp E s₀ ρ ℱ P₁) (hEmeas : ∀ n, Measurable (E n)) (n : ℕ)
    {s : ℝ} (hs0 : 0 ≤ s) (hss₀ : s ≤ s₀) :
    P₁⁻[fun ω ↦ E n ω ^ (-s) | ℱ n] ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (Real.exp (s / s₀ * Real.log (ρ n ω))) := by
  have hs₀ : 0 < s₀ := h.s₀_pos
  set θ : ℝ := s / s₀
  have hθ0 : 0 ≤ θ := div_nonneg hs0 hs₀.le
  have hθ1 : θ ≤ 1 := (div_le_one hs₀).mpr hss₀
  have hEq : (fun ω ↦ E n ω ^ (-s)) = fun ω ↦ (E n ω ^ (-s₀)) ^ θ := by
    ext ω
    rw [← ENNReal.rpow_mul]
    congr 1
    dsimp [θ]
    field_simp [hs₀.ne']
  rw [hEq]
  have hlyap := condLExp_rpow_le_rpow_condLExp (P := P₁) (ℱ.le n)
    ((hEmeas n).pow_const (-s₀)).aemeasurable hθ0 hθ1
  filter_upwards [hlyap, h.condLExp_le n] with ω h1 h2
  calc
    P₁⁻[fun ω' ↦ (E n ω' ^ (-s₀)) ^ θ | ℱ n] ω
        ≤ (P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω) ^ θ := h1
    _ ≤ ENNReal.ofReal (ρ n ω) ^ θ := ENNReal.rpow_le_rpow h2 hθ0
    _ = ENNReal.ofReal (Real.exp (θ * Real.log (ρ n ω))) := by
          rw [ENNReal.ofReal_rpow_of_pos (h.rho_pos n ω),
            Real.rpow_def_of_pos (h.rho_pos n ω), mul_comm]

/-- The rung-1 excess parameter `κ_n = log ρ_n + s₀ c_n` (`cor:rung1`). -/
noncomputable def rung1Kappa (ρ : ℕ → Ω → ℝ) (s₀ : ℝ) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.log (ρ n ω) + s₀ * c n ω

/-- Definitional unfolding of `rung1Kappa`. -/
theorem rung1Kappa_def (ρ : ℕ → Ω → ℝ) (s₀ : ℝ) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rung1Kappa ρ s₀ c n ω = Real.log (ρ n ω) + s₀ * c n ω := by
  rfl

/-- **Nonnegativity of `κ_n` under exact drift** (`cor:rung1`, `rem:jensenfloor`; see
`## Formalization Notes` in `README.md`): when `P₁[L_n | ℱ_n] = c_n` `P₁`-a.s., conditional Jensen
for `x ↦ exp(-s₀ x)` gives `0 ≤ κ_n = log ρ_n + s₀ c_n` `P₁`-a.s. (Under a strictly slack drift
certificate `c_n < E[L_n|ℱ_n]`, `κ_n` can be strictly negative.) -/
theorem rung1Kappa_nonneg_of_exact_drift {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (h : IsCramerHyp E s₀ ρ ℱ P₁) (hEmeas : ∀ n, Measurable (E n)) (n : ℕ)
    (hE_lt : ∀ᵐ ω ∂P₁, E n ω < ⊤) (hL_int : Integrable (logIncrementReal E n) P₁)
    (hExact : P₁[logIncrementReal E n | ℱ n] =ᵐ[P₁] c n) :
    ∀ᵐ ω ∂P₁, 0 ≤ rung1Kappa ρ s₀ c n ω := by
  have hpos := h.ae_pos hEmeas n
  have hExp_ae : (fun ω ↦ E n ω ^ (-s₀)) =ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (Real.exp (-s₀ * logIncrementReal E n ω)) := by
    filter_upwards [hpos, hE_lt] with ω hp hlt
    exact rpow_neg_eq_ofReal_exp_logIncrementReal hp hlt s₀
  have hjensen := ProbabilityTheory.ofReal_exp_neg_mul_condExp_le_condLExp (ℱ.le n) hL_int s₀
  have hcongr := condLExp_congr_ae (mΩ := ℱ n) hExp_ae
  filter_upwards [hjensen, hcongr, hExact, h.condLExp_le n] with ω hj hc heq hbd
  have hle_enn : ENNReal.ofReal (Real.exp (-s₀ * c n ω)) ≤ ENNReal.ofReal (ρ n ω) := by
    calc
      ENNReal.ofReal (Real.exp (-s₀ * c n ω))
          = ENNReal.ofReal (Real.exp (-s₀ * P₁[logIncrementReal E n | ℱ n] ω)) := by rw [heq]
      _ ≤ P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (-s₀ * logIncrementReal E n ω')) | ℱ n] ω := hj
      _ = P₁⁻[fun ω' ↦ E n ω' ^ (-s₀) | ℱ n] ω := hc.symm
      _ ≤ ENNReal.ofReal (ρ n ω) := hbd
  have hle_real : Real.exp (-s₀ * c n ω) ≤ ρ n ω :=
    (ENNReal.ofReal_le_ofReal_iff (h.rho_pos n ω).le).mp hle_enn
  have hlog := Real.log_le_log (Real.exp_pos _) hle_real
  rw [Real.log_exp] at hlog
  rw [rung1Kappa_def]
  linarith

/-- **The Jensen floor on the per-step rate** (`rem:jensenfloor`): under exact drift,
`log (1 / ρ_n) ≤ s₀ * c_n` `P₁`-a.s. -/
theorem rung1_rate_le_drift {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (h : IsCramerHyp E s₀ ρ ℱ P₁) (hEmeas : ∀ n, Measurable (E n)) (n : ℕ)
    (hE_lt : ∀ᵐ ω ∂P₁, E n ω < ⊤) (hL_int : Integrable (logIncrementReal E n) P₁)
    (hExact : P₁[logIncrementReal E n | ℱ n] =ᵐ[P₁] c n) :
    ∀ᵐ ω ∂P₁, Real.log (1 / ρ n ω) ≤ s₀ * c n ω := by
  filter_upwards [rung1Kappa_nonneg_of_exact_drift h hEmeas n hE_lt hL_int hExact] with ω hκ
  rw [rung1Kappa_def] at hκ
  rw [one_div, Real.log_inv]
  linarith

/-- The rung-1 chord majorant (`eq:maj-rung1`), taking `κ_n^+ = max (log ρ_n + s₀ c_n) 0` so that
nonnegativity in `[0, ∞]` holds unconditionally even under a slack drift certificate. -/
noncomputable def rung1Majorant (ρ : ℕ → Ω → ℝ) (s₀ : ℝ) (c : ℕ → Ω → ℝ)
    (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  if s ≤ s₀ then ENNReal.ofReal (s / s₀ * max (rung1Kappa ρ s₀ c n ω) 0) else ⊤

/-- Definitional unfolding of `rung1Majorant`. -/
theorem rung1Majorant_def (ρ : ℕ → Ω → ℝ) (s₀ : ℝ) (c : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung1Majorant ρ s₀ c n s ω =
      if s ≤ s₀ then ENNReal.ofReal (s / s₀ * max (rung1Kappa ρ s₀ c n ω) 0) else ⊤ := by
  rfl

/-- When `0 ≤ rung1Kappa ρ s₀ c n ω`, `rung1Majorant` equals `s / s₀ * κ_n` on `[0, s₀]`. -/
theorem rung1Majorant_eq_of_nonneg {ρ : ℕ → Ω → ℝ} {s₀ : ℝ} {c : ℕ → Ω → ℝ} {n : ℕ} {s : ℝ}
    {ω : Ω} (hss₀ : s ≤ s₀) (hκ : 0 ≤ rung1Kappa ρ s₀ c n ω) :
    rung1Majorant ρ s₀ c n s ω = ENNReal.ofReal (s / s₀ * rung1Kappa ρ s₀ c n ω) := by
  simp [rung1Majorant_def, hss₀, max_eq_left hκ]

/-- **Rung 1 chord majorant** (`cor:rung1`, `eq:maj-rung1`): under `IsCramerHyp` alone (with no
drift certificate required), `rung1Majorant ρ s₀ c` is a predictable majorant on `sMax = ⊤`. -/
theorem isMajorant_rung1 {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (h : IsCramerHyp E s₀ ρ ℱ P₁) (hEmeas : ∀ n, Measurable (E n))
    (hcmeas : ∀ n, Measurable[ℱ n] (c n)) :
    IsMajorant E c ⊤ (rung1Majorant ρ s₀ c) ℱ P₁ := by
  refine isMajorant_of_anchoredCondMGF_le (by simp) (fun n s _ _ ↦ ?_) (fun n ω ↦ ?_)
    (fun n s hs0 _ ↦ ?_)
  · by_cases hss₀ : s ≤ s₀
    · have hEq : rung1Majorant ρ s₀ c n s =
          fun ω ↦ ENNReal.ofReal (s / s₀ * max (Real.log (ρ n ω) + s₀ * c n ω) 0) := by
        ext ω; simp [rung1Majorant_def, rung1Kappa_def, hss₀]
      rw [hEq]
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul
          (((Real.measurable_log.comp (h.measurable_rho n)).add
            (measurable_const.mul (hcmeas n))).max measurable_const))
    · have hEq : rung1Majorant ρ s₀ c n s = fun _ ↦ ⊤ := by
        ext ω; simp [rung1Majorant_def, hss₀]
      rw [hEq]
      exact measurable_const
  · simp [rung1Majorant_def, h.s₀_pos.le]
  · by_cases hss₀ : s ≤ s₀
    · have hmul := anchoredCondMGF_ae_eq_mul_condLExp P₁ (hcmeas n) (hEmeas n) s
      have hlyap := h.condLExp_rpow_neg_le hEmeas n hs0 hss₀
      filter_upwards [hmul, hlyap] with ω hEq hbd
      rw [hEq, rung1Majorant_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hss₀ hnot]
      have hκ_nn : 0 ≤ s / s₀ * max (rung1Kappa ρ s₀ c n ω) 0 :=
        mul_nonneg (div_nonneg hs0 h.s₀_pos.le) (le_max_right _ _)
      rw [EReal.coe_ennreal_ofReal, max_eq_left hκ_nn, EReal.exp_coe]
      calc
        ENNReal.ofReal (Real.exp (s * c n ω)) * P₁⁻[fun ω' ↦ E n ω' ^ (-s) | ℱ n] ω
            ≤ ENNReal.ofReal (Real.exp (s * c n ω)) *
                ENNReal.ofReal (Real.exp (s / s₀ * Real.log (ρ n ω))) :=
              mul_le_mul_right hbd _
        _ = ENNReal.ofReal (Real.exp (s / s₀ * rung1Kappa ρ s₀ c n ω)) := by
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, rung1Kappa_def]
              congr 2
              have hs₀_ne : s₀ ≠ 0 := h.s₀_pos.ne'
              field_simp [hs₀_ne]; ring
        _ ≤ ENNReal.ofReal (Real.exp (s / s₀ * max (rung1Kappa ρ s₀ c n ω) 0)) := by
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hs0 h.s₀_pos.le)
    · refine ae_of_all P₁ fun ω ↦ ?_
      simp [rung1Majorant_def, hss₀]

/-- Deterministic rung-1 aggregate `Ψ(s) = (s / s₀) * K` on `[0, s₀]` and `⊤` for `s > s₀`. -/
noncomputable def rung1Aggregate (s₀ K : ℝ) (s : ℝ) : ℝ≥0∞ :=
  if s ≤ s₀ then ENNReal.ofReal (s / s₀ * K) else ⊤

/-- Definitional unfolding of `rung1Aggregate`. -/
theorem rung1Aggregate_def (s₀ K s : ℝ) :
    rung1Aggregate s₀ K s = if s ≤ s₀ then ENNReal.ofReal (s / s₀ * K) else ⊤ := by
  rfl

/-- **Rung 1 rate function** (`cor:rung1`, `eq:rate-rung1`): for `s₀ > 0`, `K ≥ 0`, and any
`x : ℝ`, `(Ψ)^⋆(x) = (s₀ x - K)_+`. -/
theorem rateFun_rung1 {s₀ K : ℝ} (hs₀ : 0 < s₀) (hK : 0 ≤ K) (x : ℝ) :
    rateFun ⊤ (rung1Aggregate s₀ K) x = ENNReal.ofReal (max (s₀ * x - K) 0) := by
  refine le_antisymm ?_ ?_
  · refine rateFun_le fun s hs0 _ hfin ↦ ?_
    have hss₀ : s ≤ s₀ := by
      by_contra hgt
      exact hfin (by simp [rung1Aggregate_def, hgt])
    have hval : (rung1Aggregate s₀ K s).toReal = s / s₀ * K := by
      simp [rung1Aggregate_def, hss₀,
        ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hs0 hs₀.le) hK)]
    rw [hval]
    have hlin : s * x - s / s₀ * K = s / s₀ * (s₀ * x - K) := by
      field_simp [hs₀.ne']
    rw [hlin]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      s / s₀ * (s₀ * x - K) ≤ s / s₀ * max (s₀ * x - K) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hs0 hs₀.le)
      _ ≤ 1 * max (s₀ * x - K) 0 :=
        mul_le_mul_of_nonneg_right ((div_le_one hs₀).mpr hss₀) (le_max_right _ _)
      _ = max (s₀ * x - K) 0 := one_mul _
  · rcases le_total (s₀ * x - K) 0 with hle | hge
    · rw [max_eq_right hle, ENNReal.ofReal_zero]; exact zero_le (α := ℝ≥0∞)
    · rw [max_eq_left hge]
      have hfin : rung1Aggregate s₀ K s₀ ≠ ⊤ := by simp [rung1Aggregate_def]
      have htr : (rung1Aggregate s₀ K s₀).toReal = K := by
        simp [rung1Aggregate_def, div_self hs₀.ne', ENNReal.toReal_ofReal hK]
      simpa [htr] using le_rateFun (sMax := ⊤) (Ψ := rung1Aggregate s₀ K) (x := x) hs₀.le
        ENNReal.ofReal_lt_top hfin

/-- Exponential form of the rung-1 rate function (`eq:bound-rung1`):
`exp(-(Ψ)^⋆(x)) = min 1 (exp(K - s₀ x))`. -/
theorem expNegRate_rateFun_rung1 {s₀ K : ℝ} (hs₀ : 0 < s₀) (hK : 0 ≤ K) (x : ℝ) :
    expNegRate (rateFun ⊤ (rung1Aggregate s₀ K) x) = min 1 (Real.exp (K - s₀ * x)) := by
  rw [rateFun_rung1 hs₀ hK x, expNegRate_ofReal (le_max_right _ _)]
  rcases le_total (s₀ * x - K) 0 with hle | hge
  · rw [max_eq_right hle, neg_zero, Real.exp_zero,
      min_eq_left (Real.one_le_exp (by linarith))]
  · rw [max_eq_left hge, show -(s₀ * x - K) = K - s₀ * x by ring,
      min_eq_right (Real.exp_le_one_iff.mpr (by linarith))]

/-- **Optimizing tilt for rung 1, active branch** (`cor:rung1`): when `K < s₀ * x`, `s = s₀`
strictly and uniquely maximizes `s ↦ s * x - (rung1Aggregate s₀ K s).toReal` on `[0, s₀]`. -/
theorem rung1_optimising_tilt_pos {s₀ K x : ℝ} (hs₀ : 0 < s₀) (hK : 0 ≤ K) (hgt : K < s₀ * x)
    {s : ℝ} (hs0 : 0 ≤ s) (hslt : s < s₀) :
    s * x - (rung1Aggregate s₀ K s).toReal < s₀ * x - (rung1Aggregate s₀ K s₀).toReal := by
  have h1 : (rung1Aggregate s₀ K s).toReal = s / s₀ * K := by
    simp [rung1Aggregate_def, hslt.le,
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hs0 hs₀.le) hK)]
  have h2 : (rung1Aggregate s₀ K s₀).toReal = K := by
    simp [rung1Aggregate_def, div_self hs₀.ne', ENNReal.toReal_ofReal hK]
  rw [h1, h2]
  have hdiff : (s₀ * x - K) - (s * x - s / s₀ * K) = (s₀ - s) / s₀ * (s₀ * x - K) := by
    field_simp [hs₀.ne']
  have hpos : 0 < (s₀ - s) / s₀ * (s₀ * x - K) :=
    mul_pos (div_pos (sub_pos.mpr hslt) hs₀) (sub_pos.mpr hgt)
  linarith

/-- **Optimizing tilt for rung 1, trivial branch** (`cor:rung1`): when `s₀ * x ≤ K`, `s = 0`
attains the zero supremum `rateFun ⊤ (rung1Aggregate s₀ K) x = 0`. -/
theorem rung1_optimising_tilt_zero {s₀ K x : ℝ} (hs₀ : 0 < s₀) (hK : 0 ≤ K) (hle : s₀ * x ≤ K) :
    rateFun ⊤ (rung1Aggregate s₀ K) x = 0 ∧
      0 * x - (rung1Aggregate s₀ K 0).toReal = 0 := by
  refine ⟨?_, by simp [rung1Aggregate_def, hs₀.le]⟩
  rw [rateFun_rung1 hs₀ hK x, max_eq_right (sub_nonpos.mpr hle), ENNReal.ofReal_zero]

/-- **Drift cancellation in rung 1** (`rem:rung1nodrift`): for every `s ∈ [0, s₀]`,
`s ∑_{k < t} c_k - ∑_{k < t} (s / s₀) κ_k = (s / s₀) ∑_{k < t} log (1 / ρ_k)`. -/
theorem rung1_drift_cancellation (ρ : ℕ → Ω → ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) (c : ℕ → Ω → ℝ)
    (t : ℕ) (s : ℝ) (ω : Ω) :
    s * ∑ k ∈ Finset.range t, c k ω -
        ∑ k ∈ Finset.range t, (s / s₀ * rung1Kappa ρ s₀ c k ω) =
      s / s₀ * ∑ k ∈ Finset.range t, Real.log (1 / ρ k ω) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rung1Kappa_def, one_div, Real.log_inv]
  field_simp [hs₀.ne']
  ring

private lemma isMajorant_cramer_zero {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (h : IsCramerHyp E s₀ ρ ℱ P₁) (hEmeas : ∀ n, Measurable (E n)) :
    IsMajorant E (fun n ω ↦ -Real.log (ρ n ω) / s₀) ⊤
      (fun _ s _ ↦ if s ≤ s₀ then (0 : ℝ≥0∞) else ⊤) ℱ P₁ := by
  let cTil : ℕ → Ω → ℝ := fun n ω ↦ -Real.log (ρ n ω) / s₀
  have hc_m : ∀ n, Measurable[ℱ n] (cTil n) := fun n ↦
    ((Real.measurable_log.comp (h.measurable_rho n)).neg).div_const s₀
  refine isMajorant_of_anchoredCondMGF_le (by simp)
    (fun _ _ _ _ ↦ measurable_const) (fun _ _ ↦ by simp [h.s₀_pos.le])
    (fun n s hs0 _ ↦ ?_)
  by_cases hss₀ : s ≤ s₀
  · have hmul := anchoredCondMGF_ae_eq_mul_condLExp (c := cTil) P₁ (hc_m n) (hEmeas n) s
    have hlyap := h.condLExp_rpow_neg_le hEmeas n hs0 hss₀
    filter_upwards [hmul, hlyap] with ω hEq hbd
    rw [hEq, ite_eq_left_iff.mpr fun hnot ↦ absurd hss₀ hnot]
    calc
      ENNReal.ofReal (Real.exp (s * (-Real.log (ρ n ω) / s₀))) *
          P₁⁻[fun ω' ↦ E n ω' ^ (-s) | ℱ n] ω
          ≤ ENNReal.ofReal (Real.exp (s * (-Real.log (ρ n ω) / s₀))) *
              ENNReal.ofReal (Real.exp (s / s₀ * Real.log (ρ n ω))) :=
            mul_le_mul_right hbd _
      _ = 1 := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            have h0 : s * (-Real.log (ρ n ω) / s₀) + s / s₀ * Real.log (ρ n ω) = 0 := by ring
            rw [h0, Real.exp_zero, ENNReal.ofReal_one]
      _ = EReal.exp ((0 : ℝ≥0∞) : EReal) := by simp
  · refine ae_of_all P₁ fun ω ↦ ?_
    simp [hss₀]

/-- **Drift-free negative-moment bound for rung 1** (`rem:rung1nodrift`): under `IsCramerHyp`
alone (with predictable `ρ_n > 0` and no drift certificate), if `∏_{k < t} ρ_k ≤ ρBar` `P₁`-a.s.
for deterministic `ρBar > 0`, then `∫⁻ ω, W_t^{-s₀} ∂P₁ ≤ ENNReal.ofReal ρBar`. -/
theorem rung1_neg_moment_bound_nodrift {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (h : IsCramerHyp E s₀ ρ ℱ P₁) (t : ℕ) {ρBar : ℝ} (hρBar : 0 < ρBar)
    (hprod : ∀ᵐ ω ∂P₁, ∏ k ∈ Finset.range t, ρ k ω ≤ ρBar) :
    ∫⁻ ω, wealth E t ω ^ (-s₀) ∂P₁ ≤ ENNReal.ofReal ρBar := by
  have hEmeas : ∀ n, Measurable (E n) := fun n ↦ (hE n).mono (ℱ.le (n + 1)) le_rfl
  let cTil : ℕ → Ω → ℝ := fun n ω ↦ -Real.log (ρ n ω) / s₀
  let psiTil : ℕ → ℝ → Ω → ℝ≥0∞ := fun _ s _ ↦ if s ≤ s₀ then 0 else ⊤
  have hc_m : ∀ n, Measurable[ℱ n] (cTil n) := fun n ↦
    ((Real.measurable_log.comp (h.measurable_rho n)).neg).div_const s₀
  have hpsi : IsMajorant E cTil ⊤ psiTil ℱ P₁ := isMajorant_cramer_zero h hEmeas
  have hlint := lintegral_tiltedProcess_le_one hE hE_lt hc_m hpsi h.s₀_pos.le
    ENNReal.ofReal_lt_top t
  have hpt : ∀ᵐ ω ∂P₁,
      ENNReal.ofReal ρBar⁻¹ * wealth E t ω ^ (-s₀) ≤ tiltedProcess E cTil psiTil s₀ t ω := by
    filter_upwards [hprod] with ω hω
    rw [tiltedProcess_def]
    have hψsum : (∑ k ∈ Finset.range t, psiTil k s₀ ω : ℝ≥0∞) = 0 := by simp [psiTil]
    rw [hψsum, EReal.coe_ennreal_zero, neg_zero, EReal.exp_zero, mul_one]
    have hexp_eq : Real.exp (s₀ * ∑ k ∈ Finset.range t, cTil k ω) =
        (∏ k ∈ Finset.range t, ρ k ω)⁻¹ := by
      have hsum : s₀ * ∑ k ∈ Finset.range t, cTil k ω =
          -∑ k ∈ Finset.range t, Real.log (ρ k ω) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [cTil]
        field_simp [h.s₀_pos.ne']
      rw [hsum, Real.exp_neg, Real.exp_sum]
      congr 1
      exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (h.rho_pos k ω)
    rw [hexp_eq, mul_comm (ENNReal.ofReal ρBar⁻¹)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have hprod_pos : 0 < ∏ k ∈ Finset.range t, ρ k ω :=
      Finset.prod_pos fun k _ ↦ h.rho_pos k ω
    exact (inv_le_inv₀ hρBar hprod_pos).mpr hω
  have hmul_le : ENNReal.ofReal ρBar⁻¹ * ∫⁻ ω, wealth E t ω ^ (-s₀) ∂P₁ ≤ 1 := by
    calc
      ENNReal.ofReal ρBar⁻¹ * ∫⁻ ω, wealth E t ω ^ (-s₀) ∂P₁
          = ∫⁻ ω, ENNReal.ofReal ρBar⁻¹ * wealth E t ω ^ (-s₀) ∂P₁ :=
            (lintegral_const_mul _
              (((measurable_wealth hE t).mono (ℱ.le t) le_rfl).pow_const (-s₀))).symm
      _ ≤ ∫⁻ ω, tiltedProcess E cTil psiTil s₀ t ω ∂P₁ := lintegral_mono_ae hpt
      _ ≤ 1 := hlint
  have hout := mul_le_mul_right hmul_le (ENNReal.ofReal ρBar)
  have hcancel : ENNReal.ofReal ρBar * ENNReal.ofReal ρBar⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hρBar.le, mul_inv_cancel₀ hρBar.ne', ENNReal.ofReal_one]
  rwa [← mul_assoc, hcancel, one_mul, mul_one] at hout

/-- **Drift-free rung 1 type-II error bound** (`rem:rung1nodrift`, `eq:bound-rung1c`): under
`IsCramerHyp` alone (with predictable `ρ_n > 0` and no drift certificate), if
`∏_{k < t} ρ_k ≤ ρBar` `P₁`-a.s. for deterministic `ρBar > 0`, then for every `α ∈ (0, 1)`,
`γ̄_t(α) ≤ γ_t(α) ≤ min 1 (α^{-s₀} * ρBar)`. -/
theorem rung1_typeII_bound_nodrift {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (h : IsCramerHyp E s₀ ρ ℱ P₁) (t : ℕ) {ρBar α : ℝ} (hρBar : 0 < ρBar)
    (hprod : ∀ᵐ ω ∂P₁, ∏ k ∈ Finset.range t, ρ k ω ≤ ρBar) (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ min 1 (α ^ (-s₀) * ρBar) := by
  refine ⟨sequentialTypeII_le_fixedHorizonTypeII P₁ E t hα0 hα1, le_min ?_ ?_⟩
  · rw [fixedHorizonTypeII_def, measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  · rw [fixedHorizonTypeII_def]
    set A : Set Ω := {ω | wealth E t ω ≤ ENNReal.ofReal (1 / α)}
    have hsub : A ⊆ {ω | ENNReal.ofReal (α ^ s₀) ≤ wealth E t ω ^ (-s₀)} := by
      intro ω hω
      rw [mem_ofPred_eq] at hω ⊢
      have h1 : ENNReal.ofReal (1 / α) ^ (-s₀) = ENNReal.ofReal (α ^ s₀) := by
        rw [ENNReal.ofReal_rpow_of_pos (one_div_pos.mpr hα0), one_div,
          Real.inv_rpow hα0.le, ← Real.rpow_neg hα0.le, neg_neg]
      rw [← h1]
      rcases eq_or_ne (wealth E t ω) 0 with h0 | hne0
      · rw [h0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr h.s₀_pos)]; exact le_top
      · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hω h.s₀_pos.le)
    have hmarkov : ENNReal.ofReal (α ^ s₀) * P₁ A ≤ ENNReal.ofReal ρBar := by
      calc
        ENNReal.ofReal (α ^ s₀) * P₁ A
            ≤ ENNReal.ofReal (α ^ s₀) *
                P₁ {ω | ENNReal.ofReal (α ^ s₀) ≤ wealth E t ω ^ (-s₀)} :=
              mul_le_mul_right (measure_mono hsub) _
        _ ≤ ∫⁻ ω, wealth E t ω ^ (-s₀) ∂P₁ :=
              mul_meas_ge_le_lintegral₀
                (((measurable_wealth hE t).mono (ℱ.le t) le_rfl).pow_const (-s₀)).aemeasurable _
        _ ≤ ENNReal.ofReal ρBar :=
              rung1_neg_moment_bound_nodrift hE hE_lt h t hρBar hprod
    have hne : ENNReal.ofReal (α ^ s₀) * P₁ A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ A)
    have htr := (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hα0 s₀).le,
      ENNReal.toReal_ofReal hρBar.le, ← measureReal_def] at htr
    have hpos : 0 < α ^ s₀ := Real.rpow_pos_of_pos hα0 s₀
    calc
      P₁.real A ≤ ρBar / α ^ s₀ := (le_div_iff₀' hpos).mpr htr
      _ = α ^ (-s₀) * ρBar := by rw [Real.rpow_neg hα0.le, div_eq_inv_mul]

/-- **Rung 1 type-II error bound under the combined condition** (`cor:rung1`, `rem:rung1nodrift`,
`eq:bound-rung1`): for any deterministic `C_t` and `K_t ≥ 0` satisfying
`s₀ * C_t - K_t ≤ ∑_{k < t} log (1 / ρ_k)` `P₁`-a.s.,
`γ̄_t(α) ≤ γ_t(α) ≤ min 1 (exp(K_t - s₀ Δ_t))`. -/
theorem rung1_typeII_bound_of_combined {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (h : IsCramerHyp E s₀ ρ ℱ P₁) (C : ℕ → ℝ) (t : ℕ) {K α : ℝ} (hK : 0 ≤ K)
    (hcomb : ∀ᵐ ω ∂P₁, s₀ * C t - K ≤ ∑ k ∈ Finset.range t, Real.log (1 / ρ k ω))
    (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ min 1 (Real.exp (K - s₀ * deviation C α t)) := by
  have hprod : ∀ᵐ ω ∂P₁, ∏ k ∈ Finset.range t, ρ k ω ≤ Real.exp (K - s₀ * C t) := by
    filter_upwards [hcomb] with ω hω
    have hEq : ∏ k ∈ Finset.range t, ρ k ω =
        Real.exp (-∑ k ∈ Finset.range t, Real.log (1 / ρ k ω)) := by
      rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [one_div, Real.log_inv, Real.exp_neg, inv_inv, Real.exp_log (h.rho_pos k ω)]
    rw [hEq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hbd := rung1_typeII_bound_nodrift hE hE_lt h t (Real.exp_pos _) hprod hα0 hα1
  refine ⟨hbd.1, hbd.2.trans ?_⟩
  rcases le_total (C t) (Real.log (1 / α)) with hle | hge
  · have hΔ : deviation C α t = 0 := by rw [deviation_def, max_eq_right (sub_nonpos.mpr hle)]
    rw [hΔ, mul_zero, sub_zero, min_eq_left (Real.one_le_exp hK)]
    exact min_le_left _ _
  · have hΔ : deviation C α t = C t - Real.log (1 / α) := by
      rw [deviation_def, max_eq_left (sub_nonneg.mpr hge)]
    rw [hΔ]
    have hEq : α ^ (-s₀) * Real.exp (K - s₀ * C t) =
        Real.exp (K - s₀ * (C t - Real.log (1 / α))) := by
      rw [Real.rpow_def_of_pos hα0, ← Real.exp_add, one_div, Real.log_inv]
      congr 1; ring
    rw [hEq]

/-- **Rung 1 type-II error bound** (`cor:rung1`, `eq:bound-rung1`): unconditionally from
`IsCramerHyp`, for any deterministic `C_t` and `K_t ≥ 0` with `C_t ≤ ∑_{k < t} c_k` and
`∑_{k < t} κ_k ≤ K_t` `P₁`-a.s., `γ̄_t(α) ≤ γ_t(α) ≤ min 1 (exp(K_t - s₀ Δ_t))`. -/
theorem rung1_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (h : IsCramerHyp E s₀ ρ ℱ P₁) (C : ℕ → ℝ) (t : ℕ) {K α : ℝ} (hK : 0 ≤ K)
    (hC : ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω)
    (hKsum : ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, rung1Kappa ρ s₀ c k ω ≤ K)
    (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ min 1 (Real.exp (K - s₀ * deviation C α t)) := by
  refine rung1_typeII_bound_of_combined hE hE_lt h C t hK ?_ hα0 hα1
  filter_upwards [hC, hKsum] with ω hCω hKω
  have hcancel := rung1_drift_cancellation ρ h.s₀_pos c t s₀ ω
  simp only [div_self h.s₀_pos.ne', one_mul] at hcancel
  have hmul : s₀ * C t ≤ s₀ * ∑ k ∈ Finset.range t, c k ω :=
    mul_le_mul_of_nonneg_left hCω h.s₀_pos.le
  linarith

/-- **Transparent product form of rung 1** (`cor:rung1`, `eq:bound-rung1b`): for deterministic
constants `ρ_k > 0`, `γ̄_t(α) ≤ γ_t(α) ≤ min 1 (α^{-s₀} ∏_{k < t} ρ_k)`. -/
theorem rung1_typeII_bound_const {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ρ : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (h : IsCramerHyp E s₀ (fun n _ ↦ ρ n) ℱ P₁) (t : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ min 1 (α ^ (-s₀) * ∏ k ∈ Finset.range t, ρ k) := by
  have hpos : 0 < ∏ k ∈ Finset.range t, ρ k :=
    Finset.prod_pos fun k _ ↦ by
      obtain ⟨ω₀⟩ : Nonempty Ω := by
        by_contra hne
        have : IsEmpty Ω := not_nonempty_iff.mp hne
        exact zero_ne_one ((by simp [Set.eq_empty_of_isEmpty Set.univ] : P₁ Set.univ = 0).symm.trans
          measure_univ)
      exact h.rho_pos k ω₀
  exact rung1_typeII_bound_nodrift hE hE_lt h t hpos (ae_of_all P₁ fun _ ↦ le_rfl) hα0 hα1

end Rung1

/-! ### Critical horizon (`rem:rung1-horizon`), likelihood ratio (`rem:lrfree`), and uniformity
(`rem:uniformity`) -/

section Rung1Remarks

/-- Critical horizon `t₀ = s₀ ℓ / (s₀ c - κ)` (`rem:rung1-horizon`, `eq:crit`). -/
noncomputable def rung1CriticalHorizon (s₀ c κ ℓ : ℝ) : ℝ :=
  s₀ * ℓ / (s₀ * c - κ)

/-- Definitional unfolding of `rung1CriticalHorizon`. -/
theorem rung1CriticalHorizon_def (s₀ c κ ℓ : ℝ) :
    rung1CriticalHorizon s₀ c κ ℓ = s₀ * ℓ / (s₀ * c - κ) := by
  rfl

/-- **Critical horizon inequality** (`rem:rung1-horizon`, `eq:crit`): when `c > 0`,
`0 ≤ κ < s₀ c`, and `ℓ ≥ 0`, we have `t₀ = s₀ ℓ / (s₀ c - κ) ≥ ℓ / c`. -/
theorem rung1CriticalHorizon_ge {s₀ c κ ℓ : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ)
    (hnet : κ < s₀ * c) (hℓ : 0 ≤ ℓ) :
    ℓ / c ≤ rung1CriticalHorizon s₀ c κ ℓ := by
  rw [rung1CriticalHorizon_def]
  have hden : 0 < s₀ * c - κ := sub_pos.mpr hnet
  rw [div_le_div_iff₀ hc hden]
  nlinarith

/-- Homogeneous rung-1 bound rewriting and triviality before the critical horizon
(`rem:rung1-horizon`): for `κ = log ρ + s₀ c`, `ℓ = log (1 / α)`,
`min 1 (α^{-s₀} ρ^t) = min 1 (exp(-((s₀ c - κ) t - s₀ ℓ)))`, which equals `1` whenever
`t ≤ rung1CriticalHorizon s₀ c κ ℓ` and is strictly less than `1` when
`rung1CriticalHorizon s₀ c κ ℓ < t`. -/
theorem rung1_homogeneous_bound {s₀ ρ c α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (t : ℕ) :
    min 1 (α ^ (-s₀) * ρ ^ t) =
      min 1 (Real.exp (-((s₀ * c - (Real.log ρ + s₀ * c)) * (t : ℝ) -
        s₀ * Real.log (1 / α)))) := by
  congr 1
  have hρpow : ρ ^ t = Real.exp ((t : ℝ) * Real.log ρ) := by
    rw [Real.exp_nat_mul, Real.exp_log hρ]
  rw [Real.rpow_def_of_pos hα, hρpow, ← Real.exp_add, one_div, Real.log_inv]
  congr 1; ring

/-- Before the critical horizon (`t ≤ t₀`), the homogeneous rung-1 bound equals `1`. -/
theorem rung1_homogeneous_bound_eq_one_of_le_crit {s₀ c κ ℓ : ℝ} (hnet : κ < s₀ * c) {t : ℕ}
    (ht : (t : ℝ) ≤ rung1CriticalHorizon s₀ c κ ℓ) :
    min 1 (Real.exp (-((s₀ * c - κ) * (t : ℝ) - s₀ * ℓ))) = 1 := by
  rw [rung1CriticalHorizon_def] at ht
  have hden : 0 < s₀ * c - κ := sub_pos.mpr hnet
  have hmul : (s₀ * c - κ) * (t : ℝ) ≤ s₀ * ℓ := by
    have := (le_div_iff₀ hden).mp ht
    linarith
  exact min_eq_left (Real.one_le_exp (by linarith))

/-- Strictly past the critical horizon (`t₀ < t`), the homogeneous rung-1 bound is `< 1`. -/
theorem rung1_homogeneous_bound_lt_one_of_crit_lt {s₀ c κ ℓ : ℝ} (hnet : κ < s₀ * c) {t : ℕ}
    (ht : rung1CriticalHorizon s₀ c κ ℓ < (t : ℝ)) :
    min 1 (Real.exp (-((s₀ * c - κ) * (t : ℝ) - s₀ * ℓ))) < 1 := by
  rw [rung1CriticalHorizon_def] at ht
  have hden : 0 < s₀ * c - κ := sub_pos.mpr hnet
  have hmul : s₀ * ℓ < (s₀ * c - κ) * (t : ℝ) := by
    have := (div_lt_iff₀ hden).mp ht
    linarith
  exact lt_of_le_of_lt (min_le_right _ _) (Real.exp_lt_one_iff.mpr (by linarith))

/-- **Likelihood ratios satisfy Cramér's condition for free** (`rem:lrfree`): if `P₁ ≪ P₀`
on a probability space, the Radon–Nikodym derivative `R = P₁.rnDeriv P₀` satisfies
`∫⁻ x, R x ^ (-1) ∂P₁ = P₀ {x | 0 < R x} ≤ 1`. -/
theorem lintegral_rnDeriv_rpow_neg_one {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ P₁ : Measure 𝒳}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hac : P₁ ≪ P₀) :
    ∫⁻ x, (P₁.rnDeriv P₀ x) ^ (-1 : ℝ) ∂P₁ = P₀ {x | 0 < P₁.rnDeriv P₀ x} ∧
      P₀ {x | 0 < P₁.rnDeriv P₀ x} ≤ 1 := by
  refine ⟨?_, prob_le_one⟩
  have hwd : P₀.withDensity (P₁.rnDeriv P₀) = P₁ := P₁.withDensity_rnDeriv_eq P₀ hac
  have hlint := lintegral_withDensity_eq_lintegral_mul P₀ (P₁.measurable_rnDeriv P₀)
    ((P₁.measurable_rnDeriv P₀).pow_const (-1 : ℝ))
  rw [hwd] at hlint
  rw [hlint]
  have hae : (fun x ↦ P₁.rnDeriv P₀ x * (P₁.rnDeriv P₀ x) ^ (-1 : ℝ)) =ᵐ[P₀]
      ({x | 0 < P₁.rnDeriv P₀ x}).indicator (1 : 𝒳 → ℝ≥0∞) := by
    filter_upwards [P₁.rnDeriv_lt_top P₀] with x hlt
    by_cases h0 : P₁.rnDeriv P₀ x = 0
    · simp [h0]
    · have hpos : 0 < P₁.rnDeriv P₀ x := pos_iff_ne_zero.mpr h0
      rw [Set.indicator_of_mem hpos, Pi.one_apply, ENNReal.rpow_neg_one]
      exact ENNReal.mul_inv_cancel h0 hlt.ne
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae hae, lintegral_indicator_one
    (measurableSet_lt measurable_const (P₁.measurable_rnDeriv P₀))]

/-- In the i.i.d. setting (`ex:iidsetting`, `rem:lrfree`), when `μ₁ ≪ μ₀`, the likelihood-ratio
betting sequence `E_n(ω) = (μ₁.rnDeriv μ₀)(ω_n)` satisfies `IsCramerHyp` with `s₀ = 1` and
constant `ρ = μ₀.real {x | 0 < μ₁.rnDeriv μ₀ x} ∈ (0, 1]`. -/
theorem isCramerHyp_iid_rnDeriv {𝒳 : Type*} [MeasurableSpace 𝒳] {μ₀ μ₁ : Measure 𝒳}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (hac : μ₁ ≪ μ₀) :
    0 < μ₀.real {x | 0 < μ₁.rnDeriv μ₀ x} ∧
      μ₀.real {x | 0 < μ₁.rnDeriv μ₀ x} ≤ 1 ∧
      IsCramerHyp (fun n (ω : ℕ → 𝒳) ↦ μ₁.rnDeriv μ₀ (ω n)) 1
        (fun _ _ ↦ μ₀.real {x | 0 < μ₁.rnDeriv μ₀ x}) (iidFiltration 𝒳) (iidMeasure μ₁) := by
  set R : 𝒳 → ℝ≥0∞ := μ₁.rnDeriv μ₀
  set S : Set 𝒳 := {x | 0 < R x}
  have hS_ne0 : μ₀ S ≠ 0 := by
    intro h0
    have hR0 : R =ᵐ[μ₀] fun _ ↦ 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {x | ¬ R x = 0} = S := by ext x; simp [S, pos_iff_ne_zero]
      rwa [hsub]
    have h1 : μ₁ Set.univ = 0 := by
      rw [← μ₁.withDensity_rnDeriv_eq μ₀ hac, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ, lintegral_congr_ae hR0, lintegral_zero]
    exact one_ne_zero (measure_univ.symm.trans h1)
  have hpos : 0 < μ₀.real S := ENNReal.toReal_pos hS_ne0 (measure_ne_top μ₀ S)
  have hle1 : μ₀.real S ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  refine ⟨hpos, hle1, isCramerHyp_iff.mpr ⟨zero_lt_one, fun _ ↦ measurable_const,
    fun _ _ ↦ hpos, fun n ↦ ?_⟩⟩
  have hFmeas : Measurable (fun x : 𝒳 ↦ R x ^ (-1 : ℝ)) :=
    (μ₁.measurable_rnDeriv μ₀).pow_const (-1 : ℝ)
  have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance)
      (iidFiltration 𝒳 n) (iidMeasure μ₁) := by
    have hpi : iIndep (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω k) inferInstance)
        (iidMeasure μ₁) := by
      rw [iidMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁) (X := fun _ x ↦ x) fun _ ↦ measurable_id
    have hdisj : Disjoint ({n} : Set ℕ) {k : ℕ | k < n} := by
      simp [Set.disjoint_singleton_left]
    have h := indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) hpi hdisj
    simpa [iidFiltration_apply, iSup_singleton] using h
  have hmap : (iidMeasure μ₁).map (fun ω : ℕ → 𝒳 ↦ ω n) = μ₁ := by
    rw [iidMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) n
  have hint_eq : ∫⁻ ω, R (ω n) ^ (-1 : ℝ) ∂iidMeasure μ₁ = μ₀ S := by
    have h := (lintegral_map (μ := iidMeasure μ₁) hFmeas (measurable_pi_apply n)).symm
    rw [hmap] at h
    exact h.trans (lintegral_rnDeriv_rpow_neg_one hac).1
  have hcond : (iidMeasure μ₁)⁻[fun ω ↦ R (ω n) ^ (-1 : ℝ) | iidFiltration 𝒳 n] =ᵐ[iidMeasure μ₁]
      fun _ ↦ μ₀ S := by
    rw [← hint_eq]
    refine (ae_eq_condLExp (hm := (iidFiltration 𝒳).le n) (iidMeasure μ₁)
      (fun ω ↦ R (ω n) ^ (-1 : ℝ)) measurable_const fun A hA ↦ ?_).symm
    rw [setLIntegral_const]
    have hmeas_A : MeasurableSet A := (iidFiltration 𝒳).le n A hA
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      ((measurable_pi_apply n).comap_le) ((iidFiltration 𝒳).le n) hind
      (hFmeas.comp (Measurable.of_comap_le le_rfl))
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA)
    have hlhs : ∫⁻ ω, R (ω n) ^ (-1 : ℝ) * A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ =
        ∫⁻ ω in A, R (ω n) ^ (-1 : ℝ) ∂iidMeasure μ₁ := by
      rw [← lintegral_indicator hmeas_A]
      congr 1 with ω; by_cases hω : ω ∈ A <;> simp [hω]
    have hrhs : ∫⁻ ω, A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ = iidMeasure μ₁ A := by
      rw [lintegral_indicator_one hmeas_A]
    change ∫⁻ ω, R (ω n) ^ (-1 : ℝ) * A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ =
      (∫⁻ ω, R (ω n) ^ (-1 : ℝ) ∂iidMeasure μ₁) *
        ∫⁻ ω, A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ at hmul
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  filter_upwards [hcond] with ω hω
  rw [hω, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ₀ S)]

/-- Elementary harmonic lower bound `log (t + 1) ≤ ∑_{k < t} 1 / (k + 1)` (`rem:uniformity`). -/
theorem log_add_one_le_harmonic (t : ℕ) :
    Real.log ((t : ℝ) + 1) ≤ ∑ k ∈ Finset.range t, (1 : ℝ) / ((k : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hstep : Real.log ((t : ℝ) + 1 + 1) - Real.log ((t : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
      have hdiv : ((t : ℝ) + 1 + 1) / ((t : ℝ) + 1) = 1 + 1 / ((t : ℝ) + 1) := by
        field_simp [ht1.ne']
      rw [← Real.log_div (by positivity) ht1.ne', hdiv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((t : ℝ) + 1))]
    linarith

/-- Product of harmonic factors `ρ_k = exp (-1 / (k + 1))` is bounded by `1 / t` for `t ≥ 1`
(`rem:uniformity`). -/
theorem prod_exp_neg_harmonic_le {t : ℕ} (ht : 1 ≤ t) :
    ∏ k ∈ Finset.range t, Real.exp (-1 / ((k : ℝ) + 1)) ≤ 1 / (t : ℝ) := by
  rw [← Real.exp_sum]
  have hsum : ∑ k ∈ Finset.range t, (-1 : ℝ) / ((k : ℝ) + 1) =
      -∑ k ∈ Finset.range t, (1 : ℝ) / ((k : ℝ) + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlog : Real.log (t : ℝ) ≤ ∑ k ∈ Finset.range t, (1 : ℝ) / ((k : ℝ) + 1) :=
    (Real.log_le_log ht_pos (by linarith)).trans (log_add_one_le_harmonic t)
  calc
    Real.exp (-∑ k ∈ Finset.range t, (1 : ℝ) / ((k : ℝ) + 1))
        ≤ Real.exp (-Real.log (t : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
    _ = 1 / (t : ℝ) := by rw [Real.exp_neg, Real.exp_log ht_pos, one_div]

/-- **Uniformity in `n` cannot be dropped** (`rem:uniformity`): with `ρ_k = exp (-1 / (k + 1))`
(so every single factor satisfies `ρ_k < 1`), rung 1 yields only the polynomial bound
`γ̄_t(α) ≤ γ_t(α) ≤ min 1 (α^{-s₀} / t)` for `t ≥ 1`. -/
theorem rung1_typeII_bound_harmonic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : ℕ → Ω → ℝ≥0∞} {s₀ : ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (h : IsCramerHyp E s₀ (fun k _ ↦ Real.exp (-1 / ((k : ℝ) + 1))) ℱ P₁)
    {t : ℕ} (ht : 1 ≤ t) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ min 1 (α ^ (-s₀) / (t : ℝ)) := by
  have hbd := rung1_typeII_bound_const hE hE_lt h t hα0 hα1
  refine ⟨hbd.1, hbd.2.trans (min_le_min_left 1 ?_)⟩
  calc
    α ^ (-s₀) * ∏ k ∈ Finset.range t, Real.exp (-1 / ((k : ℝ) + 1))
        ≤ α ^ (-s₀) * (1 / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (prod_exp_neg_harmonic_le ht)
            (Real.rpow_pos_of_pos hα0 (-s₀)).le
    _ = α ^ (-s₀) / (t : ℝ) := by ring

end Rung1Remarks

/-! ### Equivalent forms of Cramér's condition (`prp:cramer-equiv`) -/

section CramerEquiv

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma lintegral_rpow_neg_lt_top_of_poly_tail {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) {K' a s : ℝ} (hK' : 0 < K') (hs0 : 0 < s) (hsa : s < a)
    (htail : ∀ ε : ℝ, 0 < ε → P₁.real {ω | E ω ≤ ENNReal.ofReal ε} ≤ K' * ε ^ a) :
    ∫⁻ ω, E ω ^ (-s) ∂P₁ < ⊤ := by
  have ha0 : 0 < a := hs0.trans hsa
  -- First show `P₁ {E = 0} = 0` so `E ^ (-s) < ⊤` `P₁`-a.s.
  have hE0_zero : P₁ {ω | E ω = 0} = 0 := by
    have hreal0 : P₁.real {ω | E ω = 0} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      set ε : ℝ := (δ / K') ^ (1 / a)
      have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos hδ hK') _
      have hsub : {ω | E ω = 0} ⊆ {ω | E ω ≤ ENNReal.ofReal ε} := fun ω hω ↦ by
        rw [mem_ofPred_eq] at hω ⊢; rw [hω]; exact zero_le (α := ℝ≥0∞)
      calc
        P₁.real {ω | E ω = 0} ≤ P₁.real {ω | E ω ≤ ENNReal.ofReal ε} := measureReal_mono hsub
        _ ≤ K' * ε ^ a := htail ε hε
        _ = δ := by
              dsimp [ε]
              rw [← Real.rpow_mul (div_pos hδ hK').le, one_div_mul_cancel ha0.ne',
                Real.rpow_one, mul_div_cancel₀ _ hK'.ne']
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P₁ _)] at hreal0
  have hE_pos : ∀ᵐ ω ∂P₁, 0 < E ω := by
    rw [ae_iff]
    convert hE0_zero using 2
    ext ω; simp [pos_iff_ne_zero]
  let f : Ω → ℝ := fun ω ↦ (E ω ^ (-s)).toReal
  have hf_meas : Measurable f := ENNReal.measurable_toReal.comp (hE.pow_const (-s))
  have hf_ae : (fun ω ↦ E ω ^ (-s)) =ᵐ[P₁] fun ω ↦ ENNReal.ofReal (f ω) := by
    filter_upwards [hE_pos] with ω hω
    have hlt : E ω ^ (-s) ≠ ⊤ := by
      by_cases htop : E ω = ⊤
      · simp [htop, ENNReal.top_rpow_of_neg (neg_lt_zero.mpr hs0)]
      · exact ENNReal.rpow_ne_top_of_ne_zero hω.ne' htop
    exact (ENNReal.ofReal_toReal hlt).symm
  rw [lintegral_congr_ae hf_ae,
    lintegral_eq_lintegral_meas_lt P₁ (ae_of_all P₁ fun _ ↦ ENNReal.toReal_nonneg)
      hf_meas.aemeasurable]
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · calc
      ∫⁻ t in Ioc (0 : ℝ) 1, P₁ {ω | t < f ω} ∂volume
          ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume :=
            setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
      _ = 1 := by simp [Real.volume_Ioc]
      _ < ⊤ := ENNReal.one_lt_top
  · have hbound : ∀ t ∈ Ioi (1 : ℝ),
        P₁ {ω | t < f ω} ≤ ENNReal.ofReal (K' * t ^ (-(a / s))) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hsub : {ω | t < f ω} ⊆ {ω | E ω ≤ ENNReal.ofReal (t ^ (-1 / s))} ∪ {ω | E ω = 0} := by
        intro ω hω
        by_cases h0 : E ω = 0
        · exact Or.inr h0
        left
        rw [mem_ofPred_eq]
        by_contra hgt
        push Not at hgt
        have hpow : E ω ^ (-s) ≤ ENNReal.ofReal t := by
          have h1 : ENNReal.ofReal (t ^ (-1 / s)) ^ (-s) = ENNReal.ofReal t := by
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht0 _),
              ← Real.rpow_mul ht0.le,
              show -1 / s * -s = 1 by field_simp [hs0.ne'], Real.rpow_one]
          rw [← h1]
          by_cases htop : E ω = ⊤
          · rw [htop, ENNReal.top_rpow_of_neg (neg_lt_zero.mpr hs0)]; exact zero_le (α := ℝ≥0∞)
          · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hgt.le hs0.le)
        have htr : f ω ≤ t := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
          rwa [ENNReal.toReal_ofReal ht0.le] at this
        exact not_lt_of_ge htr hω
      have hmeas_le : P₁ {ω | t < f ω} ≤ P₁ {ω | E ω ≤ ENNReal.ofReal (t ^ (-1 / s))} := by
        calc
          P₁ {ω | t < f ω}
              ≤ P₁ ({ω | E ω ≤ ENNReal.ofReal (t ^ (-1 / s))} ∪ {ω | E ω = 0}) :=
                measure_mono hsub
          _ ≤ P₁ {ω | E ω ≤ ENNReal.ofReal (t ^ (-1 / s))} + P₁ {ω | E ω = 0} :=
                measure_union_le _ _
          _ = P₁ {ω | E ω ≤ ENNReal.ofReal (t ^ (-1 / s))} := by rw [hE0_zero, add_zero]
      have hε : 0 < t ^ (-1 / s) := Real.rpow_pos_of_pos ht0 _
      have ht_bd := htail (t ^ (-1 / s)) hε
      have hpow_eq : (t ^ (-1 / s)) ^ a = t ^ (-(a / s)) := by
        rw [← Real.rpow_mul ht0.le]; congr 1; ring
      rw [hpow_eq] at ht_bd
      calc
        P₁ {ω | t < f ω} ≤ P₁ {ω | E ω ≤ ENNReal.ofReal (t ^ (-1 / s))} := hmeas_le
        _ = ENNReal.ofReal (P₁.real {ω | E ω ≤ ENNReal.ofReal (t ^ (-1 / s))}) := by
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P₁ _)]
        _ ≤ ENNReal.ofReal (K' * t ^ (-(a / s))) := ENNReal.ofReal_le_ofReal ht_bd
    have hlt1 : -(a / s) < -1 := by
      have : 1 < a / s := (one_lt_div hs0).mpr hsa
      linarith
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(a / s))) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt hlt1 zero_lt_one
    calc
      ∫⁻ t in Ioi (1 : ℝ), P₁ {ω | t < f ω} ∂volume
          ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (K' * t ^ (-(a / s))) ∂volume :=
            setLIntegral_mono' measurableSet_Ioi hbound
      _ = ENNReal.ofReal (∫ t in Ioi (1 : ℝ), K' * t ^ (-(a / s)) ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal (hint.const_mul K')
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
                mul_nonneg hK'.le (Real.rpow_nonneg (zero_lt_one.trans ht).le _))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

private lemma poly_tail_of_lintegral_rpow_neg_lt_top {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hlt : ∫⁻ ω, E ω ^ (-s₀) ∂P₁ < ⊤) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ ε : ℝ, 0 < ε →
      P₁.real {ω | E ω ≤ ENNReal.ofReal ε} ≤ K' * ε ^ s₀ := by
  refine ⟨(∫⁻ ω, E ω ^ (-s₀) ∂P₁).toReal + 1, by positivity, fun ε hε ↦ ?_⟩
  set A : Set Ω := {ω | E ω ≤ ENNReal.ofReal ε}
  have hsub : A ⊆ {ω | ENNReal.ofReal (ε ^ (-s₀)) ≤ E ω ^ (-s₀)} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω ⊢
    have h1 : ENNReal.ofReal ε ^ (-s₀) = ENNReal.ofReal (ε ^ (-s₀)) :=
      ENNReal.ofReal_rpow_of_pos hε
    rw [← h1]
    rcases eq_or_ne (E ω) 0 with h0 | hne0
    · rw [h0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs₀)]; exact le_top
    · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hω hs₀.le)
  have hmarkov : ENNReal.ofReal (ε ^ (-s₀)) * P₁ A ≤ ∫⁻ ω, E ω ^ (-s₀) ∂P₁ :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ (hE.pow_const (-s₀)).aemeasurable _)
  have hne : ENNReal.ofReal (ε ^ (-s₀)) * P₁ A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ A)
  have htr := (ENNReal.toReal_le_toReal hne hlt.ne).mpr hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hε (-s₀)).le,
    ← measureReal_def] at htr
  have hpos : 0 < ε ^ (-s₀) := Real.rpow_pos_of_pos hε (-s₀)
  calc
    P₁.real A ≤ (∫⁻ ω, E ω ^ (-s₀) ∂P₁).toReal / ε ^ (-s₀) := (le_div_iff₀' hpos).mpr htr
    _ = (∫⁻ ω, E ω ^ (-s₀) ∂P₁).toReal * ε ^ s₀ := by
          rw [Real.rpow_neg hε.le, div_inv_eq_mul]
    _ ≤ ((∫⁻ ω, E ω ^ (-s₀) ∂P₁).toReal + 1) * ε ^ s₀ :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hε s₀).le

/-- **Equivalent forms of Cramér's condition** (`prp:cramer-equiv`): for a measurable
`E : Ω → ℝ≥0∞` on a probability space `(Ω, mΩ, P₁)`, the following three conditions are equivalent:
(i) polynomial near-zero tail `P₁(E ≤ ε) ≤ K' ε^a` for all `ε > 0`;
(ii) exponential lower log-tail `P₁(log E ≤ u - x) ≤ K e^{-a x}` for all `x ≥ 0`;
(iii) finite negative moment `∫⁻ E^{-s₀} ∂P₁ < ⊤` for some `s₀ > 0`. -/
theorem cramer_condition_equiv {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) :
    ((∃ K' a : ℝ, 0 < K' ∧ 0 < a ∧
        ∀ ε : ℝ, 0 < ε → P₁.real {ω | E ω ≤ ENNReal.ofReal ε} ≤ K' * ε ^ a) ↔
      (∃ K a u : ℝ, 0 < K ∧ 0 < a ∧
        ∀ x : ℝ, 0 ≤ x →
          P₁.real {ω | ENNReal.log (E ω) ≤ ((u - x : ℝ) : EReal)} ≤ K * Real.exp (-a * x))) ∧
    ((∃ K' a : ℝ, 0 < K' ∧ 0 < a ∧
        ∀ ε : ℝ, 0 < ε → P₁.real {ω | E ω ≤ ENNReal.ofReal ε} ≤ K' * ε ^ a) ↔
      (∃ s₀ : ℝ, 0 < s₀ ∧ ∫⁻ ω, E ω ^ (-s₀) ∂P₁ < ⊤)) := by
  have hset_eq : ∀ r : ℝ,
      {ω | ENNReal.log (E ω) ≤ (r : EReal)} = {ω | E ω ≤ ENNReal.ofReal (Real.exp r)} := by
    intro r; ext ω
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      have := EReal.expOrderIso.monotone h
      simpa [EReal.expOrderIso_apply, ENNReal.exp_log, EReal.exp_coe] using this
    · intro h
      have := ENNReal.logOrderIso.monotone h
      simpa [ENNReal.logOrderIso_apply, ENNReal.log_ofReal_of_pos (Real.exp_pos r),
        Real.log_exp] using this
  constructor
  · constructor
    · rintro ⟨K', a, hK', ha, htail⟩
      refine ⟨K', a, 0, hK', ha, fun x _ ↦ ?_⟩
      rw [hset_eq (0 - x), zero_sub]
      calc
        P₁.real {ω | E ω ≤ ENNReal.ofReal (Real.exp (-x))}
            ≤ K' * (Real.exp (-x)) ^ a := htail (Real.exp (-x)) (Real.exp_pos _)
        _ = K' * Real.exp (-a * x) := by rw [← Real.exp_mul]; congr 2; ring
    · rintro ⟨K, a, u, hK, ha, hlog⟩
      refine ⟨max K 1 * Real.exp (-a * u), a, by positivity, ha, fun ε hε ↦ ?_⟩
      rcases le_total ε (Real.exp u) with hle | hgt
      · set x : ℝ := u - Real.log ε
        have hx : 0 ≤ x := by
          have := Real.log_le_log hε hle
          rw [Real.log_exp] at this
          linarith
        have hux : Real.exp (u - x) = ε := by
          dsimp [x]; rw [sub_sub_cancel, Real.exp_log hε]
        have hEq : {ω | E ω ≤ ENNReal.ofReal ε} =
            {ω | ENNReal.log (E ω) ≤ ((u - x : ℝ) : EReal)} := by
          rw [hset_eq (u - x), hux]
        rw [hEq]
        calc
          P₁.real {ω | ENNReal.log (E ω) ≤ ((u - x : ℝ) : EReal)}
              ≤ K * Real.exp (-a * x) := hlog x hx
          _ = K * Real.exp (-a * u) * ε ^ a := by
                rw [Real.rpow_def_of_pos hε, mul_assoc, ← Real.exp_add]
                congr 2; dsimp [x]; ring
          _ ≤ max K 1 * Real.exp (-a * u) * ε ^ a := by
                gcongr; exact le_max_left _ _
      · have hprob1 : P₁.real {ω | E ω ≤ ENNReal.ofReal ε} ≤ 1 := by
          rw [measureReal_def, ← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        calc
          P₁.real {ω | E ω ≤ ENNReal.ofReal ε} ≤ 1 := hprob1
          _ = 1 * Real.exp (-a * u) * (Real.exp u) ^ a := by
                rw [one_mul, ← Real.exp_mul, ← Real.exp_add, show -a * u + u * a = 0 by ring,
                  Real.exp_zero]
          _ ≤ max K 1 * Real.exp (-a * u) * ε ^ a := by
                gcongr
                exact le_max_right _ _
  · constructor
    · rintro ⟨K', a, hK', ha, htail⟩
      exact ⟨a / 2, half_pos ha,
        lintegral_rpow_neg_lt_top_of_poly_tail hE hK' (half_pos ha) (half_lt_self ha) htail⟩
    · rintro ⟨s₀, hs₀, hlt⟩
      obtain ⟨K', hK', htail⟩ := poly_tail_of_lintegral_rpow_neg_lt_top hE hs₀ hlt
      exact ⟨K', s₀, hK', hs₀, htail⟩

/-- **Optimal Cramér exponent equality** (`prp:cramer-equiv`): the supremum of admissible
polynomial near-zero tail exponents equals `s_max = sup {s ≥ 0 | ∫⁻ E^{-s} ∂P₁ < ∞}`. -/
theorem cramer_optimal_exponent_eq {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) :
    (⨆ (a : ℝ) (_ : 0 < a ∧ ∃ K' : ℝ, 0 < K' ∧
        ∀ ε : ℝ, 0 < ε → P₁.real {ω | E ω ≤ ENNReal.ofReal ε} ≤ K' * ε ^ a),
        ENNReal.ofReal a) =
      ⨆ (s : ℝ) (_ : 0 ≤ s ∧ ∫⁻ ω, E ω ^ (-s) ∂P₁ < ⊤), ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ⟨ha, K', hK', htail⟩ ↦ ?_
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    by_cases hδ_top : δ = ⊤
    · simp [hδ_top]
    set d : ℝ := min (a / 2) (δ.toReal / 2)
    have hd_pos : 0 < d := lt_min (half_pos ha) (half_pos (ENNReal.toReal_pos hδ.ne' hδ_top))
    have hs0 : 0 < a - d := by
      have : d ≤ a / 2 := min_le_left _ _
      linarith
    have hsa : a - d < a := by linarith
    have hlt := lintegral_rpow_neg_lt_top_of_poly_tail hE hK' hs0 hsa htail
    have hle_sup : ENNReal.ofReal (a - d) ≤
        ⨆ (s : ℝ) (_ : 0 ≤ s ∧ ∫⁻ ω, E ω ^ (-s) ∂P₁ < ⊤), ENNReal.ofReal s :=
      le_iSup₂_of_le (a - d) ⟨hs0.le, hlt⟩ le_rfl
    have hd_le : ENNReal.ofReal d ≤ δ := by
      calc
        ENNReal.ofReal d ≤ ENNReal.ofReal (δ.toReal / 2) :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ ≤ ENNReal.ofReal δ.toReal :=
          ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = δ := ENNReal.ofReal_toReal hδ_top
    calc
      ENNReal.ofReal a = ENNReal.ofReal ((a - d) + d) := by ring_nf
      _ = ENNReal.ofReal (a - d) + ENNReal.ofReal d := ENNReal.ofReal_add hs0.le hd_pos.le
      _ ≤ (⨆ (s : ℝ) (_ : 0 ≤ s ∧ ∫⁻ ω, E ω ^ (-s) ∂P₁ < ⊤), ENNReal.ofReal s) + δ :=
        add_le_add hle_sup hd_le
  · refine iSup₂_le fun s ⟨hs0, hlt⟩ ↦ ?_
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp
    obtain ⟨K', hK', htail⟩ := poly_tail_of_lintegral_rpow_neg_lt_top hE hs_pos hlt
    exact le_iSup₂_of_le s ⟨hs_pos, K', hK', htail⟩ le_rfl

end CramerEquiv

end Papers.arxiv_2609_27766
