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

public import Papers.arxiv_2609_27766.DualityHelpers
public import Papers.arxiv_2609_27766.RungFive

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2609_27766.RungSix
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Rung 5 Bounds, Predictable Aggregation, Two-Sided Clipping, Betting E-Variables, and Sharpness

This module completes the formalization of Section 4.5 and Appendix A.8 (`cor:rung5`(a)–(b),
`rem:rung5-order`, `rem:predictable`, `ex:twosided`, `ex:betting`, `prp:bdd-sharp`) of Patrick
Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses*
(`arXiv:2609.27766v1`):

1. **Azuma–Hoeffding form and exact binary-entropy form** (`cor:rung5`(a)–(b), `eq:bound-rung5a`,
   `eq:sstar-rung5b`, `eq:bound-rung5b`, `rem:rung5-order`): closed-form rate functions, optimizing
   tilts, fixed-horizon and sequential type-II error bounds, Pinsker recovery of
   `exp(-2 Δ_t^2 / (t r^2))`, and lossless max-combination of the two exponents.
2. **Predictable aggregation for Rung 5(b)** (`rem:predictable`): the combined identity
   `s ∑ c_k - ∑ ψ_k^{exact}(s) = s ∑ lLo_k - ∑ log(1 - (d_k / r)(1 - e^{-sr}))`, separate
   monotonicity in `lLo_k` and `d_k`, and the resulting Rung 5(b) bound under predictable
   schedules.
3. **Two-sided clipping and betting e-variables** (`ex:twosided`, `ex:betting`): universal
   reachability of Rung 5 via `twoSidedClip ν E`, monotonicity and `ν ↓ 0` convergence of log-bets
   and e-power, midpoint drift position `y^{[ν]} → 1/2` and vanishing Azuma–Hoeffding rate
   `2 (c^{[ν]})^2 / r(ν)^2 → 0`, plus Waudby-Smith–Ramdas / Shafer `bettingEVar`.
4. **Sharpness of the binary-entropy rate** (`prp:bdd-sharp`): explicit two-point i.i.d. betting
   construction on `ℕ → Bool` achieving `lim_{t → ∞} -(1 / t) log γ_t(α) = kl(-lLo / r ‖ y)`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Azuma–Hoeffding and exact binary-entropy bounds (`cor:rung5`(a)–(b), `rem:rung5-order`) -/

section AzumaAndBinaryEntropy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Rung 5(a) quadratic aggregate function** (`cor:rung5`(a)): `Ψ^{(t)}(s) = R_t^2 s^2 / 8`. -/
noncomputable def rung5QuadAggFn (Rsq : ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Rsq * s ^ 2 / 8)

/-- **Rung 5(a) optimizing tilt** (`cor:rung5`(a)): `s^*_t = 4 x / R_t^2`. -/
noncomputable def rung5QuadOptTilt (Rsq x : ℝ) : ℝ :=
  4 * x / Rsq

/-- **Rate function of Rung 5(a)** (`cor:rung5`(a)): for `0 < R_t^2` and `0 ≤ x`,
`rateFun ⊤ (rung5QuadAggFn Rsq) x = 2 x^2 / R_t^2`, attained at `s^* = 4 x / R_t^2`. -/
theorem rateFun_rung5Quad {Rsq x : ℝ} (hR : 0 < Rsq) (hx : 0 ≤ x) :
    rateFun ⊤ (rung5QuadAggFn Rsq) x = ENNReal.ofReal (2 * x ^ 2 / Rsq) ∧
      0 ≤ rung5QuadOptTilt Rsq x ∧
      ((rung5QuadOptTilt Rsq x * x - (rung5QuadAggFn Rsq (rung5QuadOptTilt Rsq x)).toReal : ℝ) :
        EReal) = (rateFun ⊤ (rung5QuadAggFn Rsq) x : EReal) := by
  have hs_nn : 0 ≤ rung5QuadOptTilt Rsq x := div_nonneg (mul_nonneg (by norm_num) hx) hR.le
  have hval_at : (rung5QuadAggFn Rsq (rung5QuadOptTilt Rsq x)).toReal = 2 * x ^ 2 / Rsq := by
    rw [rung5QuadAggFn, ENNReal.toReal_ofReal (by positivity)]
    dsimp [rung5QuadOptTilt]; field_simp [hR.ne']; ring
  have hdiff_at : rung5QuadOptTilt Rsq x * x -
      (rung5QuadAggFn Rsq (rung5QuadOptTilt Rsq x)).toReal = 2 * x ^ 2 / Rsq := by
    rw [hval_at]; dsimp [rung5QuadOptTilt]; field_simp [hR.ne']; ring
  have hrate : rateFun ⊤ (rung5QuadAggFn Rsq) x = ENNReal.ofReal (2 * x ^ 2 / Rsq) := by
    refine le_antisymm (rateFun_le fun s hs0 _ _ ↦ ?_) ?_
    · rw [rung5QuadAggFn, ENNReal.toReal_ofReal (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : 0 ≤ Rsq * (s - 4 * x / Rsq) ^ 2 / 8 := by positivity
      have hid : 2 * x ^ 2 / Rsq - (s * x - Rsq * s ^ 2 / 8) =
          Rsq * (s - 4 * x / Rsq) ^ 2 / 8 := by field_simp [hR.ne']; ring
      linarith
    · rw [← hdiff_at]
      exact le_rateFun hs_nn ENNReal.ofReal_lt_top (by simp [rung5QuadAggFn])
  refine ⟨hrate, hs_nn, ?_⟩
  rw [hrate, hdiff_at, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]

/-- **Rung 5(a) Azuma–Hoeffding type-II error bound** (`cor:rung5`(a), `eq:bound-rung5a`):
under `IsBoundedLogHyp` and `IsDriftCertificate`, for any deterministic `Rsq > 0` with
`∑_{k < t} (boundedRange lLo lHi k ω)^2 ≤ Rsq` `P₁`-a.s. and deterministic `Ct ≤ ∑_{k < t} c_k`
`P₁`-a.s., `γ̄_t(α) ≤ γ_t(α) ≤ exp(-2 Δ_t^2 / R_t^2)`. -/
theorem rung5a_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁)
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁)
    {t : ℕ} {Ct Rsq : ℝ} (hR : 0 < Rsq)
    (hCt : ∀ᵐ ω ∂P₁, Ct ≤ ∑ k ∈ Finset.range t, c k ω)
    (hRsq : ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, boundedRange lLo lHi k ω ^ 2 ≤ Rsq)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        expNegRate (ENNReal.ofReal (2 * (max (Ct - Real.log (1 / α)) 0) ^ 2 / Rsq)) := by
  have hmaj := isMajorant_rung5Quad hbdd hE hc
  have hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤ := fun n ↦
    (hbdd.ae_logIncrementReal_mem_Icc n).mono fun _ h ↦ h.1.2
  have hcomb : ∀ s, 0 ≤ s → ENNReal.ofReal s < (⊤ : ℝ≥0∞) →
      ∀ᵐ ω ∂P₁,
        ENNReal.ofReal (Real.exp (s * Ct)) *
            EReal.exp ((∑ k ∈ Finset.range t,
              rung5QuadMajorant (boundedRange lLo lHi) k s ω : ℝ≥0∞) : EReal) ≤
          ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
            EReal.exp (rung5QuadAggFn Rsq s : EReal) := by
    intro s hs0 _
    filter_upwards [hCt, hRsq] with ω hCtω hRsqω
    have hsum_eq : (∑ k ∈ Finset.range t, rung5QuadMajorant (boundedRange lLo lHi) k s ω) =
        ENNReal.ofReal (∑ k ∈ Finset.range t, boundedRange lLo lHi k ω ^ 2 * s ^ 2 / 8) := by
      simp_rw [rung5QuadMajorant_def]
      exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
    rw [hsum_eq, rung5QuadAggFn, EReal.coe_ennreal_ofReal,
      max_eq_left (Finset.sum_nonneg fun _ _ ↦ by positivity), EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity), EReal.exp_coe, EReal.exp_coe,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h1 : s * Ct ≤ s * ∑ k ∈ Finset.range t, c k ω :=
      mul_le_mul_of_nonneg_left hCtω hs0
    have h2 : (∑ k ∈ Finset.range t, boundedRange lLo lHi k ω ^ 2 * s ^ 2 / 8) ≤
        Rsq * s ^ 2 / 8 := by
      have hfac : (∑ k ∈ Finset.range t, boundedRange lLo lHi k ω ^ 2 * s ^ 2 / 8) =
          (∑ k ∈ Finset.range t, boundedRange lLo lHi k ω ^ 2) * (s ^ 2 / 8) := by
        simp_rw [mul_div_assoc, ← Finset.sum_mul]
      rw [hfac, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hRsqω (by positivity)
    linarith
  have hres := single_horizon_combined_typeII_bound hE hE_lt hc.measurable_pred hmaj
    (by simp [rung5QuadAggFn]) hcomb hα0 hα1
  rw [(rateFun_rung5Quad hR (le_max_right _ _)).1] at hres
  exact hres

/-- **Rung 5(b) exact binary-entropy aggregate function** (`cor:rung5`(b)):
`Ψ^{(t)}(s) = t (s r yBar + log(yBar e^{-s r} + 1 - yBar))`. -/
noncomputable def rung5ExactAggFn (t : ℕ) (r yBar s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((t : ℝ) * (s * r * yBar +
    Real.log (yBar * Real.exp (-s * r) + (1 - yBar))))

/-- **Rung 5(b) optimizing tilt** (`cor:rung5`(b), `eq:sstar-rung5b`):
`s^*_t = (1 / r) log(yBar (1 - x) / (x (1 - yBar)))`. -/
noncomputable def rung5ExactOptTilt (r yBar x : ℝ) : ℝ :=
  (1 / r) * Real.log (yBar * (1 - x) / (x * (1 - yBar)))

private lemma rung5Exact_term_nonneg {d r s : ℝ} (hs0 : 0 ≤ s) (hr : 0 < r)
    (hd0 : 0 ≤ d) (hdr : d ≤ r) :
    0 ≤ s * d + Real.log ((d / r) * Real.exp (-s * r) + (1 - d / r)) := by
  set y : ℝ := d / r
  have hy0 : 0 ≤ y := div_nonneg hd0 hr.le
  have hy1 : y ≤ 1 := (div_le_one hr).mpr hdr
  have hsd : s * d = s * r * y := by dsimp [y]; field_simp [hr.ne']
  have hexp_le : Real.exp (-s * r * y) ≤ y * Real.exp (-s * r) + (1 - y) := by
    rcases hs0.eq_or_lt with rfl | hs_pos
    · simp
    · have hsr_neg : -s * r < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hs_pos) hr
      have hch := Real.exp_mul_le_add_mul (a := -s * r) (b := 0) (x := -s * r * y)
        hsr_neg ⟨by nlinarith, by nlinarith⟩ 1
      have hch_eq : (0 * Real.exp (1 * (-s * r)) - -s * r * Real.exp (1 * 0)) / (0 - -s * r) +
          (Real.exp (1 * 0) - Real.exp (1 * (-s * r))) / (0 - -s * r) * (-s * r * y) =
          y * Real.exp (-s * r) + (1 - y) := by
        rw [one_mul, mul_zero, Real.exp_zero]
        field_simp [hsr_neg.ne]; ring
      rwa [one_mul, hch_eq] at hch
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  linarith

/-- **Rate function of Rung 5(b)** (`cor:rung5`(b), `eq:sstar-rung5b`, `eq:bound-rung5b`):
for `t > 0`, `r > 0`, `yBar ∈ (0, 1)`, and `0 ≤ x`:
- if `x < t * r * yBar`,
  `rateFun ⊤ (rung5ExactAggFn t r yBar) x = t * binaryKLDiv (yBar - x / (t * r)) yBar`,
  attained at `s^* = rung5ExactOptTilt r yBar (yBar - x / (t * r)) ≥ 0` (strictly positive when
  `0 < x`);
- if `x = t * r * yBar`, `rateFun ⊤ (rung5ExactAggFn t r yBar) x = t * binaryKLDiv 0 yBar`;
- if `x > t * r * yBar`, `rateFun ⊤ (rung5ExactAggFn t r yBar) x = ⊤`. -/
theorem rateFun_rung5Exact {t : ℕ} (ht : 0 < t) {r yBar x : ℝ} (hr : 0 < r)
    (hy0 : 0 < yBar) (hy1 : yBar < 1) (hx0 : 0 ≤ x) :
    (x < (t : ℝ) * r * yBar →
      rateFun ⊤ (rung5ExactAggFn t r yBar) x =
        ENNReal.ofReal ((t : ℝ) * binaryKLDiv (yBar - x / ((t : ℝ) * r)) yBar) ∧
      0 ≤ rung5ExactOptTilt r yBar (yBar - x / ((t : ℝ) * r)) ∧
      (0 < x → 0 < rung5ExactOptTilt r yBar (yBar - x / ((t : ℝ) * r))) ∧
      ((rung5ExactOptTilt r yBar (yBar - x / ((t : ℝ) * r)) * x -
        (rung5ExactAggFn t r yBar (rung5ExactOptTilt r yBar (yBar - x / ((t : ℝ) * r)))).toReal :
        ℝ) : EReal) = (rateFun ⊤ (rung5ExactAggFn t r yBar) x : EReal)) ∧
    (x = (t : ℝ) * r * yBar →
      rateFun ⊤ (rung5ExactAggFn t r yBar) x =
        ENNReal.ofReal ((t : ℝ) * binaryKLDiv 0 yBar)) ∧
    ((t : ℝ) * r * yBar < x →
      rateFun ⊤ (rung5ExactAggFn t r yBar) x = ⊤) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hy1_pos : 0 < 1 - yBar := sub_pos.mpr hy1
  have hq_pos : ∀ s : ℝ, 0 < yBar * Real.exp (-s * r) + (1 - yBar) := fun s ↦ by
    linarith [mul_pos hy0 (Real.exp_pos (-s * r))]
  have hΨ_nn : ∀ s : ℝ, 0 ≤ s →
      0 ≤ (t : ℝ) * (s * r * yBar + Real.log (yBar * Real.exp (-s * r) + (1 - yBar))) := by
    intro s hs0
    refine mul_nonneg ht_pos.le ?_
    have h0 := rung5Exact_term_nonneg hs0 hr (mul_nonneg hy0.le hr.le)
      (by nlinarith : yBar * r ≤ r)
    have hyd : yBar * r / r = yBar := mul_div_cancel_right₀ yBar hr.ne'
    have hsr : s * (yBar * r) = s * r * yBar := by ring
    rwa [hyd, hsr] at h0
  refine ⟨fun hx_lt ↦ ?_, fun hx_eq ↦ ?_, fun hx_gt ↦ ?_⟩
  · set p : ℝ := yBar - x / ((t : ℝ) * r)
    have hp0 : 0 < p := by
      dsimp [p]; rw [sub_pos, div_lt_iff₀ (mul_pos ht_pos hr)]; linarith
    have hp_le_y : p ≤ yBar := by
      dsimp [p]; linarith [div_nonneg hx0 (mul_pos ht_pos hr).le]
    have hp1 : p < 1 := hp_le_y.trans_lt hy1
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
    have hx_eq_p : x = (t : ℝ) * r * (yBar - p) := by
      dsimp [p]; field_simp [ht_pos.ne', hr.ne']; ring
    set sStar : ℝ := rung5ExactOptTilt r yBar p
    have hratio_ge1 : 1 ≤ yBar * (1 - p) / (p * (1 - yBar)) := by
      rw [one_le_div (mul_pos hp0 hy1_pos)]; nlinarith
    have hsStar_nn : 0 ≤ sStar := mul_nonneg (one_div_pos.mpr hr).le (Real.log_nonneg hratio_ge1)
    have hsStar_pos : 0 < x → 0 < sStar := fun hx_pos ↦ by
      have hp_lt_y : p < yBar := by dsimp [p]; linarith [div_pos hx_pos (mul_pos ht_pos hr)]
      have hgt1 : 1 < yBar * (1 - p) / (p * (1 - yBar)) := by
        rw [one_lt_div (mul_pos hp0 hy1_pos)]; nlinarith
      exact mul_pos (one_div_pos.mpr hr) (Real.log_pos hgt1)
    have hexp_sStar : Real.exp (-sStar * r) = p * (1 - yBar) / (yBar * (1 - p)) := by
      have harg : -sStar * r = Real.log (p * (1 - yBar) / (yBar * (1 - p))) := by
        dsimp [sStar]; rw [rung5ExactOptTilt]
        have hinv : (yBar * (1 - p) / (p * (1 - yBar)))⁻¹ =
            p * (1 - yBar) / (yBar * (1 - p)) := by
          field_simp [hy0.ne', hp1_pos.ne', hp0.ne', hy1_pos.ne']
        rw [← hinv, Real.log_inv]
        field_simp [hr.ne']
      rw [harg, Real.exp_log (by positivity)]
    have hq_sStar : yBar * Real.exp (-sStar * r) + (1 - yBar) = (1 - yBar) / (1 - p) := by
      rw [hexp_sStar]; field_simp [hy0.ne', hp1_pos.ne']; ring
    have hdiff_sStar : sStar * x - (rung5ExactAggFn t r yBar sStar).toReal =
        (t : ℝ) * binaryKLDiv p yBar := by
      rw [rung5ExactAggFn, ENNReal.toReal_ofReal (hΨ_nn sStar hsStar_nn), hq_sStar, hx_eq_p,
        binaryKLDiv_def]
      have hsStar_r : sStar * r = Real.log (yBar / p) - Real.log ((1 - yBar) / (1 - p)) := by
        dsimp [sStar]; rw [rung5ExactOptTilt]
        have hsplit : yBar * (1 - p) / (p * (1 - yBar)) =
            (yBar / p) / ((1 - yBar) / (1 - p)) := by
          field_simp [hp0.ne', hy1_pos.ne', hp1_pos.ne']
        rw [hsplit, Real.log_div (div_pos hy0 hp0).ne' (div_pos hy1_pos hp1_pos).ne']
        field_simp [hr.ne']
      have hlog1 : Real.log (yBar / p) = -Real.log (p / yBar) := by
        rw [← Real.log_inv, inv_div]
      have hlog2 : Real.log ((1 - yBar) / (1 - p)) = -Real.log ((1 - p) / (1 - yBar)) := by
        rw [← Real.log_inv, inv_div]
      calc
        sStar * ((t : ℝ) * r * (yBar - p)) -
            (t : ℝ) * (sStar * r * yBar + Real.log ((1 - yBar) / (1 - p)))
          = (t : ℝ) * (-p * (sStar * r) - Real.log ((1 - yBar) / (1 - p))) := by ring
        _ = (t : ℝ) * (p * Real.log (p / yBar) + (1 - p) * Real.log ((1 - p) / (1 - yBar))) := by
            rw [hsStar_r, hlog1, hlog2]; ring
    have hkl_nn : 0 ≤ (t : ℝ) * binaryKLDiv p yBar :=
      mul_nonneg ht_pos.le (binaryKLDiv_nonneg ⟨hp0.le, hp1.le⟩ ⟨hy0, hy1⟩)
    have hrate : rateFun ⊤ (rung5ExactAggFn t r yBar) x =
        ENNReal.ofReal ((t : ℝ) * binaryKLDiv p yBar) := by
      refine le_antisymm (rateFun_le fun s hs0 _ _ ↦ ?_) ?_
      · rw [rung5ExactAggFn, ENNReal.toReal_ofReal (hΨ_nn s hs0)]
        refine ENNReal.ofReal_le_ofReal ?_
        set D := yBar * Real.exp (-s * r) + (1 - yBar)
        have hD_pos : 0 < D := hq_pos s
        set q := yBar * Real.exp (-s * r) / D
        have hq0 : 0 < q := div_pos (mul_pos hy0 (Real.exp_pos _)) hD_pos
        have h1q_eq : 1 - q = (1 - yBar) / D := by
          dsimp [q, D]; field_simp [hD_pos.ne']; ring
        have hq1 : q < 1 := sub_pos.mp (h1q_eq ▸ div_pos hy1_pos hD_pos)
        have hkl_q_nn : 0 ≤ (t : ℝ) * binaryKLDiv p q :=
          mul_nonneg ht_pos.le (binaryKLDiv_nonneg ⟨hp0.le, hp1.le⟩ ⟨hq0, hq1⟩)
        have hid : (t : ℝ) * binaryKLDiv p yBar -
            (s * x - (t : ℝ) * (s * r * yBar + Real.log D)) =
            (t : ℝ) * binaryKLDiv p q := by
          rw [binaryKLDiv_def, binaryKLDiv_def, hx_eq_p, h1q_eq]
          have hlog_q : Real.log (p / q) = Real.log (p / yBar) + s * r + Real.log D := by
            have h1 : p / q = (p / yBar) * Real.exp (s * r) * D := by
              dsimp [q]
              rw [show -s * r = -(s * r) by ring, Real.exp_neg]
              field_simp [hy0.ne', hD_pos.ne', (Real.exp_pos (s * r)).ne']
            rw [h1, Real.log_mul (mul_pos (div_pos hp0 hy0) (Real.exp_pos _)).ne' hD_pos.ne',
              Real.log_mul (div_pos hp0 hy0).ne' (Real.exp_pos _).ne', Real.log_exp]
          have hlog_1q : Real.log ((1 - p) / ((1 - yBar) / D)) =
              Real.log ((1 - p) / (1 - yBar)) + Real.log D := by
            have h1 : (1 - p) / ((1 - yBar) / D) = ((1 - p) / (1 - yBar)) * D := by
              field_simp [hy1_pos.ne', hD_pos.ne']
            rw [h1, Real.log_mul (div_pos hp1_pos hy1_pos).ne' hD_pos.ne']
          rw [hlog_q, hlog_1q]; ring
        linarith
      · rw [← hdiff_sStar]
        exact le_rateFun hsStar_nn ENNReal.ofReal_lt_top ENNReal.ofReal_ne_top
    refine ⟨hrate, hsStar_nn, hsStar_pos, ?_⟩
    rw [hrate, hdiff_sStar, EReal.coe_ennreal_ofReal, max_eq_left hkl_nn]
  · subst hx_eq
    have hkl0 : (t : ℝ) * binaryKLDiv 0 yBar = (t : ℝ) * (-Real.log (1 - yBar)) := by
      rw [binaryKLDiv_zero_left]
    rw [hkl0]
    refine le_antisymm (rateFun_le fun s hs0 _ _ ↦ ?_) ?_
    · rw [rung5ExactAggFn, ENNReal.toReal_ofReal (hΨ_nn s hs0)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hD_ge : 1 - yBar ≤ yBar * Real.exp (-s * r) + (1 - yBar) := by
        linarith [mul_nonneg hy0.le (Real.exp_pos (-s * r)).le]
      have hlog_ge := Real.log_le_log hy1_pos hD_ge
      have hcalc : s * ((t : ℝ) * r * yBar) -
          (t : ℝ) * (s * r * yBar + Real.log (yBar * Real.exp (-s * r) + (1 - yBar))) =
          (t : ℝ) * (-Real.log (yBar * Real.exp (-s * r) + (1 - yBar))) := by ring
      rw [hcalc]
      exact mul_le_mul_of_nonneg_left (neg_le_neg hlog_ge) ht_pos.le
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlim_D : Tendsto (fun n : ℕ ↦ yBar * Real.exp (-(n : ℝ) * r) + (1 - yBar))
          atTop (𝓝 (1 - yBar)) := by
        have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * r)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const hr)
        simpa using (tendsto_const_nhds.mul hexp0).add tendsto_const_nhds
      have hlim_val : Tendsto (fun n : ℕ ↦
          (n : ℝ) * ((t : ℝ) * r * yBar) -
            (rung5ExactAggFn t r yBar (n : ℝ)).toReal)
          atTop (𝓝 ((t : ℝ) * (-Real.log (1 - yBar)))) := by
        have hlog_lim :=
          ((Real.continuousAt_log hy1_pos.ne').tendsto.comp hlim_D).neg.const_mul (t : ℝ)
        refine hlog_lim.congr fun n ↦ ?_
        rw [rung5ExactAggFn, ENNReal.toReal_ofReal (hΨ_nn (n : ℝ) (Nat.cast_nonneg n))]
        dsimp [Function.comp_def]; ring
      obtain ⟨n, hn⟩ := (hlim_val.eventually (Ioo_mem_nhds
        (sub_lt_self _ (NNReal.coe_pos.mpr hε))
        (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)))).exists
      have hle_n := le_rateFun (Ψ := rung5ExactAggFn t r yBar)
        (Nat.cast_nonneg n) ENNReal.ofReal_lt_top ENNReal.ofReal_ne_top
        (x := (t : ℝ) * r * yBar)
      calc
        ENNReal.ofReal ((t : ℝ) * (-Real.log (1 - yBar)))
          ≤ ENNReal.ofReal (((n : ℝ) * ((t : ℝ) * r * yBar) -
              (rung5ExactAggFn t r yBar (n : ℝ)).toReal) + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith [hn.1])
        _ ≤ ENNReal.ofReal ((n : ℝ) * ((t : ℝ) * r * yBar) -
              (rung5ExactAggFn t r yBar (n : ℝ)).toReal) + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add_le
        _ ≤ rateFun ⊤ (rung5ExactAggFn t r yBar) ((t : ℝ) * r * yBar) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]; gcongr
  · refine ENNReal.eq_top_of_forall_nnreal_le fun b ↦ ?_
    set δ : ℝ := x - (t : ℝ) * r * yBar
    have hδ : 0 < δ := sub_pos.mpr hx_gt
    set s : ℝ := (b : ℝ) / δ
    have hs0 : 0 ≤ s := div_nonneg b.coe_nonneg hδ.le
    have hD_le1 : yBar * Real.exp (-s * r) + (1 - yBar) ≤ 1 := by
      have hexp1 : Real.exp (-s * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have hlog_np : Real.log (yBar * Real.exp (-s * r) + (1 - yBar)) ≤ 0 :=
      Real.log_nonpos (hq_pos s).le hD_le1
    have hΨ_le : (rung5ExactAggFn t r yBar s).toReal ≤ (t : ℝ) * (s * r * yBar) := by
      rw [rung5ExactAggFn, ENNReal.toReal_ofReal (hΨ_nn s hs0)]
      exact mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    have hb_le : (b : ℝ) ≤ s * x - (rung5ExactAggFn t r yBar s).toReal := by
      have hsδ : s * δ = (b : ℝ) := div_mul_cancel₀ _ hδ.ne'
      dsimp [δ] at hsδ
      linarith [show s * x - (t : ℝ) * (s * r * yBar) = s * (x - (t : ℝ) * r * yBar) by ring]
    calc
      (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (s * x - (rung5ExactAggFn t r yBar s).toReal) :=
          ENNReal.ofReal_le_ofReal hb_le
      _ ≤ rateFun ⊤ (rung5ExactAggFn t r yBar) x :=
          le_rateFun hs0 ENNReal.ofReal_lt_top ENNReal.ofReal_ne_top

/-- **Rung 5(b) exact binary-entropy type-II bound and Pinsker comparison** (`cor:rung5`(b),
`eq:bound-rung5b`): for deterministic `lLo`, `d` (`0 ≤ d k`), `r ≥ max_{k < t} (lHi k - lLo k)`
(`0 < r`), `yBar = (1 / (t * r)) * ∑_{k < t} d k ∈ (0, 1)`, and
`Δ_t = max (∑_{k < t} c k - log(1/α)) 0`:
- when `Δ_t ≤ t * r * yBar`, `γ̄_t(α) ≤ γ_t(α) ≤ exp(-t * kl(yBar - Δ_t / (t * r) ‖ yBar))`
  and `exp(-t * kl(yBar - Δ_t / (t * r) ‖ yBar)) ≤ exp(-2 Δ_t^2 / (t * r^2))` (Pinsker);
- when `Δ_t > t * r * yBar`, `γ̄_t(α) = γ_t(α) = 0`. -/
theorem rung5b_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c lLo d : ℕ → ℝ} {lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E (fun k _ ↦ lLo k) lHi ℱ P₁)
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E (fun k _ ↦ c k) ℱ P₁)
    {t : ℕ} (ht : 0 < t) {r : ℝ} (hr : 0 < r)
    (hr_ge : ∀ k ∈ Finset.range t, ∀ ω, boundedRange (fun j _ ↦ lLo j) lHi k ω ≤ r)
    (hd_eq : ∀ k ∈ Finset.range t, d k = c k - lLo k)
    (hd_nn : ∀ k ∈ Finset.range t, 0 ≤ d k)
    (hy0 : 0 < (1 / ((t : ℝ) * r)) * ∑ k ∈ Finset.range t, d k)
    (hy1 : (1 / ((t : ℝ) * r)) * ∑ k ∈ Finset.range t, d k < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let yBar : ℝ := (1 / ((t : ℝ) * r)) * ∑ k ∈ Finset.range t, d k
    let Δt : ℝ := deviation (fun k ↦ ∑ j ∈ Finset.range k, c j) α t
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      (Δt ≤ (t : ℝ) * r * yBar →
        fixedHorizonTypeII P₁ E t α ≤
          expNegRate (ENNReal.ofReal ((t : ℝ) * binaryKLDiv (yBar - Δt / ((t : ℝ) * r)) yBar)) ∧
        expNegRate (ENNReal.ofReal ((t : ℝ) * binaryKLDiv (yBar - Δt / ((t : ℝ) * r)) yBar)) ≤
          expNegRate (ENNReal.ofReal (2 * Δt ^ 2 / ((t : ℝ) * r ^ 2)))) ∧
      ((t : ℝ) * r * yBar < Δt → fixedHorizonTypeII P₁ E t α = 0) := by
  intro yBar Δt
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let rFn : ℕ → Ω → ℝ := fun k ω ↦ if k < t then r else boundedRange (fun j _ ↦ lLo j) lHi k ω
  have hrFn_m : ∀ k, Measurable[ℱ k] (rFn k) := fun k ↦ by
    dsimp [rFn]; split_ifs
    · exact measurable_const
    · have hEq : (fun ω ↦ boundedRange (fun j _ ↦ lLo j) lHi k ω) = fun ω ↦ lHi k ω - lLo k :=
        funext fun ω ↦ boundedRange_def _ _ k ω
      rw [hEq]
      exact ((isBoundedLogHyp_iff.mp hbdd).2.1 k).sub measurable_const
  have hrFn_ge : ∀ k ω, boundedRange (fun j _ ↦ lLo j) lHi k ω ≤ rFn k ω := fun k ω ↦ by
    dsimp [rFn]; split_ifs with hk
    · exact hr_ge k (Finset.mem_range.mpr hk) ω
    · exact le_rfl
  have hmaj := isMajorant_rung5Exact_of_le hbdd hE hc hrFn_m hrFn_ge
  have hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤ := fun n ↦
    (hbdd.ae_logIncrementReal_mem_Icc n).mono fun _ h ↦ h.1.2
  have hsum_d : ∑ k ∈ Finset.range t, d k = (t : ℝ) * r * yBar := by
    dsimp [yBar]; field_simp [ht_pos.ne', hr.ne']
  have hdk_le_r : ∀ k ∈ Finset.range t, d k ≤ r := by
    intro k hk
    obtain ⟨ω₀, hω₀⟩ := (hbdd.ae_le_upper hE hc k).exists
    have hrk := hr_ge k hk ω₀
    have hdk_eq := hd_eq k hk
    rw [boundedRange_def] at hrk
    linarith [hω₀.1]
  have hcomb : ∀ s, 0 ≤ s → ENNReal.ofReal s < (⊤ : ℝ≥0∞) →
      ∀ᵐ ω ∂P₁,
        ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k)) *
            EReal.exp ((∑ k ∈ Finset.range t,
              rung5ExactMajorant (downwardGap (fun j _ ↦ c j) (fun j _ ↦ lLo j)) rFn k s ω :
                ℝ≥0∞) : EReal) ≤
          ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k)) *
            EReal.exp (rung5ExactAggFn t r yBar s : EReal) := by
    intro s hs0 _
    refine ae_of_all _ fun ω ↦ ?_
    refine mul_le_mul_of_nonneg_left
      (EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)) zero_le
    have hq_k_pos : ∀ k ∈ Finset.range t,
        0 < (d k / r) * Real.exp (-s * r) + (1 - d k / r) := fun k hk ↦ by
      have hyk0 : 0 ≤ d k / r := div_nonneg (hd_nn k hk) hr.le
      have hyk1 : d k / r ≤ 1 := (div_le_one hr).mpr (hdk_le_r k hk)
      rcases hyk0.eq_or_lt with h0 | hpos
      · rw [← h0]; norm_num
      · linarith [mul_pos hpos (Real.exp_pos (-s * r)), sub_nonneg.mpr hyk1]
    have hterm_nn : ∀ k ∈ Finset.range t,
        0 ≤ s * d k + Real.log ((d k / r) * Real.exp (-s * r) + (1 - d k / r)) :=
      fun k hk ↦ rung5Exact_term_nonneg hs0 hr (hd_nn k hk) (hdk_le_r k hk)
    have hterm_le : ∀ k ∈ Finset.range t,
        rung5ExactMajorant (downwardGap (fun j _ ↦ c j) (fun j _ ↦ lLo j)) rFn k s ω ≤
          ENNReal.ofReal (s * d k +
            Real.log ((d k / r) * Real.exp (-s * r) + (1 - d k / r))) := by
      intro k hk
      have hlt_t : k < t := Finset.mem_range.mp hk
      have hrFn_eq : rFn k ω = r := by dsimp [rFn]; simp [hlt_t]
      rw [rung5ExactMajorant_def, downwardGap_def, hrFn_eq, ← hd_eq k hk]
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg hterm_nn, rung5ExactAggFn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d]
    have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun _ _ ↦ by positivity : ∀ _ ∈ Finset.range t, (0 : ℝ) ≤ 1 / (t : ℝ))
      (by simp [Finset.sum_const, Finset.card_range, ht_pos.ne']) hq_k_pos
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have havg : (1 / (t : ℝ)) *
        ∑ k ∈ Finset.range t, ((d k / r) * Real.exp (-s * r) + (1 - d k / r)) =
        yBar * Real.exp (-s * r) + (1 - yBar) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hsum_d]
      field_simp [ht_pos.ne', hr.ne']
    rw [havg, one_div, inv_mul_le_iff₀ ht_pos] at hj; linarith
  have hres := single_horizon_combined_typeII_bound hE hE_lt hc.measurable_pred hmaj
    (by simp [rung5ExactAggFn]) hcomb hα0 hα1
  have hΔ_def : Δt = max (∑ k ∈ Finset.range t, c k - Real.log (1 / α)) 0 :=
    deviation_def _ _ _
  have hΔ_nn : 0 ≤ Δt := deviation_nonneg _ _ _
  refine ⟨hres.1, fun hΔ_le ↦ ?_, fun hΔ_gt ↦ ?_⟩
  · have hrate_eq : rateFun ⊤ (rung5ExactAggFn t r yBar) Δt =
        ENNReal.ofReal ((t : ℝ) * binaryKLDiv (yBar - Δt / ((t : ℝ) * r)) yBar) := by
      rcases hΔ_le.eq_or_lt with hEq | hLt
      · rw [(rateFun_rung5Exact ht hr hy0 hy1 hΔ_nn).2.1 hEq, hEq]
        have hzero : yBar - (t : ℝ) * r * yBar / ((t : ℝ) * r) = 0 := by
          field_simp [ht_pos.ne', hr.ne']; ring
        rw [hzero]
      · exact ((rateFun_rung5Exact ht hr hy0 hy1 hΔ_nn).1 hLt).1
    refine ⟨by rw [← hrate_eq, hΔ_def]; exact hres.2,
      expNegRate_antitone (ENNReal.ofReal_le_ofReal ?_)⟩
    have hp_mem : yBar - Δt / ((t : ℝ) * r) ∈ Icc (0 : ℝ) 1 :=
      ⟨by rw [sub_nonneg, div_le_iff₀ (mul_pos ht_pos hr)]; linarith,
       by linarith [div_nonneg hΔ_nn (mul_pos ht_pos hr).le]⟩
    have hpinsker := two_mul_sq_sub_le_binaryKLDiv hp_mem ⟨hy0, hy1⟩
    calc
      2 * Δt ^ 2 / ((t : ℝ) * r ^ 2)
        = (t : ℝ) * (2 * (yBar - Δt / ((t : ℝ) * r) - yBar) ^ 2) := by
            field_simp [ht_pos.ne', hr.ne']; ring
      _ ≤ (t : ℝ) * binaryKLDiv (yBar - Δt / ((t : ℝ) * r)) yBar :=
          mul_le_mul_of_nonneg_left hpinsker ht_pos.le
  · have htop : rateFun ⊤ (rung5ExactAggFn t r yBar) Δt = ⊤ :=
      (rateFun_rung5Exact ht hr hy0 hy1 hΔ_nn).2.2 hΔ_gt
    rw [← hΔ_def, htop, expNegRate_top] at hres
    exact le_antisymm hres.2 (by rw [fixedHorizonTypeII_def]; exact measureReal_nonneg)

/-- **Lossless combination of Rung 5(a) and Rung 5(b)** (`rem:rung5-order`): taking the maximum of
any two valid type-II exponents `E₁, E₂ : ℝ≥0∞` preserves the bound `γ̄_t(α) ≤ γ_t(α) ≤
expNegRate (max E₁ E₂)`. -/
theorem rung5_combined_typeII_bound {P₁ : Measure Ω}
    {E : ℕ → Ω → ℝ≥0∞} {t : ℕ} {α : ℝ} {E₁ E₂ : ℝ≥0∞}
    (h1 : sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ expNegRate E₁)
    (h2 : fixedHorizonTypeII P₁ E t α ≤ expNegRate E₂) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ expNegRate (max E₁ E₂) := by
  refine ⟨h1.1, ?_⟩
  rcases le_total E₁ E₂ with hle | hle
  · rwa [max_eq_right hle]
  · rw [max_eq_left hle]; exact h1.2

end AzumaAndBinaryEntropy

/-! ### Predictable aggregation for Rung 5(b) (`rem:predictable`) -/

section PredictableAggregation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Combined aggregate identity for Rung 5(b)** (`rem:predictable`): writing `c = lLo + d`,
`s c - (s d + log((d / r) e^{-s r} + (1 - d / r))) = s lLo - log(1 - (d / r)(1 - e^{-s r}))`. -/
theorem rung5Exact_combined_identity {c lLo d r s : ℝ} (hc : c = lLo + d) :
    s * c - (s * d + Real.log ((d / r) * Real.exp (-s * r) + (1 - d / r))) =
      s * lLo - Real.log (1 - (d / r) * (1 - Real.exp (-s * r))) := by
  have hlin : (d / r) * Real.exp (-s * r) + (1 - d / r) =
      1 - (d / r) * (1 - Real.exp (-s * r)) := by ring
  rw [hc, hlin]; ring

/-- **Separate monotonicity of the combined Rung 5(b) integrand** (`rem:predictable`): for `s ≥ 0`,
`r > 0`, `lLo ≤ lLo'`, and `d ≤ d' ≤ r`,
`s lLo - log(1 - (d / r)(1 - e^{-s r})) ≤ s lLo' - log(1 - (d' / r)(1 - e^{-s r}))`. -/
theorem rung5Exact_combined_mono {lLo lLo' d d' r s : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hlo : lLo ≤ lLo') (hdd' : d ≤ d') (hd'r : d' ≤ r) :
    s * lLo - Real.log (1 - (d / r) * (1 - Real.exp (-s * r))) ≤
      s * lLo' - Real.log (1 - (d' / r) * (1 - Real.exp (-s * r))) := by
  have h1_sub_nn : 0 ≤ 1 - Real.exp (-s * r) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h1_sub_lt1 : 1 - Real.exp (-s * r) < 1 := by linarith [Real.exp_pos (-s * r)]
  have hd'_le1 : d' / r ≤ 1 := (div_le_one hr).mpr hd'r
  have hpos' : 0 < 1 - (d' / r) * (1 - Real.exp (-s * r)) := by
    rcases le_or_gt (d' / r) 0 with _ | _ <;> nlinarith
  have hle_arg : 1 - (d' / r) * (1 - Real.exp (-s * r)) ≤
      1 - (d / r) * (1 - Real.exp (-s * r)) := by
    nlinarith [div_le_div_of_nonneg_right hdd' hr.le]
  linarith [Real.log_le_log hpos' hle_arg, mul_le_mul_of_nonneg_left hlo hs]

private lemma rung5Exact_term_mono_range {d rk r s : ℝ} (hs : 0 ≤ s) (hrk : 0 < rk) (hrr : rk ≤ r)
    (hd0 : 0 ≤ d) (hdrk : d ≤ rk) :
    s * d + Real.log ((d / rk) * Real.exp (-s * rk) + (1 - d / rk)) ≤
      s * d + Real.log ((d / r) * Real.exp (-s * r) + (1 - d / r)) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  · have hr_pos : 0 < r := hrk.trans_le hrr
    have hsr_neg : -s * r < 0 := by nlinarith
    have hch := Real.exp_mul_le_add_mul (a := -s * r) (b := 0) (x := -s * rk)
      hsr_neg ⟨by nlinarith, by nlinarith⟩ 1
    have hch_eq : (0 * Real.exp (1 * (-s * r)) - -s * r * Real.exp (1 * 0)) / (0 - -s * r) +
        (Real.exp (1 * 0) - Real.exp (1 * (-s * r))) / (0 - -s * r) * (-s * rk) =
        (rk / r) * Real.exp (-s * r) + (1 - rk / r) := by
      rw [one_mul, mul_zero, Real.exp_zero]
      field_simp [hsr_neg.ne]; ring
    rw [one_mul, hch_eq] at hch
    have hdiff : (1 - Real.exp (-s * r)) / r ≤ (1 - Real.exp (-s * rk)) / rk := by
      rw [div_le_div_iff₀ hr_pos hrk]
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
        (rk / r) * (1 - Real.exp (-s * r)) ≤ 1 - Real.exp (-s * rk)) hr_pos.le
      have hsimp : r * ((rk / r) * (1 - Real.exp (-s * r))) = rk * (1 - Real.exp (-s * r)) := by
        field_simp [hr_pos.ne']
      linarith
    have hq_pos : 0 < (d / rk) * Real.exp (-s * rk) + (1 - d / rk) := by
      have hy0 : 0 ≤ d / rk := div_nonneg hd0 hrk.le
      have hy1 : d / rk ≤ 1 := (div_le_one hrk).mpr hdrk
      rcases hy0.eq_or_lt with h0 | hp
      · rw [← h0]; norm_num
      · linarith [mul_pos hp (Real.exp_pos (-s * rk)), sub_nonneg.mpr hy1]
    have hq_le : (d / rk) * Real.exp (-s * rk) + (1 - d / rk) ≤
        (d / r) * Real.exp (-s * r) + (1 - d / r) := by
      have hmul := mul_le_mul_of_nonneg_left hdiff hd0
      have h1 : d * ((1 - Real.exp (-s * r)) / r) = (d / r) * (1 - Real.exp (-s * r)) := by ring
      have h2 : d * ((1 - Real.exp (-s * rk)) / rk) = (d / rk) * (1 - Real.exp (-s * rk)) := by ring
      linarith
    linarith [Real.log_le_log hq_pos hq_le]

/-- **Predictable Rung 5(b) type-II error bound** (`rem:predictable`): when `lLo_n`, `c_n`, and
`lHi_n` are predictable and one has deterministic `P₁`-a.s. *lower* bounds `lLo_det k ≤ lLo k ω` and
`d_det k ≤ c k ω - lLo k ω` (`0 ≤ d_det k`) together with a deterministic upper bound
`r ≥ boundedRange lLo lHi k ω` `P₁`-a.s. (`r > 0`), `cor:rung5`(b) holds with
`Ct = ∑ (lLo_det + d_det)` and `yBar = (1 / (t * r)) * ∑ d_det k`. -/
theorem rung5b_predictable_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁)
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁)
    {t : ℕ} (ht : 0 < t) {lLo_det d_det : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hlo_lb : ∀ k ∈ Finset.range t, ∀ᵐ ω ∂P₁, lLo_det k ≤ lLo k ω)
    (hd_lb : ∀ k ∈ Finset.range t, ∀ᵐ ω ∂P₁, d_det k ≤ downwardGap c lLo k ω)
    (hd_nn : ∀ k ∈ Finset.range t, 0 ≤ d_det k)
    (hr_ub : ∀ k ∈ Finset.range t, ∀ᵐ ω ∂P₁, boundedRange lLo lHi k ω ≤ r)
    (hy0 : 0 < (1 / ((t : ℝ) * r)) * ∑ k ∈ Finset.range t, d_det k)
    (hy1 : (1 / ((t : ℝ) * r)) * ∑ k ∈ Finset.range t, d_det k < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let Ct : ℝ := ∑ k ∈ Finset.range t, (lLo_det k + d_det k)
    let yBar : ℝ := (1 / ((t : ℝ) * r)) * ∑ k ∈ Finset.range t, d_det k
    let Δt : ℝ := max (Ct - Real.log (1 / α)) 0
    Δt ≤ (t : ℝ) * r * yBar →
      sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
        fixedHorizonTypeII P₁ E t α ≤
          expNegRate (ENNReal.ofReal ((t : ℝ) * binaryKLDiv (yBar - Δt / ((t : ℝ) * r)) yBar)) := by
  intro Ct yBar Δt hΔ_le
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hmaj := isMajorant_rung5Exact hbdd hE hc
  have hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤ := fun n ↦
    (hbdd.ae_logIncrementReal_mem_Icc n).mono fun _ h ↦ h.1.2
  have hsum_d : ∑ k ∈ Finset.range t, d_det k = (t : ℝ) * r * yBar := by
    dsimp [yBar]; field_simp [ht_pos.ne', hr.ne']
  have hd_le_r : ∀ k ∈ Finset.range t, d_det k ≤ r := fun k hk ↦ by
    obtain ⟨ω₀, h1, h2, h3⟩ :=
      ((hd_lb k hk).and ((hr_ub k hk).and (hbdd.ae_le_upper hE hc k))).exists
    linarith [h3.2]
  have hcomb : ∀ s, 0 ≤ s → ENNReal.ofReal s < (⊤ : ℝ≥0∞) →
      ∀ᵐ ω ∂P₁,
        ENNReal.ofReal (Real.exp (s * Ct)) *
            EReal.exp ((∑ k ∈ Finset.range t,
              rung5ExactMajorant (downwardGap c lLo) (boundedRange lLo lHi) k s ω :
                ℝ≥0∞) : EReal) ≤
          ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
            EReal.exp (rung5ExactAggFn t r yBar s : EReal) := by
    intro s hs0 _
    have hall_ae : ∀ᵐ ω ∂P₁, ∀ k ∈ Finset.range t,
        lLo_det k ≤ lLo k ω ∧ d_det k ≤ downwardGap c lLo k ω ∧
          boundedRange lLo lHi k ω ≤ r ∧
          downwardGap c lLo k ω ≤ boundedRange lLo lHi k ω := by
      refine (ae_ball_iff (Finset.countable_toSet (Finset.range t))).mpr fun k hk ↦ ?_
      filter_upwards [hlo_lb k hk, hd_lb k hk, hr_ub k hk,
        hbdd.ae_le_upper hE hc k] with ω h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4.2⟩
    filter_upwards [hall_ae] with ω hω
    have hq_det_pos : ∀ k ∈ Finset.range t,
        0 < (d_det k / r) * Real.exp (-s * r) + (1 - d_det k / r) := fun k hk ↦ by
      have hyk0 : 0 ≤ d_det k / r := div_nonneg (hd_nn k hk) hr.le
      have hyk1 : d_det k / r ≤ 1 := (div_le_one hr).mpr (hd_le_r k hk)
      rcases hyk0.eq_or_lt with h0 | hpos
      · rw [← h0]; norm_num
      · linarith [mul_pos hpos (Real.exp_pos (-s * r)), sub_nonneg.mpr hyk1]
    have hterm_det_nn : ∀ k ∈ Finset.range t,
        0 ≤ s * d_det k + Real.log ((d_det k / r) * Real.exp (-s * r) + (1 - d_det k / r)) :=
      fun k hk ↦ rung5Exact_term_nonneg hs0 hr (hd_nn k hk) (hd_le_r k hk)
    have hterm_step_nn : ∀ k ∈ Finset.range t,
        0 ≤ s * downwardGap c lLo k ω +
          Real.log ((downwardGap c lLo k ω / boundedRange lLo lHi k ω) *
            Real.exp (-s * boundedRange lLo lHi k ω) +
            (1 - downwardGap c lLo k ω / boundedRange lLo lHi k ω)) := fun k hk ↦ by
      obtain ⟨_, hd_k, _, hd_rk⟩ := hω k hk
      exact rung5Exact_term_nonneg hs0 (hbdd.boundedRange_pos k ω) ((hd_nn k hk).trans hd_k) hd_rk
    have hjensen : ∑ k ∈ Finset.range t,
        (s * d_det k + Real.log ((d_det k / r) * Real.exp (-s * r) + (1 - d_det k / r))) ≤
        (t : ℝ) * (s * r * yBar + Real.log (yBar * Real.exp (-s * r) + (1 - yBar))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d]
      have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
        (fun _ _ ↦ by positivity : ∀ _ ∈ Finset.range t, (0 : ℝ) ≤ 1 / (t : ℝ))
        (by simp [Finset.sum_const, Finset.card_range, ht_pos.ne']) hq_det_pos
      simp only [smul_eq_mul, ← Finset.mul_sum] at hj
      have havg : (1 / (t : ℝ)) *
          ∑ k ∈ Finset.range t, ((d_det k / r) * Real.exp (-s * r) + (1 - d_det k / r)) =
          yBar * Real.exp (-s * r) + (1 - yBar) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hsum_d]
        field_simp [ht_pos.ne', hr.ne']
      rw [havg, one_div, inv_mul_le_iff₀ ht_pos] at hj; linarith
    have hagg_nn : 0 ≤ (t : ℝ) *
        (s * r * yBar + Real.log (yBar * Real.exp (-s * r) + (1 - yBar))) :=
      (Finset.sum_nonneg hterm_det_nn).trans hjensen
    have hsum_step_eq :
        (∑ k ∈ Finset.range t,
          rung5ExactMajorant (downwardGap c lLo) (boundedRange lLo lHi) k s ω) =
        ENNReal.ofReal (∑ k ∈ Finset.range t,
          (s * downwardGap c lLo k ω +
            Real.log ((downwardGap c lLo k ω / boundedRange lLo lHi k ω) *
              Real.exp (-s * boundedRange lLo lHi k ω) +
              (1 - downwardGap c lLo k ω / boundedRange lLo lHi k ω)))) := by
      simp_rw [rung5ExactMajorant_def]
      exact (ENNReal.ofReal_sum_of_nonneg hterm_step_nn).symm
    rw [hsum_step_eq, rung5ExactAggFn, EReal.coe_ennreal_ofReal,
      max_eq_left (Finset.sum_nonneg hterm_step_nn), EReal.coe_ennreal_ofReal,
      max_eq_left hagg_nn, EReal.exp_coe, EReal.exp_coe,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hstep_le : ∑ k ∈ Finset.range t,
        (s * (lLo_det k + d_det k) -
          (s * d_det k + Real.log ((d_det k / r) * Real.exp (-s * r) + (1 - d_det k / r)))) ≤
        ∑ k ∈ Finset.range t,
          (s * c k ω -
            (s * downwardGap c lLo k ω +
              Real.log ((downwardGap c lLo k ω / boundedRange lLo lHi k ω) *
                Real.exp (-s * boundedRange lLo lHi k ω) +
                (1 - downwardGap c lLo k ω / boundedRange lLo lHi k ω)))) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hlo_k, hd_k, hr_k, hd_rk⟩ := hω k hk
      have hrk_pos : 0 < boundedRange lLo lHi k ω := hbdd.boundedRange_pos k ω
      have hid1 := rung5Exact_combined_identity (c := lLo_det k + d_det k) (lLo := lLo_det k)
        (d := d_det k) (r := r) (s := s) rfl
      have hid2 := rung5Exact_combined_identity (c := c k ω) (lLo := lLo k ω)
        (d := downwardGap c lLo k ω) (r := r) (s := s)
        (by rw [downwardGap_def]; ring)
      have hmono := rung5Exact_combined_mono hs0 hr hlo_k hd_k (hd_rk.trans hr_k)
      have hrmono := rung5Exact_term_mono_range hs0 hrk_pos hr_k ((hd_nn k hk).trans hd_k) hd_rk
      linarith
    dsimp [Ct]
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [Finset.sum_sub_distrib] at hstep_le
    linarith
  have hres := single_horizon_combined_typeII_bound hE hE_lt hc.measurable_pred hmaj
    (by simp [rung5ExactAggFn]) hcomb hα0 hα1
  refine ⟨hres.1, ?_⟩
  have hΔ_nn : 0 ≤ Δt := le_max_right _ _
  have hrate_eq : rateFun ⊤ (rung5ExactAggFn t r yBar) Δt =
      ENNReal.ofReal ((t : ℝ) * binaryKLDiv (yBar - Δt / ((t : ℝ) * r)) yBar) := by
    rcases hΔ_le.eq_or_lt with hEq | hLt
    · rw [(rateFun_rung5Exact ht hr hy0 hy1 hΔ_nn).2.1 hEq, hEq]
      have hzero : yBar - (t : ℝ) * r * yBar / ((t : ℝ) * r) = 0 := by
        field_simp [ht_pos.ne', hr.ne']; ring
      rw [hzero]
    · exact ((rateFun_rung5Exact ht hr hy0 hy1 hΔ_nn).1 hLt).1
  rw [← hrate_eq]
  exact hres.2

end PredictableAggregation

/-! ### Two-sided clipping (`ex:twosided`, `eq:twosided`) -/

section TwoSidedClipping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Two-sided clipping of a betting sequence** (`ex:twosided`, `eq:twosided`): for `ν ∈ (0, 1)`,
`E^{[ν]}_n = ν + (1 - ν) min { E_n, 1 / ν }`. -/
noncomputable def twoSidedClip (ν : ℝ) (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min (E n ω) (ENNReal.ofReal (1 / ν))

/-- Definitional unfolding of `twoSidedClip`. -/
theorem twoSidedClip_def (ν : ℝ) (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    twoSidedClip ν E n ω =
      ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min (E n ω) (ENNReal.ofReal (1 / ν)) := by
  rfl

/-- Two-sided clipping preserves the betting-sequence property (`ex:twosided`). -/
theorem isBettingSequence_twoSidedClip {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (hE : IsBettingSequence E ℱ P₀) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    IsBettingSequence (twoSidedClip ν E) ℱ P₀ := by
  refine isBettingSequence_iff.mpr ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · exact measurable_const.add (measurable_const.mul ((hE.measurable_step n).min measurable_const))
  · have hm_rhs : Measurable[ℱ n]
        (fun ω ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * P₀⁻[E n | ℱ n] ω) :=
      measurable_const.add (measurable_const.mul (measurable_condLExp (ℱ n) P₀ (E n)))
    have hce_sum :
        P₀⁻[fun ω ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * E n ω | ℱ n] =ᵐ[P₀]
          fun ω ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * P₀⁻[E n | ℱ n] ω := by
      refine (ae_eq_condLExp (ℱ.le n) P₀ _ hm_rhs fun s hs ↦ ?_).symm
      rw [lintegral_add_left measurable_const,
        lintegral_const_mul _ ((measurable_condLExp (ℱ n) P₀ (E n)).mono (ℱ.le n) le_rfl),
        lintegral_add_left measurable_const,
        lintegral_const_mul _ (hE.measurable n),
        setLIntegral_condLExp (ℱ.le n) P₀ (E n) hs]
    have hle : twoSidedClip ν E n ≤ fun ω ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * E n ω :=
      fun ω ↦ by dsimp only; rw [twoSidedClip_def]; gcongr; exact min_le_left _ _
    have h1 := condLExp_mono (mΩ := ℱ n) (P := P₀) (ae_of_all _ hle)
    filter_upwards [h1, hce_sum, hE.condLExp_le_one n] with ω ha hb hd
    calc
      P₀⁻[twoSidedClip ν E n | ℱ n] ω
        ≤ P₀⁻[fun ω' ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * E n ω' | ℱ n] ω := ha
      _ = ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * P₀⁻[E n | ℱ n] ω := hb
      _ ≤ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * 1 := by gcongr; exact hd
      _ = 1 := by
          rw [mul_one, ← ENNReal.ofReal_add hν0.le (sub_nonneg.mpr hν1.le), add_sub_cancel,
            ENNReal.ofReal_one]

/-- **Universal reachability of Rung 5 via two-sided clipping** (`ex:twosided`): for any
`ν ∈ (0, 1)` and *any* adapted sequence `E`, `twoSidedClip ν E` satisfies `IsBoundedLogHyp` with
deterministic constants `lLo = log ν`, `lHi = log((1 - ν + ν^2) / ν)`, and range
`r(ν) = log((1 - ν + ν^2) / ν^2)`. -/
theorem isBoundedLogHyp_twoSidedClip (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    IsBoundedLogHyp (twoSidedClip ν E)
      (fun _ _ ↦ Real.log ν) (fun _ _ ↦ Real.log ((1 - ν + ν ^ 2) / ν)) ℱ P₁ ∧
      ∀ (n : ℕ) (ω : Ω),
        boundedRange (fun _ _ ↦ Real.log ν)
          (fun _ _ ↦ Real.log ((1 - ν + ν ^ 2) / ν)) n ω =
          Real.log ((1 - ν + ν ^ 2) / ν ^ 2) := by
  have hnum_pos : 0 < 1 - ν + ν ^ 2 := by nlinarith
  have hlt : ν < (1 - ν + ν ^ 2) / ν := by
    rw [lt_div_iff₀ hν0]; nlinarith [sq_pos_of_pos (sub_pos.mpr hν1)]
  refine ⟨isBoundedLogHyp_iff.mpr ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun _ _ ↦ Real.log_lt_log hν0 hlt, fun n ↦ ae_of_all _ fun ω ↦ ⟨?_, ?_⟩⟩, fun _ _ ↦ ?_⟩
  · rw [Real.exp_log hν0, twoSidedClip_def]; exact le_self_add
  · rw [Real.exp_log (div_pos hnum_pos hν0), twoSidedClip_def]
    calc
      ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min (E n ω) (ENNReal.ofReal (1 / ν))
        ≤ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * ENNReal.ofReal (1 / ν) := by
            gcongr; exact min_le_right _ _
      _ = ENNReal.ofReal (ν + (1 - ν) * (1 / ν)) := by
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hν1.le),
            ← ENNReal.ofReal_add hν0.le (mul_nonneg (sub_nonneg.mpr hν1.le) (by positivity))]
      _ = ENNReal.ofReal ((1 - ν + ν ^ 2) / ν) := by
          congr 1; field_simp [hν0.ne']; ring
  · rw [boundedRange_def, ← Real.log_div (div_pos hnum_pos hν0).ne' hν0.ne']
    congr 1; field_simp [hν0.ne']

/-- **Pointwise monotonicity and `ν ↓ 0` convergence of two-sided clipping** (`ex:twosided`):
for fixed `e ∈ [0, ∞]`, `ν ↦ ν + (1 - ν) min { e, 1 / ν }` is antitone on `(0, 1)` for `e > 1`,
monotone on `(0, 1)` for `e < 1`, and tends to `e` as `ν → 0⁺`. -/
theorem twoSidedClip_pointwise_mono_and_tendsto (e : ℝ≥0∞) :
    (1 < e → AntitoneOn
      (fun ν ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min e (ENNReal.ofReal (1 / ν)))
      (Ioo 0 1)) ∧
    (e < 1 → MonotoneOn
      (fun ν ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min e (ENNReal.ofReal (1 / ν)))
      (Ioo 0 1)) ∧
    Tendsto
      (fun ν ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min e (ENNReal.ofReal (1 / ν)))
      (𝓝[>] 0) (𝓝 e) :=
  twoSidedClipVal_mono_and_tendsto e

/-- **Asymptotic midpoint degeneration under aggressive clipping `ν ↓ 0`** (`ex:twosided`):
as `ν → 0⁺`, `r(ν) / (2 log(1 / ν)) → 1`, `y^{[ν]} = (c^{[ν]} - log ν) / r(ν) → 1 / 2`, the
Azuma–Hoeffding exponent per step `2 (c^{[ν]})^2 / r(ν)^2 → 0`, and
`(2 (c^{[ν]})^2 / r(ν)^2) * (2 log^2(1 / ν)) → c^2`. -/
theorem twoSidedClip_asymptotics {c : ℝ} {cν : ℝ → ℝ} (hc : Tendsto cν (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun ν ↦ Real.log ((1 - ν + ν ^ 2) / ν ^ 2) / (2 * Real.log (1 / ν)))
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ν ↦ (cν ν - Real.log ν) / Real.log ((1 - ν + ν ^ 2) / ν ^ 2))
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun ν ↦ 2 * cν ν ^ 2 / (Real.log ((1 - ν + ν ^ 2) / ν ^ 2)) ^ 2)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ν ↦ (2 * cν ν ^ 2 / (Real.log ((1 - ν + ν ^ 2) / ν ^ 2)) ^ 2) *
          (2 * (Real.log (1 / ν)) ^ 2)) (𝓝[>] 0) (𝓝 (c ^ 2)) := by
  have hlog_inv : Tendsto (fun ν : ℝ ↦ Real.log (1 / ν)) (𝓝[>] 0) atTop := by
    simp_rw [one_div]; exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h2log : Tendsto (fun ν : ℝ ↦ 2 * Real.log (1 / ν)) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop zero_lt_two hlog_inv
  have hnum_tend : Tendsto (fun ν : ℝ ↦ Real.log (1 - ν + ν ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc0 : ContinuousAt (fun ν : ℝ ↦ Real.log (1 - ν + ν ^ 2)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
    simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have hlog_r_eq : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      Real.log ((1 - ν + ν ^ 2) / ν ^ 2) = Real.log (1 - ν + ν ^ 2) + 2 * Real.log (1 / ν) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ν hν
    have hnum_pos : 0 < 1 - ν + ν ^ 2 := by nlinarith
    rw [Real.log_div hnum_pos.ne' (sq_pos_of_pos hν.1).ne', Real.log_pow, one_div, Real.log_inv]
    ring
  have hr_ratio : Tendsto (fun ν ↦ Real.log ((1 - ν + ν ^ 2) / ν ^ 2) / (2 * Real.log (1 / ν)))
      (𝓝[>] 0) (𝓝 1) := by
    have hev : ∀ᶠ ν : ℝ in 𝓝[>] 0,
        Real.log ((1 - ν + ν ^ 2) / ν ^ 2) / (2 * Real.log (1 / ν)) =
          Real.log (1 - ν + ν ^ 2) / (2 * Real.log (1 / ν)) + 1 := by
      filter_upwards [hlog_r_eq, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ν hlog hν
      have h2ne : 2 * Real.log (1 / ν) ≠ 0 :=
        mul_ne_zero two_ne_zero (Real.log_pos ((one_lt_div hν.1).mpr hν.2)).ne'
      rw [hlog, add_div, div_self h2ne]
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    simpa using (hnum_tend.div_atTop h2log).add tendsto_const_nhds
  have hy_tend : Tendsto (fun ν ↦ (cν ν - Real.log ν) / Real.log ((1 - ν + ν ^ 2) / ν ^ 2))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hnum_y : Tendsto (fun ν ↦ (cν ν - Real.log ν) / (2 * Real.log (1 / ν)))
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have hev : ∀ᶠ ν : ℝ in 𝓝[>] 0,
          (cν ν - Real.log ν) / (2 * Real.log (1 / ν)) =
            cν ν / (2 * Real.log (1 / ν)) + 1 / 2 := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ν hν
        have h1ne : Real.log (1 / ν) ≠ 0 :=
          (Real.log_pos ((one_lt_div hν.1).mpr hν.2)).ne'
        have hneg_log : -Real.log ν = Real.log (1 / ν) := by rw [one_div, Real.log_inv]
        calc
          (cν ν - Real.log ν) / (2 * Real.log (1 / ν))
            = (cν ν + (-Real.log ν)) / (2 * Real.log (1 / ν)) := by ring
          _ = cν ν / (2 * Real.log (1 / ν)) + Real.log (1 / ν) / (2 * Real.log (1 / ν)) := by
              rw [hneg_log, add_div]
          _ = cν ν / (2 * Real.log (1 / ν)) + 1 / 2 := by congr 1; field_simp [h1ne]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      simpa using (hc.div_atTop h2log).add tendsto_const_nhds
    have hdiv := hnum_y.div hr_ratio one_ne_zero
    rw [div_one] at hdiv
    refine Tendsto.congr' ?_ hdiv
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ν hν
    have h2ne : 2 * Real.log (1 / ν) ≠ 0 :=
      mul_ne_zero two_ne_zero (Real.log_pos ((one_lt_div hν.1).mpr hν.2)).ne'
    dsimp [Pi.div_apply]
    exact div_div_div_cancel_right₀ h2ne _ _
  have hr_atTop : Tendsto (fun ν : ℝ ↦ Real.log ((1 - ν + ν ^ 2) / ν ^ 2)) (𝓝[>] 0) atTop := by
    refine Tendsto.congr' (hlog_r_eq.mono fun _ h ↦ h.symm) ?_
    simpa [add_comm] using Filter.Tendsto.atTop_add h2log hnum_tend
  have hrate_zero : Tendsto (fun ν ↦ 2 * cν ν ^ 2 / (Real.log ((1 - ν + ν ^ 2) / ν ^ 2)) ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_const_nhds.mul (hc.pow 2)).div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hr_atTop)
  have hrate_asymp : Tendsto (fun ν ↦
      (2 * cν ν ^ 2 / (Real.log ((1 - ν + ν ^ 2) / ν ^ 2)) ^ 2) *
        (2 * (Real.log (1 / ν)) ^ 2)) (𝓝[>] 0) (𝓝 (c ^ 2)) := by
    have hlim : Tendsto (fun ν ↦
        cν ν ^ 2 / (Real.log ((1 - ν + ν ^ 2) / ν ^ 2) / (2 * Real.log (1 / ν))) ^ 2)
        (𝓝[>] 0) (𝓝 (c ^ 2)) := by
      have hdiv := (hc.pow 2).div (hr_ratio.pow 2) (by norm_num)
      rw [one_pow, div_one] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    refine Tendsto.congr' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ν hν
    have h1ne : Real.log (1 / ν) ≠ 0 := (Real.log_pos ((one_lt_div hν.1).mpr hν.2)).ne'
    have hr_ne : Real.log ((1 - ν + ν ^ 2) / ν ^ 2) ≠ 0 := by
      have hgt : (1 : ℝ) < (1 - ν + ν ^ 2) / ν ^ 2 := by
        rw [one_lt_div (sq_pos_of_pos hν.1)]; linarith [hν.2]
      exact (Real.log_pos hgt).ne'
    field_simp [h1ne, hr_ne]
  exact ⟨hr_ratio, hy_tend, hrate_zero, hrate_asymp⟩

/-- **Conditional extended-expectation convergence of e-power under `ν ↓ 0`** (`ex:twosided`):
for any measurable `E n : Ω → ℝ≥0∞` whose conditional extended expectation
`E_{P₁}[log E_n | ℱ_n]` is well-defined in `[-∞, ∞]` `P₁`-a.s. (not `∞ - ∞`), and any sequence
`ν : ℕ → ℝ` with `ν k → 0⁺`, `E_{P₁}[log E^{[ν_k]}_n | ℱ_n] → E_{P₁}[log E_n | ℱ_n]` in `EReal`
`P₁`-a.s. -/
theorem twoSidedClip_condLExp_log_tendsto {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {n : ℕ}
    (hE_m : Measurable (E n))
    (hwell : ∀ᵐ ω ∂P₁,
      P₁⁻[fun ω' ↦ (max (ENNReal.log (E n ω')) 0).toENNReal | ℱ n] ω < ⊤ ∨
      P₁⁻[fun ω' ↦ (max (-ENNReal.log (E n ω')) 0).toENNReal | ℱ n] ω < ⊤)
    {ν : ℕ → ℝ} (hν : Tendsto ν atTop (𝓝[>] 0)) :
    ∀ᵐ ω ∂P₁, Tendsto (fun k ↦
        (P₁⁻[fun ω' ↦ (max (ENNReal.log (twoSidedClip (ν k) E n ω')) 0).toENNReal | ℱ n] ω :
          EReal) -
        (P₁⁻[fun ω' ↦ (max (-ENNReal.log (twoSidedClip (ν k) E n ω')) 0).toENNReal | ℱ n] ω :
          EReal))
      atTop
      (𝓝 ((P₁⁻[fun ω' ↦ (max (ENNReal.log (E n ω')) 0).toENNReal | ℱ n] ω : EReal) -
        (P₁⁻[fun ω' ↦ (max (-ENNReal.log (E n ω')) 0).toENNReal | ℱ n] ω : EReal))) :=
  condLExp_log_clip_tendsto_ae (P := P₁) (ℱ.le n) hE_m hwell hν

/-- **Convergence of Bochner e-power under `ν ↓ 0`** (`ex:twosided`): for any measurable
`E : ℕ → Ω → ℝ≥0∞` with `0 < E n ω < ⊤` `P₁`-a.s. and `Integrable (logIncrementReal E n) P₁`,
`∫ ω, logIncrementReal (twoSidedClip ν E) n ω ∂P₁ → ∫ ω, logIncrementReal E n ω ∂P₁` as
`ν → 0⁺` (corollary of `twoSidedClip_condLExp_log_tendsto`). -/
theorem twoSidedClip_integral_log_tendsto {E : ℕ → Ω → ℝ≥0∞} {P₁ : Measure Ω}
    [IsProbabilityMeasure P₁] {n : ℕ}
    (hE_m : Measurable (E n))
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E n ω ∧ E n ω < ⊤)
    (hint : Integrable (logIncrementReal E n) P₁) :
    Tendsto (fun ν : ℝ ↦ ∫ ω, logIncrementReal (twoSidedClip ν E) n ω ∂P₁)
      (𝓝[>] 0) (𝓝 (∫ ω, logIncrementReal E n ω ∂P₁)) := by
  refine Filter.tendsto_of_seq_tendsto fun ν hν ↦ ?_
  let ℱ₀ : Filtration ℕ mΩ :=
    { seq := fun _ ↦ ⊥, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ bot_le }
  have hint' : Integrable (fun ω ↦ (ENNReal.log (E n ω)).toReal) P₁ := by
    have hEq : (fun ω ↦ (ENNReal.log (E n ω)).toReal) = logIncrementReal E n :=
      funext fun ω ↦ (logIncrementReal_def E n ω).symm
    rwa [hEq]
  have hE_br := lintegral_logPos_sub_logNeg_eq_integral hE_ae hint'
  have hwell : ∀ᵐ ω ∂P₁,
      P₁⁻[fun ω' ↦ (max (ENNReal.log (E n ω')) 0).toENNReal | ℱ₀ n] ω < ⊤ ∨
      P₁⁻[fun ω' ↦ (max (-ENNReal.log (E n ω')) 0).toENNReal | ℱ₀ n] ω < ⊤ :=
    ae_of_all _ fun ω ↦ Or.inl (by change P₁⁻[_ | ⊥] ω < ⊤; rw [condLExp_bot]; exact hE_br.2)
  obtain ⟨ω₀, hω₀⟩ := (twoSidedClip_condLExp_log_tendsto hE_m hwell hν).exists
  have hce_eq : ∀ (F : Ω → ℝ≥0∞), P₁⁻[F | ℱ₀ n] ω₀ = ∫⁻ ω, F ω ∂P₁ := fun F ↦ by
    change P₁⁻[F | ⊥] ω₀ = _; rw [condLExp_bot]
  have hlim_eq : ∫ ω, (ENNReal.log (E n ω)).toReal ∂P₁ = ∫ ω, logIncrementReal E n ω ∂P₁ := by
    congr 1 with ω; exact (logIncrementReal_def E n ω).symm
  simp_rw [hce_eq, hE_br.1, hlim_eq] at hω₀
  refine EReal.tendsto_coe.mp (hω₀.congr' ?_)
  filter_upwards [hν.eventually (Ioo_mem_nhdsGT (zero_lt_one' ℝ))] with k hk
  have hclip_m : Measurable (twoSidedClip (ν k) E n) :=
    measurable_const.add (measurable_const.mul (hE_m.min measurable_const))
  have hclip_Icc := (isBoundedLogHyp_twoSidedClip E ℱ₀ P₁ hk.1 hk.2).1.ae_logIncrementReal_mem_Icc n
  have hK : ∀ᵐ ω ∂P₁, ‖(ENNReal.log (twoSidedClip (ν k) E n ω)).toReal‖ ≤
      max |Real.log (ν k)| |Real.log ((1 - ν k + ν k ^ 2) / ν k)| := by
    filter_upwards [hclip_Icc] with ω ⟨_, hlo, hhi⟩
    rw [← logIncrementReal_def, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_le_abs (Real.log (ν k)),
        le_max_left |Real.log (ν k)| |Real.log ((1 - ν k + ν k ^ 2) / ν k)|],
      hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hclip_int : Integrable (fun ω ↦ (ENNReal.log (twoSidedClip (ν k) E n ω)).toReal) P₁ :=
    Integrable.of_bound
      (measurable_ereal_toReal.comp (ENNReal.measurable_log.comp hclip_m)).aestronglyMeasurable
      _ hK
  have heq := (lintegral_logPos_sub_logNeg_eq_integral
    (hclip_Icc.mono fun _ h ↦ h.1) hclip_int).1
  have hstep_eq : ∫ ω, (ENNReal.log (twoSidedClip (ν k) E n ω)).toReal ∂P₁ =
      ∫ ω, logIncrementReal (twoSidedClip (ν k) E) n ω ∂P₁ := by
    congr 1 with ω; exact (logIncrementReal_def (twoSidedClip (ν k) E) n ω).symm
  rw [hstep_eq] at heq
  exact heq

end TwoSidedClipping

/-! ### Betting e-variables (`ex:betting`) -/

section BettingEVariables

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Betting e-variable** (`ex:betting`, Waudby-Smith–Ramdas / Shafer): for an observable
`g_n ∈ [0, 1]` with known null conditional mean `m ∈ (0, 1)` and predictable stake
`ν_n ∈ (0, 1 / m)`, `E_n = 1 + ν_n (g_n - m)`. -/
noncomputable def bettingEVar (g ν : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + ν n ω * (g n ω - m))

/-- Definitional unfolding of `bettingEVar`. -/
theorem bettingEVar_def (g ν : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) :
    bettingEVar g ν m n ω = ENNReal.ofReal (1 + ν n ω * (g n ω - m)) := by
  rfl

/-- `bettingEVar g ν m` is a betting sequence under `P₀` (`ex:betting`). -/
theorem isBettingSequence_bettingEVar {g ν : ℕ → Ω → ℝ} {m : ℝ} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (hg_m : ∀ n, Measurable[ℱ (n + 1)] (g n))
    (hg_mem : ∀ n ω, g n ω ∈ Icc (0 : ℝ) 1)
    (hg_ce : ∀ n, P₀[g n | ℱ n] =ᵐ[P₀] fun _ ↦ m)
    (hν_m : ∀ n, Measurable[ℱ n] (ν n))
    (hν_mem : ∀ n ω, 0 < ν n ω ∧ ν n ω < 1 / m)
    (hm0 : 0 < m) :
    IsBettingSequence (bettingEVar g ν m) ℱ P₀ := by
  refine isBettingSequence_iff.mpr ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · exact ENNReal.measurable_ofReal.comp (measurable_const.add
      (((hν_m n).mono (ℱ.mono (Nat.le_succ n)) le_rfl).mul ((hg_m n).sub measurable_const)))
  · have hpos : ∀ ω, 0 ≤ 1 + ν n ω * (g n ω - m) := fun ω ↦ by
      have h1 := (hg_mem n ω).1; have h2 := (hν_mem n ω).1
      have h3 : ν n ω * m < 1 := (lt_div_iff₀ hm0).mp (hν_mem n ω).2
      nlinarith
    have hg_int : Integrable (g n) P₀ :=
      Integrable.of_bound ((hg_m n).mono (ℱ.le (n + 1)) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ abs_le.mpr ⟨by linarith [(hg_mem n ω).1], (hg_mem n ω).2⟩)
    have hbdd_ν : ∀ ω, |ν n ω| ≤ 1 / m := fun ω ↦
      abs_le.mpr ⟨by linarith [(hν_mem n ω).1, show 0 ≤ 1 / m by positivity],
        (hν_mem n ω).2.le⟩
    have hsub_int : Integrable (g n - fun _ : Ω ↦ m) P₀ := hg_int.sub (integrable_const m)
    have hprod_int : Integrable (ν n * (g n - fun _ : Ω ↦ m)) P₀ :=
      hsub_int.bdd_mul ((hν_m n).mono (ℱ.le n) le_rfl).aestronglyMeasurable (ae_of_all _ hbdd_ν)
    have htot_int : Integrable ((fun _ : Ω ↦ (1 : ℝ)) + ν n * (g n - fun _ : Ω ↦ m)) P₀ :=
      (integrable_const 1).add hprod_int
    have hce_ofReal : P₀⁻[bettingEVar g ν m n | ℱ n] =ᵐ[P₀]
        fun ω ↦ ENNReal.ofReal
          (P₀[(fun _ : Ω ↦ (1 : ℝ)) + ν n * (g n - fun _ : Ω ↦ m) | ℱ n] ω) := by
      refine (ae_eq_condLExp (ℱ.le n) P₀ _ (ENNReal.measurable_ofReal.comp
        stronglyMeasurable_condExp.measurable) fun s hs ↦ ?_).symm
      have hce_nn : 0 ≤ᵐ[P₀]
          P₀[(fun _ : Ω ↦ (1 : ℝ)) + ν n * (g n - fun _ : Ω ↦ m) | ℱ n] :=
        condExp_nonneg (ae_of_all _ hpos)
      change ∫⁻ ω in s, ENNReal.ofReal
          (P₀[(fun _ : Ω ↦ (1 : ℝ)) + ν n * (g n - fun _ : Ω ↦ m) | ℱ n] ω) ∂P₀ =
        ∫⁻ ω in s, ENNReal.ofReal (((fun _ : Ω ↦ (1 : ℝ)) + ν n * (g n - fun _ : Ω ↦ m)) ω) ∂P₀
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
          (ae_restrict_of_ae hce_nn),
        setIntegral_condExp (ℱ.le n) htot_int hs,
        ofReal_integral_eq_lintegral_ofReal htot_int.integrableOn
          (ae_restrict_of_ae (ae_of_all _ hpos))]
    have hce_add := condExp_add (integrable_const (1 : ℝ)) hprod_int (ℱ n)
    have hce_prod := condExp_mul_of_stronglyMeasurable_left
      (hν_m n).stronglyMeasurable hprod_int hsub_int
    have hce_sub := condExp_sub hg_int (integrable_const m) (ℱ n)
    filter_upwards [hce_ofReal, hce_add, hce_prod, hce_sub, hg_ce n] with ω h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, condExp_const (ℱ.le n) (1 : ℝ), h3, Pi.mul_apply, h4, Pi.sub_apply,
      condExp_const (ℱ.le n) m, h5]
    simp

/-- `bettingEVar g ν m` satisfies `IsBoundedLogHyp` with `lLo_n = log(1 - ν_n m)` and
`lHi_n = log(1 + ν_n (1 - m))` (`ex:betting`). -/
theorem isBoundedLogHyp_bettingEVar {g ν : ℕ → Ω → ℝ} {m : ℝ} {ℱ : Filtration ℕ mΩ}
    (P₁ : Measure Ω)
    (hg_mem : ∀ n ω, g n ω ∈ Icc (0 : ℝ) 1)
    (hν_m : ∀ n, Measurable[ℱ n] (ν n))
    (hν_mem : ∀ n ω, 0 < ν n ω ∧ ν n ω < 1 / m)
    (hm0 : 0 < m) (hm1 : m < 1) :
    IsBoundedLogHyp (bettingEVar g ν m)
      (fun n ω ↦ Real.log (1 - ν n ω * m))
      (fun n ω ↦ Real.log (1 + ν n ω * (1 - m))) ℱ P₁ := by
  refine isBoundedLogHyp_iff.mpr ⟨fun n ↦ Real.measurable_log.comp
      (measurable_const.sub ((hν_m n).mul measurable_const)),
    fun n ↦ Real.measurable_log.comp
      (measurable_const.add ((hν_m n).mul measurable_const)),
    fun n ω ↦ ?_, fun n ↦ ae_of_all _ fun ω ↦ ⟨?_, ?_⟩⟩
  · have hlo_pos : 0 < 1 - ν n ω * m := by linarith [(lt_div_iff₀ hm0).mp (hν_mem n ω).2]
    exact Real.log_lt_log hlo_pos (by linarith [(hν_mem n ω).1])
  · have hlo_pos : 0 < 1 - ν n ω * m := by linarith [(lt_div_iff₀ hm0).mp (hν_mem n ω).2]
    rw [Real.exp_log hlo_pos, bettingEVar_def]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [(hg_mem n ω).1, (hν_mem n ω).1])
  · have hhi_pos : 0 < 1 + ν n ω * (1 - m) := by nlinarith [(hν_mem n ω).1, sub_pos.mpr hm1]
    rw [Real.exp_log hhi_pos, bettingEVar_def]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [(hg_mem n ω).2, (hν_mem n ω).1])

end BettingEVariables

/-! ### Sharpness of the binary-entropy rate (`prp:bdd-sharp`) -/

section BoundedSharpness

private noncomputable def twoPointBddStep (lLo lHi : ℝ) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if b then Real.exp lHi else Real.exp lLo)

/-- **Exactness of the binary-entropy rate of `cor:rung5`(b)** (`prp:bdd-sharp`):
for any `lLo < 0 < lHi`, `r = lHi - lLo`, `y ∈ (0, 1)` with `c = lLo + y * r > 0`, and `α ∈ (0, 1)`,
there exist probability measures `μ₀, μ₁` on `Bool` with `μ₁ ≪ μ₀` and a two-point e-variable
`E₀` supported on `{exp(lLo), exp(lHi)}` with `E_{μ₁}[log E₀] = c`, such that the i.i.d.
product sequence `E_n(ω) = E₀(ω_n)` under `P₀ = μ₀^{⊗ℕ}` and `P₁ = μ₁^{⊗ℕ}` satisfies
`IsBoundedLogHyp` with `(lLo, lHi)`, `IsDriftCertificate` with `c`, and
`lim_{t → ∞} -(1 / t) log γ_t(α) = kl(-lLo / r ‖ y) = lim_{t → ∞} kl(y - Δ_t / (t r) ‖ y)`. -/
theorem exists_bounded_twoPoint_sharp {lLo lHi y α : ℝ}
    (hlLo : lLo < 0) (hlHi : 0 < lHi)
    (hy0 : 0 < y) (hy1 : y < 1)
    (hc_pos : 0 < lLo + y * (lHi - lLo))
    (hα0 : 0 < α) (hα1 : α < 1) :
    let r : ℝ := lHi - lLo
    let c : ℝ := lLo + y * r
    ∃ (μ₀ μ₁ : Measure Bool) (E₀ : Bool → ℝ≥0∞),
      IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧
      μ₁ ≪ μ₀ ∧ ∫⁻ b, E₀ b ∂μ₀ ≤ 1 ∧
      let P₀ := iidMeasure μ₀
      let P₁ := iidMeasure μ₁
      let E : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun n ω ↦ E₀ (ω n)
      IsBettingSequence E (iidFiltration Bool) P₀ ∧
      IsLocallyAbsCont P₁ P₀ (iidFiltration Bool) ∧
      IsBoundedLogHyp E (fun _ _ ↦ lLo) (fun _ _ ↦ lHi) (iidFiltration Bool) P₁ ∧
      IsDriftCertificate E (fun _ _ ↦ c) (iidFiltration Bool) P₁ ∧
      (∀ b : Bool, E₀ b = ENNReal.ofReal (Real.exp lHi) ∨
        E₀ b = ENNReal.ofReal (Real.exp lLo)) ∧
      (∫ b, logVal E₀ b ∂μ₁ = c) ∧
      Tendsto (fun t : ℕ ↦ -(1 / (t : ℝ)) * Real.log (fixedHorizonTypeII P₁ E t α))
        atTop (𝓝 (binaryKLDiv (-lLo / r) y)) ∧
      Tendsto (fun t : ℕ ↦
          binaryKLDiv (y - deviation (fun k ↦ (k : ℝ) * c) α t / ((t : ℝ) * r)) y)
        atTop (𝓝 (binaryKLDiv (-lLo / r) y)) := by
  intro r c
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hexp_lo_lt1 : Real.exp lLo < 1 := Real.exp_lt_one_iff.mpr hlLo
  have hexp_hi_gt1 : 1 < Real.exp lHi := Real.one_lt_exp_iff.mpr hlHi
  let y₀ : ℝ := min (1 / 2) ((1 - Real.exp lLo) / (2 * (Real.exp lHi - Real.exp lLo)))
  have hy₀_pos : 0 < y₀ := lt_min (by norm_num) (div_pos (sub_pos.mpr hexp_lo_lt1) (by linarith))
  have hy₀_lt1 : y₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hy₀_Icc : y₀ ∈ Icc (0 : ℝ) 1 := ⟨hy₀_pos.le, hy₀_lt1.le⟩
  have hy_Icc : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, hy1.le⟩
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨y₀, hy₀_Icc⟩
  let μ₁ : Measure Bool := bernoulliMeasure true false ⟨y, hy_Icc⟩
  let P₀ : Measure (ℕ → Bool) := iidMeasure μ₀
  let P₁ : Measure (ℕ → Bool) := iidMeasure μ₁
  let E : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun n ω ↦ twoPointBddStep lLo lHi (ω n)
  have hμ₀_true : μ₀ {true} = ENNReal.ofReal y₀ := by simp [μ₀, ENNReal.coe_nnreal_eq]
  have hμ₀_false : μ₀ {false} = ENNReal.ofReal (1 - y₀) := by simp [μ₀, ENNReal.coe_nnreal_eq]
  have hμ₁_true : μ₁ {true} = ENNReal.ofReal y := by simp [μ₁, ENNReal.coe_nnreal_eq]
  have hμ₁_false : μ₁ {false} = ENNReal.ofReal (1 - y) := by simp [μ₁, ENNReal.coe_nnreal_eq]
  have hmap_eval : ∀ k : ℕ, P₁.map (fun ω : ℕ → Bool ↦ ω k) = μ₁ := fun k ↦ by
    dsimp [P₁]; rw [iidMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) k
  have hE_base_le1 : ∫⁻ b, twoPointBddStep lLo lHi b ∂μ₀ ≤ 1 := by
    rw [lintegral_fintype]
    simp only [Fintype.sum_bool, twoPointBddStep, ↓reduceIte, Bool.false_eq_true,
      hμ₀_true, hμ₀_false, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hy₀_Icc.1)
        (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hy₀_Icc.2)), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy₀_le : y₀ ≤ (1 - Real.exp lLo) / (2 * (Real.exp lHi - Real.exp lLo)) :=
      min_le_right _ _
    have hmul := (le_div_iff₀ (by linarith : 0 < 2 * (Real.exp lHi - Real.exp lLo))).mp hy₀_le
    nlinarith
  have hac_base : μ₁ ≪ μ₀ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_
    have htrue0 : μ₀ {true} ≠ 0 := by rw [hμ₀_true]; exact (ENNReal.ofReal_pos.mpr hy₀_pos).ne'
    have hfalse0 : μ₀ {false} ≠ 0 := by
      rw [hμ₀_false]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hy₀_lt1)).ne'
    have hs_empty : s = ∅ := by
      ext b; cases b
      · exact ⟨fun hb ↦ False.elim
          (hfalse0 (measure_mono_null (Set.singleton_subset_iff.mpr hb) h0)), False.elim⟩
      · exact ⟨fun hb ↦ False.elim
          (htrue0 (measure_mono_null (Set.singleton_subset_iff.mpr hb) h0)), False.elim⟩
    simp [hs_empty]
  have hE_bet : IsBettingSequence E (iidFiltration Bool) P₀ :=
    isBettingSequence_iid (measurable_of_countable _) hE_base_le1
  have hloc_ac : IsLocallyAbsCont P₁ P₀ (iidFiltration Bool) :=
    isLocallyAbsCont_iidMeasure hac_base
  have hE_pos_lt : ∀ k ω, 0 < E k ω ∧ E k ω < ⊤ := fun k ω ↦
    ⟨by dsimp [E, twoPointBddStep]; cases ω k <;> simp [Real.exp_pos],
     by dsimp [E, twoPointBddStep]; cases ω k <;> simp⟩
  have hbdd : IsBoundedLogHyp E (fun _ _ ↦ lLo) (fun _ _ ↦ lHi) (iidFiltration Bool) P₁ := by
    refine isBoundedLogHyp_iff.mpr ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun _ _ ↦ hlLo.trans hlHi, fun n ↦ ae_of_all _ fun ω ↦ ?_⟩
    have hle : ENNReal.ofReal (Real.exp lLo) ≤ ENNReal.ofReal (Real.exp lHi) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hlLo.trans hlHi).le)
    dsimp [E, twoPointBddStep]; cases ω n <;> simp [hle]
  have hlogVal_eq : ∀ b : Bool, logVal (twoPointBddStep lLo lHi) b = if b then lHi else lLo := by
    intro b
    rw [logVal_def]; dsimp [twoPointBddStep]
    cases b <;> simp [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hlog_eq : ∀ n ω, logIncrementReal E n ω = if ω n then lHi else lLo := fun n ω ↦ by
    rw [logIncrementReal_eq_real_log (hE_pos_lt n ω).1 (hE_pos_lt n ω).2]
    dsimp [E, twoPointBddStep]
    cases ω n <;> simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hmean_base : ∫ b, logVal (twoPointBddStep lLo lHi) b ∂μ₁ = c := by
    rw [integral_fintype Integrable.of_finite]
    simp [hlogVal_eq, measureReal_def, hμ₁_true, hμ₁_false,
      ENNReal.toReal_ofReal hy_Icc.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hy_Icc.2), c, r]
    ring
  have hiid : IsIIDIncHyp μ₁ (twoPointBddStep lLo lHi) c :=
    isIIDIncHyp_iff.mpr ⟨measurable_of_countable _,
      ae_of_all _ fun b ↦ ⟨by dsimp [twoPointBddStep]; cases b <;> simp [Real.exp_pos],
        by dsimp [twoPointBddStep]; cases b <;> simp⟩,
      Integrable.of_finite, hmean_base.symm, hc_pos⟩
  have hdrift : IsDriftCertificate E (fun _ _ ↦ c) (iidFiltration Bool) P₁ :=
    hiid.isDriftCertificate
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
  have hKL_tend : Tendsto (fun t : ℕ ↦
      binaryKLDiv (y - deviation (fun k ↦ (k : ℝ) * c) α t / ((t : ℝ) * r)) y)
      atTop (𝓝 (binaryKLDiv (-lLo / r) y)) := by
    refine tendsto_binaryKLDiv ?_ tendsto_const_nhds ⟨hy0, hy1⟩
    have hev : ∀ᶠ t : ℕ in atTop,
        y - deviation (fun k ↦ (k : ℝ) * c) α t / ((t : ℝ) * r) =
          -lLo / r + Real.log (1 / α) / ((t : ℝ) * r) := by
      have ht_large : ∀ᶠ t : ℕ in atTop, Real.log (1 / α) ≤ (t : ℝ) * c :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos).eventually
          (eventually_ge_atTop (Real.log (1 / α)))
      filter_upwards [ht_large, eventually_ge_atTop 1] with t htc ht1
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [deviation_def, max_eq_left (sub_nonneg.mpr htc)]
      dsimp [c]; field_simp [ht_pos.ne', hr_pos.ne']; ring
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hr_pos))
  have hrate_tend : Tendsto (fun t : ℕ ↦ -(1 / (t : ℝ)) * Real.log (fixedHorizonTypeII P₁ E t α))
      atTop (𝓝 (binaryKLDiv (-lLo / r) y)) := by
    let Y : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ if ω k then 1 else 0
    let gZ : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else 0) - (-lLo / r)
    let Z : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ gZ (ω k)
    have hlog_lin : ∀ k ω, logIncrementReal E k ω = lLo + r * Y k ω := fun k ω ↦ by
      rw [hlog_eq]; dsimp [Y, r]; cases ω k <;> simp
    have hmapZ : ∀ k : ℕ, P₁.map (Z k) = μ₁.map gZ := fun k ↦ by
      change P₁.map (gZ ∘ fun ω : ℕ → Bool ↦ ω k) = μ₁.map gZ
      rw [← Measure.map_map (measurable_of_countable gZ) (measurable_pi_apply k), hmap_eval k]
    have hpi_coord : iIndepFun (fun (k : ℕ) (ω : ℕ → Bool) ↦ ω k) P₁ := by
      rw [show P₁ = Measure.infinitePi (fun _ : ℕ ↦ μ₁) from iidMeasure_def μ₁]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁) (X := fun _ x ↦ x) fun _ ↦ measurable_id
    have hindepZ : iIndepFun Z P₁ :=
      hpi_coord.comp (fun _ ↦ gZ) fun _ ↦ measurable_of_countable _
    have hidentZ : ∀ k, IdentDistrib (Z k) (Z 0) P₁ P₁ := fun k ↦
      { aemeasurable_fst := ((measurable_of_countable gZ).comp (measurable_pi_apply k)).aemeasurable
        aemeasurable_snd := ((measurable_of_countable gZ).comp (measurable_pi_apply 0)).aemeasurable
        map_eq := by rw [hmapZ k, hmapZ 0] }
    have hZ0_int : Integrable (Z 0) P₁ :=
      Integrable.of_bound ((measurable_of_countable gZ).comp
        (measurable_pi_apply 0)).aestronglyMeasurable
        (1 + |-lLo / r|) (ae_of_all _ fun ω ↦ by
          dsimp [Z, gZ]
          have h0 : |if ω 0 = true then (1 : ℝ) else 0| ≤ 1 := by cases ω 0 <;> simp
          linarith [abs_sub (if ω 0 = true then (1 : ℝ) else 0) (-lLo / r)])
    have hZ0_mean : P₁[Z 0] = c / r := by
      change ∫ ω, gZ (ω 0) ∂P₁ = c / r
      rw [← integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_countable gZ).aestronglyMeasurable, hmap_eval 0,
        integral_fintype Integrable.of_finite]
      simp [gZ, measureReal_def, hμ₁_true, hμ₁_false,
        ENNReal.toReal_ofReal hy_Icc.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hy_Icc.2), c]
      field_simp [hr_pos.ne']; ring
    have hcramerZ : ∀ x, cramerRate (Z 0) P₁ x =
        cramerRate id (bernoulliMeasure (1 : ℝ) 0 ⟨y, hy_Icc⟩) (x - lLo / r) := fun x ↦ by
      have hmap_bern : μ₁.map (fun b : Bool ↦ if b then (1 : ℝ) else 0) =
          bernoulliMeasure (1 : ℝ) 0 ⟨y, hy_Icc⟩ := by simp [μ₁]
      have hgZ_eq : gZ = fun b : Bool ↦ (if b then (1 : ℝ) else 0) + (lLo / r) := by
        ext b; dsimp [gZ]; ring
      rw [← cramerRate_id_map hZ0_int.aemeasurable, hmapZ 0,
        cramerRate_id_map (measurable_of_countable gZ).aemeasurable, hgZ_eq,
        cramerRate_add_const (fun b : Bool ↦ if b then (1 : ℝ) else 0) (lLo / r) x,
        ← cramerRate_id_map (measurable_of_countable _).aemeasurable, hmap_bern]
    have hν_ne : ∀ b : Bool, μ₁ {b} ≠ 0 := by
      rintro (_ | _)
      · rw [hμ₁_false]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hy1)).ne'
      · rw [hμ₁_true]; exact (ENNReal.ofReal_pos.mpr hy0).ne'
    have h0_int : (0 : ℝ) ∈ interior {x : ℝ | cramerRate (Z 0) P₁ x < ⊤} := by
      rw [mem_interior]
      refine ⟨Ioo (lLo / r) (lHi / r), fun x hx ↦ ?_, isOpen_Ioo,
        ⟨div_neg_of_neg_of_pos hlLo hr_pos, div_pos hlHi hr_pos⟩⟩
      rw [mem_ofPred_eq, hcramerZ x]
      have h1add : 1 + lLo / r = lHi / r := by
        have hr_def : r = lHi - lLo := rfl
        field_simp [hr_pos.ne']; linarith
      have hx_mem : x - lLo / r ∈ Icc (0 : ℝ) 1 :=
        ⟨by rw [sub_nonneg]; exact hx.1.le, by rw [sub_le_iff_le_add]; linarith [hx.2]⟩
      rw [cramerRate_id_bernoulliMeasure_mem_Icc (p := ⟨y, hy_Icc⟩) hy0 hy1 hx_mem,
        show bernoulliMeasure true false ⟨y, hy_Icc⟩ = μ₁ from rfl,
        TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne]
      exact ENNReal.ofReal_lt_top
    have hcramerZ0 : cramerRate (Z 0) P₁ 0 = ENNReal.ofReal (binaryKLDiv (-lLo / r) y) := by
      have hmem : -lLo / r ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (neg_nonneg.mpr hlLo.le) hr_pos.le,
          (div_le_one hr_pos).mpr (by dsimp [r]; linarith)⟩
      rw [hcramerZ 0, show (0 : ℝ) - lLo / r = -lLo / r by ring,
        cramerRate_id_bernoulliMeasure_mem_Icc (p := ⟨y, hy_Icc⟩) hy0 hy1 hmem,
        show bernoulliMeasure true false ⟨y, hy_Icc⟩ = μ₁ from rfl,
        TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, Fintype.sum_bool, binaryKLDiv_def,
        bernoulliMeasure_real_apply_of_mem_of_notMem ⟨-lLo / r, hmem⟩
          (measurableSet_singleton true) rfl (by simp),
        bernoulliMeasure_real_apply_of_notMem_of_mem ⟨-lLo / r, hmem⟩
          (measurableSet_singleton false) (by simp) rfl,
        probReal_univ, probReal_univ]
      simp [measureReal_def, hμ₁_true, hμ₁_false, ENNReal.toReal_ofReal hy_Icc.1,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hy_Icc.2)]
    let ℓ : ℝ := Real.log (1 / α) / r
    have hℓ_pos : 0 < ℓ := div_pos hlog_pos hr_pos
    have ht_lim := tendsto_inv_mul_log_prob_empiricalMean_le_div_of_cramerRate_finite
      hindepZ hidentZ hZ0_int (by rw [hZ0_mean]; exact div_pos hc_pos hr_pos) h0_int hℓ_pos.le
    rw [hcramerZ0] at ht_lim
    have hsum_rel : ∀ n : ℕ, ∀ ω,
        ∑ k ∈ Finset.range (n + 1), logIncrementReal E k ω =
          r * ∑ k ∈ Finset.range (n + 1), Z k ω := fun n ω ↦ by
      simp_rw [hlog_lin, Z, gZ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp [hr_pos.ne']; ring
    have hevent_eq : ∀ n : ℕ,
        {ω : ℕ → Bool | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Z k ω ≤
          ℓ / ((n : ℝ) + 1)} =
        {ω : ℕ → Bool | wealth E (n + 1) ω ≤ ENNReal.ofReal (1 / α)} := fun n ↦ by
      ext ω
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hw_pos : ∀ k < n + 1, 0 < E k ω := fun k _ ↦ (hE_pos_lt k ω).1
      have hw_lt : ∀ k < n + 1, E k ω < ⊤ := fun k _ ↦ (hE_pos_lt k ω).2
      have hlt_top : wealth E (n + 1) ω < ⊤ := by
        rw [wealth_def]; exact ENNReal.prod_lt_top fun k hk ↦ hw_lt k (Finset.mem_range.mp hk)
      have hpos_w : 0 < (wealth E (n + 1) ω).toReal := ENNReal.toReal_pos
        (by rw [wealth_def]
            exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ (hw_pos k (Finset.mem_range.mp hk)).ne')
        hlt_top.ne
      have hlog_w : Real.log (wealth E (n + 1) ω).toReal =
          ∑ k ∈ Finset.range (n + 1), logIncrementReal E k ω := by
        rw [← log_wealth_toReal_eq_sum hw_pos hw_lt]
        conv_rhs => rw [← ENNReal.ofReal_toReal hlt_top.ne]
        rw [ENNReal.log_ofReal_of_pos hpos_w, EReal.toReal_coe]
      have hW_iff : wealth E (n + 1) ω ≤ ENNReal.ofReal (1 / α) ↔
          ∑ k ∈ Finset.range (n + 1), logIncrementReal E k ω ≤ Real.log (1 / α) := by
        rw [← ENNReal.ofReal_toReal hlt_top.ne,
          ENNReal.ofReal_le_ofReal_iff (one_div_pos.mpr hα0).le, ← hlog_w]
        exact (Real.log_le_log_iff hpos_w (one_div_pos.mpr hα0)).symm
      have hrℓ : r * ℓ = Real.log (1 / α) := mul_div_cancel₀ _ hr_pos.ne'
      simp only [mem_ofPred_eq]
      rw [hW_iff, hsum_rel n ω, ← hrℓ, mul_le_mul_iff_right₀ hr_pos,
        div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hn1)]
    have hKL_nn : 0 ≤ binaryKLDiv (-lLo / r) y :=
      binaryKLDiv_nonneg
        ⟨div_nonneg (neg_nonneg.mpr hlLo.le) hr_pos.le,
          (div_le_one hr_pos).mpr (by dsimp [r]; linarith)⟩
        ⟨hy0, hy1⟩
    set L : ℝ := binaryKLDiv (-lLo / r) y
    have hlim_coe : (-(ENNReal.ofReal L : EReal)) = ((-L : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hKL_nn, EReal.coe_neg]
    rw [hlim_coe] at ht_lim
    have hshift : Tendsto (fun n : ℕ ↦
        -(1 / ((n + 1 : ℕ) : ℝ)) * Real.log (fixedHorizonTypeII P₁ E (n + 1) α))
        atTop (𝓝 L) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlo_lt : ((-L - ε : ℝ) : EReal) < ((-L : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by linarith)
      have hhi_lt : ((-L : ℝ) : EReal) < ((-L + ε : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by linarith)
      filter_upwards [ht_lim.eventually (Ioo_mem_nhds hlo_lt hhi_lt)] with n ⟨hgt, hlt⟩
      rw [hevent_eq n] at hgt hlt
      set Pn := P₁ {ω | wealth E (n + 1) ω ≤ ENNReal.ofReal (1 / α)}
      have hPn_ne0 : Pn ≠ 0 := by
        intro h0
        have hn_pos : (0 : EReal) < (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
          EReal.coe_pos.mpr (by positivity)
        rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos hn_pos] at hgt
        exact (EReal.bot_lt_coe _).not_ge hgt.le
      have hval_eq : (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log Pn =
          (((1 / ((n + 1 : ℕ) : ℝ)) * Real.log (fixedHorizonTypeII P₁ E (n + 1) α) : ℝ) :
            EReal) := by
        rw [ENNReal.log_pos_real hPn_ne0 (measure_ne_top _ _), ← EReal.coe_mul,
          fixedHorizonTypeII_def, measureReal_def, one_div]
        congr 2; push_cast; rfl
      rw [hval_eq, EReal.coe_lt_coe_iff] at hgt hlt
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  refine ⟨μ₀, μ₁, twoPointBddStep lLo lHi, inferInstance, inferInstance, hac_base, hE_base_le1,
    hE_bet, hloc_ac, hbdd, hdrift, fun b ↦ ?_, hmean_base, hrate_tend, hKL_tend⟩
  dsimp [twoPointBddStep]; cases b <;> simp

end BoundedSharpness

end Papers.arxiv_2609_27766
