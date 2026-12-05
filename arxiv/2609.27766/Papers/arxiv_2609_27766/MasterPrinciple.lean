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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2609_27766.Defs

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# The Master Principle, i.i.d. Product Form, Composite Alternatives, and Threshold Price

This module formalizes Sections 3.1–3.3, 6, and 7 (with deferred proofs in Appendix A.1–A.3 and
A.13) of Patrick Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail
Hypotheses* (`arXiv:2609.27766v1`):

1. **One-step conditional e-variable** (`lem:onestep`): extracting
   `P₁⁻[E_n^{-s} | ℱ_n] ≤ exp(-s c_n + ψ_n(s))` from a predictable majorant.
2. **Tilted supermartingale and master principle** (`thm:master`, `rem:onlyaggregate`,
   `rem:notevar`): the nonnegative `P₁`-test supermartingale `N_t = W_t^{-s} exp(s ∑ c_k - ∑ ψ_k)`,
   negative-moment bounds `(a)`, fixed-horizon and sequential type-II error bounds `(b)`,
   optimizing-tilt characterization `(c)` (with the right-continuity hypothesis at `0` repairing a
   boundary omission in `arXiv:2609.27766v1`; see `## Formalization Notes` in `README.md`),
   time-uniform log-wealth floor `(d)`,
   and deterministic rejection-time bound `(e)`.
3. **i.i.d. product form** (`cor:iid`): scaling identity `(t ψ)^⋆(x) = t ψ^⋆(x / t)` and
   product-form type-II error bound.
4. **Composite alternatives** (`prp:composite`): uniformity over a family `ℋ₁` of alternative
   probability measures from a uniform deterministic aggregate.
5. **The price of the threshold** (`prp:price`): supergradient bound
   `γ_t(α) ≤ α^{-s*(c)} exp(-t ψ^⋆(c))` and second-order curvature remainder.

## Main declarations

* `Papers.«arxiv-2609.27766».condLExp_rpow_neg_le` (`lem:onestep`).
* `Papers.«arxiv-2609.27766».tiltedProcess`,
  `Papers.«arxiv-2609.27766».isTestSupermartingale_tiltedProcess`,
  `Papers.«arxiv-2609.27766».master_neg_moment_bound` (`thm:master`(a)),
  `Papers.«arxiv-2609.27766».master_typeII_bound` (`thm:master`(b)),
  `Papers.«arxiv-2609.27766».master_optimising_tilt_zero`,
  `Papers.«arxiv-2609.27766».master_optimising_tilt_interior`,
  `Papers.«arxiv-2609.27766».master_optimising_tilt_boundary` (`thm:master`(c)),
  `Papers.«arxiv-2609.27766».master_time_uniform_bound` (`thm:master`(d)),
  `Papers.«arxiv-2609.27766».masterHorizon`,
  `Papers.«arxiv-2609.27766».master_rejection_time_bound` (`thm:master`(e)).
* `Papers.«arxiv-2609.27766».rateFun_const_mul`,
  `Papers.«arxiv-2609.27766».iid_typeII_bound` (`cor:iid`).
* `Papers.«arxiv-2609.27766».composite_typeII_bound_iSup`,
  `Papers.«arxiv-2609.27766».composite_typeII_bound_sSup` (`prp:composite`).
* `Papers.«arxiv-2609.27766».rateFun_supergradient`,
  `Papers.«arxiv-2609.27766».threshold_price_bound`,
  `Papers.«arxiv-2609.27766».threshold_price_taylor_loss` (`prp:price`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Elementary `ℝ≥0∞` / `EReal` exponential helpers -/

section Helpers

private lemma ereal_exp_neg_coe (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    EReal.exp (-(a : EReal)) = ENNReal.ofReal (Real.exp (-a.toReal)) := by
  have h1 : (a : EReal) = (a.toReal : EReal) := (EReal.coe_ennreal_toReal ha).symm
  rw [h1, ← EReal.coe_neg, EReal.exp_coe]

private lemma ereal_exp_coe (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    EReal.exp (a : EReal) = ENNReal.ofReal (Real.exp a.toReal) := by
  have h1 : (a : EReal) = (a.toReal : EReal) := (EReal.coe_ennreal_toReal ha).symm
  rw [h1, EReal.exp_coe]

private lemma ereal_exp_neg_add (a b : ℝ≥0∞) :
    EReal.exp (-((a + b : ℝ≥0∞) : EReal)) =
      EReal.exp (-(a : EReal)) * EReal.exp (-(b : EReal)) := by
  by_cases ha : a = ⊤
  · subst ha; simp
  by_cases hb : b = ⊤
  · subst hb; simp
  have hab : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha, hb⟩
  rw [ereal_exp_neg_coe (a + b) hab, ereal_exp_neg_coe a ha, ereal_exp_neg_coe b hb,
    ENNReal.toReal_add ha hb, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

private lemma ereal_exp_neg_mul_exp {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    EReal.exp (-(a : EReal)) * EReal.exp (a : EReal) = 1 := by
  rw [ereal_exp_neg_coe a ha, ereal_exp_coe a ha, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]

private lemma measurable_ereal_exp_neg : Measurable (fun x : ℝ≥0∞ ↦ EReal.exp (-(x : EReal))) := by
  refine Antitone.measurable fun a b hab ↦ ?_
  exact EReal.expOrderIso.monotone
    (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab))

private lemma ennreal_mul_rpow_neg {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
    (a * b) ^ (-s) = a ^ (-s) * b ^ (-s) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  have hneg : -s < 0 := neg_lt_zero.mpr hpos
  by_cases ha0 : a = 0
  · subst ha0
    have hb_ne : b ^ (-s) ≠ 0 := by
      by_cases hb0 : b = 0
      · subst hb0; simp [ENNReal.zero_rpow_of_neg hneg]
      · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hb0) hb).ne'
    rw [zero_mul, ENNReal.zero_rpow_of_neg hneg, ENNReal.top_mul hb_ne]
  by_cases hb0 : b = 0
  · subst hb0
    have ha_ne : a ^ (-s) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) ha).ne'
    rw [mul_zero, ENNReal.zero_rpow_of_neg hneg, ENNReal.mul_top ha_ne]
  exact ENNReal.mul_rpow_of_ne_zero ha0 hb0 (-s)

private lemma ennreal_rpow_neg_antitone {s : ℝ} (hs : 0 ≤ s) :
    Antitone (fun x : ℝ≥0∞ ↦ x ^ (-s)) := by
  intro a b hab
  dsimp only
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  have hneg : -s < 0 := neg_lt_zero.mpr hpos
  by_cases ha0 : a = 0
  · subst ha0; rw [ENNReal.zero_rpow_of_neg hneg]; exact le_top
  by_cases hb_top : b = ⊤
  · subst hb_top; rw [ENNReal.top_rpow_of_neg hneg]; exact zero_le (α := ℝ≥0∞)
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab hs)

private lemma probReal_le_one' {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

end Helpers

/-! ### One-step conditional e-variable (`lem:onestep`) -/

section OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **One conditional e-variable** (`lem:onestep`): under a predictable majorant `ψ`, for every
`n : ℕ` and `s ∈ [0, sMax)`,
`P₁⁻[E_n^{-s} | ℱ_n] ≤ exp(-s c_n) * exp(ψ_n(s))` `P₁`-a.s. -/
theorem condLExp_rpow_neg_le {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hEmeas : ∀ n, Measurable (E n)) (hcmeas : ∀ n, Measurable[ℱ n] (c n))
    (hψ : IsMajorant E c sMax ψ ℱ P₁) (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s)
    (hsMax : ENNReal.ofReal s < sMax) :
    P₁⁻[fun ω ↦ E n ω ^ (-s) | ℱ n] ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (Real.exp (-s * c n ω)) * EReal.exp (ψ n s ω : EReal) := by
  have hmul := anchoredCondMGF_ae_eq_mul_condLExp P₁ (hcmeas n) (hEmeas n) s
  have hbd := hψ.anchoredCondMGF_le n hs0 hsMax
  filter_upwards [hmul, hbd] with ω hEq hle
  rw [hEq] at hle
  have hmul_le := mul_le_mul_right hle (ENNReal.ofReal (Real.exp (-s * c n ω)))
  have hcancel : ENNReal.ofReal (Real.exp (-s * c n ω)) *
      ENNReal.ofReal (Real.exp (s * c n ω)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have h0 : -s * c n ω + s * c n ω = 0 := by ring
    rw [h0, Real.exp_zero, ENNReal.ofReal_one]
  rwa [← mul_assoc, hcancel, one_mul] at hmul_le

end OneStep

/-! ### Tilted supermartingale and master principle (`thm:master`) -/

section MasterPrinciple

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The tilted process (`eq:tilted`) at tilt `s`:
`N_t = W_t^{-s} * exp(s ∑_{k < t} c_k) * exp(-(∑_{k < t} ψ_k(s)))`. -/
noncomputable def tiltedProcess (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (ψ : ℕ → ℝ → Ω → ℝ≥0∞)
    (s : ℝ) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  wealth E t ω ^ (-s) *
    ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
    EReal.exp (-((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal))

/-- Definitional unfolding of `tiltedProcess`. -/
theorem tiltedProcess_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (ψ : ℕ → ℝ → Ω → ℝ≥0∞)
    (s : ℝ) (t : ℕ) (ω : Ω) :
    tiltedProcess E c ψ s t ω =
      wealth E t ω ^ (-s) *
        ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
        EReal.exp (-((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal)) := by
  rfl

/-- At `t = 0`, `tiltedProcess` equals `1`. -/
@[simp]
theorem tiltedProcess_zero (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (ψ : ℕ → ℝ → Ω → ℝ≥0∞)
    (s : ℝ) (ω : Ω) :
    tiltedProcess E c ψ s 0 ω = 1 := by
  simp [tiltedProcess_def]

/-- `tiltedProcess E c ψ s t` is `ℱ t`-measurable. -/
theorem measurable_tiltedProcess {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω}
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hc : ∀ n, Measurable[ℱ n] (c n))
    (hψ : IsMajorant E c sMax ψ ℱ P₁) {s : ℝ} (hs0 : 0 ≤ s)
    (hsMax : ENNReal.ofReal s < sMax) (t : ℕ) :
    Measurable[ℱ t] (tiltedProcess E c ψ s t) := by
  have hψ_meas := (isMajorant_iff.mp hψ).2.1
  have h1 : Measurable[ℱ t] (fun ω ↦ wealth E t ω ^ (-s)) :=
    (measurable_wealth hE t).pow_const (-s)
  have h2 : Measurable[ℱ t]
      (fun ω ↦ ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω))) := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
    refine Finset.measurable_sum (Finset.range t) fun k hk ↦ ?_
    exact (hc k).mono (ℱ.mono (le_of_lt (Finset.mem_range.mp hk))) le_rfl
  have h3 : Measurable[ℱ t]
      (fun ω ↦ EReal.exp (-((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal))) := by
    refine measurable_ereal_exp_neg.comp ?_
    refine Finset.measurable_sum (Finset.range t) fun k hk ↦ ?_
    exact (hψ_meas k s hs0 hsMax).mono (ℱ.mono (le_of_lt (Finset.mem_range.mp hk))) le_rfl
  exact (h1.mul h2).mul h3

/-- One-step recursion for `tiltedProcess` whenever `wealth E t ω < ⊤` and `E t ω < ⊤`. -/
theorem tiltedProcess_succ_of_lt_top {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {s : ℝ} (hs0 : 0 ≤ s) {t : ℕ} {ω : Ω}
    (hW : wealth E t ω < ⊤) (hE : E t ω < ⊤) :
    tiltedProcess E c ψ s (t + 1) ω =
      tiltedProcess E c ψ s t ω *
        ENNReal.ofReal (Real.exp (s * c t ω)) *
        EReal.exp (-(ψ t s ω : EReal)) *
        E t ω ^ (-s) := by
  rw [tiltedProcess_def, tiltedProcess_def, wealth_succ,
    ennreal_mul_rpow_neg hW.ne hE.ne hs0, Finset.sum_range_succ, Finset.sum_range_succ,
    mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), ereal_exp_neg_add]
  ring

/-- Conditional supermartingale step for `tiltedProcess` under `P₁` (Step 0 of `thm:master`). -/
theorem condLExp_tiltedProcess_succ_le {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    {s : ℝ} (hs0 : 0 ≤ s) (hsMax : ENNReal.ofReal s < sMax) (t : ℕ) :
    P₁⁻[tiltedProcess E c ψ s (t + 1) | ℱ t] ≤ᵐ[P₁] tiltedProcess E c ψ s t := by
  have hEmeas : ∀ n, Measurable (E n) := fun n ↦ (hE n).mono (ℱ.le (n + 1)) le_rfl
  have hψ_meas := (isMajorant_iff.mp hψ).2.1
  have hW_lt : ∀ᵐ ω ∂P₁, wealth E t ω < ⊤ := by
    have hall : ∀ᵐ ω ∂P₁, ∀ k ∈ Finset.range t, E k ω < ⊤ :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hE_lt k
    filter_upwards [hall] with ω hω
    rw [wealth_def]
    exact ENNReal.prod_lt_top fun k hk ↦ hω k hk
  let G : Ω → ℝ≥0∞ := fun ω ↦
    tiltedProcess E c ψ s t ω * ENNReal.ofReal (Real.exp (s * c t ω)) *
      EReal.exp (-(ψ t s ω : EReal))
  have hGmeas : Measurable[ℱ t] G :=
    ((measurable_tiltedProcess hE hc hψ hs0 hsMax t).mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hc t))))).mul
      (measurable_ereal_exp_neg.comp (hψ_meas t s hs0 hsMax))
  have hrec : tiltedProcess E c ψ s (t + 1) =ᵐ[P₁] fun ω ↦ G ω * E t ω ^ (-s) := by
    filter_upwards [hW_lt, hE_lt t] with ω hW hEt
    exact tiltedProcess_succ_of_lt_top hs0 hW hEt
  have hcongr : P₁⁻[tiltedProcess E c ψ s (t + 1) | ℱ t] =ᵐ[P₁]
      P₁⁻[fun ω ↦ G ω * E t ω ^ (-s) | ℱ t] :=
    condLExp_congr_ae hrec
  have hmul : P₁⁻[fun ω ↦ G ω * E t ω ^ (-s) | ℱ t] =ᵐ[P₁]
      fun ω ↦ G ω * P₁⁻[fun ω' ↦ E t ω' ^ (-s) | ℱ t] ω :=
    TauCeti.MeasureTheory.condLExp_mul_of_measurable_left (ℱ.le t) hGmeas
      ((hEmeas t).pow_const (-s)).aemeasurable
  have honestep := condLExp_rpow_neg_le hEmeas hc hψ t hs0 hsMax
  filter_upwards [hcongr, hmul, honestep] with ω h1 h2 h3
  rw [h1, h2]
  dsimp only [G]
  by_cases htop : ψ t s ω = ⊤
  · simp [htop]
  · calc
      tiltedProcess E c ψ s t ω * ENNReal.ofReal (Real.exp (s * c t ω)) *
          EReal.exp (-(ψ t s ω : EReal)) * P₁⁻[fun ω' ↦ E t ω' ^ (-s) | ℱ t] ω
          ≤ tiltedProcess E c ψ s t ω * ENNReal.ofReal (Real.exp (s * c t ω)) *
              EReal.exp (-(ψ t s ω : EReal)) *
              (ENNReal.ofReal (Real.exp (-s * c t ω)) * EReal.exp (ψ t s ω : EReal)) :=
            mul_le_mul_right h3 _
      _ = tiltedProcess E c ψ s t ω *
            (ENNReal.ofReal (Real.exp (s * c t ω)) * ENNReal.ofReal (Real.exp (-s * c t ω))) *
            (EReal.exp (-(ψ t s ω : EReal)) * EReal.exp (ψ t s ω : EReal)) := by ring
      _ = tiltedProcess E c ψ s t ω := by
            have hcexp : ENNReal.ofReal (Real.exp (s * c t ω)) *
                ENNReal.ofReal (Real.exp (-s * c t ω)) = 1 := by
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
              have h0 : s * c t ω + -s * c t ω = 0 := by ring
              rw [h0, Real.exp_zero, ENNReal.ofReal_one]
            rw [hcexp, ereal_exp_neg_mul_exp htop, mul_one, mul_one]

/-- The tilted process has `P₁`-lintegral at most `1` at every horizon `t`. -/
theorem lintegral_tiltedProcess_le_one {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    {s : ℝ} (hs0 : 0 ≤ s) (hsMax : ENNReal.ofReal s < sMax) (t : ℕ) :
    ∫⁻ ω, tiltedProcess E c ψ s t ω ∂P₁ ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      ∫⁻ ω, tiltedProcess E c ψ s (t + 1) ω ∂P₁
          = ∫⁻ ω, P₁⁻[tiltedProcess E c ψ s (t + 1) | ℱ t] ω ∂P₁ :=
            (lintegral_condLExp (hm := ℱ.le t) P₁ _).symm
      _ ≤ ∫⁻ ω, tiltedProcess E c ψ s t ω ∂P₁ :=
            lintegral_mono_ae (condLExp_tiltedProcess_succ_le hE hE_lt hc hψ hs0 hsMax t)
      _ ≤ 1 := ih

/-- The tilted process is finite `P₁`-a.s. at every horizon `t`. -/
theorem tiltedProcess_ae_lt_top {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    {s : ℝ} (hs0 : 0 ≤ s) (hsMax : ENNReal.ofReal s < sMax) (t : ℕ) :
    ∀ᵐ ω ∂P₁, tiltedProcess E c ψ s t ω < ⊤ :=
  ae_lt_top'
    ((measurable_tiltedProcess hE hc hψ hs0 hsMax t).mono (ℱ.le t) le_rfl).aemeasurable
    ((lintegral_tiltedProcess_le_one hE hE_lt hc hψ hs0 hsMax t).trans_lt ENNReal.one_lt_top).ne

/-- Step 0 of `thm:master`: the real-valued tilted process `(tiltedProcess E c ψ s t ·).toReal`
is a `P₁`-test supermartingale. -/
theorem isTestSupermartingale_tiltedProcess {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    {s : ℝ} (hs0 : 0 ≤ s) (hsMax : ENNReal.ofReal s < sMax) :
    IsTestSupermartingale (fun t ω ↦ (tiltedProcess E c ψ s t ω).toReal) ℱ P₁ := by
  rw [isTestSupermartingale_iff]
  have hmeas := fun t ↦ measurable_tiltedProcess hE hc hψ hs0 hsMax t
  have hadp : StronglyAdapted ℱ (fun t ω ↦ (tiltedProcess E c ψ s t ω).toReal) := fun t ↦
    (ENNReal.measurable_toReal.comp (hmeas t)).stronglyMeasurable
  have hlt := fun t ↦ tiltedProcess_ae_lt_top hE hE_lt hc hψ hs0 hsMax t
  have hlint := fun t ↦ lintegral_tiltedProcess_le_one hE hE_lt hc hψ hs0 hsMax t
  have hint : ∀ t, Integrable (fun ω ↦ (tiltedProcess E c ψ s t ω).toReal) P₁ := fun t ↦
    integrable_toReal_of_lintegral_ne_top
      ((hmeas t).mono (ℱ.le t) le_rfl).aemeasurable
      ((hlint t).trans_lt ENNReal.one_lt_top).ne
  have hsuper : Supermartingale (fun t ω ↦ (tiltedProcess E c ψ s t ω).toReal) ℱ P₁ := by
    refine supermartingale_of_setIntegral_succ_le hadp hint fun t A hA ↦ ?_
    have h1 := setLIntegral_condLExp (hm := ℱ.le t) P₁ (tiltedProcess E c ψ s (t + 1)) hA
    have hle : ∫⁻ ω in A, tiltedProcess E c ψ s (t + 1) ω ∂P₁ ≤
        ∫⁻ ω in A, tiltedProcess E c ψ s t ω ∂P₁ := by
      rw [← h1]
      exact setLIntegral_mono_ae' (ℱ.le t A hA)
        ((condLExp_tiltedProcess_succ_le hE hE_lt hc hψ hs0 hsMax t).mono fun _ h _ ↦ h)
    have hfin : ∫⁻ ω in A, tiltedProcess E c ψ s t ω ∂P₁ ≠ ⊤ :=
      ((setLIntegral_le_lintegral A _).trans (hlint t) |>.trans_lt ENNReal.one_lt_top).ne
    have hto := ENNReal.toReal_mono hfin hle
    rwa [← integral_toReal ((hmeas (t + 1)).mono (ℱ.le (t + 1)) le_rfl).aemeasurable
          (ae_restrict_of_ae (hlt (t + 1))),
        ← integral_toReal ((hmeas t).mono (ℱ.le t) le_rfl).aemeasurable
          (ae_restrict_of_ae (hlt t))] at hto
  refine ⟨hsuper, fun t ↦ ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  simp

private lemma combined_aggregate_step {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞} {t : ℕ} {s : ℝ} {ω : Ω}
    (hΨtop : Ψ t s ≠ ⊤)
    (hω : ENNReal.ofReal (Real.exp (s * C t)) *
        EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal) ≤
      ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
        EReal.exp (Ψ t s : EReal)) :
    wealth E t ω ^ (-s) *
      (ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal))) ≤
      tiltedProcess E c ψ s t ω := by
  have hsum_ne_top : (∑ k ∈ Finset.range t, ψ k s ω) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.exp_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hω
    have hrhs_lt : ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
        EReal.exp (Ψ t s : EReal) < ⊤ := by
      rw [ereal_exp_coe (Ψ t s) hΨtop]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact hrhs_lt.not_ge (top_le_iff.mpr (top_le_iff.mp hω))
  have hmul := mul_le_mul_right hω
    (EReal.exp (-(Ψ t s : EReal)) *
      EReal.exp (-((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal)))
  have h1 : EReal.exp (-(Ψ t s : EReal)) *
      EReal.exp (-((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal)) *
      (ENNReal.ofReal (Real.exp (s * C t)) *
        EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal)) =
      ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal)) := by
    calc
      _ = ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal)) *
            (EReal.exp (-((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal)) *
              EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal)) := by ring
      _ = _ := by rw [ereal_exp_neg_mul_exp hsum_ne_top, mul_one]
  have h2 : EReal.exp (-(Ψ t s : EReal)) *
      EReal.exp (-((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal)) *
      (ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
        EReal.exp (Ψ t s : EReal)) =
      ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
        EReal.exp (-((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal)) := by
    calc
      _ = ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
            EReal.exp (-((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal)) *
            (EReal.exp (-(Ψ t s : EReal)) * EReal.exp (Ψ t s : EReal)) := by ring
      _ = _ := by rw [ereal_exp_neg_mul_exp hΨtop, mul_one]
  rw [h1, h2] at hmul
  rw [tiltedProcess_def, mul_assoc]
  exact mul_le_mul_right hmul (wealth E t ω ^ (-s))

/-- **Master principle (a) — negative moments of the wealth** (`thm:master`(a), `rem:onlyaggregate`,
`rem:notevar`): under a predictable majorant and a combined deterministic aggregate
`(C_t, Ψ^{(t)})`, for every `t : ℕ` and `s ∈ [0, sMax)`,
`∫⁻ ω, W_t^{-s} ∂P₁ ≤ exp(-s C_t) * exp(Ψ^{(t)}(s))`. -/
theorem master_neg_moment_bound_of_combined {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsCombinedAggregate c sMax ψ C Ψ P₁)
    (t : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsMax : ENNReal.ofReal s < sMax) :
    ∫⁻ ω, wealth E t ω ^ (-s) ∂P₁ ≤
      ENNReal.ofReal (Real.exp (-s * C t)) * EReal.exp (Ψ t s : EReal) := by
  by_cases hΨtop : Ψ t s = ⊤
  · have hpos : ENNReal.ofReal (Real.exp (-s * C t)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [hΨtop, EReal.coe_ennreal_top, EReal.exp_top, ENNReal.mul_top hpos]
    exact le_top
  have hcomb := (isCombinedAggregate_iff.mp hagg).2.2.2 t s hs0 hsMax
  have hpoint : ∀ᵐ ω ∂P₁,
      wealth E t ω ^ (-s) *
        (ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal))) ≤
        tiltedProcess E c ψ s t ω := by
    filter_upwards [hcomb] with ω hω
    exact combined_aggregate_step hΨtop hω
  have hint_le :
      (ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal))) *
        ∫⁻ ω, wealth E t ω ^ (-s) ∂P₁ ≤ 1 := by
    calc
      (ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal))) *
          ∫⁻ ω, wealth E t ω ^ (-s) ∂P₁
          = ∫⁻ ω, (ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal))) *
              wealth E t ω ^ (-s) ∂P₁ :=
            (lintegral_const_mul _
              (((measurable_wealth hE t).mono (ℱ.le t) le_rfl).pow_const (-s))).symm
      _ = ∫⁻ ω, wealth E t ω ^ (-s) *
              (ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal))) ∂P₁ := by
            congr 1 with ω; ring
      _ ≤ ∫⁻ ω, tiltedProcess E c ψ s t ω ∂P₁ := lintegral_mono_ae hpoint
      _ ≤ 1 := lintegral_tiltedProcess_le_one hE hE_lt hc hψ hs0 hsMax t
  have hmul_out := mul_le_mul_right hint_le
    (ENNReal.ofReal (Real.exp (-s * C t)) * EReal.exp (Ψ t s : EReal))
  have hcancel : (ENNReal.ofReal (Real.exp (-s * C t)) * EReal.exp (Ψ t s : EReal)) *
      (ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal))) = 1 := by
    calc
      _ = (ENNReal.ofReal (Real.exp (-s * C t)) * ENNReal.ofReal (Real.exp (s * C t))) *
            (EReal.exp (-(Ψ t s : EReal)) * EReal.exp (Ψ t s : EReal)) := by ring
      _ = 1 := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
              show -s * C t + s * C t = 0 by ring, Real.exp_zero, ENNReal.ofReal_one,
              ereal_exp_neg_mul_exp hΨtop, mul_one]
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul_out
  exact hmul_out

/-- **Master principle (a)** (`thm:master`(a)) stated directly for a betting sequence under local
absolute continuity and a separated deterministic aggregate (`def:main`). -/
theorem master_neg_moment_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hE : IsBettingSequence E ℱ P₀) (hac : IsLocallyAbsCont P₁ P₀ ℱ)
    (hc : IsDriftCertificate E c ℱ P₁) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsAggregate c sMax ψ C Ψ P₁)
    (t : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsMax : ENNReal.ofReal s < sMax) :
    ∫⁻ ω, wealth E t ω ^ (-s) ∂P₁ ≤
      ENNReal.ofReal (Real.exp (-s * C t)) * EReal.exp (Ψ t s : EReal) :=
  master_neg_moment_bound_of_combined hE.measurable_step (fun n ↦ hE.ae_lt_top_alt hac n)
    hc.measurable_pred hψ hagg.isCombinedAggregate t hs0 hsMax

/-- **Master principle (b) — fixed-horizon and sequential type-II error bounds**
(`thm:master`(b), `rem:onlyaggregate`, `rem:notevar`): under a predictable majorant and a combined
deterministic aggregate, for every `t : ℕ` and `α ∈ (0, 1)`,
`sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ≤ exp(-(Ψ^{(t)})^⋆(Δ_t))`. -/
theorem master_typeII_bound_of_combined {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsCombinedAggregate c sMax ψ C Ψ P₁)
    (t : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ expNegRate (rateFun sMax (Ψ t) (deviation C α t)) := by
  refine ⟨sequentialTypeII_le_fixedHorizonTypeII P₁ E t hα0 hα1, ?_⟩
  by_cases hC : C t ≤ Real.log (1 / α)
  · have hΔ : deviation C α t = 0 := by rw [deviation_def, max_eq_right (sub_nonpos.mpr hC)]
    rw [hΔ, rateFun_zero, expNegRate_zero, fixedHorizonTypeII_def]
    exact probReal_le_one' _
  push Not at hC
  have hΔ : deviation C α t = C t - Real.log (1 / α) := by
    rw [deviation_def, max_eq_left (sub_nonneg.mpr hC.le)]
  set A : Set Ω := {ω | wealth E t ω ≤ ENNReal.ofReal (1 / α)}
  have hγ : fixedHorizonTypeII P₁ E t α = P₁.real A := fixedHorizonTypeII_def P₁ E t α
  rw [hγ]
  by_cases hA0 : P₁ A = 0
  · rw [measureReal_def, hA0, ENNReal.toReal_zero]
    exact expNegRate_nonneg _
  have hApos : 0 < P₁.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hA0 (measure_ne_top P₁ A)
  have hAle1 : P₁.real A ≤ 1 := probReal_le_one' A
  have hlog_nn : 0 ≤ -Real.log (P₁.real A) := neg_nonneg.mpr (Real.log_nonpos hApos.le hAle1)
  have hrate_le : rateFun sMax (Ψ t) (deviation C α t) ≤
      ENNReal.ofReal (-Real.log (P₁.real A)) := by
    refine rateFun_le fun s hs0 hsMax hfin ↦ ?_
    have hsub : A ⊆
        {ω | ENNReal.ofReal (Real.exp (-s * Real.log (1 / α))) ≤ wealth E t ω ^ (-s)} := by
      intro ω hω
      have h1 : ENNReal.ofReal (1 / α) ^ (-s) =
          ENNReal.ofReal (Real.exp (-s * Real.log (1 / α))) := by
        have hpos : 0 < 1 / α := one_div_pos.mpr hα0
        rw [ENNReal.ofReal_rpow_of_pos hpos, Real.rpow_def_of_pos hpos,
          mul_comm (Real.log (1 / α))]
      rw [← h1]
      exact ennreal_rpow_neg_antitone hs0 hω
    have hmarkov : ENNReal.ofReal (Real.exp (-s * Real.log (1 / α))) * P₁ A ≤
        ∫⁻ ω, wealth E t ω ^ (-s) ∂P₁ := by
      calc
        ENNReal.ofReal (Real.exp (-s * Real.log (1 / α))) * P₁ A
            ≤ ENNReal.ofReal (Real.exp (-s * Real.log (1 / α))) *
                P₁ {ω | ENNReal.ofReal (Real.exp (-s * Real.log (1 / α))) ≤ wealth E t ω ^ (-s)} :=
              mul_le_mul_right (measure_mono hsub) _
        _ ≤ ∫⁻ ω, wealth E t ω ^ (-s) ∂P₁ :=
              mul_meas_ge_le_lintegral₀
                (((measurable_wealth hE t).mono (ℱ.le t) le_rfl).pow_const (-s)).aemeasurable _
    have hmom := master_neg_moment_bound_of_combined hE hE_lt hc hψ hagg t hs0 hsMax
    have hcomb_ineq := hmarkov.trans hmom
    rw [ereal_exp_coe (Ψ t s) hfin, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add] at hcomb_ineq
    have htoReal : Real.exp (-s * Real.log (1 / α)) * P₁.real A ≤
        Real.exp (-s * C t + (Ψ t s).toReal) := by
      have hne : ENNReal.ofReal (Real.exp (-s * Real.log (1 / α))) * P₁ A ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ A)
      have htr := (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr hcomb_ineq
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def] at htr
    have hPA_le : P₁.real A ≤ Real.exp (-(s * deviation C α t - (Ψ t s).toReal)) := by
      have hpos := Real.exp_pos (-s * Real.log (1 / α))
      calc
        P₁.real A ≤ Real.exp (-s * C t + (Ψ t s).toReal) / Real.exp (-s * Real.log (1 / α)) :=
          (le_div_iff₀' hpos).mpr htoReal
        _ = Real.exp (-(s * deviation C α t - (Ψ t s).toReal)) := by
          rw [← Real.exp_sub, hΔ]; congr 1; ring
    have hlog_le : Real.log (P₁.real A) ≤ -(s * deviation C α t - (Ψ t s).toReal) := by
      calc
        Real.log (P₁.real A) ≤ Real.log (Real.exp (-(s * deviation C α t - (Ψ t s).toReal))) :=
          Real.log_le_log hApos hPA_le
        _ = -(s * deviation C α t - (Ψ t s).toReal) := Real.log_exp _
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    P₁.real A = Real.exp (-(-Real.log (P₁.real A))) := by rw [neg_neg, Real.exp_log hApos]
    _ = expNegRate (ENNReal.ofReal (-Real.log (P₁.real A))) := (expNegRate_ofReal hlog_nn).symm
    _ ≤ expNegRate (rateFun sMax (Ψ t) (deviation C α t)) := expNegRate_antitone hrate_le

/-- **Master principle (b)** (`thm:master`(b)) stated directly under `def:main`. -/
theorem master_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hE : IsBettingSequence E ℱ P₀) (hac : IsLocallyAbsCont P₁ P₀ ℱ)
    (hc : IsDriftCertificate E c ℱ P₁) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsAggregate c sMax ψ C Ψ P₁)
    (t : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ expNegRate (rateFun sMax (Ψ t) (deviation C α t)) :=
  master_typeII_bound_of_combined hE.measurable_step (fun n ↦ hE.ae_lt_top_alt hac n)
    hc.measurable_pred hψ hagg.isCombinedAggregate t hα0 hα1

/-- **Master principle (c), trivial branch** (`thm:master`(c)): if `Ψ` is right-continuous
at `0` with `Ψ 0 = 0`, differentiable and strictly convex on `(0, sMax)`, and
`Δ ≤ lim_{s↓0} Ψ'(s)`, then `rateFun sMax Ψ Δ = 0` (attained at `s = 0`).
Note: right-continuity at `0` repairs a boundary omission in `arXiv:2609.27766v1` (see
`## Formalization Notes` in `README.md`). -/
theorem master_optimising_tilt_zero {sMax : ℝ≥0∞} {Ψ : ℝ → ℝ≥0∞} {d0 Δ : ℝ}
    (h0 : Ψ 0 = 0)
    (hcont0 : ContinuousWithinAt (fun s ↦ (Ψ s).toReal) (Ici 0) 0)
    (hdiff : ∀ s, 0 < s → ENNReal.ofReal s < sMax →
      DifferentiableAt ℝ (fun u ↦ (Ψ u).toReal) s)
    (hconv : StrictConvexOn ℝ {s : ℝ | 0 < s ∧ ENNReal.ofReal s < sMax}
      (fun u ↦ (Ψ u).toReal))
    (hlim : Tendsto (deriv (fun u ↦ (Ψ u).toReal)) (𝓝[>] 0) (𝓝 d0))
    (hΔ : Δ ≤ d0) :
    rateFun sMax Ψ Δ = 0 := by
  let φ : ℝ → ℝ := fun u ↦ (Ψ u).toReal
  have hmono : StrictMonoOn (deriv φ) {s : ℝ | 0 < s ∧ ENNReal.ofReal s < sMax} :=
    hconv.strictMonoOn_deriv fun s hs ↦ hdiff s hs.1 hs.2
  have hd0_le : ∀ s, 0 < s → ENNReal.ofReal s < sMax → d0 ≤ deriv φ s := by
    intro s hs0 hsMax'
    have hne : (𝓝[>] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by simp)
    have hEv : ∀ᶠ u in 𝓝[>] (0 : ℝ), deriv φ u ≤ deriv φ s := by
      filter_upwards [Ioo_mem_nhdsGT hs0] with u hu
      have huMax : ENNReal.ofReal u < sMax :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2.le) hsMax'
      exact (hmono ⟨hu.1, huMax⟩ ⟨hs0, hsMax'⟩ hu.2).le
    exact le_of_tendsto hlim hEv
  refine le_antisymm (rateFun_le fun s hs0 hsMax' _ ↦ ?_) (zero_le (α := ℝ≥0∞))
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp [h0]
  have hcont_Icc : ContinuousOn (fun u ↦ u * Δ - φ u) (Icc 0 s) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · exact ((continuous_id.mul continuous_const).continuousWithinAt.sub hcont0).mono
        fun x hx ↦ hx.1
    · have huMax : ENNReal.ofReal u < sMax :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) hsMax'
      exact ((continuous_id.mul continuous_const).continuousAt.sub
        (hdiff u hu_pos huMax).continuousAt).continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ (fun u ↦ u * Δ - φ u) (Ioo 0 s) := fun u hu ↦ by
    have huMax : ENNReal.ofReal u < sMax :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2.le) hsMax'
    exact ((differentiableAt_id.mul (differentiableAt_const Δ)).sub
      (hdiff u hu.1 huMax)).differentiableWithinAt
  obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (fun u ↦ u * Δ - φ u) hs_pos hcont_Icc hdiff_Ioo
  have hξMax : ENNReal.ofReal ξ < sMax :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hξ.2.le) hsMax'
  have hderiv : deriv (fun u ↦ u * Δ - φ u) ξ = Δ - deriv φ ξ := by
    have h1 : HasDerivAt (fun u ↦ u * Δ) (1 * Δ) ξ := (hasDerivAt_id ξ).mul_const Δ
    have h2 : HasDerivAt φ (deriv φ ξ) ξ := (hdiff ξ hξ.1 hξMax).hasDerivAt
    simpa [one_mul] using (h1.fun_sub h2).deriv
  have hnonpos : Δ - deriv φ ξ ≤ 0 := sub_nonpos.mpr (hΔ.trans (hd0_le ξ hξ.1 hξMax))
  have hslope : (s * Δ - φ s - (0 * Δ - φ 0)) / (s - 0) ≤ 0 := by
    rw [← hEq, hderiv]; exact hnonpos
  have hφ0 : φ 0 = 0 := by simp [φ, h0]
  rw [hφ0, zero_mul, sub_zero, sub_zero, sub_zero] at hslope
  have hval : s * Δ - φ s ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hslope hs_pos.le
    rwa [div_mul_cancel₀ _ hs_pos.ne'] at this
  exact ENNReal.ofReal_eq_zero.mpr hval |>.le

/-- **Master principle (c), interior critical point** (`thm:master`(c), `eq:sstar`): if `Ψ` is
finite, right-continuous at `0` with `Ψ 0 = 0`, differentiable and strictly convex on `(0, sMax)`,
and `sStar ∈ (0, sMax)` satisfies `Ψ'(sStar) = Δ`, then `sStar` is the unique critical point in
`(0, sMax)` and uniquely attains `rateFun sMax Ψ Δ = ENNReal.ofReal (sStar * Δ - (Ψ sStar).toReal)`
with strictly positive value. -/
theorem master_optimising_tilt_interior {sMax : ℝ≥0∞} {Ψ : ℝ → ℝ≥0∞} {Δ sStar : ℝ}
    (h0 : Ψ 0 = 0)
    (hfin : ∀ s, 0 ≤ s → ENNReal.ofReal s < sMax → Ψ s ≠ ⊤)
    (hcont0 : ContinuousWithinAt (fun s ↦ (Ψ s).toReal) (Ici 0) 0)
    (hdiff : ∀ s, 0 < s → ENNReal.ofReal s < sMax →
      DifferentiableAt ℝ (fun u ↦ (Ψ u).toReal) s)
    (hconv : StrictConvexOn ℝ {s : ℝ | 0 < s ∧ ENNReal.ofReal s < sMax}
      (fun u ↦ (Ψ u).toReal))
    (hsStar0 : 0 < sStar) (hsStarMax : ENNReal.ofReal sStar < sMax)
    (hcrit : deriv (fun u ↦ (Ψ u).toReal) sStar = Δ) :
    (∀ s, 0 < s → ENNReal.ofReal s < sMax →
      deriv (fun u ↦ (Ψ u).toReal) s = Δ → s = sStar) ∧
    (∀ s, 0 ≤ s → ENNReal.ofReal s < sMax → s ≠ sStar →
      s * Δ - (Ψ s).toReal < sStar * Δ - (Ψ sStar).toReal) ∧
    0 < sStar * Δ - (Ψ sStar).toReal ∧
    rateFun sMax Ψ Δ = ENNReal.ofReal (sStar * Δ - (Ψ sStar).toReal) := by
  let φ : ℝ → ℝ := fun u ↦ (Ψ u).toReal
  let g : ℝ → ℝ := fun u ↦ u * Δ - φ u
  have hmono : StrictMonoOn (deriv φ) {s : ℝ | 0 < s ∧ ENNReal.ofReal s < sMax} :=
    hconv.strictMonoOn_deriv fun s hs ↦ hdiff s hs.1 hs.2
  have huniq : ∀ s, 0 < s → ENNReal.ofReal s < sMax → deriv φ s = Δ → s = sStar := by
    intro s hs0 hsMax hds
    rcases lt_trichotomy s sStar with hlt | rfl | hgt
    · exact absurd (hds.trans hcrit.symm)
        (ne_of_lt (hmono ⟨hs0, hsMax⟩ ⟨hsStar0, hsStarMax⟩ hlt))
    · rfl
    · exact absurd (hcrit.trans hds.symm)
        (ne_of_lt (hmono ⟨hsStar0, hsStarMax⟩ ⟨hs0, hsMax⟩ hgt))
  have hstrict : ∀ s, 0 ≤ s → ENNReal.ofReal s < sMax → s ≠ sStar → g s < g sStar := by
    intro s hs0 hsMax hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn g (Icc s sStar) := by
        intro u hu
        rcases eq_or_lt_of_le (hs0.trans hu.1) with h0u | hu_pos
        · have hu0 : u = 0 := h0u.symm
          subst hu0
          exact ((continuous_id.mul continuous_const).continuousWithinAt.sub hcont0).mono
            fun x hx ↦ hs0.trans hx.1
        · have huMax : ENNReal.ofReal u < sMax :=
            lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) hsStarMax
          exact ((continuous_id.mul continuous_const).continuousAt.sub
            (hdiff u hu_pos huMax).continuousAt).continuousWithinAt
      have hdiff_on : DifferentiableOn ℝ g (Ioo s sStar) := fun u hu ↦ by
        have hu_pos : 0 < u := lt_of_le_of_lt hs0 hu.1
        have huMax : ENNReal.ofReal u < sMax :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2.le) hsStarMax
        exact ((differentiableAt_id.mul (differentiableAt_const Δ)).sub
          (hdiff u hu_pos huMax)).differentiableWithinAt
      obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope g hlt hcont hdiff_on
      have hξ_pos : 0 < ξ := lt_of_le_of_lt hs0 hξ.1
      have hξMax : ENNReal.ofReal ξ < sMax :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hξ.2.le) hsStarMax
      have hdg : deriv g ξ = Δ - deriv φ ξ := by
        have h1 : HasDerivAt (fun u ↦ u * Δ) (1 * Δ) ξ := (hasDerivAt_id ξ).mul_const Δ
        simpa [one_mul] using (h1.fun_sub (hdiff ξ hξ_pos hξMax).hasDerivAt).deriv
      have hpos_d : 0 < Δ - deriv φ ξ := by
        rw [← hcrit]; exact sub_pos.mpr (hmono ⟨hξ_pos, hξMax⟩ ⟨hsStar0, hsStarMax⟩ hξ.2)
      have hslope_pos : 0 < (g sStar - g s) / (sStar - s) := by rwa [← hEq, hdg]
      have hdiff_pos := mul_pos hslope_pos (sub_pos.mpr hlt)
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hdiff_pos
      linarith
    · have hcont : ContinuousOn g (Icc sStar s) := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hsStar0 hu.1
        have huMax : ENNReal.ofReal u < sMax :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) hsMax
        exact ((continuous_id.mul continuous_const).continuousAt.sub
          (hdiff u hu_pos huMax).continuousAt).continuousWithinAt
      have hdiff_on : DifferentiableOn ℝ g (Ioo sStar s) := fun u hu ↦ by
        have hu_pos : 0 < u := hsStar0.trans hu.1
        have huMax : ENNReal.ofReal u < sMax :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2.le) hsMax
        exact ((differentiableAt_id.mul (differentiableAt_const Δ)).sub
          (hdiff u hu_pos huMax)).differentiableWithinAt
      obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope g hgt hcont hdiff_on
      have hξ_pos : 0 < ξ := hsStar0.trans hξ.1
      have hξMax : ENNReal.ofReal ξ < sMax :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hξ.2.le) hsMax
      have hdg : deriv g ξ = Δ - deriv φ ξ := by
        have h1 : HasDerivAt (fun u ↦ u * Δ) (1 * Δ) ξ := (hasDerivAt_id ξ).mul_const Δ
        simpa [one_mul] using (h1.fun_sub (hdiff ξ hξ_pos hξMax).hasDerivAt).deriv
      have hneg_d : Δ - deriv φ ξ < 0 := by
        rw [← hcrit]; exact sub_neg.mpr (hmono ⟨hsStar0, hsStarMax⟩ ⟨hξ_pos, hξMax⟩ hξ.1)
      have hslope_neg : (g s - g sStar) / (s - sStar) < 0 := by rwa [← hEq, hdg]
      have hdiff_neg := mul_neg_of_neg_of_pos hslope_neg (sub_pos.mpr hgt)
      rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hdiff_neg
      linarith
  have hsMax_pos : 0 < sMax := lt_of_le_of_lt (zero_le (α := ℝ≥0∞)) hsStarMax
  have hval_pos : 0 < g sStar := by
    have h0lt := hstrict 0 le_rfl (by simpa using hsMax_pos) hsStar0.ne
    simpa [g, φ, h0] using h0lt
  refine ⟨huniq, hstrict, hval_pos, le_antisymm ?_
    (le_rateFun hsStar0.le hsStarMax (hfin sStar hsStar0.le hsStarMax))⟩
  refine rateFun_le fun s hs0 hsMax _ ↦ ?_
  by_cases hEq : s = sStar
  · subst hEq; exact le_rfl
  · exact ENNReal.ofReal_le_ofReal (hstrict s hs0 hsMax hEq).le

/-- **Master principle (c), boundary branch** (`thm:master`(c)): when `Ψ'(s) < Δ` throughout
`(0, sMax)` (so no interior root exists), `s ↦ s * Δ - (Ψ s).toReal` is strictly increasing on
`[0, sMax)`, so `rateFun sMax Ψ Δ` is approached monotonically as `s ↑ sMax`. -/
theorem master_optimising_tilt_boundary {sMax : ℝ≥0∞} {Ψ : ℝ → ℝ≥0∞} {Δ : ℝ}
    (hcont0 : ContinuousWithinAt (fun s ↦ (Ψ s).toReal) (Ici 0) 0)
    (hdiff : ∀ s, 0 < s → ENNReal.ofReal s < sMax →
      DifferentiableAt ℝ (fun u ↦ (Ψ u).toReal) s)
    (hnoroot : ∀ s, 0 < s → ENNReal.ofReal s < sMax →
      deriv (fun u ↦ (Ψ u).toReal) s < Δ) :
    StrictMonoOn (fun s ↦ s * Δ - (Ψ s).toReal)
      {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < sMax} ∧
    (∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → ENNReal.ofReal s₂ < sMax →
      ENNReal.ofReal (s₁ * Δ - (Ψ s₁).toReal) ≤ ENNReal.ofReal (s₂ * Δ - (Ψ s₂).toReal)) := by
  let φ : ℝ → ℝ := fun u ↦ (Ψ u).toReal
  let g : ℝ → ℝ := fun u ↦ u * Δ - φ u
  have hmono : StrictMonoOn g {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < sMax} := by
    intro a ha b hb hab
    have hcont : ContinuousOn g (Icc a b) := by
      intro u hu
      rcases eq_or_lt_of_le (ha.1.trans hu.1) with h0u | hu_pos
      · have hu0 : u = 0 := h0u.symm
        subst hu0
        exact ((continuous_id.mul continuous_const).continuousWithinAt.sub hcont0).mono
          fun x hx ↦ ha.1.trans hx.1
      · have huMax : ENNReal.ofReal u < sMax :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) hb.2
        exact ((continuous_id.mul continuous_const).continuousAt.sub
          (hdiff u hu_pos huMax).continuousAt).continuousWithinAt
    have hdiff_on : DifferentiableOn ℝ g (Ioo a b) := fun u hu ↦ by
      have hu_pos : 0 < u := lt_of_le_of_lt ha.1 hu.1
      have huMax : ENNReal.ofReal u < sMax :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2.le) hb.2
      exact ((differentiableAt_id.mul (differentiableAt_const Δ)).sub
        (hdiff u hu_pos huMax)).differentiableWithinAt
    obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope g hab hcont hdiff_on
    have hξ_pos : 0 < ξ := lt_of_le_of_lt ha.1 hξ.1
    have hξMax : ENNReal.ofReal ξ < sMax :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hξ.2.le) hb.2
    have hdg : deriv g ξ = Δ - deriv φ ξ := by
      have h1 : HasDerivAt (fun u ↦ u * Δ) (1 * Δ) ξ := (hasDerivAt_id ξ).mul_const Δ
      simpa [one_mul] using (h1.fun_sub (hdiff ξ hξ_pos hξMax).hasDerivAt).deriv
    have hpos : 0 < (g b - g a) / (b - a) := by
      rw [← hEq, hdg]; exact sub_pos.mpr (hnoroot ξ hξ_pos hξMax)
    have hdiff_pos := mul_pos hpos (sub_pos.mpr hab)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at hdiff_pos
    linarith
  refine ⟨hmono, fun s₁ s₂ hs₁ hlt hs₂ ↦ ENNReal.ofReal_le_ofReal ?_⟩
  have hs₁Max : ENNReal.ofReal s₁ < sMax :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hlt.le) hs₂
  exact (hmono ⟨hs₁, hs₁Max⟩ ⟨hs₁.trans hlt.le, hs₂⟩ hlt).le

private lemma log_wealth_floor_of_tilted_lt {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞} {t : ℕ} {s δ : ℝ} {ω : Ω}
    (hs_pos : 0 < s) (hδ0 : 0 < δ) (hΨ_fin : Ψ t s ≠ ⊤)
    (hω : ENNReal.ofReal (Real.exp (s * C t)) *
        EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal) ≤
      ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
        EReal.exp (Ψ t s : EReal))
    (hlt_enn : tiltedProcess E c ψ s t ω < ENNReal.ofReal (1 / δ)) :
    ((C t - ((Ψ t s).toReal + Real.log (1 / δ)) / s : ℝ) : EReal) <
      ENNReal.log (wealth E t ω) := by
  have hstrict_enn : wealth E t ω ^ (-s) *
      (ENNReal.ofReal (Real.exp (s * C t)) * EReal.exp (-(Ψ t s : EReal))) <
      ENNReal.ofReal (1 / δ) :=
    lt_of_le_of_lt (combined_aggregate_step hΨ_fin hω) hlt_enn
  have hW_pos : 0 < wealth E t ω := by
    by_contra h0
    have hW0 : wealth E t ω = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hW0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs_pos), ereal_exp_neg_coe _ hΨ_fin,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hstrict_enn
    exact not_top_lt hstrict_enn
  by_cases hWtop : wealth E t ω = ⊤
  · rw [hWtop, ENNReal.log_top]; exact EReal.coe_lt_top _
  have hW_log : ENNReal.log (wealth E t ω) = ((ENNReal.log (wealth E t ω)).toReal : EReal) :=
    (EReal.coe_toReal (ENNReal.log_eq_top_iff.not.mpr hWtop)
      (ENNReal.log_eq_bot_iff.not.mpr hW_pos.ne')).symm
  rw [hW_log, EReal.coe_lt_coe_iff]
  have hrpow : wealth E t ω ^ (-s) =
      ENNReal.ofReal (Real.exp (-s * (ENNReal.log (wealth E t ω)).toReal)) := by
    conv_lhs => rw [ENNReal.rpow_eq_exp_mul_log, hW_log, ← EReal.coe_mul, EReal.exp_coe]
  rw [hrpow, ereal_exp_neg_coe _ hΨ_fin, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add] at hstrict_enn
  have hreal_lt : Real.exp (-s * (ENNReal.log (wealth E t ω)).toReal +
      (s * C t + -(Ψ t s).toReal)) < 1 / δ :=
    (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hδ0)).mp hstrict_enn
  have hlog_lt : -s * (ENNReal.log (wealth E t ω)).toReal +
      (s * C t + -(Ψ t s).toReal) < Real.log (1 / δ) := by
    calc
      _ = Real.log (Real.exp (-s * (ENNReal.log (wealth E t ω)).toReal +
            (s * C t + -(Ψ t s).toReal))) := (Real.log_exp _).symm
      _ < Real.log (1 / δ) := Real.log_lt_log (Real.exp_pos _) hreal_lt
  have hmul_lt : s * (C t - ((Ψ t s).toReal + Real.log (1 / δ)) / s) <
      s * (ENNReal.log (wealth E t ω)).toReal := by
    have : s * (C t - ((Ψ t s).toReal + Real.log (1 / δ)) / s) =
        s * C t - ((Ψ t s).toReal + Real.log (1 / δ)) := by
      field_simp [hs_pos.ne']
    linarith
  exact (mul_lt_mul_iff_right₀ hs_pos).mp hmul_lt

private lemma log_wealth_floor_ereal {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞} {t : ℕ} {s δ : ℝ} {ω : Ω}
    (hs_pos : 0 < s) (hδ0 : 0 < δ)
    (hω : ENNReal.ofReal (Real.exp (s * C t)) *
        EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal) ≤
      ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
        EReal.exp (Ψ t s : EReal))
    (hlt_enn : tiltedProcess E c ψ s t ω < ENNReal.ofReal (1 / δ))
    (hpos_or_fin : (∀ n : ℕ, 0 < E n ω) ∨ Ψ t s ≠ ⊤) :
    (C t : EReal) - ((Ψ t s : EReal) + (Real.log (1 / δ) : EReal)) / (s : EReal) <
      ENNReal.log (wealth E t ω) := by
  by_cases hΨ_fin : Ψ t s = ⊤
  · have hpos : ∀ n : ℕ, 0 < E n ω :=
      hpos_or_fin.elim id fun hne ↦ False.elim (hne hΨ_fin)
    have htop_div : ((Ψ t s : EReal) + (Real.log (1 / δ) : EReal)) / (s : EReal) = ⊤ := by
      rw [hΨ_fin, EReal.coe_ennreal_top, EReal.top_add_coe, div_eq_mul_inv, ← EReal.coe_inv]
      exact EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hs_pos))
    rw [htop_div, EReal.sub_top, bot_lt_iff_ne_bot, ne_eq, ENNReal.log_eq_bot_iff, wealth_def]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hpos k).ne'
  · have hcoe_eq :
        (C t : EReal) - ((Ψ t s : EReal) + (Real.log (1 / δ) : EReal)) / (s : EReal) =
          ((C t - ((Ψ t s).toReal + Real.log (1 / δ)) / s : ℝ) : EReal) := by
      rw [← EReal.coe_ennreal_toReal hΨ_fin, ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_sub]
    rw [hcoe_eq]
    exact log_wealth_floor_of_tilted_lt hs_pos hδ0 hΨ_fin hω hlt_enn

private lemma master_time_uniform_bound_core {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {sMax : ℝ≥0∞} {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsCombinedAggregate c sMax ψ C Ψ P₁)
    {s δ : ℝ} (hs_pos : 0 < s) (hsMax : ENNReal.ofReal s < sMax) (hδ0 : 0 < δ)
    (hpos_or_fin : (∀ᵐ ω ∂P₁, ∀ n : ℕ, 0 < E n ω) ∨ (∀ t : ℕ, Ψ t s ≠ ⊤)) :
    1 - δ ≤ P₁.real {ω | ∀ t : ℕ,
      (C t : EReal) - ((Ψ t s : EReal) + (Real.log (1 / δ) : EReal)) / (s : EReal) <
        ENNReal.log (wealth E t ω)} := by
  have htsm := isTestSupermartingale_tiltedProcess hE hE_lt hc hψ hs_pos.le hsMax
  have hville : P₁.real {ω | ∃ t : ℕ, 1 / δ ≤ (tiltedProcess E c ψ s t ω).toReal} ≤ δ :=
    htsm.supermartingale.measureReal_exists_one_div_le_le htsm.ae_nonneg htsm.integral_zero_le_one
      hδ0
  set Bad : Set Ω := {ω | ∃ t : ℕ, 1 / δ ≤ (tiltedProcess E c ψ s t ω).toReal}
  set Good : Set Ω := {ω | ∀ t : ℕ,
    (C t : EReal) - ((Ψ t s : EReal) + (Real.log (1 / δ) : EReal)) / (s : EReal) <
      ENNReal.log (wealth E t ω)}
  have hBad_meas : MeasurableSet Bad := by
    rw [show Bad = ⋃ t : ℕ, {ω | 1 / δ ≤ (tiltedProcess E c ψ s t ω).toReal} by ext; simp [Bad]]
    exact MeasurableSet.iUnion fun t ↦ measurableSet_le measurable_const
      ((ENNReal.measurable_toReal.comp (measurable_tiltedProcess hE hc hψ hs_pos.le hsMax t)).mono
        (ℱ.le t) le_rfl)
  have hcomb_all : ∀ᵐ ω ∂P₁, ∀ t : ℕ,
      ENNReal.ofReal (Real.exp (s * C t)) *
          EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal) ≤
        ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
          EReal.exp (Ψ t s : EReal) :=
    ae_all_iff.mpr fun t ↦ (isCombinedAggregate_iff.mp hagg).2.2.2 t s hs_pos.le hsMax
  have hfin_all : ∀ᵐ ω ∂P₁, ∀ t : ℕ, tiltedProcess E c ψ s t ω < ⊤ :=
    ae_all_iff.mpr fun t ↦ tiltedProcess_ae_lt_top hE hE_lt hc hψ hs_pos.le hsMax t
  have hgood_ae : ∀ᵐ ω ∂P₁, ω ∉ Bad → ω ∈ Good := by
    have hlt_of : ∀ {ω t}, tiltedProcess E c ψ s t ω < ⊤ → ω ∉ Bad →
        tiltedProcess E c ψ s t ω < ENNReal.ofReal (1 / δ) := fun hfin hnot ↦ by
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hδ0)).mpr
        (not_le.mp fun hge ↦ hnot ⟨_, hge⟩)
    rcases hpos_or_fin with hpos_all | hΨ_fin_all
    · filter_upwards [hcomb_all, hfin_all, hpos_all] with ω hcomb hfin hpos hnotBad t
      exact log_wealth_floor_ereal hs_pos hδ0 (hcomb t) (hlt_of (hfin t) hnotBad) (Or.inl hpos)
    · filter_upwards [hcomb_all, hfin_all] with ω hcomb hfin hnotBad t
      exact log_wealth_floor_ereal hs_pos hδ0 (hcomb t) (hlt_of (hfin t) hnotBad)
        (Or.inr (hΨ_fin_all t))
  have hreal_le : P₁.real Badᶜ ≤ P₁.real Good := ENNReal.toReal_mono (measure_ne_top P₁ Good)
    (measure_mono_ae (by filter_upwards [hgood_ae] with ω hω hnot; exact hω hnot))
  rw [probReal_compl_eq_one_sub hBad_meas] at hreal_le
  linarith

/-- **Master principle (d) — finite-majorant specialization** (`thm:master`(d), `eq:unif`):
when `Ψ t s ≠ ⊤` for all `t`, the `EReal` log-wealth floor specializes to the `ℝ`-valued floor
`C_t - (Ψ^{(t)}(s) + log(1 / δ)) / s < log W_t`. -/
theorem master_time_uniform_bound_of_combined_finite {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {sMax : ℝ≥0∞} {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsCombinedAggregate c sMax ψ C Ψ P₁)
    {s δ : ℝ} (hs_pos : 0 < s) (hsMax : ENNReal.ofReal s < sMax)
    (hΨ_fin : ∀ t : ℕ, Ψ t s ≠ ⊤) (hδ0 : 0 < δ) :
    1 - δ ≤ P₁.real {ω | ∀ t : ℕ,
      ((C t - ((Ψ t s).toReal + Real.log (1 / δ)) / s : ℝ) : EReal) <
        ENNReal.log (wealth E t ω)} := by
  refine (master_time_uniform_bound_core hE hE_lt hc hψ hagg hs_pos hsMax hδ0
    (Or.inr hΨ_fin)).trans_eq (congrArg P₁.real ?_)
  ext ω; simp only [mem_ofPred_eq]
  refine forall_congr' fun t ↦ ?_
  rw [← EReal.coe_ennreal_toReal (hΨ_fin t), ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_sub]

/-- **Master principle (d) — time-uniform log-wealth floor** (`thm:master`(d), `eq:unif`):
fix `s ∈ (0, sMax)` and `δ > 0`. Then with `P₁`-probability at least `1 - δ`, simultaneously
for all `t : ℕ`, `C_t - (Ψ^{(t)}(s) + log(1 / δ)) / s < log W_t` in `EReal`. -/
theorem master_time_uniform_bound_of_combined {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsCombinedAggregate c sMax ψ C Ψ P₁)
    {s δ : ℝ} (hs_pos : 0 < s) (hsMax : ENNReal.ofReal s < sMax)
    (hδ0 : 0 < δ) :
    1 - δ ≤ P₁.real {ω | ∀ t : ℕ,
      (C t : EReal) - ((Ψ t s : EReal) + (Real.log (1 / δ) : EReal)) / (s : EReal) <
        ENNReal.log (wealth E t ω)} :=
  master_time_uniform_bound_core hE hE_lt hc.measurable_pred hψ hagg hs_pos hsMax hδ0
    (Or.inl (ae_all_iff.mpr fun n ↦ hc.ae_pos (fun k ↦ (hE k).mono (ℱ.le (k + 1)) le_rfl) n))

/-- **Master principle (d)** (`thm:master`(d)) stated directly under `def:main`. -/
theorem master_time_uniform_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hE : IsBettingSequence E ℱ P₀) (hac : IsLocallyAbsCont P₁ P₀ ℱ)
    (hc : IsDriftCertificate E c ℱ P₁) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsAggregate c sMax ψ C Ψ P₁)
    {s δ : ℝ} (hs_pos : 0 < s) (hsMax : ENNReal.ofReal s < sMax)
    (hδ0 : 0 < δ) :
    1 - δ ≤ P₁.real {ω | ∀ t : ℕ,
      (C t : EReal) - ((Ψ t s : EReal) + (Real.log (1 / δ) : EReal)) / (s : EReal) <
        ENNReal.log (wealth E t ω)} :=
  master_time_uniform_bound_of_combined hE.measurable_step (fun n ↦ hE.ae_lt_top_alt hac n)
    hc hψ hagg.isCombinedAggregate hs_pos hsMax hδ0

/-- Deterministic rejection-time horizon (`eq:stop`):
`T_{s,δ} = inf {t ≥ 1 | s C_t - Ψ^{(t)}(s) ≥ s log(1/α) + log(1/δ)}` in `WithTop ℕ`. -/
noncomputable def masterHorizon (C : ℕ → ℝ) (Ψ : ℕ → ℝ → ℝ≥0∞) (α s δ : ℝ) : WithTop ℕ :=
  ⨅ (t : ℕ) (_ : 1 ≤ t ∧
    ((s * Real.log (1 / α) + Real.log (1 / δ) : ℝ) : EReal) ≤
      (s * C t : EReal) - (Ψ t s : EReal)), (t : WithTop ℕ)

/-- Definitional unfolding of `masterHorizon`. -/
theorem masterHorizon_def (C : ℕ → ℝ) (Ψ : ℕ → ℝ → ℝ≥0∞) (α s δ : ℝ) :
    masterHorizon C Ψ α s δ =
      ⨅ (t : ℕ) (_ : 1 ≤ t ∧
        ((s * Real.log (1 / α) + Real.log (1 / δ) : ℝ) : EReal) ≤
          (s * C t : EReal) - (Ψ t s : EReal)), (t : WithTop ℕ) := by
  rfl

/-- If `1 ≤ t` satisfies `s * log(1/α) + log(1/δ) ≤ s * C t - Ψ t s`, then `masterHorizon ≤ t`. -/
theorem masterHorizon_le {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞} {α s δ : ℝ} {t : ℕ}
    (ht : 1 ≤ t)
    (hle : ((s * Real.log (1 / α) + Real.log (1 / δ) : ℝ) : EReal) ≤
      (s * C t : EReal) - (Ψ t s : EReal)) :
    masterHorizon C Ψ α s δ ≤ (t : WithTop ℕ) :=
  iInf₂_le t ⟨ht, hle⟩

/-- **Master principle (e) — rejection time bound** (`thm:master`(e), `eq:stop`): for every
`s ∈ (0, sMax)`, `α > 0`, and `δ > 0`, `P₁(τ_α ≤ T_{s,δ}) ≥ 1 - δ`. -/
theorem master_rejection_time_bound_of_combined {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsCombinedAggregate c sMax ψ C Ψ P₁)
    {α s δ : ℝ} (hα0 : 0 < α) (hs_pos : 0 < s) (hsMax : ENNReal.ofReal s < sMax)
    (hδ0 : 0 < δ) :
    1 - δ ≤ P₁.real {ω | rejectionTime E α ω ≤ masterHorizon C Ψ α s δ} := by
  cases hT : masterHorizon C Ψ α s δ with
  | top =>
    have huniv : {ω | rejectionTime E α ω ≤ (⊤ : WithTop ℕ)} = Set.univ := by ext ω; simp
    rw [huniv, probReal_univ]
    linarith
  | coe T =>
    have hmem : ∃ t : ℕ, 1 ≤ t ∧
        ((s * Real.log (1 / α) + Real.log (1 / δ) : ℝ) : EReal) ≤
          (s * C t : EReal) - (Ψ t s : EReal) := by
      by_contra hnone
      push Not at hnone
      have htop : masterHorizon C Ψ α s δ = ⊤ := by
        rw [masterHorizon_def]
        refine eq_top_iff.mpr (le_iInf₂ fun t ht ↦ ?_)
        exact False.elim (lt_irrefl _ (lt_of_le_of_lt ht.2 (hnone t ht.1)))
      rw [hT] at htop
      exact WithTop.coe_ne_top htop
    have hT_prop : 1 ≤ T ∧
        ((s * Real.log (1 / α) + Real.log (1 / δ) : ℝ) : EReal) ≤
          (s * C T : EReal) - (Ψ T s : EReal) := by
      classical
      let m := Nat.find hmem
      have hm_spec : 1 ≤ m ∧
          ((s * Real.log (1 / α) + Real.log (1 / δ) : ℝ) : EReal) ≤
            (s * C m : EReal) - (Ψ m s : EReal) := Nat.find_spec hmem
      have hEq : masterHorizon C Ψ α s δ = (m : WithTop ℕ) := by
        refine le_antisymm (masterHorizon_le hm_spec.1 hm_spec.2) ?_
        rw [masterHorizon_def]
        exact le_iInf₂ fun t ht ↦ WithTop.coe_le_coe.mpr (Nat.find_min' hmem ht)
      rw [hT] at hEq
      have hTm : T = m := WithTop.coe_injective hEq
      rwa [hTm]
    have hΨT_ne_top : Ψ T s ≠ ⊤ := by
      intro htop
      have hle := hT_prop.2
      rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hle
      exact (EReal.bot_lt_coe _).not_ge hle
    have hT_real : s * Real.log (1 / α) + Real.log (1 / δ) ≤ s * C T - (Ψ T s).toReal := by
      have hle := hT_prop.2
      rw [← EReal.coe_mul, ← EReal.coe_ennreal_toReal hΨT_ne_top, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hle
      exact hle
    have hfloor_ge : Real.log (1 / α) ≤ C T - ((Ψ T s).toReal + Real.log (1 / δ)) / s := by
      have h1 : s * Real.log (1 / α) ≤ s * (C T - ((Ψ T s).toReal + Real.log (1 / δ)) / s) := by
        have : s * (C T - ((Ψ T s).toReal + Real.log (1 / δ)) / s) =
            s * C T - (Ψ T s).toReal - Real.log (1 / δ) := by
          field_simp [hs_pos.ne']; ring
        linarith
      exact (mul_le_mul_iff_right₀ hs_pos).mp h1
    have htsm := isTestSupermartingale_tiltedProcess hE hE_lt hc hψ hs_pos.le hsMax
    set Bad : Set Ω := {ω | 1 / δ ≤ (tiltedProcess E c ψ s T ω).toReal}
    have hville : P₁.real Bad ≤ δ := by
      refine (measureReal_mono ?_).trans
        (htsm.supermartingale.measureReal_exists_one_div_le_le htsm.ae_nonneg
          htsm.integral_zero_le_one hδ0)
      intro ω hω; exact ⟨T, hω⟩
    have hBad_meas : MeasurableSet Bad :=
      measurableSet_le measurable_const
        ((ENNReal.measurable_toReal.comp
          (measurable_tiltedProcess hE hc hψ hs_pos.le hsMax T)).mono (ℱ.le T) le_rfl)
    have hgood_ae : ∀ᵐ ω ∂P₁, ω ∉ Bad → rejectionTime E α ω ≤ (T : WithTop ℕ) := by
      filter_upwards [(isCombinedAggregate_iff.mp hagg).2.2.2 T s hs_pos.le hsMax,
        tiltedProcess_ae_lt_top hE hE_lt hc hψ hs_pos.le hsMax T] with ω hω hfin hnotBad
      have hlt_real : (tiltedProcess E c ψ s T ω).toReal < 1 / δ := not_le.mp hnotBad
      have hlt_enn : tiltedProcess E c ψ s T ω < ENNReal.ofReal (1 / δ) := by
        rw [← ENNReal.ofReal_toReal hfin.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hδ0)).mpr hlt_real
      have hlog_gt : ((Real.log (1 / α) : ℝ) : EReal) < ENNReal.log (wealth E T ω) :=
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hfloor_ge)
          (log_wealth_floor_of_tilted_lt hs_pos hδ0 hΨT_ne_top hω hlt_enn)
      have hW_gt : ENNReal.ofReal (1 / α) < wealth E T ω := by
        have hexp := EReal.expOrderIso.strictMono hlog_gt
        have hpos : 0 < 1 / α := one_div_pos.mpr hα0
        rw [EReal.expOrderIso_apply, EReal.expOrderIso_apply, EReal.exp_coe, Real.exp_log hpos,
          ENNReal.exp_log] at hexp
        exact hexp
      exact rejectionTime_le_coe_iff.mpr ⟨T, hT_prop.1, le_rfl, hW_gt⟩
    have hcompl_le : P₁ Badᶜ ≤ P₁ {ω | rejectionTime E α ω ≤ (T : WithTop ℕ)} := by
      refine measure_mono_ae ?_
      filter_upwards [hgood_ae] with ω hω hnot
      exact hω hnot
    have hreal_le : P₁.real Badᶜ ≤ P₁.real {ω | rejectionTime E α ω ≤ (T : WithTop ℕ)} :=
      ENNReal.toReal_mono (measure_ne_top P₁ _) hcompl_le
    rw [probReal_compl_eq_one_sub hBad_meas] at hreal_le
    exact le_trans (sub_le_sub_left hville 1) hreal_le

/-- **Master principle (e)** (`thm:master`(e)) stated directly under `def:main`. -/
theorem master_rejection_time_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hE : IsBettingSequence E ℱ P₀) (hac : IsLocallyAbsCont P₁ P₀ ℱ)
    (hc : IsDriftCertificate E c ℱ P₁) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    (hagg : IsAggregate c sMax ψ C Ψ P₁)
    {α s δ : ℝ} (hα0 : 0 < α) (hs_pos : 0 < s) (hsMax : ENNReal.ofReal s < sMax)
    (hδ0 : 0 < δ) :
    1 - δ ≤ P₁.real {ω | rejectionTime E α ω ≤ masterHorizon C Ψ α s δ} :=
  master_rejection_time_bound_of_combined hE.measurable_step (fun n ↦ hE.ae_lt_top_alt hac n)
    hc.measurable_pred hψ hagg.isCombinedAggregate hα0 hs_pos hsMax hδ0

end MasterPrinciple

/-! ### The i.i.d. product form (`cor:iid`) -/

section ProductForm

/-- Scaling identity for the one-sided Legendre transform (`cor:iid`):
`(t • ψ)^⋆(x) = t * ψ^⋆(x / t)` for every `t : ℕ` with `0 < t`. -/
theorem rateFun_const_mul {sMax : ℝ≥0∞} {ψ : ℝ → ℝ≥0∞} {t : ℕ} (ht : 0 < t) (x : ℝ) :
    rateFun sMax (fun s ↦ (t : ℝ≥0∞) * ψ s) x = (t : ℝ≥0∞) * rateFun sMax ψ (x / t) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht_ne : (t : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have ht_top : (t : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top t
  refine le_antisymm ?_ ?_
  · refine rateFun_le fun s hs0 hsMax hfin ↦ ?_
    have hψ_fin : ψ s ≠ ⊤ := by
      intro htop
      exact hfin (by rw [htop, ENNReal.mul_top ht_ne])
    have hmul : ENNReal.ofReal (s * x - ((t : ℝ≥0∞) * ψ s).toReal) =
        (t : ℝ≥0∞) * ENNReal.ofReal (s * (x / t) - (ψ s).toReal) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ENNReal.ofReal_natCast t,
        ← ENNReal.ofReal_mul ht_pos.le]
      congr 1
      field_simp [ht_pos.ne']
    rw [hmul]
    exact mul_le_mul_right (le_rateFun hs0 hsMax hψ_fin) _
  · rw [rateFun_def, ENNReal.mul_iSup]
    refine iSup_le fun s ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun ⟨hs0, hsMax, hψ_fin⟩ ↦ ?_
    have hfin : (t : ℝ≥0∞) * ψ s ≠ ⊤ := ENNReal.mul_ne_top ht_top hψ_fin
    have hmul : (t : ℝ≥0∞) * ENNReal.ofReal (s * (x / t) - (ψ s).toReal) =
        ENNReal.ofReal (s * x - ((t : ℝ≥0∞) * ψ s).toReal) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ENNReal.ofReal_natCast t,
        ← ENNReal.ofReal_mul ht_pos.le]
      congr 1
      field_simp [ht_pos.ne']
    rw [hmul]
    exact le_rateFun (Ψ := fun u ↦ (t : ℝ≥0∞) * ψ u) hs0 hsMax hfin

/-- **Product form** (`cor:iid`, `eq:iid`): in the homogeneous setting `C_t = t * c` and
`Ψ^{(t)} = t * ψ`, for every `t > 0` and `α ∈ (0, 1)`,
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-t ψ^⋆(Δ_t / t))`. -/
theorem homogeneous_typeII_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : ℕ → Ω → ℝ≥0∞} {c : ℝ} {sMax : ℝ≥0∞} {ψ : ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hψ : IsMajorant E (fun _ _ ↦ c) sMax (fun _ s _ ↦ ψ s) ℱ P₁)
    {t : ℕ} (ht : 0 < t) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        expNegRate ((t : ℝ≥0∞) * rateFun sMax ψ (deviation (fun k ↦ (k : ℝ) * c) α t / t)) := by
  have hψ0 : ψ 0 = 0 := by
    obtain ⟨ω₀⟩ : Nonempty Ω := by
      by_contra hne
      have : IsEmpty Ω := not_nonempty_iff.mp hne
      have h0 : P₁ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty Set.univ]
      exact zero_ne_one (h0.symm.trans measure_univ)
    exact (isMajorant_iff.mp hψ).2.2.1 0 ω₀
  have hagg : IsAggregate (fun _ _ ↦ c) sMax (fun _ s _ ↦ ψ s)
      (fun k ↦ (k : ℝ) * c) (fun k s ↦ (k : ℝ≥0∞) * ψ s) P₁ :=
    isAggregate_iff.mpr ⟨by simp, fun _ ↦ by simp, fun _ ↦ by simp [hψ0],
      fun k ↦ ae_of_all _ fun _ ↦ by simp, fun k s _ _ ↦ ae_of_all _ fun _ ↦ by simp⟩
  have hbound := master_typeII_bound_of_combined hE hE_lt (fun _ ↦ measurable_const) hψ
    hagg.isCombinedAggregate t hα0 hα1
  rw [rateFun_const_mul ht] at hbound
  exact hbound

/-- In the i.i.d. product space (`ex:iidsetting`), a single-step majorant `ψ` for a single
measurable `E : 𝒳 → ℝ≥0∞` under `μ₁` yields an i.i.d. `IsMajorant` on `iidMeasure μ₁`. -/
theorem iid_isMajorant {𝒳 : Type*} [MeasurableSpace 𝒳] {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} (hEmeas : Measurable E) {c : ℝ} {sMax : ℝ≥0∞} {ψ : ℝ → ℝ≥0∞}
    (hsMax : 0 < sMax) (hψ0 : ψ 0 = 0)
    (hstep : ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s) ∂μ₁) ≤ (ψ s : EReal)) :
    IsMajorant (fun n ω ↦ E (ω n)) (fun _ _ ↦ c) sMax (fun _ s _ ↦ ψ s)
      (iidFiltration 𝒳) (iidMeasure μ₁) := by
  refine isMajorant_iff.mpr ⟨hsMax, fun _ _ _ _ ↦ measurable_const, fun _ _ ↦ hψ0,
    fun n s hs0 hsMax' ↦ ?_⟩
  have hFmeas : Measurable (fun x : 𝒳 ↦ ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s)) :=
    measurable_const.mul (hEmeas.pow_const (-s))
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
  have hcond : anchoredCondMGF (iidMeasure μ₁) (iidFiltration 𝒳) (fun n ω ↦ E (ω n))
      (fun _ _ ↦ c) n s =ᵐ[iidMeasure μ₁]
      fun _ ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s) ∂μ₁ := by
    have hmap : (iidMeasure μ₁).map (fun ω : ℕ → 𝒳 ↦ ω n) = μ₁ := by
      rw [iidMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) n
    have hint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s) ∂iidMeasure μ₁ =
        ∫⁻ x, ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s) ∂μ₁ := by
      have h := (lintegral_map (μ := iidMeasure μ₁) hFmeas (measurable_pi_apply n)).symm
      rw [hmap] at h
      exact h
    have hMGF_eq : anchoredCondMGF (iidMeasure μ₁) (iidFiltration 𝒳) (fun n ω ↦ E (ω n))
        (fun _ _ ↦ c) n s =
        (iidMeasure μ₁)⁻[fun ω ↦ ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s) |
          iidFiltration 𝒳 n] := by
      ext ω; exact anchoredCondMGF_def _ _ _ _ _ _ _
    rw [hMGF_eq, ← hint_eq]
    refine (ae_eq_condLExp (hm := (iidFiltration 𝒳).le n) (iidMeasure μ₁)
      (fun ω ↦ ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s)) measurable_const
      fun A hA ↦ ?_).symm
    rw [setLIntegral_const]
    have hmeas_A : MeasurableSet A := (iidFiltration 𝒳).le n A hA
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      ((measurable_pi_apply n).comap_le) ((iidFiltration 𝒳).le n) hind
      (hFmeas.comp (Measurable.of_comap_le le_rfl))
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA)
    have hlhs : ∫⁻ ω, (ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s)) *
          A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ =
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s) ∂iidMeasure μ₁ := by
      rw [← lintegral_indicator hmeas_A]
      congr 1 with ω; by_cases hω : ω ∈ A <;> simp [hω]
    have hrhs : ∫⁻ ω, A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ = iidMeasure μ₁ A := by
      rw [lintegral_indicator_one hmeas_A]
    change ∫⁻ ω, (ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s)) *
          A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ =
        (∫⁻ ω, ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s) ∂iidMeasure μ₁) *
          ∫⁻ ω, A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ at hmul
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  filter_upwards [hcond] with ω hω
  rw [anchoredCondCGF_def, hω]
  exact hstep s hs0 hsMax'

/-- **i.i.d. product form** (`cor:iid`, `eq:iid`): for an i.i.d. e-variable `E : 𝒳 → ℝ≥0∞` under
`iidMeasure μ₁` with single-step majorant `ψ`, for every `t > 0` and `α ∈ (0, 1)`,
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-t ψ^⋆(Δ_t / t))`. -/
theorem iid_typeII_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {μ₁ : Measure 𝒳}
    [IsProbabilityMeasure μ₁] {E : 𝒳 → ℝ≥0∞} (hEmeas : Measurable E)
    (hE_lt : ∀ᵐ x ∂μ₁, E x < ⊤) {c : ℝ} {sMax : ℝ≥0∞} {ψ : ℝ → ℝ≥0∞}
    (hsMax : 0 < sMax) (hψ0 : ψ 0 = 0)
    (hstep : ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s) ∂μ₁) ≤ (ψ s : EReal))
    {t : ℕ} (ht : 0 < t) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII (iidMeasure μ₁) (fun n ω ↦ E (ω n)) t α ≤
      fixedHorizonTypeII (iidMeasure μ₁) (fun n ω ↦ E (ω n)) t α ∧
    fixedHorizonTypeII (iidMeasure μ₁) (fun n ω ↦ E (ω n)) t α ≤
      expNegRate ((t : ℝ≥0∞) * rateFun sMax ψ (deviation (fun k ↦ (k : ℝ) * c) α t / t)) := by
  have hE_lt_prod : ∀ n, ∀ᵐ ω ∂iidMeasure μ₁, E (ω n) < ⊤ := fun n ↦ by
    have hmap : (iidMeasure μ₁).map (fun ω : ℕ → 𝒳 ↦ ω n) = μ₁ := by
      rw [iidMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) n
    rw [ae_iff] at hE_lt ⊢
    have hpre : {ω : ℕ → 𝒳 | ¬ E (ω n) < ⊤} = (fun ω ↦ ω n) ⁻¹' {x | ¬ E x < ⊤} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply n)
      (hEmeas (measurableSet_lt measurable_id measurable_const)).compl, hmap]
    exact hE_lt
  exact homogeneous_typeII_bound
    (fun n ↦ hEmeas.comp (measurable_coord_iidFiltration 𝒳 n)) hE_lt_prod
    (iid_isMajorant hEmeas hsMax hψ0 hstep) ht hα0 hα1

end ProductForm

/-! ### Composite alternatives (`prp:composite`) -/

section CompositeAlternatives

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Composite alternatives in `ℝ≥0∞`** (`prp:composite`): if a single deterministic aggregate
`(C_t, Ψ^{(t)})` holds under every `P ∈ ℋ₁`, then the worst-case sequential and fixed-horizon
type-II errors over `ℋ₁` satisfy the same bound verbatim. -/
theorem composite_typeII_bound_iSup {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {ℋ₁ : Set (Measure Ω)}
    {ψ : Measure Ω → ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hc : ∀ n, Measurable[ℱ n] (c n))
    (hprob : ∀ P ∈ ℋ₁, IsProbabilityMeasure P)
    (hE_lt : ∀ P ∈ ℋ₁, ∀ n, ∀ᵐ ω ∂P, E n ω < ⊤)
    (hψ : ∀ P ∈ ℋ₁, IsMajorant E c sMax (ψ P) ℱ P)
    (hagg : ∀ P ∈ ℋ₁, IsCombinedAggregate c sMax (ψ P) C Ψ P)
    (t : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (⨆ P ∈ ℋ₁, ENNReal.ofReal (sequentialTypeII P E t α)) ≤
      (⨆ P ∈ ℋ₁, ENNReal.ofReal (fixedHorizonTypeII P E t α)) ∧
    (⨆ P ∈ ℋ₁, ENNReal.ofReal (fixedHorizonTypeII P E t α)) ≤
      ENNReal.ofReal (expNegRate (rateFun sMax (Ψ t) (deviation C α t))) := by
  refine ⟨iSup₂_le fun P hP ↦ ?_, iSup₂_le fun P hP ↦ ?_⟩
  · have : IsProbabilityMeasure P := hprob P hP
    exact le_iSup₂_of_le P hP
      (ENNReal.ofReal_le_ofReal (sequentialTypeII_le_fixedHorizonTypeII P E t hα0 hα1))
  · have : IsProbabilityMeasure P := hprob P hP
    exact ENNReal.ofReal_le_ofReal
      (master_typeII_bound_of_combined hE (hE_lt P hP) hc (hψ P hP) (hagg P hP) t hα0 hα1).2

/-- **Composite alternatives in `ℝ`** (`prp:composite`): `sSup` form for a nonempty family `ℋ₁`. -/
theorem composite_typeII_bound_sSup {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {ℋ₁ : Set (Measure Ω)} (hne : ℋ₁.Nonempty)
    {ψ : Measure Ω → ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞}
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hc : ∀ n, Measurable[ℱ n] (c n))
    (hprob : ∀ P ∈ ℋ₁, IsProbabilityMeasure P)
    (hE_lt : ∀ P ∈ ℋ₁, ∀ n, ∀ᵐ ω ∂P, E n ω < ⊤)
    (hψ : ∀ P ∈ ℋ₁, IsMajorant E c sMax (ψ P) ℱ P)
    (hagg : ∀ P ∈ ℋ₁, IsCombinedAggregate c sMax (ψ P) C Ψ P)
    (t : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sSup ((fun P ↦ sequentialTypeII P E t α) '' ℋ₁) ≤
      sSup ((fun P ↦ fixedHorizonTypeII P E t α) '' ℋ₁) ∧
    sSup ((fun P ↦ fixedHorizonTypeII P E t α) '' ℋ₁) ≤
      expNegRate (rateFun sMax (Ψ t) (deviation C α t)) := by
  have hbdd_fix : BddAbove ((fun P ↦ fixedHorizonTypeII P E t α) '' ℋ₁) :=
    ⟨1, by
      rintro _ ⟨P, hP, rfl⟩
      have : IsProbabilityMeasure P := hprob P hP
      dsimp only
      rw [fixedHorizonTypeII_def]
      exact probReal_le_one' (P := P) _⟩
  refine ⟨csSup_le (hne.image _) ?_, csSup_le (hne.image _) ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hprob P hP
    exact (sequentialTypeII_le_fixedHorizonTypeII P E t hα0 hα1).trans
      (le_csSup hbdd_fix ⟨P, hP, rfl⟩)
  · rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hprob P hP
    exact (master_typeII_bound_of_combined hE (hE_lt P hP) hc (hψ P hP) (hagg P hP) t hα0 hα1).2

end CompositeAlternatives

/-! ### The price of the threshold (`prp:price`) -/

section ThresholdPrice

/-- **Supergradient inequality for the rate function** (proof of `prp:price`): if `sStar` attains
`rateFun sMax ψ c`, then `ψ^⋆(x) ≥ ψ^⋆(c) + sStar * (x - c)` for every `x : ℝ`. -/
theorem rateFun_supergradient {sMax : ℝ≥0∞} {ψ : ℝ → ℝ≥0∞} {c sStar : ℝ}
    (hs0 : 0 ≤ sStar) (hsMax : ENNReal.ofReal sStar < sMax) (hfin : ψ sStar ≠ ⊤)
    (hatt : rateFun sMax ψ c = ENNReal.ofReal (sStar * c - (ψ sStar).toReal))
    (hval_nn : 0 ≤ sStar * c - (ψ sStar).toReal) (x : ℝ) :
    ENNReal.ofReal ((rateFun sMax ψ c).toReal + sStar * (x - c)) ≤ rateFun sMax ψ x := by
  have htr : (rateFun sMax ψ c).toReal = sStar * c - (ψ sStar).toReal := by
    rw [hatt, ENNReal.toReal_ofReal hval_nn]
  rw [htr]
  have hEq : sStar * c - (ψ sStar).toReal + sStar * (x - c) = sStar * x - (ψ sStar).toReal := by
    ring
  rw [hEq]
  exact le_rateFun hs0 hsMax hfin

/-- **The price of the threshold** (`prp:price`, `eq:price`): in the homogeneous setting
`C_t = t c`, `Ψ^{(t)} = t ψ`, if `sStar` attains `ψ^⋆(c)`, then for every `α > 0` and every
horizon `t > 0` with `t c ≥ log(1 / α)`,
`exp(-t ψ^⋆(Δ_t / t)) ≤ α^{-sStar} exp(-t ψ^⋆(c)) = exp(-t ψ^⋆(c) + sStar log(1 / α))`. -/
theorem threshold_price_rate_le {sMax : ℝ≥0∞} {ψ : ℝ → ℝ≥0∞} {c sStar : ℝ}
    (hs0 : 0 ≤ sStar) (hsMax : ENNReal.ofReal sStar < sMax) (hfin : ψ sStar ≠ ⊤)
    (hatt : rateFun sMax ψ c = ENNReal.ofReal (sStar * c - (ψ sStar).toReal))
    (hval_nn : 0 ≤ sStar * c - (ψ sStar).toReal)
    {t : ℕ} (ht : 0 < t) {α : ℝ} (hα0 : 0 < α) (htc : Real.log (1 / α) ≤ (t : ℝ) * c) :
    expNegRate ((t : ℝ≥0∞) * rateFun sMax ψ (deviation (fun k ↦ (k : ℝ) * c) α t / t)) ≤
      α ^ (-sStar) * Real.exp (-(t : ℝ) * (rateFun sMax ψ c).toReal) ∧
    α ^ (-sStar) * Real.exp (-(t : ℝ) * (rateFun sMax ψ c).toReal) =
      Real.exp (-(t : ℝ) * (rateFun sMax ψ c).toReal + sStar * Real.log (1 / α)) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hEq_rhs : α ^ (-sStar) * Real.exp (-(t : ℝ) * (rateFun sMax ψ c).toReal) =
      Real.exp (-(t : ℝ) * (rateFun sMax ψ c).toReal + sStar * Real.log (1 / α)) := by
    rw [Real.rpow_def_of_pos hα0, ← Real.exp_add, one_div, Real.log_inv]
    congr 1; ring
  refine ⟨?_, hEq_rhs⟩
  rw [hEq_rhs]
  have hΔ : deviation (fun k ↦ (k : ℝ) * c) α t / t = c - Real.log (1 / α) / t := by
    rw [deviation_def, max_eq_left (sub_nonneg.mpr htc)]
    field_simp [ht_pos.ne']
  have hsg := rateFun_supergradient hs0 hsMax hfin hatt hval_nn (c - Real.log (1 / α) / t)
  rw [hΔ]
  have hmul_sg : ENNReal.ofReal ((t : ℝ) * (rateFun sMax ψ c).toReal - sStar * Real.log (1 / α)) ≤
      (t : ℝ≥0∞) * rateFun sMax ψ (c - Real.log (1 / α) / t) := by
    calc
      ENNReal.ofReal ((t : ℝ) * (rateFun sMax ψ c).toReal - sStar * Real.log (1 / α))
          = (t : ℝ≥0∞) * ENNReal.ofReal ((rateFun sMax ψ c).toReal +
              sStar * (c - Real.log (1 / α) / t - c)) := by
            rw [← ENNReal.ofReal_natCast t, ← ENNReal.ofReal_mul ht_pos.le]
            congr 1; field_simp [ht_pos.ne']; ring
      _ ≤ (t : ℝ≥0∞) * rateFun sMax ψ (c - Real.log (1 / α) / t) := mul_le_mul_right hsg _
  by_cases hnonneg : 0 ≤ (t : ℝ) * (rateFun sMax ψ c).toReal - sStar * Real.log (1 / α)
  · calc
      expNegRate ((t : ℝ≥0∞) * rateFun sMax ψ (c - Real.log (1 / α) / t))
          ≤ expNegRate (ENNReal.ofReal ((t : ℝ) * (rateFun sMax ψ c).toReal -
              sStar * Real.log (1 / α))) := expNegRate_antitone hmul_sg
      _ = Real.exp (-(t : ℝ) * (rateFun sMax ψ c).toReal + sStar * Real.log (1 / α)) := by
            rw [expNegRate_ofReal hnonneg]; congr 1; ring
  · push Not at hnonneg
    have hge1 : 1 ≤ Real.exp (-(t : ℝ) * (rateFun sMax ψ c).toReal + sStar * Real.log (1 / α)) :=
      Real.one_le_exp (by linarith)
    exact (expNegRate_le_one _).trans hge1

/-- **The price of the threshold for type-II error** (`prp:price`, `eq:price`): combining
`homogeneous_typeII_bound` and `threshold_price_rate_le`. -/
theorem threshold_price_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : ℕ → Ω → ℝ≥0∞} {c sStar : ℝ} {sMax : ℝ≥0∞} {ψ : ℝ → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hψ : IsMajorant E (fun _ _ ↦ c) sMax (fun _ s _ ↦ ψ s) ℱ P₁)
    (hs0 : 0 ≤ sStar) (hsMax : ENNReal.ofReal sStar < sMax) (hfin : ψ sStar ≠ ⊤)
    (hatt : rateFun sMax ψ c = ENNReal.ofReal (sStar * c - (ψ sStar).toReal))
    (hval_nn : 0 ≤ sStar * c - (ψ sStar).toReal)
    {t : ℕ} (ht : 0 < t) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (htc : Real.log (1 / α) ≤ (t : ℝ) * c) :
    fixedHorizonTypeII P₁ E t α ≤
      α ^ (-sStar) * Real.exp (-(t : ℝ) * (rateFun sMax ψ c).toReal) :=
  (homogeneous_typeII_bound hE hE_lt hψ ht hα0 hα1).2.trans
    (threshold_price_rate_le hs0 hsMax hfin hatt hval_nn ht hα0 htc).1

/-- **Curvature remainder of the threshold price** (proof of `prp:price`, `rem:price`): if
`f(x)` is `C¹` on `[c - h, c]` and twice differentiable on `(c - h, c)` with `f'(c) = sStar`,
then the loss `t * (f(c - h) - f(c) + h * sStar)` equals `(ℓ^2 / (2 t)) * f''(ζ)` for some
`ζ ∈ (c - h, c)` (where `h = ℓ / t > 0`). -/
theorem threshold_price_taylor_loss {f : ℝ → ℝ} {c sStar ℓ : ℝ} {t : ℕ}
    (ht : 0 < t) (hℓ : 0 < ℓ)
    (hcont : ContinuousOn f (Icc (c - ℓ / t) c))
    (hdiff1 : DifferentiableOn ℝ f (Icc (c - ℓ / t) c))
    (hcont1 : ContinuousOn (deriv f) (Icc (c - ℓ / t) c))
    (hdiff2 : DifferentiableOn ℝ (deriv f) (Ioo (c - ℓ / t) c))
    (hderiv_c : deriv f c = sStar) :
    ∃ ζ ∈ Ioo (c - ℓ / t) c,
      (t : ℝ) * (f (c - ℓ / t) - f c + (ℓ / t) * sStar) =
        ℓ ^ 2 / (2 * (t : ℝ)) * deriv (deriv f) ζ := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set h : ℝ := ℓ / t
  have hh_pos : 0 < h := div_pos hℓ ht_pos
  have hlt : c - h < c := sub_lt_self c hh_pos
  let g : ℝ → ℝ := fun u ↦ f u - f c - sStar * (u - c)
  let q : ℝ → ℝ := fun u ↦ (u - c) ^ 2
  have hg_cont : ContinuousOn g (Icc (c - h) c) :=
    (hcont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hq_cont : ContinuousOn q (Icc (c - h) c) :=
    (continuousOn_id.sub continuousOn_const).pow 2
  have hg_deriv : ∀ u ∈ Ioo (c - h) c, HasDerivAt g (deriv f u - sStar) u := fun u hu ↦ by
    have hf_u : DifferentiableAt ℝ f u :=
      hdiff1.differentiableAt (Icc_mem_nhds hu.1 hu.2)
    have h1 : HasDerivAt (fun x ↦ f x - f c) (deriv f u) u := hf_u.hasDerivAt.sub_const _
    have h2 : HasDerivAt (fun x ↦ sStar * (x - c)) (sStar * 1) u :=
      ((hasDerivAt_id u).sub_const c).const_mul sStar
    simpa [g, mul_one] using h1.fun_sub h2
  have hq_deriv : ∀ u ∈ Ioo (c - h) c, HasDerivAt q (2 * (u - c)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - c) 1 u := (hasDerivAt_id u).sub_const c
    have h2 := h1.fun_mul h1
    have hq_eq : q = fun x ↦ (x - c) * (x - c) := by ext x; exact sq (x - c)
    rw [hq_eq]
    convert h2 using 1
    ring
  obtain ⟨ξ, hξ, hEq1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g (fun u ↦ deriv f u - sStar)
    hlt hg_cont hg_deriv q (fun u ↦ 2 * (u - c)) hq_cont hq_deriv
  have hgc : g c = 0 := by simp [g]
  have hqc : q c = 0 := by simp [q]
  have hq_ch : q (c - h) = h ^ 2 := by simp [q]
  have hξ_lt : ξ < c := hξ.2
  have hcont_d : ContinuousOn (deriv f) (Icc ξ c) := hcont1.mono (Icc_subset_Icc hξ.1.le le_rfl)
  have hdiff_d : DifferentiableOn ℝ (deriv f) (Ioo ξ c) :=
    hdiff2.mono (Ioo_subset_Ioo hξ.1.le le_rfl)
  obtain ⟨ζ, hζ, hEq2⟩ := exists_deriv_eq_slope (deriv f) hξ_lt hcont_d hdiff_d
  refine ⟨ζ, ⟨hξ.1.trans hζ.1, hζ.2⟩, ?_⟩
  have hξ_ne : ξ - c ≠ 0 := (sub_neg.mpr hξ_lt).ne
  have h2_eq : deriv f ξ - sStar = (ξ - c) * deriv (deriv f) ζ := by
    rw [hderiv_c] at hEq2
    have hmul := congrArg (· * (c - ξ)) hEq2
    rw [div_mul_cancel₀ _ (sub_pos.mpr hξ_lt).ne'] at hmul
    linarith
  rw [hgc, hqc, hq_ch, h2_eq] at hEq1
  have hg_val : g (c - h) = h ^ 2 / 2 * deriv (deriv f) ζ := by
    have hmul : (2 * (ξ - c)) * g (c - h) = (2 * (ξ - c)) * (h ^ 2 / 2 * deriv (deriv f) ζ) := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hξ_ne) hmul
  have hg_lhs : g (c - h) = f (c - h) - f c + h * sStar := by
    dsimp only [g]; ring
  rw [hg_lhs] at hg_val
  calc
    (t : ℝ) * (f (c - h) - f c + h * sStar) = (t : ℝ) * (h ^ 2 / 2 * deriv (deriv f) ζ) := by
      rw [hg_val]
    _ = ℓ ^ 2 / (2 * (t : ℝ)) * deriv (deriv f) ζ := by
      dsimp only [h]; field_simp [ht_pos.ne']

end ThresholdPrice

end Papers.arxiv_2609_27766
