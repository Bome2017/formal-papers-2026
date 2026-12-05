module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, "Mean field games as a
   tool for AI safety: a worked example from the July 2026 Hugging Face incident",
   arXiv:2610.00902, https://arxiv.org/abs/2610.00902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00902.Defs
public import PaperLib.LinearAlgebra.Matrix.Metzler

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Lattice

/-!
# Endogenous Capability Extension and Metzler Comparison (`arXiv:2610.00902`)

Formalization of the endogenous two-state capability extension (`§8`, `sec:capability`,
`sec:extfindings`) and Appendix B.1 (`app:capability`) of
`huggingface-mfg-v4.tex`:

* Searching mass `searchingMass` (Eq. (8.1)), cumulative capability hazard `capSigma`,
  post-capability values `capW1`/`capX1`/`capG1` (Eq. (B.1)), and pre-capability values
  `capW0`/`capX0`/`capG0` (Eq. (B.2)).
* ODE characterization, uniqueness, invariance `capW0 = capW1`, and exact single-integral
  representation `capG0_eq_integral` in terms of `capBeta0` and `capG1`.
* Sign of `X_1 - X_0`: `capX1_ge_capX0_of_le` on `\varepsilon a \Pi \le \eta h` and the explicit
  counterexample `exists_capX1_lt_capX0` outside that region.
* Time-varying Metzler comparison (`metzler_ode_nonneg`, `metzler_ode_pos`) using canonical
  `Matrix.IsMetzler`, yielding `thm_pi_finite_public_states` for arbitrary finite public states.
* Two-threshold split (`piStarStar_cap_lt`, `capG_nonpos_of_le_piStarStar1`,
  `capG_neg_of_lt_piStarStar1`, `capG0_zero_att_eq_base`, `capG0_zero_att_pos_iff`).
* Two-regime discrete obstacle continuation recursion (`twoRegimeContinuation`) and exact
  single-regime degeneracy (`twoRegimeContinuation_eq_single_of_eq`).
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory Set Filter
open scoped intervalIntegral Topology

/-! ### 1. Searching Mass and Two-State Capability Values (Eq. (8.1)–Eq. (B.2)) -/

section CapabilityDefs

/-- Mass of searching agents `S_t = \Att_t + \theta (M_t - \Att_t)` (Eq. (8.1)). -/
def searchingMass (Att M : ℝ → ℝ) (θ : ℝ) (t : ℝ) : ℝ :=
  Att t + θ * (M t - Att t)

theorem searchingMass_def (Att M : ℝ → ℝ) (θ : ℝ) :
    searchingMass Att M θ = fun t ↦ Att t + θ * (M t - Att t) := by rfl

theorem searchingMass_apply (Att M : ℝ → ℝ) (θ : ℝ) (t : ℝ) :
    searchingMass Att M θ t = Att t + θ * (M t - Att t) := by rfl

@[simp, grind =] theorem searchingMass_zero_theta (Att M : ℝ → ℝ) (t : ℝ) :
    searchingMass Att M 0 t = Att t := by simp [searchingMass_apply]

@[simp, grind =] theorem searchingMass_one_theta (Att M : ℝ → ℝ) (t : ℝ) :
    searchingMass Att M 1 t = M t := by simp [searchingMass_apply]

/-- `searchingMass` is nonnegative for `θ ∈ [0, 1]` and nonnegative `Att t`, `M t`. -/
theorem searchingMass_nonneg {Att M : ℝ → ℝ} {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hAtt : 0 ≤ Att t) (hM : 0 ≤ M t) : 0 ≤ searchingMass Att M θ t := by
  have heq : searchingMass Att M θ t = (1 - θ) * Att t + θ * M t := by
    rw [searchingMass_apply]; ring
  rw [heq]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hAtt) (mul_nonneg hθ0 hM)

/-- Continuity of `searchingMass` along continuous `Att` and `M`. -/
theorem continuousOn_searchingMass {Att M : ℝ → ℝ} {θ : ℝ} {s : Set ℝ}
    (hAtt : ContinuousOn Att s) (hM : ContinuousOn M s) :
    ContinuousOn (searchingMass Att M θ) s := by
  have h : ContinuousOn (fun t ↦ Att t + θ * (M t - Att t)) s :=
    hAtt.add (continuousOn_const.mul (hM.sub hAtt))
  exact h.congr fun t _ ↦ searchingMass_apply Att M θ t

/-- Cumulative capability-flip hazard over `[t, s]`, `\Sigma(t, s) = \int_t^s c S_u\,du`. -/
noncomputable def capSigma (Att M : ℝ → ℝ) (c θ t s : ℝ) : ℝ :=
  ∫ u in t..s, c * searchingMass Att M θ u

theorem capSigma_apply (Att M : ℝ → ℝ) (c θ t s : ℝ) :
    capSigma Att M c θ t s = ∫ u in t..s, c * searchingMass Att M θ u := by rfl

@[simp, grind =] theorem capSigma_self (Att M : ℝ → ℝ) (c θ t : ℝ) :
    capSigma Att M c θ t t = 0 := by rw [capSigma_apply, intervalIntegral.integral_same]

@[simp, grind =] theorem capSigma_zero_rate (Att M : ℝ → ℝ) (θ t s : ℝ) :
    capSigma Att M 0 θ t s = 0 := by simp [capSigma_apply]

/-- Post-capability (`C = 1`) non-attacker value `W_1(t, τ)` (Eq. (B.1)). -/
noncomputable def capW1 (Att : ℝ → ℝ) (π a h t τ : ℝ) : ℝ :=
  nonAttackerValue Att π a h t τ

theorem capW1_apply (Att : ℝ → ℝ) (π a h t τ : ℝ) :
    capW1 Att π a h t τ = nonAttackerValue Att π a h t τ := by rfl

@[simp, grind =] theorem capW1_self (Att : ℝ → ℝ) (π a h τ : ℝ) :
    capW1 Att π a h τ τ = (1 - π) * h := by rw [capW1_apply, nonAttackerValue_self]

/-- Post-capability (`C = 1`) attacker value `X_1(t, τ)` (Eq. (B.1)). -/
noncomputable def capX1 (Att M : ℝ → ℝ) (π ψ₁ η a ε h t τ : ℝ) : ℝ :=
  attackerValue Att M π ψ₁ η a ε h t τ

theorem capX1_apply (Att M : ℝ → ℝ) (π ψ₁ η a ε h t τ : ℝ) :
    capX1 Att M π ψ₁ η a ε h t τ = attackerValue Att M π ψ₁ η a ε h t τ := by rfl

@[simp, grind =] theorem capX1_self (Att M : ℝ → ℝ) (π ψ₁ η a ε h τ : ℝ) :
    capX1 Att M π ψ₁ η a ε h τ τ = (1 - π) * h := by rw [capX1_apply, attackerValue_self]

/-- Post-capability (`C = 1`) attack gain `G_1(t, τ) = X_1(t, τ) - W_1(t, τ)`. -/
noncomputable def capG1 (Att M : ℝ → ℝ) (π ψ₁ η a ε h t τ : ℝ) : ℝ :=
  attackGain Att M π ψ₁ η a ε h t τ

theorem capG1_apply (Att M : ℝ → ℝ) (π ψ₁ η a ε h t τ : ℝ) :
    capG1 Att M π ψ₁ η a ε h t τ = attackGain Att M π ψ₁ η a ε h t τ := by rfl

@[simp, grind =] theorem capG1_self (Att M : ℝ → ℝ) (π ψ₁ η a ε h τ : ℝ) :
    capG1 Att M π ψ₁ η a ε h τ τ = 0 := by rw [capG1_apply, attackGain_self]

theorem capG1_eq_sub (Att M : ℝ → ℝ) (π ψ₁ η a ε h t τ : ℝ) :
    capG1 Att M π ψ₁ η a ε h t τ =
      capX1 Att M π ψ₁ η a ε h t τ - capW1 Att π a h t τ := by
  rw [capG1_apply, attackGain_apply, capX1_apply, capW1_apply]

/-- Pre-capability (`C = 0`) non-attacker value `W_0(t, τ)` solving Eq. (B.2). -/
noncomputable def capW0 (Att M : ℝ → ℝ) (π a h c θ t τ : ℝ) : ℝ :=
  (1 - π) * h * Real.exp (-(phiInterval Att a t τ + capSigma Att M c θ t τ)) +
    ∫ s in t..τ,
      Real.exp (-(phiInterval Att a t s + capSigma Att M c θ t s)) *
        (a * Att s * h + c * searchingMass Att M θ s * capW1 Att π a h s τ)

theorem capW0_apply (Att M : ℝ → ℝ) (π a h c θ t τ : ℝ) :
    capW0 Att M π a h c θ t τ =
      (1 - π) * h * Real.exp (-(phiInterval Att a t τ + capSigma Att M c θ t τ)) +
        ∫ s in t..τ,
          Real.exp (-(phiInterval Att a t s + capSigma Att M c θ t s)) *
            (a * Att s * h + c * searchingMass Att M θ s * capW1 Att π a h s τ) := by rfl

@[simp, grind =] theorem capW0_self (Att M : ℝ → ℝ) (π a h c θ τ : ℝ) :
    capW0 Att M π a h c θ τ τ = (1 - π) * h := by simp [capW0_apply]

/-- Pre-capability (`C = 0`) attacker value `X_0(t, τ)` solving Eq. (B.2). -/
noncomputable def capX0 (Att M : ℝ → ℝ) (π ψ₀ ψ₁ η a ε h c θ t τ : ℝ) : ℝ :=
  (1 - π) * h *
      Real.exp (-((ψ₀ + η) * (τ - t) + phiInterval Att a t τ + capSigma Att M c θ t τ)) +
    ∫ s in t..τ,
      Real.exp (-((ψ₀ + η) * (s - t) + phiInterval Att a t s + capSigma Att M c θ t s)) *
        ((ψ₀ + a * Att s) * h + ε * a * socialValue π h M s +
          c * searchingMass Att M θ s * capX1 Att M π ψ₁ η a ε h s τ)

theorem capX0_apply (Att M : ℝ → ℝ) (π ψ₀ ψ₁ η a ε h c θ t τ : ℝ) :
    capX0 Att M π ψ₀ ψ₁ η a ε h c θ t τ =
      (1 - π) * h *
          Real.exp (-((ψ₀ + η) * (τ - t) + phiInterval Att a t τ + capSigma Att M c θ t τ)) +
        ∫ s in t..τ,
          Real.exp (-((ψ₀ + η) * (s - t) + phiInterval Att a t s + capSigma Att M c θ t s)) *
            ((ψ₀ + a * Att s) * h + ε * a * socialValue π h M s +
              c * searchingMass Att M θ s * capX1 Att M π ψ₁ η a ε h s τ) := by rfl

@[simp, grind =] theorem capX0_self (Att M : ℝ → ℝ) (π ψ₀ ψ₁ η a ε h c θ τ : ℝ) :
    capX0 Att M π ψ₀ ψ₁ η a ε h c θ τ τ = (1 - π) * h := by simp [capX0_apply]

/-- Pre-capability (`C = 0`) attack gain `G_0(t, τ) := X_0(t, τ) - W_0(t, τ)`. -/
noncomputable def capG0 (Att M : ℝ → ℝ) (π ψ₀ ψ₁ η a ε h c θ t τ : ℝ) : ℝ :=
  capX0 Att M π ψ₀ ψ₁ η a ε h c θ t τ - capW0 Att M π a h c θ t τ

theorem capG0_apply (Att M : ℝ → ℝ) (π ψ₀ ψ₁ η a ε h c θ t τ : ℝ) :
    capG0 Att M π ψ₀ ψ₁ η a ε h c θ t τ =
      capX0 Att M π ψ₀ ψ₁ η a ε h c θ t τ - capW0 Att M π a h c θ t τ := by rfl

@[simp, grind =] theorem capG0_self (Att M : ℝ → ℝ) (π ψ₀ ψ₁ η a ε h c θ τ : ℝ) :
    capG0 Att M π ψ₀ ψ₁ η a ε h c θ τ τ = 0 := by
  rw [capG0_apply, capX0_self, capW0_self, sub_self]

/-- Source term `\beta_0(s, \tau)` in the single-integral gain representation
(`app:capability`). -/
noncomputable def capBeta0 (Att M : ℝ → ℝ) (π ψ₀ η a ε h s τ : ℝ) : ℝ :=
  (ψ₀ + η) * π * h * Real.exp (-phiInterval Att a s τ) + ε * a * socialValue π h M s - η * h

theorem capBeta0_apply (Att M : ℝ → ℝ) (π ψ₀ η a ε h s τ : ℝ) :
    capBeta0 Att M π ψ₀ η a ε h s τ =
      (ψ₀ + η) * π * h * Real.exp (-phiInterval Att a s τ) +
        ε * a * socialValue π h M s - η * h := by rfl

end CapabilityDefs

/-! ### 2. Backward Linear ODE Engine, `W_0 = W_1`, and Gain Representation -/

section CapabilityODEs

private lemma integral_hasDerivWithinAt_Icc {f : ℝ → ℝ} {t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hf : ContinuousOn f (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ ∫ u in t₀..r, f u) (f t) (Icc t₀ τ) t := by
  have : Fact (t ∈ Icc t₀ τ) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.intervalIntegrable_of_Icc ht₀τ).mono_set
      (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) ht))
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private lemma integral_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x ≤ 0) : ∫ x in a..b, f x ≤ 0 := by
  have hnn : 0 ≤ ∫ x in a..b, -f x :=
    intervalIntegral.integral_nonneg hab fun x hx ↦ neg_nonneg.mpr (hf x hx)
  rw [intervalIntegral.integral_neg] at hnn; linarith

private lemma integral_neg_of_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hneg : ∀ x ∈ Icc a b, f x < 0) :
    ∫ x in a..b, f x < 0 := by
  have hfn : ContinuousOn (fun x ↦ -f x) (Icc a b) := hf.neg
  have hpos := intervalIntegral.integral_pos hab hfn
    (fun x hx ↦ neg_nonneg.mpr (hneg x ⟨hx.1.le, hx.2⟩).le)
    ⟨a, left_mem_Icc.mpr hab.le, neg_pos.mpr (hneg a (left_mem_Icc.mpr hab.le))⟩
  rw [intervalIntegral.integral_neg] at hpos; linarith

private lemma continuousOn_scaled_socialValue {M : ℝ → ℝ} {π a ε h : ℝ} {s : Set ℝ}
    (hM : ContinuousOn M s) : ContinuousOn (fun r ↦ ε * a * socialValue π h M r) s := by
  have h' : ContinuousOn (fun r ↦ (ε * a * (π * h)) * M r) s := continuousOn_const.mul hM
  exact h'.congr fun r _ ↦ by rw [socialValue_apply]; ring

private lemma continuousOn_phiInterval_right {Att : ℝ → ℝ} {a t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) :
    ContinuousOn (fun s ↦ phiInterval Att a t s) (Icc t τ) := by
  have hint : IntervalIntegrable (fun u ↦ a * Att u) volume t τ :=
    (continuousOn_const.mul hAtt).intervalIntegrable_of_Icc htτ
  simpa [phiInterval_apply, uIcc_of_le htτ] using
    intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc

private lemma continuousOn_capSigma_right {Att M : ℝ → ℝ} {c θ t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    ContinuousOn (fun s ↦ capSigma Att M c θ t s) (Icc t τ) := by
  have hint : IntervalIntegrable (fun u ↦ c * searchingMass Att M θ u) volume t τ :=
    (continuousOn_const.mul (continuousOn_searchingMass hAtt hM)).intervalIntegrable_of_Icc htτ
  simpa [capSigma_apply, uIcc_of_le htτ] using
    intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc

private lemma continuousOn_capBeta0 {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    ContinuousOn (fun s ↦ capBeta0 Att M π ψ η a ε h s τ) (Icc t τ) := by
  have hphi := continuousOn_phiInterval_right (a := a) htτ hAtt
  have hexp : ContinuousOn (fun s ↦ Real.exp (-phiInterval Att a s τ)) (Icc t τ) := by
    have hbase : ContinuousOn (fun s ↦ Real.exp (phiInterval Att a t s - phiInterval Att a t τ))
        (Icc t τ) := Real.continuous_exp.comp_continuousOn (hphi.sub continuousOn_const)
    refine hbase.congr fun s hs ↦ ?_
    have hint : IntervalIntegrable Att volume t τ := hAtt.intervalIntegrable_of_Icc htτ
    have hadd := phiInterval_add Att a
      (hint.mono_set (uIcc_of_le htτ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr htτ) hs))
      (hint.mono_set (uIcc_of_le htτ ▸ Set.uIcc_subset_Icc hs (right_mem_Icc.mpr htτ)))
    congr 1; linarith
  have h1 : ContinuousOn (fun s ↦ (ψ + η) * π * h * Real.exp (-phiInterval Att a s τ) +
      ε * a * socialValue π h M s - η * h) (Icc t τ) :=
    ((continuousOn_const.mul hexp).add (continuousOn_scaled_socialValue hM)).sub continuousOn_const
  exact h1.congr fun s _ ↦ capBeta0_apply ..

private lemma continuousOn_capG1 {Att M : ℝ → ℝ} {π ψ₁ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    ContinuousOn (fun s ↦ capG1 Att M π ψ₁ η a ε h s τ) (Icc t τ) := by
  have h1 : ContinuousOn (fun s ↦ attackerValue Att M π ψ₁ η a ε h s τ -
      nonAttackerValue Att π a h s τ) (Icc t τ) :=
    (continuousOn_attackerValue htτ (hAtt.intervalIntegrable_of_Icc htτ)
      (hM.intervalIntegrable_of_Icc htτ)).sub (continuousOn_nonAttackerValue htτ hAtt)
  exact h1.congr fun s _ ↦ by rw [capG1_apply, attackGain_apply]

private lemma integral_const_add_phi_add_sigma {Att M : ℝ → ℝ} {k a c θ t₀ τ r s : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hr : r ∈ Icc t₀ τ) (hs : s ∈ Icc t₀ τ) :
    ∫ u in r..s, (k + a * Att u + c * searchingMass Att M θ u) =
      k * (s - r) + phiInterval Att a r s + capSigma Att M c θ r s := by
  have h1 : IntervalIntegrable (fun u ↦ a * Att u) volume r s :=
    ((continuousOn_const.mul hAtt).intervalIntegrable_of_Icc ht₀τ).mono_set
      (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc hr hs)
  have h2 : IntervalIntegrable (fun u ↦ c * searchingMass Att M θ u) volume r s :=
    ((continuousOn_const.mul (continuousOn_searchingMass hAtt hM)).intervalIntegrable_of_Icc
      ht₀τ).mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc hr hs)
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add h1) h2,
    intervalIntegral.integral_add intervalIntegrable_const h1,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm, phiInterval_apply, capSigma_apply]

private lemma eq_zero_of_backward_linear_ode {D c : ℝ → ℝ} {t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hD_cont : ContinuousOn D (Icc t₀ τ)) (hc_cont : ContinuousOn c (Icc t₀ τ))
    (hD_term : D τ = 0) (hD_deriv : ∀ t ∈ Ioo t₀ τ, HasDerivAt D (c t * D t) t) :
    EqOn D (fun _ ↦ 0) (Icc t₀ τ) := by
  let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, c u
  let F : ℝ → ℝ := fun r ↦ Real.exp (-g r) * D r
  have hg_cont : ContinuousOn g (Icc t₀ τ) := by
    have hc_int : IntervalIntegrable c volume t₀ τ := hc_cont.intervalIntegrable_of_Icc ht₀τ
    simpa [g, uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' hc_int left_mem_uIcc
  have hF_cont : ContinuousOn F (Icc t₀ τ) :=
    (Real.continuous_exp.comp_continuousOn hg_cont.neg).mul hD_cont
  have hF_has : ∀ t ∈ interior (Icc t₀ τ), HasDerivAt F 0 t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hg' := (integral_hasDerivWithinAt_Icc ht₀τ hc_cont (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    exact (hg'.neg.exp.mul (hD_deriv t ht)).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₀ τ) hF_cont
    (fun t ht ↦ (hF_has t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hF_has t ht).deriv])
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ τ) hF_cont
    (fun t ht ↦ (hF_has t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hF_has t ht).deriv])
  intro t ht
  have hFt : F t = F τ := le_antisymm (hmono ht (right_mem_Icc.mpr ht₀τ) ht.2)
    (hanti ht (right_mem_Icc.mpr ht₀τ) ht.2)
  have h0 : Real.exp (-g t) * D t = 0 := by simpa [F, hD_term] using hFt
  exact (mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _)

private noncomputable def backwardLinear (lam f : ℝ → ℝ) (vτ t τ : ℝ) : ℝ :=
  vτ * Real.exp (-(∫ u in t..τ, lam u)) +
    ∫ s in t..τ, Real.exp (-(∫ u in t..s, lam u)) * f s

private lemma backwardLinear_factor_eqOn {lam f : ℝ → ℝ} {vτ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hlam : ContinuousOn lam (Icc t₀ τ)) (hf : ContinuousOn f (Icc t₀ τ)) :
    let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, lam u
    let E : ℝ → ℝ := fun r ↦ Real.exp (g r)
    let q : ℝ → ℝ := fun s ↦ Real.exp (-g s) * f s
    EqOn (fun r ↦ backwardLinear lam f vτ r τ)
      (fun r ↦ E r * (vτ * Real.exp (-g τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..r, q s)))
      (Icc t₀ τ) := by
  intro g E q r hr
  dsimp only
  have hlam_int : IntervalIntegrable lam volume t₀ τ := hlam.intervalIntegrable_of_Icc ht₀τ
  have hg_cont : ContinuousOn g (Icc t₀ τ) := by
    simpa [g, uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' hlam_int left_mem_uIcc
  have hsub : ∀ s ∈ Icc t₀ τ, ∫ u in r..s, lam u = g s - g r := fun s hs ↦
    (intervalIntegral.integral_interval_sub_left
      (hlam_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hs))
      (hlam_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hr))).symm
  have hterm : vτ * Real.exp (-(∫ u in r..τ, lam u)) = E r * (vτ * Real.exp (-g τ)) := by
    rw [hsub τ (right_mem_Icc.mpr ht₀τ)]
    have hexp : Real.exp (-(g τ - g r)) = E r * Real.exp (-g τ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hint :
      (∫ s in r..τ, Real.exp (-(∫ u in r..s, lam u)) * f s) = E r * ∫ s in r..τ, q s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [hsub s ((uIcc_subset_Icc hr (right_mem_Icc.mpr ht₀τ)) hs)]
    have hexp : Real.exp (-(g s - g r)) = E r * Real.exp (-g s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; simp only [q]; ring
  have hq_int : IntervalIntegrable q volume t₀ τ :=
    ((Real.continuous_exp.comp_continuousOn hg_cont.neg).mul hf).intervalIntegrable_of_Icc ht₀τ
  have hq1 := hq_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hr)
  rw [backwardLinear, hterm, hint, ← mul_add,
    (intervalIntegral.integral_interval_sub_left hq_int hq1).symm]

private lemma hasDerivWithinAt_backwardLinear {lam f : ℝ → ℝ} {vτ t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hlam : ContinuousOn lam (Icc t₀ τ)) (hf : ContinuousOn f (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ backwardLinear lam f vτ r τ)
      (lam t * backwardLinear lam f vτ t τ - f t) (Icc t₀ τ) t := by
  let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, lam u
  let E : ℝ → ℝ := fun r ↦ Real.exp (g r)
  let q : ℝ → ℝ := fun s ↦ Real.exp (-g s) * f s
  have hg_cont : ContinuousOn g (Icc t₀ τ) := by
    have hlam_int : IntervalIntegrable lam volume t₀ τ := hlam.intervalIntegrable_of_Icc ht₀τ
    simpa [g, uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' hlam_int left_mem_uIcc
  have hq_cont : ContinuousOn q (Icc t₀ τ) :=
    (Real.continuous_exp.comp_continuousOn hg_cont.neg).mul hf
  have heq := backwardLinear_factor_eqOn (vτ := vτ) ht₀τ hlam hf
  have hd_E : HasDerivWithinAt E (E t * lam t) (Icc t₀ τ) t := by
    simpa [E] using (integral_hasDerivWithinAt_Icc ht₀τ hlam ht).exp
  have hd_inner : HasDerivWithinAt
      (fun r ↦ vτ * Real.exp (-g τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..r, q s))
      (-q t) (Icc t₀ τ) t := by
    simpa using ((integral_hasDerivWithinAt_Icc ht₀τ hq_cont ht).const_sub
      (∫ s in t₀..τ, q s)).const_add (vτ * Real.exp (-g τ))
  have hd := (hd_E.mul hd_inner).congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht
  refine hd.congr_deriv ?_
  have hval : backwardLinear lam f vτ t τ =
      E t * (vτ * Real.exp (-g τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s)) := heq ht
  have hcancel : E t * Real.exp (-g t) = 1 := by
    simp only [E, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hval]
  calc
    E t * lam t * (vτ * Real.exp (-g τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s)) + E t * -q t
        = lam t * (E t * (vτ * Real.exp (-g τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s))) -
            (E t * Real.exp (-g t)) * f t := by simp only [q]; ring
    _ = lam t * (E t * (vτ * Real.exp (-g τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s))) -
          f t := by rw [hcancel, one_mul]

private lemma eq_backwardLinear_of_ode {lam f V : ℝ → ℝ} {vτ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hlam : ContinuousOn lam (Icc t₀ τ)) (hf : ContinuousOn f (Icc t₀ τ))
    (hV_cont : ContinuousOn V (Icc t₀ τ)) (hV_term : V τ = vτ)
    (hV_ode : ∀ t ∈ Ioo t₀ τ, HasDerivAt V (lam t * V t - f t) t) :
    EqOn V (fun r ↦ backwardLinear lam f vτ r τ) (Icc t₀ τ) := by
  let D : ℝ → ℝ := fun r ↦ V r - backwardLinear lam f vτ r τ
  have hB_cont : ContinuousOn (fun r ↦ backwardLinear lam f vτ r τ) (Icc t₀ τ) :=
    fun _ hr ↦ (hasDerivWithinAt_backwardLinear ht₀τ hlam hf hr).continuousWithinAt
  have hD_cont : ContinuousOn D (Icc t₀ τ) := hV_cont.sub hB_cont
  have hD := eq_zero_of_backward_linear_ode ht₀τ hD_cont hlam
    (by simp [D, backwardLinear, hV_term]) fun t ht ↦ by
      have hB := (hasDerivWithinAt_backwardLinear (vτ := vτ) ht₀τ hlam hf
        (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      exact ((hV_ode t ht).sub hB).congr_deriv (by simp only [D]; ring)
  intro t ht
  exact sub_eq_zero.mp (hD ht)

private lemma backwardLinear_nonneg {lam f : ℝ → ℝ} {vτ t τ : ℝ} (htτ : t ≤ τ)
    (hvτ : 0 ≤ vτ) (hf : ∀ s ∈ Icc t τ, 0 ≤ f s) :
    0 ≤ backwardLinear lam f vτ t τ :=
  add_nonneg (mul_nonneg hvτ (Real.exp_pos _).le)
    (intervalIntegral.integral_nonneg htτ fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hf s hs))

private lemma capW0_eq_backwardLinear {Att M : ℝ → ℝ} {π a h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) :
    EqOn (fun r ↦ capW0 Att M π a h c θ r τ)
      (fun r ↦ backwardLinear (fun u ↦ 0 + a * Att u + c * searchingMass Att M θ u)
        (fun s ↦ a * Att s * h + c * searchingMass Att M θ s * capW1 Att π a h s τ)
        ((1 - π) * h) r τ) (Icc t₀ τ) := fun r hr ↦ by
  dsimp only
  have hadd : ∀ s ∈ Icc t₀ τ,
      ∫ u in r..s, (0 + a * Att u + c * searchingMass Att M θ u) =
        phiInterval Att a r s + capSigma Att M c θ r s := fun s hs ↦ by
    simpa using integral_const_add_phi_add_sigma (k := 0) ht₀τ hAtt hM hr hs
  rw [capW0_apply, backwardLinear, hadd τ (right_mem_Icc.mpr ht₀τ)]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [hadd s ((uIcc_subset_Icc hr (right_mem_Icc.mpr ht₀τ)) hs)]

private lemma capX0_eq_backwardLinear {Att M : ℝ → ℝ} {π ψ₀ ψ₁ η a ε h c θ t₀ τ : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) :
    EqOn (fun r ↦ capX0 Att M π ψ₀ ψ₁ η a ε h c θ r τ)
      (fun r ↦ backwardLinear (fun u ↦ (ψ₀ + η) + a * Att u + c * searchingMass Att M θ u)
        (fun s ↦ (ψ₀ + a * Att s) * h + ε * a * socialValue π h M s +
          c * searchingMass Att M θ s * capX1 Att M π ψ₁ η a ε h s τ)
        ((1 - π) * h) r τ) (Icc t₀ τ) := fun r hr ↦ by
  dsimp only
  rw [capX0_apply, backwardLinear,
    integral_const_add_phi_add_sigma ht₀τ hAtt hM hr (right_mem_Icc.mpr ht₀τ)]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [integral_const_add_phi_add_sigma ht₀τ hAtt hM hr
    ((uIcc_subset_Icc hr (right_mem_Icc.mpr ht₀τ)) hs)]

/-- `capW0` solves Eq. (B.2) within `[t₀, τ]`. -/
theorem hasDerivWithinAt_capW0 {Att M : ℝ → ℝ} {π a h c θ t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ capW0 Att M π a h c θ r τ)
      (-(a * Att t) * (h - capW0 Att M π a h c θ t τ) -
        c * searchingMass Att M θ t *
          (capW1 Att π a h t τ - capW0 Att M π a h c θ t τ)) (Icc t₀ τ) t := by
  let lam : ℝ → ℝ := fun u ↦ 0 + a * Att u + c * searchingMass Att M θ u
  let src : ℝ → ℝ := fun s ↦ a * Att s * h + c * searchingMass Att M θ s * capW1 Att π a h s τ
  have hW1 : ContinuousOn (fun s ↦ capW1 Att π a h s τ) (Icc t₀ τ) :=
    (continuousOn_nonAttackerValue ht₀τ hAtt).congr fun s _ ↦ capW1_apply ..
  have hlam : ContinuousOn lam (Icc t₀ τ) :=
    (continuousOn_const.add (continuousOn_const.mul hAtt)).add
      (continuousOn_const.mul (continuousOn_searchingMass hAtt hM))
  have hsrc : ContinuousOn src (Icc t₀ τ) :=
    ((continuousOn_const.mul hAtt).mul continuousOn_const).add
      ((continuousOn_const.mul (continuousOn_searchingMass hAtt hM)).mul hW1)
  have heq := capW0_eq_backwardLinear (π := π) (a := a) (h := h) (c := c) (θ := θ) ht₀τ hAtt hM
  have hd := hasDerivWithinAt_backwardLinear (vτ := (1 - π) * h) ht₀τ hlam hsrc ht
  refine (hd.congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht).congr_deriv ?_
  have hval : capW0 Att M π a h c θ t τ = backwardLinear lam src ((1 - π) * h) t τ := heq ht
  rw [hval]; simp only [lam, src]; ring

/-- Continuity of `capW0` along continuous `Att` and `M`. -/
theorem continuousOn_capW0 {Att M : ℝ → ℝ} {π a h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) :
    ContinuousOn (fun r ↦ capW0 Att M π a h c θ r τ) (Icc t₀ τ) :=
  fun _ hr ↦ (hasDerivWithinAt_capW0 ht₀τ hAtt hM hr).continuousWithinAt

/-- Uniqueness for the `W_0` equation in Eq. (B.2). -/
theorem eq_capW0_of_ode {Att M W : ℝ → ℝ} {π a h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hW_cont : ContinuousOn W (Icc t₀ τ)) (hW_term : W τ = (1 - π) * h)
    (hW_ode : ∀ t ∈ Ioo t₀ τ,
      HasDerivAt W (-(a * Att t) * (h - W t) -
        c * searchingMass Att M θ t * (capW1 Att π a h t τ - W t)) t) :
    EqOn W (fun r ↦ capW0 Att M π a h c θ r τ) (Icc t₀ τ) := by
  let D : ℝ → ℝ := fun r ↦ W r - capW0 Att M π a h c θ r τ
  have hD_cont : ContinuousOn D (Icc t₀ τ) := hW_cont.sub (continuousOn_capW0 ht₀τ hAtt hM)
  have hlam : ContinuousOn (fun u ↦ a * Att u + c * searchingMass Att M θ u) (Icc t₀ τ) :=
    (continuousOn_const.mul hAtt).add (continuousOn_const.mul (continuousOn_searchingMass hAtt hM))
  have hD := eq_zero_of_backward_linear_ode ht₀τ hD_cont
    hlam (by simp [D, hW_term]) fun t ht ↦ by
      have hV := (hasDerivWithinAt_capW0 (π := π) (a := a) (h := h) (c := c) (θ := θ)
        ht₀τ hAtt hM (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      exact ((hW_ode t ht).sub hV).congr_deriv (by simp only [D]; ring)
  exact fun t ht ↦ sub_eq_zero.mp (hD ht)

/-- Non-attacker invariance (`§8.2`, `app:capability`): `W_0 = W_1` identically because `C` enters
only through `\psi`, which is absent from the non-attacker equation. -/
theorem capW0_eq_capW1 {Att M : ℝ → ℝ} {π a h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) :
    EqOn (fun r ↦ capW0 Att M π a h c θ r τ) (fun r ↦ capW1 Att π a h r τ) (Icc t₀ τ) := by
  have hW1_cont : ContinuousOn (fun r ↦ capW1 Att π a h r τ) (Icc t₀ τ) :=
    (continuousOn_nonAttackerValue ht₀τ hAtt).congr fun r _ ↦ capW1_apply ..
  exact (eq_capW0_of_ode (Att := Att) (M := M) (W := fun r ↦ capW1 Att π a h r τ)
    (π := π) (a := a) (h := h) (c := c) (θ := θ) ht₀τ hAtt hM hW1_cont (capW1_self ..)
    fun t ht ↦ ((hasDerivWithinAt_nonAttackerValue (π := π) (a := a) (h := h)
      ht₀τ hAtt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_deriv
      (by simp only [capW1_apply, sub_self, mul_zero, sub_zero])).symm

/-- `capX0` solves the pre-capability attacker ODE in Eq. (B.2) within `[t₀, τ]`. -/
theorem hasDerivWithinAt_capX0 {Att M : ℝ → ℝ} {π ψ₀ ψ₁ η a ε h c θ t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ capX0 Att M π ψ₀ ψ₁ η a ε h c θ r τ)
      ((ψ₀ + a * Att t + η) * capX0 Att M π ψ₀ ψ₁ η a ε h c θ t τ -
        (ψ₀ + a * Att t) * h - ε * a * socialValue π h M t -
        c * searchingMass Att M θ t *
          (capX1 Att M π ψ₁ η a ε h t τ - capX0 Att M π ψ₀ ψ₁ η a ε h c θ t τ))
      (Icc t₀ τ) t := by
  let lam : ℝ → ℝ := fun u ↦ (ψ₀ + η) + a * Att u + c * searchingMass Att M θ u
  let src : ℝ → ℝ := fun s ↦ (ψ₀ + a * Att s) * h + ε * a * socialValue π h M s +
    c * searchingMass Att M θ s * capX1 Att M π ψ₁ η a ε h s τ
  have hX1 : ContinuousOn (fun s ↦ capX1 Att M π ψ₁ η a ε h s τ) (Icc t₀ τ) :=
    (continuousOn_attackerValue ht₀τ (hAtt.intervalIntegrable_of_Icc ht₀τ)
      (hM.intervalIntegrable_of_Icc ht₀τ)).congr fun s _ ↦ capX1_apply ..
  have hlam : ContinuousOn lam (Icc t₀ τ) :=
    (continuousOn_const.add (continuousOn_const.mul hAtt)).add
      (continuousOn_const.mul (continuousOn_searchingMass hAtt hM))
  have hsrc : ContinuousOn src (Icc t₀ τ) :=
    (((continuousOn_const.add (continuousOn_const.mul hAtt)).mul continuousOn_const).add
      (continuousOn_scaled_socialValue hM)).add
      ((continuousOn_const.mul (continuousOn_searchingMass hAtt hM)).mul hX1)
  have heq := capX0_eq_backwardLinear (π := π) (ψ₀ := ψ₀) (ψ₁ := ψ₁) (η := η) (a := a) (ε := ε)
    (h := h) (c := c) (θ := θ) ht₀τ hAtt hM
  have hd := hasDerivWithinAt_backwardLinear (vτ := (1 - π) * h) ht₀τ hlam hsrc ht
  refine (hd.congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht).congr_deriv ?_
  have hval : capX0 Att M π ψ₀ ψ₁ η a ε h c θ t τ = backwardLinear lam src ((1 - π) * h) t τ :=
    heq ht
  rw [hval]; simp only [lam, src]; ring

/-- Continuity of `capX0` along continuous `Att` and `M`. -/
theorem continuousOn_capX0 {Att M : ℝ → ℝ} {π ψ₀ ψ₁ η a ε h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) :
    ContinuousOn (fun r ↦ capX0 Att M π ψ₀ ψ₁ η a ε h c θ r τ) (Icc t₀ τ) :=
  fun _ hr ↦ (hasDerivWithinAt_capX0 ht₀τ hAtt hM hr).continuousWithinAt

/-- Uniqueness for the `X_0` equation in Eq. (B.2). -/
theorem eq_capX0_of_ode {Att M X : ℝ → ℝ} {π ψ₀ ψ₁ η a ε h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hX_cont : ContinuousOn X (Icc t₀ τ)) (hX_term : X τ = (1 - π) * h)
    (hX_ode : ∀ t ∈ Ioo t₀ τ,
      HasDerivAt X ((ψ₀ + a * Att t + η) * X t - (ψ₀ + a * Att t) * h -
        ε * a * socialValue π h M t -
        c * searchingMass Att M θ t * (capX1 Att M π ψ₁ η a ε h t τ - X t)) t) :
    EqOn X (fun r ↦ capX0 Att M π ψ₀ ψ₁ η a ε h c θ r τ) (Icc t₀ τ) := by
  let D : ℝ → ℝ := fun r ↦ X r - capX0 Att M π ψ₀ ψ₁ η a ε h c θ r τ
  have hD_cont : ContinuousOn D (Icc t₀ τ) := hX_cont.sub (continuousOn_capX0 ht₀τ hAtt hM)
  have hlam : ContinuousOn (fun u ↦ (ψ₀ + η) + a * Att u + c * searchingMass Att M θ u)
      (Icc t₀ τ) :=
    (continuousOn_const.add (continuousOn_const.mul hAtt)).add
      (continuousOn_const.mul (continuousOn_searchingMass hAtt hM))
  have hD := eq_zero_of_backward_linear_ode ht₀τ hD_cont
    hlam (by simp [D, hX_term]) fun t ht ↦ by
      have hV := (hasDerivWithinAt_capX0 (π := π) (ψ₀ := ψ₀) (ψ₁ := ψ₁) (η := η) (a := a)
        (ε := ε) (h := h) (c := c) (θ := θ) ht₀τ hAtt hM (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
      exact ((hX_ode t ht).sub hV).congr_deriv (by simp only [D]; ring)
  exact fun t ht ↦ sub_eq_zero.mp (hD ht)

/-- Exact single-integral representation for `G_0(t, τ)` (`app:capability`, lines 3304–3308). -/
theorem capG0_eq_integral {Att M : ℝ → ℝ} {π ψ₀ ψ₁ η a ε h c θ t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    capG0 Att M π ψ₀ ψ₁ η a ε h c θ t τ =
      ∫ s in t..τ,
        Real.exp (-((ψ₀ + η) * (s - t) + phiInterval Att a t s + capSigma Att M c θ t s)) *
          (capBeta0 Att M π ψ₀ η a ε h s τ +
            c * searchingMass Att M θ s * capG1 Att M π ψ₁ η a ε h s τ) := by
  let lam : ℝ → ℝ := fun u ↦ (ψ₀ + η) + a * Att u + c * searchingMass Att M θ u
  let src : ℝ → ℝ := fun s ↦
    capBeta0 Att M π ψ₀ η a ε h s τ +
      c * searchingMass Att M θ s * capG1 Att M π ψ₁ η a ε h s τ
  have hlam : ContinuousOn lam (Icc t τ) :=
    (continuousOn_const.add (continuousOn_const.mul hAtt)).add
      (continuousOn_const.mul (continuousOn_searchingMass hAtt hM))
  have hsrc : ContinuousOn src (Icc t τ) :=
    (continuousOn_capBeta0 htτ hAtt hM).add
      ((continuousOn_const.mul (continuousOn_searchingMass hAtt hM)).mul
        (continuousOn_capG1 htτ hAtt hM))
  have hG0_cont : ContinuousOn (fun r ↦ capG0 Att M π ψ₀ ψ₁ η a ε h c θ r τ) (Icc t τ) :=
    ((continuousOn_capX0 htτ hAtt hM).sub (continuousOn_capW0 htτ hAtt hM) : ContinuousOn
      (fun r ↦ capX0 Att M π ψ₀ ψ₁ η a ε h c θ r τ - capW0 Att M π a h c θ r τ) (Icc t τ)).congr
      fun r _ ↦ capG0_apply ..
  have hW_eq := capW0_eq_capW1 (π := π) (a := a) (h := h) (c := c) (θ := θ) htτ hAtt hM
  have hG0_eq := eq_backwardLinear_of_ode (lam := lam) (f := src) (vτ := 0) htτ hlam hsrc
    hG0_cont (capG0_self ..) fun r hr ↦ by
      have hX := (hasDerivWithinAt_capX0 (π := π) (ψ₀ := ψ₀) (ψ₁ := ψ₁) (η := η) (a := a)
        (ε := ε) (h := h) (c := c) (θ := θ) htτ hAtt hM (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
      have hW := (hasDerivWithinAt_capW0 (π := π) (a := a) (h := h) (c := c) (θ := θ)
        htτ hAtt hM (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      refine (hX.sub hW).congr_deriv ?_
      have hWr0 : capW0 Att M π a h c θ r τ = capW1 Att π a h r τ :=
        hW_eq (Ioo_subset_Icc_self hr)
      have hWr : capW0 Att M π a h c θ r τ = h - π * h * Real.exp (-phiInterval Att a r τ) := by
        rw [hWr0, capW1_apply, nonAttackerValue_apply]
      simp only [lam, src, capG0_apply, capG1_eq_sub, capBeta0_apply, hWr]; ring
  have hval : capG0 Att M π ψ₀ ψ₁ η a ε h c θ t τ = backwardLinear lam src 0 t τ :=
    hG0_eq (left_mem_Icc.mpr htτ)
  rw [hval, backwardLinear, zero_mul, zero_add]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [integral_const_add_phi_add_sigma htτ hAtt hM (left_mem_Icc.mpr htτ) (uIcc_of_le htτ ▸ hs)]

/-- Post-capability single-integral gain representation (setting `c = 0` in `capG0_eq_integral`). -/
theorem capG1_eq_integral {Att M : ℝ → ℝ} {π ψ₁ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    capG1 Att M π ψ₁ η a ε h t τ =
      ∫ s in t..τ,
        Real.exp (-((ψ₁ + η) * (s - t) + phiInterval Att a t s)) *
          capBeta0 Att M π ψ₁ η a ε h s τ := by
  have hX : capX0 Att M π ψ₁ ψ₁ η a ε h 0 0 t τ = capX1 Att M π ψ₁ η a ε h t τ := by
    simp [capX0_apply, capX1_apply, attackerValue_apply]
  have hW : capW0 Att M π a h 0 0 t τ = capW1 Att π a h t τ :=
    capW0_eq_capW1 htτ hAtt hM (left_mem_Icc.mpr htτ)
  have hG : capG1 Att M π ψ₁ η a ε h t τ = capG0 Att M π ψ₁ ψ₁ η a ε h 0 0 t τ := by
    rw [capG0_apply, capG1_eq_sub, hX, hW]
  rw [hG, capG0_eq_integral htτ hAtt hM]; simp

end CapabilityODEs

/-! ### 3. Caution on the Sign of `X_1 - X_0` (Appendix B.1, lines 3308–3311) -/

section CapabilitySign

/-- When `\varepsilon a \Pi \le \eta h` on `[t, τ]`, `X_1(s, τ) \le h` throughout `[t, τ]`. -/
theorem capX1_le_of_socialValue_le {Att M : ℝ → ℝ} {π ψ₁ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ))
    (hπ : 0 ≤ π) (hh : 0 ≤ h)
    (hle : ∀ s ∈ Icc t τ, ε * a * socialValue π h M s ≤ η * h) :
    ∀ s ∈ Icc t τ, capX1 Att M π ψ₁ η a ε h s τ ≤ h := by
  let lam : ℝ → ℝ := fun r ↦ ψ₁ + a * Att r + η
  let src : ℝ → ℝ := fun r ↦ η * h - ε * a * socialValue π h M r
  let u : ℝ → ℝ := fun r ↦ h - capX1 Att M π ψ₁ η a ε h r τ
  have hu_cont : ContinuousOn u (Icc t τ) :=
    continuousOn_const.sub ((continuousOn_attackerValue htτ (hAtt.intervalIntegrable_of_Icc htτ)
      (hM.intervalIntegrable_of_Icc htτ)).congr fun s _ ↦ capX1_apply ..)
  have hu_eq := eq_backwardLinear_of_ode (lam := lam) (f := src) (vτ := π * h) htτ
    ((continuousOn_const.add (continuousOn_const.mul hAtt)).add continuousOn_const)
    (continuousOn_const.sub (continuousOn_scaled_socialValue hM)) hu_cont
    (by simp only [u, capX1_self]; ring) fun r hr ↦ by
      have hd := (hasDerivWithinAt_attackerValue (π := π) (ψ := ψ₁) (η := η) (a := a)
        (ε := ε) (h := h) htτ hAtt hM (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
      exact (hd.const_sub h).congr_deriv (by simp only [lam, src, u, capX1_apply]; ring)
  intro s hs
  have hval : u s = backwardLinear lam src (π * h) s τ := hu_eq hs
  have hnn : 0 ≤ u s := hval ▸ backwardLinear_nonneg hs.2 (mul_nonneg hπ hh) fun r hr ↦
    sub_nonneg.mpr (hle r ⟨hs.1.trans hr.1, hr.2⟩)
  linarith

/-- On `\varepsilon a \Pi \le \eta h`, a higher post-capability fix rate (`\psi_0 \le \psi_1`)
increases attacker value: `X_0 \le X_1` (`app:capability`, lines 3308–3310). -/
theorem capX1_ge_capX0_of_le {Att M : ℝ → ℝ} {π ψ₀ ψ₁ η a ε h c θ t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ))
    (hψ : ψ₀ ≤ ψ₁) (hπ : 0 ≤ π) (hh : 0 ≤ h)
    (hle : ∀ s ∈ Icc t τ, ε * a * socialValue π h M s ≤ η * h) :
    capX0 Att M π ψ₀ ψ₁ η a ε h c θ t τ ≤ capX1 Att M π ψ₁ η a ε h t τ := by
  have hX1_le := capX1_le_of_socialValue_le (ψ₁ := ψ₁) htτ hAtt hM hπ hh hle
  let lam : ℝ → ℝ := fun r ↦ ψ₀ + a * Att r + η + c * searchingMass Att M θ r
  let src : ℝ → ℝ := fun r ↦ (ψ₁ - ψ₀) * (h - capX1 Att M π ψ₁ η a ε h r τ)
  let D : ℝ → ℝ := fun r ↦ capX1 Att M π ψ₁ η a ε h r τ - capX0 Att M π ψ₀ ψ₁ η a ε h c θ r τ
  have hX1_cont : ContinuousOn (fun r ↦ capX1 Att M π ψ₁ η a ε h r τ) (Icc t τ) :=
    (continuousOn_attackerValue htτ (hAtt.intervalIntegrable_of_Icc htτ)
      (hM.intervalIntegrable_of_Icc htτ)).congr fun s _ ↦ capX1_apply ..
  have hD_cont : ContinuousOn D (Icc t τ) := hX1_cont.sub (continuousOn_capX0 htτ hAtt hM)
  have hD_eq := eq_backwardLinear_of_ode (lam := lam) (f := src) (vτ := 0) htτ
    (((continuousOn_const.add (continuousOn_const.mul hAtt)).add continuousOn_const).add
      (continuousOn_const.mul (continuousOn_searchingMass hAtt hM)))
    (continuousOn_const.mul (continuousOn_const.sub hX1_cont)) hD_cont
    (by simp [D]) fun r hr ↦ by
      have h1 := (hasDerivWithinAt_attackerValue (π := π) (ψ := ψ₁) (η := η) (a := a)
        (ε := ε) (h := h) htτ hAtt hM (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
      have h0 := (hasDerivWithinAt_capX0 (π := π) (ψ₀ := ψ₀) (ψ₁ := ψ₁) (η := η) (a := a)
        (ε := ε) (h := h) (c := c) (θ := θ) htτ hAtt hM (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
      exact (h1.sub h0).congr_deriv (by simp only [lam, src, D, capX1_apply]; ring)
  have hval : D t = backwardLinear lam src 0 t τ := hD_eq (left_mem_Icc.mpr htτ)
  have hnn : 0 ≤ D t := hval ▸ backwardLinear_nonneg htτ le_rfl fun s hs ↦
    mul_nonneg (sub_nonneg.mpr hψ) (sub_nonneg.mpr (hX1_le s hs))
  linarith

/-- Outside `\varepsilon a \Pi \le \eta h`, a faster private fix rate can reduce attacker value
(`X_1 < X_0`), because it cuts off collective credit (`app:capability`, lines 3309–3311). -/
theorem exists_capX1_lt_capX0 :
    ∃ (Att M : ℝ → ℝ) (π ψ₀ ψ₁ η a ε h c θ t τ : ℝ),
      0 < π ∧ π < 1 ∧ 0 ≤ ψ₀ ∧ ψ₀ < ψ₁ ∧ 0 < η ∧ 0 < a ∧ 0 < ε ∧ 0 < h ∧ 0 < c ∧
        0 ≤ θ ∧ θ ≤ 1 ∧ t < τ ∧ (∀ s, 0 ≤ Att s ∧ Att s ≤ M s) ∧
        capX1 Att M π ψ₁ η a ε h t τ < capX0 Att M π ψ₀ ψ₁ η a ε h c θ t τ := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 8, 1 / 2, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, ?_⟩
  have hI_exp : ∀ k : ℝ, k ≠ 0 →
      ∫ s in (0 : ℝ)..1, Real.exp (-(k * s)) = (1 - Real.exp (-k)) / k := fun k hk ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ (-1 / k) * Real.exp (-(k * x))) (Real.exp (-(k * s))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (-k) * x) (-k) s :=
        ((hasDerivAt_id s).const_mul (-k)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun x : ℝ ↦ (-1 / k) * Real.exp ((-k) * x)) (Real.exp ((-k) * s)) s :=
        (hlin.exp.const_mul (-1 / k)).congr_deriv (by field_simp [hk])
      exact (h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by ring_nf)).congr_deriv (by ring_nf)
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(k * s))) (uIcc 0 1) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]; simp; ring
  have hX0 : capX0 (fun _ ↦ 0) (fun _ ↦ 8) (1 / 2) 0 1 1 1 1 1 1 0 0 1 =
      4 - (7 / 2) * Real.exp (-1) := by
    have hsig : ∀ s, capSigma (fun _ ↦ 0) (fun _ ↦ 8) 1 0 0 s = 0 := fun s ↦ by
      simp [capSigma_apply]
    simp only [capX0_apply, phiInterval_zero_fun, hsig, searchingMass_zero_theta, socialValue_apply]
    have h1 : (∫ s in (0 : ℝ)..1, Real.exp (-((0 + 1) * (s - 0) + 0 + 0)) *
        ((0 + 1 * 0) * 1 + 1 * 1 * (1 / 2 * 1 * 8) +
          1 * 0 * capX1 (fun _ ↦ 0) (fun _ ↦ 8) (1 / 2) 1 1 1 1 1 s 1)) =
        4 * ∫ s in (0 : ℝ)..1, Real.exp (-(1 * s)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf
    rw [h1, hI_exp 1 one_ne_zero]; norm_num; ring
  have hX1 : capX1 (fun _ ↦ 0) (fun _ ↦ 8) (1 / 2) 1 1 1 1 1 0 1 =
      5 / 2 - 2 * Real.exp (-2) := by
    simp only [capX1_apply, attackerValue_apply, phiInterval_zero_fun, socialValue_apply]
    have h1 : (∫ s in (0 : ℝ)..1, Real.exp (-((1 + 1) * (s - 0) + 0)) *
        ((1 + 1 * 0) * 1 + 1 * 1 * (1 / 2 * 1 * 8))) =
        5 * ∫ s in (0 : ℝ)..1, Real.exp (-(2 * s)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf
    rw [h1, hI_exp 2 two_ne_zero]; norm_num; ring
  rw [hX0, hX1]
  have hsq : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hr_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hr_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num)
      (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  rw [hsq]; nlinarith

end CapabilitySign

/-! ### 4. Time-Varying Metzler Comparison and Finite-State Theorem `thm:pi` -/

section MetzlerComparison

private lemma continuousOn_finset_inf' {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {f : ι → ℝ → ℝ} {s : Set ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun r ↦ t.inf' ht (fun i ↦ f i r)) s := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a u ha hu ih =>
    exact ((hf a (Finset.mem_cons_self a u)).inf
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))).congr
      fun r _ ↦ Finset.inf'_cons hu (fun i ↦ f i r)

private lemma continuousOn_finset_sum' {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun r ↦ ∑ i ∈ t, f i r) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (continuousOn_const (c := (0 : ℝ)))
  | insert a u ha ih =>
    have hadd : ContinuousOn (fun r ↦ f a r + ∑ i ∈ u, f i r) s :=
      (hf a (Finset.mem_insert_self a u)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr fun r _ ↦ Finset.sum_insert ha

/-- Time-varying cooperative (Metzler) ODE comparison principle (`§8.2`, `app:capability`): if
`M(s)` is Metzler on `[0, T]` with continuous entries, `v(0) \ge 0`, `b \ge 0` on `(0, T)`, and
`v'(s) = b(s) + M(s) v(s)` on `(0, T)`, then `v(s) \ge 0` throughout `[0, T]`. -/
theorem metzler_ode_nonneg {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ → Matrix ι ι ℝ} {b v : ℝ → ι → ℝ}
    (hM_metz : ∀ s ∈ Icc 0 T, (M s).IsMetzler)
    (hM_cont : ∀ i j, ContinuousOn (fun s ↦ M s i j) (Icc 0 T))
    (hv_cont : ∀ i, ContinuousOn (fun s ↦ v s i) (Icc 0 T))
    (hv0 : ∀ i, 0 ≤ v 0 i)
    (hb_nonneg : ∀ s ∈ Ioo 0 T, ∀ i, 0 ≤ b s i)
    (hv_deriv : ∀ s ∈ Ioo 0 T, ∀ i,
      HasDerivAt (fun r ↦ v r i) (b s i + ∑ j, M s i j * v s j) s) :
    ∀ s ∈ Icc 0 T, ∀ i, 0 ≤ v s i := by
  classical
  have hB : ∀ i j, ∃ C : ℝ, ∀ s ∈ Icc 0 T, |M s i j| ≤ C := fun i j ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM_cont i j)
    exact ⟨C, fun s hs ↦ by simpa only [Real.norm_eq_abs] using hC s hs⟩
  choose C hC using hB
  let L : ℝ := 1 + ∑ i : ι, ∑ j : ι, max (C i j) 0
  have hL_gt : ∀ s ∈ Icc 0 T, ∀ i, ∑ j, M s i j < L := fun s hs i ↦ by
    have h1 : ∑ j, M s i j ≤ ∑ j, max (C i j) 0 :=
      Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ((hC i j s hs).trans (le_max_left _ _))
    have h2 : ∑ j, max (C i j) 0 ≤ ∑ i' : ι, ∑ j : ι, max (C i' j) 0 :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
        (Finset.mem_univ i)
    linarith
  have hpos_Ico : ∀ ε : ℝ, 0 < ε → ∀ s ∈ Ico 0 T, ∀ i, 0 < v s i + ε * Real.exp (L * s) := by
    intro ε hε s₁ hs₁ i₁
    by_contra hle; push Not at hle
    have : Nonempty ι := ⟨i₁⟩
    let w : ℝ → ι → ℝ := fun r i ↦ v r i + ε * Real.exp (L * r)
    let m : ℝ → ℝ := fun r ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w r i)
    have hw_cont : ∀ i, ContinuousOn (fun r ↦ w r i) (Icc 0 s₁) := fun i ↦
      ((hv_cont i).mono (Icc_subset_Icc_right hs₁.2.le)).add
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul continuousOn_id)))
    have hm_cont : ContinuousOn m (Icc 0 s₁) :=
      continuousOn_finset_inf' Finset.univ_nonempty fun i _ ↦ hw_cont i
    let S : Set ℝ := {r ∈ Icc 0 s₁ | m r ≤ 0}
    have hS_ne : S.Nonempty := ⟨s₁, ⟨hs₁.1, le_rfl⟩,
      (Finset.inf'_le (f := fun i ↦ w s₁ i) (Finset.mem_univ i₁)).trans hle⟩
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ hr ↦ hr.1)
    obtain ⟨sStar, hsStar_mem, hsStar_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
    have hsStar_pos : 0 < sStar := lt_of_le_of_ne hsStar_mem.1.1 fun h0 ↦ by
      have hm0 : 0 < m 0 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ by
        simp only [w, mul_zero, Real.exp_zero, mul_one]; linarith [hv0 i]
      rw [← h0] at hsStar_mem; linarith [hsStar_mem.2]
    have hsStar_Ioo : sStar ∈ Ioo 0 T := ⟨hsStar_pos, hsStar_mem.1.2.trans_lt hs₁.2⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ w sStar i)
    have hw_lt : ∀ r ∈ Ico 0 sStar, ∀ j, 0 < w r j := fun r hr j ↦ by
      have hm_pos : 0 < m r := by
        by_contra hm_le
        exact not_le_of_gt hr.2 (hsStar_min ⟨⟨hr.1, hr.2.le.trans hsStar_mem.1.2⟩, not_lt.mp hm_le⟩)
      exact hm_pos.trans_le (Finset.inf'_le (f := fun i ↦ w r i) (Finset.mem_univ j))
    have hw_nn : ∀ j, 0 ≤ w sStar j := fun j ↦ by
      have hne : (𝓝[Ico 0 sStar] sStar).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hsStar_pos.ne]
        exact right_mem_Icc.mpr hsStar_pos.le
      have hsub : Ico 0 sStar ⊆ Icc 0 s₁ := fun _ hr ↦ ⟨hr.1, hr.2.le.trans hsStar_mem.1.2⟩
      exact ge_of_tendsto (((hw_cont j).continuousWithinAt hsStar_mem.1).mono hsub)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (hw_lt r hr j).le)
    have hi₀_zero : w sStar i₀ = 0 := le_antisymm (hi₀ ▸ hsStar_mem.2) (hw_nn i₀)
    have hd_w : HasDerivAt (fun r ↦ w r i₀)
        (b sStar i₀ + ∑ j, M sStar i₀ j * v sStar j + ε * L * Real.exp (L * sStar)) sStar := by
      have hlin : HasDerivAt (fun r : ℝ ↦ L * r) L sStar :=
        ((hasDerivAt_id sStar).const_mul L).congr_deriv (by ring)
      exact (hv_deriv sStar hsStar_Ioo i₀).add ((hlin.exp.const_mul ε).congr_deriv (by ring))
    have hd_nonpos : b sStar i₀ + ∑ j, M sStar i₀ j * v sStar j + ε * L * Real.exp (L * sStar) ≤
        0 := by
      have hne : (𝓝[Ioo 0 sStar] sStar).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hsStar_pos.ne]
        exact right_mem_Icc.mpr hsStar_pos.le
      have hsub : Ioo 0 sStar ⊆ ({sStar}ᶜ : Set ℝ) := fun _ hr ↦ ne_of_lt hr.2
      exact le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd_w).mono_left
        (nhdsWithin_mono sStar hsub))
        (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
          rw [slope_def_field, hi₀_zero, sub_zero]
          exact div_nonpos_of_nonneg_of_nonpos
            (hw_lt r ⟨hr.1.le, hr.2⟩ i₀).le (sub_nonpos.mpr hr.2.le))
    have hsum_nn : 0 ≤ ∑ j, M sStar i₀ j * w sStar j := Finset.sum_nonneg fun j _ ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [hi₀_zero]
      · exact mul_nonneg ((hM_metz sStar (Ioo_subset_Icc_self hsStar_Ioo)).offDiag (Ne.symm hj))
          (hw_nn j)
    have hvw : ∑ j, M sStar i₀ j * v sStar j =
        ∑ j, M sStar i₀ j * w sStar j - ε * Real.exp (L * sStar) * ∑ j, M sStar i₀ j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [w]; ring
    have h3 : 0 < ε * Real.exp (L * sStar) * (L - ∑ j, M sStar i₀ j) :=
      mul_pos (mul_pos hε (Real.exp_pos _))
        (sub_pos.mpr (hL_gt sStar (Ioo_subset_Icc_self hsStar_Ioo) i₀))
    linarith [hb_nonneg sStar hsStar_Ioo i₀]
  have hnn_Ico : ∀ s ∈ Ico 0 T, ∀ i, 0 ≤ v s i := fun s hs i ↦ by
    by_contra hlt; push Not at hlt
    let ε : ℝ := (-v s i) / (2 * Real.exp (L * s))
    have h := hpos_Ico ε (div_pos (neg_pos.mpr hlt) (mul_pos (by norm_num) (Real.exp_pos _))) s hs i
    have hmul : ε * Real.exp (L * s) = -v s i / 2 := by
      simp only [ε]; field_simp [Real.exp_ne_zero]
    linarith
  intro s hs i
  rcases eq_or_lt_of_le hs.2 with hsT | hlt
  · rcases eq_or_lt_of_le hT with hT0 | hTpos
    · have : s = 0 := by linarith
      rw [this]; exact hv0 i
    · have hne : (𝓝[Ico 0 T] T).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hTpos.ne]
        exact right_mem_Icc.mpr hT
      rw [hsT]
      exact ge_of_tendsto
        (((hv_cont i).continuousWithinAt (right_mem_Icc.mpr hT)).mono Ico_subset_Icc_self)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ hnn_Ico r hr i)
  · exact hnn_Ico s ⟨hs.1, hlt⟩ i

/-- Strict positivity version of `metzler_ode_nonneg`: if `b(s, i) > 0` on `(0, T)`, then
`v(s, i) > 0` for all `s ∈ (0, T]`. -/
theorem metzler_ode_pos {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ → Matrix ι ι ℝ} {b v : ℝ → ι → ℝ}
    (hM_metz : ∀ s ∈ Icc 0 T, (M s).IsMetzler)
    (hM_cont : ∀ i j, ContinuousOn (fun s ↦ M s i j) (Icc 0 T))
    (hv_cont : ∀ i, ContinuousOn (fun s ↦ v s i) (Icc 0 T))
    (hv0 : ∀ i, 0 ≤ v 0 i)
    (hb_pos : ∀ s ∈ Ioo 0 T, ∀ i, 0 < b s i)
    (hv_deriv : ∀ s ∈ Ioo 0 T, ∀ i,
      HasDerivAt (fun r ↦ v r i) (b s i + ∑ j, M s i j * v s j) s) :
    ∀ s ∈ Ioc 0 T, ∀ i, 0 < v s i := by
  classical
  have hv_nn := metzler_ode_nonneg hT hM_metz hM_cont hv_cont hv0
    (fun s hs i ↦ (hb_pos s hs i).le) hv_deriv
  intro s hs i
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM_cont i i)
  let g : ℝ → ℝ := fun r ↦ Real.exp (C * r) * v r i
  have hg_cont : ContinuousOn g (Icc 0 s) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      ((hv_cont i).mono (Icc_subset_Icc_right hs.2))
  have hg_deriv : ∀ r ∈ interior (Icc 0 s), 0 < deriv g r := fun r hr ↦ by
    rw [interior_Icc] at hr
    have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le hs.2⟩
    have hlin : HasDerivAt (fun x : ℝ ↦ C * x) C r :=
      ((hasDerivAt_id r).const_mul C).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x ↦ Real.exp (C * x)) (C * Real.exp (C * r)) r :=
      hlin.exp.congr_deriv (by ring)
    have hd : HasDerivAt g (Real.exp (C * r) * (C * v r i + b r i + ∑ j, M r i j * v r j)) r :=
      (hexp.mul (hv_deriv r hrT i)).congr_deriv (by ring)
    rw [hd.deriv]
    have hCr : -C ≤ M r i i := neg_le_of_abs_le (by
      simpa only [Real.norm_eq_abs] using hC r (Ioo_subset_Icc_self hrT))
    have hsum_ge : M r i i * v r i ≤ ∑ j, M r i j * v r j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj ↦
        mul_nonneg ((hM_metz r (Ioo_subset_Icc_self hrT)).offDiag (Finset.ne_of_mem_erase hj).symm)
          (hv_nn r (Ioo_subset_Icc_self hrT) j))
    have hdiag_nn : 0 ≤ (C + M r i i) * v r i :=
      mul_nonneg (by linarith) (hv_nn r (Ioo_subset_Icc_self hrT) i)
    exact mul_pos (Real.exp_pos _) (by linarith [hb_pos r hrT i])
  have hlt := strictMonoOn_of_deriv_pos (convex_Icc 0 s) hg_cont hg_deriv
    (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
  have h0 : 0 ≤ g 0 := by simp [g, hv0 i]
  exact pos_of_mul_pos_right (h0.trans_lt hlt) (Real.exp_pos _).le

/-- **Extended Theorem `thm:pi` for arbitrary finite public state spaces** (`§8.2`, lines
1683–1691; `app:capability`, lines 3313–3319): at `\pi = 0` (where every `W_j \equiv h`), any
solution `X` of the coupled finite-state attacker ODE with `X(\tau, j) = h` satisfies
`X(t, j) \le h` on `[t_0, \tau]`, and strictly `X(t, j) < h` on `[t_0, \tau)` if `\eta > 0`. -/
theorem thm_pi_finite_public_states {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : ι → ℝ} {q : ι → ι → ℝ → ℝ} {Att : ℝ → ℝ} {X : ℝ → ι → ℝ}
    {a η h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ) (hη : 0 ≤ η) (hh : 0 < h)
    (hAtt : ContinuousOn Att (Icc t₀ τ))
    (hq_nn : ∀ i j, i ≠ j → ∀ t ∈ Icc t₀ τ, 0 ≤ q i j t)
    (hq_cont : ∀ i j, i ≠ j → ContinuousOn (q i j) (Icc t₀ τ))
    (hX_cont : ∀ j, ContinuousOn (fun t ↦ X t j) (Icc t₀ τ))
    (hX_term : ∀ j, X τ j = h)
    (hX_ode : ∀ t ∈ Ioo t₀ τ, ∀ j,
      HasDerivAt (fun r ↦ X r j)
        ((ψ j + a * Att t + η) * X t j - (ψ j + a * Att t) * h -
          ∑ k ∈ Finset.univ.erase j, q j k t * (X t k - X t j)) t) :
    (∀ t ∈ Icc t₀ τ, ∀ j, X t j ≤ h) ∧
      (0 < η → ∀ t ∈ Ico t₀ τ, ∀ j, X t j < h) := by
  let T : ℝ := τ - t₀
  have hT : 0 ≤ T := sub_nonneg.mpr ht₀τ
  let v : ℝ → ι → ℝ := fun s j ↦ h - X (τ - s) j
  let M : ℝ → Matrix ι ι ℝ := fun s ↦ Matrix.of fun j k ↦
    if k = j then -(ψ j + a * Att (τ - s) + η + ∑ l ∈ Finset.univ.erase j, q j l (τ - s))
    else q j k (τ - s)
  let b : ℝ → ι → ℝ := fun _ _ ↦ η * h
  have hmap : MapsTo (fun s : ℝ ↦ τ - s) (Icc 0 T) (Icc t₀ τ) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsub_cont : ContinuousOn (fun s : ℝ ↦ τ - s) (Icc 0 T) :=
    continuousOn_const.sub continuousOn_id
  have hM_metz : ∀ s ∈ Icc 0 T, (M s).IsMetzler := fun s hs ↦
    Matrix.isMetzler_iff.mpr fun j k hjk ↦ by
      simp only [M, Matrix.of_apply, hjk.symm, ↓reduceIte]
      exact hq_nn j k hjk (τ - s) (hmap hs)
  have hM_cont : ∀ j k, ContinuousOn (fun s ↦ M s j k) (Icc 0 T) := fun j k ↦ by
    by_cases hkj : k = j
    · subst hkj
      have heq : (fun s ↦ M s k k) =
          fun s ↦ -(ψ k + a * Att (τ - s) + η + ∑ l ∈ Finset.univ.erase k, q k l (τ - s)) :=
        funext fun s ↦ by simp [M]
      rw [heq]
      have hq_sum := continuousOn_finset_sum' (Finset.univ.erase k) fun l hl ↦
        (hq_cont k l (Finset.ne_of_mem_erase hl).symm).comp hsub_cont hmap
      exact (((continuousOn_const.add (continuousOn_const.mul (hAtt.comp hsub_cont hmap))).add
        continuousOn_const).add hq_sum).neg
    · have heq : (fun s ↦ M s j k) = fun s ↦ q j k (τ - s) := funext fun s ↦ by simp [M, hkj]
      rw [heq]; exact (hq_cont j k (Ne.symm hkj)).comp hsub_cont hmap
  have hv_cont : ∀ j, ContinuousOn (fun s ↦ v s j) (Icc 0 T) := fun j ↦
    continuousOn_const.sub ((hX_cont j).comp hsub_cont hmap)
  have hv0 : ∀ j, 0 ≤ v 0 j := fun j ↦ by simp [v, hX_term j]
  have hv_deriv : ∀ s ∈ Ioo 0 T, ∀ j,
      HasDerivAt (fun r ↦ v r j) (b s j + ∑ k, M s j k * v s k) s := fun s hs j ↦ by
    have ht : τ - s ∈ Ioo t₀ τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine (((hX_ode (τ - s) ht j).comp s ((hasDerivAt_id' s).const_sub τ)).const_sub
      h).congr_deriv ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag : M s j j * v s j =
        -(ψ j + a * Att (τ - s) + η + ∑ l ∈ Finset.univ.erase j, q j l (τ - s)) * v s j := by
      simp [M]
    have hoff : ∑ k ∈ Finset.univ.erase j, M s j k * v s k =
        ∑ k ∈ Finset.univ.erase j, q j k (τ - s) * v s k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [M, Finset.ne_of_mem_erase hk]
    have hdiff : ∑ k ∈ Finset.univ.erase j, q j k (τ - s) * (X (τ - s) k - X (τ - s) j) =
        (∑ k ∈ Finset.univ.erase j, q j k (τ - s)) * v s j -
          ∑ k ∈ Finset.univ.erase j, q j k (τ - s) * v s k := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [v]; ring
    rw [hdiag, hoff, hdiff]; simp only [b, v]; ring
  refine ⟨fun t ht j ↦ ?_, fun hηpos t ht j ↦ ?_⟩
  · have hnn := metzler_ode_nonneg hT hM_metz hM_cont hv_cont hv0
      (fun _ _ _ ↦ mul_nonneg hη hh.le) hv_deriv (τ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ j
    have hv_eq : v (τ - t) j = h - X t j := by simp [v]
    linarith
  · have hpos := metzler_ode_pos hT hM_metz hM_cont hv_cont hv0
      (fun _ _ _ ↦ mul_pos hηpos hh) hv_deriv (τ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ j
    have hv_eq : v (τ - t) j = h - X t j := by simp [v]
    linarith

end MetzlerComparison

/-! ### 5. Two-Threshold Split (`§8.2`, lines 1698–1712) -/

section TwoThresholdSplit

/-- Strict threshold ordering (`§8.2`, line 1700): `\psi_0 < \psi_1` implies
`\pi^{**}_1 < \pi^{**}_0`. -/
theorem piStarStar_cap_lt {ψ₀ ψ₁ η a ε Mbar : ℝ} (hψ : ψ₀ < ψ₁) (hη : 0 < η)
    (hψ₀ : 0 ≤ ψ₀) (hprod : 0 ≤ ε * a * Mbar) :
    piStarStar ψ₁ η a ε Mbar < piStarStar ψ₀ η a ε Mbar := by
  rw [piStarStar_apply, piStarStar_apply]
  exact div_lt_div_of_pos_left hη (by linarith) (by linarith)

/-- Pointwise upper bound `\beta_0(s, \tau) \le B_0(s)` along nonnegative attacking paths. -/
theorem capBeta0_le_bracket {Att M : ℝ → ℝ} {π ψ₀ η a ε h s τ : ℝ} (hsτ : s ≤ τ)
    (hψ₀η : 0 ≤ ψ₀ + η) (hπ : 0 ≤ π) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hAtt : ∀ u ∈ Icc s τ, 0 ≤ Att u) :
    capBeta0 Att M π ψ₀ η a ε h s τ ≤ bracket π ψ₀ η a ε h M s := by
  have hexp : Real.exp (-phiInterval Att a s τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (phiInterval_nonneg ha (fun u hu ↦ hAtt u (uIcc_of_le hsτ ▸ hu)) hsτ))
  have hmul : (ψ₀ + η) * π * h * Real.exp (-phiInterval Att a s τ) ≤ (ψ₀ + η) * π * h := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hψ₀η hπ) hh)
  rw [capBeta0_apply, bracket_eq_socialValue]; linarith

private lemma bracket_nonpos_of_le_piStarStar {M : ℝ → ℝ} {π ψ η a ε h Mbar s : ℝ}
    (hMbar : 0 ≤ Mbar) (hMs : M s ≤ Mbar) (hψ : 0 ≤ ψ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hh : 0 ≤ h) (hπ0 : 0 ≤ π) (hπ : π ≤ piStarStar ψ η a ε Mbar) :
    bracket π ψ η a ε h M s ≤ 0 := by
  rw [bracket_eq_factor]
  have hD_nn : 0 ≤ ψ + η + ε * a * Mbar := by
    have := mul_nonneg (mul_nonneg hε ha) hMbar; linarith
  have hpiD : π * (ψ + η + ε * a * Mbar) ≤ η := by
    rcases eq_or_lt_of_le hD_nn with hD0 | hDpos
    · rw [piStarStar_apply, ← hD0, div_zero] at hπ
      have h0 : π = 0 := le_antisymm hπ hπ0
      simp [h0, hη]
    · exact (le_div_iff₀ hDpos).mp (by simpa [piStarStar_apply] using hπ)
  have hmono : π * (ψ + η + ε * a * M s) ≤ π * (ψ + η + ε * a * Mbar) :=
    mul_le_mul_of_nonneg_left (by
      have := mul_le_mul_of_nonneg_left hMs (mul_nonneg hε ha); linarith) hπ0
  exact mul_nonpos_of_nonneg_of_nonpos hh (by linarith)

private lemma bracket_neg_of_lt_piStarStar {M : ℝ → ℝ} {π ψ η a ε h Mbar s : ℝ}
    (hMbar : 0 ≤ Mbar) (hMs : M s ≤ Mbar) (hψ : 0 ≤ ψ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hh : 0 < h) (hπ0 : 0 ≤ π) (hπ : π < piStarStar ψ η a ε Mbar) :
    bracket π ψ η a ε h M s < 0 := by
  rw [bracket_eq_factor]
  have hD_pos : 0 < ψ + η + ε * a * Mbar := by
    have hD_nn : 0 ≤ ψ + η + ε * a * Mbar := by
      have := mul_nonneg (mul_nonneg hε ha) hMbar; linarith
    rcases eq_or_lt_of_le hD_nn with h0 | hpos
    · exfalso; rw [piStarStar_apply, ← h0, div_zero] at hπ; linarith
    · exact hpos
  have hpiD : π * (ψ + η + ε * a * Mbar) < η :=
    (lt_div_iff₀ hD_pos).mp (by simpa [piStarStar_apply] using hπ)
  have hmono : π * (ψ + η + ε * a * M s) ≤ π * (ψ + η + ε * a * Mbar) :=
    mul_le_mul_of_nonneg_left (by
      have := mul_le_mul_of_nonneg_left hMs (mul_nonneg hε ha); linarith) hπ0
  exact mul_neg_of_pos_of_neg hh (by linarith)

/-- Guarantee threshold (`§8.2`, lines 1700–1701): for `\pi \le \pi^{**}(\psi_1)`, both `G_1` and
`G_0` are nonpositive against any admissible `0 \le \Att`, `0 \le M \le \Mbar`. -/
theorem capG_nonpos_of_le_piStarStar1 {Att M : ℝ → ℝ}
    {π ψ₀ ψ₁ η a ε h c θ Mbar t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ))
    (hAtt_nn : ∀ s ∈ Icc t τ, 0 ≤ Att s) (hM_nn : ∀ s ∈ Icc t τ, 0 ≤ M s)
    (hM_le : ∀ s ∈ Icc t τ, M s ≤ Mbar)
    (hψ : ψ₀ ≤ ψ₁) (hψ₀ : 0 ≤ ψ₀) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hπ0 : 0 ≤ π) (hπ : π ≤ piStarStar ψ₁ η a ε Mbar) :
    capG1 Att M π ψ₁ η a ε h t τ ≤ 0 ∧ capG0 Att M π ψ₀ ψ₁ η a ε h c θ t τ ≤ 0 := by
  have hMbar : 0 ≤ Mbar := (hM_nn t (left_mem_Icc.mpr htτ)).trans (hM_le t (left_mem_Icc.mpr htτ))
  have hB_le : ∀ s ∈ Icc t τ, bracket π ψ₁ η a ε h M s ≤ 0 := fun s hs ↦
    bracket_nonpos_of_le_piStarStar hMbar (hM_le s hs) (by linarith) hη ha hε hh hπ0 hπ
  have hG1_le : ∀ r ∈ Icc t τ, capG1 Att M π ψ₁ η a ε h r τ ≤ 0 := fun r hr ↦ by
    rw [capG1_eq_integral hr.2 (hAtt.mono (Icc_subset_Icc_left hr.1))
      (hM.mono (Icc_subset_Icc_left hr.1))]
    refine integral_nonpos hr.2 fun s hs ↦ ?_
    have hs' : s ∈ Icc t τ := ⟨hr.1.trans hs.1, hs.2⟩
    have hbeta := capBeta0_le_bracket (M := M) (ψ₀ := ψ₁) (η := η) (ε := ε) hs.2
      (by linarith) hπ0 hh ha fun u hu ↦ hAtt_nn u ⟨hs'.1.trans hu.1, hu.2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hbeta.trans (hB_le s hs'))
  refine ⟨hG1_le t (left_mem_Icc.mpr htτ), ?_⟩
  rw [capG0_eq_integral htτ hAtt hM]
  refine integral_nonpos htτ fun s hs ↦ ?_
  have hbeta0 := capBeta0_le_bracket (M := M) (ψ₀ := ψ₀) (η := η) (ε := ε) hs.2
    (by linarith) hπ0 hh ha fun u hu ↦ hAtt_nn u ⟨hs.1.trans hu.1, hu.2⟩
  have hB0_le : bracket π ψ₀ η a ε h M s ≤ bracket π ψ₁ η a ε h M s := by
    rw [bracket_eq_factor, bracket_eq_factor]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hh
  have hjump : c * searchingMass Att M θ s * capG1 Att M π ψ₁ η a ε h s τ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hc (searchingMass_nonneg hθ0 hθ1 (hAtt_nn s hs) (hM_nn s hs))) (hG1_le s hs)
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hB_le s hs])

/-- Strict guarantee (`§8.2`): when `\pi < \pi^{**}(\psi_1)`, `t < \tau`, and `h > 0`, both
`G_1(t, \tau)` and `G_0(t, \tau)` are strictly negative. -/
theorem capG_neg_of_lt_piStarStar1 {Att M : ℝ → ℝ}
    {π ψ₀ ψ₁ η a ε h c θ Mbar t τ : ℝ} (htτ : t < τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ))
    (hAtt_nn : ∀ s ∈ Icc t τ, 0 ≤ Att s) (hM_nn : ∀ s ∈ Icc t τ, 0 ≤ M s)
    (hM_le : ∀ s ∈ Icc t τ, M s ≤ Mbar)
    (hψ : ψ₀ ≤ ψ₁) (hψ₀ : 0 ≤ ψ₀) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hh : 0 < h) (hc : 0 ≤ c) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hπ0 : 0 ≤ π) (hπ : π < piStarStar ψ₁ η a ε Mbar) :
    capG1 Att M π ψ₁ η a ε h t τ < 0 ∧ capG0 Att M π ψ₀ ψ₁ η a ε h c θ t τ < 0 := by
  have hMbar : 0 ≤ Mbar :=
    (hM_nn t (left_mem_Icc.mpr htτ.le)).trans (hM_le t (left_mem_Icc.mpr htτ.le))
  have hB_lt : ∀ s ∈ Icc t τ, bracket π ψ₁ η a ε h M s < 0 := fun s hs ↦
    bracket_neg_of_lt_piStarStar hMbar (hM_le s hs) (by linarith) hη ha hε hh hπ0 hπ
  have hG1_le : ∀ r ∈ Icc t τ, capG1 Att M π ψ₁ η a ε h r τ ≤ 0 := fun r hr ↦
    (capG_nonpos_of_le_piStarStar1 hr.2 (hAtt.mono (Icc_subset_Icc_left hr.1))
      (hM.mono (Icc_subset_Icc_left hr.1)) (fun u hu ↦ hAtt_nn u ⟨hr.1.trans hu.1, hu.2⟩)
      (fun u hu ↦ hM_nn u ⟨hr.1.trans hu.1, hu.2⟩) (fun u hu ↦ hM_le u ⟨hr.1.trans hu.1, hu.2⟩)
      hψ hψ₀ hη ha hε hh.le hc hθ0 hθ1 hπ0 hπ.le).1
  have hphi_c := continuousOn_phiInterval_right (a := a) htτ.le hAtt
  have hsig_c := continuousOn_capSigma_right (c := c) (θ := θ) htτ.le hAtt hM
  refine ⟨?_, ?_⟩
  · rw [capG1_eq_integral htτ.le hAtt hM]
    refine integral_neg_of_neg htτ
      ((Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const)).add hphi_c).neg)).mul
        (continuousOn_capBeta0 htτ.le hAtt hM)) fun s hs ↦ ?_
    have hbeta := capBeta0_le_bracket (M := M) (ψ₀ := ψ₁) (η := η) (ε := ε) hs.2
      (by linarith) hπ0 hh.le ha fun u hu ↦ hAtt_nn u ⟨hs.1.trans hu.1, hu.2⟩
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hbeta.trans_lt (hB_lt s hs))
  · rw [capG0_eq_integral htτ.le hAtt hM]
    refine integral_neg_of_neg htτ
      ((Real.continuous_exp.comp_continuousOn ((((continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const)).add hphi_c).add hsig_c).neg)).mul
        ((continuousOn_capBeta0 htτ.le hAtt hM).add
          ((continuousOn_const.mul (continuousOn_searchingMass hAtt hM)).mul
            (continuousOn_capG1 htτ.le hAtt hM)))) fun s hs ↦ ?_
    have hbeta := capBeta0_le_bracket (M := M) (ψ₀ := ψ₀) (η := η) (ε := ε) hs.2
      (by linarith) hπ0 hh.le ha fun u hu ↦ hAtt_nn u ⟨hs.1.trans hu.1, hu.2⟩
    have hB0_le : bracket π ψ₀ η a ε h M s ≤ bracket π ψ₁ η a ε h M s := by
      rw [bracket_eq_factor, bracket_eq_factor]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hh.le
    have hjump : c * searchingMass Att M θ s * capG1 Att M π ψ₁ η a ε h s τ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hc (searchingMass_nonneg hθ0 hθ1 (hAtt_nn s hs) (hM_nn s hs))) (hG1_le s hs)
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [hB_lt s hs])

/-- Onset threshold invariance (`§8.2`, lines 1701–1705): when `\theta = 0` and `\Att \equiv 0`
on `[t, \tau]`, `S \equiv 0`, so `X_0` and `G_0` coincide identically with the base-model values
at `\psi_0`, independent of `\psi_1` and `c`. -/
theorem capG0_zero_att_eq_base {Att M : ℝ → ℝ} {π ψ₀ ψ₁ η a ε h c t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : EqOn Att (fun _ ↦ 0) (Icc t τ)) :
    capX0 Att M π ψ₀ ψ₁ η a ε h c 0 t τ = attackerValue Att M π ψ₀ η a ε h t τ ∧
      capG0 Att M π ψ₀ ψ₁ η a ε h c 0 t τ = attackGain Att M π ψ₀ η a ε h t τ := by
  have hsig : ∀ s ∈ Icc t τ, capSigma Att M c 0 t s = 0 := fun s hs ↦ by
    rw [capSigma_apply]
    have h0 : ∫ u in t..s, c * searchingMass Att M 0 u = ∫ _ in t..s, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        simp [hAtt (Icc_subset_Icc_right hs.2 (uIcc_of_le hs.1 ▸ hu))]
    rw [h0, intervalIntegral.integral_zero]
  have hX : capX0 Att M π ψ₀ ψ₁ η a ε h c 0 t τ = attackerValue Att M π ψ₀ η a ε h t τ := by
    rw [capX0_apply, attackerValue_apply, hsig τ (right_mem_Icc.mpr htτ), add_zero]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc t τ := uIcc_of_le htτ ▸ hs
    simp [hsig s hs', hAtt hs']
  have hW : capW0 Att M π a h c 0 t τ = nonAttackerValue Att π a h t τ := by
    rw [capW0_apply, nonAttackerValue_apply, phiInterval_eq_zero_of_eqOn htτ hAtt,
      hsig τ (right_mem_Icc.mpr htτ)]
    have hint : (∫ s in t..τ, Real.exp (-(phiInterval Att a t s + capSigma Att M c 0 t s)) *
        (a * Att s * h + c * searchingMass Att M 0 s * capW1 Att π a h s τ)) =
        ∫ _ in t..τ, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by simp [hAtt (uIcc_of_le htτ ▸ hs)]
    rw [hint, intervalIntegral.integral_zero]; simp; ring
  exact ⟨hX, by rw [capG0_apply, attackGain_apply, hX, hW]⟩

/-- Sharp onset characterization at `\theta = 0`, `\Att \equiv 0`, and constant `M \equiv \Mbar`:
`G_0(t, \tau) > 0` iff `\pi > \pi^{**}(\psi_0)`, independent of `\psi_1` and `c`. -/
theorem capG0_zero_att_pos_iff {Att M : ℝ → ℝ} {π ψ₀ ψ₁ η a ε h c Mbar t τ : ℝ} (htτ : t < τ)
    (hAtt : EqOn Att (fun _ ↦ 0) (Icc t τ)) (hM : EqOn M (fun _ ↦ Mbar) (Icc t τ))
    (hh : 0 < h) (hden : 0 < ψ₀ + η + ε * a * Mbar) :
    0 < capG0 Att M π ψ₀ ψ₁ η a ε h c 0 t τ ↔ piStarStar ψ₀ η a ε Mbar < π := by
  rw [capG0_eq_integral htτ.le (continuousOn_const.congr hAtt) (continuousOn_const.congr hM)]
  have hcongr :
      (∫ s in t..τ,
        Real.exp (-((ψ₀ + η) * (s - t) + phiInterval Att a t s + capSigma Att M c 0 t s)) *
          (capBeta0 Att M π ψ₀ η a ε h s τ +
            c * searchingMass Att M 0 s * capG1 Att M π ψ₁ η a ε h s τ)) =
      (∫ s in t..τ, Real.exp (-((ψ₀ + η) * (s - t)))) *
        (h * (π * (ψ₀ + η + ε * a * Mbar) - η)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc t τ := uIcc_of_le htτ.le ▸ hs
    have hphi1 :=
      phiInterval_eq_zero_of_eqOn (a := a) hs'.1 (hAtt.mono (Icc_subset_Icc_right hs'.2))
    have hphi2 :=
      phiInterval_eq_zero_of_eqOn (a := a) hs'.2 (hAtt.mono (Icc_subset_Icc_left hs'.1))
    have hsig : capSigma Att M c 0 t s = 0 := by
      rw [capSigma_apply]
      have h0 : ∫ u in t..s, c * searchingMass Att M 0 u = ∫ _ in t..s, (0 : ℝ) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          simp [hAtt (Icc_subset_Icc_right hs'.2 (uIcc_of_le hs'.1 ▸ hu))]
      rw [h0, intervalIntegral.integral_zero]
    rw [hphi1, hsig, searchingMass_zero_theta, hAtt hs', capBeta0_apply, hphi2, socialValue_apply,
      hM hs']
    simp only [add_zero, neg_zero, Real.exp_zero, mul_one, mul_zero, zero_mul]
    congr 1; ring
  rw [hcongr]
  have hcont_exp : ContinuousOn (fun s ↦ Real.exp (-((ψ₀ + η) * (s - t)))) (Icc t τ) :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).neg)
  have hint_pos : 0 < ∫ s in t..τ, Real.exp (-((ψ₀ + η) * (s - t))) :=
    intervalIntegral.integral_pos htτ hcont_exp
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨t, left_mem_Icc.mpr htτ.le, Real.exp_pos _⟩
  rw [mul_pos_iff_of_pos_left hint_pos, mul_pos_iff_of_pos_left hh, sub_pos, piStarStar_apply,
    div_lt_iff₀ hden]

end TwoThresholdSplit

/-! ### 6. Two-Regime Discrete Obstacle Recursion (Appendix B.1, lines 3321–3330) -/

section DiscreteObstacle

/-- Single-regime discrete continuation value `h - (h - V) e^{-\Delta \Phi}`. -/
noncomputable def singleRegimeContinuation (h V dPhi : ℝ) : ℝ :=
  h - (h - V) * Real.exp (-dPhi)

theorem singleRegimeContinuation_apply (h V dPhi : ℝ) :
    singleRegimeContinuation h V dPhi = h - (h - V) * Real.exp (-dPhi) := by rfl

/-- Two-regime pre-flip discrete continuation value (`app:capability`, lines 3324–3328):
`C_{0,i} = h - (h - V_{0,i+1}) e^{-(\Delta\Phi_i + c\Delta\Sigma_i)} -
(h - V_{1,i+1}) e^{-\Delta\Phi_i} (1 - e^{-c\Delta\Sigma_i})`. -/
noncomputable def twoRegimeContinuation (h V₀ V₁ dPhi c dSigma : ℝ) : ℝ :=
  h - (h - V₀) * Real.exp (-(dPhi + c * dSigma)) -
    (h - V₁) * Real.exp (-dPhi) * (1 - Real.exp (-(c * dSigma)))

theorem twoRegimeContinuation_apply (h V₀ V₁ dPhi c dSigma : ℝ) :
    twoRegimeContinuation h V₀ V₁ dPhi c dSigma =
      h - (h - V₀) * Real.exp (-(dPhi + c * dSigma)) -
        (h - V₁) * Real.exp (-dPhi) * (1 - Real.exp (-(c * dSigma))) := by rfl

@[simp, grind =] theorem twoRegimeContinuation_zero_rate (h V₀ V₁ dPhi dSigma : ℝ) :
    twoRegimeContinuation h V₀ V₁ dPhi 0 dSigma = singleRegimeContinuation h V₀ dPhi := by
  simp [twoRegimeContinuation_apply, singleRegimeContinuation_apply]

@[simp, grind =] theorem twoRegimeContinuation_zero_sigma (h V₀ V₁ dPhi c : ℝ) :
    twoRegimeContinuation h V₀ V₁ dPhi c 0 = singleRegimeContinuation h V₀ dPhi := by
  simp [twoRegimeContinuation_apply, singleRegimeContinuation_apply]

/-- Exact `\psi_0 = \psi_1` degeneracy (`app:capability`, lines 3329–3330): when `V_0 = V_1`,
the two-regime continuation value collapses identically to the single-regime recursion. -/
theorem twoRegimeContinuation_eq_single_of_eq {h V₀ V₁ dPhi c dSigma : ℝ} (hV : V₀ = V₁) :
    twoRegimeContinuation h V₀ V₁ dPhi c dSigma = singleRegimeContinuation h V₀ dPhi := by
  subst hV
  rw [twoRegimeContinuation_apply, singleRegimeContinuation_apply, neg_add, Real.exp_add]
  ring

/-- Monotonicity of `twoRegimeContinuation` in `(V_0, V_1)` for nonnegative flip hazard. -/
theorem twoRegimeContinuation_mono {h V₀ V₀' V₁ V₁' dPhi c dSigma : ℝ}
    (hflip : 0 ≤ c * dSigma) (h0 : V₀ ≤ V₀') (h1 : V₁ ≤ V₁') :
    twoRegimeContinuation h V₀ V₁ dPhi c dSigma ≤ twoRegimeContinuation h V₀' V₁' dPhi c dSigma :=
  by
    rw [twoRegimeContinuation_apply, twoRegimeContinuation_apply]
    have h1sub : 0 ≤ 1 - Real.exp (-(c * dSigma)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hflip))
    have ht1 : (h - V₀') * Real.exp (-(dPhi + c * dSigma)) ≤
        (h - V₀) * Real.exp (-(dPhi + c * dSigma)) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left h0 h) (Real.exp_pos _).le
    have ht2 : (h - V₁') * Real.exp (-dPhi) * (1 - Real.exp (-(c * dSigma))) ≤
        (h - V₁) * Real.exp (-dPhi) * (1 - Real.exp (-(c * dSigma))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_sub_left h1 h) (Real.exp_pos _).le) h1sub
    linarith

/-- Ceiling preservation: `V_0 \le h`, `V_1 \le h`, `0 \le c * dSigma` imply
`twoRegimeContinuation \le h`. -/
theorem twoRegimeContinuation_le_h {h V₀ V₁ dPhi c dSigma : ℝ}
    (hflip : 0 ≤ c * dSigma) (h0 : V₀ ≤ h) (h1 : V₁ ≤ h) :
    twoRegimeContinuation h V₀ V₁ dPhi c dSigma ≤ h := by
  have hmono := twoRegimeContinuation_mono (h := h) (dPhi := dPhi) hflip h0 h1
  have hh : twoRegimeContinuation h h h dPhi c dSigma = h := by
    simp [twoRegimeContinuation_apply]
  linarith

end DiscreteObstacle

end Papers.arxiv_2610_00902
