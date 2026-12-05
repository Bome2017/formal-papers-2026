/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.Defs
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Distribution Moments and Exponential MGF Envelopes for RanSOM

Formalizes the normalized moment constants `M_w`, `M_{ws}`, `C_s` and exponential MGF envelopes
`\widetilde C_{A,q}`, `\widetilde C_{B,q}`, `C_δ^q` for the Exponential (`Exp(1 / η)`) and Beta
(`Beta(1, 1 / η - 1)`) step-size laws (Appendix C.4 of `appendix_body.tex`, `arXiv:2602.06824v3`),
including `expMeasure_first_moment` and `expMeasure_second_moment`.
-/

public section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

/-! ### Exact distribution moments and exponential MGFs (Appendix C.4) -/

section DistributionMoments

/-- Real-power moment of `expMeasure (1 / η)`: for `0 < η` and `-1 < k`,
`∫ s, s ^ k ∂(expMeasure (1 / η)) = Real.Gamma (k + 1) * η ^ k`. -/
theorem expMeasure_rpow_moment {η k : ℝ} (hη : 0 < η) (hk : -1 < k) :
    ∫ s, s ^ k ∂(ProbabilityTheory.expMeasure (1 / η)) = Real.Gamma (k + 1) * η ^ k := by
  rw [TauCeti.Probability.integral_rpow_expMeasure (one_div_pos.2 hη) hk,
    one_div, Real.inv_rpow hη.le, div_inv_eq_mul, add_comm 1 k]

/-- Normalized real-power moment of `expMeasure (1 / η)`: for `0 < η` and `-1 < k`,
`∫ s, (s / η) ^ k ∂(expMeasure (1 / η)) = Real.Gamma (k + 1)`. -/
theorem expMeasure_div_rpow_moment {η k : ℝ} (hη : 0 < η) (hk : -1 < k) :
    ∫ s, (s / η) ^ k ∂(ProbabilityTheory.expMeasure (1 / η)) = Real.Gamma (k + 1) := by
  have hae : (fun s : ℝ ↦ (s / η) ^ k) =ᵐ[ProbabilityTheory.expMeasure (1 / η)]
      fun s : ℝ ↦ (η ^ k)⁻¹ * s ^ k := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
    rw [Real.div_rpow hs.le hη.le, div_eq_mul_inv, mul_comm]
  rw [integral_congr_ae hae, integral_const_mul, expMeasure_rpow_moment hη hk,
    mul_comm (Real.Gamma _), inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hη k).ne']

/-- Mean of `expMeasure (1 / η)` equals `η` for `0 < η`. -/
theorem expMeasure_first_moment {η : ℝ} (hη : 0 < η) :
    ∫ s, s ∂(ProbabilityTheory.expMeasure (1 / η)) = η := by
  rw [TauCeti.Probability.integral_id_expMeasure (one_div_pos.2 hη), one_div, inv_inv]

/-- Second moment of `expMeasure (1 / η)` equals `2 * η ^ 2` for `0 < η`. -/
theorem expMeasure_second_moment {η : ℝ} (hη : 0 < η) :
    ∫ s, s ^ 2 ∂(ProbabilityTheory.expMeasure (1 / η)) = 2 * η ^ 2 := by
  rw [TauCeti.Probability.integral_sq_expMeasure (one_div_pos.2 hη)]; field_simp [hη.ne']

/-- Descent constant `C_s = E[s²] / η² = 2` for `s ~ Exp(1 / η)` (Appendix C.4). -/
theorem expMeasure_descentConst {η : ℝ} (hη : 0 < η) :
    descentConst (∫ s, s ^ 2 ∂(ProbabilityTheory.expMeasure (1 / η))) η = 2 := by
  rw [descentConst_def, expMeasure_second_moment hη]; field_simp [hη.ne']

/-- Stein weight moment `M_w = E[|η / η|^q] = 1` for RanSOM-E (Appendix C.4). -/
theorem expMeasure_steinWeightMoment {η q : ℝ} (hη : 0 < η) :
    ∫ _, |(η / η)| ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) = 1 := by
  have h0 : ∫ _, (1 : ℝ) ∂(ProbabilityTheory.expMeasure (1 / η)) = 1 := by
    simpa using TauCeti.Probability.integral_pow_expMeasure (one_div_pos.2 hη) 0
  simpa [div_self hη.ne'] using h0

/-- Exponential integrability for `expMeasure (1 / η)` whenever `0 < η` and `lam * η < 1`. -/
theorem integrable_exp_mul_expMeasure_inv {η lam : ℝ} (hη : 0 < η) (hlam : lam * η < 1) :
    Integrable (fun s : ℝ ↦ Real.exp (lam * s)) (ProbabilityTheory.expMeasure (1 / η)) :=
  (TauCeti.Probability.integrable_exp_mul_expMeasure_iff (one_div_pos.2 hη)).2
    ((lt_div_iff₀ hη).2 hlam)

/-- Moment generating function `E[exp (lam * s)] = 1 / (1 - lam * η)` for `s ~ Exp(1 / η)` when
`0 < η` and `lam * η < 1` (Appendix C.5, eq. `eq:app:exp-mgf`). -/
theorem expMeasure_exp_moment {η lam : ℝ} (hη : 0 < η) (hlam : lam * η < 1) :
    ∫ s, Real.exp (lam * s) ∂(ProbabilityTheory.expMeasure (1 / η)) = 1 / (1 - lam * η) := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (one_div_pos.2 hη) ((lt_div_iff₀ hη).2 hlam)
  simp only [mgf, id_eq] at hmgf
  rw [hmgf]; field_simp [hη.ne']

private lemma expWeight_mul_rpow_exp (η lam k s : ℝ) :
    1 / η * Real.exp (-(1 / η * s)) * (s ^ k * Real.exp (lam * s)) =
      1 / η * (s ^ (k + 1 - 1) * Real.exp (-((1 / η - lam) * s))) := by
  have hexp : Real.exp (-(1 / η * s)) * Real.exp (lam * s) =
      Real.exp (-((1 / η - lam) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [add_sub_cancel_right]
  calc
    1 / η * Real.exp (-(1 / η * s)) * (s ^ k * Real.exp (lam * s)) =
        1 / η * (s ^ k * (Real.exp (-(1 / η * s)) * Real.exp (lam * s))) := by ring
    _ = 1 / η * (s ^ k * Real.exp (-((1 / η - lam) * s))) := by rw [hexp]

/-- Integrability of `s ^ k * exp (lam * s)` under `expMeasure (1 / η)` for `0 < η`,
`lam * η < 1`, and `-1 < k`. -/
theorem integrable_rpow_mul_exp_expMeasure {η lam k : ℝ} (hη : 0 < η) (hlam : lam * η < 1)
    (hk : -1 < k) :
    Integrable (fun s : ℝ ↦ s ^ k * Real.exp (lam * s)) (ProbabilityTheory.expMeasure (1 / η)) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi (one_div_pos.2 hη)]
  have hker := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < k + 1)
    (sub_pos.2 ((lt_div_iff₀ hη).2 hlam))).const_mul (1 / η)
  exact IntegrableOn.congr_fun hker
    (fun s _ ↦ (expWeight_mul_rpow_exp η lam k s).symm) measurableSet_Ioi

/-- Polynomial-exponential moment `E[s ^ k * exp (lam * s)] = Γ(k + 1) η^k / (1 - lam * η)^(k + 1)`
for `s ~ Exp(1 / η)`, `0 < η`, `lam * η < 1`, and `-1 < k` (Appendix C.5, eq. `eq:app:exp-moment`).
-/
theorem expMeasure_rpow_exp_moment {η lam k : ℝ} (hη : 0 < η) (hlam : lam * η < 1)
    (hk : -1 < k) :
    ∫ s, s ^ k * Real.exp (lam * s) ∂(ProbabilityTheory.expMeasure (1 / η)) =
      Real.Gamma (k + 1) * η ^ k / (1 - lam * η) ^ (k + 1) := by
  have hrate : 0 < 1 / η - lam := sub_pos.2 ((lt_div_iff₀ hη).2 hlam)
  have h1m : 0 < 1 - lam * η := sub_pos.2 hlam
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (one_div_pos.2 hη),
    show (fun s : ℝ ↦ (1 / η * Real.exp (-(1 / η * s))) • (s ^ k * Real.exp (lam * s))) =
      fun s : ℝ ↦ 1 / η * (s ^ (k + 1 - 1) * Real.exp (-((1 / η - lam) * s))) from
      funext fun s ↦ expWeight_mul_rpow_exp η lam k s,
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < k + 1) hrate]
  have hbase : 1 / (1 / η - lam) = η / (1 - lam * η) := by field_simp [hη.ne']
  rw [hbase, Real.div_rpow hη.le h1m.le, Real.rpow_add_one hη.ne']
  field_simp [hη.ne', (Real.rpow_pos_of_pos h1m (k + 1)).ne']

private lemma add_rpow_le_two_rpow_mul_self {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hr

private lemma gamma_add_one_le_two {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    Real.Gamma (q + 1) ≤ 2 := by
  have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
    (by simp; linarith : (q + 1 : ℝ) ∈ Ici 2) (by norm_num : (3 : ℝ) ∈ Ici 2) (by linarith)
  exact hmono.trans_eq (by
    simpa [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Nat.factorial] using
      Real.Gamma_nat_eq_factorial 2)

private lemma gamma_two_mul_add_one_le_twentyFour {q : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 2) :
    Real.Gamma (2 * q + 1) ≤ 24 := by
  have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
    (by simp; linarith : (2 * q + 1 : ℝ) ∈ Ici 2) (by norm_num : (5 : ℝ) ∈ Ici 2) (by linarith)
  exact hmono.trans_eq (by
    simpa [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Nat.factorial] using
      Real.Gamma_nat_eq_factorial 4)

/-- Parametric moment envelope `M_{ws} = E[|1 + s / η|^q] ≤ 2^(q - 1) * (1 + Γ(q + 1))` for
`s ~ Exp(1 / η)`, `0 < η`, and `1 ≤ q` (Appendix C.4, line 469). -/
theorem expMeasure_steinPlusStepMoment_le_tilde {η q : ℝ} (hη : 0 < η) (hq1 : 1 ≤ q) :
    ∫ s, |1 + s / η| ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤
      (2 : ℝ) ^ (q - 1) * (1 + Real.Gamma (q + 1)) := by
  have hr : 0 < 1 / η := one_div_pos.2 hη
  have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure (1 / η)) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 0
  have hq_int : Integrable (fun s : ℝ ↦ (s / η) ^ q) (ProbabilityTheory.expMeasure (1 / η)) := by
    refine (((TauCeti.Probability.integrable_rpow_expMeasure_iff hr q).2 (by linarith)).const_mul
      (η ^ q)⁻¹).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
    rw [Real.div_rpow hs.le hη.le, div_eq_mul_inv, mul_comm]
  have hdom_int : Integrable (fun s : ℝ ↦ (2 : ℝ) ^ (q - 1) * (1 + (s / η) ^ q))
      (ProbabilityTheory.expMeasure (1 / η)) := (h0.add hq_int).const_mul _
  have hae : ∀ᵐ s ∂(ProbabilityTheory.expMeasure (1 / η)),
      |1 + s / η| ^ q ≤ (2 : ℝ) ^ (q - 1) * (1 + (s / η) ^ q) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
    have hu : 0 ≤ s / η := div_nonneg hs.le hη.le
    rw [abs_of_pos (by linarith)]
    simpa [Real.one_rpow] using add_rpow_le_two_rpow_mul_self zero_le_one hu hq1
  have hint_lhs : Integrable (fun s : ℝ ↦ |1 + s / η| ^ q)
      (ProbabilityTheory.expMeasure (1 / η)) := by
    refine hdom_int.mono' (((continuous_const.add (continuous_id.div_const η)).abs.rpow_const
      fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable) ?_
    filter_upwards [hae] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]; exact hs
  calc
    ∫ s, |1 + s / η| ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤
        ∫ s, (2 : ℝ) ^ (q - 1) * (1 + (s / η) ^ q) ∂(ProbabilityTheory.expMeasure (1 / η)) :=
      integral_mono_ae hint_lhs hdom_int hae
    _ = (2 : ℝ) ^ (q - 1) * (1 + Real.Gamma (q + 1)) := by
      rw [integral_const_mul, integral_add h0 hq_int,
        show ∫ _ : ℝ, (1 : ℝ) ∂(ProbabilityTheory.expMeasure (1 / η)) = 1 by
          simpa using TauCeti.Probability.integral_pow_expMeasure hr 0,
        expMeasure_div_rpow_moment hη (by linarith)]

private lemma integral_add₃ {μ : Measure ℝ} {f g h : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ s, (f s + g s + h s) ∂μ = (∫ s, f s ∂μ + ∫ s, g s ∂μ) + ∫ s, h s ∂μ := by
  have h1 := integral_add (hf.add hg) hh
  have h2 := integral_add hf hg
  simp only [Pi.add_apply] at h1 h2
  linarith

/-- Exact `q = 2` evaluation `E[|1 + s / η|^2] = 5` for `s ~ Exp(1 / η)` (`0 < η`),
witnessing sharpness of the bound `M_{ws} ≤ 5`. -/
theorem expMeasure_steinPlusStepMoment_two {η : ℝ} (hη : 0 < η) :
    ∫ s, |1 + s / η| ^ (2 : ℝ) ∂(ProbabilityTheory.expMeasure (1 / η)) = 5 := by
  have hr : 0 < 1 / η := one_div_pos.2 hη
  have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure (1 / η)) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 0
  have h1 : Integrable (fun s : ℝ ↦ (2 / η) * s) (ProbabilityTheory.expMeasure (1 / η)) := by
    simpa only [pow_one] using
      (TauCeti.Probability.integrable_pow_expMeasure hr 1).const_mul (2 / η)
  have h2 : Integrable (fun s : ℝ ↦ (1 / η ^ 2) * s ^ 2)
      (ProbabilityTheory.expMeasure (1 / η)) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 2).const_mul (1 / η ^ 2)
  have hae : ∀ᵐ s ∂(ProbabilityTheory.expMeasure (1 / η)),
      |1 + s / η| ^ (2 : ℝ) = 1 + (2 / η) * s + (1 / η ^ 2) * s ^ 2 := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
    have hu : 0 ≤ s / η := div_nonneg hs.le hη.le
    rw [abs_of_pos (by linarith), Real.rpow_two, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv, ← inv_pow]; ring
  rw [integral_congr_ae hae, integral_add₃ h0 h1 h2,
    show ∫ _, (1 : ℝ) ∂(ProbabilityTheory.expMeasure (1 / η)) = 1 by
      simpa using TauCeti.Probability.integral_pow_expMeasure hr 0,
    integral_const_mul, expMeasure_first_moment hη,
    integral_const_mul, expMeasure_second_moment hη]
  field_simp [hη.ne']; ring

/-- Sharp moment bound `M_{ws} = E[|1 + s / η|^q] ≤ 5` for `s ~ Exp(1 / η)` and `1 < q ≤ 2`
(attained at `q = 2`). -/
theorem expMeasure_steinPlusStepMoment_le_five {η q : ℝ} (hη : 0 < η)
    (hq1 : 1 < q) (hq2 : q ≤ 2) :
    ∫ s, |1 + s / η| ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤ 5 := by
  have hr : 0 < 1 / η := one_div_pos.2 hη
  have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure (1 / η)) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 0
  have h1 : Integrable (fun s : ℝ ↦ (2 / η) * s) (ProbabilityTheory.expMeasure (1 / η)) := by
    simpa only [pow_one] using
      (TauCeti.Probability.integrable_pow_expMeasure hr 1).const_mul (2 / η)
  have h2 : Integrable (fun s : ℝ ↦ (1 / η ^ 2) * s ^ 2) (ProbabilityTheory.expMeasure (1 / η)) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 2).const_mul (1 / η ^ 2)
  have hsq_int : Integrable (fun s : ℝ ↦ |1 + s / η| ^ (2 : ℝ))
      (ProbabilityTheory.expMeasure (1 / η)) := by
    refine ((h0.add h1).add h2).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
    have hu : 0 ≤ s / η := div_nonneg hs.le hη.le
    simp only [Pi.add_apply]
    rw [abs_of_pos (by linarith), Real.rpow_two, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv, ← inv_pow]; ring
  have hae : ∀ᵐ s ∂(ProbabilityTheory.expMeasure (1 / η)),
      |1 + s / η| ^ q ≤ |1 + s / η| ^ (2 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
    have hu : 0 ≤ s / η := div_nonneg hs.le hη.le
    rw [abs_of_pos (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hq2
  have hint_lhs : Integrable (fun s : ℝ ↦ |1 + s / η| ^ q)
      (ProbabilityTheory.expMeasure (1 / η)) := by
    refine hsq_int.mono' (((continuous_const.add (continuous_id.div_const η)).abs.rpow_const
      fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable) ?_
    filter_upwards [hae] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]; exact hs
  exact (integral_mono_ae hint_lhs hsq_int hae).trans_eq (expMeasure_steinPlusStepMoment_two hη)

/-- Appendix C.4 envelope `M_{ws} = E[|1 + s / η|^q] ≤ 6` for `s ~ Exp(1 / η)` and `1 < q ≤ 2`
(deduced from `expMeasure_steinPlusStepMoment_le_tilde` and `Γ(q + 1) ≤ 2`). -/
theorem expMeasure_steinPlusStepMoment_le_six {η q : ℝ} (hη : 0 < η)
    (hq1 : 1 < q) (hq2 : q ≤ 2) :
    ∫ s, |1 + s / η| ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤ 6 := by
  have h2 : (2 : ℝ) ^ (q - 1) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q - 1 ≤ 1)
  have hgam : 1 + Real.Gamma (q + 1) ≤ 3 := by linarith [gamma_add_one_le_two hq1.le hq2]
  exact (expMeasure_steinPlusStepMoment_le_tilde hη hq1.le).trans
    ((mul_le_mul h2 hgam (by linarith [Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)])
      zero_le_two).trans_eq (by norm_num))

/-- Mean of `betaMeasure 1 (1 / η - 1)` equals `η` for `0 < η < 1` (Algorithm 2, line 9). -/
theorem betaMeasure_one_first_moment {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∫ s, s ∂(ProbabilityTheory.betaMeasure 1 (1 / η - 1)) = η := by
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  rw [TauCeti.Probability.integral_id_betaMeasure zero_lt_one hK]; field_simp [hη0.ne']; ring

/-- Second moment of `betaMeasure 1 K` equals `(2 * (1 + K) / (2 + K)) * η ^ 2` where
`η = (1 + K)⁻¹` (Appendix C.4). -/
theorem betaMeasure_one_second_moment {K : ℝ} (hK : 0 < K) :
    ∫ s, s ^ 2 ∂(ProbabilityTheory.betaMeasure 1 K) =
      (2 * (1 + K) / (2 + K)) * ((1 + K)⁻¹) ^ 2 := by
  rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod zero_lt_one hK 2,
    Finset.prod_range_succ, Finset.prod_range_one]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one]
  have h1K : 0 < 1 + K := by linarith
  have h2K : 0 < 2 + K := by linarith
  field_simp [h1K.ne', h2K.ne']; ring

/-- Exact descent constant `C_s = E[s²] / η² = 2 / (1 + η)` for `s ~ Beta(1, 1 / η - 1)` with
`0 < η < 1` (Appendix C.4, line 482). -/
theorem betaMeasure_one_descentConst_eq {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    descentConst (∫ s, s ^ 2 ∂(ProbabilityTheory.betaMeasure 1 (1 / η - 1))) η =
      2 / (1 + η) := by
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have h1K : 1 + (1 / η - 1) = 1 / η := by ring
  have hinv : (1 + (1 / η - 1))⁻¹ = η := by rw [h1K, one_div, inv_inv]
  rw [descentConst_def, betaMeasure_one_second_moment hK, hinv, h1K]
  have h1pη : 0 < 1 + η := by linarith
  have h2K : 2 + (1 / η - 1) = (1 + η) / η := by field_simp [hη0.ne']; ring
  rw [h2K]; field_simp [hη0.ne', h1pη.ne']

/-- Descent constant `C_s = E[s²] / η² = 2 * (1 + K) / (2 + K) ≤ 2` for `s ~ Beta(1, K)`
(Appendix C.4). -/
theorem betaMeasure_one_descentConst_le_two {K : ℝ} (hK : 0 < K) :
    descentConst (∫ s, s ^ 2 ∂(ProbabilityTheory.betaMeasure 1 K)) ((1 + K)⁻¹) ≤ 2 := by
  rw [descentConst_def, betaMeasure_one_second_moment hK]
  have h1K : 0 < 1 + K := by linarith
  have h2K : 0 < 2 + K := by linarith
  have hcancel : (2 * (1 + K) / (2 + K)) * ((1 + K)⁻¹) ^ 2 / ((1 + K)⁻¹) ^ 2 =
      2 * (1 + K) / (2 + K) := by field_simp [h1K.ne', h2K.ne']
  rw [hcancel, div_le_iff₀ h2K]; linarith

private lemma betaMeasure_one_steinWeight_ae_le {η q : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hq0 : 0 ≤ q) :
    let K := 1 / η - 1
    ∀ᵐ s ∂(ProbabilityTheory.betaMeasure 1 K), |((1 - s) / K) / η| ^ q ≤ (1 - η) ^ (-q) := by
  intro K
  have h1η : 0 < 1 - η := sub_pos.2 hη1
  have hKη : K * η = 1 - η := by dsimp [K]; field_simp [hη0.ne']
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 K] with s hs
  have h1s : 0 < 1 - s := sub_pos.2 hs.2
  rw [div_div, hKη, abs_of_pos (div_pos h1s h1η)]
  exact (Real.rpow_le_rpow (div_nonneg h1s.le h1η.le)
    (div_le_div_of_nonneg_right (sub_le_self 1 hs.1.le) h1η.le) hq0).trans_eq
    (by rw [one_div, Real.inv_rpow h1η.le, Real.rpow_neg h1η.le])

private lemma integrable_betaOne_steinWeight_rpow {η q : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hq0 : 0 ≤ q) :
    let K := 1 / η - 1
    Integrable (fun s : ℝ ↦ |((1 - s) / K) / η| ^ q) (ProbabilityTheory.betaMeasure 1 K) := by
  intro K
  have hK : 0 < K := sub_pos.2 (one_lt_one_div hη0 hη1)
  have hc : Integrable (fun _ : ℝ ↦ (1 - η) ^ (-q)) (ProbabilityTheory.betaMeasure 1 K) := by
    simpa using (TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 0).const_mul
      ((1 - η) ^ (-q))
  refine hc.mono' ((((continuous_const.sub continuous_id).div_const K).div_const η).abs.rpow_const
    fun _ ↦ Or.inr hq0).aestronglyMeasurable ?_
  filter_upwards [betaMeasure_one_steinWeight_ae_le hη0 hη1 hq0] with s hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]; exact hs

/-- Stein weight moment bound `M_w = E[|((1 - s) / K) / η|^q] ≤ (1 - η)^(-q)` for
`s ~ Beta(1, K)` with `K = 1 / η - 1`, `0 < η < 1`, and `1 < q` (Appendix C.4, line 489). -/
theorem betaMeasure_one_steinWeightMoment_le {η q : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hq1 : 1 < q) :
    let K := 1 / η - 1
    ∫ s, |((1 - s) / K) / η| ^ q ∂(ProbabilityTheory.betaMeasure 1 K) ≤ (1 - η) ^ (-q) := by
  intro K
  have hK : 0 < K := sub_pos.2 (one_lt_one_div hη0 hη1)
  have hconst_int : Integrable (fun _ : ℝ ↦ (1 - η) ^ (-q))
      (ProbabilityTheory.betaMeasure 1 K) := by
    simpa using (TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 0).const_mul
      ((1 - η) ^ (-q))
  have h1 : (fun _ : ℝ ↦ (1 - η) ^ (-q)) = fun _ : ℝ ↦ (1 - η) ^ (-q) * (1 : ℝ) := by ext; ring
  exact (integral_mono_ae (integrable_betaOne_steinWeight_rpow hη0 hη1 (by linarith))
    hconst_int (betaMeasure_one_steinWeight_ae_le hη0 hη1 (by linarith))).trans_eq
    (by rw [h1, integral_const_mul,
      show ∫ _ : ℝ, (1 : ℝ) ∂(ProbabilityTheory.betaMeasure 1 K) = 1 by
        simpa using TauCeti.Probability.integral_pow_betaMeasure_eq_prod zero_lt_one hK 0,
      mul_one])

/-- Uniform Beta Stein-weight moment bound `M_w ≤ betaMwHat q = 2 ^ q` for `0 < η ≤ 1 / 2` and
`1 < q` (Appendix C.4, line 496). -/
theorem betaMeasure_one_steinWeightMoment_le_two_rpow {η q : ℝ} (hη0 : 0 < η)
    (hη_half : η ≤ 1 / 2) (hq1 : 1 < q) :
    let K := 1 / η - 1
    ∫ s, |((1 - s) / K) / η| ^ q ∂(ProbabilityTheory.betaMeasure 1 K) ≤ betaMwHat q := by
  have hη1 : η < 1 := lt_of_le_of_lt hη_half (by norm_num)
  have h1η : 0 < 1 - η := sub_pos.2 hη1
  have hinv_le : (1 - η)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ h1η]; linarith
  have hpow : (1 - η) ^ (-q) ≤ betaMwHat q := by
    rw [betaMwHat_def, Real.rpow_neg h1η.le, ← Real.inv_rpow h1η.le]
    exact Real.rpow_le_rpow (inv_nonneg.2 h1η.le) hinv_le (by linarith)
  exact (betaMeasure_one_steinWeightMoment_le hη0 hη1 hq1).trans hpow

/-- Uniform Beta Stein-weight moment bound `M_w ≤ 4` for `0 < η ≤ 1 / 2` and `1 < q ≤ 2`
(Appendix C.4, line 489). -/
theorem betaMeasure_one_steinWeightMoment_le_four {η q : ℝ} (hη0 : 0 < η)
    (hη_half : η ≤ 1 / 2) (hq1 : 1 < q) (hq2 : q ≤ 2) :
    let K := 1 / η - 1
    ∫ s, |((1 - s) / K) / η| ^ q ∂(ProbabilityTheory.betaMeasure 1 K) ≤ 4 := by
  have h2q : betaMwHat q ≤ 4 := by
    rw [betaMwHat_def]
    simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
      Real.rpow_le_rpow_of_exponent_le one_le_two hq2
  exact (betaMeasure_one_steinWeightMoment_le_two_rpow hη0 hη_half hq1).trans h2q

/-- Combined Stein-plus-step moment bound `M_{ws} = E[|((1 - s) / K) / η + s / η|^q] ≤`
`(5 - 4 * η) / (1 - η^2)` for `s ~ Beta(1, K)` with `K = 1 / η - 1`, `0 < η < 1`, and
`1 < q ≤ 2`. -/
theorem betaMeasure_one_steinPlusStepMoment_le {η q : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hq1 : 1 < q) (hq2 : q ≤ 2) :
    let K := 1 / η - 1
    ∫ s, |((1 - s) / K) / η + s / η| ^ q ∂(ProbabilityTheory.betaMeasure 1 K) ≤
      (5 - 4 * η) / (1 - η ^ 2) := by
  intro K
  have hK : 0 < K := sub_pos.2 (one_lt_one_div hη0 hη1)
  have h1η : 0 < 1 - η := sub_pos.2 hη1
  have hKη : K * η = 1 - η := by dsimp [K]; field_simp [hη0.ne']
  set c₀ : ℝ := 1 / (1 - η) ^ 2
  set c₁ : ℝ := 2 / (η * (1 - η)) - 2 / (1 - η) ^ 2
  set c₂ : ℝ := 1 / (1 - η) ^ 2 - 2 / (η * (1 - η)) + 1 / η ^ 2
  have hc₀ : Integrable (fun _ : ℝ ↦ c₀ * (1 : ℝ)) (ProbabilityTheory.betaMeasure 1 K) := by
    simpa using (TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 0).const_mul c₀
  have hc₁ : Integrable (fun s : ℝ ↦ c₁ * s) (ProbabilityTheory.betaMeasure 1 K) := by
    simpa using (TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 1).const_mul c₁
  have hc₂ : Integrable (fun s : ℝ ↦ c₂ * s ^ 2) (ProbabilityTheory.betaMeasure 1 K) :=
    (TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 2).const_mul c₂
  have hdom_int : Integrable (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2)
      (ProbabilityTheory.betaMeasure 1 K) :=
    ((hc₀.add hc₁).add hc₂).congr (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply]; ring)
  have hae : ∀ᵐ s ∂(ProbabilityTheory.betaMeasure 1 K),
      |((1 - s) / K) / η + s / η| ^ q ≤ c₀ + c₁ * s + c₂ * s ^ 2 := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 K] with s hs
    have hge1 : 1 ≤ (1 - s) / (1 - η) + s / η := by
      have hp1 : 1 - s ≤ (1 - s) / (1 - η) := by rw [le_div_iff₀ h1η]; nlinarith [hs.2]
      have hp2 : s ≤ s / η := by rw [le_div_iff₀ hη0]; nlinarith [hs.1]
      linarith
    rw [div_div, hKη, abs_of_pos (by linarith)]
    calc
      ((1 - s) / (1 - η) + s / η) ^ q ≤ ((1 - s) / (1 - η) + s / η) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge1 hq2
      _ = ((1 - s) / (1 - η) + s / η) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      _ = c₀ + c₁ * s + c₂ * s ^ 2 := by
        dsimp [c₀, c₁, c₂]; field_simp [hη0.ne', h1η.ne']; ring
  have hint_lhs : Integrable (fun s : ℝ ↦ |((1 - s) / K) / η + s / η| ^ q)
      (ProbabilityTheory.betaMeasure 1 K) := by
    refine hdom_int.mono'
      (((((continuous_const.sub continuous_id).div_const K).div_const η).add
        (continuous_id.div_const η)).abs.rpow_const
        fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable ?_
    filter_upwards [hae] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]; exact hs
  have hrew : (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2) =
      fun s : ℝ ↦ c₀ * (1 : ℝ) + c₁ * s + c₂ * s ^ 2 := by ext s; ring
  refine (integral_mono_ae hint_lhs hdom_int hae).trans_eq ?_
  rw [hrew, integral_add₃ hc₀ hc₁ hc₂, integral_const_mul,
    show ∫ _ : ℝ, (1 : ℝ) ∂(ProbabilityTheory.betaMeasure 1 K) = 1 by
      simpa using TauCeti.Probability.integral_pow_betaMeasure_eq_prod zero_lt_one hK 0,
    integral_const_mul, betaMeasure_one_first_moment hη0 hη1,
    integral_const_mul, betaMeasure_one_second_moment hK]
  have h1pη : 1 + η ≠ 0 := by linarith
  have h1mη2 : 1 - η ^ 2 ≠ 0 := by nlinarith
  dsimp [c₀, c₁, c₂, K]; field_simp [hη0.ne', h1η.ne', h1pη, h1mη2]; ring

private lemma rpow_le_tangent_of_pos_self {x b θ : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    x ^ θ ≤ b ^ θ + θ * b ^ (θ - 1) * (x - b) := by
  by_cases hθeq : θ = 1
  · subst hθeq; simp
  · have h1θ : 0 < 1 - θ := sub_pos.2 (lt_of_le_of_ne hθ1 hθeq)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ.le
      (div_nonneg hx hb.le) zero_le_one (add_sub_cancel θ 1)
    rw [Real.one_rpow, mul_one, Real.div_rpow hx hb.le] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm (Real.rpow_pos_of_pos hb θ).le
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb θ).ne'] at hmul
    have hpow : b ^ θ * b⁻¹ = b ^ (θ - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_neg_one]
    calc
      x ^ θ ≤ b ^ θ * (θ * (x / b) + (1 - θ) * 1) := hmul
      _ = b ^ θ + θ * (b ^ θ * b⁻¹) * (x - b) := by field_simp [hb.ne']; ring
      _ = b ^ θ + θ * b ^ (θ - 1) * (x - b) := by rw [hpow]

/-- Uniform Beta combined-moment bound `M_{ws} ≤ betaMwsHat q` for `0 < η ≤ 1 / 2` and `1 < q ≤ 2`
(Appendix C.4, lines 492–498). -/
theorem betaMeasure_one_steinPlusStepMoment_le_hat {η q : ℝ} (hη0 : 0 < η)
    (hη_half : η ≤ 1 / 2) (hq1 : 1 < q) (hq2 : q ≤ 2) :
    let K := 1 / η - 1
    ∫ s, |((1 - s) / K) / η + s / η| ^ q ∂(ProbabilityTheory.betaMeasure 1 K) ≤
      betaMwsHat q := by
  intro K
  have hη1 : η < 1 := lt_of_le_of_lt hη_half (by norm_num)
  have hK : 0 < K := sub_pos.2 (one_lt_one_div hη0 hη1)
  have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 K) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let μ := ProbabilityTheory.betaMeasure 1 K
  have hw_int := integrable_betaOne_steinWeight_rpow hη0 hη1 hq0.le
  have hs_int : Integrable (fun s : ℝ ↦ (s / η) ^ q) μ := by
    have hpow := (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (α := 1)
      (β := K) (q := q) (s := 0) zero_lt_one hK).2 ⟨by linarith, by linarith⟩
    refine (hpow.const_mul (η ^ q)⁻¹).congr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 K] with s hs
    rw [Real.rpow_zero, mul_one, Real.div_rpow hs.1.le hη0.le, div_eq_mul_inv, mul_comm]
  have hs2_int : Integrable (fun s : ℝ ↦ (s / η) ^ 2) μ := by
    refine ((TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 2).const_mul
      (1 / η ^ 2)).congr (ae_of_all _ fun s ↦ by ring)
  have hdom_int : Integrable (fun s : ℝ ↦ (2 : ℝ) ^ (q - 1) *
      (|((1 - s) / K) / η| ^ q + (s / η) ^ q)) μ := (hw_int.add hs_int).const_mul _
  have hae_split : ∀ᵐ s ∂μ, |((1 - s) / K) / η + s / η| ^ q ≤
      (2 : ℝ) ^ (q - 1) * (|((1 - s) / K) / η| ^ q + (s / η) ^ q) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 K] with s hs
    have hwa : 0 ≤ ((1 - s) / K) / η := div_nonneg (div_nonneg (sub_nonneg.2 hs.2.le) hK.le) hη0.le
    have hsa : 0 ≤ s / η := div_nonneg hs.1.le hη0.le
    rw [abs_of_nonneg (add_nonneg hwa hsa), abs_of_nonneg hwa]
    exact add_rpow_le_two_rpow_mul_self hwa hsa hq1.le
  have hint_lhs : Integrable (fun s : ℝ ↦ |((1 - s) / K) / η + s / η| ^ q) μ := by
    refine hdom_int.mono'
      (((((continuous_const.sub continuous_id).div_const K).div_const η).add
        (continuous_id.div_const η)).abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable ?_
    filter_upwards [hae_split] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]; exact hs
  let b : ℝ := 2 / (1 + η)
  have hb_pos : 0 < b := div_pos zero_lt_two (by linarith)
  have hs2_eq : ∫ s, (s / η) ^ 2 ∂μ = b := by
    rw [show (fun s : ℝ ↦ (s / η) ^ 2) = fun s : ℝ ↦ (1 / η ^ 2) * s ^ 2 from
      funext fun s ↦ by ring, integral_const_mul]
    have hdc := betaMeasure_one_descentConst_eq hη0 hη1
    rw [descentConst_def] at hdc; dsimp [b]; rw [← hdc]; dsimp [μ, K]; ring
  have hs_jensen : ∫ s, (s / η) ^ q ∂μ ≤ (2 : ℝ) ^ (q / 2) := by
    set θ : ℝ := q / 2
    have hθ0 : 0 < θ := by positivity
    have htan_ae : ∀ᵐ s ∂μ, (s / η) ^ q ≤ b ^ θ + θ * b ^ (θ - 1) * ((s / η) ^ 2 - b) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 K] with s hs
      have hsa : 0 ≤ s / η := div_nonneg hs.1.le hη0.le
      have htan := rpow_le_tangent_of_pos_self (sq_nonneg (s / η)) hb_pos hθ0
        (by dsimp [θ]; linarith)
      have hpow : ((s / η) ^ (2 : ℕ)) ^ θ = (s / η) ^ q := by
        rw [← Real.rpow_natCast (s / η) 2, ← Real.rpow_mul hsa, Nat.cast_ofNat,
          show (2 : ℝ) * θ = q by dsimp [θ]; ring]
      simpa [hpow] using htan
    have hconst_int : Integrable (fun _ : ℝ ↦ b ^ θ) μ := integrable_const _
    have hlin_int : Integrable (fun s : ℝ ↦ θ * b ^ (θ - 1) * ((s / η) ^ 2 - b)) μ :=
      (hs2_int.sub (integrable_const b)).const_mul _
    have hsum_int : ∫ s, (b ^ θ + θ * b ^ (θ - 1) * ((s / η) ^ 2 - b)) ∂μ =
        (∫ _ : ℝ, b ^ θ ∂μ) + ∫ s, θ * b ^ (θ - 1) * ((s / η) ^ 2 - b) ∂μ :=
      integral_add hconst_int hlin_int
    have hzero_lin : ∫ s, θ * b ^ (θ - 1) * ((s / η) ^ 2 - b) ∂μ = 0 := by
      rw [integral_const_mul, integral_sub hs2_int (integrable_const b), hs2_eq,
        integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    have hmono := integral_mono_ae hs_int (hconst_int.add hlin_int) htan_ae
    simp only [Pi.add_apply] at hmono
    rw [hsum_int, hzero_lin, add_zero, integral_const, probReal_univ, one_smul] at hmono
    have hb_le : b ≤ 2 := by dsimp [b]; rw [div_le_iff₀ (by linarith)]; linarith
    exact hmono.trans (Real.rpow_le_rpow hb_pos.le hb_le hθ0.le)
  have h1 : ∫ s, |((1 - s) / K) / η + s / η| ^ q ∂μ ≤
      (2 : ℝ) ^ (q - 1) * (∫ s, |((1 - s) / K) / η| ^ q ∂μ + ∫ s, (s / η) ^ q ∂μ) := by
    refine (integral_mono_ae hint_lhs hdom_int hae_split).trans_eq ?_
    rw [integral_const_mul, integral_add hw_int hs_int]
  have hmw := betaMeasure_one_steinWeightMoment_le_two_rpow hη0 hη_half hq1
  rw [betaMwHat_def] at hmw
  exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add hmw hs_jensen)
    (Real.rpow_nonneg zero_le_two _)).trans_eq (betaMwsHat_def q).symm)

/-- Bound `betaMwsHat q ≤ 12` for `q ≤ 2` (Appendix C.4, line 497). -/
theorem betaMwsHat_le_twelve {q : ℝ} (hq2 : q ≤ 2) : betaMwsHat q ≤ 12 := by
  rw [betaMwsHat_def]
  have h1 : (2 : ℝ) ^ (q - 1) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q - 1 ≤ 1)
  have h2 : (2 : ℝ) ^ q ≤ 4 := by
    simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
      Real.rpow_le_rpow_of_exponent_le one_le_two hq2
  have h3 : (2 : ℝ) ^ (q / 2) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q / 2 ≤ 1)
  exact (mul_le_mul h1 (add_le_add h2 h3) (by positivity) zero_le_two).trans_eq (by norm_num)

/-- Uniform Beta combined-moment bound `M_{ws} ≤ 12` for `0 < η ≤ 1 / 2` and `1 < q ≤ 2`
(Appendix C.4, line 497). -/
theorem betaMeasure_one_steinPlusStepMoment_le_twelve {η q : ℝ} (hη0 : 0 < η)
    (hη_half : η ≤ 1 / 2) (hq1 : 1 < q) (hq2 : q ≤ 2) :
    let K := 1 / η - 1
    ∫ s, |((1 - s) / K) / η + s / η| ^ q ∂(ProbabilityTheory.betaMeasure 1 K) ≤ 12 :=
  (betaMeasure_one_steinPlusStepMoment_le_hat hη0 hη_half hq1 hq2).trans (betaMwsHat_le_twelve hq2)

private lemma one_div_one_sub_rpow_le_two_rpow {p a : ℝ} (hp : 0 ≤ p) (ha : a ≤ 1 / 2) :
    1 / (1 - a) ^ p ≤ (2 : ℝ) ^ p := by
  have hpow : (1 / 2 : ℝ) ^ p ≤ (1 - a) ^ p := Real.rpow_le_rpow (by norm_num) (by linarith) hp
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
  calc
    (1 : ℝ) = (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
      rw [← Real.mul_rpow zero_le_two (by norm_num), mul_one_div_cancel two_ne_zero, Real.one_rpow]
    _ ≤ (2 : ℝ) ^ p * (1 - a) ^ p := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg zero_le_two _)

/-- Uniform bound `1 / (1 - q * u) ^ (q + 1) ≤ 8` for `1 < q ≤ 2` and `q * u ≤ 1 / 2`
(Appendix C.4, line 509). -/
theorem one_div_one_sub_rpow_le_eight {q u : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hqu : q * u ≤ 1 / 2) :
    1 / (1 - q * u) ^ (q + 1) ≤ 8 :=
  (one_div_one_sub_rpow_le_two_rpow (by linarith) hqu).trans
    (by simpa [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q + 1 ≤ 3))

/-- Uniform bound `1 / (1 - q * u) ^ (2 * q + 1) ≤ 32` for `1 < q ≤ 2` and `q * u ≤ 1 / 2`
(Appendix C.4, line 511). -/
theorem one_div_one_sub_rpow_le_thirtyTwo {q u : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hqu : q * u ≤ 1 / 2) :
    1 / (1 - q * u) ^ (2 * q + 1) ≤ 32 :=
  (one_div_one_sub_rpow_le_two_rpow (by linarith) hqu).trans
    (by simpa [show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 * q + 1 ≤ 5))

/-- Nonnegativity of `steinTildeCB q u` for `-1 < q` and `q * u < 1`. -/
theorem steinTildeCB_nonneg {q u : ℝ} (hq : -1 < q) (hqu : q * u < 1) :
    0 ≤ steinTildeCB q u := by
  rw [steinTildeCB_def]
  have := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)
  have := Real.rpow_pos_of_pos (sub_pos.2 hqu) (q + 1)
  positivity

/-- Uniform bound `steinTildeCB q u ≤ 8 * 2^(q - 1) * (1 + Γ(q + 1))` for `1 < q ≤ 2` and
`q * u ≤ 1 / 2` (Appendix C.4, lines 506–514). -/
theorem steinTildeCB_le {q u : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (hqu : q * u ≤ 1 / 2) :
    steinTildeCB q u ≤ 8 * (2 : ℝ) ^ (q - 1) * (1 + Real.Gamma (q + 1)) := by
  rw [steinTildeCB_def, div_eq_mul_inv, ← one_div]
  have hgam : 0 ≤ (2 : ℝ) ^ (q - 1) * (1 + Real.Gamma (q + 1)) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1); positivity
  exact (mul_le_mul_of_nonneg_left (one_div_one_sub_rpow_le_eight hq1 hq2 hqu) hgam).trans_eq
    (by ring)

/-- Absolute constant bound `steinTildeCB q u ≤ 48` for `1 < q ≤ 2` and `q * u ≤ 1 / 2`
(Appendix C.4, lines 506–514). -/
theorem steinTildeCB_le_fortyEight {q u : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (hqu : q * u ≤ 1 / 2) :
    steinTildeCB q u ≤ 48 := by
  have h2 : (2 : ℝ) ^ (q - 1) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q - 1 ≤ 1)
  have hgam : 1 + Real.Gamma (q + 1) ≤ 3 := by linarith [gamma_add_one_le_two hq1.le hq2]
  have hnn : 0 ≤ 1 + Real.Gamma (q + 1) := by
    linarith [Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)]
  exact (steinTildeCB_le hq1 hq2 hqu).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hgam hnn (by norm_num)).trans_eq
      (by norm_num))

/-- Nonnegativity of `steinTildeCA q u Mws` for `-1 / 2 < q`, `0 ≤ u`, `q * u < 1`, and `0 ≤ Mws`.
-/
theorem steinTildeCA_nonneg {q u Mws : ℝ} (hq : -1 / 2 < q) (hu : 0 ≤ u) (hqu : q * u < 1)
    (hMws : 0 ≤ Mws) :
    0 ≤ steinTildeCA q u Mws := by
  rw [steinTildeCA_def]
  have := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * q + 1)
  have := Real.rpow_pos_of_pos (sub_pos.2 hqu) (2 * q + 1)
  positivity

/-- Uniform bound `steinTildeCA q u Mws ≤ 2 * (Mws + 416)` for `1 < q ≤ 2`, `0 ≤ u`,
`q * u ≤ 1 / 2`, and `0 ≤ Mws` (Appendix C.4, lines 506–514). -/
theorem steinTildeCA_le {q u Mws : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (hu : 0 ≤ u)
    (hqu : q * u ≤ 1 / 2) (hMws : 0 ≤ Mws) :
    steinTildeCA q u Mws ≤ 2 * (Mws + 416) := by
  rw [steinTildeCA_def]
  have h2uq : (2 * u) ^ q ≤ 1 := Real.rpow_le_one (by linarith) (by nlinarith) (by linarith)
  have hu_pow : u ^ q * (2 : ℝ) ^ (q - 1) ≤ 1 / 2 := by
    have heq : u ^ q * (2 : ℝ) ^ (q - 1) = (2 * u) ^ q / 2 := by
      rw [Real.mul_rpow zero_le_two hu, sub_eq_add_neg, Real.rpow_add zero_lt_two,
        Real.rpow_neg_one]; ring
    rw [heq]; linarith
  have hgam : Real.Gamma (q + 1) + Real.Gamma (2 * q + 1) ≤ 26 := by
    linarith [gamma_add_one_le_two hq1.le hq2,
      gamma_two_mul_add_one_le_twentyFour (by linarith) hq2]
  have hgam_nn : 0 ≤ Real.Gamma (q + 1) + Real.Gamma (2 * q + 1) := by
    linarith [Real.Gamma_pos_of_pos (by linarith : 0 < q + 1),
      Real.Gamma_pos_of_pos (by linarith : 0 < 2 * q + 1)]
  have hden := one_div_one_sub_rpow_le_thirtyTwo hq1 hq2 hqu
  have hprod : u ^ q * ((2 : ℝ) ^ (q - 1) * (Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) /
      (1 - q * u) ^ (2 * q + 1)) ≤ 416 := by
    calc
      _ = (u ^ q * (2 : ℝ) ^ (q - 1)) *
            ((Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) * (1 / (1 - q * u) ^ (2 * q + 1))) := by
        ring
      _ ≤ (1 / 2) * (26 * 32) := mul_le_mul hu_pow
        (mul_le_mul hgam hden
          (div_nonneg zero_le_one (Real.rpow_nonneg (by linarith) _)) (by norm_num))
        (mul_nonneg hgam_nn (div_nonneg zero_le_one (Real.rpow_nonneg (by linarith) _)))
        (by norm_num)
      _ = 416 := by norm_num
  have h2 : (2 : ℝ) ^ (q - 1) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q - 1 ≤ 1)
  have hbr_nn : 0 ≤ Mws + u ^ q * ((2 : ℝ) ^ (q - 1) *
      (Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) / (1 - q * u) ^ (2 * q + 1)) := by
    have := Real.rpow_nonneg (by linarith : 0 ≤ 1 - q * u) (2 * q + 1); positivity
  exact mul_le_mul h2 (add_le_add le_rfl hprod) hbr_nn zero_le_two

/-- Nonnegativity of `steinCDeltaRpow q Mw Mws` when `0 ≤ Mw`. -/
theorem steinCDeltaRpow_nonneg {q Mw Mws : ℝ} (hMw : 0 ≤ Mw) :
    0 ≤ steinCDeltaRpow q Mw Mws := by
  rw [steinCDeltaRpow_def]
  have : 0 ≤ max Mw (Mws * (2 : ℝ) ^ (q - 1)) := le_max_of_le_left hMw
  positivity

/-- Uniform bound `steinCDeltaRpow q Mw Mws ≤ 4 * max Mw (2 * Mws)` for `q ≤ 2` and
`0 ≤ Mw, Mws` (Appendix C.4 / C.5). -/
theorem steinCDeltaRpow_le {q Mw Mws : ℝ} (hMw : 0 ≤ Mw) (hMws : 0 ≤ Mws) (hq2 : q ≤ 2) :
    steinCDeltaRpow q Mw Mws ≤ 4 * max Mw (2 * Mws) := by
  rw [steinCDeltaRpow_def]
  have h1 : (2 : ℝ) ^ (2 * (q - 1)) ≤ 4 := by
    simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 * (q - 1) ≤ 2)
  have h2 : (2 : ℝ) ^ (q - 1) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q - 1 ≤ 1)
  have hmax : max Mw (Mws * (2 : ℝ) ^ (q - 1)) ≤ max Mw (2 * Mws) :=
    max_le_max le_rfl ((mul_le_mul_of_nonneg_left h2 hMws).trans_eq (mul_comm Mws 2))
  exact mul_le_mul h1 hmax (le_max_of_le_left hMw) (by norm_num)

end DistributionMoments

end Papers.arxiv_2602_06824
