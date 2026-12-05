module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23035.AnalyticTools
public import Papers.arxiv_2601_23035.Algorithm

/-!
# Component Energy Estimates for TRIGA Discrete Lyapunov Analysis

Formalization of the algebraic cancellation identities and one-step weighted energy bounds for the
potential, mixed, and kinetic components of the discrete Lyapunov functional
(`\eqref{def:energy-function-grad-algo}`) used in the proof of , from
Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`).

## Main declarations

* `Papers.arxiv_2601_23035.trigaTau_mul_add_mu_eq`: cancellation identity between `trigaTau` and
  `trigaMu` at successive indices.
* `Papers.arxiv_2601_23035.trigaAlpha_cancel_eq`: cancellation identity between `trigaAlpha` and
  `trigaBeta`.
* `Papers.arxiv_2601_23035.triga_kin_step_eq`: weighted one-step kinetic energy identity.
* `Papers.arxiv_2601_23035.triga_mix_step_le`: weighted one-step mixed energy upper bound.
* `Papers.arxiv_2601_23035.triga_pot_step_le`: weighted one-step potential energy upper bound.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`):
* Proof of  (lines 530–680): `trigaTau_mul_add_mu_eq`,
  `trigaAlpha_cancel_eq`, `triga_kin_step_eq`, `triga_mix_step_le`, `triga_pot_step_le`.

## Formalization Notes

None in this module (the threshold hypotheses `2 ≤ k₀` and `δ * √(s * ε_k) < 1` are explicit).
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace

/-! ### Algebraic and inner-product building blocks -/

section Helpers

private lemma triga_half_norm_sq_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    1 / 2 * ‖a‖ ^ 2 - 1 / 2 * ‖b‖ ^ 2 ≤ ⟪a - b, a⟫_ℝ := by
  have h : ‖b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, a - b⟫_ℝ + ‖a - b‖ ^ 2 := by
    simpa [sub_sub_cancel] using norm_sub_sq_real a (a - b)
  have hcomm : ⟪a, a - b⟫_ℝ = ⟪a - b, a⟫_ℝ := real_inner_comm (a - b) a
  have hnn : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  linarith

private lemma triga_neg_inner_le_young {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 < c) (v w : H) :
    -⟪v, w⟫_ℝ ≤ c / 2 * ‖w‖ ^ 2 + 1 / (2 * c) * ‖v‖ ^ 2 := by
  have hsq := norm_add_sq_real (Real.sqrt c • w) ((Real.sqrt c)⁻¹ • v)
  have h0 : 0 ≤ ‖Real.sqrt c • w + (Real.sqrt c)⁻¹ • v‖ ^ 2 := sq_nonneg _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)), mul_pow, mul_pow,
    Real.sq_sqrt hc.le, inv_pow, Real.sq_sqrt hc.le,
    real_inner_smul_left, real_inner_smul_right] at hsq
  have hsne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsc : Real.sqrt c * ((Real.sqrt c)⁻¹ * ⟪w, v⟫_ℝ) = ⟪v, w⟫_ℝ := by
    rw [real_inner_comm v w]
    field_simp [hsne]
  rw [hsc] at hsq
  have hnn : 0 ≤ c * ‖w‖ ^ 2 + 2 * ⟪v, w⟫_ℝ + c⁻¹ * ‖v‖ ^ 2 := by linarith
  have hinv : c⁻¹ = 2 * (1 / (2 * c)) := by field_simp [hc.ne']
  rw [hinv, mul_assoc] at hnn
  linarith

/-- Cancellation identity connecting `trigaTau` and `trigaMu` at successive indices. -/
theorem trigaTau_mul_add_mu_eq (s δ lam : ℝ) {ε : ℕ → ℝ} {k : ℕ}
    (hs : 0 ≤ s) (hεk1 : 0 < ε (k + 1)) (hden : 1 - δ * Real.sqrt (s * ε k) ≠ 0) :
    trigaTau s lam ε (k + 1) * trigaTau s lam ε k +
        (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) -
        trigaTau s lam ε (k + 1) * (δ * Real.sqrt (s * ε k)) / (1 - δ * Real.sqrt (s * ε k)) +
        trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) = 0 := by
  rw [trigaTau_def, trigaTau_def, trigaMu_succ, Real.sqrt_mul hs, Real.sqrt_mul hs]
  have hs1 : Real.sqrt (ε (k + 1)) ≠ 0 := (Real.sqrt_pos.mpr hεk1).ne'
  have hden' : 1 - δ * (Real.sqrt s * Real.sqrt (ε k)) ≠ 0 := by
    rwa [← Real.sqrt_mul hs]
  field_simp [hs1, hden']
  ring

/-- Cancellation identity connecting `trigaAlpha` and `trigaBeta` at index `k`. -/
theorem trigaAlpha_cancel_eq (s q δ : ℝ) (ε : ℕ → ℝ) (k : ℕ)
    (h1 : 1 - δ * Real.sqrt (s * ε k) ≠ 0) (h2 : 1 - s * ε k ≠ 0) :
    -s / (1 - δ * Real.sqrt (s * ε k)) -
        trigaBeta s q δ ε k * s / (1 - δ * Real.sqrt (s * ε k)) ^ 2 +
        trigaAlpha s q δ ε k * (1 - s * ε k) = 0 := by
  rw [trigaBeta_def, trigaAlpha_def]
  field_simp [h1, h2]
  ring

end Helpers

/-! ### Component estimates for Theorem `theorem:grad-algo` -/

section ComponentEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma triga_mix_diff_inner {g : H → H} {ε : ℕ → ℝ} {δ s lam : ℝ} {x y : ℕ → H} {k : ℕ}
    (htriga : IsTrigaSeq g ε δ s x y) (hk1 : 1 ≤ k) (hne : 1 - δ * Real.sqrt (s * ε k) ≠ 0)
    (v_prev v_curr : H) :
    ⟪(trigaTau s lam ε (k + 1) • (x (k + 1) - v_curr) + (x (k + 1) - x k)) -
        (trigaTau s lam ε k • (x k - v_prev) + (x k - x (k - 1))),
      trigaTau s lam ε (k + 1) • (x (k + 1) - v_curr) + (x (k + 1) - x k)⟫_ℝ =
      trigaTau s lam ε (k + 1) * (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) *
          ‖x (k + 1) - v_curr‖ ^ 2 +
        (trigaTau s lam ε k -
          δ * Real.sqrt (s * ε k) / (1 - δ * Real.sqrt (s * ε k))) * ‖x (k + 1) - x k‖ ^ 2 +
        ((trigaTau s lam ε (k + 1) - trigaTau s lam ε k) +
          trigaTau s lam ε (k + 1) * trigaTau s lam ε k -
          trigaTau s lam ε (k + 1) * (δ * Real.sqrt (s * ε k)) /
            (1 - δ * Real.sqrt (s * ε k))) *
          ⟪x (k + 1) - v_curr, x (k + 1) - x k⟫_ℝ -
        s * trigaTau s lam ε (k + 1) / (1 - δ * Real.sqrt (s * ε k)) *
          ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - v_curr⟫_ℝ -
        s / (1 - δ * Real.sqrt (s * ε k)) *
          ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ -
        trigaTau s lam ε (k + 1) * trigaTau s lam ε k *
          ⟪x (k + 1) - v_curr, v_curr - v_prev⟫_ℝ -
        trigaTau s lam ε k * ⟪x (k + 1) - x k, v_curr - v_prev⟫_ℝ := by
  have hdiff :
      (trigaTau s lam ε (k + 1) • (x (k + 1) - v_curr) + (x (k + 1) - x k)) -
          (trigaTau s lam ε k • (x k - v_prev) + (x k - x (k - 1))) =
        (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) • (x (k + 1) - v_curr) +
          trigaTau s lam ε k • (x (k + 1) - x k) -
          (δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) -
          trigaTau s lam ε k • (v_curr - v_prev) -
          s • tikhonovGrad g (ε k) (y k) := by
    have hstep :
        (trigaTau s lam ε (k + 1) • (x (k + 1) - v_curr) + (x (k + 1) - x k)) -
            (trigaTau s lam ε k • (x k - v_prev) + (x k - x (k - 1))) =
          (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) • (x (k + 1) - v_curr) +
            trigaTau s lam ε k • (x (k + 1) - x k) +
            ((x (k + 1) - x k) - (x k - x (k - 1))) -
            trigaTau s lam ε k • (v_curr - v_prev) := by
      module
    rw [hstep, htriga.phase_diff hk1, neg_smul]
    module
  have hprev := htriga.prev_diff_eq hk1 hne
  have hinner1 :
      ⟪x k - x (k - 1), x (k + 1) - v_curr⟫_ℝ =
        (1 - δ * Real.sqrt (s * ε k))⁻¹ * ⟪x (k + 1) - v_curr, x (k + 1) - x k⟫_ℝ +
          s * (1 - δ * Real.sqrt (s * ε k))⁻¹ *
            ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - v_curr⟫_ℝ := by
    rw [real_inner_comm (x (k + 1) - v_curr), hprev, real_inner_smul_right, inner_add_right,
      real_inner_smul_right, real_inner_comm (tikhonovGrad g (ε k) (y k)) (x (k + 1) - v_curr)]
    ring
  have hinner2 :
      ⟪x k - x (k - 1), x (k + 1) - x k⟫_ℝ =
        (1 - δ * Real.sqrt (s * ε k))⁻¹ * ‖x (k + 1) - x k‖ ^ 2 +
          s * (1 - δ * Real.sqrt (s * ε k))⁻¹ *
            ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ := by
    rw [real_inner_comm (x (k + 1) - x k), hprev, real_inner_smul_right, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (tikhonovGrad g (ε k) (y k)) (x (k + 1) - x k)]
    ring
  let d := (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) • (x (k + 1) - v_curr) +
      trigaTau s lam ε k • (x (k + 1) - x k) -
      (δ * Real.sqrt (s * ε k)) • (x k - x (k - 1)) -
      trigaTau s lam ε k • (v_curr - v_prev) -
      s • tikhonovGrad g (ε k) (y k)
  have hsplitR : ∀ w : H,
      ⟪w, trigaTau s lam ε (k + 1) • (x (k + 1) - v_curr) + (x (k + 1) - x k)⟫_ℝ =
        trigaTau s lam ε (k + 1) * ⟪w, x (k + 1) - v_curr⟫_ℝ + ⟪w, x (k + 1) - x k⟫_ℝ := by
    intro w
    rw [inner_add_right, real_inner_smul_right]
  have hsplitL : ∀ u₁ u₂ u₃ u₄ u₅ v : H,
      ⟪u₁ + u₂ - u₃ - u₄ - u₅, v⟫_ℝ =
        ⟪u₁, v⟫_ℝ + ⟪u₂, v⟫_ℝ - ⟪u₃, v⟫_ℝ - ⟪u₄, v⟫_ℝ - ⟪u₅, v⟫_ℝ := by
    intro u₁ u₂ u₃ u₄ u₅ v
    simp only [inner_sub_left, inner_add_left]
  rw [hdiff]
  change ⟪d, trigaTau s lam ε (k + 1) • (x (k + 1) - v_curr) + (x (k + 1) - x k)⟫_ℝ = _
  rw [hsplitR d]
  dsimp only [d]
  rw [hsplitL, hsplitL]
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (x (k + 1) - v_curr) (x (k + 1) - x k),
    real_inner_comm (x (k + 1) - v_curr) (v_curr - v_prev),
    real_inner_comm (x (k + 1) - x k) (v_curr - v_prev),
    hinner1, hinner2]
  field_simp [hne]
  ring

/-- One-step weighted difference identity for the kinetic energy component `trigaEnergyKin`. -/
theorem triga_kin_step_eq {s q δ lam : ℝ} {g : H → H} {ε : ℕ → ℝ} {x y : ℕ → H} {k : ℕ}
    (htriga : IsTrigaSeq g ε δ s x y) (hk1 : 1 ≤ k) (hden : 1 - δ * Real.sqrt (s * ε k) ≠ 0) :
    trigaEnergyKin (trigaBeta s q δ ε) x (k + 1) -
        trigaEnergyKin (trigaBeta s q δ ε) x k +
        trigaMu s δ lam ε (k + 1) * trigaEnergyKin (trigaBeta s q δ ε) x (k + 1) =
      (trigaBeta s q δ ε (k + 1) / 2 -
          trigaBeta s q δ ε k / (2 * (1 - δ * Real.sqrt (s * ε k)) ^ 2) +
          trigaMu s δ lam ε (k + 1) * trigaBeta s q δ ε (k + 1) / 2) *
          ‖x (k + 1) - x k‖ ^ 2 -
        trigaBeta s q δ ε k * s ^ 2 / (2 * (1 - δ * Real.sqrt (s * ε k)) ^ 2) *
          ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 -
        trigaBeta s q δ ε k * s / (1 - δ * Real.sqrt (s * ε k)) ^ 2 *
          ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ := by
  rw [trigaEnergyKin_def, trigaEnergyKin_def, Nat.add_sub_cancel]
  have hprev := htriga.prev_diff_eq hk1 hden
  have hnorm :
      ‖x k - x (k - 1)‖ ^ 2 =
        1 / (1 - δ * Real.sqrt (s * ε k)) ^ 2 *
          (‖x (k + 1) - x k‖ ^ 2 + s ^ 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 +
            2 * s * ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ) := by
    rw [hprev, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm (tikhonovGrad g (ε k) (y k)) (x (k + 1) - x k), inv_pow]
    ring
  rw [hnorm]
  field_simp [hden]
  ring

private lemma triga_neg_inner_grad_phi_le {L s δ : ℝ} {f : H → ℝ} {g : H → H}
    {ε : ℕ → ℝ} {x y : ℕ → H} {k : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hεk : 0 < ε k) (hs : 0 < s) (hsε : s * ε k < 1)
    (htriga : IsTrigaSeq g ε δ s x y) (hk1 : 1 ≤ k) :
    -⟪tikhonovGrad g (ε k) (y k), x (k + 1) - viscosityPoint f (ε k)⟫_ℝ ≤
      1 / (1 - s * ε k) *
        ((tikhonovObj f (ε k) (viscosityPoint f (ε k)) - tikhonovObj f (ε k) (x (k + 1))) +
          L * s ^ 2 / 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 -
          ε k / 2 * ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2) := by
  have hsc := strongConvexOn_tikhonovObj hf_conv hεk.le
  have hlip := hasLipschitzGrad_tikhonovObj hf_lip hεk.le
  have hdesc := extended_descent_lemma hsc hlip s (viscosityPoint f (ε k)) (y k)
  rw [← htriga.x_succ_eq hk1, norm_sub_rev (viscosityPoint f (ε k)) (y k)] at hdesc
  have hdiff : x (k + 1) - viscosityPoint f (ε k) =
      (y k - viscosityPoint f (ε k)) - s • tikhonovGrad g (ε k) (y k) := by
    rw [htriga.x_succ_eq hk1]
    abel
  have hnorm_sq :
      ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2 =
        ‖y k - viscosityPoint f (ε k)‖ ^ 2 -
          2 * s * ⟪tikhonovGrad g (ε k) (y k), y k - viscosityPoint f (ε k)⟫_ℝ +
          s ^ 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm (tikhonovGrad g (ε k) (y k)), norm_smul,
      Real.norm_of_nonneg hs.le, mul_pow]
    ring
  have hinner_split :
      -⟪tikhonovGrad g (ε k) (y k), x (k + 1) - viscosityPoint f (ε k)⟫_ℝ =
        -⟪tikhonovGrad g (ε k) (y k), y k - viscosityPoint f (ε k)⟫_ℝ +
          s * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 := by
    rw [hdiff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hden : 0 < 1 - s * ε k := sub_pos.mpr hsε
  have hy_ge :
      ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2 -
          2 * s * (tikhonovObj f (ε k) (viscosityPoint f (ε k)) - tikhonovObj f (ε k) (x (k + 1))) +
          s ^ 2 * (1 - (L + ε k) * s) * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 ≤
        ‖y k - viscosityPoint f (ε k)‖ ^ 2 * (1 - s * ε k) := by
    have h2s :
        2 * s * (-⟪tikhonovGrad g (ε k) (y k), y k - viscosityPoint f (ε k)⟫_ℝ) ≤
          2 * s * ((tikhonovObj f (ε k) (viscosityPoint f (ε k)) -
            tikhonovObj f (ε k) (x (k + 1))) +
            ((L + ε k) * s ^ 2 / 2 - s) * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 -
            ε k / 2 * ‖y k - viscosityPoint f (ε k)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hy_div := (div_le_iff₀ hden).mpr hy_ge
  have hmul_eps := neg_le_neg (mul_le_mul_of_nonneg_left hy_div (div_nonneg hεk.le two_pos.le))
  have hden_ne : 1 - s * ε k ≠ 0 := hden.ne'
  have hid :
      (tikhonovObj f (ε k) (viscosityPoint f (ε k)) - tikhonovObj f (ε k) (x (k + 1))) +
          ((L + ε k) * s ^ 2 / 2 - s) * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 +
          s * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 -
          ε k / 2 * ((‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2 -
            2 * s * (tikhonovObj f (ε k) (viscosityPoint f (ε k)) -
              tikhonovObj f (ε k) (x (k + 1))) +
            s ^ 2 * (1 - (L + ε k) * s) * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2) /
            (1 - s * ε k)) =
        1 / (1 - s * ε k) *
          ((tikhonovObj f (ε k) (viscosityPoint f (ε k)) - tikhonovObj f (ε k) (x (k + 1))) +
            L * s ^ 2 / 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 -
            ε k / 2 * ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2) := by
    rw [one_div_mul_eq_div, eq_div_iff hden_ne]
    simp only [sub_mul, add_mul, mul_assoc]
    rw [div_mul_cancel₀ _ hden_ne]
    ring
  linarith

section CompleteComponentEstimates

variable [CompleteSpace H]

/-- One-step weighted difference bound for the mixed energy component `trigaEnergyMix`. -/
theorem triga_mix_step_le {L s a b δ lam : ℝ} {f : H → ℝ} {g : H → H}
    {ε : ℕ → ℝ} {x y : ℕ → H} {k : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hε : IsTikhonovSchedule ε)
    (hk : 2 ≤ k) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hlam : 0 < lam) (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1)
    (htriga : IsTrigaSeq g ε δ s x y) :
    trigaEnergyMix f ε (trigaTau s lam ε) x (k + 1) -
        trigaEnergyMix f ε (trigaTau s lam ε) x k +
        trigaMu s δ lam ε (k + 1) * trigaEnergyMix f ε (trigaTau s lam ε) x (k + 1) ≤
      -(s * trigaTau s lam ε (k + 1) / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) *
          (tikhonovObj f (ε k) (x (k + 1)) - tikhonovObj f (ε k) (viscosityPoint f (ε k))) +
        (trigaTau s lam ε (k + 1) * (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) +
          trigaTau s lam ε k * trigaTau s lam ε (k + 1) ^ 2 / (2 * b) +
          trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) ^ 2 / 2 -
          s * ε k * trigaTau s lam ε (k + 1) /
            (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)))) *
          ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2 +
        (trigaTau s lam ε k - δ * Real.sqrt (s * ε k) / (1 - δ * Real.sqrt (s * ε k)) +
          trigaTau s lam ε k / (2 * a) + trigaMu s δ lam ε (k + 1) / 2) *
          ‖x (k + 1) - x k‖ ^ 2 +
        (a + b) * trigaTau s lam ε k / 2 * ((ε k - ε (k - 1)) ^ 2 / (ε (k - 1)) ^ 2) *
          ‖minNormMinimizer f‖ ^ 2 +
        L * s ^ 3 * trigaTau s lam ε (k + 1) /
          (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) *
          ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 -
        s / (1 - δ * Real.sqrt (s * ε k)) *
          ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ := by
  have hk1 : 1 ≤ k := by omega
  have hk_prev : 1 ≤ k - 1 := by omega
  have hε_prev : 0 < ε (k - 1) := hε.pos hk_prev
  have hεk : 0 < ε k := hε.pos hk1
  have hεk1 : 0 < ε (k + 1) := hε.pos (by omega)
  have hden : 0 < 1 - δ * Real.sqrt (s * ε k) := sub_pos.mpr hδsε
  have h1sε : 0 < 1 - s * ε k := sub_pos.mpr hsε
  have hσ : 0 < (1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k) := mul_pos hden h1sε
  have hτk : 0 < trigaTau s lam ε k := trigaTau_pos hlam hs hεk
  have hτk1 : 0 < trigaTau s lam ε (k + 1) := trigaTau_pos hlam hs hεk1
  have hmix_diff :
      trigaEnergyMix f ε (trigaTau s lam ε) x (k + 1) -
          trigaEnergyMix f ε (trigaTau s lam ε) x k ≤
        ⟪(trigaTau s lam ε (k + 1) • (x (k + 1) - viscosityPoint f (ε k)) + (x (k + 1) - x k)) -
            (trigaTau s lam ε k • (x k - viscosityPoint f (ε (k - 1))) + (x k - x (k - 1))),
          trigaTau s lam ε (k + 1) • (x (k + 1) - viscosityPoint f (ε k)) +
            (x (k + 1) - x k)⟫_ℝ := by
    rw [trigaEnergyMix_def, trigaEnergyMix_def, Nat.add_sub_cancel]
    exact triga_half_norm_sq_sub_le _ _
  have hinner_eq := triga_mix_diff_inner htriga hk1 hden.ne' (viscosityPoint f (ε (k - 1)))
    (viscosityPoint f (ε k)) (lam := lam)
  have hgp_le := triga_neg_inner_grad_phi_le hf_conv hf_lip hεk hs hsε htriga hk1
  have hgp_coef : 0 ≤ s * trigaTau s lam ε (k + 1) / (1 - δ * Real.sqrt (s * ε k)) :=
    div_nonneg (mul_nonneg hs.le hτk1.le) hden.le
  have hgp_scaled :
      -(s * trigaTau s lam ε (k + 1) / (1 - δ * Real.sqrt (s * ε k)) *
          ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - viscosityPoint f (ε k)⟫_ℝ) ≤
        s * trigaTau s lam ε (k + 1) / (1 - δ * Real.sqrt (s * ε k)) *
          (1 / (1 - s * ε k) *
            ((tikhonovObj f (ε k) (viscosityPoint f (ε k)) - tikhonovObj f (ε k) (x (k + 1))) +
              L * s ^ 2 / 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 -
              ε k / 2 * ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2)) := by
    have hm := mul_le_mul_of_nonneg_left hgp_le hgp_coef
    linarith
  have hy1 := triga_neg_inner_le_young ha (x (k + 1) - x k)
    (viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1)))
  have hy1_scaled :
      -(trigaTau s lam ε k *
          ⟪x (k + 1) - x k, viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))⟫_ℝ) ≤
        trigaTau s lam ε k *
          (a / 2 * ‖viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))‖ ^ 2 +
            1 / (2 * a) * ‖x (k + 1) - x k‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hy1 hτk.le
    linarith
  have hy2 := triga_neg_inner_le_young hb
    (trigaTau s lam ε (k + 1) • (x (k + 1) - viscosityPoint f (ε k)))
    (viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1)))
  have hy2_norm :
      ‖trigaTau s lam ε (k + 1) • (x (k + 1) - viscosityPoint f (ε k))‖ ^ 2 =
        trigaTau s lam ε (k + 1) ^ 2 * ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hτk1.le, mul_pow]
  have hy2_inner :
      ⟪trigaTau s lam ε (k + 1) • (x (k + 1) - viscosityPoint f (ε k)),
          viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))⟫_ℝ =
        trigaTau s lam ε (k + 1) *
          ⟪x (k + 1) - viscosityPoint f (ε k),
            viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))⟫_ℝ :=
    real_inner_smul_left _ _ _
  have hy2_scaled :
      -(trigaTau s lam ε (k + 1) * trigaTau s lam ε k *
          ⟪x (k + 1) - viscosityPoint f (ε k),
            viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))⟫_ℝ) ≤
        trigaTau s lam ε k *
          (b / 2 * ‖viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))‖ ^ 2 +
            trigaTau s lam ε (k + 1) ^ 2 / (2 * b) *
              ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2) := by
    rw [hy2_inner, hy2_norm] at hy2
    have hm := mul_le_mul_of_nonneg_left hy2 hτk.le
    have hmul_eq :
        trigaTau s lam ε k *
            (1 / (2 * b) *
              (trigaTau s lam ε (k + 1) ^ 2 * ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2)) =
          trigaTau s lam ε k *
            (trigaTau s lam ε (k + 1) ^ 2 / (2 * b) *
              ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2) := by
      ring
    linarith
  have hdxε_sq :
      ‖viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))‖ ^ 2 ≤
        ((ε k - ε (k - 1)) ^ 2 / (ε (k - 1)) ^ 2) * ‖minNormMinimizer f‖ ^ 2 := by
    have hsub := norm_viscosityPoint_sub_le hf_conv hf_lip hε_prev hεk
      (hε.le_of_le hk_prev (by omega))
    have hbd := norm_viscosityPoint_le_norm_minNormMinimizer hf_conv hf_lip.continuous hne hεk
    have hcoef_nn : 0 ≤ (ε (k - 1) - ε k) / ε (k - 1) :=
      div_nonneg (sub_nonneg.mpr (hε.le_of_le hk_prev (by omega))) hε_prev.le
    have hle :
        ‖viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))‖ ≤
          ((ε (k - 1) - ε k) / ε (k - 1)) * ‖minNormMinimizer f‖ :=
      hsub.trans (mul_le_mul_of_nonneg_left hbd hcoef_nn)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow, div_pow, show (ε (k - 1) - ε k) ^ 2 = (ε k - ε (k - 1)) ^ 2 by ring] at hsq
    exact hsq
  have hdxε_scaled :
      trigaTau s lam ε k * (a / 2 * ‖viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))‖ ^ 2) +
          trigaTau s lam ε k *
            (b / 2 * ‖viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))‖ ^ 2) ≤
        (a + b) * trigaTau s lam ε k / 2 *
          ((ε k - ε (k - 1)) ^ 2 / (ε (k - 1)) ^ 2) * ‖minNormMinimizer f‖ ^ 2 := by
    have hc : 0 ≤ (a + b) * trigaTau s lam ε k / 2 := by positivity
    calc
      trigaTau s lam ε k * (a / 2 * ‖viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))‖ ^ 2) +
          trigaTau s lam ε k *
            (b / 2 * ‖viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))‖ ^ 2) =
          (a + b) * trigaTau s lam ε k / 2 *
            ‖viscosityPoint f (ε k) - viscosityPoint f (ε (k - 1))‖ ^ 2 := by ring
      _ ≤ (a + b) * trigaTau s lam ε k / 2 *
            (((ε k - ε (k - 1)) ^ 2 / (ε (k - 1)) ^ 2) * ‖minNormMinimizer f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdxε_sq hc
      _ = _ := by ring
  have hμ_exp :
      trigaMu s δ lam ε (k + 1) * trigaEnergyMix f ε (trigaTau s lam ε) x (k + 1) =
        trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) ^ 2 / 2 *
            ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2 +
          trigaMu s δ lam ε (k + 1) / 2 * ‖x (k + 1) - x k‖ ^ 2 +
          trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) *
            ⟪x (k + 1) - viscosityPoint f (ε k), x (k + 1) - x k⟫_ℝ := by
    rw [trigaEnergyMix_def, Nat.add_sub_cancel, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg hτk1.le, mul_pow, real_inner_smul_left]
    ring
  have hvanish := trigaTau_mul_add_mu_eq s δ lam hs.le hεk1 hden.ne'
  have hsplit_inner :
      ((trigaTau s lam ε (k + 1) - trigaTau s lam ε k) +
          trigaTau s lam ε (k + 1) * trigaTau s lam ε k -
          trigaTau s lam ε (k + 1) * (δ * Real.sqrt (s * ε k)) /
            (1 - δ * Real.sqrt (s * ε k))) *
          ⟪x (k + 1) - viscosityPoint f (ε k), x (k + 1) - x k⟫_ℝ +
        trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) *
          ⟪x (k + 1) - viscosityPoint f (ε k), x (k + 1) - x k⟫_ℝ = 0 := by
    calc
      _ = (trigaTau s lam ε (k + 1) * trigaTau s lam ε k +
            (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) -
            trigaTau s lam ε (k + 1) * (δ * Real.sqrt (s * ε k)) /
              (1 - δ * Real.sqrt (s * ε k)) +
            trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1)) *
          ⟪x (k + 1) - viscosityPoint f (ε k), x (k + 1) - x k⟫_ℝ := by ring
      _ = 0 * _ := by rw [hvanish]
      _ = 0 := zero_mul _
  have hgp_rewrite1 :
      s * trigaTau s lam ε (k + 1) / (1 - δ * Real.sqrt (s * ε k)) *
          (1 / (1 - s * ε k) *
            ((tikhonovObj f (ε k) (viscosityPoint f (ε k)) - tikhonovObj f (ε k) (x (k + 1))) +
              L * s ^ 2 / 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 -
              ε k / 2 * ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2)) =
        -(s * trigaTau s lam ε (k + 1) / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) *
            (tikhonovObj f (ε k) (x (k + 1)) - tikhonovObj f (ε k) (viscosityPoint f (ε k))) -
          s * ε k * trigaTau s lam ε (k + 1) /
            (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) *
            ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2 +
          L * s ^ 3 * trigaTau s lam ε (k + 1) /
            (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) *
            ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 := by
    field_simp [hden.ne', h1sε.ne']
    ring
  have hr1 :
      trigaTau s lam ε k * (1 / (2 * a) * ‖x (k + 1) - x k‖ ^ 2) =
        trigaTau s lam ε k / (2 * a) * ‖x (k + 1) - x k‖ ^ 2 := by ring
  have hr2 :
      trigaTau s lam ε k * (trigaTau s lam ε (k + 1) ^ 2 / (2 * b) *
          ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2) =
        trigaTau s lam ε k * trigaTau s lam ε (k + 1) ^ 2 / (2 * b) *
          ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2 := by ring
  linarith

/-- One-step weighted difference bound for the potential energy component `trigaEnergyPot`. -/
theorem triga_pot_step_le {L s q δ lam : ℝ} {f : H → ℝ} {g : H → H}
    {ε : ℕ → ℝ} {x y : ℕ → H} {k : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hε : IsTikhonovSchedule ε)
    (hk1 : 1 ≤ k) (hs : 0 < s) (hq : 0 < q) (hδ : 0 < δ) (hlam : lam < δ)
    (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1)
    (htriga : IsTrigaSeq g ε δ s x y) :
    trigaEnergyPot f ε (trigaAlpha s q δ ε) x (k + 1) -
        trigaEnergyPot f ε (trigaAlpha s q δ ε) x k +
        trigaMu s δ lam ε (k + 1) * trigaEnergyPot f ε (trigaAlpha s q δ ε) x (k + 1) ≤
      trigaMu s δ lam ε (k + 1) * trigaAlpha s q δ ε (k + 1) *
          (tikhonovObj f (ε k) (x (k + 1)) - tikhonovObj f (ε k) (viscosityPoint f (ε k))) -
        trigaAlpha s q δ ε k * ε k / 2 * ‖x (k + 1) - x k‖ ^ 2 +
        L * s ^ 2 * trigaAlpha s q δ ε k / 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 +
        trigaAlpha s q δ ε k * (1 - s * ε k) *
          ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ -
        trigaAlpha s q δ ε k * (1 + trigaMu s δ lam ε (k + 1)) * (ε (k + 1) - ε k) / 2 *
          ‖minNormMinimizer f‖ ^ 2 := by
  have hεk : 0 < ε k := hε.pos hk1
  have hεk1 : 0 < ε (k + 1) := hε.pos (by omega)
  have hε_le : ε (k + 1) ≤ ε k := hε.le_of_le hk1 (Nat.le_succ k)
  have hsε1 : s * ε (k + 1) < 1 := (mul_le_mul_of_nonneg_left hε_le hs.le).trans_lt hsε
  have hδsε1 : δ * Real.sqrt (s * ε (k + 1)) < 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hε_le hs.le))
      hδ.le).trans_lt hδsε
  have hαk : 0 < trigaAlpha s q δ ε k := trigaAlpha_pos hs hq hsε hδsε
  have hαk1 : 0 < trigaAlpha s q δ ε (k + 1) := trigaAlpha_pos hs hq hsε1 hδsε1
  have hα_le : trigaAlpha s q δ ε (k + 1) ≤ trigaAlpha s q δ ε k :=
    trigaAlpha_antitoneOn hs.le (by linarith) hδ.le
      (hε.antitoneOn.mono fun _ (hj : k ≤ _) ↦ hk1.trans hj)
      (fun j (hj : k ≤ j) ↦ (mul_le_mul_of_nonneg_left (hε.le_of_le hk1 hj) hs.le).trans_lt hsε)
      (fun j (hj : k ≤ j) ↦ (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hε.le_of_le hk1 hj) hs.le))
        hδ.le).trans_lt hδsε)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Nat.le_succ k)) (Nat.le_succ k)
  have hμ_pos : 0 < trigaMu s δ lam ε (k + 1) := trigaMu_succ_pos hε hk1 hs hδ hlam hδsε
  have hmin_k1 :
      0 ≤ tikhonovObj f (ε (k + 1)) (x (k + 1)) -
        tikhonovObj f (ε (k + 1)) (viscosityPoint f (ε (k + 1))) :=
    sub_nonneg.mpr (isMinOn_iff.mp (viscosityPoint_isMinOn hf_conv hf_lip.continuous hεk1)
      (x (k + 1)) (Set.mem_univ _))
  have hphi_x : tikhonovObj f (ε (k + 1)) (x (k + 1)) ≤ tikhonovObj f (ε k) (x (k + 1)) := by
    simp only [tikhonovObj_apply]
    have hdiff : (ε (k + 1) - ε k) / 2 * ‖x (k + 1)‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε_le)
        two_pos.le) (sq_nonneg _)
    linarith
  have hphi_visc :
      tikhonovObj f (ε k) (viscosityPoint f (ε k)) -
          tikhonovObj f (ε (k + 1)) (viscosityPoint f (ε (k + 1))) ≤
        -((ε (k + 1) - ε k) / 2) * ‖minNormMinimizer f‖ ^ 2 := by
    have h1 := tikhonovObj_viscosityPoint_sub_le hf_conv hf_lip.continuous hεk (ε (k + 1))
    have h2 := norm_viscosityPoint_le_norm_minNormMinimizer hf_conv hf_lip.continuous hne hεk1
    have hsq : ‖viscosityPoint f (ε (k + 1))‖ ^ 2 ≤ ‖minNormMinimizer f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h3 : (ε k - ε (k + 1)) / 2 * ‖viscosityPoint f (ε (k + 1))‖ ^ 2 ≤
        (ε k - ε (k + 1)) / 2 * ‖minNormMinimizer f‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg (sub_nonneg.mpr hε_le) two_pos.le)
    linarith
  have hdesc_k :
      tikhonovObj f (ε k) (x (k + 1)) - tikhonovObj f (ε k) (x k) ≤
        (1 - s * ε k) * ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ -
          ε k / 2 * ‖x (k + 1) - x k‖ ^ 2 + L * s ^ 2 / 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 := by
    have hsc := strongConvexOn_tikhonovObj hf_conv hεk.le
    have hlip := hasLipschitzGrad_tikhonovObj hf_lip hεk.le
    have hdesc := extended_descent_lemma hsc hlip s (x k) (y k)
    rw [← htriga.x_succ_eq hk1, norm_sub_rev (x k) (y k), htriga.y_sub_x_eq_succ hk1,
      norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hs.le, mul_pow,
      real_inner_comm (tikhonovGrad g (ε k) (y k)) (x (k + 1) - x k)] at hdesc
    linarith
  have hepot_diff :
      trigaEnergyPot f ε (trigaAlpha s q δ ε) x (k + 1) -
          trigaEnergyPot f ε (trigaAlpha s q δ ε) x k ≤
        trigaAlpha s q δ ε k *
            ((1 - s * ε k) * ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ -
              ε k / 2 * ‖x (k + 1) - x k‖ ^ 2 +
              L * s ^ 2 / 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2) -
          trigaAlpha s q δ ε k * (ε (k + 1) - ε k) / 2 * ‖minNormMinimizer f‖ ^ 2 := by
    rw [trigaEnergyPot_def, trigaEnergyPot_def]
    have hα_mul := mul_le_mul_of_nonneg_right hα_le hmin_k1
    have hcomb1 :
        (tikhonovObj f (ε (k + 1)) (x (k + 1)) -
            tikhonovObj f (ε (k + 1)) (viscosityPoint f (ε (k + 1)))) -
          (tikhonovObj f (ε k) (x k) - tikhonovObj f (ε k) (viscosityPoint f (ε k))) ≤
          ((1 - s * ε k) * ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ -
            ε k / 2 * ‖x (k + 1) - x k‖ ^ 2 + L * s ^ 2 / 2 * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2) -
            (ε (k + 1) - ε k) / 2 * ‖minNormMinimizer f‖ ^ 2 := by
      linarith
    have hcomb2 := mul_le_mul_of_nonneg_left hcomb1 hαk.le
    linarith
  have hμ_pot :
      trigaMu s δ lam ε (k + 1) * trigaEnergyPot f ε (trigaAlpha s q δ ε) x (k + 1) ≤
        trigaMu s δ lam ε (k + 1) * trigaAlpha s q δ ε (k + 1) *
            (tikhonovObj f (ε k) (x (k + 1)) - tikhonovObj f (ε k) (viscosityPoint f (ε k))) -
          trigaAlpha s q δ ε k * trigaMu s δ lam ε (k + 1) * (ε (k + 1) - ε k) / 2 *
            ‖minNormMinimizer f‖ ^ 2 := by
    rw [trigaEnergyPot_def]
    have hinner :
        tikhonovObj f (ε (k + 1)) (x (k + 1)) -
            tikhonovObj f (ε (k + 1)) (viscosityPoint f (ε (k + 1))) ≤
          (tikhonovObj f (ε k) (x (k + 1)) - tikhonovObj f (ε k) (viscosityPoint f (ε k))) -
            (ε (k + 1) - ε k) / 2 * ‖minNormMinimizer f‖ ^ 2 := by
      linarith
    have hsc1 := mul_le_mul_of_nonneg_left hinner (mul_pos hμ_pos hαk1).le
    have hnn_term : 0 ≤ -(trigaMu s δ lam ε (k + 1) * ((ε (k + 1) - ε k) / 2) *
        ‖minNormMinimizer f‖ ^ 2) := by
      have hpos_prod : 0 ≤ trigaMu s δ lam ε (k + 1) * ((ε k - ε (k + 1)) / 2) *
          ‖minNormMinimizer f‖ ^ 2 :=
        mul_nonneg (mul_nonneg hμ_pos.le (div_nonneg (sub_nonneg.mpr hε_le) two_pos.le))
          (sq_nonneg _)
      linarith
    have hα_shift := mul_le_mul_of_nonneg_right hα_le hnn_term
    linarith
  linarith

end CompleteComponentEstimates

end ComponentEstimates

end

end Papers.arxiv_2601_23035
