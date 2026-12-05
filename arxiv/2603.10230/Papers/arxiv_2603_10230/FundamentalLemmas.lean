module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10230.Regularity

import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Fundamental Step-Acceptance and Merit-Reduction Lemmas

Pathwise step-acceptance, merit-model Taylor remainder, sufficient trust-region success, and
successful-step merit-reduction bounds for the TR-IP-SSQP method of Fang, Kim, Na, Demmel, and
Lavaei (`arXiv:2603.10230v1`, Section 4.1):

1. **Line 4 stationarity gate sufficiency (`acc1At_of_norm_Q_ge`)**: when first-order gradient
   estimates satisfy `𝒜_k` and `‖Q_k‖ ≥ (κ_g + η (κ_B + θ_0)) Δ_k`, Line 4 of the algorithm is
   not triggered.
2. **Logarithmic and merit Taylor remainder bounds (`upsilon1`, `abs_log_add_sub_div_le`,
   `abs_merit_diff_sub_predVal_le`, `abs_rescaledMerit_diff_sub_predVal_le`)**: quadratic bound
   `|L_{μ̄_{K̄}, θ_k}^{s_k} - L_{μ̄_{K̄}, θ_k}^k - Pred_k| ≤ Υ_1 Δ_k²` on `𝒜_k` for `k ≥ K̄`,
   together with its `rescaledMerit` counterpart.
3. **Sufficient condition for successful iterations (`isSuccessfulIter_of_delta_le`)**: when
   `𝒜_k ∩ ℬ_k` holds for `k ≥ K̄` and `Δ_k` is bounded by the stationarity-scaled threshold,
   iteration `k` is accepted as successful.
4. **True and rescaled merit reduction on successful steps (`predVal_le_of_acc1At`,
   `two_mul_kappaF_le`, `merit_diff_le_err_add_eta_mul_predVal_of_successful`,
   `merit_diff_le_of_successful`, `rescaledMerit_theta_succ_le`,
   `rescaledMerit_diff_le_of_successful`, `rescaledMerit_theta_succ_diff_le_of_successful`)**:
   $\mathcal{O}(\Delta_k^2)$ decrease of both the standard and rescaled $\ell_2$ log-barrier merit
   functions across successful iterations.

## Main declarations

- `Papers.arxiv_2603_10230.upsilon1`, `upsilon1_def`, `upsilon1_pos`
- `Papers.arxiv_2603_10230.acc1At_of_norm_Q_ge`
- `Papers.arxiv_2603_10230.abs_log_add_sub_div_le`, `abs_merit_diff_sub_predVal_le`,
  `abs_rescaledMerit_diff_sub_predVal_le`
- `Papers.arxiv_2603_10230.predVal_le_of_acc1At`, `two_mul_kappaF_le`,
  `isSuccessfulIter_of_delta_le`
- `Papers.arxiv_2603_10230.merit_diff_le_err_add_eta_mul_predVal_of_successful`,
  `merit_diff_le_of_successful`, `rescaledMerit_theta_succ_le`,
  `rescaledMerit_diff_le_of_successful`, `rescaledMerit_theta_succ_diff_le_of_successful`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec4_fundamental_lemmas.tex`):

- `sec4_fundamental_lemmas.tex:5-15`:
  `acc1At_of_norm_Q_ge`.
- `sec4_fundamental_lemmas.tex:20-69`: `upsilon1`, `abs_log_add_sub_div_le`,
  `abs_merit_diff_sub_predVal_le`.
- `sec4_fundamental_lemmas.tex:75-109`:
  `isSuccessfulIter_of_delta_le`.
- `sec4_fundamental_lemmas.tex:115-155`: `predVal_le_of_acc1At`,
  `two_mul_kappaF_le`, `merit_diff_le_err_add_eta_mul_predVal_of_successful`,
  `merit_diff_le_of_successful`, `abs_rescaledMerit_diff_sub_predVal_le`,
  `rescaledMerit_theta_succ_le`, `rescaledMerit_diff_le_of_successful`,
  `rescaledMerit_theta_succ_diff_le_of_successful`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Merit-Model Remainder Constant and Stationarity Gate Lemma -/

/-- Quadratic Taylor-remainder constant
`Υ_1 = κ_g + max((1 / 2) (L_{∇f} + κ_B + μ̂ (L_G + L_J)), θ_0 (1 / (1 - ε_s) + 1 / 2))` bounding
the discrepancy between actual merit-function change and predicted reduction. -/
noncomputable def upsilon1 {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (muHat : ℝ) : ℝ :=
  run.inp.kappaG +
    max ((1 / 2 : ℝ) * (reg.LGradF + reg.kappaB + muHat * (reg.LG + reg.LJ)))
      (run.inp.theta 0 * (1 / (1 - run.inp.epsS) + 1 / 2))

/-- Definitional expansion of `upsilon1`. -/
theorem upsilon1_def {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (muHat : ℝ) :
    upsilon1 reg muHat =
      run.inp.kappaG +
        max ((1 / 2 : ℝ) * (reg.LGradF + reg.kappaB + muHat * (reg.LG + reg.LJ)))
          (run.inp.theta 0 * (1 / (1 - run.inp.epsS) + 1 / 2)) := by rfl

/-- Strict positivity `0 < Υ_1` of the merit-model remainder constant. -/
theorem upsilon1_pos {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (muHat : ℝ) :
    0 < upsilon1 reg muHat := by
  rw [upsilon1_def]
  have h1mε : 0 < 1 - run.inp.epsS := sub_pos.mpr run.inp.hepsS.2
  have hθ0 : 0 < run.inp.theta 0 := run.inp.htheta_pos 0
  have hbranch : 0 < run.inp.theta 0 * (1 / (1 - run.inp.epsS) + 1 / 2) := by positivity
  exact add_pos run.inp.hkappaG (hbranch.trans_le (le_max_right _ _))

private lemma abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma norm_grad_sub_barG_le_of_mem_eventA {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} {k : ℕ} {ω : Ω} (hA : ω ∈ run.eventA k) :
    ‖gradient run.f (run.x k ω) - run.barG k ω‖ ≤ run.inp.kappaG * run.delta k ω := by
  rw [norm_sub_rev]
  simpa [TRIPSQPRun.eventA_def] using hA

private lemma norm_Q_sub_barQ_le_of_mem_eventA {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} {k : ℕ} {ω : Ω} (hA : ω ∈ run.eventA k) :
    ‖run.Q k ω - run.barQ k ω‖ ≤ run.inp.kappaG * run.delta k ω ∧
      ‖run.Q k ω‖ - ‖run.barQ k ω‖ ≤ run.inp.kappaG * run.delta k ω := by
  have hdiff : ‖run.Q k ω - run.barQ k ω‖ ≤ run.inp.kappaG * run.delta k ω := by
    rw [run.Q_def, run.barQ_def]
    exact (norm_trueStationarity_sub_estStationarity_le run.f run.c run.h (run.barG k ω)
      (run.inp.theta k) (run.x k ω) (run.s k ω)).trans (norm_grad_sub_barG_le_of_mem_eventA hA)
  exact ⟨hdiff, (norm_sub_norm_le (run.Q k ω) (run.barQ k ω)).trans hdiff⟩

private lemma errF_and_errFs_le_of_mem_eventB {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} {k : ℕ} {ω : Ω} (hB : ω ∈ run.eventB k) :
    run.errF k ω ≤ run.inp.kappaF * (run.delta k ω) ^ 2 ∧
      run.errFs k ω ≤ run.inp.kappaF * (run.delta k ω) ^ 2 := by
  have hmax : max (run.errF k ω) (run.errFs k ω) ≤ run.inp.kappaF * (run.delta k ω) ^ 2 := by
    simpa [TRIPSQPRun.eventB_def] using hB
  exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩

private lemma isStrictlyPositiveSlack_sTrial {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (k : ℕ) (ω : Ω) :
    IsStrictlyPositiveSlack (run.sTrial k ω) := by
  obtain ⟨hs, hftb, _⟩ := run.slack_pos_and_fraction_to_boundary k ω
  have h1mε : 0 < 1 - run.inp.epsS := sub_pos.mpr run.inp.hepsS.2
  rw [isStrictlyPositiveSlack_iff]
  exact fun i ↦ (mul_pos h1mε (hs.pos i)).trans_le (hftb i)

private lemma meritStabilizes_at {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} {KBar : Ω → ℕ} {muHat : ℝ}
    (hStab : MeritStabilizes run KBar muHat) {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k) :
    run.barMu k ω = run.barMu (KBar ω) ω ∧
      run.barMu (KBar ω) ω ≤ muHat ∧
      (run.acc1At k ω → run.predVal k ω ≤ run.predThreshAt k ω) := by
  rw [meritStabilizes_def] at hStab
  exact hStab.2 ω k hk

/-- Under `BarrierRegularity` and the first-order accuracy event `𝒜_k`, if
`‖Q_k‖ ≥ (κ_g + η (κ_B + θ_0)) Δ_k`, then the stationarity gate `acc1At` holds (Line 4 is not
triggered). -/
theorem acc1At_of_norm_Q_ge {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {k : ℕ} {ω : Ω}
    (hA : ω ∈ run.eventA k)
    (hQ : (run.inp.kappaG + run.inp.eta * (reg.kappaB + run.inp.theta 0)) * run.delta k ω ≤
      ‖run.Q k ω‖) :
    run.acc1At k ω := by
  rw [run.acc1At_def, acc1Holds_iff]
  have hQdiff := (norm_Q_sub_barQ_le_of_mem_eventA hA).2
  have hbarQ : run.inp.eta * (reg.kappaB + run.inp.theta 0) * run.delta k ω ≤ ‖run.barQ k ω‖ := by
    linarith
  have hW_max : max 1 ‖run.barW k ω‖ ≤ reg.kappaB + run.inp.theta 0 := (reg.opNorm_barW_le k ω).2
  have hW_pos : 0 < max 1 ‖run.barW k ω‖ := zero_lt_one.trans_le (le_max_left 1 _)
  rw [le_div_iff₀ hW_pos]
  have hmul :
      run.inp.eta * run.delta k ω * max 1 ‖run.barW k ω‖ ≤
        run.inp.eta * (reg.kappaB + run.inp.theta 0) * run.delta k ω := by
    have hηΔ : 0 ≤ run.inp.eta * run.delta k ω :=
      mul_nonneg run.inp.heta.1.le (run.delta_bounds k ω).1.le
    calc run.inp.eta * run.delta k ω * max 1 ‖run.barW k ω‖
        ≤ run.inp.eta * run.delta k ω * (reg.kappaB + run.inp.theta 0) :=
          mul_le_mul_of_nonneg_left hW_max hηΔ
      _ = run.inp.eta * (reg.kappaB + run.inp.theta 0) * run.delta k ω := by ring
  exact hmul.trans hbarQ

/-! ### 2. Logarithmic Remainder and Actual-vs-Predicted Merit Difference -/

/-- Scalar logarithmic first-order remainder bound: for `σ > 0`, `ε_s < 1`, and `σ' ≥ -ε_s σ`,
`σ + σ' > 0` and
`|ln(σ + σ') - ln(σ) - σ' / σ| ≤ (σ / (σ + σ')) (σ' / σ)² ≤ (1 / (1 - ε_s)) (σ' / σ)²`. -/
theorem abs_log_add_sub_div_le {σ σ' εs : ℝ}
    (hσ : 0 < σ) (hε1 : εs < 1) (hσ' : -εs * σ ≤ σ') :
    0 < σ + σ' ∧
      |Real.log (σ + σ') - Real.log σ - σ' / σ| ≤ (σ / (σ + σ')) * (σ' / σ) ^ 2 ∧
      |Real.log (σ + σ') - Real.log σ - σ' / σ| ≤ (1 / (1 - εs)) * (σ' / σ) ^ 2 := by
  have h1mε : 0 < 1 - εs := sub_pos.mpr hε1
  have hsum_ge : (1 - εs) * σ ≤ σ + σ' := by linarith
  have hsum_pos : 0 < σ + σ' := (mul_pos h1mε hσ).trans_le hsum_ge
  let u : ℝ := σ' / σ
  have h1u_eq : 1 + u = (σ + σ') / σ := by
    dsimp [u]
    field_simp [hσ.ne']
  have h1u_pos : 0 < 1 + u := h1u_eq ▸ div_pos hsum_pos hσ
  have hlog_diff : Real.log (σ + σ') - Real.log σ = Real.log (1 + u) := by
    rw [← Real.log_div hsum_pos.ne' hσ.ne', h1u_eq]
  have hlog_upper : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hlog_lower : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [Real.log_inv] at hinv
    linarith
  have habs_eq : |Real.log (σ + σ') - Real.log σ - u| = u - Real.log (1 + u) := by
    rw [hlog_diff, abs_of_nonpos (sub_nonpos.mpr hlog_upper)]
    ring
  have hmain : |Real.log (σ + σ') - Real.log σ - u| ≤ (σ / (σ + σ')) * u ^ 2 := by
    rw [habs_eq]
    have h1 : u - Real.log (1 + u) ≤ u - (1 - (1 + u)⁻¹) := by linarith
    have h2 : u - (1 - (1 + u)⁻¹) = (σ / (σ + σ')) * u ^ 2 := by
      have hinv_eq : (1 + u)⁻¹ = σ / (σ + σ') := by
        rw [h1u_eq, inv_div]
      calc u - (1 - (1 + u)⁻¹)
          = ((1 + u) * u - (1 + u) + 1) * (1 + u)⁻¹ := by
            field_simp [h1u_pos.ne']
            ring
        _ = u ^ 2 * (1 + u)⁻¹ := by ring
        _ = (σ / (σ + σ')) * u ^ 2 := by rw [hinv_eq, mul_comm]
    exact h1.trans_eq h2
  have hfactor : σ / (σ + σ') ≤ 1 / (1 - εs) := by
    calc σ / (σ + σ')
        ≤ σ / ((1 - εs) * σ) :=
          div_le_div_of_nonneg_left hσ.le (mul_pos h1mε hσ) hsum_ge
      _ = 1 / (1 - εs) := by field_simp [hσ.ne', h1mε.ne']
  refine ⟨hsum_pos, hmain, hmain.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hfactor (sq_nonneg u)

private lemma predReduction_unscaled_formula {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ barMu : ℝ) (x : EuclideanSpace ℝ (Fin d)) {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s)
    (dx : EuclideanSpace ℝ (Fin d)) (ds : EuclideanSpace ℝ (Fin n)) :
    let dsTilde := (slackDiagInv s).toEuclideanLin ds
    predReduction c h barG barH θ barMu x s (vcat dx dsTilde) =
      ⟪barG, dx⟫_ℝ + (1 / 2 : ℝ) * ⟪dx, barH.toEuclideanLin dx⟫_ℝ -
        θ * ⟪onesVec n, dsTilde⟫_ℝ + (1 / 2 : ℝ) * θ * ‖dsTilde‖ ^ 2 +
        barMu *
          (‖vcat (c x + (jacobianMatrix c x).toEuclideanLin dx)
              (h x + s + (jacobianMatrix h x).toEuclideanLin dx + ds)‖ -
            ‖constraintResidual c h x s‖) := by
  intro dsTilde
  have hS : (slackDiag s).toEuclideanLin dsTilde = ds := by
    ext i
    rw [toEuclideanLin_slackDiag_apply, toEuclideanLin_slackDiagInv_apply,
      mul_inv_cancel_left₀ (hs.pos i).ne']
  have hres :
      constraintResidual c h x s +
          (augmentedJacobian c h x s).toEuclideanLin (vcat dx dsTilde) =
        vcat (c x + (jacobianMatrix c x).toEuclideanLin dx)
          (h x + s + (jacobianMatrix h x).toEuclideanLin dx + ds) := by
    rw [constraintResidual_def, toEuclideanLin_augmentedJacobian_vcat, hS, ← vcat_add]
    simp only [add_assoc]
  rw [predReduction_def, estPsi_def, toEuclideanLin_augmentedHessian_vcat, inner_vcat, inner_vcat,
    inner_neg_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hres]
  ring

private lemma objective_quad_remainder_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    |run.f (run.xTrial k ω) - run.f (run.x k ω) - ⟪run.barG k ω, run.deltaX k ω⟫_ℝ -
        (1 / 2 : ℝ) * ⟪run.deltaX k ω, (run.barH k ω).toEuclideanLin (run.deltaX k ω)⟫_ℝ| ≤
      ‖gradient run.f (run.x k ω) - run.barG k ω‖ * ‖run.deltaX k ω‖ +
        (1 / 2 : ℝ) * (reg.LGradF + reg.kappaB) * ‖run.deltaX k ω‖ ^ 2 := by
  let x := run.x k ω
  let dx := run.deltaX k ω
  have htf :
      |run.f (x + dx) - run.f x - ⟪gradient run.f x, dx⟫_ℝ| ≤
        (reg.LGradF / 2) * ‖dx‖ ^ 2 := by
    have h := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
      (f := run.f) (S := reg.domX) (x := x) (d := dx) (α := 1) (L := reg.LGradF)
      zero_le_one (fun t ht ↦ reg.segment_mem_domX k ω ht)
      (fun z _ ↦ reg.hf_c1.differentiable_one z) reg.hlip_gradF
    simpa [one_smul, one_mul, one_pow] using h
  have hgrad_err :
      |⟪gradient run.f x - run.barG k ω, dx⟫_ℝ| ≤
        ‖gradient run.f x - run.barG k ω‖ * ‖dx‖ :=
    abs_real_inner_le_norm _ _
  have hhess :
      |⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ| ≤ reg.kappaB * ‖dx‖ ^ 2 := by
    calc |⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ|
        ≤ ‖dx‖ * ‖(run.barH k ω).toEuclideanLin dx‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖dx‖ * (‖run.barH k ω‖ * ‖dx‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (norm_nonneg _)
      _ ≤ ‖dx‖ * (reg.kappaB * ‖dx‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (reg.hbarH_bdd k ω) (norm_nonneg _)) (norm_nonneg _)
      _ = reg.kappaB * ‖dx‖ ^ 2 := by ring
  have hsplit :
      run.f (run.xTrial k ω) - run.f x - ⟪run.barG k ω, dx⟫_ℝ -
          (1 / 2 : ℝ) * ⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ =
        (run.f (x + dx) - run.f x - ⟪gradient run.f x, dx⟫_ℝ) +
          ⟪gradient run.f x - run.barG k ω, dx⟫_ℝ -
          (1 / 2 : ℝ) * ⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ := by
    rw [run.xTrial_def, inner_sub_left]
    ring
  rw [hsplit]
  calc |(run.f (x + dx) - run.f x - ⟪gradient run.f x, dx⟫_ℝ) +
          ⟪gradient run.f x - run.barG k ω, dx⟫_ℝ -
          (1 / 2 : ℝ) * ⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ|
      ≤ |run.f (x + dx) - run.f x - ⟪gradient run.f x, dx⟫_ℝ +
          ⟪gradient run.f x - run.barG k ω, dx⟫_ℝ| +
          |(1 / 2 : ℝ) * ⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ| := abs_sub _ _
    _ ≤ |run.f (x + dx) - run.f x - ⟪gradient run.f x, dx⟫_ℝ| +
          |⟪gradient run.f x - run.barG k ω, dx⟫_ℝ| +
          (1 / 2 : ℝ) * |⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ| := by
        have hmul_abs :
            |(1 / 2 : ℝ) * ⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ| =
              (1 / 2 : ℝ) * |⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_add_le (run.f (x + dx) - run.f x - ⟪gradient run.f x, dx⟫_ℝ)
          ⟪gradient run.f x - run.barG k ω, dx⟫_ℝ]
    _ ≤ ‖gradient run.f x - run.barG k ω‖ * ‖dx‖ +
          (1 / 2 : ℝ) * (reg.LGradF + reg.kappaB) * ‖dx‖ ^ 2 := by
        linarith

private lemma constraint_taylor_remainder_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    |‖constraintResidual run.c run.h (run.xTrial k ω) (run.sTrial k ω)‖ -
        ‖vcat
          (run.c (run.x k ω) + (jacobianMatrix run.c (run.x k ω)).toEuclideanLin (run.deltaX k ω))
          (run.h (run.x k ω) + run.s k ω +
            (jacobianMatrix run.h (run.x k ω)).toEuclideanLin (run.deltaX k ω) +
            run.deltaS k ω)‖| ≤
      ((reg.LG + reg.LJ) / 2) * ‖run.deltaX k ω‖ ^ 2 := by
  let x := run.x k ω
  let dx := run.deltaX k ω
  let s := run.s k ω
  let ds := run.deltaS k ω
  have hc_rem :
      ‖run.c (x + dx) - run.c x - (jacobianMatrix run.c x).toEuclideanLin dx‖ ≤
        (reg.LG / 2) * ‖dx‖ ^ 2 := by
    have h := Optimization.norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment
      (c := run.c) (S := reg.domX) (x := x) (d := dx) (α := 1) (L := reg.LG)
      zero_le_one (fun t ht ↦ reg.segment_mem_domX k ω ht)
      (fun z _ ↦ reg.hc_c1.differentiable_one z)
      (fun y hy z hz ↦
        (l2_opNorm_jacobianMatrix_sub run.c y z).symm.trans_le (reg.hlip_G y hy z hz))
    simpa [one_smul, one_pow, toEuclideanLin_jacobianMatrix_apply] using h
  have hh_rem :
      ‖run.h (x + dx) - run.h x - (jacobianMatrix run.h x).toEuclideanLin dx‖ ≤
        (reg.LJ / 2) * ‖dx‖ ^ 2 := by
    have h := Optimization.norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment
      (c := run.h) (S := reg.domX) (x := x) (d := dx) (α := 1) (L := reg.LJ)
      zero_le_one (fun t ht ↦ reg.segment_mem_domX k ω ht)
      (fun z _ ↦ reg.hh_c1.differentiable_one z)
      (fun y hy z hz ↦
        (l2_opNorm_jacobianMatrix_sub run.h y z).symm.trans_le (reg.hlip_J y hy z hz))
    simpa [one_smul, one_pow, toEuclideanLin_jacobianMatrix_apply] using h
  have hsub_h :
      (run.h (x + dx) + (s + ds)) -
          (run.h x + s + (jacobianMatrix run.h x).toEuclideanLin dx + ds) =
        run.h (x + dx) - run.h x - (jacobianMatrix run.h x).toEuclideanLin dx := by
    abel
  have hsub_c :
      run.c (x + dx) - (run.c x + (jacobianMatrix run.c x).toEuclideanLin dx) =
        run.c (x + dx) - run.c x - (jacobianMatrix run.c x).toEuclideanLin dx := by
    abel
  calc |‖constraintResidual run.c run.h (run.xTrial k ω) (run.sTrial k ω)‖ -
          ‖vcat (run.c x + (jacobianMatrix run.c x).toEuclideanLin dx)
            (run.h x + s + (jacobianMatrix run.h x).toEuclideanLin dx + ds)‖|
      ≤ ‖constraintResidual run.c run.h (run.xTrial k ω) (run.sTrial k ω) -
          vcat (run.c x + (jacobianMatrix run.c x).toEuclideanLin dx)
            (run.h x + s + (jacobianMatrix run.h x).toEuclideanLin dx + ds)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖vcat (run.c (x + dx) - run.c x - (jacobianMatrix run.c x).toEuclideanLin dx)
          (run.h (x + dx) - run.h x - (jacobianMatrix run.h x).toEuclideanLin dx)‖ := by
        rw [constraintResidual_def, run.xTrial_def, run.sTrial_def, ← vcat_sub, hsub_c, hsub_h]
    _ ≤ ‖run.c (x + dx) - run.c x - (jacobianMatrix run.c x).toEuclideanLin dx‖ +
          ‖run.h (x + dx) - run.h x - (jacobianMatrix run.h x).toEuclideanLin dx‖ :=
        norm_vcat_le_add _ _
    _ ≤ ((reg.LG + reg.LJ) / 2) * ‖dx‖ ^ 2 := by linarith

private lemma barrier_log_remainder_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (k : ℕ) (ω : Ω) :
    let dsTilde := (slackDiagInv (run.s k ω)).toEuclideanLin (run.deltaS k ω)
    |-run.inp.theta k *
        ((∑ i : Fin n, Real.log (run.sTrial k ω i)) - (∑ i : Fin n, Real.log (run.s k ω i)) -
          ⟪onesVec n, dsTilde⟫_ℝ + (1 / 2 : ℝ) * ‖dsTilde‖ ^ 2)| ≤
      run.inp.theta 0 * (1 / (1 - run.inp.epsS) + 1 / 2) * ‖dsTilde‖ ^ 2 := by
  intro dsTilde
  obtain ⟨hs, hftb, _⟩ := run.slack_pos_and_fraction_to_boundary k ω
  have hθ_pos : 0 < run.inp.theta k := run.inp.htheta_pos k
  have hθ_le : run.inp.theta k ≤ run.inp.theta 0 := run.inp.theta_le_theta_zero k
  have hinner : ⟪onesVec n, dsTilde⟫_ℝ = ∑ i : Fin n, run.deltaS k ω i / run.s k ω i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [dsTilde, div_eq_inv_mul]
  have hnorm_sq : ‖dsTilde‖ ^ 2 = ∑ i : Fin n, (run.deltaS k ω i / run.s k ω i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_slackDiagInv_apply, div_eq_inv_mul]
  have hsum_rewrite :
      (∑ i : Fin n, Real.log (run.sTrial k ω i)) - (∑ i : Fin n, Real.log (run.s k ω i)) -
          ⟪onesVec n, dsTilde⟫_ℝ + (1 / 2 : ℝ) * ‖dsTilde‖ ^ 2 =
        ∑ i : Fin n,
          (Real.log (run.s k ω i + run.deltaS k ω i) - Real.log (run.s k ω i) -
            run.deltaS k ω i / run.s k ω i +
            (1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2) := by
    rw [hinner, hnorm_sq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [run.sTrial_def, PiLp.add_apply]
  have hterm :
      ∀ i : Fin n,
        |Real.log (run.s k ω i + run.deltaS k ω i) - Real.log (run.s k ω i) -
            run.deltaS k ω i / run.s k ω i +
            (1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2| ≤
          (1 / (1 - run.inp.epsS) + 1 / 2) * (run.deltaS k ω i / run.s k ω i) ^ 2 := by
    intro i
    have hds_ge : -run.inp.epsS * run.s k ω i ≤ run.deltaS k ω i := by
      have hi := hftb i
      rw [run.sTrial_def, PiLp.add_apply] at hi
      linarith
    have hlog := (abs_log_add_sub_div_le (hs.pos i) run.inp.hepsS.2 hds_ge).2.2
    have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2 := by positivity
    calc |Real.log (run.s k ω i + run.deltaS k ω i) - Real.log (run.s k ω i) -
            run.deltaS k ω i / run.s k ω i +
            (1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2|
        ≤ |Real.log (run.s k ω i + run.deltaS k ω i) - Real.log (run.s k ω i) -
            run.deltaS k ω i / run.s k ω i| +
            |(1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2| := abs_add_le _ _
      _ = |Real.log (run.s k ω i + run.deltaS k ω i) - Real.log (run.s k ω i) -
            run.deltaS k ω i / run.s k ω i| +
            (1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2 := by
          rw [abs_of_nonneg hquad_nonneg]
      _ ≤ (1 / (1 - run.inp.epsS) + 1 / 2) * (run.deltaS k ω i / run.s k ω i) ^ 2 := by linarith
  have hsum_le :
      |∑ i : Fin n,
          (Real.log (run.s k ω i + run.deltaS k ω i) - Real.log (run.s k ω i) -
            run.deltaS k ω i / run.s k ω i +
            (1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2)| ≤
        (1 / (1 - run.inp.epsS) + 1 / 2) * ‖dsTilde‖ ^ 2 := by
    calc |∑ i : Fin n,
            (Real.log (run.s k ω i + run.deltaS k ω i) - Real.log (run.s k ω i) -
              run.deltaS k ω i / run.s k ω i +
              (1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2)|
        ≤ ∑ i : Fin n,
            |Real.log (run.s k ω i + run.deltaS k ω i) - Real.log (run.s k ω i) -
              run.deltaS k ω i / run.s k ω i +
              (1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n,
            (1 / (1 - run.inp.epsS) + 1 / 2) * (run.deltaS k ω i / run.s k ω i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (1 / (1 - run.inp.epsS) + 1 / 2) * ‖dsTilde‖ ^ 2 := by
          rw [← Finset.mul_sum, ← hnorm_sq]
  rw [hsum_rewrite, abs_mul, abs_neg, abs_of_pos hθ_pos]
  have h1mε : 0 < 1 - run.inp.epsS := sub_pos.mpr run.inp.hepsS.2
  calc run.inp.theta k *
        |∑ i : Fin n,
          (Real.log (run.s k ω i + run.deltaS k ω i) - Real.log (run.s k ω i) -
            run.deltaS k ω i / run.s k ω i +
            (1 / 2 : ℝ) * (run.deltaS k ω i / run.s k ω i) ^ 2)|
      ≤ run.inp.theta k * ((1 / (1 - run.inp.epsS) + 1 / 2) * ‖dsTilde‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hθ_pos.le
    _ ≤ run.inp.theta 0 * ((1 / (1 - run.inp.epsS) + 1 / 2) * ‖dsTilde‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hθ_le (by positivity)
    _ = run.inp.theta 0 * (1 / (1 - run.inp.epsS) + 1 / 2) * ‖dsTilde‖ ^ 2 := by ring

/-- Under `BarrierRegularity`, `MeritStabilizes`, and the first-order accuracy event `𝒜_k`, for
all `k ≥ K̄(ω)` the difference between actual $\ell_2$ merit-function change at `(x_{s_k}, s_{s_k})`
and predicted reduction `Pred_k` is bounded by `Υ_1 Δ_k²`. -/
theorem abs_merit_diff_sub_predVal_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat : ℝ} (hStab : MeritStabilizes run KBar muHat)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k) (hA : ω ∈ run.eventA k) :
    |meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.xTrial k ω) (run.sTrial k ω) -
      meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.x k ω) (run.s k ω) -
      run.predVal k ω| ≤
      upsilon1 reg muHat * (run.delta k ω) ^ 2 := by
  by_cases hacc : run.acc1At k ω
  · obtain ⟨hmu_eq, hmu_le, _⟩ := meritStabilizes_at hStab hk
    have hs : IsStrictlyPositiveSlack (run.s k ω) :=
      (run.slack_pos_and_fraction_to_boundary k ω).1
    let dx := run.deltaX k ω
    let ds := run.deltaS k ω
    let dsTilde := (slackDiagInv (run.s k ω)).toEuclideanLin ds
    have hdx_eq : dx = vfst (run.dTilde k ω) := by
      simp only [dx, TRIPSQPRun.deltaX_def, hacc, ↓reduceIte]
    have hdsTilde_eq : dsTilde = vsnd (run.dTilde k ω) := by
      ext i
      simp only [dsTilde, ds, TRIPSQPRun.deltaS_def, hacc, ↓reduceIte,
        toEuclideanLin_slackDiagInv_apply, toEuclideanLin_slackDiag_apply]
      exact inv_mul_cancel_left₀ (hs.pos i).ne' _
    have hdTilde_vcat : vcat dx dsTilde = run.dTilde k ω := by
      rw [hdx_eq, hdsTilde_eq, vcat_vfst_vsnd]
    have hpred_eq :
        run.predVal k ω =
          predReduction run.c run.h (run.barG k ω) (run.barH k ω) (run.inp.theta k)
            (run.barMu (KBar ω) ω) (run.x k ω) (run.s k ω) (vcat dx dsTilde) := by
      rw [run.predVal_of_acc1At hacc, hmu_eq, run.predAt_def, hdTilde_vcat]
    have hdecomp :
        meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
            (run.xTrial k ω) (run.sTrial k ω) -
          meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
            (run.x k ω) (run.s k ω) -
          run.predVal k ω =
        (run.f (run.xTrial k ω) - run.f (run.x k ω) - ⟪run.barG k ω, dx⟫_ℝ -
            (1 / 2 : ℝ) * ⟪dx, (run.barH k ω).toEuclideanLin dx⟫_ℝ) +
          (-run.inp.theta k *
            ((∑ i : Fin n, Real.log (run.sTrial k ω i)) -
              (∑ i : Fin n, Real.log (run.s k ω i)) -
              ⟪onesVec n, dsTilde⟫_ℝ + (1 / 2 : ℝ) * ‖dsTilde‖ ^ 2)) +
          run.barMu (KBar ω) ω *
            (‖constraintResidual run.c run.h (run.xTrial k ω) (run.sTrial k ω)‖ -
              ‖vcat (run.c (run.x k ω) + (jacobianMatrix run.c (run.x k ω)).toEuclideanLin dx)
                (run.h (run.x k ω) + run.s k ω +
                  (jacobianMatrix run.h (run.x k ω)).toEuclideanLin dx + ds)‖) := by
      rw [meritFunc_def, meritFunc_def, hpred_eq, predReduction_unscaled_formula _ _ _ _ _ _ _ hs]
      ring
    have hTf := objective_quad_remainder_le reg k ω
    have hTs := barrier_log_remainder_le run k ω
    have hTc_raw := constraint_taylor_remainder_le reg k ω
    have hmu_pos : 0 < run.barMu (KBar ω) ω := run.barMu_pos (KBar ω) ω
    have hLGJ_nonneg : 0 ≤ reg.LG + reg.LJ := add_nonneg reg.hLG_nonneg reg.hLJ_nonneg
    have hTc :
        |run.barMu (KBar ω) ω *
            (‖constraintResidual run.c run.h (run.xTrial k ω) (run.sTrial k ω)‖ -
              ‖vcat (run.c (run.x k ω) + (jacobianMatrix run.c (run.x k ω)).toEuclideanLin dx)
                (run.h (run.x k ω) + run.s k ω +
                  (jacobianMatrix run.h (run.x k ω)).toEuclideanLin dx + ds)‖)| ≤
          (1 / 2 : ℝ) * (muHat * (reg.LG + reg.LJ)) * ‖dx‖ ^ 2 := by
      rw [abs_mul, abs_of_pos hmu_pos]
      calc run.barMu (KBar ω) ω *
            |‖constraintResidual run.c run.h (run.xTrial k ω) (run.sTrial k ω)‖ -
              ‖vcat (run.c (run.x k ω) + (jacobianMatrix run.c (run.x k ω)).toEuclideanLin dx)
                (run.h (run.x k ω) + run.s k ω +
                  (jacobianMatrix run.h (run.x k ω)).toEuclideanLin dx + ds)‖|
          ≤ run.barMu (KBar ω) ω * (((reg.LG + reg.LJ) / 2) * ‖dx‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hTc_raw hmu_pos.le
        _ ≤ muHat * (((reg.LG + reg.LJ) / 2) * ‖dx‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hmu_le (by positivity)
        _ = (1 / 2 : ℝ) * (muHat * (reg.LG + reg.LJ)) * ‖dx‖ ^ 2 := by ring
    obtain ⟨hd_le, hdx_le⟩ := run.norm_dTilde_le_delta hacc
    have hgrad_dx :
        ‖gradient run.f (run.x k ω) - run.barG k ω‖ * ‖dx‖ ≤
          run.inp.kappaG * (run.delta k ω) ^ 2 := by
      calc ‖gradient run.f (run.x k ω) - run.barG k ω‖ * ‖dx‖
          ≤ (run.inp.kappaG * run.delta k ω) * run.delta k ω :=
            mul_le_mul (norm_grad_sub_barG_le_of_mem_eventA hA) hdx_le (norm_nonneg _)
              (mul_nonneg run.inp.hkappaG.le (run.delta_bounds k ω).1.le)
        _ = run.inp.kappaG * (run.delta k ω) ^ 2 := by ring
    have hpyth_le : ‖dx‖ ^ 2 + ‖dsTilde‖ ^ 2 ≤ (run.delta k ω) ^ 2 := by
      rw [← norm_vcat_sq dx dsTilde, hdTilde_vcat]
      exact (sq_le_sq₀ (norm_nonneg _) (run.delta_bounds k ω).1.le).mpr hd_le
    let M :=
      max ((1 / 2 : ℝ) * (reg.LGradF + reg.kappaB + muHat * (reg.LG + reg.LJ)))
        (run.inp.theta 0 * (1 / (1 - run.inp.epsS) + 1 / 2))
    have hM_pos : 0 < M := by
      have h1mε : 0 < 1 - run.inp.epsS := sub_pos.mpr run.inp.hepsS.2
      have hθ0 : 0 < run.inp.theta 0 := run.inp.htheta_pos 0
      have hb : 0 < run.inp.theta 0 * (1 / (1 - run.inp.epsS) + 1 / 2) := by positivity
      exact hb.trans_le (le_max_right _ _)
    have hquad_sum :
        (1 / 2 : ℝ) * (reg.LGradF + reg.kappaB + muHat * (reg.LG + reg.LJ)) * ‖dx‖ ^ 2 +
            run.inp.theta 0 * (1 / (1 - run.inp.epsS) + 1 / 2) * ‖dsTilde‖ ^ 2 ≤
          M * (run.delta k ω) ^ 2 := by
      calc (1 / 2 : ℝ) * (reg.LGradF + reg.kappaB + muHat * (reg.LG + reg.LJ)) * ‖dx‖ ^ 2 +
              run.inp.theta 0 * (1 / (1 - run.inp.epsS) + 1 / 2) * ‖dsTilde‖ ^ 2
          ≤ M * ‖dx‖ ^ 2 + M * ‖dsTilde‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        _ = M * (‖dx‖ ^ 2 + ‖dsTilde‖ ^ 2) := by ring
        _ ≤ M * (run.delta k ω) ^ 2 := mul_le_mul_of_nonneg_left hpyth_le hM_pos.le
    rw [hdecomp, upsilon1_def]
    refine (abs_add_three_le _ _ _).trans ?_
    linarith
  · have hdx0 : run.deltaX k ω = 0 := by simp [TRIPSQPRun.deltaX_def, hacc]
    have hds0 : run.deltaS k ω = 0 := by simp [TRIPSQPRun.deltaS_def, hacc]
    have hxTr : run.xTrial k ω = run.x k ω := by rw [run.xTrial_def, hdx0, add_zero]
    have hsTr : run.sTrial k ω = run.s k ω := by rw [run.sTrial_def, hds0, add_zero]
    rw [hxTr, hsTr, run.predVal_of_not_acc1At hacc, sub_self, sub_zero, abs_zero]
    exact mul_nonneg (upsilon1_pos reg muHat).le (sq_nonneg _)

/-- Rescaled merit counterpart of `abs_merit_diff_sub_predVal_le`: under `BarrierRegularity`,
`MeritStabilizes`, and `𝒜_k`, for all `k ≥ K̄(ω)` the difference between actual `rescaledMerit`
change and `Pred_k` is bounded by `Υ_1 Δ_k²`. -/
theorem abs_rescaledMerit_diff_sub_predVal_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat : ℝ} (hStab : MeritStabilizes run KBar muHat)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k) (hA : ω ∈ run.eventA k) :
    |rescaledMerit run.f run.c run.h reg.upsilonS (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.xTrial k ω) (run.sTrial k ω) -
      rescaledMerit run.f run.c run.h reg.upsilonS (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.x k ω) (run.s k ω) -
      run.predVal k ω| ≤
      upsilon1 reg muHat * (run.delta k ω) ^ 2 := by
  have hs : IsStrictlyPositiveSlack (run.s k ω) :=
    (run.slack_pos_and_fraction_to_boundary k ω).1
  have hsTr : IsStrictlyPositiveSlack (run.sTrial k ω) := isStrictlyPositiveSlack_sTrial run k ω
  rw [rescaledMerit_sub_eq run.f run.c run.h reg.upsilonS_zero_or_pos
    (run.barMu (KBar ω) ω) (run.inp.theta k) (run.xTrial k ω) (run.x k ω) hsTr hs]
  exact abs_merit_diff_sub_predVal_le reg hStab hk hA

/-! ### 3. Quadratic Predicted-Reduction Bound and Sufficient Condition for Success -/

/-- Whenever the stationarity gate `acc1At` and threshold condition `Pred_k ≤ predThreshAt` hold,
`Pred_k ≤ -(κ_fcd / 2) min(1, ε_s / Δ_max) η² Δ_k²`. -/
theorem predVal_le_of_acc1At {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} {k : ℕ} {ω : Ω}
    (hacc : run.acc1At k ω) (hthresh : run.predVal k ω ≤ run.predThreshAt k ω) :
    run.predVal k ω ≤
      -(run.inp.kappaFcd / 2) * min 1 (run.inp.epsS / run.inp.deltaMax) *
        run.inp.eta ^ 2 * (run.delta k ω) ^ 2 := by
  obtain ⟨hΔ_pos, hΔ_max⟩ := run.delta_bounds k ω
  have hη0 : 0 < run.inp.eta := run.inp.heta.1
  have hη1 : run.inp.eta < 1 := run.inp.heta.2
  have hε0 : 0 < run.inp.epsS := run.inp.hepsS.1
  have hΔmax_pos : 0 < run.inp.deltaMax := run.inp.hdeltaMax
  have hmin_pos : 0 < min 1 (run.inp.epsS / run.inp.deltaMax) :=
    lt_min zero_lt_one (div_pos hε0 hΔmax_pos)
  have hacc_ineq :
      run.inp.eta * run.delta k ω * max 1 ‖run.barW k ω‖ ≤ ‖run.barQ k ω‖ := by
    have hW_pos : 0 < max 1 ‖run.barW k ω‖ := zero_lt_one.trans_le (le_max_left 1 _)
    have h := hacc
    rw [run.acc1At_def, acc1Holds_iff, le_div_iff₀ hW_pos] at h
    exact h
  have hbarQ_ge : run.inp.eta * run.delta k ω ≤ ‖run.barQ k ω‖ := by
    calc run.inp.eta * run.delta k ω
        = run.inp.eta * run.delta k ω * 1 := (mul_one _).symm
      _ ≤ run.inp.eta * run.delta k ω * max 1 ‖run.barW k ω‖ :=
          mul_le_mul_of_nonneg_left (le_max_left 1 _) (mul_nonneg hη0.le hΔ_pos.le)
      _ ≤ ‖run.barQ k ω‖ := hacc_ineq
  have hbarQ_curv : run.inp.eta * run.delta k ω * ‖run.barW k ω‖ ≤ ‖run.barQ k ω‖ := by
    calc run.inp.eta * run.delta k ω * ‖run.barW k ω‖
        ≤ run.inp.eta * run.delta k ω * max 1 ‖run.barW k ω‖ :=
          mul_le_mul_of_nonneg_left (le_max_right 1 _) (mul_nonneg hη0.le hΔ_pos.le)
      _ ≤ ‖run.barQ k ω‖ := hacc_ineq
  let rLow := min 1 (run.inp.epsS / run.inp.deltaMax) * run.inp.eta * run.delta k ω
  have hrLow_le_min : rLow ≤ min (run.delta k ω) run.inp.epsS := by
    refine le_min ?_ ?_
    · calc min 1 (run.inp.epsS / run.inp.deltaMax) * run.inp.eta * run.delta k ω
          ≤ 1 * 1 * run.delta k ω := by
            refine mul_le_mul_of_nonneg_right ?_ hΔ_pos.le
            exact mul_le_mul (min_le_left _ _) hη1.le hη0.le zero_le_one
        _ = run.delta k ω := by ring
    · calc min 1 (run.inp.epsS / run.inp.deltaMax) * run.inp.eta * run.delta k ω
          ≤ (run.inp.epsS / run.inp.deltaMax) * 1 * run.inp.deltaMax := by
            refine mul_le_mul ?_ hΔ_max hΔ_pos.le (by positivity)
            exact mul_le_mul (min_le_right _ _) hη1.le hη0.le (div_pos hε0 hΔmax_pos).le
        _ = run.inp.epsS := by field_simp [hΔmax_pos.ne']
  have hrLow_le_cauchy :
      rLow ≤ cauchyRadius (min (run.delta k ω) run.inp.epsS) ‖run.barQ k ω‖ ‖run.barW k ω‖ := by
    rw [cauchyRadius_def]
    split_ifs with hW0
    · exact hrLow_le_min
    · refine le_min hrLow_le_min ?_
      have hW_pos : 0 < ‖run.barW k ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hW0)
      rw [le_div_iff₀ hW_pos]
      calc rLow * ‖run.barW k ω‖
          = min 1 (run.inp.epsS / run.inp.deltaMax) *
              (run.inp.eta * run.delta k ω * ‖run.barW k ω‖) := by ring
        _ ≤ 1 * (run.inp.eta * run.delta k ω * ‖run.barW k ω‖) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ ‖run.barQ k ω‖ := by linarith
  have hprod_ge :
      min 1 (run.inp.epsS / run.inp.deltaMax) * run.inp.eta ^ 2 * (run.delta k ω) ^ 2 ≤
        ‖run.barQ k ω‖ *
          cauchyRadius (min (run.delta k ω) run.inp.epsS) ‖run.barQ k ω‖ ‖run.barW k ω‖ := by
    calc min 1 (run.inp.epsS / run.inp.deltaMax) * run.inp.eta ^ 2 * (run.delta k ω) ^ 2
        = (run.inp.eta * run.delta k ω) * rLow := by dsimp [rLow]; ring
      _ ≤ ‖run.barQ k ω‖ *
            cauchyRadius (min (run.delta k ω) run.inp.epsS) ‖run.barQ k ω‖ ‖run.barW k ω‖ :=
          mul_le_mul hbarQ_ge hrLow_le_cauchy (by positivity) (norm_nonneg _)
  have hκ_pos : 0 < run.inp.kappaFcd / 2 := half_pos run.inp.hkappaFcd.1
  calc run.predVal k ω
      ≤ run.predThreshAt k ω := hthresh
    _ = -(run.inp.kappaFcd / 2) *
          (‖run.barQ k ω‖ *
            cauchyRadius (min (run.delta k ω) run.inp.epsS) ‖run.barQ k ω‖ ‖run.barW k ω‖) := by
        rw [run.predThreshAt_def, predThreshold_def]
        ring
    _ ≤ -(run.inp.kappaFcd / 2) *
          (min 1 (run.inp.epsS / run.inp.deltaMax) * run.inp.eta ^ 2 * (run.delta k ω) ^ 2) := by
        nlinarith
    _ = -(run.inp.kappaFcd / 2) * min 1 (run.inp.epsS / run.inp.deltaMax) *
          run.inp.eta ^ 2 * (run.delta k ω) ^ 2 := by ring

/-- Hyperparameter consequence `2 κ_f ≤ (κ_fcd / 8) min(1, ε_s / Δ_max) η³` of
`κ_f ≤ κ_fcd ε_s η³ / (16 max(1, Δ_max))` and `ε_s < 1`. -/
theorem two_mul_kappaF_le (inp : TRIPSQPInput) :
    2 * inp.kappaF ≤ (inp.kappaFcd / 8) * min 1 (inp.epsS / inp.deltaMax) * inp.eta ^ 3 := by
  have hκf := inp.hkappaF.2
  have hε0 : 0 < inp.epsS := inp.hepsS.1
  have hε1 : inp.epsS < 1 := inp.hepsS.2
  have hΔmax : 0 < inp.deltaMax := inp.hdeltaMax
  have hratio_le : inp.epsS / max 1 inp.deltaMax ≤ min 1 (inp.epsS / inp.deltaMax) := by
    by_cases h1 : 1 ≤ inp.deltaMax
    · rw [max_eq_right h1]
      exact le_min ((div_le_one hΔmax).mpr (hε1.le.trans h1)) le_rfl
    · push Not at h1
      rw [max_eq_left h1.le, div_one]
      refine le_min hε1.le ?_
      rw [le_div_iff₀ hΔmax]
      exact mul_le_of_le_one_right hε0.le h1.le
  calc 2 * inp.kappaF
      ≤ 2 * (inp.kappaFcd * inp.epsS * inp.eta ^ 3 / (16 * max 1 inp.deltaMax)) :=
        mul_le_mul_of_nonneg_left hκf (by norm_num)
    _ = (inp.kappaFcd / 8) * inp.eta ^ 3 * (inp.epsS / max 1 inp.deltaMax) := by ring
    _ ≤ (inp.kappaFcd / 8) * inp.eta ^ 3 * min 1 (inp.epsS / inp.deltaMax) :=
        mul_le_mul_of_nonneg_left hratio_le
          (by have := inp.hkappaFcd.1; have := inp.heta.1; positivity)
    _ = (inp.kappaFcd / 8) * min 1 (inp.epsS / inp.deltaMax) * inp.eta ^ 3 := by ring

/-- Under `BarrierRegularity`, `MeritStabilizes`, and `𝒜_k ∩ ℬ_k` for `k ≥ K̄(ω)`, if `Δ_k` is at
most the stationarity-scaled radius bound, then iteration `k` is successful. -/
theorem isSuccessfulIter_of_delta_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat : ℝ} (hStab : MeritStabilizes run KBar muHat)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k)
    (hA : ω ∈ run.eventA k) (hB : ω ∈ run.eventB k)
    (hdelta :
      run.delta k ω ≤
        min ((1 - run.inp.eta) * run.inp.kappaFcd * ‖run.Q k ω‖ /
              (4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
                run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta)))
          (min (‖run.Q k ω‖ / (run.inp.kappaG + reg.kappaB + run.inp.theta 0)) run.inp.epsS)) :
    run.IsSuccessfulIter k ω := by
  have hΔ_pos : 0 < run.delta k ω := (run.delta_bounds k ω).1
  have h1mη : 0 < 1 - run.inp.eta := sub_pos.mpr run.inp.heta.2
  have hκfcd : 0 < run.inp.kappaFcd := run.inp.hkappaFcd.1
  have hκg : 0 < run.inp.kappaG := run.inp.hkappaG
  have hκf : 0 < run.inp.kappaF := run.inp.hkappaF.1
  have hΥ1 : 0 < upsilon1 reg muHat := upsilon1_pos reg muHat
  have hκB : 1 ≤ reg.kappaB := reg.hkappaB_ge_one
  have hθ0 : 0 < run.inp.theta 0 := run.inp.htheta_pos 0
  have hδ1 :
      run.delta k ω ≤
        (1 - run.inp.eta) * run.inp.kappaFcd * ‖run.Q k ω‖ /
          (4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
            run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta)) :=
    hdelta.trans (min_le_left _ _)
  have hδ2 : run.delta k ω ≤ ‖run.Q k ω‖ / (run.inp.kappaG + reg.kappaB + run.inp.theta 0) :=
    hdelta.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : run.delta k ω ≤ run.inp.epsS :=
    hdelta.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hden2_pos : 0 < run.inp.kappaG + reg.kappaB + run.inp.theta 0 := by linarith
  have hQ_ge2 : (run.inp.kappaG + reg.kappaB + run.inp.theta 0) * run.delta k ω ≤ ‖run.Q k ω‖ := by
    rwa [le_div_iff₀ hden2_pos, mul_comm] at hδ2
  have hacc : run.acc1At k ω := by
    refine acc1At_of_norm_Q_ge reg hA ?_
    have hlt :
        (run.inp.kappaG + run.inp.eta * (reg.kappaB + run.inp.theta 0)) * run.delta k ω ≤
          (run.inp.kappaG + reg.kappaB + run.inp.theta 0) * run.delta k ω := by
      refine mul_le_mul_of_nonneg_right ?_ hΔ_pos.le
      nlinarith [run.inp.heta.2]
    exact hlt.trans hQ_ge2
  have hQdiff := (norm_Q_sub_barQ_le_of_mem_eventA hA).2
  have hbarQ_ge_curv : (reg.kappaB + run.inp.theta 0) * run.delta k ω ≤ ‖run.barQ k ω‖ := by
    linarith
  have hbarQ_pos : 0 < ‖run.barQ k ω‖ := by
    have hpos : 0 < (reg.kappaB + run.inp.theta 0) * run.delta k ω := by positivity
    exact hpos.trans_le hbarQ_ge_curv
  have hcauchy_eq :
      cauchyRadius (min (run.delta k ω) run.inp.epsS) ‖run.barQ k ω‖ ‖run.barW k ω‖ =
        run.delta k ω := by
    rw [min_eq_left hδ3, cauchyRadius_def]
    split_ifs with hW0
    · rfl
    · refine min_eq_left ?_
      have hW_pos : 0 < ‖run.barW k ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hW0)
      rw [le_div_iff₀ hW_pos]
      calc run.delta k ω * ‖run.barW k ω‖
          ≤ run.delta k ω * (reg.kappaB + run.inp.theta 0) :=
            mul_le_mul_of_nonneg_left (reg.opNorm_barW_le k ω).1 hΔ_pos.le
        _ = (reg.kappaB + run.inp.theta 0) * run.delta k ω := by ring
        _ ≤ ‖run.barQ k ω‖ := hbarQ_ge_curv
  obtain ⟨hmu_eq, _, hthresh_imp⟩ := meritStabilizes_at hStab hk
  have hpred_le :
      run.predVal k ω ≤ -(run.inp.kappaFcd / 2) * ‖run.barQ k ω‖ * run.delta k ω := by
    calc run.predVal k ω
        ≤ run.predThreshAt k ω := hthresh_imp hacc
      _ = -(run.inp.kappaFcd / 2) * ‖run.barQ k ω‖ * run.delta k ω := by
          rw [run.predThreshAt_def, predThreshold_def, hcauchy_eq]
  have hpred_neg : run.predVal k ω < 0 := by
    have hneg : -(run.inp.kappaFcd / 2) * ‖run.barQ k ω‖ * run.delta k ω < 0 := by
      have hp : 0 < (run.inp.kappaFcd / 2) * ‖run.barQ k ω‖ * run.delta k ω := by positivity
      linarith
    exact hpred_le.trans_lt hneg
  have hden1_pos :
      0 < 4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
            run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta) := by positivity
  have hbarQ_ge_err :
      (4 * run.inp.kappaF + 2 * upsilon1 reg muHat) * run.delta k ω ≤
        (1 - run.inp.eta) * run.inp.kappaFcd * ‖run.barQ k ω‖ := by
    have hmul1 :
        (4 * run.inp.kappaF + 8 * upsilon1 reg muHat +
            run.inp.kappaG * run.inp.kappaFcd * (1 - run.inp.eta)) * run.delta k ω ≤
          (1 - run.inp.eta) * run.inp.kappaFcd * ‖run.Q k ω‖ := by
      rwa [le_div_iff₀ hden1_pos, mul_comm] at hδ1
    have hsub1 :
        (4 * run.inp.kappaF + 8 * upsilon1 reg muHat) * run.delta k ω ≤
          (1 - run.inp.eta) * run.inp.kappaFcd *
            (‖run.Q k ω‖ - run.inp.kappaG * run.delta k ω) := by
      linarith
    have hstep :
        (1 - run.inp.eta) * run.inp.kappaFcd * (‖run.Q k ω‖ - run.inp.kappaG * run.delta k ω) ≤
          (1 - run.inp.eta) * run.inp.kappaFcd * ‖run.barQ k ω‖ :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (4 * run.inp.kappaF + 2 * upsilon1 reg muHat) * run.delta k ω
        ≤ (4 * run.inp.kappaF + 8 * upsilon1 reg muHat) * run.delta k ω :=
          mul_le_mul_of_nonneg_right (by linarith) hΔ_pos.le
      _ ≤ (1 - run.inp.eta) * run.inp.kappaFcd * ‖run.barQ k ω‖ := hsub1.trans hstep
  obtain ⟨herrF, herrFs⟩ := errF_and_errFs_le_of_mem_eventB hB
  have hmerit_rem := abs_merit_diff_sub_predVal_le reg hStab hk hA
  have hared_eq :
      run.aredVal k ω - run.predVal k ω =
        (run.barFs k ω - run.f (run.xTrial k ω)) +
          (meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
              (run.xTrial k ω) (run.sTrial k ω) -
            meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
              (run.x k ω) (run.s k ω) -
            run.predVal k ω) +
          (run.f (run.x k ω) - run.barF k ω) := by
    rw [run.aredVal_def, hmu_eq, aredReduction_eq, Finset.sum_sub_distrib, meritFunc_def,
      meritFunc_def]
    ring
  have habs_ared :
      |run.aredVal k ω - run.predVal k ω| ≤
        (2 * run.inp.kappaF + upsilon1 reg muHat) * (run.delta k ω) ^ 2 := by
    rw [hared_eq]
    refine (abs_add_three_le _ _ _).trans ?_
    have heFs : |run.barFs k ω - run.f (run.xTrial k ω)| = run.errFs k ω :=
      (run.errFs_def k ω).symm
    have heF : |run.f (run.x k ω) - run.barF k ω| = run.errF k ω := by
      rw [abs_sub_comm, ← run.errF_def]
    rw [heFs, heF]
    linarith
  have hbound_neg_pred :
      (2 * run.inp.kappaF + upsilon1 reg muHat) * (run.delta k ω) ^ 2 ≤
        (1 - run.inp.eta) * (-run.predVal k ω) := by
    calc (2 * run.inp.kappaF + upsilon1 reg muHat) * (run.delta k ω) ^ 2
        = ((4 * run.inp.kappaF + 2 * upsilon1 reg muHat) * run.delta k ω) *
            (run.delta k ω / 2) := by ring
      _ ≤ ((1 - run.inp.eta) * run.inp.kappaFcd * ‖run.barQ k ω‖) * (run.delta k ω / 2) :=
          mul_le_mul_of_nonneg_right hbarQ_ge_err (half_pos hΔ_pos).le
      _ = (1 - run.inp.eta) * ((run.inp.kappaFcd / 2) * ‖run.barQ k ω‖ * run.delta k ω) := by ring
      _ ≤ (1 - run.inp.eta) * (-run.predVal k ω) :=
          mul_le_mul_of_nonneg_left (by linarith) h1mη.le
  rw [run.isSuccessfulIter_def]
  refine ⟨hacc, ?_⟩
  rw [le_div_iff_of_neg hpred_neg]
  have hdiff_le : run.aredVal k ω - run.predVal k ω ≤ (1 - run.inp.eta) * (-run.predVal k ω) :=
    (le_abs_self _).trans (habs_ared.trans hbound_neg_pred)
  linarith

/-! ### 4. Merit-Function Reduction Across Successful Iterations -/

/-- Pathwise merit-change upper bound on any successful iteration `k ≥ K̄(ω)` under
`MeritStabilizes`: `L_{μ̄_{K̄}, θ_k}^{k+1} - L_{μ̄_{K̄}, θ_k}^k ≤ e_{s_k} + η Pred_k + e_k`. -/
theorem merit_diff_le_err_add_eta_mul_predVal_of_successful
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    {KBar : Ω → ℕ} {muHat : ℝ} (hStab : MeritStabilizes run KBar muHat)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k) (hsucc : run.IsSuccessfulIter k ω) :
    meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.x (k + 1) ω) (run.s (k + 1) ω) -
      meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.x k ω) (run.s k ω) ≤
      run.errFs k ω + run.inp.eta * run.predVal k ω + run.errF k ω := by
  have hsucc' := hsucc
  rw [run.isSuccessfulIter_def] at hsucc'
  obtain ⟨hacc, hrat⟩ := hsucc'
  obtain ⟨hx1, hs1, _, _⟩ := run.step_of_successful hsucc
  obtain ⟨hmu_eq, _, hthresh_imp⟩ := meritStabilizes_at hStab hk
  have hpred_quad := predVal_le_of_acc1At hacc (hthresh_imp hacc)
  have hpred_neg : run.predVal k ω < 0 := by
    have hmin_pos : 0 < min 1 (run.inp.epsS / run.inp.deltaMax) :=
      lt_min zero_lt_one (div_pos run.inp.hepsS.1 run.inp.hdeltaMax)
    have hΔ_pos : 0 < run.delta k ω := (run.delta_bounds k ω).1
    have hη_pos : 0 < run.inp.eta := run.inp.heta.1
    have hκ_pos : 0 < run.inp.kappaFcd / 2 := half_pos run.inp.hkappaFcd.1
    have hp :
        0 < (run.inp.kappaFcd / 2) * min 1 (run.inp.epsS / run.inp.deltaMax) *
              run.inp.eta ^ 2 * (run.delta k ω) ^ 2 := by positivity
    linarith
  have hared_le : run.aredVal k ω ≤ run.inp.eta * run.predVal k ω :=
    (le_div_iff_of_neg hpred_neg).mp hrat
  have hident :
      meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
          (run.xTrial k ω) (run.sTrial k ω) -
        meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
          (run.x k ω) (run.s k ω) =
      (run.f (run.xTrial k ω) - run.barFs k ω) + run.aredVal k ω +
        (run.barF k ω - run.f (run.x k ω)) := by
    rw [run.aredVal_def, hmu_eq, aredReduction_eq, Finset.sum_sub_distrib, meritFunc_def,
      meritFunc_def]
    ring
  have heFs : run.f (run.xTrial k ω) - run.barFs k ω ≤ run.errFs k ω := by
    rw [run.errFs_def, abs_sub_comm]
    exact le_abs_self _
  have heF : run.barF k ω - run.f (run.x k ω) ≤ run.errF k ω := by
    rw [run.errF_def]
    exact le_abs_self _
  rw [hx1, hs1, hident]
  linarith

/-- On a successful iteration `k ≥ K̄(ω)` under `MeritStabilizes` and the zeroth-order accuracy
event `ℬ_k`, the true $\ell_2$ log-barrier merit function decreases by at least
`(3 κ_fcd / 8) min(1, ε_s / Δ_max) η³ Δ_k²`. -/
theorem merit_diff_le_of_successful {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} {KBar : Ω → ℕ} {muHat : ℝ}
    (hStab : MeritStabilizes run KBar muHat) {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k)
    (hB : ω ∈ run.eventB k) (hsucc : run.IsSuccessfulIter k ω) :
    meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.x (k + 1) ω) (run.s (k + 1) ω) -
      meritFunc run.f run.c run.h (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.x k ω) (run.s k ω) ≤
      -(3 * run.inp.kappaFcd / 8) * min 1 (run.inp.epsS / run.inp.deltaMax) *
        run.inp.eta ^ 3 * (run.delta k ω) ^ 2 := by
  have hstep := merit_diff_le_err_add_eta_mul_predVal_of_successful hStab hk hsucc
  obtain ⟨herrF, herrFs⟩ := errF_and_errFs_le_of_mem_eventB hB
  have hsucc' := hsucc
  rw [run.isSuccessfulIter_def] at hsucc'
  have hpred_quad := predVal_le_of_acc1At hsucc'.1 ((meritStabilizes_at hStab hk).2.2 hsucc'.1)
  have hη_pred :
      run.inp.eta * run.predVal k ω ≤
        -(run.inp.kappaFcd / 2) * min 1 (run.inp.epsS / run.inp.deltaMax) *
          run.inp.eta ^ 3 * (run.delta k ω) ^ 2 := by
    calc run.inp.eta * run.predVal k ω
        ≤ run.inp.eta *
            (-(run.inp.kappaFcd / 2) * min 1 (run.inp.epsS / run.inp.deltaMax) *
              run.inp.eta ^ 2 * (run.delta k ω) ^ 2) :=
          mul_le_mul_of_nonneg_left hpred_quad run.inp.heta.1.le
      _ = -(run.inp.kappaFcd / 2) * min 1 (run.inp.epsS / run.inp.deltaMax) *
            run.inp.eta ^ 3 * (run.delta k ω) ^ 2 := by ring
  have hκf_bound :
      2 * run.inp.kappaF * (run.delta k ω) ^ 2 ≤
        (run.inp.kappaFcd / 8) * min 1 (run.inp.epsS / run.inp.deltaMax) *
          run.inp.eta ^ 3 * (run.delta k ω) ^ 2 :=
    mul_le_mul_of_nonneg_right (two_mul_kappaF_le run.inp) (sq_nonneg _)
  linarith

/-- Monotonicity of `rescaledMerit` across the diminishing barrier update `θ_{k+1} ≤ θ_k` at
`(x_{k+1}, s_{k+1})`. -/
theorem rescaledMerit_theta_succ_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (barMu : ℝ) (k : ℕ) (ω : Ω) :
    rescaledMerit run.f run.c run.h reg.upsilonS barMu (run.inp.theta (k + 1))
        (run.x (k + 1) ω) (run.s (k + 1) ω) ≤
      rescaledMerit run.f run.c run.h reg.upsilonS barMu (run.inp.theta k)
        (run.x (k + 1) ω) (run.s (k + 1) ω) := by
  have hθ : run.inp.theta (k + 1) ≤ run.inp.theta k :=
    run.inp.htheta_anti (Nat.le_succ k)
  have hs_pos : IsStrictlyPositiveSlack (run.s (k + 1) ω) :=
    (run.slack_pos_and_fraction_to_boundary (k + 1) ω).1
  have hs_le : ∀ i : Fin n, run.s (k + 1) ω i ≤ reg.upsilonS := fun i ↦
    (le_abs_self _).trans
      ((abs_apply_le_norm (run.s (k + 1) ω) i).trans (reg.norm_slack_le_upsilonS (k + 1) ω))
  exact rescaledMerit_mono_theta run.f run.c run.h hθ (run.x (k + 1) ω) hs_pos hs_le

/-- Rescaled merit counterpart of `merit_diff_le_of_successful` at fixed barrier parameter `θ_k`. -/
theorem rescaledMerit_diff_le_of_successful {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat : ℝ} (hStab : MeritStabilizes run KBar muHat)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k)
    (hB : ω ∈ run.eventB k) (hsucc : run.IsSuccessfulIter k ω) :
    rescaledMerit run.f run.c run.h reg.upsilonS (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.x (k + 1) ω) (run.s (k + 1) ω) -
      rescaledMerit run.f run.c run.h reg.upsilonS (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.x k ω) (run.s k ω) ≤
      -(3 * run.inp.kappaFcd / 8) * min 1 (run.inp.epsS / run.inp.deltaMax) *
        run.inp.eta ^ 3 * (run.delta k ω) ^ 2 := by
  have hs1 : IsStrictlyPositiveSlack (run.s (k + 1) ω) :=
    (run.slack_pos_and_fraction_to_boundary (k + 1) ω).1
  have hs : IsStrictlyPositiveSlack (run.s k ω) :=
    (run.slack_pos_and_fraction_to_boundary k ω).1
  rw [rescaledMerit_sub_eq run.f run.c run.h reg.upsilonS_zero_or_pos
    (run.barMu (KBar ω) ω) (run.inp.theta k) (run.x (k + 1) ω) (run.x k ω) hs1 hs]
  exact merit_diff_le_of_successful hStab hk hB hsucc

/-- Rescaled merit reduction across a successful step `k ≥ K̄(ω)` with barrier update
`θ_{k+1} ≤ θ_k`. -/
theorem rescaledMerit_theta_succ_diff_le_of_successful
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat : ℝ} (hStab : MeritStabilizes run KBar muHat)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k)
    (hB : ω ∈ run.eventB k) (hsucc : run.IsSuccessfulIter k ω) :
    rescaledMerit run.f run.c run.h reg.upsilonS (run.barMu (KBar ω) ω) (run.inp.theta (k + 1))
        (run.x (k + 1) ω) (run.s (k + 1) ω) -
      rescaledMerit run.f run.c run.h reg.upsilonS (run.barMu (KBar ω) ω) (run.inp.theta k)
        (run.x k ω) (run.s k ω) ≤
      -(3 * run.inp.kappaFcd / 8) * min 1 (run.inp.epsS / run.inp.deltaMax) *
        run.inp.eta ^ 3 * (run.delta k ω) ^ 2 := by
  have hmono := rescaledMerit_theta_succ_le reg (run.barMu (KBar ω) ω) k ω
  have hfixed := rescaledMerit_diff_le_of_successful reg hStab hk hB hsucc
  linarith

end Papers.arxiv_2603_10230
